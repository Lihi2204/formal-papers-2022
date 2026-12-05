module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingjuan Shi, Songling Shan, "A note on
   hamiltonian cycles in $4$-tough $(P_2\cup kP_1)$-free graphs", arXiv:2202.06192,
   https://arxiv.org/abs/2202.06192. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06192.LongestCycleClaims

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Clockwise Attachment Enumeration and Cycle Subsets $X, Y$ (`arXiv:2202.06192`, Section 2)

This module formalizes the clockwise enumeration $x_1, \dots, x_t$ of $N_C(x)$, the WLOG arc-length
normalization $|V(x_1 \oC x_{k+1})| \le |V(x_{k+1} \oC x_1)|$ (yielding
$|V(x_{k+1} \oC x_1)| \ge \frac{2n}{5}$), and the cycle subsets
$X = \{x_1^+, \dots, x_{k+1}^+\}$ and $Y = \{y_2, y_4, \dots\}$ (`L180–181, L226–235, L244`) of
Lingjuan Shi and Songling Shan, *"A note on hamiltonian cycles in $4$-tough $(P_2 \cup kP_1)$-free
graphs"*, `arXiv:2202.06192v1`.

## Main declarations

* `Papers.arxiv_2202_06192.clockwiseAttach`, `Papers.arxiv_2202_06192.attachOffset`:
  clockwise enumeration $x_1, \dots, x_t$ of $N_C(x)$ normalized so
  $|V(x_1 \oC x_{k+1})| \le |V(x_{k+1} \oC x_1)|$, and clockwise step offsets from $x_1$.
* `Papers.arxiv_2202_06192.card_fwdSeg_clockwiseAttach_le_opp`,
  `Papers.arxiv_2202_06192.two_fifths_le_card_fwdSeg_clockwiseAttach`: WLOG arc inequality and
  $|V(x_{k+1} \oC x_1)| \ge \frac{2n}{5}$ (`L227–228`).
* `Papers.arxiv_2202_06192.succSetZ`, `Papers.arxiv_2202_06192.succSetX`,
  `Papers.arxiv_2202_06192.internalLenH`, `Papers.arxiv_2202_06192.internalVertY`,
  `Papers.arxiv_2202_06192.evenSetY`: the successor sets $\{x_1^+, \dots, x_t^+\}$ and
  $X = \{x_1^+, \dots, x_{k+1}^+\}$, internal arc vertices $y_1, \dots, y_h$, and even-indexed
  subset $Y$ (`L230–235, L244`).

## Source correspondence

Corresponds to `Hamiltonian_cycles_P2kP1_021122.tex`
(`arXiv:2202.06192v1`):

* Section 2, L180–181 & L227–228: `clockwiseAttach`, `attachOffset`, `strictMono_attachOffset`,
  `card_fwdSeg_clockwiseAttach_le_opp`, `two_fifths_le_card_fwdSeg_clockwiseAttach`.
* Section 2, L230–235 & L244: `succSetZ`, `succSetX`, `internalLenH`, `internalVertY`, `evenSetY`,
  `card_evenSetY_and_disjoint_succSetX`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2202_06192

open Finset Function SimpleGraph

section ClockwiseAttachment

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}

/-! ### 1. Clockwise Enumeration $x_1, \dots, x_t$ and WLOG Normalization (`L180–181, L227–228`) -/

private noncomputable def rawAttachIdxSet (hc : c.IsCycle) (x : V) : Finset ℕ :=
  (cycleNeighbors c x).attach.image fun z ↦ cycleIdx hc (mem_cycleNeighbors.mp z.2).1

private lemma card_rawAttachIdxSet (hc : c.IsCycle) (x : V) :
    (rawAttachIdxSet hc x).card = (cycleNeighbors c x).card := by
  dsimp [rawAttachIdxSet]
  rw [card_image_of_injOn, card_attach]
  intro a _ b _ hab
  exact Subtype.ext ((cycleIdx_eq_iff hc _ _).mp hab)

private noncomputable def rawAttachEmb (hc : c.IsCycle) (x : V) :
    Fin (cycleNeighbors c x).card ↪o ℕ :=
  (rawAttachIdxSet hc x).orderEmbOfFin (card_rawAttachIdxSet hc x)

private lemma rawAttachEmb_lt_length (hc : c.IsCycle) (x : V)
    (i : Fin (cycleNeighbors c x).card) : rawAttachEmb hc x i < c.length := by
  have hmem := orderEmbOfFin_mem (rawAttachIdxSet hc x) (card_rawAttachIdxSet hc x) i
  dsimp [rawAttachEmb]
  dsimp [rawAttachIdxSet] at hmem ⊢
  rw [mem_image] at hmem
  obtain ⟨z, -, hzeq⟩ := hmem
  rw [← hzeq]
  exact cycleIdx_lt hc _

private lemma getVert_rawAttachEmb_mem (hc : c.IsCycle) (x : V)
    (i : Fin (cycleNeighbors c x).card) :
    c.getVert (rawAttachEmb hc x i) ∈ cycleNeighbors c x := by
  have hmem := orderEmbOfFin_mem (rawAttachIdxSet hc x) (card_rawAttachIdxSet hc x) i
  dsimp [rawAttachEmb]
  dsimp [rawAttachIdxSet] at hmem ⊢
  rw [mem_image] at hmem
  obtain ⟨z, -, hzeq⟩ := hmem
  rw [← hzeq, getVert_cycleIdx]
  exact z.2

private def cycShiftFin {t : ℕ} (ht : 0 < t) (s : ℕ) (j : Fin t) : Fin t :=
  ⟨(j.val + s) % t, Nat.mod_lt _ ht⟩

private lemma bijective_cycShiftFin {t : ℕ} (ht : 0 < t) {s : ℕ} (hs : s < t) :
    Function.Bijective (cycShiftFin ht s) := by
  cases nonempty_fintype (Fin t)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ ?_, rfl⟩
  have hval : (i.val + s) % t = (j.val + s) % t := congrArg Fin.val hij
  by_cases hi : i.val + s < t <;> by_cases hj : j.val + s < t
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; exact Fin.ext (by omega)
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_sub_mod (not_lt.mp hj),
      Nat.mod_eq_of_lt (by omega)] at hval; omega
  · rw [Nat.mod_eq_sub_mod (not_lt.mp hi), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hj] at hval; omega
  · rw [Nat.mod_eq_sub_mod (not_lt.mp hi), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (not_lt.mp hj), Nat.mod_eq_of_lt (by omega)] at hval
    exact Fin.ext (by omega)

/-- Shift amount (`0` or `t - k`) normalizing the clockwise enumeration of $N_C(x)$ so that
$|V(x_1 \oC x_{k+1})| \le |V(x_{k+1} \oC x_1)|$. -/
noncomputable def attachShift (hc : c.IsCycle) (x : V) (k : ℕ) : ℕ := by
  classical
  exact if hk : 1 ≤ k ∧ 2 * k ≤ (cycleNeighbors c x).card then
    let i0 : Fin (cycleNeighbors c x).card := ⟨0, by omega⟩
    let ik : Fin (cycleNeighbors c x).card := ⟨k, by omega⟩
    let hu0 := c.getVert_mem_support (rawAttachEmb hc x i0)
    let huk := c.getVert_mem_support (rawAttachEmb hc x ik)
    if (fwdSegFinset hc hu0 huk).card ≤ (fwdSegFinset hc huk hu0).card then 0
    else (cycleNeighbors c x).card - k
  else 0

private lemma attachShift_lt (hc : c.IsCycle) (x : V) (k : ℕ)
    (ht : 0 < (cycleNeighbors c x).card) :
    attachShift hc x k < (cycleNeighbors c x).card := by
  classical
  dsimp [attachShift]
  split_ifs <;> omega

/-- Clockwise enumeration $x_1, \dots, x_t$ (`0`-indexed on `Fin (cycleNeighbors c x).card`) of
$N_C(x)$, normalized so that $|V(x_1 \oC x_{k+1})| \le |V(x_{k+1} \oC x_1)|$. -/
noncomputable def clockwiseAttach (hc : c.IsCycle) (x : V) (k : ℕ)
    (j : Fin (cycleNeighbors c x).card) : V :=
  c.getVert (rawAttachEmb hc x (cycShiftFin j.pos (attachShift hc x k) j))

theorem clockwiseAttach_mem_cycleNeighbors (hc : c.IsCycle) (x : V) (k : ℕ)
    (j : Fin (cycleNeighbors c x).card) :
    clockwiseAttach hc x k j ∈ cycleNeighbors c x :=
  getVert_rawAttachEmb_mem hc x _

theorem clockwiseAttach_mem_support (hc : c.IsCycle) (x : V) (k : ℕ)
    (j : Fin (cycleNeighbors c x).card) :
    clockwiseAttach hc x k j ∈ c.support :=
  (mem_cycleNeighbors.mp (clockwiseAttach_mem_cycleNeighbors hc x k j)).1

theorem adj_clockwiseAttach (hc : c.IsCycle) (x : V) (k : ℕ)
    (j : Fin (cycleNeighbors c x).card) :
    G.Adj x (clockwiseAttach hc x k j) :=
  (mem_cycleNeighbors.mp (clockwiseAttach_mem_cycleNeighbors hc x k j)).2

theorem clockwiseAttach_injective (hc : c.IsCycle) (x : V) (k : ℕ) :
    Function.Injective (clockwiseAttach hc x k) := by
  intro i j hij
  have ht : 0 < (cycleNeighbors c x).card := i.pos
  have hemb : rawAttachEmb hc x (cycShiftFin ht (attachShift hc x k) i) =
      rawAttachEmb hc x (cycShiftFin ht (attachShift hc x k) j) :=
    hc.getVert_injOn' (Nat.le_sub_one_of_lt (rawAttachEmb_lt_length hc x _))
      (Nat.le_sub_one_of_lt (rawAttachEmb_lt_length hc x _)) hij
  exact (bijective_cycShiftFin ht (attachShift_lt hc x k ht)).1 ((rawAttachEmb hc x).injective hemb)

theorem mem_range_clockwiseAttach_iff (hc : c.IsCycle) (x : V) (k : ℕ) (z : V) :
    (∃ j, clockwiseAttach hc x k j = z) ↔ z ∈ cycleNeighbors c x := by
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ clockwiseAttach_mem_cycleNeighbors hc x k j, fun hz ↦ ?_⟩
  have ht : 0 < (cycleNeighbors c x).card := card_pos.mpr ⟨z, hz⟩
  have hz_c : z ∈ c.support := (mem_cycleNeighbors.mp hz).1
  have hmem_img : cycleIdx hc hz_c ∈ Set.range (rawAttachEmb hc x) := by
    rw [rawAttachEmb, Finset.range_orderEmbOfFin, mem_coe, rawAttachIdxSet, mem_image]
    exact ⟨⟨z, hz⟩, mem_attach _ _, rfl⟩
  obtain ⟨r, hr_eq⟩ := hmem_img
  obtain ⟨j, hj_sh⟩ := (bijective_cycShiftFin ht (attachShift_lt hc x k ht)).2 r
  refine ⟨j, ?_⟩
  change c.getVert (rawAttachEmb hc x (cycShiftFin ht (attachShift hc x k) j)) = z
  rw [hj_sh, hr_eq, getVert_cycleIdx]

private lemma cycleIdx_clockwiseAttach_eq (hc : c.IsCycle) (x : V) (k : ℕ)
    (j : Fin (cycleNeighbors c x).card) :
    cycleIdx hc (clockwiseAttach_mem_support hc x k j) =
      rawAttachEmb hc x (cycShiftFin j.pos (attachShift hc x k) j) :=
  cycleIdx_getVert hc (rawAttachEmb_lt_length hc x _)

/-- Clockwise step offset from $x_1 = \mathrm{clockwiseAttach}\,0$ to
$x_{r+1} = \mathrm{clockwiseAttach}\,r$ along $C$. -/
noncomputable def attachOffset (hc : c.IsCycle) (x : V) (k : ℕ)
    (r : Fin (cycleNeighbors c x).card) : ℕ :=
  cycDist c.length
    (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, r.pos⟩))
    (cycleIdx hc (clockwiseAttach_mem_support hc x k r))

@[simp]
theorem attachOffset_zero (hc : c.IsCycle) (x : V) (k : ℕ)
    (ht : 0 < (cycleNeighbors c x).card) :
    attachOffset hc x k ⟨0, ht⟩ = 0 :=
  cycDist_self (cycleIdx_lt hc _).le

theorem attachOffset_lt_length (hc : c.IsCycle) (x : V) (k : ℕ)
    (r : Fin (cycleNeighbors c x).card) :
    attachOffset hc x k r < c.length :=
  cycDist_lt (by have := hc.three_le_length; omega) _ _

theorem clockwiseAttach_eq_getVert_offset (hc : c.IsCycle) (x : V) (k : ℕ)
    (r : Fin (cycleNeighbors c x).card) :
    clockwiseAttach hc x k r =
      c.getVert ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, r.pos⟩) +
        attachOffset hc x k r) % c.length) := by
  rw [attachOffset, add_cycDist_mod (cycleIdx_lt hc _) (cycleIdx_lt hc _), getVert_cycleIdx]

theorem cycleSucc_clockwiseAttach_eq_getVert_offset (hc : c.IsCycle) (x : V) (k : ℕ)
    (r : Fin (cycleNeighbors c x).card) :
    c.cycleSucc (clockwiseAttach hc x k r) =
      c.getVert ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, r.pos⟩) +
        (attachOffset hc x k r + 1)) % c.length) := by
  conv_lhs => rw [clockwiseAttach_eq_getVert_offset hc x k r]
  rw [hc.cycleSucc_getVert_mod, Nat.add_assoc]

/-- The attachments `clockwiseAttach hc x k` appear in strict clockwise order along $\oC$. -/
theorem strictMono_attachOffset (hc : c.IsCycle) (x : V) (k : ℕ)
    {i j : Fin (cycleNeighbors c x).card} (hij : i < j) :
    attachOffset hc x k i < attachOffset hc x k j := by
  have ht : 0 < (cycleNeighbors c x).card := i.pos
  have hij_val : i.val < j.val := hij
  let s := attachShift hc x k
  have hs_lt : s < (cycleNeighbors c x).card := attachShift_lt hc x k ht
  have h0_fin : cycShiftFin ht s ⟨0, ht⟩ = ⟨s, hs_lt⟩ :=
    Fin.ext (by simp [cycShiftFin, Nat.mod_eq_of_lt hs_lt])
  change cycDist c.length (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, ht⟩))
      (cycleIdx hc (clockwiseAttach_mem_support hc x k i)) <
    cycDist c.length (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, ht⟩))
      (cycleIdx hc (clockwiseAttach_mem_support hc x k j))
  rw [cycleIdx_clockwiseAttach_eq, cycleIdx_clockwiseAttach_eq, cycleIdx_clockwiseAttach_eq, h0_fin]
  have hs_L := rawAttachEmb_lt_length hc x ⟨s, hs_lt⟩
  have hsi_L := rawAttachEmb_lt_length hc x (cycShiftFin ht s i)
  have hsj_L := rawAttachEmb_lt_length hc x (cycShiftFin ht s j)
  by_cases hi_w : i.val + s < (cycleNeighbors c x).card <;>
    by_cases hj_w : j.val + s < (cycleNeighbors c x).card
  · have h1 : (⟨s, hs_lt⟩ : Fin (cycleNeighbors c x).card) ≤ cycShiftFin ht s i := by
      rw [Fin.le_def]; dsimp [cycShiftFin]; rw [Nat.mod_eq_of_lt hi_w]; omega
    have h2 : cycShiftFin ht s i < cycShiftFin ht s j := by
      rw [Fin.lt_def]; dsimp [cycShiftFin]
      rw [Nat.mod_eq_of_lt hi_w, Nat.mod_eq_of_lt hj_w]; omega
    have he1 := (rawAttachEmb hc x).monotone h1
    have he2 := (rawAttachEmb hc x).strictMono h2
    rw [cycDist_of_le he1 hsi_L, cycDist_of_le (he1.trans he2.le) hsj_L]; omega
  · have h1 : (⟨s, hs_lt⟩ : Fin (cycleNeighbors c x).card) ≤ cycShiftFin ht s i := by
      rw [Fin.le_def]; dsimp [cycShiftFin]; rw [Nat.mod_eq_of_lt hi_w]; omega
    have h2 : cycShiftFin ht s j < ⟨s, hs_lt⟩ := by
      rw [Fin.lt_def]; dsimp [cycShiftFin]
      rw [Nat.mod_eq_sub_mod (not_lt.mp hj_w), Nat.mod_eq_of_lt (by omega)]; omega
    have he1 := (rawAttachEmb hc x).monotone h1
    have he2 := (rawAttachEmb hc x).strictMono h2
    rw [cycDist_of_le he1 hsi_L, cycDist_of_gt he2 hs_L]; omega
  · omega
  · have h1 : cycShiftFin ht s i < cycShiftFin ht s j := by
      rw [Fin.lt_def]; dsimp [cycShiftFin]
      rw [Nat.mod_eq_sub_mod (not_lt.mp hi_w), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (not_lt.mp hj_w), Nat.mod_eq_of_lt (by omega)]
      omega
    have h2 : cycShiftFin ht s j < ⟨s, hs_lt⟩ := by
      rw [Fin.lt_def]; dsimp [cycShiftFin]
      rw [Nat.mod_eq_sub_mod (not_lt.mp hj_w), Nat.mod_eq_of_lt (by omega)]; omega
    have he1 := (rawAttachEmb hc x).strictMono h1
    have he2 := (rawAttachEmb hc x).strictMono h2
    rw [cycDist_of_gt (he1.trans he2) hs_L, cycDist_of_gt he2 hs_L]; omega

/-- Consecutive attachment offsets on a longest cycle satisfy
`attachOffset r₁ + 1 < attachOffset r₂` for `r₁ < r₂` and `attachOffset r + 1 < c.length` for
all `r`. -/
theorem attachOffset_add_one_lt_of_longest_cycle [Finite V] (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {k : ℕ} (hconn : G.IsVertexConnected (2 * k : ℕ))
    (hfree : IsInducedFree (p2UnionKP1 k) G) {x : V} (hx : x ∉ c.support) :
    (∀ ⦃r₁ r₂ : Fin (cycleNeighbors c x).card⦄, r₁ < r₂ →
      attachOffset hc x k r₁ + 1 < attachOffset hc x k r₂) ∧
      (∀ r : Fin (cycleNeighbors c x).card, attachOffset hc x k r + 1 < c.length) := by
  obtain ⟨-, hnonconsec, -, -⟩ := two_mul_le_card_cycleNeighbors hc hmax hconn hfree hx
  refine ⟨fun r₁ r₂ hlt ↦ ?_, fun r ↦ ?_⟩
  · have hlt_off := strictMono_attachOffset hc x k hlt
    by_contra hge
    have heq_off : attachOffset hc x k r₁ + 1 = attachOffset hc x k r₂ := by omega
    have hsucc_eq : c.cycleSucc (clockwiseAttach hc x k r₁) = clockwiseAttach hc x k r₂ := by
      rw [cycleSucc_clockwiseAttach_eq_getVert_offset hc x k r₁,
        clockwiseAttach_eq_getVert_offset hc x k r₂, heq_off]
    exact hnonconsec _ (clockwiseAttach_mem_cycleNeighbors hc x k r₁)
      (hsucc_eq ▸ clockwiseAttach_mem_cycleNeighbors hc x k r₂)
  · have hr_lt := attachOffset_lt_length hc x k r
    by_contra hge
    have heq_off : attachOffset hc x k r + 1 = c.length := by omega
    let i₀ := cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, r.pos⟩)
    have hi₀ : i₀ < c.length := cycleIdx_lt hc _
    have hsucc_eq : c.cycleSucc (clockwiseAttach hc x k r) = clockwiseAttach hc x k ⟨0, r.pos⟩ := by
      rw [cycleSucc_clockwiseAttach_eq_getVert_offset hc x k r, heq_off, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi₀, getVert_cycleIdx]
    exact hnonconsec _ (clockwiseAttach_mem_cycleNeighbors hc x k r)
      (hsucc_eq ▸ clockwiseAttach_mem_cycleNeighbors hc x k ⟨0, r.pos⟩)

/-- When `1 ≤ k` and `2 * k ≤ (cycleNeighbors c x).card`, the clockwise attachment segment satisfies
$|V(x_1 \oC x_{k+1})| \le |V(x_{k+1} \oC x_1)|$. -/
theorem card_fwdSeg_clockwiseAttach_le_opp (hc : c.IsCycle) (x : V) {k : ℕ} (hk1 : 1 ≤ k)
    (ht_ge : 2 * k ≤ (cycleNeighbors c x).card) :
    (fwdSegFinset hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩)
      (clockwiseAttach_mem_support hc x k ⟨k, by omega⟩)).card ≤
    (fwdSegFinset hc (clockwiseAttach_mem_support hc x k ⟨k, by omega⟩)
      (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩)).card := by
  classical
  have ht : 0 < (cycleNeighbors c x).card := by omega
  have hk_lt : k < (cycleNeighbors c x).card := by omega
  let i0 : Fin (cycleNeighbors c x).card := ⟨0, ht⟩
  let ik : Fin (cycleNeighbors c x).card := ⟨k, hk_lt⟩
  let hu0 := c.getVert_mem_support (rawAttachEmb hc x i0)
  let huk := c.getVert_mem_support (rawAttachEmb hc x ik)
  rw [card_fwdSegFinset, card_fwdSegFinset, cycleIdx_clockwiseAttach_eq,
    cycleIdx_clockwiseAttach_eq]
  by_cases hle : (fwdSegFinset hc hu0 huk).card ≤ (fwdSegFinset hc huk hu0).card
  · have hs0 : attachShift hc x k = 0 := by simp [attachShift, hk1, ht_ge, i0, ik, hle]
    have hc0 : cycShiftFin ht (attachShift hc x k) i0 = i0 :=
      Fin.ext (by simp [cycShiftFin, hs0, i0, Nat.mod_eq_of_lt ht])
    have hck : cycShiftFin ht (attachShift hc x k) ik = ik :=
      Fin.ext (by simp [cycShiftFin, hs0, ik, Nat.mod_eq_of_lt hk_lt])
    rw [hc0, hck]
    rw [card_fwdSegFinset, card_fwdSegFinset,
      cycleIdx_getVert hc (rawAttachEmb_lt_length hc x i0),
      cycleIdx_getVert hc (rawAttachEmb_lt_length hc x ik)] at hle
    exact hle
  · have hs_eq : attachShift hc x k = (cycleNeighbors c x).card - k := by
      simp [attachShift, hk1, ht_ge, i0, ik, hle]
    let is_fin : Fin (cycleNeighbors c x).card := ⟨(cycleNeighbors c x).card - k, by omega⟩
    have hc0 : cycShiftFin ht (attachShift hc x k) i0 = is_fin :=
      Fin.ext (by simp [cycShiftFin, hs_eq, i0, is_fin, Nat.mod_eq_of_lt is_fin.isLt])
    have hck : cycShiftFin ht (attachShift hc x k) ik = i0 :=
      Fin.ext (by
        simp [cycShiftFin, hs_eq, ik, i0,
          show k + ((cycleNeighbors c x).card - k) = (cycleNeighbors c x).card by omega])
    rw [hc0, hck]
    rw [card_fwdSegFinset, card_fwdSegFinset,
      cycleIdx_getVert hc (rawAttachEmb_lt_length hc x i0),
      cycleIdx_getVert hc (rawAttachEmb_lt_length hc x ik)] at hle
    have he0k : rawAttachEmb hc x i0 < rawAttachEmb hc x ik :=
      (rawAttachEmb hc x).strictMono (by rw [Fin.lt_def]; dsimp [i0, ik]; omega)
    have heks : rawAttachEmb hc x ik ≤ rawAttachEmb hc x is_fin :=
      (rawAttachEmb hc x).monotone (by rw [Fin.le_def]; dsimp [ik, is_fin]; omega)
    have hsL := rawAttachEmb_lt_length hc x is_fin
    have hkL := rawAttachEmb_lt_length hc x ik
    rw [cycDist_of_le he0k.le hkL, cycDist_of_gt he0k hkL] at hle
    rw [cycDist_of_gt (lt_of_lt_of_le he0k heks) hsL,
      cycDist_of_le (le_trans he0k.le heks) hsL]
    omega

/-- From `4 * n ≤ 5 * c.length` and the normalized clockwise attachment order,
$|V(x_{k+1} \oC x_1)| \ge \frac{2n}{5}$ and `c.length + 2 ≤ 2 * |V(x_{k+1} ⇀ x_1)|`. -/
theorem two_fifths_le_card_fwdSeg_clockwiseAttach [Fintype V] (hc : c.IsCycle) (x : V) {k : ℕ}
    (hk1 : 1 ≤ k) (ht_ge : 2 * k ≤ (cycleNeighbors c x).card)
    (hC_len : 4 * Fintype.card V ≤ 5 * c.length) :
    c.length + 2 ≤ 2 * (fwdSegFinset hc (clockwiseAttach_mem_support hc x k ⟨k, by omega⟩)
      (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩)).card ∧
    (2 : ℝ) * (Fintype.card V : ℝ) / 5 ≤
      ((fwdSegFinset hc (clockwiseAttach_mem_support hc x k ⟨k, by omega⟩)
        (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩)).card : ℝ) := by
  have hne : clockwiseAttach hc x k ⟨0, by omega⟩ ≠ clockwiseAttach hc x k ⟨k, by omega⟩ :=
    fun heq ↦ absurd (congrArg Fin.val (clockwiseAttach_injective hc x k heq)) (by dsimp; omega)
  have hsum := card_fwdSegFinset_add_opp hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩)
    (clockwiseAttach_mem_support hc x k ⟨k, by omega⟩) hne
  have hle := card_fwdSeg_clockwiseAttach_le_opp hc x hk1 ht_ge
  have h2 : c.length + 2 ≤
      2 * (fwdSegFinset hc (clockwiseAttach_mem_support hc x k ⟨k, by omega⟩)
        (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩)).card := by omega
  refine ⟨h2, ?_⟩
  have hr1 : (4 : ℝ) * (Fintype.card V : ℝ) ≤ (5 : ℝ) * (c.length : ℝ) := by exact_mod_cast hC_len
  have hr2 : (c.length : ℝ) + 2 ≤
      2 * ((fwdSegFinset hc (clockwiseAttach_mem_support hc x k ⟨k, by omega⟩)
        (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩)).card : ℝ) := by exact_mod_cast h2
  linarith

/-! ### 2. Cycle Subsets $Z = \{x_1^+, \dots, x_t^+\}$, $X = \{x_1^+, \dots, x_{k+1}^+\}$, and
$Y = \{y_2, y_4, \dots\}$ (`L229–235, L244`) -/

/-- Full attachment-successor set $Z = \{x_1^+, x_2^+, \dots, x_t^+\}$ of `cycleNeighbors c x`
along `c`. -/
noncomputable def succSetZ (c : G.Walk w₀ w₀) (x : V) : Finset V :=
  (cycleNeighbors c x).image c.cycleSucc

@[simp]
theorem mem_succSetZ (hc : c.IsCycle) {x z : V} :
    z ∈ succSetZ c x ↔ ∃ r : Fin (cycleNeighbors c x).card,
      c.cycleSucc (clockwiseAttach hc x 0 r) = z := by
  rw [succSetZ, mem_image]
  refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨_, clockwiseAttach_mem_cycleNeighbors hc x 0 r, hr⟩⟩
  obtain ⟨r, rfl⟩ := (mem_range_clockwiseAttach_iff hc x 0 w).mpr hw
  exact ⟨r, hwz⟩

theorem mem_succSetZ_iff_clockwiseAttach (hc : c.IsCycle) (x : V) (k : ℕ) {z : V} :
    z ∈ succSetZ c x ↔ ∃ r : Fin (cycleNeighbors c x).card,
      c.cycleSucc (clockwiseAttach hc x k r) = z := by
  rw [succSetZ, mem_image]
  refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨_, clockwiseAttach_mem_cycleNeighbors hc x k r, hr⟩⟩
  obtain ⟨r, rfl⟩ := (mem_range_clockwiseAttach_iff hc x k w).mpr hw
  exact ⟨r, hwz⟩

theorem card_succSetZ (hc : c.IsCycle) (x : V) :
    (succSetZ c x).card = (cycleNeighbors c x).card :=
  card_image_of_injective _ hc.cycleSucc_injective

theorem isIndepSet_succSetZ [Finite V] (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {k : ℕ} (hconn : G.IsVertexConnected (2 * k : ℕ))
    (hfree : IsInducedFree (p2UnionKP1 k) G) {x : V} (hx : x ∉ c.support) :
    G.IsIndepSet (succSetZ c x : Set V) :=
  (two_mul_le_card_cycleNeighbors hc hmax hconn hfree hx).2.2.1

/-- First $(k + 1)$ attachment successors $X = \{x_1^+, x_2^+, \dots, x_{k+1}^+\}$ in the
normalized clockwise order `clockwiseAttach hc x k`. -/
noncomputable def succSetX (hc : c.IsCycle) (x : V) (k : ℕ) : Finset V :=
  ((Finset.univ : Finset (Fin (cycleNeighbors c x).card)).filter (fun r ↦ r.val ≤ k)).image
    fun r ↦ c.cycleSucc (clockwiseAttach hc x k r)

@[simp]
theorem mem_succSetX (hc : c.IsCycle) {x : V} {k : ℕ} {z : V} :
    z ∈ succSetX hc x k ↔ ∃ r : Fin (cycleNeighbors c x).card,
      r.val ≤ k ∧ c.cycleSucc (clockwiseAttach hc x k r) = z := by
  simp [succSetX]

theorem succSetX_subset_succSetZ (hc : c.IsCycle) (x : V) (k : ℕ) :
    succSetX hc x k ⊆ succSetZ c x := by
  intro z hz
  obtain ⟨r, -, rfl⟩ := (mem_succSetX hc).mp hz
  exact (mem_succSetZ_iff_clockwiseAttach hc x k).mpr ⟨r, rfl⟩

theorem card_succSetX (hc : c.IsCycle) (x : V) {k : ℕ} (hk : k < (cycleNeighbors c x).card) :
    (succSetX hc x k).card = k + 1 := by
  have hinj : Function.Injective (fun r ↦ c.cycleSucc (clockwiseAttach hc x k r)) :=
    hc.cycleSucc_injective.comp (clockwiseAttach_injective hc x k)
  rw [succSetX, card_image_of_injective _ hinj]
  let emb : Fin (k + 1) ↪ Fin (cycleNeighbors c x).card :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)⟩
  have heq : (Finset.univ : Finset (Fin (cycleNeighbors c x).card)).filter (fun r ↦ r.val ≤ k) =
      Finset.univ.map emb := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_map, emb]
    exact ⟨fun hr ↦ ⟨⟨r.val, by omega⟩, rfl⟩,
      fun ⟨i, hi⟩ ↦ by subst hi; exact Nat.le_of_lt_succ i.isLt⟩
  rw [heq, card_map, card_fin]

/-- Internal vertex count $h$ strictly between $x_{k+1}^+$ and $x_1$ along
$x_{k+1} \oC x_1 = x_{k+1} x_{k+1}^+ y_1 \dots y_h x_1$. -/
noncomputable def internalLenH (hc : c.IsCycle) (x : V) (k : ℕ) : ℕ :=
  if hk : k < (cycleNeighbors c x).card then
    cycDist c.length
      (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk⟩))
      (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩)) - 2
  else 0

/-- The $j$-th internal vertex $y_j$ (`1`-indexed for $1 \le j \le h$) along
$x_{k+1} \oC x_1 = x_{k+1} x_{k+1}^+ y_1 \dots y_h x_1$. -/
noncomputable def internalVertY (hc : c.IsCycle) (x : V) (k j : ℕ) : V :=
  if hk : k < (cycleNeighbors c x).card then
    c.getVert ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk⟩) + (j + 1)) % c.length)
  else w₀

/-- Even-indexed internal vertex subset $Y = \{y_2, y_4, \dots, y_{2 \lfloor h / 2 \rfloor}\}$
along $x_{k+1} \oC x_1$. -/
noncomputable def evenSetY (hc : c.IsCycle) (x : V) (k : ℕ) : Finset V :=
  (Finset.range (internalLenH hc x k / 2)).image fun r ↦ internalVertY hc x k (2 * (r + 1))

@[simp]
theorem mem_evenSetY (hc : c.IsCycle) {x : V} {k : ℕ} {z : V} :
    z ∈ evenSetY hc x k ↔
      ∃ r < internalLenH hc x k / 2, internalVertY hc x k (2 * (r + 1)) = z := by
  simp [evenSetY]

/-- Coordinate formula for `internalLenH` and `internalVertY` from the base index of $x_1$:
`attachOffset k + internalLenH + 2 = c.length` and
`internalVertY j = c.getVert ((idx x_1 + (attachOffset k + 1 + j)) % c.length)`. -/
theorem internalLenH_and_vertY_offset [Finite V] (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {k : ℕ} (hk1 : 1 ≤ k) (hconn : G.IsVertexConnected (2 * k : ℕ))
    (hfree : IsInducedFree (p2UnionKP1 k) G) {x : V} (hx : x ∉ c.support) :
    let ht_ge := (two_mul_le_card_cycleNeighbors hc hmax hconn hfree hx).1
    let hk_lt : k < (cycleNeighbors c x).card := by omega
    attachOffset hc x k ⟨k, hk_lt⟩ + (internalLenH hc x k + 2) = c.length ∧
      (∀ j : ℕ, internalVertY hc x k j =
        c.getVert ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩) +
          (attachOffset hc x k ⟨k, hk_lt⟩ + 1 + j)) % c.length)) := by
  intro ht_ge hk_lt
  obtain ⟨hstep_lt, hlast_lt⟩ := attachOffset_add_one_lt_of_longest_cycle hc hmax hconn hfree hx
  have hdk_pos : 0 < attachOffset hc x k ⟨k, hk_lt⟩ := by
    have := hstep_lt (show (⟨0, by omega⟩ : Fin (cycleNeighbors c x).card) < ⟨k, hk_lt⟩ by
      rw [Fin.lt_def]; dsimp; omega)
    rw [attachOffset_zero] at this; omega
  have hdk_lt_pred : attachOffset hc x k ⟨k, hk_lt⟩ + 1 < c.length := hlast_lt ⟨k, hk_lt⟩
  have hne_idx : cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩) ≠
      cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk_lt⟩) := fun heq ↦ by
    have hv := (cycleIdx_eq_iff hc _ _).mp heq
    exact absurd (congrArg Fin.val (clockwiseAttach_injective hc x k hv)) (by dsimp; omega)
  have hsum : attachOffset hc x k ⟨k, hk_lt⟩ +
      cycDist c.length (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk_lt⟩))
        (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩)) = c.length :=
    cycDist_add_cycDist_opp (cycleIdx_lt hc _) (cycleIdx_lt hc _) hne_idx
  have hh_def : internalLenH hc x k =
      cycDist c.length (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk_lt⟩))
        (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩)) - 2 := by
    simp [internalLenH, hk_lt]
  generalize cycDist c.length (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk_lt⟩))
    (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩)) = D at hsum hh_def
  refine ⟨by omega, fun j ↦ ?_⟩
  have hy_def : internalVertY hc x k j =
      c.getVert ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk_lt⟩) + (j + 1)) %
        c.length) := by
    simp [internalVertY, hk_lt]
  rw [hy_def]
  have hik_mod : (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩) +
      attachOffset hc x k ⟨k, hk_lt⟩) % c.length =
      cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk_lt⟩) :=
    add_cycDist_mod (cycleIdx_lt hc _) (cycleIdx_lt hc _)
  rw [← hik_mod, Nat.mod_add_mod,
    show cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩) +
        attachOffset hc x k ⟨k, hk_lt⟩ + (j + 1) =
      cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩) +
        (attachOffset hc x k ⟨k, hk_lt⟩ + 1 + j) by omega]

/-- Cycle-edge adjacencies $x_{k+1}^+ y_1 \in E(G)$ and $y_j y_{j+1} \in E(G)$, together with the
cyclic successor relation `c.cycleSucc (internalVertY j) = internalVertY (j + 1)`. -/
theorem adj_and_cycleSucc_internalVertY (hc : c.IsCycle) (x : V) {k : ℕ}
    (hk : k < (cycleNeighbors c x).card) :
    G.Adj (internalVertY hc x k 1) (c.cycleSucc (clockwiseAttach hc x k ⟨k, hk⟩)) ∧
      (∀ j, c.cycleSucc (internalVertY hc x k j) = internalVertY hc x k (j + 1)) ∧
      (∀ j, G.Adj (internalVertY hc x k j) (internalVertY hc x k (j + 1))) := by
  have h1 : internalVertY hc x k 1 =
      c.getVert ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk⟩) + 2) % c.length) := by
    simp [internalVertY, hk]
  have hsucc_xk : c.cycleSucc (clockwiseAttach hc x k ⟨k, hk⟩) =
      c.getVert ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk⟩) + 1) % c.length) := by
    conv_lhs => rw [← getVert_cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk⟩)]
    exact hc.cycleSucc_getVert (cycleIdx_lt hc _)
  refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [h1, hsucc_xk, show cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk⟩) + 2 =
      (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk⟩) + 1) + 1 by omega]
    exact (hc.adj_getVert_mod _).symm
  · simp only [internalVertY, hk, ↓reduceDIte]
    rw [hc.cycleSucc_getVert_mod, Nat.add_assoc]
  · simp only [internalVertY, hk, ↓reduceDIte]
    rw [show cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk⟩) + (j + 1 + 1) =
      (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk⟩) + (j + 1)) + 1 by omega]
    exact hc.adj_getVert_mod _

/-- Cardinality of $Y$, disjointness $Y \cap X = \emptyset$, and upper bound
`c.length ≤ 2 * (internalLenH + 2)` from the normalized clockwise arc inequality. -/
theorem card_evenSetY_and_disjoint_succSetX [Finite V] (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {k : ℕ} (hk1 : 1 ≤ k) (hconn : G.IsVertexConnected (2 * k : ℕ))
    (hfree : IsInducedFree (p2UnionKP1 k) G) {x : V} (hx : x ∉ c.support) :
    (evenSetY hc x k).card = internalLenH hc x k / 2 ∧
      (∀ j, 1 ≤ j → j ≤ internalLenH hc x k → internalVertY hc x k j ∉ succSetX hc x k) ∧
      Disjoint (evenSetY hc x k) (succSetX hc x k) ∧
      c.length ≤ 2 * (internalLenH hc x k + 2) := by
  have hlen := hc.three_le_length
  have ht_ge := (two_mul_le_card_cycleNeighbors hc hmax hconn hfree hx).1
  have hk_lt : k < (cycleNeighbors c x).card := by omega
  obtain ⟨hsum_h, hvert_eq⟩ := internalLenH_and_vertY_offset hc hmax hk1 hconn hfree hx
  have hmod_le : ∀ m, m % c.length ≤ c.length - 1 :=
    fun m ↦ Nat.le_pred_of_lt (Nat.mod_lt m (by omega))
  have hnot_mem : ∀ j, 1 ≤ j → j ≤ internalLenH hc x k →
      internalVertY hc x k j ∉ succSetX hc x k := by
    intro j hj1 hjh hmem
    obtain ⟨r, hrk, hr_eq⟩ := (mem_succSetX hc).mp hmem
    rw [hvert_eq j, cycleSucc_clockwiseAttach_eq_getVert_offset] at hr_eq
    have hr_off_le : attachOffset hc x k r ≤ attachOffset hc x k ⟨k, hk_lt⟩ := by
      rcases lt_or_eq_of_le hrk with hlt | heq
      · exact (strictMono_attachOffset hc x k (by rw [Fin.lt_def]; exact hlt)).le
      · have hfin : r = ⟨k, hk_lt⟩ := Fin.ext heq
        rw [hfin]
    have hmod := hc.getVert_injOn' (hmod_le _) (hmod_le _) hr_eq
    have hdvd : c.length ∣
        ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩) +
          (attachOffset hc x k ⟨k, hk_lt⟩ + 1 + j)) -
         (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩) +
          (attachOffset hc x k r + 1))) :=
      (Nat.modEq_iff_dvd' (by omega)).mp hmod
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hcard_Y : (evenSetY hc x k).card = internalLenH hc x k / 2 := by
    rw [evenSetY, card_image_of_injOn, card_range]
    intro r₁ hr₁ r₂ hr₂ heq
    rw [mem_coe, mem_range] at hr₁ hr₂
    dsimp only at heq
    rw [hvert_eq, hvert_eq] at heq
    have hmod := hc.getVert_injOn' (hmod_le _) (hmod_le _) heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : c.length ∣
          ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩) +
            (attachOffset hc x k ⟨k, hk_lt⟩ + 1 + 2 * (r₂ + 1))) -
           (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩) +
            (attachOffset hc x k ⟨k, hk_lt⟩ + 1 + 2 * (r₁ + 1)))) :=
        (Nat.modEq_iff_dvd' (by omega)).mp hmod
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · have hdvd : c.length ∣
          ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩) +
            (attachOffset hc x k ⟨k, hk_lt⟩ + 1 + 2 * (r₁ + 1))) -
           (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩) +
            (attachOffset hc x k ⟨k, hk_lt⟩ + 1 + 2 * (r₂ + 1)))) :=
        (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hdisj : Disjoint (evenSetY hc x k) (succSetX hc x k) :=
    disjoint_left.mpr fun z hzY hzX ↦ by
      obtain ⟨r, hr, rfl⟩ := (mem_evenSetY hc).mp hzY
      exact hnot_mem (2 * (r + 1)) (by omega) (by omega) hzX
  have hle_opp := card_fwdSeg_clockwiseAttach_le_opp hc x hk1 ht_ge
  have hne : clockwiseAttach hc x k ⟨0, by omega⟩ ≠ clockwiseAttach hc x k ⟨k, hk_lt⟩ :=
    fun heq ↦ absurd (congrArg Fin.val (clockwiseAttach_injective hc x k heq)) (by dsimp; omega)
  have hsum := card_fwdSegFinset_add_opp hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩)
    (clockwiseAttach_mem_support hc x k ⟨k, hk_lt⟩) hne
  let D := cycDist c.length (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨k, hk_lt⟩))
    (cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩))
  have hcard_right : (fwdSegFinset hc (clockwiseAttach_mem_support hc x k ⟨k, hk_lt⟩)
      (clockwiseAttach_mem_support hc x k ⟨0, by omega⟩)).card = internalLenH hc x k + 3 := by
    rw [card_fwdSegFinset]
    have hsum_dist : attachOffset hc x k ⟨k, hk_lt⟩ + D = c.length :=
      cycDist_add_cycDist_opp (cycleIdx_lt hc _) (cycleIdx_lt hc _)
        (mt (cycleIdx_eq_iff hc _ _).mp hne)
    change D + 1 = internalLenH hc x k + 3
    omega
  exact ⟨hcard_Y, hnot_mem, hdisj, by omega⟩

end ClockwiseAttachment

end Papers.arxiv_2202_06192
