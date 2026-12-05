module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milad Abolpour, MohammadJavad Salehi, and Antti Tölli, "Coded Caching and Spatial Multiplexing
Gain Trade-off in Dynamic MISO Networks", arXiv:2203.12295 (v1),
https://arxiv.org/abs/2203.12295. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Function
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Virtual RED Cyclic Schedule and Profile Appearance Counts

This module formalizes the virtual network user-index sets (profile schedules)
$\bar{\mathbf{k}}_j^r$ and Lemma 1 of Abolpour, Salehi, and Tölli (`arXiv:2203.12295v1`),
establishing that in the virtual reduced-subpacketization (RED) cyclic delivery scheme with $P$
caching profiles and virtual coded caching gain $\bar{t}$, each virtual user $p \in [P]$ appears
$(P - \bar{t})$ times at every slot $m$ across the $P(P - \bar{t})$ virtual transmissions
$(r, j) \in [P] \times [P - \bar{t}]$.

## Main declarations

* `Papers.arxiv_2203_12295.virtualUserIndex`: 0-indexed virtual user (profile) served at
  round `r`, transmission `j`, and slot `m` in the cyclic RED schedule.
* `Papers.arxiv_2203_12295.virtualUserFin`: `Fin P`-valued virtual user served at round
  `r : Fin P`, transmission `j : Fin (P - tBar)`, and slot `m : ℕ`.
* `Papers.arxiv_2203_12295.virtualUserOffset`: base slot offset at round `0`, so that
  `virtualUserIndex P tBar r j m = (r + virtualUserOffset P tBar j m) % P`.
* `Papers.arxiv_2203_12295.virtualUserIndex_succ_round`: cyclic round-shift identity
  $\bar{\mathbf{k}}_j^{r+1} = (\bar{\mathbf{k}}_j^r + 1) \bmod P$.
* `Papers.arxiv_2203_12295.virtualUserFin_injective_of_le`: distinctness of the
  $\bar{t} + \bar{\alpha}$ virtual users served within a single virtual transmission vector when
  $\bar{t} < P$ and $\bar{t} + \bar{\alpha} \le P$.
* `Papers.arxiv_2203_12295.card_rounds_virtualUserFin_eq_one`: for any fixed transmission
  index `j` and slot `m`, each virtual user `p : Fin P` appears in exactly one round `r : Fin P`.
* `card_virtualUserFin_eq_sub`: Lemma 1, showing that each virtual user `p : Fin P` appears $(P
  - \bar{t})$
  times at slot `m` across all pairs `(r, j) : Fin P × Fin (P - tBar)`.
* `Papers.arxiv_2203_12295.sum_card_virtualUserFin_eq`: total number of appearances of a
  virtual user `p` across all $\bar{t} + \bar{\alpha}$ slots equals
  $(P - \bar{t})(\bar{t} + \bar{\alpha})$.
* `Papers.arxiv_2203_12295.literalInnerModVirtualUserIndex`: literal evaluation of the
  unnumbered display in the proof of Lemma 1 where the round shift is written inside
  $\bmod (P - \bar{t})$, together with `literalInnerModVirtualUserIndex_ge_tBar` and
  `card_literalInnerMod_example1_zero_ne`.

## Source correspondence

* Virtual network RED user-index sets $\bar{\mathbf{k}}_j^r$ and Example 1
  (, `SysModel.tex` lines 76–83 and 202–228):
  `virtualUserIndex`, `virtualUserFin`, `virtualUserFin_injective_of_le`,
  `virtualUserIndex_example1_first`.
* Lemma 1 (, `DoFAnalysis.tex` lines 10–26):
  `virtualUserOffset`, `virtualUserIndex_eq_add_offset`, `virtualUserIndex_succ_round`,
  `virtualUserIndex_add_round`, `card_rounds_virtualUserFin_eq_one`,
  `card_virtualUserFin_eq_sub`, `card_virtualUserFin_slot_eq_sub`,
  `sum_card_virtualUserFin_init_eq`, `sum_card_virtualUserFin_eq`.

## Formalization Notes

* In the unnumbered displayed formula in the proof of Lemma 1 (`DoFAnalysis.tex` lines 18–24), the
  last $\bar{\alpha}$ entries of $\bar{\mathbf{k}}_j^r$ are printed with the round index $r$ inside
  the inner $\bmod (P - \bar{t})$ operation rather than shifted outside by $r \bmod P$. Under that
  literal inner-modulus parenthesization (`literalInnerModVirtualUserIndex`), every entry at slot
  $m \ge \bar{t}$ satisfies $\bar{t} \le \text{entry} < P$ whenever $\bar{t} < P$
  (`literalInnerModVirtualUserIndex_ge_tBar`), so profiles $p < \bar{t}$ never appear in the last
  $\bar{\alpha}$ slots (`card_literalInnerMod_example1_zero_ne`). The proof prose immediately
  following the display (`DoFAnalysis.tex` line 25) explicitly states and uses the outer cyclic
  round-shift relation $\bar{\mathbf{k}}_j^{p+1} = (\bar{\mathbf{k}}_j^p + 1) \bmod P$, which is
  formalized by `virtualUserIndex` and `virtualUserIndex_succ_round`.
-/

@[expose] public section

namespace Papers.arxiv_2203_12295

/-! ### Virtual user index schedule and cyclic round shift -/

/-- The 0-indexed virtual user (caching profile) index at round `r`, transmission `j`, and slot `m`
in the virtual network RED delivery schedule with `P` profiles and virtual coded caching gain
`tBar`. The first `tBar` slots are `(r + m) % P`, and slots `m ≥ tBar` cycle through the remaining
`P - tBar` offsets via `(r + tBar + (m - tBar + j) % (P - tBar)) % P`. -/
def virtualUserIndex (P tBar r j m : ℕ) : ℕ :=
  if m < tBar then
    (r + m) % P
  else
    (r + tBar + (m - tBar + j) % (P - tBar)) % P

theorem virtualUserIndex_def (P tBar r j m : ℕ) :
    virtualUserIndex P tBar r j m =
      if m < tBar then
        (r + m) % P
      else
        (r + tBar + (m - tBar + j) % (P - tBar)) % P :=
  rfl

theorem virtualUserIndex_of_lt {P tBar r j m : ℕ} (hm : m < tBar) :
    virtualUserIndex P tBar r j m = (r + m) % P := by
  simp [virtualUserIndex_def, hm]

theorem virtualUserIndex_of_ge {P tBar r j m : ℕ} (hm : tBar ≤ m) :
    virtualUserIndex P tBar r j m = (r + tBar + (m - tBar + j) % (P - tBar)) % P := by
  simp [virtualUserIndex_def, Nat.not_lt.mpr hm]

/-- Every virtual user index is strictly less than `P` when `0 < P`. -/
theorem virtualUserIndex_lt {P tBar r j m : ℕ} (hP : 0 < P) :
    virtualUserIndex P tBar r j m < P := by
  rw [virtualUserIndex_def]
  split_ifs <;> exact Nat.mod_lt _ hP

/-- The `Fin P`-valued virtual user (caching profile) served at round `r : Fin P`, transmission
`j : Fin (P - tBar)`, and slot `m : ℕ`. -/
def virtualUserFin {P : ℕ} (tBar : ℕ) [NeZero P] (r : Fin P) (j : Fin (P - tBar))
    (m : ℕ) : Fin P :=
  ⟨virtualUserIndex P tBar r.val j.val m,
    virtualUserIndex_lt (Nat.pos_of_neZero P)⟩

theorem virtualUserFin_def {P : ℕ} (tBar : ℕ) [NeZero P] (r : Fin P) (j : Fin (P - tBar))
    (m : ℕ) :
    virtualUserFin tBar r j m =
      ⟨virtualUserIndex P tBar r.val j.val m,
        virtualUserIndex_lt (Nat.pos_of_neZero P)⟩ :=
  rfl

@[simp, grind =]
theorem val_virtualUserFin {P : ℕ} (tBar : ℕ) [NeZero P] (r : Fin P) (j : Fin (P - tBar))
    (m : ℕ) :
    (virtualUserFin tBar r j m).val = virtualUserIndex P tBar r.val j.val m :=
  rfl

/-- Base slot offset at round `0` for transmission `j` and slot `m`, so that round `r` is obtained
by adding `r` modulo `P`. -/
def virtualUserOffset (P tBar j m : ℕ) : ℕ :=
  if m < tBar then m else tBar + (m - tBar + j) % (P - tBar)

theorem virtualUserOffset_def (P tBar j m : ℕ) :
    virtualUserOffset P tBar j m =
      if m < tBar then m else tBar + (m - tBar + j) % (P - tBar) :=
  rfl

theorem virtualUserOffset_of_lt {P tBar j m : ℕ} (hm : m < tBar) :
    virtualUserOffset P tBar j m = m := by
  simp [virtualUserOffset_def, hm]

theorem virtualUserOffset_of_ge {P tBar j m : ℕ} (hm : tBar ≤ m) :
    virtualUserOffset P tBar j m = tBar + (m - tBar + j) % (P - tBar) := by
  simp [virtualUserOffset_def, Nat.not_lt.mpr hm]

/-- When `tBar < P`, the base slot offset is strictly less than `P`. -/
theorem virtualUserOffset_lt {P tBar j m : ℕ} (ht : tBar < P) :
    virtualUserOffset P tBar j m < P := by
  rw [virtualUserOffset_def]
  split_ifs with hm
  · exact Nat.lt_trans hm ht
  · have hsub : 0 < P - tBar := Nat.sub_pos_of_lt ht
    have hmod : (m - tBar + j) % (P - tBar) < P - tBar := Nat.mod_lt _ hsub
    omega

/-- The virtual user index at round `r` is the cyclic shift by `r` modulo `P` of the base offset
`virtualUserOffset P tBar j m`. -/
theorem virtualUserIndex_eq_add_offset (P tBar r j m : ℕ) :
    virtualUserIndex P tBar r j m = (r + virtualUserOffset P tBar j m) % P := by
  rw [virtualUserIndex_def, virtualUserOffset_def]
  split_ifs
  · rfl
  · rw [Nat.add_assoc]

/-- Cyclic round-shift property $\bar{\mathbf{k}}_j^{r+1} = (\bar{\mathbf{k}}_j^r + 1) \bmod P$:
advancing the round index by `1` increments every entry of the virtual user index vector by `1`
modulo `P`. -/
theorem virtualUserIndex_succ_round (P tBar r j m : ℕ) :
    virtualUserIndex P tBar (r + 1) j m = (virtualUserIndex P tBar r j m + 1) % P := by
  rw [virtualUserIndex_eq_add_offset, virtualUserIndex_eq_add_offset]
  rw [Nat.add_right_comm r 1 (virtualUserOffset P tBar j m), Nat.mod_add_mod]

/-- Advancing the round index by `d` shifts every entry of the virtual user index vector by `d`
modulo `P`. -/
theorem virtualUserIndex_add_round (P tBar r d j m : ℕ) :
    virtualUserIndex P tBar (r + d) j m = (virtualUserIndex P tBar r j m + d) % P := by
  rw [virtualUserIndex_eq_add_offset, virtualUserIndex_eq_add_offset]
  rw [Nat.add_right_comm r d (virtualUserOffset P tBar j m), Nat.mod_add_mod]

/-! ### Modular arithmetic helpers for injectivity and round uniqueness -/

private lemma mod_eq_if_of_lt_two_mul {x P : ℕ} (hx : x < 2 * P) :
    x % P = if x < P then x else x - P := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hge : P ≤ x := Nat.le_of_not_lt hlt
    have hsub : x - P < P := by omega
    calc
      x % P = (x - P + P) % P := by rw [Nat.sub_add_cancel hge]
      _ = (x - P) % P := Nat.add_mod_right (x - P) P
      _ = x - P := Nat.mod_eq_of_lt hsub

private lemma add_mod_eq_iff_of_lt {P a b c : ℕ} (ha : a < P) (hb : b < P) (hc : c < P) :
    (a + b) % P = c ↔ a = (c + P - b) % P := by
  rw [mod_eq_if_of_lt_two_mul (by omega), mod_eq_if_of_lt_two_mul (by omega)]
  split_ifs <;> omega

private lemma eq_of_add_left_mod_eq {N c x y : ℕ} (hx : x < N) (hy : y < N)
    (h : (c + x) % N = (c + y) % N) : x = y := by
  have hN : 0 < N := Nat.zero_lt_of_lt hx
  have hc : c % N < N := Nat.mod_lt c hN
  have hx' : (x + c % N) % N = (c + x) % N := by
    rw [Nat.add_comm x (c % N), Nat.mod_add_mod]
  have hy' : (y + c % N) % N = (c + y) % N := by
    rw [Nat.add_comm y (c % N), Nat.mod_add_mod]
  have hxy : (x + c % N) % N = (y + c % N) % N := by rw [hx', hy', h]
  have hlt : (y + c % N) % N < N := Nat.mod_lt _ hN
  have h1 : x = ((y + c % N) % N + N - c % N) % N :=
    (add_mod_eq_iff_of_lt hx hc hlt).mp hxy
  have h2 : y = ((y + c % N) % N + N - c % N) % N :=
    (add_mod_eq_iff_of_lt hy hc hlt).mp rfl
  exact h1.trans h2.symm

/-- Within any single virtual transmission `(r, j)`, the first `tBar + αBar` slots serve pairwise
distinct virtual users whenever `tBar < P` and `tBar + αBar ≤ P`. -/
theorem virtualUserFin_injective_of_le {P tBar αBar : ℕ} [NeZero P]
    (ht : tBar < P) (hα : tBar + αBar ≤ P) (r : Fin P) (j : Fin (P - tBar)) :
    Set.InjOn (virtualUserFin tBar r j) (Set.Iio (tBar + αBar)) := by
  intro m₁ hm₁ m₂ hm₂ hEq
  rw [Set.mem_Iio] at hm₁ hm₂
  have hval : virtualUserIndex P tBar r.val j.val m₁ =
      virtualUserIndex P tBar r.val j.val m₂ :=
    congrArg Fin.val hEq
  rw [virtualUserIndex_eq_add_offset, virtualUserIndex_eq_add_offset] at hval
  have hoff : virtualUserOffset P tBar j.val m₁ = virtualUserOffset P tBar j.val m₂ :=
    eq_of_add_left_mod_eq (virtualUserOffset_lt ht) (virtualUserOffset_lt ht) hval
  rw [virtualUserOffset_def, virtualUserOffset_def] at hoff
  split_ifs at hoff with h₁ h₂ h₂
  · exact hoff
  · omega
  · omega
  · have hm₁' : m₁ - tBar < P - tBar := by omega
    have hm₂' : m₂ - tBar < P - tBar := by omega
    have hmod : (j.val + (m₁ - tBar)) % (P - tBar) = (j.val + (m₂ - tBar)) % (P - tBar) := by
      rw [Nat.add_comm j.val (m₁ - tBar), Nat.add_comm j.val (m₂ - tBar)]
      omega
    have hsub := eq_of_add_left_mod_eq hm₁' hm₂' hmod
    omega

/-! ### Lemma 1: Uniform virtual user appearance counts -/

/-- For any fixed transmission index `j : Fin (P - tBar)` and slot `m : ℕ`, as the round index
`r` ranges over `Fin P`, each virtual user `p : Fin P` appears at slot `m` in **exactly one**
round. -/
theorem card_rounds_virtualUserFin_eq_one {P : ℕ} (tBar : ℕ) [NeZero P]
    (j : Fin (P - tBar)) (m : ℕ) (p : Fin P) :
    ((Finset.univ : Finset (Fin P)).filter
      (fun r ↦ virtualUserFin tBar r j m = p)).card = 1 := by
  have hP : 0 < P := Nat.pos_of_neZero P
  let o := virtualUserOffset P tBar j.val m
  let r₀ : Fin P := ⟨(p.val + P - o % P) % P, Nat.mod_lt _ hP⟩
  suffices hfilter :
      (Finset.univ : Finset (Fin P)).filter (fun r ↦ virtualUserFin tBar r j m = p) = {r₀} by
    rw [hfilter, Finset.card_singleton]
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
    val_virtualUserFin, virtualUserIndex_eq_add_offset]
  have hmod : (r.val + o) % P = (r.val + o % P) % P := (Nat.add_mod_mod r.val o P).symm
  rw [hmod]
  exact add_mod_eq_iff_of_lt r.isLt (Nat.mod_lt o hP) p.isLt

/-- **Lemma 1** ( of `arXiv:2203.12295v1`): Each virtual user
`p : Fin P` appears `(P - tBar)` times as the `m`-th element across all virtual user index vectors
`(r, j) ∈ Fin P × Fin (P - tBar)`. -/
theorem card_virtualUserFin_eq_sub {P : ℕ} (tBar : ℕ) [NeZero P]
    (m : ℕ) (p : Fin P) :
    ((Finset.univ : Finset (Fin P × Fin (P - tBar))).filter
      (fun rj ↦ virtualUserFin tBar rj.1 rj.2 m = p)).card = P - tBar := by
  have huniv :
      (Finset.univ : Finset (Fin P × Fin (P - tBar))) =
        (Finset.univ : Finset (Fin P)) ×ˢ (Finset.univ : Finset (Fin (P - tBar))) :=
    rfl
  rw [huniv, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
  have hinner :
      ∀ j : Fin (P - tBar),
        (∑ x ∈ (Finset.univ : Finset (Fin P)),
          if virtualUserFin tBar x j m = p then 1 else 0) = 1 := by
    intro j
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    exact card_rounds_virtualUserFin_eq_one tBar j m p
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_one (P - tBar)

/-- Fin-indexed slot formulation of Lemma 1: for every slot `m : Fin (tBar + αBar)` and every
virtual user `p : Fin P`, `p` appears `(P - tBar)` times at slot `m` across all `(r, j)`. -/
theorem card_virtualUserFin_slot_eq_sub {P tBar αBar : ℕ} [NeZero P]
    (m : Fin (tBar + αBar)) (p : Fin P) :
    ((Finset.univ : Finset (Fin P × Fin (P - tBar))).filter
      (fun rj ↦ virtualUserFin tBar rj.1 rj.2 m.val = p)).card = P - tBar :=
  card_virtualUserFin_eq_sub tBar m.val p

/-- Total number of appearances of a virtual user `p : Fin P` across the first `tBar + αBar - 1`
full-elevation slots of all virtual user index vectors equals `(P - tBar) * (tBar + αBar - 1)`. -/
theorem sum_card_virtualUserFin_init_eq {P tBar αBar : ℕ} [NeZero P] (p : Fin P) :
    ∑ m ∈ Finset.range (tBar + αBar - 1),
      ((Finset.univ : Finset (Fin P × Fin (P - tBar))).filter
        (fun rj ↦ virtualUserFin tBar rj.1 rj.2 m = p)).card =
      (P - tBar) * (tBar + αBar - 1) := by
  simp only [card_virtualUserFin_eq_sub, Finset.sum_const, Finset.card_range]
  exact Nat.mul_comm _ _

/-- Total number of appearances of a virtual user `p : Fin P` across all `tBar + αBar` slots of all
virtual user index vectors equals `(P - tBar) * (tBar + αBar)`. -/
theorem sum_card_virtualUserFin_eq {P tBar αBar : ℕ} [NeZero P] (p : Fin P) :
    ∑ m ∈ Finset.range (tBar + αBar),
      ((Finset.univ : Finset (Fin P × Fin (P - tBar))).filter
        (fun rj ↦ virtualUserFin tBar rj.1 rj.2 m = p)).card =
      (P - tBar) * (tBar + αBar) := by
  simp only [card_virtualUserFin_eq_sub, Finset.sum_const, Finset.card_range]
  exact Nat.mul_comm _ _

/-- Verification of Example 1 (, `SysModel.tex` line 215): for
$P = 3$, $\bar{t} = 1$, $\bar{\alpha} = 2$, round $r = 0$, and transmission $j = 0$, the 0-indexed
virtual user index vector across slots $[0, 1, 2]$ is $[0, 1, 2]$ (corresponding to
$\bar{\mathbf{k}}_1^1 = [\bar{1}, \bar{2}, \bar{3}]$ in 1-indexed notation). -/
theorem virtualUserIndex_example1_first :
    List.map (virtualUserIndex 3 1 0 0) [0, 1, 2] = [0, 1, 2] :=
  rfl

/-! ### Formalization note: literal inner-modulus parenthesization in the proof of Lemma 1 -/

/-- Literal translation of the unnumbered display in the proof of Lemma 1 (`DoFAnalysis.tex`
lines 18–24), where the round index `r` is placed inside the `% (P - tBar)` reduction before
adding `tBar`. -/
def literalInnerModVirtualUserIndex (P tBar r j m : ℕ) : ℕ :=
  if m < tBar then
    (r + m) % P
  else
    (((r + (m - tBar) + j) % (P - tBar)) + tBar) % P

theorem literalInnerModVirtualUserIndex_def (P tBar r j m : ℕ) :
    literalInnerModVirtualUserIndex P tBar r j m =
      if m < tBar then
        (r + m) % P
      else
        (((r + (m - tBar) + j) % (P - tBar)) + tBar) % P :=
  rfl

theorem literalInnerModVirtualUserIndex_of_lt {P tBar r j m : ℕ} (hm : m < tBar) :
    literalInnerModVirtualUserIndex P tBar r j m = (r + m) % P := by
  simp [literalInnerModVirtualUserIndex_def, hm]

theorem literalInnerModVirtualUserIndex_of_ge {P tBar r j m : ℕ} (hm : tBar ≤ m) :
    literalInnerModVirtualUserIndex P tBar r j m =
      (((r + (m - tBar) + j) % (P - tBar)) + tBar) % P := by
  simp [literalInnerModVirtualUserIndex_def, Nat.not_lt.mpr hm]

/-- Under `literalInnerModVirtualUserIndex`, whenever `tBar < P` and `tBar ≤ m`, the inner modulus
`% (P - tBar)` produces a residue strictly less than `P - tBar`, so adding `tBar` yields a value in
`[tBar, P)` unchanged by `% P`. Consequently, no virtual user `p < tBar` can ever appear in any
slot `m ≥ tBar`. -/
theorem literalInnerModVirtualUserIndex_ge_tBar {P tBar r j m : ℕ}
    (ht : tBar < P) (hm : tBar ≤ m) :
    tBar ≤ literalInnerModVirtualUserIndex P tBar r j m := by
  rw [literalInnerModVirtualUserIndex_of_ge hm]
  have hsub : 0 < P - tBar := Nat.sub_pos_of_lt ht
  have hmod : (r + (m - tBar) + j) % (P - tBar) < P - tBar := Nat.mod_lt _ hsub
  have hlt : (r + (m - tBar) + j) % (P - tBar) + tBar < P := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

/-- Under `literalInnerModVirtualUserIndex`, no virtual user `p < tBar` ever appears at a slot
`m ≥ tBar` when `tBar < P`. -/
theorem literalInnerModVirtualUserIndex_ne_of_lt_tBar {P tBar r j m p : ℕ}
    (ht : tBar < P) (hm : tBar ≤ m) (hp : p < tBar) :
    literalInnerModVirtualUserIndex P tBar r j m ≠ p := by
  have hge := literalInnerModVirtualUserIndex_ge_tBar (r := r) (j := j) ht hm
  omega

/-- On the Example 1 parameters ($P = 3$, $\bar{t} = 1$) at slot $m = 1$,
`literalInnerModVirtualUserIndex` violates the cyclic round-shift relation
$\bar{\mathbf{k}}_j^{r+1} = (\bar{\mathbf{k}}_j^r + 1) \bmod P$ used in line 25 of
`DoFAnalysis.tex`. -/
theorem literalInnerModVirtualUserIndex_example1_not_cyclic :
    literalInnerModVirtualUserIndex 3 1 (1 + 1) 0 1 ≠
      (literalInnerModVirtualUserIndex 3 1 1 0 1 + 1) % 3 := by
  decide

/-- On the Example 1 parameters ($P = 3$, $\bar{t} = 1$) at slot $m = 1$, virtual user $p = 0$
appears `0` times under `literalInnerModVirtualUserIndex`, rather than $P - \bar{t} = 2$ times. -/
theorem card_literalInnerMod_example1_zero_ne :
    ((Finset.univ : Finset (Fin 3 × Fin (3 - 1))).filter
      (fun rj ↦ literalInnerModVirtualUserIndex 3 1 rj.1.val rj.2.val 1 = 0)).card ≠ 3 - 1 := by
  decide

end Papers.arxiv_2203_12295
