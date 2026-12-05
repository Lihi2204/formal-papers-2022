module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, Ilya D. Shkredov, "The
   popularity gap", arXiv:2210.09614, https://arxiv.org/abs/2210.09614. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2210_09614.IntervalExtremal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Popularity Gap in Cyclic Groups and the Integers (`arXiv:2210.09614v1`, Section 4)

Formalization of Section 4 (`\label{s:modp}`), Corollary 1 (`\label{c:intopt}`), and Theorems 1–3
(`\label{t:modp}`, `\label{t:intverD}`, `\label{t:intverL}`) from Vsevolod F. Lev and Ilya D.
Shkredov, *"The popularity gap"* (`arXiv:2210.09614v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.09614».restrictedTupleCount_centeredInterval_eq`: Lemma 3 (`\label{l:Int}`),
  evaluating $T^{(k)}_D(D) = (m + 1)^{k + 1} - m^{k + 1}$ for
  $D = [-m, m] \subseteq \mathbb{Z}/p\mathbb{Z}$ with $m < p / 3$.
* `Papers.«arxiv-2210.09614».restrictedTupleCount_self_le`: Corollary 1 (`\label{c:intopt}`),
  bounding $T^{(k)}_D(D) \le 3 k 2^{-k - 1} |D|^k$ for symmetric
  $D \subseteq \mathbb{Z}/p\mathbb{Z}$ with $0 \in D$ and $k \le |D| \le \frac{2}{3}(p + 1)$.
* `Papers.«arxiv-2210.09614».exists_nonzero_repCount_gt_zmod`: Theorem 1 (`\label{t:modp}`),
  existence of $d \ne 0$ in $\mathbb{Z}/p\mathbb{Z}$ ($p \ge 3$) with
  $r_A(d) > 2 K^{-1} |A| (1 - 2 \delta \ln(2 / \delta))$.
* `Papers.«arxiv-2210.09614».exists_nonzero_repCount_gt_int`: Theorem 2 (`\label{t:intverD}`),
  integer difference-set version of Theorem 1.
* `Papers.«arxiv-2210.09614».exists_nonzero_repCount_gt_int_Icc`: Theorem 3 (`\label{t:intverL}`),
  integer interval-length version of Theorem 1.

## Source correspondence

* Section 1 (`\label{s:intro}`): Theorem 1 (`\label{t:modp}`), Theorem 2 (`\label{t:intverD}`),
  Theorem 3 (`\label{t:intverL}`), and Corollary 1 (`\label{c:intopt}`).
* Section 4 (`\label{s:modp}`): Lemma 3 (`\label{l:Int}`), proof of Corollary 1, and proofs of
  Theorems 1–3.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2210_09614

section IntervalTupleCount

private lemma restrictedTupleCount_Icc_symm {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    restrictedTupleCount k (Finset.Icc (-(m : ℤ)) (m : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) =
      (m + 1) ^ (k + 1) - m ^ (k + 1) := by
  let I : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let S : Finset (Fin k → ℤ) :=
    (Fintype.piFinset (fun _ : Fin k ↦ I)).filter fun x ↦ ∀ i j : Fin k, x i - x j ∈ I
  change S.card = (m + 1) ^ (k + 1) - m ^ (k + 1)
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let box : ℤ → ℤ → Finset (Fin k → ℤ) := fun lo hi ↦
    Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc lo hi)
  let B : ℕ → Finset (Fin k → ℤ) := fun r ↦
    if r = 0 then box 0 (m : ℤ)
    else box (-(r : ℤ)) ((m : ℤ) - (r : ℤ)) \
      box (-((r - 1 : ℕ) : ℤ)) ((m : ℤ) - (r : ℤ))
  have hB_mem : ∀ r ∈ Finset.range (m + 1), ∀ x ∈ B r, x ∈ S := by
    intro r hr x hx
    rw [Finset.mem_range] at hr
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [B, ↓reduceIte, box, Fintype.mem_piFinset, Finset.mem_Icc] at hx
      refine ⟨fun i ↦ Finset.mem_Icc.mpr ⟨by have := (hx i).1; omega, (hx i).2⟩,
        fun i j ↦ Finset.mem_Icc.mpr ?_⟩
      have hi := hx i; have hj := hx j; omega
    · simp only [B, ite_eq_right_iff.mpr (fun h ↦ absurd h hr0), box, Finset.mem_sdiff,
        Fintype.mem_piFinset, Finset.mem_Icc] at hx
      refine ⟨fun i ↦ Finset.mem_Icc.mpr ⟨by have := (hx.1 i).1; omega,
        by have := (hx.1 i).2; omega⟩, fun i j ↦ Finset.mem_Icc.mpr ?_⟩
      have hi := hx.1 i; have hj := hx.1 j; omega
  have hS_eq : S = (Finset.range (m + 1)).biUnion B := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range]
    refine ⟨fun hx ↦ ?_, fun ⟨r, hr, hx⟩ ↦ hB_mem r (Finset.mem_range.mpr hr) x hx⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
    let amin : ℤ := Finset.univ.inf' huniv_ne x
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' huniv_ne x
    have hamin_le : ∀ i : Fin k, amin ≤ x i := fun i ↦ Finset.inf'_le x (Finset.mem_univ i)
    have hi₀_mem := Finset.mem_Icc.mp (hx.1 i₀)
    by_cases hamin0 : 0 ≤ amin
    · refine ⟨0, by omega, ?_⟩
      simp only [B, ↓reduceIte, box, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hi := Finset.mem_Icc.mp (hx.1 i)
      exact ⟨by linarith [hamin_le i], hi.2⟩
    · let r : ℕ := (-amin).toNat
      have hr_eq : (r : ℤ) = -amin := Int.toNat_of_nonneg (by omega)
      have hr_pos : 1 ≤ r := by omega
      have hr_le : r ≤ m := by omega
      refine ⟨r, by omega, ?_⟩
      simp only [B, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : r ≠ 0)), box,
        Finset.mem_sdiff, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun i ↦ ⟨by linarith [hamin_le i], ?_⟩, fun hall ↦ ?_⟩
      · have hdiff := Finset.mem_Icc.mp (hx.2 i i₀)
        omega
      · have hi₀_bad := (hall i₀).1
        omega
  have hdisj : Set.PairwiseDisjoint (Finset.range (m + 1) : Set ℕ) B := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this hr₂ hr₁ hne.symm hx₂ hx₁ (by omega)
    have hr₂_pos : r₂ ≠ 0 := by omega
    simp only [B, ite_eq_right_iff.mpr (fun h ↦ absurd h hr₂_pos), box, Finset.mem_sdiff,
      Fintype.mem_piFinset, Finset.mem_Icc] at hx₂
    by_cases hr₁0 : r₁ = 0
    · subst hr₁0
      simp only [B, ↓reduceIte, box, Fintype.mem_piFinset, Finset.mem_Icc] at hx₁
      exact hx₂.2 fun i ↦ ⟨by have := (hx₁ i).1; omega, (hx₂.1 i).2⟩
    · simp only [B, ite_eq_right_iff.mpr (fun h ↦ absurd h hr₁0), box, Finset.mem_sdiff,
        Fintype.mem_piFinset, Finset.mem_Icc] at hx₁
      exact hx₂.2 fun i ↦ ⟨by have := (hx₁.1 i).1; omega, (hx₂.1 i).2⟩
  have hB0_card : (B 0).card = (m + 1) ^ k := by
    simp only [B, ↓reduceIte, box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Int.card_Icc]
    congr 1
  have hBr_card : ∀ s < m, (B (s + 1)).card = (m + 1) ^ k - m ^ k := by
    intro s hs
    simp only [B, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero s)), Nat.add_sub_cancel]
    have hsub : box (-(s : ℤ)) ((m : ℤ) - ((s + 1 : ℕ) : ℤ)) ⊆
        box (-((s + 1 : ℕ) : ℤ)) ((m : ℤ) - ((s + 1 : ℕ) : ℤ)) := by
      intro x hx
      simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
      intro i
      have hi := hx i
      exact ⟨by omega, hi.2⟩
    rw [Finset.card_sdiff_of_subset hsub]
    have hc1 : (box (-((s + 1 : ℕ) : ℤ)) ((m : ℤ) - ((s + 1 : ℕ) : ℤ))).card = (m + 1) ^ k := by
      simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc]
      congr 1
      omega
    have hc2 : (box (-(s : ℤ)) ((m : ℤ) - ((s + 1 : ℕ) : ℤ))).card = m ^ k := by
      simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc]
      congr 1
      omega
    rw [hc1, hc2]
  rw [hS_eq, Finset.card_biUnion hdisj, Finset.sum_range_succ', hB0_card,
    Finset.sum_congr rfl (fun s hs ↦ hBr_card s (Finset.mem_range.mp hs)),
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hpow_le1 : m ^ k ≤ (m + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have hpow_le2 : m ^ (k + 1) ≤ (m + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
  zify [hpow_le1, hpow_le2]
  ring

private lemma centeredIntervalZ_two_mul_add_one (m : ℕ) :
    centeredIntervalZ (2 * m + 1) = Finset.Icc (-(m : ℤ)) (m : ℤ) := by
  change (if 2 * m + 1 = 0 then ∅
    else Finset.Icc (-(((2 * m + 1 - 1) / 2 : ℕ) : ℤ)) (((2 * m + 1) / 2 : ℕ) : ℤ)) = _
  rw [ite_eq_right_iff.mpr (by omega),
    show (2 * m + 1 - 1) / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]

private lemma centeredIntervalZMod_two_mul_add_one (p m : ℕ) :
    centeredIntervalZMod p (2 * m + 1) =
      (Finset.Icc (-(m : ℤ)) (m : ℤ)).image Int.cast := by
  change (centeredIntervalZ (2 * m + 1)).image Int.cast = _
  rw [centeredIntervalZ_two_mul_add_one]

/-- **Lemma 3 (`\label{l:Int}`):**
For any integer $p \ge 5$, integer $k \ge 1$, and $D = [-m, m] \subseteq \mathbb{Z}/p\mathbb{Z}$
with $m = (|D| - 1)/2 < p / 3$, we have $T^{(k)}_D(D) = (m + 1)^{k + 1} - m^{k + 1}$. -/
theorem restrictedTupleCount_centeredInterval_eq {p : ℕ} (hp : 5 ≤ p)
    {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 3 * m < p) :
    restrictedTupleCount k (centeredIntervalZMod p (2 * m + 1))
      (centeredIntervalZMod p (2 * m + 1)) = (m + 1) ^ (k + 1) - m ^ (k + 1) := by
  have hmem_zmod : ∀ z : ℤ, -(2 * (m : ℤ)) ≤ z → z ≤ 2 * (m : ℤ) →
      (((z : ℤ) : ZMod p) ∈ centeredIntervalZMod p (2 * m + 1) ↔
        z ∈ Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
    intro z hz1 hz2
    rw [centeredIntervalZMod_two_mul_add_one, Finset.mem_image, Finset.mem_Icc]
    refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun hz ↦ ⟨z, Finset.mem_Icc.mpr hz, rfl⟩⟩
    rw [Finset.mem_Icc] at hw
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub w z p).mp hwz
    have hbound : -(p : ℤ) < z - w ∧ z - w < (p : ℤ) := by omega
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  have hcard_eq :
      restrictedTupleCount k (centeredIntervalZMod p (2 * m + 1))
        (centeredIntervalZMod p (2 * m + 1)) =
      restrictedTupleCount k (Finset.Icc (-(m : ℤ)) (m : ℤ))
        (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
    rw [restrictedTupleCount_def, restrictedTupleCount_def]
    symm
    refine Finset.card_bij (fun a _ i ↦ ((a i : ℤ) : ZMod p)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Fintype.mem_piFinset] at ha
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, fun i j ↦ ?_⟩
      · rw [centeredIntervalZMod_two_mul_add_one]
        exact Finset.mem_image.mpr ⟨a i, ha.1 i, rfl⟩
      · have hi := Finset.mem_Icc.mp (ha.1 i)
        have hj := Finset.mem_Icc.mp (ha.1 j)
        have hij := Finset.mem_Icc.mp (ha.2 i j)
        have hcast :
            (((a i : ℤ) : ZMod p) - ((a j : ℤ) : ZMod p)) = ((a i - a j : ℤ) : ZMod p) := by
          push_cast; rfl
        rw [hcast]
        exact (hmem_zmod (a i - a j) (by omega) (by omega)).mpr (Finset.mem_Icc.mpr hij)
    · intro a₁ ha₁ a₂ ha₂ h
      rw [Finset.mem_filter, Fintype.mem_piFinset] at ha₁ ha₂
      ext i
      have hi1 := Finset.mem_Icc.mp (ha₁.1 i)
      have hi2 := Finset.mem_Icc.mp (ha₂.1 i)
      obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (a₁ i) (a₂ i) p).mp (congr_fun h i)
      have hbound : -(p : ℤ) < a₂ i - a₁ i ∧ a₂ i - a₁ i < (p : ℤ) := by omega
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      omega
    · intro b hb
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hb
      have hcoord :
          ∀ i : Fin k, ∃ z : ℤ, z ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) ∧ (z : ZMod p) = b i := by
        intro i
        have hbi := hb.1 i
        rw [centeredIntervalZMod_two_mul_add_one, Finset.mem_image] at hbi
        exact hbi
      choose a ha_mem ha_eq using hcoord
      refine ⟨a, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ha_mem, fun i j ↦ ?_⟩, ?_⟩
      · have hi := Finset.mem_Icc.mp (ha_mem i)
        have hj := Finset.mem_Icc.mp (ha_mem j)
        have hij_zmod : ((a i - a j : ℤ) : ZMod p) ∈ centeredIntervalZMod p (2 * m + 1) := by
          push_cast
          rw [ha_eq i, ha_eq j]
          exact hb.2 i j
        exact (hmem_zmod (a i - a j) (by omega) (by omega)).mp hij_zmod
      · ext i
        exact ha_eq i
  exact hcard_eq.trans (restrictedTupleCount_Icc_symm hk m)

private lemma odd_card_of_zero_mem_symm_zmod {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {D : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ D) (hneg : -D = D) :
    Odd D.card := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  let E := D.erase 0
  let E₁ := E.filter fun x ↦ ZMod.val x < ZMod.val (-x)
  let E₂ := E.filter fun x ↦ ZMod.val (-x) < ZMod.val x
  have hno_fix : ∀ x ∈ E, ZMod.val x ≠ ZMod.val (-x) := by
    intro x hx hval
    have hx_ne : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hval0 : ZMod.val x ≠ 0 := fun h ↦ hx_ne ((ZMod.val_eq_zero x).mp h)
    have hval_lt : ZMod.val x < p := ZMod.val_lt x
    have hneg_val : ZMod.val (-x) = p - ZMod.val x := @ZMod.val_neg_of_ne_zero p _ x ⟨hx_ne⟩
    obtain ⟨q, hq⟩ := hp_odd
    omega
  have hE_union : E = E₁ ∪ E₂ := by
    ext x
    simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hne := hno_fix x hx
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr ⟨hx, h2⟩
  have hE_disj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    omega
  have hE_bij : E₁.card = E₂.card := by
    refine Finset.card_bij (fun x _ ↦ -x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_erase] at hx ⊢
      refine ⟨⟨neg_ne_zero.mpr hx.1.1, ?_⟩, ?_⟩
      · rw [← hneg]
        exact Finset.mem_neg.mpr (by simpa using hx.1.2)
      · simpa using hx.2
    · intro x₁ _ x₂ _ h
      exact neg_inj.mp h
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_erase] at hy
      refine ⟨-y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hy.1.1, ?_⟩, ?_⟩,
        neg_neg y⟩
      · rw [← hneg]
        exact Finset.mem_neg.mpr (by simpa using hy.1.2)
      · simpa using hy.2
  rw [← Finset.insert_erase h0, Finset.card_insert_of_notMem (Finset.notMem_erase 0 D)]
  change Odd (E.card + 1)
  rw [hE_union, Finset.card_union_of_disjoint hE_disj, ← hE_bij]
  exact ⟨E₁.card, by ring⟩

private lemma exp_le_quad_on_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h1 : 1 - x / 4 ≤ Real.exp (-(x / 4)) := by
    linarith [Real.add_one_le_exp (-(x / 4))]
  have hpos : 0 < 1 - x / 4 := by linarith
  have hexp4 : Real.exp (x / 4) ≤ (1 - x / 4)⁻¹ := by
    rw [Real.exp_neg] at h1
    exact le_inv_of_le_inv₀ hpos h1
  have hexp_fourth : Real.exp x ≤ ((1 - x / 4) ^ 4)⁻¹ := by
    calc Real.exp x = Real.exp (x / 4) ^ 4 := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ ((1 - x / 4)⁻¹) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le hexp4 4
      _ = ((1 - x / 4) ^ 4)⁻¹ := by rw [inv_pow]
  have hpoly : 1 ≤ (1 - x / 4) ^ 4 * (1 + x + x ^ 2) := by
    have hdiff : (1 - x / 4) ^ 4 * (1 + x + x ^ 2) - 1 =
        x ^ 2 * (3 / 8 - 11 * x / 16 + 81 * x ^ 2 / 256 - 15 * x ^ 3 / 256 + x ^ 4 / 256) := by
      ring
    have hinner :
        0 ≤ 3 / 8 - 11 * x / 16 + 81 * x ^ 2 / 256 - 15 * x ^ 3 / 256 + x ^ 4 / 256 := by
      have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
      have hx3 : x ^ 3 ≤ 1 / 8 := by nlinarith
      nlinarith [show 0 ≤ x ^ 4 by positivity]
    have hnonneg :
        0 ≤ x ^ 2 * (3 / 8 - 11 * x / 16 + 81 * x ^ 2 / 256 - 15 * x ^ 3 / 256 + x ^ 4 / 256) := by
      positivity
    linarith
  have hfourth_pos : 0 < (1 - x / 4) ^ 4 := pow_pos hpos 4
  calc Real.exp x ≤ ((1 - x / 4) ^ 4)⁻¹ := hexp_fourth
    _ ≤ 1 + x + x ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ hfourth_pos, mul_comm]
        exact hpoly

private lemma one_sub_mul_le_one_sub_pow (n : ℕ) {t : ℝ} (ht1 : t ≤ 1) :
    1 - (n : ℝ) * t ≤ (1 - t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have h1 : (1 - (n : ℝ) * t) * (1 - t) ≤ (1 - t) ^ n * (1 - t) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (n : ℝ) * t ^ 2 := by positivity
    nlinarith

private lemma one_sub_mul_add_sq_le_one_sub_pow (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hnt : ((n : ℝ) - 2) * t ≤ 1) :
    1 - (n : ℝ) * t + ((n : ℝ) * ((n : ℝ) - 1) / 3) * t ^ 2 ≤ (1 - t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnt_prev : ((n : ℝ) - 2) * t ≤ 1 := by
      have : ((n : ℝ) - 2) * t ≤ (((n + 1 : ℕ) : ℝ) - 2) * t := by
        push_cast
        nlinarith
      linarith
    have ih' := ih hnt_prev
    rw [pow_succ (1 - t) n]
    have h1 :
        (1 - (n : ℝ) * t + ((n : ℝ) * ((n : ℝ) - 1) / 3) * t ^ 2) * (1 - t) ≤
          (1 - t) ^ n * (1 - t) :=
      mul_le_mul_of_nonneg_right ih' (by linarith)
    have hdiff :
        (1 - (n : ℝ) * t + ((n : ℝ) * ((n : ℝ) - 1) / 3) * t ^ 2) * (1 - t) -
          (1 - ((n + 1 : ℕ) : ℝ) * t +
            (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 3) * t ^ 2) =
        ((n : ℝ) / 3) * t ^ 2 * (1 - ((n : ℝ) - 1) * t) := by
      push_cast
      ring
    have hnonneg : 0 ≤ ((n : ℝ) / 3) * t ^ 2 * (1 - ((n : ℝ) - 1) * t) := by
      have hsub_eq : ((n : ℝ) - 1) * t = (((n + 1 : ℕ) : ℝ) - 2) * t := by
        push_cast
        ring
      have hfac : 0 ≤ 1 - ((n : ℝ) - 1) * t := by linarith
      positivity
    linarith

private lemma mul_poly_le_of_nonneg {t A B : ℝ} (ht0 : 0 ≤ t) (h : A ≤ B) : t * A ≤ B * t := by
  calc t * A ≤ t * B := mul_le_mul_of_nonneg_left h ht0
    _ = B * t := mul_comm t B

private lemma odd_pow_diff_le_3_to_11 {k : ℕ} (hk3 : 3 ≤ k) (hk11 : k ≤ 11)
    {t : ℝ} (ht0 : 0 ≤ t) (htk : t ≤ (k : ℝ)⁻¹) :
    (1 + t) ^ (k + 1) - (1 - t) ^ (k + 1) ≤ 3 * (k : ℝ) * t := by
  interval_cases k
  · have ht1 : t ≤ 1 / 3 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 9 := by nlinarith
    have hid : (1 + t) ^ (3 + 1) - (1 - t) ^ (3 + 1) = t * (8 + 8 * t ^ 2) := by ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)
  · have ht1 : t ≤ 1 / 4 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 256 := by nlinarith
    have hid : (1 + t) ^ (4 + 1) - (1 - t) ^ (4 + 1) = t * (10 + 20 * t ^ 2 + 2 * t ^ 4) := by ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)
  · have ht1 : t ≤ 1 / 5 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 25 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 625 := by nlinarith
    have hid : (1 + t) ^ (5 + 1) - (1 - t) ^ (5 + 1) = t * (12 + 40 * t ^ 2 + 12 * t ^ 4) := by
      ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)
  · have ht1 : t ≤ 1 / 6 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 36 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 1296 := by nlinarith
    have ht6 : t ^ 6 ≤ 1 / 46656 := by nlinarith
    have hid : (1 + t) ^ (6 + 1) - (1 - t) ^ (6 + 1) =
        t * (14 + 70 * t ^ 2 + 42 * t ^ 4 + 2 * t ^ 6) := by ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)
  · have ht1 : t ≤ 1 / 7 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 49 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 2401 := by nlinarith
    have ht6 : t ^ 6 ≤ 1 / 117649 := by nlinarith
    have hid : (1 + t) ^ (7 + 1) - (1 - t) ^ (7 + 1) =
        t * (16 + 112 * t ^ 2 + 112 * t ^ 4 + 16 * t ^ 6) := by ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)
  · have ht1 : t ≤ 1 / 8 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 64 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 4096 := by nlinarith
    have ht6 : t ^ 6 ≤ 1 / 262144 := by nlinarith
    have ht8 : t ^ 8 ≤ 1 / 16777216 := by nlinarith
    have hid : (1 + t) ^ (8 + 1) - (1 - t) ^ (8 + 1) =
        t * (18 + 168 * t ^ 2 + 252 * t ^ 4 + 72 * t ^ 6 + 2 * t ^ 8) := by ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)
  · have ht1 : t ≤ 1 / 9 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 81 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 6561 := by nlinarith
    have ht6 : t ^ 6 ≤ 1 / 531441 := by nlinarith
    have ht8 : t ^ 8 ≤ 1 / 43046721 := by nlinarith
    have hid : (1 + t) ^ (9 + 1) - (1 - t) ^ (9 + 1) =
        t * (20 + 240 * t ^ 2 + 504 * t ^ 4 + 240 * t ^ 6 + 20 * t ^ 8) := by ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)
  · have ht1 : t ≤ 1 / 10 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 100 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 10000 := by nlinarith
    have ht6 : t ^ 6 ≤ 1 / 1000000 := by nlinarith
    have ht8 : t ^ 8 ≤ 1 / 100000000 := by nlinarith
    have ht10 : t ^ 10 ≤ 1 / 10000000000 := by nlinarith
    have hid : (1 + t) ^ (10 + 1) - (1 - t) ^ (10 + 1) =
        t * (22 + 330 * t ^ 2 + 924 * t ^ 4 + 660 * t ^ 6 + 110 * t ^ 8 + 2 * t ^ 10) := by ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)
  · have ht1 : t ≤ 1 / 11 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 100 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 10000 := by nlinarith
    have ht6 : t ^ 6 ≤ 1 / 1000000 := by nlinarith
    have ht8 : t ^ 8 ≤ 1 / 100000000 := by nlinarith
    have ht10 : t ^ 10 ≤ 1 / 10000000000 := by nlinarith
    have hid : (1 + t) ^ (11 + 1) - (1 - t) ^ (11 + 1) =
        t * (24 + 440 * t ^ 2 + 1584 * t ^ 4 + 1584 * t ^ 6 + 440 * t ^ 8 + 24 * t ^ 10) := by
      ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)

private lemma odd_pow_diff_le_12_to_19 {k : ℕ} (hk12 : 12 ≤ k) (hk19 : k ≤ 19)
    {t : ℝ} (ht0 : 0 ≤ t) (htk : t ≤ (k : ℝ)⁻¹) :
    (1 + t) ^ (k + 1) - (1 - t) ^ (k + 1) ≤ 3 * (k : ℝ) * t := by
  interval_cases k
  · have ht1 : t ≤ 1 / 12 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 100 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 10000 := by nlinarith
    have ht6 : t ^ 6 ≤ 1 / 1000000 := by nlinarith
    have ht8 : t ^ 8 ≤ 1 / 100000000 := by nlinarith
    have ht10 : t ^ 10 ≤ 1 / 10000000000 := by nlinarith
    have ht12 : t ^ 12 ≤ 1 / 1000000000000 := by nlinarith
    have hid : (1 + t) ^ (12 + 1) - (1 - t) ^ (12 + 1) =
        t * (26 + 572 * t ^ 2 + 2574 * t ^ 4 + 3432 * t ^ 6 + 1430 * t ^ 8 +
          156 * t ^ 10 + 2 * t ^ 12) := by ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)
  · have ht1 : t ≤ 1 / 13 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 100 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 10000 := by nlinarith
    have ht6 : t ^ 6 ≤ 1 / 1000000 := by nlinarith
    have ht8 : t ^ 8 ≤ 1 / 100000000 := by nlinarith
    have ht10 : t ^ 10 ≤ 1 / 10000000000 := by nlinarith
    have ht12 : t ^ 12 ≤ 1 / 1000000000000 := by nlinarith
    have hid : (1 + t) ^ (13 + 1) - (1 - t) ^ (13 + 1) =
        t * (28 + 728 * t ^ 2 + 4004 * t ^ 4 + 6864 * t ^ 6 + 4004 * t ^ 8 +
          728 * t ^ 10 + 28 * t ^ 12) := by ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)
  · have ht1 : t ≤ 1 / 14 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 100 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 10000 := by nlinarith
    have ht6 : t ^ 6 ≤ 1 / 1000000 := by nlinarith
    have ht8 : t ^ 8 ≤ 1 / 100000000 := by nlinarith
    have ht10 : t ^ 10 ≤ 1 / 10000000000 := by nlinarith
    have ht12 : t ^ 12 ≤ 1 / 1000000000000 := by nlinarith
    have ht14 : t ^ 14 ≤ 1 / 100000000000000 := by nlinarith
    have hid : (1 + t) ^ (14 + 1) - (1 - t) ^ (14 + 1) =
        t * (30 + 910 * t ^ 2 + 6006 * t ^ 4 + 12870 * t ^ 6 + 10010 * t ^ 8 +
          2730 * t ^ 10 + 210 * t ^ 12 + 2 * t ^ 14) := by ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)
  · have ht1 : t ≤ 1 / 15 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 200 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 40000 := by nlinarith
    have ht6 : t ^ 6 ≤ 1 / 8000000 := by nlinarith
    have ht8 : t ^ 8 ≤ 1 / 1600000000 := by nlinarith
    have ht10 : t ^ 10 ≤ 1 / 320000000000 := by nlinarith
    have ht12 : t ^ 12 ≤ 1 / 64000000000000 := by nlinarith
    have ht14 : t ^ 14 ≤ 1 / 12800000000000000 := by nlinarith
    have hid : (1 + t) ^ (15 + 1) - (1 - t) ^ (15 + 1) =
        t * (32 + 1120 * t ^ 2 + 8736 * t ^ 4 + 22880 * t ^ 6 + 22880 * t ^ 8 +
          8736 * t ^ 10 + 1120 * t ^ 12 + 32 * t ^ 14) := by ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)
  · have ht1 : t ≤ 1 / 16 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 200 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 40000 := by nlinarith
    have ht6 : t ^ 6 ≤ 1 / 8000000 := by nlinarith
    have ht8 : t ^ 8 ≤ 1 / 1600000000 := by nlinarith
    have ht10 : t ^ 10 ≤ 1 / 320000000000 := by nlinarith
    have ht12 : t ^ 12 ≤ 1 / 64000000000000 := by nlinarith
    have ht14 : t ^ 14 ≤ 1 / 12800000000000000 := by nlinarith
    have ht16 : t ^ 16 ≤ 1 / 2560000000000000000 := by nlinarith
    have hid : (1 + t) ^ (16 + 1) - (1 - t) ^ (16 + 1) =
        t * (34 + 1360 * t ^ 2 + 12376 * t ^ 4 + 38896 * t ^ 6 + 48620 * t ^ 8 +
          24752 * t ^ 10 + 4760 * t ^ 12 + 272 * t ^ 14 + 2 * t ^ 16) := by ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)
  · have ht1 : t ≤ 1 / 17 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 200 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 40000 := by nlinarith
    have ht6 : t ^ 6 ≤ 1 / 8000000 := by nlinarith
    have ht8 : t ^ 8 ≤ 1 / 1600000000 := by nlinarith
    have ht10 : t ^ 10 ≤ 1 / 320000000000 := by nlinarith
    have ht12 : t ^ 12 ≤ 1 / 64000000000000 := by nlinarith
    have ht14 : t ^ 14 ≤ 1 / 12800000000000000 := by nlinarith
    have ht16 : t ^ 16 ≤ 1 / 2560000000000000000 := by nlinarith
    have hid : (1 + t) ^ (17 + 1) - (1 - t) ^ (17 + 1) =
        t * (36 + 1632 * t ^ 2 + 17136 * t ^ 4 + 63648 * t ^ 6 + 97240 * t ^ 8 +
          63648 * t ^ 10 + 17136 * t ^ 12 + 1632 * t ^ 14 + 36 * t ^ 16) := by ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)
  · have ht1 : t ≤ 1 / 18 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 300 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 90000 := by nlinarith
    have ht6 : t ^ 6 ≤ 1 / 27000000 := by nlinarith
    have ht8 : t ^ 8 ≤ 1 / 8100000000 := by nlinarith
    have ht10 : t ^ 10 ≤ 1 / 2430000000000 := by nlinarith
    have ht12 : t ^ 12 ≤ 1 / 729000000000000 := by nlinarith
    have ht14 : t ^ 14 ≤ 1 / 218700000000000000 := by nlinarith
    have ht16 : t ^ 16 ≤ 1 / 65610000000000000000 := by nlinarith
    have ht18 : t ^ 18 ≤ 1 / 19683000000000000000000 := by nlinarith
    have hid : (1 + t) ^ (18 + 1) - (1 - t) ^ (18 + 1) =
        t * (38 + 1938 * t ^ 2 + 23256 * t ^ 4 + 100776 * t ^ 6 + 184756 * t ^ 8 +
          151164 * t ^ 10 + 54264 * t ^ 12 + 7752 * t ^ 14 + 342 * t ^ 16 + 2 * t ^ 18) := by
      ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)
  · have ht1 : t ≤ 1 / 19 := by norm_num at htk; exact htk
    have ht2 : t ^ 2 ≤ 1 / 300 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 / 90000 := by nlinarith
    have ht6 : t ^ 6 ≤ 1 / 27000000 := by nlinarith
    have ht8 : t ^ 8 ≤ 1 / 8100000000 := by nlinarith
    have ht10 : t ^ 10 ≤ 1 / 2430000000000 := by nlinarith
    have ht12 : t ^ 12 ≤ 1 / 729000000000000 := by nlinarith
    have ht14 : t ^ 14 ≤ 1 / 218700000000000000 := by nlinarith
    have ht16 : t ^ 16 ≤ 1 / 65610000000000000000 := by nlinarith
    have ht18 : t ^ 18 ≤ 1 / 19683000000000000000000 := by nlinarith
    have hid : (1 + t) ^ (19 + 1) - (1 - t) ^ (19 + 1) =
        t * (40 + 2280 * t ^ 2 + 31008 * t ^ 4 + 155040 * t ^ 6 + 335920 * t ^ 8 +
          335920 * t ^ 10 + 155040 * t ^ 12 + 31008 * t ^ 14 + 2280 * t ^ 16 + 40 * t ^ 18) := by
      ring
    rw [hid]; exact mul_poly_le_of_nonneg ht0 (by norm_num; nlinarith)

private lemma odd_pow_diff_le {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (htk : t ≤ (k : ℝ)⁻¹) :
    (1 + t) ^ (k + 1) - (1 - t) ^ (k + 1) ≤ 3 * (k : ℝ) * t := by
  by_cases hk11 : k ≤ 11
  · exact odd_pow_diff_le_3_to_11 hk hk11 ht0 htk
  by_cases hk19 : k ≤ 19
  · exact odd_pow_diff_le_12_to_19 (by omega) hk19 ht0 htk
  have hk20 : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 20 ≤ k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have ht_le20 : t ≤ 1 / 20 := by
    have h1 := htk.trans (inv_anti₀ (by norm_num) hk20)
    norm_num at h1
    exact h1
  have hkt : (k : ℝ) * t ≤ 1 := by
    calc (k : ℝ) * t ≤ (k : ℝ) * (k : ℝ)⁻¹ := mul_le_mul_of_nonneg_left htk hk_pos.le
      _ = 1 := mul_inv_cancel₀ hk_pos.ne'
  obtain ⟨x, hx_eq⟩ : ∃ x : ℝ, x = ((k : ℝ) + 1) * t := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx_eq]; positivity
  have hx_le : x ≤ 21 / 20 := by
    rw [hx_eq]
    nlinarith
  have hx_le_kt : x ≤ (21 / 20 : ℝ) * ((k : ℝ) * t) := by
    have ht_le_kt : t ≤ (1 / 20 : ℝ) * ((k : ℝ) * t) := by
      have : 20 * t ≤ (k : ℝ) * t := mul_le_mul_of_nonneg_right hk20 ht0
      linarith
    rw [hx_eq]
    linarith
  have hup : (1 + t) ^ (k + 1) ≤ Real.exp x := by
    calc (1 + t) ^ (k + 1) ≤ Real.exp t ^ (k + 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) (k + 1)
      _ = Real.exp x := by
          rw [← Real.exp_nat_mul]
          congr 1
          rw [hx_eq]
          push_cast
          ring
  by_cases hkt_small : (k : ℝ) * t ≤ 1 / 6
  · have hx_small : x ≤ 7 / 40 := by linarith
    have hexp_x : Real.exp x ≤ 1 + x + x ^ 2 := exp_le_quad_on_half hx0 (by linarith)
    have hlow : 1 - x ≤ (1 - t) ^ (k + 1) := by
      have h1 := one_sub_mul_le_one_sub_pow (k + 1) (t := t) (by linarith)
      push_cast at h1
      rwa [← hx_eq] at h1
    have hx2 : x ^ 2 ≤ (7 / 40 : ℝ) * x := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hx_le_kt (by norm_num : (0 : ℝ) ≤ 87 / 40)
    linarith
  push Not at hkt_small
  obtain ⟨u, hu_eq⟩ : ∃ u : ℝ, u = x / 256 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu_eq]; positivity
  have hu_le : u ≤ 1 / 240 := by
    rw [hu_eq]
    linarith
  have hexp_u : Real.exp u ≤ 1 + u + u ^ 2 :=
    exp_le_quad_on_half hu0 (by linarith)
  have hu2 : u ^ 2 ≤ 1 / 57600 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 / 13824000 := by nlinarith
  have hp2 : (1 + u + u ^ 2) ^ 2 ≤ 1 + (202 / 100 : ℝ) * u := by
    have hdiff : (1 + u + u ^ 2) ^ 2 - (1 + (202 / 100 : ℝ) * u) =
        u * (-2 / 100 + 3 * u + 2 * u ^ 2 + u ^ 3) := by ring
    have hu1 : 3 * u ≤ 3 / 240 := by linarith
    have hu2' : 2 * u ^ 2 ≤ 2 / 57600 := by linarith
    have hinner : -2 / 100 + 3 * u + 2 * u ^ 2 + u ^ 3 ≤ 0 := by linarith
    have hneg : u * (-2 / 100 + 3 * u + 2 * u ^ 2 + u ^ 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hu0 hinner
    linarith
  have hstep240 : ∀ {a b : ℝ}, 2 * a + a ^ 2 / 240 ≤ b →
      (1 + a * u) ^ 2 ≤ 1 + b * u := by
    intro a b hab
    have hdiff : (1 + a * u) ^ 2 - (1 + b * u) = u * (2 * a - b + a ^ 2 * u) := by ring
    have hu_le' : u ≤ (240 : ℝ)⁻¹ := by simpa using hu_le
    have ha2 : a ^ 2 * u ≤ a ^ 2 / 240 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hu_le' (sq_nonneg a)
    have hinner : 2 * a - b + a ^ 2 * u ≤ 0 := by linarith
    have hneg : u * (2 * a - b + a ^ 2 * u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu0 hinner
    linarith
  have hp4 : (1 + u + u ^ 2) ^ 4 ≤ 1 + (406 / 100 : ℝ) * u := by
    have hsq := pow_le_pow_left₀ (by positivity) hp2 2
    rw [← pow_mul] at hsq
    exact hsq.trans (hstep240 (by norm_num))
  have hp8 : (1 + u + u ^ 2) ^ 8 ≤ 1 + (819 / 100 : ℝ) * u := by
    have hsq := pow_le_pow_left₀ (by positivity) hp4 2
    rw [← pow_mul] at hsq
    exact hsq.trans (hstep240 (by norm_num))
  have hp16 : (1 + u + u ^ 2) ^ 16 ≤ 1 + (167 / 10 : ℝ) * u := by
    have hsq := pow_le_pow_left₀ (by positivity) hp8 2
    rw [← pow_mul] at hsq
    exact hsq.trans (hstep240 (by norm_num))
  have hp32 : (1 + u + u ^ 2) ^ 32 ≤ 1 + (346 / 10 : ℝ) * u := by
    have hsq := pow_le_pow_left₀ (by positivity) hp16 2
    rw [← pow_mul] at hsq
    exact hsq.trans (hstep240 (by norm_num))
  have hp64 : (1 + u + u ^ 2) ^ 64 ≤ 1 + (742 / 10 : ℝ) * u := by
    have hsq := pow_le_pow_left₀ (by positivity) hp32 2
    rw [← pow_mul] at hsq
    exact hsq.trans (hstep240 (by norm_num))
  have hp128 : (1 + u + u ^ 2) ^ 128 ≤ 1 + (1714 / 10 : ℝ) * u := by
    have hsq := pow_le_pow_left₀ (by positivity) hp64 2
    rw [← pow_mul] at hsq
    exact hsq.trans (hstep240 (by norm_num))
  have hp256 : (1 + u + u ^ 2) ^ 256 ≤ 1 + 466 * u := by
    have hsq := pow_le_pow_left₀ (by positivity) hp128 2
    rw [← pow_mul] at hsq
    exact hsq.trans (hstep240 (by norm_num))
  have hexp_pow256 : Real.exp u ^ 256 ≤ (1 + u + u ^ 2) ^ 256 := by
    have h2 : Real.exp u ^ 2 ≤ (1 + u + u ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp_u 2
    have h4 : Real.exp u ^ 4 ≤ (1 + u + u ^ 2) ^ 4 := by
      have h := pow_le_pow_left₀ (by positivity) h2 2; rwa [← pow_mul, ← pow_mul] at h
    have h8 : Real.exp u ^ 8 ≤ (1 + u + u ^ 2) ^ 8 := by
      have h := pow_le_pow_left₀ (by positivity) h4 2; rwa [← pow_mul, ← pow_mul] at h
    have h16 : Real.exp u ^ 16 ≤ (1 + u + u ^ 2) ^ 16 := by
      have h := pow_le_pow_left₀ (by positivity) h8 2; rwa [← pow_mul, ← pow_mul] at h
    have h32 : Real.exp u ^ 32 ≤ (1 + u + u ^ 2) ^ 32 := by
      have h := pow_le_pow_left₀ (by positivity) h16 2; rwa [← pow_mul, ← pow_mul] at h
    have h64 : Real.exp u ^ 64 ≤ (1 + u + u ^ 2) ^ 64 := by
      have h := pow_le_pow_left₀ (by positivity) h32 2; rwa [← pow_mul, ← pow_mul] at h
    have h128 : Real.exp u ^ 128 ≤ (1 + u + u ^ 2) ^ 128 := by
      have h := pow_le_pow_left₀ (by positivity) h64 2; rwa [← pow_mul, ← pow_mul] at h
    have h := pow_le_pow_left₀ (by positivity) h128 2; rwa [← pow_mul, ← pow_mul] at h
  have hexp_up : Real.exp x ≤ 1 + (233 / 128 : ℝ) * x := by
    calc Real.exp x = Real.exp u ^ 256 := by
          rw [← Real.exp_nat_mul]
          congr 1
          rw [hu_eq]
          ring
      _ ≤ (1 + u + u ^ 2) ^ 256 := hexp_pow256
      _ ≤ 1 + 466 * u := hp256
      _ = 1 + (233 / 128 : ℝ) * x := by rw [hu_eq]; ring
  have hlow_quad : 1 - x + (1 / 3 : ℝ) * x * ((k : ℝ) * t) ≤ (1 - t) ^ (k + 1) := by
    have h0 := one_sub_mul_add_sq_le_one_sub_pow (k + 1) ht0 (by linarith only [ht_le20]) (by
      push_cast
      nlinarith only [hkt, ht0])
    have hcast : ((k + 1 : ℕ) : ℝ) * t = x := by
      push_cast
      exact hx_eq.symm
    have hsq_eq :
        (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 3) * t ^ 2 =
          (1 / 3 : ℝ) * x * ((k : ℝ) * t) := by
      rw [hx_eq]
      push_cast
      ring
    rwa [hcast, hsq_eq] at h0
  have hquad_ge : (1 / 18 : ℝ) * x ≤ (1 / 3 : ℝ) * x * ((k : ℝ) * t) := by
    nlinarith only [hx0, hkt_small]
  calc (1 + t) ^ (k + 1) - (1 - t) ^ (k + 1)
      ≤ (1 + (233 / 128 : ℝ) * x) - (1 - (17 / 18 : ℝ) * x) := by
        linarith only [hup, hexp_up, hlow_quad, hquad_ge]
    _ = (3185 / 1152 : ℝ) * x := by ring
    _ ≤ (3185 / 1152 : ℝ) * ((21 / 20 : ℝ) * ((k : ℝ) * t)) :=
        mul_le_mul_of_nonneg_left hx_le_kt (by norm_num)
    _ ≤ 3 * (k : ℝ) * t := by
        have hkt0 : 0 ≤ (k : ℝ) * t := by positivity
        nlinarith only [hkt0]

private lemma succ_pow_sub_pow_le {k : ℕ} (hk : 3 ≤ k) {m : ℕ} (hm : k ≤ 2 * m + 1) :
    ((m + 1 : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1)) ≤
      3 * (k : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) * (2 * (m : ℝ) + 1) ^ k := by
  let u : ℝ := 2 * (m : ℝ) + 1
  have hu_ge : (k : ℝ) ≤ u := by
    have : (k : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    exact this
  have hu_pos : 0 < u := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let t : ℝ := u⁻¹
  have ht0 : 0 ≤ t := inv_nonneg.mpr hu_pos.le
  have htk : t ≤ (k : ℝ)⁻¹ := inv_anti₀ (by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith) hu_ge
  have hdiff := odd_pow_diff_le hk ht0 htk
  have hm1_eq : (m + 1 : ℝ) = u * (1 + t) / 2 := by
    have hut : u * t = 1 := mul_inv_cancel₀ hu_pos.ne'
    dsimp only [u]
    linarith
  have hm0_eq : (m : ℝ) = u * (1 - t) / 2 := by
    have hut : u * t = 1 := mul_inv_cancel₀ hu_pos.ne'
    dsimp only [u]
    linarith
  have hrpow : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (k + 1))⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [hrpow, hm1_eq, hm0_eq]
  have hpow1 :
      (u * (1 + t) / 2) ^ (k + 1) = u ^ (k + 1) * (1 + t) ^ (k + 1) / (2 : ℝ) ^ (k + 1) := by
    rw [div_pow, mul_pow]
  have hpow0 :
      (u * (1 - t) / 2) ^ (k + 1) = u ^ (k + 1) * (1 - t) ^ (k + 1) / (2 : ℝ) ^ (k + 1) := by
    rw [div_pow, mul_pow]
  rw [hpow1, hpow0]
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hupow_pos : 0 < u ^ (k + 1) := pow_pos hu_pos (k + 1)
  have hmul :
      u ^ (k + 1) * ((1 + t) ^ (k + 1) - (1 - t) ^ (k + 1)) ≤
        u ^ (k + 1) * (3 * (k : ℝ) * t) :=
    mul_le_mul_of_nonneg_left hdiff hupow_pos.le
  have hrhs_eq : u ^ (k + 1) * (3 * (k : ℝ) * t) / (2 : ℝ) ^ (k + 1) =
      3 * (k : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ * u ^ k := by
    have hut : u * t = 1 := mul_inv_cancel₀ hu_pos.ne'
    calc u ^ (k + 1) * (3 * (k : ℝ) * t) / (2 : ℝ) ^ (k + 1)
        = (u * t) * (3 * (k : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ * u ^ k) := by
          rw [pow_succ', div_eq_mul_inv]
          ring
      _ = 3 * (k : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ * u ^ k := by rw [hut, one_mul]
  rw [← hm0_eq]
  calc u ^ (k + 1) * (1 + t) ^ (k + 1) / (2 : ℝ) ^ (k + 1) -
          u ^ (k + 1) * (1 - t) ^ (k + 1) / (2 : ℝ) ^ (k + 1)
      = u ^ (k + 1) * ((1 + t) ^ (k + 1) - (1 - t) ^ (k + 1)) / (2 : ℝ) ^ (k + 1) := by ring
    _ ≤ u ^ (k + 1) * (3 * (k : ℝ) * t) / (2 : ℝ) ^ (k + 1) :=
        div_le_div_of_nonneg_right hmul h2pow_pos.le
    _ = 3 * (k : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ * u ^ k := hrhs_eq

/-- **Corollary 1 (`\label{c:intopt}`):**
For any prime $p \ge 5$, integer $k \ge 3$, and subset $D \subseteq \mathbb{Z}/p\mathbb{Z}$ with
$0 \in D = (-D)$ and $k \le |D| \le \frac{2}{3}(p + 1)$, we have
$T^{(k)}_D(D) \le 3 k 2^{-k - 1} |D|^k$. -/
theorem restrictedTupleCount_self_le {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {k : ℕ} (hk : 3 ≤ k) {D : Finset (ZMod p)}
    (hD0 : (0 : ZMod p) ∈ D) (hDneg : -D = D)
    (hD_lower : k ≤ D.card) (hD_upper : (D.card : ℝ) ≤ (2 : ℝ) / 3 * ((p : ℝ) + 1)) :
    (restrictedTupleCount k D D : ℝ) ≤
      3 * (k : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) * (D.card : ℝ) ^ k := by
  have hp_prime : p.Prime := Fact.out
  have hD_odd : Odd D.card := odd_card_of_zero_mem_symm_zmod (by omega) hD0 hDneg
  have h3D_le : 3 * D.card ≤ 2 * (p + 1) := by
    have : (3 * (D.card : ℝ)) ≤ 2 * ((p : ℝ) + 1) := by linarith
    exact_mod_cast this
  obtain ⟨m, hm_eq⟩ := hD_odd
  have h3D_odd : Odd (3 * D.card) := Odd.mul (by decide) ⟨m, hm_eq⟩
  have h2p_even : Even (2 * (p + 1)) := even_two_mul (p + 1)
  have h3D_strict : 3 * D.card < 2 * (p + 1) := by
    refine lt_of_le_of_ne h3D_le fun heq ↦ ?_
    rw [heq] at h3D_odd
    exact (Nat.not_even_iff_odd.mpr h3D_odd) h2p_even
  have hm_lt : 3 * m < p := by omega
  have hsum_le : 2 * D.card + D.card ≤ 2 * p + 1 := by omega
  have hD_ne : D.Nonempty := ⟨0, hD0⟩
  have hprop1 := restrictedTupleCount_le_centeredInterval hp (by omega : 1 ≤ k) hD_ne hD_ne
    hD0 hDneg (Or.inr hsum_le)
  rw [hm_eq, restrictedTupleCount_centeredInterval_eq hp (by omega : 1 ≤ k) hm_lt] at hprop1
  have hpow_le : m ^ (k + 1) ≤ (m + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
  have hcast :
      (restrictedTupleCount k D D : ℝ) ≤ (m + 1 : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1) := by
    have h1 : (restrictedTupleCount k D D : ℝ) ≤ (((m + 1) ^ (k + 1) - m ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hprop1
    rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at h1
    exact h1
  have hD_cast : (D.card : ℝ) = 2 * (m : ℝ) + 1 := by
    rw [hm_eq]
    push_cast
    ring
  rw [hD_cast]
  exact hcast.trans (succ_pow_sub_pow_le hk (by omega))

end IntervalTupleCount

section CyclicPopularityTheorems

private lemma exists_nonzero_repCount_gt_of_rem_nonpos {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA2 : 2 ≤ A.card) {c rem : ℝ} (hc : 0 ≤ c) (hrem : rem ≤ 0) :
    ∃ d : G, d ≠ 0 ∧ c * rem < (repCount A d : ℝ) := by
  obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  refine ⟨a₁ - a₂, sub_ne_zero.mpr hne, ?_⟩
  have hmem : a₁ ∈ A.filter fun a ↦ a - (a₁ - a₂) ∈ A :=
    Finset.mem_filter.mpr ⟨ha₁, by simpa using ha₂⟩
  have hrep1 : (1 : ℝ) ≤ (repCount A (a₁ - a₂) : ℝ) := by
    rw [repCount_eq_card_filter]
    exact_mod_cast Finset.one_le_card.mpr ⟨a₁, hmem⟩
  have hnonpos : c * rem ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hrem
  linarith

private lemma card_ge_two_of_sub_le_mul_lt_rpow {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {K δ : ℝ}
    (hAA_K : ((A - A).card : ℝ) ≤ K * (A.card : ℝ)) (hK_lt : K < (A.card : ℝ) ^ δ) :
    2 ≤ A.card := by
  by_contra hlt
  have hA_pos : 0 < A.card := hA.card_pos
  have hA1 : A.card = 1 := by omega
  have hAA1 : (A - A).card = 1 := by
    rw [Finset.card_eq_one] at hA1 ⊢
    obtain ⟨a, ha⟩ := hA1
    exact ⟨0, by simp [ha]⟩
  rw [hA1, Nat.cast_one, Real.one_rpow] at hK_lt
  rw [hAA1, hA1, Nat.cast_one, mul_one] at hAA_K
  linarith

private lemma pow_three_halves_gt_succ {k : ℕ} (hk : 4 ≤ k) :
    (k : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    push_cast
    rw [pow_succ']
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith

private lemma two_pow_gt_linear {k : ℕ} (hk : 3 ≤ k) :
    24 * k ≤ 5 * 2 ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- **Theorem 1 (`\label{t:modp}`):**
Suppose that $p \ge 3$ is a prime, $A \subseteq \mathbb{Z}/p\mathbb{Z}$ is a nonempty subset, and
$\delta \in (0, 1/3)$. If $|A - A| \le \min\{K |A|, \frac{2}{3}(p + 1)\}$ and $K < |A|^{\delta}$,
then there is a nonzero element $d \in \mathbb{Z}/p\mathbb{Z}$ such that
$r_A(d) > 2 K^{-1} |A| (1 - 2 \delta \ln(2 / \delta))$. -/
theorem exists_nonzero_repCount_gt_zmod {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {A : Finset (ZMod p)} (hA : A.Nonempty) {K δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3)
    (hAA_le : ((A - A).card : ℝ) ≤ min (K * (A.card : ℝ)) ((2 : ℝ) * ((p : ℝ) + 1) / 3))
    (hK_lt : K < (A.card : ℝ) ^ δ) :
    ∃ d : ZMod p, d ≠ 0 ∧
      2 * K⁻¹ * (A.card : ℝ) * (1 - 2 * δ * Real.log (2 / δ)) < (repCount A d : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hA_pos : 0 < A.card := hA.card_pos
  have hA_real_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA_pos
  have hAA_ne : (A - A).Nonempty := hA.sub hA
  have hAA_pos : (0 : ℝ) < ((A - A).card : ℝ) := by exact_mod_cast hAA_ne.card_pos
  have hAA_K : ((A - A).card : ℝ) ≤ K * (A.card : ℝ) := hAA_le.trans (min_le_left _ _)
  have hAA_p : ((A - A).card : ℝ) ≤ (2 : ℝ) * ((p : ℝ) + 1) / 3 :=
    hAA_le.trans (min_le_right _ _)
  have hK_pos : 0 < K := by nlinarith
  have hA_ge2 : 2 ≤ A.card := card_ge_two_of_sub_le_mul_lt_rpow hA hAA_K hK_lt
  let rem : ℝ := 1 - 2 * δ * Real.log (2 / δ)
  by_cases hrem_le : rem ≤ 0
  · exact exists_nonzero_repCount_gt_of_rem_nonpos hA_ge2 (by positivity) hrem_le
  push Not at hrem_le
  have hcd := ZMod.cauchy_davenport hp_prime hA hA.neg
  have hsub_eq : A + -A = A - A := (sub_eq_add_neg A A).symm
  rw [hsub_eq, Finset.card_neg] at hcd
  have h3AA : 3 * (A - A).card ≤ 2 * (p + 1) := by
    have : 3 * ((A - A).card : ℝ) ≤ 2 * ((p : ℝ) + 1) := by linarith
    exact_mod_cast this
  have hp3_ne : p ≠ 3 := by
    rintro rfl
    have hAA_le2 : (A - A).card ≤ 2 := by omega
    have hmin3 : min 3 (A.card + A.card - 1) = 3 := Nat.min_eq_left (by omega)
    have h3_le : 3 ≤ (A - A).card := hmin3.symm.trans_le hcd
    linarith only [hAA_le2, h3_le]
  have hp5 : 5 ≤ p := by
    rcases eq_or_ne p 4 with rfl | hp4
    · exact absurd hp_prime (by decide)
    · omega
  have hAA_lt_p : (A - A).card < p := by omega
  have hAA_ge_cd : 2 * A.card - 1 ≤ (A - A).card := by
    have hmin : min p (A.card + A.card - 1) = 2 * A.card - 1 := by
      rw [min_eq_right (by omega : A.card + A.card - 1 ≤ p)]
      omega
    omega
  have hK_ge32 : (3 / 2 : ℝ) ≤ K := by
    have h1 : 2 * (A.card : ℝ) - 1 ≤ ((A - A).card : ℝ) := by
      have : ((2 * A.card - 1 : ℕ) : ℝ) ≤ ((A - A).card : ℝ) := by exact_mod_cast hAA_ge_cd
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * A.card), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        at this
      exact this
    have hA_ge2_real : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA_ge2
    nlinarith
  let k : ℕ := ⌊1 / δ⌋₊
  have hk_le_inv : (k : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
  have hinv_lt_hk1 : 1 / δ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk3 : 3 ≤ k := by
    have h3_lt : (3 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    exact Nat.le_floor h3_lt.le
  have hk3_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hk_lt_A : (k : ℝ) < (A.card : ℝ) := by
    have h32_lt : (3 / 2 : ℝ) < (A.card : ℝ) ^ δ := lt_of_le_of_lt hK_ge32 hK_lt
    have hpow_gt : (3 / 2 : ℝ) ^ (1 / δ) < (A.card : ℝ) := by
      calc (3 / 2 : ℝ) ^ (1 / δ) < ((A.card : ℝ) ^ δ) ^ (1 / δ) :=
            Real.rpow_lt_rpow (by norm_num) h32_lt (by positivity)
        _ = (A.card : ℝ) := by
            rw [← Real.rpow_mul hA_real_pos.le, mul_one_div_cancel hδ0.ne', Real.rpow_one]
    have hpow_k : (3 / 2 : ℝ) ^ k ≤ (3 / 2 : ℝ) ^ (1 / δ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le_inv
    rcases eq_or_ne k 3 with hk_eq | hk_ne
    · rw [hk_eq] at hpow_k ⊢
      norm_num at hpow_k ⊢
      rw [one_div] at hpow_gt
      by_contra hle
      have hA3 : (A.card : ℝ) ≤ 3 := by exact_mod_cast (not_lt.mp hle)
      linarith
    · have hk4 : 4 ≤ k := by omega
      have h32 := pow_three_halves_gt_succ hk4
      linarith
  have hk_le_A : k ≤ A.card := by exact_mod_cast hk_lt_A.le
  have hA_le_AA : A.card ≤ (A - A).card := by omega
  by_contra hno
  push Not at hno
  have hmu_le : (secondMaxRep A : ℝ) ≤ 2 * K⁻¹ * (A.card : ℝ) * rem := by
    rw [secondMaxRep_def]
    have hsup : ((A - A).erase 0).sup (repCount A) ≤
        ⌊2 * K⁻¹ * (A.card : ℝ) * rem⌋₊ := by
      refine Finset.sup_le fun d hd ↦ ?_
      exact Nat.le_floor (hno d (Finset.mem_erase.mp hd).1)
    have hrhs_nonneg : 0 ≤ 2 * K⁻¹ * (A.card : ℝ) * rem := by positivity
    exact (Nat.cast_le.mpr hsup).trans (Nat.floor_le hrhs_nonneg)
  have hD0 : (0 : ZMod p) ∈ A - A := by
    simpa using Finset.sub_mem_sub hA.choose_spec hA.choose_spec
  have hDneg : -(A - A) = A - A := neg_sub A A
  have hcor1 := restrictedTupleCount_self_le hp5 hk3 hD0 hDneg (hk_le_A.trans hA_le_AA)
    (by linarith : ((A - A).card : ℝ) ≤ (2 : ℝ) / 3 * ((p : ℝ) + 1))
  have hbasic : (A.card : ℝ) ^ (2 * k + 2) ≤
      (restrictedTupleCount k (A - A) (A - A) : ℝ) *
        ((A.card : ℝ) ^ (k + 1) + (secondMaxRep A : ℝ) ^ k * (A.card : ℝ) ^ 2) := by
    exact_mod_cast card_pow_le_restrictedTupleCount_mul_energyK (by omega : 1 ≤ k) A
  have hK_pow_le_A : K ^ k ≤ (A.card : ℝ) := by
    calc K ^ k ≤ ((A.card : ℝ) ^ δ) ^ k := pow_le_pow_left₀ hK_pos.le hK_lt.le k
      _ = (A.card : ℝ) ^ (δ * (k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA_real_pos.le]
      _ ≤ (A.card : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          calc δ * (k : ℝ) ≤ δ * (1 / δ) := mul_le_mul_of_nonneg_left hk_le_inv hδ0.le
            _ = 1 := mul_one_div_cancel hδ0.ne')
      _ = (A.card : ℝ) := Real.rpow_one _
  have hAA_pow_le : ((A - A).card : ℝ) ^ k ≤ (A.card : ℝ) ^ (k + 1) := by
    calc ((A - A).card : ℝ) ^ k ≤ (K * (A.card : ℝ)) ^ k :=
          pow_le_pow_left₀ hAA_pos.le hAA_K k
      _ = K ^ k * (A.card : ℝ) ^ k := mul_pow _ _ _
      _ ≤ (A.card : ℝ) * (A.card : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hK_pow_le_A (by positivity)
      _ = (A.card : ℝ) ^ (k + 1) := (pow_succ' _ _).symm
  have hrpow_2 : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (k + 1))⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [hrpow_2] at hcor1
  have hT_le_A : (restrictedTupleCount k (A - A) (A - A) : ℝ) ≤
      3 * (k : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ * (A.card : ℝ) ^ (k + 1) :=
    hcor1.trans (mul_le_mul_of_nonneg_left hAA_pow_le (by positivity))
  have hfirst_term :
      (restrictedTupleCount k (A - A) (A - A) : ℝ) * (A.card : ℝ) ^ (k + 1) ≤
        (5 / 8 : ℝ) * (A.card : ℝ) ^ (2 * k + 2) := by
    have h24 : 24 * (k : ℝ) ≤ 5 * (2 : ℝ) ^ (k + 1) := by exact_mod_cast two_pow_gt_linear hk3
    have hcoeff : 3 * (k : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 5 / 8 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc (restrictedTupleCount k (A - A) (A - A) : ℝ) * (A.card : ℝ) ^ (k + 1)
        ≤ (3 * (k : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ * (A.card : ℝ) ^ (k + 1)) *
            (A.card : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hT_le_A (by positivity)
      _ = (3 * (k : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹) *
            ((A.card : ℝ) ^ (k + 1) * (A.card : ℝ) ^ (k + 1)) := by ring
      _ = (3 * (k : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹) * (A.card : ℝ) ^ (2 * k + 2) := by
          rw [← pow_add, show k + 1 + (k + 1) = 2 * k + 2 by omega]
      _ ≤ (5 / 8 : ℝ) * (A.card : ℝ) ^ (2 * k + 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hT_nonneg : (0 : ℝ) ≤ (restrictedTupleCount k (A - A) (A - A) : ℝ) := Nat.cast_nonneg _
  have hsecond_term :
      (3 / 8 : ℝ) * (A.card : ℝ) ^ (2 * k + 2) ≤
        (restrictedTupleCount k (A - A) (A - A) : ℝ) *
          ((secondMaxRep A : ℝ) ^ k * (A.card : ℝ) ^ 2) := by
    have hexp :
        (restrictedTupleCount k (A - A) (A - A) : ℝ) *
          ((A.card : ℝ) ^ (k + 1) + (secondMaxRep A : ℝ) ^ k * (A.card : ℝ) ^ 2) =
        (restrictedTupleCount k (A - A) (A - A) : ℝ) * (A.card : ℝ) ^ (k + 1) +
          (restrictedTupleCount k (A - A) (A - A) : ℝ) *
            ((secondMaxRep A : ℝ) ^ k * (A.card : ℝ) ^ 2) := by ring
    linarith
  have h2pow_split : ((2 : ℝ) ^ (k + 1))⁻¹ = (1 / 2 : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
    rw [pow_succ', mul_inv, one_div]
  have hK_mu : K * (A.card : ℝ) * (secondMaxRep A : ℝ) / 2 ≤ (A.card : ℝ) ^ 2 * rem := by
    calc K * (A.card : ℝ) * (secondMaxRep A : ℝ) / 2
        ≤ K * (A.card : ℝ) * (2 * K⁻¹ * (A.card : ℝ) * rem) / 2 := by
          gcongr
      _ = (K * K⁻¹) * (A.card : ℝ) ^ 2 * rem := by ring
      _ = (A.card : ℝ) ^ 2 * rem := by rw [mul_inv_cancel₀ hK_pos.ne', one_mul]
  have hcontr : (A.card : ℝ) ^ (2 * k + 2) ≤
      (4 * (k : ℝ) * rem ^ k) * (A.card : ℝ) ^ (2 * k + 2) := by
    calc (A.card : ℝ) ^ (2 * k + 2)
        = (8 / 3 : ℝ) * ((3 / 8 : ℝ) * (A.card : ℝ) ^ (2 * k + 2)) := by ring
      _ ≤ (8 / 3 : ℝ) * ((restrictedTupleCount k (A - A) (A - A) : ℝ) *
            ((secondMaxRep A : ℝ) ^ k * (A.card : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsecond_term (by norm_num)
      _ ≤ (8 / 3 : ℝ) * ((3 * (k : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ * ((A - A).card : ℝ) ^ k) *
            ((secondMaxRep A : ℝ) ^ k * (A.card : ℝ) ^ 2)) := by
          gcongr
      _ ≤ (8 / 3 : ℝ) * ((3 * (k : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ * (K * (A.card : ℝ)) ^ k) *
            ((secondMaxRep A : ℝ) ^ k * (A.card : ℝ) ^ 2)) := by
          gcongr
      _ = 4 * (k : ℝ) * (K * (A.card : ℝ) * (secondMaxRep A : ℝ) / 2) ^ k * (A.card : ℝ) ^ 2 := by
          rw [h2pow_split, div_pow, mul_pow, mul_pow]
          ring
      _ ≤ 4 * (k : ℝ) * ((A.card : ℝ) ^ 2 * rem) ^ k * (A.card : ℝ) ^ 2 := by
          gcongr
      _ = (4 * (k : ℝ) * rem ^ k) * ((A.card : ℝ) ^ (2 * k) * (A.card : ℝ) ^ 2) := by
          rw [mul_pow, ← pow_mul]
          ring
      _ = (4 * (k : ℝ) * rem ^ k) * (A.card : ℝ) ^ (2 * k + 2) := by
          rw [← pow_add]
  have hA2k2_pos : 0 < (A.card : ℝ) ^ (2 * k + 2) := by positivity
  have h1_le : 1 ≤ 4 * (k : ℝ) * rem ^ k := by
    have : 1 * (A.card : ℝ) ^ (2 * k + 2) ≤
        (4 * (k : ℝ) * rem ^ k) * (A.card : ℝ) ^ (2 * k + 2) := by
      simpa using hcontr
    exact le_of_mul_le_mul_right this hA2k2_pos
  have hrem_exp : rem ^ k ≤ Real.exp (-2 * δ * (k : ℝ) * Real.log (2 / δ)) := by
    calc rem ^ k ≤ Real.exp (-2 * δ * Real.log (2 / δ)) ^ k := by
          refine pow_le_pow_left₀ hrem_le.le ?_ k
          dsimp only [rem]
          linarith [Real.add_one_le_exp (-2 * δ * Real.log (2 / δ))]
      _ = Real.exp (-2 * δ * (k : ℝ) * Real.log (2 / δ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have h4k_cube : (4 * (k : ℝ)) ^ 2 ≤ (2 / δ) ^ 3 := by
    have h2k_le : 2 * (k : ℝ) ≤ 2 / δ := by
      have : 2 * (k : ℝ) ≤ 2 * (1 / δ) := mul_le_mul_of_nonneg_left hk_le_inv (by norm_num)
      have heq : 2 * (1 / δ) = 2 / δ := by ring
      linarith
    calc (4 * (k : ℝ)) ^ 2 = 16 * (k : ℝ) ^ 2 := by ring
      _ ≤ 8 * (k : ℝ) ^ 3 := by nlinarith
      _ = (2 * (k : ℝ)) ^ 3 := by ring
      _ ≤ (2 / δ) ^ 3 := pow_le_pow_left₀ (by positivity) h2k_le 3
  have hlog_4k : Real.log (4 * (k : ℝ)) ≤ (3 / 2 : ℝ) * Real.log (2 / δ) := by
    have h1 := Real.log_le_log (by positivity) h4k_cube
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hinv_k_lt : 1 / (k : ℝ) < (4 / 3 : ℝ) * δ := by
    have h1 : 1 / δ < (4 / 3 : ℝ) * (k : ℝ) := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1 ⊢
    linarith
  have hlog_2δ_pos : 0 < Real.log (2 / δ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hδ0]
    linarith
  have hexp_neg : Real.log (4 * (k : ℝ)) - 2 * δ * (k : ℝ) * Real.log (2 / δ) < 0 := by
    have hmul1 : Real.log (4 * (k : ℝ)) / (k : ℝ) < 2 * δ * Real.log (2 / δ) := by
      calc Real.log (4 * (k : ℝ)) / (k : ℝ)
          = (1 / (k : ℝ)) * Real.log (4 * (k : ℝ)) := by ring
        _ ≤ (1 / (k : ℝ)) * ((3 / 2 : ℝ) * Real.log (2 / δ)) :=
            mul_le_mul_of_nonneg_left hlog_4k (by positivity)
        _ < ((4 / 3 : ℝ) * δ) * ((3 / 2 : ℝ) * Real.log (2 / δ)) :=
            mul_lt_mul_of_pos_right hinv_k_lt (by positivity)
        _ = 2 * δ * Real.log (2 / δ) := by ring
    rw [div_lt_iff₀ (by positivity)] at hmul1
    linarith
  have hfinal_lt : 4 * (k : ℝ) * rem ^ k < 1 := by
    calc 4 * (k : ℝ) * rem ^ k
        ≤ 4 * (k : ℝ) * Real.exp (-2 * δ * (k : ℝ) * Real.log (2 / δ)) :=
          mul_le_mul_of_nonneg_left hrem_exp (by positivity)
      _ = Real.exp (Real.log (4 * (k : ℝ))) * Real.exp (-2 * δ * (k : ℝ) * Real.log (2 / δ)) := by
          rw [Real.exp_log (by positivity)]
      _ = Real.exp (Real.log (4 * (k : ℝ)) - 2 * δ * (k : ℝ) * Real.log (2 / δ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
      _ = 1 := Real.exp_zero
  linarith

/-- Counterexample showing that Theorem 1 (`\label{t:modp}`) fails for the prime $p = 2$:
taking $A = \mathbb{Z}/2\mathbb{Z}$, $K = 1$, and $\delta = 1/100$, all hypotheses of Theorem 1
hold, yet for the unique nonzero element $d = 1 \in \mathbb{Z}/2\mathbb{Z}$ we have
$r_A(1) = 2 < 4 (1 - \frac{1}{50} \ln 200)$. -/
theorem counterexample_modp_prime_two :
    let p := 2
    let A : Finset (ZMod 2) := Finset.univ
    let K : ℝ := 1
    let δ : ℝ := 1 / 100
    Nat.Prime p ∧ A.Nonempty ∧ 0 < δ ∧ δ < 1 / 3 ∧
      ((A - A).card : ℝ) ≤ min (K * (A.card : ℝ)) ((2 : ℝ) * ((p : ℝ) + 1) / 3) ∧
      K < (A.card : ℝ) ^ δ ∧
      ¬ ∃ d : ZMod 2, d ≠ 0 ∧
        2 * K⁻¹ * (A.card : ℝ) * (1 - 2 * δ * Real.log (2 / δ)) < (repCount A d : ℝ) := by
  dsimp only
  have hcardA : (Finset.univ : Finset (ZMod 2)).card = 2 := by decide
  have hcardAA : ((Finset.univ : Finset (ZMod 2)) - Finset.univ).card = 2 := by decide
  refine ⟨Nat.prime_two, Finset.univ_nonempty, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hcardAA, hcardA]
    norm_num
  · rw [hcardA]
    push_cast
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  · rintro ⟨d, hd0, hd_gt⟩
    have hd1 : d = 1 := by
      fin_cases d
      · exact absurd rfl hd0
      · rfl
    subst hd1
    have hrep : repCount (Finset.univ : Finset (ZMod 2)) (1 : ZMod 2) = 2 := by
      rw [repCount_eq_card_filter]
      decide
    rw [hrep, hcardA] at hd_gt
    push_cast at hd_gt
    have hlog_lt : Real.log (2 / (1 / 100 : ℝ)) < 25 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
      calc (2 / (1 / 100 : ℝ)) = 200 := by norm_num
        _ < (6 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.exp 5) ^ 5 := pow_le_pow_left₀ (by norm_num) hexp5 5
        _ = Real.exp 25 := by rw [← Real.exp_nat_mul]; norm_num
    linarith

/-- **Theorem 2 (`\label{t:intverD}`):**
Suppose that $A$ is a finite, nonempty set of integers, and that $\delta \in (0, 1/3)$.
If $|A - A| \le K |A|$ and $K < |A|^{\delta}$, then there is an integer $d \ne 0$ such that
$r_A(d) > 2 K^{-1} |A| (1 - 2 \delta \ln(2 / \delta))$. -/
theorem exists_nonzero_repCount_gt_int {A : Finset ℤ} (hA : A.Nonempty)
    {K δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3)
    (hAA_le : ((A - A).card : ℝ) ≤ K * (A.card : ℝ))
    (hK_lt : K < (A.card : ℝ) ^ δ) :
    ∃ d : ℤ, d ≠ 0 ∧
      2 * K⁻¹ * (A.card : ℝ) * (1 - 2 * δ * Real.log (2 / δ)) < (repCount A d : ℝ) := by
  have hA_real_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hAA_pos : (0 : ℝ) < ((A - A).card : ℝ) := by exact_mod_cast (hA.sub hA).card_pos
  have hK_pos : 0 < K := by nlinarith
  have hA_ge2 : 2 ≤ A.card := card_ge_two_of_sub_le_mul_lt_rpow hA hAA_le hK_lt
  let rem : ℝ := 1 - 2 * δ * Real.log (2 / δ)
  by_cases hrem_le : rem ≤ 0
  · exact exists_nonzero_repCount_gt_of_rem_nonpos hA_ge2 (by positivity) hrem_le
  push Not at hrem_le
  let M : ℕ := A.sup fun a ↦ a.natAbs
  have ha_bound : ∀ a ∈ A, -(M : ℤ) ≤ a ∧ a ≤ (M : ℤ) := by
    intro a ha
    have hle : a.natAbs ≤ M := Finset.le_sup (f := fun x : ℤ ↦ x.natAbs) ha
    omega
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (4 * M + 3 * (A - A).card + 5)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hcast_inj : Set.InjOn (Int.cast : ℤ → ZMod p) (A : Set ℤ) := by
    intro a ha b hb hab
    obtain ⟨h1a, h2a⟩ := ha_bound a ha
    obtain ⟨h1b, h2b⟩ := ha_bound b hb
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mp hab
    have hbound : -(p : ℤ) < b - a ∧ b - a < (p : ℤ) := by omega
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  let Ap : Finset (ZMod p) := A.image Int.cast
  have hAp_card : Ap.card = A.card := Finset.card_image_of_injOn hcast_inj
  have hAp_ne : Ap.Nonempty := hA.image Int.cast
  have hAp_sub_eq : Ap - Ap = (A - A).image Int.cast := by
    ext z
    simp only [Ap, Finset.mem_sub, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a - b, Finset.mem_sub.mp (Finset.sub_mem_sub ha hb), Int.cast_sub a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(a : ZMod p), ⟨a, ha, rfl⟩, (b : ZMod p), ⟨b, hb, rfl⟩, (Int.cast_sub a b).symm⟩
  have hsub_inj : Set.InjOn (Int.cast : ℤ → ZMod p) ((A - A : Finset ℤ) : Set ℤ) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_sub] at hu hv
    rcases hu with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases hv with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    obtain ⟨h1a₁, h2a₁⟩ := ha_bound a₁ ha₁
    obtain ⟨h1b₁, h2b₁⟩ := ha_bound b₁ hb₁
    obtain ⟨h1a₂, h2a₂⟩ := ha_bound a₂ ha₂
    obtain ⟨h1b₂, h2b₂⟩ := ha_bound b₂ hb₂
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (a₁ - b₁) (a₂ - b₂) p).mp huv
    have hbound : -(p : ℤ) < (a₂ - b₂) - (a₁ - b₁) ∧ (a₂ - b₂) - (a₁ - b₁) < (p : ℤ) := by omega
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  have hAp_sub_card : (Ap - Ap).card = (A - A).card := by
    rw [hAp_sub_eq, Finset.card_image_of_injOn hsub_inj]
  have hAp_le : ((Ap - Ap).card : ℝ) ≤ min (K * (Ap.card : ℝ)) ((2 : ℝ) * ((p : ℝ) + 1) / 3) := by
    rw [hAp_sub_card, hAp_card]
    refine le_min hAA_le ?_
    have h3 : (3 * (A - A).card : ℕ) ≤ 2 * (p + 1) := by omega
    have h3_real : 3 * ((A - A).card : ℝ) ≤ 2 * ((p : ℝ) + 1) := by exact_mod_cast h3
    linarith
  have hK_Ap : K < (Ap.card : ℝ) ^ δ := by
    rwa [hAp_card]
  obtain ⟨dp, hdp0, hdp_gt⟩ :=
    exists_nonzero_repCount_gt_zmod (by omega) hAp_ne hδ0 hδ1 hAp_le hK_Ap
  rw [hAp_card] at hdp_gt
  have hrep_pos : 0 < repCount Ap dp := by
    have hrhs_pos : 0 < 2 * K⁻¹ * (A.card : ℝ) * rem := by positivity
    exact_mod_cast (hrhs_pos.trans hdp_gt)
  have hdp_mem : dp ∈ Ap - Ap := (repCount_pos_iff Ap dp).mp hrep_pos
  rw [hAp_sub_eq, Finset.mem_image] at hdp_mem
  obtain ⟨d, hd_mem, rfl⟩ := hdp_mem
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hdp0 Int.cast_zero
  have hrep_eq : repCount Ap (d : ZMod p) = repCount A d := by
    symm
    rw [repCount_eq_card_filter, repCount_eq_card_filter]
    refine Finset.card_bij (fun a _ ↦ (a : ZMod p)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_image.mpr ⟨a, ha.1, rfl⟩, ?_⟩
      have hcast : ((a : ZMod p) - (d : ZMod p)) = ((a - d : ℤ) : ZMod p) := by push_cast; rfl
      rw [hcast]
      exact Finset.mem_image.mpr ⟨a - d, ha.2, rfl⟩
    · intro a₁ ha₁ a₂ ha₂ h
      exact hcast_inj (Finset.mem_filter.mp ha₁).1 (Finset.mem_filter.mp ha₂).1 h
    · intro ap hap
      rw [Finset.mem_filter] at hap
      obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hap.1
      obtain ⟨b, hbA, hba⟩ := Finset.mem_image.mp hap.2
      refine ⟨a, Finset.mem_filter.mpr ⟨haA, ?_⟩, rfl⟩
      rw [Finset.mem_sub] at hd_mem
      rcases hd_mem with ⟨u, hu, v, hv, rfl⟩
      obtain ⟨h1a, h2a⟩ := ha_bound a haA
      obtain ⟨h1b, h2b⟩ := ha_bound b hbA
      obtain ⟨h1u, h2u⟩ := ha_bound u hu
      obtain ⟨h1v, h2v⟩ := ha_bound v hv
      have hcast : ((b : ZMod p)) = ((a - (u - v) : ℤ) : ZMod p) := by
        rw [Int.cast_sub]
        exact hba
      obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b (a - (u - v)) p).mp hcast
      have hbound : -(p : ℤ) < (a - (u - v)) - b ∧ (a - (u - v)) - b < (p : ℤ) := by omega
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      have : a - (u - v) = b := by omega
      rwa [this]
  rw [hrep_eq] at hdp_gt
  exact ⟨d, hd0, hdp_gt⟩

/-- **Theorem 3 (`\label{t:intverL}`):**
Suppose that $L > 1$, and that $A \subseteq [1, L]$ is a nonempty set of integers.
If $|A - A| < |A|^{1 + \delta}$ with $\delta \in (0, 1/3)$, then there is an integer $d \ne 0$
such that $r_A(d) > \frac{|A|^2}{L} (1 - 2 \delta \ln(2 / \delta))$. -/
theorem exists_nonzero_repCount_gt_int_Icc {L : ℝ} (hL : 1 < L) {A : Finset ℤ}
    (hA : A.Nonempty) (hA_sub : ∀ a ∈ A, (1 : ℝ) ≤ (a : ℝ) ∧ (a : ℝ) ≤ L)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3)
    (hAA_lt : ((A - A).card : ℝ) < (A.card : ℝ) ^ (1 + δ)) :
    ∃ d : ℤ, d ≠ 0 ∧
      ((A.card : ℝ) ^ 2 / L) * (1 - 2 * δ * Real.log (2 / δ)) < (repCount A d : ℝ) := by
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hAA_pos : (0 : ℝ) < ((A - A).card : ℝ) := by exact_mod_cast (hA.sub hA).card_pos
  let N : ℕ := ⌊L⌋₊
  have hN_le : (N : ℝ) ≤ L := Nat.floor_le (by positivity)
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; exact hL.le)
  have hA_Icc : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := by
    intro a ha
    rw [Finset.mem_Icc]
    obtain ⟨h1, h2⟩ := hA_sub a ha
    refine ⟨by exact_mod_cast h1, ?_⟩
    have ha_nonneg : 0 ≤ a := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (a : ℝ))
    have hnat : a.toNat ≤ N := Nat.le_floor (by
      have hcast_toNat : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg ha_nonneg
      rw [hcast_toNat]
      exact h2)
    omega
  have hAA_Icc : A - A ⊆ Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1) := by
    intro d hd
    rw [Finset.mem_sub] at hd
    rcases hd with ⟨a, ha, b, hb, rfl⟩
    have ha' := Finset.mem_Icc.mp (hA_Icc ha)
    have hb' := Finset.mem_Icc.mp (hA_Icc hb)
    rw [Finset.mem_Icc]
    omega
  have hAA_lt_2L : ((A - A).card : ℝ) < 2 * L := by
    have hcard_le : (A - A).card ≤ 2 * N - 1 := by
      calc (A - A).card ≤ (Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1)).card :=
            Finset.card_le_card hAA_Icc
        _ = 2 * N - 1 := by rw [Int.card_Icc]; omega
    have hcast : ((A - A).card : ℝ) ≤ 2 * (N : ℝ) - 1 := by
      have h1 : ((A - A).card : ℝ) ≤ ((2 * N - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * N), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
      exact h1
    linarith
  let K : ℝ := ((A - A).card : ℝ) / (A.card : ℝ)
  have hK_pos : 0 < K := by positivity
  have hAA_eq_K : ((A - A).card : ℝ) ≤ K * (A.card : ℝ) := by
    dsimp only [K]
    rw [div_mul_cancel₀ _ hA_pos.ne']
  have hK_lt : K < (A.card : ℝ) ^ δ := by
    dsimp only [K]
    rw [div_lt_iff₀ hA_pos, ← Real.rpow_add_one hA_pos.ne', add_comm]
    exact hAA_lt
  have hA_ge2 : 2 ≤ A.card := card_ge_two_of_sub_le_mul_lt_rpow hA hAA_eq_K hK_lt
  let rem : ℝ := 1 - 2 * δ * Real.log (2 / δ)
  by_cases hrem_le : rem ≤ 0
  · exact exists_nonzero_repCount_gt_of_rem_nonpos hA_ge2 (by positivity) hrem_le
  push Not at hrem_le
  obtain ⟨d, hd0, hd_gt⟩ := exists_nonzero_repCount_gt_int hA hδ0 hδ1 hAA_eq_K hK_lt
  have hcoeff_gt : (A.card : ℝ) ^ 2 / L < 2 * K⁻¹ * (A.card : ℝ) := by
    have hKinv : K⁻¹ = (A.card : ℝ) / ((A - A).card : ℝ) := inv_div _ _
    rw [hKinv]
    have hring : 2 * ((A.card : ℝ) / ((A - A).card : ℝ)) * (A.card : ℝ) =
        2 * (A.card : ℝ) ^ 2 / ((A - A).card : ℝ) := by ring
    rw [hring, div_lt_div_iff₀ (by positivity) hAA_pos]
    nlinarith [show 0 < (A.card : ℝ) ^ 2 by positivity]
  have hmul_gt :
      ((A.card : ℝ) ^ 2 / L) * rem < 2 * K⁻¹ * (A.card : ℝ) * rem :=
    mul_lt_mul_of_pos_right hcoeff_gt hrem_le
  exact ⟨d, hd0, hmul_gt.trans hd_gt⟩

end CyclicPopularityTheorems

end Papers.arxiv_2210_09614
