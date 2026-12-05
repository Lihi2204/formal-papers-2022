module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Dai, Lek-Heng Lim, "Rank-constrained
   Hyperbolic Programming", arXiv:2207.11299, https://arxiv.org/abs/2207.11299. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11299.SparseLPComplexity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unrestricted Equality-Constrained Linear Program Sparsification

This module formalizes Lemma 3.2 (`lem:lp_sp`) from Section 3 of Zhen Dai and Lek-Heng Lim,
*"Rank-constrained Hyperbolic Programming"* (`arXiv:2207.11299`), under standard Lean axioms
(complementing Theorem 3.1 in `Papers/arxiv_2207_11299/SparseLPComplexity.lean`
and `Papers/arxiv_2207_11299/SparseLPOracle.lean`):

- `IsEqLPFeasible`, `IsEqLPOptimal`: feasibility and optimality for unrestricted
  equality-constrained linear programs $\min \{c^\top x \mid A x = b\}$.
- Coordinate sign-flip equivalence (`isStdLPOptimal_signFlip_abs`,
  `isEqLPOptimal_signFlip_of_isStdLPOptimal`) reducing unrestricted equality-constrained LP
  sparsification to nonnegative standard-form LP sparsification.
- Constructive nullspace pivot step and fuel-bounded sparsification (`basicStepRatio`,
  `eqLPSparsifyStep`, `eqLPSparsifyFuel`, `eqLPSparsify`, `isStdLPOptimal_eqLPSparsify`),
  executing at most `n` Gaussian nullspace pivot steps to produce an optimal solution with
  `vecCard x^* ≤ m`, together with `exists_isEqLPOptimal_vecCard_le_of_optimal` and
  `exists_isEqLPOptimal_vecCard_le`.

## Main declarations

- `Papers.arxiv_2207_11299.IsEqLPFeasible`, `Papers.arxiv_2207_11299.IsEqLPOptimal`,
  `Papers.arxiv_2207_11299.isStdLPOptimal_signFlip_abs`,
  `Papers.arxiv_2207_11299.isEqLPOptimal_signFlip_of_isStdLPOptimal`,
  `Papers.arxiv_2207_11299.basicStepRatio`,
  `Papers.arxiv_2207_11299.eqLPSparsifyStep`,
  `Papers.arxiv_2207_11299.eqLPSparsifyFuel`,
  `Papers.arxiv_2207_11299.eqLPSparsify`,
  `Papers.arxiv_2207_11299.isStdLPOptimal_eqLPSparsify`,
  `Papers.arxiv_2207_11299.exists_isEqLPOptimal_vecCard_le_of_optimal`,
  `Papers.arxiv_2207_11299.exists_isEqLPOptimal_vecCard_le`.

## Source correspondence

- `main.tex`, Section 3, Lemma 3.2 (`lem:lp_sp`, `def:lp2`,
  `def:lp3`): `IsEqLPFeasible`, `IsEqLPOptimal`, `isStdLPOptimal_signFlip_abs`,
  `isEqLPOptimal_signFlip_of_isStdLPOptimal`, `eqLPSparsifyStep`, `eqLPSparsify`,
  `exists_isEqLPOptimal_vecCard_le_of_optimal`, `exists_isEqLPOptimal_vecCard_le`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_11299

/-- Feasibility for an unrestricted equality-constrained LP: `A *ᵥ x = b`. -/
def IsEqLPFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : Prop :=
  A *ᵥ x = b

lemma isEqLPFeasible_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : IsEqLPFeasible A b x = (A *ᵥ x = b) := rfl

@[simp, grind =]
lemma isEqLPFeasible_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} : IsEqLPFeasible A b x ↔ A *ᵥ x = b := Iff.rfl

/-- Optimality for an unrestricted equality-constrained LP: `A *ᵥ x = b` and `c ⬝ᵥ x ≤ c ⬝ᵥ y`
for all `y` with `A *ᵥ y = b`. -/
def IsEqLPOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (x : Fin n → ℝ) : Prop :=
  IsEqLPFeasible A b x ∧ ∀ y, IsEqLPFeasible A b y → c ⬝ᵥ x ≤ c ⬝ᵥ y

lemma isEqLPOptimal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (x : Fin n → ℝ) :
    IsEqLPOptimal A b c x =
      (IsEqLPFeasible A b x ∧ ∀ y, IsEqLPFeasible A b y → c ⬝ᵥ x ≤ c ⬝ᵥ y) := rfl

@[simp, grind =]
lemma isEqLPOptimal_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c : Fin n → ℝ} {x : Fin n → ℝ} :
    IsEqLPOptimal A b c x ↔
      IsEqLPFeasible A b x ∧ ∀ y, IsEqLPFeasible A b y → c ⬝ᵥ x ≤ c ⬝ᵥ y := Iff.rfl

private noncomputable def signFlipVec {n : ℕ} (y v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if y i < 0 then -v i else v i

private noncomputable def signFlipMatrix {m n : ℕ} (y : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r i ↦ if y i < 0 then -A r i else A r i

private lemma signFlipMatrix_mulVec {m n : ℕ} (y : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) : signFlipMatrix y A *ᵥ v = A *ᵥ signFlipVec y v := by
  ext r
  simp only [Matrix.mulVec, dotProduct, signFlipMatrix, signFlipVec, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

private lemma signFlipVec_dotProduct {n : ℕ} (y c v : Fin n → ℝ) :
    signFlipVec y c ⬝ᵥ v = c ⬝ᵥ signFlipVec y v := by
  simp only [dotProduct, signFlipVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

private lemma signFlipVec_abs_self {n : ℕ} (y : Fin n → ℝ) :
    signFlipVec y (fun i ↦ |y i|) = y := by
  ext i
  simp only [signFlipVec]
  split_ifs with h
  · rw [abs_of_neg h, neg_neg]
  · exact abs_of_nonneg (not_lt.mp h)

/-- **Sign-flip reduction to standard nonnegative LP**: for any optimal solution `y` of an
unrestricted equality-constrained LP `(A, b, c)`, `(fun i ↦ |y i|)` is a standard-form primal
optimal solution of `(signFlipMatrix y A, b, signFlipVec y c)`. -/
theorem isStdLPOptimal_signFlip_abs {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c y : Fin n → ℝ} (hy : IsEqLPOptimal A b c y) :
    IsStdLPOptimal
      (Matrix.of fun r i ↦ if y i < 0 then -A r i else A r i) b
      (fun i ↦ if y i < 0 then -c i else c i) (fun i ↦ |y i|) := by
  refine ⟨⟨?_, fun i ↦ abs_nonneg (y i)⟩, fun z hz ↦ ?_⟩
  · change signFlipMatrix y A *ᵥ (fun i ↦ |y i|) = b
    rw [signFlipMatrix_mulVec, signFlipVec_abs_self]
    exact hy.1
  · change signFlipVec y c ⬝ᵥ (fun i ↦ |y i|) ≤ signFlipVec y c ⬝ᵥ z
    rw [signFlipVec_dotProduct, signFlipVec_dotProduct, signFlipVec_abs_self]
    refine hy.2 (signFlipVec y z) ?_
    rw [isEqLPFeasible_iff, ← signFlipMatrix_mulVec]
    exact hz.1

/-- **Reverse sign-flip transfer**: any primal optimal solution `x'` of the sign-flipped
standard-form LP lifts back via `if y i < 0 then -x' i else x' i` to an optimal solution of the
original unrestricted equality-constrained LP with preserved cardinality. -/
theorem isEqLPOptimal_signFlip_of_isStdLPOptimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c y x' : Fin n → ℝ} (hy : IsEqLPOptimal A b c y)
    (hx' : IsStdLPOptimal
      (Matrix.of fun r i ↦ if y i < 0 then -A r i else A r i) b
      (fun i ↦ if y i < 0 then -c i else c i) x') :
    IsEqLPOptimal A b c (fun i ↦ if y i < 0 then -x' i else x' i) ∧
      vecCard (fun i ↦ if y i < 0 then -x' i else x' i) = vecCard x' := by
  have hfeas : IsEqLPFeasible A b (signFlipVec y x') := by
    rw [isEqLPFeasible_iff, ← signFlipMatrix_mulVec]
    exact hx'.1.1
  have hobj_eq : c ⬝ᵥ signFlipVec y x' = c ⬝ᵥ y := by
    have hle1 : c ⬝ᵥ y ≤ c ⬝ᵥ signFlipVec y x' := hy.2 _ hfeas
    have hle2 : signFlipVec y c ⬝ᵥ x' ≤ signFlipVec y c ⬝ᵥ (fun i ↦ |y i|) :=
      hx'.2 _ ⟨by
        change signFlipMatrix y A *ᵥ (fun i ↦ |y i|) = b
        rw [signFlipMatrix_mulVec, signFlipVec_abs_self]
        exact hy.1, fun i ↦ abs_nonneg (y i)⟩
    rw [signFlipVec_dotProduct, signFlipVec_dotProduct, signFlipVec_abs_self] at hle2
    exact le_antisymm hle2 hle1
  have hcard : vecCard (signFlipVec y x') = vecCard x' := by
    simp only [vecCard_def]
    refine Finset.card_bij (fun i _ ↦ i) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro i hi
      have hne : signFlipVec y x' i ≠ 0 := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      dsimp only [signFlipVec] at hne
      split_ifs at hne <;> simpa using hne
    · intro i hi
      have hne : x' i ≠ 0 := (Finset.mem_filter.mp hi).2
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
      dsimp only [signFlipVec]
      split_ifs <;> simpa using hne
  exact ⟨⟨hfeas, fun z hz ↦ hobj_eq.symm ▸ hy.2 z hz⟩, hcard⟩

/-- Minimum ratio `min {x i / d i | x i ≠ 0 ∧ 0 < d i}` used by a single nullspace LP
sparsification step (returning `0` when no such index exists). -/
noncomputable def basicStepRatio {n : ℕ} (x d : Fin n → ℝ) : ℝ := by
  classical
  let supp := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0
  let posIdx := supp.filter fun i : Fin n ↦ 0 < d i
  exact if hpos : posIdx.Nonempty then
    Finset.min' (posIdx.image fun i ↦ x i / d i) (hpos.image _)
  else 0

private lemma exists_nullspace_dir_of_nonneg_card_gt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin n → ℝ} (hm : m < vecCard x) :
    ∃ d : Fin n → ℝ, A *ᵥ d = 0 ∧ (∀ i, x i = 0 → d i = 0) ∧ ∃ i, x i ≠ 0 ∧ 0 < d i := by
  classical
  let supp : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
  have hcard : vecCard x = supp.card := rfl
  let A' : Matrix (Fin m) supp ℝ := Matrix.of fun r j ↦ A r j.1
  let L : (supp → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.mulVecLin A'
  have hdim_dom : Module.finrank ℝ (supp → ℝ) = supp.card := by simp
  have hdim_cod : Module.finrank ℝ (Fin m → ℝ) = m := by simp
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hrng : Module.finrank ℝ (LinearMap.range L) ≤ m :=
      (Submodule.finrank_le (LinearMap.range L)).trans_eq hdim_cod
    omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker L) (by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega)
  have hAu : A' *ᵥ u = 0 := by simpa [L, Matrix.mulVecLin_apply] using LinearMap.mem_ker.mp hu_mem
  have hex_nz : ∃ j : supp, u j ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hu_ne (funext h0)
  obtain ⟨j₀, hj₀⟩ := hex_nz
  let u' : supp → ℝ := if 0 < u j₀ then u else -u
  have hAu' : A' *ᵥ u' = 0 := by
    dsimp only [u']
    split_ifs
    · exact hAu
    · rw [Matrix.mulVec_neg, hAu, neg_zero]
  have hu'_pos : 0 < u' j₀ := by
    dsimp only [u']
    split_ifs with h
    · exact h
    · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hj₀)
  let d : Fin n → ℝ := fun i ↦ if hi : i ∈ supp then u' ⟨i, hi⟩ else 0
  refine ⟨d, ?_, ?_, j₀.1, (Finset.mem_filter.mp j₀.2).2, ?_⟩
  · ext r
    have hsum : (∑ i : Fin n, A r i * d i) = ∑ j : supp, A' r j * u' j := by
      rw [← Finset.sum_subset (s₁ := supp) (Finset.subset_univ supp)]
      · rw [← Finset.sum_coe_sort supp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [d, A', j.2]
      · intro i _ hi
        simp [d, hi]
    change (∑ i : Fin n, A r i * d i) = 0
    rw [hsum]
    exact congrFun hAu' r
  · intro i hi
    have his : i ∉ supp := by simp [supp, hi]
    simp [d, his]
  · simp [d, j₀.2, hu'_pos]

/-- Constructive single-step sparsification for a nonnegative standard-form LP optimal solution `x`
with `m < vecCard x`: pivots along a nonzero nullspace vector `d` supported on `supp(x)` to
produce another primal optimal solution `x'` with strictly smaller cardinality
`vecCard x' < vecCard x` (and matching objective value `c ⬝ᵥ x' = c ⬝ᵥ x`). -/
noncomputable def eqLPSparsifyStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ := by
  classical
  exact if h : ∃ d : Fin n → ℝ,
      A *ᵥ d = 0 ∧ (∀ i, x i = 0 → d i = 0) ∧ ∃ i, x i ≠ 0 ∧ 0 < d i
    then
      let d := Classical.choose h
      x - basicStepRatio x d • d
    else x

/-- Every step `eqLPSparsifyStep A x` from a primal optimal solution `x` with `m < vecCard x`
produces a primal optimal solution with identical objective value and strictly smaller support
cardinality. -/
theorem eqLPSparsifyStep_spec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c x : Fin n → ℝ} (hx : IsStdLPOptimal A b c x)
    (hm : m < vecCard x) :
    IsStdLPOptimal A b c (eqLPSparsifyStep A x) ∧
      c ⬝ᵥ eqLPSparsifyStep A x = c ⬝ᵥ x ∧
      vecCard (eqLPSparsifyStep A x) < vecCard x := by
  classical
  have hex : ∃ d : Fin n → ℝ,
      A *ᵥ d = 0 ∧ (∀ i, x i = 0 → d i = 0) ∧ ∃ i, x i ≠ 0 ∧ 0 < d i :=
    exists_nullspace_dir_of_nonneg_card_gt A hm
  let d := Classical.choose hex
  have hd_spec := Classical.choose_spec hex
  rcases hd_spec with ⟨hAd, hsupp_d, i₀, hi₀_ne, hi₀_pos⟩
  have hstep_eq : eqLPSparsifyStep A x = x - basicStepRatio x d • d := by
    rw [eqLPSparsifyStep, dite_eq_left_of_eq_true (eq_true hex)]
  rw [hstep_eq]
  let supp := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0
  let posIdx := supp.filter fun i : Fin n ↦ 0 < d i
  have hpos_ne : posIdx.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ i₀, hi₀_ne⟩, hi₀_pos⟩⟩
  let t : ℝ := Finset.min' (posIdx.image fun i ↦ x i / d i) (hpos_ne.image _)
  have ht_eq : basicStepRatio x d = t := by
    simp only [basicStepRatio]
    exact dite_eq_left_of_eq_true (eq_true hpos_ne)
  rw [ht_eq]
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ : ∃ j₀ ∈ posIdx, x j₀ / d j₀ = t := by
    simpa [t] using Finset.mem_image.mp (Finset.min'_mem _ (hpos_ne.image fun i ↦ x i / d i))
  have hj₀_supp : x j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₀_mem).1).2
  have hj₀_dpos : 0 < d j₀ := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_xpos : 0 < x j₀ := lt_of_le_of_ne (hx.1.2 j₀) hj₀_supp.symm
  have ht_pos : 0 < t := by rw [← hj₀_eq]; exact div_pos hj₀_xpos hj₀_dpos
  have ht_le : ∀ i ∈ posIdx, t ≤ x i / d i := fun i hi ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
  have hfeas_dir : ∀ s : ℝ, (∀ i, 0 ≤ x i - s • d i) →
      IsStdLPFeasible A b (x - s • d) := fun s hs_nn ↦ by
    refine ⟨?_, hs_nn⟩
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hx.1.1, hAd, smul_zero, sub_zero]
  have hcd_zero : c ⬝ᵥ d = 0 := by
    let negIdx := supp.filter fun i : Fin n ↦ d i < 0
    let eps : ℝ := if hneg : negIdx.Nonempty then
      min (t / 2) ((Finset.min' (negIdx.image fun i ↦ -(x i / d i)) (hneg.image _)) / 2)
    else t / 2
    have heps_pos : 0 < eps := by
      dsimp only [eps]
      split_ifs with hneg
      · refine lt_min (half_pos ht_pos) (half_pos ?_)
        obtain ⟨k, hk_mem, hk_eq⟩ := Finset.mem_image.mp
          (Finset.min'_mem _ (hneg.image fun i ↦ -(x i / d i)))
        rw [← hk_eq]
        have hk_ne : x k ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk_mem).1).2
        have hk_pos : 0 < x k := lt_of_le_of_ne (hx.1.2 k) hk_ne.symm
        have hk_neg : d k < 0 := (Finset.mem_filter.mp hk_mem).2
        exact neg_pos.mpr (div_neg_of_pos_of_neg hk_pos hk_neg)
      · exact half_pos ht_pos
    have heps_le_t : eps ≤ t := by
      dsimp only [eps]
      split_ifs <;> [exact (min_le_left _ _).trans (by linarith); exact by linarith]
    have hplus_nn : ∀ i, 0 ≤ x i - eps • d i := fun i ↦ by
      simp only [smul_eq_mul]
      by_cases hxi : x i = 0
      · have hdi : d i = 0 := hsupp_d i hxi
        simp [hxi, hdi]
      · have his : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
        rcases lt_trichotomy (d i) 0 with hdneg | hd0 | hdpos
        · have : 0 ≤ -(eps * d i) := by nlinarith [heps_pos]
          nlinarith [hx.1.2 i]
        · simp [hd0, hx.1.2 i]
        · have hip : i ∈ posIdx := Finset.mem_filter.mpr ⟨his, hdpos⟩
          have hle_div : eps ≤ x i / d i := heps_le_t.trans (ht_le i hip)
          have hmul := (le_div_iff₀ hdpos).mp hle_div
          linarith
    have hminus_nn : ∀ i, 0 ≤ x i - (-eps) • d i := fun i ↦ by
      simp only [smul_eq_mul, neg_mul, sub_neg_eq_add]
      by_cases hxi : x i = 0
      · have hdi : d i = 0 := hsupp_d i hxi
        simp [hxi, hdi]
      · have his : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
        rcases lt_trichotomy (d i) 0 with hdneg | hd0 | hdpos
        · have hin : i ∈ negIdx := Finset.mem_filter.mpr ⟨his, hdneg⟩
          have hneg_ne : negIdx.Nonempty := ⟨i, hin⟩
          have heps_le_neg : eps ≤ -(x i / d i) := by
            dsimp only [eps]
            rw [dite_eq_left_of_eq_true (eq_true hneg_ne)]
            have hle_min : Finset.min' (negIdx.image fun j ↦ -(x j / d j)) (hneg_ne.image _) ≤
                -(x i / d i) :=
              Finset.min'_le _ _ (Finset.mem_image_of_mem _ hin)
            have hpos_m : 0 ≤ -(x i / d i) := by
              have hxp : 0 ≤ x i := hx.1.2 i
              exact neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos hxp hdneg.le)
            exact (min_le_right _ _).trans (by linarith)
          have hneg_pos : 0 < -d i := neg_pos.mpr hdneg
          have hmul : eps * (-d i) ≤ x i := by
            have := (le_div_iff₀ hneg_pos).mp (by simpa [div_neg] using heps_le_neg)
            linarith
          linarith
        · simp [hd0, hx.1.2 i]
        · nlinarith [hx.1.2 i]
    have hc_plus : c ⬝ᵥ x ≤ c ⬝ᵥ (x - eps • d) := hx.2 _ (hfeas_dir eps hplus_nn)
    have hc_minus : c ⬝ᵥ x ≤ c ⬝ᵥ (x - (-eps) • d) := hx.2 _ (hfeas_dir (-eps) hminus_nn)
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hc_plus hc_minus
    nlinarith
  have hx'_nn : ∀ i, 0 ≤ x i - t • d i := fun i ↦ by
    simp only [smul_eq_mul]
    by_cases hxi : x i = 0
    · have hdi : d i = 0 := hsupp_d i hxi
      simp [hxi, hdi]
    · have his : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
      rcases lt_trichotomy (d i) 0 with hdneg | hd0 | hdpos
      · have hxp : 0 ≤ x i := hx.1.2 i
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le hdneg.le]
      · simp [hd0, hx.1.2 i]
      · have hip : i ∈ posIdx := Finset.mem_filter.mpr ⟨his, hdpos⟩
        have hmul := (le_div_iff₀ hdpos).mp (ht_le i hip)
        linarith
  have hx'_feas := hfeas_dir t hx'_nn
  have hx'_obj : c ⬝ᵥ (x - t • d) = c ⬝ᵥ x := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hcd_zero, mul_zero, sub_zero]
  have hx'_opt : IsStdLPOptimal A b c (x - t • d) :=
    ⟨hx'_feas, fun y hy ↦ hx'_obj ▸ hx.2 y hy⟩
  have hj₀_zero : (x - t • d) j₀ = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hj₀_eq]
    rw [div_mul_cancel₀ _ hj₀_dpos.ne', sub_self]
  have hsub_supp : (Finset.univ.filter fun i ↦ (x - t • d) i ≠ 0) ⊂ supp := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_supp⟩, fun hmem ↦ ?_⟩
      exact (Finset.mem_filter.mp hmem).2 hj₀_zero
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hxi ↦ hi ?_⟩
      have hdi : d i = 0 := hsupp_d i hxi
      simp [hxi, hdi]
  exact ⟨hx'_opt, hx'_obj, Finset.card_lt_card hsub_supp⟩

/-- Fuel-bounded recursive LP sparsification `eqLPSparsifyFuel`: runs `k` iterations of
`eqLPSparsifyStep`. At `k = n`, any optimal solution of a standard-form LP with `m` equality
constraints is reduced to an optimal solution with `vecCard ≤ m`. -/
noncomputable def eqLPSparsifyFuel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → (Fin n → ℝ) → Fin n → ℝ
  | 0, x => x
  | k + 1, x =>
    if m < vecCard x then eqLPSparsifyFuel A k (eqLPSparsifyStep A x) else x

/-- Canonical constructive LP sparsification `eqLPSparsify A x := eqLPSparsifyFuel A n x`. -/
noncomputable def eqLPSparsify {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  eqLPSparsifyFuel A n x

lemma eqLPSparsifyFuel_spec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c : Fin n → ℝ} : ∀ (k : ℕ) {x : Fin n → ℝ},
      IsStdLPOptimal A b c x → vecCard x ≤ m + k →
      IsStdLPOptimal A b c (eqLPSparsifyFuel A k x) ∧
        c ⬝ᵥ eqLPSparsifyFuel A k x = c ⬝ᵥ x ∧
        vecCard (eqLPSparsifyFuel A k x) ≤ m := by
  intro k
  induction k with
  | zero =>
    intro x hx hle
    exact ⟨hx, rfl, hle⟩
  | succ k ih =>
    intro x hx hle
    dsimp only [eqLPSparsifyFuel]
    split_ifs with hm
    · obtain ⟨hx1, hobj1, hcard1⟩ := eqLPSparsifyStep_spec hx hm
      obtain ⟨hx2, hobj2, hcard2⟩ := ih hx1 (by omega)
      exact ⟨hx2, hobj2.trans hobj1, hcard2⟩
    · exact ⟨hx, rfl, not_lt.mp hm⟩

/-- **Standard-form LP sparsification**: from any primal optimal solution `x` of a
standard-form LP with `m` equality constraints, `eqLPSparsify A x` produces a primal optimal
solution with `vecCard ≤ m` and identical objective value in at most `n` pivot steps. -/
theorem isStdLPOptimal_eqLPSparsify {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c x : Fin n → ℝ} (hx : IsStdLPOptimal A b c x) :
    IsStdLPOptimal A b c (eqLPSparsify A x) ∧
      c ⬝ᵥ eqLPSparsify A x = c ⬝ᵥ x ∧
      vecCard (eqLPSparsify A x) ≤ m :=
  eqLPSparsifyFuel_spec n hx ((vecCard_le x).trans (Nat.le_add_left n m))

/-- **Unrestricted equality-constrained LP sparsification from an optimal solution**: given an
optimal solution `y` of `min {cᵀ x | Ax = b}`, there exists an optimal solution `x*` with
`vecCard x* ≤ m` and `c ⬝ᵥ x* = c ⬝ᵥ y`. -/
theorem exists_isEqLPOptimal_vecCard_le_of_optimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c y : Fin n → ℝ} (hy : IsEqLPOptimal A b c y) :
    ∃ xStar : Fin n → ℝ, IsEqLPOptimal A b c xStar ∧ vecCard xStar ≤ m ∧ c ⬝ᵥ xStar = c ⬝ᵥ y := by
  let A_tilde : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun r i ↦ if y i < 0 then -A r i else A r i
  have hy_abs := isStdLPOptimal_signFlip_abs hy
  obtain ⟨hx'_opt, _, hcard'⟩ := isStdLPOptimal_eqLPSparsify hy_abs
  let x' := eqLPSparsify A_tilde (fun i ↦ |y i|)
  obtain ⟨hxStar_opt, hcardStar⟩ := isEqLPOptimal_signFlip_of_isStdLPOptimal hy hx'_opt
  let xStar : Fin n → ℝ := fun i ↦ if y i < 0 then -x' i else x' i
  have hobj : c ⬝ᵥ xStar = c ⬝ᵥ y :=
    le_antisymm (hxStar_opt.2 y hy.1) (hy.2 xStar hxStar_opt.1)
  exact ⟨xStar, hxStar_opt, hcardStar ▸ hcard', hobj⟩

/-- **Unrestricted equality-constrained LP sparsification from boundedness below**: if
`min {cᵀ x | Ax = b}` is feasible and bounded below, then there exists an optimal solution `x*`
with `vecCard x* ≤ m`. -/
theorem exists_isEqLPOptimal_vecCard_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ}
    (hfeas : ∃ y : Fin n → ℝ, IsEqLPFeasible A b y)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {y | IsEqLPFeasible A b y})) :
    ∃ xStar : Fin n → ℝ, IsEqLPOptimal A b c xStar ∧ vecCard xStar ≤ m := by
  let M : Matrix (Fin m ⊕ Fin m) (Fin n) ℝ := Matrix.fromRows A (-A)
  let rhs : Fin m ⊕ Fin m → ℝ := Sum.elim b (-b)
  have hM : ∀ x : Fin n → ℝ, M *ᵥ x ≤ rhs ↔ IsEqLPFeasible A b x := fun x ↦ by
    simp only [M, rhs, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Pi.le_def, isEqLPFeasible_iff]
    constructor
    · intro h
      refine funext fun r ↦ le_antisymm ?_ ?_
      · simpa using h (.inl r)
      · have := h (.inr r); simpa using this
    · intro heq i
      rcases i with r | r
      · simpa using (congrFun heq r).le
      · simpa using (congrFun heq r).symm.le
  have hP : ∃ x, M *ᵥ x ≤ rhs := hfeas.imp fun x hx ↦ (hM x).mpr hx
  have hBddAbove : BddAbove (((-c) ⬝ᵥ ·) '' {x | M *ᵥ x ≤ rhs}) := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨-B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hle : B ≤ c ⬝ᵥ x := hB ⟨x, (hM x).mp hx, rfl⟩
    simpa [neg_dotProduct] using neg_le_neg hle
  obtain ⟨yStar, hyStar, hgreatest⟩ :=
    Matrix.exists_isGreatest_of_bddAbove M rhs (-c) hP hBddAbove
  have hyStar_opt : IsEqLPOptimal A b c yStar := by
    refine ⟨(hM yStar).mp hyStar, fun z hz ↦ ?_⟩
    have hle : (-c) ⬝ᵥ z ≤ (-c) ⬝ᵥ yStar := hgreatest.2 ⟨z, (hM z).mpr hz, rfl⟩
    simpa [neg_dotProduct] using neg_le_neg hle
  obtain ⟨xStar, hxStar_opt, hxStar_card, _⟩ :=
    exists_isEqLPOptimal_vecCard_le_of_optimal hyStar_opt
  exact ⟨xStar, hxStar_opt, hxStar_card⟩

end Papers.arxiv_2207_11299
