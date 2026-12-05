module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Wilming, "Correlations in typicality
   and an affirmative solution to the exact catalytic entropy conjecture", arXiv:2205.08915
   (v1), https://arxiv.org/abs/2205.08915, DOI: https://doi.org/10.22331/q-2022-11-10-858.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Convex.StrictMajorization
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.InformationTheory.Entropy.LogicalEntropy.Entropy
public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Set.Card

/-!
# Classical Majorization and Strictly Schur-Concave Shannon Entropy

This module formalizes the classical probability-distribution majorization, base-2 Shannon entropy,
and support-rank foundations from Henrik Wilming, *"Correlations in typicality and an affirmative
solution to the exact catalytic entropy conjecture"*, `arXiv:2205.08915v1`:

1. **Classical probability distributions, base-2 Shannon entropy, and Hartley entropy**:
   reusing canonical `ProbabilityTheory.IsProbDist` (`TauCeti.probVecSet` on `Fin d`),
   `InformationTheory.finiteShannonEntropy`, and `InformationTheory.shannonEntropyBase2`, we define
   `PermEquivVec`, `vecRank`, and `classicalHartleyEntropy`.
2. **Classical majorization (`p ⪰ q`)**:
   `ClassicalMajorizes` defined via the convex hull of the permutation orbit
   `{r | ∃ σ : Equiv.Perm α, r = p ∘ σ}`, its finite convex-combination characterization
   `classicalMajorizes_iff_exists_perm_weights`, and its equivalence with `TauCeti.MajorizedBy`.
3. **Strict Schur-concavity of Shannon entropy and support-rank monotonicity**:
   under `ClassicalMajorizes p q` for `IsProbDist p`,
   `shannonEntropyBase2 p ≤ shannonEntropyBase2 q` with equality iff `PermEquivVec p q`, and
   `vecRank p ≤ vecRank q`.

## Main declarations

* `Papers.arxiv_2205_08915.PermEquivVec`, `Papers.arxiv_2205_08915.vecRank`,
  `Papers.arxiv_2205_08915.classicalHartleyEntropy`
* `Papers.arxiv_2205_08915.ClassicalMajorizes`,
  `Papers.arxiv_2205_08915.classicalMajorizes_iff_exists_perm_weights`,
  `Papers.arxiv_2205_08915.classicalMajorizes_fin_iff_majorizedBy`,
  `Papers.arxiv_2205_08915.classicalMajorizes_iff_majorizedBy_equiv`
* `Papers.arxiv_2205_08915.ClassicalMajorizes.shannonEntropyBase2_le`,
  `Papers.arxiv_2205_08915.ClassicalMajorizes.shannonEntropyBase2_eq_iff`,
  `Papers.arxiv_2205_08915.ClassicalMajorizes.shannonEntropyBase2_lt_of_not_permEquivVec`,
  `Papers.arxiv_2205_08915.ClassicalMajorizes.vecRank_le`,
  `Papers.arxiv_2205_08915.ClassicalMajorizes.classicalHartleyEntropy_le`

## Source correspondence

Read against `exact_solution_cec.tex` (`arXiv:2205.08915v1`):

* Lines 187–210 (Theorem 2 `\label{thm:classical}` setup, classical majorization, base-2 Shannon
  entropy, and support rank): `PermEquivVec`, `vecRank`, `ClassicalMajorizes`,
  `classicalMajorizes_iff_exists_perm_weights`.
* Lines 311–320 (strict Schur-concavity and Hartley-entropy / rank monotonicity):
  `ClassicalMajorizes.shannonEntropyBase2_le`, `ClassicalMajorizes.shannonEntropyBase2_eq_iff`,
  `ClassicalMajorizes.shannonEntropyBase2_lt_of_not_permEquivVec`,
  `ClassicalMajorizes.vecRank_le`, `ClassicalMajorizes.classicalHartleyEntropy_le`.

## Formalization Notes

None.
-/

public section

open Finset Function InformationTheory ProbabilityTheory

namespace Papers.arxiv_2205_08915

/-! ### 1. Classical probability distributions, Shannon entropy, and Hartley entropy -/

section ProbDistAndEntropy

variable {α β : Type*}

/-- On `Fin d → ℝ`, `ProbabilityTheory.IsProbDist` coincides with `TauCeti.probVecSet d`. -/
theorem isProbDist_iff_mem_probVecSet {d : ℕ} {p : Fin d → ℝ} :
    IsProbDist p ↔ p ∈ TauCeti.probVecSet d := by
  rw [ProbabilityTheory.isProbDist_iff, TauCeti.mem_probVecSet_iff]

/-- Precomposition with a permutation preserves `IsProbDist`. -/
theorem isProbDist_comp_perm [Fintype α] {p : α → ℝ} (hp : IsProbDist p) (σ : Equiv.Perm α) :
    IsProbDist (p ∘ σ) :=
  hp.comp_equiv σ

/-- Two tuples `p, q : α → ℝ` are permutation-equivalent if `q = p ∘ σ` for some permutation
`σ : Equiv.Perm α`. -/
def PermEquivVec (p q : α → ℝ) : Prop := ∃ σ : Equiv.Perm α, q = p ∘ σ

/-- Definitional expansion of `PermEquivVec`. -/
theorem permEquivVec_def {p q : α → ℝ} : PermEquivVec p q ↔ ∃ σ : Equiv.Perm α, q = p ∘ σ := by
  rfl

namespace PermEquivVec

variable {p q r : α → ℝ}

/-- `PermEquivVec` is reflexive. -/
@[refl]
theorem refl (p : α → ℝ) : PermEquivVec p p := ⟨Equiv.refl α, rfl⟩

/-- `PermEquivVec` is symmetric. -/
@[symm]
theorem symm (h : PermEquivVec p q) : PermEquivVec q p := by
  rcases h with ⟨σ, rfl⟩
  exact ⟨σ.symm, by ext a; simp⟩

/-- `PermEquivVec` is transitive. -/
@[trans]
theorem trans (hpq : PermEquivVec p q) (hqr : PermEquivVec q r) : PermEquivVec p r := by
  rcases hpq with ⟨σ₁, rfl⟩
  rcases hqr with ⟨σ₂, rfl⟩
  exact ⟨σ₂.trans σ₁, rfl⟩

/-- Permutation equivalence preserves `IsProbDist`. -/
theorem isProbDist [Fintype α] (h : PermEquivVec p q) (hp : IsProbDist p) : IsProbDist q := by
  rcases h with ⟨σ, rfl⟩
  exact isProbDist_comp_perm hp σ

/-- Permutation-equivalent tuples have equal coordinate sums under any function `f : ℝ → ℝ`. -/
theorem sum_comp_eq [Fintype α] (h : PermEquivVec p q) (f : ℝ → ℝ) :
    ∑ a : α, f (p a) = ∑ a : α, f (q a) := by
  rcases h with ⟨σ, rfl⟩
  exact (Equiv.sum_comp σ (f ∘ p)).symm

end PermEquivVec

/-- Precomposition with an equivalence preserves `PermEquivVec` in both directions. -/
theorem permEquivVec_comp_equiv_iff {p q : α → ℝ} (e : β ≃ α) :
    PermEquivVec (p ∘ e) (q ∘ e) ↔ PermEquivVec p q :=
  ⟨fun ⟨σ, hσ⟩ ↦ ⟨e.symm.trans (σ.trans e), by
    ext a
    simpa [Function.comp_apply] using congr_fun hσ (e.symm a)⟩,
   fun ⟨σ, hσ⟩ ↦ by
    subst hσ
    exact ⟨e.trans (σ.trans e.symm), by ext b; simp [Function.comp_apply]⟩⟩

/-- On `Fin d → ℝ`, `PermEquivVec p q` holds iff `p` and `q` have the same decreasing
rearrangement `TauCeti.decSort`. -/
theorem permEquivVec_fin_iff_decSort_eq {d : ℕ} {p q : Fin d → ℝ} :
    PermEquivVec p q ↔ TauCeti.decSort p = TauCeti.decSort q := by
  rw [permEquivVec_def, TauCeti.decSort_eq_iff_exists_perm]
  exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, by ext i; simp [hσ]⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, by ext i; simp [hσ]⟩⟩

/-- The support rank `vecRank p` of a finite tuple `p : α → ℝ` is the number of nonzero entries
of `p`. -/
noncomputable def vecRank [Fintype α] (p : α → ℝ) : ℕ :=
  let _ := Classical.propDecidable
  (univ.filter fun i : α ↦ p i ≠ 0).card

/-- `vecRank p` equals the cardinality of the `Finset.filter` of nonzero entries of `p`. -/
theorem vecRank_eq_card_filter [Fintype α] (p : α → ℝ) [DecidablePred fun i ↦ p i ≠ 0] :
    vecRank p = (univ.filter fun i : α ↦ p i ≠ 0).card := by
  rw [vecRank]
  congr 1
  ext i
  simp

/-- `vecRank p` equals `Set.ncard {i : α | p i ≠ 0}`. -/
theorem vecRank_def [Fintype α] (p : α → ℝ) : vecRank p = Set.ncard {i : α | p i ≠ 0} := by
  classical
  rw [vecRank_eq_card_filter, ← Set.ncard_coe_finset (univ.filter fun i : α ↦ p i ≠ 0)]
  congr 1
  ext i
  simp

/-- `vecRank` is invariant under precomposition with an equivalence. -/
@[simp]
theorem vecRank_comp_equiv [Fintype α] [Fintype β] (p : α → ℝ) (e : β ≃ α) :
    vecRank (p ∘ e) = vecRank p := by
  classical
  rw [vecRank_eq_card_filter, vecRank_eq_card_filter]
  exact Finset.card_bij (fun b _ ↦ e b) (fun b hb ↦ by simpa using hb)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun a ha ↦ ⟨e.symm a, by simpa using ha, e.apply_symm_apply a⟩)

/-- `vecRank` is invariant under precomposition with a permutation. -/
theorem vecRank_comp_perm [Fintype α] (p : α → ℝ) (σ : Equiv.Perm α) :
    vecRank (p ∘ σ) = vecRank p :=
  vecRank_comp_equiv p σ

/-- Permutation-equivalent tuples have equal support rank. -/
theorem PermEquivVec.vecRank_eq [Fintype α] {p q : α → ℝ} (h : PermEquivVec p q) :
    vecRank p = vecRank q := by
  rcases h with ⟨σ, rfl⟩
  exact (vecRank_comp_perm p σ).symm

/-- Every probability distribution has strictly positive support rank. -/
theorem vecRank_pos_of_isProbDist [Fintype α] {p : α → ℝ} (hp : IsProbDist p) :
    0 < vecRank p := by
  classical
  rw [vecRank_eq_card_filter, Finset.card_pos]
  obtain ⟨i, hi⟩ := hp.exists_pos
  exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi.ne'⟩⟩

/-- The support rank of `p : α → ℝ` is at most `Fintype.card α`. -/
theorem vecRank_le_card [Fintype α] (p : α → ℝ) : vecRank p ≤ Fintype.card α := by
  classical
  rw [vecRank_eq_card_filter]
  exact card_le_univ _

/-- Base-2 Shannon entropy of a finite distribution `p : α → ℝ`. -/
noncomputable def shannonEntropyBase2 [Fintype α] (p : α → ℝ) : ℝ :=
  (Real.log 2)⁻¹ * finiteShannonEntropy p

/-- Relationship between `shannonEntropyBase2` and `finiteShannonEntropy`. -/
theorem shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy [Fintype α] (p : α → ℝ) :
    shannonEntropyBase2 p = (Real.log 2)⁻¹ * finiteShannonEntropy p := by rfl

/-- Explicit `Real.negMulLog` sum formula for `InformationTheory.shannonEntropyBase2`. -/
theorem shannonEntropyBase2_eq_sum_negMulLog [Fintype α] (p : α → ℝ) :
    shannonEntropyBase2 p = (Real.log 2)⁻¹ * ∑ i : α, Real.negMulLog (p i) := by
  rw [shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy,
    finiteShannonEntropy_eq_sum_negMulLog]

/-- Relationship `finiteShannonEntropy p = Real.log 2 * shannonEntropyBase2 p`. -/
theorem finiteShannonEntropy_eq_log_two_mul [Fintype α] (p : α → ℝ) :
    finiteShannonEntropy p = Real.log 2 * shannonEntropyBase2 p := by
  rw [shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy, ← mul_assoc,
    mul_inv_cancel₀ (Real.log_pos one_lt_two).ne', one_mul]

/-- `shannonEntropyBase2` is invariant under precomposition with an equivalence. -/
theorem shannonEntropyBase2_comp_equiv [Fintype α] [Fintype β] (p : α → ℝ) (e : β ≃ α) :
    shannonEntropyBase2 (p ∘ e) = shannonEntropyBase2 p := by
  rw [shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy,
    shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy,
    finiteShannonEntropy_comp_equiv]

/-- Permutation-equivalent tuples have equal `finiteShannonEntropy`. -/
theorem PermEquivVec.finiteShannonEntropy_eq [Fintype α] {p q : α → ℝ} (h : PermEquivVec p q) :
    finiteShannonEntropy p = finiteShannonEntropy q := by
  rw [finiteShannonEntropy_eq_sum_negMulLog, finiteShannonEntropy_eq_sum_negMulLog]
  exact h.sum_comp_eq Real.negMulLog

/-- Permutation-equivalent tuples have equal `shannonEntropyBase2`. -/
theorem PermEquivVec.shannonEntropyBase2_eq [Fintype α] {p q : α → ℝ} (h : PermEquivVec p q) :
    shannonEntropyBase2 p = shannonEntropyBase2 q := by
  rw [shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy,
    shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy, h.finiteShannonEntropy_eq]

/-- `shannonEntropyBase2` is nonnegative on any probability distribution. -/
theorem shannonEntropyBase2_nonneg [Fintype α] {p : α → ℝ} (hp : IsProbDist p) :
    0 ≤ shannonEntropyBase2 p := by
  rw [shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy]
  exact mul_nonneg (inv_nonneg.mpr (Real.log_nonneg one_le_two)) (finiteShannonEntropy_nonneg hp)

/-- `shannonEntropyBase2` of any probability distribution on `α` is at most `log₂ (card α)`. -/
theorem shannonEntropyBase2_le_log_card [Fintype α] {p : α → ℝ} (hp : IsProbDist p) :
    shannonEntropyBase2 p ≤ Real.log (Fintype.card α) / Real.log 2 := by
  rw [shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (finiteShannonEntropy_le_log_card hp)
    (inv_nonneg.mpr (Real.log_nonneg one_le_two))

/-- The classical Hartley entropy (Rényi-0 entropy in base 2) of `p : α → ℝ`,
`H₀(p) = log₂(vecRank p)`. -/
noncomputable def classicalHartleyEntropy [Fintype α] (p : α → ℝ) : ℝ :=
  Real.log (vecRank p : ℝ) / Real.log 2

/-- Definitional expansion of `classicalHartleyEntropy`. -/
theorem classicalHartleyEntropy_def [Fintype α] (p : α → ℝ) :
    classicalHartleyEntropy p = Real.log (vecRank p : ℝ) / Real.log 2 := by rfl

/-- `classicalHartleyEntropy` is invariant under precomposition with an equivalence. -/
@[simp]
theorem classicalHartleyEntropy_comp_equiv [Fintype α] [Fintype β] (p : α → ℝ) (e : β ≃ α) :
    classicalHartleyEntropy (p ∘ e) = classicalHartleyEntropy p := by
  simp [classicalHartleyEntropy]

/-- Permutation-equivalent tuples have equal `classicalHartleyEntropy`. -/
theorem PermEquivVec.classicalHartleyEntropy_eq [Fintype α] {p q : α → ℝ} (h : PermEquivVec p q) :
    classicalHartleyEntropy p = classicalHartleyEntropy q := by
  rw [classicalHartleyEntropy, classicalHartleyEntropy, h.vecRank_eq]

end ProbDistAndEntropy

/-! ### 2. Classical majorization (`p ⪰ q`) -/

section ClassicalMajorization

variable {α β : Type*}

/-- Classical majorization (`p ⪰ q`): `p` majorizes `q` if `q` lies in the convex hull of the
permutation orbit `{r : α → ℝ | ∃ σ : Equiv.Perm α, r = p ∘ σ}`. -/
def ClassicalMajorizes (p q : α → ℝ) : Prop :=
  q ∈ convexHull ℝ {r : α → ℝ | ∃ σ : Equiv.Perm α, r = p ∘ σ}

/-- Definitional expansion of `ClassicalMajorizes`. -/
theorem classicalMajorizes_def {p q : α → ℝ} :
    ClassicalMajorizes p q ↔ q ∈ convexHull ℝ {r : α → ℝ | ∃ σ : Equiv.Perm α, r = p ∘ σ} := by
  rfl

/-- `ClassicalMajorizes p q` is equivalent to membership in the convex hull of
`Set.range (fun σ : Equiv.Perm α ↦ p ∘ σ)`. -/
theorem classicalMajorizes_iff_mem_convexHull_range {p q : α → ℝ} :
    ClassicalMajorizes p q ↔ q ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm α ↦ p ∘ σ) := by
  have hset : {r : α → ℝ | ∃ σ : Equiv.Perm α, r = p ∘ σ} =
      Set.range fun σ : Equiv.Perm α ↦ p ∘ σ := by
    ext r
    simp [eq_comm]
  rw [classicalMajorizes_def, hset]

/-- On `Fin d → ℝ`, `ClassicalMajorizes p q` is equivalent to `TauCeti.MajorizedBy q p`. -/
theorem classicalMajorizes_fin_iff_majorizedBy {d : ℕ} {p q : Fin d → ℝ} :
    ClassicalMajorizes p q ↔ TauCeti.MajorizedBy q p := by
  rw [classicalMajorizes_iff_mem_convexHull_range, TauCeti.majorizedBy_iff_mem_convexHull_perm]

/-- Precomposition with an equivalence `e : β ≃ α` preserves `ClassicalMajorizes`. -/
theorem classicalMajorizes_comp_equiv_iff {p q : α → ℝ} (e : β ≃ α) :
    ClassicalMajorizes (p ∘ e) (q ∘ e) ↔ ClassicalMajorizes p q := by
  rw [classicalMajorizes_iff_mem_convexHull_range, classicalMajorizes_iff_mem_convexHull_range]
  let L : (α → ℝ) →ₗ[ℝ] (β → ℝ) :=
    { toFun := fun r ↦ r ∘ e, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hL_inj : Function.Injective L := fun r₁ r₂ h ↦ by
    ext a
    simpa [L, Function.comp_apply] using congr_fun h (e.symm a)
  have himg : L '' Set.range (fun σ : Equiv.Perm α ↦ p ∘ σ) =
      Set.range (fun τ : Equiv.Perm β ↦ (p ∘ e) ∘ τ) := by
    ext s
    simp only [Set.mem_image, Set.mem_range, L, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨e.trans (σ.trans e.symm), by ext b; simp [Function.comp_apply]⟩
    · rintro ⟨τ, rfl⟩
      exact ⟨p ∘ (e.symm.trans (τ.trans e)), ⟨e.symm.trans (τ.trans e), rfl⟩,
        by ext b; simp [Function.comp_apply]⟩
  rw [← himg, ← L.image_convexHull]
  exact ⟨fun ⟨r, hr, hre⟩ ↦ hL_inj hre ▸ hr, fun hq ↦ ⟨q, hq, rfl⟩⟩

/-- For any equivalence `e : α ≃ Fin d`, `ClassicalMajorizes p q` is equivalent to
`TauCeti.MajorizedBy (q ∘ e.symm) (p ∘ e.symm)`. -/
theorem classicalMajorizes_iff_majorizedBy_equiv {d : ℕ} {p q : α → ℝ} (e : α ≃ Fin d) :
    ClassicalMajorizes p q ↔ TauCeti.MajorizedBy (q ∘ e.symm) (p ∘ e.symm) := by
  rw [← classicalMajorizes_comp_equiv_iff e.symm, classicalMajorizes_fin_iff_majorizedBy]

/-- Explicit finite convex-combination characterization of `ClassicalMajorizes`:
`ClassicalMajorizes p q` holds iff `q` is a convex combination of permutations of `p` with
weights forming a probability distribution `w : Fin m → ℝ` (`0 < m`). -/
theorem classicalMajorizes_iff_exists_perm_weights [Finite α] {p q : α → ℝ} :
    ClassicalMajorizes p q ↔
      ∃ (m : ℕ) (w : Fin m → ℝ) (π : Fin m → Equiv.Perm α),
        0 < m ∧ IsProbDist w ∧ q = fun a ↦ ∑ k : Fin m, w k * p (π k a) := by
  classical
  cases nonempty_fintype α
  constructor
  · intro hq
    let T : Set (α → ℝ) := {y | ∃ W : Equiv.Perm α → ℝ, IsProbDist W ∧
      y = fun a ↦ ∑ σ : Equiv.Perm α, W σ * p (σ a)}
    have hsub : {r : α → ℝ | ∃ σ : Equiv.Perm α, r = p ∘ σ} ⊆ T := by
      rintro _ ⟨σ₀, rfl⟩
      refine ⟨fun σ ↦ if σ = σ₀ then 1 else 0, ?_, by ext a; simp⟩
      rw [ProbabilityTheory.isProbDist_iff]
      exact ⟨fun σ ↦ by split_ifs <;> norm_num, by simp⟩
    have hconv : Convex ℝ T := by
      rintro y₁ ⟨W₁, hW₁, rfl⟩ y₂ ⟨W₂, hW₂, rfl⟩ c₁ c₂ hc₁ hc₂ hc
      refine ⟨fun σ ↦ c₁ * W₁ σ + c₂ * W₂ σ, ?_, ?_⟩
      · rw [ProbabilityTheory.isProbDist_iff]
        refine ⟨fun σ ↦ add_nonneg (mul_nonneg hc₁ (hW₁.nonneg σ))
          (mul_nonneg hc₂ (hW₂.nonneg σ)), ?_⟩
        simp only [sum_add_distrib, ← mul_sum, hW₁.sum_eq_one, hW₂.sum_eq_one, mul_one, hc]
      · ext a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
          ← mul_sum, mul_assoc]
    obtain ⟨W, hW, rfl⟩ := convexHull_min hsub hconv hq
    let e : Fin (Fintype.card (Equiv.Perm α)) ≃ Equiv.Perm α :=
      (Fintype.equivFin (Equiv.Perm α)).symm
    exact ⟨_, W ∘ e, e, Fintype.card_pos, hW.comp_equiv e,
      funext fun a ↦ (Equiv.sum_comp e fun σ ↦ W σ * p (σ a)).symm⟩
  · rintro ⟨m, w, π, _, hw, rfl⟩
    rw [classicalMajorizes_iff_mem_convexHull_range]
    exact mem_convexHull_of_exists_fintype w (fun k ↦ p ∘ π k) hw.nonneg hw.sum_eq_one
      (fun k ↦ Set.mem_range_self (π k)) (by ext a; simp [Finset.sum_apply, smul_eq_mul])

namespace ClassicalMajorizes

variable {p q r : α → ℝ}

/-- `ClassicalMajorizes` is reflexive. -/
@[refl]
theorem refl (p : α → ℝ) : ClassicalMajorizes p p :=
  subset_convexHull ℝ _ ⟨Equiv.refl α, rfl⟩

/-- Any permutation-equivalent tuple is majorized by `p`. -/
theorem of_permEquivVec (h : PermEquivVec p q) : ClassicalMajorizes p q :=
  subset_convexHull ℝ _ h

/-- `ClassicalMajorizes` is transitive. -/
@[trans]
theorem trans [Finite α] (hpq : ClassicalMajorizes p q) (hqr : ClassicalMajorizes q r) :
    ClassicalMajorizes p r := by
  cases nonempty_fintype α
  let e := Fintype.equivFin α
  rw [classicalMajorizes_iff_majorizedBy_equiv e] at hpq hqr ⊢
  exact hqr.trans hpq

/-- Classical majorization preserves the sum of coordinates. -/
theorem sum_eq [Fintype α] (h : ClassicalMajorizes p q) : ∑ a : α, p a = ∑ a : α, q a := by
  let e := Fintype.equivFin α
  have hmaj := (classicalMajorizes_iff_majorizedBy_equiv e).mp h
  calc ∑ a : α, p a = ∑ i, (p ∘ e.symm) i := (Equiv.sum_comp e.symm p).symm
    _ = ∑ i, (q ∘ e.symm) i := hmaj.sum_eq.symm
    _ = ∑ a : α, q a := Equiv.sum_comp e.symm q

/-- Classical majorization preserves convex-set membership of coordinates. -/
theorem mem_of_convex [Finite α] (h : ClassicalMajorizes p q) {I : Set ℝ} (hI : Convex ℝ I)
    (hp : ∀ a, p a ∈ I) (a : α) : q a ∈ I := by
  cases nonempty_fintype α
  let e := Fintype.equivFin α
  have hmaj := (classicalMajorizes_iff_majorizedBy_equiv e).mp h
  simpa [Function.comp_apply] using hmaj.mem_of_convex hI (fun i ↦ hp (e.symm i)) (e a)

/-- Classical majorization maps probability distributions to probability distributions. -/
theorem isProbDist [Fintype α] (h : ClassicalMajorizes p q) (hp : IsProbDist p) : IsProbDist q := by
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨h.mem_of_convex (convex_Ici 0) fun a ↦ hp.nonneg a, h.sum_eq.symm.trans hp.sum_eq_one⟩

end ClassicalMajorizes

/-- Antisymmetry of classical majorization up to permutation:
`ClassicalMajorizes p q ∧ ClassicalMajorizes q p ↔ PermEquivVec p q`. -/
theorem classicalMajorizes_antisymm_iff [Finite α] {p q : α → ℝ} :
    ClassicalMajorizes p q ∧ ClassicalMajorizes q p ↔ PermEquivVec p q := by
  cases nonempty_fintype α
  let e := Fintype.equivFin α
  rw [classicalMajorizes_iff_majorizedBy_equiv e, classicalMajorizes_iff_majorizedBy_equiv e,
    and_comm, TauCeti.majorizedBy_antisymm_iff, ← permEquivVec_comp_equiv_iff e.symm,
    permEquivVec_def]
  exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, by ext i; simp [hσ]⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, by ext i; simp [hσ]⟩⟩

end ClassicalMajorization

/-! ### 3. Strict Schur-concavity of Shannon entropy and rank monotonicity -/

section SchurConcavityAndRank

variable {α : Type*} [Fintype α] {p q : α → ℝ}

namespace ClassicalMajorizes

/-- Schur-concavity of `finiteShannonEntropy` (in nats): if `IsProbDist p` and
`ClassicalMajorizes p q`, then `finiteShannonEntropy p ≤ finiteShannonEntropy q`. -/
theorem finiteShannonEntropy_le (hmaj : ClassicalMajorizes p q) (hp : IsProbDist p) :
    finiteShannonEntropy p ≤ finiteShannonEntropy q := by
  let e := Fintype.equivFin α
  have hmaj' := (classicalMajorizes_iff_majorizedBy_equiv e).mp hmaj
  rw [← finiteShannonEntropy_comp_equiv e.symm p, ← finiteShannonEntropy_comp_equiv e.symm q,
    finiteShannonEntropy_eq_sum_negMulLog, finiteShannonEntropy_eq_sum_negMulLog]
  exact hmaj'.sum_comp_ge_of_concaveOn Real.concaveOn_negMulLog
    fun i ↦ (hp.comp_equiv e.symm).nonneg i

/-- Schur-concavity of base-2 Shannon entropy: if `IsProbDist p` and `ClassicalMajorizes p q`, then
`shannonEntropyBase2 p ≤ shannonEntropyBase2 q`. -/
theorem shannonEntropyBase2_le (hmaj : ClassicalMajorizes p q) (hp : IsProbDist p) :
    shannonEntropyBase2 p ≤ shannonEntropyBase2 q := by
  rw [shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy,
    shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy]
  exact mul_le_mul_of_nonneg_left (hmaj.finiteShannonEntropy_le hp)
    (inv_nonneg.mpr (Real.log_nonneg one_le_two))

/-- Equality characterization for `finiteShannonEntropy` under classical majorization: if
`IsProbDist p` and `ClassicalMajorizes p q`, then
`finiteShannonEntropy p = finiteShannonEntropy q ↔ PermEquivVec p q`. -/
theorem finiteShannonEntropy_eq_iff (hmaj : ClassicalMajorizes p q) (hp : IsProbDist p) :
    finiteShannonEntropy p = finiteShannonEntropy q ↔ PermEquivVec p q := by
  let e := Fintype.equivFin α
  have hmaj' := (classicalMajorizes_iff_majorizedBy_equiv e).mp hmaj
  rw [← finiteShannonEntropy_comp_equiv e.symm p, ← finiteShannonEntropy_comp_equiv e.symm q,
    finiteShannonEntropy_eq_sum_negMulLog, finiteShannonEntropy_eq_sum_negMulLog, eq_comm,
    hmaj'.sum_comp_eq_iff_decSort_eq_of_strictConcaveOn Real.strictConcaveOn_negMulLog
      (fun i ↦ (hp.comp_equiv e.symm).nonneg i),
    eq_comm, ← permEquivVec_fin_iff_decSort_eq, permEquivVec_comp_equiv_iff e.symm]

/-- Equality characterization for base-2 Shannon entropy under classical majorization: if
`IsProbDist p` and `ClassicalMajorizes p q`, then
`shannonEntropyBase2 p = shannonEntropyBase2 q ↔ PermEquivVec p q`. -/
theorem shannonEntropyBase2_eq_iff (hmaj : ClassicalMajorizes p q) (hp : IsProbDist p) :
    shannonEntropyBase2 p = shannonEntropyBase2 q ↔ PermEquivVec p q := by
  have hlog2 : (Real.log 2)⁻¹ ≠ 0 := inv_ne_zero (Real.log_pos one_lt_two).ne'
  rw [shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy,
    shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy, mul_right_inj' hlog2,
    hmaj.finiteShannonEntropy_eq_iff hp]

/-- Strict Schur-concavity of base-2 Shannon entropy: if `IsProbDist p`, `ClassicalMajorizes p q`,
and `¬ PermEquivVec p q`, then `shannonEntropyBase2 p < shannonEntropyBase2 q`. -/
theorem shannonEntropyBase2_lt_of_not_permEquivVec (hmaj : ClassicalMajorizes p q)
    (hp : IsProbDist p) (hnp : ¬ PermEquivVec p q) :
    shannonEntropyBase2 p < shannonEntropyBase2 q :=
  lt_of_le_of_ne (hmaj.shannonEntropyBase2_le hp)
    (fun heq ↦ hnp ((hmaj.shannonEntropyBase2_eq_iff hp).mp heq))

/-- Support-rank monotonicity under classical majorization: if `IsProbDist p` and
`ClassicalMajorizes p q`, then `vecRank p ≤ vecRank q`. -/
theorem vecRank_le (hmaj : ClassicalMajorizes p q) (hp : IsProbDist p) :
    vecRank p ≤ vecRank q := by
  classical
  obtain ⟨m, w, π, _, hw, rfl⟩ := classicalMajorizes_iff_exists_perm_weights.mp hmaj
  obtain ⟨k₀, hk₀⟩ := hw.exists_pos
  rw [← vecRank_comp_perm p (π k₀), vecRank_eq_card_filter, vecRank_eq_card_filter]
  refine card_le_card fun a ha ↦ ?_
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at ha ⊢
  have hterm_pos : 0 < w k₀ * p (π k₀ a) :=
    mul_pos hk₀ (lt_of_le_of_ne (hp.nonneg (π k₀ a)) (Ne.symm ha))
  exact (hterm_pos.trans_le (single_le_sum
    (fun k _ ↦ mul_nonneg (hw.nonneg k) (hp.nonneg (π k a))) (mem_univ k₀))).ne'

/-- Hartley-entropy monotonicity under classical majorization: if `IsProbDist p` and
`ClassicalMajorizes p q`, then `classicalHartleyEntropy p ≤ classicalHartleyEntropy q`. -/
theorem classicalHartleyEntropy_le (hmaj : ClassicalMajorizes p q) (hp : IsProbDist p) :
    classicalHartleyEntropy p ≤ classicalHartleyEntropy q := by
  rw [classicalHartleyEntropy, classicalHartleyEntropy]
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
  exact Real.log_le_log (Nat.cast_pos.mpr (vecRank_pos_of_isProbDist hp))
    (Nat.cast_le.mpr (hmaj.vecRank_le hp))

end ClassicalMajorizes

end SchurConcavityAndRank

end Papers.arxiv_2205_08915

end
