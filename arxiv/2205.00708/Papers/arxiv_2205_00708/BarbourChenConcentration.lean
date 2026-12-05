module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.KolmogorovGaussian
public import PaperLib.Probability.SteinMethod.CombinatorialCLT.BerryEsseen
public import Papers.arxiv_2205_00708.PermHigherOrder

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Barbour–Chen Concentration, High-Dimensional Combinatorial CLT, and Finite Population Statistics

Formalizes Section 2.4 (`t2.2`), Section 7 (`e7.19`, `l7.3`, `e7.21`–`e7.26`, Remark `r7.8`
`e7.28`–`e7.30`), and Appendix A (`ea.1`–`ea.17`, Sublemma `sbla.1`, `ea.19`) of
`arXiv:2205.00708v3`.

## Main declarations

- `permWStat`, `permHigherRemainder`, `hoeffdingBeta`, `hoeffdingLambda`,
  `permWStat_eq_one_add_permHigherRemainder`, `isDoublyCenteredMatrix_of_hoeffding`,
  `permWStatTerm_one_eq_permLinearStat`.
- `condExp_permPair_trunc_eq_permTruncatedCondVar` (`ea.19`),
  `le_integral_permTruncatedCondVar_permPair` (`ea.3`),
  `variance_permTruncatedCondVar_permPair_le`, `variance_permTruncatedCondVar_permPair_le_paper`
  (`sbla.1` `ea.4`).
- `barbour_chen_perm_concentration` (Lemma `l7.3`, `e7.20`).
- `high_dim_combinatorial_clt` (Theorem `t2.2`, `e2.7`), `high_dim_combinatorial_clt_gaussianReal`.
- `finPopAlpha`, `finPopTensor`, `isHoeffdingTensor_finPopTensor`, `permWStat_finPopTensor_eq`
  (`e7.29`), `finite_population_clt` (`r7.8` repaired `e7.30`),
  `counterexample_remark78_first_term`.
- `high_dim_combinatorial_clt_witness`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Total `W`-Statistic, Higher-Order Remainder, and Parameters -/

section WStatDefinitions
variable {n : ℕ}

/-- Total order-`d` permutation `W`-statistic `∑_{s=1}^d permWStatTerm (ξ s) π` (`(e2.3)`). -/
def permWStat (d : ℕ) (ξ : ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) : ℝ := ∑ s ∈ Finset.Icc 1 d, permWStatTerm (ξ s) π
theorem permWStat_def (d : ℕ) (ξ : ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) : permWStat d ξ π = ∑ s ∈ Finset.Icc 1 d, permWStatTerm (ξ s) π := rfl
@[simp, grind =] lemma permWStat_apply (d : ℕ)
    (ξ : ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    permWStat d ξ π = ∑ s ∈ Finset.Icc 1 d, permWStatTerm (ξ s) π := rfl

/-- Higher-order remainder `Θ(π) = ∑_{s=2}^d permWStatTerm (ξ s) π` (`(e7.19)`). -/
def permHigherRemainder (d : ℕ) (ξ : ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) : ℝ := ∑ s ∈ Finset.Icc 2 d, permWStatTerm (ξ s) π
theorem permHigherRemainder_def (d : ℕ) (ξ : ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) :
    permHigherRemainder d ξ π = ∑ s ∈ Finset.Icc 2 d, permWStatTerm (ξ s) π := rfl
@[simp, grind =] lemma permHigherRemainder_apply (d : ℕ)
    (ξ : ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    permHigherRemainder d ξ π = ∑ s ∈ Finset.Icc 2 d, permWStatTerm (ξ s) π := rfl

/-- Decomposition `W(π) = Ξ_1(π) + Θ(π)` for every `1 ≤ d`. -/
theorem permWStat_eq_one_add_permHigherRemainder {d : ℕ} (hd : 1 ≤ d)
    (ξ : ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    permWStat d ξ π = permWStatTerm (ξ 1) π + permHigherRemainder d ξ π := by
  rw [permWStat_apply, permHigherRemainder_apply, show Finset.Icc 1 d = insert 1 (Finset.Icc 2 d)
      from by ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 d)]

/-- Order-`s` squared Frobenius parameter `β_s = ∑_{i, p ∈ [n]^s} ξ_s(i, p)^2` (`(e2.6)`). -/
def hoeffdingBeta (s : ℕ) (ξs : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) : ℝ :=
  ∑ i : Fin s → Fin n, ∑ p : Fin s → Fin n, ξs i p ^ 2
theorem hoeffdingBeta_def (s : ℕ) (ξs : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) :
    hoeffdingBeta s ξs = ∑ i : Fin s → Fin n, ∑ p : Fin s → Fin n, ξs i p ^ 2 := rfl
@[simp, grind =] lemma hoeffdingBeta_apply (s : ℕ)
    (ξs : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) :
    hoeffdingBeta s ξs = ∑ i : Fin s → Fin n, ∑ p : Fin s → Fin n, ξs i p ^ 2 := rfl
theorem hoeffdingBeta_nonneg (s : ℕ) (ξs : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) :
    0 ≤ hoeffdingBeta s ξs := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Order-one cubic parameter `Λ = ∑_{i, j ∈ [n]} |ξ_1(i, j)|^3` (`(e7.2)`). -/
def hoeffdingLambda (ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |ξ₁ (fun _ ↦ i) (fun _ ↦ j)| ^ 3
theorem hoeffdingLambda_def (ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ) :
    hoeffdingLambda ξ₁ = ∑ i : Fin n, ∑ j : Fin n, |ξ₁ (fun _ ↦ i) (fun _ ↦ j)| ^ 3 := rfl
@[simp, grind =] lemma hoeffdingLambda_apply (ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ) :
    hoeffdingLambda ξ₁ = ∑ i : Fin n, ∑ j : Fin n, |ξ₁ (fun _ ↦ i) (fun _ ↦ j)| ^ 3 := rfl
theorem hoeffdingLambda_nonneg (ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ) :
    0 ≤ hoeffdingLambda ξ₁ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Equality between `hoeffdingLambda ξ₁` and the tuple-indexed cubic sum over `Fin 1 → Fin n`. -/
theorem hoeffdingLambda_eq_sum_tuple (ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ) :
    hoeffdingLambda ξ₁ = ∑ i : Fin 1 → Fin n, ∑ p : Fin 1 → Fin n, |ξ₁ i p| ^ 3 := by
  rw [hoeffdingLambda_apply, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm]; rfl

/-- Equality between `hoeffdingBeta 1 ξ₁` and the matrix-indexed squared Frobenius sum. -/
theorem hoeffdingBeta_one_eq_sum_fin (ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ) :
    hoeffdingBeta 1 ξ₁ = ∑ i : Fin n, ∑ j : Fin n, ξ₁ (fun _ ↦ i) (fun _ ↦ j) ^ 2 := by
  rw [hoeffdingBeta_apply, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm]; rfl

/-- Order-one Hoeffding tensors induce doubly centered `n × n` matrices. -/
theorem isDoublyCenteredMatrix_of_hoeffding (hn : 1 ≤ n)
    {ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ} (hξ : IsHoeffdingTensor ξ₁) :
    IsDoublyCenteredMatrix (fun i j : Fin n ↦ ξ₁ (fun _ ↦ i) (fun _ ↦ j)) := by
  rw [isDoublyCenteredMatrix_iff]
  have hupd := (isHoeffdingTensor_iff_sum_update (by omega : 0 < n)).mp hξ
  have hu : ∀ x : Fin n, Function.update (fun _ : Fin 1 ↦ (⟨0, hn⟩ : Fin n)) 0 x = fun _ ↦ x :=
    fun _ ↦ funext fun r ↦ by fin_cases r; simp
  exact ⟨fun i ↦ by simpa [hu] using (hupd 0 (fun _ ↦ i) (fun _ ↦ ⟨0, hn⟩)).2,
         fun j ↦ by simpa [hu] using (hupd 0 (fun _ ↦ ⟨0, hn⟩) (fun _ ↦ j)).1⟩

/-- Exact identification of `permWStatTerm ξ₁` with `permLinearStat` on the induced matrix. -/
theorem permWStatTerm_one_eq_permLinearStat (ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) :
    permWStatTerm ξ₁ π = permLinearStat (fun i j ↦ ξ₁ (fun _ ↦ i) (fun _ ↦ j)) π :=
  permWStatTerm_one_eq_sum ξ₁ π

/-- For `2 ≤ n`, any normalized order-one tensor (`β₁ = n - 1`) has strictly positive `Λ`. -/
theorem hoeffdingLambda_pos_of_beta_eq (hn : 2 ≤ n)
    {ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ}
    (hβ : hoeffdingBeta 1 ξ₁ = (n : ℝ) - 1) : 0 < hoeffdingLambda ξ₁ := by
  by_contra hnot; push Not at hnot
  have hΛ0 : hoeffdingLambda ξ₁ = 0 := le_antisymm hnot (hoeffdingLambda_nonneg ξ₁)
  have hall : ∀ i j : Fin n, ξ₁ (fun _ ↦ i) (fun _ ↦ j) = 0 := fun i j ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by positivity).mp hΛ0 i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hi j (by simp)
    exact abs_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [abs_nonneg (ξ₁ (fun _ ↦ i) (fun _ ↦ j))]))
  have hβ0 : hoeffdingBeta 1 ξ₁ = 0 := by rw [hoeffdingBeta_one_eq_sum_fin]; simp [hall]
  linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]

private lemma isHoeffdingTensor_const_mul {s : ℕ}
    {ξs : (Fin s → Fin n) → (Fin s → Fin n) → ℝ} (c : ℝ) (hξ : IsHoeffdingTensor ξs) :
    IsHoeffdingTensor (fun i p ↦ c * ξs i p) := by
  rw [isHoeffdingTensor_iff]; intro r j₀ q₀ i₀ p₀
  have h := (isHoeffdingTensor_iff.mp hξ) r j₀ q₀ i₀ p₀
  exact ⟨by rw [← Finset.mul_sum, h.1, mul_zero], by rw [← Finset.mul_sum, h.2, mul_zero]⟩

end WStatDefinitions

/-! ## Sublemma `sbla.1` (`(ea.4)`) and Truncated Conditional Variance Bridge -/

section TruncatedCondVarBridge
variable {n : ℕ}

private lemma sum_permPair_trunc_eq (ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ) (δ : ℝ)
    (π : Equiv.Perm (Fin n)) :
    ∑ i₁ : Fin n, ∑ i₂ : Fin n,
        |permWStatTerm ξ₁ (permPairPi₁ (π, (i₁, i₂))) -
          permWStatTerm ξ₁ (permPairPi₂ (π, (i₁, i₂)))| *
          min |permWStatTerm ξ₁ (permPairPi₁ (π, (i₁, i₂))) -
            permWStatTerm ξ₁ (permPairPi₂ (π, (i₁, i₂)))| δ =
      ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        |permTransDiff (fun i j ↦ ξ₁ (fun _ ↦ i) (fun _ ↦ j)) i₁ i₂ (π i₁) (π i₂)| *
          min |permTransDiff (fun i j ↦ ξ₁ (fun _ ↦ i) (fun _ ↦ j)) i₁ i₂ (π i₁) (π i₂)| δ :=
  Finset.sum_congr rfl fun i₁ _ ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
      show |permWStatTerm ξ₁ (permPairPi₁ (π, (i₁, i₁))) -
        permWStatTerm ξ₁ (permPairPi₂ (π, (i₁, i₁)))| * _ = 0 by
        simp [permPairPi₁_apply, permPairPi₂_apply], zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [permPairPi₁_apply, permPairPi₂_apply, permWStatTerm_one_eq_permLinearStat,
        permLinearStat_sub_swap]

variable [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]

/-- Equation `(ea.19)`: `(n / 4) * E[|Ξ_1 - Ξ_1'| * min |Ξ_1 - Ξ_1'| δ | π_1]` agrees a.e.
with `permTruncatedCondVar a δ ∘ permPairPi₁` on `PermPairSpace n` (`1 ≤ n`). -/
theorem condExp_permPair_trunc_eq_permTruncatedCondVar (hn : 1 ≤ n)
    (ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ) (δ : ℝ) :
    (fun x ↦ ((n : ℝ) / 4) *
      (permPairMeasure n)[fun y ↦
          |permWStatTerm ξ₁ (permPairPi₁ y) - permWStatTerm ξ₁ (permPairPi₂ y)| *
            min |permWStatTerm ξ₁ (permPairPi₁ y) - permWStatTerm ξ₁ (permPairPi₂ y)| δ |
        MeasurableSpace.comap permPairPi₁ inferInstance] x)
      =ᵐ[permPairMeasure n]
    (fun x ↦ permTruncatedCondVar (fun i j ↦ ξ₁ (fun _ ↦ i) (fun _ ↦ j)) δ (permPairPi₁ x)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  filter_upwards [condExp_permPairPi₁ hn (fun y ↦
      |permWStatTerm ξ₁ (permPairPi₁ y) - permWStatTerm ξ₁ (permPairPi₂ y)| *
        min |permWStatTerm ξ₁ (permPairPi₁ y) - permWStatTerm ξ₁ (permPairPi₂ y)| δ)] with x hx
  rw [hx, permTruncatedCondVar_apply, sum_permPair_trunc_eq, permPairPi₁_apply]; field_simp [hn0]

/-- Equation `(ea.3)`: for `2 ≤ n`, a normalized order-one Hoeffding tensor `ξ₁` (`β₁ = n - 1`),
and `δ = 16 * Λ / n`, `3 / 4 ≤ E[η_δ]` under `permPairMeasure n`. -/
theorem le_integral_permTruncatedCondVar_permPair (hn : 2 ≤ n)
    {ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ} (hξ : IsHoeffdingTensor ξ₁)
    (hβ : hoeffdingBeta 1 ξ₁ = (n : ℝ) - 1) :
    (3 / 4 : ℝ) ≤ ∫ x, permTruncatedCondVar (fun i j ↦ ξ₁ (fun _ ↦ i) (fun _ ↦ j))
      (16 * hoeffdingLambda ξ₁ / (n : ℝ)) (permPairPi₁ x) ∂(permPairMeasure n) := by
  let a : Fin n → Fin n → ℝ := fun i j ↦ ξ₁ (fun _ ↦ i) (fun _ ↦ j)
  have hΛ_pos := hoeffdingLambda_pos_of_beta_eq hn hβ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  change (3 / 4 : ℝ) ≤ ∫ x, permTruncatedCondVar a _ (permPairPi₁ x) ∂(permPairMeasure n)
  rw [← integral_map measurable_permPairPi₁.aemeasurable
    (measurable_permTruncatedCondVar a _).aestronglyMeasurable, map_permPairPi₁ (by omega : 1 ≤ n)]
  have hle := le_integral_permTruncatedCondVar hn
    (isDoublyCenteredMatrix_of_hoeffding (by omega) hξ)
    ((hoeffdingBeta_one_eq_sum_fin ξ₁).symm.trans hβ)
    (by positivity : 0 < 16 * hoeffdingLambda ξ₁ / (n : ℝ))
  have hEq : 4 * (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) /
      ((n : ℝ) * (16 * hoeffdingLambda ξ₁ / (n : ℝ))) = 1 / 4 := by
    change 4 * hoeffdingLambda ξ₁ / ((n : ℝ) * (16 * hoeffdingLambda ξ₁ / (n : ℝ))) = 1 / 4
    field_simp [hn_pos.ne', hΛ_pos.ne']; norm_num
  linarith

/-- Sharp Sublemma `sbla.1` on `PermPairSpace n`: `Var(η_δ) ≤ (9 / 2) * δ^2`. -/
theorem variance_permTruncatedCondVar_permPair_le (hn : 2 ≤ n)
    {ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ} (hξ : IsHoeffdingTensor ξ₁)
    (hβ : hoeffdingBeta 1 ξ₁ = (n : ℝ) - 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    variance (fun x ↦ permTruncatedCondVar (fun i j ↦ ξ₁ (fun _ ↦ i) (fun _ ↦ j)) δ
      (permPairPi₁ x)) (permPairMeasure n) ≤ (9 / 2 : ℝ) * δ ^ 2 := by
  let a : Fin n → Fin n → ℝ := fun i j ↦ ξ₁ (fun _ ↦ i) (fun _ ↦ j)
  rw [show variance (fun x ↦ permTruncatedCondVar a δ (permPairPi₁ x)) (permPairMeasure n) =
      variance (permTruncatedCondVar a δ) (Equiv.Perm.uniformMeasure (Fin n)) from by
    rw [← map_permPairPi₁ (by omega : 1 ≤ n),
      variance_map (measurable_permTruncatedCondVar a δ).aemeasurable
        measurable_permPairPi₁.aemeasurable]; rfl]
  exact variance_permTruncatedCondVar_le hn (isDoublyCenteredMatrix_of_hoeffding (by omega) hξ)
    ((hoeffdingBeta_one_eq_sum_fin ξ₁).symm.trans hβ) hδ

/-- Sublemma `sbla.1` (`(ea.4)`): `Var(η_δ) ≤ 2^9 * δ^2` on `PermPairSpace n`. -/
theorem variance_permTruncatedCondVar_permPair_le_paper (hn : 2 ≤ n)
    {ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ} (hξ : IsHoeffdingTensor ξ₁)
    (hβ : hoeffdingBeta 1 ξ₁ = (n : ℝ) - 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    variance (fun x ↦ permTruncatedCondVar (fun i j ↦ ξ₁ (fun _ ↦ i) (fun _ ↦ j)) δ
      (permPairPi₁ x)) (permPairMeasure n) ≤ (2 : ℝ) ^ 9 * δ ^ 2 :=
  (variance_permTruncatedCondVar_permPair_le hn hξ hβ hδ).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg δ))

end TruncatedCondVarBridge

/-! ## Barbour–Chen Randomized Concentration Inequality (Lemma `l7.3`) -/

section BarbourChenConcentration
variable {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

private lemma integral_mul_abs_le_sqrt_mul_sqrt_permPair (hn : 1 ≤ n)
    (f g : PermPairSpace n → ℝ) :
    ∫ x, |f x| * |g x| ∂(permPairMeasure n) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂(permPairMeasure n)) *
        Real.sqrt (∫ x, g x ^ 2 ∂(permPairMeasure n)) := by
  have hc : 0 ≤ (1 : ℝ) / ((n : ℝ) ^ 2 * (n.factorial : ℝ)) := by positivity
  simp_rw [integral_permPairMeasure hn, ← Fintype.sum_prod_type']
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (PermPairSpace n))
    (fun x ↦ |f x|) (fun x ↦ |g x|)
  simp only [sq_abs] at hcs
  exact (mul_le_mul_of_nonneg_left hcs hc).trans_eq <| by
    rw [Real.sqrt_mul hc, Real.sqrt_mul hc, mul_mul_mul_comm, Real.mul_self_sqrt hc]

private lemma sqrt_integral_sum_sq_le_sum_sqrt_permPair {ι : Type*} (hn : 1 ≤ n) (S : Finset ι)
    (F : ι → PermPairSpace n → ℝ) :
    Real.sqrt (∫ x, (∑ s ∈ S, F s x) ^ 2 ∂(permPairMeasure n)) ≤
      ∑ s ∈ S, Real.sqrt (∫ x, F s x ^ 2 ∂(permPairMeasure n)) := by
  refine (Real.sqrt_le_sqrt ?_).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
  have hexp : ∫ x, (∑ s ∈ S, F s x) ^ 2 ∂(permPairMeasure n) =
      ∫ x, ∑ s ∈ S, ∑ t ∈ S, F s x * F t x ∂(permPairMeasure n) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum])
  calc ∫ x, (∑ s ∈ S, F s x) ^ 2 ∂(permPairMeasure n)
      = ∑ s ∈ S, ∑ t ∈ S, ∫ x, F s x * F t x ∂(permPairMeasure n) := by
        rw [hexp, integral_finsetSum _ fun _ _ ↦ integrable_permPairMeasure _]
        exact Finset.sum_congr rfl fun _ _ ↦
          integral_finsetSum _ fun _ _ ↦ integrable_permPairMeasure _
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, Real.sqrt (∫ x, F s x ^ 2 ∂(permPairMeasure n)) *
          Real.sqrt (∫ x, F t x ^ 2 ∂(permPairMeasure n)) :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦
          (integral_mono (integrable_permPairMeasure _) (integrable_permPairMeasure _)
            fun _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)).trans
            (integral_mul_abs_le_sqrt_mul_sqrt_permPair hn (F s) (F t))
    _ = _ := by simp_rw [sq, Finset.sum_mul, Finset.mul_sum]

private noncomputable def bcTestFn (z δ t x : ℝ) : ℝ :=
  if x ≤ z - δ then -(t / 2 + δ) else if x ≤ z + t + δ then -t / 2 + x - z else t / 2 + δ
private lemma abs_bcTestFn_le (z : ℝ) {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t) (x : ℝ) :
    |bcTestFn z δ t x| ≤ δ + t / 2 := by
  unfold bcTestFn; rw [abs_le]; split_ifs <;> constructor <;> linarith
private lemma bcTestFn_mono {z δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t) :
    Monotone (bcTestFn z δ t) := fun _ _ _ ↦ by unfold bcTestFn; split_ifs <;> linarith
private lemma abs_bcTestFn_sub_param_le {z δ t₁ t₂ : ℝ} (x : ℝ) :
    |bcTestFn z δ t₁ x - bcTestFn z δ t₂ x| ≤ |t₁ - t₂| / 2 := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm (bcTestFn z δ t₁ x), abs_sub_comm t₁ t₂]; exact this (le_of_not_ge hle)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, abs_le]
  unfold bcTestFn; split_ifs <;> constructor <;> linarith

private lemma bcTestFn_lower {z δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (x y : ℝ) :
    (if z ≤ x ∧ x ≤ z + t then (1 : ℝ) else 0) * (|y - x| * min |y - x| δ) ≤
      (y - x) * (bcTestFn z δ t y - bcTestFn z δ t x) := by
  split_ifs with hx
  · rw [one_mul]
    have hfx : bcTestFn z δ t x = -t / 2 + x - z := by
      unfold bcTestFn; split_ifs <;> [linarith; rfl; linarith]
    rcases le_or_gt x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hxy)
      rw [hfx]; unfold bcTestFn; split_ifs
      · linarith
      · exact (min_le_left _ _).trans_eq (by ring)
      · exact (min_le_right _ _).trans (by linarith)
    · rw [abs_of_neg (sub_neg.mpr hyx), neg_sub,
        show (y - x) * (bcTestFn z δ t y - bcTestFn z δ t x) =
          (x - y) * (bcTestFn z δ t x - bcTestFn z δ t y) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hyx.le)
      rw [hfx]; unfold bcTestFn; split_ifs
      · exact (min_le_right _ _).trans (by linarith)
      · exact (min_le_left _ _).trans_eq (by ring)
      · linarith
  · rw [zero_mul]; rcases le_or_gt x y with hxy | hyx
    · exact mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (bcTestFn_mono hδ.le ht hxy))
    · exact (mul_nonneg (sub_nonneg.mpr hyx.le)
        (sub_nonneg.mpr (bcTestFn_mono hδ.le ht hyx.le))).trans_eq (by ring)

private lemma bcUpper_L_Tdiff_le {d : ℕ} (hd : 1 ≤ d) (hn : 4 * d ^ 2 ≤ n)
    {ξ : ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ}
    (hξ : ∀ s ∈ Finset.Icc 1 d, IsHoeffdingTensor (ξ s))
    (hβ₁ : hoeffdingBeta 1 (ξ 1) = (n : ℝ) - 1) (z δ : ℝ) (hδ : 0 < δ) :
    let Ξ₁ := fun x : PermPairSpace n ↦ permWStatTerm (ξ 1) (permPairPi₁ x)
    let Ξ₁' := fun x : PermPairSpace n ↦ permWStatTerm (ξ 1) (permPairPi₂ x)
    let Θ := fun x : PermPairSpace n ↦ permHigherRemainder d ξ (permPairPi₁ x)
    let Θ' := fun x : PermPairSpace n ↦ permHigherRemainder d ξ (permPairPi₂ x)
    let F := fun x : PermPairSpace n ↦ bcTestFn z δ |Θ x| (Ξ₁ x)
    let Fswap := fun x : PermPairSpace n ↦ bcTestFn z δ |Θ' x| (Ξ₁ x)
    let R := Real.exp d * ((2 * d).factorial : ℝ) *
      ∑ s ∈ Finset.Icc 2 d, Real.sqrt (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s)
    |((n : ℝ) / 2) * ∫ x, (Ξ₁ x - Ξ₁' x) * F x ∂(permPairMeasure n)| ≤ δ + R ∧
      |((n : ℝ) / 4) * ∫ x, (Ξ₁' x - Ξ₁ x) * (Fswap x - F x) ∂(permPairMeasure n)| ≤
        2 * (d : ℝ) ^ 2 * R := by
  intro Ξ₁ Ξ₁' Θ Θ' F Fswap R
  have hn2 : 2 ≤ n := by nlinarith
  have hn1 : 1 ≤ n := by omega
  have _ : IsProbabilityMeasure (permPairMeasure n) := isProbabilityMeasure_permPairMeasure hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hξ₁ : IsHoeffdingTensor (ξ 1) := hξ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)
  have hR_nn : 0 ≤ R := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  have hL_eq : ((n : ℝ) / 2) * ∫ x, (Ξ₁ x - Ξ₁' x) * F x ∂(permPairMeasure n) =
      ∫ x, F x * Ξ₁ x ∂(permPairMeasure n) := by
    rw [integral_permPairMeasure hn1, integral_permPairMeasure hn1]
    have hinner : ∀ π : Equiv.Perm (Fin n),
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, (Ξ₁ (π, (i₁, i₂)) - Ξ₁' (π, (i₁, i₂))) * F (π, (i₁, i₂)) =
          2 * (n : ℝ) * (bcTestFn z δ |permHigherRemainder d ξ π| (permWStatTerm (ξ 1) π) *
            permWStatTerm (ξ 1) π) := fun π ↦ by
      have h1 := congrArg ((n : ℝ) ^ 2 * ·) (avg_permWStatTerm_one_sub hn1 hξ₁ π)
      field_simp [hn_pos.ne'] at h1
      simp_rw [show ∀ i₁ i₂ : Fin n, F (π, (i₁, i₂)) =
        bcTestFn z δ |permHigherRemainder d ξ π| (permWStatTerm (ξ 1) π) from fun _ _ ↦ rfl,
        ← Finset.sum_mul, show ∑ i₁ : Fin n, ∑ i₂ : Fin n,
          (Ξ₁ (π, (i₁, i₂)) - Ξ₁' (π, (i₁, i₂))) = 2 * (n : ℝ) * permWStatTerm (ξ 1) π by
          linarith]; ring
    have hconst : ∀ π : Equiv.Perm (Fin n),
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, F (π, (i₁, i₂)) * Ξ₁ (π, (i₁, i₂)) = (n : ℝ) ^ 2 *
          (bcTestFn z δ |permHigherRemainder d ξ π| (permWStatTerm (ξ 1) π) *
            permWStatTerm (ξ 1) π) := fun π ↦ by
      simp only [F, Ξ₁, Θ, permPairPi₁_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
    simp_rw [hinner, hconst, ← Finset.mul_sum]; field_simp [hn_pos.ne']
  have hΞ₁_sq : ∫ x, Ξ₁ x ^ 2 ∂(permPairMeasure n) = 1 := integral_permWStatTerm_one_sq hn2 hξ₁ hβ₁
  have hΞ₁_abs : ∫ x, |Ξ₁ x| ∂(permPairMeasure n) ≤ 1 := by
    simpa only [abs_one, one_mul, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one,
      hΞ₁_sq] using integral_mul_abs_le_sqrt_mul_sqrt_permPair hn1 (fun _ ↦ (1 : ℝ)) Ξ₁
  have hΘ_L2 : Real.sqrt (∫ x, Θ x ^ 2 ∂(permPairMeasure n)) ≤ Real.sqrt 2 * R := by
    refine (sqrt_integral_sum_sq_le_sum_sqrt_permPair hn1 (Finset.Icc 2 d)
      (fun s x ↦ permWStatTerm (ξ s) (permPairPi₁ x))).trans ?_
    simp only [R, ← mul_assoc, Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
    obtain ⟨hs2, hsd⟩ := Finset.mem_Icc.mp hs
    have h77 := integral_permWStatTerm_sq_le (by omega : 1 ≤ s)
      ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hsd 2)).trans hn)
      (hξ s (Finset.mem_Icc.mpr ⟨by omega, hsd⟩))
    rw [← hoeffdingBeta_apply] at h77
    have hexp_le : Real.exp (s : ℝ) ≤ Real.exp (d : ℝ) :=
      Real.exp_le_exp.mpr (by exact_mod_cast hsd)
    have hfac_le : ((2 * s).factorial : ℝ) ≤ ((2 * d).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    calc Real.sqrt (∫ x, permWStatTerm (ξ s) (permPairPi₁ x) ^ 2 ∂(permPairMeasure n))
        ≤ Real.sqrt (2 * Real.exp (2 * s) * ((2 * s).factorial : ℝ) ^ 2 *
            (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s)) := Real.sqrt_le_sqrt h77
      _ = Real.sqrt 2 * Real.exp s * ((2 * s).factorial : ℝ) *
            Real.sqrt (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by positivity),
            show Real.exp (2 * (s : ℝ)) = Real.exp s ^ 2 by rw [sq, ← Real.exp_add]; ring_nf,
            Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_sq (Nat.cast_nonneg _)]
      _ ≤ _ := by gcongr
  refine ⟨?_, ?_⟩
  · rw [hL_eq]
    have habs_int : |∫ x, F x * Ξ₁ x ∂(permPairMeasure n)| ≤
        δ * ∫ x, |Ξ₁ x| ∂(permPairMeasure n) +
          (1 / 2 : ℝ) * ∫ x, |Θ x| * |Ξ₁ x| ∂(permPairMeasure n) := by
      refine abs_integral_le_integral_abs.trans
        ((integral_mono (g := fun x ↦ δ * |Ξ₁ x| + (1 / 2 : ℝ) * (|Θ x| * |Ξ₁ x|))
          (integrable_permPairMeasure _) (integrable_permPairMeasure _) fun x ↦ by
            rw [abs_mul]; nlinarith only [abs_bcTestFn_le z hδ.le (abs_nonneg (Θ x)) (Ξ₁ x),
              abs_nonneg (Ξ₁ x)]).trans_eq ?_)
      rw [integral_add (integrable_permPairMeasure _) (integrable_permPairMeasure _),
        integral_const_mul, integral_const_mul]
    have hΘΞ : ∫ x, |Θ x| * |Ξ₁ x| ∂(permPairMeasure n) ≤
        Real.sqrt (∫ x, Θ x ^ 2 ∂(permPairMeasure n)) := by
      simpa only [hΞ₁_sq, Real.sqrt_one, mul_one] using
        integral_mul_abs_le_sqrt_mul_sqrt_permPair hn1 Θ Ξ₁
    have hrt2 : (1 / 2 : ℝ) * Real.sqrt 2 ≤ 1 := by
      linarith only [(Real.sqrt_le_left (by norm_num)).mpr (by norm_num : (2 : ℝ) ≤ 2 ^ 2)]
    have hstep : |∫ x, F x * Ξ₁ x ∂(permPairMeasure n)| ≤ δ * 1 + (1 / 2 : ℝ) * (Real.sqrt 2 * R) :=
      habs_int.trans (by gcongr; exact hΘΞ.trans hΘ_L2)
    nlinarith only [hstep, hrt2, hR_nn]
  · have hΞdiff_sq : ∫ x, (Ξ₁' x - Ξ₁ x) ^ 2 ∂(permPairMeasure n) = 4 / (n : ℝ) :=
      (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)).trans
        (integral_permWStatTerm_one_sub_sq hn2 hξ₁ hβ₁)
    have hΘdiff_L2 : Real.sqrt (∫ x, (Θ x - Θ' x) ^ 2 ∂(permPairMeasure n)) ≤
        Real.sqrt 24 * (d : ℝ) ^ 2 * (1 / Real.sqrt (n : ℝ)) * R := by
      simp_rw [show ∀ x, Θ x - Θ' x = ∑ s ∈ Finset.Icc 2 d,
        (permWStatTerm (ξ s) (permPairPi₁ x) - permWStatTerm (ξ s) (permPairPi₂ x)) from
        fun _ ↦ by simp only [Θ, Θ', permHigherRemainder_apply, Finset.sum_sub_distrib]]
      refine (sqrt_integral_sum_sq_le_sum_sqrt_permPair hn1 (Finset.Icc 2 d)
        (fun s x ↦ permWStatTerm (ξ s) (permPairPi₁ x) -
          permWStatTerm (ξ s) (permPairPi₂ x))).trans ?_
      simp only [R, ← mul_assoc, Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
      obtain ⟨hs2, hsd⟩ := Finset.mem_Icc.mp hs
      have h78 := integral_permWStatTerm_sub_sq_le hs2
        ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hsd 2)).trans hn)
        (hξ s (Finset.mem_Icc.mpr ⟨by omega, hsd⟩))
      rw [← hoeffdingBeta_apply] at h78
      have hs_le : (s : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hsd 2
      have hexp_le : Real.exp (s : ℝ) ≤ Real.exp (d : ℝ) :=
        Real.exp_le_exp.mpr (by exact_mod_cast hsd)
      have hfac_le : ((2 * s).factorial : ℝ) ≤ ((2 * d).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      calc Real.sqrt (∫ x, (permWStatTerm (ξ s) (permPairPi₁ x) -
              permWStatTerm (ξ s) (permPairPi₂ x)) ^ 2 ∂(permPairMeasure n))
          ≤ Real.sqrt (24 * (s : ℝ) ^ 4 * Real.exp (2 * s) * ((2 * s).factorial : ℝ) ^ 2 *
              (hoeffdingBeta s (ξ s) / (n : ℝ) ^ (s + 1))) := Real.sqrt_le_sqrt h78
        _ = Real.sqrt 24 * (s : ℝ) ^ 2 * (1 / Real.sqrt (n : ℝ)) * Real.exp s *
              ((2 * s).factorial : ℝ) * Real.sqrt (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s) := by
            rw [show 24 * (s : ℝ) ^ 4 * Real.exp (2 * s) * ((2 * s).factorial : ℝ) ^ 2 *
                  (hoeffdingBeta s (ξ s) / (n : ℝ) ^ (s + 1)) =
                  (24 * ((s : ℝ) ^ 2) ^ 2 * (1 / (n : ℝ)) * Real.exp s ^ 2 *
                    ((2 * s).factorial : ℝ) ^ 2) * (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s) by
                rw [pow_succ, show Real.exp (2 * (s : ℝ)) = Real.exp s ^ 2 by
                  rw [sq, ← Real.exp_add]; ring_nf]; field_simp [hn_pos.ne']; ring,
              Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg _), Real.sqrt_div zero_le_one,
              Real.sqrt_one, Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_sq (Nat.cast_nonneg _)]
        _ ≤ _ := by gcongr
    have hpt_bd : |((n : ℝ) / 4) * ∫ x, (Ξ₁' x - Ξ₁ x) * (Fswap x - F x) ∂(permPairMeasure n)| ≤
        ((n : ℝ) / 8) * ∫ x, |Ξ₁' x - Ξ₁ x| * |Θ x - Θ' x| ∂(permPairMeasure n) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
        (integral_mono (g := fun x ↦ (1 / 2 : ℝ) * (|Ξ₁' x - Ξ₁ x| * |Θ x - Θ' x|))
          (integrable_permPairMeasure _) (integrable_permPairMeasure _) fun x ↦ by
            rw [abs_mul]
            have h1 := abs_bcTestFn_sub_param_le (z := z) (δ := δ)
              (t₁ := |Θ' x|) (t₂ := |Θ x|) (Ξ₁ x)
            have h2 : |(|Θ' x| - |Θ x|)| ≤ |Θ x - Θ' x| := by
              rw [abs_sub_comm |Θ' x|]; exact abs_abs_sub_abs_le_abs_sub (Θ x) (Θ' x)
            nlinarith only [h1, h2, abs_nonneg (Ξ₁' x - Ξ₁ x)])) (by positivity)).trans_eq ?_
      rw [integral_const_mul]; ring
    have hcs := integral_mul_abs_le_sqrt_mul_sqrt_permPair hn1 (fun x ↦ Ξ₁' x - Ξ₁ x)
      (fun x ↦ Θ x - Θ' x)
    rw [hΞdiff_sq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      at hcs
    have hrt24 : Real.sqrt 24 / 4 ≤ 2 := by
      linarith only [(Real.sqrt_le_left (by norm_num)).mpr (by norm_num : (24 : ℝ) ≤ 8 ^ 2)]
    have hsqn : (n : ℝ) * (1 / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) = 1 := by
      have hsp : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hsp]; exact (Real.sq_sqrt hn_pos.le).symm
    calc |((n : ℝ) / 4) * ∫ x, (Ξ₁' x - Ξ₁ x) * (Fswap x - F x) ∂(permPairMeasure n)|
        ≤ ((n : ℝ) / 8) * (2 / Real.sqrt (n : ℝ) *
            (Real.sqrt 24 * (d : ℝ) ^ 2 * (1 / Real.sqrt (n : ℝ)) * R)) :=
          hpt_bd.trans (mul_le_mul_of_nonneg_left (hcs.trans (by gcongr)) (by positivity))
      _ = (Real.sqrt 24 / 4) * ((n : ℝ) * (1 / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (n : ℝ))) *
            ((d : ℝ) ^ 2 * R) := by ring
      _ ≤ 2 * (d : ℝ) ^ 2 * R := by
          rw [hsqn, mul_one]
          exact (mul_le_mul_of_nonneg_right hrt24 (by positivity)).trans_eq (by ring)

private lemma barbour_chen_perm_concentration_upper {d : ℕ} (hd : 1 ≤ d) (hn : 4 * d ^ 2 ≤ n)
    {ξ : ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ}
    (hξ : ∀ s ∈ Finset.Icc 1 d, IsHoeffdingTensor (ξ s))
    (hβ₁ : hoeffdingBeta 1 (ξ 1) = (n : ℝ) - 1) (z : ℝ) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {π | z ≤ permWStatTerm (ξ 1) π ∧
          permWStatTerm (ξ 1) π ≤ z + |permHigherRemainder d ξ π|} ≤
      (2 : ℝ) ^ 5 * (hoeffdingLambda (ξ 1) / (n : ℝ)) +
        (2 : ℝ) ^ 17 * (hoeffdingLambda (ξ 1) / (n : ℝ)) ^ 2 +
        5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ) *
          ∑ s ∈ Finset.Icc 2 d, Real.sqrt (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s) := by
  have hn2 : 2 ≤ n := by nlinarith
  have hn1 : 1 ≤ n := by omega
  have _ : IsProbabilityMeasure (permPairMeasure n) := isProbabilityMeasure_permPairMeasure hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hξ₁ : IsHoeffdingTensor (ξ 1) := hξ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)
  set Λ : ℝ := hoeffdingLambda (ξ 1); have hΛ_pos : 0 < Λ := hoeffdingLambda_pos_of_beta_eq hn2 hβ₁
  set δ : ℝ := 16 * Λ / (n : ℝ); have hδ_pos : 0 < δ := by positivity
  set R : ℝ := Real.exp d * ((2 * d).factorial : ℝ) *
    ∑ s ∈ Finset.Icc 2 d, Real.sqrt (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s)
  have hR_nn : 0 ≤ R := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  let a : Fin n → Fin n → ℝ := fun i j ↦ ξ 1 (fun _ ↦ i) (fun _ ↦ j)
  let Ξ₁ : PermPairSpace n → ℝ := fun x ↦ permWStatTerm (ξ 1) (permPairPi₁ x)
  let Ξ₁' : PermPairSpace n → ℝ := fun x ↦ permWStatTerm (ξ 1) (permPairPi₂ x)
  let Θ : PermPairSpace n → ℝ := fun x ↦ permHigherRemainder d ξ (permPairPi₁ x)
  let Θ' : PermPairSpace n → ℝ := fun x ↦ permHigherRemainder d ξ (permPairPi₂ x)
  let η : PermPairSpace n → ℝ := fun x ↦ permTruncatedCondVar a δ (permPairPi₁ x)
  let F : PermPairSpace n → ℝ := fun x ↦ bcTestFn z δ |Θ x| (Ξ₁ x)
  let F' : PermPairSpace n → ℝ := fun x ↦ bcTestFn z δ |Θ x| (Ξ₁' x)
  let Fswap : PermPairSpace n → ℝ := fun x ↦ bcTestFn z δ |Θ' x| (Ξ₁ x)
  have hea6 : ∫ x, (Ξ₁' x - Ξ₁ x) * (F' x + Fswap x) ∂(permPairMeasure n) = 0 := by
    let φ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ := fun p ↦
      (permWStatTerm (ξ 1) p.2 - permWStatTerm (ξ 1) p.1) *
        (bcTestFn z δ |permHigherRemainder d ξ p.1| (permWStatTerm (ξ 1) p.2) +
          bcTestFn z δ |permHigherRemainder d ξ p.2| (permWStatTerm (ξ 1) p.1))
    have hmap : ∫ x, φ (permPairPi₁ x, permPairPi₂ x) ∂(permPairMeasure n) =
        ∫ x, φ (permPairPi₂ x, permPairPi₁ x) ∂(permPairMeasure n) := by
      rw [← integral_map (measurable_permPairPi₁.prodMk measurable_permPairPi₂).aemeasurable
        (measurable_of_countable φ).aestronglyMeasurable,
        (isExchangeablePair_iff.mp isExchangeablePair_permPair).2.2,
        integral_map (measurable_permPairPi₂.prodMk measurable_permPairPi₁).aemeasurable
          (measurable_of_countable φ).aestronglyMeasurable]
    simp_rw [show ∀ x, φ (permPairPi₂ x, permPairPi₁ x) = -φ (permPairPi₁ x, permPairPi₂ x) from
      fun _ ↦ by dsimp only [φ]; ring, integral_neg] at hmap
    change ∫ x, φ (permPairPi₁ x, permPairPi₂ x) ∂(permPairMeasure n) = 0; linarith only [hmap]
  let L := ((n : ℝ) / 2) * ∫ x, (Ξ₁ x - Ξ₁' x) * F x ∂(permPairMeasure n)
  let Tdiff := ((n : ℝ) / 4) * ∫ x, (Ξ₁' x - Ξ₁ x) * (Fswap x - F x) ∂(permPairMeasure n)
  let A := ((n : ℝ) / 4) * ∫ x, (Ξ₁' x - Ξ₁ x) * (F' x - F x) ∂(permPairMeasure n)
  have hea7 : L = Tdiff + A := by
    have hint : ∫ x, ((n : ℝ) / 2) * ((Ξ₁ x - Ξ₁' x) * F x) ∂(permPairMeasure n) =
        ∫ x, (((n : ℝ) / 4) * ((Ξ₁' x - Ξ₁ x) * (Fswap x - F x)) +
          ((n : ℝ) / 4) * ((Ξ₁' x - Ξ₁ x) * (F' x - F x)) -
          ((n : ℝ) / 4) * ((Ξ₁' x - Ξ₁ x) * (F' x + Fswap x))) ∂(permPairMeasure n) :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    simpa only [integral_const_mul, integral_sub (integrable_permPairMeasure _)
      (integrable_permPairMeasure _), integral_add (integrable_permPairMeasure _)
      (integrable_permPairMeasure _), hea6, mul_zero, sub_zero] using hint
  obtain ⟨hL_bd, hTdiff_bd⟩ := bcUpper_L_Tdiff_le hd hn hξ hβ₁ z δ hδ_pos
  let I : PermPairSpace n → ℝ := fun x ↦ if z ≤ Ξ₁ x ∧ Ξ₁ x ≤ z + |Θ x| then 1 else 0
  have hI_eta_le_A : ∫ x, I x * η x ∂(permPairMeasure n) ≤ A := by
    rw [show ∫ x, I x * η x ∂(permPairMeasure n) = ((n : ℝ) / 4) *
        ∫ x, I x * (|Ξ₁' x - Ξ₁ x| * min |Ξ₁' x - Ξ₁ x| δ) ∂(permPairMeasure n) from by
      rw [integral_permPairMeasure hn1, integral_permPairMeasure hn1]
      have hinner : ∀ π : Equiv.Perm (Fin n),
          ∑ i₁ : Fin n, ∑ i₂ : Fin n, I (π, (i₁, i₂)) * η (π, (i₁, i₂)) = ((n : ℝ) / 4) *
            ∑ i₁ : Fin n, ∑ i₂ : Fin n, I (π, (i₁, i₂)) * (|Ξ₁' (π, (i₁, i₂)) - Ξ₁ (π, (i₁, i₂))| *
              min |Ξ₁' (π, (i₁, i₂)) - Ξ₁ (π, (i₁, i₂))| δ) := fun π ↦ by
        simp_rw [show ∀ i₁ i₂ : Fin n, I (π, (i₁, i₂)) = if z ≤ permWStatTerm (ξ 1) π ∧
          permWStatTerm (ξ 1) π ≤ z + |permHigherRemainder d ξ π| then 1 else 0 from fun _ _ ↦ rfl,
          show ∀ i₁ i₂ : Fin n, η (π, (i₁, i₂)) = permTruncatedCondVar a δ π from fun _ _ ↦ rfl,
          ← Finset.mul_sum, show ∀ i₁ i₂ : Fin n, |Ξ₁' (π, (i₁, i₂)) - Ξ₁ (π, (i₁, i₂))| =
          |Ξ₁ (π, (i₁, i₂)) - Ξ₁' (π, (i₁, i₂))| from fun _ _ ↦ abs_sub_comm _ _]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          permTruncatedCondVar_apply, sum_permPair_trunc_eq (ξ 1) δ π]
        field_simp [hn_pos.ne']; rfl
      simp_rw [hinner, ← Finset.mul_sum]; ring]
    exact mul_le_mul_of_nonneg_left
      (integral_mono (integrable_permPairMeasure _) (integrable_permPairMeasure _) fun x ↦
        bcTestFn_lower hδ_pos (abs_nonneg (Θ x)) (Ξ₁ x) (Ξ₁' x)) (by positivity)
  set p := (Equiv.Perm.uniformMeasure (Fin n)).real
    {π | z ≤ permWStatTerm (ξ 1) π ∧ permWStatTerm (ξ 1) π ≤ z + |permHigherRemainder d ξ π|}
  have hp_eq : ∫ x, I x ∂(permPairMeasure n) = p := by
    let S : Set (Equiv.Perm (Fin n)) :=
      {π | z ≤ permWStatTerm (ξ 1) π ∧ permWStatTerm (ξ 1) π ≤ z + |permHigherRemainder d ξ π|}
    rw [show I = (permPairPi₁ ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) from funext fun x ↦ by
        by_cases hx : z ≤ Ξ₁ x ∧ Ξ₁ x ≤ z + |Θ x|
        · rw [Set.indicator_of_mem hx]; exact ite_eq_left hx
        · rw [Set.indicator_of_notMem hx]; exact ite_eq_right hx,
      integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
      Measure.real_def, ← Measure.map_apply measurable_permPairPi₁ MeasurableSet.of_discrete,
      map_permPairPi₁ hn1]; rfl
  set mη := ∫ x, η x ∂(permPairMeasure n)
  have hmη_ge : (3 / 4 : ℝ) ≤ mη := le_integral_permTruncatedCondVar_permPair hn2 hξ₁ hβ₁
  have hvarη : ∫ x, (η x - mη) ^ 2 ∂(permPairMeasure n) ≤ (9 / 2 : ℝ) * δ ^ 2 := by
    simpa only [variance_eq_integral (measurable_of_countable _).aemeasurable] using
      variance_permTruncatedCondVar_permPair_le hn2 hξ₁ hβ₁ hδ_pos.le
  have hA_ge : (1 / 2 : ℝ) * p - (9 / 2 : ℝ) * δ ^ 2 ≤ A := by
    have hint := integral_mono (integrable_permPairMeasure _) (integrable_permPairMeasure _)
      (fun x ↦ show mη * I x - (1 / 4 : ℝ) * I x - (η x - mη) ^ 2 ≤ I x * η x by
        have hI01 : I x ^ 2 = I x := by dsimp only [I]; split_ifs <;> norm_num
        nlinarith only [hI01, sq_nonneg ((1 / 2 : ℝ) * I x + (η x - mη))])
    rw [integral_sub (integrable_permPairMeasure _) (integrable_permPairMeasure _),
      integral_sub (integrable_permPairMeasure _) (integrable_permPairMeasure _),
      integral_const_mul, integral_const_mul, hp_eq] at hint
    nlinarith only [hint, hI_eta_le_A, hmη_ge, hvarη, (measureReal_nonneg : 0 ≤ p)]
  have hR_step : 2 * (R + 2 * (d : ℝ) ^ 2 * R) ≤ 5 * (d : ℝ) ^ 2 * R := by
    by_cases hd2 : 2 ≤ d
    · have hd4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 4 ≤ d ^ 2)
      nlinarith only [hd4, hR_nn]
    · obtain rfl : d = 1 := by omega
      simp [R]
  have hδ_le : 2 * δ + 9 * δ ^ 2 ≤
      (2 : ℝ) ^ 5 * (Λ / (n : ℝ)) + (2 : ℝ) ^ 17 * (Λ / (n : ℝ)) ^ 2 := by
    have : 2 * δ + 9 * δ ^ 2 = 32 * (Λ / (n : ℝ)) + 2304 * (Λ / (n : ℝ)) ^ 2 := by simp [δ]; ring
    nlinarith only [this, sq_nonneg (Λ / (n : ℝ))]
  have h5R : 5 * (d : ℝ) ^ 2 * R = 5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ) *
      ∑ s ∈ Finset.Icc 2 d, Real.sqrt (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s) := by simp [R]; ring
  linarith only [hA_ge, hea7, le_abs_self L, neg_le_abs Tdiff, hL_bd, hTdiff_bd, hR_step, hδ_le,
    h5R]

/-- **Lemma `l7.3` (Barbour–Chen randomized concentration inequality, `(e7.20)`)**: for `1 ≤ d`,
`4 * d^2 ≤ n`, Hoeffding tensors `ξ s` (`1 ≤ s ≤ d`) normalized by `β_1 = n - 1`, and any `z : ℝ`,
both one-sided randomized interval probabilities around `z` of width `|Θ|` satisfy `(e7.20)`. -/
theorem barbour_chen_perm_concentration {d : ℕ} (hd : 1 ≤ d) (hn : 4 * d ^ 2 ≤ n)
    {ξ : ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ}
    (hξ : ∀ s ∈ Finset.Icc 1 d, IsHoeffdingTensor (ξ s))
    (hβ₁ : hoeffdingBeta 1 (ξ 1) = (n : ℝ) - 1) (z : ℝ) :
    max
      ((Equiv.Perm.uniformMeasure (Fin n)).real
        {π | z - |permHigherRemainder d ξ π| ≤ permWStatTerm (ξ 1) π ∧
          permWStatTerm (ξ 1) π ≤ z})
      ((Equiv.Perm.uniformMeasure (Fin n)).real
        {π | z ≤ permWStatTerm (ξ 1) π ∧
          permWStatTerm (ξ 1) π ≤ z + |permHigherRemainder d ξ π|}) ≤
      (2 : ℝ) ^ 5 * (hoeffdingLambda (ξ 1) / (n : ℝ)) +
        (2 : ℝ) ^ 17 * (hoeffdingLambda (ξ 1) / (n : ℝ)) ^ 2 +
        5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ) *
          ∑ s ∈ Finset.Icc 2 d, Real.sqrt (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s) := by
  refine max_le ?_ (barbour_chen_perm_concentration_upper hd hn hξ hβ₁ z)
  let negξ : ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ := fun s i p ↦ (-1 : ℝ) * ξ s i p
  have hnegξ : ∀ s ∈ Finset.Icc 1 d, IsHoeffdingTensor (negξ s) := fun s hs ↦
    isHoeffdingTensor_const_mul (-1) (hξ s hs)
  have hnegβ : ∀ s : ℕ, hoeffdingBeta s (negξ s) = hoeffdingBeta s (ξ s) := fun _ ↦ by
    simp only [hoeffdingBeta_apply, negξ, mul_pow, neg_one_sq, one_mul]
  have hnegΛ : hoeffdingLambda (negξ 1) = hoeffdingLambda (ξ 1) := by
    simp only [hoeffdingLambda_apply, negξ, abs_mul, abs_neg, abs_one, one_mul]
  rw [show {π : Equiv.Perm (Fin n) | z - |permHigherRemainder d ξ π| ≤ permWStatTerm (ξ 1) π ∧
        permWStatTerm (ξ 1) π ≤ z} = {π : Equiv.Perm (Fin n) | -z ≤ permWStatTerm (negξ 1) π ∧
        permWStatTerm (negξ 1) π ≤ -z + |permHigherRemainder d negξ π|} from by
      ext π; simp only [Set.mem_ofPred_eq, permHigherRemainder_apply, permWStatTerm_apply, negξ,
        neg_mul, one_mul, Finset.sum_neg_distrib, abs_neg]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩]
  simpa only [hnegΛ, hnegβ] using
    barbour_chen_perm_concentration_upper hd hn hnegξ ((hnegβ 1).trans hβ₁) (-z)

end BarbourChenConcentration

/-! ## High-Dimensional Combinatorial CLT (Theorem `t2.2`) -/

section Theorem22
variable {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

/-- **Theorem `t2.2` (High-Dimensional Combinatorial CLT, `(e2.7)`)**: for `1 ≤ d`, `4 * d^2 ≤ n`,
and Hoeffding tensors `ξ s` (`1 ≤ s ≤ d`) with `β_1 = n - 1`, the Kolmogorov–Smirnov distance
between `permWStat d ξ` under `Equiv.Perm.uniformMeasure (Fin n)` and `N(0, 1)` satisfies `(e2.7)`
with Bolthausen constant `C_1 = 451`. -/
theorem high_dim_combinatorial_clt {d : ℕ} (hd : 1 ≤ d) (hn : 4 * d ^ 2 ≤ n)
    {ξ : ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ}
    (hξ : ∀ s ∈ Finset.Icc 1 d, IsHoeffdingTensor (ξ s))
    (hβ₁ : hoeffdingBeta 1 (ξ 1) = (n : ℝ) - 1) :
    kolmogorovSmirnovDist
        ((Equiv.Perm.uniformMeasure (Fin n)).map (permWStat d ξ)) (gaussianReal 0 1) ≤
      ((2 : ℝ) ^ 18 * 451 / (n : ℝ)) * hoeffdingLambda (ξ 1) +
        5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ) *
          ∑ s ∈ Finset.Icc 2 d, Real.sqrt (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s) := by
  have hn2 : 2 ≤ n := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set P := Equiv.Perm.uniformMeasure (Fin n); set Λ : ℝ := hoeffdingLambda (ξ 1)
  have hΛ_nn : 0 ≤ Λ := hoeffdingLambda_nonneg (ξ 1)
  have hrem_nn : 0 ≤ 5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ) *
      ∑ s ∈ Finset.Icc 2 d, Real.sqrt (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  by_cases hΛ_small : Λ / (n : ℝ) < 1
  · have hbolt : kolmogorovSmirnovDist (P.map (permWStatTerm (ξ 1))) (gaussianReal 0 1) ≤
        (451 / (n : ℝ)) * Λ := by
      rw [show permWStatTerm (ξ 1) = permLinearStat (fun i j ↦ ξ 1 (fun _ ↦ i) (fun _ ↦ j)) from
        funext fun π ↦ permWStatTerm_one_eq_permLinearStat (ξ 1) π]
      exact bolthausen_combinatorial_clt hn2
        (isDoublyCenteredMatrix_of_hoeffding (by omega) (hξ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)))
        ((hoeffdingBeta_one_eq_sum_fin (ξ 1)).symm.trans hβ₁)
    have hpert : kolmogorovSmirnovDist (P.map (permWStat d ξ)) (P.map (permWStatTerm (ξ 1))) ≤
        ((2 : ℝ) ^ 5 + (2 : ℝ) ^ 17) * (Λ / (n : ℝ)) +
          5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ) *
            ∑ s ∈ Finset.Icc 2 d, Real.sqrt (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s) := by
      rw [kolmogorovSmirnovDist_le_iff]; intro z
      rw [Measure.cdf_map _ _ (measurable_of_countable _).aemeasurable z,
        Measure.cdf_map _ _ (measurable_of_countable _).aemeasurable z]
      change |P.real {π | permWStat d ξ π ≤ z} - P.real {π | permWStatTerm (ξ 1) π ≤ z}| ≤ _
      have hhi : P.real {π | permWStat d ξ π ≤ z} - P.real {π | permWStatTerm (ξ 1) π ≤ z} ≤
          P.real {π | z ≤ permWStatTerm (ξ 1) π ∧
            permWStatTerm (ξ 1) π ≤ z + |permHigherRemainder d ξ π|} := by
        have hsub : {π : Equiv.Perm (Fin n) | permWStat d ξ π ≤ z} ⊆
            {π | permWStatTerm (ξ 1) π ≤ z} ∪ {π | z ≤ permWStatTerm (ξ 1) π ∧
              permWStatTerm (ξ 1) π ≤ z + |permHigherRemainder d ξ π|} := fun π hπ ↦ by
          rw [Set.mem_ofPred_eq, permWStat_eq_one_add_permHigherRemainder hd] at hπ
          rcases le_or_gt (permWStatTerm (ξ 1) π) z with hle | hgt
          · exact Or.inl hle
          · exact Or.inr ⟨hgt.le, by linarith [neg_le_abs (permHigherRemainder d ξ π)]⟩
        linarith [measureReal_mono (μ := P) hsub, measureReal_union_le (μ := P)
          {π | permWStatTerm (ξ 1) π ≤ z} {π | z ≤ permWStatTerm (ξ 1) π ∧
            permWStatTerm (ξ 1) π ≤ z + |permHigherRemainder d ξ π|}]
      have hlo : P.real {π | permWStatTerm (ξ 1) π ≤ z} - P.real {π | permWStat d ξ π ≤ z} ≤
          P.real {π | z - |permHigherRemainder d ξ π| ≤ permWStatTerm (ξ 1) π ∧
            permWStatTerm (ξ 1) π ≤ z} := by
        have hsub : {π : Equiv.Perm (Fin n) | permWStatTerm (ξ 1) π ≤ z} ⊆
            {π | permWStat d ξ π ≤ z} ∪ {π | z - |permHigherRemainder d ξ π| ≤
              permWStatTerm (ξ 1) π ∧ permWStatTerm (ξ 1) π ≤ z} := fun π hπ ↦ by
          rcases le_or_gt (permWStat d ξ π) z with hle | hgt
          · exact Or.inl hle
          · rw [permWStat_eq_one_add_permHigherRemainder hd] at hgt
            exact Or.inr ⟨by linarith [le_abs_self (permHigherRemainder d ξ π)], hπ⟩
        linarith [measureReal_mono (μ := P) hsub, measureReal_union_le (μ := P)
          {π | permWStat d ξ π ≤ z} {π | z - |permHigherRemainder d ξ π| ≤ permWStatTerm (ξ 1) π ∧
            permWStatTerm (ξ 1) π ≤ z}]
      have hbc := barbour_chen_perm_concentration hd hn hξ hβ₁ z
      have hsq_le : (Λ / (n : ℝ)) ^ 2 ≤ Λ / (n : ℝ) := by nlinarith [div_nonneg hΛ_nn hn_pos.le]
      rw [abs_le]
      exact ⟨by linarith [(le_max_left _ _).trans hbc], by linarith [(le_max_right _ _).trans hbc]⟩
    have htri := kolmogorovSmirnovDist_triangle (P.map (permWStat d ξ))
      (P.map (permWStatTerm (ξ 1))) (gaussianReal 0 1)
    have hconst : ((2 : ℝ) ^ 5 + (2 : ℝ) ^ 17) * (Λ / (n : ℝ)) + (451 / (n : ℝ)) * Λ ≤
        ((2 : ℝ) ^ 18 * 451 / (n : ℝ)) * Λ := by
      have : ((2 : ℝ) ^ 5 + (2 : ℝ) ^ 17 + 451) * (Λ / (n : ℝ)) ≤
          ((2 : ℝ) ^ 18 * 451) * (Λ / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hΛ_nn hn_pos.le)
      linarith [show ((2 : ℝ) ^ 5 + (2 : ℝ) ^ 17 + 451) * (Λ / (n : ℝ)) =
        ((2 : ℝ) ^ 5 + (2 : ℝ) ^ 17) * (Λ / (n : ℝ)) + (451 / (n : ℝ)) * Λ by ring,
        show ((2 : ℝ) ^ 18 * 451) * (Λ / (n : ℝ)) = ((2 : ℝ) ^ 18 * 451 / (n : ℝ)) * Λ by ring]
    linarith
  · push Not at hΛ_small
    have hks1 := kolmogorovSmirnovDist_le_one (P.map (permWStat d ξ)) (gaussianReal 0 1)
    nlinarith [show (2 : ℝ) ^ 18 * 451 * (Λ / (n : ℝ)) = ((2 : ℝ) ^ 18 * 451 / (n : ℝ)) * Λ by ring]

/-- **Unstandardized Positive-Variance Theorem `t2.2`**: for `1 ≤ d`, `4 * d^2 ≤ n`, Hoeffding
tensors `ξ s` (`1 ≤ s ≤ d`), and `σ > 0` with `β_1 = (n - 1) * σ^2`,
`d_KS(W, N(0, σ^2)) ≤ (2^18 * 451 / (n * σ^3)) * Λ + (C_d / σ) * ∑_{s=2}^d √(β_s / n^s)`. -/
theorem high_dim_combinatorial_clt_gaussianReal {d : ℕ} (hd : 1 ≤ d) (hn : 4 * d ^ 2 ≤ n)
    {ξ : ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ}
    (hξ : ∀ s ∈ Finset.Icc 1 d, IsHoeffdingTensor (ξ s))
    {σ : ℝ} (hσ : 0 < σ) (hβ₁ : hoeffdingBeta 1 (ξ 1) = ((n : ℝ) - 1) * σ ^ 2) :
    kolmogorovSmirnovDist
        ((Equiv.Perm.uniformMeasure (Fin n)).map (permWStat d ξ))
        (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      ((2 : ℝ) ^ 18 * 451 / ((n : ℝ) * σ ^ 3)) * hoeffdingLambda (ξ 1) +
        (5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ) / σ) *
          ∑ s ∈ Finset.Icc 2 d, Real.sqrt (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  let ξ' : ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ := fun s i p ↦ σ⁻¹ * ξ s i p
  have hξ' : ∀ s ∈ Finset.Icc 1 d, IsHoeffdingTensor (ξ' s) := fun s hs ↦
    isHoeffdingTensor_const_mul σ⁻¹ (hξ s hs)
  have hβ' : ∀ s : ℕ, hoeffdingBeta s (ξ' s) = σ⁻¹ ^ 2 * hoeffdingBeta s (ξ s) := fun _ ↦ by
    simp only [hoeffdingBeta_apply, ξ', mul_pow, ← Finset.mul_sum]
  have hβ₁' : hoeffdingBeta 1 (ξ' 1) = (n : ℝ) - 1 := by
    rw [hβ' 1, hβ₁, inv_pow]; field_simp [hσ.ne']
  have hΛ' : hoeffdingLambda (ξ' 1) = σ⁻¹ ^ 3 * hoeffdingLambda (ξ 1) := by
    simp only [hoeffdingLambda_apply, ξ', abs_mul, abs_of_pos (inv_pos.mpr hσ), mul_pow,
      ← Finset.mul_sum]
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hgauss : (gaussianReal 0 v).map (fun x : ℝ ↦ σ⁻¹ * x + 0) = gaussianReal 0 1 := by
    rw [show (fun x : ℝ ↦ σ⁻¹ * x + 0) = fun x : ℝ ↦ σ⁻¹ * x from funext fun _ ↦ add_zero _,
      gaussianReal_map_const_mul, mul_zero]
    congr 1; apply NNReal.eq; change (σ⁻¹) ^ 2 * σ ^ 2 = 1; field_simp [hσ.ne']
  have hmapW : ((Equiv.Perm.uniformMeasure (Fin n)).map (permWStat d ξ)).map
        (fun x : ℝ ↦ σ⁻¹ * x + 0) = (Equiv.Perm.uniformMeasure (Fin n)).map (permWStat d ξ') := by
    rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
    congr 1; funext π; simp [permWStat_apply, permWStatTerm_apply, ξ', ← Finset.mul_sum]
  have _ : IsProbabilityMeasure ((Equiv.Perm.uniformMeasure (Fin n)).map (permWStat d ξ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  change kolmogorovSmirnovDist
      ((Equiv.Perm.uniformMeasure (Fin n)).map (permWStat d ξ)) (gaussianReal 0 v) ≤ _
  rw [← kolmogorovSmirnovDist_map_affine _ _ (inv_pos.mpr hσ) 0, hmapW, hgauss]
  refine (high_dim_combinatorial_clt hd hn hξ' hβ₁').trans_eq ?_
  have hsqrt : ∀ s : ℕ, Real.sqrt (hoeffdingBeta s (ξ' s) / (n : ℝ) ^ s) =
      σ⁻¹ * Real.sqrt (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s) := fun s ↦ by
    rw [hβ' s, mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hσ).le]
  simp_rw [hΛ', hsqrt, ← Finset.mul_sum]; field_simp [hn_pos.ne', hσ.ne']

end Theorem22

/-! ## Finite Population Statistics (Remark `r7.8`, `(e7.28)`–`(e7.30)`) -/

section FinitePopulation
variable {n : ℕ}

/-- Auxiliary weights `α_l^s = (1 / s!) * ∏_{k=1}^{s-l} (1 - d / (s - k))` for Remark `r7.8`. -/
noncomputable def finPopAlpha (d s l : ℕ) : ℝ :=
  (1 / (s.factorial : ℝ)) * ∏ k ∈ Finset.Icc 1 (s - l), (1 - (d : ℝ) / ((s - k : ℕ) : ℝ))
theorem finPopAlpha_def (d s l : ℕ) : finPopAlpha d s l =
    (1 / (s.factorial : ℝ)) * ∏ k ∈ Finset.Icc 1 (s - l), (1 - (d : ℝ) / ((s - k : ℕ) : ℝ)) := rfl
@[simp] theorem finPopAlpha_self (d s : ℕ) : finPopAlpha d s s = 1 / (s.factorial : ℝ) := by
  simp [finPopAlpha]

private lemma finPopAlpha_rec (d s l : ℕ) (hl1 : 1 ≤ l) (hls : l < s) :
    finPopAlpha d s l = (1 - (d : ℝ) / (l : ℝ)) * finPopAlpha d s (l + 1) := by
  have hIcc : Finset.Icc 1 (s - l) = insert (s - l) (Finset.Icc 1 (s - (l + 1))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [finPopAlpha, hIcc, Finset.prod_insert (by simp; omega), show s - (s - l) = l by omega,
    finPopAlpha]; ring

/-- Doubly-indexed Hoeffding tensor `ξ_s` constructed in Remark `r7.8` from single-Hoeffding
kernels `g_s : (Fin s → Fin n) → ℝ`. -/
noncomputable def finPopTensor (d : ℕ) (g : ∀ s : ℕ, (Fin s → Fin n) → ℝ) :
    ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ
  | 1, i, j => ((if (i 0 : ℕ) < d then (1 : ℝ) else 0) - (d : ℝ) / (n : ℝ)) * g 1 j
  | s, i, j => finPopAlpha d s (Finset.univ.image i).card *
      (if ∀ r : Fin s, (i r : ℕ) < d then (1 : ℝ) else 0) * g s j
@[simp] theorem finPopTensor_one (d : ℕ) (g : ∀ s : ℕ, (Fin s → Fin n) → ℝ) (i j : Fin 1 → Fin n) :
    finPopTensor d g 1 i j = ((if (i 0 : ℕ) < d then (1 : ℝ) else 0) - (d : ℝ) / (n : ℝ)) * g 1 j :=
  rfl
theorem finPopTensor_of_ne_one (d : ℕ) (g : ∀ s : ℕ, (Fin s → Fin n) → ℝ) {s : ℕ} (hs : s ≠ 1)
    (i j : Fin s → Fin n) :
    finPopTensor d g s i j = finPopAlpha d s (Finset.univ.image i).card *
      (if ∀ r : Fin s, (i r : ℕ) < d then (1 : ℝ) else 0) * g s j := by
  rcases s with _ | _ | _ <;> [rfl; exact absurd rfl hs; rfl]

private lemma card_fin_lt_eq {d : ℕ} (hd : d ≤ n) :
    (Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < d).card = d :=
  (Finset.card_bij (s := Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < d)
    (t := Finset.range d) (fun x _ ↦ (x : ℕ))
    (fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
    (Finset.card_range d)

private lemma finPopAlpha_sum_update_eq_zero {d s : ℕ} (hd : d ≤ n) (hs : 2 ≤ s)
    (r : Fin s) (i₀ : Fin s → Fin n) :
    ∑ x : Fin n, finPopAlpha d s (Finset.univ.image (Function.update i₀ r x)).card *
        (if ∀ u : Fin s, (Function.update i₀ r x u : ℕ) < d then (1 : ℝ) else 0) = 0 := by
  let S : Finset (Fin n) := (Finset.univ.erase r).image i₀
  let D : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < d
  have hD_card : D.card = d := card_fin_lt_eq hd
  by_cases hother : ∀ u ∈ Finset.univ.erase r, (i₀ u : ℕ) < d
  · have hSD : S ⊆ D := fun _ hy ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother u hu⟩
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr
      ((Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]; omega)).image i₀)
    have hS_lt : S.card < s := by
      have h1 : S.card ≤ (Finset.univ.erase r : Finset (Fin s)).card := Finset.card_image_le
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
      omega
    have himg : ∀ x : Fin n, Finset.univ.image (Function.update i₀ r x) = insert x S := fun x ↦ by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, S,
        Finset.mem_erase, and_true]
      exact ⟨fun ⟨u, hu⟩ ↦ if h : u = r then Or.inl (by subst h; simpa using hu.symm)
          else Or.inr ⟨u, h, by simpa [Function.update_of_ne h] using hu⟩,
        fun h ↦ by rcases h with rfl | ⟨u, h, rfl⟩
                   · exact ⟨r, Function.update_self r y i₀⟩
                   · exact ⟨u, Function.update_of_ne h x i₀⟩⟩
    have hcond : ∀ x : Fin n, (∀ u : Fin s, (Function.update i₀ r x u : ℕ) < d) ↔ x ∈ D :=
      fun x ↦ by
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ by simpa using h r, fun hx u ↦ if hur : u = r then by subst hur; simpa
          else by
            rw [Function.update_of_ne hur]; exact hother u (Finset.mem_erase.mpr ⟨hur, by simp⟩)⟩
    have hD_sum : ∑ x : Fin n, finPopAlpha d s (Finset.univ.image (Function.update i₀ r x)).card *
          (if ∀ u : Fin s, (Function.update i₀ r x u : ℕ) < d then (1 : ℝ) else 0) =
        ∑ x ∈ D, finPopAlpha d s (insert x S).card := by
      rw [← Finset.sum_subset (Finset.subset_univ D) fun x _ hx ↦ by
        rw [ite_eq_right (mt (hcond x).mp hx), mul_zero]]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [himg x, ite_eq_left ((hcond x).mpr hx), mul_one]
    have h1 : ∑ x ∈ D \ S, finPopAlpha d s (insert x S).card =
        ((d : ℝ) - (S.card : ℝ)) * finPopAlpha d s (S.card + 1) := by
      rw [Finset.sum_congr rfl (fun _ hx ↦ by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2]),
        Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hSD, hD_card,
        Nat.cast_sub (hD_card ▸ Finset.card_le_card hSD)]
    have h2 : ∑ x ∈ S, finPopAlpha d s (insert x S).card =
        (S.card : ℝ) * finPopAlpha d s S.card := by
      rw [Finset.sum_congr rfl (fun _ hx ↦ by rw [Finset.insert_eq_of_mem hx]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hD_sum, ← Finset.sum_sdiff hSD, h1, h2, finPopAlpha_rec d s S.card hS_pos hS_lt]
    have hS0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hS0]; ring
  · push Not at hother; obtain ⟨u, hu, _⟩ := hother
    exact Finset.sum_eq_zero fun x _ ↦ by
      have hnot : ¬∀ v : Fin s, (Function.update i₀ r x v : ℕ) < d := fun h ↦ by
        have := h u; rw [Function.update_of_ne (Finset.mem_erase.mp hu).1] at this; omega
      rw [ite_eq_right hnot, mul_zero]

/-- Each tensor `finPopTensor d g s` (`1 ≤ s`, `1 ≤ d ≤ n`) is a Hoeffding tensor whenever
`g s` is a single Hoeffding tensor. -/
theorem isHoeffdingTensor_finPopTensor {d s : ℕ} (hd : d ≤ n) (hd1 : 1 ≤ d) (hs1 : 1 ≤ s)
    {g : ∀ k : ℕ, (Fin k → Fin n) → ℝ} (hg : IsSingleHoeffdingTensor (g s)) :
    IsHoeffdingTensor (finPopTensor d g s) := by
  have hn0 : 0 < n := by omega
  rw [isHoeffdingTensor_iff_sum_update hn0]
  have hg_upd := (isSingleHoeffdingTensor_iff_sum_update hn0).mp hg
  intro r i₀ p₀
  by_cases hs : s = 1
  · subst hs; fin_cases r; refine ⟨?_, ?_⟩
    · simp only [finPopTensor_one, ← Finset.sum_mul]; refine mul_eq_zero_of_left ?_ _
      simp_rw [show ∀ x : Fin n, Function.update i₀ ⟨0, by omega⟩ x 0 = x from fun _ ↦ by simp]
      rw [Finset.sum_sub_distrib, Finset.sum_boole, card_fin_lt_eq hd, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hnr]; ring
    · simp only [finPopTensor_one, ← Finset.mul_sum, hg_upd ⟨0, by omega⟩ p₀, mul_zero]
  · exact ⟨by simp only [finPopTensor_of_ne_one d g hs, ← Finset.sum_mul,
      finPopAlpha_sum_update_eq_zero hd (by omega) r i₀, zero_mul],
      by simp only [finPopTensor_of_ne_one d g hs, ← Finset.mul_sum, hg_upd r p₀, mul_zero]⟩

private lemma sum_finPopAlpha_sq_le {d s : ℕ} (hd1 : 1 ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d) :
    ∑ i : Fin s → Fin d, ((s.factorial : ℝ) * finPopAlpha d s (Finset.univ.image i).card) ^ 2 ≤
      (d : ℝ) ^ (2 * s - 1) := by
  let f : ℕ → ℕ → ℝ := fun m l ↦ ∏ k ∈ Finset.Icc 1 (m - l), (1 - (d : ℝ) / ((m - k : ℕ) : ℝ))
  have hf_eq : ∀ (m : ℕ) (i : Fin m → Fin d),
      (m.factorial : ℝ) * finPopAlpha d m (Finset.univ.image i).card =
        f m (Finset.univ.image i).card := fun m _ ↦ by
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    simp only [finPopAlpha, f]; field_simp [hfac]
  suffices hgoal : ∀ m : ℕ, 1 ≤ m → m ≤ d →
      ∑ i : Fin m → Fin d, f m (Finset.univ.image i).card ^ 2 ≤ (d : ℝ) ^ (2 * m - 1) by
    simpa only [hf_eq] using hgoal s hs1 hsd
  intro m hm1 hmd; induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp_rw [show ∀ i : Fin 1 → Fin d, (Finset.univ.image i).card = 1 from fun i ↦ by
        rw [show Finset.univ.image i = {i 0} from by
          ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨r, hr⟩ ↦ by fin_cases r; exact hr.symm, fun h ↦ ⟨0, h.symm⟩⟩,
          Finset.card_singleton]]
      simp [f]
    · have hm_pos : 1 ≤ m := by omega
      have hmd' : m ≤ d := by omega
      let e : (Fin m → Fin d) × Fin d ≃ (Fin (m + 1) → Fin d) :=
        (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin d))
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have himg_snoc : ∀ (i : Fin m → Fin d) (x : Fin d),
          Finset.univ.image (e (i, x)) = insert x (Finset.univ.image i) := fun i x ↦ by
        ext y; simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
          Fin.snocEquiv_apply, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ Fin.lastCases (Or.inl (Fin.snoc_last (α := fun _ ↦ Fin d) x i))
            (fun j ↦ Or.inr ⟨j, (Fin.snoc_castSucc (α := fun _ ↦ Fin d) x i j).symm⟩) r,
          by rintro (rfl | ⟨j, rfl⟩)
             · exact ⟨Fin.last m, Fin.snoc_last (α := fun _ ↦ Fin d) y i⟩
             · exact ⟨j.castSucc, Fin.snoc_castSucc (α := fun _ ↦ Fin d) x i j⟩⟩
      have hstep : ∀ i : Fin m → Fin d,
          ∑ x : Fin d, f (m + 1) (Finset.univ.image (e (i, x))).card ^ 2 ≤
            (d : ℝ) ^ 2 * f m (Finset.univ.image i).card ^ 2 := fun i ↦ by
        set S := Finset.univ.image i; set k := S.card
        have hk1 : 1 ≤ k := Finset.card_pos.mpr
          (Finset.image_nonempty.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩)
        have hkm : k ≤ m :=
          Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fin]; rfl)
        have hkd : k < d := by omega
        have hsplit : ∑ x : Fin d, f (m + 1) (Finset.univ.image (e (i, x))).card ^ 2 =
            (k : ℝ) * f (m + 1) k ^ 2 + ((d : ℝ) - (k : ℝ)) * f (m + 1) (k + 1) ^ 2 := by
          simp_rw [himg_snoc i, show Finset.univ.image i = S from rfl]
          have h1 : ∑ x ∈ Finset.univ \ S, f (m + 1) (insert x S).card ^ 2 =
              ((d : ℝ) - (k : ℝ)) * f (m + 1) (k + 1) ^ 2 := by
            rw [Finset.sum_congr rfl (fun _ hx ↦ by
                rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2]),
              Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ S),
              Finset.card_univ, Fintype.card_fin, Nat.cast_sub hkd.le]
          have h2 : ∑ x ∈ S, f (m + 1) (insert x S).card ^ 2 = (k : ℝ) * f (m + 1) k ^ 2 := by
            rw [Finset.sum_congr rfl (fun _ hx ↦ by rw [Finset.insert_eq_of_mem hx]),
              Finset.sum_const, nsmul_eq_mul]
          rw [← Finset.sum_sdiff (Finset.subset_univ S), h1, h2, add_comm]
        have hf_rec : f (m + 1) k = (1 - (d : ℝ) / (k : ℝ)) * f (m + 1) (k + 1) := by
          have hIcc : Finset.Icc 1 (m + 1 - k) =
              insert (m + 1 - k) (Finset.Icc 1 (m + 1 - (k + 1))) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [show f (m + 1) k = ∏ j ∈ Finset.Icc 1 (m + 1 - k),
              (1 - (d : ℝ) / ((m + 1 - j : ℕ) : ℝ)) from rfl,
            hIcc, Finset.prod_insert (by simp; omega), show m + 1 - (m + 1 - k) = k by omega]
        have hf_shift : (1 - (d : ℝ) / (k : ℝ)) * f (m + 1) (k + 1) =
            (1 - (d : ℝ) / (m : ℝ)) * f m k := by
          rw [← hf_rec]
          have hIcc : Finset.Icc 1 (m + 1 - k) =
              insert 1 ((Finset.Icc 1 (m - k)).image (· + 1)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
            exact ⟨fun _ ↦ if h : j = 1 then Or.inl h else Or.inr ⟨j - 1, ⟨by omega, by omega⟩,
              by omega⟩, by rintro (rfl | ⟨_, ⟨_, _⟩, rfl⟩) <;> omega⟩
          rw [show f (m + 1) k = ∏ j ∈ Finset.Icc 1 (m + 1 - k),
              (1 - (d : ℝ) / ((m + 1 - j : ℕ) : ℝ)) from rfl, hIcc, Finset.prod_insert (by simp),
            Finset.prod_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
          simp only [show m + 1 - 1 = m by omega, Nat.add_sub_add_right]; rfl
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdk_pos : (0 : ℝ) < (d : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkd)
        have hrel : (k : ℝ) * f (m + 1) k ^ 2 + ((d : ℝ) - (k : ℝ)) * f (m + 1) (k + 1) ^ 2 =
            ((d : ℝ) * (k : ℝ) / ((d : ℝ) - (k : ℝ))) *
              (((d : ℝ) - (m : ℝ)) / (m : ℝ)) ^ 2 * f m k ^ 2 := by
          have hne : (1 - (d : ℝ) / (k : ℝ)) ≠ 0 := fun h ↦ by
            have := congrArg ((k : ℝ) * ·) h; field_simp [hk_pos.ne'] at this; linarith
          have hf1 : f (m + 1) (k + 1) =
              -((k : ℝ) / ((d : ℝ) - (k : ℝ))) * (1 - (d : ℝ) / (m : ℝ)) * f m k := by
            apply mul_left_cancel₀ hne; rw [hf_shift]; field_simp [hk_pos.ne', hdk_pos.ne']; ring
          rw [hf_rec, hf1]; field_simp [hk_pos.ne', hdk_pos.ne', hm_pos_r.ne']; ring
        rw [hsplit, hrel]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hdm_nn : (0 : ℝ) ≤ (d : ℝ) - (m : ℝ) := sub_nonneg.mpr (by exact_mod_cast hmd')
        have h1 : (k : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos_r).mpr (by exact_mod_cast hkm)
        have h2 : ((d : ℝ) - (m : ℝ)) / ((d : ℝ) - (k : ℝ)) ≤ 1 :=
          (div_le_one hdk_pos).mpr (by linarith [show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast hkm])
        have h3 : ((d : ℝ) - (m : ℝ)) / (m : ℝ) ≤ (d : ℝ) := by
          rw [div_le_iff₀ hm_pos_r]; nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_pos]
        rw [show ((d : ℝ) * (k : ℝ) / ((d : ℝ) - (k : ℝ))) * (((d : ℝ) - (m : ℝ)) / (m : ℝ)) ^ 2 =
          (d : ℝ) * ((k : ℝ) / (m : ℝ)) * (((d : ℝ) - (m : ℝ)) / ((d : ℝ) - (k : ℝ))) *
            (((d : ℝ) - (m : ℝ)) / (m : ℝ)) by field_simp [hm_pos_r.ne', hdk_pos.ne']]
        exact (show _ ≤ (d : ℝ) * 1 * 1 * (d : ℝ) by gcongr).trans_eq (by ring)
      calc ∑ i : Fin m → Fin d, ∑ x : Fin d, f (m + 1) (Finset.univ.image (e (i, x))).card ^ 2
          ≤ (d : ℝ) ^ 2 * ∑ i : Fin m → Fin d, f m (Finset.univ.image i).card ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hstep i
        _ ≤ (d : ℝ) ^ 2 * (d : ℝ) ^ (2 * m - 1) :=
            mul_le_mul_of_nonneg_left (ih hm_pos hmd') (sq_nonneg _)
        _ = (d : ℝ) ^ (2 * (m + 1) - 1) := by
            rw [← pow_add, show 2 + (2 * m - 1) = 2 * (m + 1) - 1 by omega]

/-- Equation `(e7.29)` identification: for `1 ≤ d ≤ n` and single-Hoeffding kernels `g` (with `g 1`
centered), `permWStat d (finPopTensor d g) π = ∑_{s=1}^d (1 / s!) ∑_{i ∈ [d]^s_Inj} g_s(π ∘ i)`. -/
theorem permWStat_finPopTensor_eq {d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {g : ∀ s : ℕ, (Fin s → Fin n) → ℝ} (hg1_hoeff : IsSingleHoeffdingTensor (g 1))
    (π : Equiv.Perm (Fin n)) :
    permWStat d (finPopTensor d g) π = ∑ s ∈ Finset.Icc 1 d, (1 / (s.factorial : ℝ)) *
        ∑ i ∈ (injTupleSet n s).filter (fun i ↦ ∀ r : Fin s, (i r : ℕ) < d), g s (π ∘ i) := by
  rw [permWStat_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs_eq : s = 1
  · subst hs_eq; rw [permWStatTerm_one_eq_sum]
    have hsum_g1 : ∑ a : Fin n, g 1 (fun _ ↦ π a) = 0 := by
      have h0 := (isSingleHoeffdingTensor_iff_sum_update (by omega : 0 < n)).mp hg1_hoeff 0
        (fun _ ↦ ⟨0, by omega⟩)
      simp_rw [show ∀ b : Fin n, Function.update (fun _ : Fin 1 ↦ (⟨0, by omega⟩ : Fin n)) 0 b =
        fun _ ↦ b from fun _ ↦ funext fun r ↦ by fin_cases r; simp] at h0
      exact (Equiv.sum_comp π (fun b ↦ g 1 (fun _ ↦ b))).trans h0
    rw [show ∑ a : Fin n, finPopTensor d g 1 (fun _ ↦ a) (fun _ ↦ π a) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ (a : ℕ) < d), g 1 (fun _ ↦ π a) from by
        simp only [finPopTensor_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hsum_g1, mul_zero, sub_zero, Finset.sum_filter]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
      Nat.factorial_one, Nat.cast_one, div_one, one_mul]
    exact Finset.sum_bij (fun a _ ↦ (fun _ : Fin 1 ↦ a))
      (fun _ ha ↦ Finset.mem_filter.mpr
        ⟨mem_injTupleSet.mpr (fun u v _ ↦ by fin_cases u; fin_cases v; rfl),
         fun _ ↦ (Finset.mem_filter.mp ha).2⟩) (fun _ _ _ _ h ↦ congrFun h 0)
      (fun i hi ↦ ⟨i 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2 0⟩,
        funext fun u ↦ by fin_cases u; rfl⟩) (fun _ _ ↦ rfl)
  · rw [permWStatTerm_apply, Finset.mul_sum,
      ← Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ by
        rw [finPopTensor_of_ne_one d g hs_eq,
          ite_eq_right (fun h ↦ hni (Finset.mem_filter.mpr ⟨hi, h⟩)), mul_zero, zero_mul]]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi_inj, hi_lt⟩ := Finset.mem_filter.mp hi
    rw [finPopTensor_of_ne_one d g hs_eq,
      Finset.card_image_of_injective _ (mem_injTupleSet.mp hi_inj), Finset.card_univ,
      Fintype.card_fin, finPopAlpha_self, ite_eq_left hi_lt, mul_one]

/-- Nonnegativity of the finite-population limiting variance `((d / (m - 1)) * (1 - d / m)) * x^2`.
-/
lemma finPopVar_nonneg {d m : ℕ} (hd : d ≤ m) (hm2 : 2 ≤ m) (x : ℝ) :
    0 ≤ ((d : ℝ) / ((m : ℝ) - 1)) * (1 - (d : ℝ) / (m : ℝ)) * x ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm2]
  have hsub : 0 ≤ 1 - (d : ℝ) / (m : ℝ) :=
    sub_nonneg.mpr ((div_le_one hm_pos).mpr (by exact_mod_cast hd))
  positivity

/-- **Remark `r7.8` (Repaired Finite Population CLT, `(e7.30)`)**: for `2 ≤ d`, `4 * d^2 ≤ n`,
single-Hoeffding kernels `g_s` (`1 ≤ s ≤ d`) with `0 < ∑_j g_1(j)^2`, and `T` satisfying
`T π - μ = permWStat d (finPopTensor d g) π`,
`d_KS(T, N(μ, σ^2)) ≤ (2^19 * 451 * √(n / d)) * (‖g_1‖_{ℓ_3} / ‖g_1‖_{ℓ_2})^3 +
  2 * C_d * ∑_{s=2}^d (1 / s!) * (d / √n)^{s - 1} * (‖g_s‖_{ℓ_2} / ‖g_1‖_{ℓ_2})`
with `σ^2 = (d / (n - 1)) * (1 - d / n) * ‖g_1‖_{ℓ_2}^2`. See `counterexample_remark78_first_term`
for why the paper's printed `1 / √(d n)` must be `√(n / d)`. -/
theorem finite_population_clt {d : ℕ} (hd : 2 ≤ d) (hn : 4 * d ^ 2 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {g : ∀ s : ℕ, (Fin s → Fin n) → ℝ}
    (hg_hoeff : ∀ s ∈ Finset.Icc 1 d, IsSingleHoeffdingTensor (g s))
    (hg1_ne : 0 < ∑ j : Fin n, g 1 (fun _ ↦ j) ^ 2)
    {T : Equiv.Perm (Fin n) → ℝ} {μ : ℝ}
    (hT : ∀ π : Equiv.Perm (Fin n), T π - μ = permWStat d (finPopTensor d g) π) :
    let norm2 (s : ℕ) : ℝ := Real.sqrt (∑ j : Fin s → Fin n, g s j ^ 2)
    let norm3_1 : ℝ := (∑ j : Fin n, |g 1 (fun _ ↦ j)| ^ 3) ^ ((1 : ℝ) / 3)
    let σsq : ℝ := ((d : ℝ) / ((n : ℝ) - 1)) * (1 - (d : ℝ) / (n : ℝ)) * (norm2 1) ^ 2
    kolmogorovSmirnovDist ((Equiv.Perm.uniformMeasure (Fin n)).map T)
        (gaussianReal μ ⟨σsq, finPopVar_nonneg (by nlinarith) (by nlinarith) (norm2 1)⟩) ≤
      ((2 : ℝ) ^ 19 * 451 * Real.sqrt ((n : ℝ) / (d : ℝ))) * (norm3_1 / norm2 1) ^ 3 +
        2 * (5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ)) *
          ∑ s ∈ Finset.Icc 2 d,
            (1 / (s.factorial : ℝ)) * ((d : ℝ) / Real.sqrt (n : ℝ)) ^ (s - 1) *
              (norm2 s / norm2 1) := by
  intro norm2 norm3_1 σsq
  have hd1 : 1 ≤ d := by omega
  have hdn : d ≤ n := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by nlinarith : 2 ≤ n)]
  have hdn_r : 4 * (d : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnd_ratio : (d : ℝ) / (n : ℝ) ≤ 1 / 8 := by
    rw [div_le_iff₀ hn_pos]; nlinarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
  have h1sub_pos : (7 / 8 : ℝ) ≤ 1 - (d : ℝ) / (n : ℝ) := by linarith
  have h1pos : 0 < 1 - (d : ℝ) / (n : ℝ) := by linarith
  have hsum1_eq : (∑ j : Fin 1 → Fin n, g 1 j ^ 2) = ∑ j : Fin n, g 1 (fun _ ↦ j) ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm]; rfl
  have hnorm2_1_sq : (norm2 1) ^ 2 = ∑ j : Fin n, g 1 (fun _ ↦ j) ^ 2 := by
    dsimp only [norm2]; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hsum1_eq]
  have hnorm2_1_pos : 0 < norm2 1 := Real.sqrt_pos.mpr (hsum1_eq.symm ▸ hg1_ne)
  have hσsq_pos : 0 < σsq := by dsimp only [σsq]; positivity
  set σ : ℝ := Real.sqrt σsq; have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσsq_pos
  have hσ_sq : σ ^ 2 = σsq := Real.sq_sqrt hσsq_pos.le
  let ξ := finPopTensor d g
  have hξ : ∀ s ∈ Finset.Icc 1 d, IsHoeffdingTensor (ξ s) := fun s hs ↦
    isHoeffdingTensor_finPopTensor hdn hd1 (Finset.mem_Icc.mp hs).1 (hg_hoeff s hs)
  let D : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < d
  have hD_card : D.card = d := card_fin_lt_eq hdn
  have hsum_i_sq : ∑ i : Fin n, ((if (i : ℕ) < d then (1 : ℝ) else 0) - (d : ℝ) / (n : ℝ)) ^ 2 =
      (d : ℝ) * (1 - (d : ℝ) / (n : ℝ)) := by
    have h1 : ∑ i ∈ Finset.univ \ D,
          ((if (i : ℕ) < d then (1 : ℝ) else 0) - (d : ℝ) / (n : ℝ)) ^ 2 =
        ((n : ℝ) - (d : ℝ)) * ((d : ℝ) / (n : ℝ)) ^ 2 := by
      rw [Finset.sum_congr rfl (fun _ hi ↦ by
          have hni : ¬(_ : ℕ) < d := fun h ↦
            (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨by simp, h⟩)
          rw [ite_eq_right hni, zero_sub, neg_sq]),
        Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ D),
        Finset.card_univ, Fintype.card_fin, hD_card, Nat.cast_sub hdn]
    have h2 : ∑ i ∈ D, ((if (i : ℕ) < d then (1 : ℝ) else 0) - (d : ℝ) / (n : ℝ)) ^ 2 =
        (d : ℝ) * (1 - (d : ℝ) / (n : ℝ)) ^ 2 := by
      rw [Finset.sum_congr rfl (fun _ hi ↦ by rw [ite_eq_left (Finset.mem_filter.mp hi).2]),
        Finset.sum_const, nsmul_eq_mul, hD_card]
    rw [← Finset.sum_sdiff (Finset.subset_univ D), h1, h2]; field_simp [hn_pos.ne']; ring
  have hβ₁ : hoeffdingBeta 1 (ξ 1) = ((n : ℝ) - 1) * σ ^ 2 := by
    rw [hoeffdingBeta_one_eq_sum_fin, hσ_sq,
      show ∑ i : Fin n, ∑ j : Fin n, ξ 1 (fun _ ↦ i) (fun _ ↦ j) ^ 2 =
          (∑ i : Fin n, ((if (i : ℕ) < d then (1 : ℝ) else 0) - (d : ℝ) / (n : ℝ)) ^ 2) *
            ∑ j : Fin n, g 1 (fun _ ↦ j) ^ 2 from by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by
          simp only [ξ, finPopTensor_one, mul_pow, ← Finset.mul_sum],
      hsum_i_sq, ← hnorm2_1_sq]; dsimp only [σsq]; field_simp [hn1_pos.ne']
  let v : ℝ≥0 := ⟨σsq, finPopVar_nonneg (by nlinarith) (by nlinarith) (norm2 1)⟩
  let v' : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have _ : IsProbabilityMeasure ((Equiv.Perm.uniformMeasure (Fin n)).map (permWStat d ξ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  change kolmogorovSmirnovDist ((Equiv.Perm.uniformMeasure (Fin n)).map T) (gaussianReal μ v) ≤ _
  rw [show (Equiv.Perm.uniformMeasure (Fin n)).map T =
        ((Equiv.Perm.uniformMeasure (Fin n)).map (permWStat d ξ)).map (fun x : ℝ ↦ x + μ) from by
      rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
      congr 1; funext π; dsimp only [Function.comp_apply]; linarith [hT π],
    show gaussianReal μ v = (gaussianReal 0 v').map (fun x : ℝ ↦ x + μ) from by
      rw [gaussianReal_map_add_const, zero_add, show v = v' from NNReal.eq hσ_sq.symm],
    kolmogorovSmirnovDist_map_add_const]
  refine (high_dim_combinatorial_clt_gaussianReal hd1 hn hξ hσ_pos hβ₁).trans ?_
  have hterm1 : ((2 : ℝ) ^ 18 * 451 / ((n : ℝ) * σ ^ 3)) * hoeffdingLambda (ξ 1) ≤
      ((2 : ℝ) ^ 19 * 451 * Real.sqrt ((n : ℝ) / (d : ℝ))) * (norm3_1 / norm2 1) ^ 3 := by
    have hΛ_fac : hoeffdingLambda (ξ 1) =
        (∑ i : Fin n, |(if (i : ℕ) < d then (1 : ℝ) else 0) - (d : ℝ) / (n : ℝ)| ^ 3) *
          ∑ j : Fin n, |g 1 (fun _ ↦ j)| ^ 3 := by
      rw [hoeffdingLambda_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [ξ, finPopTensor_one, abs_mul, mul_pow, ← Finset.mul_sum]
    have hΛ_i_le : ∑ i : Fin n,
          |(if (i : ℕ) < d then (1 : ℝ) else 0) - (d : ℝ) / (n : ℝ)| ^ 3 ≤
        (d : ℝ) * (1 - (d : ℝ) / (n : ℝ)) := by
      rw [← hsum_i_sq]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle1 : |(if (i : ℕ) < d then (1 : ℝ) else 0) - (d : ℝ) / (n : ℝ)| ≤ 1 := by
        rw [abs_le]; split_ifs <;> constructor <;> linarith [div_nonneg hd_pos.le hn_pos.le]
      rw [← sq_abs ((if (i : ℕ) < d then (1 : ℝ) else 0) - (d : ℝ) / (n : ℝ))]
      nlinarith [sq_nonneg |(if (i : ℕ) < d then (1 : ℝ) else 0) - (d : ℝ) / (n : ℝ)|]
    have hnorm3_cube : norm3_1 ^ 3 = ∑ j : Fin n, |g 1 (fun _ ↦ j)| ^ 3 := by
      dsimp only [norm3_1]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      norm_num
    have hcoeff : ((d : ℝ) * (1 - (d : ℝ) / (n : ℝ))) / ((n : ℝ) * σ ^ 3) ≤
        2 * Real.sqrt ((n : ℝ) / (d : ℝ)) / (norm2 1) ^ 3 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [show (((d : ℝ) * (1 - (d : ℝ) / (n : ℝ))) / ((n : ℝ) * σ ^ 3)) ^ 2 =
            (((n : ℝ) - 1) ^ 3 / ((n : ℝ) ^ 2 * (d : ℝ) * (1 - (d : ℝ) / (n : ℝ)))) *
              (1 / (norm2 1) ^ 6) from by
          rw [div_pow, mul_pow, mul_pow, show (σ ^ 3) ^ 2 = (σ ^ 2) ^ 3 by ring, hσ_sq]
          dsimp only [σsq]
          field_simp [hn_pos.ne', hd_pos.ne', hn1_pos.ne', h1pos.ne', hnorm2_1_pos.ne'],
        show (2 * Real.sqrt ((n : ℝ) / (d : ℝ)) / (norm2 1) ^ 3) ^ 2 =
            (4 * (n : ℝ) / (d : ℝ)) * (1 / (norm2 1) ^ 6) from by
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) hd_pos]
      have hle_n : ((n : ℝ) - 1) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ hn1_pos.le (by linarith) 3
      have h4 : 1 ≤ 4 * (1 - (d : ℝ) / (n : ℝ)) := by linarith
      calc ((n : ℝ) - 1) ^ 3 * (d : ℝ) ≤ (n : ℝ) ^ 3 * (d : ℝ) * 1 := by nlinarith
        _ ≤ (n : ℝ) ^ 3 * (d : ℝ) * (4 * (1 - (d : ℝ) / (n : ℝ))) := by gcongr
        _ = 4 * (n : ℝ) * ((n : ℝ) ^ 2 * (d : ℝ) * (1 - (d : ℝ) / (n : ℝ))) := by ring
    rw [hΛ_fac, ← hnorm3_cube, div_pow]
    have hnn3 : 0 ≤ norm3_1 ^ 3 := hnorm3_cube.symm ▸ Finset.sum_nonneg fun _ _ ↦ by positivity
    calc ((2 : ℝ) ^ 18 * 451 / ((n : ℝ) * σ ^ 3)) *
            ((∑ i : Fin n, |(if (i : ℕ) < d then (1 : ℝ) else 0) - (d : ℝ) / (n : ℝ)| ^ 3) *
              norm3_1 ^ 3)
        ≤ ((2 : ℝ) ^ 18 * 451 / ((n : ℝ) * σ ^ 3)) *
            (((d : ℝ) * (1 - (d : ℝ) / (n : ℝ))) * norm3_1 ^ 3) := by gcongr
      _ = ((2 : ℝ) ^ 18 * 451) * (((d : ℝ) * (1 - (d : ℝ) / (n : ℝ))) / ((n : ℝ) * σ ^ 3)) *
            norm3_1 ^ 3 := by ring
      _ ≤ ((2 : ℝ) ^ 18 * 451) * (2 * Real.sqrt ((n : ℝ) / (d : ℝ)) / (norm2 1) ^ 3) *
            norm3_1 ^ 3 := by gcongr
      _ = ((2 : ℝ) ^ 19 * 451 * Real.sqrt ((n : ℝ) / (d : ℝ))) *
            (norm3_1 ^ 3 / (norm2 1) ^ 3) := by ring
  have hterm2 : (5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ) / σ) *
        ∑ s ∈ Finset.Icc 2 d, Real.sqrt (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s) ≤
      2 * (5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ)) *
        ∑ s ∈ Finset.Icc 2 d, (1 / (s.factorial : ℝ)) *
          ((d : ℝ) / Real.sqrt (n : ℝ)) ^ (s - 1) * (norm2 s / norm2 1) := by
    set Cd := 5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ)
    rw [div_eq_mul_inv, mul_assoc Cd, mul_comm 2 Cd, mul_assoc Cd]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
    obtain ⟨hs2, hsd⟩ := Finset.mem_Icc.mp hs
    have hsf_pos : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
    have hβs_le : hoeffdingBeta s (ξ s) ≤
        ((d : ℝ) ^ (2 * s - 1) / (s.factorial : ℝ) ^ 2) * (norm2 s) ^ 2 := by
      have hhs : s ≠ 1 := by omega
      rw [show hoeffdingBeta s (ξ s) =
          (∑ i : Fin s → Fin n, (finPopAlpha d s (Finset.univ.image i).card *
              (if ∀ r : Fin s, (i r : ℕ) < d then (1 : ℝ) else 0)) ^ 2) * (norm2 s) ^ 2 from by
        rw [hoeffdingBeta_apply, show (norm2 s) ^ 2 = ∑ j : Fin s → Fin n, g s j ^ 2 from
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          simp only [ξ, finPopTensor_of_ne_one d g hhs, mul_pow, ← Finset.mul_sum]]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [show ∑ i : Fin s → Fin n, (finPopAlpha d s (Finset.univ.image i).card *
              (if ∀ r : Fin s, (i r : ℕ) < d then (1 : ℝ) else 0)) ^ 2 =
            ∑ i : Fin s → Fin d, finPopAlpha d s (Finset.univ.image i).card ^ 2 from by
        symm
        rw [← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.filter fun i : Fin s → Fin n ↦ ∀ r : Fin s, (i r : ℕ) < d))
          fun _ _ hni ↦ by
            have hnot : ¬∀ r : Fin s, (_ : ℕ) < d := fun h ↦
              hni (Finset.mem_filter.mpr ⟨by simp, h⟩)
            simp [hnot]]
        exact Finset.sum_bij (fun i _ ↦ Fin.castLE hdn ∘ i)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨by simp, fun r ↦ (i r).2⟩)
          (fun _ _ _ _ h ↦ funext fun r ↦ Fin.castLE_injective hdn (congrFun h r))
          (fun i hi ↦ ⟨fun r ↦ ⟨(i r).1, (Finset.mem_filter.mp hi).2 r⟩, by simp,
            funext fun _ ↦ Fin.ext rfl⟩)
          (fun i _ ↦ by
            have hlt : ∀ r : Fin s, ((Fin.castLE hdn ∘ i) r : ℕ) < d := fun r ↦ (i r).2
            rw [ite_eq_left hlt, mul_one, ← Finset.image_image,
              Finset.card_image_of_injective _ (Fin.castLE_injective hdn)])]
      have hbd := sum_finPopAlpha_sq_le hd1 (by omega : 1 ≤ s) hsd
      simp_rw [mul_pow, ← Finset.mul_sum] at hbd
      rwa [le_div_iff₀ (sq_pos_of_pos hsf_pos), mul_comm]
    refine le_of_sq_le_sq ?_ (by have : 0 ≤ norm2 s := Real.sqrt_nonneg _; positivity)
    rw [mul_pow, inv_pow, hσ_sq,
      Real.sq_sqrt (div_nonneg (hoeffdingBeta_nonneg s (ξ s)) (by positivity))]
    refine (show σsq⁻¹ * (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s) ≤
      σsq⁻¹ * ((((d : ℝ) ^ (2 * s - 1) / (s.factorial : ℝ) ^ 2) * (norm2 s) ^ 2) /
        (n : ℝ) ^ s) by gcongr).trans ?_
    rw [show σsq⁻¹ * ((((d : ℝ) ^ (2 * s - 1) / (s.factorial : ℝ) ^ 2) * (norm2 s) ^ 2) /
          (n : ℝ) ^ s) = (((n : ℝ) - 1) / ((n : ℝ) * (1 - (d : ℝ) / (n : ℝ)))) *
          (((1 / (s.factorial : ℝ)) * ((d : ℝ) / Real.sqrt (n : ℝ)) ^ (s - 1) *
            (norm2 s / norm2 1)) ^ 2) from by
        dsimp only [σsq]
        rw [mul_pow, mul_pow, div_pow, div_pow, div_pow,
          show ((Real.sqrt (n : ℝ)) ^ (s - 1)) ^ 2 = (n : ℝ) ^ (s - 1) from by
            rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hn_pos.le],
          show (d : ℝ) ^ (2 * s - 1) = (d : ℝ) * ((d : ℝ) ^ (s - 1)) ^ 2 from by
            rw [← pow_mul, ← pow_succ', show (s - 1) * 2 + 1 = 2 * s - 1 by omega],
          show (n : ℝ) ^ s = (n : ℝ) * (n : ℝ) ^ (s - 1) from by
            rw [← pow_succ', show s - 1 + 1 = s by omega]]
        field_simp [hn_pos.ne', hd_pos.ne', hn1_pos.ne', h1pos.ne', hsf_pos.ne', hnorm2_1_pos.ne'],
      mul_pow (2 : ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_iff₀ (by positivity)]; nlinarith [h1sub_pos]
  linarith

/-- **Counterexample to the verbatim first-term prefactor in Remark `r7.8` (`(e7.30)`)**: for
`d = 2` and `n = 2 * 10^9`, taking balanced `±1` single-Hoeffding `g_1` and `g_2 = 0` gives
`T(π) = g_1(π(0)) + g_1(π(1)) ∈ {-2, 0, 2}` with `d_KS(T, N(0, σ^2)) ≥ 1 / 4`, strictly exceeding
the verbatim `(e7.30)` bound `2^19 * 451 / √(2 n) * (‖g_1‖_3 / ‖g_1‖_2)^3`. -/
theorem counterexample_remark78_first_term :
    ∃ (n : ℕ) (hn : 4 * 2 ^ 2 ≤ n) (inst : MeasurableSpace (Equiv.Perm (Fin n)))
      (_ : @MeasurableSingletonClass (Equiv.Perm (Fin n)) inst)
      (g : ∀ s : ℕ, (Fin s → Fin n) → ℝ),
      (∀ s ∈ Finset.Icc 1 2, IsSingleHoeffdingTensor (g s)) ∧
      (0 < ∑ j : Fin n, g 1 (fun _ ↦ j) ^ 2) ∧
      let norm2_1 : ℝ := Real.sqrt (∑ j : Fin 1 → Fin n, g 1 j ^ 2)
      let norm3_1 : ℝ := (∑ j : Fin n, |g 1 (fun _ ↦ j)| ^ 3) ^ ((1 : ℝ) / 3)
      let σsq : ℝ := ((2 : ℝ) / ((n : ℝ) - 1)) * (1 - (2 : ℝ) / (n : ℝ)) * norm2_1 ^ 2
      ((2 : ℝ) ^ 19 * 451 / Real.sqrt ((2 : ℝ) * (n : ℝ))) * (norm3_1 / norm2_1) ^ 3 <
        @kolmogorovSmirnovDist
          ((@Equiv.Perm.uniformMeasure (Fin n) inst).map (permWStat 2 (finPopTensor 2 g)))
          (gaussianReal 0 ⟨σsq, finPopVar_nonneg (by omega : 2 ≤ n) (by omega) norm2_1⟩) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 ^ 20 * 451 < m := ⟨10 ^ 9, by norm_num⟩
  let n : ℕ := 2 * m; have hn : 4 * 2 ^ 2 ≤ n := by omega
  let instP : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let instS : @MeasurableSingletonClass (Equiv.Perm (Fin n)) instP := ⟨fun _ ↦ trivial⟩
  let g : ∀ s : ℕ, (Fin s → Fin n) → ℝ | 1, j => if (j 0 : ℕ) < m then 1 else -1 | _, _ => 0
  let M : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < m
  have hM_card : M.card = m := card_fin_lt_eq (by omega : m ≤ n)
  have hg1_hoeff : IsSingleHoeffdingTensor (g 1) := by
    rw [isSingleHoeffdingTensor_iff_sum_update (by omega : 0 < n)]; intro r i₀; fin_cases r
    simp_rw [show ∀ x : Fin n, Function.update i₀ ⟨0, by omega⟩ x = fun _ ↦ x from fun _ ↦
      funext fun u ↦ by fin_cases u; simp]
    have h1 : ∑ x ∈ Finset.univ \ M, g 1 (fun _ ↦ x) = (m : ℝ) * (-1) := by
      rw [Finset.sum_congr rfl (fun _ hx ↦ by
          simp only [g]; rw [ite_eq_right (fun h ↦
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨by simp, h⟩))]),
        Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ,
        Fintype.card_fin, hM_card, show n - m = m by omega, nsmul_eq_mul]
    have h2 : ∑ x ∈ M, g 1 (fun _ ↦ x) = (m : ℝ) * 1 := by
      rw [Finset.sum_congr rfl (fun _ hx ↦ by
          simp only [g]; rw [ite_eq_left (Finset.mem_filter.mp hx).2]),
        Finset.sum_const, hM_card, nsmul_eq_mul]
    rw [← Finset.sum_sdiff (Finset.subset_univ M), h1, h2]; ring
  have hg_hoeff : ∀ s ∈ Finset.Icc 1 2, IsSingleHoeffdingTensor (g s) := fun s hs ↦ by
    rcases (show s = 1 ∨ s = 2 by have := Finset.mem_Icc.mp hs; omega) with rfl | rfl
    · exact hg1_hoeff
    · rw [isSingleHoeffdingTensor_iff]; intro _ _; simp [g]
  have hsq_g1 : ∑ j : Fin n, g 1 (fun _ ↦ j) ^ 2 = (n : ℝ) := by
    simp [show ∀ j : Fin n, g 1 (fun _ ↦ j) ^ 2 = 1 from fun _ ↦ by
      simp only [g]; split_ifs <;> norm_num]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨n, hn, instP, instS, g, hg_hoeff, hsq_g1.symm ▸ hn_pos, ?_⟩; dsimp only
  have hnorm2_sq : ∑ j : Fin 1 → Fin n, g 1 j ^ 2 = (n : ℝ) :=
    (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm _).symm.trans hsq_g1
  have hnorm3 : (∑ j : Fin n, |g 1 (fun _ ↦ j)| ^ 3) = (n : ℝ) := by
    simp [show ∀ j : Fin n, |g 1 (fun _ ↦ j)| ^ 3 = 1 from fun _ ↦ by
      simp only [g]; split_ifs <;> norm_num]
  have hW_eq : ∀ π : Equiv.Perm (Fin n), permWStat 2 (finPopTensor 2 g) π =
      g 1 (fun _ ↦ π ⟨0, by omega⟩) + g 1 (fun _ ↦ π ⟨1, by omega⟩) := fun π ↦ by
    rw [permWStat_finPopTensor_eq (by omega) (by omega) hg1_hoeff π,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      show ∑ i ∈ (injTupleSet n 2).filter (fun i ↦ ∀ r : Fin 2, (i r : ℕ) < 2), g 2 (π ∘ i) = 0
        by simp [g], mul_zero, add_zero, Nat.factorial_one, Nat.cast_one, div_one, one_mul,
      show (injTupleSet n 1).filter (fun i ↦ ∀ r : Fin 1, (i r : ℕ) < 2) =
          {fun _ ↦ (⟨0, by omega⟩ : Fin n), fun _ ↦ (⟨1, by omega⟩ : Fin n)} from by
        ext i; simp only [Finset.mem_filter, mem_injTupleSet, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;>
          exact ⟨fun u v _ ↦ by fin_cases u; fin_cases v; rfl, fun r ↦ by fin_cases r; simp⟩⟩
        have h0 : (i 0 : ℕ) < 2 := hlt 0
        by_cases hi0 : (i 0 : ℕ) = 0
        · exact Or.inl (funext fun r ↦ by fin_cases r; exact Fin.ext hi0)
        · have hi1 : (i 0 : ℕ) = 1 := by omega
          exact Or.inr (funext fun r ↦ by fin_cases r; exact Fin.ext hi1),
      Finset.sum_pair (fun h ↦ by have := congrArg Fin.val (congrFun h 0); norm_num at this)]; rfl
  have hn2_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
  have h1sub_pos : (0 : ℝ) < 1 - (2 : ℝ) / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr (by linarith))
  let v : ℝ≥0 := ⟨(2 : ℝ) / ((n : ℝ) - 1) * (1 - (2 : ℝ) / (n : ℝ)) *
    (Real.sqrt (∑ j : Fin 1 → Fin n, g 1 j ^ 2)) ^ 2,
    finPopVar_nonneg (by omega : 2 ≤ n) (by omega) _⟩
  let μW := (Equiv.Perm.uniformMeasure (Fin n)).map (permWStat 2 (finPopTensor 2 g))
  change _ < kolmogorovSmirnovDist μW (gaussianReal 0 v)
  have hks_ge : (1 / 4 : ℝ) ≤ kolmogorovSmirnovDist μW (gaussianReal 0 v) := by
    have hv0 : v ≠ 0 := fun hv ↦ (show (0 : ℝ) < (v : ℝ) by
      change 0 < (2 : ℝ) / ((n : ℝ) - 1) * (1 - (2 : ℝ) / (n : ℝ)) *
        (Real.sqrt (∑ j : Fin 1 → Fin n, g 1 j ^ 2)) ^ 2
      rw [hnorm2_sq, Real.sq_sqrt hn_pos.le]; have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      positivity).ne' (congrArg NNReal.toReal hv)
    have hcdf_W : (3 / 4 : ℝ) ≤ (cdf μW 0 : ℝ) := by
      rw [Measure.cdf_map _ _ (measurable_of_countable _).aemeasurable 0,
        show permWStat 2 (finPopTensor 2 g) ⁻¹' Set.Iic 0 =
          ({π | 0 < permWStat 2 (finPopTensor 2 g) π})ᶜ from by ext π; simp [not_lt],
        probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      have hpos_eq : {π : Equiv.Perm (Fin n) | 0 < permWStat 2 (finPopTensor 2 g) π} =
          ⋃ y₁ ∈ (M : Set (Fin n)), ⋃ y₂ ∈ ((M.erase y₁ : Finset (Fin n)) : Set (Fin n)),
            {π | π ⟨0, by omega⟩ = y₁ ∧ π ⟨1, by omega⟩ = y₂} := by
        ext π; simp only [Set.mem_ofPred_eq, hW_eq, Set.mem_iUnion, Finset.mem_coe,
          Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, M]
        refine ⟨fun hgt ↦ ?_,
          by rintro ⟨_, hy₁, _, ⟨_, hy₂⟩, h0, h1⟩; rw [h0, h1]; simp [g, hy₁, hy₂]⟩
        have h0 : (π ⟨0, by omega⟩ : ℕ) < m := by
          by_contra h; simp only [g, ite_eq_right h] at hgt; split_ifs at hgt <;> linarith
        have h1 : (π ⟨1, by omega⟩ : ℕ) < m := by
          by_contra h; simp only [g, ite_eq_right h] at hgt; split_ifs at hgt; linarith
        exact ⟨π ⟨0, by omega⟩, h0, π ⟨1, by omega⟩,
          ⟨fun heq ↦ by have := congrArg Fin.val (π.injective heq); norm_num at this, h1⟩, rfl, rfl⟩
      have hprob_pos : (Equiv.Perm.uniformMeasure (Fin n)).real
            {π | 0 < permWStat 2 (finPopTensor 2 g) π} ≤ 1 / 4 := by
        rw [hpos_eq]
        refine ((measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)).trans ?_
        rw [show ∑ y₁ ∈ M, ∑ y₂ ∈ M.erase y₁, (Equiv.Perm.uniformMeasure (Fin n)).real
              {π | π ⟨0, by omega⟩ = y₁ ∧ π ⟨1, by omega⟩ = y₂} =
            ((m : ℝ) * ((m : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) from by
            rw [Finset.sum_congr rfl fun y₁ hy₁ ↦ by
              rw [Finset.sum_congr rfl fun y₂ hy₂ ↦ by
                rw [Equiv.Perm.uniformMeasure_real_apply_pair_eq
                  (fun h ↦ by have := congrArg Fin.val h; norm_num at this)
                  (Finset.mem_erase.mp hy₂).1.symm, Fintype.card_fin],
                Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hy₁, hM_card,
                Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one],
              Finset.sum_const, hM_card, nsmul_eq_mul]; ring,
          div_le_div_iff₀ (by nlinarith) (by norm_num)]
        have hn_eq : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (rfl : n = 2 * m)
        nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast (by omega : 1 ≤ m)]
      linarith
    have h0 := abs_cdf_sub_le_kolmogorovSmirnovDist μW (gaussianReal 0 v) 0
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 hv0] at h0
    linarith [le_abs_self ((cdf μW 0 : ℝ) - 1 / 2)]
  have hrhs_lt : ((2 : ℝ) ^ 19 * 451 / Real.sqrt ((2 : ℝ) * (n : ℝ))) *
        (((∑ j : Fin n, |g 1 (fun _ ↦ j)| ^ 3) ^ ((1 : ℝ) / 3)) /
          Real.sqrt (∑ j : Fin 1 → Fin n, g 1 j ^ 2)) ^ 3 < 1 / 4 := by
    rw [hnorm3, hnorm2_sq, div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul hn_pos.le, show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one,
      show (Real.sqrt (n : ℝ)) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) from by
        rw [pow_succ, Real.sq_sqrt hn_pos.le], Real.sqrt_mul (by norm_num),
      show ((2 : ℝ) ^ 19 * 451 / (Real.sqrt 2 * Real.sqrt (n : ℝ))) *
          ((n : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))) =
        ((2 : ℝ) ^ 19 * 451) / (Real.sqrt 2 * (n : ℝ)) from by
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hn_pos.ne', hsn, hs2]; linarith [Real.mul_self_sqrt hn_pos.le]]
    have hrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
    refine lt_of_le_of_lt (show _ ≤ ((2 : ℝ) ^ 19 * 451) / (1 * (n : ℝ)) by gcongr) ?_
    rw [one_mul, div_lt_div_iff₀ hn_pos (by norm_num)]
    have hn_eq : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (rfl : n = 2 * m)
    have hm_r : ((2 ^ 20 * 451 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hm
    push_cast at hm_r; nlinarith
  exact lt_of_lt_of_le hrhs_lt hks_ge

end FinitePopulation

/-! ## Concrete Nontrivial Witness for Theorem `t2.2` -/

section Witnesses

/-- Concrete nontrivial witness (`d = 1`, `n = 4`) verifying all hypotheses and the conclusion of
`high_dim_combinatorial_clt` (`t2.2`) on a non-vanishing Hoeffding tensor. -/
theorem high_dim_combinatorial_clt_witness :
    ∃ (inst : MeasurableSpace (Equiv.Perm (Fin 4)))
      (_ : @MeasurableSingletonClass (Equiv.Perm (Fin 4)) inst)
      (ξ : ∀ s : ℕ, (Fin s → Fin 4) → (Fin s → Fin 4) → ℝ),
      (∀ s ∈ Finset.Icc 1 1, IsHoeffdingTensor (ξ s)) ∧
      hoeffdingBeta 1 (ξ 1) = (4 : ℝ) - 1 ∧ permWStat 1 ξ (1 : Equiv.Perm (Fin 4)) ≠ 0 ∧
      @kolmogorovSmirnovDist ((@Equiv.Perm.uniformMeasure (Fin 4) inst).map (permWStat 1 ξ))
          (gaussianReal 0 1) ≤
        ((2 : ℝ) ^ 18 * 451 / ((4 : ℕ) : ℝ)) * hoeffdingLambda (ξ 1) +
          5 * ((1 : ℕ) : ℝ) ^ 2 * Real.exp ((1 : ℕ) : ℝ) * ((2 * 1).factorial : ℝ) *
            ∑ s ∈ Finset.Icc 2 1, Real.sqrt (hoeffdingBeta s (ξ s) / ((4 : ℕ) : ℝ) ^ s) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 4)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin 4)) := ⟨fun _ ↦ trivial⟩
  let ξ : ∀ s : ℕ, (Fin s → Fin 4) → (Fin s → Fin 4) → ℝ
    | 1, i, p => (Real.sqrt 3 / 4) * (if (i 0 : ℕ) < 2 then 1 else -1) *
        (if (p 0 : ℕ) < 2 then 1 else -1)
    | _, _, _ => 0
  have hξ : ∀ s ∈ Finset.Icc 1 1, IsHoeffdingTensor (ξ s) := fun s hs ↦ by
    obtain rfl : s = 1 := by have := Finset.mem_Icc.mp hs; omega
    rw [isHoeffdingTensor_iff_sum_update (by decide : 0 < 4)]; intro r i₀ p₀; fin_cases r
    simp_rw [show ∀ (u : Fin 1 → Fin 4) (x : Fin 4), Function.update u ⟨0, by decide⟩ x =
      fun _ ↦ x from fun _ _ ↦ funext fun k ↦ by fin_cases k; simp]
    exact ⟨by simp [ξ, Fin.sum_univ_four], by simp [ξ, Fin.sum_univ_four]⟩
  have hβ₁ : hoeffdingBeta 1 (ξ 1) = (4 : ℝ) - 1 := by
    rw [hoeffdingBeta_one_eq_sum_fin]
    have hpt : ∀ i j : Fin 4, ξ 1 (fun _ ↦ i) (fun _ ↦ j) ^ 2 = 3 / 16 := fun _ _ ↦ by
      simp only [ξ]; split_ifs <;>
        (ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num)
    simp [hpt]; norm_num
  have hne : permWStat 1 ξ (1 : Equiv.Perm (Fin 4)) ≠ 0 := by
    rw [permWStat_eq_one_add_permHigherRemainder le_rfl, permHigherRemainder_apply]
    simp only [Finset.Icc_eq_empty (by decide : ¬(2 ≤ 1)), Finset.sum_empty, add_zero,
      permWStatTerm_one_eq_sum, Equiv.Perm.coe_one, id_eq,
      show ∀ a : Fin 4, ξ 1 (fun _ ↦ a) (fun _ ↦ a) = Real.sqrt 3 / 4 from fun _ ↦ by
        simp only [ξ]; split_ifs <;> ring,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    intro h; exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne' (by linarith)
  exact ⟨⊤, inferInstance, ξ, hξ, hβ₁, hne,
    high_dim_combinatorial_clt le_rfl (by decide : 4 * 1 ^ 2 ≤ 4) hξ hβ₁⟩

end Witnesses
end Papers.arxiv_2205_00708
