module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chung, Nicholas Sieger, "Quasi-Random
   Influences of Boolean Functions", arXiv:2209.03573 (v1), https://arxiv.org/abs/2209.03573v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2209_03573.AnalyticEquivalence
public import Papers.arxiv_2209_03573.CyclicRegularity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relating Quasi-Random Boolean Functions to Extant Regularity Theories

This module formalizes Boolean Gowers uniformity norms, $(\varepsilon, d)$
$\mathbb{F}_2$-regularity, the $U^2$–Walsh–Fourier fourth-moment identity and its quadratic
comparison with $(\varepsilon, n)$ $\mathbb{R}$-regularity, coordinate-projection lifts,
$\rho$-stable influences, $(\varepsilon, \rho)$ small stable influences, and the quantitative
implications, separations, and errata counterexamples from Sections 4 and 7 of
`arXiv:2209.03573v1` (*Quasi-Random Influences of Boolean Functions* by Fan Chung and Nicholas
Sieger), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_03573.boolGowersNorm`, `Papers.arxiv_2209_03573.IsF2Regular`,
  `Papers.arxiv_2209_03573.boolGowersNorm_pow_two_pow_eq_expect`,
  `Papers.arxiv_2209_03573.boolGowersNorm_pow_two_pow_eq_expect_matrix`,
  `Papers.arxiv_2209_03573.boolGowersNorm_two_pow_four_eq_sum_fourierCoeff_pow_four`,
  `Papers.arxiv_2209_03573.IsF2Regular.isRRegular`,
  `Papers.arxiv_2209_03573.IsRRegular.isF2Regular_sqrt`,
  `Papers.arxiv_2209_03573.isRRegular_innerProdBool_two_not_isF2Regular`.
- `Papers.arxiv_2209_03573.HasBalancedInfluences.isRRegular_of_half`,
  `Papers.arxiv_2209_03573.HasBalancedInfluences.isRRegular_two_mul`,
  `Papers.arxiv_2209_03573.HasBalancedInfluences.isF2Regular_rpow_quarter`,
  `Papers.arxiv_2209_03573.threeSetBool`,
  `Papers.arxiv_2209_03573.counterexample_inf_gt_dim_not_isRRegular`,
  `Papers.arxiv_2209_03573.counterexample_thm42_missing_fourth_root`,
  `Papers.arxiv_2209_03573.counterexample_thm43_missing_two_eps`.
- `Papers.arxiv_2209_03573.boolGowersNorm_three_innerProdBool`,
  `Papers.arxiv_2209_03573.not_isF2Regular_innerProdBool`,
  `Papers.arxiv_2209_03573.liftFirstCoords`, `Papers.arxiv_2209_03573.singleAndSign`,
  `Papers.arxiv_2209_03573.disjointAndSign`,
  `Papers.arxiv_2209_03573.exists_isRRegular_not_hasBalancedInfluences`,
  `Papers.arxiv_2209_03573.exists_isF2Regular_not_succ`,
  `Papers.arxiv_2209_03573.exists_isF2Regular_not_hasBalancedInfluences`.
- `Papers.arxiv_2209_03573.stableInfluence`, `Papers.arxiv_2209_03573.HasSmallStableInfluences`,
  `Papers.arxiv_2209_03573.stableInfluence_lt_of_hasSpectralDiscrepancy`,
  `Papers.arxiv_2209_03573.hasSmallStableInfluences_of_hasSpectralDiscrepancy`,
  `Papers.arxiv_2209_03573.exists_rank_balancedInfluences_implies_smallStableInfluences`,
  `Papers.arxiv_2209_03573.stableInfluence_fourierChar_allOnesVec`,
  `Papers.arxiv_2209_03573.hasSmallStableInfluences_allOnesVec_and_not_hasBalancedInfluences`,
  `Papers.arxiv_2209_03573.counterexample_thm45_missing_two_neg_d`,
  `Papers.arxiv_2209_03573.counterexample_thm45_allOnes_exponent`.

## Source correspondence

`booleanqr-v1.tex` (`arXiv:2209.03573v1`):
- `\label{defn Gowers norms}` (L542–551), `\label{property smll gownorm}` (L554–560), L581/L1109:
  `boolGowersNorm`, `IsF2Regular`, `boolGowersNorm_pow_two_pow_eq_expect`,
  `boolGowersNorm_pow_two_pow_eq_expect_matrix`, `exists_isF2Regular_not_succ`,
  `boolGowersNorm_two_pow_four_eq_sum_fourierCoeff_pow_four`, `IsF2Regular.isRRegular`,
  `IsRRegular.isF2Regular_sqrt`, `isRRegular_innerProdBool_two_not_isF2Regular`.
- `\label{lem balanced influences s to F2 degree 1 regular}` (L1066–1074),
  `\label{thm relation to F2 regularity}` (L563–569, L1108–1117),
  `\label{thm relation to R-regularity}` (L584–588, L1119–1124):
  `HasBalancedInfluences.isRRegular_of_half`, `HasBalancedInfluences.isRRegular_two_mul`,
  `HasBalancedInfluences.isF2Regular_rpow_quarter`, `threeSetBool`,
  `counterexample_inf_gt_dim_not_isRRegular`, `counterexample_thm42_missing_fourth_root`,
  `counterexample_thm43_missing_two_eps`, `exists_isF2Regular_not_hasBalancedInfluences`,
  `hasExactBalancedInfluences_innerProdBool_and_not_isF2Regular`,
  `exists_isRRegular_not_hasBalancedInfluences`.
- `\label{lem gownorm 3 greater than balanced influences}` (L1076–1081),
  `\label{lem balanced influences greater than gownorm}` (L1085–1104):
  `boolGowersNorm_three_innerProdBool`, `liftFirstCoords`, `boolGowersNorm_liftFirstCoords`,
  `IsF2Regular.liftFirstCoords`, `IsRRegular.liftFirstCoords`, `dirInfluence_last_liftFirstCoords`,
  `not_hasBalancedInfluences_liftFirstCoords`.
- `\label{defn small stable influences}` (L612–617), `\label{property small stable influences}`
  (L622–627), `\label{thm relation to small stable influences}` (L633–636, L1126–1148),
  `\label{figure relations between different theories}` (L640–672): `stableInfluence`,
  `HasSmallStableInfluences`, `stableInfluence_lt_of_hasSpectralDiscrepancy`,
  `hasSmallStableInfluences_of_hasSpectralDiscrepancy`, `stableInfluence_fourierChar_allOnesVec`,
  `exists_rank_balancedInfluences_implies_smallStableInfluences`,
  `abs_fourierCoeff_lt_of_hasSmallStableInfluences`, `counterexample_thm45_missing_two_neg_d`,
  `hasSmallStableInfluences_allOnesVec_and_not_hasBalancedInfluences`,
  `counterexample_thm45_allOnes_exponent`.

## Formalization Notes

1. **Rank guard $d \le n$ (L1067)**: `counterexample_inf_gt_dim_not_isRRegular`.
2. **Factor of $2\varepsilon$ (L585, L1120)**: `counterexample_thm43_missing_two_eps`.
3. **Quadratic $U^2$ loss (L564, L581, L1109)**: `isRRegular_innerProdBool_two_not_isF2Regular`,
   `counterexample_thm42_missing_fourth_root`.
4. **Baseline $2^{-d}$ term, $1 - \delta$ parameter, and $(1 - \delta)^{n-1}$ exponent (L634–635,
   L1129–1147)**: `counterexample_thm45_missing_two_neg_d`, `counterexample_thm45_allOnes_exponent`.
-/

public section

namespace Papers.arxiv_2209_03573

open scoped BigOperators

/-! ### 1. Boolean Gowers Uniformity Norms and $(\varepsilon, d)$ $\mathbb{F}_2$-Regularity -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a; exacts [Or.inl rfl, Or.inr rfl]
private lemma ite_zero_apply {ι α : Type*} [Zero α] (b : Bool) (v : ι → α) (i : ι) :
    (if b then v else 0) i = if b then v i else 0 := by cases b <;> rfl
private lemma two_rpow_neg_nat (d : ℕ) : (2 : ℝ) ^ (-(d : ℝ)) = ((2 : ℝ) ^ d)⁻¹ := by
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
private lemma expect_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    (𝔼 p : α × β, f p) = 𝔼 a : α, 𝔼 b : β, f (a, b) := by
  simp_rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm (Fintype.card β : ℝ)]
private lemma sum_pi_prod {α β R : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [CommSemiring R] (g : α → β → R) :
    (∑ u : α → β, ∏ a : α, g a (u a)) = ∏ a : α, ∑ b : β, g a b := by
  have h := (Finset.prod_univ_sum (fun _ : α ↦ (Finset.univ : Finset β)) g).symm
  rwa [Fintype.piFinset_univ] at h
private lemma hammingNorm_single_le {α : Type*} [Fintype α] [DecidableEq α] (i₀ : α)
    (v : ZMod 2) {k : ℕ} (hk : 1 ≤ k) : hammingNorm (Pi.single i₀ v : α → ZMod 2) ≤ k := by
  have hsub : (Finset.univ.filter fun j : α ↦ (Pi.single i₀ v : α → ZMod 2) j ≠ 0) ⊆ {i₀} :=
    fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_singleton.mpr (by_contra fun hne ↦ hj (by simp [hne]))
  exact ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton i₀)).trans hk
private lemma gowersBoxDiag_re_ofReal {n : ℕ} (k : ℕ) (f : (Fin n → ZMod 2) → ℝ) :
    (AddCommGroup.gowersBoxDiag k (fun x ↦ (f x : ℂ))).re =
      𝔼 x : Fin n → ZMod 2, 𝔼 h : Fin k → (Fin n → ZMod 2),
        ∏ ω : Fin k → Bool, f (x + AddCommGroup.cubeShift ω h) := by
  have hcast : AddCommGroup.gowersBoxDiag k (fun x ↦ (f x : ℂ)) =
      ((𝔼 x : Fin n → ZMod 2, 𝔼 h : Fin k → (Fin n → ZMod 2),
        ∏ ω : Fin k → Bool, f (x + AddCommGroup.cubeShift ω h) : ℝ) : ℂ) := by
    rw [AddCommGroup.gowersBoxDiag_def, AddCommGroup.gowersBoxInner_def, Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [Complex.ofReal_expect]; refine Finset.expect_congr rfl fun h _ ↦ ?_
    rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun _ _ ↦ ?_
    rw [AddCommGroup.parityConj_def]; split_ifs <;> simp
  rw [hcast, Complex.ofReal_re]
/-- The $k$-th Gowers uniformity norm $\|f\|_{U^k}$ of $f : \mathbb{F}_2^n \to \mathbb{R}$. -/
noncomputable def boolGowersNorm {n : ℕ} (k : ℕ) (f : (Fin n → ZMod 2) → ℝ) : ℝ :=
  AddCommGroup.gowersNorm k (fun x ↦ (f x : ℂ))
/-- Unapplied definitional unfolding of `boolGowersNorm`. -/
theorem boolGowersNorm_def {n : ℕ} :
    @boolGowersNorm n = fun k f ↦ AddCommGroup.gowersNorm k (fun x ↦ (f x : ℂ)) := by rfl
/-- Pointwise evaluation of `boolGowersNorm` via `AddCommGroup.gowersNorm`. -/
@[simp, grind =] theorem boolGowersNorm_apply {n : ℕ} (k : ℕ) (f : (Fin n → ZMod 2) → ℝ) :
    boolGowersNorm k f = AddCommGroup.gowersNorm k (fun x ↦ (f x : ℂ)) := by rfl
/-- Nonnegativity of `boolGowersNorm k f` for $k \ge 1$. -/
theorem boolGowersNorm_nonneg {n k : ℕ} (hk : 1 ≤ k) (f : (Fin n → ZMod 2) → ℝ) :
    0 ≤ boolGowersNorm k f := by
  rw [boolGowersNorm_apply]; exact AddCommGroup.gowersNorm_nonneg hk _
/-- Every $\{1, -1\}$-valued Boolean function has $U^k$ norm at most $1$ for $k \ge 1$. -/
theorem IsBoolPM.boolGowersNorm_le_one {n k : ℕ} (hk : 1 ≤ k) {f : (Fin n → ZMod 2) → ℝ}
    (hf : IsBoolPM f) : boolGowersNorm k f ≤ 1 := by
  rw [boolGowersNorm_apply]; refine AddCommGroup.gowersNorm_le_one_of_norm_le_one hk fun x ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, hf.abs_eq_one x]
/-- Degree monotonicity $\|f\|_{U^{k_1}} \le \|f\|_{U^{k_2}}$ for $1 \le k_1 \le k_2$. -/
theorem boolGowersNorm_mono {n k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂)
    (f : (Fin n → ZMod 2) → ℝ) : boolGowersNorm k₁ f ≤ boolGowersNorm k₂ f := by
  rw [boolGowersNorm_apply, boolGowersNorm_apply]; exact AddCommGroup.gowersNorm_mono hk₁ hle _
/-- Real hypercube-shift formula for `boolGowersNorm k f` as a $2^{-k}$-th power. -/
theorem boolGowersNorm_eq_rpow_expect {n : ℕ} (k : ℕ) (f : (Fin n → ZMod 2) → ℝ) :
    boolGowersNorm k f = (𝔼 x : Fin n → ZMod 2, 𝔼 h : Fin k → (Fin n → ZMod 2),
      ∏ ω : Fin k → Bool, f (x + AddCommGroup.cubeShift ω h)) ^ ((1 : ℝ) / (2 ^ k : ℝ)) := by
  rw [boolGowersNorm_apply, AddCommGroup.gowersNorm_def, gowersBoxDiag_re_ofReal]
/-- Real hypercube-shift formula for `(boolGowersNorm k f) ^ (2 ^ k)` when $k \ge 1$. -/
theorem boolGowersNorm_pow_two_pow_eq_expect {n k : ℕ} (hk : 1 ≤ k) (f : (Fin n → ZMod 2) → ℝ) :
    (boolGowersNorm k f) ^ (2 ^ k) = 𝔼 x : Fin n → ZMod 2, 𝔼 h : Fin k → (Fin n → ZMod 2),
      ∏ ω : Fin k → Bool, f (x + AddCommGroup.cubeShift ω h) := by
  rw [boolGowersNorm_apply, AddCommGroup.gowersNorm_pow_two_pow hk, gowersBoxDiag_re_ofReal]
private def matrixColEquiv (n k : ℕ) :
    Matrix (Fin n) (Fin k) (ZMod 2) ≃ (Fin k → (Fin n → ZMod 2)) :=
  ⟨fun A j i ↦ A i j, fun h ↦ Matrix.of fun i j ↦ h j i,
    fun _ ↦ Matrix.ext fun _ _ ↦ rfl, fun _ ↦ rfl⟩
private lemma mulVec_boolFunEquivZMod2 {n k : ℕ} (M : Matrix (Fin n) (Fin k) (ZMod 2))
    (ω : Fin k → Bool) : M.mulVec (BooleanFunction.boolFunEquivZMod2 (Fin k) ω) =
      AddCommGroup.cubeShift ω (matrixColEquiv n k M) := by
  ext i; rw [Matrix.mulVec, dotProduct, AddCommGroup.cubeShift_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [BooleanFunction.boolFunEquivZMod2_apply, BooleanFunction.boolEquivZMod2_apply]
  cases ω j <;> simp; rfl
private lemma expect_cubeShift_eq_expect_matrix {n k : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    (x : Fin n → ZMod 2) :
    (𝔼 h : Fin k → (Fin n → ZMod 2), ∏ ω : Fin k → Bool, f (x + AddCommGroup.cubeShift ω h)) =
      𝔼 M : Matrix (Fin n) (Fin k) (ZMod 2), ∏ v : Fin k → ZMod 2, f (x + M.mulVec v) := by
  symm; refine Fintype.expect_equiv (matrixColEquiv n k) _ _ fun M ↦ ?_
  symm; refine Fintype.prod_equiv (BooleanFunction.boolFunEquivZMod2 (Fin k)) _ _ fun ω ↦ ?_
  rw [mulVec_boolFunEquivZMod2]
/-- Matrix-expectation formula for `(boolGowersNorm k f) ^ (2 ^ k)` when $k \ge 1$. -/
theorem boolGowersNorm_pow_two_pow_eq_expect_matrix {n k : ℕ} (hk : 1 ≤ k)
    (f : (Fin n → ZMod 2) → ℝ) : (boolGowersNorm k f) ^ (2 ^ k) =
      𝔼 x : Fin n → ZMod 2, 𝔼 M : Matrix (Fin n) (Fin k) (ZMod 2),
        ∏ v : Fin k → ZMod 2, f (x + M.mulVec v) := by
  rw [boolGowersNorm_pow_two_pow_eq_expect hk]
  exact Finset.expect_congr rfl fun x _ ↦ expect_cubeShift_eq_expect_matrix f x
/-- Matrix-expectation formula for `boolGowersNorm k f` as a $2^{-k}$-th power. -/
theorem boolGowersNorm_eq_rpow_expect_matrix {n : ℕ} (k : ℕ) (f : (Fin n → ZMod 2) → ℝ) :
    boolGowersNorm k f = (𝔼 x : Fin n → ZMod 2, 𝔼 M : Matrix (Fin n) (Fin k) (ZMod 2),
      ∏ v : Fin k → ZMod 2, f (x + M.mulVec v)) ^ ((1 : ℝ) / (2 ^ k : ℝ)) := by
  rw [boolGowersNorm_eq_rpow_expect]
  congr 1; exact Finset.expect_congr rfl fun x _ ↦ expect_cubeShift_eq_expect_matrix f x
/-- $(\varepsilon, d)$ $\mathbb{F}_2$-regularity of $f : \mathbb{F}_2^n \to \mathbb{R}$. -/
def IsF2Regular {n : ℕ} (ε : ℝ) (d : ℕ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ boolGowersNorm (d + 1) f < ε
/-- Definitional unfolding of `IsF2Regular`. -/
theorem isF2Regular_def {n : ℕ} (ε : ℝ) (d : ℕ) (f : (Fin n → ZMod 2) → ℝ) :
    IsF2Regular ε d f = (IsBoolPM f ∧ boolGowersNorm (d + 1) f < ε) := by rfl
/-- Logical characterization of `IsF2Regular`. -/
@[simp, grind =] theorem isF2Regular_iff {n : ℕ} {ε : ℝ} {d : ℕ} {f : (Fin n → ZMod 2) → ℝ} :
    IsF2Regular ε d f ↔ IsBoolPM f ∧ boolGowersNorm (d + 1) f < ε := by exact Iff.rfl
/-- Degree monotonicity of `IsF2Regular` for $d_1 \le d_2$. -/
theorem IsF2Regular.mono_deg {n d₁ d₂ : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hd : d₁ ≤ d₂) (hf : IsF2Regular ε d₂ f) : IsF2Regular ε d₁ f :=
  ⟨hf.1, (boolGowersNorm_mono (Nat.le_add_left 1 d₁) (Nat.add_le_add_right hd 1) f).trans_lt hf.2⟩
/-- Error-bound monotonicity of `IsF2Regular`. -/
theorem IsF2Regular.mono_eps {n d : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : ε₁ ≤ ε₂) (hf : IsF2Regular ε₁ d f) : IsF2Regular ε₂ d f := ⟨hf.1, hf.2.trans_le hε⟩
/-- Fourth power of `boolGowersNorm 2 f` as $\mathbb{E}_t\,[((f * f)(t))^2]$. -/
theorem boolGowersNorm_two_pow_four_eq_expect_boolConv_sq {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    (boolGowersNorm 2 f) ^ 4 = 𝔼 t : Fin n → ZMod 2, (boolConv f f t) ^ 2 := by
  rw [boolGowersNorm_apply, AddCommGroup.gowersNorm_two_pow_four_eq_expect]
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  have hconv : (𝔼 x : Fin n → ZMod 2, AddCommGroup.mulDeriv t (fun y ↦ (f y : ℂ)) x) =
      ((boolConv f f t : ℝ) : ℂ) := by
    rw [boolConv_apply, Complex.ofReal_expect]; refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [AddCommGroup.mulDeriv_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, add_comm t x]
  rw [hconv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
/-- Exact $U^2$–Walsh–Fourier fourth-moment identity. -/
theorem boolGowersNorm_two_pow_four_eq_sum_fourierCoeff_pow_four {n : ℕ}
    (f : (Fin n → ZMod 2) → ℝ) :
    (boolGowersNorm 2 f) ^ 4 = ∑ γ : Fin n → ZMod 2, (fourierCoeff f γ) ^ 4 := by
  rw [boolGowersNorm_two_pow_four_eq_expect_boolConv_sq, ← sum_fourierCoeff_sq (boolConv f f)]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [fourierCoeff_boolConv]; ring
/-- Direct $U^2$ Fourier bound $|\widehat{f}(\gamma)| \le \|f\|_{U^2}$. -/
theorem abs_fourierCoeff_le_boolGowersNorm_two {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    (γ : Fin n → ZMod 2) : |fourierCoeff f γ| ≤ boolGowersNorm 2 f := by
  have hpow : |fourierCoeff f γ| ^ 4 ≤ (boolGowersNorm 2 f) ^ 4 := by
    rw [show |fourierCoeff f γ| ^ 4 = (|fourierCoeff f γ| ^ 2) ^ 2 by ring, sq_abs,
      show ((fourierCoeff f γ) ^ 2) ^ 2 = (fourierCoeff f γ) ^ 4 by ring,
      boolGowersNorm_two_pow_four_eq_sum_fourierCoeff_pow_four]
    exact Finset.single_le_sum (f := fun δ ↦ (fourierCoeff f δ) ^ 4)
      (fun _ _ ↦ by positivity) (Finset.mem_univ γ)
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (boolGowersNorm_nonneg (by decide) f) hpow
/-- $(\varepsilon, 1)$ $\mathbb{F}_2$-regularity implies $(\varepsilon, n)$ $\mathbb{R}$-regularity.
-/
theorem IsF2Regular.isRRegular {n : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (h : IsF2Regular ε 1 f) : IsRRegular ε n f :=
  isRRegular_iff.mpr ⟨h.1, fun γ _ ↦ (abs_fourierCoeff_le_boolGowersNorm_two f γ).trans_lt h.2⟩
/-- Inverse $U^2$ bound from $\mathbb{R}$-regularity to $(\sqrt{\varepsilon}, 1)$
$\mathbb{F}_2$-regularity. -/
theorem IsRRegular.isF2Regular_sqrt {n : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (h : IsRRegular ε n f) : IsF2Regular (Real.sqrt ε) 1 f := by
  obtain ⟨hf, hcoeff⟩ := isRRegular_iff.mp h
  have hall (γ : Fin n → ZMod 2) : |fourierCoeff f γ| < ε :=
    hcoeff γ (hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin n))
  have hε_pos : 0 < ε := (abs_nonneg (fourierCoeff f 0)).trans_lt (hall 0)
  have hsum_sq := hf.sum_fourierCoeff_sq
  obtain ⟨γ₀, hγ₀_mem, hγ₀_ne⟩ :
      ∃ γ₀ ∈ (Finset.univ : Finset (Fin n → ZMod 2)), (fourierCoeff f γ₀) ^ 2 ≠ 0 := by
    by_contra hzero; push Not at hzero; linarith [Finset.sum_eq_zero hzero]
  have hlt_sum : (∑ γ : Fin n → ZMod 2, (fourierCoeff f γ) ^ 4) <
      ∑ γ : Fin n → ZMod 2, ε ^ 2 * (fourierCoeff f γ) ^ 2 := by
    refine Finset.sum_lt_sum (fun γ _ ↦ ?_) ⟨γ₀, hγ₀_mem, ?_⟩
    · have hsq_le : (fourierCoeff f γ) ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hall γ).le 2
      exact (by ring : (fourierCoeff f γ) ^ 4 = (fourierCoeff f γ) ^ 2 * (fourierCoeff f γ) ^ 2).le
        |>.trans (mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _))
    · have hsq_lt : (fourierCoeff f γ₀) ^ 2 < ε ^ 2 := by
        rw [← sq_abs, ← sq_abs ε, abs_of_pos hε_pos]
        exact pow_lt_pow_left₀ (hall γ₀) (abs_nonneg _) (by decide : 2 ≠ 0)
      exact (by ring : (fourierCoeff f γ₀) ^ 4 =
          (fourierCoeff f γ₀) ^ 2 * (fourierCoeff f γ₀) ^ 2).le.trans_lt
        (mul_lt_mul_of_pos_right hsq_lt (lt_of_le_of_ne (sq_nonneg _) hγ₀_ne.symm))
  rw [← Finset.mul_sum, hsum_sq, mul_one] at hlt_sum
  have hpow4 : (boolGowersNorm 2 f) ^ 4 < (Real.sqrt ε) ^ 4 := by
    rw [boolGowersNorm_two_pow_four_eq_sum_fourierCoeff_pow_four,
      show (Real.sqrt ε) ^ 4 = ((Real.sqrt ε) ^ 2) ^ 2 by ring, Real.sq_sqrt hε_pos.le]
    exact hlt_sum
  exact ⟨hf, lt_of_pow_lt_pow_left₀ 4 (Real.sqrt_nonneg ε) hpow4⟩
/-- Every bent function $f : \mathbb{F}_2^n \to \{1, -1\}$ satisfies $\|f\|_{U^2}^4 = 2^{-n}$. -/
theorem IsBent.boolGowersNorm_two_pow_four {n : ℕ} {f : (Fin n → ZMod 2) → ℝ} (hf : IsBent f) :
    (boolGowersNorm 2 f) ^ 4 = ((2 : ℝ) ^ n)⁻¹ := by
  rw [boolGowersNorm_two_pow_four_eq_expect_boolConv_sq, Fintype.expect_eq_sum_div_card]
  simp_rw [hf.boolConv_self, show ∀ t : Fin n → ZMod 2, ((if t = 0 then (1 : ℝ) else 0) ^ 2) =
    if t = 0 then 1 else 0 from fun _ ↦ by split_ifs <;> norm_num]
  simp [Fintype.card_pi, ZMod.card 2]
/-- Exact $U^2$ norm $\|IP_2\|_{U^2} = 1 / 2$ of the $4$-variable inner-product bent function. -/
theorem boolGowersNorm_two_innerProdBool_two : boolGowersNorm 2 (innerProdBool 2) = 1 / 2 := by
  have hp4 : (boolGowersNorm 2 (innerProdBool 2)) ^ 4 = (1 / 2 : ℝ) ^ 4 := by
    rw [(isBent_innerProdBool 2).boolGowersNorm_two_pow_four]; norm_num
  have hnn := boolGowersNorm_nonneg (by decide : 1 ≤ 2) (innerProdBool 2)
  exact le_antisymm (le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) hp4.le)
    (le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hnn hp4.ge)
/-- Sharpness witness for the quadratic $U^2$ loss on `innerProdBool 2`. -/
theorem isRRegular_innerProdBool_two_not_isF2Regular :
    IsRRegular (3 / 8) 4 (innerProdBool 2) ∧ ¬ IsF2Regular (3 / 8) 1 (innerProdBool 2) := by
  obtain ⟨hf, _, hbent⟩ := isBent_iff.mp (isBent_innerProdBool 2)
  refine ⟨isRRegular_iff.mpr ⟨hf, fun γ _ ↦ ?_⟩, fun hF2 ↦ ?_⟩
  · rw [hbent γ, Nat.cast_mul, Nat.cast_ofNat,
      show -((2 : ℝ) * 2) / 2 = -((2 : ℕ) : ℝ) by norm_num, two_rpow_neg_nat]; norm_num
  · have hlt := (isF2Regular_iff.mp hF2).2
    rw [boolGowersNorm_two_innerProdBool_two] at hlt; linarith

/-! ### 2. Balanced Influences to $\mathbb{R}$- and Degree-$1$ $\mathbb{F}_2$-Regularity -/

/-- `HasBalancedInfluences d (ε / 2) f` ($d \le n$, $\varepsilon > 0$) gives
$(\sqrt{2^{-d} + \varepsilon}, n)$ $\mathbb{R}$-regularity. -/
theorem HasBalancedInfluences.isRRegular_of_half {n d : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hdn : d ≤ n) (hε : 0 < ε) (h : HasBalancedInfluences d (ε / 2) f) :
    IsRRegular (Real.sqrt ((2 : ℝ) ^ (-(d : ℝ)) + ε)) n f := by
  have hpos : 0 < (2 : ℝ) ^ (-(d : ℝ)) + ε := by positivity
  refine (h.hasSpectralDiscrepancy hε).isRRegular_of_le hdn (Real.sqrt_pos.mpr hpos) ?_
  rw [Real.sq_sqrt hpos.le, two_rpow_neg_nat]
/-- Quantitative implication from `HasBalancedInfluences k ε f` to $\mathbb{R}$-regularity. -/
theorem HasBalancedInfluences.isRRegular_two_mul {n k : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hkn : k ≤ n) (hε : 0 < ε) (h : HasBalancedInfluences k ε f) :
    IsRRegular (Real.sqrt ((2 : ℝ) ^ (-(k : ℝ)) + 2 * ε)) n f :=
  (by rwa [mul_div_cancel_left₀ ε two_ne_zero] :
    HasBalancedInfluences k ((2 * ε) / 2) f).isRRegular_of_half hkn (by positivity)
/-- Degree-$j$ corollary ($j \le n$) for `HasBalancedInfluences.isRRegular_two_mul`. -/
theorem HasBalancedInfluences.isRRegular_deg_le {n k j : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hkn : k ≤ n) (hjn : j ≤ n) (hε : 0 < ε) (h : HasBalancedInfluences k ε f) :
    IsRRegular (Real.sqrt ((2 : ℝ) ^ (-(k : ℝ)) + 2 * ε)) j f :=
  (h.isRRegular_two_mul hkn hε).mono_deg hjn
/-- Dimension-unrestricted variant clamping the rank $k$ to $\min(k, n)$. -/
theorem HasBalancedInfluences.isRRegular_min {n k : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : 0 < ε) (h : HasBalancedInfluences k ε f) :
    IsRRegular (Real.sqrt ((2 : ℝ) ^ (-((min k n : ℕ) : ℝ)) + 2 * ε)) n f :=
  (h.mono_rank (min_le_left k n)).isRRegular_two_mul (min_le_right k n) hε
/-- Implication from `HasBalancedInfluences d ε f` to degree-$1$ $\mathbb{F}_2$-regularity. -/
theorem HasBalancedInfluences.isF2Regular_rpow_quarter {n d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (hdn : d ≤ n) (hε : 0 < ε) (h : HasBalancedInfluences d ε f) :
    IsF2Regular (((2 : ℝ) ^ (-(d : ℝ)) + 2 * ε) ^ ((1 : ℝ) / 4)) 1 f := by
  have hF2 := (h.isRRegular_two_mul hdn hε).isF2Regular_sqrt
  have hrt : Real.sqrt (Real.sqrt ((2 : ℝ) ^ (-(d : ℝ)) + 2 * ε)) =
      ((2 : ℝ) ^ (-(d : ℝ)) + 2 * ε) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
  rwa [hrt] at hF2
/-- Dimension-unrestricted degree-$1$ $\mathbb{F}_2$-regularity clamping $d$ to $\min(d, n)$. -/
theorem HasBalancedInfluences.isF2Regular_min_rpow_quarter {n d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (hε : 0 < ε) (h : HasBalancedInfluences d ε f) :
    IsF2Regular (((2 : ℝ) ^ (-((min d n : ℕ) : ℝ)) + 2 * ε) ^ ((1 : ℝ) / 4)) 1 f :=
  (h.mono_rank (min_le_left d n)).isF2Regular_rpow_quarter (min_le_right d n) hε
/-- Counterexample showing $d \le n$ is required in `HasBalancedInfluences.isRRegular_of_half`. -/
theorem counterexample_inf_gt_dim_not_isRRegular :
    HasBalancedInfluences 6 ((1 / 32 : ℝ) / 2) (innerProdBool 2) ∧
      ¬ IsRRegular (Real.sqrt ((2 : ℝ) ^ (-(6 : ℝ)) + 1 / 32)) 4 (innerProdBool 2) := by
  have hexact := hasExactBalancedInfluences_innerProdBool (by decide : 2 ≤ 2) 6
  refine ⟨(hasExactBalancedInfluences_iff_forall_pos.mp hexact) _ (by norm_num), fun hR ↦ ?_⟩
  have h0 := (isRRegular_iff.mp hR).2 0 (by simp)
  rw [(isBent_iff.mp (isBent_innerProdBool 2)).2.2 0, Nat.cast_mul, Nat.cast_ofNat,
    show -((2 : ℝ) * 2) / 2 = -((2 : ℕ) : ℝ) by norm_num,
    show -(6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, two_rpow_neg_nat, two_rpow_neg_nat] at h0
  have hsq := pow_lt_pow_left₀ h0 (by norm_num) (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
/-- Counterexample showing $1/4$ in `HasBalancedInfluences.isF2Regular_rpow_quarter` is sharp. -/
theorem counterexample_thm42_missing_fourth_root :
    HasBalancedInfluences 4 (1 / 64) (innerProdBool 2) ∧
      ¬ IsF2Regular (Real.sqrt ((2 : ℝ) ^ (-(4 : ℝ)) + 1 / 64)) 1 (innerProdBool 2) := by
  have hexact := hasExactBalancedInfluences_innerProdBool (by decide : 2 ≤ 2) 4
  refine ⟨(hasExactBalancedInfluences_iff_forall_pos.mp hexact) _ (by norm_num), fun hF2 ↦ ?_⟩
  have hlt := (isF2Regular_iff.mp hF2).2
  rw [boolGowersNorm_two_innerProdBool_two, show -(4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
    two_rpow_neg_nat] at hlt
  have hsq := pow_lt_pow_left₀ hlt (by norm_num) (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
/-- Boolean $\{1, -1\}$-indicator of $\{(0,0,0), (0,0,1), (0,1,0)\}$. -/
def threeSetBool (x : Fin 3 → ZMod 2) : ℝ :=
  if x = ![0, 0, 0] ∨ x = ![0, 0, 1] ∨ x = ![0, 1, 0] then -1 else 1
/-- Definitional unfolding of `threeSetBool`. -/
theorem threeSetBool_def : threeSetBool = fun x : Fin 3 → ZMod 2 ↦
    if x = ![0, 0, 0] ∨ x = ![0, 0, 1] ∨ x = ![0, 1, 0] then -1 else 1 := by rfl
/-- Pointwise evaluation of `threeSetBool`. -/
@[simp, grind =] theorem threeSetBool_apply (x : Fin 3 → ZMod 2) :
    threeSetBool x = if x = ![0, 0, 0] ∨ x = ![0, 0, 1] ∨ x = ![0, 1, 0] then -1 else 1 := by rfl
/-- `threeSetBool` is $\{1, -1\}$-valued. -/
theorem isBoolPM_threeSetBool : IsBoolPM threeSetBool :=
  isBoolPM_iff.mpr fun x ↦ by rw [threeSetBool_apply]; split_ifs <;> simp
private lemma zmod2_sum_univ {M : Type*} [AddCommMonoid M] (g : ZMod 2 → M) :
    (∑ a : ZMod 2, g a) = g 0 + g 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
private lemma sum_fin_succ_zmod2 {n : ℕ} (g : (Fin (n + 1) → ZMod 2) → ℝ) :
    (∑ x : Fin (n + 1) → ZMod 2, g x) =
      (∑ y : Fin n → ZMod 2, g (Fin.cons 0 y)) + ∑ y : Fin n → ZMod 2, g (Fin.cons 1 y) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) ↦ ZMod 2) _ g fun _ ↦ rfl,
    Fintype.sum_prod_type, zmod2_sum_univ]; rfl
private lemma expect_fin3_zmod2 (g : (Fin 3 → ZMod 2) → ℝ) :
    (𝔼 x : Fin 3 → ZMod 2, g x) = (g ![0, 0, 0] + g ![0, 0, 1] + g ![0, 1, 0] + g ![0, 1, 1] +
      g ![1, 0, 0] + g ![1, 0, 1] + g ![1, 1, 0] + g ![1, 1, 1]) / 8 := by
  have hv (a b c : ZMod 2) (u : Fin 0 → ZMod 2) :
      Fin.cons a (Fin.cons b (Fin.cons c u)) = ![a, b, c] := by ext i; fin_cases i <;> rfl
  rw [Fintype.expect_eq_sum_div_card, sum_fin_succ_zmod2]
  simp_rw [sum_fin_succ_zmod2, Fintype.sum_unique, hv]; simp [Fintype.card_pi, ZMod.card 2]; ring
private lemma fin3_vec_eq_iff (a₁ b₁ c₁ a₂ b₂ c₂ : ZMod 2) :
    (![a₁, b₁, c₁] : Fin 3 → ZMod 2) = ![a₂, b₂, c₂] ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, fun ⟨h1, h2, h3⟩ ↦ by subst h1 h2 h3; rfl⟩
private lemma fin3_vec_add (a₁ b₁ c₁ a₂ b₂ c₂ : ZMod 2) :
    (![a₁, b₁, c₁] : Fin 3 → ZMod 2) + ![a₂, b₂, c₂] = ![a₁ + a₂, b₁ + b₂, c₁ + c₂] := by
  ext i; fin_cases i <;> rfl
/-- Counterexample showing $2\varepsilon$ in `HasBalancedInfluences.isRRegular_two_mul` is sharp. -/
theorem counterexample_thm43_missing_two_eps :
    HasBalancedInfluences 3 (9 / 32) threeSetBool ∧
      ¬ IsRRegular (Real.sqrt ((2 : ℝ) ^ (-(3 : ℝ)) + 9 / 32)) 3 threeSetBool := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hf0 : fourierCoeff threeSetBool 0 = 1 / 4 := by
    rw [fourierCoeff_zero_right, expect_fin3_zmod2]
    norm_num [threeSetBool_apply, fin3_vec_eq_iff, h01, h10]
  have hf100 : fourierCoeff threeSetBool ![1, 0, 0] = -3 / 4 := by
    rw [fourierCoeff_apply, expect_fin3_zmod2]
    have hchar (a b c : ZMod 2) : fourierChar ![1, 0, 0] ![a, b, c] = (-1 : ℝ) ^ a.val := by
      rw [fourierChar_apply, show (![1, 0, 0] : Fin 3 → ZMod 2) ⬝ᵥ ![a, b, c] = a by
        simp [dotProduct, Fin.sum_univ_three]]
    norm_num [hchar, threeSetBool_apply, fin3_vec_eq_iff, h01, h10, ZMod.val_zero, ZMod.val_one]
  refine ⟨hasBalancedInfluences_iff.mpr
    ⟨isBoolPM_threeSetBool, by rw [hf0]; norm_num, fun γ hγ0 _ ↦ ?_⟩, fun hR ↦ ?_⟩
  · obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ZMod 2, γ = ![a, b, c] :=
      ⟨γ 0, γ 1, γ 2, by ext i; fin_cases i <;> rfl⟩
    rw [isBoolPM_threeSetBool.dirInfluence_eq_one_sub_boolConv_self_div_two, boolConv_apply,
      expect_fin3_zmod2]; simp_rw [fin3_vec_add]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      rcases zmod2_cases c with rfl | rfl
    · exact absurd (by ext i; fin_cases i <;> rfl) hγ0
    all_goals
      simp only [add_zero, zero_add, show (1 + 1 : ZMod 2) = 0 from rfl, threeSetBool_apply,
        fin3_vec_eq_iff, h01, h10]; norm_num
  · have h100 := (isRRegular_iff.mp hR).2 ![1, 0, 0]
      (hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin 3))
    rw [hf100, show |(-3 / 4 : ℝ)| = 3 / 4 by norm_num,
      show -(3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, two_rpow_neg_nat] at h100
    have hsq := pow_lt_pow_left₀ h100 (by norm_num) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-! ### 3. Bent $U^3$-Norm $= 1$, Coordinate-Projection Lift, and Separations -/

private lemma neg_one_pow_add_val (u v : ZMod 2) :
    (-1 : ℝ) ^ (u + v).val = (-1 : ℝ) ^ u.val * (-1 : ℝ) ^ v.val := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp only [add_zero, zero_add, show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_zero,
      ZMod.val_one] <;> norm_num
private lemma prod_neg_one_pow_zmod2_val {α : Type*} (s : Finset α) (φ : α → ZMod 2) :
    (∏ a ∈ s, (-1 : ℝ) ^ (φ a).val) = (-1 : ℝ) ^ (∑ a ∈ s, φ a).val := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, neg_one_pow_add_val, ih]
private def splitBoolAt {k : ℕ} (t₀ : Fin k) :
    (Bool × ({t : Fin k // t ≠ t₀} → Bool)) ≃ (Fin k → Bool) :=
  ⟨fun p t ↦ if h : t = t₀ then p.1 else p.2 ⟨t, h⟩, fun ω ↦ (ω t₀, fun u ↦ ω u.1),
    fun p ↦ Prod.ext (by simp) (funext fun x ↦ by simp [x.2]),
    fun ω ↦ funext fun t ↦ by by_cases h : t = t₀ <;> simp [h]⟩
private lemma sum_eq_zero_of_dependsOnAtMost {k : ℕ} {S : Finset (Fin k)}
    {P : (Fin k → Bool) → ZMod 2} (hS : S.card < k)
    (hP : ∀ ω₁ ω₂ : Fin k → Bool, (∀ t ∈ S, ω₁ t = ω₂ t) → P ω₁ = P ω₂) :
    (∑ ω : Fin k → Bool, P ω) = 0 := by
  obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by simpa using hS : S.card < (Finset.univ : Finset (Fin k)).card)
  rw [← Fintype.sum_equiv (splitBoolAt t₀) _ P (fun _ ↦ rfl), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_eq_zero fun rest _ ↦ ?_
  rw [Fintype.sum_bool, hP (splitBoolAt t₀ (true, rest)) (splitBoolAt t₀ (false, rest)) fun t ht ↦
    by have hne : t ≠ t₀ := fun h ↦ ht₀ (h ▸ ht); simp [splitBoolAt, hne]]
  exact (by intro v; fin_cases v <;> rfl : ∀ v : ZMod 2, v + v = 0) _
private lemma sum_cube_prod_affine_eq_zero {k m : ℕ} (hmk : m < k) (a : Fin m → ZMod 2)
    (b : Fin m → Fin k → ZMod 2) :
    (∑ ω : Fin k → Bool, ∏ j : Fin m, (a j + ∑ t : Fin k, if ω t then b j t else 0)) = 0 := by
  let g (j : Fin m) (o : Option (Fin k)) (ω : Fin k → Bool) : ZMod 2 :=
    match o with | none => a j | some t => if ω t then b j t else 0
  have hprod (ω : Fin k → Bool) :
      (∏ j : Fin m, (a j + ∑ t : Fin k, if ω t then b j t else 0)) =
        ∑ u : Fin m → Option (Fin k), ∏ j : Fin m, g j (u j) ω := by
    rw [sum_pi_prod (fun j o ↦ g j o ω)]
    exact Finset.prod_congr rfl fun j _ ↦ (Fintype.sum_option (fun o ↦ g j o ω)).symm
  simp_rw [hprod]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun u _ ↦ ?_
  let S : Finset (Fin k) := Finset.univ.biUnion fun j : Fin m ↦
    match u j with | none => ∅ | some t => {t}
  have hScard : S.card ≤ m := Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (g := fun _ ↦ 1) fun j _ ↦ by cases u j <;> simp).trans_eq (by simp))
  exact sum_eq_zero_of_dependsOnAtMost (hScard.trans_lt hmk) fun ω₁ ω₂ hω ↦
    Finset.prod_congr rfl fun j _ ↦ by
      cases ho : u j with
      | none => rfl
      | some t =>
        have ht : t ∈ S := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [ho]⟩
        simp [g, hω t ht]
/-- Exact $U^3$ norm $\|IP_m\|_{U^3} = 1$ of the $2m$-variable inner-product bent function. -/
theorem boolGowersNorm_three_innerProdBool (m : ℕ) : boolGowersNorm 3 (innerProdBool m) = 1 := by
  rw [boolGowersNorm_eq_rpow_expect]
  have hprod_one (x : Fin (2 * m) → ZMod 2) (h : Fin 3 → (Fin (2 * m) → ZMod 2)) :
      (∏ ω : Fin 3 → Bool, innerProdBool m (x + AddCommGroup.cubeShift ω h)) = 1 := by
    simp_rw [innerProdBool_apply, prod_neg_one_pow_zmod2_val]
    suffices hsum : (∑ ω : Fin 3 → Bool, ∑ i : Fin m,
        (x + AddCommGroup.cubeShift ω h) (Fin.cast (two_mul m).symm (Fin.castAdd m i)) *
          (x + AddCommGroup.cubeShift ω h) (Fin.cast (two_mul m).symm (Fin.natAdd m i))) = 0 by
      rw [hsum, ZMod.val_zero, pow_zero]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    let idx : Fin 2 → Fin (2 * m) := ![Fin.cast (two_mul m).symm (Fin.castAdd m i),
      Fin.cast (two_mul m).symm (Fin.natAdd m i)]
    have hterm (ω : Fin 3 → Bool) :
        (x + AddCommGroup.cubeShift ω h) (idx 0) * (x + AddCommGroup.cubeShift ω h) (idx 1) =
          ∏ j : Fin 2, (x (idx j) + ∑ t : Fin 3, if ω t then h t (idx j) else 0) := by
      rw [Fin.prod_univ_two]
      simp_rw [Pi.add_apply, AddCommGroup.cubeShift_def, Finset.sum_apply, ite_zero_apply]
    simp_rw [show ∀ ω, (x + AddCommGroup.cubeShift ω h)
        (Fin.cast (two_mul m).symm (Fin.castAdd m i)) *
      (x + AddCommGroup.cubeShift ω h) (Fin.cast (two_mul m).symm (Fin.natAdd m i)) =
        ∏ j : Fin 2, (x (idx j) + ∑ t : Fin 3, if ω t then h t (idx j) else 0) from hterm]
    exact sum_cube_prod_affine_eq_zero (by decide : 2 < 3) (fun j ↦ x (idx j))
      (fun j t ↦ h t (idx j))
  simp_rw [hprod_one, Finset.expect_const Finset.univ_nonempty, Real.one_rpow]

/-- Witness $f$ with `HasExactBalancedInfluences (2 * m) f` and $\|f\|_{U^3} = 1$ ($m \ge 2$). -/
theorem exists_exactBalancedInfluences_boolGowersNorm_three_eq_one {m : ℕ} (hm : 2 ≤ m) :
    ∃ f : (Fin (2 * m) → ZMod 2) → ℝ,
      HasExactBalancedInfluences (2 * m) f ∧ boolGowersNorm 3 f = 1 :=
  ⟨innerProdBool m, hasExactBalancedInfluences_innerProdBool hm (2 * m),
    boolGowersNorm_three_innerProdBool m⟩
/-- `innerProdBool m` fails `IsF2Regular ε d` for all $d \ge 2$ and $\varepsilon \le 1$. -/
theorem not_isF2Regular_innerProdBool {m d : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : ε ≤ 1) :
    ¬ IsF2Regular ε d (innerProdBool m) := fun hF2 ↦ by
  have hmono := boolGowersNorm_mono (by decide : 1 ≤ 3) (by omega : 3 ≤ d + 1) (innerProdBool m)
  rw [boolGowersNorm_three_innerProdBool] at hmono; linarith [(isF2Regular_iff.mp hF2).2]
/-- Separation from exact balanced influences to higher-degree $\mathbb{F}_2$-regularity. -/
theorem hasExactBalancedInfluences_innerProdBool_and_not_isF2Regular {m : ℕ} (hm : 2 ≤ m) :
    HasExactBalancedInfluences (2 * m) (innerProdBool m) ∧
      ∀ ⦃d : ℕ⦄, 2 ≤ d → ∀ ⦃ε : ℝ⦄, ε ≤ 1 → ¬ IsF2Regular ε d (innerProdBool m) :=
  ⟨hasExactBalancedInfluences_innerProdBool hm (2 * m),
    fun _ hd _ hε ↦ not_isF2Regular_innerProdBool hd hε⟩
private def piSnocEquiv (n : ℕ) (α : Type*) : ((Fin n → α) × α) ≃ (Fin (n + 1) → α) :=
  ⟨fun p ↦ Fin.snoc p.1 p.2, fun f ↦ (Fin.init f, f (Fin.last n)),
    fun p ↦ by ext <;> simp, fun f ↦ Fin.snoc_init_self f⟩
private def stepSnocEquiv (k n : ℕ) :
    ((Fin k → (Fin n → ZMod 2)) × (Fin k → ZMod 2)) ≃ (Fin k → (Fin (n + 1) → ZMod 2)) :=
  ⟨fun p t ↦ Fin.snoc (p.1 t) (p.2 t),
    fun h ↦ (fun t ↦ Fin.init (h t), fun t ↦ h t (Fin.last n)),
    fun p ↦ by ext t i <;> simp, fun h ↦ funext fun t ↦ Fin.snoc_init_self (h t)⟩
/-- Coordinate-projection lift $f(x_1, \dots, x_{n+1}) = g(x_1, \dots, x_n)$ along `Fin.init`. -/
def liftFirstCoords {n : ℕ} (g : (Fin n → ZMod 2) → ℝ) : (Fin (n + 1) → ZMod 2) → ℝ :=
  fun x ↦ g (Fin.init x)
/-- Definitional unfolding of `liftFirstCoords`. -/
theorem liftFirstCoords_def {n : ℕ} (g : (Fin n → ZMod 2) → ℝ) :
    liftFirstCoords g = fun x : Fin (n + 1) → ZMod 2 ↦ g (Fin.init x) := by rfl
/-- Pointwise evaluation of `liftFirstCoords`. -/
@[simp, grind =] theorem liftFirstCoords_apply {n : ℕ} (g : (Fin n → ZMod 2) → ℝ)
    (x : Fin (n + 1) → ZMod 2) : liftFirstCoords g x = g (Fin.init x) := by rfl
/-- `liftFirstCoords` preserves $\{1, -1\}$-valuedness. -/
theorem isBoolPM_liftFirstCoords {n : ℕ} {g : (Fin n → ZMod 2) → ℝ} (hg : IsBoolPM g) :
    IsBoolPM (liftFirstCoords g) := isBoolPM_iff.mpr fun x ↦ isBoolPM_iff.mp hg (Fin.init x)
/-- `liftFirstCoords` preserves all Gowers uniformity norms. -/
theorem boolGowersNorm_liftFirstCoords {n : ℕ} (k : ℕ) (g : (Fin n → ZMod 2) → ℝ) :
    boolGowersNorm k (liftFirstCoords g) = boolGowersNorm k g := by
  rw [boolGowersNorm_eq_rpow_expect, boolGowersNorm_eq_rpow_expect]; congr 1
  rw [← Fintype.expect_equiv (piSnocEquiv n (ZMod 2)) _ _ (fun _ ↦ rfl), expect_prod]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  have hindep_a (a : ZMod 2) :
      (𝔼 h : Fin k → (Fin (n + 1) → ZMod 2), ∏ ω : Fin k → Bool,
          liftFirstCoords g (piSnocEquiv n (ZMod 2) (y, a) + AddCommGroup.cubeShift ω h)) =
        𝔼 h' : Fin k → (Fin n → ZMod 2),
          ∏ ω : Fin k → Bool, g (y + AddCommGroup.cubeShift ω h') := by
    rw [← Fintype.expect_equiv (stepSnocEquiv k n) _ _ (fun _ ↦ rfl), expect_prod]
    refine Finset.expect_congr rfl fun h' _ ↦ ?_
    have hconst (b : Fin k → ZMod 2) :
        (∏ ω : Fin k → Bool, liftFirstCoords g (piSnocEquiv n (ZMod 2) (y, a) +
            AddCommGroup.cubeShift ω (stepSnocEquiv k n (h', b)))) =
          ∏ ω : Fin k → Bool, g (y + AddCommGroup.cubeShift ω h') := by
      refine Finset.prod_congr rfl fun ω _ ↦ ?_
      rw [liftFirstCoords_apply]; congr 1; ext i
      simp_rw [Fin.init, Pi.add_apply, AddCommGroup.cubeShift_def, Finset.sum_apply,
        ite_zero_apply]; simp [piSnocEquiv, stepSnocEquiv]
    simp_rw [hconst]; exact Finset.expect_const Finset.univ_nonempty _
  simp_rw [hindep_a]; exact Finset.expect_const Finset.univ_nonempty _
/-- `liftFirstCoords` preserves $(\varepsilon, k)$ $\mathbb{F}_2$-regularity. -/
theorem IsF2Regular.liftFirstCoords {n k : ℕ} {ε : ℝ} {g : (Fin n → ZMod 2) → ℝ}
    (hg : IsF2Regular ε k g) :
    IsF2Regular ε k (Papers.arxiv_2209_03573.liftFirstCoords g) := by
  refine ⟨isBoolPM_liftFirstCoords hg.1, ?_⟩; rw [boolGowersNorm_liftFirstCoords]; exact hg.2
/-- Walsh–Fourier coefficients of `liftFirstCoords g`. -/
theorem fourierCoeff_liftFirstCoords {n : ℕ} (g : (Fin n → ZMod 2) → ℝ)
    (γ : Fin (n + 1) → ZMod 2) : fourierCoeff (liftFirstCoords g) γ =
      if γ (Fin.last n) = 0 then fourierCoeff g (Fin.init γ) else 0 := by
  rw [fourierCoeff_apply, ← Fintype.expect_equiv (piSnocEquiv n (ZMod 2)) _ _ (fun _ ↦ rfl),
    expect_prod]
  have hsplit (y : Fin n → ZMod 2) (a : ZMod 2) :
      liftFirstCoords g (piSnocEquiv n (ZMod 2) (y, a)) *
          fourierChar γ (piSnocEquiv n (ZMod 2) (y, a)) =
        (g y * fourierChar (Fin.init γ) y) * (-1 : ℝ) ^ (γ (Fin.last n) * a).val := by
    rw [liftFirstCoords_apply, fourierChar_apply, fourierChar_apply]
    have hinit : Fin.init (piSnocEquiv n (ZMod 2) (y, a)) = y := by simp [piSnocEquiv]
    have hdot : γ ⬝ᵥ piSnocEquiv n (ZMod 2) (y, a) = Fin.init γ ⬝ᵥ y + γ (Fin.last n) * a := by
      simp [dotProduct, Fin.sum_univ_castSucc, Fin.init, piSnocEquiv]
    rw [hinit, hdot, neg_one_pow_add_val, mul_assoc]
  simp_rw [hsplit, ← Finset.mul_expect, ← Finset.expect_mul, ← fourierCoeff_apply]
  have hexp_a : (𝔼 a : ZMod 2, (-1 : ℝ) ^ (γ (Fin.last n) * a).val) =
      if γ (Fin.last n) = 0 then 1 else 0 := by
    rw [Fintype.expect_eq_sum_div_card, zmod2_sum_univ, ZMod.card 2]
    rcases zmod2_cases (γ (Fin.last n)) with hz | hz <;> simp [hz]
  rw [hexp_a]; split_ifs <;> ring
private lemma hammingNorm_init_le {n : ℕ} (γ : Fin (n + 1) → ZMod 2) :
    hammingNorm (Fin.init γ) ≤ hammingNorm γ := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fin.sum_univ_castSucc]; exact Nat.le_add_right _ _
/-- `liftFirstCoords` preserves $(\varepsilon, k)$ $\mathbb{R}$-regularity for every $k$. -/
theorem IsRRegular.liftFirstCoords {n k : ℕ} {ε : ℝ} {g : (Fin n → ZMod 2) → ℝ}
    (hg : IsRRegular ε k g) :
    IsRRegular ε k (Papers.arxiv_2209_03573.liftFirstCoords g) := by
  obtain ⟨hg_pm, hcoeff⟩ := isRRegular_iff.mp hg
  have hε_pos : 0 < ε := (abs_nonneg (fourierCoeff g 0)).trans_lt (hcoeff 0 (by simp))
  refine isRRegular_iff.mpr ⟨isBoolPM_liftFirstCoords hg_pm, fun γ hγ ↦ ?_⟩
  rw [fourierCoeff_liftFirstCoords]; split_ifs
  · exact hcoeff (Fin.init γ) ((hammingNorm_init_le γ).trans hγ)
  · rwa [abs_zero]
/-- Full-degree upgrade lifting `IsRRegular ε n` to `IsRRegular ε (n + 1)`. -/
theorem IsRRegular.liftFirstCoords_succ {n : ℕ} {ε : ℝ} {g : (Fin n → ZMod 2) → ℝ}
    (hg : IsRRegular ε n g) :
    IsRRegular ε (n + 1) (Papers.arxiv_2209_03573.liftFirstCoords g) :=
  (isRRegular_iff.mpr ⟨(isRRegular_iff.mp hg).1, fun γ _ ↦
    (isRRegular_iff.mp hg).2 γ (hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin n))⟩)
    |>.liftFirstCoords
/-- Directional influence of `liftFirstCoords g` along $e_{n+1}$ is $0$. -/
theorem dirInfluence_last_liftFirstCoords {n : ℕ} (g : (Fin n → ZMod 2) → ℝ) :
    dirInfluence (Pi.single (Fin.last n) 1) (liftFirstCoords g) = 0 := by
  rw [dirInfluence_def]; refine Finset.expect_eq_zero fun x _ ↦ ?_
  have hshift : liftFirstCoords g (x + Pi.single (Fin.last n) 1) = liftFirstCoords g x := by
    rw [liftFirstCoords_apply, liftFirstCoords_apply]; congr 1; ext i
    change x i.castSucc +
      (Pi.single (Fin.last n) 1 : Fin (n + 1) → ZMod 2) i.castSucc = x i.castSucc
    rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero]
  split_ifs with hne; exacts [absurd hshift.symm hne, rfl]
/-- `liftFirstCoords g` fails `HasBalancedInfluences d ε` for $d \ge 1$, $\varepsilon \le 1/2$. -/
theorem not_hasBalancedInfluences_liftFirstCoords {n d : ℕ} {ε : ℝ} (hd : 1 ≤ d)
    (hε : ε ≤ 1 / 2) (g : (Fin n → ZMod 2) → ℝ) :
    ¬ HasBalancedInfluences d ε (liftFirstCoords g) := fun hinf ↦ by
  let w : Fin (n + 1) → ZMod 2 := Pi.single (Fin.last n) 1
  have hw_ne : w ≠ 0 := fun h0 ↦ by simpa [w] using congrFun h0 (Fin.last n)
  have hlt := (hasBalancedInfluences_iff.mp hinf).2.2 w hw_ne
    (hammingNorm_single_le (Fin.last n) 1 hd)
  rw [dirInfluence_last_liftFirstCoords] at hlt
  linarith [show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num]
/-- Separation from full-degree $\mathbb{R}$-regularity to balanced influences. -/
theorem exists_isRRegular_not_hasBalancedInfluences {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ), 1 ≤ n ∧ IsRRegular ε n f ∧
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃δ : ℝ⦄, δ ≤ 1 / 2 → ¬ HasBalancedInfluences k δ f := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hR_ip : IsRRegular ε (2 * m) (innerProdBool m) := by
    obtain ⟨hf, _, hbent⟩ := isBent_iff.mp (isBent_innerProdBool m)
    refine isRRegular_iff.mpr ⟨hf, fun γ _ ↦ ?_⟩
    rw [hbent γ, Nat.cast_mul, Nat.cast_ofNat,
      show -((2 : ℝ) * (m : ℝ)) / 2 = -(m : ℝ) by ring, two_rpow_neg_nat, ← inv_pow, ← one_div]
    exact hm
  exact ⟨2 * m + 1, liftFirstCoords (innerProdBool m), by omega,
    hR_ip.liftFirstCoords_succ, fun _ hk _ hδ ↦ not_hasBalancedInfluences_liftFirstCoords hk hδ _⟩
/-- Single-block degree-$r$ monomial sign function on $\mathbb{F}_2^r$. -/
def singleAndSign (r : ℕ) (y : Fin r → ZMod 2) : ℝ := (-1 : ℝ) ^ (∏ j : Fin r, y j).val
/-- Definitional unfolding of `singleAndSign`. -/
theorem singleAndSign_def (r : ℕ) :
    singleAndSign r = fun y : Fin r → ZMod 2 ↦ (-1 : ℝ) ^ (∏ j : Fin r, y j).val := by rfl
/-- Pointwise evaluation of `singleAndSign`. -/
@[simp, grind =] theorem singleAndSign_apply (r : ℕ) (y : Fin r → ZMod 2) :
    singleAndSign r y = (-1 : ℝ) ^ (∏ j : Fin r, y j).val := by rfl
/-- `singleAndSign r` is $\{1, -1\}$-valued. -/
theorem isBoolPM_singleAndSign (r : ℕ) : IsBoolPM (singleAndSign r) :=
  isBoolPM_iff.mpr fun y ↦ by
    rw [singleAndSign_apply]; rcases zmod2_cases (∏ j : Fin r, y j) with hz | hz <;> simp [hz]
/-- For every $r \ge 1$, `(boolGowersNorm r (singleAndSign r)) ^ (2 ^ r) < 1`. -/
theorem boolGowersNorm_pow_lt_one_singleAndSign {r : ℕ} (hr : 1 ≤ r) :
    (boolGowersNorm r (singleAndSign r)) ^ (2 ^ r) < 1 := by
  let P := (Fin r → ZMod 2) × (Fin r → (Fin r → ZMod 2))
  let Φ : P → ℝ := fun p ↦
    ∏ ω : Fin r → Bool, singleAndSign r (p.1 + AddCommGroup.cubeShift ω p.2)
  rw [boolGowersNorm_pow_two_pow_eq_expect hr, (expect_prod Φ).symm]
  change (𝔼 p : P, Φ p) < 1
  have hle_one (p : P) : Φ p ≤ 1 := (le_abs_self _).trans_eq (by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun _ _ ↦ (isBoolPM_singleAndSign r).abs_eq_one _)
  let p₀ : P := (0, fun j ↦ (Pi.single j 1 : Fin r → ZMod 2))
  have hp₀ : Φ p₀ = -1 := by
    have hshift (ω : Fin r → Bool) (i : Fin r) :
        (p₀.1 + AddCommGroup.cubeShift ω p₀.2) i = if ω i then 1 else 0 := by
      simp only [p₀, Pi.add_apply, Pi.zero_apply, zero_add, AddCommGroup.cubeShift_def,
        Finset.sum_apply]
      have hterm (j : Fin r) : (if ω j then (Pi.single j 1 : Fin r → ZMod 2) else 0) i =
          if j = i then (if ω i then 1 else 0) else 0 := by
        by_cases hji : j = i; · subst hji; cases ω j <;> simp
        · cases ω j <;> simp [hji]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hval (ω : Fin r → Bool) : singleAndSign r (p₀.1 + AddCommGroup.cubeShift ω p₀.2) =
        if ω = (fun _ ↦ true) then -1 else 1 := by
      rw [singleAndSign_apply]; simp_rw [hshift]
      by_cases hω : ω = fun _ ↦ true
      · subst hω; simp
      · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, ω i₀ = false := by
          by_contra hall; push Not at hall
          exact hω (funext fun i ↦ Bool.eq_true_of_not_eq_false (hall i))
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])]; simp [hω]
    change (∏ ω : Fin r → Bool, singleAndSign r (p₀.1 + AddCommGroup.cubeShift ω p₀.2)) = -1
    simp_rw [hval]; simp [Finset.prod_ite_eq']
  rw [Fintype.expect_eq_sum_div_card, div_lt_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact (Finset.sum_lt_sum (fun p _ ↦ hle_one p) ⟨p₀, Finset.mem_univ p₀, by linarith⟩).trans_eq
    (by simp)
/-- For every $r \ge 1$, `boolGowersNorm r (singleAndSign r) < 1`. -/
theorem boolGowersNorm_lt_one_singleAndSign {r : ℕ} (hr : 1 ≤ r) :
    boolGowersNorm r (singleAndSign r) < 1 := by
  by_contra hge; push Not at hge
  linarith [one_le_pow₀ hge (n := 2 ^ r), boolGowersNorm_pow_lt_one_singleAndSign hr]
/-- Exact $U^{r+1}$ norm $\|singleAndSign\,r\|_{U^{r+1}} = 1$ for every $r \in \mathbb{N}$. -/
theorem boolGowersNorm_succ_singleAndSign (r : ℕ) :
    boolGowersNorm (r + 1) (singleAndSign r) = 1 := by
  rw [boolGowersNorm_eq_rpow_expect]
  have hprod_one (y : Fin r → ZMod 2) (h : Fin (r + 1) → (Fin r → ZMod 2)) :
      (∏ ω : Fin (r + 1) → Bool, singleAndSign r (y + AddCommGroup.cubeShift ω h)) = 1 := by
    simp_rw [singleAndSign_apply, prod_neg_one_pow_zmod2_val]
    have hterm (ω : Fin (r + 1) → Bool) :
        (∏ j : Fin r, (y + AddCommGroup.cubeShift ω h) j) =
          ∏ j : Fin r, (y j + ∑ t : Fin (r + 1), if ω t then h t j else 0) := by
      simp_rw [Pi.add_apply, AddCommGroup.cubeShift_def, Finset.sum_apply, ite_zero_apply]
    simp_rw [hterm]
    rw [sum_cube_prod_affine_eq_zero (Nat.lt_succ_self r) y (fun j t ↦ h t j), ZMod.val_zero,
      pow_zero]
  simp_rw [hprod_one, Finset.expect_const Finset.univ_nonempty, Real.one_rpow]
/-- Disjoint $m$-block degree-$r$ sign function on $\mathbb{F}_2^{m r}$. -/
def disjointAndSign (r m : ℕ) (x : Fin (m * r) → ZMod 2) : ℝ :=
  ∏ b : Fin m, singleAndSign r (fun j ↦ x (finProdFinEquiv (b, j)))
/-- Definitional unfolding of `disjointAndSign`. -/
theorem disjointAndSign_def (r m : ℕ) : disjointAndSign r m = fun x : Fin (m * r) → ZMod 2 ↦
    ∏ b : Fin m, singleAndSign r (fun j ↦ x (finProdFinEquiv (b, j))) := by rfl
/-- Pointwise evaluation of `disjointAndSign`. -/
@[simp, grind =] theorem disjointAndSign_apply (r m : ℕ) (x : Fin (m * r) → ZMod 2) :
    disjointAndSign r m x =
      ∏ b : Fin m, singleAndSign r (fun j ↦ x (finProdFinEquiv (b, j))) := by rfl
/-- `disjointAndSign r m` is $\{1, -1\}$-valued. -/
theorem isBoolPM_disjointAndSign (r m : ℕ) : IsBoolPM (disjointAndSign r m) :=
  isBoolPM_iff.mpr fun x ↦ (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (by
    rw [disjointAndSign_apply, Finset.abs_prod]
    exact Finset.prod_eq_one fun _ _ ↦ (isBoolPM_singleAndSign r).abs_eq_one _)
private def blockVecEquiv (r m : ℕ) : (Fin m → (Fin r → ZMod 2)) ≃ (Fin (m * r) → ZMod 2) :=
  ⟨fun u idx ↦ u (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2,
    fun x b j ↦ x (finProdFinEquiv (b, j)),
    fun u ↦ funext fun b ↦ funext fun j ↦ by dsimp; rw [finProdFinEquiv.symm_apply_apply],
    fun x ↦ funext fun idx ↦ by dsimp; rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]⟩
private def blockStepEquiv (s r m : ℕ) :
    (Fin m → (Fin s → (Fin r → ZMod 2))) ≃ (Fin s → (Fin (m * r) → ZMod 2)) :=
  ⟨fun H t idx ↦ H (finProdFinEquiv.symm idx).1 t (finProdFinEquiv.symm idx).2,
    fun h b t j ↦ h t (finProdFinEquiv (b, j)),
    fun H ↦ funext fun b ↦ funext fun t ↦ funext fun j ↦ by
      dsimp; rw [finProdFinEquiv.symm_apply_apply],
    fun h ↦ funext fun t ↦ funext fun idx ↦ by
      dsimp; rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]⟩
private lemma expect_prod_pi {α : Type*} [Fintype α] (m : ℕ) (Ψ : α → ℝ) :
    (𝔼 u : Fin m → α, ∏ b : Fin m, Ψ (u b)) = (𝔼 a : α, Ψ a) ^ m := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    sum_pi_prod (fun _ a ↦ Ψ a), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
/-- Block multiplicativity of Gowers box expectations for `disjointAndSign`. -/
theorem boolGowersNorm_pow_disjointAndSign {s : ℕ} (hs : 1 ≤ s) (r m : ℕ) :
    (boolGowersNorm s (disjointAndSign r m)) ^ (2 ^ s) =
      ((boolGowersNorm s (singleAndSign r)) ^ (2 ^ s)) ^ m := by
  rw [boolGowersNorm_pow_two_pow_eq_expect hs, boolGowersNorm_pow_two_pow_eq_expect hs,
    ← Fintype.expect_equiv (blockVecEquiv r m) _ _ (fun _ ↦ rfl)]
  have hstep (u : Fin m → (Fin r → ZMod 2)) :
      (𝔼 h : Fin s → (Fin (m * r) → ZMod 2), ∏ ω : Fin s → Bool,
          disjointAndSign r m (blockVecEquiv r m u + AddCommGroup.cubeShift ω h)) =
        𝔼 H : Fin m → (Fin s → (Fin r → ZMod 2)), ∏ b : Fin m, ∏ ω : Fin s → Bool,
          singleAndSign r (u b + AddCommGroup.cubeShift ω (H b)) := by
    rw [← Fintype.expect_equiv (blockStepEquiv s r m) _ _ (fun _ ↦ rfl)]
    refine Finset.expect_congr rfl fun H _ ↦ ?_
    simp_rw [disjointAndSign_apply]; rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun ω _ ↦ ?_
    congr 1; ext j
    simp_rw [Pi.add_apply, AddCommGroup.cubeShift_def, Finset.sum_apply, ite_zero_apply]
    dsimp [blockVecEquiv, blockStepEquiv]; simp_rw [finProdFinEquiv.symm_apply_apply]
  simp_rw [hstep]
  let Q := (Fin r → ZMod 2) × (Fin s → (Fin r → ZMod 2))
  let Ψ : Q → ℝ := fun q ↦ ∏ ω : Fin s → Bool, singleAndSign r (q.1 + AddCommGroup.cubeShift ω q.2)
  rw [(expect_prod Ψ).symm, ← expect_prod_pi m Ψ,
    (expect_prod (fun p : (Fin m → Fin r → ZMod 2) × (Fin m → Fin s → Fin r → ZMod 2) ↦
      ∏ b : Fin m, ∏ ω : Fin s → Bool,
        singleAndSign r (p.1 b + AddCommGroup.cubeShift ω (p.2 b)))).symm]
  exact Fintype.expect_equiv (Equiv.arrowProdEquivProdArrow (Fin m) _ _).symm _ _ fun _ ↦ rfl
/-- Exact multiplicativity of `boolGowersNorm` on `disjointAndSign` for $s \ge 1$. -/
theorem boolGowersNorm_disjointAndSign {s : ℕ} (hs : 1 ≤ s) (r m : ℕ) :
    boolGowersNorm s (disjointAndSign r m) = (boolGowersNorm s (singleAndSign r)) ^ m := by
  have hpow := boolGowersNorm_pow_disjointAndSign hs r m; rw [← pow_right_comm] at hpow
  exact le_antisymm
    (le_of_pow_le_pow_left₀ (by positivity : 2 ^ s ≠ 0)
      (pow_nonneg (boolGowersNorm_nonneg hs (singleAndSign r)) m) hpow.le)
    (le_of_pow_le_pow_left₀ (by positivity : 2 ^ s ≠ 0)
      (boolGowersNorm_nonneg hs (disjointAndSign r m)) hpow.ge)
/-- Strictness of the $(\varepsilon, d)$ $\mathbb{F}_2$-regularity degree hierarchy. -/
theorem exists_isF2Regular_not_succ (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ), IsF2Regular ε d f ∧ ¬ IsF2Regular ε (d + 1) f := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε0
    (boolGowersNorm_lt_one_singleAndSign (Nat.le_add_left 1 d))
  refine ⟨m * (d + 1), disjointAndSign (d + 1) m,
    ⟨isBoolPM_disjointAndSign (d + 1) m, ?_⟩, fun hsucc ↦ ?_⟩
  · rwa [boolGowersNorm_disjointAndSign (Nat.le_add_left 1 d) (d + 1) m]
  · have hlt := (isF2Regular_iff.mp hsucc).2
    rw [boolGowersNorm_disjointAndSign (Nat.le_add_left 1 (d + 1)) (d + 1) m,
      boolGowersNorm_succ_singleAndSign (d + 1), one_pow] at hlt; linarith
/-- Separation from $(\varepsilon, d)$ $\mathbb{F}_2$-regularity to balanced influences. -/
theorem exists_isF2Regular_not_hasBalancedInfluences (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ), 1 ≤ n ∧ IsF2Regular ε d f ∧
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃δ : ℝ⦄, δ ≤ 1 / 2 → ¬ HasBalancedInfluences k δ f := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε
    (boolGowersNorm_lt_one_singleAndSign (Nat.le_add_left 1 d))
  have hF2 : IsF2Regular ε d (disjointAndSign (d + 1) m) := ⟨isBoolPM_disjointAndSign (d + 1) m,
    by rwa [boolGowersNorm_disjointAndSign (Nat.le_add_left 1 d) (d + 1) m]⟩
  exact ⟨m * (d + 1) + 1, liftFirstCoords (disjointAndSign (d + 1) m), by omega,
    hF2.liftFirstCoords, fun _ hk _ hδ ↦ not_hasBalancedInfluences_liftFirstCoords hk hδ _⟩

/-! ### 4. Small Stable Influences and Spectral Discrepancy -/

/-- The $\rho$-stable influence $\mathrm{Inf}_i^{\rho}[f] = \sum_{\gamma_i = 1}
\rho^{|\gamma| - 1} \widehat{f}(\gamma)^2$ of coordinate $i$ on $\mathbb{F}_2^n$. -/
noncomputable def stableInfluence {n : ℕ} (i : Fin n) (ρ : ℝ) (f : (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ γ ∈ Finset.univ.filter (fun γ : Fin n → ZMod 2 ↦ γ i = 1),
    ρ ^ (hammingNorm γ - 1) * (fourierCoeff f γ) ^ 2
/-- Unapplied definitional unfolding of `stableInfluence`. -/
theorem stableInfluence_def {n : ℕ} : @stableInfluence n = fun i ρ f ↦
    ∑ γ ∈ Finset.univ.filter (fun γ : Fin n → ZMod 2 ↦ γ i = 1),
      ρ ^ (hammingNorm γ - 1) * (fourierCoeff f γ) ^ 2 := by rfl
/-- Pointwise evaluation of `stableInfluence`. -/
@[simp, grind =] theorem stableInfluence_apply {n : ℕ} (i : Fin n) (ρ : ℝ)
    (f : (Fin n → ZMod 2) → ℝ) : stableInfluence i ρ f =
      ∑ γ ∈ Finset.univ.filter (fun γ : Fin n → ZMod 2 ↦ γ i = 1),
        ρ ^ (hammingNorm γ - 1) * (fourierCoeff f γ) ^ 2 := by rfl
/-- Nonnegativity of `stableInfluence i ρ f` when $\rho \ge 0$. -/
theorem stableInfluence_nonneg {n : ℕ} (i : Fin n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (f : (Fin n → ZMod 2) → ℝ) : 0 ≤ stableInfluence i ρ f :=
  (stableInfluence_apply i ρ f).symm ▸ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (pow_nonneg hρ _) (sq_nonneg _)
/-- Monotonicity of `stableInfluence` in $\rho \ge 0$. -/
theorem stableInfluence_mono_rho {n : ℕ} (i : Fin n) {ρ₁ ρ₂ : ℝ} (h0 : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂)
    (f : (Fin n → ZMod 2) → ℝ) : stableInfluence i ρ₁ f ≤ stableInfluence i ρ₂ f := by
  rw [stableInfluence_apply, stableInfluence_apply]
  exact Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hρ _)
    (sq_nonneg _)
/-- $(\varepsilon, \rho)$ small stable influences: $f$ is $\{1,-1\}$-valued and
$\mathrm{Inf}_i^{\rho}[f] < \varepsilon$ for all $i$. -/
def HasSmallStableInfluences {n : ℕ} (ε ρ : ℝ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ ∀ i : Fin n, stableInfluence i ρ f < ε
/-- Definitional unfolding of `HasSmallStableInfluences`. -/
theorem hasSmallStableInfluences_def {n : ℕ} (ε ρ : ℝ) (f : (Fin n → ZMod 2) → ℝ) :
    HasSmallStableInfluences ε ρ f =
      (IsBoolPM f ∧ ∀ i : Fin n, stableInfluence i ρ f < ε) := by rfl
/-- Logical characterization of `HasSmallStableInfluences`. -/
@[simp, grind =] theorem hasSmallStableInfluences_iff {n : ℕ} {ε ρ : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} : HasSmallStableInfluences ε ρ f ↔
      IsBoolPM f ∧ ∀ i : Fin n, stableInfluence i ρ f < ε := by exact Iff.rfl
/-- Error-bound monotonicity of `HasSmallStableInfluences`. -/
theorem HasSmallStableInfluences.mono_eps {n : ℕ} {ε₁ ε₂ ρ : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : ε₁ ≤ ε₂) (hf : HasSmallStableInfluences ε₁ ρ f) :
    HasSmallStableInfluences ε₂ ρ f := ⟨hf.1, fun i ↦ (hf.2 i).trans_le hε⟩
/-- Stability-parameter monotonicity of `HasSmallStableInfluences` for $0 \le \rho_1 \le \rho_2$. -/
theorem HasSmallStableInfluences.mono_rho {n : ℕ} {ε ρ₁ ρ₂ : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (h0 : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (hf : HasSmallStableInfluences ε ρ₂ f) :
    HasSmallStableInfluences ε ρ₁ f :=
  ⟨hf.1, fun i ↦ (stableInfluence_mono_rho i h0 hρ f).trans_lt (hf.2 i)⟩
private lemma sum_pow_hammingNorm {α : Type*} [Fintype α] [DecidableEq α] (ρ : ℝ) :
    (∑ w : α → ZMod 2, ρ ^ hammingNorm w) = (1 + ρ) ^ Fintype.card α := by
  have hterm (w : α → ZMod 2) : ρ ^ hammingNorm w =
      ∏ a : α, (if w a = 0 then (1 : ℝ) else ρ) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]; rfl
  simp_rw [hterm]; rw [sum_pi_prod (fun _ b ↦ if b = 0 then (1 : ℝ) else ρ)]
  have h1 : (∑ b : ZMod 2, if b = 0 then (1 : ℝ) else ρ) = 1 + ρ := by
    rw [zmod2_sum_univ]; simp [show (1 : ZMod 2) ≠ 0 by decide]
  simp_rw [h1]; rw [Finset.prod_const, Finset.card_univ]
private lemma sum_filter_coord_one_pow_hammingNorm_sub_one {α : Type*} [Fintype α]
    [DecidableEq α] (i₀ : α) (ρ : ℝ) :
    (∑ z ∈ Finset.univ.filter (fun z : α → ZMod 2 ↦ z i₀ = 1), ρ ^ (hammingNorm z - 1)) =
      (1 + ρ) ^ (Fintype.card α - 1) := by
  let E : Finset α := Finset.univ.erase i₀
  let φ : (↥E → ZMod 2) → (α → ZMod 2) := fun w a ↦ if h : a ∈ E then w ⟨a, h⟩ else 1
  have hi₀_notMem : i₀ ∉ E := Finset.notMem_erase i₀ Finset.univ
  rw [← (by simp [E] : Fintype.card ↥E = Fintype.card α - 1), ← sum_pow_hammingNorm ρ]; symm
  refine Finset.sum_bij (fun w _ ↦ φ w) (fun _ _ ↦ by simp [φ, hi₀_notMem])
    (fun _ _ _ _ heq ↦ funext fun u ↦ by simpa [φ, u.2] using congrFun heq u.1)
    (fun z hz ↦ ?_) (fun w _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨fun u ↦ z u.1, Finset.mem_univ _, funext fun a ↦ ?_⟩
    by_cases ha : a ∈ E; · simp [φ, ha]
    · have hai₀ : a = i₀ := by simpa [E] using ha
      subst hai₀; simp [φ, hi₀_notMem, hz]
  · have hnorm : hammingNorm (φ w) = hammingNorm w + 1 := by
      simp only [hammingNorm, Finset.card_filter]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
      have hsum_E : (∑ x ∈ E, if φ w x ≠ 0 then 1 else 0) =
          ∑ u : ↥E, if w u ≠ 0 then 1 else 0 := by
        rw [← Finset.sum_coe_sort E]; exact Finset.sum_congr rfl fun u _ ↦ by simp [φ, u.2]
      change (∑ x ∈ E, if φ w x ≠ 0 then 1 else 0) + (if φ w i₀ ≠ 0 then 1 else 0) = _
      rw [hsum_E]; simp [φ, hi₀_notMem, show (1 : ZMod 2) ≠ 0 by decide]
    rw [hnorm, Nat.add_sub_cancel]
private lemma hammingNorm_le_subcubeCombine_right {n : ℕ} (S : Finset (Fin n))
    (x : ↥S → ZMod 2) (z : ↥Sᶜ → ZMod 2) : hammingNorm z ≤ hammingNorm (subcubeCombine S x z) :=
  Finset.card_le_card_of_injOn (fun j : ↥Sᶜ ↦ j.1)
    (fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rwa [subcubeCombine_apply_notMem S x z (Finset.mem_compl.mp j.2)])
    (fun _ _ _ _ h ↦ Subtype.ext h)
/-- Exact subcube-partition bound $\mathrm{Inf}_i^{1-\delta}[f] <
(2^{-d} + \eta)(2 - \delta)^{d - 1}$ under `HasSpectralDiscrepancy d η f`. -/
theorem stableInfluence_lt_of_hasSpectralDiscrepancy {n d : ℕ} {δ η : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hSD : HasSpectralDiscrepancy d η f) (i : Fin n) :
    stableInfluence i (1 - δ) f < ((2 : ℝ) ^ (-(d : ℝ)) + η) * (2 - δ) ^ (d - 1) := by
  obtain ⟨_, _, hdisc⟩ := hasSpectralDiscrepancy_iff.mp hSD
  have herase_card : (Finset.univ.erase i).card = n - 1 := by simp
  obtain ⟨S, hS_sub, hScard⟩ :=
    Finset.exists_subset_card_eq (by omega : n - d ≤ (Finset.univ.erase i).card)
  have hi_notMem : i ∉ S := fun hiS ↦ (Finset.mem_erase.mp (hS_sub hiS)).1 rfl
  let i₀ : ↥Sᶜ := ⟨i, Finset.mem_compl.mpr hi_notMem⟩
  have hcard_compl : Fintype.card ↥Sᶜ = d := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hScard]; omega
  have hsplit : stableInfluence i (1 - δ) f =
      ∑ z ∈ Finset.univ.filter (fun z : ↥Sᶜ → ZMod 2 ↦ z i₀ = 1), ∑ x : ↥S → ZMod 2,
        (1 - δ) ^ (hammingNorm (subcubeCombine S x z) - 1) *
          (fourierCoeff f (subcubeCombine S x z)) ^ 2 := by
    rw [stableInfluence_apply, Finset.sum_filter, sum_subcubeCombine S, Finset.sum_comm,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp_rw [subcubeCombine_apply_notMem S _ _ hi_notMem]; split_ifs <;> simp
  rw [hsplit]
  have hmass_lt (z : ↥Sᶜ → ZMod 2) :
      spectralMass f (subcube S z) < (2 : ℝ) ^ (-(d : ℝ)) + η := by
    have hd_sub := hdisc S z (by omega)
    rw [show ((S.card : ℤ) - (n : ℤ)) = -(d : ℤ) by omega, zpow_neg, zpow_natCast] at hd_sub
    linarith [(abs_lt.mp hd_sub).2, two_rpow_neg_nat d]
  have hinner_le (z : ↥Sᶜ → ZMod 2) :
      (∑ x : ↥S → ZMod 2, (1 - δ) ^ (hammingNorm (subcubeCombine S x z) - 1) *
          (fourierCoeff f (subcubeCombine S x z)) ^ 2) ≤
        (1 - δ) ^ (hammingNorm z - 1) * spectralMass f (subcube S z) := by
    rw [spectralMass_apply, sum_subcube S z, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by linarith) (by linarith)
        (Nat.sub_le_sub_right (hammingNorm_le_subcubeCombine_right S x z) 1)) (sq_nonneg _)
  let z₀ : ↥Sᶜ → ZMod 2 := Pi.single i₀ 1
  have hz₀_pow : (1 - δ) ^ (hammingNorm z₀ - 1) = 1 := by
    rw [Nat.sub_eq_zero_of_le (hammingNorm_single_le i₀ 1 (le_refl 1)), pow_zero]
  refine (Finset.sum_lt_sum (fun z _ ↦ (hinner_le z).trans
    (mul_le_mul_of_nonneg_left (hmass_lt z).le (pow_nonneg (by linarith) _)))
    ⟨z₀, by simp [z₀],
      (hinner_le z₀).trans_lt (by rw [hz₀_pow, one_mul, one_mul]; exact hmass_lt z₀)⟩).trans_eq ?_
  rw [← Finset.sum_mul, sum_filter_coord_one_pow_hammingNorm_sub_one i₀ (1 - δ), hcard_compl,
    show 1 + (1 - δ) = 2 - δ by ring, mul_comm]
/-- Exponential subcube-partition bound under `HasSpectralDiscrepancy d η f`. -/
theorem stableInfluence_lt_exp_of_hasSpectralDiscrepancy {n d : ℕ} {δ η : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hSD : HasSpectralDiscrepancy d η f) (i : Fin n) :
    stableInfluence i (1 - δ) f < (1 / 2) * Real.exp (-(d - 1 : ℝ) * (δ / 2)) +
      η * Real.exp ((d - 1 : ℝ) * (Real.log 2 - δ / 2)) := by
  have hlt := stableInfluence_lt_of_hasSpectralDiscrepancy hd1 hdn hδ0 hδ1 hSD i
  have hη_pos : 0 < η :=
    (abs_nonneg _).trans_lt ((hasSpectralDiscrepancy_iff.mp hSD).2.2 Finset.univ 0 (by simp))
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
  have h1m_le : (1 - δ / 2) ^ (d - 1) ≤ Real.exp (-(d - 1 : ℝ) * (δ / 2)) :=
    (pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (-(δ / 2)) |>.trans_eq' (by ring))
      (d - 1)).trans_eq ((Real.exp_nat_mul _ _).symm.trans (by rw [hd_cast]; ring_nf))
  have h2m_le : (2 - δ) ^ (d - 1) ≤ (2 : ℝ) ^ (d - 1) * Real.exp (-(d - 1 : ℝ) * (δ / 2)) := by
    rw [show 2 - δ = 2 * (1 - δ / 2) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_left h1m_le (by positivity)
  refine hlt.trans_le ((mul_le_mul_of_nonneg_left h2m_le (by positivity)).trans_eq ?_)
  have h2neg : (2 : ℝ) ^ (-(d : ℝ)) * (2 : ℝ) ^ (d - 1) = 1 / 2 := by
    rw [two_rpow_neg_nat, show (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hd1]]
    have h2ne : (2 : ℝ) ^ (d - 1) ≠ 0 := by positivity
    field_simp [h2ne]
  have h2exp : (2 : ℝ) ^ (d - 1) * Real.exp (-(d - 1 : ℝ) * (δ / 2)) =
      Real.exp ((d - 1 : ℝ) * (Real.log 2 - δ / 2)) := by
    have h2pow : (2 : ℝ) ^ (d - 1) = Real.exp ((d - 1 : ℝ) * Real.log 2) := by
      conv_lhs => rw [← Real.exp_log zero_lt_two]
      rw [← Real.exp_nat_mul, hd_cast]
    rw [h2pow, ← Real.exp_add]; congr 1; ring
  calc ((2 : ℝ) ^ (-(d : ℝ)) + η) * ((2 : ℝ) ^ (d - 1) * Real.exp (-(d - 1 : ℝ) * (δ / 2))) =
        ((2 : ℝ) ^ (-(d : ℝ)) * (2 : ℝ) ^ (d - 1)) * Real.exp (-(d - 1 : ℝ) * (δ / 2)) +
          η * ((2 : ℝ) ^ (d - 1) * Real.exp (-(d - 1 : ℝ) * (δ / 2))) := by ring
    _ = (1 / 2) * Real.exp (-(d - 1 : ℝ) * (δ / 2)) +
          η * Real.exp ((d - 1 : ℝ) * (Real.log 2 - δ / 2)) := by rw [h2neg, h2exp]
/-- Repaired implication from spectral discrepancy to $(\varepsilon, 1 - \delta)$ small stable
influences for $1 \le d \le n$ and $0 \le \delta \le 1$. -/
theorem hasSmallStableInfluences_of_hasSpectralDiscrepancy {n d : ℕ} {δ ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hSD : HasSpectralDiscrepancy d ((ε - (1 / 2) * Real.exp (-(d - 1 : ℝ) * (δ / 2))) *
      Real.exp ((d - 1 : ℝ) * (δ / 2 - Real.log 2))) f) :
    HasSmallStableInfluences ε (1 - δ) f := by
  refine ⟨(hasSpectralDiscrepancy_iff.mp hSD).1, fun i ↦ ?_⟩
  refine (stableInfluence_lt_exp_of_hasSpectralDiscrepancy hd1 hdn hδ0 hδ1 hSD i).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add,
    show (d - 1 : ℝ) * (δ / 2 - Real.log 2) + (d - 1 : ℝ) * (Real.log 2 - δ / 2) = 0 by ring,
    Real.exp_zero, mul_one]; ring
/-- Asymptotic-in-rank implication from balanced influences to small stable influences. -/
theorem exists_rank_balancedInfluences_implies_smallStableInfluences {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ (d : ℕ) (η : ℝ), 1 ≤ d ∧ 0 < η ∧ ∀ ⦃n : ℕ⦄, d ≤ n → ∀ (f : (Fin n → ZMod 2) → ℝ),
      HasBalancedInfluences d η f → HasSmallStableInfluences ε (1 - δ) f := by
  have hexp_lt : Real.exp (-(δ / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hexp_lt
  let d := m + 1
  have hbase_lt : (1 / 2) * Real.exp (-(d - 1 : ℝ) * (δ / 2)) < ε :=
    (mul_le_of_le_one_left (by positivity) (by norm_num)).trans_lt
      ((by rw [← Real.exp_nat_mul]; congr 1; simp [d] :
        Real.exp (-(d - 1 : ℝ) * (δ / 2)) = (Real.exp (-(δ / 2))) ^ m) ▸ hm)
  let η_SD := (ε - (1 / 2) * Real.exp (-(d - 1 : ℝ) * (δ / 2))) *
    Real.exp ((d - 1 : ℝ) * (δ / 2 - Real.log 2))
  exact ⟨d, η_SD / 2, Nat.le_add_left 1 m, mul_pos (mul_pos (by linarith) (Real.exp_pos _))
    (by norm_num), fun _ hdn _ hinf ↦ hasSmallStableInfluences_of_hasSpectralDiscrepancy
      (Nat.le_add_left 1 m) hdn hδ0.le hδ1
      (hinf.hasSpectralDiscrepancy (mul_pos (by linarith) (Real.exp_pos _)))⟩
/-- Nonzero low-degree Fourier control $|\widehat{f}(\gamma)| < \sqrt{\varepsilon / \rho^{k-1}}$
from `HasSmallStableInfluences ε ρ f`. -/
theorem abs_fourierCoeff_lt_of_hasSmallStableInfluences {n k : ℕ} {ε ρ : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hSSI : HasSmallStableInfluences ε ρ f) {γ : Fin n → ZMod 2} (hγ0 : γ ≠ 0)
    (hγk : hammingNorm γ ≤ k) : |fourierCoeff f γ| < Real.sqrt (ε / ρ ^ (k - 1)) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, γ i = 1 := by
    by_contra hall; push Not at hall; refine hγ0 (funext fun i ↦ ?_)
    rcases zmod2_cases (γ i) with hi | hi; exacts [hi, absurd hi (hall i)]
  have hsingle : ρ ^ (hammingNorm γ - 1) * (fourierCoeff f γ) ^ 2 ≤ stableInfluence i ρ f := by
    rw [stableInfluence_apply]
    exact Finset.single_le_sum (f := fun δ ↦ ρ ^ (hammingNorm δ - 1) * (fourierCoeff f δ) ^ 2)
      (fun _ _ ↦ mul_nonneg (pow_nonneg hρ0.le _) (sq_nonneg _)) (by simp [hi])
  have hlt : ρ ^ (k - 1) * (fourierCoeff f γ) ^ 2 < ε :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ0.le hρ1 (Nat.sub_le_sub_right hγk 1))
      (sq_nonneg _)).trans_lt (hsingle.trans_lt (hSSI.2 i))
  have hε_pos : 0 < ε := (mul_nonneg (by positivity) (sq_nonneg _)).trans_lt hlt
  have hsq : |fourierCoeff f γ| ^ 2 < (Real.sqrt (ε / ρ ^ (k - 1))) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (by positivity)]; exact (lt_div_iff₀' (pow_pos hρ0 (k - 1))).mpr hlt
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
/-- For every $i \in \mathrm{Fin}\,n$, $\mathrm{Inf}_i^{\rho}[\chi_{\mathbf{1}}] = \rho^{n - 1}$. -/
theorem stableInfluence_fourierChar_allOnesVec {n : ℕ} (i : Fin n) (ρ : ℝ) :
    stableInfluence i ρ (fourierChar (allOnesVec (Fin n))) = ρ ^ (n - 1) := by
  rw [stableInfluence_apply]
  have hterm (γ : Fin n → ZMod 2) :
      ρ ^ (hammingNorm γ - 1) * (fourierCoeff (fourierChar (allOnesVec (Fin n))) γ) ^ 2 =
        if allOnesVec (Fin n) = γ then ρ ^ (n - 1) else 0 := by
    rw [fourierCoeff_fourierChar]; split_ifs with h
    · subst h; rw [hammingNorm_allOnesVec, Fintype.card_fin]; ring
    · ring
  simp_rw [hterm]; simp
/-- Separation from small stable influences to balanced influences via $\chi_{\mathbf{1}}$. -/
theorem hasSmallStableInfluences_allOnesVec_and_not_hasBalancedInfluences {n : ℕ} (hn : 1 ≤ n)
    {δ ε : ℝ} (hε : (1 - δ) ^ (n - 1) < ε) :
    HasSmallStableInfluences ε (1 - δ) (fourierChar (allOnesVec (Fin n))) ∧
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃ε' : ℝ⦄, ε' ≤ 1 / 2 →
        ¬ HasBalancedInfluences k ε' (fourierChar (allOnesVec (Fin n))) := by
  refine ⟨⟨isBoolPM_fourierChar _, fun i ↦ by rwa [stableInfluence_fourierChar_allOnesVec]⟩,
    fun k hk ε' hε' hinf ↦ ?_⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Fin n → ZMod 2 := Pi.single i₀ 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congrFun h0 i₀
  have hlt := (hasBalancedInfluences_iff.mp hinf).2.2 e₀ he₀_ne (hammingNorm_single_le i₀ 1 hk)
  rw [dirInfluence_fourierChar, show allOnesVec (Fin n) ⬝ᵥ e₀ = 1 by simp [dotProduct, e₀]] at hlt
  simp only [show (1 : ZMod 2) ≠ 0 by decide, ite_false] at hlt
  linarith [show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num]
/-- Counterexample showing the $2^{-d}$ baseline term is required on `innerProdBool 2`. -/
theorem counterexample_thm45_missing_two_neg_d :
    HasSpectralDiscrepancy 2 ((1 / 8) * Real.exp ((2 - 1 : ℝ) * ((1 / 2 : ℝ) / 2 - Real.log 2)))
        (innerProdBool 2) ∧
      stableInfluence 0 (1 / 2) (innerProdBool 2) = 27 / 128 ∧
      ¬ HasSmallStableInfluences (1 / 8) (1 / 2) (innerProdBool 2) := by
  have hbent := isBent_innerProdBool 2
  have hSD : HasSpectralDiscrepancy 2
      ((1 / 8) * Real.exp ((2 - 1 : ℝ) * ((1 / 2 : ℝ) / 2 - Real.log 2))) (innerProdBool 2) := by
    refine hasSpectralDiscrepancy_iff.mpr ⟨isBoolPM_innerProdBool 2,
      abs_fourierCoeff_innerProdBool_zero_lt_half (by decide : 2 ≤ 2), fun S z _ ↦ ?_⟩
    have hmass : spectralMass (innerProdBool 2) (subcube S z) =
        (2 : ℝ) ^ ((S.card : ℤ) - ((2 * 2 : ℕ) : ℤ)) := by
      rw [spectralMass_apply]; simp_rw [hbent.fourierCoeff_sq]
      rw [Finset.sum_const, card_subcube, nsmul_eq_mul, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
        zpow_natCast, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
    rw [hmass, sub_self, abs_zero]; positivity
  have hval : stableInfluence 0 (1 / 2) (innerProdBool 2) = 27 / 128 := by
    rw [stableInfluence_apply]
    simp_rw [hbent.fourierCoeff_sq, ← Finset.sum_mul,
      sum_filter_coord_one_pow_hammingNorm_sub_one (0 : Fin 4) (1 / 2), Fintype.card_fin]
    norm_num
  exact ⟨hSD, hval, fun hSSI ↦ by linarith [hSSI.2 0]⟩
/-- Counterexample showing $\chi_{\mathbf{1}}$ fails
`HasSmallStableInfluences ((1 - δ) ^ n) (1 - δ)` for $n \ge 1$ and $0 < \delta < 1$. -/
theorem counterexample_thm45_allOnes_exponent {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ¬ HasSmallStableInfluences ((1 - δ) ^ n) (1 - δ) (fourierChar (allOnesVec (Fin n))) := by
  intro hSSI; have hlt := hSSI.2 ⟨0, hn⟩; rw [stableInfluence_fourierChar_allOnesVec] at hlt
  have hpos : 0 < (1 - δ) ^ (n - 1) := pow_pos (by linarith) (n - 1)
  have hpow : (1 - δ) ^ n = (1 - δ) ^ (n - 1) * (1 - δ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [hpow] at hlt; nlinarith

end Papers.arxiv_2209_03573
