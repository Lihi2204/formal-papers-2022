module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, "Ensemble Methods for Robust
   Support Vector Machines using Integer Programming", arXiv:2203.01606 (v1),
   https://arxiv.org/abs/2203.01606. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.Convex.Conjugate
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Papers.arxiv_2203_01606.Preliminaries

/-!
# Relaxed Adversarial Problem: Fenchel Duality and Mixed-Integer Reformulations

Convex-conjugate reformulation of the relaxed hinge-loss adversarial problem and its exact
mixed-integer programming formulations under $\ell_\infty$ and $\ell_1$ norm-ball uncertainty sets
from Jannis Kurtz, *Ensemble Methods for Robust Support Vector Machines using Integer Programming*
(`arXiv:2203.01606v1`), formalized under standard Lean axioms.

## Main declarations

- **Relaxed adversarial objective, matrix-vector form, and Fenchel conjugate**:
  `relaxedAdvObj`, `convexOn_relaxedAdvObj`, `continuous_relaxedAdvObj`, `sumPosPart`,
  `convexOn_sumPosPart`, `continuous_sumPosPart`, `relaxedAdvMatrix`, `relaxedAdvVec`,
  `relaxedAdvObj_eq_sumPosPart`, `isGreatest_dotProduct_unitCube_sumPosPart`,
  `sSup_dotProduct_unitCube_eq_sumPosPart`, `fenchelConjugate_sumPosPart_eq_charIndicator`,
  `fenchelConjugate_sumPosPart`, `effectiveDomain_fenchelConjugate_sumPosPart`.
- **Dual-norm unit-cube reformulation and perturbation recovery**:
  `relaxedAdvDualObj`, `exists_isGreatest_relaxedAdvObj`, `exists_isGreatest_relaxedAdvDualObj`,
  `isMaxOn_relaxedAdvObj_of_isMaxOn_dual_and_linear`,
  `isGreatest_relaxedAdvObj_iff_isGreatest_relaxedAdvDualObj`,
  `sSup_relaxedAdvObj_eq_sSup_relaxedAdvDualObj`.
- **Mixed-integer linear formulation for $\ell_\infty$ uncertainty**:
  `relaxedAdvInfBigM`, `IsRelaxedAdvInfMipFeasible`, `relaxedAdvInfMipObj`,
  `relaxedAdvInfOptDelta`, `IsRelaxedAdvInfMipFeasible.nu_eq_abs_sum`,
  `exists_isRelaxedAdvInfMipFeasible_of_mem_unitCube`, `exists_isGreatest_relaxedAdvInfMip`,
  `isGreatest_relaxedAdvObj_top_iff_infMip`, `sSup_relaxedAdvObj_top_eq_sSup_relaxedAdvInfMip`,
  `isMaxOn_relaxedAdvObj_top_relaxedAdvInfOptDelta`.
- **Mixed-integer formulation for $\ell_1$ uncertainty**:
  `relaxedAdvL1BigM`, `IsRelaxedAdvL1MipFeasible`, `relaxedAdvL1MipObj`,
  `relaxedAdvL1OptDelta`, `exists_isGreatest_relaxedAdvL1Mip`,
  `isGreatest_relaxedAdvObj_one_iff_l1Mip`, `sSup_relaxedAdvObj_one_eq_sSup_relaxedAdvL1Mip`,
  `sSup_relaxedAdvL1Mip_nonneg_nu_eq_sSup_relaxedAdvL1Mip`,
  `isMaxOn_relaxedAdvObj_one_relaxedAdvL1OptDelta`.
- **Concrete two-dimensional orthogonal-ensemble witnesses**:
  `relaxedAdvWitness_l2_isGreatest`, `relaxedAdvWitness_linf_isGreatest`,
  `relaxedAdvWitness_l1_isGreatest`, `relaxedAdvWitness_strict_norm_hierarchy`.

## Source correspondence

Source file: `main_paper.tex`, Section 3.2
(, lines 414–513):
- Relaxed adversarial problem (, lines 415–420):
  `relaxedAdvObj`, `convexOn_relaxedAdvObj`, `continuous_relaxedAdvObj`.
- Matrix-vector reformulation and convex conjugate (,
  lines 421–432): `sumPosPart`, `relaxedAdvMatrix`, `relaxedAdvVec`, `relaxedAdvObj_eq_sumPosPart`,
  `fenchelConjugate_sumPosPart_eq_charIndicator`, `fenchelConjugate_sumPosPart`,
  `effectiveDomain_fenchelConjugate_sumPosPart`.
- Theorem 2 (, ,
  lines 433–442): `relaxedAdvDualObj`, `exists_isGreatest_relaxedAdvObj`,
  `exists_isGreatest_relaxedAdvDualObj`, `sSup_relaxedAdvObj_eq_sSup_relaxedAdvDualObj`,
  `isGreatest_relaxedAdvObj_iff_isGreatest_relaxedAdvDualObj`,
  `isMaxOn_relaxedAdvObj_of_isMaxOn_dual_and_linear`.
- Corollary 3 (, ,
  , lines 444–465): `relaxedAdvInfBigM`,
  `IsRelaxedAdvInfMipFeasible`, `relaxedAdvInfMipObj`, `relaxedAdvInfOptDelta`,
  `relaxedAdvDualObj_one_eq`, `sSup_relaxedAdvObj_top_eq_sSup_relaxedAdvInfMip`,
  `isGreatest_relaxedAdvObj_top_iff_infMip`, `isMaxOn_relaxedAdvObj_top_relaxedAdvInfOptDelta`.
- Corollary 4 (, ,
  , lines 491–510): `relaxedAdvL1BigM`,
  `IsRelaxedAdvL1MipFeasible`, `relaxedAdvL1MipObj`, `relaxedAdvL1OptDelta`,
  `relaxedAdvDualObj_top_eq`, `sSup_relaxedAdvObj_one_eq_sSup_relaxedAdvL1Mip`,
  `isGreatest_relaxedAdvObj_one_iff_l1Mip`, `isMaxOn_relaxedAdvObj_one_relaxedAdvL1OptDelta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_01606

open scoped NNReal ENNReal

private lemma convexOn_univ_finsetSum {E ι : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp_rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 trivial trivial ha hb hab⟩

private lemma ereal_eq_top_of_forall_coe_lt {z : EReal} (h : ∀ r : ℝ, (r : EReal) < z) :
    z = ⊤ := by
  induction z with
  | bot => exact False.elim (not_lt_bot (h 0))
  | coe r => exact False.elim ((lt_irrefl (r : EReal)) (h r))
  | top => rfl

private lemma mul_binarySign_self (x : ℝ) : x * binarySign x = |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [binarySign_of_nonneg hx, mul_one, abs_of_nonneg hx]
  · rw [binarySign_of_neg hx, mul_neg_one, abs_of_neg hx]

/-! ### Relaxed adversarial objective, matrix-vector form, and convex conjugate -/

/-- Summed ensemble hinge-loss objective `∑ i, hingeLoss y (w i) (b i) (x + δ)` maximized over
adversarial perturbations `δ` in the relaxed adversarial problem. -/
def relaxedAdvObj {k n : ℕ} (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    (δ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin k, hingeLoss y (w i) (b i) (x + δ)

/-- Definitional unfolding of `relaxedAdvObj`. -/
theorem relaxedAdvObj_def {k n : ℕ} (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δ : Fin n → ℝ) :
    relaxedAdvObj y x w b δ = ∑ i : Fin k, hingeLoss y (w i) (b i) (x + δ) := by rfl

/-- `relaxedAdvObj` is nonnegative at every perturbation `δ`. -/
theorem relaxedAdvObj_nonneg {k n : ℕ} (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δ : Fin n → ℝ) : 0 ≤ relaxedAdvObj y x w b δ :=
  Finset.sum_nonneg fun i _ ↦ hingeLoss_nonneg y (w i) (b i) (x + δ)

/-- Coordinatewise sum of positive parts `f(t) = ∑ i, [t i]_+` on `Fin k → ℝ`. -/
def sumPosPart {k : ℕ} (t : Fin k → ℝ) : ℝ := ∑ i : Fin k, posPart (t i)

/-- Definitional unfolding of `sumPosPart`. -/
theorem sumPosPart_def {k : ℕ} (t : Fin k → ℝ) : sumPosPart t = ∑ i : Fin k, posPart (t i) := by
  rfl

/-- `sumPosPart 0 = 0`. -/
@[simp]
theorem sumPosPart_zero {k : ℕ} : sumPosPart (0 : Fin k → ℝ) = 0 := by simp [sumPosPart_def]

/-- `sumPosPart` is nonnegative on `Fin k → ℝ`. -/
theorem sumPosPart_nonneg {k : ℕ} (t : Fin k → ℝ) : 0 ≤ sumPosPart t :=
  Finset.sum_nonneg fun i _ ↦ posPart_nonneg (t i)

/-- `sumPosPart` is convex on `Fin k → ℝ`. -/
theorem convexOn_sumPosPart {k : ℕ} : ConvexOn ℝ Set.univ (sumPosPart (k := k)) := by
  rw [funext sumPosPart_def]
  exact convexOn_univ_finsetSum Finset.univ fun i _ ↦
    ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ convexOn_posPart.2 trivial trivial ha hb hab⟩

/-- `sumPosPart` is continuous on `Fin k → ℝ`. -/
theorem continuous_sumPosPart {k : ℕ} : Continuous (sumPosPart (k := k)) := by
  rw [funext sumPosPart_def]
  exact continuous_finsetSum _ fun i _ ↦ continuous_posPart.comp (continuous_apply i)

/-- Matrix `A ∈ ℝ^{k × n}` with rows `A_i = -y w_i^⊤` (`A i l = -y * w i l`). -/
def relaxedAdvMatrix {k n : ℕ} (y : ℝ) (w : Fin k → Fin n → ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun i l ↦ -y * w i l

/-- Definitional unfolding of `relaxedAdvMatrix`. -/
theorem relaxedAdvMatrix_def {k n : ℕ} (y : ℝ) (w : Fin k → Fin n → ℝ) :
    relaxedAdvMatrix y w = Matrix.of fun i l ↦ -y * w i l := by rfl

/-- Entrywise evaluation of `relaxedAdvMatrix`. -/
@[simp, grind =]
theorem relaxedAdvMatrix_apply {k n : ℕ} (y : ℝ) (w : Fin k → Fin n → ℝ)
    (i : Fin k) (l : Fin n) : relaxedAdvMatrix y w i l = -y * w i l := by rfl

/-- Coordinatewise formula for `(relaxedAdvMatrix y w).mulVec δ`. -/
theorem mulVec_relaxedAdvMatrix {k n : ℕ} (y : ℝ) (w : Fin k → Fin n → ℝ)
    (δ : Fin n → ℝ) (i : Fin k) :
    (relaxedAdvMatrix y w).mulVec δ i = -y * dotProduct (w i) δ := by
  rw [Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [mul_assoc]

/-- Coordinatewise formula for `(relaxedAdvMatrix y w).transpose.mulVec v`. -/
theorem transpose_mulVec_relaxedAdvMatrix {k n : ℕ} (y : ℝ) (w : Fin k → Fin n → ℝ)
    (v : Fin k → ℝ) (l : Fin n) :
    (relaxedAdvMatrix y w).transpose.mulVec v l = ∑ i : Fin k, -y * w i l * v i := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.transpose_apply]

/-- Unperturbed margin-deficit vector `c ∈ ℝ^k` with
`c i = 1 - y * hyperplaneScore (w i) (b i) x`. -/
def relaxedAdvVec {k n : ℕ} (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ 1 - y * hyperplaneScore (w i) (b i) x

/-- Definitional unfolding of `relaxedAdvVec`. -/
theorem relaxedAdvVec_def {k n : ℕ} (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) :
    relaxedAdvVec y x w b = fun i ↦ 1 - y * hyperplaneScore (w i) (b i) x := by rfl

/-- Coordinatewise evaluation of `relaxedAdvVec`. -/
@[simp, grind =]
theorem relaxedAdvVec_apply {k n : ℕ} (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (i : Fin k) :
    relaxedAdvVec y x w b i = 1 - y * hyperplaneScore (w i) (b i) x := by rfl

/-- Matrix-vector reformulation `relaxedAdvObj y x w b δ = f(A δ + c)` of the relaxed adversarial
objective. -/
theorem relaxedAdvObj_eq_sumPosPart {k n : ℕ} (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δ : Fin n → ℝ) :
    relaxedAdvObj y x w b δ =
      sumPosPart ((relaxedAdvMatrix y w).mulVec δ + relaxedAdvVec y x w b) := by
  rw [relaxedAdvObj_def, sumPosPart_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hingeLoss_def, hyperplaneScore_add_right, Pi.add_apply, mulVec_relaxedAdvMatrix,
    relaxedAdvVec_apply]
  congr 1; ring

/-- `relaxedAdvObj y x w b` is a convex function of the perturbation `δ` on `Fin n → ℝ`. -/
theorem convexOn_relaxedAdvObj {k n : ℕ} (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) : ConvexOn ℝ Set.univ (relaxedAdvObj y x w b) := by
  refine ⟨convex_univ, fun δ₁ _ δ₂ _ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
  rw [relaxedAdvObj_eq_sumPosPart, relaxedAdvObj_eq_sumPosPart, relaxedAdvObj_eq_sumPosPart]
  have haff : (relaxedAdvMatrix y w).mulVec (a₁ • δ₁ + a₂ • δ₂) + relaxedAdvVec y x w b =
      a₁ • ((relaxedAdvMatrix y w).mulVec δ₁ + relaxedAdvVec y x w b) +
        a₂ • ((relaxedAdvMatrix y w).mulVec δ₂ + relaxedAdvVec y x w b) := by
    ext i
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination relaxedAdvVec y x w b i * hab.symm
  rw [haff]; exact convexOn_sumPosPart.2 trivial trivial ha₁ ha₂ hab

/-- `relaxedAdvObj y x w b` is continuous in the perturbation `δ` on `Fin n → ℝ`. -/
theorem continuous_relaxedAdvObj {k n : ℕ} (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) : Continuous (relaxedAdvObj y x w b) := by
  rw [funext (relaxedAdvObj_eq_sumPosPart y x w b)]
  refine continuous_sumPosPart.comp (Continuous.add (continuous_pi fun i ↦ ?_) continuous_const)
  simp_rw [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_apply l)

/-- Every vector `v ∈ [0, 1]^k` satisfies `dotProduct v t ≤ sumPosPart t` for `t : Fin k → ℝ`. -/
theorem dotProduct_le_sumPosPart_of_mem_unitCube {k : ℕ} {v : Fin k → ℝ}
    (hv : v ∈ Set.Icc (0 : Fin k → ℝ) 1) (t : Fin k → ℝ) :
    dotProduct v t ≤ sumPosPart t := by
  rw [dotProduct, sumPosPart_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases le_or_gt 0 (t i) with hti | hti
  · rw [posPart_of_nonneg hti]
    exact (mul_le_mul_of_nonneg_right (hv.2 i) hti).trans_eq (one_mul (t i))
  · rw [posPart_of_nonpos hti.le]
    exact mul_nonpos_of_nonneg_of_nonpos (hv.1 i) hti.le

/-- Over `[0, 1]^k`, `v ↦ dotProduct v t` attains its greatest value `sumPosPart t`. -/
theorem isGreatest_dotProduct_unitCube_sumPosPart {k : ℕ} (t : Fin k → ℝ) :
    IsGreatest ((fun v : Fin k → ℝ ↦ dotProduct v t) '' Set.Icc 0 1) (sumPosPart t) := by
  let v₀ : Fin k → ℝ := fun i ↦ if 0 ≤ t i then 1 else 0
  have hv₀ : v₀ ∈ Set.Icc (0 : Fin k → ℝ) 1 :=
    ⟨fun i ↦ by dsimp [v₀]; split_ifs <;> norm_num, fun i ↦ by dsimp [v₀]; split_ifs <;> norm_num⟩
  have hv₀_eq : dotProduct v₀ t = sumPosPart t := by
    rw [dotProduct, sumPosPart_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [v₀]; split_ifs with hti
    · rw [one_mul, posPart_of_nonneg hti]
    · rw [zero_mul, posPart_of_nonpos (not_le.mp hti).le]
  exact ⟨⟨v₀, hv₀, hv₀_eq⟩, fun _ ⟨v, hv, h⟩ ↦ h ▸ dotProduct_le_sumPosPart_of_mem_unitCube hv t⟩

/-- Supremum form of `isGreatest_dotProduct_unitCube_sumPosPart`. -/
theorem sSup_dotProduct_unitCube_eq_sumPosPart {k : ℕ} (t : Fin k → ℝ) :
    sSup ((fun v : Fin k → ℝ ↦ dotProduct v t) '' Set.Icc 0 1) = sumPosPart t :=
  (isGreatest_dotProduct_unitCube_sumPosPart t).csSup_eq

private lemma sumPosPart_single {k : ℕ} (i : Fin k) (c : ℝ) :
    sumPosPart (Pi.single i c) = posPart c := by
  rw [sumPosPart_def, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- On `[0, 1]^k`, the Fenchel conjugate of `sumPosPart` with respect to `dotProductBilin ℝ ℝ`
vanishes. -/
theorem fenchelConjugate_sumPosPart_of_mem {k : ℕ} {v : Fin k → ℝ}
    (hv : v ∈ Set.Icc (0 : Fin k → ℝ) 1) :
    TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ) (fun t ↦ (sumPosPart t : EReal)) v = 0 := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (dotProductBilin ℝ ℝ) fun t ↦ ?_) ?_
  · rw [dotProductBilin_apply_apply, dotProduct_comm, ← EReal.coe_sub]
    exact EReal.coe_nonpos.mpr (sub_nonpos.mpr (dotProduct_le_sumPosPart_of_mem_unitCube hv t))
  · simpa using TauCeti.sub_le_fenchelConjugate (dotProductBilin ℝ ℝ)
      (fun t : Fin k → ℝ ↦ (sumPosPart t : EReal)) 0 v

/-- Outside `[0, 1]^k`, the Fenchel conjugate of `sumPosPart` equals `⊤`. -/
theorem fenchelConjugate_sumPosPart_of_notMem {k : ℕ} {v : Fin k → ℝ}
    (hv : v ∉ Set.Icc (0 : Fin k → ℝ) 1) :
    TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ) (fun t ↦ (sumPosPart t : EReal)) v = ⊤ := by
  have hv_cases : (∃ i : Fin k, v i < 0) ∨ (∃ i : Fin k, 1 < v i) := by
    rw [Set.mem_Icc, not_and_or] at hv; rcases hv with h0 | h1
    · rw [Pi.le_def, not_forall] at h0; obtain ⟨i, hi⟩ := h0; exact Or.inl ⟨i, not_le.mp hi⟩
    · rw [Pi.le_def, not_forall] at h1; obtain ⟨i, hi⟩ := h1; exact Or.inr ⟨i, not_le.mp hi⟩
  refine ereal_eq_top_of_forall_coe_lt fun r ↦ ?_
  rcases hv_cases with ⟨i, hvi⟩ | ⟨i, hvi⟩
  · let M : ℝ := max 0 ((r + 1) / (-v i))
    have hmul : r + 1 ≤ M * (-v i) := (div_le_iff₀ (neg_pos.mpr hvi)).mp (le_max_right _ _)
    have hsub := TauCeti.sub_le_fenchelConjugate (dotProductBilin ℝ ℝ)
      (fun t : Fin k → ℝ ↦ (sumPosPart t : EReal)) (Pi.single i (-M)) v
    rw [dotProductBilin_apply_apply, single_dotProduct, sumPosPart_single,
      posPart_of_nonpos (neg_nonpos.mpr (le_max_left _ _)), EReal.coe_zero, sub_zero] at hsub
    exact (EReal.coe_lt_coe_iff.mpr (by linarith : r < -M * v i)).trans_le hsub
  · let M : ℝ := max 0 ((r + 1) / (v i - 1))
    have hmul : r + 1 ≤ M * (v i - 1) := (div_le_iff₀ (sub_pos.mpr hvi)).mp (le_max_right _ _)
    have hsub := TauCeti.sub_le_fenchelConjugate (dotProductBilin ℝ ℝ)
      (fun t : Fin k → ℝ ↦ (sumPosPart t : EReal)) (Pi.single i M) v
    rw [dotProductBilin_apply_apply, single_dotProduct, sumPosPart_single,
      posPart_of_nonneg (le_max_left _ _), ← EReal.coe_sub] at hsub
    exact (EReal.coe_lt_coe_iff.mpr (by linarith : r < M * v i - M)).trans_le hsub

/-- The Fenchel conjugate of `sumPosPart` with respect to `dotProductBilin ℝ ℝ` equals the
characteristic indicator `VariationalAnalysis.charIndicator (Set.Icc 0 1)`. -/
theorem fenchelConjugate_sumPosPart_eq_charIndicator {k : ℕ} (v : Fin k → ℝ) :
    TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ) (fun t ↦ (sumPosPart t : EReal)) v =
      VariationalAnalysis.charIndicator (Set.Icc (0 : Fin k → ℝ) 1) v := by
  by_cases hv : v ∈ Set.Icc (0 : Fin k → ℝ) 1
  · rw [fenchelConjugate_sumPosPart_of_mem hv, VariationalAnalysis.charIndicator_of_mem hv]
  · rw [fenchelConjugate_sumPosPart_of_notMem hv, VariationalAnalysis.charIndicator_of_notMem hv]

/-- Explicit piecewise formula (`0` on `[0, 1]^k`, `⊤` outside `[0, 1]^k`) for the Fenchel
conjugate of `sumPosPart` with respect to `dotProductBilin ℝ ℝ`. -/
theorem fenchelConjugate_sumPosPart {k : ℕ} (v : Fin k → ℝ) :
    TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ) (fun t ↦ (sumPosPart t : EReal)) v =
      if v ∈ Set.Icc (0 : Fin k → ℝ) 1 then (0 : EReal) else ⊤ := by
  split_ifs with hv
  · exact fenchelConjugate_sumPosPart_of_mem hv
  · exact fenchelConjugate_sumPosPart_of_notMem hv

/-- The effective domain `{v | f*(v) ≠ ⊤}` of the Fenchel conjugate of `sumPosPart` equals
`[0, 1]^k`. -/
theorem effectiveDomain_fenchelConjugate_sumPosPart (k : ℕ) :
    {v : Fin k → ℝ |
      TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ) (fun t ↦ (sumPosPart t : EReal)) v ≠ ⊤} =
      Set.Icc (0 : Fin k → ℝ) 1 := by
  simp_rw [fenchelConjugate_sumPosPart_eq_charIndicator,
    VariationalAnalysis.setOf_charIndicator_ne_top]

/-! ### Dual-norm unit-cube reformulation and perturbation recovery -/

/-- Dual-norm objective `r * ‖A^⊤ v‖_q + ∑ i, (1 - y (w_i^⊤ x + b_i)) v_i` on `[0, 1]^k`. -/
noncomputable def relaxedAdvDualObj {k n : ℕ} (q : ℝ≥0∞) (r y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (v : Fin k → ℝ) : ℝ :=
  r * ‖WithLp.toLp q ((relaxedAdvMatrix y w).transpose.mulVec v)‖ +
    ∑ i : Fin k, (1 - y * hyperplaneScore (w i) (b i) x) * v i

/-- Definitional unfolding of `relaxedAdvDualObj`. -/
theorem relaxedAdvDualObj_def {k n : ℕ} (q : ℝ≥0∞) (r y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (v : Fin k → ℝ) :
    relaxedAdvDualObj q r y x w b v =
      r * ‖WithLp.toLp q ((relaxedAdvMatrix y w).transpose.mulVec v)‖ +
        ∑ i : Fin k, (1 - y * hyperplaneScore (w i) (b i) x) * v i := by rfl

/-- `relaxedAdvDualObj q r y x w b` is continuous on `Fin k → ℝ` whenever `1 ≤ q`. -/
theorem continuous_relaxedAdvDualObj {k n : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)] (r y : ℝ)
    (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    Continuous (relaxedAdvDualObj q r y x w b) := by
  rw [funext (relaxedAdvDualObj_def q r y x w b)]
  have hmul : Continuous (fun v : Fin k → ℝ ↦ (relaxedAdvMatrix y w).transpose.mulVec v) := by
    refine continuous_pi fun l ↦ ?_; simp_rw [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hnorm : Continuous (fun u : Fin n → ℝ ↦ ‖WithLp.toLp q u‖) := by
    rw [funext fun u ↦ (lpSeminorm_apply q n u).symm]; exact continuous_seminorm (lpSeminorm q n)
  exact (continuous_const.mul (hnorm.comp hmul)).add
    (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i))

/-- Global attainment of `relaxedAdvObj` over any definite-seminorm uncertainty ball (`0 ≤ r`). -/
theorem exists_isGreatest_relaxedAdvObj_uncertaintySet {k n : ℕ}
    (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] {r : ℝ} (hr : 0 ≤ r)
    (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    ∃ δStar ∈ uncertaintySet N r,
      IsGreatest (relaxedAdvObj y x w b '' uncertaintySet N r) (relaxedAdvObj y x w b δStar) := by
  obtain ⟨δStar, hδ_mem, hδ_max⟩ := (isCompact_uncertaintySet N r).exists_isMaxOn
    (nonempty_uncertaintySet N hr) (continuous_relaxedAdvObj y x w b).continuousOn
  exact ⟨δStar, hδ_mem, ⟨⟨δStar, hδ_mem, rfl⟩, fun _ ⟨δ, hδ, h⟩ ↦ h ▸ isMaxOn_iff.mp hδ_max δ hδ⟩⟩

/-- Global attainment of `relaxedAdvObj` over `uncertaintySet (lpSeminorm p n) r` (`0 ≤ r`). -/
theorem exists_isGreatest_relaxedAdvObj {k n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℝ} (hr : 0 ≤ r)
    (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    ∃ δStar ∈ uncertaintySet (lpSeminorm p n) r,
      IsGreatest (relaxedAdvObj y x w b '' uncertaintySet (lpSeminorm p n) r)
        (relaxedAdvObj y x w b δStar) :=
  exists_isGreatest_relaxedAdvObj_uncertaintySet (lpSeminorm p n) hr y x w b

/-- Global attainment of `relaxedAdvDualObj q r y x w b` over `[0, 1]^k` whenever `1 ≤ q`. -/
theorem exists_isGreatest_relaxedAdvDualObj {k n : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)] (r y : ℝ)
    (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    ∃ vStar ∈ Set.Icc (0 : Fin k → ℝ) 1,
      IsGreatest (relaxedAdvDualObj q r y x w b '' Set.Icc 0 1)
        (relaxedAdvDualObj q r y x w b vStar) := by
  obtain ⟨vStar, hv_mem, hv_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) (continuous_relaxedAdvDualObj q r y x w b).continuousOn
  exact ⟨vStar, hv_mem, ⟨⟨vStar, hv_mem, rfl⟩, fun _ ⟨v, hv, h⟩ ↦ h ▸ isMaxOn_iff.mp hv_max v hv⟩⟩

private lemma dotProduct_relaxedAdvAffine {k n : ℕ} (y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (δ : Fin n → ℝ) (v : Fin k → ℝ) :
    dotProduct v ((relaxedAdvMatrix y w).mulVec δ + relaxedAdvVec y x w b) =
      dotProduct ((relaxedAdvMatrix y w).transpose.mulVec v) δ +
        ∑ i : Fin k, (1 - y * hyperplaneScore (w i) (b i) x) * v i := by
  rw [dotProduct_add, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  congr 1; rw [dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v i) _

private lemma relaxedAdvObj_le_sSup_dual {k n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [p.HolderConjugate q] {r : ℝ} (hr : 0 ≤ r) (y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) {δ : Fin n → ℝ}
    (hδ : δ ∈ uncertaintySet (lpSeminorm p n) r)
    {vStar : Fin k → ℝ} (hv_max : IsMaxOn (relaxedAdvDualObj q r y x w b) (Set.Icc 0 1) vStar) :
    relaxedAdvObj y x w b δ ≤ relaxedAdvDualObj q r y x w b vStar := by
  obtain ⟨⟨v, hv_mem, hv_eq⟩, _⟩ := isGreatest_dotProduct_unitCube_sumPosPart
    ((relaxedAdvMatrix y w).mulVec δ + relaxedAdvVec y x w b); dsimp only at hv_eq
  have hlin := (isGreatest_dotProduct_lpUncertaintySet p q hr
    ((relaxedAdvMatrix y w).transpose.mulVec v)).2 ⟨δ, hδ, rfl⟩; dsimp only at hlin
  have hle : relaxedAdvObj y x w b δ ≤ relaxedAdvDualObj q r y x w b v := by
    rw [relaxedAdvObj_eq_sumPosPart, ← hv_eq, dotProduct_relaxedAdvAffine, relaxedAdvDualObj_def]
    linarith
  exact hle.trans (isMaxOn_iff.mp hv_max v hv_mem)

/-- Exact recovery of an optimal perturbation `δ*` of `relaxedAdvObj` over the $\ell_p$ uncertainty
ball from any maximizer `v*` of `relaxedAdvDualObj` on `[0, 1]^k` and any maximizer `δ*` of the
linear form `δ ↦ (A^⊤ v*)^⊤ δ` on the $\ell_p$ ball. -/
theorem isMaxOn_relaxedAdvObj_of_isMaxOn_dual_and_linear {k n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [p.HolderConjugate q] {r : ℝ} (hr : 0 ≤ r) (y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) {vStar : Fin k → ℝ}
    (hv_mem : vStar ∈ Set.Icc (0 : Fin k → ℝ) 1)
    (hv_max : IsMaxOn (relaxedAdvDualObj q r y x w b) (Set.Icc 0 1) vStar)
    {δStar : Fin n → ℝ} (hδ_mem : δStar ∈ uncertaintySet (lpSeminorm p n) r)
    (hδ_lin : IsMaxOn (fun δ ↦ dotProduct ((relaxedAdvMatrix y w).transpose.mulVec vStar) δ)
      (uncertaintySet (lpSeminorm p n) r) δStar) :
    IsMaxOn (relaxedAdvObj y x w b) (uncertaintySet (lpSeminorm p n) r) δStar ∧
      relaxedAdvObj y x w b δStar = relaxedAdvDualObj q r y x w b vStar := by
  obtain ⟨⟨δ₀, hδ₀_mem, hδ₀_eq⟩, hδ_ub⟩ :=
    isGreatest_dotProduct_lpUncertaintySet p q hr ((relaxedAdvMatrix y w).transpose.mulVec vStar)
  dsimp only at hδ₀_eq
  have hlin_eq : dotProduct ((relaxedAdvMatrix y w).transpose.mulVec vStar) δStar =
      r * ‖WithLp.toLp q ((relaxedAdvMatrix y w).transpose.mulVec vStar)‖ :=
    le_antisymm (hδ_ub ⟨δStar, hδ_mem, rfl⟩) (hδ₀_eq ▸ isMaxOn_iff.mp hδ_lin δ₀ hδ₀_mem)
  have hdual_le : relaxedAdvDualObj q r y x w b vStar ≤ relaxedAdvObj y x w b δStar := by
    rw [relaxedAdvDualObj_def, ← hlin_eq, ← dotProduct_relaxedAdvAffine,
      relaxedAdvObj_eq_sumPosPart]
    exact dotProduct_le_sumPosPart_of_mem_unitCube hv_mem _
  have heq : relaxedAdvObj y x w b δStar = relaxedAdvDualObj q r y x w b vStar :=
    le_antisymm (relaxedAdvObj_le_sSup_dual p q hr y x w b hδ_mem hv_max) hdual_le
  exact ⟨isMaxOn_iff.mpr fun δ hδ ↦
    (relaxedAdvObj_le_sSup_dual p q hr y x w b hδ hv_max).trans_eq heq.symm, heq⟩

/-- A real number `V` is the greatest value of `relaxedAdvObj` over the $\ell_p$ uncertainty ball
if and only if `V` is the greatest value of `relaxedAdvDualObj` over `[0, 1]^k`. -/
theorem isGreatest_relaxedAdvObj_iff_isGreatest_relaxedAdvDualObj {k n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [p.HolderConjugate q] {r : ℝ} (hr : 0 ≤ r) (y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (V : ℝ) :
    IsGreatest (relaxedAdvObj y x w b '' uncertaintySet (lpSeminorm p n) r) V ↔
      IsGreatest (relaxedAdvDualObj q r y x w b '' Set.Icc 0 1) V := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  obtain ⟨vStar, hv_mem, hv_great⟩ := exists_isGreatest_relaxedAdvDualObj q r y x w b
  obtain ⟨⟨δStar, hδ_mem, hδ_eq⟩, hδ_ub⟩ :=
    isGreatest_dotProduct_lpUncertaintySet p q hr ((relaxedAdvMatrix y w).transpose.mulVec vStar)
  obtain ⟨hδ_max, hval_eq⟩ := isMaxOn_relaxedAdvObj_of_isMaxOn_dual_and_linear p q hr y x w b
    hv_mem (isMaxOn_iff.mpr fun v hv ↦ hv_great.2 ⟨v, hv, rfl⟩) hδ_mem
    (isMaxOn_iff.mpr fun δ hδ ↦ (hδ_ub ⟨δ, hδ, rfl⟩).trans_eq hδ_eq.symm)
  have hprimal_great : IsGreatest (relaxedAdvObj y x w b '' uncertaintySet (lpSeminorm p n) r)
      (relaxedAdvDualObj q r y x w b vStar) :=
    ⟨⟨δStar, hδ_mem, hval_eq⟩, fun _ ⟨δ, hδ, h⟩ ↦ h ▸ hval_eq ▸ isMaxOn_iff.mp hδ_max δ hδ⟩
  exact ⟨fun h ↦ h.unique hprimal_great ▸ hv_great, fun h ↦ h.unique hv_great ▸ hprimal_great⟩

/-- Equality of optimal values between the relaxed adversarial problem over the $\ell_p$
uncertainty ball (`0 ≤ r`) and the dual-norm problem over `[0, 1]^k` for conjugate `(p, q)`. -/
theorem sSup_relaxedAdvObj_eq_sSup_relaxedAdvDualObj {k n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [p.HolderConjugate q] {r : ℝ} (hr : 0 ≤ r) (y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    sSup (relaxedAdvObj y x w b '' uncertaintySet (lpSeminorm p n) r) =
      sSup (relaxedAdvDualObj q r y x w b '' Set.Icc 0 1) := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  obtain ⟨vStar, _, hv_great⟩ := exists_isGreatest_relaxedAdvDualObj q r y x w b
  rw [((isGreatest_relaxedAdvObj_iff_isGreatest_relaxedAdvDualObj p q hr y x w b _).mpr
    hv_great).csSup_eq, hv_great.csSup_eq]

/-! ### Mixed-integer linear formulation for $\ell_\infty$ uncertainty -/

/-- Coordinatewise big-$M$ constant `M_l = ∑ i, |w i l|` for the $\ell_\infty$ mixed-integer
reformulation of the relaxed adversarial problem. -/
def relaxedAdvInfBigM {k n : ℕ} (w : Fin k → Fin n → ℝ) (l : Fin n) : ℝ := ∑ i : Fin k, |w i l|

/-- Definitional unfolding of `relaxedAdvInfBigM`. -/
theorem relaxedAdvInfBigM_def {k n : ℕ} (w : Fin k → Fin n → ℝ) (l : Fin n) :
    relaxedAdvInfBigM w l = ∑ i : Fin k, |w i l| := by rfl

/-- `relaxedAdvInfBigM w l` is nonnegative for every feature index `l`. -/
theorem relaxedAdvInfBigM_nonneg {k n : ℕ} (w : Fin k → Fin n → ℝ) (l : Fin n) :
    0 ≤ relaxedAdvInfBigM w l := Finset.sum_nonneg fun i _ ↦ abs_nonneg (w i l)

/-- For every `v ∈ [0, 1]^k` and `l : Fin n`, `|∑ i, w i l * v i| ≤ relaxedAdvInfBigM w l`. -/
theorem abs_sum_mul_le_relaxedAdvInfBigM {k n : ℕ} (w : Fin k → Fin n → ℝ)
    {v : Fin k → ℝ} (hv : v ∈ Set.Icc (0 : Fin k → ℝ) 1) (l : Fin n) :
    |∑ i : Fin k, w i l * v i| ≤ relaxedAdvInfBigM w l := by
  rw [relaxedAdvInfBigM_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hv.1 i)]
  exact (mul_le_mul_of_nonneg_left (hv.2 i) (abs_nonneg (w i l))).trans_eq (mul_one _)

/-- Feasibility predicate for the mixed-integer linear reformulation of the relaxed adversarial
problem under $\ell_\infty$ uncertainty. -/
def IsRelaxedAdvInfMipFeasible {k n : ℕ} (w : Fin k → Fin n → ℝ) (v : Fin k → ℝ)
    (ν : Fin n → ℝ) (τ : Fin n → ℝ) : Prop :=
  v ∈ Set.Icc 0 1 ∧ (∀ l, 0 ≤ ν l) ∧ (∀ l, τ l = 0 ∨ τ l = 1) ∧
    (∀ l, ν l = (-1 + 2 * τ l) * ∑ i, w i l * v i) ∧
    (∀ l, ∑ i, w i l * v i ≤ relaxedAdvInfBigM w l * τ l) ∧
    (∀ l, -relaxedAdvInfBigM w l * (1 - τ l) ≤ ∑ i, w i l * v i)

/-- Definitional unfolding of `IsRelaxedAdvInfMipFeasible`. -/
theorem isRelaxedAdvInfMipFeasible_def {k n : ℕ} (w : Fin k → Fin n → ℝ) (v : Fin k → ℝ)
    (ν : Fin n → ℝ) (τ : Fin n → ℝ) :
    IsRelaxedAdvInfMipFeasible w v ν τ =
      (v ∈ Set.Icc 0 1 ∧ (∀ l, 0 ≤ ν l) ∧ (∀ l, τ l = 0 ∨ τ l = 1) ∧
        (∀ l, ν l = (-1 + 2 * τ l) * ∑ i, w i l * v i) ∧
        (∀ l, ∑ i, w i l * v i ≤ relaxedAdvInfBigM w l * τ l) ∧
        (∀ l, -relaxedAdvInfBigM w l * (1 - τ l) ≤ ∑ i, w i l * v i)) := by rfl

/-- Equivalence characterization for `IsRelaxedAdvInfMipFeasible`. -/
@[simp, grind =]
theorem isRelaxedAdvInfMipFeasible_iff {k n : ℕ} {w : Fin k → Fin n → ℝ} {v : Fin k → ℝ}
    {ν : Fin n → ℝ} {τ : Fin n → ℝ} :
    IsRelaxedAdvInfMipFeasible w v ν τ ↔
      v ∈ Set.Icc 0 1 ∧ (∀ l, 0 ≤ ν l) ∧ (∀ l, τ l = 0 ∨ τ l = 1) ∧
        (∀ l, ν l = (-1 + 2 * τ l) * ∑ i, w i l * v i) ∧
        (∀ l, ∑ i, w i l * v i ≤ relaxedAdvInfBigM w l * τ l) ∧
        (∀ l, -relaxedAdvInfBigM w l * (1 - τ l) ≤ ∑ i, w i l * v i) := by rfl

/-- Objective function `r * ∑ l, ν l + ∑ i, (1 - y (w_i^⊤ x + b_i)) v_i` of the $\ell_\infty$
mixed-integer reformulation. -/
def relaxedAdvInfMipObj {k n : ℕ} (r y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (v : Fin k → ℝ) (ν : Fin n → ℝ) : ℝ :=
  r * ∑ l : Fin n, ν l + ∑ i : Fin k, (1 - y * hyperplaneScore (w i) (b i) x) * v i

/-- Definitional unfolding of `relaxedAdvInfMipObj`. -/
theorem relaxedAdvInfMipObj_def {k n : ℕ} (r y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (v : Fin k → ℝ) (ν : Fin n → ℝ) :
    relaxedAdvInfMipObj r y x w b v ν =
      r * ∑ l : Fin n, ν l + ∑ i : Fin k, (1 - y * hyperplaneScore (w i) (b i) x) * v i := by rfl

/-- Closed-form extremal perturbation `δ*_l = r` if `∑ i, -y * w i l * v*_i ≥ 0` else `-r`
for the $\ell_\infty$ relaxed adversarial problem. -/
noncomputable def relaxedAdvInfOptDelta {k n : ℕ} (r y : ℝ) (w : Fin k → Fin n → ℝ)
    (vStar : Fin k → ℝ) : Fin n → ℝ :=
  fun l ↦ if 0 ≤ ∑ i : Fin k, -y * w i l * vStar i then r else -r

/-- Definitional unfolding of `relaxedAdvInfOptDelta`. -/
theorem relaxedAdvInfOptDelta_def {k n : ℕ} (r y : ℝ) (w : Fin k → Fin n → ℝ)
    (vStar : Fin k → ℝ) :
    relaxedAdvInfOptDelta r y w vStar =
      fun l ↦ if 0 ≤ ∑ i : Fin k, -y * w i l * vStar i then r else -r := by rfl

/-- Coordinatewise evaluation of `relaxedAdvInfOptDelta`. -/
@[simp, grind =]
theorem relaxedAdvInfOptDelta_apply {k n : ℕ} (r y : ℝ) (w : Fin k → Fin n → ℝ)
    (vStar : Fin k → ℝ) (l : Fin n) :
    relaxedAdvInfOptDelta r y w vStar l =
      if 0 ≤ ∑ i : Fin k, -y * w i l * vStar i then r else -r := by rfl

private lemma abs_transpose_mulVec_eq_abs_sum {k n : ℕ} {y : ℝ} (hy : IsBinaryLabel y)
    (w : Fin k → Fin n → ℝ) (v : Fin k → ℝ) (l : Fin n) :
    |(relaxedAdvMatrix y w).transpose.mulVec v l| = |∑ i : Fin k, w i l * v i| := by
  rw [transpose_mulVec_relaxedAdvMatrix]
  have hfactor : (∑ i : Fin k, -y * w i l * v i) = -y * ∑ i : Fin k, w i l * v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfactor, abs_mul, abs_neg, hy.abs_eq_one, one_mul]

/-- Under `IsBinaryLabel y`, `relaxedAdvDualObj 1 r y x w b v` simplifies by dropping `-y` inside
the $\ell_1$ absolute-value sum `∑ l, |∑ i, w i l * v i|`. -/
theorem relaxedAdvDualObj_one_eq {k n : ℕ} (r : ℝ) {y : ℝ} (hy : IsBinaryLabel y)
    (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (v : Fin k → ℝ) :
    relaxedAdvDualObj 1 r y x w b v =
      r * ∑ l : Fin n, |∑ i : Fin k, w i l * v i| +
        ∑ i : Fin k, (1 - y * hyperplaneScore (w i) (b i) x) * v i := by
  rw [relaxedAdvDualObj_def, PiLp.norm_eq_of_L1]; congr 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PiLp.toLp_apply, Real.norm_eq_abs, abs_transpose_mulVec_eq_abs_sum hy w v l]

/-- Every feasible solution `(v, ν, τ)` of `IsRelaxedAdvInfMipFeasible` satisfies
`ν l = |∑ i, w i l * v i|` at every coordinate `l`. -/
theorem IsRelaxedAdvInfMipFeasible.nu_eq_abs_sum {k n : ℕ} {w : Fin k → Fin n → ℝ}
    {v : Fin k → ℝ} {ν : Fin n → ℝ} {τ : Fin n → ℝ}
    (hfeas : IsRelaxedAdvInfMipFeasible w v ν τ) (l : Fin n) :
    ν l = |∑ i : Fin k, w i l * v i| := by
  obtain ⟨_, _, hτ, hν, hM1, hM2⟩ := hfeas
  rcases hτ l with hτ0 | hτ1
  · rw [hν l, hτ0, abs_of_nonpos (by simpa [hτ0] using hM1 l)]; ring
  · rw [hν l, hτ1, abs_of_nonneg (by simpa [hτ1] using hM2 l)]; ring

/-- Every `v ∈ [0, 1]^k` extends to a feasible triple `(v, ν, τ)` satisfying
`IsRelaxedAdvInfMipFeasible w v ν τ`. -/
theorem exists_isRelaxedAdvInfMipFeasible_of_mem_unitCube {k n : ℕ} (w : Fin k → Fin n → ℝ)
    {v : Fin k → ℝ} (hv : v ∈ Set.Icc (0 : Fin k → ℝ) 1) :
    ∃ (ν : Fin n → ℝ) (τ : Fin n → ℝ), IsRelaxedAdvInfMipFeasible w v ν τ := by
  let s : Fin n → ℝ := fun l ↦ ∑ i : Fin k, w i l * v i
  refine ⟨fun l ↦ |s l|, fun l ↦ if 0 ≤ s l then 1 else 0, hv, fun l ↦ abs_nonneg (s l),
    fun l ↦ by dsimp only; split_ifs <;> simp, fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩
  · dsimp [s]; split_ifs with hsl
    · rw [abs_of_nonneg hsl]; ring
    · rw [abs_of_neg (not_le.mp hsl)]; ring
  · dsimp [s]; split_ifs with hsl
    · simpa using (le_abs_self (s l)).trans (abs_sum_mul_le_relaxedAdvInfBigM w hv l)
    · simpa using (not_le.mp hsl).le
  · dsimp [s]; split_ifs with hsl
    · simpa using hsl
    · linarith [abs_sum_mul_le_relaxedAdvInfBigM w hv l, neg_abs_le (s l)]

/-- On any feasible `(v, ν, τ)` of `IsRelaxedAdvInfMipFeasible` and binary label `y`,
`relaxedAdvInfMipObj` agrees with `relaxedAdvDualObj 1`. -/
theorem IsRelaxedAdvInfMipFeasible.relaxedAdvInfMipObj_eq_dual {k n : ℕ} (r : ℝ)
    {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ) {w : Fin k → Fin n → ℝ}
    (b : Fin k → ℝ) {v : Fin k → ℝ} {ν : Fin n → ℝ} {τ : Fin n → ℝ}
    (hfeas : IsRelaxedAdvInfMipFeasible w v ν τ) :
    relaxedAdvInfMipObj r y x w b v ν = relaxedAdvDualObj 1 r y x w b v := by
  rw [relaxedAdvInfMipObj_def, relaxedAdvDualObj_one_eq r hy x w b v]; congr 2
  exact Finset.sum_congr rfl fun l _ ↦ hfeas.nu_eq_abs_sum l

/-- Under `IsBinaryLabel y`, the feasible objective value set of the $\ell_\infty$ mixed-integer
program coincides identically with `relaxedAdvDualObj 1 r y x w b '' Set.Icc 0 1`. -/
theorem relaxedAdvInfMipObj_image_eq_dual {k n : ℕ} (r : ℝ) {y : ℝ} (hy : IsBinaryLabel y)
    (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    (fun p : (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      relaxedAdvInfMipObj r y x w b p.1 p.2.1) ''
        {p | IsRelaxedAdvInfMipFeasible w p.1 p.2.1 p.2.2} =
      relaxedAdvDualObj 1 r y x w b '' Set.Icc 0 1 := by
  ext val; constructor
  · rintro ⟨⟨v, ν, τ⟩, hfeas, rfl⟩
    exact ⟨v, hfeas.1, (hfeas.relaxedAdvInfMipObj_eq_dual r hy x b).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨ν, τ, hfeas⟩ := exists_isRelaxedAdvInfMipFeasible_of_mem_unitCube w hv
    exact ⟨⟨v, ν, τ⟩, hfeas, hfeas.relaxedAdvInfMipObj_eq_dual r hy x b⟩

/-- Global attainment of the $\ell_\infty$ mixed-integer reformulation for binary label `y`. -/
theorem exists_isGreatest_relaxedAdvInfMip {k n : ℕ} (r : ℝ) {y : ℝ} (hy : IsBinaryLabel y)
    (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    ∃ p : (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
      IsRelaxedAdvInfMipFeasible w p.1 p.2.1 p.2.2 ∧
        IsGreatest ((fun q : (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
          relaxedAdvInfMipObj r y x w b q.1 q.2.1) ''
            {q | IsRelaxedAdvInfMipFeasible w q.1 q.2.1 q.2.2})
          (relaxedAdvInfMipObj r y x w b p.1 p.2.1) := by
  obtain ⟨vStar, hv_mem, hv_great⟩ := exists_isGreatest_relaxedAdvDualObj 1 r y x w b
  obtain ⟨νStar, τStar, hfeas⟩ := exists_isRelaxedAdvInfMipFeasible_of_mem_unitCube w hv_mem
  refine ⟨⟨vStar, νStar, τStar⟩, hfeas, ?_⟩
  rwa [relaxedAdvInfMipObj_image_eq_dual r hy x w b, hfeas.relaxedAdvInfMipObj_eq_dual r hy x b]

/-- Equivalence of greatest values between the $\ell_\infty$ relaxed adversarial problem and its
mixed-integer linear reformulation for `0 ≤ r` and `IsBinaryLabel y`. -/
theorem isGreatest_relaxedAdvObj_top_iff_infMip {k n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    (V : ℝ) :
    IsGreatest (relaxedAdvObj y x w b '' uncertaintySet (lpSeminorm ∞ n) r) V ↔
      IsGreatest ((fun p : (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        relaxedAdvInfMipObj r y x w b p.1 p.2.1) ''
          {p | IsRelaxedAdvInfMipFeasible w p.1 p.2.1 p.2.2}) V := by
  rw [relaxedAdvInfMipObj_image_eq_dual r hy x w b]
  exact isGreatest_relaxedAdvObj_iff_isGreatest_relaxedAdvDualObj ∞ 1 hr y x w b V

/-- Equality of optimal values between the $\ell_\infty$ relaxed adversarial problem and its
mixed-integer linear reformulation for `0 ≤ r` and `IsBinaryLabel y`. -/
theorem sSup_relaxedAdvObj_top_eq_sSup_relaxedAdvInfMip {k n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    sSup (relaxedAdvObj y x w b '' uncertaintySet (lpSeminorm ∞ n) r) =
      sSup ((fun p : (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        relaxedAdvInfMipObj r y x w b p.1 p.2.1) ''
          {p | IsRelaxedAdvInfMipFeasible w p.1 p.2.1 p.2.2}) := by
  rw [relaxedAdvInfMipObj_image_eq_dual r hy x w b]
  exact sSup_relaxedAdvObj_eq_sSup_relaxedAdvDualObj ∞ 1 hr y x w b

/-- For `0 ≤ r`, `relaxedAdvInfOptDelta r y w vStar` lies in `uncertaintySet (lpSeminorm ∞ n) r`. -/
theorem relaxedAdvInfOptDelta_mem_uncertaintySet {k n : ℕ} {r : ℝ} (hr : 0 ≤ r) (y : ℝ)
    (w : Fin k → Fin n → ℝ) (vStar : Fin k → ℝ) :
    relaxedAdvInfOptDelta r y w vStar ∈ uncertaintySet (lpSeminorm ∞ n) r := by
  rw [mem_uncertaintySet, lpSeminorm_top_apply]
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun l ↦ ?_
  rw [relaxedAdvInfOptDelta_apply, Real.norm_eq_abs]; split_ifs <;> simp [abs_of_nonneg hr]

/-- For `0 ≤ r`, `relaxedAdvInfOptDelta r y w vStar` maximizes the linear form
`δ ↦ dotProduct ((relaxedAdvMatrix y w).transpose.mulVec vStar) δ` over the $\ell_\infty$ ball. -/
theorem isMaxOn_dotProduct_relaxedAdvInfOptDelta {k n : ℕ} {r : ℝ} (hr : 0 ≤ r) (y : ℝ)
    (w : Fin k → Fin n → ℝ) (vStar : Fin k → ℝ) :
    IsMaxOn (fun δ ↦ dotProduct ((relaxedAdvMatrix y w).transpose.mulVec vStar) δ)
      (uncertaintySet (lpSeminorm ∞ n) r) (relaxedAdvInfOptDelta r y w vStar) := by
  rw [isMaxOn_iff]
  let u := (relaxedAdvMatrix y w).transpose.mulVec vStar
  have hval : dotProduct u (relaxedAdvInfOptDelta r y w vStar) = r * ‖WithLp.toLp 1 u‖ := by
    rw [dotProduct, PiLp.norm_eq_of_L1, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [PiLp.toLp_apply, Real.norm_eq_abs, relaxedAdvInfOptDelta_apply,
      ← transpose_mulVec_relaxedAdvMatrix y w vStar l]
    change u l * (if 0 ≤ u l then r else -r) = r * |u l|
    split_ifs with h0
    · rw [abs_of_nonneg h0, mul_comm]
    · rw [abs_of_neg (not_le.mp h0)]; ring
  intro δ hδ
  change dotProduct u δ ≤ dotProduct u (relaxedAdvInfOptDelta r y w vStar)
  rw [hval]; exact (isGreatest_dotProduct_lpUncertaintySet ∞ 1 hr u).2 ⟨δ, hδ, rfl⟩

/-- Any optimal solution `(v*, ν*, τ*)` of the $\ell_\infty$ mixed-integer program yields via
`relaxedAdvInfOptDelta r y w v*` a feasible global maximizer of `relaxedAdvObj` over the
$\ell_\infty$ uncertainty ball with the exact same objective value. -/
theorem isMaxOn_relaxedAdvObj_top_relaxedAdvInfOptDelta {k n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    {vStar : Fin k → ℝ} {νStar : Fin n → ℝ} {τStar : Fin n → ℝ}
    (hfeas : IsRelaxedAdvInfMipFeasible w vStar νStar τStar)
    (hopt : IsMaxOn (fun p : (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      relaxedAdvInfMipObj r y x w b p.1 p.2.1)
        {p | IsRelaxedAdvInfMipFeasible w p.1 p.2.1 p.2.2} (vStar, νStar, τStar)) :
    relaxedAdvInfOptDelta r y w vStar ∈ uncertaintySet (lpSeminorm ∞ n) r ∧
      IsMaxOn (relaxedAdvObj y x w b) (uncertaintySet (lpSeminorm ∞ n) r)
        (relaxedAdvInfOptDelta r y w vStar) ∧
      relaxedAdvObj y x w b (relaxedAdvInfOptDelta r y w vStar) =
        relaxedAdvInfMipObj r y x w b vStar νStar := by
  have hv_max : IsMaxOn (relaxedAdvDualObj 1 r y x w b) (Set.Icc 0 1) vStar := by
    rw [isMaxOn_iff]; intro v hv
    obtain ⟨ν, τ, hfeas_v⟩ := exists_isRelaxedAdvInfMipFeasible_of_mem_unitCube w hv
    have hle : relaxedAdvInfMipObj r y x w b v ν ≤ relaxedAdvInfMipObj r y x w b vStar νStar :=
      isMaxOn_iff.mp hopt (v, ν, τ) hfeas_v
    rwa [hfeas_v.relaxedAdvInfMipObj_eq_dual r hy x b,
      hfeas.relaxedAdvInfMipObj_eq_dual r hy x b] at hle
  have hmem := relaxedAdvInfOptDelta_mem_uncertaintySet hr y w vStar
  obtain ⟨hmax, heq⟩ := isMaxOn_relaxedAdvObj_of_isMaxOn_dual_and_linear ∞ 1 hr y x w b hfeas.1
    hv_max hmem (isMaxOn_dotProduct_relaxedAdvInfOptDelta hr y w vStar)
  exact ⟨hmem, hmax, heq.trans (hfeas.relaxedAdvInfMipObj_eq_dual r hy x b).symm⟩

/-! ### Mixed-integer formulation for $\ell_1$ uncertainty -/

/-- Coordinatewise big-$M$ constant `M_l = 2 * ∑ i, |w i l|` for the $\ell_1$ mixed-integer
reformulation of the relaxed adversarial problem. -/
def relaxedAdvL1BigM {k n : ℕ} (w : Fin k → Fin n → ℝ) (l : Fin n) : ℝ := 2 * ∑ i : Fin k, |w i l|

/-- Definitional unfolding of `relaxedAdvL1BigM`. -/
theorem relaxedAdvL1BigM_def {k n : ℕ} (w : Fin k → Fin n → ℝ) (l : Fin n) :
    relaxedAdvL1BigM w l = 2 * ∑ i : Fin k, |w i l| := by rfl

/-- Relation `relaxedAdvL1BigM w l = 2 * relaxedAdvInfBigM w l`. -/
theorem relaxedAdvL1BigM_eq_two_mul {k n : ℕ} (w : Fin k → Fin n → ℝ) (l : Fin n) :
    relaxedAdvL1BigM w l = 2 * relaxedAdvInfBigM w l := by rfl

/-- `relaxedAdvL1BigM w l` is nonnegative for every feature index `l`. -/
theorem relaxedAdvL1BigM_nonneg {k n : ℕ} (w : Fin k → Fin n → ℝ) (l : Fin n) :
    0 ≤ relaxedAdvL1BigM w l := mul_nonneg zero_le_two (relaxedAdvInfBigM_nonneg w l)

/-- Feasibility predicate for the mixed-integer reformulation of the relaxed adversarial problem
under $\ell_1$ uncertainty. -/
def IsRelaxedAdvL1MipFeasible {k n : ℕ} (w : Fin k → Fin n → ℝ) (v : Fin k → ℝ)
    (ν : Fin n → ℝ) (μ : Fin n → ℝ) (τ : Fin n → ℝ) : Prop :=
  v ∈ Set.Icc 0 1 ∧ (∀ l, μ l = 0 ∨ μ l = 1) ∧ (∀ l, τ l = 0 ∨ τ l = 1) ∧
    ∑ l : Fin n, μ l = 1 ∧
    (∀ l, ν l + ∑ i, w i l * v i ≤ relaxedAdvL1BigM w l * τ l) ∧
    (∀ l, ν l - ∑ i, w i l * v i ≤ relaxedAdvL1BigM w l * (1 - τ l))

/-- Definitional unfolding of `IsRelaxedAdvL1MipFeasible`. -/
theorem isRelaxedAdvL1MipFeasible_def {k n : ℕ} (w : Fin k → Fin n → ℝ) (v : Fin k → ℝ)
    (ν : Fin n → ℝ) (μ : Fin n → ℝ) (τ : Fin n → ℝ) :
    IsRelaxedAdvL1MipFeasible w v ν μ τ =
      (v ∈ Set.Icc 0 1 ∧ (∀ l, μ l = 0 ∨ μ l = 1) ∧ (∀ l, τ l = 0 ∨ τ l = 1) ∧
        ∑ l : Fin n, μ l = 1 ∧
        (∀ l, ν l + ∑ i, w i l * v i ≤ relaxedAdvL1BigM w l * τ l) ∧
        (∀ l, ν l - ∑ i, w i l * v i ≤ relaxedAdvL1BigM w l * (1 - τ l))) := by rfl

/-- Equivalence characterization for `IsRelaxedAdvL1MipFeasible`. -/
@[simp, grind =]
theorem isRelaxedAdvL1MipFeasible_iff {k n : ℕ} {w : Fin k → Fin n → ℝ} {v : Fin k → ℝ}
    {ν : Fin n → ℝ} {μ : Fin n → ℝ} {τ : Fin n → ℝ} :
    IsRelaxedAdvL1MipFeasible w v ν μ τ ↔
      v ∈ Set.Icc 0 1 ∧ (∀ l, μ l = 0 ∨ μ l = 1) ∧ (∀ l, τ l = 0 ∨ τ l = 1) ∧
        ∑ l : Fin n, μ l = 1 ∧
        (∀ l, ν l + ∑ i, w i l * v i ≤ relaxedAdvL1BigM w l * τ l) ∧
        (∀ l, ν l - ∑ i, w i l * v i ≤ relaxedAdvL1BigM w l * (1 - τ l)) := by rfl

/-- Objective function `r * ∑ l, μ l * ν l + ∑ i, (1 - y (w_i^⊤ x + b_i)) v_i` of the $\ell_1$
mixed-integer reformulation. -/
def relaxedAdvL1MipObj {k n : ℕ} (r y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (v : Fin k → ℝ) (ν : Fin n → ℝ) (μ : Fin n → ℝ) : ℝ :=
  r * ∑ l : Fin n, μ l * ν l + ∑ i : Fin k, (1 - y * hyperplaneScore (w i) (b i) x) * v i

/-- Definitional unfolding of `relaxedAdvL1MipObj`. -/
theorem relaxedAdvL1MipObj_def {k n : ℕ} (r y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (v : Fin k → ℝ) (ν : Fin n → ℝ) (μ : Fin n → ℝ) :
    relaxedAdvL1MipObj r y x w b v ν μ =
      r * ∑ l : Fin n, μ l * ν l +
        ∑ i : Fin k, (1 - y * hyperplaneScore (w i) (b i) x) * v i := by rfl

/-- Closed-form extremal coordinate perturbation `δ*_{l*} = sgn(∑ i, -y * w i l* * v*_i) * r` and
`0` elsewhere for the $\ell_1$ relaxed adversarial problem. -/
noncomputable def relaxedAdvL1OptDelta {k n : ℕ} (r y : ℝ) (w : Fin k → Fin n → ℝ)
    (vStar : Fin k → ℝ) (lStar : Fin n) : Fin n → ℝ :=
  fun l ↦ if l = lStar then binarySign (∑ i : Fin k, -y * w i lStar * vStar i) * r else 0

/-- Definitional unfolding of `relaxedAdvL1OptDelta`. -/
theorem relaxedAdvL1OptDelta_def {k n : ℕ} (r y : ℝ) (w : Fin k → Fin n → ℝ)
    (vStar : Fin k → ℝ) (lStar : Fin n) :
    relaxedAdvL1OptDelta r y w vStar lStar =
      fun l ↦ if l = lStar then binarySign (∑ i : Fin k, -y * w i lStar * vStar i) * r else 0 := by
  rfl

/-- Coordinatewise evaluation of `relaxedAdvL1OptDelta`. -/
@[simp, grind =]
theorem relaxedAdvL1OptDelta_apply {k n : ℕ} (r y : ℝ) (w : Fin k → Fin n → ℝ)
    (vStar : Fin k → ℝ) (lStar l : Fin n) :
    relaxedAdvL1OptDelta r y w vStar lStar l =
      if l = lStar then binarySign (∑ i : Fin k, -y * w i lStar * vStar i) * r else 0 := by rfl

private lemma norm_transpose_mulVec_eq_sup_abs_sum {k n : ℕ} [NeZero n] {y : ℝ}
    (hy : IsBinaryLabel y) (w : Fin k → Fin n → ℝ) (v : Fin k → ℝ) :
    ‖WithLp.toLp ∞ ((relaxedAdvMatrix y w).transpose.mulVec v)‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun l : Fin n ↦ |∑ i : Fin k, w i l * v i|) := by
  rw [PiLp.norm_toLp]
  let S := Finset.univ.sup' Finset.univ_nonempty (fun l : Fin n ↦ |∑ i : Fin k, w i l * v i|)
  have hS_nn : 0 ≤ S := (abs_nonneg _).trans
    (Finset.le_sup' (fun l : Fin n ↦ |∑ i : Fin k, w i l * v i|) (Finset.mem_univ 0))
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hS_nn).mpr fun l ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_transpose_mulVec_eq_abs_sum hy w v l]
    exact Finset.le_sup' (fun m : Fin n ↦ |∑ i : Fin k, w i m * v i|) (Finset.mem_univ l)
  · refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun l _ ↦ ?_
    rw [← abs_transpose_mulVec_eq_abs_sum hy w v l, ← Real.norm_eq_abs]
    exact norm_le_pi_norm ((relaxedAdvMatrix y w).transpose.mulVec v) l

/-- Under `[NeZero n]` and `IsBinaryLabel y`, `relaxedAdvDualObj ∞ r y x w b v` simplifies to
`r * max_l |∑ i, w i l * v i| + ∑ i, (1 - y (w_i^⊤ x + b_i)) v_i`. -/
theorem relaxedAdvDualObj_top_eq {k n : ℕ} [NeZero n] (r : ℝ) {y : ℝ} (hy : IsBinaryLabel y)
    (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (v : Fin k → ℝ) :
    relaxedAdvDualObj ∞ r y x w b v =
      r * Finset.univ.sup' Finset.univ_nonempty (fun l : Fin n ↦ |∑ i : Fin k, w i l * v i|) +
        ∑ i : Fin k, (1 - y * hyperplaneScore (w i) (b i) x) * v i := by
  rw [relaxedAdvDualObj_def, norm_transpose_mulVec_eq_sup_abs_sum hy w v]

/-- Every feasible tuple `(v, ν, μ, τ)` of `IsRelaxedAdvL1MipFeasible` satisfies
`ν l ≤ |∑ i, w i l * v i|` at every coordinate `l`. -/
theorem IsRelaxedAdvL1MipFeasible.nu_le_abs_sum {k n : ℕ} {w : Fin k → Fin n → ℝ}
    {v : Fin k → ℝ} {ν : Fin n → ℝ} {μ : Fin n → ℝ} {τ : Fin n → ℝ}
    (hfeas : IsRelaxedAdvL1MipFeasible w v ν μ τ) (l : Fin n) :
    ν l ≤ |∑ i : Fin k, w i l * v i| := by
  obtain ⟨_, _, hτ, _, hM3, hM4⟩ := hfeas
  rcases hτ l with hτ0 | hτ1
  · have h := hM3 l; rw [hτ0, mul_zero] at h
    exact (by linarith : ν l ≤ -(∑ i : Fin k, w i l * v i)).trans (neg_le_abs _)
  · have h := hM4 l; rw [hτ1, sub_self, mul_zero] at h
    exact (by linarith : ν l ≤ ∑ i : Fin k, w i l * v i).trans (le_abs_self _)

/-- On any feasible `(v, ν, μ, τ)` of `IsRelaxedAdvL1MipFeasible` and binary label `y`,
`∑ l, μ l * ν l ≤ ‖WithLp.toLp ∞ ((relaxedAdvMatrix y w).transpose.mulVec v)‖`. -/
theorem IsRelaxedAdvL1MipFeasible.sum_mu_mul_nu_le_norm {k n : ℕ} {y : ℝ}
    (hy : IsBinaryLabel y) {w : Fin k → Fin n → ℝ} {v : Fin k → ℝ} {ν : Fin n → ℝ}
    {μ : Fin n → ℝ} {τ : Fin n → ℝ} (hfeas : IsRelaxedAdvL1MipFeasible w v ν μ τ) :
    ∑ l : Fin n, μ l * ν l ≤ ‖WithLp.toLp ∞ ((relaxedAdvMatrix y w).transpose.mulVec v)‖ := by
  let u := (relaxedAdvMatrix y w).transpose.mulVec v
  have hμ_nn : ∀ l : Fin n, 0 ≤ μ l := fun l ↦ by rcases hfeas.2.1 l with h | h <;> simp [h]
  have hterm : ∀ l : Fin n, μ l * ν l ≤ μ l * ‖WithLp.toLp ∞ u‖ := fun l ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hμ_nn l)
    calc ν l ≤ |∑ i : Fin k, w i l * v i| := hfeas.nu_le_abs_sum l
      _ = |u l| := (abs_transpose_mulVec_eq_abs_sum hy w v l).symm
      _ ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u l
      _ = ‖WithLp.toLp ∞ u‖ := by simp [PiLp.norm_toLp]
  calc ∑ l : Fin n, μ l * ν l
      ≤ ∑ l : Fin n, μ l * ‖WithLp.toLp ∞ u‖ := Finset.sum_le_sum fun l _ ↦ hterm l
    _ = (∑ l : Fin n, μ l) * ‖WithLp.toLp ∞ u‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖WithLp.toLp ∞ u‖ := by rw [hfeas.2.2.2.1, one_mul]

/-- For `0 ≤ r` and `IsBinaryLabel y`, every feasible `(v, ν, μ, τ)` satisfies
`relaxedAdvL1MipObj r y x w b v ν μ ≤ relaxedAdvDualObj ∞ r y x w b v`. -/
theorem IsRelaxedAdvL1MipFeasible.relaxedAdvL1MipObj_le_dual {k n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ) {w : Fin k → Fin n → ℝ} (b : Fin k → ℝ)
    {v : Fin k → ℝ} {ν : Fin n → ℝ} {μ : Fin n → ℝ} {τ : Fin n → ℝ}
    (hfeas : IsRelaxedAdvL1MipFeasible w v ν μ τ) :
    relaxedAdvL1MipObj r y x w b v ν μ ≤ relaxedAdvDualObj ∞ r y x w b v := by
  rw [relaxedAdvL1MipObj_def, relaxedAdvDualObj_def]
  linarith [mul_le_mul_of_nonneg_left (hfeas.sum_mu_mul_nu_le_norm hy) hr]

/-- Under `[NeZero n]` and `IsBinaryLabel y`, every `v ∈ [0, 1]^k` extends to a feasible tuple
`(v, ν, μ, τ)` with `0 ≤ ν l` attaining `relaxedAdvDualObj ∞ r y x w b v`. -/
theorem exists_isRelaxedAdvL1MipFeasible_eq_dual {k n : ℕ} [NeZero n] (r : ℝ)
    {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    {v : Fin k → ℝ} (hv : v ∈ Set.Icc (0 : Fin k → ℝ) 1) :
    ∃ (ν : Fin n → ℝ) (μ : Fin n → ℝ) (τ : Fin n → ℝ),
      IsRelaxedAdvL1MipFeasible w v ν μ τ ∧ (∀ l : Fin n, 0 ≤ ν l) ∧
        relaxedAdvL1MipObj r y x w b v ν μ = relaxedAdvDualObj ∞ r y x w b v := by
  let s : Fin n → ℝ := fun l ↦ ∑ i : Fin k, w i l * v i
  obtain ⟨l₀, _, hl₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun l : Fin n ↦ |s l|) Finset.univ_nonempty
  let ν : Fin n → ℝ := fun l ↦ |s l|
  let μ : Fin n → ℝ := Pi.single l₀ 1
  let τ : Fin n → ℝ := fun l ↦ if 0 ≤ s l then 1 else 0
  have hfeas : IsRelaxedAdvL1MipFeasible w v ν μ τ := by
    refine ⟨hv, fun l ↦ by by_cases hl : l = l₀ <;> simp [μ, hl],
      fun l ↦ by dsimp [τ]; split_ifs <;> simp, by simp [μ], fun l ↦ ?_, fun l ↦ ?_⟩
    · dsimp [ν, τ, s]; have habs := abs_sum_mul_le_relaxedAdvInfBigM w hv l
      split_ifs with hsl
      · rw [abs_of_nonneg hsl, relaxedAdvL1BigM_eq_two_mul, mul_one]
        linarith [le_abs_self (s l)]
      · rw [abs_of_neg (not_le.mp hsl), mul_zero]; linarith
    · dsimp [ν, τ, s]; have habs := abs_sum_mul_le_relaxedAdvInfBigM w hv l
      split_ifs with hsl
      · rw [abs_of_nonneg hsl, sub_self, sub_self, mul_zero]
      · rw [abs_of_neg (not_le.mp hsl), sub_zero, mul_one, relaxedAdvL1BigM_eq_two_mul]
        linarith [neg_abs_le (s l)]
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (fun l : Fin n ↦ |s l|) = |s l₀| :=
    le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun l hl ↦ hl₀_max l hl)
      (Finset.le_sup' (fun l : Fin n ↦ |s l|) (Finset.mem_univ l₀))
  have hobj : relaxedAdvL1MipObj r y x w b v ν μ = relaxedAdvDualObj ∞ r y x w b v := by
    rw [relaxedAdvL1MipObj_def, relaxedAdvDualObj_top_eq r hy x w b v,
      Finset.sum_eq_single l₀ (fun l _ hl ↦ by simp [μ, Pi.single_eq_of_ne hl])
        (fun h ↦ False.elim (h (Finset.mem_univ l₀)))]
    simp [μ, ν, s, hsup_eq]
  exact ⟨ν, μ, τ, hfeas, fun l ↦ abs_nonneg (s l), hobj⟩

/-- Global attainment of the $\ell_1$ mixed-integer reformulation (and simultaneously with
nonnegative auxiliary variables `0 ≤ ν l`) for `[NeZero n]`, `0 ≤ r`, and `IsBinaryLabel y`. -/
theorem exists_isGreatest_relaxedAdvL1Mip {k n : ℕ} [NeZero n] {r : ℝ} (hr : 0 ≤ r)
    {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    ∃ p : (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
      IsRelaxedAdvL1MipFeasible w p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ (∀ l : Fin n, 0 ≤ p.2.1 l) ∧
        IsGreatest ((fun q : (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
          relaxedAdvL1MipObj r y x w b q.1 q.2.1 q.2.2.1) ''
            {q | IsRelaxedAdvL1MipFeasible w q.1 q.2.1 q.2.2.1 q.2.2.2})
          (relaxedAdvL1MipObj r y x w b p.1 p.2.1 p.2.2.1) := by
  obtain ⟨vStar, hv_mem, hv_great⟩ := exists_isGreatest_relaxedAdvDualObj ∞ r y x w b
  obtain ⟨νStar, μStar, τStar, hfeas, hν_nn, hobj⟩ :=
    exists_isRelaxedAdvL1MipFeasible_eq_dual r hy x w b hv_mem
  refine ⟨⟨vStar, νStar, μStar, τStar⟩, hfeas, hν_nn,
    ⟨⟨⟨vStar, νStar, μStar, τStar⟩, hfeas, rfl⟩, fun _ ⟨⟨v, ν, μ, τ⟩, hq, h⟩ ↦ ?_⟩⟩
  dsimp only at hq ⊢; rw [← h, hobj]
  exact (hq.relaxedAdvL1MipObj_le_dual hr hy x b).trans (hv_great.2 ⟨v, hq.1, rfl⟩)

/-- Equivalence of greatest values between the $\ell_1$ relaxed adversarial problem and its
mixed-integer reformulation for `[NeZero n]`, `0 ≤ r`, and `IsBinaryLabel y`. -/
theorem isGreatest_relaxedAdvObj_one_iff_l1Mip {k n : ℕ} [NeZero n] {r : ℝ} (hr : 0 ≤ r)
    {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    (V : ℝ) :
    IsGreatest (relaxedAdvObj y x w b '' uncertaintySet (lpSeminorm 1 n) r) V ↔
      IsGreatest ((fun p : (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        relaxedAdvL1MipObj r y x w b p.1 p.2.1 p.2.2.1) ''
          {p | IsRelaxedAdvL1MipFeasible w p.1 p.2.1 p.2.2.1 p.2.2.2}) V := by
  rw [isGreatest_relaxedAdvObj_iff_isGreatest_relaxedAdvDualObj 1 ∞ hr y x w b V]
  obtain ⟨vStar, hv_mem, hv_great⟩ := exists_isGreatest_relaxedAdvDualObj ∞ r y x w b
  obtain ⟨νStar, μStar, τStar, hfeas, _, hobj⟩ :=
    exists_isRelaxedAdvL1MipFeasible_eq_dual r hy x w b hv_mem
  have hmip_great : IsGreatest ((fun p : (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      relaxedAdvL1MipObj r y x w b p.1 p.2.1 p.2.2.1) ''
        {p | IsRelaxedAdvL1MipFeasible w p.1 p.2.1 p.2.2.1 p.2.2.2})
      (relaxedAdvDualObj ∞ r y x w b vStar) :=
    ⟨⟨⟨vStar, νStar, μStar, τStar⟩, hfeas, hobj⟩, fun _ ⟨⟨v, ν, μ, τ⟩, hq, h⟩ ↦
      h ▸ (hq.relaxedAdvL1MipObj_le_dual hr hy x b).trans (hv_great.2 ⟨v, hq.1, rfl⟩)⟩
  exact ⟨fun h ↦ h.unique hv_great ▸ hmip_great, fun h ↦ h.unique hmip_great ▸ hv_great⟩

/-- Equality of optimal values between the $\ell_1$ relaxed adversarial problem and its
mixed-integer reformulation for `[NeZero n]`, `0 ≤ r`, and `IsBinaryLabel y`. -/
theorem sSup_relaxedAdvObj_one_eq_sSup_relaxedAdvL1Mip {k n : ℕ} [NeZero n] {r : ℝ} (hr : 0 ≤ r)
    {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    sSup (relaxedAdvObj y x w b '' uncertaintySet (lpSeminorm 1 n) r) =
      sSup ((fun p : (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        relaxedAdvL1MipObj r y x w b p.1 p.2.1 p.2.2.1) ''
          {p | IsRelaxedAdvL1MipFeasible w p.1 p.2.1 p.2.2.1 p.2.2.2}) := by
  obtain ⟨pStar, _, _, hp_great⟩ := exists_isGreatest_relaxedAdvL1Mip hr hy x w b
  rw [((isGreatest_relaxedAdvObj_one_iff_l1Mip hr hy x w b _).mpr hp_great).csSup_eq,
    hp_great.csSup_eq]

/-- Imposing `0 ≤ ν l` on the $\ell_1$ mixed-integer reformulation leaves its optimal value
unchanged. -/
theorem sSup_relaxedAdvL1Mip_nonneg_nu_eq_sSup_relaxedAdvL1Mip {k n : ℕ} [NeZero n]
    {r : ℝ} (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    sSup ((fun p : (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        relaxedAdvL1MipObj r y x w b p.1 p.2.1 p.2.2.1) ''
          {p | IsRelaxedAdvL1MipFeasible w p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ ∀ l, 0 ≤ p.2.1 l}) =
      sSup ((fun p : (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        relaxedAdvL1MipObj r y x w b p.1 p.2.1 p.2.2.1) ''
          {p | IsRelaxedAdvL1MipFeasible w p.1 p.2.1 p.2.2.1 p.2.2.2}) := by
  obtain ⟨pStar, hfeas, hν_nn, hp_great⟩ := exists_isGreatest_relaxedAdvL1Mip hr hy x w b
  have hgreat_nn : IsGreatest ((fun p : (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      relaxedAdvL1MipObj r y x w b p.1 p.2.1 p.2.2.1) ''
        {p | IsRelaxedAdvL1MipFeasible w p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ ∀ l, 0 ≤ p.2.1 l})
      (relaxedAdvL1MipObj r y x w b pStar.1 pStar.2.1 pStar.2.2.1) :=
    ⟨⟨pStar, ⟨hfeas, hν_nn⟩, rfl⟩, fun _ ⟨q, hq, h⟩ ↦ h ▸ hp_great.2 ⟨q, hq.1, rfl⟩⟩
  rw [hgreat_nn.csSup_eq, hp_great.csSup_eq]

/-- For `0 ≤ r`, `relaxedAdvL1OptDelta r y w vStar lStar` lies in
`uncertaintySet (lpSeminorm 1 n) r`. -/
theorem relaxedAdvL1OptDelta_mem_uncertaintySet {k n : ℕ} {r : ℝ} (hr : 0 ≤ r) (y : ℝ)
    (w : Fin k → Fin n → ℝ) (vStar : Fin k → ℝ) (lStar : Fin n) :
    relaxedAdvL1OptDelta r y w vStar lStar ∈ uncertaintySet (lpSeminorm 1 n) r := by
  rw [mem_uncertaintySet, lpSeminorm_one_apply,
    Finset.sum_eq_single lStar (fun l _ hl ↦ by simp [relaxedAdvL1OptDelta_apply, hl])
      (fun h ↦ False.elim (h (Finset.mem_univ lStar)))]
  simp [relaxedAdvL1OptDelta_apply, abs_mul, abs_of_nonneg hr]

/-- For `0 ≤ r`, `IsBinaryLabel y`, and any coordinate `lStar` maximizing `l ↦ |∑ i, w i l * v* i|`,
`relaxedAdvL1OptDelta r y w vStar lStar` maximizes the linear form
`δ ↦ dotProduct ((relaxedAdvMatrix y w).transpose.mulVec vStar) δ` over the $\ell_1$ ball. -/
theorem isMaxOn_dotProduct_relaxedAdvL1OptDelta {k n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {y : ℝ} (hy : IsBinaryLabel y) (w : Fin k → Fin n → ℝ) (vStar : Fin k → ℝ)
    {lStar : Fin n}
    (hlStar : ∀ l : Fin n, |∑ i : Fin k, w i l * vStar i| ≤ |∑ i : Fin k, w i lStar * vStar i|) :
    IsMaxOn (fun δ ↦ dotProduct ((relaxedAdvMatrix y w).transpose.mulVec vStar) δ)
      (uncertaintySet (lpSeminorm 1 n) r) (relaxedAdvL1OptDelta r y w vStar lStar) := by
  rw [isMaxOn_iff]
  let u := (relaxedAdvMatrix y w).transpose.mulVec vStar
  have hnorm_eq : ‖WithLp.toLp ∞ u‖ = |u lStar| := by
    rw [PiLp.norm_toLp]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun l ↦ ?_)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u lStar)
    rw [Real.norm_eq_abs, abs_transpose_mulVec_eq_abs_sum hy w vStar l,
      abs_transpose_mulVec_eq_abs_sum hy w vStar lStar]; exact hlStar l
  have hval : dotProduct u (relaxedAdvL1OptDelta r y w vStar lStar) = r * ‖WithLp.toLp ∞ u‖ := by
    rw [dotProduct, Finset.sum_eq_single lStar
      (fun l _ hl ↦ by simp [relaxedAdvL1OptDelta_apply, hl])
      (fun h ↦ False.elim (h (Finset.mem_univ lStar)))]
    simp only [relaxedAdvL1OptDelta_apply, ↓reduceIte, hnorm_eq]
    rw [← transpose_mulVec_relaxedAdvMatrix y w vStar lStar, ← mul_assoc]
    change (u lStar * binarySign (u lStar)) * r = r * |u lStar|
    rw [mul_binarySign_self, mul_comm]
  intro δ hδ; change dotProduct u δ ≤ dotProduct u (relaxedAdvL1OptDelta r y w vStar lStar)
  rw [hval]; exact (isGreatest_dotProduct_lpUncertaintySet 1 ∞ hr u).2 ⟨δ, hδ, rfl⟩

/-- Any optimal solution `(v*, ν*, μ*, τ*)` of the $\ell_1$ mixed-integer program and any feature
coordinate `l*` maximizing `l ↦ |∑ i, w i l * v* i|` yield via
`relaxedAdvL1OptDelta r y w v* l*` a feasible global maximizer of `relaxedAdvObj` over the $\ell_1$
uncertainty ball with the exact same objective value. -/
theorem isMaxOn_relaxedAdvObj_one_relaxedAdvL1OptDelta {k n : ℕ} [NeZero n] {r : ℝ} (hr : 0 ≤ r)
    {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    {vStar : Fin k → ℝ} {νStar : Fin n → ℝ} {μStar : Fin n → ℝ} {τStar : Fin n → ℝ}
    (hfeas : IsRelaxedAdvL1MipFeasible w vStar νStar μStar τStar)
    (hopt : IsMaxOn (fun p : (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      relaxedAdvL1MipObj r y x w b p.1 p.2.1 p.2.2.1)
        {p | IsRelaxedAdvL1MipFeasible w p.1 p.2.1 p.2.2.1 p.2.2.2}
        (vStar, νStar, μStar, τStar))
    {lStar : Fin n}
    (hlStar : ∀ l : Fin n, |∑ i : Fin k, w i l * vStar i| ≤ |∑ i : Fin k, w i lStar * vStar i|) :
    relaxedAdvL1OptDelta r y w vStar lStar ∈ uncertaintySet (lpSeminorm 1 n) r ∧
      IsMaxOn (relaxedAdvObj y x w b) (uncertaintySet (lpSeminorm 1 n) r)
        (relaxedAdvL1OptDelta r y w vStar lStar) ∧
      relaxedAdvObj y x w b (relaxedAdvL1OptDelta r y w vStar lStar) =
        relaxedAdvL1MipObj r y x w b vStar νStar μStar := by
  obtain ⟨ν₀, μ₀, τ₀, hfeas₀, _, hobj₀⟩ :=
    exists_isRelaxedAdvL1MipFeasible_eq_dual r hy x w b hfeas.1
  have hmip_eq : relaxedAdvL1MipObj r y x w b vStar νStar μStar =
      relaxedAdvDualObj ∞ r y x w b vStar :=
    le_antisymm (hfeas.relaxedAdvL1MipObj_le_dual hr hy x b)
      (hobj₀ ▸ (isMaxOn_iff.mp hopt (vStar, ν₀, μ₀, τ₀) hfeas₀ :
        relaxedAdvL1MipObj r y x w b vStar ν₀ μ₀ ≤ _))
  have hv_max : IsMaxOn (relaxedAdvDualObj ∞ r y x w b) (Set.Icc 0 1) vStar := by
    rw [isMaxOn_iff]; intro v hv
    obtain ⟨ν, μ, τ, hfeas_v, _, hobj_v⟩ := exists_isRelaxedAdvL1MipFeasible_eq_dual r hy x w b hv
    exact hobj_v.symm.trans_le ((isMaxOn_iff.mp hopt (v, ν, μ, τ) hfeas_v).trans_eq hmip_eq)
  have hmem := relaxedAdvL1OptDelta_mem_uncertaintySet hr y w vStar lStar
  obtain ⟨hmax, heq⟩ := isMaxOn_relaxedAdvObj_of_isMaxOn_dual_and_linear 1 ∞ hr y x w b hfeas.1
    hv_max hmem (isMaxOn_dotProduct_relaxedAdvL1OptDelta hr hy w vStar hlStar)
  exact ⟨hmem, hmax, heq.trans hmip_eq.symm⟩

/-! ### Concrete two-dimensional orthogonal-ensemble witnesses -/

/-- Orthogonal non-collinear two-hyperplane normal vectors `w_0 = (3, 0)` and `w_1 = (0, 4)` in
`ℝ^2` for concrete benchmark evaluation of the relaxed adversarial formulations. -/
def relaxedAdvWitnessW : Fin 2 → Fin 2 → ℝ := ![![3, 0], ![0, 4]]

/-- Definitional unfolding of `relaxedAdvWitnessW`. -/
theorem relaxedAdvWitnessW_def : relaxedAdvWitnessW = ![![3, 0], ![0, 4]] := by rfl

/-- Bias vector `b = (-1, -1)` for the two-hyperplane benchmark ensemble. -/
def relaxedAdvWitnessB : Fin 2 → ℝ := ![-1, -1]

/-- Definitional unfolding of `relaxedAdvWitnessB`. -/
theorem relaxedAdvWitnessB_def : relaxedAdvWitnessB = ![-1, -1] := by rfl

/-- The two normal vectors of `relaxedAdvWitnessW` are linearly independent (non-collinear). -/
theorem linearIndependent_relaxedAdvWitnessW : LinearIndependent ℝ relaxedAdvWitnessW := by
  rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
  · simpa [Fin.sum_univ_two, relaxedAdvWitnessW] using congr_fun hg 0
  · simpa [Fin.sum_univ_two, relaxedAdvWitnessW] using congr_fun hg 1

private lemma relaxedAdvWitness_dual_transpose_mulVec (v : Fin 2 → ℝ) :
    (relaxedAdvMatrix 1 relaxedAdvWitnessW).transpose.mulVec v = ![-3 * v 0, -4 * v 1] := by
  ext l; fin_cases l <;>
    simp [transpose_mulVec_relaxedAdvMatrix, Fin.sum_univ_two, relaxedAdvWitnessW]

private lemma relaxedAdvWitness_linear_term (v : Fin 2 → ℝ) :
    (∑ i : Fin 2, (1 - 1 * hyperplaneScore (relaxedAdvWitnessW i) (relaxedAdvWitnessB i) 0) *
      v i) = 2 * v 0 + 2 * v 1 := by
  simp [Fin.sum_univ_two, hyperplaneScore_def, relaxedAdvWitnessW, relaxedAdvWitnessB]; ring

private lemma l2_norm_eq_of_sq_eq {n : ℕ} {u : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hsq : ∑ l : Fin n, (u l) ^ 2 = c ^ 2) : ‖WithLp.toLp 2 u‖ = c := by
  have h1 : ‖WithLp.toLp 2 u‖ ^ 2 = c ^ 2 := by
    rw [← lpSeminorm_apply 2 n u, lpSeminorm_two_sq, hsq]
  nlinarith [norm_nonneg (WithLp.toLp 2 u)]

private lemma l2_norm_le_of_sq_le {n : ℕ} {u : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hsq : ∑ l : Fin n, (u l) ^ 2 ≤ c ^ 2) : ‖WithLp.toLp 2 u‖ ≤ c := by
  have h1 : ‖WithLp.toLp 2 u‖ ^ 2 ≤ c ^ 2 := by
    rw [← lpSeminorm_apply 2 n u, lpSeminorm_two_sq]; exact hsq
  nlinarith [norm_nonneg (WithLp.toLp 2 u)]

private lemma witness_ones_mem_unitCube : (![1, 1] : Fin 2 → ℝ) ∈ Set.Icc 0 1 :=
  ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp⟩

/-- Concrete $\ell_2$ (`p = 2, q = 2`, `r = 1 > 0`) benchmark: `relaxedAdvObj` over the unit
Euclidean disk in `ℝ^2` attains its exact maximum `9` at `δ* = (-3/5, -4/5)` and `v* = (1, 1)`. -/
theorem relaxedAdvWitness_l2_isGreatest :
    let δStar : Fin 2 → ℝ := ![-3 / 5, -4 / 5]
    let vStar : Fin 2 → ℝ := ![1, 1]
    δStar ∈ uncertaintySet (lpSeminorm 2 2) 1 ∧
      IsGreatest (relaxedAdvObj 1 0 relaxedAdvWitnessW relaxedAdvWitnessB ''
        uncertaintySet (lpSeminorm 2 2) 1) 9 ∧
      relaxedAdvObj 1 0 relaxedAdvWitnessW relaxedAdvWitnessB δStar = 9 ∧
      relaxedAdvDualObj 2 1 1 0 relaxedAdvWitnessW relaxedAdvWitnessB vStar = 9 := by
  intro δStar vStar
  have hδ_mem : δStar ∈ uncertaintySet (lpSeminorm 2 2) 1 := by
    rw [mem_uncertaintySet, lpSeminorm_apply]
    exact l2_norm_le_of_sq_le zero_le_one (by simp [Fin.sum_univ_two, δStar]; norm_num)
  have hnorm_vStar :
      ‖WithLp.toLp 2 ((relaxedAdvMatrix 1 relaxedAdvWitnessW).transpose.mulVec vStar)‖ = 5 := by
    refine l2_norm_eq_of_sq_eq (by norm_num) ?_
    rw [relaxedAdvWitness_dual_transpose_mulVec]; simp [Fin.sum_univ_two, vStar]; norm_num
  have hdual_vStar :
      relaxedAdvDualObj 2 1 1 0 relaxedAdvWitnessW relaxedAdvWitnessB vStar = 9 := by
    rw [relaxedAdvDualObj_def, hnorm_vStar, relaxedAdvWitness_linear_term]; simp [vStar]; norm_num
  have hv_max : IsMaxOn (relaxedAdvDualObj 2 1 1 0 relaxedAdvWitnessW relaxedAdvWitnessB)
      (Set.Icc 0 1) vStar := isMaxOn_iff.mpr fun v hv ↦ by
    have hv0 : 0 ≤ v 0 := hv.1 0; have hv01 : v 0 ≤ 1 := hv.2 0
    have hv1 : 0 ≤ v 1 := hv.1 1; have hv11 : v 1 ≤ 1 := hv.2 1
    have hnorm_le :
        ‖WithLp.toLp 2 ((relaxedAdvMatrix 1 relaxedAdvWitnessW).transpose.mulVec v)‖ ≤ 5 := by
      refine l2_norm_le_of_sq_le (by norm_num) ?_
      rw [relaxedAdvWitness_dual_transpose_mulVec]; simp [Fin.sum_univ_two]; nlinarith
    rw [hdual_vStar, relaxedAdvDualObj_def, relaxedAdvWitness_linear_term]; linarith
  have hδ_lin : IsMaxOn (fun δ ↦ dotProduct
      ((relaxedAdvMatrix 1 relaxedAdvWitnessW).transpose.mulVec vStar) δ)
      (uncertaintySet (lpSeminorm 2 2) 1) δStar := isMaxOn_iff.mpr fun δ hδ ↦ by
    have hub := (isGreatest_dotProduct_lpUncertaintySet 2 2 zero_le_one
      ((relaxedAdvMatrix 1 relaxedAdvWitnessW).transpose.mulVec vStar)).2 ⟨δ, hδ, rfl⟩
    dsimp only at hub; rw [hnorm_vStar, one_mul] at hub
    exact hub.trans_eq (by
      rw [relaxedAdvWitness_dual_transpose_mulVec]
      simp [dotProduct, Fin.sum_univ_two, vStar, δStar]; norm_num)
  obtain ⟨hδ_max, hobj_eq⟩ := isMaxOn_relaxedAdvObj_of_isMaxOn_dual_and_linear 2 2 zero_le_one
    1 0 relaxedAdvWitnessW relaxedAdvWitnessB witness_ones_mem_unitCube hv_max hδ_mem hδ_lin
  rw [hdual_vStar] at hobj_eq
  exact ⟨hδ_mem,
    ⟨⟨δStar, hδ_mem, hobj_eq⟩, fun _ ⟨δ, hδ, h⟩ ↦ h ▸ hobj_eq ▸ isMaxOn_iff.mp hδ_max δ hδ⟩,
    hobj_eq, hdual_vStar⟩

/-- Concrete $\ell_\infty$ (`p = ∞`, `r = 1 > 0`) mixed-integer benchmark: `relaxedAdvObj` and
`relaxedAdvInfMipObj` both attain `11`, with optimal perturbation
`relaxedAdvInfOptDelta 1 1 relaxedAdvWitnessW ![1, 1] = ![-1, -1]`. -/
theorem relaxedAdvWitness_linf_isGreatest :
    let vStar : Fin 2 → ℝ := ![1, 1]
    let νStar : Fin 2 → ℝ := ![3, 4]
    let τStar : Fin 2 → ℝ := ![1, 1]
    IsRelaxedAdvInfMipFeasible relaxedAdvWitnessW vStar νStar τStar ∧
      relaxedAdvInfOptDelta 1 1 relaxedAdvWitnessW vStar = ![-1, -1] ∧
      IsGreatest (relaxedAdvObj 1 0 relaxedAdvWitnessW relaxedAdvWitnessB ''
        uncertaintySet (lpSeminorm ∞ 2) 1) 11 ∧
      relaxedAdvObj 1 0 relaxedAdvWitnessW relaxedAdvWitnessB
        (relaxedAdvInfOptDelta 1 1 relaxedAdvWitnessW vStar) = 11 ∧
      relaxedAdvInfMipObj 1 1 0 relaxedAdvWitnessW relaxedAdvWitnessB vStar νStar = 11 := by
  intro vStar νStar τStar; have hy : IsBinaryLabel (1 : ℝ) := by simp
  have hfeas : IsRelaxedAdvInfMipFeasible relaxedAdvWitnessW vStar νStar τStar :=
    ⟨witness_ones_mem_unitCube, fun l ↦ by fin_cases l <;> simp [νStar],
      fun l ↦ by fin_cases l <;> simp [τStar],
      fun l ↦ by fin_cases l <;>
        simp [Fin.sum_univ_two, relaxedAdvWitnessW, vStar, νStar, τStar] <;> norm_num,
      fun l ↦ by fin_cases l <;>
        simp [Fin.sum_univ_two, relaxedAdvInfBigM_def, relaxedAdvWitnessW, vStar, τStar],
      fun l ↦ by fin_cases l <;>
        simp [Fin.sum_univ_two, relaxedAdvInfBigM_def, relaxedAdvWitnessW, vStar, τStar]⟩
  have hdelta : relaxedAdvInfOptDelta 1 1 relaxedAdvWitnessW vStar = ![-1, -1] := by
    ext l; fin_cases l <;>
      simp [relaxedAdvInfOptDelta_apply, Fin.sum_univ_two, relaxedAdvWitnessW, vStar]
  have hmip_val :
      relaxedAdvInfMipObj 1 1 0 relaxedAdvWitnessW relaxedAdvWitnessB vStar νStar = 11 := by
    rw [relaxedAdvInfMipObj_def, relaxedAdvWitness_linear_term]
    simp [Fin.sum_univ_two, vStar, νStar]; norm_num
  have hmip_opt : IsMaxOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      relaxedAdvInfMipObj 1 1 0 relaxedAdvWitnessW relaxedAdvWitnessB p.1 p.2.1)
      {p | IsRelaxedAdvInfMipFeasible relaxedAdvWitnessW p.1 p.2.1 p.2.2}
      (vStar, νStar, τStar) := isMaxOn_iff.mpr fun ⟨v, ν, τ⟩ hq ↦ by
    dsimp only at hq ⊢
    rw [hmip_val, hq.relaxedAdvInfMipObj_eq_dual 1 hy 0 relaxedAdvWitnessB,
      relaxedAdvDualObj_one_eq 1 hy 0 relaxedAdvWitnessW relaxedAdvWitnessB v,
      relaxedAdvWitness_linear_term]
    have habs0 := abs_sum_mul_le_relaxedAdvInfBigM relaxedAdvWitnessW hq.1 0
    have habs1 := abs_sum_mul_le_relaxedAdvInfBigM relaxedAdvWitnessW hq.1 1
    simp [relaxedAdvInfBigM_def, Fin.sum_univ_two, relaxedAdvWitnessW] at habs0 habs1 ⊢
    have hv01 : v 0 ≤ 1 := hq.1.2 0; have hv11 : v 1 ≤ 1 := hq.1.2 1; linarith
  obtain ⟨hmem, hmax, hobj_eq⟩ := isMaxOn_relaxedAdvObj_top_relaxedAdvInfOptDelta zero_le_one
    hy 0 relaxedAdvWitnessW relaxedAdvWitnessB hfeas hmip_opt
  rw [hmip_val] at hobj_eq
  exact ⟨hfeas, hdelta,
    ⟨⟨relaxedAdvInfOptDelta 1 1 relaxedAdvWitnessW vStar, hmem, hobj_eq⟩,
      fun _ ⟨δ, hδ, h⟩ ↦ h ▸ hobj_eq ▸ isMaxOn_iff.mp hmax δ hδ⟩, hobj_eq, hmip_val⟩

/-- Concrete $\ell_1$ (`p = 1`, `r = 1 > 0`) mixed-integer benchmark: `relaxedAdvObj` and
`relaxedAdvL1MipObj` both attain `8`, with optimal coordinate perturbation
`relaxedAdvL1OptDelta 1 1 relaxedAdvWitnessW ![1, 1] 1 = ![0, -1]`. -/
theorem relaxedAdvWitness_l1_isGreatest :
    let vStar : Fin 2 → ℝ := ![1, 1]
    let νStar : Fin 2 → ℝ := ![3, 4]
    let μStar : Fin 2 → ℝ := ![0, 1]
    let τStar : Fin 2 → ℝ := ![1, 1]
    IsRelaxedAdvL1MipFeasible relaxedAdvWitnessW vStar νStar μStar τStar ∧
      relaxedAdvL1OptDelta 1 1 relaxedAdvWitnessW vStar 1 = ![0, -1] ∧
      IsGreatest (relaxedAdvObj 1 0 relaxedAdvWitnessW relaxedAdvWitnessB ''
        uncertaintySet (lpSeminorm 1 2) 1) 8 ∧
      relaxedAdvObj 1 0 relaxedAdvWitnessW relaxedAdvWitnessB
        (relaxedAdvL1OptDelta 1 1 relaxedAdvWitnessW vStar 1) = 8 ∧
      relaxedAdvL1MipObj 1 1 0 relaxedAdvWitnessW relaxedAdvWitnessB vStar νStar μStar = 8 := by
  intro vStar νStar μStar τStar; have hy : IsBinaryLabel (1 : ℝ) := by simp
  have hfeas : IsRelaxedAdvL1MipFeasible relaxedAdvWitnessW vStar νStar μStar τStar :=
    ⟨witness_ones_mem_unitCube, fun l ↦ by fin_cases l <;> simp [μStar],
      fun l ↦ by fin_cases l <;> simp [τStar], by simp [Fin.sum_univ_two, μStar],
      fun l ↦ by fin_cases l <;>
        simp [Fin.sum_univ_two, relaxedAdvL1BigM_def, relaxedAdvWitnessW, vStar, νStar, τStar] <;>
        norm_num,
      fun l ↦ by fin_cases l <;>
        simp [Fin.sum_univ_two, relaxedAdvL1BigM_def, relaxedAdvWitnessW, vStar, νStar, τStar]⟩
  have hdelta : relaxedAdvL1OptDelta 1 1 relaxedAdvWitnessW vStar 1 = ![0, -1] := by
    ext l; fin_cases l <;>
      simp [relaxedAdvL1OptDelta_apply, binarySign_def, Fin.sum_univ_two, relaxedAdvWitnessW, vStar]
  have hmip_val :
      relaxedAdvL1MipObj 1 1 0 relaxedAdvWitnessW relaxedAdvWitnessB vStar νStar μStar = 8 := by
    rw [relaxedAdvL1MipObj_def, relaxedAdvWitness_linear_term]
    simp [Fin.sum_univ_two, vStar, νStar, μStar]; norm_num
  have hmip_opt : IsMaxOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      relaxedAdvL1MipObj 1 1 0 relaxedAdvWitnessW relaxedAdvWitnessB p.1 p.2.1 p.2.2.1)
      {p | IsRelaxedAdvL1MipFeasible relaxedAdvWitnessW p.1 p.2.1 p.2.2.1 p.2.2.2}
      (vStar, νStar, μStar, τStar) := isMaxOn_iff.mpr fun ⟨v, ν, μ, τ⟩ hq ↦ by
    dsimp only at hq ⊢
    have hle : relaxedAdvL1MipObj 1 1 0 relaxedAdvWitnessW relaxedAdvWitnessB v ν μ ≤
        relaxedAdvDualObj ∞ 1 1 0 relaxedAdvWitnessW relaxedAdvWitnessB v :=
      hq.relaxedAdvL1MipObj_le_dual zero_le_one hy 0 relaxedAdvWitnessB
    rw [relaxedAdvDualObj_top_eq 1 hy 0 relaxedAdvWitnessW relaxedAdvWitnessB v,
      relaxedAdvWitness_linear_term] at hle
    have hsup_le : Finset.univ.sup' Finset.univ_nonempty
        (fun l : Fin 2 ↦ |∑ i : Fin 2, relaxedAdvWitnessW i l * v i|) ≤ 4 := by
      refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun l _ ↦ ?_
      have habs := abs_sum_mul_le_relaxedAdvInfBigM relaxedAdvWitnessW hq.1 l
      fin_cases l <;>
        simp [relaxedAdvInfBigM_def, Fin.sum_univ_two, relaxedAdvWitnessW] at habs ⊢ <;> linarith
    have hv01 : v 0 ≤ 1 := hq.1.2 0; have hv11 : v 1 ≤ 1 := hq.1.2 1; rw [hmip_val]; linarith
  have hlStar : ∀ l : Fin 2,
      |∑ i : Fin 2, relaxedAdvWitnessW i l * vStar i| ≤
        |∑ i : Fin 2, relaxedAdvWitnessW i 1 * vStar i| := fun l ↦ by
    fin_cases l
    · simp [Fin.sum_univ_two, relaxedAdvWitnessW, vStar]; norm_num
    · exact le_rfl
  obtain ⟨hmem, hmax, hobj_eq⟩ := isMaxOn_relaxedAdvObj_one_relaxedAdvL1OptDelta zero_le_one
    hy 0 relaxedAdvWitnessW relaxedAdvWitnessB hfeas hmip_opt hlStar
  rw [hmip_val] at hobj_eq
  exact ⟨hfeas, hdelta,
    ⟨⟨relaxedAdvL1OptDelta 1 1 relaxedAdvWitnessW vStar 1, hmem, hobj_eq⟩,
      fun _ ⟨δ, hδ, h⟩ ↦ h ▸ hobj_eq ▸ isMaxOn_iff.mp hmax δ hδ⟩, hobj_eq, hmip_val⟩

/-- Strict separation `8 < 9 < 11` of the relaxed adversarial optimal values across unit $\ell_1$,
$\ell_2$, and $\ell_\infty$ uncertainty balls on the two-hyperplane orthogonal benchmark. -/
theorem relaxedAdvWitness_strict_norm_hierarchy :
    sSup (relaxedAdvObj 1 0 relaxedAdvWitnessW relaxedAdvWitnessB ''
        uncertaintySet (lpSeminorm 1 2) 1) <
      sSup (relaxedAdvObj 1 0 relaxedAdvWitnessW relaxedAdvWitnessB ''
        uncertaintySet (lpSeminorm 2 2) 1) ∧
    sSup (relaxedAdvObj 1 0 relaxedAdvWitnessW relaxedAdvWitnessB ''
        uncertaintySet (lpSeminorm 2 2) 1) <
      sSup (relaxedAdvObj 1 0 relaxedAdvWitnessW relaxedAdvWitnessB ''
        uncertaintySet (lpSeminorm ∞ 2) 1) := by
  rw [relaxedAdvWitness_l1_isGreatest.2.2.1.csSup_eq,
    relaxedAdvWitness_l2_isGreatest.2.1.csSup_eq,
    relaxedAdvWitness_linf_isGreatest.2.2.1.csSup_eq]
  norm_num

end Papers.arxiv_2203_01606
