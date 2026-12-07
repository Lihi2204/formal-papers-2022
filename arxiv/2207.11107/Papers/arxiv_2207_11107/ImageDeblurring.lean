module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buris Tongnoi, "Tseng's Algorithm with
   Extrapolation from the Past Endowed with Variable Metrics and Error Terms",
   arXiv:2207.11107 (v1), https://arxiv.org/abs/2207.11107. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2207_11107.DiscreteTV
public import Papers.arxiv_2207_11107.PrimalDualConvex

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# TV Image Deblurring Convergence, Scalar-Metric Steps, and ISNR Metric

Formalization of Section 6 (TV image deblurring problem Eq. (85), Problem 2 reformulation,
automatic Attouch–Brezis qualification, variable-metric and scalar-metric convergence with
$\beta = 2\lambda + \sqrt{\|A\|^2 + 8} \le 2\lambda + 3$, closed-form scalar-metric updates,
guarded ISNR quality metric, and a concrete $2 \times 2$ deblurring witness) of Buris Tongnoi,
*Tseng's Algorithm with Extrapolation from the Past Endowed with Variable Metrics and Error Terms*
(`arXiv:2207.11107v1`), proved under standard Lean axioms.

## Main declarations

- Problem 2 TV deblurring packaging: `DeblurDualSpace`, `deblurLinOp`, `deblurG`, `deblurTVObj`,
  `primalConvexObjUnshifted_deblur_eq_of_mem`, `primalConvexObjUnshifted_deblur_eq_top_of_notMem`,
  `isPrimalConvexSolUnshifted_deblur_iff`.
- Unconditional existence, uniqueness, qualification, and Lipschitz bounds: `isCompact_unitBox`,
  `strictConvexOn_deblurTVObj`, `existsUnique_deblurTV_sol`, `gradient_deblurH`,
  `deblurTV_mem_operatorRange`, `primalDualBeta_deblur_le`,
  `primalDualBeta_deblur_le_of_opNorm_le_one`.
- End-to-end variable-metric and scalar-metric convergence: `deblurTV_varMetric_convergence`,
  `deblurScalarU`, `deblurScalarUDual`, `deblurScalar_p1_eq`, `deblurScalar_p2_zero_eq`,
  `deblurScalar_p2_one_eq`, `deblurTV_scalarMetric_convergence`,
  `deblurTV_scalarMetric_errorFree_convergence`.
- Guarded ISNR metric and $2 \times 2$ witness: `isnr`, `isnr_pos_iff`, `isnr_strictAnti_err`,
  `tendsto_isnr_of_tendsto`, `deblurTV_2x2_witness`.

## Source correspondence

Anchored to `arXiv_Upload_var_metric_Tseng.tex` (Section 6,
lines 1105–1773):
- Eq. (85) and Problem 2 packaging (lines 1110–1160): `DeblurDualSpace`, `deblurLinOp`,
  `deblurG`, `deblurTVObj`, `isPrimalConvexSolUnshifted_deblur_iff`, `existsUnique_deblurTV_sol`,
  `deblurTV_mem_operatorRange`.
- Step-size bound with $\beta \le 2\lambda + \sqrt{9}$ and scalar-metric scheme (lines 1184–1201,
  1212–1763): `primalDualBeta_deblur_le`, `primalDualBeta_deblur_le_of_opNorm_le_one`,
  `deblurTV_varMetric_convergence`, `deblurScalarU`, `deblurScalarUDual`,
  `deblurScalar_p1_eq`, `deblurScalar_p2_zero_eq`, `deblurScalar_p2_one_eq`,
  `deblurTV_scalarMetric_convergence`, `deblurTV_scalarMetric_errorFree_convergence`.
- ISNR metric (lines 1203–1209): `isnr`, `isnr_pos_iff`, `isnr_strictAnti_err`,
  `tendsto_isnr_of_tendsto`.

## Formalization Notes

- Scalar-metric proximity displays (`README.md#formalization-notes` §2) drop the spurious
  outer/inner rescaling in
  `deblurScalar_p*`. Error-free `deblurTV_scalarMetric_errorFree_convergence` requires the uniform
  strict ceiling $\gamma_n \le \lambda < (2\mu\beta)^{-1}$ (`README.md#formalization-notes` §3).
-/

public section

namespace Papers.arxiv_2207_11107

open ContinuousLinearMap Filter Finset MonotoneOperator Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

/-! ### Problem 2 Packaging for TV Image Deblurring -/

section DeblurProblemPackaging

/-- Two-component dual Hilbert family `DeblurDualSpace M N`: index `0` is `ImageSpace M N`
(blur residual) and index `1` is `GradFieldSpace M N` (discrete gradient field). -/
abbrev DeblurDualSpace (M N : ℕ) (i : Fin 2) : Type :=
  match i.val with
  | 0 => ImageSpace M N
  | _ + 1 => GradFieldSpace M N

/-- Componentwise `NormedAddCommGroup` instance on `DeblurDualSpace M N`. -/
noncomputable instance instNormedAddCommGroupDeblurDualSpace (M N : ℕ) (i : Fin 2) :
    NormedAddCommGroup (DeblurDualSpace M N i) :=
  Fin.cases (motive := fun j ↦ NormedAddCommGroup (DeblurDualSpace M N j))
    (inferInstance : NormedAddCommGroup (ImageSpace M N))
    (fun _ ↦ (inferInstance : NormedAddCommGroup (GradFieldSpace M N))) i

/-- Componentwise `InnerProductSpace ℝ` instance on `DeblurDualSpace M N`. -/
noncomputable instance instInnerProductSpaceDeblurDualSpace (M N : ℕ) (i : Fin 2) :
    InnerProductSpace ℝ (DeblurDualSpace M N i) :=
  Fin.cases (motive := fun j ↦ InnerProductSpace ℝ (DeblurDualSpace M N j))
    (inferInstance : InnerProductSpace ℝ (ImageSpace M N))
    (fun _ ↦ (inferInstance : InnerProductSpace ℝ (GradFieldSpace M N))) i

/-- Componentwise `CompleteSpace` instance on `DeblurDualSpace M N`. -/
instance instCompleteSpaceDeblurDualSpace (M N : ℕ) (i : Fin 2) :
    CompleteSpace (DeblurDualSpace M N i) :=
  Fin.cases (motive := fun j ↦ CompleteSpace (DeblurDualSpace M N j))
    (inferInstance : CompleteSpace (ImageSpace M N))
    (fun _ ↦ (inferInstance : CompleteSpace (GradFieldSpace M N))) i

/-- Componentwise `FiniteDimensional ℝ` instance on `DeblurDualSpace M N`. -/
instance instFiniteDimensionalDeblurDualSpace (M N : ℕ) (i : Fin 2) :
    FiniteDimensional ℝ (DeblurDualSpace M N i) :=
  Fin.cases (motive := fun j ↦ FiniteDimensional ℝ (DeblurDualSpace M N j))
    (inferInstance : FiniteDimensional ℝ (ImageSpace M N))
    (fun _ ↦ (inferInstance : FiniteDimensional ℝ (GradFieldSpace M N))) i

/-- Paired linear operators `(blurOp, discreteGrad M N)` for TV image deblurring. -/
noncomputable def deblurLinOp (M N : ℕ) (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) :
    ∀ i : Fin 2, ImageSpace M N →L[ℝ] DeblurDualSpace M N i :=
  Fin.cases (motive := fun j ↦ ImageSpace M N →L[ℝ] DeblurDualSpace M N j)
    blurOp (fun _ ↦ discreteGrad M N)

/-- Definitional unfolding of `deblurLinOp`. -/
theorem deblurLinOp_def (M N : ℕ) (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) :
    deblurLinOp M N blurOp =
      Fin.cases (motive := fun j ↦ ImageSpace M N →L[ℝ] DeblurDualSpace M N j)
        blurOp (fun _ ↦ discreteGrad M N) := by rfl

/-- First linear operator component `deblurLinOp M N blurOp 0 = blurOp`. -/
@[simp, grind =] theorem deblurLinOp_zero (M N : ℕ)
    (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) :
    deblurLinOp M N blurOp 0 = blurOp := by rfl

/-- Second linear operator component `deblurLinOp M N blurOp 1 = discreteGrad M N`. -/
@[simp, grind =] theorem deblurLinOp_one (M N : ℕ)
    (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) :
    deblurLinOp M N blurOp 1 = discreteGrad M N := by rfl

/-- Paired nonsmooth dual functionals `(deblurG1 M N b, deblurG2 M N lam)` on
`DeblurDualSpace M N`. -/
noncomputable def deblurG (M N : ℕ) (lam : ℝ) (b : ImageSpace M N) :
    ∀ i : Fin 2, DeblurDualSpace M N i → EReal :=
  Fin.cases (motive := fun j ↦ DeblurDualSpace M N j → EReal)
    (deblurG1 M N b) (fun _ ↦ deblurG2 M N lam)

/-- Definitional unfolding of `deblurG`. -/
theorem deblurG_def (M N : ℕ) (lam : ℝ) (b : ImageSpace M N) :
    deblurG M N lam b =
      Fin.cases (motive := fun j ↦ DeblurDualSpace M N j → EReal)
        (deblurG1 M N b) (fun _ ↦ deblurG2 M N lam) := by rfl

/-- First dual functional component `deblurG M N lam b 0 = deblurG1 M N b`. -/
@[simp, grind =] theorem deblurG_zero (M N : ℕ) (lam : ℝ) (b : ImageSpace M N) :
    deblurG M N lam b 0 = deblurG1 M N b := by rfl

/-- Second dual functional component `deblurG M N lam b 1 = deblurG2 M N lam`. -/
@[simp, grind =] theorem deblurG_one (M N : ℕ) (lam : ℝ) (b : ImageSpace M N) :
    deblurG M N lam b 1 = deblurG2 M N lam := by rfl

/-- Real-valued objective of the TV image deblurring problem (Eq. (85)):
$\|A x - b\|_1 + \lambda (\mathrm{TV}_{\mathrm{iso}}(x) + \|x\|^2)$. -/
noncomputable def deblurTVObj (M N : ℕ) (lam : ℝ)
    (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) (b x : ImageSpace M N) : ℝ :=
  (∑ ij : Fin M × Fin N, |blurOp x ij - b ij|) + lam * (tvIso M N x + ‖x‖ ^ 2)

/-- Definitional unfolding of `deblurTVObj`. -/
theorem deblurTVObj_def (M N : ℕ) (lam : ℝ)
    (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) (b : ImageSpace M N) :
    deblurTVObj M N lam blurOp b = fun x ↦
      (∑ ij : Fin M × Fin N, |blurOp x ij - b ij|) + lam * (tvIso M N x + ‖x‖ ^ 2) := by rfl

/-- Pointwise evaluation of `deblurTVObj`. -/
@[simp, grind =] theorem deblurTVObj_apply (M N : ℕ) (lam : ℝ)
    (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) (b x : ImageSpace M N) :
    deblurTVObj M N lam blurOp b x =
      (∑ ij : Fin M × Fin N, |blurOp x ij - b ij|) + lam * (tvIso M N x + ‖x‖ ^ 2) := by rfl

/-- On `unitBox M N` (for `1 ≤ M`, `1 ≤ N`), the unshifted Problem 2 primal objective equals
`(deblurTVObj M N lam blurOp b x : EReal)`. -/
theorem primalConvexObjUnshifted_deblur_eq_of_mem {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (lam : ℝ) (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) (b : ImageSpace M N)
    {x : ImageSpace M N} (hx : x ∈ unitBox M N) :
    primalConvexObjUnshifted (deblurF M N) (deblurG M N lam b)
        (deblurLinOp M N blurOp) (deblurH M N lam) x =
      (deblurTVObj M N lam blurOp b x : EReal) := by
  have h0 : deblurG M N lam b 0 (deblurLinOp M N blurOp 0 x) = deblurG1 M N b (blurOp x) := by
    rfl
  have h1 : deblurG M N lam b 1 (deblurLinOp M N blurOp 1 x) =
      deblurG2 M N lam (discreteGrad M N x) := by
    rfl
  rw [primalConvexObjUnshifted_apply, deblurF_apply, charIndicator_of_mem hx, zero_add,
    Fin.sum_univ_two, h0, h1, deblurG1_apply, deblurG2_apply, deblurH_apply,
    ← tvIso_eq_coupledNorm_discreteGrad hM hN x, deblurTVObj_apply]
  simp only [← EReal.coe_add]
  congr 1
  ring

/-- Outside `unitBox M N`, the unshifted Problem 2 primal objective takes value `⊤`. -/
theorem primalConvexObjUnshifted_deblur_eq_top_of_notMem {M N : ℕ} (lam : ℝ)
    (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) (b : ImageSpace M N)
    {x : ImageSpace M N} (hx : x ∉ unitBox M N) :
    primalConvexObjUnshifted (deblurF M N) (deblurG M N lam b)
        (deblurLinOp M N blurOp) (deblurH M N lam) x = ⊤ := by
  have h0 : deblurG M N lam b 0 (deblurLinOp M N blurOp 0 x) = deblurG1 M N b (blurOp x) := by
    rfl
  have h1 : deblurG M N lam b 1 (deblurLinOp M N blurOp 1 x) =
      deblurG2 M N lam (discreteGrad M N x) := by
    rfl
  rw [primalConvexObjUnshifted_apply, deblurF_apply, charIndicator_of_notMem hx,
    Fin.sum_univ_two, h0, h1, deblurG1_apply, deblurG2_apply, deblurH_apply,
    ← EReal.coe_add, EReal.top_add_coe, EReal.top_add_coe]

/-- Exact equivalence between Problem 2 unshifted primal optimality and minimization of
`deblurTVObj` over `unitBox M N` (for `1 ≤ M`, `1 ≤ N`). -/
theorem isPrimalConvexSolUnshifted_deblur_iff {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (lam : ℝ) (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) (b x_bar : ImageSpace M N) :
    IsPrimalConvexSolUnshifted (deblurF M N) (deblurG M N lam b)
        (deblurLinOp M N blurOp) (deblurH M N lam) x_bar ↔
      x_bar ∈ unitBox M N ∧ IsMinOn (deblurTVObj M N lam blurOp b) (unitBox M N) x_bar := by
  rw [isPrimalConvexSolUnshifted_iff]
  constructor
  · rintro ⟨hmin, hne_top⟩
    have hx_bar : x_bar ∈ unitBox M N := by
      by_contra hnot
      exact hne_top (primalConvexObjUnshifted_deblur_eq_top_of_notMem lam blurOp b hnot)
    refine ⟨hx_bar, fun y hy ↦ ?_⟩
    have hle := isMinOn_univ_iff.mp hmin y
    rw [primalConvexObjUnshifted_deblur_eq_of_mem hM hN lam blurOp b hx_bar,
      primalConvexObjUnshifted_deblur_eq_of_mem hM hN lam blurOp b hy,
      EReal.coe_le_coe_iff] at hle
    exact hle
  · rintro ⟨hx_bar, hmin⟩
    have hval := primalConvexObjUnshifted_deblur_eq_of_mem hM hN lam blurOp b hx_bar
    refine ⟨isMinOn_univ_iff.mpr fun y ↦ ?_, hval ▸ EReal.coe_ne_top _⟩
    by_cases hy : y ∈ unitBox M N
    · rw [hval, primalConvexObjUnshifted_deblur_eq_of_mem hM hN lam blurOp b hy,
        EReal.coe_le_coe_iff]
      exact hmin hy
    · rw [primalConvexObjUnshifted_deblur_eq_top_of_notMem lam blurOp b hy]
      exact le_top

end DeblurProblemPackaging

/-! ### Unconditional Existence, Uniqueness, Range Qualification, and Lipschitz Bounds -/

section ExistenceUniquenessAndQualification

private lemma convex_unitBox (M N : ℕ) : Convex ℝ (unitBox M N) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitBox_iff] at hx hy ⊢
  intro ij
  have hx' := hx ij
  have hy' := hy ij
  change a * x ij + b * y ij ∈ Set.Icc (0 : ℝ) 1
  exact ⟨by nlinarith [hx'.1, hy'.1], by nlinarith [hx'.2, hy'.2]⟩

private lemma inGamma0_deblurG {M N : ℕ} {lam : ℝ} (hlam : 0 < lam) (b : ImageSpace M N) :
    ∀ i : Fin 2, InGamma0 (deblurG M N lam b i) :=
  Fin.forall_fin_two.mpr ⟨inGamma0_deblurG1 M N b, inGamma0_deblurG2 M N hlam⟩

private lemma deblurG_ne_top (M N : ℕ) (lam : ℝ) (b : ImageSpace M N) :
    ∀ (i : Fin 2) (y : DeblurDualSpace M N i), deblurG M N lam b i y ≠ ⊤ := by
  refine Fin.forall_fin_two.mpr ⟨fun y ↦ ?_, fun yz ↦ ?_⟩
  · rw [deblurG_zero, deblurG1_apply]; exact EReal.coe_ne_top _
  · rw [deblurG_one, deblurG2_apply]; exact EReal.coe_ne_top _

private lemma continuous_sum_finset_tv {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_deblurTVObj {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (lam : ℝ) (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) (b : ImageSpace M N) :
    Continuous (deblurTVObj M N lam blurOp b) := by
  have h1 : Continuous fun x : ImageSpace M N ↦ ∑ ij : Fin M × Fin N, |blurOp x ij - b ij| :=
    continuous_sum_finset_tv Finset.univ _ fun ij _ ↦
      continuous_abs.comp (((EuclideanSpace.proj ij).continuous.comp blurOp.continuous).sub
        continuous_const)
  have h2 : Continuous (tvIso M N) := by
    have heq : tvIso M N = fun x ↦ coupledNorm M N (discreteGrad M N x) :=
      funext (tvIso_eq_coupledNorm_discreteGrad hM hN)
    rw [heq]
    exact (continuous_coupledNorm M N).comp (discreteGrad M N).continuous
  exact h1.add (continuous_const.mul (h2.add (continuous_norm.pow 2)))

private lemma strictConvexOn_norm_sq_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : StrictConvexOn ℝ Set.univ (fun x : H ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    have ha1 : a - a ^ 2 = a * b := by linear_combination -a * hab
    have hb1 : b - b ^ 2 = a * b := by linear_combination -b * hab
    linear_combination ‖x‖ ^ 2 * ha1 + ‖y‖ ^ 2 * hb1
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
  linarith

private lemma strictConvexOn_smul_pos {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} {c : ℝ} (hf : StrictConvexOn ℝ s f) (hc : 0 < c) :
    StrictConvexOn ℝ s fun x ↦ c * f x := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := hf.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hlt ⊢
  nlinarith

/-- The pixel constraint box `[0, 1]^{M × N}` is compact in `ImageSpace M N`. -/
theorem isCompact_unitBox (M N : ℕ) : IsCompact (unitBox M N) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M × Fin N ↦ ℝ)).symm
  have himg : e '' (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) = unitBox M N := by
    ext x
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, mem_unitBox_iff]
    constructor
    · rintro ⟨f, hf, rfl⟩ ij
      exact hf ij
    · intro hx
      refine ⟨e.symm x, fun ij ↦ hx ij, by simp⟩
  rw [← himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous

/-- For `λ > 0`, the TV image deblurring objective `deblurTVObj` is strictly convex on
`ImageSpace M N`. -/
theorem strictConvexOn_deblurTVObj (M N : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) (b : ImageSpace M N) :
    StrictConvexOn ℝ Set.univ (deblurTVObj M N lam blurOp b) := by
  by_cases hMN : 1 ≤ M ∧ 1 ≤ N
  · have hdata : ConvexOn ℝ Set.univ
        (fun x : ImageSpace M N ↦ ∑ ij : Fin M × Fin N, |blurOp x ij - b ij|) := by
      refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ij _ ↦ ?_
      have hsplit : blurOp (s • x + t • y) ij - b ij =
          s * (blurOp x ij - b ij) + t * (blurOp y ij - b ij) := by
        rw [map_add, map_smul, map_smul]
        change s * blurOp x ij + t * blurOp y ij - b ij = _
        linear_combination b ij * hst
      rw [hsplit]
      calc |s * (blurOp x ij - b ij) + t * (blurOp y ij - b ij)|
          ≤ |s * (blurOp x ij - b ij)| + |t * (blurOp y ij - b ij)| := abs_add_le _ _
        _ = s * |blurOp x ij - b ij| + t * |blurOp y ij - b ij| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    have htv : ConvexOn ℝ Set.univ (fun x : ImageSpace M N ↦ lam * tvIso M N x) := by
      have heq : (fun x : ImageSpace M N ↦ lam * tvIso M N x) =
          fun x ↦ lam * coupledNorm M N (discreteGrad M N x) :=
        funext fun x ↦ by rw [tvIso_eq_coupledNorm_discreteGrad hMN.1 hMN.2]
      rw [heq]
      exact ((convexOn_coupledNorm M N).comp_linearMap (discreteGrad M N).toLinearMap).smul hlam.le
    have hquad : StrictConvexOn ℝ Set.univ (fun x : ImageSpace M N ↦ lam * ‖x‖ ^ 2) :=
      strictConvexOn_smul_pos strictConvexOn_norm_sq_hilbert hlam
    have hsum : deblurTVObj M N lam blurOp b =
        (fun x ↦ lam * ‖x‖ ^ 2) +
          ((fun x ↦ ∑ ij : Fin M × Fin N, |blurOp x ij - b ij|) +
            (fun x ↦ lam * tvIso M N x)) := by
      ext x
      simp only [Pi.add_apply, deblurTVObj_apply]
      ring
    rw [hsum]
    exact hquad.add_convexOn (hdata.add htv)
  · have hemp : IsEmpty (Fin M × Fin N) := by
      rw [not_and_or] at hMN
      rcases hMN with hM0 | hN0
      · have h0 : M = 0 := by omega
        subst h0
        exact inferInstance
      · have h0 : N = 0 := by omega
        subst h0
        exact inferInstance
    refine ⟨convex_univ, fun x _ y _ hxy ↦ ?_⟩
    exfalso
    exact hxy (by ext ij; exact hemp.elim ij)

/-- Unconditional existence and uniqueness of the TV image deblurring solution for `1 ≤ M`,
`1 ≤ N`, `λ > 0`, arbitrary `blurOp`, and arbitrary observed image `b`. -/
theorem existsUnique_deblurTV_sol {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {lam : ℝ}
    (hlam : 0 < lam) (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) (b : ImageSpace M N) :
    ∃! x_star : ImageSpace M N,
      IsPrimalConvexSolUnshifted (deblurF M N) (deblurG M N lam b)
        (deblurLinOp M N blurOp) (deblurH M N lam) x_star := by
  have hne : (unitBox M N).Nonempty := ⟨0, mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨x_star, hx_mem, hx_min⟩ := (isCompact_unitBox M N).exists_isMinOn hne
    (continuous_deblurTVObj hM hN lam blurOp b).continuousOn
  refine ⟨x_star, (isPrimalConvexSolUnshifted_deblur_iff hM hN lam blurOp b x_star).mpr
    ⟨hx_mem, hx_min⟩, fun y hy ↦ ?_⟩
  obtain ⟨hy_mem, hy_min⟩ :=
    (isPrimalConvexSolUnshifted_deblur_iff hM hN lam blurOp b y).mp hy
  have hsc : StrictConvexOn ℝ (unitBox M N) (deblurTVObj M N lam blurOp b) :=
    (strictConvexOn_deblurTVObj M N hlam blurOp b).subset (Set.subset_univ _) (convex_unitBox M N)
  exact hsc.eq_of_isMinOn hy_min hx_min hy_mem hx_mem

/-- Exact gradient formula $\nabla h(x) = (2\lambda) x$ for `deblurH M N lam`. -/
theorem gradient_deblurH (M N : ℕ) (lam : ℝ) (x : ImageSpace M N) :
    gradient (deblurH M N lam) x = (2 * lam) • x :=
  (hasGradientAt_deblurH M N lam x).gradient

/-- Automatic Attouch–Brezis range qualification for TV image deblurring (`z = 0`, `r = 0`)
via Remark 14(ii) (`range_qualification_unshifted_of_forall_ne_top`), requiring no external
qualification or solvability hypotheses. -/
theorem deblurTV_mem_operatorRange {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {lam : ℝ}
    (hlam : 0 < lam) (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) (b : ImageSpace M N) :
    (0 : ImageSpace M N) ∈ operatorRange (compositeInclusionOp
      (TauCeti.subdifferential (innerₗ (ImageSpace M N)) (deblurF M N))
      (fun i ↦ TauCeti.subdifferential (innerₗ (DeblurDualSpace M N i)) (deblurG M N lam b i))
      (deblurLinOp M N blurOp) 0 (gradient (deblurH M N lam))) :=
  range_qualification_unshifted_of_forall_ne_top (inGamma0_deblurF M N)
    (inGamma0_deblurG hlam b) (deblurG_ne_top M N lam b) (convexOn_deblurH M N hlam)
    (fun x ↦ (hasGradientAt_deblurH M N lam x).differentiableAt)
    (let ⟨x_star, hx, _⟩ := existsUnique_deblurTV_sol hM hN hlam blurOp b; ⟨x_star, hx⟩)

/-- Composite Lipschitz bound $\beta \le 2\lambda + \sqrt{\|A\|^2 + 8}$ for TV deblurring. -/
theorem primalDualBeta_deblur_le (M N : ℕ) (lam : ℝ)
    (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) :
    primalDualBeta (2 * lam) (deblurLinOp M N blurOp) ≤
      2 * lam + Real.sqrt (‖blurOp‖ ^ 2 + 8) := by
  rw [primalDualBeta_def, Fin.sum_univ_two, deblurLinOp_zero, deblurLinOp_one]
  exact add_le_add_right (Real.sqrt_le_sqrt (add_le_add_right (opNorm_discreteGrad_sq_le M N) _)) _

/-- Unit-norm blur bound $\beta \le 2\lambda + 3$ (matching $\beta = 2\lambda + \sqrt{9}$ in
Section 6 whenever $\|A\| \le 1$). -/
theorem primalDualBeta_deblur_le_of_opNorm_le_one (M N : ℕ) (lam : ℝ)
    {blurOp : ImageSpace M N →L[ℝ] ImageSpace M N} (hA : ‖blurOp‖ ≤ 1) :
    primalDualBeta (2 * lam) (deblurLinOp M N blurOp) ≤ 2 * lam + 3 := by
  have hsq : ‖blurOp‖ ^ 2 + 8 ≤ 9 := by
    have h1 : ‖blurOp‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
    linarith
  have hrt : Real.sqrt (‖blurOp‖ ^ 2 + 8) ≤ 3 :=
    (Real.sqrt_le_sqrt hsq).trans_eq (by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  linarith [hrt, primalDualBeta_deblur_le M N lam blurOp]

end ExistenceUniquenessAndQualification

/-! ### Variable-Metric and Scalar-Metric TV Image Deblurring Convergence -/

section DeblurConvergence

private lemma deblurH_grad_lip {M N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x y : ImageSpace M N) :
    ‖gradient (deblurH M N lam) x - gradient (deblurH M N lam) y‖ ≤ (2 * lam) * ‖x - y‖ := by
  rw [gradient_deblurH, gradient_deblurH]
  exact norm_grad_deblurH_sub_le M N hlam x y

private lemma deblur_lam_lt_beta {M N : ℕ} {lam μ lam_step : ℝ} (hlam : 0 < lam)
    (hμ : 0 < μ) (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N)
    (hstep : lam_step < 1 / (Real.sqrt 10 * μ * (2 * lam + Real.sqrt (‖blurOp‖ ^ 2 + 8)))) :
    lam_step < 1 / (Real.sqrt 10 * μ * primalDualBeta (2 * lam) (deblurLinOp M N blurOp)) := by
  have hbeta_pos : 0 < primalDualBeta (2 * lam) (deblurLinOp M N blurOp) :=
    primalDualBeta_pos (by positivity) _
  have hle : Real.sqrt 10 * μ * primalDualBeta (2 * lam) (deblurLinOp M N blurOp) ≤
      Real.sqrt 10 * μ * (2 * lam + Real.sqrt (‖blurOp‖ ^ 2 + 8)) :=
    mul_le_mul_of_nonneg_left (primalDualBeta_deblur_le M N lam blurOp) (by positivity)
  exact lt_of_lt_of_le hstep (one_div_le_one_div_of_le (by positivity) hle)

/-- End-to-end variable-metric primal-dual convergence for TV image deblurring (Eq. (85)):
for any `1 ≤ M`, `1 ≤ N`, `λ > 0`, blur operator `blurOp`, blurred image `b`, bounded positive
self-adjoint metrics `U`, `U_dual`, summable errors, and step sizes below
`(√10 μ (2λ + √(‖A‖² + 8)))⁻¹`, the step residuals are square-summable and both primal iterates
`(x_n)`, `(p_{1,n})` converge in norm to the unique minimizer `x_star ∈ [0, 1]^{M × N}` of
`deblurTVObj`, while dual iterates `(v_n)`, `(p_{2,n})` converge in norm to a dual solution `v_bar`
with zero duality gap. -/
theorem deblurTV_varMetric_convergence {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {lam : ℝ}
    (hlam : 0 < lam) (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) (b : ImageSpace M N)
    {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) {η₀ : ℕ → ℝ} (hη₀_nn : ∀ n, 0 ≤ η₀ n)
    (hη₀_sum : Summable η₀) {η_dual : ∀ _ : Fin 2, ℕ → ℝ}
    (hηd_nn : ∀ i n, 0 ≤ η_dual i n) (hηd_sum : ∀ i, Summable (η_dual i))
    {U : ℕ → ImageSpace M N →L[ℝ] ImageSpace M N}
    (hU : ∀ n, InPosSelfAdjointCone α (U n)) (hU_norm : ∀ n, ‖U n‖ ≤ μ)
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η₀ n) • U (n + 1)))
    {U_dual : ∀ i : Fin 2, ℕ → DeblurDualSpace M N i →L[ℝ] DeblurDualSpace M N i}
    (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n)) (hUd_norm : ∀ i n, ‖U_dual i n‖ ≤ μ)
    (hUd_step : ∀ i n, LoewnerLE (U_dual i n) ((1 + η_dual i n) • U_dual i (n + 1)))
    {γ : ℕ → ℝ} {lam_step : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam_step)
    (hlam_step :
      lam_step < 1 / (Real.sqrt 10 * μ * (2 * lam + Real.sqrt (‖blurOp‖ ^ 2 + 8))))
    (hγ_liminf : 0 < Filter.liminf γ atTop) {a1 b1 c1 : ℕ → ImageSpace M N}
    (ha1 : Summable (fun n ↦ ‖a1 n‖)) (hb1 : Summable (fun n ↦ ‖b1 n‖))
    (hc1 : Summable (fun n ↦ ‖c1 n‖))
    {a2 b2 c2 : ∀ i : Fin 2, ℕ → DeblurDualSpace M N i}
    (ha2 : ∀ i, Summable (fun n ↦ ‖a2 i n‖)) (hb2 : ∀ i, Summable (fun n ↦ ‖b2 i n‖))
    (hc2 : ∀ i, Summable (fun n ↦ ‖c2 i n‖))
    (x₀ : ImageSpace M N) (v₀_init : PiLp 2 (DeblurDualSpace M N))
    (p1_init : ImageSpace M N) (p2_init : PiLp 2 (DeblurDualSpace M N)) :
    let f := deblurF M N
    let g := deblurG M N lam b
    let L := deblurLinOp M N blurOp
    let h := deblurH M N lam
    let x := primalDualConvexX 0 f g L 0 h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    let v := primalDualConvexV 0 f g L 0 h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    let p1 := primalDualConvexP1 0 f g L 0 h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    let p2 := primalDualConvexP2 0 f g L 0 h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (x_star : ImageSpace M N) (v_bar : PiLp 2 (DeblurDualSpace M N)),
        x_star ∈ unitBox M N ∧ IsMinOn (deblurTVObj M N lam blurOp b) (unitBox M N) x_star ∧
        (∀ y ∈ unitBox M N,
          IsMinOn (deblurTVObj M N lam blurOp b) (unitBox M N) y → y = x_star) ∧
        IsPrimalConvexSolUnshifted f g L h x_star ∧ IsDualConvexSolUnshifted f g L h v_bar ∧
        primalConvexObjUnshifted f g L h x_star + dualConvexObjUnshifted f g L h v_bar = 0 ∧
        (Tendsto x atTop (𝓝 x_star) ∧ Tendsto p1 atTop (𝓝 x_star)) ∧
        ∀ i : Fin 2, Tendsto (fun n ↦ v n i) atTop (𝓝 (v_bar i)) ∧
          Tendsto (fun n ↦ p2 n i) atTop (𝓝 (v_bar i)) := by
  intro f g L h x v p1 p2
  have hf := inGamma0_deblurF M N
  have hg := inGamma0_deblurG hlam b
  have hconv := convexOn_deblurH M N hlam
  have hdiff : Differentiable ℝ h := fun w ↦ (hasGradientAt_deblurH M N lam w).differentiableAt
  have hz := deblurTV_mem_operatorRange hM hN hlam blurOp b
  have hlam_lt := deblur_lam_lt_beta hlam hμ blurOp hlam_step
  obtain ⟨hsums, x_star, v_bar, hp_sol, hd_sol, ⟨hkt1, hkt2⟩, ⟨hx_w, hp1_w⟩, hdual_w⟩ :=
    primalDualConvex_convergence_unshifted_of_opNorm_le hf hg (by positivity : 0 < 2 * lam)
      hconv hdiff (deblurH_grad_lip hlam) hz hα hμ hη₀_nn hη₀_sum hηd_nn hηd_sum hU hU_norm
      hU_step hUd hUd_norm hUd_step hγ_pos hγ_le hlam_lt hγ_liminf ha1 hb1 hc1 ha2 hb2 hc2 x₀
      v₀_init p1_init p2_init
  rw [← zero_sub] at hkt1
  have hkt2' : ∀ i, L i x_star - 0 ∈ TauCeti.subdifferential (innerₗ (DeblurDualSpace M N i))
      (TauCeti.fenchelConjugate (innerₗ (DeblurDualSpace M N i)) (g i)) (v_bar i) :=
    fun i ↦ by simpa using hkt2 i
  obtain ⟨_, _, hgap⟩ := primal_dual_convex_sol_of_kuhn_tucker hf hg hconv hdiff hkt1 hkt2'
  rw [show (fun i : Fin 2 ↦ (0 : DeblurDualSpace M N i)) = 0 from rfl,
    primalConvexObj_zero, dualConvexObj_zero] at hgap
  obtain ⟨hx_mem, hx_min⟩ :=
    (isPrimalConvexSolUnshifted_deblur_iff hM hN lam blurOp b x_star).mp hp_sol
  obtain ⟨x_uniq, _, huniq⟩ := existsUnique_deblurTV_sol hM hN hlam blurOp b
  have hx_eq : x_star = x_uniq := huniq x_star hp_sol
  have hmin_uniq : ∀ y ∈ unitBox M N,
      IsMinOn (deblurTVObj M N lam blurOp b) (unitBox M N) y → y = x_star := by
    intro y hy_mem hy_min
    have hy_sol := (isPrimalConvexSolUnshifted_deblur_iff hM hN lam blurOp b y).mpr
      ⟨hy_mem, hy_min⟩
    exact (huniq y hy_sol).trans hx_eq.symm
  refine ⟨hsums, x_star, v_bar, hx_mem, hx_min, hmin_uniq, hp_sol, hd_sol, hgap,
    ⟨tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_w,
      tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hp1_w⟩,
    fun i ↦ ⟨tendsto_of_tendsto_toWeakSpace_of_finiteDimensional (hdual_w i).1,
      tendsto_of_tendsto_toWeakSpace_of_finiteDimensional (hdual_w i).2⟩⟩

/-- Scalar primal variable metric $U_n = \tau_n \mathrm{Id}$ on `ImageSpace M N`. -/
noncomputable def deblurScalarU (M N : ℕ) (τ : ℕ → ℝ) (n : ℕ) :
    ImageSpace M N →L[ℝ] ImageSpace M N :=
  τ n • ContinuousLinearMap.id ℝ (ImageSpace M N)

/-- Definitional unfolding of `deblurScalarU`. -/
theorem deblurScalarU_def (M N : ℕ) (τ : ℕ → ℝ) (n : ℕ) :
    deblurScalarU M N τ n = τ n • ContinuousLinearMap.id ℝ (ImageSpace M N) := by rfl

/-- Pointwise evaluation of `deblurScalarU`. -/
@[simp, grind =] theorem deblurScalarU_apply (M N : ℕ) (τ : ℕ → ℝ) (n : ℕ)
    (x : ImageSpace M N) : deblurScalarU M N τ n x = τ n • x := by rfl

/-- Scalar dual variable metric family $U_{1,n} = \sigma_{1,n} \mathrm{Id}$ and
$U_{2,n} = \sigma_{2,n} \mathrm{Id}$ on `DeblurDualSpace M N`. -/
noncomputable def deblurScalarUDual (M N : ℕ) (σ₁ σ₂ : ℕ → ℝ) :
    ∀ i : Fin 2, ℕ → DeblurDualSpace M N i →L[ℝ] DeblurDualSpace M N i :=
  Fin.cases (motive := fun j ↦ ℕ → DeblurDualSpace M N j →L[ℝ] DeblurDualSpace M N j)
    (deblurScalarU M N σ₁)
    (fun _ n ↦ σ₂ n • ContinuousLinearMap.id ℝ (GradFieldSpace M N))

/-- Definitional unfolding of `deblurScalarUDual`. -/
theorem deblurScalarUDual_def (M N : ℕ) (σ₁ σ₂ : ℕ → ℝ) :
    deblurScalarUDual M N σ₁ σ₂ =
      Fin.cases (motive := fun j ↦ ℕ → DeblurDualSpace M N j →L[ℝ] DeblurDualSpace M N j)
        (deblurScalarU M N σ₁)
        (fun _ n ↦ σ₂ n • ContinuousLinearMap.id ℝ (GradFieldSpace M N)) := by rfl

/-- First dual metric component `deblurScalarUDual M N σ₁ σ₂ 0 n = σ₁ n • Id`. -/
@[simp, grind =] theorem deblurScalarUDual_zero (M N : ℕ) (σ₁ σ₂ : ℕ → ℝ) (n : ℕ) :
    deblurScalarUDual M N σ₁ σ₂ 0 n = σ₁ n • ContinuousLinearMap.id ℝ (ImageSpace M N) := by rfl

/-- Second dual metric component `deblurScalarUDual M N σ₁ σ₂ 1 n = σ₂ n • Id`. -/
@[simp, grind =] theorem deblurScalarUDual_one (M N : ℕ) (σ₁ σ₂ : ℕ → ℝ) (n : ℕ) :
    deblurScalarUDual M N σ₁ σ₂ 1 n = σ₂ n • ContinuousLinearMap.id ℝ (GradFieldSpace M N) := by rfl

/-- Closed-form primal proximity update in the scalar-metric regime $U_n = \tau_n \mathrm{Id}$
($\tau_n, \gamma_n > 0$): $p_{1,n} = P_{[0, 1]^{M \times N}}(y_{1,n}) + b_{1,n}$. -/
theorem deblurScalar_p1_eq (M N : ℕ) (lam : ℝ) (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N)
    (b : ImageSpace M N) (τ σ₁ σ₂ γ : ℕ → ℝ) (a1 b1 c1 : ℕ → ImageSpace M N)
    (a2 b2 c2 : ∀ i : Fin 2, ℕ → DeblurDualSpace M N i) (x₀ : ImageSpace M N)
    (v₀_init : PiLp 2 (DeblurDualSpace M N)) (p1_init : ImageSpace M N)
    (p2_init : PiLp 2 (DeblurDualSpace M N)) {n : ℕ} (hτ : 0 < τ n) (hγ : 0 < γ n) :
    primalDualConvexP1 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
        (deblurH M N lam) (deblurScalarU M N τ) (deblurScalarUDual M N σ₁ σ₂)
        γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init n =
      unitBoxProj M N (primalDualConvexY1 0 (deblurF M N) (deblurG M N lam b)
        (deblurLinOp M N blurOp) 0 (deblurH M N lam) (deblurScalarU M N τ)
        (deblurScalarUDual M N σ₁ σ₂) γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init n) +
      b1 n := by
  rw [primalDualConvexP1_apply, deblurScalarU_def, map_zero, smul_zero, add_zero]
  have hpair := metricProx_scalar_deblurF M N hτ hγ
    (primalDualConvexY1 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
      (deblurH M N lam) (deblurScalarU M N τ) (deblurScalarUDual M N σ₁ σ₂) γ a1 b1 c1 a2 b2 c2
      x₀ v₀_init p1_init p2_init n)
  rw [hpair.1.trans hpair.2]

/-- Closed-form first dual proximity update in the scalar-metric regime
$U_{1,n} = \sigma_{1,n} \mathrm{Id}$ ($\sigma_{1,n}, \gamma_n > 0$):
$p_{2,0,n} = P_{[-1, 1]^{M \times N}}(y_{2,0,n} - \sigma_{1,n}\gamma_n b) + b_{2,0,n}$. -/
theorem deblurScalar_p2_zero_eq (M N : ℕ) (lam : ℝ)
    (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) (b : ImageSpace M N)
    (τ σ₁ σ₂ γ : ℕ → ℝ) (a1 b1 c1 : ℕ → ImageSpace M N)
    (a2 b2 c2 : ∀ i : Fin 2, ℕ → DeblurDualSpace M N i) (x₀ : ImageSpace M N)
    (v₀_init : PiLp 2 (DeblurDualSpace M N)) (p1_init : ImageSpace M N)
    (p2_init : PiLp 2 (DeblurDualSpace M N)) {n : ℕ} (hσ₁ : 0 < σ₁ n) (hγ : 0 < γ n) :
    primalDualConvexP2 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
        (deblurH M N lam) (deblurScalarU M N τ) (deblurScalarUDual M N σ₁ σ₂)
        γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init n 0 =
      symmUnitBoxProj M N (primalDualConvexY2 0 (deblurF M N) (deblurG M N lam b)
        (deblurLinOp M N blurOp) 0 (deblurH M N lam) (deblurScalarU M N τ)
        (deblurScalarUDual M N σ₁ σ₂) γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init n 0 -
        (σ₁ n * γ n) • b) +
      b2 0 n := by
  let y2₀ : ImageSpace M N :=
    primalDualConvexY2 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
      (deblurH M N lam) (deblurScalarU M N τ) (deblurScalarUDual M N σ₁ σ₂) γ a1 b1 c1 a2 b2 c2
      x₀ v₀_init p1_init p2_init n 0
  have hp2 : primalDualConvexP2 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
      (deblurH M N lam) (deblurScalarU M N τ) (deblurScalarUDual M N σ₁ σ₂) γ a1 b1 c1 a2 b2 c2
      x₀ v₀_init p1_init p2_init n 0 =
      metricProx (posConeInv (σ₁ n • ContinuousLinearMap.id ℝ (ImageSpace M N)))
        (fun w ↦ (γ n : EReal) *
          TauCeti.fenchelConjugate (innerₗ (ImageSpace M N)) (deblurG1 M N b) w) y2₀ +
      b2 0 n := by
    rw [primalDualConvexP2_apply]
    change metricProx (posConeInv (σ₁ n • ContinuousLinearMap.id ℝ (ImageSpace M N)))
        (fun w ↦ (γ n : EReal) *
          TauCeti.fenchelConjugate (innerₗ (ImageSpace M N)) (deblurG1 M N b) w)
        (y2₀ - γ n • (σ₁ n • ContinuousLinearMap.id ℝ (ImageSpace M N)) 0) + b2 0 n = _
    rw [map_zero, smul_zero, sub_zero]
  have hpair := metricProx_scalar_fenchelConjugate_deblurG1 M N b hσ₁ hγ y2₀
  exact hp2.trans (congrArg (· + b2 0 n) (hpair.1.trans hpair.2))

/-- Closed-form second dual proximity update in the scalar-metric regime
$U_{2,n} = \sigma_{2,n} \mathrm{Id}$ ($\lambda, \sigma_{2,n}, \gamma_n > 0$):
$p_{2,1,n} = P_S(y_{2,1,n}) + b_{2,1,n}$. -/
theorem deblurScalar_p2_one_eq (M N : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) (b : ImageSpace M N)
    (τ σ₁ σ₂ γ : ℕ → ℝ) (a1 b1 c1 : ℕ → ImageSpace M N)
    (a2 b2 c2 : ∀ i : Fin 2, ℕ → DeblurDualSpace M N i) (x₀ : ImageSpace M N)
    (v₀_init : PiLp 2 (DeblurDualSpace M N)) (p1_init : ImageSpace M N)
    (p2_init : PiLp 2 (DeblurDualSpace M N)) {n : ℕ} (hσ₂ : 0 < σ₂ n) (hγ : 0 < γ n) :
    primalDualConvexP2 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
        (deblurH M N lam) (deblurScalarU M N τ) (deblurScalarUDual M N σ₁ σ₂)
        γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init n 1 =
      coupledDualBallProj M N lam (primalDualConvexY2 0 (deblurF M N) (deblurG M N lam b)
        (deblurLinOp M N blurOp) 0 (deblurH M N lam) (deblurScalarU M N τ)
        (deblurScalarUDual M N σ₁ σ₂) γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init n 1) +
      b2 1 n := by
  let y2₁ : GradFieldSpace M N :=
    primalDualConvexY2 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
      (deblurH M N lam) (deblurScalarU M N τ) (deblurScalarUDual M N σ₁ σ₂) γ a1 b1 c1 a2 b2 c2
      x₀ v₀_init p1_init p2_init n 1
  have hp2 : primalDualConvexP2 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
      (deblurH M N lam) (deblurScalarU M N τ) (deblurScalarUDual M N σ₁ σ₂) γ a1 b1 c1 a2 b2 c2
      x₀ v₀_init p1_init p2_init n 1 =
      metricProx (posConeInv (σ₂ n • ContinuousLinearMap.id ℝ (GradFieldSpace M N)))
        (fun w ↦ (γ n : EReal) *
          TauCeti.fenchelConjugate (innerₗ (GradFieldSpace M N)) (deblurG2 M N lam) w) y2₁ +
      b2 1 n := by
    rw [primalDualConvexP2_apply]
    change metricProx (posConeInv (σ₂ n • ContinuousLinearMap.id ℝ (GradFieldSpace M N)))
        (fun w ↦ (γ n : EReal) *
          TauCeti.fenchelConjugate (innerₗ (GradFieldSpace M N)) (deblurG2 M N lam) w)
        (y2₁ - γ n • (σ₂ n • ContinuousLinearMap.id ℝ (GradFieldSpace M N)) 0) + b2 1 n = _
    rw [map_zero, smul_zero, sub_zero]
  have hpair := metricProx_scalar_fenchelConjugate_deblurG2 M N hlam hσ₂ hγ y2₁
  exact hp2.trans (congrArg (· + b2 1 n) (hpair.1.trans hpair.2))

private lemma scalar_cone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {α c : ℝ} (hα : 0 < α) (hc : α ≤ c) :
    InPosSelfAdjointCone α (c • ContinuousLinearMap.id ℝ H) :=
  ((inPosSelfAdjointCone_id (H := H)).smul (hα.trans_le hc).le).mono (by simpa using hc)

private lemma scalar_opNorm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α μ c : ℝ} (hα : 0 < α) (hc_low : α ≤ c) (hc_up : c ≤ μ) :
    ‖c • ContinuousLinearMap.id ℝ H‖ ≤ μ := by
  rw [norm_smul, Real.norm_of_nonneg (hα.trans_le hc_low).le]
  calc c * ‖ContinuousLinearMap.id ℝ H‖ ≤ c * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (hα.trans_le hc_low).le
    _ = c := mul_one c
    _ ≤ μ := hc_up

private lemma scalar_loewner_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c₀ c₁ η : ℝ} (hc : c₀ ≤ (1 + η) * c₁) :
    LoewnerLE (c₀ • ContinuousLinearMap.id ℝ H) ((1 + η) • (c₁ • ContinuousLinearMap.id ℝ H)) :=
  fun x ↦ by
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖)

/-- Inexact scalar-metric convergence for TV image deblurring (covering Section 6, Tables 4–5):
with $U_n = \tau_n \mathrm{Id}$, $U_{1,n} = \sigma_{1,n} \mathrm{Id}$, $U_{2,n} = \sigma_{2,n}
\mathrm{Id}$ bounded in $[\alpha, \mu]$ satisfying quasi-monotone step conditions, summable
errors, and step sizes below $(\sqrt{10}\mu(2\lambda + \sqrt{\|A\|^2 + 8}))^{-1}$, the
iterates converge in norm to the unique TV-deblurring solution. -/
theorem deblurTV_scalarMetric_convergence {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {lam : ℝ}
    (hlam : 0 < lam) (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N) (b : ImageSpace M N)
    {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) {τ σ₁ σ₂ η₀ η₁ η₂ : ℕ → ℝ}
    (hτ_low : ∀ n, α ≤ τ n) (hτ_up : ∀ n, τ n ≤ μ)
    (hσ₁_low : ∀ n, α ≤ σ₁ n) (hσ₁_up : ∀ n, σ₁ n ≤ μ)
    (hσ₂_low : ∀ n, α ≤ σ₂ n) (hσ₂_up : ∀ n, σ₂ n ≤ μ)
    (hη₀_nn : ∀ n, 0 ≤ η₀ n) (hη₀_sum : Summable η₀)
    (hη₁_nn : ∀ n, 0 ≤ η₁ n) (hη₁_sum : Summable η₁)
    (hη₂_nn : ∀ n, 0 ≤ η₂ n) (hη₂_sum : Summable η₂)
    (hτ_step : ∀ n, τ n ≤ (1 + η₀ n) * τ (n + 1))
    (hσ₁_step : ∀ n, σ₁ n ≤ (1 + η₁ n) * σ₁ (n + 1))
    (hσ₂_step : ∀ n, σ₂ n ≤ (1 + η₂ n) * σ₂ (n + 1))
    {γ : ℕ → ℝ} {lam_step : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam_step)
    (hlam_step :
      lam_step < 1 / (Real.sqrt 10 * μ * (2 * lam + Real.sqrt (‖blurOp‖ ^ 2 + 8))))
    (hγ_liminf : 0 < Filter.liminf γ atTop) {a1 b1 c1 : ℕ → ImageSpace M N}
    (ha1 : Summable (fun n ↦ ‖a1 n‖)) (hb1 : Summable (fun n ↦ ‖b1 n‖))
    (hc1 : Summable (fun n ↦ ‖c1 n‖))
    {a2 b2 c2 : ∀ i : Fin 2, ℕ → DeblurDualSpace M N i}
    (ha2 : ∀ i, Summable (fun n ↦ ‖a2 i n‖)) (hb2 : ∀ i, Summable (fun n ↦ ‖b2 i n‖))
    (hc2 : ∀ i, Summable (fun n ↦ ‖c2 i n‖))
    (x₀ : ImageSpace M N) (v₀_init : PiLp 2 (DeblurDualSpace M N))
    (p1_init : ImageSpace M N) (p2_init : PiLp 2 (DeblurDualSpace M N)) :
    let U := deblurScalarU M N τ
    let U_dual := deblurScalarUDual M N σ₁ σ₂
    let x := primalDualConvexX 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
      (deblurH M N lam) U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    let v := primalDualConvexV 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
      (deblurH M N lam) U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    let p1 := primalDualConvexP1 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
      (deblurH M N lam) U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    let p2 := primalDualConvexP2 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
      (deblurH M N lam) U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (x_star : ImageSpace M N) (v_bar : PiLp 2 (DeblurDualSpace M N)),
        x_star ∈ unitBox M N ∧ IsMinOn (deblurTVObj M N lam blurOp b) (unitBox M N) x_star ∧
        (∀ y ∈ unitBox M N,
          IsMinOn (deblurTVObj M N lam blurOp b) (unitBox M N) y → y = x_star) ∧
        IsDualConvexSolUnshifted (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp)
          (deblurH M N lam) v_bar ∧
        primalConvexObjUnshifted (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp)
          (deblurH M N lam) x_star + dualConvexObjUnshifted (deblurF M N) (deblurG M N lam b)
          (deblurLinOp M N blurOp) (deblurH M N lam) v_bar = 0 ∧
        (Tendsto x atTop (𝓝 x_star) ∧ Tendsto p1 atTop (𝓝 x_star)) ∧
        ∀ i : Fin 2, Tendsto (fun n ↦ v n i) atTop (𝓝 (v_bar i)) ∧
          Tendsto (fun n ↦ p2 n i) atTop (𝓝 (v_bar i)) := by
  let η_dual : Fin 2 → ℕ → ℝ := Fin.cases η₁ (fun _ ↦ η₂)
  have hηd_nn : ∀ i n, 0 ≤ η_dual i n :=
    Fin.forall_fin_two.mpr ⟨hη₁_nn, hη₂_nn⟩
  have hηd_sum : ∀ i, Summable (η_dual i) :=
    Fin.forall_fin_two.mpr ⟨hη₁_sum, hη₂_sum⟩
  have hUd : ∀ i n, InPosSelfAdjointCone α (deblurScalarUDual M N σ₁ σ₂ i n) :=
    Fin.forall_fin_two.mpr
      ⟨fun n ↦ scalar_cone (H := ImageSpace M N) hα (hσ₁_low n),
       fun n ↦ scalar_cone (H := GradFieldSpace M N) hα (hσ₂_low n)⟩
  have hUd_norm : ∀ i n, ‖deblurScalarUDual M N σ₁ σ₂ i n‖ ≤ μ :=
    Fin.forall_fin_two.mpr
      ⟨fun n ↦ scalar_opNorm_le hα (hσ₁_low n) (hσ₁_up n),
       fun n ↦ scalar_opNorm_le hα (hσ₂_low n) (hσ₂_up n)⟩
  have hUd_step : ∀ i n, LoewnerLE (deblurScalarUDual M N σ₁ σ₂ i n)
      ((1 + η_dual i n) • deblurScalarUDual M N σ₁ σ₂ i (n + 1)) :=
    Fin.forall_fin_two.mpr
      ⟨fun n ↦ scalar_loewner_step (H := ImageSpace M N) (hσ₁_step n),
       fun n ↦ scalar_loewner_step (H := GradFieldSpace M N) (hσ₂_step n)⟩
  obtain ⟨hsums, x_star, v_bar, hx_mem, hx_min, huniq, -, hd_sol, hgap, hlim_p, hlim_d⟩ :=
    deblurTV_varMetric_convergence hM hN hlam blurOp b hα hμ hη₀_nn hη₀_sum hηd_nn hηd_sum
      (fun n ↦ scalar_cone hα (hτ_low n))
      (fun n ↦ scalar_opNorm_le hα (hτ_low n) (hτ_up n))
      (fun n ↦ scalar_loewner_step (hτ_step n))
      hUd hUd_norm hUd_step hγ_pos hγ_le hlam_step hγ_liminf ha1 hb1 hc1 ha2 hb2 hc2 x₀ v₀_init
      p1_init p2_init
  exact ⟨hsums, x_star, v_bar, hx_mem, hx_min, huniq, hd_sol, hgap, hlim_p, hlim_d⟩

/-- Error-free scalar-metric convergence for TV image deblurring (covering Section 6, Tables 1–3)
under the relaxed step-size ceiling
$\lambda_{\mathrm{step}} < (2\mu(2\lambda + \sqrt{\|A\|^2 + 8}))^{-1}$. -/
theorem deblurTV_scalarMetric_errorFree_convergence {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {lam : ℝ} (hlam : 0 < lam) (blurOp : ImageSpace M N →L[ℝ] ImageSpace M N)
    (b : ImageSpace M N) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    {τ σ₁ σ₂ η₀ η₁ η₂ : ℕ → ℝ}
    (hτ_low : ∀ n, α ≤ τ n) (hτ_up : ∀ n, τ n ≤ μ)
    (hσ₁_low : ∀ n, α ≤ σ₁ n) (hσ₁_up : ∀ n, σ₁ n ≤ μ)
    (hσ₂_low : ∀ n, α ≤ σ₂ n) (hσ₂_up : ∀ n, σ₂ n ≤ μ)
    (hη₀_nn : ∀ n, 0 ≤ η₀ n) (hη₀_sum : Summable η₀)
    (hη₁_nn : ∀ n, 0 ≤ η₁ n) (hη₁_sum : Summable η₁)
    (hη₂_nn : ∀ n, 0 ≤ η₂ n) (hη₂_sum : Summable η₂)
    (hτ_step : ∀ n, τ n ≤ (1 + η₀ n) * τ (n + 1))
    (hσ₁_step : ∀ n, σ₁ n ≤ (1 + η₁ n) * σ₁ (n + 1))
    (hσ₂_step : ∀ n, σ₂ n ≤ (1 + η₂ n) * σ₂ (n + 1))
    {γ : ℕ → ℝ} {lam_step : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam_step)
    (hlam_step :
      lam_step < 1 / (2 * μ * (2 * lam + Real.sqrt (‖blurOp‖ ^ 2 + 8))))
    (hγ_liminf : 0 < Filter.liminf γ atTop)
    (x₀ : ImageSpace M N) (v₀_init : PiLp 2 (DeblurDualSpace M N))
    (p1_init : ImageSpace M N) (p2_init : PiLp 2 (DeblurDualSpace M N)) :
    let U := deblurScalarU M N τ
    let U_dual := deblurScalarUDual M N σ₁ σ₂
    let z0 : ∀ i : Fin 2, ℕ → DeblurDualSpace M N i := fun _ _ ↦ 0
    let x := primalDualConvexX 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
      (deblurH M N lam) U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    let v := primalDualConvexV 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
      (deblurH M N lam) U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    let p1 := primalDualConvexP1 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
      (deblurH M N lam) U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    let p2 := primalDualConvexP2 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
      (deblurH M N lam) U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (xStar : ImageSpace M N) (vStar : PiLp 2 (DeblurDualSpace M N)),
        xStar ∈ unitBox M N ∧ IsMinOn (deblurTVObj M N lam blurOp b) (unitBox M N) xStar ∧
        (∀ y ∈ unitBox M N,
          IsMinOn (deblurTVObj M N lam blurOp b) (unitBox M N) y → y = xStar) ∧
        IsDualConvexSolUnshifted (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp)
          (deblurH M N lam) vStar ∧
        primalConvexObjUnshifted (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp)
          (deblurH M N lam) xStar + dualConvexObjUnshifted (deblurF M N) (deblurG M N lam b)
          (deblurLinOp M N blurOp) (deblurH M N lam) vStar = 0 ∧
        (Tendsto x atTop (𝓝 xStar) ∧ Tendsto p1 atTop (𝓝 xStar)) ∧
        ∀ i : Fin 2, Tendsto (fun n ↦ v n i) atTop (𝓝 (vStar i)) ∧
          Tendsto (fun n ↦ p2 n i) atTop (𝓝 (vStar i)) := by
  intro U U_dual z0 x v p1 p2
  let η_dual : Fin 2 → ℕ → ℝ := Fin.cases η₁ (fun _ ↦ η₂)
  have hηd_nn : ∀ i n, 0 ≤ η_dual i n :=
    Fin.forall_fin_two.mpr ⟨hη₁_nn, hη₂_nn⟩
  have hηd_sum : ∀ i, Summable (η_dual i) :=
    Fin.forall_fin_two.mpr ⟨hη₁_sum, hη₂_sum⟩
  have hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n) :=
    Fin.forall_fin_two.mpr
      ⟨fun n ↦ scalar_cone (H := ImageSpace M N) hα (hσ₁_low n),
       fun n ↦ scalar_cone (H := GradFieldSpace M N) hα (hσ₂_low n)⟩
  have hUd_norm : ∀ i n, ‖U_dual i n‖ ≤ μ :=
    Fin.forall_fin_two.mpr
      ⟨fun n ↦ scalar_opNorm_le hα (hσ₁_low n) (hσ₁_up n),
       fun n ↦ scalar_opNorm_le hα (hσ₂_low n) (hσ₂_up n)⟩
  have hUd_step : ∀ i n, LoewnerLE (U_dual i n) ((1 + η_dual i n) • U_dual i (n + 1)) :=
    Fin.forall_fin_two.mpr
      ⟨fun n ↦ scalar_loewner_step (H := ImageSpace M N) (hσ₁_step n),
       fun n ↦ scalar_loewner_step (H := GradFieldSpace M N) (hσ₂_step n)⟩
  have hf := inGamma0_deblurF M N
  have hg := inGamma0_deblurG hlam b
  have hconv := convexOn_deblurH M N hlam
  have hdiff : Differentiable ℝ (deblurH M N lam) :=
    fun w ↦ (hasGradientAt_deblurH M N lam w).differentiableAt
  have hz := deblurTV_mem_operatorRange hM hN hlam blurOp b
  have hbeta_pos : 0 < primalDualBeta (2 * lam) (deblurLinOp M N blurOp) :=
    primalDualBeta_pos (by positivity) _
  have hle : 2 * μ * primalDualBeta (2 * lam) (deblurLinOp M N blurOp) ≤
      2 * μ * (2 * lam + Real.sqrt (‖blurOp‖ ^ 2 + 8)) :=
    mul_le_mul_of_nonneg_left (primalDualBeta_deblur_le M N lam blurOp) (by positivity)
  have hlam_lt : lam_step < 1 / (2 * μ * primalDualBeta (2 * lam) (deblurLinOp M N blurOp)) :=
    lt_of_lt_of_le hlam_step (one_div_le_one_div_of_le (by positivity) hle)
  obtain ⟨hsums, xStar, vStar, hp_sol, hd_sol, ⟨hkt1, hkt2⟩, ⟨hx_w, hp1_w⟩, hdual_w⟩ :=
    primalDualConvex_errorFree_convergence_unshifted_of_opNorm_le hf hg
      (by positivity : 0 < 2 * lam) hconv hdiff (deblurH_grad_lip hlam) hz hα hμ hη₀_nn hη₀_sum
      hηd_nn hηd_sum (fun n ↦ scalar_cone hα (hτ_low n))
      (fun n ↦ scalar_opNorm_le hα (hτ_low n) (hτ_up n))
      (fun n ↦ scalar_loewner_step (hτ_step n)) hUd hUd_norm hUd_step hγ_pos hγ_le hlam_lt
      hγ_liminf x₀ v₀_init p1_init p2_init
  rw [← zero_sub] at hkt1
  have hkt2' : ∀ i, deblurLinOp M N blurOp i xStar - 0 ∈
      TauCeti.subdifferential (innerₗ (DeblurDualSpace M N i))
        (TauCeti.fenchelConjugate (innerₗ (DeblurDualSpace M N i)) (deblurG M N lam b i))
        (vStar i) :=
    fun i ↦ by simpa using hkt2 i
  obtain ⟨_, _, hgap⟩ := primal_dual_convex_sol_of_kuhn_tucker hf hg hconv hdiff hkt1 hkt2'
  change primalConvexObj 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
      (deblurH M N lam) xStar +
    dualConvexObj 0 (deblurF M N) (deblurG M N lam b) (deblurLinOp M N blurOp) 0
      (deblurH M N lam) vStar = 0 at hgap
  rw [primalConvexObj_zero, dualConvexObj_zero] at hgap
  obtain ⟨hx_mem, hx_min⟩ :=
    (isPrimalConvexSolUnshifted_deblur_iff hM hN lam blurOp b xStar).mp hp_sol
  obtain ⟨x_uniq, _, huniq⟩ := existsUnique_deblurTV_sol hM hN hlam blurOp b
  have hx_eq : xStar = x_uniq := huniq xStar hp_sol
  have hmin_uniq : ∀ y ∈ unitBox M N,
      IsMinOn (deblurTVObj M N lam blurOp b) (unitBox M N) y → y = xStar := by
    intro y hy_mem hy_min
    have hy_sol := (isPrimalConvexSolUnshifted_deblur_iff hM hN lam blurOp b y).mpr
      ⟨hy_mem, hy_min⟩
    exact (huniq y hy_sol).trans hx_eq.symm
  refine ⟨hsums, xStar, vStar, hx_mem, hx_min, hmin_uniq, hd_sol, hgap,
    ⟨tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_w,
      tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hp1_w⟩,
    fun i ↦ ⟨tendsto_of_tendsto_toWeakSpace_of_finiteDimensional (hdual_w i).1,
      tendsto_of_tendsto_toWeakSpace_of_finiteDimensional (hdual_w i).2⟩⟩

end DeblurConvergence

/-! ### Guarded ISNR Quality Metric and Concrete $2 \times 2$ Witness -/

section ISNRAndWitness

/-- Improved signal-to-noise ratio (ISNR) in decibels between original image `x_orig`,
observed noisy image `b`, and reconstructed image `x_rec`:
$\mathrm{ISNR} = 10 \log_{10}(\|x_{\mathrm{orig}} - b\|^2 /
  \|x_{\mathrm{orig}} - x_{\mathrm{rec}}\|^2)$. -/
noncomputable def isnr (M N : ℕ) (x_orig b x_rec : ImageSpace M N) : ℝ :=
  10 * Real.logb 10 (‖x_orig - b‖ ^ 2 / ‖x_orig - x_rec‖ ^ 2)

/-- Definitional unfolding of `isnr`. -/
theorem isnr_def (M N : ℕ) (x_orig b x_rec : ImageSpace M N) :
    isnr M N x_orig b x_rec = 10 * Real.logb 10 (‖x_orig - b‖ ^ 2 / ‖x_orig - x_rec‖ ^ 2) := by
  rfl

/-- Guarded positivity characterization: for `x_orig ≠ b` and `x_orig ≠ x_rec`, `isnr > 0` holds
if and only if `‖x_orig - x_rec‖ < ‖x_orig - b‖`. -/
theorem isnr_pos_iff {M N : ℕ} {x_orig b x_rec : ImageSpace M N}
    (hx_b : x_orig ≠ b) (hx_rec : x_orig ≠ x_rec) :
    0 < isnr M N x_orig b x_rec ↔ ‖x_orig - x_rec‖ < ‖x_orig - b‖ := by
  have hb_pos : 0 < ‖x_orig - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_b)
  have hrec_pos : 0 < ‖x_orig - x_rec‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_rec)
  have hr_pos : 0 < ‖x_orig - b‖ ^ 2 / ‖x_orig - x_rec‖ ^ 2 :=
    div_pos (sq_pos_of_pos hb_pos) (sq_pos_of_pos hrec_pos)
  rw [isnr_def, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 10),
    Real.logb_pos_iff (by norm_num : (1 : ℝ) < 10) hr_pos,
    one_lt_div (sq_pos_of_pos hrec_pos),
    sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- Guarded strict antimonotonicity of `isnr` in reconstruction error: smaller reconstruction
error yields strictly larger `isnr` whenever `x_orig ≠ b`, `x_orig ≠ x₁`, and `x_orig ≠ x₂`. -/
theorem isnr_strictAnti_err {M N : ℕ} {x_orig b x₁ x₂ : ImageSpace M N}
    (hx_b : x_orig ≠ b) (hx₁ : x_orig ≠ x₁) (hx₂ : x_orig ≠ x₂) :
    ‖x_orig - x₁‖ < ‖x_orig - x₂‖ ↔
      isnr M N x_orig b x₂ < isnr M N x_orig b x₁ := by
  have hb_pos : 0 < ‖x_orig - b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx_b))
  have h1_pos : 0 < ‖x_orig - x₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx₁))
  have h2_pos : 0 < ‖x_orig - x₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx₂))
  have hr1_pos : 0 < ‖x_orig - b‖ ^ 2 / ‖x_orig - x₁‖ ^ 2 := div_pos hb_pos h1_pos
  have hr2_pos : 0 < ‖x_orig - b‖ ^ 2 / ‖x_orig - x₂‖ ^ 2 := div_pos hb_pos h2_pos
  rw [isnr_def, isnr_def, mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 10),
    (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10)).lt_iff_lt hr2_pos hr1_pos,
    div_lt_div_iff_of_pos_left hb_pos h2_pos h1_pos,
    sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- Continuity of `isnr` along norm-convergent sequences whenever `x_orig ≠ b` and
`x_orig ≠ x_star`. -/
theorem tendsto_isnr_of_tendsto {M N : ℕ} {x_orig b x_star : ImageSpace M N}
    {x_seq : ℕ → ImageSpace M N} (hx_seq : Tendsto x_seq atTop (𝓝 x_star))
    (hx_b : x_orig ≠ b) (hx_star : x_orig ≠ x_star) :
    Tendsto (fun n ↦ isnr M N x_orig b (x_seq n)) atTop (𝓝 (isnr M N x_orig b x_star)) := by
  have hden_ne : ‖x_orig - x_star‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx_star))
  have hnum_ne : ‖x_orig - b‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx_b))
  have hr_lim : Tendsto (fun n ↦ ‖x_orig - b‖ ^ 2 / ‖x_orig - x_seq n‖ ^ 2) atTop
      (𝓝 (‖x_orig - b‖ ^ 2 / ‖x_orig - x_star‖ ^ 2)) :=
    tendsto_const_nhds.div (((tendsto_const_nhds.sub hx_seq).norm).pow 2) hden_ne
  have hr_ne : ‖x_orig - b‖ ^ 2 / ‖x_orig - x_star‖ ^ 2 ≠ 0 := div_ne_zero hnum_ne hden_ne
  have hcont : ContinuousAt (Real.logb 10) (‖x_orig - b‖ ^ 2 / ‖x_orig - x_star‖ ^ 2) :=
    (Real.continuousOn_logb (b := 10)).continuousAt (isOpen_compl_singleton.mem_nhds hr_ne)
  exact ((hcont.tendsto.comp hr_lim).const_mul 10).congr fun _ ↦ rfl

private lemma sqrt_ten_lt_four_tv : Real.sqrt 10 < 4 :=
  (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

/-- Concrete $2 \times 2$ image deblurring witness (`M = 2, N = 2`, `λ = 3 / 1000`, nontrivial
symmetric blur `blurOp` with `‖blurOp‖ ≤ 1`, non-constant convergent scalar metrics
`τ_n, σ_{1,n}, σ_{2,n}`, non-constant step sizes `γ_n`, and nonzero summable errors)
instantiating `deblurTV_scalarMetric_convergence` and verifying norm convergence to the unique
TV-deblurring solution. -/
theorem deblurTV_2x2_witness :
    let flipLin : ImageSpace 2 2 →ₗ[ℝ] ImageSpace 2 2 :=
      { toFun := fun x ↦ WithLp.toLp 2 fun ij : Fin 2 × Fin 2 ↦ x (ij.1, ⟨1 - ij.2.val, by omega⟩)
        map_add' := fun x y ↦ by ext ij; rfl
        map_smul' := fun c x ↦ by ext ij; rfl }
    let flipCLM : ImageSpace 2 2 →L[ℝ] ImageSpace 2 2 :=
      flipLin.mkContinuous 1 fun x ↦ by
        rw [one_mul]
        have hsq : ‖flipLin x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fintype.sum_prod_type, Fintype.sum_prod_type,
            Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [flipLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
            Real.norm_eq_abs, sq_abs]
          norm_num
          ring
        exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le
    let blurOp : ImageSpace 2 2 →L[ℝ] ImageSpace 2 2 :=
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ImageSpace 2 2) + (1 / 2 : ℝ) • flipCLM
    let lam : ℝ := 3 / 1000
    let b : ImageSpace 2 2 :=
      WithLp.toLp 2 fun ij : Fin 2 × Fin 2 ↦ if ij.1 = 0 then (1 : ℝ) else 1 / 2
    let τ : ℕ → ℝ := fun n ↦ 1 - (2⁻¹ : ℝ) ^ (n + 2)
    let σ₁ : ℕ → ℝ := fun n ↦ 1 + (2⁻¹ : ℝ) ^ (n + 2)
    let σ₂ : ℕ → ℝ := fun n ↦ 1 - (2⁻¹ : ℝ) ^ (n + 3)
    let γ : ℕ → ℝ := fun n ↦ 1 / 25 - (1 / 50) * (2⁻¹ : ℝ) ^ n
    let e₀ : ImageSpace 2 2 := WithLp.toLp 2 fun ij : Fin 2 × Fin 2 ↦ if ij = (0, 0) then 1 else 0
    let e₁ : GradFieldSpace 2 2 := WithLp.toLp 2 (e₀, (0 : ImageSpace 2 2))
    let a1 : ℕ → ImageSpace 2 2 := fun n ↦ (2⁻¹ : ℝ) ^ n • e₀
    let b1 : ℕ → ImageSpace 2 2 := fun n ↦ (2⁻¹ : ℝ) ^ (n + 1) • e₀
    let c1 : ℕ → ImageSpace 2 2 := fun n ↦ (2⁻¹ : ℝ) ^ (n + 2) • e₀
    let a2 : ∀ i : Fin 2, ℕ → DeblurDualSpace 2 2 i :=
      Fin.cases (motive := fun j ↦ ℕ → DeblurDualSpace 2 2 j)
        (fun n ↦ (2⁻¹ : ℝ) ^ (n + 1) • e₀) (fun _ n ↦ (2⁻¹ : ℝ) ^ (n + 1) • e₁)
    let b2 : ∀ i : Fin 2, ℕ → DeblurDualSpace 2 2 i :=
      Fin.cases (motive := fun j ↦ ℕ → DeblurDualSpace 2 2 j)
        (fun n ↦ (2⁻¹ : ℝ) ^ (n + 2) • e₀) (fun _ n ↦ (2⁻¹ : ℝ) ^ (n + 2) • e₁)
    let c2 : ∀ i : Fin 2, ℕ → DeblurDualSpace 2 2 i :=
      Fin.cases (motive := fun j ↦ ℕ → DeblurDualSpace 2 2 j)
        (fun n ↦ (2⁻¹ : ℝ) ^ (n + 3) • e₀) (fun _ n ↦ (2⁻¹ : ℝ) ^ (n + 3) • e₁)
    0 < lam ∧ blurOp ≠ 0 ∧ blurOp ≠ ContinuousLinearMap.id ℝ (ImageSpace 2 2) ∧ ‖blurOp‖ ≤ 1 ∧
      τ 0 ≠ τ 1 ∧ σ₁ 0 ≠ σ₁ 1 ∧ σ₂ 0 ≠ σ₂ 1 ∧ a1 0 ≠ 0 ∧ (∀ i, a2 i 0 ≠ 0) ∧
      ∀ (x₀ p1_init : ImageSpace 2 2) (v₀_init p2_init : PiLp 2 (DeblurDualSpace 2 2)),
        let U := deblurScalarU 2 2 τ
        let U_dual := deblurScalarUDual 2 2 σ₁ σ₂
        let x := primalDualConvexX 0 (deblurF 2 2) (deblurG 2 2 lam b)
          (deblurLinOp 2 2 blurOp) 0 (deblurH 2 2 lam) U U_dual γ a1 b1 c1 a2 b2 c2
          x₀ v₀_init p1_init p2_init
        let p1 := primalDualConvexP1 0 (deblurF 2 2) (deblurG 2 2 lam b)
          (deblurLinOp 2 2 blurOp) 0 (deblurH 2 2 lam) U U_dual γ a1 b1 c1 a2 b2 c2
          x₀ v₀_init p1_init p2_init
        ∃ x_star ∈ unitBox 2 2,
          IsMinOn (deblurTVObj 2 2 lam blurOp b) (unitBox 2 2) x_star ∧
          (∀ y ∈ unitBox 2 2,
            IsMinOn (deblurTVObj 2 2 lam blurOp b) (unitBox 2 2) y → y = x_star) ∧
          Tendsto x atTop (𝓝 x_star) ∧ Tendsto p1 atTop (𝓝 x_star) := by
  intro flipLin flipCLM blurOp lam b τ σ₁ σ₂ γ e₀ e₁ a1 b1 c1 a2 b2 c2
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [e₁, he₀_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₁_norm; norm_num at he₁_norm
  have hflip_norm : ‖flipCLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hblur_norm : ‖blurOp‖ ≤ 1 := by
    calc ‖blurOp‖ ≤ ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ImageSpace 2 2)‖ +
          ‖(1 / 2 : ℝ) • flipCLM‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖ContinuousLinearMap.id ℝ (ImageSpace 2 2)‖ +
          (1 / 2 : ℝ) * ‖flipCLM‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num))
            (mul_le_mul_of_nonneg_left hflip_norm (by norm_num))
      _ = 1 := by norm_num
  have hblur_ne0 : blurOp ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun v : ImageSpace 2 2 ↦ v (0, 0)) (DFunLike.congr_fun h0 e₀)
    simp [blurOp, flipCLM, flipLin, e₀] at hval
  have hblur_ne_id : blurOp ≠ ContinuousLinearMap.id ℝ (ImageSpace 2 2) := fun h0 ↦ by
    have hval := congrArg (fun v : ImageSpace 2 2 ↦ v (0, 0)) (DFunLike.congr_fun h0 e₀)
    simp [blurOp, flipCLM, flipLin, e₀] at hval
  have hgeom : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hpow_sum (k : ℕ) : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + k)) :=
    (hgeom.mul_right ((2⁻¹ : ℝ) ^ k)).congr fun n ↦ (pow_add 2⁻¹ n k).symm
  have herr_e₀ (k : ℕ) : Summable (fun n ↦ ‖(2⁻¹ : ℝ) ^ (n + k) • e₀‖) :=
    (hpow_sum k).congr fun n ↦ by simp [norm_smul, he₀_norm]
  have herr_e₁ (k : ℕ) : Summable (fun n ↦ ‖(2⁻¹ : ℝ) ^ (n + k) • e₁‖) :=
    (hpow_sum k).congr fun n ↦ by simp [norm_smul, he₁_norm]
  have hτ_low : ∀ n, (1 / 2 : ℝ) ≤ τ n := fun n ↦ by
    have hp := pow_le_pow_of_le_one
      (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (by omega : 2 ≤ n + 2)
    dsimp only [τ]; norm_num at hp; linarith
  have hτ_up : ∀ n, τ n ≤ 3 / 2 := fun n ↦ by
    dsimp only [τ]; linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 2) by positivity]
  have hσ₁_low : ∀ n, (1 / 2 : ℝ) ≤ σ₁ n := fun n ↦ by
    dsimp only [σ₁]; linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 2) by positivity]
  have hσ₁_up : ∀ n, σ₁ n ≤ 3 / 2 := fun n ↦ by
    have hp := pow_le_pow_of_le_one
      (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (by omega : 2 ≤ n + 2)
    dsimp only [σ₁]; norm_num at hp; linarith
  have hσ₂_low : ∀ n, (1 / 2 : ℝ) ≤ σ₂ n := fun n ↦ by
    have hp := pow_le_pow_of_le_one
      (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (by omega : 3 ≤ n + 3)
    dsimp only [σ₂]; norm_num at hp; linarith
  have hσ₂_up : ∀ n, σ₂ n ≤ 3 / 2 := fun n ↦ by
    dsimp only [σ₂]; linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 3) by positivity]
  have hτ_step : ∀ n, τ n ≤ (1 + (0 : ℕ → ℝ) n) * τ (n + 1) := fun n ↦ by
    dsimp only [τ, Pi.zero_apply]
    have hp : (2⁻¹ : ℝ) ^ (n + 1 + 2) ≤ (2⁻¹ : ℝ) ^ (n + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hσ₁_step : ∀ n, σ₁ n ≤ (1 + (2⁻¹ : ℝ) ^ (n + 2)) * σ₁ (n + 1) := fun n ↦ by
    dsimp only [σ₁]
    have hp : (2⁻¹ : ℝ) ^ (n + 1 + 2) ≤ (2⁻¹ : ℝ) ^ (n + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 1 + 2) by positivity,
      show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 2) by positivity]
  have hσ₂_step : ∀ n, σ₂ n ≤ (1 + (0 : ℕ → ℝ) n) * σ₂ (n + 1) := fun n ↦ by
    dsimp only [σ₂, Pi.zero_apply]
    have hp : (2⁻¹ : ℝ) ^ (n + 1 + 3) ≤ (2⁻¹ : ℝ) ^ (n + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hγ_pos : ∀ n, 0 < γ n := fun n ↦ by
    dsimp only [γ]
    linarith [pow_le_one₀ (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (n := n)]
  have hγ_le : ∀ n, γ n ≤ 1 / 25 := fun n ↦ by
    dsimp only [γ]; linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n by positivity]
  have hlam_step : (1 / 25 : ℝ) <
      1 / (Real.sqrt 10 * (3 / 2) * (2 * lam + Real.sqrt (‖blurOp‖ ^ 2 + 8))) := by
    have hsq : ‖blurOp‖ ^ 2 + 8 ≤ 9 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hblur_norm 2
      linarith
    have hrt : Real.sqrt (‖blurOp‖ ^ 2 + 8) ≤ 3 :=
      (Real.sqrt_le_sqrt hsq).trans_eq (by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hden_pos : 0 < Real.sqrt 10 * (3 / 2) * (2 * lam + Real.sqrt (‖blurOp‖ ^ 2 + 8)) := by
      positivity
    rw [lt_div_iff₀ hden_pos]
    have hlt4 := sqrt_ten_lt_four_tv
    have hsum_le : 2 * lam + Real.sqrt (‖blurOp‖ ^ 2 + 8) ≤ 4 := by
      dsimp only [lam]; linarith [hrt]
    calc (1 / 25 : ℝ) * (Real.sqrt 10 * (3 / 2) * (2 * lam + Real.sqrt (‖blurOp‖ ^ 2 + 8)))
        ≤ 1 / 25 * (Real.sqrt 10 * (3 / 2) * 4) := by gcongr
      _ < 1 / 25 * (4 * (3 / 2) * 4) := by gcongr
      _ < 1 := by norm_num
  have hγ_liminf : 0 < Filter.liminf γ atTop := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / 50 : ℝ) * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul (1 / 50 : ℝ)
    rw [((tendsto_const_nhds (x := (1 / 25 : ℝ))).sub h0).liminf_eq]; norm_num
  have ha2_sum : ∀ i : Fin 2, Summable (fun n ↦ ‖a2 i n‖) :=
    Fin.forall_fin_two.mpr ⟨herr_e₀ 1, herr_e₁ 1⟩
  have hb2_sum : ∀ i : Fin 2, Summable (fun n ↦ ‖b2 i n‖) :=
    Fin.forall_fin_two.mpr ⟨herr_e₀ 2, herr_e₁ 2⟩
  have hc2_sum : ∀ i : Fin 2, Summable (fun n ↦ ‖c2 i n‖) :=
    Fin.forall_fin_two.mpr ⟨herr_e₀ 3, herr_e₁ 3⟩
  have ha2_0 : ∀ i : Fin 2, a2 i 0 ≠ 0 := Fin.forall_fin_two.mpr
    ⟨smul_ne_zero (by norm_num) he₀_ne, smul_ne_zero (by norm_num) he₁_ne⟩
  refine ⟨by norm_num [lam], hblur_ne0, hblur_ne_id, hblur_norm,
    by norm_num [τ], by norm_num [σ₁], by norm_num [σ₂],
    by simpa [a1] using he₀_ne, ha2_0, fun x₀ p1_init v₀_init p2_init ↦ ?_⟩
  obtain ⟨-, x_star, _, hx_mem, hx_min, huniq, -, -, ⟨hx_lim, hp1_lim⟩, -⟩ :=
    deblurTV_scalarMetric_convergence (M := 2) (N := 2) (by omega) (by omega)
      (by norm_num : (0 : ℝ) < lam) blurOp b (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 3 / 2) hτ_low hτ_up hσ₁_low hσ₁_up hσ₂_low hσ₂_up
      (fun _ ↦ le_rfl) summable_zero (fun _ ↦ by positivity) (hpow_sum 2)
      (fun _ ↦ le_rfl) summable_zero hτ_step hσ₁_step hσ₂_step hγ_pos hγ_le hlam_step
      hγ_liminf (herr_e₀ 0) (herr_e₀ 1) (herr_e₀ 2) ha2_sum hb2_sum hc2_sum
      x₀ v₀_init p1_init p2_init
  exact ⟨x_star, hx_mem, hx_min, huniq, hx_lim, hp1_lim⟩

end ISNRAndWitness

end Papers.arxiv_2207_11107
