module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, Shuan Tang, Xiaogao Feng,
   "Hilbert-type operators acting between weighted Fock spaces", arXiv:2205.05210,
   https://arxiv.org/abs/2205.05210, DOI: https://doi.org/10.1007/s11785-022-01284-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import PaperLib.Analysis.Complex.WeightedHardy.DiskBridges
public import Papers.arxiv_2205_05210.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 1 Structural Properties of Weighted Fock and Hardy Spaces

Structural properties, Taylor series characterizations, isometric/topological equivalences,
pointwise growth estimates, and reproducing kernels from Section 1 of Jianjun Jin, Shuan Tang,
and Xiaogao Feng, *Hilbert-type operators acting between weighted Fock spaces*
(`arXiv:2205.05210v5`, *Complex Anal. Oper. Theory* **16**, 103 (2022)), proved unconditionally
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.05210».bargmannFockOne_hasSum_norm_sq`,
  `Papers.«arxiv-2205.05210».bargmannFockOne_norm_sq_eq_tsum`,
  `Papers.«arxiv-2205.05210».memLp_gaussianPlanarMeasure_one_iff_summable`: Taylor Parseval
  identity and summability characterization for the unweighted Fock space $\mathcal{F}^2$.
* `Papers.«arxiv-2205.05210».weightedFockZeroEquivBargmannFock`: isometric identification of
  $\mathcal{F}^2_{\theta, 0}$ with $\mathcal{F}^2$ (Remark 1.1).
* `Papers.«arxiv-2205.05210».FockSobolevSpace`,
  `Papers.«arxiv-2205.05210».forall_memLp_iteratedDeriv_iff_memLp_zpow_mul`,
  `Papers.«arxiv-2205.05210».weightedFockNatEquivFockSobolev`: Fock–Sobolev spaces $F^{2, m}$,
  Cho–Zhu's $z^m f \in \mathcal{F}^2$ characterization, and equivalence with
  $\mathcal{F}^2_{\theta, m}$ (Remark 1.1).
* `Papers.«arxiv-2205.05210».WeightedFockSpace.norm_apply_le_sqrt_tsum`,
  `Papers.«arxiv-2205.05210».exists_norm_apply_le_exp_sq`,
  `Papers.«arxiv-2205.05210».exists_norm_apply_le_exp_sq_of_rpow_neg_le_one`,
  `Papers.«arxiv-2205.05210».not_exists_norm_apply_le_exp_sq_without_prefactor`: Cauchy–Schwarz
  pointwise bound, repaired exponential growth bound, sharp prefactor-free criterion, and
  counterexample (Remark 1.3).
* `Papers.«arxiv-2205.05210».isDiscWeight_sq_of_tendsto_ratio`,
  `Papers.«arxiv-2205.05210».WeightedHardySpace.differentiableOn_of_ratio`,
  `Papers.«arxiv-2205.05210».weightedHardyOneEquivDiskHardy`: holomorphicity of
  $\mathcal{H}^2(\beta)$ on $\mathbb{D}$ when $\beta_{n+1}/\beta_n \to 1$ and isometric
  equivalence $\mathcal{H}^2(1) \simeq H^2(\mathbb{D})$.
* `Papers.«arxiv-2205.05210».weightedFockToDiskHardyEquiv`,
  `Papers.«arxiv-2205.05210».weightedFockKernel`,
  `Papers.«arxiv-2205.05210».reproducingKernelVec`,
  `Papers.«arxiv-2205.05210».weightedFockKernel_zero`,
  `Papers.«arxiv-2205.05210».weightedFockKernel_neg_one`,
  `Papers.«arxiv-2205.05210».weightedFockKernel_neg_one_ne_printed_formula`: isometric
  isomorphism $W : \mathcal{F}^2_{\theta, \alpha} \to H^2(\mathbb{D})$, reproducing kernel
  $K_{\theta, \alpha}$, special cases $\alpha = 0, -1$, and counterexample to the printed
  $\alpha = -1$ typo (Remark 1.4).

## Source correspondence

From `main.tex`, Section 1, lines 118–165.

## Formalization notes

* Remark 1.3 (`main.tex` L140): the unprefactored inequality $|f(z)| \le e^{C|z|^2}\|f\|_{\theta,
  \alpha}$ fails at $z = 0$ whenever $\theta^{-\alpha} > 1$ (e.g. $\theta = 1/2, \alpha = 1$,
  `not_exists_norm_apply_le_exp_sq_without_prefactor`); repaired with a multiplicative constant
  $C_1 > 0$ (`exists_norm_apply_le_exp_sq`) and proved without prefactor when $\theta^{-\alpha}
  \le 1$ (`exists_norm_apply_le_exp_sq_of_rpow_neg_le_one`).
* Remark 1.4 (`main.tex` L162): for $\alpha = -1$, $K_{\theta, -1}(z, w)$ equals
  $e^{z\bar w}(z\bar w + \theta)$ (`weightedFockKernel_neg_one`) rather than the printed
  $e^{z\bar w}(z\bar w + \alpha)$ (`weightedFockKernel_neg_one_ne_printed_formula`).
-/

public noncomputable section

namespace Papers.arxiv_2205_05210

open Complex Filter MeasureTheory Metric Set Topology InnerProductSpace
open scoped ENNReal NNReal Real ComplexConjugate

scoped instance instFactZeroLtOneReal : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma completeSpace_of_linearIsometryEquiv {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (e : E ≃ₗᵢ[𝕜] F) :
    CompleteSpace E :=
  Metric.complete_of_cauchySeq_tendsto fun _ hu ↦ by
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (e.isometry.uniformContinuous.comp_cauchySeq hu)
    exact ⟨e.symm v, by
      simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
        (e.symm.continuous.tendsto v).comp hv⟩

/-! ### 1. Unweighted Fock Space $\mathcal{F}^2$ Taylor Identity -/

/-- Taylor Parseval series `∑ ‖a_n(f)‖^2 n! = ‖f‖^2` on `BargmannFockSpace 1`. -/
theorem bargmannFockOne_hasSum_norm_sq (f : BargmannFockSpace 1) :
    HasSum (fun n : ℕ ↦ ‖entireTaylorCoeff f n‖ ^ 2 * (n.factorial : ℝ)) (‖f‖ ^ 2) :=
  f.hasSum_taylor_norm_sq.congr_fun fun n ↦ by
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [entireTaylorCoeff_def, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, one_pow,
      one_mul]
    field_simp [hfn]

/-- Squared norm of `f : BargmannFockSpace 1` as `∑' n, ‖entireTaylorCoeff f n‖^2 * n!`. -/
theorem bargmannFockOne_norm_sq_eq_tsum (f : BargmannFockSpace 1) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ‖entireTaylorCoeff f n‖ ^ 2 * (n.factorial : ℝ) :=
  (bargmannFockOne_hasSum_norm_sq f).tsum_eq.symm

/-- An entire function `f : ℂ → ℂ` belongs to `L^2(ℂ, dμ_1)` iff `∑ ‖a_n(f)‖^2 n! < ∞`. -/
theorem memLp_gaussianPlanarMeasure_one_iff_summable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    MemLp f 2 (gaussianPlanarMeasure 1) ↔
      Summable (fun n : ℕ ↦ ‖entireTaylorCoeff f n‖ ^ 2 * (n.factorial : ℝ)) := by
  refine ⟨fun hm ↦ ?_, fun hs ↦ ?_⟩
  · have hsum :=
      (bargmannFockOne_hasSum_norm_sq (BargmannFockSpace.ofEntire (α := 1) hf hm)).summable
    rwa [BargmannFockSpace.coe_ofEntire hf hm] at hsum
  · let c : ℕ → ℂ := fun n ↦ entireTaylorCoeff f n * ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)
    have hc : Memℓp c 2 := memℓp_gen <| hs.congr fun n ↦ by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul,
        Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg n.factorial)]
    let g : BargmannFockSpace 1 := (fockMonomialBasis 1).repr.symm ⟨c, hc⟩
    have hgf : (g : ℂ → ℂ) = f := eq_of_entireTaylorCoeff_eq g.differentiable hf fun n ↦ by
      have hinner : ⟪fockMonomial 1 n, g⟫_ℂ = c n := by
        have h := (fockMonomialBasis 1).repr_apply_apply g n
        rw [LinearIsometryEquiv.apply_symm_apply] at h
        rw [← congrFun (coe_fockMonomialBasis (α := 1)) n]
        exact h.symm
      rw [BargmannFockSpace.inner_fockMonomial_left] at hinner
      simp only [one_pow, one_mul, c] at hinner
      have hfn : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne'
      rw [div_eq_iff hfn] at hinner
      rw [entireTaylorCoeff_def, hinner]
      have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hsq : ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) = (n.factorial : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n.factorial)
      rw [mul_assoc, hsq, mul_left_comm, inv_mul_cancel₀ hfac, mul_one]
    rw [← hgf]
    exact g.memLp

/-! ### 2. Remark 1.1: $\alpha = 0$ and Fock–Sobolev Spaces $F^{2, m}(\mathbb{C})$ -/

/-- Isometric linear equivalence between `WeightedFockSpace θ 0` (`θ > 0`) and `BargmannFockSpace 1`
preserving pointwise evaluation on `ℂ`. -/
def weightedFockZeroEquivBargmannFock {θ : ℝ} (hθ : 0 < θ) :
    WeightedFockSpace θ 0 ≃ₗᵢ[ℂ] BargmannFockSpace 1 where
  toFun f := BargmannFockSpace.ofEntire (α := 1) f.differentiable <|
    (memLp_gaussianPlanarMeasure_one_iff_summable f.differentiable).mpr <|
      (f.summable_norm_sq hθ).congr fun n ↦ by simp
  invFun g := WeightedFockSpace.ofEntire hθ (g : ℂ → ℂ) g.differentiable <| by
    have hs := (memLp_gaussianPlanarMeasure_one_iff_summable g.differentiable).mp g.memLp
    exact hs.congr fun n ↦ by simp
  map_add' f g := by
    apply BargmannFockSpace.toLp_injective 1; ext1; simp only [BargmannFockSpace.toLp_add]
    filter_upwards [BargmannFockSpace.coeFn_ae_eq _, BargmannFockSpace.coeFn_ae_eq _,
      BargmannFockSpace.coeFn_ae_eq _,
      Lp.coeFn_add (BargmannFockSpace.toLp 1 _) (BargmannFockSpace.toLp 1 _)] with
      z hfg hf hg hadd
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    simp
  map_smul' c f := by
    apply BargmannFockSpace.toLp_injective 1; ext1
    simp only [RingHom.id_apply, BargmannFockSpace.toLp_smul]
    filter_upwards [BargmannFockSpace.coeFn_ae_eq _, BargmannFockSpace.coeFn_ae_eq _,
      Lp.coeFn_smul c (BargmannFockSpace.toLp 1 _)] with z hcf hf hsmul
    rw [hcf, hsmul, Pi.smul_apply, hf]
    simp
  left_inv f := WeightedFockSpace.ext fun z ↦ by simp
  right_inv g := by
    apply DFunLike.coe_injective; ext z; simp
  norm_map' f := by
    change ‖BargmannFockSpace.ofEntire (α := 1) f.differentiable
      ((memLp_gaussianPlanarMeasure_one_iff_summable f.differentiable).mpr
        ((f.summable_norm_sq hθ).congr fun n ↦ by simp))‖ = ‖f‖
    have hsq : ‖BargmannFockSpace.ofEntire (α := 1) f.differentiable
        ((memLp_gaussianPlanarMeasure_one_iff_summable f.differentiable).mpr
          ((f.summable_norm_sq hθ).congr fun n ↦ by simp))‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [bargmannFockOne_norm_sq_eq_tsum, f.norm_sq_eq_tsum hθ]
      exact tsum_congr fun n ↦ by simp [BargmannFockSpace.coe_ofEntire]
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg f), hsq]

@[simp, grind =] theorem weightedFockZeroEquivBargmannFock_apply {θ : ℝ} (hθ : 0 < θ)
    (f : WeightedFockSpace θ 0) (z : ℂ) :
    weightedFockZeroEquivBargmannFock hθ f z = f z := by
  change BargmannFockSpace.ofEntire (α := 1) f.differentiable _ z = f z
  exact BargmannFockSpace.ofEntire_apply _ _ z

@[simp, grind =] theorem weightedFockZeroEquivBargmannFock_symm_apply {θ : ℝ} (hθ : 0 < θ)
    (g : BargmannFockSpace 1) (z : ℂ) :
    (weightedFockZeroEquivBargmannFock hθ).symm g z = g z := by
  change WeightedFockSpace.ofEntire hθ (g : ℂ → ℂ) g.differentiable _ z = g z
  exact WeightedFockSpace.ofEntire_apply hθ _ _ _ z

/-- The Fock–Sobolev space $F^{2, m}(\mathbb{C})$ of entire functions whose derivatives up to order
`m` belong to $L^2(\mathbb{C}, d\mu_1)$. -/
structure FockSobolevSpace (m : ℕ) where
  /-- Underlying entire function `ℂ → ℂ`. -/
  toFun : ℂ → ℂ
  /-- Entirety on `ℂ`. -/
  differentiable' : Differentiable ℂ toFun
  /-- Every derivative up to order `m` lies in `L^2(ℂ, gaussianPlanarMeasure 1)`. -/
  memLp_iteratedDeriv' : ∀ k ≤ m, MemLp (iteratedDeriv k toFun) 2 (gaussianPlanarMeasure 1)

namespace FockSobolevSpace

instance instFunLike (m : ℕ) : FunLike (FockSobolevSpace m) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =] theorem coe_mk {m : ℕ} (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hm : ∀ k ≤ m, MemLp (iteratedDeriv k f) 2 (gaussianPlanarMeasure 1)) (z : ℂ) :
    (⟨f, hf, hm⟩ : FockSobolevSpace m) z = f z := by rfl

@[ext] theorem ext {m : ℕ} {f g : FockSobolevSpace m} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.ext f g h

@[fun_prop] theorem differentiable {m : ℕ} (f : FockSobolevSpace m) :
    Differentiable ℂ (f : ℂ → ℂ) := f.differentiable'

theorem memLp_iteratedDeriv {m : ℕ} (f : FockSobolevSpace m) {k : ℕ} (hk : k ≤ m) :
    MemLp (iteratedDeriv k (f : ℂ → ℂ)) 2 (gaussianPlanarMeasure 1) :=
  f.memLp_iteratedDeriv' k hk

/-- Component `k : Fin (m + 1)` of `f : FockSobolevSpace m` in `BargmannFockSpace 1`. -/
def derivBargmann {m : ℕ} (f : FockSobolevSpace m) (k : Fin (m + 1)) : BargmannFockSpace 1 :=
  BargmannFockSpace.ofEntire (α := 1)
    ((f.differentiable.contDiff (n := ⊤)).differentiable_iteratedDeriv k.1 (WithTop.coe_lt_top _))
    (f.memLp_iteratedDeriv (Nat.lt_succ_iff.mp k.2))

@[simp, grind =] theorem derivBargmann_apply {m : ℕ} (f : FockSobolevSpace m) (k : Fin (m + 1))
    (z : ℂ) : f.derivBargmann k z = iteratedDeriv k.1 (f : ℂ → ℂ) z :=
  BargmannFockSpace.ofEntire_apply _ _ z

instance instZero (m : ℕ) : Zero (FockSobolevSpace m) :=
  ⟨⟨0, differentiable_const 0, fun k _ ↦ by
    have h0 : iteratedDeriv k (0 : ℂ → ℂ) = 0 := funext fun _ ↦ iteratedDeriv_const_zero
    rw [h0]
    exact MemLp.zero⟩⟩

instance instAdd (m : ℕ) : Add (FockSobolevSpace m) where
  add f g := ⟨(f : ℂ → ℂ) + (g : ℂ → ℂ), f.differentiable.add g.differentiable, fun k hk ↦ by
    have heq : iteratedDeriv k ((f : ℂ → ℂ) + (g : ℂ → ℂ)) =
        iteratedDeriv k (f : ℂ → ℂ) + iteratedDeriv k (g : ℂ → ℂ) := funext fun z ↦
      iteratedDeriv_add (f.differentiable.contDiff (n := (k : WithTop ℕ∞))).contDiffAt
        (g.differentiable.contDiff (n := (k : WithTop ℕ∞))).contDiffAt
    rw [heq]
    exact (f.memLp_iteratedDeriv hk).add (g.memLp_iteratedDeriv hk)⟩

instance instNeg (m : ℕ) : Neg (FockSobolevSpace m) where
  neg f := ⟨-(f : ℂ → ℂ), f.differentiable.neg, fun k hk ↦ by
    have heq : iteratedDeriv k (-(f : ℂ → ℂ)) = -iteratedDeriv k (f : ℂ → ℂ) := funext fun z ↦
      iteratedDeriv_neg k (f : ℂ → ℂ) z
    rw [heq]
    exact (f.memLp_iteratedDeriv hk).neg⟩

instance instSub (m : ℕ) : Sub (FockSobolevSpace m) where
  sub f g := ⟨(f : ℂ → ℂ) - (g : ℂ → ℂ), f.differentiable.sub g.differentiable, fun k hk ↦ by
    have heq : iteratedDeriv k ((f : ℂ → ℂ) - (g : ℂ → ℂ)) =
        iteratedDeriv k (f : ℂ → ℂ) - iteratedDeriv k (g : ℂ → ℂ) := funext fun z ↦ by
      rw [sub_eq_add_neg, Pi.sub_apply, sub_eq_add_neg]
      exact (iteratedDeriv_add (f.differentiable.contDiff (n := (k : WithTop ℕ∞))).contDiffAt
        (g.differentiable.neg.contDiff (n := (k : WithTop ℕ∞))).contDiffAt).trans
        (by rw [iteratedDeriv_neg])
    rw [heq]
    exact (f.memLp_iteratedDeriv hk).sub (g.memLp_iteratedDeriv hk)⟩

instance instSMulComplex (m : ℕ) : SMul ℂ (FockSobolevSpace m) where
  smul c f := ⟨c • (f : ℂ → ℂ), f.differentiable.const_smul c, fun k hk ↦ by
    have heq : iteratedDeriv k (c • (f : ℂ → ℂ)) = c • iteratedDeriv k (f : ℂ → ℂ) := funext
      fun z ↦ iteratedDeriv_const_mul_field c (f : ℂ → ℂ)
    rw [heq]
    exact (f.memLp_iteratedDeriv hk).const_smul c⟩

@[simp, grind =] theorem zero_apply {m : ℕ} (z : ℂ) : (0 : FockSobolevSpace m) z = 0 := by rfl

@[simp, grind =] theorem add_apply {m : ℕ} (f g : FockSobolevSpace m) (z : ℂ) :
    (f + g) z = f z + g z := by rfl

@[simp, grind =] theorem neg_apply {m : ℕ} (f : FockSobolevSpace m) (z : ℂ) :
    (-f) z = -f z := by rfl

@[simp, grind =] theorem sub_apply {m : ℕ} (f g : FockSobolevSpace m) (z : ℂ) :
    (f - g) z = f z - g z := by rfl

@[simp, grind =] theorem smul_apply {m : ℕ} (c : ℂ) (f : FockSobolevSpace m) (z : ℂ) :
    (c • f) z = c * f z := by rfl

instance instAddCommGroup (m : ℕ) : AddCommGroup (FockSobolevSpace m) where
  add_assoc a b c := ext fun z ↦ add_assoc (a z) (b z) (c z)
  zero_add a := ext fun z ↦ zero_add (a z)
  add_zero a := ext fun z ↦ add_zero (a z)
  add_comm a b := ext fun z ↦ add_comm (a z) (b z)
  neg_add_cancel a := ext fun z ↦ neg_add_cancel (a z)
  sub_eq_add_neg a b := ext fun z ↦ sub_eq_add_neg (a z) (b z)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleComplex (m : ℕ) : Module ℂ (FockSobolevSpace m) :=
  Function.Injective.module ℂ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ DFunLike.coe_injective
    fun _ _ ↦ rfl

private lemma derivBargmann_add {m : ℕ} (f g : FockSobolevSpace m) :
    (f + g).derivBargmann = f.derivBargmann + g.derivBargmann := by
  ext k z : 2
  change (f + g).derivBargmann k z = (f.derivBargmann k + g.derivBargmann k) z
  rw [derivBargmann_apply, RKHS.coe_add, Pi.add_apply, derivBargmann_apply, derivBargmann_apply]
  exact iteratedDeriv_add (f.differentiable.contDiff (n := (k.1 : WithTop ℕ∞))).contDiffAt
    (g.differentiable.contDiff (n := (k.1 : WithTop ℕ∞))).contDiffAt

private lemma derivBargmann_smul {m : ℕ} (c : ℂ) (f : FockSobolevSpace m) :
    (c • f).derivBargmann = c • f.derivBargmann := by
  ext k z : 2
  change (c • f).derivBargmann k z = (c • f.derivBargmann k) z
  rw [derivBargmann_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, derivBargmann_apply]
  exact iteratedDeriv_const_mul_field c (f : ℂ → ℂ)

/-- Canonical `ℂ`-linear map embedding `FockSobolevSpace m` into
`PiLp 2 (fun _ : Fin (m + 1) ↦ BargmannFockSpace 1)`. -/
def toPiLpLinearMap (m : ℕ) :
    FockSobolevSpace m →ₗ[ℂ] PiLp 2 (fun _ : Fin (m + 1) ↦ BargmannFockSpace 1) where
  toFun f := WithLp.toLp 2 f.derivBargmann
  map_add' f g := WithLp.ofLp_injective 2 (derivBargmann_add f g)
  map_smul' c f := WithLp.ofLp_injective 2 (derivBargmann_smul c f)

theorem toPiLpLinearMap_def (m : ℕ) (f : FockSobolevSpace m) :
    toPiLpLinearMap m f = WithLp.toLp 2 f.derivBargmann := by rfl

theorem toPiLpLinearMap_injective (m : ℕ) : Function.Injective (toPiLpLinearMap m) := by
  intro f g h
  ext z
  have h0 : f.derivBargmann 0 z = g.derivBargmann 0 z := by
    have hk := congrArg (fun x : PiLp 2 (fun _ : Fin (m + 1) ↦ BargmannFockSpace 1) ↦ x 0) h
    exact congrArg (fun u : BargmannFockSpace 1 ↦ u z) hk
  simpa only [derivBargmann_apply, Fin.val_zero, iteratedDeriv_zero] using h0

instance instNormedAddCommGroup (m : ℕ) : NormedAddCommGroup (FockSobolevSpace m) :=
  NormedAddCommGroup.induced (FockSobolevSpace m)
    (PiLp 2 (fun _ : Fin (m + 1) ↦ BargmannFockSpace 1))
    (toPiLpLinearMap m).toAddMonoidHom (toPiLpLinearMap_injective m)

instance instInnerProductSpace (m : ℕ) : InnerProductSpace ℂ (FockSobolevSpace m) :=
  { NormedSpace.induced ℂ (FockSobolevSpace m)
      (PiLp 2 (fun _ : Fin (m + 1) ↦ BargmannFockSpace 1)) (toPiLpLinearMap m) with
    inner := fun f g ↦ ⟪toPiLpLinearMap m f, toPiLpLinearMap m g⟫_ℂ
    norm_sq_eq_re_inner := fun f ↦ norm_sq_eq_re_inner (toPiLpLinearMap m f)
    conj_inner_symm := fun f g ↦ conj_inner_symm (toPiLpLinearMap m f) (toPiLpLinearMap m g)
    add_left := fun f g h ↦ by
      change ⟪toPiLpLinearMap m (f + g), toPiLpLinearMap m h⟫_ℂ = _
      rw [map_add, inner_add_left]
    smul_left := fun f g c ↦ by
      change ⟪toPiLpLinearMap m (c • f), toPiLpLinearMap m g⟫_ℂ = _
      rw [map_smul, inner_smul_left] }

theorem norm_sq_eq_sum (m : ℕ) (f : FockSobolevSpace m) :
    ‖f‖ ^ 2 = ∑ k : Fin (m + 1), ‖f.derivBargmann k‖ ^ 2 := by
  change ‖toPiLpLinearMap m f‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem norm_derivBargmann_le (m : ℕ) (f : FockSobolevSpace m) (k : Fin (m + 1)) :
    ‖f.derivBargmann k‖ ≤ ‖f‖ := by
  have hsq : ‖f.derivBargmann k‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_eq_sum]
    exact Finset.single_le_sum (fun (j : Fin (m + 1)) _ ↦ sq_nonneg (‖f.derivBargmann j‖))
      (Finset.mem_univ k)
  nlinarith [norm_nonneg (f.derivBargmann k), norm_nonneg f]

instance instNontrivial (m : ℕ) : Nontrivial (FockSobolevSpace m) :=
  ⟨⟨⟨fun _ ↦ 1, differentiable_const 1, fun k _ ↦ by
      rcases k with _ | k
      · simp [memLp_const]
      · have h0 : iteratedDeriv (k + 1) (fun _ : ℂ ↦ (1 : ℂ)) = 0 := funext fun _ ↦ by
          rw [iteratedDeriv_const]; simp
        rw [h0]
        exact MemLp.zero⟩,
    0, fun h ↦ by simpa using congrArg (fun f : FockSobolevSpace m ↦ f 0) h⟩⟩

private lemma entireTaylorCoeff_deriv (g : ℂ → ℂ) (j : ℕ) :
    entireTaylorCoeff (deriv g) j = ((j + 1 : ℕ) : ℂ) * entireTaylorCoeff g (j + 1) := by
  rw [entireTaylorCoeff_def, entireTaylorCoeff_def, ← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have hj : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  field_simp [hj, hf]

private lemma entireTaylorCoeff_bargmannOne (g : BargmannFockSpace 1) (j : ℕ) :
    entireTaylorCoeff (g : ℂ → ℂ) j =
      ((Real.sqrt (j.factorial : ℝ) : ℝ) : ℂ) / (j.factorial : ℂ) * ⟪fockMonomial 1 j, g⟫_ℂ := by
  rw [entireTaylorCoeff_def, BargmannFockSpace.inner_fockMonomial_left]
  simp only [one_pow, one_mul]
  have hsq : ((Real.sqrt (j.factorial : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr j.factorial_pos)).ne'
  field_simp [hsq]

instance instCompleteSpace (m : ℕ) : CompleteSpace (FockSobolevSpace m) := by
  refine Metric.complete_of_cauchySeq_tendsto fun s hs ↦ ?_
  have hsPi : CauchySeq (fun n ↦ toPiLpLinearMap m (s n)) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hs ε hε
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hsPi
  have hcomp (k : Fin (m + 1)) : Tendsto (fun n ↦ (s n).derivBargmann k) atTop (𝓝 (v k)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ BargmannFockSpace 1)
      k).continuousAt.tendsto.comp hv
  have htaylor (k : Fin (m + 1)) (j : ℕ) :
      Tendsto (fun n ↦ entireTaylorCoeff ((s n).derivBargmann k : ℂ → ℂ) j) atTop
        (𝓝 (entireTaylorCoeff (v k : ℂ → ℂ) j)) := by
    simp_rw [entireTaylorCoeff_bargmannOne]
    exact (Filter.Tendsto.inner (tendsto_const_nhds (x := fockMonomial 1 j))
      (hcomp k)).const_mul _
  have hderiv_eq : ∀ (k : ℕ) (hk : k + 1 ≤ m),
      deriv ((v ⟨k, by omega⟩ : BargmannFockSpace 1) : ℂ → ℂ) =
        ((v ⟨k + 1, by omega⟩ : BargmannFockSpace 1) : ℂ → ℂ) := by
    intro k hk
    have hdiff_d : Differentiable ℂ (deriv ((v ⟨k, by omega⟩ : BargmannFockSpace 1) : ℂ → ℂ)) := by
      simpa only [iteratedDeriv_one] using
        ((v ⟨k, by omega⟩).differentiable.contDiff (n := ⊤)).differentiable_iteratedDeriv 1
          (WithTop.coe_lt_top _)
    refine eq_of_entireTaylorCoeff_eq hdiff_d (v ⟨k + 1, by omega⟩).differentiable fun j ↦ ?_
    have hstep (n : ℕ) :
        entireTaylorCoeff ((s n).derivBargmann ⟨k + 1, by omega⟩ : ℂ → ℂ) j =
          ((j + 1 : ℕ) : ℂ) * entireTaylorCoeff ((s n).derivBargmann ⟨k, by omega⟩ : ℂ → ℂ)
            (j + 1) := by
      have hfn1 : ((s n).derivBargmann ⟨k + 1, by omega⟩ : ℂ → ℂ) =
          deriv ((s n).derivBargmann ⟨k, by omega⟩ : ℂ → ℂ) := funext fun z ↦ by
        rw [derivBargmann_apply, iteratedDeriv_succ]
        exact (congrArg deriv (funext fun w ↦ ((s n).derivBargmann_apply ⟨k, by omega⟩ w).symm)) ▸
          rfl
      rw [hfn1, entireTaylorCoeff_deriv]
    have hlim_rhs : Tendsto
        (fun n ↦ entireTaylorCoeff ((s n).derivBargmann ⟨k + 1, by omega⟩ : ℂ → ℂ) j) atTop
        (𝓝 (((j + 1 : ℕ) : ℂ) * entireTaylorCoeff (v ⟨k, by omega⟩ : ℂ → ℂ) (j + 1))) := by
      simp_rw [hstep]
      exact (htaylor ⟨k, by omega⟩ (j + 1)).const_mul _
    rw [entireTaylorCoeff_deriv]
    exact (tendsto_nhds_unique (htaylor ⟨k + 1, by omega⟩ j) hlim_rhs).symm
  have hv_iter : ∀ (k : ℕ) (hk : k ≤ m),
      iteratedDeriv k (v 0 : ℂ → ℂ) = (v ⟨k, by omega⟩ : ℂ → ℂ) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hk), hderiv_eq k hk]
  let w : FockSobolevSpace m :=
    ⟨(v 0 : ℂ → ℂ), (v 0).differentiable, fun k hk ↦ by
      rw [hv_iter k hk]
      exact (v ⟨k, by omega⟩).memLp⟩
  have hw_eq : toPiLpLinearMap m w = v := by
    apply WithLp.ofLp_injective 2
    ext k : 1
    apply DFunLike.coe_injective
    ext z
    change w.derivBargmann k z = v k z
    rw [derivBargmann_apply]
    have hw0 : (w : ℂ → ℂ) = (v 0 : ℂ → ℂ) := rfl
    rw [hw0, hv_iter k.1 (Nat.lt_succ_iff.mp k.2)]
  refine ⟨w, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist : dist (s n) w = dist (toPiLpLinearMap m (s n)) v := by
    rw [← hw_eq]; rfl
  rw [hdist]
  exact hN n hn

end FockSobolevSpace

private lemma descFactorial_mul_factorial (n k : ℕ) :
    (n + k).descFactorial k * n.factorial = (n + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.succ_descFactorial_succ, Nat.factorial_succ, mul_assoc, ih]

private lemma iteratedDeriv_iteratedDeriv (f : ℂ → ℂ) (n k : ℕ) :
    iteratedDeriv n (iteratedDeriv k f) = iteratedDeriv (n + k) f := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ, Nat.succ_add]

/-- The `n`-th Taylor coefficient of `iteratedDeriv k f` is `(n + k).descFactorial k` times the
`(n + k)`-th Taylor coefficient of `f`. -/
theorem entireTaylorCoeff_iteratedDeriv (f : ℂ → ℂ) (k n : ℕ) :
    entireTaylorCoeff (iteratedDeriv k f) n =
      ((n + k).descFactorial k : ℂ) * entireTaylorCoeff f (n + k) := by
  rw [entireTaylorCoeff_def, entireTaylorCoeff_def, iteratedDeriv_iteratedDeriv]
  have hfac : ((n + k).descFactorial k : ℂ) * (n.factorial : ℂ) = ((n + k).factorial : ℂ) := by
    exact_mod_cast descFactorial_mul_factorial n k
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← hfac]
  field_simp [hn]

/-- The `j`-th Taylor coefficient of `z ↦ z ^ m * f z` for entire `f` is `entireTaylorCoeff f
(j - m)` when `m ≤ j` and `0` otherwise. -/
theorem entireTaylorCoeff_zpow_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (m j : ℕ) :
    entireTaylorCoeff (fun z ↦ z ^ m * f z) j =
      if m ≤ j then entireTaylorCoeff f (j - m) else 0 := by
  let b : ℕ → ℂ := fun k ↦ if m ≤ k then entireTaylorCoeff f (k - m) else 0
  have hhas : ∀ z : ℂ, HasSum (fun k : ℕ ↦ b k * z ^ k) (z ^ m * f z) := fun z ↦ by
    have h1 : HasSum (fun n : ℕ ↦ b (n + m) * z ^ (n + m)) (z ^ m * f z) := by
      refine ((hasSum_entireTaylorCoeff_mul_pow hf z).mul_left (z ^ m)).congr_fun fun n ↦ ?_
      have hle : m ≤ n + m := Nat.le_add_left m n
      simp only [b, hle, ↓reduceIte, Nat.add_sub_cancel, pow_add]
      ring
    have hfin : ∑ i ∈ Finset.range m, b i * z ^ i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hlt : ¬ m ≤ i := not_le.mpr (Finset.mem_range.mp hi)
      simp [b, hlt]
    exact (hasSum_nat_add_iff' m).mp (by rwa [hfin, sub_zero])
  exact (entireTaylorCoeff_of_hasSum_entire hhas).2 j

private lemma memLp_iteratedDeriv_iff_summable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) :
    MemLp (iteratedDeriv k f) 2 (gaussianPlanarMeasure 1) ↔
      Summable (fun n : ℕ ↦ (n.descFactorial k : ℝ) * ‖entireTaylorCoeff f n‖ ^ 2 *
        (n.factorial : ℝ)) := by
  have hk_diff : Differentiable ℂ (iteratedDeriv k f) :=
    (hf.contDiff (n := ⊤)).differentiable_iteratedDeriv k (WithTop.coe_lt_top _)
  rw [memLp_gaussianPlanarMeasure_one_iff_summable hk_diff]
  conv_rhs => rw [← summable_nat_add_iff k]
  refine summable_congr fun n ↦ ?_
  have hfac : ((n + k).descFactorial k : ℝ) * (n.factorial : ℝ) = ((n + k).factorial : ℝ) := by
    exact_mod_cast descFactorial_mul_factorial n k
  rw [entireTaylorCoeff_iteratedDeriv, norm_mul, Complex.norm_natCast, mul_pow]
  calc (((n + k).descFactorial k : ℝ) ^ 2 * ‖entireTaylorCoeff f (n + k)‖ ^ 2) * (n.factorial : ℝ)
      = ((n + k).descFactorial k : ℝ) * ‖entireTaylorCoeff f (n + k)‖ ^ 2 *
          (((n + k).descFactorial k : ℝ) * (n.factorial : ℝ)) := by ring
    _ = ((n + k).descFactorial k : ℝ) * ‖entireTaylorCoeff f (n + k)‖ ^ 2 *
          ((n + k).factorial : ℝ) := by rw [hfac]

private lemma memLp_zpow_mul_iff_summable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (m : ℕ) :
    MemLp (fun z ↦ z ^ m * f z) 2 (gaussianPlanarMeasure 1) ↔
      Summable (fun n : ℕ ↦ ((n + m).descFactorial m : ℝ) * ‖entireTaylorCoeff f n‖ ^ 2 *
        (n.factorial : ℝ)) := by
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ z ^ m * f z) := (differentiable_pow m).mul hf
  rw [memLp_gaussianPlanarMeasure_one_iff_summable hdiff]
  conv_lhs => rw [← summable_nat_add_iff m]
  refine summable_congr fun n ↦ ?_
  have hfac : ((n + m).descFactorial m : ℝ) * (n.factorial : ℝ) = ((n + m).factorial : ℝ) := by
    exact_mod_cast descFactorial_mul_factorial n m
  rw [entireTaylorCoeff_zpow_mul hf m (n + m), ite_eq_left_iff.mpr (fun h ↦ absurd
    (Nat.le_add_left m n) h), Nat.add_sub_cancel, ← hfac]
  ring

private lemma descFactorial_le_add_descFactorial {k m : ℕ} (hk : k ≤ m) (n : ℕ) :
    n.descFactorial k ≤ (n + m).descFactorial m := by
  have h1 : n.descFactorial k ≤ (n + k).descFactorial k :=
    Nat.descFactorial_le k (Nat.le_add_right n k)
  have h2 : (n + k).descFactorial k * n.factorial ≤ (n + m).descFactorial m * n.factorial := by
    rw [descFactorial_mul_factorial, descFactorial_mul_factorial]
    exact Nat.factorial_le (by omega)
  exact h1.trans (Nat.le_of_mul_le_mul_right h2 n.factorial_pos)

private lemma descFactorial_eq_prod_range (n k : ℕ) :
    n.descFactorial k = ∏ i ∈ Finset.range k, (n - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, ih, Finset.prod_range_succ, mul_comm]

private lemma add_descFactorial_le_mul (m n : ℕ) :
    (n + m).descFactorial m ≤ ((2 * m).factorial + (m + 1) ^ m) * (1 + n.descFactorial m) := by
  rcases lt_or_ge n m with hnm | hmn
  · have h1 : (n + m).descFactorial m ≤ (2 * m).factorial := by
      have hm1 : (n + m).descFactorial m ≤ (n + m).descFactorial m * n.factorial :=
        Nat.le_mul_of_pos_right _ n.factorial_pos
      rw [descFactorial_mul_factorial] at hm1
      exact hm1.trans (Nat.factorial_le (by omega))
    have h2 : (2 * m).factorial ≤ ((2 * m).factorial + (m + 1) ^ m) * (1 + n.descFactorial m) := by
      have hpos : 1 ≤ 1 + n.descFactorial m := Nat.le_add_right 1 _
      calc (2 * m).factorial ≤ ((2 * m).factorial + (m + 1) ^ m) * 1 := by omega
        _ ≤ ((2 * m).factorial + (m + 1) ^ m) * (1 + n.descFactorial m) := by gcongr
    exact h1.trans h2
  · have hprod : (n + m).descFactorial m ≤ (m + 1) ^ m * n.descFactorial m := by
      rw [descFactorial_eq_prod_range, descFactorial_eq_prod_range, ← Finset.card_range m,
        ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      have hni : 1 ≤ n - i := by omega
      have hmul : m ≤ m * (n - i) := Nat.le_mul_of_pos_right m hni
      have heq1 : n + m - i = (n - i) + m := by omega
      rw [heq1]
      calc (n - i) + m ≤ (n - i) + m * (n - i) := Nat.add_le_add_left hmul _
        _ = (m + 1) * (n - i) := by ring
    calc (n + m).descFactorial m ≤ (m + 1) ^ m * n.descFactorial m := hprod
      _ ≤ ((2 * m).factorial + (m + 1) ^ m) * (1 + n.descFactorial m) := by gcongr <;> omega

/-- Cho–Zhu characterization: an entire function `f : ℂ → ℂ` has derivatives of all orders
`k ≤ m` in `L^2(ℂ, dμ_1)` iff `z ↦ z ^ m * f z` belongs to `L^2(ℂ, dμ_1)`. -/
theorem forall_memLp_iteratedDeriv_iff_memLp_zpow_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (m : ℕ) :
    (∀ k ≤ m, MemLp (iteratedDeriv k f) 2 (gaussianPlanarMeasure 1)) ↔
      MemLp (fun z ↦ z ^ m * f z) 2 (gaussianPlanarMeasure 1) := by
  rw [memLp_zpow_mul_iff_summable hf m]
  refine ⟨fun h ↦ ?_, fun h k hk ↦ ?_⟩
  · have h0 := (memLp_iteratedDeriv_iff_summable hf 0).mp (h 0 (Nat.zero_le m))
    have hm := (memLp_iteratedDeriv_iff_summable hf m).mp (h m le_rfl)
    simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul] at h0
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((h0.add hm).mul_left (((2 * m).factorial + (m + 1) ^ m : ℕ) : ℝ))
    have hle : ((n + m).descFactorial m : ℝ) ≤
        (((2 * m).factorial + (m + 1) ^ m : ℕ) : ℝ) * (1 + (n.descFactorial m : ℝ)) := by
      exact_mod_cast add_descFactorial_le_mul m n
    calc ((n + m).descFactorial m : ℝ) * ‖entireTaylorCoeff f n‖ ^ 2 * (n.factorial : ℝ)
        ≤ (((2 * m).factorial + (m + 1) ^ m : ℕ) : ℝ) * (1 + (n.descFactorial m : ℝ)) *
            ‖entireTaylorCoeff f n‖ ^ 2 * (n.factorial : ℝ) := by gcongr
      _ = (((2 * m).factorial + (m + 1) ^ m : ℕ) : ℝ) *
            (‖entireTaylorCoeff f n‖ ^ 2 * (n.factorial : ℝ) +
              (n.descFactorial m : ℝ) * ‖entireTaylorCoeff f n‖ ^ 2 * (n.factorial : ℝ)) := by ring
  · rw [memLp_iteratedDeriv_iff_summable hf k]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h
    have hle : (n.descFactorial k : ℝ) ≤ ((n + m).descFactorial m : ℝ) := by
      exact_mod_cast descFactorial_le_add_descFactorial hk n
    gcongr

private lemma descFactorial_le_rpow_nat {θ : ℝ} (hθ : 0 < θ) {k m : ℕ} (hk : k ≤ m) (n : ℕ) :
    (n.descFactorial k : ℝ) ≤ (max 1 θ⁻¹) ^ m * ((n : ℝ) + θ) ^ (m : ℝ) := by
  rw [Real.rpow_natCast]
  have hmax : 1 ≤ max 1 θ⁻¹ := le_max_left _ _
  have hmax_pow : 1 ≤ (max 1 θ⁻¹) ^ m := one_le_pow₀ hmax
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
  · simp only [Nat.descFactorial_zero, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ max 1 θ⁻¹ * ((n : ℝ) + θ) := by
      calc (1 : ℝ) = θ⁻¹ * θ := (inv_mul_cancel₀ hθ.ne').symm
        _ ≤ max 1 θ⁻¹ * ((n : ℝ) + θ) :=
          mul_le_mul (le_max_right _ _) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hθ.le
            (by positivity)
    calc (1 : ℝ) = (1 : ℝ) ^ m := (one_pow m).symm
      _ ≤ (max 1 θ⁻¹ * ((n : ℝ) + θ)) ^ m := pow_le_pow_left₀ zero_le_one h1 m
      _ = (max 1 θ⁻¹) ^ m * ((n : ℝ) + θ) ^ m := mul_pow _ _ _
  · rcases lt_or_ge n k with hnk | hkn
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hnk, Nat.cast_zero]
      positivity
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) + θ := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hkpos.trans_le hkn)
        linarith
      calc (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.descFactorial_le_pow n k
        _ ≤ ((n : ℝ) + θ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k
        _ ≤ ((n : ℝ) + θ) ^ m := pow_le_pow_right₀ hn1 hk
        _ = 1 * ((n : ℝ) + θ) ^ m := (one_mul _).symm
        _ ≤ (max 1 θ⁻¹) ^ m * ((n : ℝ) + θ) ^ m := by gcongr

private lemma rpow_nat_le_descFactorial_sum {θ : ℝ} (hθ : 0 < θ) (m n : ℕ) :
    ((n : ℝ) + θ) ^ (m : ℝ) ≤
      2 * ((m : ℝ) + 1 + θ) ^ m * ∑ k : Fin (m + 1), (n.descFactorial k.1 : ℝ) := by
  rw [Real.rpow_natCast]
  have h1 : (1 : ℝ) ≤ ∑ k : Fin (m + 1), (n.descFactorial k.1 : ℝ) := by
    have hmem : (0 : Fin (m + 1)) ∈ Finset.univ := Finset.mem_univ _
    simpa only [Fin.val_zero, Nat.descFactorial_zero, Nat.cast_one] using
      Finset.single_le_sum (f := fun k : Fin (m + 1) ↦ (n.descFactorial k.1 : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) hmem
  have hm_le : (n.descFactorial m : ℝ) ≤ ∑ k : Fin (m + 1), (n.descFactorial k.1 : ℝ) := by
    have hmem : (Fin.last m : Fin (m + 1)) ∈ Finset.univ := Finset.mem_univ _
    simpa only [Fin.val_last] using
      Finset.single_le_sum (f := fun k : Fin (m + 1) ↦ (n.descFactorial k.1 : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) hmem
  have hbase : ((n : ℝ) + θ) ^ m ≤ ((m : ℝ) + 1 + θ) ^ m * (1 + (n.descFactorial m : ℝ)) := by
    rcases lt_or_ge n m with hnm | hmn
    · have hle : (n : ℝ) + θ ≤ (m : ℝ) + 1 + θ := by
        have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm.le
        linarith
      calc ((n : ℝ) + θ) ^ m ≤ ((m : ℝ) + 1 + θ) ^ m * 1 := by
            rw [mul_one]; exact pow_le_pow_left₀ (by positivity) hle m
        _ ≤ ((m : ℝ) + 1 + θ) ^ m * (1 + (n.descFactorial m : ℝ)) := by
            gcongr; linarith [Nat.cast_nonneg (α := ℝ) (n.descFactorial m)]
    · have hprod : ((n : ℝ) + θ) ^ m ≤ ((m : ℝ) + 1 + θ) ^ m * (n.descFactorial m : ℝ) := by
        rw [descFactorial_eq_prod_range, Nat.cast_prod]
        have hL : ((n : ℝ) + θ) ^ m = ∏ _i ∈ Finset.range m, ((n : ℝ) + θ) := by
          rw [Finset.prod_const, Finset.card_range]
        have hR : ((m : ℝ) + 1 + θ) ^ m = ∏ _i ∈ Finset.range m, ((m : ℝ) + 1 + θ) := by
          rw [Finset.prod_const, Finset.card_range]
        rw [hL, hR, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
        have him : i < m := Finset.mem_range.mp hi
        have hni1 : (1 : ℝ) ≤ ((n - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - i)
        have heq_n : (n : ℝ) = ((n - i : ℕ) : ℝ) + (i : ℝ) := by
          exact_mod_cast (Nat.sub_add_cancel (by omega : i ≤ n)).symm
        have him_r : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast him.le
        nlinarith
      calc ((n : ℝ) + θ) ^ m ≤ ((m : ℝ) + 1 + θ) ^ m * (n.descFactorial m : ℝ) := hprod
        _ ≤ ((m : ℝ) + 1 + θ) ^ m * (1 + (n.descFactorial m : ℝ)) := by gcongr; linarith
  calc ((n : ℝ) + θ) ^ m ≤ ((m : ℝ) + 1 + θ) ^ m * (1 + (n.descFactorial m : ℝ)) := hbase
    _ ≤ ((m : ℝ) + 1 + θ) ^ m * (2 * ∑ k : Fin (m + 1), (n.descFactorial k.1 : ℝ)) := by
        gcongr; linarith
    _ = 2 * ((m : ℝ) + 1 + θ) ^ m * ∑ k : Fin (m + 1), (n.descFactorial k.1 : ℝ) := by ring

private lemma FockSobolevSpace.summable_descFactorial_norm_sq {m : ℕ} (g : FockSobolevSpace m)
    (k : Fin (m + 1)) :
    Summable (fun n : ℕ ↦ (n.descFactorial k.1 : ℝ) * ‖entireTaylorCoeff g n‖ ^ 2 *
      (n.factorial : ℝ)) :=
  (memLp_iteratedDeriv_iff_summable g.differentiable k.1).mp
    (g.memLp_iteratedDeriv (Nat.lt_succ_iff.mp k.2))

private lemma FockSobolevSpace.hasSum_norm_sq_tsum {m : ℕ} (g : FockSobolevSpace m) :
    HasSum (fun n : ℕ ↦ (∑ k : Fin (m + 1), (n.descFactorial k.1 : ℝ)) *
      ‖entireTaylorCoeff g n‖ ^ 2 * (n.factorial : ℝ)) (‖g‖ ^ 2) := by
  have hcomp (k : Fin (m + 1)) :
      HasSum (fun n : ℕ ↦ (n.descFactorial k.1 : ℝ) * ‖entireTaylorCoeff g n‖ ^ 2 *
        (n.factorial : ℝ)) (‖g.derivBargmann k‖ ^ 2) := by
    have hsum_full := g.summable_descFactorial_norm_sq k
    have heq_tsum :
        ∑' n : ℕ, (n.descFactorial k.1 : ℝ) * ‖entireTaylorCoeff g n‖ ^ 2 * (n.factorial : ℝ) =
          ‖g.derivBargmann k‖ ^ 2 := by
      rw [bargmannFockOne_norm_sq_eq_tsum, ← hsum_full.sum_add_tsum_nat_add k.1]
      have hzero : ∑ i ∈ Finset.range k.1, (i.descFactorial k.1 : ℝ) *
          ‖entireTaylorCoeff g i‖ ^ 2 * (i.factorial : ℝ) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi), Nat.cast_zero,
            zero_mul, zero_mul]
      rw [hzero, zero_add]
      refine tsum_congr fun n ↦ ?_
      have hfac : ((n + k.1).descFactorial k.1 : ℝ) * (n.factorial : ℝ) =
          ((n + k.1).factorial : ℝ) := by
        exact_mod_cast descFactorial_mul_factorial n k.1
      have hfn : (g.derivBargmann k : ℂ → ℂ) = iteratedDeriv k.1 (g : ℂ → ℂ) := funext fun z ↦
        g.derivBargmann_apply k z
      rw [hfn, entireTaylorCoeff_iteratedDeriv, norm_mul, Complex.norm_natCast, mul_pow, ← hfac]
      ring
    exact heq_tsum ▸ hsum_full.hasSum
  rw [FockSobolevSpace.norm_sq_eq_sum]
  exact (hasSum_sum fun k _ ↦ hcomp k).congr_fun fun n ↦ by simp only [Finset.sum_mul]

/-- Continuous `ℂ`-linear equivalence between `WeightedFockSpace θ m` (`θ > 0`, `m : ℕ`) and
the Fock–Sobolev space `FockSobolevSpace m`, preserving pointwise evaluation on `ℂ`. -/
def weightedFockNatEquivFockSobolev {θ : ℝ} (hθ : 0 < θ) (m : ℕ) :
    WeightedFockSpace θ m ≃L[ℂ] FockSobolevSpace m :=
  let C₁ : ℝ := Real.sqrt (((m : ℝ) + 1) * (max 1 θ⁻¹) ^ m)
  let C₂ : ℝ := Real.sqrt (2 * ((m : ℝ) + 1 + θ) ^ m)
  let hto (f : WeightedFockSpace θ m) :
      ∀ k ≤ m, MemLp (iteratedDeriv k (f : ℂ → ℂ)) 2 (gaussianPlanarMeasure 1) := fun k hk ↦
    (memLp_iteratedDeriv_iff_summable f.differentiable k).mpr
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
        calc (n.descFactorial k : ℝ) * ‖entireTaylorCoeff f n‖ ^ 2 * (n.factorial : ℝ)
            ≤ ((max 1 θ⁻¹) ^ m * ((n : ℝ) + θ) ^ (m : ℝ)) * ‖entireTaylorCoeff f n‖ ^ 2 *
                (n.factorial : ℝ) := by gcongr; exact descFactorial_le_rpow_nat hθ hk n
          _ = (max 1 θ⁻¹) ^ m * (((n : ℝ) + θ) ^ (m : ℝ) * ‖entireTaylorCoeff f n‖ ^ 2 *
                (n.factorial : ℝ)) := by ring)
        ((f.summable_norm_sq hθ).mul_left ((max 1 θ⁻¹) ^ m)))
  let hinv (g : FockSobolevSpace m) :
      Summable (fun n : ℕ ↦ ((n : ℝ) + θ) ^ (m : ℝ) * ‖entireTaylorCoeff g n‖ ^ 2 *
        (n.factorial : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      calc ((n : ℝ) + θ) ^ (m : ℝ) * ‖entireTaylorCoeff g n‖ ^ 2 * (n.factorial : ℝ)
          ≤ (2 * ((m : ℝ) + 1 + θ) ^ m * ∑ k : Fin (m + 1), (n.descFactorial k.1 : ℝ)) *
              ‖entireTaylorCoeff g n‖ ^ 2 * (n.factorial : ℝ) := by
            gcongr; exact rpow_nat_le_descFactorial_sum hθ m n
        _ = 2 * ((m : ℝ) + 1 + θ) ^ m * ((∑ k : Fin (m + 1), (n.descFactorial k.1 : ℝ)) *
              ‖entireTaylorCoeff g n‖ ^ 2 * (n.factorial : ℝ)) := by ring)
      (g.hasSum_norm_sq_tsum.summable.mul_left (2 * ((m : ℝ) + 1 + θ) ^ m))
  let toF : WeightedFockSpace θ m →L[ℂ] FockSobolevSpace m :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨f, f.differentiable, hto f⟩
        map_add' := fun _ _ ↦ FockSobolevSpace.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ FockSobolevSpace.ext fun _ ↦ rfl }
      C₁ fun f ↦ by
        let g : FockSobolevSpace m := ⟨f, f.differentiable, hto f⟩
        change ‖g‖ ≤ C₁ * ‖f‖
        have hC₁ : 0 ≤ C₁ := Real.sqrt_nonneg _
        have hsq : ‖g‖ ^ 2 ≤ (C₁ * ‖f‖) ^ 2 := by
          rw [← g.hasSum_norm_sq_tsum.tsum_eq, mul_pow, Real.sq_sqrt (by positivity),
            f.norm_sq_eq_tsum hθ, ← tsum_mul_left]
          refine g.hasSum_norm_sq_tsum.summable.tsum_le_tsum (fun n ↦ ?_)
            ((f.summable_norm_sq hθ).mul_left _)
          have hsum_le : (∑ k : Fin (m + 1), (n.descFactorial k.1 : ℝ)) ≤
              ((m : ℝ) + 1) * (max 1 θ⁻¹) ^ m * ((n : ℝ) + θ) ^ (m : ℝ) := by
            calc ∑ k : Fin (m + 1), (n.descFactorial k.1 : ℝ)
                ≤ ∑ _k : Fin (m + 1), (max 1 θ⁻¹) ^ m * ((n : ℝ) + θ) ^ (m : ℝ) :=
                  Finset.sum_le_sum fun k _ ↦ descFactorial_le_rpow_nat hθ
                    (Nat.lt_succ_iff.mp k.2) n
              _ = ((m : ℝ) + 1) * (max 1 θ⁻¹) ^ m * ((n : ℝ) + θ) ^ (m : ℝ) := by
                  simp [Finset.sum_const]; ring
          change (∑ k : Fin (m + 1), (n.descFactorial k.1 : ℝ)) * ‖entireTaylorCoeff f n‖ ^ 2 *
              (n.factorial : ℝ) ≤ _
          calc (∑ k : Fin (m + 1), (n.descFactorial k.1 : ℝ)) * ‖entireTaylorCoeff f n‖ ^ 2 *
                (n.factorial : ℝ)
              ≤ (((m : ℝ) + 1) * (max 1 θ⁻¹) ^ m * ((n : ℝ) + θ) ^ (m : ℝ)) *
                  ‖entireTaylorCoeff f n‖ ^ 2 * (n.factorial : ℝ) := by gcongr
            _ = ((m : ℝ) + 1) * (max 1 θ⁻¹) ^ m * (((n : ℝ) + θ) ^ (m : ℝ) *
                  ‖entireTaylorCoeff f n‖ ^ 2 * (n.factorial : ℝ)) := by ring
        exact (sq_le_sq₀ (norm_nonneg g) (mul_nonneg hC₁ (norm_nonneg f))).mp hsq
  let invF : FockSobolevSpace m →L[ℂ] WeightedFockSpace θ m :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ WeightedFockSpace.ofEntire hθ g g.differentiable (hinv g)
        map_add' := fun _ _ ↦ WeightedFockSpace.ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ WeightedFockSpace.ext fun _ ↦ by simp }
      C₂ fun g ↦ by
        let f : WeightedFockSpace θ m := WeightedFockSpace.ofEntire hθ g g.differentiable (hinv g)
        have hf_coe : (f : ℂ → ℂ) = (g : ℂ → ℂ) :=
          WeightedFockSpace.coe_ofEntire hθ g g.differentiable (hinv g)
        change ‖f‖ ≤ C₂ * ‖g‖
        have hC₂ : 0 ≤ C₂ := Real.sqrt_nonneg _
        have hsq : ‖f‖ ^ 2 ≤ (C₂ * ‖g‖) ^ 2 := by
          rw [f.norm_sq_eq_tsum hθ, mul_pow, Real.sq_sqrt (by positivity),
            ← g.hasSum_norm_sq_tsum.tsum_eq, ← tsum_mul_left]
          refine (f.summable_norm_sq hθ).tsum_le_tsum (fun n ↦ ?_)
            (g.hasSum_norm_sq_tsum.summable.mul_left _)
          rw [hf_coe]
          calc ((n : ℝ) + θ) ^ (m : ℝ) * ‖entireTaylorCoeff g n‖ ^ 2 * (n.factorial : ℝ)
              ≤ (2 * ((m : ℝ) + 1 + θ) ^ m * ∑ k : Fin (m + 1), (n.descFactorial k.1 : ℝ)) *
                  ‖entireTaylorCoeff g n‖ ^ 2 * (n.factorial : ℝ) := by
                gcongr; exact rpow_nat_le_descFactorial_sum hθ m n
            _ = 2 * ((m : ℝ) + 1 + θ) ^ m * ((∑ k : Fin (m + 1), (n.descFactorial k.1 : ℝ)) *
                  ‖entireTaylorCoeff g n‖ ^ 2 * (n.factorial : ℝ)) := by ring
        exact (sq_le_sq₀ (norm_nonneg f) (mul_nonneg hC₂ (norm_nonneg g))).mp hsq
  ContinuousLinearEquiv.equivOfInverse toF invF
    (fun f ↦ WeightedFockSpace.ext fun z ↦ by simp [toF, invF])
    (fun g ↦ FockSobolevSpace.ext fun z ↦ by simp [toF, invF])

@[simp, grind =] theorem weightedFockNatEquivFockSobolev_apply {θ : ℝ} (hθ : 0 < θ) (m : ℕ)
    (f : WeightedFockSpace θ m) (z : ℂ) :
    weightedFockNatEquivFockSobolev hθ m f z = f z := by
  rw [weightedFockNatEquivFockSobolev, ContinuousLinearEquiv.equivOfInverse_apply]
  simp

@[simp, grind =] theorem weightedFockNatEquivFockSobolev_symm_apply {θ : ℝ} (hθ : 0 < θ) (m : ℕ)
    (g : FockSobolevSpace m) (z : ℂ) :
    (weightedFockNatEquivFockSobolev hθ m).symm g z = g z := by
  rw [weightedFockNatEquivFockSobolev, ContinuousLinearEquiv.symm_equivOfInverse,
    ContinuousLinearEquiv.equivOfInverse_apply]
  simp

/-! ### 3. Remark 1.3: Pointwise Estimates and Counterexample -/

private lemma memℓp_evalVec {θ α : ℝ} (hθ : 0 < θ) (z : ℂ) :
    Memℓp (fun n : ℕ ↦ (((Real.sqrt (WeightedFockSpace.fockWeight θ α n))⁻¹ : ℝ) : ℂ) *
      conj z ^ n) 2 := by
  refine memℓp_gen ?_
  refine (summable_rpow_neg_mul_pow_div_factorial hθ α ‖z‖).congr fun n ↦ ?_
  have hw : WeightedFockSpace.fockWeight θ α n = ((n : ℝ) + θ) ^ α * (n.factorial : ℝ) := by
    rw [WeightedFockSpace.fockWeight_def]; simp [hθ]
  have hpos : 0 < WeightedFockSpace.fockWeight θ α n := WeightedFockSpace.fockWeight_pos θ α n
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul,
    Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_pow, Complex.norm_conj,
    mul_pow, inv_pow, Real.sq_sqrt hpos.le, hw, Real.rpow_neg (by positivity),
    ← pow_right_comm ‖z‖ 2 n]
  ring

/-- Cauchy–Schwarz pointwise bound: for every `f : WeightedFockSpace θ α` (`θ > 0`) and
`z : ℂ`, `‖f z‖ ≤ ‖f‖ * √(∑' n, (n + θ)^(-α) * |z|^(2n) / n!)`. -/
theorem WeightedFockSpace.norm_apply_le_sqrt_tsum {θ α : ℝ} (hθ : 0 < θ)
    (f : WeightedFockSpace θ α) (z : ℂ) :
    ‖f z‖ ≤ ‖f‖ *
      Real.sqrt (∑' n : ℕ, ((n : ℝ) + θ) ^ (-α) * (‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
  let kz : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ⟨fun n ↦ (((Real.sqrt (WeightedFockSpace.fockWeight θ α n))⁻¹ : ℝ) : ℂ) * conj z ^ n,
      memℓp_evalVec hθ z⟩
  have hinner : ⟪kz, WeightedFockSpace.equivLp θ α f⟫_ℂ = f z :=
    (lp.hasSum_inner kz (WeightedFockSpace.equivLp θ α f)).unique <|
      (hasSum_entireTaylorCoeff_mul_pow f.differentiable z).congr_fun fun n ↦ by
        have hw : 0 < Real.sqrt (WeightedFockSpace.fockWeight θ α n) :=
          Real.sqrt_pos.mpr (WeightedFockSpace.fockWeight_pos θ α n)
        dsimp only [kz]
        rw [RCLike.inner_apply, WeightedFockSpace.equivLp_apply]
        simp only [map_mul, Complex.conj_ofReal, map_pow, RCLike.conj_conj]
        have hmul : ((Real.sqrt (WeightedFockSpace.fockWeight θ α n) : ℝ) : ℂ) *
            (((Real.sqrt (WeightedFockSpace.fockWeight θ α n))⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hw.ne', Complex.ofReal_one]
        linear_combination entireTaylorCoeff f n * z ^ n * hmul
  have hnorm_kz : ‖kz‖ =
      Real.sqrt (∑' n : ℕ, ((n : ℝ) + θ) ^ (-α) * (‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
    have hsq := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) kz
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
    rw [← Real.sqrt_sq (norm_nonneg kz), hsq]
    congr 1
    refine tsum_congr fun n ↦ ?_
    have hw : WeightedFockSpace.fockWeight θ α n = ((n : ℝ) + θ) ^ α * (n.factorial : ℝ) := by
      rw [WeightedFockSpace.fockWeight_def]; simp [hθ]
    have hpos : 0 < WeightedFockSpace.fockWeight θ α n := WeightedFockSpace.fockWeight_pos θ α n
    dsimp only [kz]
    rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_pow,
      Complex.norm_conj, mul_pow, inv_pow, Real.sq_sqrt hpos.le, hw, Real.rpow_neg (by positivity),
      ← pow_right_comm ‖z‖ 2 n]
    ring
  calc ‖f z‖ = ‖⟪kz, WeightedFockSpace.equivLp θ α f⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖kz‖ * ‖WeightedFockSpace.equivLp θ α f‖ := norm_inner_le_norm _ _
    _ = ‖f‖ * Real.sqrt (∑' n : ℕ, ((n : ℝ) + θ) ^ (-α) * (‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
        rw [LinearIsometryEquiv.norm_map, hnorm_kz, mul_comm]

private lemma norm_apply_le_exp_sq_of_bound {θ α A B : ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hle : ∀ n : ℕ, ((n : ℝ) + θ) ^ (-α) ≤ A * B ^ n)
    (f : WeightedFockSpace θ α) (z : ℂ) :
    ‖f z‖ ≤ Real.sqrt A * Real.exp ((B / 2) * ‖z‖ ^ 2) * ‖f‖ := by
  have hexp : HasSum (fun n : ℕ ↦ (B * ‖z‖ ^ 2) ^ n / (n.factorial : ℝ))
      (Real.exp (B * ‖z‖ ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (B * ‖z‖ ^ 2)
  have htsum :
      ∑' n : ℕ, ((n : ℝ) + θ) ^ (-α) * (‖z‖ ^ 2) ^ n / (n.factorial : ℝ) ≤
        A * Real.exp (B * ‖z‖ ^ 2) := by
    rw [← hexp.tsum_eq, ← tsum_mul_left]
    refine (summable_rpow_neg_mul_pow_div_factorial hθ α ‖z‖).tsum_le_tsum (fun n ↦ ?_)
      (hexp.summable.mul_left A)
    calc ((n : ℝ) + θ) ^ (-α) * (‖z‖ ^ 2) ^ n / (n.factorial : ℝ)
        ≤ (A * B ^ n) * (‖z‖ ^ 2) ^ n / (n.factorial : ℝ) := by gcongr; exact hle n
      _ = A * ((B * ‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
          rw [mul_assoc A, ← mul_pow, mul_div_assoc]
  have hsqrt_exp : Real.sqrt (Real.exp (B * ‖z‖ ^ 2)) = Real.exp ((B / 2) * ‖z‖ ^ 2) := by
    conv_rhs => rw [← Real.sqrt_sq (Real.exp_pos ((B / 2) * ‖z‖ ^ 2)).le, sq, ← Real.exp_add]
    congr 2; ring
  calc ‖f z‖
      ≤ ‖f‖ * Real.sqrt (∑' n : ℕ, ((n : ℝ) + θ) ^ (-α) * (‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) :=
        f.norm_apply_le_sqrt_tsum hθ z
    _ ≤ ‖f‖ * Real.sqrt (A * Real.exp (B * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htsum) (norm_nonneg f)
    _ = Real.sqrt A * Real.exp ((B / 2) * ‖z‖ ^ 2) * ‖f‖ := by
        rw [Real.sqrt_mul hA.le, hsqrt_exp]; ring

/-- Repaired pointwise growth bound: for all `θ > 0` and `α : ℝ`, there exist `C₁ > 0` and
`C > 0` such that `‖f z‖ ≤ C₁ * Real.exp (C * ‖z‖ ^ 2) * ‖f‖` for every
`f : WeightedFockSpace θ α` and `z : ℂ`. -/
theorem exists_norm_apply_le_exp_sq {θ α : ℝ} (hθ : 0 < θ) :
    ∃ C₁ > 0, ∃ C > 0, ∀ (f : WeightedFockSpace θ α) (z : ℂ),
      ‖f z‖ ≤ C₁ * Real.exp (C * ‖z‖ ^ 2) * ‖f‖ := by
  obtain ⟨A, B, hA, hB, hle⟩ :
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ n : ℕ, ((n : ℝ) + θ) ^ (-α) ≤ A * B ^ n := by
    rcases le_or_gt 0 (-α) with hα | hα
    · refine ⟨(1 + θ) ^ (-α), (2 : ℝ) ^ (-α), by positivity, by positivity, fun n ↦ ?_⟩
      have h2n : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      calc ((n : ℝ) + θ) ^ (-α)
          ≤ ((1 + θ) * (2 : ℝ) ^ n) ^ (-α) := Real.rpow_le_rpow (by positivity) (by nlinarith) hα
        _ = (1 + θ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ n := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul zero_le_two, mul_comm (n : ℝ), Real.rpow_mul zero_le_two,
              Real.rpow_natCast]
    · refine ⟨θ ^ (-α), 1, by positivity, zero_lt_one, fun n ↦ ?_⟩
      rw [one_pow, mul_one]
      exact Real.rpow_le_rpow_of_nonpos hθ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hα.le
  exact ⟨Real.sqrt A, Real.sqrt_pos.mpr hA, B / 2, half_pos hB, fun f z ↦
    norm_apply_le_exp_sq_of_bound hθ hA hle f z⟩

/-- Sharp prefactor-free pointwise growth criterion: when `θ > 0` and `θ ^ (-α) ≤ 1`, the
unprefactored exponential bound `‖f z‖ ≤ Real.exp (C * ‖z‖ ^ 2) * ‖f‖` holds. -/
theorem exists_norm_apply_le_exp_sq_of_rpow_neg_le_one {θ α : ℝ} (hθ : 0 < θ)
    (hbound : θ ^ (-α) ≤ 1) :
    ∃ C > 0, ∀ (f : WeightedFockSpace θ α) (z : ℂ),
      ‖f z‖ ≤ Real.exp (C * ‖z‖ ^ 2) * ‖f‖ := by
  obtain ⟨B, hB, hle⟩ : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ((n : ℝ) + θ) ^ (-α) ≤ 1 * B ^ n := by
    rcases le_or_gt 0 α with hα | hα
    · refine ⟨1, zero_lt_one, fun n ↦ ?_⟩
      rw [one_pow, one_mul]
      exact (Real.rpow_le_rpow_of_nonpos hθ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (neg_nonpos.mpr hα)).trans hbound
    · have hθ1 : θ ≤ 1 := by
        by_contra hlt
        push Not at hlt
        have h1 : (1 : ℝ) < θ ^ (-α) := Real.one_lt_rpow hlt (neg_pos.mpr hα)
        linarith
      refine ⟨(2 : ℝ) ^ (-α), by positivity, fun n ↦ ?_⟩
      rw [one_mul]
      rcases eq_or_ne n 0 with rfl | hn
      · simpa using hbound
      · have h2n : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
        calc ((n : ℝ) + θ) ^ (-α) ≤ ((2 : ℝ) ^ n) ^ (-α) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (neg_nonneg.mpr hα.le)
          _ = ((2 : ℝ) ^ (-α)) ^ n := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm (n : ℝ),
                Real.rpow_mul zero_le_two, Real.rpow_natCast]
  refine ⟨B / 2, half_pos hB, fun f z ↦ ?_⟩
  simpa using norm_apply_le_exp_sq_of_bound hθ zero_lt_one hle f z

/-- Counterexample showing that for `θ = 1 / 2` and `α = 1`, the unprefactored inequality
`|f(z)| ≤ e^{C|z|^2} ‖f‖_{θ, α}` fails for `f(z) = 1` at `z = 0`. -/
theorem not_exists_norm_apply_le_exp_sq_without_prefactor :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (f : WeightedFockSpace (1 / 2) 1) (z : ℂ),
      ‖f z‖ ≤ Real.exp (C * ‖z‖ ^ 2) * ‖f‖ := by
  rintro ⟨C, _, hC⟩
  have hbound := hC (WeightedFockSpace.monomial (1 / 2) 1 0) 0
  have hnorm_sq : ‖WeightedFockSpace.monomial (1 / 2) 1 0‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [WeightedFockSpace.norm_monomial_sq_of_pos (by norm_num : (0 : ℝ) < 1 / 2) 0]
    norm_num
  have hnorm : ‖WeightedFockSpace.monomial (1 / 2) 1 0‖ = Real.sqrt (1 / 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
  have hlt : Real.sqrt (1 / 2) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h0 : ‖WeightedFockSpace.monomial (1 / 2) 1 0 (0 : ℂ)‖ = 1 := by simp
  have hexp0 : Real.exp (C * ‖(0 : ℂ)‖ ^ 2) = 1 := by simp
  rw [h0, hexp0, one_mul, hnorm] at hbound
  linarith

/-! ### 4. Weighted Hardy Spaces $\mathcal{H}^2(\beta)$ and $H^2(\mathbb{D})$ -/

/-- If `β : ℕ → ℝ` is positive and `β (n + 1) / β n → 1`, then `n ↦ β n ^ 2` is a `DiscWeight`
for `Complex.WeightedHardySpace`. -/
theorem isDiscWeight_sq_of_tendsto_ratio {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (htend : Tendsto (fun n ↦ β (n + 1) / β n) atTop (𝓝 1)) :
    Complex.IsDiscWeight (fun n ↦ β n ^ 2) := by
  rw [Complex.isDiscWeight_iff_eventually_pow_le]
  refine ⟨fun n ↦ sq_pos_of_pos (hpos n), fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [zero_pow (by omega)]
    exact sq_nonneg _
  · let s : ℝ := (r + 1) / 2
    have hs0 : 0 < s := by dsimp [s]; linarith
    have hrs : r < s := by dsimp [s]; linarith [hr.2]
    have hs1 : s < 1 := by dsimp [s]; linarith [hr.2]
    have hsq_tend : Tendsto (fun n ↦ (β (n + 1) / β n) ^ 2) atTop (𝓝 1) := by
      simpa using htend.pow 2
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsq_tend.eventually (lt_mem_nhds hs1))
    have hstep : ∀ k : ℕ, s ^ k * β N ^ 2 ≤ β (N + k) ^ 2 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hNk := hN (N + k) (Nat.le_add_right N k)
        have hle : s * β (N + k) ^ 2 ≤ β (N + k + 1) ^ 2 := by
          rw [div_pow] at hNk
          exact (le_div_iff₀ (sq_pos_of_pos (hpos (N + k)))).mp hNk.le
        rw [← add_assoc, pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih hs0.le).trans hle
    have hrs_div : r / s < 1 := (div_lt_one hs0).mpr hrs
    have hgeom : Tendsto (fun n : ℕ ↦ (r / s) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0.le hs0.le) hrs_div
    have hconst_pos : 0 < β N ^ 2 / s ^ N := div_pos (sq_pos_of_pos (hpos N)) (pow_pos hs0 N)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hgeom.eventually (gt_mem_nhds hconst_pos))
    rw [eventually_atTop]
    refine ⟨max N M, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left N M).trans hn
    have hnM : M ≤ n := (le_max_right N M).trans hn
    have hgeom_n := (hM n hnM).le
    have hr_eq : r ^ n = (r / s) ^ n * s ^ n := by
      rw [div_pow, div_mul_cancel₀ _ (pow_pos hs0 n).ne']
    have hs_eq : s ^ n = s ^ (n - N) * s ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hnN]
    have h1 : r ^ n ≤ β N ^ 2 * s ^ (n - N) := by
      calc r ^ n = (r / s) ^ n * s ^ n := hr_eq
        _ ≤ (β N ^ 2 / s ^ N) * s ^ n := mul_le_mul_of_nonneg_right hgeom_n (pow_pos hs0 n).le
        _ = (β N ^ 2 / s ^ N) * (s ^ (n - N) * s ^ N) := by rw [hs_eq]
        _ = β N ^ 2 * s ^ (n - N) := by field_simp [(pow_pos hs0 N).ne']
    have h2 : β N ^ 2 * s ^ (n - N) ≤ β n ^ 2 := by
      rw [mul_comm]
      simpa only [Nat.add_sub_cancel' hnN] using hstep (n - N)
    exact h1.trans h2

/-- If `β : ℕ → ℝ` is positive and `β (n + 1) / β n → 1`, every element of
`Complex.WeightedHardySpace (fun n ↦ β n ^ 2)` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem WeightedHardySpace.differentiableOn_of_ratio {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (htend : Tendsto (fun n ↦ β (n + 1) / β n) atTop (𝓝 1))
    (f : Complex.WeightedHardySpace (fun n : ℕ ↦ β n ^ 2)) :
    DifferentiableOn ℂ f.toFun (Metric.ball (0 : ℂ) 1) := by
  let _ : Complex.IsDiscWeight (fun n : ℕ ↦ β n ^ 2) :=
    isDiscWeight_sq_of_tendsto_ratio hpos htend
  exact f.differentiableOn

/-- Inner product series formula for `Complex.WeightedHardySpace (fun n ↦ β n ^ 2)` when
`β (n + 1) / β n → 1`. -/
theorem WeightedHardySpace.hasSum_inner_of_ratio {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (htend : Tendsto (fun n ↦ β (n + 1) / β n) atTop (𝓝 1))
    (f g : Complex.WeightedHardySpace (fun n : ℕ ↦ β n ^ 2)) :
    HasSum (fun n : ℕ ↦ conj (f.coeff n) * g.coeff n * ((β n : ℂ) ^ 2)) ⟪f, g⟫_ℂ := by
  let _ : Complex.IsDiscWeight (fun n : ℕ ↦ β n ^ 2) :=
    isDiscWeight_sq_of_tendsto_ratio hpos htend
  exact (Complex.WeightedHardySpace.summable_inner_term f g).hasSum.congr_fun fun n ↦ by
    rw [Complex.ofReal_pow]

/-- Canonical linear isometric equivalence between `Complex.WeightedHardySpace (fun _ ↦ 1)` and
`DiskHardySpace 2` ($H^2(\mathbb{D})$), preserving pointwise values and Taylor coefficients. -/
def weightedHardyOneEquivDiskHardy :
    Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) ≃ₗᵢ[ℂ] DiskHardySpace 2 :=
  Complex.WeightedHardySpace.diskHardyTwoEquiv.symm

theorem weightedHardyOneEquivDiskHardy_def :
    weightedHardyOneEquivDiskHardy = Complex.WeightedHardySpace.diskHardyTwoEquiv.symm := by rfl

@[simp, grind =] theorem weightedHardyOneEquivDiskHardy_apply
    (f : Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))) (z : ℂ) :
    weightedHardyOneEquivDiskHardy f z = f z :=
  Complex.WeightedHardySpace.diskHardyTwoEquiv_symm_apply_fun f z

@[simp, grind =] theorem weightedHardyOneEquivDiskHardy_symm_apply (g : DiskHardySpace 2)
    (z : ℂ) : weightedHardyOneEquivDiskHardy.symm g z = g z :=
  Complex.WeightedHardySpace.diskHardyTwoEquiv_apply_fun g z

theorem taylorCoeffCLM_weightedHardyOneEquivDiskHardy
    (f : Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))) (n : ℕ) :
    DiskHardySpace.taylorCoeffCLM 2 n (weightedHardyOneEquivDiskHardy f) = f.coeff n := by
  rw [← Complex.WeightedHardySpace.coeff_diskHardyTwoEquiv]
  exact congrArg (fun h ↦ h.coeff n)
    (Complex.WeightedHardySpace.diskHardyTwoEquiv.apply_symm_apply f)

@[simp, grind =] theorem entireTaylorCoeff_weightedHardyOneEquivDiskHardy
    (f : Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))) (n : ℕ) :
    entireTaylorCoeff (weightedHardyOneEquivDiskHardy f) n = f.coeff n := by
  rw [← diskHardy_taylorCoeffCLM_eq_entireTaylorCoeff,
    taylorCoeffCLM_weightedHardyOneEquivDiskHardy]

@[simp, grind =] theorem coeff_weightedHardyOneEquivDiskHardy_symm (g : DiskHardySpace 2)
    (n : ℕ) :
    (weightedHardyOneEquivDiskHardy.symm g).coeff n = DiskHardySpace.taylorCoeffCLM 2 n g :=
  Complex.WeightedHardySpace.coeff_diskHardyTwoEquiv g n

/-! ### 5. Remark 1.4: The Isomorphism $W$, Orthonormal Basis, and Reproducing Kernel -/

/-- The isometric linear isomorphism $W : \mathcal{F}^2_{\theta, \alpha} \to H^2(\mathbb{D})$
(`θ > 0`) mapping $f(z) = \sum a_n z^n$ to $\sum [(n + \theta)^{\alpha/2} \sqrt{n!}] a_n z^n$
on `Metric.ball (0 : ℂ) 1`. -/
def weightedFockToDiskHardyEquiv (θ α : ℝ) : WeightedFockSpace θ α ≃ₗᵢ[ℂ] DiskHardySpace 2 :=
  (WeightedFockSpace.equivLp θ α).trans <|
    (Complex.WeightedHardySpace.weightedEll2Iso (fun _ : ℕ ↦ (1 : ℝ))).symm.trans
      weightedHardyOneEquivDiskHardy

theorem weightedFockToDiskHardyEquiv_def (θ α : ℝ) :
    weightedFockToDiskHardyEquiv θ α =
      (WeightedFockSpace.equivLp θ α).trans
        ((Complex.WeightedHardySpace.weightedEll2Iso (fun _ : ℕ ↦ (1 : ℝ))).symm.trans
          weightedHardyOneEquivDiskHardy) := by rfl

theorem taylorCoeffCLM_weightedFockToDiskHardyEquiv {θ α : ℝ} (hθ : 0 < θ)
    (f : WeightedFockSpace θ α) (n : ℕ) :
    DiskHardySpace.taylorCoeffCLM 2 n (weightedFockToDiskHardyEquiv θ α f) =
      ((Real.sqrt (((n : ℝ) + θ) ^ α * (n.factorial : ℝ)) : ℝ) : ℂ) *
        entireTaylorCoeff f n := by
  rw [weightedFockToDiskHardyEquiv_def]
  change DiskHardySpace.taylorCoeffCLM 2 n (weightedHardyOneEquivDiskHardy
    ((Complex.WeightedHardySpace.weightedEll2Iso (fun _ : ℕ ↦ (1 : ℝ))).symm
      (WeightedFockSpace.equivLp θ α f))) = _
  rw [taylorCoeffCLM_weightedHardyOneEquivDiskHardy,
    Complex.WeightedHardySpace.coeff_weightedEll2Iso_symm,
    WeightedFockSpace.equivLp_apply_of_pos hθ]
  simp

@[simp, grind =] theorem entireTaylorCoeff_weightedFockToDiskHardyEquiv {θ α : ℝ} (hθ : 0 < θ)
    (f : WeightedFockSpace θ α) (n : ℕ) :
    entireTaylorCoeff (weightedFockToDiskHardyEquiv θ α f) n =
      ((Real.sqrt (((n : ℝ) + θ) ^ α * (n.factorial : ℝ)) : ℝ) : ℂ) *
        entireTaylorCoeff f n := by
  rw [← diskHardy_taylorCoeffCLM_eq_entireTaylorCoeff,
    taylorCoeffCLM_weightedFockToDiskHardyEquiv hθ]

theorem taylorCoeffCLM_weightedFockToDiskHardyEquiv_eq_rpow {θ α : ℝ} (hθ : 0 < θ)
    (f : WeightedFockSpace θ α) (n : ℕ) :
    DiskHardySpace.taylorCoeffCLM 2 n (weightedFockToDiskHardyEquiv θ α f) =
      ((((n : ℝ) + θ) ^ (α / 2) * Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) *
        entireTaylorCoeff f n := by
  rw [taylorCoeffCLM_weightedFockToDiskHardyEquiv hθ]
  congr 2
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    mul_one_div]

theorem hasSum_weightedFockToDiskHardyEquiv_of_mem {θ α : ℝ} (hθ : 0 < θ)
    (f : WeightedFockSpace θ α) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
      ((Real.sqrt (((n : ℝ) + θ) ^ α * (n.factorial : ℝ)) : ℝ) : ℂ) *
        entireTaylorCoeff f n * z ^ n) (weightedFockToDiskHardyEquiv θ α f z) := by
  simpa only [taylorCoeffCLM_weightedFockToDiskHardyEquiv hθ] using
    DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow (weightedFockToDiskHardyEquiv θ α f) hz

@[simp, grind =] theorem weightedFockToDiskHardyEquiv_apply_of_mem {θ α : ℝ} (hθ : 0 < θ)
    (f : WeightedFockSpace θ α) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    weightedFockToDiskHardyEquiv θ α f z =
      ∑' n : ℕ, ((Real.sqrt (((n : ℝ) + θ) ^ α * (n.factorial : ℝ)) : ℝ) : ℂ) *
        entireTaylorCoeff f n * z ^ n :=
  (hasSum_weightedFockToDiskHardyEquiv_of_mem hθ f hz).tsum_eq.symm

@[simp, grind =] theorem weightedFockToDiskHardyEquiv_apply_of_notMem (θ α : ℝ)
    (f : WeightedFockSpace θ α) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    weightedFockToDiskHardyEquiv θ α f z = 0 :=
  (weightedFockToDiskHardyEquiv θ α f).eq_zero_of_notMem hz

@[simp] theorem weightedFockToDiskHardyEquiv_orthonormalMonomial {θ α : ℝ} (hθ : 0 < θ)
    (n : ℕ) :
    weightedFockToDiskHardyEquiv θ α (WeightedFockSpace.orthonormalMonomial θ α n) =
      DiskHardySpace.monomial 2 n := by
  apply DiskHardySpace.ext_of_taylorCoeffCLM_eq
  intro k
  rw [taylorCoeffCLM_weightedFockToDiskHardyEquiv hθ,
    WeightedFockSpace.entireTaylorCoeff_orthonormalMonomial_of_pos hθ,
    DiskHardySpace.taylorCoeffCLM_monomial]
  by_cases hkn : k = n
  · subst hkn
    have hsq : Real.sqrt (((k : ℝ) + θ) ^ α * (k.factorial : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hmul : ((Real.sqrt (((k : ℝ) + θ) ^ α * (k.factorial : ℝ)) : ℝ) : ℂ) *
        (((Real.sqrt (((k : ℝ) + θ) ^ α * (k.factorial : ℝ)))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hsq, Complex.ofReal_one]
    simp only [↓reduceIte, hmul]
  · simp [hkn]

/-- The reproducing kernel $K_{\theta, \alpha}(z, w) = \sum_{n=0}^\infty (n + \theta)^{-\alpha}
\frac{(z \overline{w})^n}{n!}$ of `WeightedFockSpace θ α`. -/
def weightedFockKernel (θ α : ℝ) (z w : ℂ) : ℂ :=
  ∑' n : ℕ, ((((n : ℝ) + θ) ^ (-α) : ℝ) : ℂ) * (z * conj w) ^ n / (n.factorial : ℂ)

theorem weightedFockKernel_def (θ α : ℝ) (z w : ℂ) :
    weightedFockKernel θ α z w =
      ∑' n : ℕ, ((((n : ℝ) + θ) ^ (-α) : ℝ) : ℂ) * (z * conj w) ^ n / (n.factorial : ℂ) := by rfl

theorem summable_weightedFockKernel {θ α : ℝ} (hθ : 0 < θ) (z w : ℂ) :
    Summable (fun n : ℕ ↦
      ((((n : ℝ) + θ) ^ (-α) : ℝ) : ℂ) * (z * conj w) ^ n / (n.factorial : ℂ)) := by
  refine Summable.of_norm <| (summable_rpow_neg_mul_pow_div_factorial hθ α
    (Real.sqrt (‖z‖ * ‖w‖))).congr fun n ↦ ?_
  have hsq : (Real.sqrt (‖z‖ * ‖w‖)) ^ 2 = ‖z‖ * ‖w‖ := Real.sq_sqrt (by positivity)
  rw [norm_div, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), norm_pow,
    norm_mul, Complex.norm_conj, Complex.norm_natCast, hsq]

theorem weightedFockKernel_eq_tsum_orthonormalMonomial {θ α : ℝ} (hθ : 0 < θ) (z w : ℂ) :
    weightedFockKernel θ α z w =
      ∑' n : ℕ, WeightedFockSpace.orthonormalMonomial θ α n z *
        conj (WeightedFockSpace.orthonormalMonomial θ α n w) := by
  rw [weightedFockKernel_def]
  refine tsum_congr fun n ↦ ?_
  rw [WeightedFockSpace.orthonormalMonomial_apply_of_pos hθ,
    WeightedFockSpace.orthonormalMonomial_apply_of_pos hθ, map_mul, map_pow, Complex.conj_ofReal]
  have hrpow : (((n : ℝ) + θ) ^ α * (n.factorial : ℝ))⁻¹ =
      ((n : ℝ) + θ) ^ (-α) / (n.factorial : ℝ) := by
    rw [Real.rpow_neg (by positivity), mul_inv, div_eq_inv_mul, mul_comm]
  have hmul : (((Real.sqrt (((n : ℝ) + θ) ^ α * (n.factorial : ℝ)))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (((n : ℝ) + θ) ^ α * (n.factorial : ℝ)))⁻¹ : ℝ) : ℂ) =
      ((((n : ℝ) + θ) ^ (-α) : ℝ) : ℂ) / (n.factorial : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity), hrpow,
      Complex.ofReal_div, Complex.ofReal_natCast]
  calc ((((n : ℝ) + θ) ^ (-α) : ℝ) : ℂ) * (z * conj w) ^ n / (n.factorial : ℂ)
      = (((((n : ℝ) + θ) ^ (-α) : ℝ) : ℂ) / (n.factorial : ℂ)) * (z ^ n * conj w ^ n) := by
        rw [mul_pow]; ring
    _ = _ := by rw [← hmul]; ring

theorem summable_reproducingKernelVec {θ α : ℝ} (hθ : 0 < θ) (w : ℂ) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + θ) ^ α *
      ‖((((n : ℝ) + θ) ^ (-α) : ℝ) : ℂ) * conj w ^ n / (n.factorial : ℂ)‖ ^ 2 *
        (n.factorial : ℝ)) := by
  refine (summable_rpow_neg_mul_pow_div_factorial hθ α ‖w‖).congr fun n ↦ ?_
  have hpos : 0 < (n : ℝ) + θ := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hneg : ((n : ℝ) + θ) ^ (-α) = (((n : ℝ) + θ) ^ α)⁻¹ := Real.rpow_neg hpos.le α
  have hrpow : ((n : ℝ) + θ) ^ α * (((n : ℝ) + θ) ^ (-α)) ^ 2 = ((n : ℝ) + θ) ^ (-α) := by
    rw [hneg, sq, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos α).ne', one_mul]
  rw [norm_div, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hpos.le _), norm_pow,
    Complex.norm_conj, Complex.norm_natCast, div_pow, mul_pow, ← pow_right_comm ‖w‖ 2 n]
  calc ((n : ℝ) + θ) ^ (-α) * (‖w‖ ^ 2) ^ n / (n.factorial : ℝ)
      = ((n : ℝ) + θ) ^ α * (((n : ℝ) + θ) ^ (-α)) ^ 2 * (‖w‖ ^ 2) ^ n / (n.factorial : ℝ) := by
        rw [hrpow]
    _ = ((n : ℝ) + θ) ^ α * ((((n : ℝ) + θ) ^ (-α)) ^ 2 * (‖w‖ ^ 2) ^ n /
          (n.factorial : ℝ) ^ 2) * (n.factorial : ℝ) := by
        field_simp [hfac]

/-- The reproducing kernel vector `K_{θ, α}(·, w)` in `WeightedFockSpace θ α` (`θ > 0`). -/
def reproducingKernelVec {θ α : ℝ} (hθ : 0 < θ) (w : ℂ) : WeightedFockSpace θ α :=
  WeightedFockSpace.ofCoeff hθ
    (fun n ↦ ((((n : ℝ) + θ) ^ (-α) : ℝ) : ℂ) * conj w ^ n / (n.factorial : ℂ))
    (summable_reproducingKernelVec hθ w)

theorem reproducingKernelVec_def {θ α : ℝ} (hθ : 0 < θ) (w : ℂ) :
    reproducingKernelVec (α := α) hθ w =
      WeightedFockSpace.ofCoeff hθ
        (fun n ↦ ((((n : ℝ) + θ) ^ (-α) : ℝ) : ℂ) * conj w ^ n / (n.factorial : ℂ))
        (summable_reproducingKernelVec hθ w) := by rfl

@[simp, grind =] theorem reproducingKernelVec_apply {θ α : ℝ} (hθ : 0 < θ) (w z : ℂ) :
    reproducingKernelVec (α := α) hθ w z = weightedFockKernel θ α z w := by
  rw [reproducingKernelVec_def, WeightedFockSpace.ofCoeff_apply, weightedFockKernel_def]
  refine tsum_congr fun n ↦ ?_
  rw [mul_pow]
  ring

@[simp, grind =] theorem entireTaylorCoeff_reproducingKernelVec {θ α : ℝ} (hθ : 0 < θ) (w : ℂ)
    (n : ℕ) :
    entireTaylorCoeff (reproducingKernelVec (α := α) hθ w) n =
      ((((n : ℝ) + θ) ^ (-α) : ℝ) : ℂ) * conj w ^ n / (n.factorial : ℂ) :=
  WeightedFockSpace.entireTaylorCoeff_ofCoeff hθ _ _ n

@[simp, grind =] theorem inner_reproducingKernelVec_left {θ α : ℝ} (hθ : 0 < θ) (w : ℂ)
    (f : WeightedFockSpace θ α) :
    ⟪reproducingKernelVec (α := α) hθ w, f⟫_ℂ = f w := by
  refine (WeightedFockSpace.hasSum_inner hθ (reproducingKernelVec hθ w) f).unique ?_
  refine (hasSum_entireTaylorCoeff_mul_pow f.differentiable w).congr_fun fun n ↦ ?_
  rw [entireTaylorCoeff_reproducingKernelVec, map_div₀, map_mul, Complex.conj_ofReal, map_pow,
    RCLike.conj_conj, map_natCast]
  have hpos : 0 < (n : ℝ) + θ := by positivity
  have hpow : ((((n : ℝ) + θ) ^ α : ℝ) : ℂ) * ((((n : ℝ) + θ) ^ (-α) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  calc ((((n : ℝ) + θ) ^ α : ℝ) : ℂ) *
        (((((n : ℝ) + θ) ^ (-α) : ℝ) : ℂ) * w ^ n / (n.factorial : ℂ)) *
        entireTaylorCoeff f n * (n.factorial : ℂ)
      = ((((n : ℝ) + θ) ^ α : ℝ) : ℂ) * ((((n : ℝ) + θ) ^ (-α) : ℝ) : ℂ) *
          (entireTaylorCoeff f n * w ^ n) * ((n.factorial : ℂ) / (n.factorial : ℂ)) := by ring
    _ = entireTaylorCoeff f n * w ^ n := by rw [hpow, div_self hfac, one_mul, mul_one]

@[simp, grind =] theorem inner_reproducingKernelVec_right {θ α : ℝ} (hθ : 0 < θ) (w : ℂ)
    (f : WeightedFockSpace θ α) :
    ⟪f, reproducingKernelVec (α := α) hθ w⟫_ℂ = conj (f w) := by
  rw [← inner_conj_symm, inner_reproducingKernelVec_left]

@[simp, grind =] theorem weightedFockPaperInner_reproducingKernelVec_right {θ α : ℝ}
    (hθ : 0 < θ) (f : WeightedFockSpace θ α) (w : ℂ) :
    weightedFockPaperInner θ α f (reproducingKernelVec (α := α) hθ w) = f w := by
  rw [weightedFockPaperInner_def, inner_reproducingKernelVec_left]

theorem hasSum_reproducingKernelVec_orthonormalMonomial {θ α : ℝ} (hθ : 0 < θ) (w : ℂ) :
    HasSum (fun n : ℕ ↦ conj (WeightedFockSpace.orthonormalMonomial θ α n w) •
      WeightedFockSpace.orthonormalMonomial θ α n) (reproducingKernelVec (α := α) hθ w) := by
  refine ((WeightedFockSpace.hilbertBasis θ α).hasSum_repr
    (reproducingKernelVec hθ w)).congr_fun fun n ↦ ?_
  rw [HilbertBasis.repr_apply_apply, WeightedFockSpace.coe_hilbertBasis, ← inner_conj_symm,
    inner_reproducingKernelVec_left]

theorem reproducingKernelVec_eq_tsum_orthonormalMonomial {θ α : ℝ} (hθ : 0 < θ) (w : ℂ) :
    reproducingKernelVec (α := α) hθ w =
      ∑' n : ℕ, conj (WeightedFockSpace.orthonormalMonomial θ α n w) •
        WeightedFockSpace.orthonormalMonomial θ α n :=
  (hasSum_reproducingKernelVec_orthonormalMonomial hθ w).tsum_eq.symm

/-- Reproducing kernel specialization for `α = 0`: $K_{\theta, 0}(z, w) = e^{z\bar w}$. -/
theorem weightedFockKernel_zero (θ : ℝ) (z w : ℂ) :
    weightedFockKernel θ 0 z w = Complex.exp (z * conj w) := by
  rw [weightedFockKernel_def, Complex.exp_eq_exp_ℂ,
    ← (NormedSpace.expSeries_div_hasSum_exp (z * conj w)).tsum_eq]
  exact tsum_congr fun n ↦ by simp

/-- Reproducing kernel specialization for `α = -1` (all `θ : ℝ`):
$K_{\theta, -1}(z, w) = e^{z\bar w}(z\bar w + \theta)$. -/
theorem weightedFockKernel_neg_one (θ : ℝ) (z w : ℂ) :
    weightedFockKernel θ (-1) z w = Complex.exp (z * conj w) * (z * conj w + (θ : ℂ)) := by
  set u : ℂ := z * conj w
  have hexp : HasSum (fun n : ℕ ↦ u ^ n / (n.factorial : ℂ)) (Complex.exp u) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  have h1 : HasSum (fun n : ℕ ↦ (n : ℂ) * u ^ n / (n.factorial : ℂ)) (u * Complex.exp u) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    refine (hexp.mul_left u).congr_fun fun n ↦ ?_
    rw [Nat.factorial_succ, pow_succ']
    push_cast
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hn1]
  have h2 : HasSum (fun n : ℕ ↦ (θ : ℂ) * u ^ n / (n.factorial : ℂ))
      ((θ : ℂ) * Complex.exp u) := by
    simpa only [mul_div_assoc] using hexp.mul_left (θ : ℂ)
  have hadd : HasSum (fun n : ℕ ↦ ((((n : ℝ) + θ) ^ (-(-1 : ℝ)) : ℝ) : ℂ) * u ^ n /
      (n.factorial : ℂ)) (Complex.exp u * (u + (θ : ℂ))) := by
    have hsum := h1.add h2
    rw [show u * Complex.exp u + (θ : ℂ) * Complex.exp u = Complex.exp u * (u + (θ : ℂ)) by ring]
      at hsum
    refine hsum.congr_fun fun n ↦ ?_
    rw [neg_neg, Real.rpow_one, Complex.ofReal_add, Complex.ofReal_natCast]
    ring
  rw [weightedFockKernel_def]
  exact hadd.tsum_eq

/-- Counterexample showing that at `θ = 2` and `α = -1`,
$K_{2, -1}(0, 0) = 2 \neq -1 = e^{0\cdot\bar 0}(0\cdot\bar 0 + (-1))$, refuting the formula
$e^{z\bar w}(z\bar w + \alpha)$. -/
theorem weightedFockKernel_neg_one_ne_printed_formula :
    weightedFockKernel 2 (-1) 0 0 ≠ Complex.exp (0 * conj 0) * (0 * conj 0 + (-1 : ℂ)) := by
  rw [weightedFockKernel_neg_one]
  norm_num

end Papers.arxiv_2205_05210
