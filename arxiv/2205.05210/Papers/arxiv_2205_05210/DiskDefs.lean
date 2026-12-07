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

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import Papers.arxiv_2205_05210.Defs

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Unit-Disc Holomorphic Spaces, Weighted Dirichlet Spaces, and Property $(\star)$

Definitions and APIs for Section 6 of Jianjun Jin, Shuan Tang, and Xiaogao Feng, *Hilbert-type
operators acting between weighted Fock spaces* (`arXiv:2205.05210v5`, *Complex Anal. Oper. Theory*
**16**, 103 (2022)): weighted Dirichlet-type spaces $D^p_\alpha(\mathbb{D})$, the abstract
holomorphic unit-disc space mixin `IsDiskHolomorphicSpace`, monotone Taylor coefficient
characterization `HasMonotoneTaylorProperty` (Property $(\star)$), and the generalized Hilbert-type
operator $\widehat{\mathbf{H}}_\lambda$.

## Main declarations

* `Papers.«arxiv-2205.05210».DiskWeightedDirichletSpace`
* `Papers.«arxiv-2205.05210».IsDiskHolomorphicSpace`
* `Papers.«arxiv-2205.05210».HasMonotoneTaylorProperty`
* `Papers.«arxiv-2205.05210».diskHilbertTypeCoeff`,
  `Papers.«arxiv-2205.05210».diskHilbertTypeSeries`,
  `Papers.«arxiv-2205.05210».IsBoundedDiskHilbertTypeOp`

## Source correspondence

From `main.tex`: Section 6 (pp. 8--9: `DiskWeightedDirichletSpace`,
`IsDiskHolomorphicSpace`, `HasMonotoneTaylorProperty`, `IsBoundedDiskHilbertTypeOp`).

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2205_05210

open Complex Filter MeasureTheory Metric Set Topology InnerProductSpace
open scoped ENNReal NNReal Real ComplexConjugate

private lemma completeSpace_of_linearIsometryEquiv {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (e : E ≃ₗᵢ[𝕜] F) :
    CompleteSpace E :=
  Metric.complete_of_cauchySeq_tendsto fun _ hu ↦ by
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (e.isometry.uniformContinuous.comp_cauchySeq hu)
    exact ⟨e.symm v, by
      simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
        (e.symm.continuous.tendsto v).comp hv⟩

private lemma deriv_indicator_ball {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv ((Metric.ball (0 : ℂ) 1).indicator f) z = deriv f z :=
  Filter.EventuallyEq.deriv_eq <| by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact Set.indicator_of_mem hw f

@[grind =] theorem diskWeightedBergman_taylorCoeffCLM_eq_entireTaylorCoeff (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] (n : ℕ) (f : DiskWeightedBergmanSpace p α) :
    DiskWeightedBergmanSpace.taylorCoeffCLM p α n f = entireTaylorCoeff f n := by
  rw [entireTaylorCoeff_def]; exact DiskWeightedBergmanSpace.taylorCoeffCLM_apply n f

theorem diskWeightedBergman_paperNorm_eq (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (g : DiskWeightedBergmanSpace p α) :
    ((α + 1) * ∫ z in Metric.ball (0 : ℂ) 1, ‖g z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) ^ (1 / p) =
      ((α + 1) * Real.pi) ^ (1 / p) * ‖g‖ := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have hint : ∫ z in Metric.ball (0 : ℂ) 1, ‖g z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α = Real.pi * ‖g‖ ^ p := by
    rw [g.norm_rpow_eq_setIntegral_ball, ← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul]
  rw [hint, ← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg g) p), ←
    Real.rpow_mul (norm_nonneg g), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The weighted Dirichlet-type space $D^p_\alpha(\mathbb{D})$ of holomorphic functions on
`Metric.ball (0 : ℂ) 1` (vanishing outside `Metric.ball (0 : ℂ) 1`) with derivative in
$L^p(\mathbb{D}, (1 - |z|^2)^\alpha\,\mathrm{d}A)$. -/
structure DiskWeightedDirichletSpace (p α : ℝ) where
  /-- Underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (Metric.ball (0 : ℂ) 1)
  /-- `L^p` integrability of `deriv toFun` against `weightedDiskAreaMeasure α`. -/
  memLp_deriv' : MemLp (deriv toFun) (ENNReal.ofReal p) (weightedDiskAreaMeasure α)
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ Metric.ball (0 : ℂ) 1 → toFun z = 0

namespace DiskWeightedDirichletSpace

instance instFunLike (p α : ℝ) : FunLike (DiskWeightedDirichletSpace p α) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =] theorem coe_mk {p α : ℝ} (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hm : MemLp (deriv f) (ENNReal.ofReal p) (weightedDiskAreaMeasure α))
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ Metric.ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, hm, h0⟩ : DiskWeightedDirichletSpace p α) z = f z := by rfl

theorem differentiableOn {p α : ℝ} (f : DiskWeightedDirichletSpace p α) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := f.differentiableOn'

@[simp, grind =] theorem eq_zero_of_notMem {p α : ℝ} (f : DiskWeightedDirichletSpace p α) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : f z = 0 := f.eq_zero_of_notMem' hz

@[ext] theorem ext {p α : ℝ} {f g : DiskWeightedDirichletSpace p α}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z) : f = g :=
  DFunLike.ext f g fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1; exacts [h z hz,
      (f.eq_zero_of_notMem hz).trans (g.eq_zero_of_notMem hz).symm]

/-- Derivative of `f : DiskWeightedDirichletSpace p α` in `DiskWeightedBergmanSpace p α`. -/
def derivBergman {p α : ℝ} (f : DiskWeightedDirichletSpace p α) : DiskWeightedBergmanSpace p α :=
  DiskWeightedBergmanSpace.mkOfDifferentiableOn p α (deriv f)
    (DifferentiableOn.deriv f.differentiableOn isOpen_ball) f.memLp_deriv'

@[simp, grind =] theorem derivBergman_apply_of_mem {p α : ℝ} (f : DiskWeightedDirichletSpace p α)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : f.derivBergman z = deriv f z :=
  DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz

theorem ext_of_eval_zero_derivBergman {p α : ℝ} {f g : DiskWeightedDirichletSpace p α}
    (h0 : f 0 = g 0) (hd : f.derivBergman = g.derivBergman) : f = g :=
  ext (eqOn_ball_of_entireTaylorCoeff_eq f.differentiableOn g.differentiableOn fun n ↦ by
    cases n with
    | zero => simpa using h0
    | succ k =>
      have hev : deriv (f : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] deriv (g : ℂ → ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
        rw [← f.derivBergman_apply_of_mem hz, hd, g.derivBergman_apply_of_mem hz]
      rw [entireTaylorCoeff_def, entireTaylorCoeff_def, iteratedDeriv_succ', iteratedDeriv_succ',
        hev.iteratedDeriv_eq k])

instance instZero (p α : ℝ) : Zero (DiskWeightedDirichletSpace p α) :=
  ⟨⟨0, differentiableOn_const 0, by simp [Pi.zero_def], fun _ _ ↦ rfl⟩⟩

instance instAdd (p α : ℝ) : Add (DiskWeightedDirichletSpace p α) where
  add f g := ⟨(f : ℂ → ℂ) + (g : ℂ → ℂ), f.differentiableOn.add g.differentiableOn,
    (f.memLp_deriv'.add g.memLp_deriv').ae_eq <|
      (ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦
        (deriv_add (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
          (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))).symm,
    fun _ hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]⟩

instance instNeg (p α : ℝ) : Neg (DiskWeightedDirichletSpace p α) where
  neg f := ⟨-(f : ℂ → ℂ), f.differentiableOn.neg,
    f.memLp_deriv'.neg.ae_eq <| Eventually.of_forall fun _ ↦ deriv.neg.symm,
    fun _ hz ↦ by simp [f.eq_zero_of_notMem hz]⟩

instance instSub (p α : ℝ) : Sub (DiskWeightedDirichletSpace p α) where
  sub f g := ⟨(f : ℂ → ℂ) - (g : ℂ → ℂ), f.differentiableOn.sub g.differentiableOn,
    (f.memLp_deriv'.sub g.memLp_deriv').ae_eq <|
      (ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦
        (deriv_sub (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
          (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))).symm,
    fun _ hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]⟩

instance instSMulComplex (p α : ℝ) : SMul ℂ (DiskWeightedDirichletSpace p α) where
  smul c f := ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c,
    (f.memLp_deriv'.const_smul c).ae_eq <|
      (ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
        change c * deriv f z = deriv (fun w ↦ c * f w) z
        exact (deriv_const_mul c (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds
          hz))).symm,
    fun _ hz ↦ by simp [f.eq_zero_of_notMem hz]⟩

@[simp, grind =] theorem zero_apply {p α : ℝ} (z : ℂ) : (0 : DiskWeightedDirichletSpace p α) z = 0
    := by rfl

@[simp, grind =] theorem add_apply {p α : ℝ} (f g : DiskWeightedDirichletSpace p α) (z : ℂ) :
    (f + g) z = f z + g z := by rfl

@[simp, grind =] theorem neg_apply {p α : ℝ} (f : DiskWeightedDirichletSpace p α) (z : ℂ) :
    (-f) z = -f z := by rfl

@[simp, grind =] theorem sub_apply {p α : ℝ} (f g : DiskWeightedDirichletSpace p α) (z : ℂ) :
    (f - g) z = f z - g z := by rfl

@[simp, grind =] theorem smul_apply {p α : ℝ} (c : ℂ) (f : DiskWeightedDirichletSpace p α)
    (z : ℂ) : (c • f) z = c * f z := by rfl

instance instAddCommGroup (p α : ℝ) : AddCommGroup (DiskWeightedDirichletSpace p α) where
  add_assoc a b c := DFunLike.coe_injective (funext fun z ↦ add_assoc (a z) (b z) (c z))
  zero_add a := DFunLike.coe_injective (funext fun z ↦ zero_add (a z))
  add_zero a := DFunLike.coe_injective (funext fun z ↦ add_zero (a z))
  add_comm a b := DFunLike.coe_injective (funext fun z ↦ add_comm (a z) (b z))
  neg_add_cancel a := DFunLike.coe_injective (funext fun z ↦ neg_add_cancel (a z))
  sub_eq_add_neg a b := DFunLike.coe_injective (funext fun z ↦ sub_eq_add_neg (a z) (b z))
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleComplex (p α : ℝ) : Module ℂ (DiskWeightedDirichletSpace p α) :=
  Function.Injective.module ℂ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ DFunLike.coe_injective
    fun _ _ ↦ rfl

@[simp] theorem derivBergman_add {p α : ℝ} (f g : DiskWeightedDirichletSpace p α) :
    (f + g).derivBergman = f.derivBergman + g.derivBergman :=
  DiskWeightedBergmanSpace.ext fun z hz ↦ by
    change (f + g).derivBergman z = f.derivBergman z + g.derivBergman z
    rw [derivBergman_apply_of_mem _ hz, derivBergman_apply_of_mem _ hz, derivBergman_apply_of_mem _
      hz]
    exact deriv_add (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
      (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))

@[simp] theorem derivBergman_smul {p α : ℝ} (c : ℂ) (f : DiskWeightedDirichletSpace p α) :
    (c • f).derivBergman = c • f.derivBergman :=
  DiskWeightedBergmanSpace.ext fun z hz ↦ by
    change (c • f).derivBergman z = c * f.derivBergman z
    rw [derivBergman_apply_of_mem _ hz, derivBergman_apply_of_mem _ hz]
    exact deriv_const_mul c (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))

/-- Constant function `1` on `Metric.ball (0 : ℂ) 1` in `DiskWeightedDirichletSpace p α`. -/
def constOne (p α : ℝ) : DiskWeightedDirichletSpace p α where
  toFun := (Metric.ball (0 : ℂ) 1).indicator 1
  differentiableOn' := (differentiableOn_const 1).congr fun _ hz ↦ indicator_of_mem hz _
  memLp_deriv' := MemLp.zero.ae_eq <|
    (ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
      simp [deriv_indicator_ball (f := (1 : ℂ → ℂ)) hz]
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz _

theorem constOne_def (p α : ℝ) (z : ℂ) :
    constOne p α z = (Metric.ball (0 : ℂ) 1).indicator 1 z := by rfl

instance instNontrivial (p α : ℝ) : Nontrivial (DiskWeightedDirichletSpace p α) :=
  ⟨⟨constOne p α, 0, fun h ↦ by
    have h0 := congrArg (fun f : DiskWeightedDirichletSpace p α ↦ f 0) h
    simp [constOne_def, mem_ball_self zero_lt_one] at h0⟩⟩

/-- Canonical `ℂ`-linear map `f ↦ (f 0, π^(1/p) • f.derivBergman)` into `WithLp 1 (ℂ ×
DiskWeightedBergmanSpace p α)`. -/
def toBergmanProdLinearMap (p α : ℝ) :
    DiskWeightedDirichletSpace p α →ₗ[ℂ] WithLp 1 (ℂ × DiskWeightedBergmanSpace p α) where
  toFun f := WithLp.toLp 1 (f 0, ((Real.pi ^ (1 / p) : ℝ) : ℂ) • f.derivBergman)
  map_add' f g := WithLp.ofLp_injective 1 <| Prod.ext rfl <| by
    dsimp only; rw [derivBergman_add, smul_add]; rfl
  map_smul' c f := WithLp.ofLp_injective 1 <| Prod.ext rfl <| by
    dsimp only; rw [derivBergman_smul, smul_comm]; rfl

theorem toBergmanProdLinearMap_def (p α : ℝ) (f : DiskWeightedDirichletSpace p α) :
    toBergmanProdLinearMap p α f =
      WithLp.toLp 1 (f 0, ((Real.pi ^ (1 / p) : ℝ) : ℂ) • f.derivBergman) := by rfl

theorem toBergmanProdLinearMap_injective (p α : ℝ) :
    Function.Injective (toBergmanProdLinearMap p α) := fun _ _ hfg ↦ by
  have hpair := congrArg WithLp.ofLp hfg
  have hc_ne : ((Real.pi ^ (1 / p) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos
    Real.pi_pos _).ne'
  exact ext_of_eval_zero_derivBergman (congrArg Prod.fst hpair) (DiskWeightedBergmanSpace.ext fun z
    _ ↦ mul_left_cancel₀ hc_ne (congrArg (fun u : DiskWeightedBergmanSpace p α ↦ u z) (congrArg
    Prod.snd hpair)))

private lemma powerSeries_primitive_on_ball (c : ℂ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) :
    let a : ℕ → ℂ := fun n ↦ Nat.casesOn n c fun k ↦ entireTaylorCoeff g k / ((k : ℂ) + 1)
    let P : ℂ → ℂ := fun z ↦ ∑' n : ℕ, a n * z ^ n
    DifferentiableOn ℂ P (Metric.ball (0 : ℂ) 1) ∧ P 0 = c ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv P z = g z := by
  intro a P
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr1 ↦ ?_
    have hr_lt : (r : ℝ) < 1 := mod_cast hr1
    have hmem : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg r.coe_nonneg]; exact hr_lt
    have hzero : Tendsto (fun k : ℕ ↦ ‖entireTaylorCoeff g k * ((r : ℝ) : ℂ) ^ k‖) atTop (𝓝 0) := by
      simpa using (hasSum_entireTaylorCoeff_mul_pow_ball hg hmem).summable.tendsto_atTop_zero.norm
    refine p.le_radius_of_eventually_le 1 ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hzero).2 1 zero_lt_one)
    refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hk := hN k (by omega); rw [norm_mul, norm_pow, Complex.norm_of_nonneg r.coe_nonneg] at hk
    rw [FormalMultilinearSeries.ofScalars_norm]; dsimp only [a]
    have hnorm_k : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      rw [show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by positivity)]
    rw [norm_div, hnorm_k]
    exact (mul_le_mul (div_le_self (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (pow_le_pow_of_le_one r.coe_nonneg hr_lt.le (Nat.le_succ k)) (by positivity) (norm_nonneg
      _)).trans hk.le
  have hfp : HasFPowerSeriesOnBall P p 0 1 := by
    have h := (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
    have hsum : p.sum = P := funext fun z ↦ tsum_congr fun n ↦ by simp [p, mul_comm]
    rwa [hsum] at h
  have hP_diff : DifferentiableOn ℂ P (Metric.ball (0 : ℂ) 1) := by
    simpa [← ENNReal.coe_one, Metric.eball_coe] using hfp.differentiableOn
  have hP_coeff : ∀ n : ℕ, entireTaylorCoeff P n = a n := (entireTaylorCoeff_of_hasSum_ball
    zero_lt_one fun z hz ↦ by
      have hz' : z ∈ Metric.eball (0 : ℂ) 1 := by
        simpa [← ENNReal.coe_one, Metric.eball_coe] using hz
      simpa [p, zero_add, mul_comm] using hfp.hasSum hz').2
  refine ⟨hP_diff, by simpa [a] using hP_coeff 0,
    eqOn_ball_of_entireTaylorCoeff_eq (DifferentiableOn.deriv hP_diff isOpen_ball) hg fun k ↦ ?_⟩
  have hk_succ := hP_coeff (k + 1); dsimp only [a] at hk_succ
  have hk_ne : (k : ℂ) + 1 ≠ 0 := mod_cast Nat.succ_ne_zero k
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [entireTaylorCoeff_def, ← iteratedDeriv_succ']
  rw [entireTaylorCoeff_def, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one] at hk_succ
  field_simp [hk_ne, hfac_ne] at hk_succ ⊢; linear_combination hk_succ

/-- Construct the element of `DiskWeightedDirichletSpace p α` with value `c` at `0` and derivative
`g : DiskWeightedBergmanSpace p α` on `Metric.ball (0 : ℂ) 1`. -/
def ofZeroDeriv {p α : ℝ} (c : ℂ) (g : DiskWeightedBergmanSpace p α) :
    DiskWeightedDirichletSpace p α where
  toFun := (Metric.ball (0 : ℂ) 1).indicator fun z ↦
    ∑' n : ℕ, (Nat.casesOn n c fun k ↦ entireTaylorCoeff g k / ((k : ℂ) + 1)) * z ^ n
  differentiableOn' :=
    (powerSeries_primitive_on_ball c g.differentiableOn).1.congr fun _ hz ↦ indicator_of_mem hz _
  memLp_deriv' := g.memLp.ae_eq <|
    (ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
      rw [deriv_indicator_ball hz, (powerSeries_primitive_on_ball c g.differentiableOn).2.2 z hz]
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz _

theorem ofZeroDeriv_def {p α : ℝ} (c : ℂ) (g : DiskWeightedBergmanSpace p α) (z : ℂ) :
    ofZeroDeriv c g z = (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ ∑' n : ℕ, (Nat.casesOn n c
      fun k ↦ entireTaylorCoeff g k / ((k : ℂ) + 1)) * w ^ n) z := by rfl

@[simp, grind =] theorem ofZeroDeriv_apply_zero {p α : ℝ} (c : ℂ)
    (g : DiskWeightedBergmanSpace p α) : ofZeroDeriv c g 0 = c := by
  rw [ofZeroDeriv_def, indicator_of_mem (mem_ball_self zero_lt_one)]
  exact (powerSeries_primitive_on_ball c g.differentiableOn).2.1

@[simp, grind =] theorem derivBergman_ofZeroDeriv {p α : ℝ} (c : ℂ)
    (g : DiskWeightedBergmanSpace p α) : (ofZeroDeriv c g).derivBergman = g :=
  DiskWeightedBergmanSpace.ext fun z hz ↦ by
    rw [derivBergman_apply_of_mem _ hz]
    change deriv ((Metric.ball (0 : ℂ) 1).indicator fun w : ℂ ↦ ∑' n : ℕ, (Nat.casesOn n c fun k ↦
      entireTaylorCoeff g k / ((k : ℂ) + 1)) * w ^ n) z = g z
    rw [deriv_indicator_ball hz, (powerSeries_primitive_on_ball c g.differentiableOn).2.2 z hz]

instance instNormedAddCommGroup (p α : ℝ) [Fact (1 ≤ p)] :
    NormedAddCommGroup (DiskWeightedDirichletSpace p α) :=
  NormedAddCommGroup.induced (DiskWeightedDirichletSpace p α)
    (WithLp 1 (ℂ × DiskWeightedBergmanSpace p α)) (toBergmanProdLinearMap p α).toAddMonoidHom
    (toBergmanProdLinearMap_injective p α)

instance instNormedSpaceComplex (p α : ℝ) [Fact (1 ≤ p)] :
    NormedSpace ℂ (DiskWeightedDirichletSpace p α) :=
  NormedSpace.induced ℂ (DiskWeightedDirichletSpace p α)
    (WithLp 1 (ℂ × DiskWeightedBergmanSpace p α)) (toBergmanProdLinearMap p α)

/-- Isometric linear equivalence between `DiskWeightedDirichletSpace p α` and `WithLp 1 (ℂ ×
DiskWeightedBergmanSpace p α)` via `f ↦ (f 0, π^(1/p) • f.derivBergman)`. -/
def equivBergmanProd (p α : ℝ) [Fact (1 ≤ p)] :
    DiskWeightedDirichletSpace p α ≃ₗᵢ[ℂ] WithLp 1 (ℂ × DiskWeightedBergmanSpace p α) where
  toLinearMap := toBergmanProdLinearMap p α
  invFun x := ofZeroDeriv x.fst ((((Real.pi ^ (1 / p))⁻¹ : ℝ) : ℂ) • x.snd)
  left_inv f := ext_of_eval_zero_derivBergman (ofZeroDeriv_apply_zero _ _) <| by
    change (ofZeroDeriv _ ((((Real.pi ^ (1 / p))⁻¹ : ℝ) : ℂ) • (((Real.pi ^ (1 / p) : ℝ) : ℂ) •
      f.derivBergman))).derivBergman = f.derivBergman
    rw [derivBergman_ofZeroDeriv, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀
      (Real.rpow_pos_of_pos Real.pi_pos _).ne', Complex.ofReal_one, one_smul]
  right_inv x := by
    apply WithLp.ofLp_injective; refine Prod.ext (ofZeroDeriv_apply_zero _ _) ?_
    change ((Real.pi ^ (1 / p) : ℝ) : ℂ) • (ofZeroDeriv x.fst ((((Real.pi ^ (1 / p))⁻¹ : ℝ) : ℂ) •
      x.snd)).derivBergman = x.snd
    rw [derivBergman_ofZeroDeriv, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀
      (Real.rpow_pos_of_pos Real.pi_pos _).ne', Complex.ofReal_one, one_smul]
  norm_map' _ := rfl

theorem equivBergmanProd_apply {p α : ℝ} [Fact (1 ≤ p)] (f : DiskWeightedDirichletSpace p α) :
    equivBergmanProd p α f =
      WithLp.toLp 1 (f 0, ((Real.pi ^ (1 / p) : ℝ) : ℂ) • f.derivBergman) := by rfl

theorem norm_eq_add_derivBergman {p α : ℝ} [Fact (1 ≤ p)] (f : DiskWeightedDirichletSpace p α) :
    ‖f‖ = ‖f 0‖ + Real.pi ^ (1 / p) * ‖f.derivBergman‖ := by
  change ‖toBergmanProdLinearMap p α f‖ = _
  rw [toBergmanProdLinearMap_def, WithLp.prod_norm_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  change ‖f 0‖ + ‖((Real.pi ^ (1 / p) : ℝ) : ℂ) • f.derivBergman‖ = _
  rw [norm_smul, Complex.norm_of_nonneg (Real.rpow_pos_of_pos Real.pi_pos _).le]

/-- Exact paper norm formula on $D^p_\alpha(\mathbb{D})$: `‖f‖ = ‖f 0‖ + (∫ z in Metric.ball (0 : ℂ)
1, ‖deriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) ^ (1 / p)`. -/
theorem norm_eq_setIntegral_ball {p α : ℝ} [Fact (1 ≤ p)] (f : DiskWeightedDirichletSpace p α) :
    ‖f‖ = ‖f 0‖ + (∫ z in Metric.ball (0 : ℂ) 1, ‖deriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) ^ (1 / p) :=
  by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  rw [f.norm_eq_add_derivBergman]; congr 1
  have hcongr : (∫ z in Metric.ball (0 : ℂ) 1, ‖deriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) = ∫ z in
    Metric.ball (0 : ℂ) 1, ‖f.derivBergman z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α := setIntegral_congr_fun
    isOpen_ball.measurableSet fun z hz ↦ by
      rw [f.derivBergman_apply_of_mem hz]
  have hint : (∫ z in Metric.ball (0 : ℂ) 1, ‖f.derivBergman z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) = Real.pi *
    ‖f.derivBergman‖ ^ p := by
    rw [f.derivBergman.norm_rpow_eq_setIntegral_ball, ← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne',
      one_mul]
  rw [hcongr, hint, Real.mul_rpow Real.pi_pos.le (Real.rpow_nonneg (norm_nonneg _) p), ←
    Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

instance instCompleteSpace (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] :
    CompleteSpace (DiskWeightedDirichletSpace p α) :=
  completeSpace_of_linearIsometryEquiv (equivBergmanProd p α)

/-- Bounded point-evaluation functional `f ↦ f z` on `DiskWeightedDirichletSpace p α` for `z ∈
Metric.ball (0 : ℂ) 1`. -/
def evalCLM (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DiskWeightedDirichletSpace p α →L[ℂ] ℂ :=
  let R : ℝ := (1 + ‖z‖) / 2
  have hR_lt : R < 1 := by dsimp only [R]; linarith [mem_ball_zero_iff.mp hz]
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hR_lt
  let hex := DiskWeightedBergmanSpace.exists_norm_eval_le_on_compact (p := p) (α := α)
    (isCompact_closedBall (0 : ℂ) R) hsub
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z, map_add' := fun f g ↦ add_apply f g z
      map_smul' := fun c f ↦ smul_apply c f z }
    (1 + hex.choose * ‖z‖ / Real.pi ^ (1 / p)) fun f ↦ by
      change ‖f z‖ ≤ _
      have hpi_pos : 0 < Real.pi ^ (1 / p) := Real.rpow_pos_of_pos Real.pi_pos _
      have hmvt : ‖f z - f 0‖ ≤ (hex.choose * ‖f.derivBergman‖) * ‖z - 0‖ := (convex_closedBall (0 :
        ℂ) R).norm_image_sub_le_of_norm_deriv_le (fun w hw ↦ f.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (hsub hw))) (fun w hw ↦ by
            rw [← f.derivBergman_apply_of_mem (hsub hw)]; exact hex.choose_spec.2 _ w hw)
          (by rw [mem_closedBall_zero_iff, norm_zero]; dsimp only [R]; positivity)
          (by rw [mem_closedBall_zero_iff]; dsimp only [R]; linarith [mem_ball_zero_iff.mp hz])
      have hf0 : ‖f 0‖ ≤ ‖f‖ := by
        rw [f.norm_eq_add_derivBergman]; exact le_add_of_nonneg_right (by positivity)
      have hfd : ‖f.derivBergman‖ ≤ ‖f‖ / Real.pi ^ (1 / p) := by
        rw [le_div_iff₀ hpi_pos, mul_comm, f.norm_eq_add_derivBergman]; linarith [norm_nonneg (f 0)]
      have htri : ‖f z‖ ≤ ‖f 0‖ + ‖f z - f 0‖ := by simpa using norm_add_le (f 0) (f z - f 0)
      rw [sub_zero] at hmvt
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfd hex.choose_spec.1)
        (norm_nonneg z)
      linarith [show hex.choose * (‖f‖ / Real.pi ^ (1 / p)) * ‖z‖ =
        (hex.choose * ‖z‖ / Real.pi ^ (1 / p)) * ‖f‖ by ring]

@[simp, grind =] theorem evalCLM_apply (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] (z : ℂ)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (f : DiskWeightedDirichletSpace p α) :
    evalCLM p α z hz f = f z := by rfl

end DiskWeightedDirichletSpace

/-- Mixin predicate for a normed space `X` of holomorphic functions on `Metric.ball (0 : ℂ) 1`
(normalized to `0` outside `Metric.ball (0 : ℂ) 1`) with continuous interior point evaluations. -/
class IsDiskHolomorphicSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FunLike X ℂ ℂ] : Prop where
  /-- Every `f : X` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn : ∀ f : X, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem : ∀ (f : X) ⦃z : ℂ⦄, z ∉ Metric.ball (0 : ℂ) 1 → f z = 0
  /-- Pointwise compatibility of addition. -/
  add_apply : ∀ (f g : X) (z : ℂ), (f + g) z = f z + g z
  /-- Pointwise compatibility of complex scalar multiplication. -/
  smul_apply : ∀ (c : ℂ) (f : X) (z : ℂ), (c • f) z = c * f z
  /-- Continuity of interior point evaluation `f ↦ f z` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
  continuous_eval : ∀ ⦃z : ℂ⦄, z ∈ Metric.ball (0 : ℂ) 1 → Continuous (fun f : X ↦ f z)

namespace IsDiskHolomorphicSpace
section API
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ]
  [IsDiskHolomorphicSpace X]

@[simp] theorem zero_apply (z : ℂ) : (0 : X) z = 0 := by
  simpa using IsDiskHolomorphicSpace.smul_apply (0 : ℂ) (0 : X) z

theorem ext {f g : X} (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z) : f = g :=
  DFunLike.ext f g fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1; exacts [h z hz,
      (eq_zero_of_notMem f hz).trans (eq_zero_of_notMem g hz).symm]

theorem hasSum_entireTaylorCoeff_mul_pow (f : X) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ entireTaylorCoeff f n * z ^ n) (f z) :=
  hasSum_entireTaylorCoeff_mul_pow_ball (differentiableOn f) hz

theorem eq_of_entireTaylorCoeff_eq {f g : X}
    (h : ∀ n : ℕ, entireTaylorCoeff f n = entireTaylorCoeff g n) : f = g :=
  ext (eqOn_ball_of_entireTaylorCoeff_eq (differentiableOn f) (differentiableOn g) h)

@[simp, grind =] theorem entireTaylorCoeff_coe_add (f g : X) (n : ℕ) :
    entireTaylorCoeff (f + g : X) n = entireTaylorCoeff f n + entireTaylorCoeff g n := by
  rw [show ((f + g : X) : ℂ → ℂ) = (f : ℂ → ℂ) + (g : ℂ → ℂ) from funext (add_apply f g)]
  exact entireTaylorCoeff_add_on_ball (differentiableOn f) (differentiableOn g) n

@[simp, grind =] theorem entireTaylorCoeff_coe_smul (c : ℂ) (f : X) (n : ℕ) :
    entireTaylorCoeff (c • f : X) n = c * entireTaylorCoeff f n := by
  rw [show ((c • f : X) : ℂ → ℂ) = c • (f : ℂ → ℂ) from funext (smul_apply c f)]
  exact entireTaylorCoeff_smul c f n
end API
end IsDiskHolomorphicSpace

instance instIsDiskHolomorphicSpaceDiskHardy (p : ℝ) [Fact (1 ≤ p)] :
    IsDiskHolomorphicSpace (DiskHardySpace p) where
  differentiableOn := DiskHardySpace.differentiableOn
  eq_zero_of_notMem := fun f _ hz ↦ f.eq_zero_of_notMem hz
  add_apply := DiskHardySpace.add_apply
  smul_apply := DiskHardySpace.smul_apply
  continuous_eval := fun _ hz ↦ (DiskHardySpace.evalCLM p _ hz).continuous

instance instIsDiskHolomorphicSpaceDiskWeightedBergman (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] :
    IsDiskHolomorphicSpace (DiskWeightedBergmanSpace p α) where
  differentiableOn := DiskWeightedBergmanSpace.differentiableOn
  eq_zero_of_notMem := fun f _ hz ↦ f.eq_zero_of_notMem hz
  add_apply := DiskWeightedBergmanSpace.add_apply
  smul_apply := DiskWeightedBergmanSpace.smul_apply
  continuous_eval := fun _ hz ↦ (DiskWeightedBergmanSpace.evalCLM p α _ hz).continuous

instance instIsDiskHolomorphicSpaceDiskWeightedDirichlet (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] :
    IsDiskHolomorphicSpace (DiskWeightedDirichletSpace p α) where
  differentiableOn := DiskWeightedDirichletSpace.differentiableOn
  eq_zero_of_notMem := fun f _ hz ↦ f.eq_zero_of_notMem hz
  add_apply := DiskWeightedDirichletSpace.add_apply
  smul_apply := DiskWeightedDirichletSpace.smul_apply
  continuous_eval := fun _ hz ↦ (DiskWeightedDirichletSpace.evalCLM p α _ hz).continuous

/-- **Property $(\star)$** (Section 6): existence of an exponent $G_X > -1$ such that for every
non-negative antitone sequence $\{a_n\}$, the series $\sum_{n=0}^\infty a_n z^n$ defines an element
of `X` on `Metric.ball (0 : ℂ) 1` iff $\sum_{k=1}^\infty k^{G_X} a_k^p < \infty$. -/
class HasMonotoneTaylorProperty (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FunLike X ℂ ℂ] (p : ℝ) : Prop where
  /-- Existence of `G > -1` characterizing membership of non-negative antitone Taylor series. -/
  exists_exponent : ∃ G : ℝ, -1 < G ∧ ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → Antitone a → ((∃ g : X, ∀ z ∈
    Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (g z)) ↔ Summable (fun n : ℕ ↦ ((n
    + 1 : ℕ) : ℝ) ^ G * a (n + 1) ^ p))

instance instHasMonotoneTaylorPropertyDiskHardyTwo :
    HasMonotoneTaylorProperty (DiskHardySpace 2) 2 where
  exists_exponent := ⟨0, by norm_num, fun a ha_nn _ ↦ by
    have hsum_iff : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (0 : ℝ) * a (n + 1) ^ (2 : ℝ)) ↔
      Summable (fun n : ℕ ↦ a n ^ 2) :=
      (summable_congr fun n ↦ by rw [Real.rpow_zero, one_mul, Real.rpow_two]).trans
        (summable_nat_add_iff 1 (f := fun k ↦ a k ^ 2))
    rw [hsum_iff]; refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ha2 ↦ ?_⟩
    · have hcoeff := (entireTaylorCoeff_of_hasSum_ball zero_lt_one hg).2
      refine (DiskHardySpace.parseval_diskHardySpace_two g).summable.congr fun n ↦ ?_
      rw [diskHardy_taylorCoeffCLM_eq_entireTaylorCoeff, hcoeff n, Complex.norm_of_nonneg (ha_nn n)]
    · let s (N : ℕ) := ∑ k ∈ Finset.range N, (a k : ℂ) • DiskHardySpace.monomial 2 k
      have hs_coeff (N n : ℕ) : DiskHardySpace.taylorCoeffCLM 2 n (s N) =
          if n < N then (a n : ℂ) else 0 := by
        simp only [s, map_sum, map_smul, DiskHardySpace.taylorCoeffCLM_monomial, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      have hnorm_sub {n m : ℕ} (hnm : n ≤ m) : ‖s m - s n‖ ^ 2 = ∑ k ∈ Finset.Ico n m, a k ^ 2 := by
        rw [← (DiskHardySpace.parseval_diskHardySpace_two (s m - s n)).tsum_eq,
          tsum_eq_sum (s := Finset.Ico n m)]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
          rw [map_sub, hs_coeff, hs_coeff, ite_eq_left hk.2, ite_eq_right (not_lt.mpr hk.1),
            sub_zero, Complex.norm_of_nonneg (ha_nn k)]
        · intro k hk; rw [map_sub, hs_coeff, hs_coeff]; by_cases hkn : k < n
          · simp [hkn, lt_of_lt_of_le hkn hnm]
          · simp [hkn, show ¬ k < m from fun hlt ↦ hk (Finset.mem_Ico.mpr ⟨not_lt.mp hkn, hlt⟩)]
      have hcauchy : CauchySeq s := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp ha2.hasSum.tendsto_sum_nat.cauchySeq (ε ^ 2)
          (sq_pos_of_pos hε)
        refine ⟨N₀, fun m hm n hn ↦ ?_⟩; wlog hnm : n ≤ m generalizing m n
        · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hnm)
        have hd := hN₀ m hm n hn
        rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub (fun k ↦ a k ^ 2) hnm, abs_of_nonneg
          (Finset.sum_nonneg fun k _ ↦ sq_nonneg _), ← hnorm_sub hnm, ← dist_eq_norm] at hd
        rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq hε.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hd
      obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hg_coeff (n : ℕ) : DiskHardySpace.taylorCoeffCLM 2 n g = (a n : ℂ) :=
        tendsto_nhds_unique (((DiskHardySpace.taylorCoeffCLM 2 n).continuous.tendsto g).comp hg_lim)
          (tendsto_const_nhds.congr' <| by
            filter_upwards [eventually_gt_atTop n] with N hN; simp [hs_coeff, hN])
      exact ⟨g, fun z hz ↦ by simpa [hg_coeff] using g.hasSum_taylorCoeffCLM_mul_pow hz⟩⟩

/-- Formal `n`-th Taylor coefficient $\sum_{k=0}^\infty \frac{a_k(f)}{(k + n + 1)^\lambda}$ of
$\widehat{\mathbf{H}}_\lambda$ (Section 6). -/
def diskHilbertTypeCoeff (lam : ℝ) (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ∑' k : ℕ, entireTaylorCoeff f k / ((((k : ℝ) + (n : ℝ) + 1) ^ lam : ℝ) : ℂ)

theorem diskHilbertTypeCoeff_def (lam : ℝ) (f : ℂ → ℂ) (n : ℕ) :
    diskHilbertTypeCoeff lam f n =
      ∑' k : ℕ, entireTaylorCoeff f k / ((((k : ℝ) + (n : ℝ) + 1) ^ lam : ℝ) : ℂ) := by rfl

/-- Formal power-series action $\widehat{\mathbf{H}}_\lambda(f)(z) = \sum_{n=0}^\infty
\left(\sum_{k=0}^\infty \frac{a_k(f)}{(k + n + 1)^\lambda}\right) z^n$ on unit-disc spaces. -/
def diskHilbertTypeSeries (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, diskHilbertTypeCoeff lam f n * z ^ n

theorem diskHilbertTypeSeries_def (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    diskHilbertTypeSeries lam f z = ∑' n : ℕ, diskHilbertTypeCoeff lam f n * z ^ n := by rfl

/-- Boundedness of the Hilbert-type operator $\widehat{\mathbf{H}}_\lambda : X \to X$ on a normed
space `X` of functions on `ℂ`, requiring `HasSum` convergence of every coordinate row. -/
def IsBoundedDiskHilbertTypeOp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ]
    (lam : ℝ) : Prop :=
  ∃ T : X →L[ℂ] X, ∀ f : X, ∀ n : ℕ,
    HasSum (fun k : ℕ ↦ entireTaylorCoeff f k / ((((k : ℝ) + (n : ℝ) + 1) ^ lam : ℝ) : ℂ))
      (entireTaylorCoeff (T f) n)

@[grind =] theorem isBoundedDiskHilbertTypeOp_iff (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [FunLike X ℂ ℂ] (lam : ℝ) :
    IsBoundedDiskHilbertTypeOp X lam ↔
      ∃ T : X →L[ℂ] X, ∀ f : X, ∀ n : ℕ,
        HasSum (fun k : ℕ ↦ entireTaylorCoeff f k / ((((k : ℝ) + (n : ℝ) + 1) ^ lam : ℝ) : ℂ))
          (entireTaylorCoeff (T f) n) := by rfl

theorem apply_eq_diskHilbertTypeSeries {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FunLike X ℂ ℂ] [IsDiskHolomorphicSpace X] {lam : ℝ} {T : X →L[ℂ] X}
    (hT : ∀ f : X, ∀ n : ℕ,
      HasSum (fun k : ℕ ↦ entireTaylorCoeff f k / ((((k : ℝ) + (n : ℝ) + 1) ^ lam : ℝ) : ℂ))
        (entireTaylorCoeff (T f) n))
    (f : X) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    T f z = diskHilbertTypeSeries lam f z := by
  rw [← (IsDiskHolomorphicSpace.hasSum_entireTaylorCoeff_mul_pow (T f) hz).tsum_eq,
    diskHilbertTypeSeries_def]
  exact tsum_congr fun n ↦ by rw [← (hT f n).tsum_eq, diskHilbertTypeCoeff_def]

end Papers.arxiv_2205_05210
