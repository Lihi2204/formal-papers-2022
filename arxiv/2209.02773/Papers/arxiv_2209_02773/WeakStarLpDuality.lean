module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daher Mohammad, "Caracterisation d'une
   norme Frechet differentiable pour les Banach duaux complexes", arXiv:2209.02773 (v1),
   https://arxiv.org/abs/2209.02773v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02773.WeakStarLp

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Countable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.UniformSpace.UniformEmbedding
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Separable Bochner `Lᵖ` Duality with Weak*-Measurable Dual `L^q` Spaces

For a separable normed space `X` over a real or complex scalar field `𝕜` (`[RCLike 𝕜]`), a
`σ`-finite measure space `(Ω, μ)`, and Hölder conjugate exponents `1 < p < ∞` and `q`
(`1 / p + 1 / q = 1`), this module establishes the linear isometric duality
`VBp 𝕜 q μ X ≃ₗᵢ[𝕜] StrongDual 𝕜 (MeasureTheory.Lp X p μ)` via the Bochner integral pairing
`F ↦ (g ↦ ∫ ω, F.rep ω (g ω) ∂μ)`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_02773.IsWeakStarMeasurable.aestronglyMeasurable_apply`: evaluation of a
  weak*-measurable dual map on an `AEStronglyMeasurable` `X`-valued function is
  `AEStronglyMeasurable`.
* `Papers.arxiv_2209_02773.VBp.integrable_rep_apply`: Hölder integrability of `ω ↦ F.rep ω (g ω)`
  for `F : VBp 𝕜 q μ X` and `g : Lp X p μ`.
* `Papers.arxiv_2209_02773.vbpToDualCLM`, `Papers.arxiv_2209_02773.vbpToDual`: continuous
  linear and linear isometric embeddings `VBp 𝕜 q μ X →ₗᵢ[𝕜] StrongDual 𝕜 (MeasureTheory.Lp X p μ)`.
* `Papers.arxiv_2209_02773.vbpDualEquiv`, `Papers.arxiv_2209_02773.vbpDualEquiv_apply`,
  `Papers.arxiv_2209_02773.integral_vbpDualEquiv_symm_rep_apply`: separable Dunford–Pettis /
  Dinculeanu isometric equivalence `VBp 𝕜 q μ X ≃ₗᵢ[𝕜] StrongDual 𝕜 (MeasureTheory.Lp X p μ)`.

## Source correspondence

* Lines 583–585 of `arXiv:2209.02773v1`: identification $(L^p(\Omega, X))^* = VB^{p'}(\Omega, X^*)$
  for separable $X$ and $1 < p < +\infty$, formalized by `vbpDualEquiv` and `vbpDualEquiv_apply`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2209_02773

/-! ### Separable Dunford–Pettis / Dinculeanu isometric duality -/

section Duality

/-! #### Measurability and Hölder integrability of the dual pairing -/

private theorem measurable_apply_simpleFunc {𝕜 : Type*} [RCLike 𝕜] {Ω X : Type*}
    [MeasurableSpace Ω] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {f : Ω → StrongDual 𝕜 X} (hf : IsWeakStarMeasurable 𝕜 f) (s : SimpleFunc Ω X) :
    Measurable (fun ω ↦ f ω (s ω)) := by
  induction s using SimpleFunc.induction with
  | @const c t ht =>
    have heq : (fun ω ↦ f ω ((SimpleFunc.piecewise t ht (SimpleFunc.const Ω c) 0) ω)) =
        t.indicator (fun ω ↦ f ω c) := by
      ext ω; by_cases hω : ω ∈ t <;> simp [SimpleFunc.piecewise_apply, hω]
    exact heq ▸ ((isWeakStarMeasurable_def f).1 hf c).indicator ht
  | @add s₁ s₂ _ hs₁ hs₂ =>
    have heq : (fun ω ↦ f ω ((s₁ + s₂) ω)) =
        (fun ω ↦ f ω (s₁ ω)) + fun ω ↦ f ω (s₂ ω) := funext fun ω ↦ map_add (f ω) (s₁ ω) (s₂ ω)
    exact heq ▸ hs₁.add hs₂

/-- Evaluating a weak*-measurable dual function `f` on an `AEStronglyMeasurable` vector-valued
function `g` produces an `AEStronglyMeasurable` scalar function. -/
theorem IsWeakStarMeasurable.aestronglyMeasurable_apply {𝕜 : Type*} [RCLike 𝕜]
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] {f : Ω → StrongDual 𝕜 X} (hf : IsWeakStarMeasurable 𝕜 f)
    {g : Ω → X} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω ↦ f ω (g ω)) μ := by
  have hg'_meas : Measurable (fun ω ↦ f ω (hg.mk g ω)) :=
    measurable_of_tendsto_metrizable
      (fun n ↦ measurable_apply_simpleFunc hf (hg.stronglyMeasurable_mk.approx n))
      (tendsto_pi_nhds.2 fun ω ↦
        ((f ω).continuous.tendsto _).comp (hg.stronglyMeasurable_mk.tendsto_approx ω))
  exact hg'_meas.aestronglyMeasurable.congr (hg.ae_eq_mk.symm.mono fun ω hω ↦ congrArg (f ω) hω)

section Pairing

variable {𝕜 : Type*} [RCLike 𝕜] {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [TopologicalSpace.SeparableSpace X]
  {p q : ℝ≥0∞}

omit [TopologicalSpace.SeparableSpace X] in
/-- Pointwise evaluation `ω ↦ F.rep ω (g ω)` is `μ`-integrable for `F : VBp 𝕜 q μ X` and
`g : Lp X p μ` whenever `p` and `q` are Hölder conjugate and `X` is separable. -/
theorem VBp.integrable_rep_apply [p.HolderConjugate q] (F : VBp 𝕜 q μ X) (g : Lp X p μ) :
    Integrable (fun ω ↦ F.rep ω (g ω)) μ := by
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have ha : MemLp (fun ω ↦ ‖F.rep ω‖) q μ := memLp_iff.2 F.eLpNorm_rep_lt_top
  refine (ha.integrable_mul (Lp.memLp g).norm).mono'
    (IsWeakStarMeasurable.aestronglyMeasurable_apply F.isWeakStarMeasurable_rep
      (Lp.aestronglyMeasurable g)) (ae_of_all μ fun ω ↦ (F.rep ω).le_opNorm (g ω))

private theorem norm_integral_rep_apply_le [Fact (1 ≤ q)] [p.HolderConjugate q]
    (F : VBp 𝕜 q μ X) (g : Lp X p μ) : ‖∫ ω, F.rep ω (g ω) ∂μ‖ ≤ ‖F‖ * ‖g‖ := by
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have ha : MemLp (fun ω ↦ ‖F.rep ω‖) q μ := memLp_iff.2 F.eLpNorm_rep_lt_top
  have hprod_le : ∫ ω, ‖F.rep ω (g ω)‖ ∂μ ≤ ∫ ω, ‖F.rep ω‖ * ‖g ω‖ ∂μ :=
    integral_mono (F.integrable_rep_apply g).norm (ha.integrable_mul (Lp.memLp g).norm)
      fun ω ↦ (F.rep ω).le_opNorm (g ω)
  have hreal : ‖∫ ω, ‖F.rep ω‖ * ‖g ω‖ ∂μ‖ ≤ ‖F‖ * ‖g‖ := by
    rw [← toReal_eNorm, VBp.norm_eq_eLpNorm_rep, Lp.norm_def,
      ← eLpNorm_norm _ (Lp.aestronglyMeasurable g), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top F.eLpNorm_rep_lt_top.ne ((Lp.memLp g).norm.eLpNorm_lt_top.ne))
      TauCeti.enorm_integral_mul_le
  exact (norm_integral_le_integral_norm _).trans
    (hprod_le.trans ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le hreal)))

private noncomputable def vbpPairSingle [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (F : VBp 𝕜 q μ X) : StrongDual 𝕜 (Lp X p μ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ ω, F.rep ω (g ω) ∂μ
      map_add' := fun g₁ g₂ ↦ by
        have hae : (fun ω ↦ F.rep ω ((g₁ + g₂ : Lp X p μ) ω)) =ᵐ[μ]
            fun ω ↦ F.rep ω (g₁ ω) + F.rep ω (g₂ ω) := by
          filter_upwards [Lp.coeFn_add g₁ g₂] with ω hω; rw [hω, Pi.add_apply, map_add]
        rw [integral_congr_ae hae,
          integral_add (F.integrable_rep_apply g₁) (F.integrable_rep_apply g₂)]
      map_smul' := fun c g ↦ by
        have hae : (fun ω ↦ F.rep ω ((c • g : Lp X p μ) ω)) =ᵐ[μ] fun ω ↦ c * F.rep ω (g ω) := by
          filter_upwards [Lp.coeFn_smul c g] with ω hω
          rw [hω, Pi.smul_apply, map_smul, smul_eq_mul]
        rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    ‖F‖ (norm_integral_rep_apply_le F)

@[simp]
private theorem vbpPairSingle_apply [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (F : VBp 𝕜 q μ X) (g : Lp X p μ) : vbpPairSingle F g = ∫ ω, F.rep ω (g ω) ∂μ := rfl

private theorem norm_vbpPairSingle_le [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (F : VBp 𝕜 q μ X) : ‖vbpPairSingle (p := p) F‖ ≤ ‖F‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg F) _

end Pairing

/-- Continuous bilinear integral pairing mapping `VBp 𝕜 q μ X` into `StrongDual 𝕜 (Lp X p μ)`. -/
noncomputable def vbpToDualCLM (𝕜 : Type*) [RCLike 𝕜] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] :
    VBp 𝕜 q μ X →L[𝕜] StrongDual 𝕜 (Lp X p μ) :=
  LinearMap.mkContinuous
    { toFun := vbpPairSingle
      map_add' := fun F₁ F₂ ↦ ContinuousLinearMap.ext fun g ↦ by
        simp only [add_apply, vbpPairSingle_apply]
        have hae : (fun ω ↦ (F₁ + F₂).rep ω (g ω)) =ᵐ[μ]
            fun ω ↦ F₁.rep ω (g ω) + F₂.rep ω (g ω) := by
          filter_upwards [VBp.rep_add_ae F₁ F₂] with _ hω; simp [hω]
        rw [integral_congr_ae hae,
          integral_add (F₁.integrable_rep_apply g) (F₂.integrable_rep_apply g)]
      map_smul' := fun c F ↦ ContinuousLinearMap.ext fun g ↦ by
        simp only [smul_apply, RingHom.id_apply, smul_eq_mul, vbpPairSingle_apply]
        have hae : (fun ω ↦ (c • F).rep ω (g ω)) =ᵐ[μ] fun ω ↦ c * F.rep ω (g ω) := by
          filter_upwards [VBp.rep_smul_ae c F] with _ hω; simp [hω]
        rw [integral_congr_ae hae, integral_const_mul] }
    1 fun F ↦ by rw [one_mul]; exact norm_vbpPairSingle_le F

@[simp]
theorem vbpToDualCLM_apply {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (F : VBp 𝕜 q μ X) (g : Lp X p μ) :
    vbpToDualCLM 𝕜 μ X p q F g = ∫ ω, F.rep ω (g ω) ∂μ := by
  rw [vbpToDualCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    vbpPairSingle_apply]

/-! #### Finite-range measurable index selectors and monotone convergence -/

private noncomputable def maxIndexSimpleFunc {Ω : Type*} [MeasurableSpace Ω]
    (w : ℕ → Ω → ℝ) (hw : ∀ k, Measurable (w k)) : (N : ℕ) → SimpleFunc Ω (Fin (N + 1))
  | 0 => SimpleFunc.const Ω 0
  | N + 1 =>
    let prev := maxIndexSimpleFunc w hw N
    have hprev_meas : Measurable (fun ω ↦ w (prev ω) ω) := by
      have heq : (fun ω ↦ w (prev ω) ω) =
          fun ω ↦ ∑ j : Fin (N + 1), (prev ⁻¹' {j}).indicator (w j) ω := by
        ext ω; rw [Finset.sum_eq_single (prev ω)]
        · simp
        · intro j _ hj
          simp [show ω ∉ prev ⁻¹' {j} from fun h ↦ hj (Set.mem_singleton_iff.1 h).symm]
        · simp
      exact heq ▸ Finset.measurable_sum _ fun j _ ↦ (hw j).indicator (prev.measurableSet_fiber j)
    SimpleFunc.piecewise {ω : Ω | w (prev ω) ω < w (N + 1) ω}
      (measurableSet_lt hprev_meas (hw (N + 1)))
      (SimpleFunc.const Ω (Fin.last (N + 1))) (prev.map Fin.castSucc)

private theorem measurable_apply_maxIndexSimpleFunc {Ω : Type*} [MeasurableSpace Ω]
    (w : ℕ → Ω → ℝ) (hw : ∀ k, Measurable (w k)) (N : ℕ) :
    Measurable (fun ω ↦ w (maxIndexSimpleFunc w hw N ω) ω) := by
  set idx := maxIndexSimpleFunc w hw N
  have heq : (fun ω ↦ w (idx ω) ω) =
      fun ω ↦ ∑ j : Fin (N + 1), (idx ⁻¹' {j}).indicator (w j) ω := by
    ext ω; rw [Finset.sum_eq_single (idx ω)]
    · simp
    · intro j _ hj; simp [show ω ∉ idx ⁻¹' {j} from fun h ↦ hj (Set.mem_singleton_iff.1 h).symm]
    · simp
  exact heq ▸ Finset.measurable_sum _ fun j _ ↦ (hw j).indicator (idx.measurableSet_fiber j)

private theorem le_apply_maxIndexSimpleFunc {Ω : Type*} [MeasurableSpace Ω]
    (w : ℕ → Ω → ℝ) (hw : ∀ k, Measurable (w k)) (N : ℕ) (ω : Ω) {k : ℕ} (hk : k ≤ N) :
    w k ω ≤ w (maxIndexSimpleFunc w hw N ω) ω := by
  induction N with
  | zero => obtain rfl := Nat.le_zero.1 hk; exact le_rfl
  | succ N ih =>
    simp only [maxIndexSimpleFunc, SimpleFunc.piecewise_apply, SimpleFunc.const_apply,
      SimpleFunc.map_apply]
    split_ifs with hω
    · simp only [Fin.val_last]
      rcases Nat.of_le_succ hk with hkN | rfl
      · exact (ih hkN).trans hω.le
      · exact le_rfl
    · simp only [Fin.val_castSucc]
      rcases Nat.of_le_succ hk with hkN | rfl
      · exact ih hkN
      · exact le_of_not_gt hω

private theorem apply_maxIndexSimpleFunc_mono {Ω : Type*} [MeasurableSpace Ω]
    (w : ℕ → Ω → ℝ) (hw : ∀ k, Measurable (w k)) (ω : Ω) :
    Monotone (fun N : ℕ ↦ w (maxIndexSimpleFunc w hw N ω) ω) :=
  monotone_nat_of_le_succ fun N ↦ le_apply_maxIndexSimpleFunc w hw (N + 1) ω
    ((Fin.is_le (maxIndexSimpleFunc w hw N ω)).trans (Nat.le_succ N))

private theorem lintegral_iSup_rpow_le_of_maxIndex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ∞) {w : ℕ → Ω → ℝ} (hw_meas : ∀ k, Measurable (w k))
    (hw_nonneg : ∀ k ω, 0 ≤ w k ω) {C : ℝ≥0∞}
    (h_le : ∀ N : ℕ, eLpNorm (fun ω ↦ w (maxIndexSimpleFunc w hw_meas N ω) ω) q μ ≤ C) :
    ∫⁻ ω, (⨆ N : ℕ, ‖w (maxIndexSimpleFunc w hw_meas N ω) ω‖ₑ) ^ q.toReal ∂μ ≤ C ^ q.toReal := by
  set r := q.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hq0 hq_top
  have hsup_r : ∀ ω : Ω, (⨆ N : ℕ, ‖w (maxIndexSimpleFunc w hw_meas N ω) ω‖ₑ) ^ r =
      ⨆ N : ℕ, ‖w (maxIndexSimpleFunc w hw_meas N ω) ω‖ₑ ^ r := fun ω ↦
    ((ENNReal.strictMono_rpow_of_pos hr_pos).orderIsoOfSurjective _
      (ENNReal.rpow_left_bijective hr_pos.ne').2).map_iSup _
  simp_rw [hsup_r]
  rw [lintegral_iSup (fun N ↦ (measurable_apply_maxIndexSimpleFunc w hw_meas N).eNorm.pow_const r)]
  · refine iSup_le fun N ↦ ?_
    have hN := ENNReal.rpow_le_rpow (h_le N) hr_pos.le
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
      (measurable_apply_maxIndexSimpleFunc w hw_meas N).aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at hN
  · intro _ _ hNM ω; refine ENNReal.rpow_le_rpow ?_ hr_pos.le
    rw [← ofReal_norm, ← ofReal_norm,
      Real.norm_of_nonneg (hw_nonneg _ _), Real.norm_of_nonneg (hw_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (apply_maxIndexSimpleFunc_mono w hw_meas ω hNM)

/-! #### Isometric lower bound and `vbpToDual` -/

private theorem norm_le_norm_vbpToDualCLM {𝕜 : Type*} [RCLike 𝕜] {Ω X : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : 1 < p) (F : VBp 𝕜 q μ X) :
    ‖F‖ ≤ ‖vbpToDualCLM 𝕜 μ X p q F‖ := by
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hr_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  set f := F.rep
  have hf_meas : IsWeakStarMeasurable 𝕜 f := F.isWeakStarMeasurable_rep
  set u := denseUnitBallSeq 𝕜 X
  set w : ℕ → Ω → ℝ := fun k ω ↦ ‖f ω (u k)‖
  have hw_meas : ∀ k, Measurable (w k) :=
    fun k ↦ ((isWeakStarMeasurable_def f).1 hf_meas (u k)).norm
  set Λ := vbpToDualCLM 𝕜 μ X p q F
  have hc_le : ∀ N : ℕ,
      eLpNorm (fun ω ↦ w (maxIndexSimpleFunc w hw_meas N ω) ω) q μ ≤ ‖Λ‖ₑ := by
    intro N
    set v : SimpleFunc Ω X := (maxIndexSimpleFunc w hw_meas N).map fun j : Fin (N + 1) ↦ u j
    set c : Ω → 𝕜 := fun ω ↦ f ω (v ω)
    have hc_meas : Measurable c := measurable_apply_simpleFunc hf_meas v
    have hv_norm : ∀ ω, ‖v ω‖ ≤ 1 := fun _ ↦ norm_denseUnitBallSeq_le_one (𝕜 := 𝕜) _
    have hc_dom : ∀ᵐ ω ∂μ, ‖c ω‖ ≤ ‖f ω‖ := ae_of_all μ fun ω ↦
      ((f ω).le_opNorm (v ω)).trans ((mul_le_mul_of_nonneg_left (hv_norm ω)
        (norm_nonneg _)).trans_eq (mul_one _))
    have hc_mem : MemLp c q μ := memLp_iff.2
      ((eLpNorm_mono_ae_real hc_meas.aestronglyMeasurable hc_dom).trans_lt F.eLpNorm_rep_lt_top)
    rw [show (fun ω ↦ w (maxIndexSimpleFunc w hw_meas N ω) ω) = fun ω ↦ ‖c ω‖ from rfl,
      eLpNorm_norm c hc_meas.aestronglyMeasurable]
    refine hc_mem.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := p) hq_top
      fun g hg_mem ↦ ?_
    have hgv_le : ∀ ω, ‖g ω • v ω‖ ≤ ‖g ω‖ := fun ω ↦
      (norm_smul _ _).trans_le ((mul_le_mul_of_nonneg_left (hv_norm ω)
        (norm_nonneg _)).trans_eq (mul_one _))
    have hgv_mem : MemLp (fun ω ↦ g ω • v ω) p μ :=
      MemLp.of_le hg_mem.norm (g.aestronglyMeasurable.smul v.aestronglyMeasurable)
        (ae_of_all μ fun ω ↦ (hgv_le ω).trans_eq (Real.norm_of_nonneg (norm_nonneg _)).symm)
    have hgv_elp : eLpNorm (fun ω ↦ g ω • v ω) p μ ≤ eLpNorm g p μ :=
      eLpNorm_mono_ae hgv_mem.aestronglyMeasurable (ae_of_all μ hgv_le)
    calc ‖∫ ω, c ω * g ω ∂μ‖ₑ
        = ‖∫ ω, f ω (g ω • v ω) ∂μ‖ₑ := by congr 2; ext ω; simp [c, map_smul, smul_eq_mul, mul_comm]
      _ = ‖Λ (hgv_mem.toLp (fun ω ↦ g ω • v ω))‖ₑ := by
          rw [vbpToDualCLM_apply]; congr 1
          exact integral_congr_ae (hgv_mem.coeFn_toLp.symm.mono fun x hω ↦ congrArg (F.rep x) hω)
      _ ≤ ‖Λ‖ₑ * ‖hgv_mem.toLp (fun ω ↦ g ω • v ω)‖ₑ := Λ.le_opENorm _
      _ = ‖Λ‖ₑ * eLpNorm (fun ω ↦ g ω • v ω) p μ := by
          rw [Lp.eNorm_def, eLpNorm_congr_ae hgv_mem.coeFn_toLp]
      _ ≤ ‖Λ‖ₑ * eLpNorm g p μ := by gcongr
  have hlint := lintegral_iSup_rpow_le_of_maxIndex hq0 hq_top hw_meas
    (fun _ _ ↦ norm_nonneg _) hc_le
  have hsup_eq : ∀ ω : Ω,
      (⨆ N : ℕ, ‖w (maxIndexSimpleFunc w hw_meas N ω) ω‖ₑ) = ‖f ω‖ₑ := fun ω ↦ by
    refine le_antisymm (iSup_le fun _ ↦ ?_) ?_
    · rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _), ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_apply_denseUnitBallSeq_le (f ω) _)
    · rw [enorm_strongDual_eq_iSup (f ω)]; refine iSup_mono fun N ↦ ?_
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (le_apply_maxIndexSimpleFunc w hw_meas N ω le_rfl)
  simp_rw [hsup_eq] at hlint
  have henorm_le : eLpNorm (fun ω ↦ ‖f ω‖) q μ ≤ ‖Λ‖ₑ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
      (IsWeakStarMeasurable.measurable_norm hf_meas).aestronglyMeasurable]
    have h1 : (∫⁻ ω, ‖‖f ω‖‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal) =
        (∫⁻ ω, ‖f ω‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal) := by
      congr 2; ext ω; rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _), ofReal_norm]
    exact h1 ▸ (ENNReal.rpow_le_rpow hlint (by positivity)).trans_eq
      (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one])
  rw [VBp.norm_eq_eLpNorm_rep, ← toReal_eNorm]
  exact ENNReal.toReal_mono eNorm_ne_top henorm_le

/-- Linear isometric embedding of `VBp 𝕜 q μ X` into `StrongDual 𝕜 (Lp X p μ)` for `1 < p < ∞`. -/
noncomputable def vbpToDual (𝕜 : Type*) [RCLike 𝕜] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : 1 < p) (_hp_top : p ≠ ∞) :
    VBp 𝕜 q μ X →ₗᵢ[𝕜] StrongDual 𝕜 (Lp X p μ) where
  toLinearMap := (vbpToDualCLM 𝕜 μ X p q).toLinearMap
  norm_map' F := le_antisymm
    ((vbpToDualCLM 𝕜 μ X p q F).opNorm_le_bound (norm_nonneg F) fun g ↦ by
      rw [vbpToDualCLM_apply]; exact norm_integral_rep_apply_le F g)
    (norm_le_norm_vbpToDualCLM hp F)

/-! #### Surjectivity via countable dense subgroup and scalar `Lᵖ` duality -/

section Surjectivity

private theorem integrable_finset_sum_aux {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_aux {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum_aux t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

section ExtendSubgroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

omit [NormedSpace 𝕜 X] in
private theorem uniformContinuous_of_add_bound {A : AddSubgroup X} {φ : A → 𝕜} {C : ℝ}
    (hC0 : 0 ≤ C) (hφ0 : φ 0 = 0) (hφ_add : ∀ a b : A, φ (a + b) = φ a + φ b)
    (hφ_bound : ∀ a : A, ‖φ a‖ ≤ C * ‖(a : X)‖) : UniformContinuous φ := by
  have hφ_neg : ∀ a : A, φ (-a) = -φ a := fun a ↦
    eq_neg_of_add_eq_zero_left (by rw [← hφ_add (-a) a, neg_add_cancel, hφ0])
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C) fun a b ↦ ?_).uniformContinuous
  rw [Real.coe_toNNReal C hC0, dist_eq_norm, show φ a - φ b = φ (a - b) by
    rw [sub_eq_add_neg, sub_eq_add_neg a b, hφ_add a (-b), hφ_neg b]]
  exact (hφ_bound (a - b)).trans_eq (by rw [AddSubgroup.coe_sub, ← dist_eq_norm]; rfl)

private noncomputable def extendFromDenseSubgroup (A : AddSubgroup X) (hA_dense : Dense (A : Set X))
    (hAI : ∀ a ∈ A, (RCLike.I : 𝕜) • a ∈ A) (φ : A → 𝕜) {C : ℝ} (hC0 : 0 ≤ C)
    (hφ0 : φ 0 = 0) (hφ_add : ∀ a b : A, φ (a + b) = φ a + φ b)
    (hφ_I : ∀ a : A, φ ⟨(RCLike.I : 𝕜) • (a : X), hAI a.1 a.2⟩ = (RCLike.I : 𝕜) * φ a)
    (hφ_bound : ∀ a : A, ‖φ a‖ ≤ C * ‖(a : X)‖) : StrongDual 𝕜 X := by
  have hφ_uc := uniformContinuous_of_add_bound hC0 hφ0 hφ_add hφ_bound
  set ext : X → 𝕜 := hA_dense.extend φ
  have hext_cont : Continuous ext := (hA_dense.uniformContinuous_extend hφ_uc).continuous
  have hext_eq : ∀ a : A, ext (a : X) = φ a := hA_dense.extend_of_ind hφ_uc
  have hext_zero : ext 0 = 0 := by simpa only [AddSubgroup.coe_zero, hφ0] using hext_eq 0
  have hext_add_left : ∀ (a : A) (y : X), ext ((a : X) + y) = ext (a : X) + ext y := fun a y ↦
    congrFun (hA_dense.denseRange_val.equalizer
      (hext_cont.comp (continuous_const.add continuous_id)) (continuous_const.add hext_cont)
      (funext fun b ↦ by
        change ext ((a : X) + (b : X)) = ext (a : X) + ext (b : X)
        rw [← AddSubgroup.coe_add, hext_eq, hext_eq, hext_eq, hφ_add])) y
  have hext_add : ∀ x y : X, ext (x + y) = ext x + ext y := fun x y ↦
    congrFun (hA_dense.denseRange_val.equalizer
      (hext_cont.comp (continuous_id.add continuous_const)) (hext_cont.add continuous_const)
      (funext fun a ↦ hext_add_left a y)) x
  have hext_neg : ∀ x : X, ext (-x) = -ext x := fun x ↦
    eq_neg_of_add_eq_zero_left (by rw [← hext_add (-x) x, neg_add_cancel, hext_zero])
  have hext_nsmul : ∀ (n : ℕ) (x : X), ext ((n : 𝕜) • x) = (n : 𝕜) * ext x := fun n x ↦ by
    induction n with
    | zero => simp [hext_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, hext_add, ih, add_mul, one_mul]
  have hext_zsmul : ∀ (n : ℤ) (x : X), ext ((n : 𝕜) • x) = (n : 𝕜) * ext x := fun n x ↦ by
    cases n with
    | ofNat m => simpa using hext_nsmul m x
    | negSucc m =>
      rw [Int.cast_negSucc, neg_smul, hext_neg, hext_nsmul, neg_mul]
  have hext_qsmul : ∀ (q : ℚ) (x : X), ext ((q : 𝕜) • x) = (q : 𝕜) * ext x := fun q x ↦ by
    have hden : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
    apply mul_left_cancel₀ hden
    have h1 : (q.den : 𝕜) * ext ((q : 𝕜) • x) = ext (((q.den : 𝕜) * (q : 𝕜)) • x) := by
      rw [← hext_nsmul, mul_smul]
    have hnum : (q.den : 𝕜) * (q : 𝕜) = (q.num : 𝕜) := by exact_mod_cast Rat.den_mul_eq_num q
    rw [h1, hnum, hext_zsmul, ← mul_assoc, hnum]
  have hext_real : ∀ (r : ℝ) (x : X), ext (((r : ℝ) : 𝕜) • x) = ((r : ℝ) : 𝕜) * ext x :=
    fun r x ↦ congrFun (Rat.denseRange_cast.equalizer
      (hext_cont.comp ((RCLike.continuous_ofReal.smul continuous_const)))
      ((RCLike.continuous_ofReal.mul continuous_const))
      (funext fun q ↦ by
        change ext ((((q : ℝ) : 𝕜)) • x) = ((q : ℝ) : 𝕜) * ext x
        rw [RCLike.ofReal_ratCast, hext_qsmul])) r
  have hext_I : ∀ x : X, ext ((RCLike.I : 𝕜) • x) = (RCLike.I : 𝕜) * ext x := fun x ↦
    congrFun (hA_dense.denseRange_val.equalizer
      (hext_cont.comp (continuous_const_smul _)) (continuous_const.mul hext_cont)
      (funext fun a ↦ by
        let a' : A := ⟨a.1, a.2⟩
        calc ext ((RCLike.I : 𝕜) • (a' : X))
            = φ ⟨(RCLike.I : 𝕜) • (a' : X), hAI a'.1 a'.2⟩ :=
              hext_eq ⟨(RCLike.I : 𝕜) • (a' : X), hAI a'.1 a'.2⟩
          _ = (RCLike.I : 𝕜) * φ a' := hφ_I a'
          _ = (RCLike.I : 𝕜) * ext (a' : X) := by rw [hext_eq a'])) x
  have hext_smul : ∀ (c : 𝕜) (x : X), ext (c • x) = c • ext x := fun c x ↦ by
    have hc := RCLike.re_add_im c
    calc ext (c • x)
        = ext ((((RCLike.re c : ℝ) : 𝕜) + ((RCLike.im c : ℝ) : 𝕜) * RCLike.I) • x) := by rw [hc]
      _ = ext (((RCLike.re c : ℝ) : 𝕜) • x +
            ((RCLike.im c : ℝ) : 𝕜) • ((RCLike.I : 𝕜) • x)) := by rw [add_smul, mul_smul]
      _ = (((RCLike.re c : ℝ) : 𝕜) + ((RCLike.im c : ℝ) : 𝕜) * RCLike.I) * ext x := by
          rw [hext_add, hext_real, hext_real, hext_I]; ring
      _ = c • ext x := by rw [hc, smul_eq_mul]
  have hext_bound : ∀ x : X, ‖ext x‖ ≤ C * ‖x‖ := fun x ↦ by
    have hsub : Set.univ ⊆ {y : X | ‖ext y‖ ≤ C * ‖y‖} :=
      hA_dense.denseRange_val.closure_eq ▸
        (isClosed_le (continuous_norm.comp hext_cont)
          (continuous_const.mul continuous_norm)).closure_subset_iff.2
          (by rintro _ ⟨a, rfl⟩
              change ‖ext (a : X)‖ ≤ C * ‖(a : X)‖; rw [hext_eq]; exact hφ_bound a)
    exact hsub (Set.mem_univ x)
  exact LinearMap.mkContinuous { toFun := ext, map_add' := hext_add, map_smul' := hext_smul } C
    hext_bound

private theorem extendFromDenseSubgroup_apply_coe (A : AddSubgroup X) (hA_dense : Dense (A : Set X))
    (hAI : ∀ a ∈ A, (RCLike.I : 𝕜) • a ∈ A) (φ : A → 𝕜) {C : ℝ} (hC0 : 0 ≤ C)
    (hφ0 : φ 0 = 0) (hφ_add : ∀ a b : A, φ (a + b) = φ a + φ b)
    (hφ_I : ∀ a : A, φ ⟨(RCLike.I : 𝕜) • (a : X), hAI a.1 a.2⟩ = (RCLike.I : 𝕜) * φ a)
    (hφ_bound : ∀ a : A, ‖φ a‖ ≤ C * ‖(a : X)‖) (a : A) :
    extendFromDenseSubgroup A hA_dense hAI φ hC0 hφ0 hφ_add hφ_I hφ_bound (a : X) = φ a :=
  hA_dense.extend_of_ind (uniformContinuous_of_add_bound hC0 hφ0 hφ_add hφ_bound) a

private theorem norm_extendFromDenseSubgroup_le (A : AddSubgroup X) (hA_dense : Dense (A : Set X))
    (hAI : ∀ a ∈ A, (RCLike.I : 𝕜) • a ∈ A) (φ : A → 𝕜) {C : ℝ} (hC0 : 0 ≤ C)
    (hφ0 : φ 0 = 0) (hφ_add : ∀ a b : A, φ (a + b) = φ a + φ b)
    (hφ_I : ∀ a : A, φ ⟨(RCLike.I : 𝕜) • (a : X), hAI a.1 a.2⟩ = (RCLike.I : 𝕜) * φ a)
    (hφ_bound : ∀ a : A, ‖φ a‖ ≤ C * ‖(a : X)‖) :
    ‖extendFromDenseSubgroup A hA_dense hAI φ hC0 hφ0 hφ_add hφ_I hφ_bound‖ ≤ C := by
  dsimp only [extendFromDenseSubgroup]; exact LinearMap.mkContinuous_norm_le _ hC0 _

end ExtendSubgroup

section ConstSmulLp

variable {𝕜 : Type*} [RCLike 𝕜] {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem memLp_smul_const_vec (x : X) (φ : Lp 𝕜 p μ) : MemLp (fun ω ↦ φ ω • x) p μ :=
  MemLp.of_le_mul (Lp.memLp φ).norm ((Lp.aestronglyMeasurable φ).smul_const x)
    (ae_of_all μ fun ω ↦ by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm])

private noncomputable def constSmulLpLM (x : X) : Lp 𝕜 p μ →ₗ[𝕜] Lp X p μ where
  toFun φ := (memLp_smul_const_vec x φ).toLp (fun ω ↦ φ ω • x)
  map_add' φ₁ φ₂ := Lp.ext <| by
    filter_upwards [(memLp_smul_const_vec x (φ₁ + φ₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_smul_const_vec x φ₁).toLp _) ((memLp_smul_const_vec x φ₂).toLp _),
      (memLp_smul_const_vec x φ₁).coeFn_toLp, (memLp_smul_const_vec x φ₂).coeFn_toLp,
      Lp.coeFn_add φ₁ φ₂] with _ h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅, Pi.add_apply, add_smul]
  map_smul' c φ := Lp.ext <| by
    filter_upwards [(memLp_smul_const_vec x (c • φ)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_smul_const_vec x φ).toLp _),
      (memLp_smul_const_vec x φ).coeFn_toLp, Lp.coeFn_smul c φ] with _ h₁ h₂ h₃ h₄
    rw [h₁, RingHom.id_apply, h₂, Pi.smul_apply, h₃, h₄, Pi.smul_apply, smul_eq_mul, mul_smul]

private noncomputable def constSmulLpCLM (x : X) : Lp 𝕜 p μ →L[𝕜] Lp X p μ :=
  (constSmulLpLM x).mkContinuous ‖x‖ fun φ ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
    filter_upwards [(memLp_smul_const_vec x φ).coeFn_toLp] with _ hω
    rw [constSmulLpLM, LinearMap.coe_mk, AddHom.coe_mk, hω, norm_smul, mul_comm]

private theorem constSmulLpCLM_coeFn (x : X) (φ : Lp 𝕜 p μ) :
    (constSmulLpCLM (μ := μ) (p := p) x φ : Ω → X) =ᵐ[μ] fun ω ↦ φ ω • x :=
  (memLp_smul_const_vec x φ).coeFn_toLp

private noncomputable def constSmulLpBil : X →ₗ[𝕜] Lp 𝕜 p μ →L[𝕜] Lp X p μ where
  toFun := constSmulLpCLM
  map_add' x y := ContinuousLinearMap.ext fun φ ↦ Lp.ext <| by
    filter_upwards [constSmulLpCLM_coeFn (x + y) φ,
      Lp.coeFn_add (constSmulLpCLM x φ) (constSmulLpCLM y φ),
      constSmulLpCLM_coeFn x φ, constSmulLpCLM_coeFn y φ] with _ h₁ h₂ h₃ h₄
    rw [h₁, add_apply, h₂, Pi.add_apply, h₃, h₄, smul_add]
  map_smul' c x := ContinuousLinearMap.ext fun φ ↦ Lp.ext <| by
    filter_upwards [constSmulLpCLM_coeFn (c • x) φ,
      Lp.coeFn_smul c (constSmulLpCLM x φ), constSmulLpCLM_coeFn x φ] with _ h₁ h₂ h₃
    rw [h₁, RingHom.id_apply, smul_apply, h₂, Pi.smul_apply, h₃, smul_comm]

private theorem constSmulLpCLM_indicatorConstLp_one {s : Set Ω} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (x : X) :
    constSmulLpCLM (μ := μ) (p := p) x (indicatorConstLp p hs hμs (1 : 𝕜)) =
      indicatorConstLp p hs hμs x := Lp.ext <| by
  filter_upwards [constSmulLpCLM_coeFn x (indicatorConstLp p hs hμs (1 : 𝕜)),
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := (1 : 𝕜)),
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := x)] with ω h₁ h₂ h₃
  rw [h₁, h₂, h₃]; by_cases hω : ω ∈ s <;> simp [hω]

end ConstSmulLp

private theorem eLpNorm_maxIndex_le {𝕜 : Type*} [RCLike 𝕜] {Ω X : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p] (hq_top : q ≠ ∞)
    (Λ : StrongDual 𝕜 (Lp X p μ)) (Ψ : X → Lp 𝕜 q μ)
    (hΨ_smul : ∀ (c : 𝕜) (x : X), Ψ (c • x) = c • Ψ x)
    (hΨ_int : ∀ (x : X) (φ : Lp 𝕜 p μ), ∫ ω, Ψ x ω * φ ω ∂μ = Λ (constSmulLpCLM x φ))
    (ψ : X → Ω → 𝕜) (hψ_meas : ∀ x, Measurable (ψ x)) (hψ_ae : ∀ x, ψ x =ᵐ[μ] Ψ x)
    (x_seq : ℕ → X) (N : ℕ) :
    eLpNorm (fun ω ↦ (‖ψ (x_seq (maxIndexSimpleFunc
        (fun k ω' ↦ ‖ψ (x_seq k) ω'‖ / ‖x_seq k‖)
        (fun k ↦ (hψ_meas (x_seq k)).norm.div_const _) N ω)) ω‖ /
      ‖x_seq (maxIndexSimpleFunc
        (fun k ω' ↦ ‖ψ (x_seq k) ω'‖ / ‖x_seq k‖)
        (fun k ↦ (hψ_meas (x_seq k)).norm.div_const _) N ω)‖)) q μ ≤ ‖Λ‖ₑ := by
  set w : ℕ → Ω → ℝ := fun k ω ↦ ‖ψ (x_seq k) ω‖ / ‖x_seq k‖
  have hw_meas : ∀ k, Measurable (w k) := fun k ↦ (hψ_meas (x_seq k)).norm.div_const _
  have hw_mem : ∀ k, MemLp (w k) q μ := fun k ↦ by
    have hmem : MemLp (ψ (x_seq k)) q μ := (Lp.memLp (Ψ (x_seq k))).ae_eq (hψ_ae _).symm
    simpa only [w, div_eq_inv_mul] using hmem.norm.const_mul ‖x_seq k‖⁻¹
  set idx := maxIndexSimpleFunc w hw_meas N
  set W_N : Ω → ℝ := fun ω ↦ w (idx ω) ω
  have hW_eq : W_N = ∑ j : Fin (N + 1), (idx ⁻¹' {j}).indicator (w j) := by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (idx ω)]
    · simp [W_N]
    · intro j _ hj; simp [show ω ∉ idx ⁻¹' {j} from fun h ↦ hj (Set.mem_singleton_iff.1 h).symm]
    · simp
  have hW_mem : MemLp W_N q μ := by
    rw [hW_eq]
    have hterm : ∀ j : Fin (N + 1), MemLp ((idx ⁻¹' {j}).indicator (w j)) q μ := fun j ↦
      MemLp.indicator (idx.measurableSet_fiber j).nullMeasurableSet (hw_mem j)
    exact memLp_iff.2 ((eLpNorm_sum_le (f := fun j ↦ (idx ⁻¹' {j}).indicator (w j))
      (Fact.out : 1 ≤ q)).trans_lt (ENNReal.sum_lt_top.2 fun j _ ↦ (hterm j).eLpNorm_lt_top))
  refine hW_mem.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := p) hq_top
    fun g hg_mem ↦ ?_
  classical
  set E : Fin (N + 1) → Set Ω := fun j ↦ idx ⁻¹' {j}
  have hE_meas : ∀ j, MeasurableSet (E j) := fun j ↦ idx.measurableSet_fiber j
  set u_vec : Fin (N + 1) → X := fun j ↦ ((‖x_seq j‖⁻¹ : ℝ) : 𝕜) • x_seq j
  have hu_norm : ∀ j, ‖u_vec j‖ ≤ 1 := fun j ↦ by
    rcases eq_or_ne (x_seq j) 0 with hj0 | hj0
    · simp [u_vec, hj0]
    · have hpos : 0 < ‖x_seq j‖ := norm_pos_iff.2 hj0
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne']
  set θ : Fin (N + 1) → Ω → 𝕜 := fun j ↦ (E j).indicator fun ω ↦
    if ψ (x_seq j) ω = 0 then 0
    else (conj (ψ (x_seq j) ω) / (‖ψ (x_seq j) ω‖ : 𝕜)) * ((g ω : ℝ) : 𝕜)
  have hθ_meas : ∀ j, Measurable (θ j) := fun j ↦
    (Measurable.ite (measurableSet_eq_fun (hψ_meas _) measurable_const) measurable_const
      (((continuous_star.measurable.comp (hψ_meas _)).div
        (RCLike.continuous_ofReal.measurable.comp (hψ_meas _).norm)).mul
        (RCLike.continuous_ofReal.measurable.comp g.measurable))).indicator (hE_meas j)
  have hθ_norm : ∀ j ω, ‖θ j ω‖ ≤ (E j).indicator (fun ω' ↦ ‖g ω'‖) ω := fun j ω ↦ by
    by_cases hω : ω ∈ E j
    · simp only [θ, Set.indicator_of_mem hω]; split_ifs with hψ0
      · simp
      · have hpos : 0 < ‖ψ (x_seq j) ω‖ := norm_pos_iff.2 hψ0
        rw [norm_mul, norm_div, RCLike.norm_conj, RCLike.norm_ofReal, RCLike.norm_ofReal,
          abs_of_nonneg hpos.le, div_self hpos.ne', one_mul, Real.norm_eq_abs]
    · simp [θ, Set.indicator_of_notMem hω]
  have hθ_mem : ∀ j, MemLp (θ j) p μ := fun j ↦
    MemLp.of_le hg_mem.norm (hθ_meas j).aestronglyMeasurable <| ae_of_all μ fun ω ↦
      (hθ_norm j ω).trans (by by_cases hω : ω ∈ E j <;> simp [hω])
  set Φ : Lp X p μ := ∑ j : Fin (N + 1), constSmulLpCLM (u_vec j) ((hθ_mem j).toLp (θ j))
  have hΦ_elp : ‖Φ‖ₑ ≤ eLpNorm g p μ := by
    rw [Lp.eNorm_def]
    have hae : (Φ : Ω → X) =ᵐ[μ] fun ω ↦ ∑ j : Fin (N + 1), θ j ω • u_vec j := by
      filter_upwards [Lp.coeFn_finsetSum Finset.univ
          (fun j : Fin (N + 1) ↦ constSmulLpCLM (u_vec j) ((hθ_mem j).toLp (θ j))),
        ae_all_iff.2 fun j : Fin (N + 1) ↦
          constSmulLpCLM_coeFn (u_vec j) ((hθ_mem j).toLp (θ j)),
        ae_all_iff.2 fun j : Fin (N + 1) ↦ (hθ_mem j).coeFn_toLp] with ω h₁ h₂ h₃
      rw [h₁, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ by rw [h₂ j, h₃ j]
    rw [eLpNorm_congr_ae hae]
    refine eLpNorm_mono_ae (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (hθ_meas j).aestronglyMeasurable.smul_const _) (ae_of_all μ fun ω ↦ ?_)
    rw [Finset.sum_eq_single (idx ω)]
    · exact (norm_smul _ _).trans_le ((mul_le_mul
        ((hθ_norm (idx ω) ω).trans_eq (Set.indicator_of_mem rfl _)) (hu_norm (idx ω))
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))
    · intro j _ hj
      simp [θ, Set.indicator_of_notMem
        (show ω ∉ E j from fun h ↦ hj (Set.mem_singleton_iff.1 h).symm)]
    · simp
  have hΛΦ : Λ Φ = ((∫ ω, W_N ω * g ω ∂μ : ℝ) : 𝕜) := by
    simp only [Φ, map_sum]
    have hterm : ∀ j : Fin (N + 1),
        Λ (constSmulLpCLM (u_vec j) ((hθ_mem j).toLp (θ j))) =
          ∫ ω, (E j).indicator (fun ω' ↦ ((w j ω' * g ω' : ℝ) : 𝕜)) ω ∂μ := fun j ↦ by
      rw [← hΨ_int, hΨ_smul]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (((‖x_seq j‖⁻¹ : ℝ) : 𝕜)) (Ψ (x_seq j)),
        (hψ_ae (x_seq j)).symm, (hθ_mem j).coeFn_toLp] with ω h₁ h₂ h₃
      rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, h₃]
      by_cases hω : ω ∈ E j
      · simp only [θ, Set.indicator_of_mem hω]
        rcases eq_or_ne (x_seq j) 0 with hj0 | hj0
        · simp [w, hj0]
        · split_ifs with hψ0
          · simp [w, hψ0]
          · have hpos : 0 < ‖ψ (x_seq j) ω‖ := norm_pos_iff.2 hψ0
            have hconj : ψ (x_seq j) ω * (conj (ψ (x_seq j) ω) / (‖ψ (x_seq j) ω‖ : 𝕜)) =
                (‖ψ (x_seq j) ω‖ : 𝕜) := by
              rw [← mul_div_assoc, mul_comm, RCLike.conj_mul, sq,
                mul_div_cancel_right₀ _ (RCLike.ofReal_ne_zero.2 hpos.ne')]
            calc (((‖x_seq j‖⁻¹ : ℝ) : 𝕜) * ψ (x_seq j) ω) *
                  ((conj (ψ (x_seq j) ω) / (‖ψ (x_seq j) ω‖ : 𝕜)) * (g ω : 𝕜))
                = ((‖x_seq j‖⁻¹ : ℝ) : 𝕜) *
                    (ψ (x_seq j) ω * (conj (ψ (x_seq j) ω) / (‖ψ (x_seq j) ω‖ : 𝕜))) *
                    (g ω : 𝕜) := by ring
              _ = ((w j ω * g ω : ℝ) : 𝕜) := by
                  rw [hconj]; simp [w, div_eq_inv_mul, RCLike.ofReal_mul, mul_assoc]
      · simp [θ, Set.indicator_of_notMem hω]
    simp_rw [hterm]
    rw [← integral_finset_sum_aux (Finset.univ : Finset (Fin (N + 1))) fun j _ ↦
      Integrable.indicator
        ⟨RCLike.continuous_ofReal.comp_aestronglyMeasurable ((hw_mem j).integrable_mul hg_mem).1,
          by simpa [HasFiniteIntegral] using ((hw_mem j).integrable_mul hg_mem).2⟩
        (hE_meas j)]
    have hsum_eq : (fun ω ↦ ∑ j : Fin (N + 1),
        (E j).indicator (fun ω' ↦ ((w j ω' * g ω' : ℝ) : 𝕜)) ω) =
        fun ω ↦ ((W_N ω * g ω : ℝ) : 𝕜) := by
      ext ω; rw [Finset.sum_eq_single (idx ω)]
      · simp [E, W_N]
      · intro j _ hj
        simp [Set.indicator_of_notMem
          (show ω ∉ E j from fun h ↦ hj (Set.mem_singleton_iff.1 h).symm)]
      · simp
    rw [hsum_eq, integral_ofReal]
  calc ‖∫ ω, W_N ω * g ω ∂μ‖ₑ
      = ‖((∫ ω, W_N ω * g ω ∂μ : ℝ) : 𝕜)‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_ofReal, Real.norm_eq_abs]
    _ = ‖Λ Φ‖ₑ := by rw [hΛΦ]
    _ ≤ ‖Λ‖ₑ * ‖Φ‖ₑ := Λ.le_opENorm Φ
    _ ≤ ‖Λ‖ₑ * eLpNorm g p μ := by gcongr

/-- Surjectivity of `vbpToDual` for σ-finite `μ`, separable `X`, and `1 < p < ∞`. -/
private theorem vbpToDual_surjective {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ∞) :
    Function.Surjective (vbpToDual 𝕜 μ X p q hp hp_top) := by
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hr_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  intro Λ
  set d := TopologicalSpace.denseSeq X
  set gen : ℕ ⊕ ℕ → X := Sum.elim d fun k ↦ (RCLike.I : 𝕜) • d k
  set S_sub : Submodule ℤ X := Submodule.span ℤ (Set.range gen)
  set A : AddSubgroup X := S_sub.toAddSubgroup
  have _ : Countable A := by change Countable S_sub; infer_instance
  have hA_dense : Dense (A : Set X) := (TopologicalSpace.denseRange_denseSeq X).mono fun y hy ↦ by
    rcases hy with ⟨k, rfl⟩
    exact Submodule.subset_span (show d k ∈ Set.range gen from ⟨Sum.inl k, rfl⟩)
  have hAI : ∀ a ∈ A, (RCLike.I : 𝕜) • a ∈ A := fun a ha ↦ by
    refine Submodule.span_induction ?_ (by rw [smul_zero]; exact S_sub.zero_mem)
      (fun x y _ _ hx hy ↦ by rw [smul_add]; exact S_sub.add_mem hx hy)
      (fun z x _ hx ↦ by rw [smul_comm]; exact S_sub.smul_mem z hx) ha
    rintro _ ⟨k | k, rfl⟩
    · exact Submodule.subset_span (show gen (Sum.inr k) ∈ Set.range gen from ⟨Sum.inr k, rfl⟩)
    · simp only [gen, Sum.elim_inr, ← mul_smul]
      rcases RCLike.I_mul_I (K := 𝕜) with hI0 | hI1
      · rw [hI0, mul_zero, zero_smul]; exact S_sub.zero_mem
      · rw [hI1, neg_one_smul]
        exact S_sub.neg_mem (Submodule.subset_span
          (show gen (Sum.inl k) ∈ Set.range gen from ⟨Sum.inl k, rfl⟩))
  set D := (MeasureTheory.Lp.dualEquiv 𝕜 μ q p hp hp_top).symm
  let Ψ_lin : X →ₗ[𝕜] Lp 𝕜 q μ :=
    D.toLinearEquiv.toLinearMap.comp
      ((ContinuousLinearMap.compL 𝕜 (Lp 𝕜 p μ) (Lp X p μ) 𝕜 Λ).toLinearMap.comp
        (constSmulLpBil (μ := μ) (p := p)))
  set Ψ : X → Lp 𝕜 q μ := fun x ↦ Ψ_lin x
  have hΨ_int : ∀ (x : X) (φ : Lp 𝕜 p μ), ∫ ω, Ψ x ω * φ ω ∂μ = Λ (constSmulLpCLM x φ) :=
    fun x φ ↦ MeasureTheory.Lp.integral_dualEquiv_symm_mul hp hp_top (Λ.comp (constSmulLpCLM x)) φ
  set ψ : X → Ω → 𝕜 := fun x ↦ (Lp.aestronglyMeasurable (Ψ x)).mk (Ψ x)
  have hψ_meas : ∀ x : X, Measurable (ψ x) := fun x ↦
    (Lp.aestronglyMeasurable (Ψ x)).stronglyMeasurable_mk.measurable
  have hψ_ae : ∀ x : X, ψ x =ᵐ[μ] Ψ x := fun x ↦
    ((Lp.aestronglyMeasurable (Ψ x)).ae_eq_mk).symm
  obtain ⟨e, he_surj⟩ := exists_surjective_nat A
  set w : ℕ → Ω → ℝ := fun k ω ↦ ‖ψ (e k : X) ω‖ / ‖(e k : X)‖
  have hw_meas : ∀ k, Measurable (w k) := fun k ↦ (hψ_meas (e k : X)).norm.div_const _
  have hw_nonneg : ∀ k ω, 0 ≤ w k ω := fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)
  set W_fin : ℕ → Ω → ℝ := fun N ω ↦ w (maxIndexSimpleFunc w hw_meas N ω) ω
  set W : Ω → ℝ≥0∞ := fun ω ↦ ⨆ N : ℕ, ‖W_fin N ω‖ₑ
  have hW_meas : Measurable W :=
    Measurable.iSup fun N ↦ (measurable_apply_maxIndexSimpleFunc w hw_meas N).eNorm
  have hW_lint : ∫⁻ ω, W ω ^ q.toReal ∂μ ≤ ‖Λ‖ₑ ^ q.toReal :=
    lintegral_iSup_rpow_le_of_maxIndex hq0 hq_top hw_meas hw_nonneg fun N ↦
      eLpNorm_maxIndex_le hq_top Λ Ψ Ψ_lin.map_smul hΨ_int ψ hψ_meas hψ_ae (fun k ↦ (e k : X)) N
  have hW_lt_top : ∀ᵐ ω ∂μ, W ω < ∞ := by
    have hlt := hW_lint.trans_lt (ENNReal.rpow_lt_top_of_nonneg hr_pos.le eNorm_ne_top)
    refine (ae_lt_top (hW_meas.pow_const q.toReal) hlt.ne).mono fun ω hω ↦ ?_
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hr_pos] at hω; exact lt_irrefl ∞ hω
  set N_bad : Set Ω := {ω : Ω | W ω = ∞} ∪ {ω : Ω | ψ 0 ω ≠ 0} ∪
    (⋃ p_ab : A × A,
      {ω : Ω | ψ ((p_ab.1 + p_ab.2 : A) : X) ω ≠ ψ (p_ab.1 : X) ω + ψ (p_ab.2 : X) ω}) ∪
    (⋃ a : A, {ω : Ω | ψ ((RCLike.I : 𝕜) • (a : X)) ω ≠ (RCLike.I : 𝕜) * ψ (a : X) ω})
  have hN_bad_meas : MeasurableSet N_bad :=
    (((measurableSet_eq_fun hW_meas measurable_const).union
      (measurableSet_eq_fun (hψ_meas 0) measurable_const).compl).union
      (MeasurableSet.iUnion fun _ ↦
        (measurableSet_eq_fun (hψ_meas _) ((hψ_meas _).add (hψ_meas _))).compl)).union
      (MeasurableSet.iUnion fun _ ↦
        (measurableSet_eq_fun (hψ_meas _) ((hψ_meas _).const_mul (RCLike.I : 𝕜))).compl)
  have hN_bad_null : μ N_bad = 0 := by
    refine measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_
    · rw [ae_iff] at hW_lt_top; simpa only [not_lt, top_le_iff] using hW_lt_top
    · have h := hψ_ae 0; simp only [Ψ, map_zero] at h; exact h.trans (Lp.coeFn_zero 𝕜 q μ)
    · refine measure_iUnion_null fun ⟨a, b⟩ ↦ ?_
      change ψ ((a + b : A) : X) =ᵐ[μ] ψ (a : X) + ψ (b : X)
      filter_upwards [hψ_ae ((a + b : A) : X), hψ_ae (a : X), hψ_ae (b : X),
        Lp.coeFn_add (Ψ (a : X)) (Ψ (b : X))] with _ h₁ h₂ h₃ h₄
      simp only [Ψ, AddSubgroup.coe_add, map_add] at h₁ h₄
      rw [AddSubgroup.coe_add, h₁, h₄, Pi.add_apply, Pi.add_apply, h₂, h₃]
    · refine measure_iUnion_null fun a ↦ ?_
      change ψ ((RCLike.I : 𝕜) • (a : X)) =ᵐ[μ] fun ω ↦ (RCLike.I : 𝕜) * ψ (a : X) ω
      filter_upwards [hψ_ae ((RCLike.I : 𝕜) • (a : X)), hψ_ae (a : X),
        Lp.coeFn_smul (RCLike.I : 𝕜) (Ψ (a : X))] with _ h₁ h₂ h₃
      simp only [Ψ, map_smul] at h₁; rw [h₁, h₃, Pi.smul_apply, smul_eq_mul, h₂]
  have hψ_bound_good : ∀ ω, ω ∉ N_bad → ∀ a : A,
      ‖ψ (a : X) ω‖ ≤ (W ω).toReal * ‖(a : X)‖ := by
    intro ω hω a
    have hW_ne : W ω ≠ ∞ := fun h ↦ hω (Or.inl (Or.inl (Or.inl h)))
    have hψ0 : ψ 0 ω = 0 := by_contra fun h ↦ hω (Or.inl (Or.inl (Or.inr h)))
    rcases eq_or_ne (a : X) 0 with ha0 | ha0
    · simp [ha0, hψ0]
    · obtain ⟨k, rfl⟩ := he_surj a
      have hk : ENNReal.ofReal (w k ω) ≤ W ω :=
        (ENNReal.ofReal_le_ofReal (le_apply_maxIndexSimpleFunc w hw_meas k ω le_rfl)).trans
          ((by rw [← ofReal_norm, Real.norm_of_nonneg (hw_nonneg _ _)] :
            ENNReal.ofReal (W_fin k ω) = ‖W_fin k ω‖ₑ).trans_le
            (le_iSup (fun N : ℕ ↦ ‖W_fin N ω‖ₑ) k))
      exact (div_le_iff₀ (norm_pos_iff.2 ha0)).1 ((ENNReal.ofReal_le_iff_le_toReal hW_ne).1 hk)
  classical
  let f : Ω → StrongDual 𝕜 X := fun ω ↦
    if hω : ω ∈ N_bad then 0
    else extendFromDenseSubgroup A hA_dense hAI (fun a ↦ ψ (a : X) ω) ENNReal.toReal_nonneg
      (by_contra fun h ↦ hω (Or.inl (Or.inl (Or.inr h))))
      (fun a b ↦ by_contra fun h ↦ hω (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(a, b), h⟩))))
      (fun a ↦ by_contra fun h ↦ hω (Or.inr (Set.mem_iUnion.2 ⟨a, h⟩)))
      (hψ_bound_good ω hω)
  have hf_on_A : ∀ (a : A) (ω : Ω), f ω (a : X) = N_badᶜ.indicator (ψ (a : X)) ω := fun a ω ↦ by
    by_cases hω : ω ∈ N_bad
    · have hnc : ω ∉ N_badᶜ := by simp [hω]
      rw [Set.indicator_of_notMem hnc]
      change (if h : ω ∈ N_bad then (0 : StrongDual 𝕜 X) else _) (a : X) = 0
      rw [dite_eq_left_of_eq_true (eq_true hω)]; rfl
    · rw [Set.indicator_of_mem (Set.mem_compl hω)]
      change (if h : ω ∈ N_bad then (0 : StrongDual 𝕜 X) else _) (a : X) = ψ (a : X) ω
      rw [dite_eq_right_of_eq_false (eq_false hω)]
      exact extendFromDenseSubgroup_apply_coe _ _ _ _ _ _ _ _ _ a
  have hf_enorm_le : ∀ ω : Ω, ‖f ω‖ₑ ≤ W ω := fun ω ↦ by
    by_cases hω : ω ∈ N_bad
    · have hf0 : f ω = 0 := dite_eq_left_of_eq_true (eq_true hω)
      simp [hf0]
    · have hW_ne : W ω ≠ ∞ := fun h ↦ hω (Or.inl (Or.inl (Or.inl h)))
      have hfn : ‖f ω‖ ≤ (W ω).toReal := by
        change ‖dite (ω ∈ N_bad) _ _‖ ≤ (W ω).toReal
        rw [dite_eq_right (fun h ↦ absurd h hω)]
        exact norm_extendFromDenseSubgroup_le _ _ _ _ _ _ _ _ _
      rw [← ofReal_norm]; exact (ENNReal.ofReal_le_iff_le_toReal hW_ne).2 hfn
  have hf_meas : IsWeakStarMeasurable 𝕜 f := (isWeakStarMeasurable_def f).2 fun x ↦ by
    have hx_seq : ∀ n : ℕ, ∃ a : A, dist (a : X) x < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨y, hyA, hyd⟩ := Metric.mem_closure_iff.1 (hA_dense x)
        (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⟨y, hyA⟩, by rwa [dist_comm]⟩
    choose a_seq ha_seq using hx_seq
    have ha_tendsto : Tendsto (fun n ↦ (a_seq n : X)) atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (K := ℝ) hε
      refine ⟨N, fun n hn ↦ lt_trans (ha_seq n) (lt_of_le_of_lt ?_ hN)⟩
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith [show (N : ℝ) ≤ n by exact_mod_cast hn])
    refine measurable_of_tendsto_metrizable (f := fun n ω ↦ f ω (a_seq n : X))
      (fun n ↦ funext (hf_on_A (a_seq n)) ▸ (hψ_meas _).indicator hN_bad_meas.compl)
      (tendsto_pi_nhds.2 fun ω ↦ ((f ω).continuous.tendsto x).comp ha_tendsto)
  have hf_lp : eLpNorm (fun ω ↦ ‖f ω‖) q μ < ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
      (IsWeakStarMeasurable.measurable_norm hf_meas).aestronglyMeasurable]
    have hlint : ∫⁻ ω, ‖‖f ω‖‖ₑ ^ q.toReal ∂μ ≤ ‖Λ‖ₑ ^ q.toReal :=
      (lintegral_mono fun ω ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _), ofReal_norm]
        exact ENNReal.rpow_le_rpow (hf_enorm_le ω) hr_pos.le).trans hW_lint
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hlint.trans_lt (ENNReal.rpow_lt_top_of_nonneg hr_pos.le eNorm_ne_top)).ne
  refine ⟨VBp.mk f hf_meas hf_lp, ContinuousLinearMap.ext fun g ↦ ?_⟩
  set L₁ : StrongDual 𝕜 (Lp X p μ) := vbpToDual 𝕜 μ X p q hp hp_top (VBp.mk f hf_meas hf_lp)
  refine Lp.induction (p := p) hp_top (fun g ↦ L₁ g = Λ g) ?_
    (fun _ _ _ _ _ hg₁ hg₂ ↦ by rw [map_add, map_add, hg₁, hg₂])
    (isClosed_eq L₁.continuous Λ.continuous) g
  intro x s hs hμs
  have hcont_ind : Continuous (fun y : X ↦ indicatorConstLp p hs hμs.ne y) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (μ.real s ^ (1 / p.toReal)))
      fun y₁ y₂ ↦ by
        rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm,
          indicatorConstLp_sub, mul_comm]
        exact norm_indicatorConstLp_le).continuous
  refine congrFun (hA_dense.denseRange_val.equalizer (L₁.continuous.comp hcont_ind)
    (Λ.continuous.comp hcont_ind) (funext fun a ↦ ?_)) x
  dsimp only [Function.comp_apply, L₁, vbpToDual]
  rw [LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, vbpToDualCLM_apply]
  have hae_lhs : (fun ω ↦ (VBp.mk f hf_meas hf_lp).rep ω
      (indicatorConstLp p hs hμs.ne (a : X) ω)) =ᵐ[μ] s.indicator (ψ (a : X)) := by
    filter_upwards [VBp.rep_mk_ae f hf_meas hf_lp,
      indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs.ne) (c := (a : X)),
      measure_eq_zero_iff_ae_notMem.1 hN_bad_null] with ω hrep hind hgood
    rw [hrep, hind]
    by_cases hωs : ω ∈ s
    · simp only [Set.indicator_of_mem hωs, hf_on_A a ω, Set.indicator_of_mem (Set.mem_compl hgood)]
    · simp [hωs]
  rw [integral_congr_ae hae_lhs, ← constSmulLpCLM_indicatorConstLp_one (𝕜 := 𝕜) hs hμs.ne (a : X),
    ← hΨ_int (a : X) (indicatorConstLp p hs hμs.ne (1 : 𝕜))]
  refine integral_congr_ae ?_
  filter_upwards [hψ_ae (a : X),
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs.ne) (c := (1 : 𝕜))] with ω hψ hind
  rw [hind]; by_cases hωs : ω ∈ s <;> simp [hωs, hψ]

end Surjectivity

/-- **Separable Dunford–Pettis / Dinculeanu Duality**: for a σ-finite measure `μ`, a separable
normed space `X`, and Hölder conjugate exponents `1 < p < ∞` and `q`, the integral pairing
`F ↦ (g ↦ ∫ ω, F.rep ω (g ω) ∂μ)` is a linear isometric equivalence between `VBp 𝕜 q μ X` and
`StrongDual 𝕜 (MeasureTheory.Lp X p μ)`. -/
noncomputable def vbpDualEquiv (𝕜 : Type*) [RCLike 𝕜] {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.SigmaFinite μ] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [TopologicalSpace.SeparableSpace X]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    VBp 𝕜 q μ X ≃ₗᵢ[𝕜] StrongDual 𝕜 (MeasureTheory.Lp X p μ) :=
  LinearIsometryEquiv.ofSurjective (vbpToDual 𝕜 μ X p q hp hp_top)
    (vbpToDual_surjective hp hp_top)

/-- Evaluation of `vbpDualEquiv` as the Bochner integral of the pointwise dual pairing. -/
@[simp, grind =]
theorem vbpDualEquiv_apply {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.SigmaFinite μ] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [TopologicalSpace.SeparableSpace X]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ ∞) (F : VBp 𝕜 q μ X) (g : MeasureTheory.Lp X p μ) :
    vbpDualEquiv 𝕜 μ X p q hp hp_top F g = ∫ ω, F.rep ω (g ω) ∂μ := by
  rw [vbpDualEquiv, LinearIsometryEquiv.coe_ofSurjective, vbpToDual, LinearIsometry.coe_mk,
    ContinuousLinearMap.coe_coe, vbpToDualCLM_apply]

/-- Applying the inverse of `vbpDualEquiv` to a continuous linear functional `Λ` produces a class
in `VBp 𝕜 q μ X` whose representative integrates against every `g : Lp X p μ` to `Λ g`. -/
@[simp]
theorem integral_vbpDualEquiv_symm_rep_apply {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.SigmaFinite μ]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [TopologicalSpace.SeparableSpace X]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ ∞) (Λ : StrongDual 𝕜 (MeasureTheory.Lp X p μ))
    (g : MeasureTheory.Lp X p μ) :
    ∫ ω, ((vbpDualEquiv 𝕜 μ X p q hp hp_top).symm Λ).rep ω (g ω) ∂μ = Λ g := by
  rw [← vbpDualEquiv_apply hp hp_top, LinearIsometryEquiv.apply_symm_apply]

end Duality

end Papers.arxiv_2209_02773
