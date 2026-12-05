module

public import PaperLib.Analysis.Complex.DiskSpace.HardyCompositionBounds
public import Papers.arxiv_2207_05274.DiskAutomorphismRep
public import Papers.arxiv_2207_05274.FunctionalPrelims
public import Papers.arxiv_2207_05274.HardyPrelims

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# Automorphism Composition Operators and $X_0(w_0)$ Density (`arXiv:2207.05274`)

This module formalizes the bounded composition operators $C_\varphi$ on $H^p(\mathbb{D})$, the
analytic vanishing subspace $X_0(w_0)$, and **Claim 1** (density of $X_0(w_0)$ in $H^p(\mathbb{D})$
for $1 \le p < \infty$ and $w_0 \in \mathbb{T}$) from Zhen Rong,
*Hypercyclic and mixing composition operators on $H^p$* (`arXiv:2207.05274v1`, Sections 1 and 2):

1. **Composition operators induced by disk automorphisms**: for every `1 ≤ p < ∞` and
   `φ : TauCeti.unitDiscAut`, `compOpOfUnitDiscAut p φ` is the bounded complex-linear composition
   operator $C_\varphi : H^p(\mathbb{D}) \to_L[\mathbb{C}] H^p(\mathbb{D})$, satisfying
   $C_{\varphi_1 \varphi_2} = C_{\varphi_2} \circ C_{\varphi_1}$, $C_1 = I$, and
   $C_\varphi \circ C_{\varphi^{-1}} = I$.
2. **Analytic vanishing subspace $X_0(w_0)$**: for any `w₀ : ℂ`,
   `analyticNhdClosedDiskVanishingAt p w₀` is the complex submodule of `Complex.DiskHardySpace p`
   functions extending holomorphically to an open neighborhood of `Metric.closedBall (0 : ℂ) 1` and
   vanishing at `w₀`, invariant under `compOpOfUnitDiscAut p φ` whenever
   `TauCeti.unitDiscAut.unitDiscAutFormula φ w₀ = w₀`.
3. **Density of $X_0(w_0)$ (`Claim 1`)**: for any boundary point `w₀ : ℂ` with `‖w₀‖ = 1` and any
   `1 ≤ p < ∞`, `analyticNhdClosedDiskVanishingAt p w₀` is dense in `Complex.DiskHardySpace p`
   (`dense_analyticNhdClosedDiskVanishingAt`), proved for `1 < p < ∞` by showing
   `annihilator X₀ = {0}` (via $L^p$–$L^q$ duality, Taylor recurrence $a_n = a_0 w_0^n$,
   Hausdorff--Young Proposition 2.9, and polynomial density Proposition 2.8) and passing to the
   norm-closure `M = X₀.topologicalClosure` via reflexivity of $H^p(\mathbb{D})$ (Proposition 2.6),
   weak-star closedness of norm-closed dual subspaces (Proposition 2.2), and the weak-star bipolar
   theorem (Proposition 2.3), and proved for `p = 1` by approximation via `p = 2`.

## Main declarations

* `Papers.arxiv_2207_05274.compOpOfUnitDiscAut`: bounded composition operator $C_\varphi$ on
  `Complex.DiskHardySpace p` induced by `φ : TauCeti.unitDiscAut`.
* `Papers.arxiv_2207_05274.analyticNhdClosedDiskVanishingAt`: submodule $X_0(w_0)$ of
  `Complex.DiskHardySpace p` functions analytic on an open neighborhood of `Metric.closedBall 0 1`
  and vanishing at `w₀`.
* `Papers.arxiv_2207_05274.dense_analyticNhdClosedDiskVanishingAt_of_one_lt`,
  `Papers.arxiv_2207_05274.dense_analyticNhdClosedDiskVanishingAt`: density of $X_0(w_0)$ in
  `Complex.DiskHardySpace p` for `1 ≤ p < ∞` and `‖w₀‖ = 1` (**Claim 1**).

## Source correspondence

In `main.tex`:
* Composition operators $C_\varphi$ (Section 1, lines 343–344 & Section 2, lines 570–572):
  `compOpOfUnitDiscAut`, `compOpOfUnitDiscAut_apply_of_mem`, `compOpOfUnitDiscAut_apply_unitDisc`,
  `compOpOfUnitDiscAut_one`, `compOpOfUnitDiscAut_mul`, `compOpOfUnitDiscAut_comp_inv`,
  `compOpOfUnitDiscAut_pow_apply_of_mem`.
* Subspace $X_0(w_0)$ and invariance under $C_\varphi$ (lines 576–577, 588):
  `analyticNhdClosedDiskVanishingAt`, `mem_analyticNhdClosedDiskVanishingAt_iff`,
  `mem_analyticNhdClosedDiskVanishingAt_iff_analyticOnNhd`,
  `linearCombo_sub_succ_monomial_mem_analyticNhdClosedDiskVanishingAt`,
  `compOpOfUnitDiscAut_mem_analyticNhdClosedDiskVanishingAt`.
* Claim 1 (lines 578–613): `dense_analyticNhdClosedDiskVanishingAt_of_one_lt`,
  `dense_analyticNhdClosedDiskVanishingAt`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2207_05274

/-! ### 1. Composition Operators Induced by Automorphisms of $\mathbb{D}$ -/

section CompositionOperator

variable (p : ℝ) [Fact (1 ≤ p)]

/-- Bounded composition operator `C_φ f = f ∘ φ` on `Complex.DiskHardySpace p` (`1 ≤ p < ∞`)
induced by a biholomorphic automorphism `φ : TauCeti.unitDiscAut` of the open unit disc. -/
noncomputable def compOpOfUnitDiscAut (φ : TauCeti.unitDiscAut) :
    Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p :=
  Complex.DiskHardySpace.compOp p
    (TauCeti.unitDiscAut.differentiableOn_unitDiscAutFormula_ball φ)
    (TauCeti.unitDiscAut.mapsTo_unitDiscAutFormula_ball φ)

/-- Pointwise evaluation of `compOpOfUnitDiscAut p φ f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem compOpOfUnitDiscAut_apply_of_mem (φ : TauCeti.unitDiscAut)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    compOpOfUnitDiscAut p φ f z = f (TauCeti.unitDiscAut.unitDiscAutFormula φ z) :=
  Complex.DiskHardySpace.compOp_apply_of_mem p
    (TauCeti.unitDiscAut.differentiableOn_unitDiscAutFormula_ball φ)
    (TauCeti.unitDiscAut.mapsTo_unitDiscAutFormula_ball φ) f hz

/-- Pointwise evaluation of `compOpOfUnitDiscAut p φ f` at `z : Complex.UnitDisc`. -/
@[simp]
theorem compOpOfUnitDiscAut_apply_unitDisc (φ : TauCeti.unitDiscAut)
    (f : Complex.DiskHardySpace p) (z : Complex.UnitDisc) :
    compOpOfUnitDiscAut p φ f (z : ℂ) =
      f (((φ : Equiv.Perm Complex.UnitDisc) z : Complex.UnitDisc) : ℂ) := by
  have hz : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using z.norm_lt_one
  rw [compOpOfUnitDiscAut_apply_of_mem p φ f hz,
    TauCeti.unitDiscAut.unitDiscAutFormula_eqOn_unitDisc]

/-- The composition operator induced by `1 : TauCeti.unitDiscAut` is the identity operator. -/
@[simp]
theorem compOpOfUnitDiscAut_one :
    compOpOfUnitDiscAut p 1 = ContinuousLinearMap.id ℂ (Complex.DiskHardySpace p) := by
  ext f z hz
  rw [compOpOfUnitDiscAut_apply_of_mem p 1 f hz, TauCeti.unitDiscAut.unitDiscAutFormula_one,
    ContinuousLinearMap.coe_id', id_eq]

/-- Multiplicativity of composition operators: `C_{φ * ψ} = C_ψ ∘ C_φ`. -/
theorem compOpOfUnitDiscAut_mul (φ ψ : TauCeti.unitDiscAut) :
    compOpOfUnitDiscAut p (φ * ψ) =
      (compOpOfUnitDiscAut p ψ).comp (compOpOfUnitDiscAut p φ) := by
  ext f z hz
  have hψz : TauCeti.unitDiscAut.unitDiscAutFormula ψ z ∈ Metric.ball (0 : ℂ) 1 :=
    TauCeti.unitDiscAut.mapsTo_unitDiscAutFormula_ball ψ hz
  rw [compOpOfUnitDiscAut_apply_of_mem p (φ * ψ) f hz,
    ContinuousLinearMap.comp_apply,
    compOpOfUnitDiscAut_apply_of_mem p ψ (compOpOfUnitDiscAut p φ f) hz,
    compOpOfUnitDiscAut_apply_of_mem p φ f hψz,
    TauCeti.unitDiscAut.unitDiscAutFormula_mul φ ψ (Metric.ball_subset_closedBall hz)]

/-- Right-inverse identity `C_φ (C_{φ⁻¹} f) = f`. -/
@[simp]
theorem compOpOfUnitDiscAut_comp_inv (φ : TauCeti.unitDiscAut)
    (f : Complex.DiskHardySpace p) :
    compOpOfUnitDiscAut p φ (compOpOfUnitDiscAut p φ⁻¹ f) = f := by
  have h := congrFun (congrArg DFunLike.coe (compOpOfUnitDiscAut_mul p φ⁻¹ φ)) f
  rw [inv_mul_cancel, compOpOfUnitDiscAut_one, ContinuousLinearMap.coe_id', id_eq,
    ContinuousLinearMap.comp_apply] at h
  exact h.symm

/-- Iteration formula `(C_φ ^ n) f z = f (φ^[n] z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem compOpOfUnitDiscAut_pow_apply_of_mem (φ : TauCeti.unitDiscAut) (n : ℕ)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((compOpOfUnitDiscAut p φ ^ n) f) z =
      f ((TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n] z) := by
  have hiter : ∀ k : ℕ,
      (TauCeti.unitDiscAut.unitDiscAutFormula φ)^[k] z ∈ Metric.ball (0 : ℂ) 1 := by
    intro k
    induction k with
    | zero => exact hz
    | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact TauCeti.unitDiscAut.mapsTo_unitDiscAutFormula_ball φ ihm
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      change ((compOpOfUnitDiscAut p φ ^ n) (compOpOfUnitDiscAut p φ f)) z = _
      rw [ih, compOpOfUnitDiscAut_apply_of_mem p φ f
        (z := (TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n] z) (hiter n),
        Function.iterate_succ_apply']

end CompositionOperator

/-!
### 2. The Subspace $X_0(w_0)$ of Functions Analytic on a Neighborhood of $\overline{\mathbb{D}}$
-/

section AnalyticSubspace

variable (p : ℝ) [Fact (1 ≤ p)]

/-- The complex linear subspace $X_0(w_0) \subseteq H^p(\mathbb{D})$ (line 576 of
`arXiv:2207.05274`) consisting of functions in `Complex.DiskHardySpace p` that extend
holomorphically to an open neighborhood of `Metric.closedBall (0 : ℂ) 1` and vanish at `w₀`. -/
def analyticNhdClosedDiskVanishingAt (w₀ : ℂ) :
    Submodule ℂ (Complex.DiskHardySpace p) where
  carrier := {f : Complex.DiskHardySpace p |
    ∃ (U : Set ℂ) (F : ℂ → ℂ),
      IsOpen U ∧ Metric.closedBall (0 : ℂ) 1 ⊆ U ∧
      DifferentiableOn ℂ F U ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, f z = F z) ∧ F w₀ = 0}
  zero_mem' := ⟨Set.univ, fun _ ↦ 0, isOpen_univ, Set.subset_univ _,
    differentiableOn_const 0, fun _ _ ↦ rfl, rfl⟩
  add_mem' := by
    rintro f g ⟨Uf, F, hUf_open, hUf_sub, hFf_diff, hFf_eq, hFf_w₀⟩
      ⟨Ug, G, hUg_open, hUg_sub, hFg_diff, hFg_eq, hFg_w₀⟩
    refine ⟨Uf ∩ Ug, fun z ↦ F z + G z, hUf_open.inter hUg_open,
      Set.subset_inter hUf_sub hUg_sub,
      (hFf_diff.mono Set.inter_subset_left).add (hFg_diff.mono Set.inter_subset_right),
      fun z hz ↦ ?_, by simp [hFf_w₀, hFg_w₀]⟩
    rw [Complex.DiskHardySpace.add_apply, hFf_eq z hz, hFg_eq z hz]
  smul_mem' := by
    rintro c f ⟨U, F, hU_open, hU_sub, hF_diff, hF_eq, hF_w₀⟩
    refine ⟨U, fun z ↦ c * F z, hU_open, hU_sub, hF_diff.const_smul c,
      fun z hz ↦ ?_, by simp [hF_w₀]⟩
    rw [Complex.DiskHardySpace.smul_apply, hF_eq z hz]

/-- Membership characterization of `analyticNhdClosedDiskVanishingAt p w₀` in terms of
complex differentiability on an open neighborhood of `Metric.closedBall (0 : ℂ) 1`. -/
theorem mem_analyticNhdClosedDiskVanishingAt_iff {w₀ : ℂ} {f : Complex.DiskHardySpace p} :
    f ∈ analyticNhdClosedDiskVanishingAt p w₀ ↔
      ∃ (U : Set ℂ) (F : ℂ → ℂ),
        IsOpen U ∧ Metric.closedBall (0 : ℂ) 1 ⊆ U ∧
        DifferentiableOn ℂ F U ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, f z = F z) ∧ F w₀ = 0 :=
  Iff.rfl

/-- Membership characterization of `analyticNhdClosedDiskVanishingAt p w₀` in terms of
`AnalyticOnNhd ℂ F U` on an open neighborhood of `Metric.closedBall (0 : ℂ) 1`. -/
theorem mem_analyticNhdClosedDiskVanishingAt_iff_analyticOnNhd
    {w₀ : ℂ} {f : Complex.DiskHardySpace p} :
    f ∈ analyticNhdClosedDiskVanishingAt p w₀ ↔
      ∃ (U : Set ℂ) (F : ℂ → ℂ),
        IsOpen U ∧ Metric.closedBall (0 : ℂ) 1 ⊆ U ∧
        AnalyticOnNhd ℂ F U ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, f z = F z) ∧ F w₀ = 0 := by
  rw [mem_analyticNhdClosedDiskVanishingAt_iff]
  constructor
  · rintro ⟨U, F, hU_open, hU_sub, hF_diff, hF_eq, hF_w₀⟩
    exact ⟨U, F, hU_open, hU_sub, hF_diff.analyticOnNhd hU_open, hF_eq, hF_w₀⟩
  · rintro ⟨U, F, hU_open, hU_sub, hF_an, hF_eq, hF_w₀⟩
    exact ⟨U, F, hU_open, hU_sub, hF_an.differentiableOn, hF_eq, hF_w₀⟩

/-- For every `n : ℕ` and `w₀ : ℂ`, the polynomial `g_n(z) = w₀ z^n - z^{n+1}` belongs to
`analyticNhdClosedDiskVanishingAt p w₀` (line 588 of `arXiv:2207.05274`). -/
theorem linearCombo_sub_succ_monomial_mem_analyticNhdClosedDiskVanishingAt (w₀ : ℂ) (n : ℕ) :
    w₀ • Complex.DiskHardySpace.monomial p n - Complex.DiskHardySpace.monomial p (n + 1) ∈
      analyticNhdClosedDiskVanishingAt p w₀ := by
  refine ⟨Set.univ, fun z : ℂ ↦ w₀ * z ^ n - z ^ (n + 1), isOpen_univ, Set.subset_univ _,
    ?_, fun z hz ↦ ?_, by ring⟩
  · exact ((differentiable_id.pow n).const_mul w₀).sub (differentiable_id.pow (n + 1))
      |>.differentiableOn
  · rw [Complex.DiskHardySpace.sub_apply, Complex.DiskHardySpace.smul_apply,
      Complex.DiskHardySpace.monomial_apply_of_mem n hz,
      Complex.DiskHardySpace.monomial_apply_of_mem (n + 1) hz]

/-- If `TauCeti.unitDiscAut.unitDiscAutFormula φ w₀ = w₀`, then `compOpOfUnitDiscAut p φ` leaves
`analyticNhdClosedDiskVanishingAt p w₀` invariant (line 576 of `arXiv:2207.05274`). -/
theorem compOpOfUnitDiscAut_mem_analyticNhdClosedDiskVanishingAt
    {φ : TauCeti.unitDiscAut} {w₀ : ℂ}
    (hfix : TauCeti.unitDiscAut.unitDiscAutFormula φ w₀ = w₀)
    {f : Complex.DiskHardySpace p} (hf : f ∈ analyticNhdClosedDiskVanishingAt p w₀) :
    compOpOfUnitDiscAut p φ f ∈ analyticNhdClosedDiskVanishingAt p w₀ := by
  obtain ⟨U, F, hU_open, hU_sub, hF_diff, hF_eq, hF_w₀⟩ := hf
  let V₀ : Set ℂ := {z : ℂ | AnalyticAt ℂ (TauCeti.unitDiscAut.unitDiscAutFormula φ) z}
  have hV₀_open : IsOpen V₀ := isOpen_analyticAt ℂ (TauCeti.unitDiscAut.unitDiscAutFormula φ)
  have hV₀_sub : Metric.closedBall (0 : ℂ) 1 ⊆ V₀ :=
    TauCeti.unitDiscAut.analyticOnNhd_unitDiscAutFormula_closedBall φ
  have hφ_diff_V₀ : DifferentiableOn ℂ (TauCeti.unitDiscAut.unitDiscAutFormula φ) V₀ :=
    fun _ hz ↦ AnalyticAt.differentiableWithinAt hz
  let V : Set ℂ := V₀ ∩ (TauCeti.unitDiscAut.unitDiscAutFormula φ) ⁻¹' U
  have hV_open : IsOpen V := hφ_diff_V₀.continuousOn.isOpen_inter_preimage hV₀_open hU_open
  have hV_sub : Metric.closedBall (0 : ℂ) 1 ⊆ V := fun z hz ↦
    ⟨hV₀_sub hz, hU_sub (TauCeti.unitDiscAut.mapsTo_unitDiscAutFormula_closedBall φ hz)⟩
  refine ⟨V, F ∘ TauCeti.unitDiscAut.unitDiscAutFormula φ, hV_open, hV_sub,
    hF_diff.comp (hφ_diff_V₀.mono Set.inter_subset_left) Set.inter_subset_right,
    fun z hz ↦ ?_, ?_⟩
  · rw [compOpOfUnitDiscAut_apply_of_mem p φ f hz, Function.comp_apply,
      hF_eq _ (TauCeti.unitDiscAut.mapsTo_unitDiscAutFormula_ball φ hz)]
  · rw [Function.comp_apply, hfix, hF_w₀]

end AnalyticSubspace

/-! ### 3. Claim 1: Density of $X_0(w_0)$ in $H^p(\mathbb{D})$ for $1 \le p < \infty$ -/

section Claim1

private lemma boundaryLp_monomial_ae_eq (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) :
    (Complex.DiskHardySpace.boundaryLp p (Complex.DiskHardySpace.monomial p n) :
      AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] fun θ ↦ circleChar θ ^ n := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out
  let gC : C(AddCircle (1 : ℝ), ℂ) := ⟨fun θ ↦ circleChar θ ^ n, continuous_circleChar.pow n⟩
  let gLp : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
    ContinuousMap.toLp (ENNReal.ofReal p) unitCircleMeasure ℂ gC
  have hlim_g : Tendsto
      (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then
        Complex.DiskHardySpace.radialSliceLp p r hr.1 hr.2 (Complex.DiskHardySpace.monomial p n)
      else 0) (𝓝[<] (1 : ℝ)) (𝓝 gLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_lim : Tendsto (fun r : ℝ ↦ |r ^ n - 1|) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ |r ^ n - 1|) :=
        continuous_abs.comp ((continuous_id.pow n).sub continuous_const)
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm_lim
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    rw [dite_eq_left hr]
    let d := Complex.DiskHardySpace.radialSliceLp p r hr.1 hr.2
      (Complex.DiskHardySpace.monomial p n) - gLp
    have hae : (d : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
        fun θ ↦ ((r : ℂ) ^ n - 1) * circleChar θ ^ n := by
      filter_upwards [Lp.coeFn_sub
          (Complex.DiskHardySpace.radialSliceLp p r hr.1 hr.2
            (Complex.DiskHardySpace.monomial p n)) gLp,
        Complex.DiskHardySpace.radialSliceLp_ae_eq r hr.1 hr.2
          (Complex.DiskHardySpace.monomial p n),
        ContinuousMap.coeFn_toLp (p := ENNReal.ofReal p) (𝕜 := ℂ) unitCircleMeasure gC] with
        θ h1 h2 h3
      rw [h1, Pi.sub_apply, h2]
      change _ - (gLp : AddCircle (1 : ℝ) → ℂ) θ = _
      rw [h3]
      have hmem : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          norm_circleChar, mul_one]
        exact hr.2
      rw [Complex.DiskHardySpace.monomial_apply_of_mem n hmem, mul_pow]
      dsimp only [gC, ContinuousMap.coe_mk]
      ring
    have heLp : eLpNorm (d : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal p) unitCircleMeasure ≤
        ENNReal.ofReal |r ^ n - 1| := by
      have hbound : eLpNorm (d : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal p) unitCircleMeasure ≤
          unitCircleMeasure Set.univ ^ (ENNReal.ofReal p).toReal⁻¹ *
            ENNReal.ofReal |r ^ n - 1| :=
        eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable d) (hae.mono fun θ hθ ↦ ?_)
      · simpa only [measure_univ, ENNReal.one_rpow, one_mul] using hbound
      · dsimp only at hθ
        rw [hθ, norm_mul, norm_pow, norm_circleChar, one_pow, mul_one]
        have hcast : ((r : ℂ) ^ n - 1) = (((r ^ n - 1 : ℝ) : ℂ)) := by push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [Lp.norm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
      (ENNReal.toReal_ofReal (abs_nonneg _))
  have huniq : Complex.DiskHardySpace.boundaryLp p (Complex.DiskHardySpace.monomial p n) = gLp :=
    tendsto_nhds_unique (Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp p _) hlim_g
  rw [huniq]
  exact ContinuousMap.coeFn_toLp (p := ENNReal.ofReal p) (𝕜 := ℂ) unitCircleMeasure gC

/-- **Claim 1, Case i** (lines 582–612 of `arXiv:2207.05274`): for `1 < p < ∞` and `‖w₀‖ = 1`,
`analyticNhdClosedDiskVanishingAt p w₀` is dense in `Complex.DiskHardySpace p`. -/
theorem dense_analyticNhdClosedDiskVanishingAt_of_one_lt {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p)
    {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) :
    Dense ((analyticNhdClosedDiskVanishingAt p w₀ : Submodule ℂ (Complex.DiskHardySpace p)) :
      Set (Complex.DiskHardySpace p)) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let X₀ : Submodule ℂ (Complex.DiskHardySpace p) := analyticNhdClosedDiskVanishingAt p w₀
  have hX₀_ann : annihilator (𝕜 := ℂ) (X₀ : Set (Complex.DiskHardySpace p)) = {0} := by
    ext x'
    simp only [mem_annihilator_iff, SetLike.mem_coe, mem_singleton_iff]
    refine ⟨fun hx' ↦ ?_, fun hx' _ _ ↦ by simp [hx']⟩
    -- Embed `H^p(𝔻)` isometrically into `L^p(𝕋)` and extend `x'` via Hahn-Banach
    let ι := Complex.DiskHardySpace.boundaryLp p
    let R : Submodule ℂ (Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) := ι.toLinearMap.range
    let e : Complex.DiskHardySpace p ≃ₗᵢ[ℂ] R :=
      { LinearEquiv.ofInjective ι.toLinearMap ι.injective with
        norm_map' := fun f ↦ ι.norm_map f }
    let y' : StrongDual ℂ R := x'.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    obtain ⟨Λ, hΛ_ext, _⟩ := exists_extension_norm_eq R y'
    have hΛ_apply : ∀ f : Complex.DiskHardySpace p, Λ (ι f) = x' f := by
      intro f
      let r : R := ⟨ι f, ⟨f, rfl⟩⟩
      have her : e.symm r = f := e.symm_apply_apply f
      calc Λ (ι f) = Λ r := rfl
        _ = y' r := hΛ_ext r
        _ = x' (e.symm r) := rfl
        _ = x' f := by rw [her]
    -- Represent `Λ` by `G ∈ L^q(𝕋)` where `1/p + 1/q = 1`
    let q : ℝ := p / (p - 1)
    have hq_gt1 : 1 < q := by
      dsimp only [q]
      rw [one_lt_div (by linarith)]
      linarith
    have hconj_real : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
    have hconj_enn : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
      hconj_real.ennrealOfReal
    have hep_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := ENNReal.one_lt_ofReal.mpr hp1
    have hep_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
    have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨hep_gt1.le⟩
    have _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨(ENNReal.one_lt_ofReal.mpr hq_gt1).le⟩
    let G : Lp ℂ (ENNReal.ofReal q) unitCircleMeasure :=
      (MeasureTheory.Lp.dualEquiv ℂ unitCircleMeasure (ENNReal.ofReal q) (ENNReal.ofReal p)
        hep_gt1 hep_top).symm Λ
    have hG_rep : ∀ f : Complex.DiskHardySpace p,
        x' f = ∫ θ, (G : AddCircle (1 : ℝ) → ℂ) θ * (ι f : AddCircle (1 : ℝ) → ℂ) θ
          ∂unitCircleMeasure := by
      intro f
      rw [← hΛ_apply f,
        ← MeasureTheory.Lp.integral_dualEquiv_symm_mul (p := ENNReal.ofReal q)
          (q := ENNReal.ofReal p) hep_gt1 hep_top Λ (ι f)]
    -- Define `a_n = x'(z^n) = fourierCoeff G (-n)`
    let a : ℕ → ℂ := fun n ↦ x' (Complex.DiskHardySpace.monomial p n)
    have ha_fourier : ∀ n : ℕ,
        a n = fourierCoeff (G : AddCircle (1 : ℝ) → ℂ) (-(n : ℤ)) := by
      intro n
      dsimp only [a]
      rw [hG_rep (Complex.DiskHardySpace.monomial p n), fourierCoeff, unitCircleMeasure_def.symm]
      refine integral_congr_ae ((boundaryLp_monomial_ae_eq p n).mono fun θ hθ ↦ ?_)
      dsimp only at hθ ⊢
      rw [hθ, neg_neg, ← circleChar_pow, smul_eq_mul, mul_comm]
    -- Recurrence `w₀ * a_n - a_{n+1} = 0`, hence `a_n = a_0 * w₀^n`
    have ha_rec : ∀ n : ℕ, a (n + 1) = w₀ * a n := by
      intro n
      have h0 : x' (w₀ • Complex.DiskHardySpace.monomial p n -
          Complex.DiskHardySpace.monomial p (n + 1)) = 0 :=
        hx' _ (linearCombo_sub_succ_monomial_mem_analyticNhdClosedDiskVanishingAt p w₀ n)
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
      exact h0.symm
    have ha_pow : ∀ n : ℕ, a n = a 0 * w₀ ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [ha_rec n, ih, pow_succ]; ring
    -- Choose `1 < q₁ ≤ 2` with `q₁ ≤ q`, apply Hausdorff-Young, deduce `a_0 = 0`
    let q₁ : ℝ := min q 2
    have hq₁_gt1 : 1 < q₁ := lt_min hq_gt1 (by norm_num)
    have hq₁_le2 : q₁ ≤ 2 := min_le_right _ _
    have hq₁_leq : q₁ ≤ q := min_le_left _ _
    let _ : Fact (1 ≤ q₁) := ⟨hq₁_gt1.le⟩
    have hG_memLp : MemLp (G : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal q₁) unitCircleMeasure :=
      (Lp.memLp G).mono_exponent (ENNReal.ofReal_le_ofReal hq₁_leq)
    let G₁ : Lp ℂ (ENNReal.ofReal q₁) unitCircleMeasure :=
      hG_memLp.toLp (G : AddCircle (1 : ℝ) → ℂ)
    have hhy : Memℓp (fourierCoeff (T := 1) (G₁ : AddCircle (1 : ℝ) → ℂ))
        (ENNReal.ofReal q₁).conjExponent :=
      AddCircle.memℓp_fourierCoeff_lp hq₁_gt1.le hq₁_le2 G₁
    have hfourier_eq : ∀ k : ℤ,
        fourierCoeff (T := 1) (G₁ : AddCircle (1 : ℝ) → ℂ) k =
          fourierCoeff (T := 1) (G : AddCircle (1 : ℝ) → ℂ) k := by
      intro k
      simp only [fourierCoeff]
      refine integral_congr_ae ((hG_memLp.coeFn_toLp).mono fun θ hθ ↦ ?_)
      dsimp only at hθ ⊢
      rw [hθ]
    let p₁ : ℝ := q₁ / (q₁ - 1)
    have hp₁_gt1 : 1 < p₁ := by
      dsimp only [p₁]
      rw [one_lt_div (by linarith)]
      linarith
    have hp₁_pos : 0 < p₁ := zero_lt_one.trans hp₁_gt1
    have hconj₁_enn : (ENNReal.ofReal q₁).HolderConjugate (ENNReal.ofReal p₁) :=
      (Real.HolderConjugate.conjExponent hq₁_gt1).ennrealOfReal
    have hp₁_conj : (ENNReal.ofReal q₁).conjExponent = ENNReal.ofReal p₁ :=
      ENNReal.HolderConjugate.conjExponent_eq
    rw [hp₁_conj] at hhy
    have hsumZ :
        Summable (fun k : ℤ ↦ ‖fourierCoeff (T := 1) (G : AddCircle (1 : ℝ) → ℂ) k‖ ^ p₁) := by
      have h := hhy.summable (p := ENNReal.ofReal p₁)
        (by simpa [ENNReal.toReal_ofReal hp₁_pos.le] using hp₁_pos)
      simpa only [ENNReal.toReal_ofReal hp₁_pos.le, hfourier_eq] using h
    have hsumN : Summable (fun n : ℕ ↦ ‖a n‖ ^ p₁) := by
      have hinj : Function.Injective (fun n : ℕ ↦ -(n : ℤ)) :=
        fun _ _ h ↦ Int.ofNat.inj (neg_inj.mp h)
      refine (hsumZ.comp_injective hinj).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← ha_fourier n]
    have hconst_sum : Summable (fun _ : ℕ ↦ ‖a 0‖ ^ p₁) := by
      refine hsumN.congr fun n ↦ ?_
      rw [ha_pow n, norm_mul, norm_pow, hw₀, one_pow, mul_one]
    have ha0_rpow : ‖a 0‖ ^ p₁ = 0 := (summable_const_iff (a := ‖a 0‖ ^ p₁)).mp hconst_sum
    have ha0 : a 0 = 0 :=
      norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp₁_pos.ne').mp ha0_rpow)
    have ha_zero : ∀ n : ℕ, x' (Complex.DiskHardySpace.monomial p n) = 0 := fun n ↦ by
      change a n = 0
      rw [ha_pow n, ha0, zero_mul]
    -- By Proposition 2.8, polynomials are dense in `H^p(𝔻)`, so `x' = 0`
    have hvanish_poly : ∀ f ∈ (Submodule.span ℂ
        (Set.range (Complex.DiskHardySpace.monomial p)) :
          Submodule ℂ (Complex.DiskHardySpace p)), x' f = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem _ h => rcases h with ⟨n, rfl⟩; exact ha_zero n
      | zero => exact map_zero x'
      | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
      | smul c u _ hu => rw [map_smul, hu, smul_eq_mul, mul_zero]
    ext f
    obtain ⟨u, hu_mem, hu_lim⟩ :=
      mem_closure_iff_seq_limit.mp (dense_polynomials_diskHardySpace p f)
    have hu_eval : Tendsto (fun k : ℕ ↦ x' (u k)) atTop (𝓝 (x' f)) :=
      (x'.continuous.tendsto f).comp hu_lim
    have hu_zero : (fun k : ℕ ↦ x' (u k)) = fun _ : ℕ ↦ 0 :=
      funext fun k ↦ hvanish_poly (u k) (hu_mem k)
    rw [hu_zero] at hu_eval
    exact tendsto_nhds_unique hu_eval tendsto_const_nhds
  -- Pass to the norm-closure `M = X₀.topologicalClosure` via Propositions 2.2, 2.3, and 2.6
  let M : Submodule ℂ (Complex.DiskHardySpace p) := X₀.topologicalClosure
  have hM_ann : annihilator (𝕜 := ℂ) (M : Set (Complex.DiskHardySpace p)) = {0} := by
    ext x'
    simp only [mem_annihilator_iff, SetLike.mem_coe, mem_singleton_iff]
    refine ⟨fun hx' ↦ ?_, fun hx' _ _ ↦ by simp [hx']⟩
    have hx'_X₀ : x' ∈ annihilator (𝕜 := ℂ) (X₀ : Set (Complex.DiskHardySpace p)) :=
      fun x hx ↦ hx' x (Submodule.le_topologicalClosure X₀ hx)
    rw [hX₀_ann, mem_singleton_iff] at hx'_X₀
    exact hx'_X₀
  have hM_dense : Dense (M : Set (Complex.DiskHardySpace p)) :=
    dense_of_isClosed_of_annihilator_eq_singleton_zero_via_reflexive
      (reflexive_banach_diskHardySpace hp1) M (Submodule.isClosed_topologicalClosure _) hM_ann
  rw [dense_iff_closure_eq]
  have hcl : closure (M : Set (Complex.DiskHardySpace p)) = Set.univ :=
    dense_iff_closure_eq.mp hM_dense
  rwa [Submodule.topologicalClosure_coe, closure_closure] at hcl

private lemma radialMean_one_le_sqrt_radialMean_two {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Complex.DiskHardySpace.radialMean 1 g r ≤
      (Complex.DiskHardySpace.radialMean 2 g r) ^ (1 / 2 : ℝ) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let slice : AddCircle (1 : ℝ) → ℂ := fun θ ↦ g ((r : ℂ) * circleChar θ)
  have hmem : ∀ θ : AddCircle (1 : ℝ), (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
    intro θ
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      norm_circleChar, mul_one]
    exact hr.2
  have hcont : Continuous slice :=
    hg.comp_continuous (continuous_const.mul continuous_circleChar) hmem
  have hint : Integrable slice unitCircleMeasure :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 :
      Integrable (fun θ : AddCircle (1 : ℝ) ↦ ‖slice θ‖ ^ (2 : ℝ)) unitCircleMeasure :=
    (hcont.norm.rpow_const fun _ ↦ Or.inr (by norm_num)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heLp : eLpNorm slice 1 unitCircleMeasure ≤ eLpNorm slice 2 unitCircleMeasure :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h1_eq : eLpNorm slice 1 unitCircleMeasure =
      ENNReal.ofReal (Complex.DiskHardySpace.radialMean 1 g r) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint]
    congr 1
    simp only [Complex.DiskHardySpace.radialMean_def, Real.rpow_one, slice]
  have h2_eq : eLpNorm slice 2 unitCircleMeasure =
      ENNReal.ofReal ((Complex.DiskHardySpace.radialMean 2 g r) ^ (1 / 2 : ℝ)) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hcont.aestronglyMeasurable,
      eLpNorm', ENNReal.toReal_ofNat, Complex.DiskHardySpace.radialMean_def]
    have hlint : ∫⁻ θ, ‖slice θ‖ₑ ^ (2 : ℝ) ∂unitCircleMeasure =
        ENNReal.ofReal (∫ θ, ‖slice θ‖ ^ (2 : ℝ) ∂unitCircleMeasure) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint2
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact lintegral_congr fun θ ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [hlint, ← ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by norm_num)]
  rw [h1_eq, h2_eq, ENNReal.ofReal_le_ofReal_iff
    (Real.rpow_nonneg (Complex.DiskHardySpace.radialMean_nonneg 2 g r) _)] at heLp
  exact heLp

private lemma norm_diskHardySpace_one_le_two
    {u₁ : Complex.DiskHardySpace 1} {u₂ : Complex.DiskHardySpace 2}
    (hu : ∀ z ∈ Metric.ball (0 : ℂ) 1, u₁ z = u₂ z) :
    ‖u₁‖ ≤ ‖u₂‖ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let _ : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  refine Complex.DiskHardySpace.norm_le_of_forall_radialMean_le u₁ (norm_nonneg u₂) fun r hr ↦ ?_
  rw [Real.rpow_one]
  have hmean_eq : Complex.DiskHardySpace.radialMean 1 u₁ r =
      Complex.DiskHardySpace.radialMean 1 (⇑u₂) r := by
    simp only [Complex.DiskHardySpace.radialMean_def, Real.rpow_one]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    have hmem : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        norm_circleChar, mul_one]
      exact hr.2
    rw [hu ((r : ℂ) * circleChar θ) hmem]
  rw [hmean_eq]
  refine (radialMean_one_le_sqrt_radialMean_two u₂.continuousOn hr).trans ?_
  have hle2 : Complex.DiskHardySpace.radialMean 2 u₂ r ≤ ‖u₂‖ ^ (2 : ℝ) :=
    Complex.DiskHardySpace.radialMean_le_norm_rpow u₂ hr
  calc (Complex.DiskHardySpace.radialMean 2 (⇑u₂) r) ^ (1 / 2 : ℝ)
      ≤ (‖u₂‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Complex.DiskHardySpace.radialMean_nonneg 2 (⇑u₂) r) hle2 (by norm_num)
    _ = ‖u₂‖ := by
        rw [← Real.rpow_mul (norm_nonneg u₂), mul_one_div_cancel (by norm_num), Real.rpow_one]

/-- **Claim 1** (lines 578–613 of `arXiv:2207.05274`): for every `1 ≤ p < ∞` and every
`w₀ : ℂ` with `‖w₀‖ = 1`, the subspace `analyticNhdClosedDiskVanishingAt p w₀` of functions
analytic on a neighborhood of `Metric.closedBall (0 : ℂ) 1` and vanishing at `w₀` is dense in
`Complex.DiskHardySpace p`. -/
theorem dense_analyticNhdClosedDiskVanishingAt (p : ℝ) [Fact (1 ≤ p)]
    {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) :
    Dense ((analyticNhdClosedDiskVanishingAt p w₀ : Submodule ℂ (Complex.DiskHardySpace p)) :
      Set (Complex.DiskHardySpace p)) := by
  rcases eq_or_lt_of_le (Fact.out : (1 : ℝ) ≤ p) with rfl | hp1
  · -- Case ii: `p = 1`, approximate by polynomials (Prop 2.8) and apply Case i for `p = 2`
    rw [Metric.dense_iff]
    intro f ε hε
    obtain ⟨h, hfh, hh_span⟩ :=
      Metric.dense_iff.mp (dense_polynomials_diskHardySpace 1) f (ε / 2) (half_pos hε)
    -- Lift polynomial `h ∈ span {monomial 1 n}` to `h₂ ∈ span {monomial 2 n} ⊆ H^2(𝔻)`
    have hex_h2 : ∀ u ∈ (Submodule.span ℂ
        (Set.range (Complex.DiskHardySpace.monomial 1)) :
          Submodule ℂ (Complex.DiskHardySpace 1)),
        ∃ u₂ : Complex.DiskHardySpace 2, ∀ z ∈ Metric.ball (0 : ℂ) 1, u z = u₂ z := by
      clear hfh hh_span
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ hx =>
          rcases hx with ⟨n, rfl⟩
          exact ⟨Complex.DiskHardySpace.monomial 2 n, fun z hz ↦ by
            rw [Complex.DiskHardySpace.monomial_apply_of_mem n hz,
              Complex.DiskHardySpace.monomial_apply_of_mem n hz]⟩
      | zero => exact ⟨0, fun _ _ ↦ rfl⟩
      | add u v _ _ hu hv =>
          obtain ⟨u₂, hu₂⟩ := hu
          obtain ⟨v₂, hv₂⟩ := hv
          exact ⟨u₂ + v₂, fun z hz ↦ by
            rw [Complex.DiskHardySpace.add_apply, Complex.DiskHardySpace.add_apply,
              hu₂ z hz, hv₂ z hz]⟩
      | smul c u _ hu =>
          obtain ⟨u₂, hu₂⟩ := hu
          exact ⟨c • u₂, fun z hz ↦ by
            rw [Complex.DiskHardySpace.smul_apply, Complex.DiskHardySpace.smul_apply, hu₂ z hz]⟩
    obtain ⟨h₂, hh_eq⟩ := hex_h2 h hh_span
    obtain ⟨g₂, hg₂_dist, hg₂_mem⟩ := Metric.dense_iff.mp
      (dense_analyticNhdClosedDiskVanishingAt_of_one_lt (by norm_num : (1 : ℝ) < 2) hw₀)
      h₂ (ε / 2) (half_pos hε)
    -- Restrict `g₂ ∈ X_0(w₀) ⊆ H^2(𝔻)` to `g₁ ∈ X_0(w₀) ⊆ H^1(𝔻)`
    have hg₁_hb : Complex.DiskHardySpace.SatisfiesHardyBound 1 (⇑g₂) := by
      rw [Complex.DiskHardySpace.satisfiesHardyBound_iff]
      refine ⟨‖g₂‖ ^ (2 : ℝ) + 1, fun r hr ↦ ?_⟩
      have hle2 : Complex.DiskHardySpace.radialMean 2 g₂ r ≤ ‖g₂‖ ^ (2 : ℝ) :=
        Complex.DiskHardySpace.radialMean_le_norm_rpow g₂ hr
      have hsqrt : (Complex.DiskHardySpace.radialMean 2 (⇑g₂) r) ^ (1 / 2 : ℝ) ≤ ‖g₂‖ := by
        calc (Complex.DiskHardySpace.radialMean 2 (⇑g₂) r) ^ (1 / 2 : ℝ)
            ≤ (‖g₂‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Complex.DiskHardySpace.radialMean_nonneg 2 (⇑g₂) r)
                hle2 (by norm_num)
          _ = ‖g₂‖ := by
              rw [← Real.rpow_mul (norm_nonneg g₂), mul_one_div_cancel (by norm_num),
                Real.rpow_one]
      have hquad : ‖g₂‖ ≤ ‖g₂‖ ^ (2 : ℝ) + 1 := by
        have hsq : ‖g₂‖ ^ (2 : ℝ) = ‖g₂‖ ^ (2 : ℕ) := Real.rpow_two ‖g₂‖
        rw [hsq]
        nlinarith [sq_nonneg (‖g₂‖ - 1)]
      exact ((radialMean_one_le_sqrt_radialMean_two g₂.continuousOn hr).trans hsqrt).trans hquad
    let g₁ : Complex.DiskHardySpace 1 :=
      Complex.DiskHardySpace.mkOfDifferentiableOn (⇑g₂) g₂.differentiableOn hg₁_hb
    obtain ⟨U, F, hU_open, hU_sub, hF_diff, hF_eq, hF_w₀⟩ := hg₂_mem
    have hg₁_mem : g₁ ∈ analyticNhdClosedDiskVanishingAt 1 w₀ :=
      ⟨U, F, hU_open, hU_sub, hF_diff, fun z hz ↦ by
        rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, hF_eq z hz], hF_w₀⟩
    have hg_diff_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, (g₁ - h) z = (g₂ - h₂) z := by
      intro z hz
      rw [Complex.DiskHardySpace.sub_apply, Complex.DiskHardySpace.sub_apply,
        Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, hh_eq z hz]
    have hg₁h_lt : dist g₁ h < ε / 2 := by
      rw [Metric.mem_ball, dist_eq_norm] at hg₂_dist
      rw [dist_eq_norm]
      exact (norm_diskHardySpace_one_le_two hg_diff_eq).trans_lt hg₂_dist
    have hfh_lt : dist f h < ε / 2 := by
      rw [Metric.mem_ball, dist_comm] at hfh
      exact hfh
    refine ⟨g₁, ?_, hg₁_mem⟩
    rw [Metric.mem_ball]
    calc dist g₁ f ≤ dist g₁ h + dist h f := dist_triangle g₁ h f
      _ = dist g₁ h + dist f h := by rw [dist_comm h f]
      _ < ε / 2 + ε / 2 := add_lt_add hg₁h_lt hfh_lt
      _ = ε := add_halves ε
  · exact dense_analyticNhdClosedDiskVanishingAt_of_one_lt hp1 hw₀

end Claim1

end Papers.arxiv_2207_05274
