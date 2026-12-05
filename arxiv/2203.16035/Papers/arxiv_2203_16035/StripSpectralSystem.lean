module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Zhao, Eric Chung, "Constraint energy
   minimizing generalized multiscale finite element method for convection diffusion equation",
   arXiv:2203.16035, https://arxiv.org/abs/2203.16035. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16035.StripMeshSystem

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Scale-Parametrized Spectral System on the Four-Strip Partition

Constructs the `LocalSpectralSystem` family `stripScaledSystem t ht` (`t > 0`) on the `4 × 1`
coarse strip partition `stripMesh` of `Ω = (0, 1)²`, with `1` local eigenfunction per strip
scaled by `t > 0` and identical `rightInverseConst` and `decayFactor` across all `t > 0`.

## Main declarations

* `Papers.arxiv_2203_16035.stripPDE`: PDE instance on `(0, 1)²`.
* `Papers.arxiv_2203_16035.stripG`: `4 × 1` strip `CoarseMeshHierarchy` (`H = 1/4`).
* `Papers.arxiv_2203_16035.stripScaledSystem`: `LocalSpectralSystem stripPDE stripG` with
  eigenfunctions scaled by `t > 0`.
-/

public section
noncomputable section
namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace Topology

section StripSystemSetup

/-- PDE instance on `Ω = (0, 1)²` with `κ = 1`, `β = e₀`, `C_P = 1`. -/
@[expose] def stripPDE : ConvectionDiffusionPDE where
  Omega := unitSquare
  kappa := fun _ ↦ 1
  beta := fun _ ↦ unitE0
  kappa0 := 1
  kappa1 := 1
  beta0 := 1
  beta1 := 1
  poincareConst := 1
  hkappa_meas := aestronglyMeasurable_const
  hkappa0 := le_rfl
  hkappa_bounds := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  hbeta_meas := aestronglyMeasurable_const
  hbeta0 := le_rfl
  hbeta_bounds := fun _ _ ↦ ⟨norm_unitE0.ge, norm_unitE0.le⟩
  hbeta_div_free := unitE0_div_free
  hpoincare_pos := zero_lt_one
  hpoincare := unitSquare_poincare

/-- `4 × 1` coarse strip hierarchy on `stripPDE`. -/
@[expose] def stripG : CoarseMeshHierarchy stripPDE where
  numCoarse := 4
  meshSize := 1 / 4
  hmeshSize := by norm_num
  cell := stripCell
  hcell_le := stripCell_le_unitSquare
  hcell_disjoint := stripCell_disjoint
  hcell_cover := stripCell_cover
  oversample := stripOv
  oversampleCells := stripOvCells
  hoversample_zero := stripOv_zero
  hoversample_mono := @stripOv_mono
  hoversample_le := stripOv_le_unitSquare
  hoversample_union := stripOv_union
  overlapConst := 4
  hoverlap_pos := by norm_num
  hoverlap_card := fun k m ↦ by
    have hc : ((Finset.univ.filter fun i : Fin 4 ↦ m ∈ stripOvCells i (k + 1)).card : ℝ) ≤ 4 :=
      mod_cast (Finset.card_filter_le Finset.univ _).trans (by simp)
    have hk : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    linarith
  cutoffGradConst := stripCutoffMaxBound
  hcutoffGrad_pos := stripCutoffMaxBound_pos
  cutoff := stripCutoffRaw
  hcutoff_smooth := stripCutoff_smooth
  hcutoff_bounds := stripCutoff_bounds
  hcutoff_one := stripCutoff_one
  hcutoff_zero := stripCutoff_zero
  hcutoff_grad := stripCutoff_grad

private def stripCenter (r : Fin 4) : Domain2D :=
  pairEquiv2D (stripLeft r + 1 / 8, 1 / 2)

private lemma closedBall_stripCenter_subset (r : Fin 4) :
    Metric.closedBall (stripCenter r) (1 / 16) ⊆ (stripCell r : Set Domain2D) := by
  intro x hx
  have h0 : |x 0 - stripCenter r 0| ≤ 1 / 16 :=
    (PiLp.dist_apply_le x (stripCenter r) 0).trans (Metric.mem_closedBall.mp hx)
  have h1 : |x 1 - stripCenter r 1| ≤ 1 / 16 :=
    (PiLp.dist_apply_le x (stripCenter r) 1).trans (Metric.mem_closedBall.mp hx)
  rw [abs_le] at h0 h1
  have hc0 : stripCenter r 0 = stripLeft r + 1 / 8 := pairEquiv2D_apply_zero _
  have hc1 : stripCenter r 1 = 1 / 2 := pairEquiv2D_apply_one _
  have hsr : stripRight r = stripLeft r + 1 / 4 := by
    rw [stripRight_def, stripLeft_def]; ring
  rw [hc0] at h0; rw [hc1] at h1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma stripBubble_exists (r : Fin 4) :
    ∃ B : Domain2D → ℝ, ∃ M : ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) B ∧
      range B ⊆ Icc 0 1 ∧
      Metric.closedBall (stripCenter r) (1 / 16) ⊆ interior (B ⁻¹' {1}) ∧
      HasCompactSupport B ∧
      tsupport B ⊆ (stripCell r : Set Domain2D) ∧
      0 ≤ M ∧ (∀ x, |B x| ≤ M) ∧ ∀ x, ‖_root_.gradient B x‖ ≤ M :=
  (isCompact_closedBall (stripCenter r) (1 / 16)).exists_contDiff_cutoff_with_bounds
    (stripCell r).isOpen (closedBall_stripCenter_subset r)

private def stripBubble (r : Fin 4) : Domain2D → ℝ := (stripBubble_exists r).choose
private def stripBubbleBound (r : Fin 4) : ℝ := (stripBubble_exists r).choose_spec.choose

private def stripBubbleMaxBound : ℝ :=
  max 1 (stripBubbleBound 0 + stripBubbleBound 1 + stripBubbleBound 2 + stripBubbleBound 3)

private lemma stripBubbleBound_le (r : Fin 4) : stripBubbleBound r ≤ stripBubbleMaxBound := by
  have hnn : ∀ s : Fin 4, 0 ≤ stripBubbleBound s := fun s ↦
    (stripBubble_exists s).choose_spec.choose_spec.2.2.2.2.2.1
  fin_cases r <;> dsimp [stripBubbleMaxBound] <;>
    exact (by linarith [hnn 0, hnn 1, hnn 2, hnn 3] :
      stripBubbleBound _ ≤ stripBubbleBound 0 + stripBubbleBound 1 +
        stripBubbleBound 2 + stripBubbleBound 3).trans (le_max_right _ _)

private lemma stripMidCutoff_exists :
    ∃ f : ℝ → ℝ, ∃ M : ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧
      range f ⊆ Icc 0 1 ∧
      Icc (1 / 4 : ℝ) (3 / 4) ⊆ interior (f ⁻¹' {1}) ∧
      HasCompactSupport f ∧
      tsupport f ⊆ Ioo (1 / 8 : ℝ) (7 / 8) ∧
      0 ≤ M ∧ (∀ t, |f t| ≤ M) ∧ ∀ t, ‖_root_.gradient f t‖ ≤ M :=
  isCompact_Icc.exists_contDiff_cutoff_with_bounds isOpen_Ioo
    (fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)

private def stripMidCutoff : ℝ → ℝ := stripMidCutoff_exists.choose

/-- Smooth `x₀`-profile of the local eigenfunction on strip `r`. -/
def stripModeX (r : Fin 4) (t : ℝ) : ℝ :=
  match r with
  | 0 => Real.sin (2 * Real.pi * t)
  | 1 => stripMidCutoff t
  | 2 => stripMidCutoff t
  | 3 => Real.sin (2 * Real.pi * (1 - t))

lemma stripModeX_contDiff (r : Fin 4) : ContDiff ℝ (↑(⊤ : ℕ∞)) (stripModeX r) := by
  fin_cases r
  · exact (Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul contDiff_id)
  · exact stripMidCutoff_exists.choose_spec.choose_spec.1
  · exact stripMidCutoff_exists.choose_spec.choose_spec.1
  · exact (Real.contDiff_sin.of_le le_top).comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))

private lemma stripModeX_zero_left (r : Fin 4) : stripModeX r 0 = 0 := by
  fin_cases r
  · simp [stripModeX]
  · exact image_eq_zero_of_notMem_tsupport fun ht ↦ by
      have := stripMidCutoff_exists.choose_spec.choose_spec.2.2.2.2.1 ht; linarith [this.1]
  · exact image_eq_zero_of_notMem_tsupport fun ht ↦ by
      have := stripMidCutoff_exists.choose_spec.choose_spec.2.2.2.2.1 ht; linarith [this.1]
  · simp [stripModeX]

private lemma stripModeX_zero_right (r : Fin 4) : stripModeX r 1 = 0 := by
  fin_cases r
  · simp [stripModeX]
  · exact image_eq_zero_of_notMem_tsupport fun ht ↦ by
      have := stripMidCutoff_exists.choose_spec.choose_spec.2.2.2.2.1 ht; linarith [this.2]
  · exact image_eq_zero_of_notMem_tsupport fun ht ↦ by
      have := stripMidCutoff_exists.choose_spec.choose_spec.2.2.2.2.1 ht; linarith [this.2]
  · simp [stripModeX]

/-- Ideal `x₀`-profile on `Icc (stripLeft r) (stripRight r)`: `1` on strips `1, 2`. -/
@[expose] def stripModeXIdeal (r : Fin 4) (t : ℝ) : ℝ :=
  match r with
  | 0 => Real.sin (2 * Real.pi * t)
  | 1 => 1
  | 2 => 1
  | 3 => Real.sin (2 * Real.pi * (1 - t))

lemma stripModeXIdeal_def (r : Fin 4) (t : ℝ) :
    stripModeXIdeal r t = match r with
      | 0 => Real.sin (2 * Real.pi * t)
      | 1 => 1
      | 2 => 1
      | 3 => Real.sin (2 * Real.pi * (1 - t)) := rfl

lemma stripModeX_nhds_eq_ideal (r : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (stripLeft r) (stripRight r)) :
    stripModeX r =ᶠ[𝓝 t] stripModeXIdeal r := by
  fin_cases r
  · exact Filter.EventuallyEq.rfl
  · exact Filter.eventuallyEq_of_mem
      (isOpen_interior.mem_nhds (stripMidCutoff_exists.choose_spec.choose_spec.2.2.1
        ⟨by rw [stripLeft_def] at ht; linarith [ht.1],
         by rw [stripRight_def] at ht; linarith [ht.2]⟩))
      fun _ hs ↦ interior_subset hs
  · exact Filter.eventuallyEq_of_mem
      (isOpen_interior.mem_nhds (stripMidCutoff_exists.choose_spec.choose_spec.2.2.1
        ⟨by rw [stripLeft_def] at ht; linarith [ht.1],
         by rw [stripRight_def] at ht; linarith [ht.2]⟩))
      fun _ hs ↦ interior_subset hs
  · exact Filter.EventuallyEq.rfl

/-- Concrete scalar formula for `stripPhiFun r x` on `Domain2D`. -/
@[expose] def stripPhiFun (r : Fin 4) (x : Domain2D) : ℝ :=
  stripModeX r (x 0) * Real.sin (Real.pi * x 1)

lemma stripPhiFun_contDiff (r : Fin 4) : ContDiff ℝ (↑(⊤ : ℕ∞)) (stripPhiFun r) := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := (↑(⊤ : ℕ∞)))
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := (↑(⊤ : ℕ∞)))
  exact ((stripModeX_contDiff r).comp h0).mul
    ((Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul h1))

private lemma stripPhiRaw_exists (r : Fin 4) :
    ∃ u : TauCeti.W1p volume unitSquare 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict unitSquare] stripPhiFun r ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict unitSquare] _root_.gradient (stripPhiFun r) :=
  TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := unitSquare) (p := 2)
    isOpen_univ ((stripPhiFun_contDiff r).of_le (by simp)).contDiffOn
    isCompact_unitSquareClosure unitSquare_subset_unitSquareClosure (Set.subset_univ _)

private def stripPhiH10 (r : Fin 4) : H10 unitSquare :=
  ⟨(stripPhiRaw_exists r).choose, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp)
    (isCompact_closedBall (0 : Domain2D) 2 |>.isBounded.subset
      (unitSquare_subset_unitSquareClosure.trans unitSquareClosure_subset_closedBall))
    (stripPhiFun_contDiff r).continuous.continuousOn
    (fun x hx ↦ by
      have hcl : x ∈ unitSquareClosure :=
        closure_minimal unitSquare_subset_unitSquareClosure
          (isCompact_unitSquareClosure.isClosed) hx.1
      rw [mem_unitSquareClosure_iff] at hcl
      have hno : x ∉ (unitSquare : Set Domain2D) :=
        fun h ↦ hx.2 (mem_interior_iff_mem_nhds.mpr (unitSquare.isOpen.mem_nhds h))
      have hcase : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 := by
        by_contra hnot; push Not at hnot
        exact hno ((mem_unitSquare_iff x).mpr ⟨lt_of_le_of_ne hcl.1 (Ne.symm hnot.1),
          lt_of_le_of_ne hcl.2.1 hnot.2.1, lt_of_le_of_ne hcl.2.2.1 (Ne.symm hnot.2.2.1),
          lt_of_le_of_ne hcl.2.2.2 hnot.2.2.2⟩)
      rcases hcase with h | h | h | h <;>
        simp [stripPhiFun, h, stripModeX_zero_left, stripModeX_zero_right])
    (stripPhiRaw_exists r).choose_spec.1⟩

/-- Local restriction `φ_r ∈ H¹(stripCell r)` for strip `r`. -/
def stripRes (r : Fin 4) : TauCeti.W1p volume (stripCell r) 2 :=
  TauCeti.W1p.restrictL (mu := volume) (p := 2) (stripCell_le_unitSquare r)
    (stripPhiH10 r : TauCeti.W1p volume unitSquare 2)

lemma stripRes_value_ae (r : Fin 4) :
    TauCeti.W1p.value (stripRes r) =ᵐ[volume.restrict (stripCell r)] stripPhiFun r :=
  (TauCeti.W1p.value_restrictL_ae (stripCell_le_unitSquare r) _).trans
    (ae_restrict_of_ae_restrict_of_subset (stripCell_le_unitSquare r)
      (stripPhiRaw_exists r).choose_spec.1)

private lemma stripRes_grad_ae (r : Fin 4) :
    TauCeti.W1p.gradient (stripRes r) =ᵐ[volume.restrict (stripCell r)]
      _root_.gradient (stripPhiFun r) :=
  (TauCeti.W1p.gradient_restrictL_ae (stripCell_le_unitSquare r) _).trans
    (ae_restrict_of_ae_restrict_of_subset (stripCell_le_unitSquare r)
      (stripPhiRaw_exists r).choose_spec.2)

private def stripEig (r : Fin 4) : ℝ :=
  match r with
  | 0 => 5 * Real.pi ^ 2 / 16
  | 1 => Real.pi ^ 2 / 16
  | 2 => Real.pi ^ 2 / 16
  | 3 => 5 * Real.pi ^ 2 / 16

lemma stripPhiFun_eq_ideal_on_Icc (r : Fin 4) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (stripLeft r) (stripRight r)) (y : ℝ) :
    stripPhiFun r (pairEquiv2D (x₀, y)) = stripModeXIdeal r x₀ * Real.sin (Real.pi * y) := by
  simp only [stripPhiFun, pairEquiv2D_apply_zero, pairEquiv2D_apply_one,
    (stripModeX_nhds_eq_ideal r hx₀).eq_of_nhds]

private lemma stripPhiFun_grad_on_Icc (r : Fin 4) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (stripLeft r) (stripRight r)) (y : ℝ) :
    let d0 : ℝ → ℝ := match r with
      | 0 => fun t ↦ 2 * Real.pi * Real.cos (2 * Real.pi * t)
      | 1 => fun _ ↦ 0
      | 2 => fun _ ↦ 0
      | 3 => fun t ↦ -(2 * Real.pi * Real.cos (2 * Real.pi * (1 - t)))
    _root_.gradient (stripPhiFun r) (pairEquiv2D (x₀, y)) 0 = d0 x₀ * Real.sin (Real.pi * y) ∧
    _root_.gradient (stripPhiFun r) (pairEquiv2D (x₀, y)) 1 =
      stripModeXIdeal r x₀ * (Real.pi * Real.cos (Real.pi * y)) := by
  intro d0
  have h0d : HasDerivAt (stripModeXIdeal r) (d0 x₀) x₀ := by
    fin_cases r <;> dsimp [stripModeXIdeal, d0]
    · exact ((Real.hasDerivAt_sin (2 * Real.pi * x₀)).comp x₀
        ((hasDerivAt_id x₀).const_mul (2 * Real.pi))).congr_deriv (by ring)
    · exact hasDerivAt_const x₀ (1 : ℝ)
    · exact hasDerivAt_const x₀ (1 : ℝ)
    · have hs : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * (1 - t)) (-(2 * Real.pi)) x₀ :=
        ((hasDerivAt_const x₀ (1 : ℝ)).sub (hasDerivAt_id x₀)).const_mul (2 * Real.pi)
          |>.congr_deriv (by ring)
      exact ((Real.hasDerivAt_sin (2 * Real.pi * (1 - x₀))).comp x₀ hs).congr_deriv
        (show Real.cos (2 * Real.pi * (1 - x₀)) * -(2 * Real.pi) =
          -(2 * Real.pi * Real.cos (2 * Real.pi * (1 - x₀))) by ring)
  have h0d' : HasDerivAt (stripModeX r) (d0 x₀) x₀ :=
    h0d.congr_of_eventuallyEq (stripModeX_nhds_eq_ideal r hx₀)
  have h1d : HasDerivAt (fun z : ℝ ↦ Real.sin (Real.pi * z))
      (Real.pi * Real.cos (Real.pi * y)) y :=
    ((Real.hasDerivAt_sin (Real.pi * y)).comp y
      ((hasDerivAt_id y).const_mul Real.pi)).congr_deriv (by ring)
  have hc0 := hasDerivAt_coord0 ((stripPhiFun_contDiff r).of_le (by simp)) y x₀
  have hc1 := hasDerivAt_coord1 ((stripPhiFun_contDiff r).of_le (by simp)) x₀ y
  have he0 : (fun t ↦ stripPhiFun r (pairEquiv2D (t, y))) =
      fun t ↦ stripModeX r t * Real.sin (Real.pi * y) := funext fun t ↦ by
    simp [stripPhiFun, pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
  have he1 : (fun t ↦ stripPhiFun r (pairEquiv2D (x₀, t))) =
      fun t ↦ stripModeX r x₀ * Real.sin (Real.pi * t) := funext fun t ↦ by
    simp [stripPhiFun, pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
  rw [he0] at hc0; rw [he1] at hc1
  exact ⟨hc0.unique (h0d'.mul_const _),
    (hc1.unique (h1d.const_mul _)).trans (by rw [(stripModeX_nhds_eq_ideal r hx₀).eq_of_nhds])⟩

private lemma strip_eigen_test_eq_coord0 (r : Fin 4) (ψ : 𝓓(unitSquare, ℝ)) :
    let α0 : ℝ := match r with | 0 => 4 * Real.pi ^ 2 | 1 => 0 | 2 => 0 | 3 => 4 * Real.pi ^ 2
    (∫ x in (stripCell r : Set Domain2D),
      _root_.gradient (stripPhiFun r) x 0 * _root_.gradient (ψ : Domain2D → ℝ) x 0) =
      α0 * ∫ x in (stripCell r : Set Domain2D), stripPhiFun r x * (ψ : Domain2D → ℝ) x := by
  intro α0
  let d0 : ℝ → ℝ := match r with
    | 0 => fun t ↦ 2 * Real.pi * Real.cos (2 * Real.pi * t)
    | 1 => fun _ ↦ 0
    | 2 => fun _ ↦ 0
    | 3 => fun t ↦ -(2 * Real.pi * Real.cos (2 * Real.pi * (1 - t)))
  have hcont_g : Continuous (_root_.gradient (stripPhiFun r)) :=
    (InnerProductSpace.toDual ℝ Domain2D).symm.continuous.comp
      (((stripPhiFun_contDiff r).of_le (by simp)).continuous_fderiv one_ne_zero)
  have hi0 : IntegrableOn (fun x : Domain2D ↦
      _root_.gradient (stripPhiFun r) x 0 * _root_.gradient (ψ : Domain2D → ℝ) x 0)
      {x : Domain2D | x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo (0 : ℝ) 1} volume :=
    ((((PiLp.continuous_apply 2 _ 0).comp hcont_g).mul
      ((PiLp.continuous_apply 2 _ 0).comp
        (continuous_gradient_testFunction ψ))).continuousOn.integrableOn_compact
      isCompact_unitSquareClosure).mono_set
      (Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure)
  have hiR0 : IntegrableOn (fun x : Domain2D ↦
      α0 * (stripPhiFun r x * (ψ : Domain2D → ℝ) x))
      {x : Domain2D | x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo (0 : ℝ) 1} volume :=
    (((continuous_const.mul ((stripPhiFun_contDiff r).continuous.mul
      ψ.contDiff.continuous)).continuousOn).integrableOn_compact
      isCompact_unitSquareClosure).mono_set
      (Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure)
  change (∫ x in {x : Domain2D | x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo 0 1}, _) =
    α0 * ∫ x in {x : Domain2D | x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo 0 1}, _
  rw [← integral_const_mul, setIntegral_rect_eq_iterated_symm _ _ hi0,
    setIntegral_rect_eq_iterated_symm _ _ hiR0]
  refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun y _ ↦ ?_
  have hle : stripLeft r ≤ stripRight r := by rw [stripLeft_def, stripRight_def]; linarith
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_of_le hle]
  let u : ℝ → ℝ := fun t ↦ d0 t * Real.sin (Real.pi * y)
  let u' : ℝ → ℝ := fun t ↦ -(α0 * stripModeXIdeal r t * Real.sin (Real.pi * y))
  let v : ℝ → ℝ := fun t ↦ (ψ : Domain2D → ℝ) (pairEquiv2D (t, y))
  let v' : ℝ → ℝ := fun t ↦ _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (t, y)) 0
  have hu_d : ∀ t, HasDerivAt u (u' t) t := fun t ↦ by
    fin_cases r
    · exact (((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
        ((hasDerivAt_id t).const_mul (2 * Real.pi))).const_mul (2 * Real.pi)).mul_const
        (Real.sin (Real.pi * y)) |>.congr_deriv (by dsimp [u', α0, stripModeXIdeal]; ring)
    · exact ((hasDerivAt_const t (0 : ℝ)).mul_const (Real.sin (Real.pi * y))).congr_deriv
        (by dsimp [u', α0]; ring)
    · exact ((hasDerivAt_const t (0 : ℝ)).mul_const (Real.sin (Real.pi * y))).congr_deriv
        (by dsimp [u', α0]; ring)
    · have hs : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (1 - s)) (-(2 * Real.pi)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (2 * Real.pi)
          |>.congr_deriv (by ring)
      exact (((((Real.hasDerivAt_cos (2 * Real.pi * (1 - t))).comp t hs).const_mul
        (2 * Real.pi)).neg).mul_const (Real.sin (Real.pi * y))).congr_deriv
        (by dsimp [u', α0, stripModeXIdeal]; ring)
  have hv_d : ∀ t, HasDerivAt v (v' t) t :=
    fun t ↦ hasDerivAt_coord0 (ψ.contDiff.of_le (by simp)) y t
  have hu_c : Continuous u := continuous_iff_continuousAt.2 fun t ↦ (hu_d t).continuousAt
  have hu'_c : Continuous u' := by
    fin_cases r <;> dsimp [u', stripModeXIdeal] <;> fun_prop
  have hv_c : Continuous v := ψ.contDiff.continuous.comp (continuous_pair_coord0 y)
  have hv'_c : Continuous v' :=
    (PiLp.continuous_apply 2 _ 0).comp
      ((continuous_gradient_testFunction ψ).comp (continuous_pair_coord0 y))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := stripLeft r) (b := stripRight r)
    hu_c.continuousOn hv_c.continuousOn (fun t _ ↦ hu_d t) (fun t _ ↦ hv_d t)
    (hu'_c.intervalIntegrable _ _) (hv'_c.intervalIntegrable _ _)
  have hbd0 : u (stripLeft r) * v (stripLeft r) = 0 := by
    fin_cases r
    · have hl : stripLeft 0 = 0 := by rw [stripLeft_def]; norm_num
      dsimp [u, v]
      rw [hl, testFunction_eq_zero_of_notMem ψ (fun h ↦ by
        rw [mem_unitSquare_iff] at h
        have := h.1; rw [pairEquiv2D_apply_zero] at this; linarith)]
      ring
    · dsimp [u, d0]; ring
    · dsimp [u, d0]; ring
    · rw [stripLeft_def]
      dsimp [u, v, d0]
      rw [show 2 * Real.pi * (1 - (3 : ℝ) / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      ring
  have hbd1 : u (stripRight r) * v (stripRight r) = 0 := by
    fin_cases r
    · have hr : stripRight 0 = 1 / 4 := by rw [stripRight_def]; norm_num
      dsimp [u, d0]
      rw [hr, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      ring
    · dsimp [u, d0]; ring
    · dsimp [u, d0]; ring
    · have hr : stripRight 3 = 1 := by rw [stripRight_def]; norm_num
      dsimp [u, v]
      rw [hr, testFunction_eq_zero_of_notMem ψ (fun h ↦ by
        rw [mem_unitSquare_iff] at h
        have := h.2.1; rw [pairEquiv2D_apply_zero] at this; linarith)]
      ring
  have hl_con : (∫ t in stripLeft r..stripRight r,
      _root_.gradient (stripPhiFun r) (pairEquiv2D (t, y)) 0 *
        _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (t, y)) 0) =
      ∫ t in stripLeft r..stripRight r, u t * v' t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hle] at ht
    rw [(stripPhiFun_grad_on_Icc r ht y).1]
    dsimp only [u, d0, v']
    fin_cases r <;> rfl
  have hr_con : (∫ t in stripLeft r..stripRight r, u' t * v t) =
      -(∫ t in stripLeft r..stripRight r,
        α0 * (stripPhiFun r (pairEquiv2D (t, y)) * v t)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hle] at ht
    rw [stripPhiFun_eq_ideal_on_Icc r ht y]
    dsimp [u', v]; ring
  rw [hl_con, hibp, hbd1, hbd0, sub_self, zero_sub, hr_con, neg_neg]

private lemma strip_eigen_test_eq_coord1 (r : Fin 4) (ψ : 𝓓(unitSquare, ℝ)) :
    (∫ x in (stripCell r : Set Domain2D),
      _root_.gradient (stripPhiFun r) x 1 * _root_.gradient (ψ : Domain2D → ℝ) x 1) =
      Real.pi ^ 2 * ∫ x in (stripCell r : Set Domain2D),
        stripPhiFun r x * (ψ : Domain2D → ℝ) x := by
  have hcont_g : Continuous (_root_.gradient (stripPhiFun r)) :=
    (InnerProductSpace.toDual ℝ Domain2D).symm.continuous.comp
      (((stripPhiFun_contDiff r).of_le (by simp)).continuous_fderiv one_ne_zero)
  have hi1 : IntegrableOn (fun x : Domain2D ↦
      _root_.gradient (stripPhiFun r) x 1 * _root_.gradient (ψ : Domain2D → ℝ) x 1)
      {x : Domain2D | x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo (0 : ℝ) 1} volume :=
    ((((PiLp.continuous_apply 2 _ 1).comp hcont_g).mul
      ((PiLp.continuous_apply 2 _ 1).comp
        (continuous_gradient_testFunction ψ))).continuousOn.integrableOn_compact
      isCompact_unitSquareClosure).mono_set
      (Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure)
  have hiR1 : IntegrableOn (fun x : Domain2D ↦
      Real.pi ^ 2 * (stripPhiFun r x * (ψ : Domain2D → ℝ) x))
      {x : Domain2D | x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo (0 : ℝ) 1} volume :=
    (((continuous_const.mul ((stripPhiFun_contDiff r).continuous.mul
      ψ.contDiff.continuous)).continuousOn).integrableOn_compact
      isCompact_unitSquareClosure).mono_set
      (Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure)
  change (∫ x in {x : Domain2D | x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo 0 1}, _) =
    Real.pi ^ 2 * ∫ x in {x : Domain2D | x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo 0 1}, _
  rw [← integral_const_mul, setIntegral_rect_eq_iterated _ _ hi1,
    setIntegral_rect_eq_iterated _ _ hiR1]
  refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun x₀ hx₀ ↦ ?_
  have hx₀' : x₀ ∈ Icc (stripLeft r) (stripRight r) := ⟨hx₀.1.le, hx₀.2.le⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  let u : ℝ → ℝ := fun y ↦ stripModeXIdeal r x₀ * (Real.pi * Real.cos (Real.pi * y))
  let u' : ℝ → ℝ := fun y ↦ -(Real.pi ^ 2 * stripModeXIdeal r x₀ * Real.sin (Real.pi * y))
  let v : ℝ → ℝ := fun y ↦ (ψ : Domain2D → ℝ) (pairEquiv2D (x₀, y))
  let v' : ℝ → ℝ := fun y ↦ _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (x₀, y)) 1
  have hu_d : ∀ y, HasDerivAt u (u' y) y := fun y ↦
    (((Real.hasDerivAt_cos (Real.pi * y)).comp y
      ((hasDerivAt_id y).const_mul Real.pi)).const_mul Real.pi).const_mul
      (stripModeXIdeal r x₀) |>.congr_deriv (by dsimp [u']; ring)
  have hv_d : ∀ y, HasDerivAt v (v' y) y :=
    fun y ↦ hasDerivAt_coord1 (ψ.contDiff.of_le (by simp)) x₀ y
  have hu_c : Continuous u := by dsimp [u]; fun_prop
  have hu'_c : Continuous u' := by dsimp [u']; fun_prop
  have hv_c : Continuous v := ψ.contDiff.continuous.comp (continuous_pair_coord1 x₀)
  have hv'_c : Continuous v' :=
    (PiLp.continuous_apply 2 _ 1).comp
      ((continuous_gradient_testFunction ψ).comp (continuous_pair_coord1 x₀))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    hu_c.continuousOn hv_c.continuousOn (fun y _ ↦ hu_d y) (fun y _ ↦ hv_d y)
    (hu'_c.intervalIntegrable _ _) (hv'_c.intervalIntegrable _ _)
  have hb0 : v 0 = 0 := testFunction_eq_zero_of_notMem ψ fun h ↦ by
    rw [mem_unitSquare_iff] at h
    have := h.2.2.1; rw [pairEquiv2D_apply_one] at this; linarith
  have hb1 : v 1 = 0 := testFunction_eq_zero_of_notMem ψ fun h ↦ by
    rw [mem_unitSquare_iff] at h
    have := h.2.2.2; rw [pairEquiv2D_apply_one] at this; linarith
  have hl_con : (∫ y in (0 : ℝ)..1,
      _root_.gradient (stripPhiFun r) (pairEquiv2D (x₀, y)) 1 *
        _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (x₀, y)) 1) =
      ∫ y in (0 : ℝ)..1, u y * v' y := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [(stripPhiFun_grad_on_Icc r hx₀' y).2]
  have hr_con : (∫ y in (0 : ℝ)..1, u' y * v y) =
      -(∫ y in (0 : ℝ)..1, Real.pi ^ 2 * (stripPhiFun r (pairEquiv2D (x₀, y)) * v y)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [stripPhiFun_eq_ideal_on_Icc r hx₀' y]
    dsimp [u', v]; ring
  rw [hl_con, hibp, hb0, hb1, mul_zero, mul_zero, sub_self, zero_sub, hr_con, neg_neg]

private lemma strip_eigen_test_eq (r : Fin 4) (ψ : 𝓓(unitSquare, ℝ)) :
    (∫ x in (stripCell r : Set Domain2D),
      (_root_.gradient (stripPhiFun r) x : Domain2D) ⬝ᵥ
        (_root_.gradient (ψ : Domain2D → ℝ) x : Domain2D)) =
    stripEig r * ∫ x in (stripCell r : Set Domain2D),
      16 * stripPhiFun r x * (ψ : Domain2D → ℝ) x := by
  let α0 : ℝ := match r with | 0 => 4 * Real.pi ^ 2 | 1 => 0 | 2 => 0 | 3 => 4 * Real.pi ^ 2
  have hcont_g : Continuous (_root_.gradient (stripPhiFun r)) :=
    (InnerProductSpace.toDual ℝ Domain2D).symm.continuous.comp
      (((stripPhiFun_contDiff r).of_le (by simp)).continuous_fderiv one_ne_zero)
  have hi0 : IntegrableOn (fun x : Domain2D ↦
      _root_.gradient (stripPhiFun r) x 0 * _root_.gradient (ψ : Domain2D → ℝ) x 0)
      (stripCell r : Set Domain2D) volume :=
    ((((PiLp.continuous_apply 2 _ 0).comp hcont_g).mul
      ((PiLp.continuous_apply 2 _ 0).comp
        (continuous_gradient_testFunction ψ))).continuousOn.integrableOn_compact
      isCompact_unitSquareClosure).mono_set
      (Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure)
  have hi1 : IntegrableOn (fun x : Domain2D ↦
      _root_.gradient (stripPhiFun r) x 1 * _root_.gradient (ψ : Domain2D → ℝ) x 1)
      (stripCell r : Set Domain2D) volume :=
    ((((PiLp.continuous_apply 2 _ 1).comp hcont_g).mul
      ((PiLp.continuous_apply 2 _ 1).comp
        (continuous_gradient_testFunction ψ))).continuousOn.integrableOn_compact
      isCompact_unitSquareClosure).mono_set
      (Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure)
  have hiR : IntegrableOn (fun x : Domain2D ↦ stripPhiFun r x * (ψ : Domain2D → ℝ) x)
      (stripCell r : Set Domain2D) volume :=
    (((stripPhiFun_contDiff r).continuous.mul
      ψ.contDiff.continuous).continuousOn.integrableOn_compact
      isCompact_unitSquareClosure).mono_set
      (Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure)
  have hsplit : (∫ x in (stripCell r : Set Domain2D),
      (_root_.gradient (stripPhiFun r) x : Domain2D) ⬝ᵥ
        (_root_.gradient (ψ : Domain2D → ℝ) x : Domain2D)) =
      (∫ x in (stripCell r : Set Domain2D),
        _root_.gradient (stripPhiFun r) x 0 * _root_.gradient (ψ : Domain2D → ℝ) x 0) +
      (∫ x in (stripCell r : Set Domain2D),
        _root_.gradient (stripPhiFun r) x 1 * _root_.gradient (ψ : Domain2D → ℝ) x 1) := by
    rw [← integral_add hi0 hi1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
    simp only [dotProduct, Fin.sum_univ_two]
  have h0 := strip_eigen_test_eq_coord0 r ψ
  dsimp only at h0
  have h1 := strip_eigen_test_eq_coord1 r ψ
  have hcoef : α0 + Real.pi ^ 2 = stripEig r * 16 := by
    fin_cases r <;> dsimp [stripEig, α0] <;> ring
  rw [hsplit, h0, h1, ← add_mul, hcoef, mul_assoc]
  refine congrArg (stripEig r * ·) ?_
  refine (integral_const_mul (16 : ℝ) _).symm.trans (integral_congr_ae ?_)
  exact Filter.Eventually.of_forall fun _ ↦ by ring

private lemma strip_eigen_lhs_eq (r : Fin 4) (u : TauCeti.W1p volume unitSquare 2) :
    ⟪TauCeti.W1p.gradient (stripRes r),
      TauCeti.W1p.gradient (TauCeti.W1p.restrictL (stripCell_le_unitSquare r) u)⟫_ℝ =
    ∫ x in (stripCell r : Set Domain2D),
      TauCeti.W1p.gradient (stripRes r) x ⬝ᵥ
        TauCeti.W1p.gradient (TauCeti.W1p.restrictL (stripCell_le_unitSquare r) u) x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  ring

private lemma strip_eigen_rhs_eq (r : Fin 4) (u : TauCeti.W1p volume unitSquare 2) :
    stripEig r * 16 * ⟪TauCeti.W1p.value (stripRes r),
      TauCeti.W1p.value (TauCeti.W1p.restrictL (stripCell_le_unitSquare r) u)⟫_ℝ =
    stripEig r * ∫ x in (stripCell r : Set Domain2D),
      16 * TauCeti.W1p.value (stripRes r) x *
        TauCeti.W1p.value (TauCeti.W1p.restrictL (stripCell_le_unitSquare r) u) x := by
  rw [L2.inner_def, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma strip_eigen_eq (r : Fin 4) (w : H10 unitSquare) :
    (∫ x in (stripCell r : Set Domain2D),
      TauCeti.W1p.gradient (stripRes r) x ⬝ᵥ
        TauCeti.W1p.gradient (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
          (w : TauCeti.W1p volume unitSquare 2)) x) =
    stripEig r * (∫ x in (stripCell r : Set Domain2D),
      16 * TauCeti.W1p.value (stripRes r) x *
        TauCeti.W1p.value (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
          (w : TauCeti.W1p volume unitSquare 2)) x) := by
  have hgrad_c : Continuous (fun u : TauCeti.W1p volume unitSquare 2 ↦
      TauCeti.W1p.gradient (TauCeti.W1p.restrictL (mu := volume) (p := 2)
        (stripCell_le_unitSquare r) u)) := by
    have h : Continuous (fun u : TauCeti.W1p volume unitSquare 2 ↦
        TauCeti.W1p.gradientL (TauCeti.W1p.restrictL (mu := volume) (p := 2)
          (stripCell_le_unitSquare r) u)) :=
      TauCeti.W1p.gradientL.continuous.comp
        (TauCeti.W1p.restrictL (mu := volume) (p := 2) (stripCell_le_unitSquare r)).continuous
    simpa only [TauCeti.W1p.gradientL_apply] using h
  have hval_c : Continuous (fun u : TauCeti.W1p volume unitSquare 2 ↦
      TauCeti.W1p.value (TauCeti.W1p.restrictL (mu := volume) (p := 2)
        (stripCell_le_unitSquare r) u)) := by
    have h : Continuous (fun u : TauCeti.W1p volume unitSquare 2 ↦
        TauCeti.W1p.valueL (TauCeti.W1p.restrictL (mu := volume) (p := 2)
          (stripCell_le_unitSquare r) u)) :=
      TauCeti.W1p.valueL.continuous.comp
        (TauCeti.W1p.restrictL (mu := volume) (p := 2) (stripCell_le_unitSquare r)).continuous
    simpa only [TauCeti.W1p.valueL_apply] using h
  have hclosed : IsClosed {u : TauCeti.W1p volume unitSquare 2 |
      ⟪TauCeti.W1p.gradient (stripRes r),
        TauCeti.W1p.gradient (TauCeti.W1p.restrictL (stripCell_le_unitSquare r) u)⟫_ℝ =
      stripEig r * 16 * ⟪TauCeti.W1p.value (stripRes r),
        TauCeti.W1p.value (TauCeti.W1p.restrictL (stripCell_le_unitSquare r) u)⟫_ℝ} :=
    isClosed_eq (continuous_const.inner hgrad_c)
      (continuous_const.mul (continuous_const.inner hval_c))
  have htest : ∀ ψ : 𝓓(unitSquare, ℝ),
      TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ ∈
        {u : TauCeti.W1p volume unitSquare 2 |
          ⟪TauCeti.W1p.gradient (stripRes r),
            TauCeti.W1p.gradient (TauCeti.W1p.restrictL (stripCell_le_unitSquare r) u)⟫_ℝ =
          stripEig r * 16 * ⟪TauCeti.W1p.value (stripRes r),
            TauCeti.W1p.value (TauCeti.W1p.restrictL (stripCell_le_unitSquare r) u)⟫_ℝ} := by
    intro ψ
    rw [Set.mem_ofPred_eq, strip_eigen_lhs_eq, strip_eigen_rhs_eq]
    have hψv : TauCeti.W1p.value
        (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
          (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ))
        =ᵐ[volume.restrict (stripCell r)] (ψ : Domain2D → ℝ) :=
      (TauCeti.W1p.value_restrictL_ae (stripCell_le_unitSquare r) _).trans
        (ae_restrict_of_ae_restrict_of_subset (stripCell_le_unitSquare r)
          (TauCeti.W1p.value_ofTestFunctionₗ_ae ψ))
    have hψg : TauCeti.W1p.gradient
        (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
          (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ))
        =ᵐ[volume.restrict (stripCell r)] _root_.gradient (ψ : Domain2D → ℝ) := by
      refine (TauCeti.W1p.gradient_restrictL_ae (stripCell_le_unitSquare r) _).trans
        (ae_restrict_of_ae_restrict_of_subset (stripCell_le_unitSquare r) ?_)
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]; exact TauCeti.gradientTestFunctionLp_apply_ae 2 ψ
    have hl : (∫ x in (stripCell r : Set Domain2D),
        TauCeti.W1p.gradient (stripRes r) x ⬝ᵥ
          TauCeti.W1p.gradient (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
            (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ)) x) =
        ∫ x in (stripCell r : Set Domain2D),
          (_root_.gradient (stripPhiFun r) x : Domain2D) ⬝ᵥ
            (_root_.gradient (ψ : Domain2D → ℝ) x : Domain2D) :=
      integral_congr_ae (by filter_upwards [stripRes_grad_ae r, hψg] with x h1 h2; rw [h1, h2])
    have hr : (∫ x in (stripCell r : Set Domain2D),
        16 * TauCeti.W1p.value (stripRes r) x *
          TauCeti.W1p.value (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
            (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ)) x) =
        ∫ x in (stripCell r : Set Domain2D), 16 * stripPhiFun r x * (ψ : Domain2D → ℝ) x :=
      integral_congr_ae (by filter_upwards [stripRes_value_ae r, hψv] with x h1 h2; rw [h1, h2])
    rw [hl, hr]
    exact strip_eigen_test_eq r ψ
  have hmem := TauCeti.w1p0Submodule_subset_of_isClosed hclosed htest w.2
  rw [Set.mem_ofPred_eq, strip_eigen_lhs_eq, strip_eigen_rhs_eq] at hmem
  exact hmem

private lemma strip_cell_poincare (r : Fin 4) (w : H10 unitSquare) :
    (1 / 16 : ℝ) * (∫ x in (stripCell r : Set Domain2D),
      16 * TauCeti.W1p.value (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
        (w : TauCeti.W1p volume unitSquare 2)) x ^ 2) ≤
    ∫ x in (stripCell r : Set Domain2D),
      ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
        (w : TauCeti.W1p volume unitSquare 2)) x‖ ^ 2 := by
  let resL := TauCeti.W1p.restrictL (mu := volume) (p := 2) (stripCell_le_unitSquare r)
  let lhs (u : TauCeti.W1p volume unitSquare 2) : ℝ := ‖TauCeti.W1p.value (resL u)‖
  let rhs (u : TauCeti.W1p volume unitSquare 2) : ℝ := ‖TauCeti.W1p.gradient (resL u)‖
  have hlhs_c : Continuous lhs := by
    have h : Continuous (fun u ↦ ‖TauCeti.W1p.valueL (resL u)‖) :=
      (TauCeti.W1p.valueL.continuous.comp resL.continuous).norm
    simpa only [lhs, TauCeti.W1p.valueL_apply] using h
  have hrhs_c : Continuous rhs := by
    have h : Continuous (fun u ↦ ‖TauCeti.W1p.gradientL (resL u)‖) :=
      (TauCeti.W1p.gradientL.continuous.comp resL.continuous).norm
    simpa only [rhs, TauCeti.W1p.gradientL_apply] using h
  have htest : ∀ ψ : 𝓓(unitSquare, ℝ),
      TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ ∈
        {u : TauCeti.W1p volume unitSquare 2 | lhs u ≤ rhs u} := fun ψ ↦ by
    let rw_ := resL (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ)
    have hψv : TauCeti.W1p.value rw_ =ᵐ[volume.restrict (stripCell r)] (ψ : Domain2D → ℝ) :=
      (TauCeti.W1p.value_restrictL_ae (stripCell_le_unitSquare r) _).trans
        (ae_restrict_of_ae_restrict_of_subset (stripCell_le_unitSquare r)
          (TauCeti.W1p.value_ofTestFunctionₗ_ae ψ))
    have hψg : TauCeti.W1p.gradient rw_ =ᵐ[volume.restrict (stripCell r)]
        _root_.gradient (ψ : Domain2D → ℝ) := by
      refine (TauCeti.W1p.gradient_restrictL_ae (stripCell_le_unitSquare r) _).trans
        (ae_restrict_of_ae_restrict_of_subset (stripCell_le_unitSquare r) ?_)
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]; exact TauCeti.gradientTestFunctionLp_apply_ae 2 ψ
    have hv_sq : ‖TauCeti.W1p.value rw_‖ ^ 2 = ∫ x in (stripCell r : Set Domain2D),
        (ψ : Domain2D → ℝ) x ^ 2 := by
      rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
      exact integral_congr_ae (by filter_upwards [hψv] with x hx; rw [hx])
    have hg_sq : ‖TauCeti.W1p.gradient rw_‖ ^ 2 = ∫ x in (stripCell r : Set Domain2D),
        ‖_root_.gradient (ψ : Domain2D → ℝ) x‖ ^ 2 := by
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      exact integral_congr_ae (by filter_upwards [hψg] with x hx; rw [hx])
    have hiv : IntegrableOn (fun x : Domain2D ↦ (ψ : Domain2D → ℝ) x ^ 2)
        {x : Domain2D | x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo (0 : ℝ) 1} volume :=
      ((ψ.contDiff.continuous.pow 2).continuousOn.integrableOn_compact
        isCompact_unitSquareClosure).mono_set
        (Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure)
    have hig1 : IntegrableOn (fun x : Domain2D ↦ _root_.gradient (ψ : Domain2D → ℝ) x 1 ^ 2)
        {x : Domain2D | x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo (0 : ℝ) 1} volume :=
      ((((PiLp.continuous_apply 2 _ 1).comp (continuous_gradient_testFunction ψ)).pow
        2).continuousOn.integrableOn_compact isCompact_unitSquareClosure).mono_set
        (Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure)
    have hign : IntegrableOn (fun x : Domain2D ↦ ‖_root_.gradient (ψ : Domain2D → ℝ) x‖ ^ 2)
        (stripCell r : Set Domain2D) volume :=
      (((continuous_gradient_testFunction ψ).norm.pow 2).continuousOn.integrableOn_compact
        isCompact_unitSquareClosure).mono_set
        (Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure)
    have h1d : (∫ x in (stripCell r : Set Domain2D), (ψ : Domain2D → ℝ) x ^ 2) ≤
        ∫ x in (stripCell r : Set Domain2D), _root_.gradient (ψ : Domain2D → ℝ) x 1 ^ 2 := by
      change (∫ x in {x : Domain2D | x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo 0 1}, _) ≤
        ∫ x in {x : Domain2D | x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo 0 1}, _
      rw [setIntegral_rect_eq_iterated _ _ hiv, setIntegral_rect_eq_iterated _ _ hig1]
      have hiv_x : IntegrableOn (fun x₀ ↦ ∫ y in Ioo (0 : ℝ) 1,
          (ψ : Domain2D → ℝ) (pairEquiv2D (x₀, y)) ^ 2)
          (Ioo (stripLeft r) (stripRight r)) volume := by
        have hpre : pairEquiv2D ⁻¹' {x : Domain2D |
            x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo (0 : ℝ) 1} =
            Ioo (stripLeft r) (stripRight r) ×ˢ Ioo (0 : ℝ) 1 := by
          ext p; simp [pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
        have h' : IntegrableOn (fun p : ℝ × ℝ ↦ (ψ : Domain2D → ℝ) (pairEquiv2D p) ^ 2)
            (Ioo (stripLeft r) (stripRight r) ×ˢ Ioo (0 : ℝ) 1) (volume.prod volume) := by
          rw [← hpre]; exact (measurePreserving_pairEquiv2D.integrableOn_comp_preimage
            pairEquiv2D.measurableEmbedding).mpr hiv
        simp only [IntegrableOn, ← Measure.prod_restrict] at h'; exact h'.integral_prod_left
      have hig_x : IntegrableOn (fun x₀ ↦ ∫ y in Ioo (0 : ℝ) 1,
          _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (x₀, y)) 1 ^ 2)
          (Ioo (stripLeft r) (stripRight r)) volume := by
        have hpre : pairEquiv2D ⁻¹' {x : Domain2D |
            x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo (0 : ℝ) 1} =
            Ioo (stripLeft r) (stripRight r) ×ˢ Ioo (0 : ℝ) 1 := by
          ext p; simp [pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
        have h' : IntegrableOn
            (fun p : ℝ × ℝ ↦ _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D p) 1 ^ 2)
            (Ioo (stripLeft r) (stripRight r) ×ˢ Ioo (0 : ℝ) 1) (volume.prod volume) := by
          rw [← hpre]; exact (measurePreserving_pairEquiv2D.integrableOn_comp_preimage
            pairEquiv2D.measurableEmbedding).mpr hig1
        simp only [IntegrableOn, ← Measure.prod_restrict] at h'; exact h'.integral_prod_left
      refine setIntegral_mono_on hiv_x hig_x isOpen_Ioo.measurableSet fun x₀ _ ↦ ?_
      have h0 := poincare1d_interval (zero_lt_one : (0 : ℝ) < 1)
        (fun y ↦ hasDerivAt_coord1 (ψ.contDiff.of_le (by simp)) x₀ y)
        ((PiLp.continuous_apply 2 _ 1).comp
          ((continuous_gradient_testFunction ψ).comp (continuous_pair_coord1 x₀)))
        (Or.inl (testFunction_eq_zero_of_notMem ψ fun h ↦ by
          rw [mem_unitSquare_iff] at h
          have := h.2.2.1; rw [pairEquiv2D_apply_one] at this; linarith))
      simpa using h0
    have h2 : (∫ x in (stripCell r : Set Domain2D), _root_.gradient (ψ : Domain2D → ℝ) x 1 ^ 2) ≤
        ∫ x in (stripCell r : Set Domain2D), ‖_root_.gradient (ψ : Domain2D → ℝ) x‖ ^ 2 := by
      refine setIntegral_mono_on hig1 hign (stripCell r).isOpen.measurableSet fun x _ ↦ ?_
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (_root_.gradient (ψ : Domain2D → ℝ) x 0)]
    have hsq : lhs (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ) ^ 2 ≤
        rhs (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ) ^ 2 := by
      change ‖TauCeti.W1p.value rw_‖ ^ 2 ≤ ‖TauCeti.W1p.gradient rw_‖ ^ 2
      rw [hv_sq, hg_sq]; exact h1d.trans h2
    change lhs _ ≤ rhs _
    nlinarith [norm_nonneg (TauCeti.W1p.value rw_), norm_nonneg (TauCeti.W1p.gradient rw_)]
  have hmem := TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_le hlhs_c hrhs_c) htest w.2
  rw [Set.mem_ofPred_eq] at hmem
  let wr := resL (w : TauCeti.W1p volume unitSquare 2)
  have hsq : ‖TauCeti.W1p.value wr‖ ^ 2 ≤ ‖TauCeti.W1p.gradient wr‖ ^ 2 := by
    change lhs (w : TauCeti.W1p volume unitSquare 2) ≤
      rhs (w : TauCeti.W1p volume unitSquare 2) at hmem
    nlinarith [norm_nonneg (TauCeti.W1p.value wr), norm_nonneg (TauCeti.W1p.gradient wr)]
  rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq wr,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq wr] at hsq
  rw [← integral_const_mul]
  refine (le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring))) hsq)

private def stripSubBox (r : Fin 4) : Set Domain2D :=
  {x : Domain2D |
    x 0 ∈ Icc (stripLeft r + 3 / 32) (stripLeft r + 5 / 32) ∧
    x 1 ∈ Icc (15 / 32 : ℝ) (17 / 32)}

private lemma stripSubBox_subset_ball (r : Fin 4) :
    stripSubBox r ⊆ Metric.closedBall (stripCenter r) (1 / 16) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hc0 : stripCenter r 0 = stripLeft r + 1 / 8 := pairEquiv2D_apply_zero _
  have hc1 : stripCenter r 1 = 1 / 2 := pairEquiv2D_apply_one _
  have h0 : |x 0 - stripCenter r 0| ≤ 1 / 32 := by
    rw [hc0]; exact abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  have h1 : |x 1 - stripCenter r 1| ≤ 1 / 32 := by
    rw [hc1]; exact abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hsq : ‖x - stripCenter r‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have s0 : (x - stripCenter r) 0 ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      have : |(x - stripCenter r) 0| ≤ 1 / 32 :=
        h0; nlinarith [abs_nonneg ((x - stripCenter r) 0), sq_abs ((x - stripCenter r) 0)]
    have s1 : (x - stripCenter r) 1 ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      have : |(x - stripCenter r) 1| ≤ 1 / 32 :=
        h1; nlinarith [abs_nonneg ((x - stripCenter r) 1), sq_abs ((x - stripCenter r) 1)]
    simp only [Real.norm_eq_abs, sq_abs]; linarith
  nlinarith [norm_nonneg (x - stripCenter r)]

private lemma sin_ge_half_of_mem {u : ℝ} (hu1 : Real.pi / 6 ≤ u) (hu2 : u ≤ 5 * Real.pi / 6) :
    1 / 2 ≤ Real.sin u := by
  rcases le_or_gt u (Real.pi / 2) with h | h
  · simpa only [Real.sin_pi_div_six] using
      @Real.sin_le_sin_of_le_of_le_pi_div_two (Real.pi / 6) u
        (by linarith [Real.pi_pos]) h hu1
  · have := @Real.sin_le_sin_of_le_of_le_pi_div_two (Real.pi / 6) (Real.pi - u)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [Real.sin_pi_div_six, Real.sin_pi_sub] at this; exact this

private lemma stripPhiFun_sq_ge_subBox (r : Fin 4) {x : Domain2D} (hx : x ∈ stripSubBox r) :
    (1 / 16 : ℝ) ≤ stripPhiFun r x ^ 2 := by
  have hx0L : stripLeft r + 3 / 32 ≤ x 0 := hx.1.1
  have hx0R : x 0 ≤ stripLeft r + 5 / 32 := hx.1.2
  have hx1L : (15 / 32 : ℝ) ≤ x 1 := hx.2.1
  have hx1R : x 1 ≤ (17 / 32 : ℝ) := hx.2.2
  have hx1 : 1 / 2 ≤ Real.sin (Real.pi * x 1) :=
    sin_ge_half_of_mem (by nlinarith [Real.pi_pos, hx1L]) (by nlinarith [Real.pi_pos, hx1R])
  have hmem_cell : x 0 ∈ Icc (stripLeft r) (stripRight r) := by
    have hsr : stripRight r = stripLeft r + 1 / 4 := by
      rw [stripRight_def, stripLeft_def]; ring
    exact ⟨by linarith, by linarith⟩
  have heq : stripPhiFun r x = stripModeXIdeal r (x 0) * Real.sin (Real.pi * x 1) := by
    have hp : x = pairEquiv2D (x 0, x 1) := by
      ext k; fin_cases k <;> simp [pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
    conv_lhs => rw [hp, stripPhiFun_eq_ideal_on_Icc r hmem_cell (x 1)]
  have hx0 : 1 / 2 ≤ stripModeXIdeal r (x 0) := by
    rw [stripLeft_def] at hx0L hx0R
    fin_cases r <;> dsimp [stripModeXIdeal] at ⊢
    · norm_num at hx0L hx0R
      exact sin_ge_half_of_mem (by nlinarith [Real.pi_pos, hx0L])
        (by nlinarith [Real.pi_pos, hx0R])
    · norm_num
    · norm_num
    · norm_num at hx0L hx0R
      exact sin_ge_half_of_mem (by nlinarith [Real.pi_pos, hx0R])
        (by nlinarith [Real.pi_pos, hx0L])
  have hm : 1 / 4 ≤ stripModeXIdeal r (x 0) * Real.sin (Real.pi * x 1) := by nlinarith
  rw [heq]; nlinarith

private lemma stripSubBox_vol (r : Fin 4) : volume.real (stripSubBox r) = 1 / 256 := by
  have hpre : pairEquiv2D ⁻¹' stripSubBox r =
      Icc (stripLeft r + 3 / 32) (stripLeft r + 5 / 32) ×ˢ Icc (15 / 32 : ℝ) (17 / 32) := by
    ext p; simp [stripSubBox, pairEquiv2D_apply_zero, pairEquiv2D_apply_one, Prod.le_def]; tauto
  have hmeas : NullMeasurableSet (stripSubBox r) volume :=
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))).measurableSet.nullMeasurableSet
  rw [Measure.real_def, ← measurePreserving_pairEquiv2D.measure_preimage hmeas, hpre,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma stripCell_vol_le (r : Fin 4) :
    (∫ x in (stripCell r : Set Domain2D), stripPhiFun r x ^ 2) ≤ 1 := by
  have hint : IntegrableOn (fun x ↦ stripPhiFun r x ^ 2) (stripCell r : Set Domain2D) volume :=
    (((stripPhiFun_contDiff r).continuous.pow 2).continuousOn.integrableOn_compact
      isCompact_unitSquareClosure).mono_set
      (Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure)
  have hunit : IntegrableOn (fun _ : Domain2D ↦ (1 : ℝ)) (stripCell r : Set Domain2D) volume :=
    integrableOn_const ((measure_mono (Set.Subset.trans (stripCell_le_unitSquare r)
      (unitSquare_subset_unitSquareClosure.trans unitSquareClosure_subset_closedBall))).trans_lt
      (isCompact_closedBall (0 : Domain2D) 2).measure_lt_top).ne
  have hmono : (∫ x in (stripCell r : Set Domain2D), stripPhiFun r x ^ 2) ≤
      ∫ _ in (stripCell r : Set Domain2D), (1 : ℝ) := by
    refine setIntegral_mono_on hint hunit (stripCell r).isOpen.measurableSet fun x hx ↦ ?_
    have hmem : x 0 ∈ Icc (stripLeft r) (stripRight r) := ⟨hx.1.1.le, hx.1.2.le⟩
    have hp : x = pairEquiv2D (x 0, x 1) := by
      ext k; fin_cases k <;> simp [pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
    have heq : stripPhiFun r x = stripModeXIdeal r (x 0) * Real.sin (Real.pi * x 1) := by
      conv_lhs => rw [hp, stripPhiFun_eq_ideal_on_Icc r hmem (x 1)]
    have hm : |stripModeXIdeal r (x 0)| ≤ 1 := by
      fin_cases r <;> dsimp [stripModeXIdeal] <;> first | exact Real.abs_sin_le_one _ | norm_num
    have hs : |Real.sin (Real.pi * x 1)| ≤ 1 := Real.abs_sin_le_one _
    have hbd : |stripPhiFun r x| ≤ 1 := by
      rw [heq, abs_mul]; nlinarith [abs_nonneg (stripModeXIdeal r (x 0)),
        abs_nonneg (Real.sin (Real.pi * x 1))]
    nlinarith [sq_abs (stripPhiFun r x), abs_nonneg (stripPhiFun r x)]
  have h1 : (∫ _ in (stripCell r : Set Domain2D), (1 : ℝ)) ≤ 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have hsub : (stripCell r : Set Domain2D) ⊆ unitSquareClosure :=
      Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure
    have hle : volume (stripCell r : Set Domain2D) ≤ volume unitSquareClosure := measure_mono hsub
    have hbox : volume unitSquareClosure = 1 := by
      have hpre : pairEquiv2D ⁻¹' unitSquareClosure = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
        ext p; simp [mem_unitSquareClosure_iff, pairEquiv2D_apply_zero,
          pairEquiv2D_apply_one, Prod.le_def]; tauto
      have hm : NullMeasurableSet unitSquareClosure volume :=
        isCompact_unitSquareClosure.isClosed.measurableSet.nullMeasurableSet
      rw [← measurePreserving_pairEquiv2D.measure_preimage hm, hpre, Measure.prod_prod,
        Real.volume_Icc]; norm_num
    rw [hbox] at hle
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
  exact hmono.trans h1

private lemma strip_bubble_ge (r : Fin 4) :
    (1 / 4096 : ℝ) ≤
      ∫ x in (stripCell r : Set Domain2D), stripBubble r x * stripPhiFun r x ^ 2 := by
  have hspec := (stripBubble_exists r).choose_spec.choose_spec
  have hsub : stripSubBox r ⊆ (stripCell r : Set Domain2D) :=
    (stripSubBox_subset_ball r).trans (closedBall_stripCenter_subset r)
  have hint_cell : IntegrableOn (fun x ↦ stripBubble r x * stripPhiFun r x ^ 2)
      (stripCell r : Set Domain2D) volume :=
    ((hspec.1.continuous.mul ((stripPhiFun_contDiff r).continuous.pow
      2)).continuousOn.integrableOn_compact isCompact_unitSquareClosure).mono_set
      (Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure)
  have hnt : volume (stripSubBox r) ≠ ⊤ :=
    ((measure_mono (stripSubBox_subset_ball r)).trans_lt
      (isCompact_closedBall (stripCenter r) (1 / 16)).measure_lt_top).ne
  have h1 : (∫ _ in stripSubBox r, (1 / 16 : ℝ)) ≤
      ∫ x in stripSubBox r, stripBubble r x * stripPhiFun r x ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const hnt) (hint_cell.mono_set hsub) ?_ fun x hx ↦ ?_
    · exact ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))).measurableSet
    · have hb1 : stripBubble r x = 1 := interior_subset (hspec.2.2.1 (stripSubBox_subset_ball r hx))
      rw [hb1, one_mul]; exact stripPhiFun_sq_ge_subBox r hx
  have h2 : (∫ x in stripSubBox r, stripBubble r x * stripPhiFun r x ^ 2) ≤
      ∫ x in (stripCell r : Set Domain2D), stripBubble r x * stripPhiFun r x ^ 2 :=
    setIntegral_mono_set hint_cell
      (Filter.Eventually.of_forall fun x ↦
        mul_nonneg (hspec.2.1 (mem_range_self x)).1 (sq_nonneg _))
      (Filter.Eventually.of_forall hsub)
  have h3 : (∫ _ in stripSubBox r, (1 / 16 : ℝ)) = 1 / 4096 := by
    rw [setIntegral_const, smul_eq_mul, stripSubBox_vol]; norm_num
  exact h3 ▸ h1.trans h2

private lemma strip_phi_sq_ge (r : Fin 4) :
    (1 / 4096 : ℝ) ≤ ∫ x in (stripCell r : Set Domain2D), stripPhiFun r x ^ 2 := by
  have hspec := (stripBubble_exists r).choose_spec.choose_spec
  have hint1 : IntegrableOn (fun x ↦ stripBubble r x * stripPhiFun r x ^ 2)
      (stripCell r : Set Domain2D) volume :=
    ((hspec.1.continuous.mul ((stripPhiFun_contDiff r).continuous.pow
      2)).continuousOn.integrableOn_compact isCompact_unitSquareClosure).mono_set
      (Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure)
  have hint2 : IntegrableOn (fun x ↦ stripPhiFun r x ^ 2) (stripCell r : Set Domain2D) volume :=
    (((stripPhiFun_contDiff r).continuous.pow 2).continuousOn.integrableOn_compact
      isCompact_unitSquareClosure).mono_set
      (Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure)
  refine (strip_bubble_ge r).trans
    (setIntegral_mono_on hint1 hint2 (stripCell r).isOpen.measurableSet
      fun x _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hspec.2.1 (mem_range_self x)).2)

private lemma stripG_cell (r : Fin 4) : stripG.cell r = stripCell r := rfl
private lemma stripG_meshSize : stripG.meshSize = 1 / 4 := rfl
private lemma stripPDE_kappa (x : Domain2D) : stripPDE.kappa x = 1 := rfl
private lemma stripPDE_beta (x : Domain2D) : stripPDE.beta x = unitE0 := rfl

private lemma ae_eq_stripG_cell {α : Type*} {f g : Domain2D → α} (r : Fin 4)
    (h : f =ᵐ[volume.restrict (stripCell r : Set Domain2D)] g) :
    f =ᵐ[volume.restrict (stripG.cell r : Set Domain2D)] g := by
  rw [stripG_cell r]; exact h

private lemma stripScaled_local_grad_ae (r : Fin 4)
    {v : TauCeti.W1p volume (stripG.cell r) 2} {w : H10 stripPDE.Omega}
    (hw : TauCeti.W1p.restrictL (mu := volume) (p := 2) (stripG.hcell_le r)
      (w : TauCeti.W1p volume stripPDE.Omega 2) = v) :
    TauCeti.W1p.gradient v =ᵐ[volume.restrict (stripG.cell r)]
      TauCeti.W1p.gradient (TauCeti.W1p.restrictL (mu := volume) (p := 2)
        (stripCell_le_unitSquare r) ((⟨w.1, w.2⟩ : H10 unitSquare) :
          TauCeti.W1p volume unitSquare 2)) := by
  have h1 := TauCeti.W1p.gradient_restrictL_ae (stripG.hcell_le r)
    (w : TauCeti.W1p volume stripPDE.Omega 2)
  rw [hw] at h1
  have h2 := ae_eq_stripG_cell r
    (TauCeti.W1p.gradient_restrictL_ae (stripCell_le_unitSquare r)
      ((⟨w.1, w.2⟩ : H10 unitSquare) : TauCeti.W1p volume unitSquare 2))
  exact h1.trans h2.symm

private lemma stripScaled_local_val_ae (r : Fin 4)
    {v : TauCeti.W1p volume (stripG.cell r) 2} {w : H10 stripPDE.Omega}
    (hw : TauCeti.W1p.restrictL (mu := volume) (p := 2) (stripG.hcell_le r)
      (w : TauCeti.W1p volume stripPDE.Omega 2) = v) :
    TauCeti.W1p.value v =ᵐ[volume.restrict (stripG.cell r)]
      TauCeti.W1p.value (TauCeti.W1p.restrictL (mu := volume) (p := 2)
        (stripCell_le_unitSquare r) ((⟨w.1, w.2⟩ : H10 unitSquare) :
          TauCeti.W1p volume unitSquare 2)) := by
  have h1 := TauCeti.W1p.value_restrictL_ae (stripG.hcell_le r)
    (w : TauCeti.W1p volume stripPDE.Omega 2)
  rw [hw] at h1
  have h2 := ae_eq_stripG_cell r
    (TauCeti.W1p.value_restrictL_ae (stripCell_le_unitSquare r)
      ((⟨w.1, w.2⟩ : H10 unitSquare) : TauCeti.W1p volume unitSquare 2))
  exact h1.trans h2.symm

private lemma stripScaled_heigen_eq (t : ℝ) (r : Fin 4)
    {v : TauCeti.W1p volume (stripG.cell r) 2} (hv : v ∈ stripG.localSpace r) :
    (∫ x in stripG.cell r, stripPDE.kappa x *
      (TauCeti.W1p.gradient (t • stripRes r) x ⬝ᵥ TauCeti.W1p.gradient v x)) =
    stripEig r * ∫ x in stripG.cell r,
      stripG.meshSize ^ (-2 : ℝ) * stripPDE.kappa x * ‖stripPDE.beta x‖ ^ 2 *
        TauCeti.W1p.value (t • stripRes r) x * TauCeti.W1p.value v x := by
  rcases (stripG.mem_localSpace_iff r v).mp hv with ⟨w, hw⟩
  let w' : H10 unitSquare := ⟨w.1, w.2⟩
  have heig := strip_eigen_eq r w'
  have hw_g := stripScaled_local_grad_ae r hw
  have hw_v := stripScaled_local_val_ae r hw
  have hsm_g : TauCeti.W1p.gradient (t • stripRes r) =ᵐ[volume.restrict (stripG.cell r)]
      fun x ↦ t • TauCeti.W1p.gradient (stripRes r) x := ae_eq_stripG_cell r <| by
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
    exact Lp.coeFn_smul t _
  have hsm_v : TauCeti.W1p.value (t • stripRes r) =ᵐ[volume.restrict (stripG.cell r)]
      fun x ↦ t * TauCeti.W1p.value (stripRes r) x := ae_eq_stripG_cell r <| by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
    exact Lp.coeFn_smul t _
  have hl1 : (∫ x in stripG.cell r, stripPDE.kappa x *
      (TauCeti.W1p.gradient (t • stripRes r) x ⬝ᵥ TauCeti.W1p.gradient v x)) =
      t * ∫ x in (stripG.cell r : Set Domain2D),
        TauCeti.W1p.gradient (stripRes r) x ⬝ᵥ
          TauCeti.W1p.gradient (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
            (w' : TauCeti.W1p volume unitSquare 2)) x := by
    refine (integral_congr_ae ?_).trans (integral_const_mul t _)
    filter_upwards [hsm_g, hw_g] with x hx hxg
    simp only [stripPDE_kappa, one_mul, hx, hxg, PiLp.smul_apply, smul_eq_mul, dotProduct,
      Fin.sum_univ_two]
    ring
  have hl2 : (∫ x in (stripG.cell r : Set Domain2D),
      TauCeti.W1p.gradient (stripRes r) x ⬝ᵥ
        TauCeti.W1p.gradient (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
          (w' : TauCeti.W1p volume unitSquare 2)) x) =
      ∫ x in (stripCell r : Set Domain2D),
        TauCeti.W1p.gradient (stripRes r) x ⬝ᵥ
          TauCeti.W1p.gradient (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
            (w' : TauCeti.W1p volume unitSquare 2)) x :=
    congrArg (fun S : Opens Domain2D ↦ ∫ x in (S : Set Domain2D),
      TauCeti.W1p.gradient (stripRes r) x ⬝ᵥ
        TauCeti.W1p.gradient (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
          (w' : TauCeti.W1p volume unitSquare 2)) x) (stripG_cell r)
  have hr1 : (∫ x in stripG.cell r, stripG.meshSize ^ (-2 : ℝ) * stripPDE.kappa x *
      ‖stripPDE.beta x‖ ^ 2 * TauCeti.W1p.value (t • stripRes r) x * TauCeti.W1p.value v x) =
      t * ∫ x in (stripG.cell r : Set Domain2D),
        16 * TauCeti.W1p.value (stripRes r) x *
          TauCeti.W1p.value (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
            (w' : TauCeti.W1p volume unitSquare 2)) x := by
    refine (integral_congr_ae ?_).trans (integral_const_mul t _)
    filter_upwards [hsm_v, hw_v] with x hx hxv
    simp only [stripG_meshSize, stripPDE_kappa, stripPDE_beta, norm_unitE0, hx, hxv]
    rw [show (1 / 4 : ℝ) ^ (-2 : ℝ) = 16 by norm_num]
    ring
  have hr2 : (∫ x in (stripG.cell r : Set Domain2D),
      16 * TauCeti.W1p.value (stripRes r) x *
        TauCeti.W1p.value (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
          (w' : TauCeti.W1p volume unitSquare 2)) x) =
      ∫ x in (stripCell r : Set Domain2D),
        16 * TauCeti.W1p.value (stripRes r) x *
          TauCeti.W1p.value (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
            (w' : TauCeti.W1p volume unitSquare 2)) x :=
    congrArg (fun S : Opens Domain2D ↦ ∫ x in (S : Set Domain2D),
      16 * TauCeti.W1p.value (stripRes r) x *
        TauCeti.W1p.value (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
          (w' : TauCeti.W1p volume unitSquare 2)) x) (stripG_cell r)
  rw [hl1, hl2, hr1, hr2, heig]; ring

private lemma stripScaled_heigenfun_norm_pos {t : ℝ} (ht : 0 < t) (r : Fin 4) :
    0 < ∫ x in stripG.cell r, stripG.meshSize ^ (-2 : ℝ) * stripPDE.kappa x *
      ‖stripPDE.beta x‖ ^ 2 * TauCeti.W1p.value (t • stripRes r) x ^ 2 := by
  have hsm : TauCeti.W1p.value (t • stripRes r) =ᵐ[volume.restrict (stripCell r)]
      fun x ↦ t * TauCeti.W1p.value (stripRes r) x := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
    exact Lp.coeFn_smul t _
  have heq : (∫ x in stripG.cell r, stripG.meshSize ^ (-2 : ℝ) * stripPDE.kappa x *
      ‖stripPDE.beta x‖ ^ 2 * TauCeti.W1p.value (t • stripRes r) x ^ 2) =
      (16 * t ^ 2) * ∫ x in (stripCell r : Set Domain2D), stripPhiFun r x ^ 2 := by
    rw [stripG_cell r]
    refine (integral_congr_ae ?_).trans (integral_const_mul (16 * t ^ 2) _)
    filter_upwards [hsm, stripRes_value_ae r] with x hx1 hx2
    rw [stripG_meshSize, stripPDE_kappa, stripPDE_beta, norm_unitE0, hx1, hx2,
      show (1 / 4 : ℝ) ^ (-2 : ℝ) = 16 by norm_num]
    ring
  rw [heq]; exact mul_pos (by positivity) (by linarith [strip_phi_sq_ge r])

private lemma stripScaled_hspectral_bound (r : Fin 4)
    {w : TauCeti.W1p volume (stripG.cell r) 2} (hw : w ∈ stripG.localSpace r) :
    (1 / 16 : ℝ) * ∫ x in stripG.cell r, stripG.meshSize ^ (-2 : ℝ) * stripPDE.kappa x *
      ‖stripPDE.beta x‖ ^ 2 * TauCeti.W1p.value w x ^ 2 ≤
    ∫ x in stripG.cell r, stripPDE.kappa x * ‖TauCeti.W1p.gradient w x‖ ^ 2 := by
  rcases (stripG.mem_localSpace_iff r w).mp hw with ⟨u, hu⟩
  let u' : H10 unitSquare := ⟨u.1, u.2⟩
  have hu_v := stripScaled_local_val_ae r hu
  have hu_g := stripScaled_local_grad_ae r hu
  have hp := strip_cell_poincare r u'
  have hl1 : (1 / 16 : ℝ) * (∫ x in stripG.cell r, stripG.meshSize ^ (-2 : ℝ) *
      stripPDE.kappa x * ‖stripPDE.beta x‖ ^ 2 * TauCeti.W1p.value w x ^ 2) =
      (1 / 16 : ℝ) * (∫ x in (stripG.cell r : Set Domain2D),
        16 * TauCeti.W1p.value (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
          (u' : TauCeti.W1p volume unitSquare 2)) x ^ 2) := by
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hu_v] with x hx
    simp only [stripG_meshSize, stripPDE_kappa, stripPDE_beta, norm_unitE0, hx]
    rw [show (1 / 4 : ℝ) ^ (-2 : ℝ) = 16 by norm_num]
    ring
  have hl2 : (∫ x in (stripG.cell r : Set Domain2D),
      16 * TauCeti.W1p.value (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
        (u' : TauCeti.W1p volume unitSquare 2)) x ^ 2) =
      ∫ x in (stripCell r : Set Domain2D),
        16 * TauCeti.W1p.value (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
          (u' : TauCeti.W1p volume unitSquare 2)) x ^ 2 :=
    congrArg (fun S : Opens Domain2D ↦ ∫ x in (S : Set Domain2D),
      16 * TauCeti.W1p.value (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
        (u' : TauCeti.W1p volume unitSquare 2)) x ^ 2) (stripG_cell r)
  have hr1 : (∫ x in stripG.cell r, stripPDE.kappa x * ‖TauCeti.W1p.gradient w x‖ ^ 2) =
      ∫ x in (stripG.cell r : Set Domain2D),
        ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
          (u' : TauCeti.W1p volume unitSquare 2)) x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hu_g] with x hx
    rw [stripPDE_kappa, one_mul, hx]
  have hr2 : (∫ x in (stripG.cell r : Set Domain2D),
      ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
        (u' : TauCeti.W1p volume unitSquare 2)) x‖ ^ 2) =
      ∫ x in (stripCell r : Set Domain2D),
        ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
          (u' : TauCeti.W1p volume unitSquare 2)) x‖ ^ 2 :=
    congrArg (fun S : Opens Domain2D ↦ ∫ x in (S : Set Domain2D),
      ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (stripCell_le_unitSquare r)
        (u' : TauCeti.W1p volume unitSquare 2)) x‖ ^ 2) (stripG_cell r)
  rw [hl1, hl2, hr1, hr2]; exact hp

private lemma stripScaled_hbubble_coercive (t : ℝ) (r : Fin 4) (c : Fin 1 → ℝ) :
    (∫ x in stripG.cell r, ‖stripPDE.beta x‖ ^ 2 *
      (∑ j : Fin 1, c j * TauCeti.W1p.value (t • stripRes r) x) ^ 2) ≤
    4096 * ∫ x in stripG.cell r, ‖stripPDE.beta x‖ ^ 2 * stripBubble r x *
      (∑ j : Fin 1, c j * TauCeti.W1p.value (t • stripRes r) x) ^ 2 := by
  have hsm : TauCeti.W1p.value (t • stripRes r) =ᵐ[volume.restrict (stripCell r)]
      fun x ↦ t * stripPhiFun r x := by
    have hv : TauCeti.W1p.value (t • stripRes r) =ᵐ[volume.restrict (stripCell r)]
        fun x ↦ t * TauCeti.W1p.value (stripRes r) x := by
      rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
      exact Lp.coeFn_smul t _
    filter_upwards [hv, stripRes_value_ae r] with x hx1 hx2
    rw [hx1, hx2]
  have h1 : (∫ x in stripG.cell r, ‖stripPDE.beta x‖ ^ 2 *
      (∑ j : Fin 1, c j * TauCeti.W1p.value (t • stripRes r) x) ^ 2) =
      (c 0 * t) ^ 2 * ∫ x in (stripCell r : Set Domain2D), stripPhiFun r x ^ 2 := by
    rw [stripG_cell r]
    refine (integral_congr_ae ?_).trans (integral_const_mul ((c 0 * t) ^ 2) _)
    filter_upwards [hsm] with x hx
    rw [Fin.sum_univ_one, hx, stripPDE_beta, norm_unitE0]
    ring
  have h2 : (∫ x in stripG.cell r, ‖stripPDE.beta x‖ ^ 2 * stripBubble r x *
      (∑ j : Fin 1, c j * TauCeti.W1p.value (t • stripRes r) x) ^ 2) =
      (c 0 * t) ^ 2 *
        ∫ x in (stripCell r : Set Domain2D), stripBubble r x * stripPhiFun r x ^ 2 := by
    rw [stripG_cell r]
    refine (integral_congr_ae ?_).trans (integral_const_mul ((c 0 * t) ^ 2) _)
    filter_upwards [hsm] with x hx
    rw [Fin.sum_univ_one, hx, stripPDE_beta, norm_unitE0]
    ring
  rw [h1, h2]
  have hbd : (∫ x in (stripCell r : Set Domain2D), stripPhiFun r x ^ 2) ≤
      4096 * ∫ x in (stripCell r : Set Domain2D), stripBubble r x * stripPhiFun r x ^ 2 :=
    (stripCell_vol_le r).trans (by linarith [strip_bubble_ge r])
  exact (mul_le_mul_of_nonneg_left hbd (sq_nonneg _)).trans_eq (by ring)

/-- Scale-parametrized `LocalSpectralSystem stripPDE stripG` with eigenfunctions
`t • stripRes r`. -/
def stripScaledSystem (t : ℝ) (ht : 0 < t) : LocalSpectralSystem stripPDE stripG where
  numModes := fun _ ↦ 1
  hnumModes_pos := fun _ ↦ zero_lt_one
  eigenval := fun r _ ↦ stripEig r
  heigenval_nonneg := fun r _ ↦ by
    have hnn : ∀ s : Fin 4, 0 ≤ stripEig s := fun s ↦ by
      fin_cases s <;> dsimp [stripEig] <;> positivity
    exact hnn r
  eigenfun := fun r _ ↦ t • stripRes r
  heigenfun_mem := fun r _ ↦ by
    refine (stripG.mem_localSpace_iff r (t • stripRes r)).mpr ⟨t • stripPhiH10 r, ?_⟩
    change TauCeti.W1p.restrictL (stripG.hcell_le r)
      (t • (stripPhiH10 r : TauCeti.W1p volume unitSquare 2)) = t • stripRes r
    exact map_smul (TauCeti.W1p.restrictL (stripG.hcell_le r)) t _
  heigen_eq := fun r _ _ hv ↦ stripScaled_heigen_eq t r hv
  heigenfun_orth := fun _ {j j'} hne ↦ absurd (Subsingleton.elim j j') hne
  heigenfun_norm_pos := fun r _ ↦ stripScaled_heigenfun_norm_pos ht r
  spectralGap := 1 / 16
  hspectralGap_pos := by norm_num
  hspectral_bound := fun r _ hw _ ↦ stripScaled_hspectral_bound r hw
  bubble := stripBubble
  bubbleGradConst := stripBubbleMaxBound / 4
  hbubbleGrad_pos := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (by norm_num)
  bubbleInfSupConst := 4096
  hbubbleInfSup_ge_one := by norm_num
  hbubble_smooth := fun r ↦ (stripBubble_exists r).choose_spec.choose_spec.1
  hbubble_bounds := fun r x ↦
    (stripBubble_exists r).choose_spec.choose_spec.2.1 (mem_range_self x)
  hbubble_zero := fun r x hx ↦
    image_eq_zero_of_notMem_tsupport
      (fun hxt ↦ hx ((stripBubble_exists r).choose_spec.choose_spec.2.2.2.2.1 hxt))
  hbubble_tsupport := fun r ↦
    ⟨(stripBubble_exists r).choose_spec.choose_spec.2.2.2.1,
     (stripBubble_exists r).choose_spec.choose_spec.2.2.2.2.1⟩
  hbubble_grad := fun r x _ ↦ by
    have hb : ‖_root_.gradient (stripBubble r) x‖ ≤ stripBubbleBound r :=
      (stripBubble_exists r).choose_spec.choose_spec.2.2.2.2.2.2.2 x
    have hbm := stripBubbleBound_le r
    have hH : (stripG.meshSize)⁻¹ = 4 := by
      rw [stripG_meshSize]; norm_num
    rw [hH]; linarith
  hbubble_coercive := fun r c ↦ stripScaled_hbubble_coercive t r c

lemma stripScaledSystem_numModes (t : ℝ) (ht : 0 < t) (r : Fin 4) :
    (stripScaledSystem t ht).numModes r = 1 := by rfl

lemma stripScaledSystem_eigenfun (t : ℝ) (ht : 0 < t) (r : Fin 4)
    (j : Fin ((stripScaledSystem t ht).numModes r)) :
    (stripScaledSystem t ht).eigenfun r j = t • stripRes r := by rfl

lemma stripScaledSystem_rightInverseConst (t : ℝ) (ht : 0 < t) :
    (stripScaledSystem t ht).rightInverseConst =
      (stripScaledSystem 1 zero_lt_one).rightInverseConst := by
  have hm : (stripScaledSystem t ht).maxLocalEigenval =
      (stripScaledSystem 1 zero_lt_one).maxLocalEigenval := by
    rw [LocalSpectralSystem.maxLocalEigenval_def, LocalSpectralSystem.maxLocalEigenval_def]
    rfl
  rw [LocalSpectralSystem.rightInverseConst_def, LocalSpectralSystem.rightInverseConst_def, hm]
  rfl

lemma stripScaledSystem_decayFactor (t : ℝ) (ht : 0 < t) (k : ℕ) :
    (stripScaledSystem t ht).decayFactor k = (stripScaledSystem 1 zero_lt_one).decayFactor k := by
  rw [LocalSpectralSystem.decayFactor_def, LocalSpectralSystem.decayFactor_def,
    stripScaledSystem_rightInverseConst t ht]
  rfl

end StripSystemSetup

end Papers.arxiv_2203_16035
