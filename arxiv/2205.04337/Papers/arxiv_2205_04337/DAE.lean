module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.Defs
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Stationary DAE Elimination, Thermal Inertia Operator, and Reduced Energy Hilbert Space

This module resolves the stationary differential-algebraic structure of `(1.1)–(1.3)` and `(W2.1)`
in `arXiv:2205.04337` (Section 2) under standard Lean axioms: distributional second equation
`WeakEq2Dist`, continuous linear DAE solvers (`daePhiL`, `daePhiDispL`, `daePhiTempL`, `daeAccelL`),
converse `H²(0, l) ∩ H₀¹(0, l)` regularity, coercive thermal inertia operator `thermalInertiaEquiv`,
reduced Hilbert space `EnergySpace P` (`‖X‖² = 2 E(energySpaceToPhase P X)`), and smooth Dirichlet
sine eigenmodes `sineModeH20 P j`.

## Main declarations
- `WeakEq2Dist`, `daePhiL`, `daePhiDispL`, `daePhiTempL`, `daeAccelL`,
  `existsUnique_h20_of_weakEq1_and_weakEq2Dist`: stationary DAE solvers and elliptic regularity.
- `thermalInertiaL`, `thermalInertiaEquiv`: self-adjoint coercive thermal inertia operator `M`.
- `EnergySpace`, `energySpaceToPhase`, `phaseEnergyInner`: reduced energy Hilbert space.
- `sineModeH20`, `sineModeH10`, `inner_sineModeH20_eq_zero_of_ne`: Dirichlet sine eigenmodes.

## Source correspondence
- `main.tex:137-146`, `main.tex:205-213` (`(1.1)–(1.3)`, `(W2.1)`) -> `WeakEq2Dist`, `daePhiL`,
  `daeAccelL`, `existsUnique_h20_of_weakEq1_and_weakEq2Dist`, `thermalInertiaEquiv`
- `main.tex:191-204` (`\mathcal{H}` and `E(t)`) -> `phaseEnergyInner`, `EnergySpace`,
  `energySpaceToPhase`, `norm_energySpace_sq_eq_two_mul_energy`
- `main.tex:227-231` (`(W2.2)` smooth Dirichlet basis) -> `sineModeH20`, `sineModeH10`

## Formalization notes
None in the stationary DAE operators; see `WellPosedness.lean` and `README.md` for initial-data
compatibility `V(0) ∈ Set.range (energySpaceToPhase P)`.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Sobolev density, injectivity, and `H² ∩ H₀¹` sum-norm bound -/

/-- Contraction bound `‖h10ValL l u‖ ≤ ‖u‖` for the `H₀¹(0, l) → L²(0, l)` value embedding. -/
theorem norm_h10ValL_le {l : ℝ} (u : BeamH10 l) : ‖h10ValL l u‖ ≤ ‖u‖ := by
  rw [h10ValL_apply]; exact TauCeti.W1p.norm_value_le (u : BeamH1 l)
/-- Contraction bound `‖h10GradL l u‖ ≤ ‖u‖` for the `H₀¹(0, l) → L²(0, l)` weak derivative. -/
theorem norm_h10GradL_le {l : ℝ} (u : BeamH10 l) : ‖h10GradL l u‖ ≤ ‖u‖ := by
  rw [h10GradL_apply]; exact TauCeti.W1p.norm_gradient_le (u : BeamH1 l)
private def innerCompL {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : E →L[ℝ] H) (T : F →L[ℝ] H) : E →L[ℝ] F →L[ℝ] ℝ :=
  ((((innerSL ℝ).comp S).flip).comp T).flip
@[simp] private theorem innerCompL_apply {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : E →L[ℝ] H) (T : F →L[ℝ] H) (e : E) (f : F) :
    innerCompL S T e f = ⟪S e, T f⟫_ℝ := by simp [innerCompL]
/-- Vanishing of inner products against all `H₀¹(0, l)` test values forces `f = 0` in `L²(0, l)`. -/
theorem eq_zero_of_forall_inner_h10ValL_eq_zero {l : ℝ} (f : BeamL2 l)
    (hf : ∀ v : BeamH10 l, ⟪f, h10ValL l v⟫_ℝ = 0) : f = 0 := by
  have hcl : IsClosed {g : BeamL2 l | ⟪f, g⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hsub : Set.range (h10ValL l) ⊆ {g : BeamL2 l | ⟪f, g⟫_ℝ = 0} := by
    rintro _ ⟨v, rfl⟩; exact hf v
  exact inner_self_eq_zero.mp (closure_minimal hsub hcl ((denseRange_h10ValL l) f))
/-- Injectivity of `h20ValL l : H²(0, l) ∩ H₀¹(0, l) → L²(0, l)`. -/
theorem h20ValL_injective (l : ℝ) : Function.Injective (h20ValL l) := by
  rw [show (h20ValL l : BeamH20 l → BeamL2 l) = (h10ValL l) ∘ (h20ToH10L l) from
    funext fun u ↦ h20ValL_apply u]
  exact (h10ValL_injective l).comp (h20ToH10L_injective l)
/-- Explicit `H₀¹` inner product `⟪u, v⟫_{H₀¹} = ⟪u, v⟫_{L²} + ⟪u_x, v_x⟫_{L²}`. -/
theorem inner_beamH10_eq {l : ℝ} (u v : BeamH10 l) :
    ⟪u, v⟫_ℝ = ⟪h10ValL l u, h10ValL l v⟫_ℝ + ⟪h10GradL l u, h10GradL l v⟫_ℝ := by
  have hp := norm_add_sq_real u v; have hval := norm_add_sq_real (h10ValL l u) (h10ValL l v)
  have hgrad := norm_add_sq_real (h10GradL l u) (h10GradL l v); have h1 := norm_h10_sq_eq (u + v)
  rw [map_add, map_add] at h1; linarith [norm_h10_sq_eq u, norm_h10_sq_eq v]
/-- Poincaré equivalence bound `‖u‖_{H₀¹}² ≤ (poincareConst l + 1) * ‖u_x‖_{L²}²` on `H₀¹(0, l)`. -/
theorem norm_h10_sq_le_mul_grad_sq {l : ℝ} (hl : 0 < l) (u : BeamH10 l) :
    ‖u‖ ^ 2 ≤ (poincareConst l + 1) * ‖h10GradL l u‖ ^ 2 := by
  rw [norm_h10_sq_eq]; linarith [norm_h10Val_sq_le_poincareConst hl u]
/-- Density of `H²(0, l) ∩ H₀¹(0, l)` inside `H₀¹(0, l)`. -/
theorem denseRange_h20ToH10L (l : ℝ) : DenseRange (h20ToH10L l) := by
  change Dense (Set.range (h20ToH10L l))
  rw [← show (LinearMap.range (h20ToH10L l).toLinearMap : Set (BeamH10 l)) =
      Set.range (h20ToH10L l) by rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe],
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro w hw
  have hB : IsCoercive (innerSL ℝ (E := BeamH10 l)) := ⟨1, zero_lt_one, fun u ↦ by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul, sq]⟩
  obtain ⟨u, hu⟩ := hB.exists_forall_eq ((innerSL ℝ (h10ValL l w)).comp (h10ValL l))
  have hweak : ∀ v : BeamH10 l,
      ⟪h10GradL l u, h10GradL l v⟫_ℝ = -⟪h10ValL l u - h10ValL l w, h10ValL l v⟫_ℝ := fun v ↦ by
    have huv := hu v
    rw [innerSL_apply_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      inner_beamH10_eq] at huv
    rw [inner_sub_left]; linarith
  obtain ⟨U, ⟨hU_to, -⟩, -⟩ := exists_h20_of_weakLaplacian u (h10ValL l u - h10ValL l w) hweak
  have horth : ⟪u, w⟫_ℝ = 0 := hU_to ▸ hw (h20ToH10L l U) ⟨U, rfl⟩
  have hself := hu w
  rw [innerSL_apply_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq] at hself
  have hw0 : h10ValL l w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hself.symm.trans horth))
  exact h10ValL_injective l (by rw [hw0, map_zero])
/-- Density of `H²(0, l) ∩ H₀¹(0, l)` inside `L²(0, l)`. -/
theorem denseRange_h20ValL (l : ℝ) : DenseRange (h20ValL l) := by
  rw [show (h20ValL l : BeamH20 l → BeamL2 l) = (h10ValL l) ∘ (h20ToH10L l) from
    funext fun u ↦ h20ValL_apply u]
  exact (denseRange_h10ValL l).comp (denseRange_h20ToH10L l) (h10ValL l).continuous
/-- Explicit `H²(0, l)` norm bound `‖u‖ ≤ ‖u‖_{L²} + ‖u_x‖_{L²} + ‖u_{xx}‖_{L²}` on `BeamH20 l`. -/
theorem norm_beamH20_le {l : ℝ} (u : BeamH20 l) :
    ‖u‖ ≤ ‖h20ValL l u‖ + ‖h20GradL l u‖ + ‖h20LaplacianL l u‖ := by
  let smulOne : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  have hsmul_norm : ‖smulOne‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
    rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun v ↦ by
      simp [smulOne, mul_comm]
  have hderiv_eq : h20DerivH1L l u = TauCeti.Wkp.derivW1pL 0 l 2 (u : BeamH2 l) :=
    TauCeti.W1p.ext_value (by rw [value_h20DerivH1L, TauCeti.Wkp.value_derivW1pL, h20GradL_apply,
      h10GradL_apply, coe_h20ToH10L_apply])
  have hig_eq : TauCeti.Wkp.iteratedGradient 1 (u : BeamH2 l) =
      smulOne.compLpL 2 (volume.restrict (beamInterval l : Set ℝ)) (h20LaplacianL l u) := by
    apply Lp.ext
    filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae (u : BeamH2 l),
      smulOne.coeFn_compLpL (μ := volume.restrict (beamInterval l : Set ℝ)) (p := 2)
        (h20LaplacianL l u)] with x hx1 hx2
    refine ContinuousLinearMap.ext fun v ↦ ?_; rw [hx2]
    have hv : TauCeti.Wkp.iteratedGradient 1 (u : BeamH2 l) x v =
        v * TauCeti.Wkp.iteratedGradient 1 (u : BeamH2 l) x 1 := by
      simpa only [smul_eq_mul, mul_one] using
        map_smul (TauCeti.Wkp.iteratedGradient 1 (u : BeamH2 l) x) v (1 : ℝ)
    rw [hv, ← hx1, ← hderiv_eq, ← h20LaplacianL_apply u]; simp [smulOne]
  have hig_le : ‖TauCeti.Wkp.iteratedGradient 1 (u : BeamH2 l)‖ ≤ ‖h20LaplacianL l u‖ := by
    rw [hig_eq]
    have hcomp := (ContinuousLinearMap.norm_compLpL_le (p := 2)
      (μ := volume.restrict (beamInterval l : Set ℝ)) (L := smulOne)).trans hsmul_norm
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right hcomp (norm_nonneg _)).trans_eq (one_mul _))
  have hsum := TauCeti.Wkp.norm_le_sumNormTwo (u : BeamH2 l)
  rw [TauCeti.Wkp.sumNormTwo_def, show TauCeti.Wkp.value 2 (u : BeamH2 l) = h20ValL l u by
      rw [h20ValL_apply, h10ValL_apply, coe_h20ToH10L_apply, TauCeti.Wkp.value_lowerOrder_one],
    show TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u : BeamH2 l)) = h20GradL l u by
      rw [h20GradL_apply, h10GradL_apply, coe_h20ToH10L_apply]] at hsum
  exact hsum.trans (by linarith)
/-! ### Distributional `WeakEq2Dist` and stationary DAE elimination -/
/-- Distributional second variational equation for general microtemperature `w ∈ L²(0, l)`. -/
@[expose] def WeakEq2Dist (P : PorousCoefficients) (u : BeamH10 P.l) (z : BeamL2 P.l)
    (φ : BeamH10 P.l) (w : BeamL2 P.l) : Prop := ∀ φ_bar : BeamH10 P.l,
  P.J * ⟪z, h10GradL P.l φ_bar⟫_ℝ + P.δ * ⟪h10GradL P.l φ, h10GradL P.l φ_bar⟫_ℝ +
  P.b * ⟪h10GradL P.l u, h10ValL P.l φ_bar⟫_ℝ + P.ξ * ⟪h10ValL P.l φ, h10ValL P.l φ_bar⟫_ℝ -
  P.d * ⟪w, h10GradL P.l φ_bar⟫_ℝ = 0
theorem weakEq2Dist_iff (P : PorousCoefficients) (u : BeamH10 P.l) (z : BeamL2 P.l)
    (φ : BeamH10 P.l) (w : BeamL2 P.l) : WeakEq2Dist P u z φ w ↔ ∀ φ_bar : BeamH10 P.l,
      P.J * ⟪z, h10GradL P.l φ_bar⟫_ℝ + P.δ * ⟪h10GradL P.l φ, h10GradL P.l φ_bar⟫_ℝ +
      P.b * ⟪h10GradL P.l u, h10ValL P.l φ_bar⟫_ℝ + P.ξ * ⟪h10ValL P.l φ, h10ValL P.l φ_bar⟫_ℝ -
      P.d * ⟪w, h10GradL P.l φ_bar⟫_ℝ = 0 := Iff.rfl
/-- Equivalence between `WeakEq2` and `WeakEq2Dist` whenever `w = h10ValL P.l w₀` lies in `H₀¹`. -/
theorem weakEq2_iff_weakEq2Dist (P : PorousCoefficients) (u : BeamH10 P.l) (z : BeamL2 P.l)
    (φ w₀ : BeamH10 P.l) : WeakEq2 P u z φ w₀ ↔ WeakEq2Dist P u z φ (h10ValL P.l w₀) :=
  forall_congr' fun φ_bar ↦ by
    rw [inner_h10Val_h10Grad_eq_neg P.l_pos w₀ φ_bar, mul_neg, sub_neg_eq_add]
/-- Elimination of `z` from `WeakEq1` when `u = h20ToH10L P.l U` (`U ∈ H²(0, l) ∩ H₀¹(0, l)`). -/
theorem weakEq1_h20_iff (P : PorousCoefficients) (U : BeamH20 P.l) (z : BeamL2 P.l)
    (φ : BeamH10 P.l) : WeakEq1 P (h20ToH10L P.l U) z φ ↔
      z = (P.μ / P.ρ) • h20LaplacianL P.l U + (P.b / P.ρ) • h10GradL P.l φ := by
  have hρ : P.ρ ≠ 0 := P.ρ_pos.ne'
  refine ⟨fun h1 ↦ ?_, fun hz u_bar ↦ ?_⟩
  · have hdiff : P.ρ • z - P.μ • h20LaplacianL P.l U - P.b • h10GradL P.l φ = 0 :=
      eq_zero_of_forall_inner_h10ValL_eq_zero _ fun u_bar ↦ by
        have hlap := inner_h20Laplacian_h10Val_eq_neg P.l_pos U u_bar; rw [h20GradL_apply] at hlap
        simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
        linear_combination h1 u_bar - P.μ * hlap - P.b * inner_h10Val_h10Grad_eq_neg P.l_pos φ u_bar
    have hρz : P.ρ • z = P.μ • h20LaplacianL P.l U + P.b • h10GradL P.l φ := by
      simpa [sub_eq_add_neg, add_assoc] using
        congrArg (· + (P.μ • h20LaplacianL P.l U + P.b • h10GradL P.l φ)) hdiff
    have hinv := congrArg ((1 / P.ρ) • ·) hρz; simp only [smul_add, smul_smul] at hinv
    rw [one_div_mul_cancel hρ, one_smul] at hinv; simpa [div_eq_mul_inv, mul_comm] using hinv
  · rw [hz]; have hlap := inner_h20Laplacian_h10Val_eq_neg P.l_pos U u_bar
    have hφ := inner_h10Val_h10Grad_eq_neg P.l_pos φ u_bar; rw [h20GradL_apply] at hlap
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    rw [mul_add, show P.ρ * (P.μ / P.ρ * ⟪h20LaplacianL P.l U, h10ValL P.l u_bar⟫_ℝ) =
        P.μ * ⟪h20LaplacianL P.l U, h10ValL P.l u_bar⟫_ℝ by field_simp [hρ],
      show P.ρ * (P.b / P.ρ * ⟪h10GradL P.l φ, h10ValL P.l u_bar⟫_ℝ) =
        P.b * ⟪h10GradL P.l φ, h10ValL P.l u_bar⟫_ℝ by field_simp [hρ]]
    linear_combination P.μ * hlap + P.b * hφ
/-- Symmetric coercive bilinear form on `H₀¹(0, l)` obtained by eliminating `z` from `WeakEq1`. -/
def daePhiBilin (P : PorousCoefficients) : BeamH10 P.l →L[ℝ] BeamH10 P.l →L[ℝ] ℝ :=
  (P.δ + P.J * P.b / P.ρ) • innerCompL (h10GradL P.l) (h10GradL P.l) +
    P.ξ • innerCompL (h10ValL P.l) (h10ValL P.l)
@[simp] theorem daePhiBilin_apply (P : PorousCoefficients) (φ φ_bar : BeamH10 P.l) :
    daePhiBilin P φ φ_bar = (P.δ + P.J * P.b / P.ρ) * ⟪h10GradL P.l φ, h10GradL P.l φ_bar⟫_ℝ +
      P.ξ * ⟪h10ValL P.l φ, h10ValL P.l φ_bar⟫_ℝ := by simp [daePhiBilin]
/-- Strict `H₀¹`-coercivity of `daePhiBilin P`. -/
theorem isCoercive_daePhiBilin (P : PorousCoefficients) : IsCoercive (daePhiBilin P) := by
  have hδJ := add_pos P.δ_pos (div_pos (mul_pos P.J_pos P.b_pos) P.ρ_pos)
  refine ⟨min (P.δ + P.J * P.b / P.ρ) P.ξ, lt_min hδJ P.ξ_pos, fun φ ↦ ?_⟩
  rw [daePhiBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  calc min (P.δ + P.J * P.b / P.ρ) P.ξ * ‖φ‖ * ‖φ‖
      = min (P.δ + P.J * P.b / P.ρ) P.ξ * ‖h10GradL P.l φ‖ ^ 2 +
          min (P.δ + P.J * P.b / P.ρ) P.ξ * ‖h10ValL P.l φ‖ ^ 2 := by
        rw [mul_assoc, ← sq, norm_h10_sq_eq]; ring
    _ ≤ (P.δ + P.J * P.b / P.ρ) * ‖h10GradL P.l φ‖ ^ 2 + P.ξ * ‖h10ValL P.l φ‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
private def daePhiRhsL (P : PorousCoefficients) :
    (BeamH20 P.l × BeamL2 P.l) →L[ℝ] StrongDual ℝ (BeamH10 P.l) :=
  let fstL := ContinuousLinearMap.fst ℝ (BeamH20 P.l) (BeamL2 P.l)
  innerCompL (P.d • ContinuousLinearMap.snd ℝ (BeamH20 P.l) (BeamL2 P.l) -
    (P.J * P.μ / P.ρ) • (h20LaplacianL P.l).comp fstL) (h10GradL P.l) -
    P.b • innerCompL ((h20GradL P.l).comp fstL) (h10ValL P.l)
private theorem daePhiRhsL_apply (P : PorousCoefficients) (u : BeamH20 P.l) (w : BeamL2 P.l)
    (φ_bar : BeamH10 P.l) : daePhiRhsL P (u, w) φ_bar =
      ⟪P.d • w - (P.J * P.μ / P.ρ) • h20LaplacianL P.l u, h10GradL P.l φ_bar⟫_ℝ -
        P.b * ⟪h20GradL P.l u, h10ValL P.l φ_bar⟫_ℝ := (rfl)
/-- Continuous linear stationary DAE porosity solver mapping `(u, w)` to `φ ∈ H₀¹(0, l)`. -/
def daePhiL (P : PorousCoefficients) : (BeamH20 P.l × BeamL2 P.l) →L[ℝ] BeamH10 P.l :=
  (isCoercive_daePhiBilin P).solutionOfFunctional.comp (daePhiRhsL P)
/-- Defining variational equation of `daePhiL P (u, w)`. -/
theorem daePhiL_variational (P : PorousCoefficients) (u : BeamH20 P.l) (w : BeamL2 P.l)
    (φ_bar : BeamH10 P.l) :
    (P.δ + P.J * P.b / P.ρ) * ⟪h10GradL P.l (daePhiL P (u, w)), h10GradL P.l φ_bar⟫_ℝ +
      P.ξ * ⟪h10ValL P.l (daePhiL P (u, w)), h10ValL P.l φ_bar⟫_ℝ =
      ⟪P.d • w - (P.J * P.μ / P.ρ) • h20LaplacianL P.l u, h10GradL P.l φ_bar⟫_ℝ -
        P.b * ⟪h20GradL P.l u, h10ValL P.l φ_bar⟫_ℝ := by
  have h := (isCoercive_daePhiBilin P).apply_solutionOfFunctional_eq (daePhiRhsL P (u, w)) φ_bar
  rwa [daePhiBilin_apply, daePhiRhsL_apply] at h
/-- Displacement component `u ↦ daePhiL P (u, 0)` of the stationary porosity solver. -/
def daePhiDispL (P : PorousCoefficients) : BeamH20 P.l →L[ℝ] BeamH10 P.l :=
  (daePhiL P).comp (ContinuousLinearMap.inl ℝ (BeamH20 P.l) (BeamL2 P.l))
theorem daePhiDispL_apply (P : PorousCoefficients) (u : BeamH20 P.l) :
    daePhiDispL P u = daePhiL P (u, 0) := (rfl)
/-- Variational characterization of `daePhiDispL P u`. -/
theorem daePhiDispL_variational (P : PorousCoefficients) (u : BeamH20 P.l) (φ_bar : BeamH10 P.l) :
    (P.δ + P.J * P.b / P.ρ) * ⟪h10GradL P.l (daePhiDispL P u), h10GradL P.l φ_bar⟫_ℝ +
      P.ξ * ⟪h10ValL P.l (daePhiDispL P u), h10ValL P.l φ_bar⟫_ℝ =
      -(P.J * P.μ / P.ρ) * ⟪h20LaplacianL P.l u, h10GradL P.l φ_bar⟫_ℝ -
        P.b * ⟪h20GradL P.l u, h10ValL P.l φ_bar⟫_ℝ := by
  rw [daePhiDispL_apply]; simpa [inner_smul_left] using daePhiL_variational P u 0 φ_bar
/-- Microtemperature component `w ↦ daePhiL P (0, w)` of the stationary porosity solver. -/
def daePhiTempL (P : PorousCoefficients) : BeamL2 P.l →L[ℝ] BeamH10 P.l :=
  (daePhiL P).comp (ContinuousLinearMap.inr ℝ (BeamH20 P.l) (BeamL2 P.l))
theorem daePhiTempL_apply (P : PorousCoefficients) (w : BeamL2 P.l) :
    daePhiTempL P w = daePhiL P (0, w) := (rfl)
/-- Additive decomposition `daePhiL P (u, w) = daePhiDispL P u + daePhiTempL P w`. -/
theorem daePhiL_eq_add (P : PorousCoefficients) (u : BeamH20 P.l) (w : BeamL2 P.l) :
    daePhiL P (u, w) = daePhiDispL P u + daePhiTempL P w := by
  rw [daePhiDispL_apply, daePhiTempL_apply, ← map_add]; congr 1; simp
/-- Variational characterization of `daePhiTempL P w`. -/
theorem daePhiTempL_variational (P : PorousCoefficients) (w : BeamL2 P.l) (φ_bar : BeamH10 P.l) :
    (P.δ + P.J * P.b / P.ρ) * ⟪h10GradL P.l (daePhiTempL P w), h10GradL P.l φ_bar⟫_ℝ +
      P.ξ * ⟪h10ValL P.l (daePhiTempL P w), h10ValL P.l φ_bar⟫_ℝ =
      P.d * ⟪w, h10GradL P.l φ_bar⟫_ℝ := by
  rw [daePhiTempL_apply]; simpa [inner_smul_left] using daePhiL_variational P 0 w φ_bar
/-- Continuous linear stationary DAE acceleration solver `daeAccelL P (u, w)`. -/
def daeAccelL (P : PorousCoefficients) : (BeamH20 P.l × BeamL2 P.l) →L[ℝ] BeamL2 P.l :=
  (P.μ / P.ρ) • (h20LaplacianL P.l).comp (ContinuousLinearMap.fst ℝ (BeamH20 P.l) (BeamL2 P.l)) +
    (P.b / P.ρ) • (h10GradL P.l).comp (daePhiL P)
theorem daeAccelL_apply (P : PorousCoefficients) (u : BeamH20 P.l) (w : BeamL2 P.l) :
    daeAccelL P (u, w) =
      (P.μ / P.ρ) • h20LaplacianL P.l u + (P.b / P.ρ) • h10GradL P.l (daePhiL P (u, w)) := (rfl)
/-- Stationary DAE characterization of `(z, φ)` satisfying `WeakEq1` and `WeakEq2Dist`. -/
theorem weakEq1_and_weakEq2Dist_iff_dae (P : PorousCoefficients) (u : BeamH20 P.l)
    (z : BeamL2 P.l) (φ : BeamH10 P.l) (w : BeamL2 P.l) :
    (WeakEq1 P (h20ToH10L P.l u) z φ ∧ WeakEq2Dist P (h20ToH10L P.l u) z φ w) ↔
      (z = daeAccelL P (u, w) ∧ φ = daePhiL P (u, w)) := by
  rw [weakEq1_h20_iff]; constructor
  · rintro ⟨hz, h2⟩
    have hφ : φ = daePhiL P (u, w) :=
      (isCoercive_daePhiBilin P).eq_solutionOfFunctional fun φ_bar ↦ by
        have hφb := h2 φ_bar; rw [hz] at hφb
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at hφb
        change daePhiBilin P φ φ_bar = daePhiRhsL P (u, w) φ_bar
        rw [daePhiBilin_apply, daePhiRhsL_apply, h20GradL_apply]
        simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]; linear_combination hφb
    rw [hφ, ← daeAccelL_apply] at hz; exact ⟨hz, hφ⟩
  · rintro ⟨rfl, rfl⟩; refine ⟨daeAccelL_apply P u w, fun φ_bar ↦ ?_⟩
    have hvar := daePhiL_variational P u w φ_bar; rw [h20GradL_apply] at hvar; rw [daeAccelL_apply]
    simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hvar ⊢
    linear_combination hvar
/-- Unique solvability of the stationary DAE equations `WeakEq1` and `WeakEq2Dist`. -/
theorem existsUnique_dae_solution (P : PorousCoefficients) (u : BeamH20 P.l) (w : BeamL2 P.l) :
    ∃! p : BeamL2 P.l × BeamH10 P.l,
      WeakEq1 P (h20ToH10L P.l u) p.1 p.2 ∧ WeakEq2Dist P (h20ToH10L P.l u) p.1 p.2 w :=
  ⟨(daeAccelL P (u, w), daePhiL P (u, w)),
    (weakEq1_and_weakEq2Dist_iff_dae P u _ _ w).mpr ⟨rfl, rfl⟩,
    fun ⟨z, φ⟩ h ↦ Prod.ext_iff.mpr ((weakEq1_and_weakEq2Dist_iff_dae P u z φ w).mp h)⟩
/-- Converse elliptic regularity for `(u₀, z, φ, w)` satisfying `WeakEq1` and `WeakEq2Dist`. -/
theorem existsUnique_h20_of_weakEq1_and_weakEq2Dist (P : PorousCoefficients)
    {u₀ : BeamH10 P.l} {z : BeamL2 P.l} {φ : BeamH10 P.l} {w : BeamL2 P.l}
    (h1 : WeakEq1 P u₀ z φ) (h2 : WeakEq2Dist P u₀ z φ w) :
    ∃! U : BeamH20 P.l, h20ToH10L P.l U = u₀ ∧ z = daeAccelL P (U, w) ∧ φ = daePhiL P (U, w) := by
  have hμ : P.μ ≠ 0 := P.μ_pos.ne'
  have hweak : ∀ v : BeamH10 P.l, ⟪h10GradL P.l u₀, h10GradL P.l v⟫_ℝ =
      -⟪(P.ρ / P.μ) • z - (P.b / P.μ) • h10GradL P.l φ, h10ValL P.l v⟫_ℝ := fun v ↦ by
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    have hmul : P.μ * ⟪h10GradL P.l u₀, h10GradL P.l v⟫_ℝ =
        -P.ρ * ⟪z, h10ValL P.l v⟫_ℝ + P.b * ⟪h10GradL P.l φ, h10ValL P.l v⟫_ℝ := by
      linear_combination h1 v - P.b * inner_h10Val_h10Grad_eq_neg P.l_pos φ v
    calc ⟪h10GradL P.l u₀, h10GradL P.l v⟫_ℝ
        = (P.μ * ⟪h10GradL P.l u₀, h10GradL P.l v⟫_ℝ) / P.μ := by field_simp [hμ]
      _ = -(P.ρ / P.μ * ⟪z, h10ValL P.l v⟫_ℝ -
            P.b / P.μ * ⟪h10GradL P.l φ, h10ValL P.l v⟫_ℝ) := by rw [hmul]; ring
  obtain ⟨U, ⟨hU_to, -⟩, -⟩ := exists_h20_of_weakLaplacian u₀ _ hweak
  rw [← hU_to] at h1 h2; obtain ⟨hz, hφ⟩ := (weakEq1_and_weakEq2Dist_iff_dae P U z φ w).mp ⟨h1, h2⟩
  exact ⟨U, ⟨hU_to, hz, hφ⟩, fun U' hU' ↦ h20ToH10L_injective P.l (hU'.1.trans hU_to.symm)⟩

/-! ### Self-adjoint coercive thermal inertia operator `M` -/

/-- Bounded linear thermal inertia operator `M w̃ = α w̃ + d ∂_x(daePhiTempL P w̃)`. -/
def thermalInertiaL (P : PorousCoefficients) : BeamL2 P.l →L[ℝ] BeamL2 P.l :=
  P.α • ContinuousLinearMap.id ℝ (BeamL2 P.l) + P.d • (h10GradL P.l).comp (daePhiTempL P)
@[simp] theorem thermalInertiaL_apply (P : PorousCoefficients) (w : BeamL2 P.l) :
    thermalInertiaL P w = P.α • w + P.d • h10GradL P.l (daePhiTempL P w) := (rfl)
/-- Symmetric positive-definite bilinear identity for `thermalInertiaL P`. -/
theorem inner_thermalInertiaL (P : PorousCoefficients) (w w' : BeamL2 P.l) :
    ⟪thermalInertiaL P w, w'⟫_ℝ = P.α * ⟪w, w'⟫_ℝ +
      (P.δ + P.J * P.b / P.ρ) *
        ⟪h10GradL P.l (daePhiTempL P w), h10GradL P.l (daePhiTempL P w')⟫_ℝ +
      P.ξ * ⟪h10ValL P.l (daePhiTempL P w), h10ValL P.l (daePhiTempL P w')⟫_ℝ := by
  rw [thermalInertiaL_apply, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real, real_inner_comm w' (h10GradL P.l (daePhiTempL P w)),
    ← daePhiTempL_variational P w' (daePhiTempL P w),
    real_inner_comm (h10GradL P.l (daePhiTempL P w)) (h10GradL P.l (daePhiTempL P w')),
    real_inner_comm (h10ValL P.l (daePhiTempL P w)) (h10ValL P.l (daePhiTempL P w'))]; ring
/-- Symmetry of `thermalInertiaL P` on `L²(0, l)`. -/
theorem inner_thermalInertiaL_symm (P : PorousCoefficients) (w w' : BeamL2 P.l) :
    ⟪thermalInertiaL P w, w'⟫_ℝ = ⟪w, thermalInertiaL P w'⟫_ℝ := by
  conv_rhs => rw [real_inner_comm]
  rw [inner_thermalInertiaL, inner_thermalInertiaL, real_inner_comm w' w,
    real_inner_comm (h10GradL P.l (daePhiTempL P w')) (h10GradL P.l (daePhiTempL P w)),
    real_inner_comm (h10ValL P.l (daePhiTempL P w')) (h10ValL P.l (daePhiTempL P w))]
/-- Strict coercivity bound `α ‖w‖² ≤ ⟪thermalInertiaL P w, w⟫` on `L²(0, l)`. -/
theorem coercive_thermalInertiaL (P : PorousCoefficients) (w : BeamL2 P.l) :
    P.α * ‖w‖ ^ 2 ≤ ⟪thermalInertiaL P w, w⟫_ℝ := by
  rw [inner_thermalInertiaL, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  have hδJ := (add_pos P.δ_pos (div_pos (mul_pos P.J_pos P.b_pos) P.ρ_pos)).le
  linarith [mul_nonneg hδJ (sq_nonneg ‖h10GradL P.l (daePhiTempL P w)‖),
    mul_nonneg P.ξ_pos.le (sq_nonneg ‖h10ValL P.l (daePhiTempL P w)‖)]
private def thermalInertiaBilin (P : PorousCoefficients) :
    BeamL2 P.l →L[ℝ] BeamL2 P.l →L[ℝ] ℝ := (innerSL ℝ).comp (thermalInertiaL P)
private theorem isCoercive_thermalInertiaBilin (P : PorousCoefficients) :
    IsCoercive (thermalInertiaBilin P) := ⟨P.α, P.α_pos, fun w ↦ by
  change P.α * ‖w‖ * ‖w‖ ≤ ⟪thermalInertiaL P w, w⟫_ℝ
  simpa [sq, mul_assoc] using coercive_thermalInertiaL P w⟩
/-- Continuous linear equivalence `thermalInertiaEquiv P : L²(0, l) ≃L[ℝ] L²(0, l)`. -/
def thermalInertiaEquiv (P : PorousCoefficients) : BeamL2 P.l ≃L[ℝ] BeamL2 P.l :=
  (isCoercive_thermalInertiaBilin P).continuousLinearEquivOfBilin
@[simp] theorem thermalInertiaEquiv_apply (P : PorousCoefficients) (w : BeamL2 P.l) :
    thermalInertiaEquiv P w = thermalInertiaL P w :=
  ext_inner_right ℝ fun v ↦
    (isCoercive_thermalInertiaBilin P).continuousLinearEquivOfBilin_apply w v
/-- Right-inverse identity `thermalInertiaL P ((thermalInertiaEquiv P).symm f) = f`. -/
theorem thermalInertiaL_symm_apply (P : PorousCoefficients) (f : BeamL2 P.l) :
    thermalInertiaL P ((thermalInertiaEquiv P).symm f) = f := by
  rw [← thermalInertiaEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
/-- Left-inverse identity `(thermalInertiaEquiv P).symm (thermalInertiaL P w) = w`. -/
theorem thermalInertiaEquiv_symm_thermalInertiaL (P : PorousCoefficients) (w : BeamL2 P.l) :
    (thermalInertiaEquiv P).symm (thermalInertiaL P w) = w := by
  rw [← thermalInertiaEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]

/-! ### Reduced energy Hilbert space `EnergySpace P` -/

/-- Reduced energy Hilbert space for compatible differential-algebraic states `(u, v, w)`. -/
@[ext] structure EnergySpace (P : PorousCoefficients) where
  /-- Displacement `u ∈ H²(0, l) ∩ H₀¹(0, l)`. -/
  u : BeamH20 P.l
  /-- Velocity `v ∈ H₀¹(0, l)`. -/
  v : BeamH10 P.l
  /-- Microtemperature `w ∈ L²(0, l)`. -/
  w : BeamL2 P.l

namespace EnergySpace
/-- Zero state in `EnergySpace P`. -/
instance instZero (P : PorousCoefficients) : Zero (EnergySpace P) := ⟨⟨0, 0, 0⟩⟩
/-- Componentwise addition on `EnergySpace P`. -/
instance instAdd (P : PorousCoefficients) : Add (EnergySpace P) :=
  ⟨fun X Y ↦ ⟨X.u + Y.u, X.v + Y.v, X.w + Y.w⟩⟩
/-- Componentwise negation on `EnergySpace P`. -/
instance instNeg (P : PorousCoefficients) : Neg (EnergySpace P) := ⟨fun X ↦ ⟨-X.u, -X.v, -X.w⟩⟩
/-- Componentwise subtraction on `EnergySpace P`. -/
instance instSub (P : PorousCoefficients) : Sub (EnergySpace P) :=
  ⟨fun X Y ↦ ⟨X.u - Y.u, X.v - Y.v, X.w - Y.w⟩⟩
/-- Real scalar multiplication on `EnergySpace P`. -/
instance instSMul (P : PorousCoefficients) : SMul ℝ (EnergySpace P) :=
  ⟨fun c X ↦ ⟨c • X.u, c • X.v, c • X.w⟩⟩
@[simp] theorem zero_u (P : PorousCoefficients) : (0 : EnergySpace P).u = 0 := (rfl)
@[simp] theorem zero_v (P : PorousCoefficients) : (0 : EnergySpace P).v = 0 := (rfl)
@[simp] theorem zero_w (P : PorousCoefficients) : (0 : EnergySpace P).w = 0 := (rfl)
@[simp] theorem add_u {P : PorousCoefficients} (X Y : EnergySpace P) : (X + Y).u = X.u + Y.u := rfl
@[simp] theorem add_v {P : PorousCoefficients} (X Y : EnergySpace P) : (X + Y).v = X.v + Y.v := rfl
@[simp] theorem add_w {P : PorousCoefficients} (X Y : EnergySpace P) : (X + Y).w = X.w + Y.w := rfl
@[simp] theorem neg_u {P : PorousCoefficients} (X : EnergySpace P) : (-X).u = -X.u := (rfl)
@[simp] theorem neg_v {P : PorousCoefficients} (X : EnergySpace P) : (-X).v = -X.v := (rfl)
@[simp] theorem neg_w {P : PorousCoefficients} (X : EnergySpace P) : (-X).w = -X.w := (rfl)
@[simp] theorem sub_u {P : PorousCoefficients} (X Y : EnergySpace P) : (X - Y).u = X.u - Y.u := rfl
@[simp] theorem sub_v {P : PorousCoefficients} (X Y : EnergySpace P) : (X - Y).v = X.v - Y.v := rfl
@[simp] theorem sub_w {P : PorousCoefficients} (X Y : EnergySpace P) : (X - Y).w = X.w - Y.w := rfl
@[simp] theorem smul_u {P : PorousCoefficients} (c : ℝ) (X : EnergySpace P) : (c • X).u = c • X.u :=
  rfl
@[simp] theorem smul_v {P : PorousCoefficients} (c : ℝ) (X : EnergySpace P) : (c • X).v = c • X.v :=
  rfl
@[simp] theorem smul_w {P : PorousCoefficients} (c : ℝ) (X : EnergySpace P) : (c • X).w = c • X.w :=
  rfl
/-- Additive commutative group structure on `EnergySpace P`. -/
instance instAddCommGroup (P : PorousCoefficients) : AddCommGroup (EnergySpace P) where
  add_assoc _ _ _ := EnergySpace.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := EnergySpace.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := EnergySpace.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := EnergySpace.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := EnergySpace.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := EnergySpace.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _)
/-- Real vector space structure on `EnergySpace P`. -/
instance instModule (P : PorousCoefficients) : Module ℝ (EnergySpace P) where
  one_smul _ := EnergySpace.ext (one_smul ℝ _) (one_smul ℝ _) (one_smul ℝ _)
  mul_smul a b _ := EnergySpace.ext (mul_smul a b _) (mul_smul a b _) (mul_smul a b _)
  smul_zero a := EnergySpace.ext (smul_zero a) (smul_zero a) (smul_zero a)
  smul_add a _ _ := EnergySpace.ext (smul_add a _ _) (smul_add a _ _) (smul_add a _ _)
  add_smul a b _ := EnergySpace.ext (add_smul a b _) (add_smul a b _) (add_smul a b _)
  zero_smul _ := EnergySpace.ext (zero_smul ℝ _) (zero_smul ℝ _) (zero_smul ℝ _)
end EnergySpace

/-- Polarized symmetric bilinear form on `PhaseSpaceH P.l` with diagonal `2 * energy P V`. -/
@[expose] def phaseEnergyInner (P : PorousCoefficients) (V₁ V₂ : PhaseSpaceH P.l) : ℝ :=
  P.ρ * ⟪h10ValL P.l V₁.2.1, h10ValL P.l V₂.2.1⟫_ℝ +
  P.μ * ⟪h10GradL P.l V₁.1, h10GradL P.l V₂.1⟫_ℝ +
  P.δ * ⟪h10GradL P.l V₁.2.2.2.1, h10GradL P.l V₂.2.2.2.1⟫_ℝ +
  P.ξ * ⟪h10ValL P.l V₁.2.2.2.1, h10ValL P.l V₂.2.2.2.1⟫_ℝ +
  (P.J * P.ρ / P.b) * ⟪V₁.2.2.1, V₂.2.2.1⟫_ℝ +
  (P.J * P.μ / P.b) * ⟪h10GradL P.l V₁.2.1, h10GradL P.l V₂.2.1⟫_ℝ +
  P.α * ⟪V₁.2.2.2.2, V₂.2.2.2.2⟫_ℝ + P.b * (⟪h10GradL P.l V₁.1, h10ValL P.l V₂.2.2.2.1⟫_ℝ +
    ⟪h10GradL P.l V₂.1, h10ValL P.l V₁.2.2.2.1⟫_ℝ)
theorem phaseEnergyInner_def (P : PorousCoefficients) (V₁ V₂ : PhaseSpaceH P.l) :
    phaseEnergyInner P V₁ V₂ =
      P.ρ * ⟪h10ValL P.l V₁.2.1, h10ValL P.l V₂.2.1⟫_ℝ +
      P.μ * ⟪h10GradL P.l V₁.1, h10GradL P.l V₂.1⟫_ℝ +
      P.δ * ⟪h10GradL P.l V₁.2.2.2.1, h10GradL P.l V₂.2.2.2.1⟫_ℝ +
      P.ξ * ⟪h10ValL P.l V₁.2.2.2.1, h10ValL P.l V₂.2.2.2.1⟫_ℝ +
      (P.J * P.ρ / P.b) * ⟪V₁.2.2.1, V₂.2.2.1⟫_ℝ +
      (P.J * P.μ / P.b) * ⟪h10GradL P.l V₁.2.1, h10GradL P.l V₂.2.1⟫_ℝ +
      P.α * ⟪V₁.2.2.2.2, V₂.2.2.2.2⟫_ℝ +
      P.b * (⟪h10GradL P.l V₁.1, h10ValL P.l V₂.2.2.2.1⟫_ℝ +
        ⟪h10GradL P.l V₂.1, h10ValL P.l V₁.2.2.2.1⟫_ℝ) := (rfl)
/-- Diagonal evaluation `phaseEnergyInner P V V = 2 * energy P V`. -/
theorem phaseEnergyInner_self (P : PorousCoefficients) (V : PhaseSpaceH P.l) :
    phaseEnergyInner P V V = 2 * energy P V := by
  rw [← energyQuadratic_eq_energy, energyQuadratic_def]; rcases V with ⟨u, v, z, φ, w⟩
  simp only [phaseEnergyInner, real_inner_self_eq_norm_sq]; ring
/-- Symmetry of `phaseEnergyInner P` on `PhaseSpaceH P.l`. -/
theorem phaseEnergyInner_symm (P : PorousCoefficients) (V₁ V₂ : PhaseSpaceH P.l) :
    phaseEnergyInner P V₁ V₂ = phaseEnergyInner P V₂ V₁ := by
  rcases V₁ with ⟨u₁, v₁, z₁, φ₁, w₁⟩; rcases V₂ with ⟨u₂, v₂, z₂, φ₂, w₂⟩
  simp only [phaseEnergyInner, real_inner_comm (h10ValL P.l v₂) (h10ValL P.l v₁),
    real_inner_comm (h10GradL P.l u₂) (h10GradL P.l u₁),
    real_inner_comm (h10GradL P.l φ₂) (h10GradL P.l φ₁),
    real_inner_comm (h10ValL P.l φ₂) (h10ValL P.l φ₁), real_inner_comm z₂ z₁,
    real_inner_comm (h10GradL P.l v₂) (h10GradL P.l v₁), real_inner_comm w₂ w₁]; ring
/-- Left additivity of `phaseEnergyInner P`. -/
theorem phaseEnergyInner_add_left (P : PorousCoefficients) (V₁ V₂ V₃ : PhaseSpaceH P.l) :
    phaseEnergyInner P (V₁ + V₂) V₃ = phaseEnergyInner P V₁ V₃ + phaseEnergyInner P V₂ V₃ := by
  rcases V₁ with ⟨u₁, v₁, z₁, φ₁, w₁⟩; rcases V₂ with ⟨u₂, v₂, z₂, φ₂, w₂⟩
  rcases V₃ with ⟨u₃, v₃, z₃, φ₃, w₃⟩
  simp only [phaseEnergyInner, Prod.fst_add, Prod.snd_add, map_add, inner_add_left,
    inner_add_right]; ring
/-- Left homogeneity of `phaseEnergyInner P`. -/
theorem phaseEnergyInner_smul_left (P : PorousCoefficients) (c : ℝ) (V₁ V₂ : PhaseSpaceH P.l) :
    phaseEnergyInner P (c • V₁) V₂ = c * phaseEnergyInner P V₁ V₂ := by
  rcases V₁ with ⟨u₁, v₁, z₁, φ₁, w₁⟩; rcases V₂ with ⟨u₂, v₂, z₂, φ₂, w₂⟩
  simp only [phaseEnergyInner, Prod.smul_fst, Prod.smul_snd, map_smul, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]; ring
private theorem two_mul_energy_le_mul_norm_sq (P : PorousCoefficients) (V : PhaseSpaceH P.l) :
    2 * energy P V ≤ (P.ρ + P.μ + P.δ + P.ξ + (P.J * P.ρ / P.b) + (P.J * P.μ / P.b) + P.α +
      2 * P.b) * ‖V‖ ^ 2 := by
  rw [← phaseEnergyInner_self]; rcases V with ⟨u, v, z, φ, w⟩
  have hu : ‖u‖ ≤ ‖(u, v, z, φ, w)‖ := le_max_left _ _
  have hv : ‖v‖ ≤ ‖(u, v, z, φ, w)‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hz : ‖z‖ ≤ ‖(u, v, z, φ, w)‖ := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hφ : ‖φ‖ ≤ ‖(u, v, z, φ, w)‖ := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hw : ‖w‖ ≤ ‖(u, v, z, φ, w)‖ := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have sq_le {r : ℝ} (hr : 0 ≤ r) (h : r ≤ ‖(u, v, z, φ, w)‖) : r ^ 2 ≤ ‖(u, v, z, φ, w)‖ ^ 2 :=
    pow_le_pow_left₀ hr h 2
  have hcross : ⟪h10GradL P.l u, h10ValL P.l φ⟫_ℝ ≤ ‖(u, v, z, φ, w)‖ ^ 2 :=
    (real_inner_le_norm _ _).trans ((mul_le_mul ((norm_h10GradL_le u).trans hu)
      ((norm_h10ValL_le φ).trans hφ) (norm_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm)
  simp only [phaseEnergyInner, real_inner_self_eq_norm_sq]
  linarith [mul_le_mul_of_nonneg_left (sq_le (norm_nonneg _) ((norm_h10ValL_le v).trans hv))
      P.ρ_pos.le,
    mul_le_mul_of_nonneg_left (sq_le (norm_nonneg _) ((norm_h10GradL_le u).trans hu)) P.μ_pos.le,
    mul_le_mul_of_nonneg_left (sq_le (norm_nonneg _) ((norm_h10GradL_le φ).trans hφ)) P.δ_pos.le,
    mul_le_mul_of_nonneg_left (sq_le (norm_nonneg _) ((norm_h10ValL_le φ).trans hφ)) P.ξ_pos.le,
    mul_le_mul_of_nonneg_left (sq_le (norm_nonneg _) hz) P.Jρ_div_b_pos.le,
    mul_le_mul_of_nonneg_left (sq_le (norm_nonneg _) ((norm_h10GradL_le v).trans hv))
      P.Jμ_div_b_pos.le,
    mul_le_mul_of_nonneg_left (sq_le (norm_nonneg _) hw) P.α_pos.le,
    mul_le_mul_of_nonneg_left hcross (mul_pos two_pos P.b_pos).le]

private def energySpaceToPhaseₗ (P : PorousCoefficients) : EnergySpace P →ₗ[ℝ] PhaseSpaceH P.l where
  toFun X := (h20ToH10L P.l X.u, X.v, daeAccelL P (X.u, X.w), daePhiL P (X.u, X.w), X.w)
  map_add' X Y := by
    have hp : (X.u + Y.u, X.w + Y.w) = (X.u, X.w) + (Y.u, Y.w) := rfl
    simp only [EnergySpace.add_u, EnergySpace.add_v, EnergySpace.add_w, hp, map_add]; rfl
  map_smul' c X := by
    have hp : (c • X.u, c • X.w) = c • (X.u, X.w) := rfl
    simp only [EnergySpace.smul_u, EnergySpace.smul_v, EnergySpace.smul_w, hp, map_smul,
      RingHom.id_apply]; rfl
private theorem energySpaceToPhaseₗ_injective (P : PorousCoefficients) :
    Function.Injective (energySpaceToPhaseₗ P) := fun _ _ h ↦
  EnergySpace.ext (h20ToH10L_injective P.l (congrArg Prod.fst h))
    (congrArg (fun V : PhaseSpaceH P.l ↦ V.2.1) h)
    (congrArg (fun V : PhaseSpaceH P.l ↦ V.2.2.2.2) h)
private theorem energySpace_definite_aux (P : PorousCoefficients) (X : EnergySpace P)
    (h0 : phaseEnergyInner P (energySpaceToPhaseₗ P X) (energySpaceToPhaseₗ P X) = 0) : X = 0 := by
  rw [phaseEnergyInner_self] at h0
  exact energySpaceToPhaseₗ_injective P
    (((energy_eq_zero_iff P _).mp (by linarith)).trans (map_zero _).symm)
/-- Inner-product core on `EnergySpace P` induced by `phaseEnergyInner`. -/
@[instance_reducible]
def energySpaceCore (P : PorousCoefficients) : InnerProductSpace.Core ℝ (EnergySpace P) where
  inner X Y := phaseEnergyInner P (energySpaceToPhaseₗ P X) (energySpaceToPhaseₗ P Y)
  conj_inner_symm X Y := by
    simpa only [RCLike.conj_to_real] using
      phaseEnergyInner_symm P (energySpaceToPhaseₗ P Y) (energySpaceToPhaseₗ P X)
  re_inner_nonneg X := by
    simpa only [RCLike.re_to_real, phaseEnergyInner_self] using
      mul_nonneg zero_le_two (energy_nonneg P (energySpaceToPhaseₗ P X))
  definite X h0 := energySpace_definite_aux P X h0
  add_left X Y Z := by rw [map_add, phaseEnergyInner_add_left]
  smul_left X Y r := by rw [map_smul, RCLike.conj_to_real, phaseEnergyInner_smul_left]
/-- Normed additive commutative group instance on `EnergySpace P` with `‖X‖² = 2 E(X)`. -/
instance instNormedAddCommGroupEnergySpace (P : PorousCoefficients) :
    NormedAddCommGroup (EnergySpace P) := (energySpaceCore P).toNormedAddCommGroup
/-- Real inner-product space instance on `EnergySpace P` induced by `phaseEnergyInner`. -/
instance instInnerProductSpaceEnergySpace (P : PorousCoefficients) :
    InnerProductSpace ℝ (EnergySpace P) := InnerProductSpace.ofCore (energySpaceCore P).toCore
private theorem inner_energySpace_aux (P : PorousCoefficients) (X Y : EnergySpace P) :
    ⟪X, Y⟫_ℝ = phaseEnergyInner P (energySpaceToPhaseₗ P X) (energySpaceToPhaseₗ P Y) := (rfl)
private theorem norm_energySpace_sq_aux (P : PorousCoefficients) (X : EnergySpace P) :
    ‖X‖ ^ 2 = 2 * energy P (energySpaceToPhaseₗ P X) := by
  rw [← real_inner_self_eq_norm_sq, inner_energySpace_aux]
  exact phaseEnergyInner_self P (energySpaceToPhaseₗ P X)
private theorem norm_energySpace_le_norm_phase_aux (P : PorousCoefficients) (X : EnergySpace P) :
    ‖X‖ ≤ Real.sqrt
      (P.ρ + P.μ + P.δ + P.ξ + (P.J * P.ρ / P.b) + (P.J * P.μ / P.b) + P.α + 2 * P.b) *
      ‖energySpaceToPhaseₗ P X‖ := by
  have hK : 0 ≤ P.ρ + P.μ + P.δ + P.ξ + (P.J * P.ρ / P.b) + (P.J * P.μ / P.b) + P.α + 2 * P.b := by
    have := P.ρ_pos; have := P.μ_pos; have := P.δ_pos; have := P.ξ_pos
    have := P.Jρ_div_b_pos; have := P.Jμ_div_b_pos; have := P.α_pos; have := P.b_pos; positivity
  have hrt := Real.sqrt_le_sqrt
    ((norm_energySpace_sq_aux P X).le.trans (two_mul_energy_le_mul_norm_sq P _))
  rwa [Real.sqrt_sq (norm_nonneg X), Real.sqrt_mul hK, Real.sqrt_sq (norm_nonneg _)] at hrt
private abbrev energyToProdConst (P : PorousCoefficients) : ℝ :=
  (P.l + 1) * (1 / Real.sqrt (P.μ - P.b ^ 2 / P.ξ)) +
    (P.ρ / P.μ) * (1 / Real.sqrt (P.J * P.ρ / P.b)) + (P.b / P.μ) * (1 / Real.sqrt P.δ) +
    Real.sqrt (1 / P.ρ + 1 / (P.J * P.μ / P.b)) + 1 / Real.sqrt P.α
private theorem norm_prod_le_energySpace (P : PorousCoefficients) (X : EnergySpace P) :
    ‖(X.u, X.v, X.w)‖ ≤ energyToProdConst P * ‖X‖ := by
  let c_u := 1 / Real.sqrt (P.μ - P.b ^ 2 / P.ξ); let c_z := 1 / Real.sqrt (P.J * P.ρ / P.b)
  let c_φ := 1 / Real.sqrt P.δ; let c_v := Real.sqrt (1 / P.ρ + 1 / (P.J * P.μ / P.b))
  let c_w := 1 / Real.sqrt P.α; let C_U := (P.l + 1) * c_u + (P.ρ / P.μ) * c_z + (P.b / P.μ) * c_φ
  have hsq := norm_energySpace_sq_aux P X; rw [energy_def] at hsq
  change ‖X‖ ^ 2 = 2 * ((1 / 2) * (P.ρ * ‖h10ValL P.l X.v‖ ^ 2 +
    (P.J * P.ρ / P.b) * ‖daeAccelL P (X.u, X.w)‖ ^ 2 +
    (P.μ - P.b ^ 2 / P.ξ) * ‖h10GradL P.l (energySpaceToPhaseₗ P X).1‖ ^ 2 +
    (P.J * P.μ / P.b) * ‖h10GradL P.l X.v‖ ^ 2 + P.δ * ‖h10GradL P.l (daePhiL P (X.u, X.w))‖ ^ 2 +
    ‖(P.b / Real.sqrt P.ξ) • h10GradL P.l (energySpaceToPhaseₗ P X).1 +
      Real.sqrt P.ξ • h10ValL P.l (daePhiL P (X.u, X.w))‖ ^ 2 + P.α * ‖X.w‖ ^ 2)) at hsq
  rw [show h10GradL P.l (energySpaceToPhaseₗ P X).1 = h20GradL P.l X.u from
    (h20GradL_apply X.u).symm] at hsq
  have t1 := mul_nonneg P.ρ_pos.le (sq_nonneg ‖h10ValL P.l X.v‖)
  have t2 := mul_nonneg P.Jρ_div_b_pos.le (sq_nonneg ‖daeAccelL P (X.u, X.w)‖)
  have t3 := mul_nonneg P.μ_sub_b_sq_div_ξ_pos.le (sq_nonneg ‖h20GradL P.l X.u‖)
  have t4 := mul_nonneg P.Jμ_div_b_pos.le (sq_nonneg ‖h10GradL P.l X.v‖)
  have t5 := mul_nonneg P.δ_pos.le (sq_nonneg ‖h10GradL P.l (daePhiL P (X.u, X.w))‖)
  have t6 := sq_nonneg ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l X.u +
    Real.sqrt P.ξ • h10ValL P.l (daePhiL P (X.u, X.w))‖
  have t7 := mul_nonneg P.α_pos.le (sq_nonneg ‖X.w‖)
  have bnd {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hle : a * r ^ 2 ≤ ‖X‖ ^ 2) :
      r ≤ (1 / Real.sqrt a) * ‖X‖ := by
    have hrt := Real.sqrt_le_sqrt (by rw [one_div_mul_eq_div, le_div_iff₀ ha]; linarith :
      r ^ 2 ≤ (1 / a) * ‖X‖ ^ 2)
    rwa [Real.sqrt_sq hr, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one,
      Real.sqrt_one, Real.sqrt_sq (norm_nonneg X)] at hrt
  have hgu : ‖h20GradL P.l X.u‖ ≤ c_u * ‖X‖ :=
    bnd P.μ_sub_b_sq_div_ξ_pos (norm_nonneg _) (by linarith)
  have hz : ‖daeAccelL P (X.u, X.w)‖ ≤ c_z * ‖X‖ :=
    bnd P.Jρ_div_b_pos (norm_nonneg _) (by linarith)
  have hgφ : ‖h10GradL P.l (daePhiL P (X.u, X.w))‖ ≤ c_φ * ‖X‖ :=
    bnd P.δ_pos (norm_nonneg _) (by linarith)
  have hw : ‖X.w‖ ≤ c_w * ‖X‖ := bnd P.α_pos (norm_nonneg _) (by linarith)
  have hv : ‖X.v‖ ≤ c_v * ‖X‖ := by
    have hv1 : ‖h10ValL P.l X.v‖ ^ 2 ≤ (1 / P.ρ) * ‖X‖ ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ P.ρ_pos]; linarith
    have hv2 : ‖h10GradL P.l X.v‖ ^ 2 ≤ (1 / (P.J * P.μ / P.b)) * ‖X‖ ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ P.Jμ_div_b_pos]; linarith
    have hrt := Real.sqrt_le_sqrt (by rw [norm_h10_sq_eq]; linarith :
      ‖X.v‖ ^ 2 ≤ (1 / P.ρ + 1 / (P.J * P.μ / P.b)) * ‖X‖ ^ 2)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (add_nonneg (div_nonneg zero_le_one P.ρ_pos.le)
      (div_nonneg zero_le_one P.Jμ_div_b_pos.le)), Real.sqrt_sq (norm_nonneg X)] at hrt
  have hval_u : ‖h20ValL P.l X.u‖ ≤ P.l * (c_u * ‖X‖) := by
    have hp := norm_h10Val_sq_le_poincareConst P.l_pos (h20ToH10L P.l X.u)
    rw [poincareConst_def, ← h20ValL_apply, ← h20GradL_apply, ← mul_pow] at hp
    have hrt := Real.sqrt_le_sqrt hp
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg P.l_pos.le (norm_nonneg _))] at hrt
    exact hrt.trans (mul_le_mul_of_nonneg_left hgu P.l_pos.le)
  have hlap_u : ‖h20LaplacianL P.l X.u‖ ≤
      (P.ρ / P.μ) * (c_z * ‖X‖) + (P.b / P.μ) * (c_φ * ‖X‖) := by
    rw [show h20LaplacianL P.l X.u = (P.ρ / P.μ) • daeAccelL P (X.u, X.w) -
        (P.b / P.μ) • h10GradL P.l (daePhiL P (X.u, X.w)) by
      rw [daeAccelL_apply, smul_add, smul_smul, smul_smul,
        show (P.ρ / P.μ) * (P.μ / P.ρ) = 1 by field_simp [P.ρ_pos.ne', P.μ_pos.ne'],
        show (P.ρ / P.μ) * (P.b / P.ρ) = P.b / P.μ by field_simp [P.ρ_pos.ne', P.μ_pos.ne'],
        one_smul, add_sub_cancel_right]]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos P.ρ_pos P.μ_pos), abs_of_pos (div_pos P.b_pos P.μ_pos)]
    exact add_le_add (mul_le_mul_of_nonneg_left hz (div_pos P.ρ_pos P.μ_pos).le)
      (mul_le_mul_of_nonneg_left hgφ (div_pos P.b_pos P.μ_pos).le)
  have hU : ‖X.u‖ ≤ C_U * ‖X‖ := (norm_beamH20_le X.u).trans
    ((add_le_add (add_le_add hval_u hgu) hlap_u).trans_eq (by dsimp [C_U]; ring))
  change max ‖X.u‖ (max ‖X.v‖ ‖X.w‖) ≤ _
  exact (max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_of_le (norm_nonneg _) (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))))).trans
    ((add_le_add hU (add_le_add hv hw)).trans_eq (by dsimp [energyToProdConst, C_U]; ring))
private def energySpaceToProdL (P : PorousCoefficients) :
    EnergySpace P →L[ℝ] BeamH20 P.l × BeamH10 P.l × BeamL2 P.l :=
  LinearMap.mkContinuous
    { toFun := fun X : EnergySpace P ↦ (X.u, X.v, X.w), map_add' _ _ := rfl, map_smul' _ _ := rfl }
    (energyToProdConst P) (norm_prod_le_energySpace P)
private def prodToPhaseL (P : PorousCoefficients) :
    (BeamH20 P.l × BeamH10 P.l × BeamL2 P.l) →L[ℝ] PhaseSpaceH P.l :=
  let uL := ContinuousLinearMap.fst ℝ (BeamH20 P.l) (BeamH10 P.l × BeamL2 P.l)
  let vwL := ContinuousLinearMap.snd ℝ (BeamH20 P.l) (BeamH10 P.l × BeamL2 P.l)
  let vL := (ContinuousLinearMap.fst ℝ (BeamH10 P.l) (BeamL2 P.l)).comp vwL
  let wL := (ContinuousLinearMap.snd ℝ (BeamH10 P.l) (BeamL2 P.l)).comp vwL
  let uwL := uL.prod wL
  ((h20ToH10L P.l).comp uL).prod
    (vL.prod (((daeAccelL P).comp uwL).prod (((daePhiL P).comp uwL).prod wL)))
private theorem norm_energySpace_le_prod (P : PorousCoefficients)
    (p : BeamH20 P.l × BeamH10 P.l × BeamL2 P.l) :
    ‖(⟨p.1, p.2.1, p.2.2⟩ : EnergySpace P)‖ ≤
      (Real.sqrt
        (P.ρ + P.μ + P.δ + P.ξ + (P.J * P.ρ / P.b) + (P.J * P.μ / P.b) + P.α + 2 * P.b) *
        ‖prodToPhaseL P‖) * ‖p‖ := by
  let K_E := P.ρ + P.μ + P.δ + P.ξ + (P.J * P.ρ / P.b) + (P.J * P.μ / P.b) + P.α + 2 * P.b
  calc ‖(⟨p.1, p.2.1, p.2.2⟩ : EnergySpace P)‖
      ≤ Real.sqrt K_E * ‖prodToPhaseL P p‖ := norm_energySpace_le_norm_phase_aux P _
    _ ≤ Real.sqrt K_E * (‖prodToPhaseL P‖ * ‖p‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.sqrt_nonneg _)
    _ = (Real.sqrt K_E * ‖prodToPhaseL P‖) * ‖p‖ := by ring
private def prodToEnergySpaceL (P : PorousCoefficients) :
    (BeamH20 P.l × BeamH10 P.l × BeamL2 P.l) →L[ℝ] EnergySpace P :=
  LinearMap.mkContinuous
    { toFun := fun p : BeamH20 P.l × BeamH10 P.l × BeamL2 P.l ↦ EnergySpace.mk p.1 p.2.1 p.2.2
      map_add' _ _ := rfl, map_smul' _ _ := rfl } _ (norm_energySpace_le_prod P)
/-- Continuous linear Sobolev product equivalence for `EnergySpace P`. -/
def energySpaceProductEquiv (P : PorousCoefficients) :
    EnergySpace P ≃L[ℝ] BeamH20 P.l × BeamH10 P.l × BeamL2 P.l :=
  ContinuousLinearEquiv.equivOfInverse (energySpaceToProdL P) (prodToEnergySpaceL P)
    (fun X ↦ by cases X; rfl) (fun p ↦ by rcases p with ⟨u, v, w⟩; rfl)
theorem energySpaceProductEquiv_apply (P : PorousCoefficients) (X : EnergySpace P) :
    energySpaceProductEquiv P X = (X.u, X.v, X.w) := (rfl)
theorem energySpaceProductEquiv_symm_apply (P : PorousCoefficients)
    (p : BeamH20 P.l × BeamH10 P.l × BeamL2 P.l) :
    (energySpaceProductEquiv P).symm p = ⟨p.1, p.2.1, p.2.2⟩ := (rfl)
/-- `EnergySpace P` is a complete Hilbert space. -/
instance instCompleteSpaceEnergySpace (P : PorousCoefficients) : CompleteSpace (EnergySpace P) :=
  ((energySpaceProductEquiv P).isUniformEmbedding.isUniformInducing.completeSpace_congr
    (energySpaceProductEquiv P).surjective).mpr inferInstance
/-- Continuous linear displacement projection `EnergySpace P →L[ℝ] H²(0, l) ∩ H₀¹(0, l)`. -/
def energySpaceUL (P : PorousCoefficients) : EnergySpace P →L[ℝ] BeamH20 P.l :=
  (ContinuousLinearMap.fst ℝ (BeamH20 P.l) (BeamH10 P.l × BeamL2 P.l)).comp
    (energySpaceProductEquiv P).toContinuousLinearMap
theorem energySpaceUL_apply (P : PorousCoefficients) (X : EnergySpace P) :
    energySpaceUL P X = X.u := (rfl)
/-- Continuous linear velocity projection `EnergySpace P →L[ℝ] H₀¹(0, l)`. -/
def energySpaceVL (P : PorousCoefficients) : EnergySpace P →L[ℝ] BeamH10 P.l :=
  ((ContinuousLinearMap.fst ℝ (BeamH10 P.l) (BeamL2 P.l)).comp
    (ContinuousLinearMap.snd ℝ (BeamH20 P.l) (BeamH10 P.l × BeamL2 P.l))).comp
    (energySpaceProductEquiv P).toContinuousLinearMap
@[simp] theorem energySpaceVL_apply (P : PorousCoefficients) (X : EnergySpace P) :
    energySpaceVL P X = X.v := (rfl)
/-- Continuous linear microtemperature projection `EnergySpace P →L[ℝ] L²(0, l)`. -/
def energySpaceWL (P : PorousCoefficients) : EnergySpace P →L[ℝ] BeamL2 P.l :=
  ((ContinuousLinearMap.snd ℝ (BeamH10 P.l) (BeamL2 P.l)).comp
    (ContinuousLinearMap.snd ℝ (BeamH20 P.l) (BeamH10 P.l × BeamL2 P.l))).comp
    (energySpaceProductEquiv P).toContinuousLinearMap
@[simp] theorem energySpaceWL_apply (P : PorousCoefficients) (X : EnergySpace P) :
    energySpaceWL P X = X.w := (rfl)
/-- Continuous linear phase-space embedding `EnergySpace P →L[ℝ] PhaseSpaceH P.l`. -/
def energySpaceToPhase (P : PorousCoefficients) : EnergySpace P →L[ℝ] PhaseSpaceH P.l :=
  (prodToPhaseL P).comp (energySpaceProductEquiv P).toContinuousLinearMap
theorem energySpaceToPhase_apply (P : PorousCoefficients) (X : EnergySpace P) :
    energySpaceToPhase P X =
      (h20ToH10L P.l X.u, X.v, daeAccelL P (X.u, X.w), daePhiL P (X.u, X.w), X.w) := (rfl)
/-- Injectivity of `energySpaceToPhase P`. -/
theorem energySpaceToPhase_injective (P : PorousCoefficients) :
    Function.Injective (energySpaceToPhase P) := energySpaceToPhaseₗ_injective P
/-- Exact inner-product formula on `EnergySpace P` in terms of `phaseEnergyInner`. -/
theorem inner_energySpace_eq (P : PorousCoefficients) (X Y : EnergySpace P) :
    ⟪X, Y⟫_ℝ = phaseEnergyInner P (energySpaceToPhase P X) (energySpaceToPhase P Y) :=
  inner_energySpace_aux P X Y
/-- Exact energy norm identity `‖X‖² = 2 * energy P (energySpaceToPhase P X)` on `EnergySpace P`. -/
theorem norm_energySpace_sq_eq_two_mul_energy (P : PorousCoefficients) (X : EnergySpace P) :
    ‖X‖ ^ 2 = 2 * energy P (energySpaceToPhase P X) := norm_energySpace_sq_aux P X
/-- Half-norm-squared formula `energy P (energySpaceToPhase P X) = (1 / 2) * ‖X‖²`. -/
theorem energy_energySpaceToPhase_eq_half_norm_sq (P : PorousCoefficients) (X : EnergySpace P) :
    energy P (energySpaceToPhase P X) = (1 / 2 : ℝ) * ‖X‖ ^ 2 := by
  rw [norm_energySpace_sq_eq_two_mul_energy]; ring
/-- Norm bound on `EnergySpace P` in terms of the ambient phase-space norm on `PhaseSpaceH P.l`. -/
theorem norm_energySpace_le_norm_phase (P : PorousCoefficients) (X : EnergySpace P) :
    ‖X‖ ≤ Real.sqrt
      (P.ρ + P.μ + P.δ + P.ξ + (P.J * P.ρ / P.b) + (P.J * P.μ / P.b) + P.α + 2 * P.b) *
      ‖energySpaceToPhase P X‖ := norm_energySpace_le_norm_phase_aux P X
/-- Every embedded state `energySpaceToPhase P X` satisfies `WeakEq1` and `WeakEq2Dist`. -/
theorem weakEq1_and_weakEq2Dist_energySpaceToPhase (P : PorousCoefficients) (X : EnergySpace P) :
    WeakEq1 P (energySpaceToPhase P X).1 (energySpaceToPhase P X).2.2.1
        (energySpaceToPhase P X).2.2.2.1 ∧
      WeakEq2Dist P (energySpaceToPhase P X).1 (energySpaceToPhase P X).2.2.1
        (energySpaceToPhase P X).2.2.2.1 (energySpaceToPhase P X).2.2.2.2 := by
  rw [energySpaceToPhase_apply]
  exact (weakEq1_and_weakEq2Dist_iff_dae P X.u _ _ X.w).mpr ⟨rfl, rfl⟩

/-! ### Smooth Dirichlet sine eigenmodes -/
/-- Angular spatial frequency `((j + 1) π) / l` of the `j`-th Dirichlet sine mode on `(0, l)`. -/
@[expose] def sineFreq (P : PorousCoefficients) (j : ℕ) : ℝ := ((j + 1 : ℝ) * Real.pi) / P.l
theorem sineFreq_def (P : PorousCoefficients) (j : ℕ) :
    sineFreq P j = ((j + 1 : ℝ) * Real.pi) / P.l := (rfl)
private def sineProfile (P : PorousCoefficients) (j : ℕ) (x : ℝ) : ℝ := Real.sin (sineFreq P j * x)
private theorem exists_sineModeH2 (P : PorousCoefficients) (j : ℕ) :
    ∃ w : BeamH2 P.l, w ∈ beamH20Submodule P.l ∧ w ≠ 0 ∧
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo 0 P.l)] sineProfile P j ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (Ioo 0 P.l)]
        fun x ↦ -(sineFreq P j ^ 2) * sineProfile P j x := by
  let om := sineFreq P j
  have hcd : ContDiff ℝ (2 : ℕ) (sineProfile P j) :=
    (Real.contDiff_sin (n := (2 : ℕ))).comp (contDiff_const.mul contDiff_id)
  have hd1 : deriv (sineProfile P j) = fun x ↦ om * Real.cos (om * x) := funext fun x ↦
    ((Real.hasDerivAt_sin (om * x)).comp x ((hasDerivAt_id x).const_mul om)).deriv.trans (by ring)
  have hd2 : iteratedDeriv 2 (sineProfile P j) = fun x ↦ -(om ^ 2) * sineProfile P j x := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((Real.hasDerivAt_cos (om * x)).comp x
      ((hasDerivAt_id x).const_mul om)).const_mul om).deriv.trans (by dsimp [sineProfile, om]; ring)
  have hm0 : MemLp (sineProfile P j) 2 (volume.restrict (Ioo 0 P.l)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
      |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hm1 : MemLp (deriv (sineProfile P j)) 2 (volume.restrict (Ioo 0 P.l)) := by
    rw [hd1]; exact (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  obtain ⟨w, hw0, -, hw2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hcd.contDiffOn hm0 hm1
    (by rw [hd2]; exact hm0.const_mul _)
  rw [hd2] at hw2
  let u1 : BeamH1 P.l := TauCeti.Wkp.lowerOrder 1 w
  let wRep : C(Icc 0 P.l, ℝ) := ⟨fun t ↦ sineProfile P j t.val,
    Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL P.l_pos u1 = wRep := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff P.l_pos u1 wRep).mpr
    rw [show TauCeti.W1p.value u1 = TauCeti.Wkp.value 2 w from TauCeti.Wkp.value_lowerOrder_one w]
    filter_upwards [hw0, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact ht.trans (congrArg wRep (projIcc_of_mem P.l_pos.le (Ioo_subset_Icc_self hmem))).symm
  have hmem : w ∈ beamH20Submodule P.l := by
    rw [mem_beamH20Submodule_iff]
    change u1 ∈ TauCeti.w1p0Submodule volume (beamInterval P.l) 2
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2) (by norm_num) P.l_pos,
      TauCeti.W1p.intervalTraceL_apply, hrep]
    refine Prod.ext (by simp [wRep, sineProfile]) ?_; change Real.sin (sineFreq P j * P.l) = 0
    rw [sineFreq, div_mul_cancel₀ _ P.l_pos.ne',
      show (j + 1 : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; rfl, Real.sin_nat_mul_pi]
  have hne : w ≠ 0 := fun hw_zero ↦ by
    have hl_pos : 0 < P.l := P.l_pos
    let x₀ : Icc 0 P.l := ⟨P.l / (2 * (j + 1 : ℝ)),
      ⟨by positivity, div_le_self hl_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩⟩
    have h0 : TauCeti.W1p.intervalRepresentativeL P.l_pos u1 x₀ = 0 := by
      have hu0 : u1 = 0 := by
        dsimp [u1]; rw [← TauCeti.Wkp.lowerOrderL_apply, hw_zero, map_zero]; rfl
      rw [hu0, map_zero]; rfl
    rw [hrep] at h0; change Real.sin (sineFreq P j * (P.l / (2 * (j + 1 : ℝ)))) = 0 at h0
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [show sineFreq P j * (P.l / (2 * (j + 1 : ℝ))) = Real.pi / 2 by
      rw [sineFreq]; field_simp [hl_pos.ne', hj], Real.sin_pi_div_two] at h0
    exact one_ne_zero h0
  exact ⟨w, hmem, hne, hw0, hw2⟩
/-- Smooth `j`-th Dirichlet sine eigenmode `sin((j + 1) π x / l) ∈ H²(0, l) ∩ H₀¹(0, l)`. -/
def sineModeH20 (P : PorousCoefficients) (j : ℕ) : BeamH20 P.l :=
  ⟨(exists_sineModeH2 P j).choose, (exists_sineModeH2 P j).choose_spec.1⟩
/-- Every Dirichlet sine eigenmode `sineModeH20 P j` is nonzero. -/
theorem sineModeH20_ne_zero (P : PorousCoefficients) (j : ℕ) : sineModeH20 P j ≠ 0 :=
  fun h ↦ (exists_sineModeH2 P j).choose_spec.2.1 (congrArg Subtype.val h)
/-- Dirichlet Laplacian eigenvalue equation `(sineModeH20 P j)_{xx} = -ω_j² sineModeH20 P j`. -/
theorem h20LaplacianL_sineModeH20 (P : PorousCoefficients) (j : ℕ) :
    h20LaplacianL P.l (sineModeH20 P j) = -(sineFreq P j ^ 2) • h20ValL P.l (sineModeH20 P j) := by
  obtain ⟨-, -, hw0, hw2⟩ := (exists_sineModeH2 P j).choose_spec
  have hcoe : (sineModeH20 P j : BeamH2 P.l) = (exists_sineModeH2 P j).choose := rfl
  have hderiv_eq : h20DerivH1L P.l (sineModeH20 P j) =
      TauCeti.Wkp.derivW1pL 0 P.l 2 (exists_sineModeH2 P j).choose :=
    TauCeti.W1p.ext_value (by rw [value_h20DerivH1L, ← hcoe, TauCeti.Wkp.value_derivW1pL,
      h20GradL_apply, h10GradL_apply, coe_h20ToH10L_apply])
  have hval : h20ValL P.l (sineModeH20 P j) =
      TauCeti.Wkp.value 2 (exists_sineModeH2 P j).choose := by
    rw [h20ValL_apply, h10ValL_apply, coe_h20ToH10L_apply, hcoe, TauCeti.Wkp.value_lowerOrder_one]
  apply Lp.ext
  filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae (exists_sineModeH2 P j).choose, hw0, hw2,
    Lp.coeFn_smul (-(sineFreq P j ^ 2)) (h20ValL P.l (sineModeH20 P j))] with x hx1 hx0 hx2 hsm
  rw [h20LaplacianL_apply, hderiv_eq, hx1, hx2, hsm, Pi.smul_apply, smul_eq_mul, hval, hx0]
/-- `H₀¹(0, l)` image of `sineModeH20 P j`. -/
@[expose] def sineModeH10 (P : PorousCoefficients) (j : ℕ) : BeamH10 P.l :=
  h20ToH10L P.l (sineModeH20 P j)
theorem sineModeH10_apply (P : PorousCoefficients) (j : ℕ) :
    sineModeH10 P j = h20ToH10L P.l (sineModeH20 P j) := (rfl)
/-- `L²`-orthogonality of distinct Dirichlet sine eigenmodes on `(0, l)`. -/
theorem inner_sineModeH20_eq_zero_of_ne (P : PorousCoefficients) {i j : ℕ} (hij : i ≠ j) :
    ⟪h20ValL P.l (sineModeH20 P i), h20ValL P.l (sineModeH20 P j)⟫_ℝ = 0 := by
  have hi := inner_h20Laplacian_h10Val_eq_neg P.l_pos (sineModeH20 P i) (sineModeH10 P j)
  have hj := inner_h20Laplacian_h10Val_eq_neg P.l_pos (sineModeH20 P j) (sineModeH10 P i)
  rw [sineModeH10, h20LaplacianL_sineModeH20, ← h20ValL_apply, ← h20GradL_apply, inner_smul_left,
    RCLike.conj_to_real] at hi hj
  rw [real_inner_comm (h20ValL P.l (sineModeH20 P i)) (h20ValL P.l (sineModeH20 P j)),
    real_inner_comm (h20GradL P.l (sineModeH20 P i)) (h20GradL P.l (sineModeH20 P j))] at hj
  refine (mul_eq_zero.mp (by linarith : (sineFreq P i ^ 2 - sineFreq P j ^ 2) *
      ⟪h20ValL P.l (sineModeH20 P i), h20ValL P.l (sineModeH20 P j)⟫_ℝ = 0)).resolve_left fun hsq ↦
    hij ?_
  have hpos_i : 0 < sineFreq P i := div_pos (mul_pos (by positivity) Real.pi_pos) P.l_pos
  have hpos_j : 0 < sineFreq P j := div_pos (mul_pos (by positivity) Real.pi_pos) P.l_pos
  have heq : sineFreq P i = sineFreq P j := by
    simpa only [Real.sqrt_sq hpos_i.le, Real.sqrt_sq hpos_j.le] using
      congrArg Real.sqrt (sub_eq_zero.mp hsq)
  have hmul := mul_right_cancel₀ Real.pi_pos.ne' (div_left_inj₀ P.l_pos.ne' |>.mp heq)
  exact Nat.cast_injective (R := ℝ) (by linarith)
end Papers.arxiv_2205_04337
