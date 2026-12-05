module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Chertock, P. Degond, G. Dimarco, M.
   Lukáčová-Medviďová, A. Ruhi, "On a hybrid continuum-kinetic model for complex fluids",
   arXiv:2202.00327v1, https://arxiv.org/abs/2202.00327v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00327.MaxwellianMoments
public import Papers.arxiv_2202_00327.ContinuumModels

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Multiscale BGK Cell Problem, Irving–Kirkwood Stress, and Unit-Cell Moments (`arXiv:2202.00327`)

Complete, `sorry`-free, standard Lean axioms Lean 4 formalization of Sections 2.1–2.2 and the
unit-cell
integration calculus of Section 2.3 of Chertock–Degond–Dimarco–Lukáčová-Medviďová–Ruhi,
*On a hybrid continuum-kinetic model for complex fluids* (`Hybrid_complex_fluids_submitted.tex`,
lines 295–580), covering the `[-1, 1]^d` homogenization cell, `(2ℤ)^d`-periodicity, the multiscale
BGK cell problem `\eqref{cell_problem}`–`\eqref{cell_problem_3}`, the Irving–Kirkwood stress
`\eqref{eq:expressCST}`, the Chapman–Enskog expansion `\eqref{CE_Expansion}`–`\eqref{CE_HM}`,
`\eqref{CE_HM_Momentum}`, and unit-cell coordinate moments.

## Main declarations

- **Unit cell & periodicity**: `Papers.arxiv_2202_00327.unitCell` (`_def`, `mem_unitCell_iff`),
  `Papers.arxiv_2202_00327.isCompact_unitCell`, `Papers.arxiv_2202_00327.measurableSet_unitCell`,
  `Papers.arxiv_2202_00327.neg_unitCell`, `Papers.arxiv_2202_00327.volume_unitCell`,
  `Papers.arxiv_2202_00327.measureReal_unitCell`,
  `Papers.arxiv_2202_00327.norm_le_sqrt_dim_of_mem_unitCell`,
  `Papers.arxiv_2202_00327.IsTwoZPeriodic` (`_def`, `_iff`),
  `Papers.arxiv_2202_00327.isTwoZPeriodic_const`.
- **Multiscale BGK cell problem**: `Papers.arxiv_2202_00327.bgkCollisionOp` (`_def`,
  `_maxwellian`), `Papers.arxiv_2202_00327.msTransportOp` (`_def`, `_coord_eq`),
  `Papers.arxiv_2202_00327.fderiv_apply_eq_sum_single`,
  `Papers.arxiv_2202_00327.IsMultiscaleBGKSolution` (`_def`, `_iff`),
  `Papers.arxiv_2202_00327.multiscale_transport_chain_rule`,
  `Papers.arxiv_2202_00327.isMultiscaleBGKSolution_iff_cellProblem2`,
  `Papers.arxiv_2202_00327.IsMultiscaleBGKSolution.satisfies_cellProblem`.
- **Irving–Kirkwood & Chapman–Enskog**: `Papers.arxiv_2202_00327.irvingKirkwoodStress` (`_def`,
  `_apply`, `_maxwellian_eq`), `Papers.arxiv_2202_00327.ceExpansion_poly_iff`,
  `Papers.arxiv_2202_00327.ceExpansion_tendsto_eq`,
  `Papers.arxiv_2202_00327.ceFirstOrderIntegral_eq_firstOrderStressTensor`,
  `Papers.arxiv_2202_00327.ceSymmGrad` (`_def`, `_apply`),
  `Papers.arxiv_2202_00327.ceTruncatedStressMatrix` (`_def`, `_apply`),
  `Papers.arxiv_2202_00327.ceHMMIntegrand` (`_def`),
  `Papers.arxiv_2202_00327.ceTruncatedStressMatrix_eq_ceHMMIntegrand`.
- **Unit-cell moments**: `Papers.arxiv_2202_00327.integral_unitCell_const`,
  `Papers.arxiv_2202_00327.integral_unitCell_odd`,
  `Papers.arxiv_2202_00327.integral_unitCell_coord`,
  `Papers.arxiv_2202_00327.integral_unitCell_coord_mul`,
  `Papers.arxiv_2202_00327.integral_unitCell_coord_triple`,
  `Papers.arxiv_2202_00327.integrableOn_unitCell_of_continuousOn`.

## Source correspondence

Covers `Hybrid_complex_fluids_submitted.tex`, Sections 2.1–2.2 (`lines 298–549`) and unit-cell
moments in Section 2.3 (`lines 565–575`): `\eqref{cell_problem}`–`\eqref{cell_problem_3}`,
`\eqref{eq:expressCST}`, `\eqref{CE_Expansion}`–`\eqref{CE_HM}`, `\eqref{Equation_for_P}`, and
`\eqref{CE_HM_Momentum}`.

## Formalization notes

- **Line 535 note (`\eqref{CE_HM_Momentum}`)**: Restores omitted `+` between line 534 and line
  535 matching `-(T^(1,1) + T^(1,2))` from `\eqref{T1b}`.
- **Guards**: Explicitly tracks `0 < R`, `0 < T`, `0 < tauTilde` (`tauHat ≠ 0`), `α ≠ 0`, and
  non-vanishing cell density `ρ̃ ≠ 0` on `[-1, 1]^d`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2202_00327
open MeasureTheory Filter Topology
open scoped Matrix Pointwise

/-! ### 1. Unit Cell `[-1, 1]^d` and `(2ℤ)^d`-Periodicity -/
section UnitCellAndPeriodicity

/-- The `d`-dimensional unit homogenization cell `[-1, 1]^d ⊆ ℝ^d` (`lines 307, 340–346`). -/
def unitCell (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i, y i ∈ Set.Icc (-1 : ℝ) 1}

/-- Unfolding lemma for `unitCell`. -/
theorem unitCell_def (d : ℕ) :
    unitCell d = {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Set.Icc (-1 : ℝ) 1} := rfl

/-- Membership characterization for `unitCell`. -/
@[simp, grind =] theorem mem_unitCell_iff {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ unitCell d ↔ ∀ i, y i ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

private lemma unitCell_eq_preimage_ofLp (d : ℕ) :
    unitCell d = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1) := by
  ext y; simp only [unitCell_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
    true_implies]

/-- The unit cell `unitCell d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitCell (d : ℕ) : IsCompact (unitCell d) := by
  have hpi := isCompact_univ_pi fun _ : Fin d ↦ (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1))
  let hh := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph
  have heq : unitCell d = hh ⁻¹' (Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1) := by
    ext y; simp only [unitCell_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      true_implies]; rfl
  exact heq ▸ hh.isClosedEmbedding.isCompact_preimage hpi

/-- The unit cell `unitCell d` is Borel measurable in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_unitCell (d : ℕ) : MeasurableSet (unitCell d) :=
  (isCompact_unitCell d).isClosed.measurableSet

/-- Any function continuous on `unitCell d` is integrable on `unitCell d`. -/
theorem integrableOn_unitCell_of_continuousOn {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (unitCell d)) :
    IntegrableOn g (unitCell d) volume := hg.integrableOn_compact (isCompact_unitCell d)

/-- Symmetry of `unitCell d` under negation: `-unitCell d = unitCell d`. -/
theorem neg_unitCell (d : ℕ) : -unitCell d = unitCell d := by
  ext y; simp only [Set.mem_neg, mem_unitCell_iff, PiLp.neg_apply, Set.mem_Icc]
  constructor <;> intro h i <;> obtain ⟨h1, h2⟩ := h i <;> constructor <;> linarith

/-- Exact Lebesgue volume of `unitCell d`: `volume (unitCell d) = ENNReal.ofReal ((2 : ℝ) ^ d)`. -/
theorem volume_unitCell (d : ℕ) : volume (unitCell d) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
  have hvol := (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1)
  rw [(unitCell_eq_preimage_ofLp d).symm] at hvol; rw [hvol, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow zero_le_two]

/-- Exact real Lebesgue volume of `unitCell d`: `Measure.real volume (unitCell d) = (2 : ℝ) ^ d`. -/
theorem measureReal_unitCell (d : ℕ) : Measure.real volume (unitCell d) = (2 : ℝ) ^ d := by
  rw [Measure.real_def, volume_unitCell, ENNReal.toReal_ofReal (by positivity)]

/-- Euclidean norm bound on `unitCell d`: `‖y‖ ≤ √d` for all `y ∈ unitCell d`. -/
theorem norm_le_sqrt_dim_of_mem_unitCell {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ unitCell d) : ‖y‖ ≤ Real.sqrt d := by
  refine Real.le_sqrt_of_sq_le ?_; rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin d, ‖y i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]; obtain ⟨h1, h2⟩ := mem_unitCell_iff.mp hy i; nlinarith
    _ = d := by simp

/-- `(2ℤ)^d`-periodicity predicate on `EuclideanSpace ℝ (Fin d)` (`lines 307, 355`). -/
def IsTwoZPeriodic {d : ℕ} {E : Type*} (g : EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ y (n : Fin d → ℤ), g (y + WithLp.toLp 2 (fun i ↦ 2 * (n i : ℝ))) = g y

/-- Unfolding lemma for `IsTwoZPeriodic`. -/
theorem isTwoZPeriodic_def {d : ℕ} {E : Type*} (g : EuclideanSpace ℝ (Fin d) → E) :
    IsTwoZPeriodic g ↔
      ∀ y (n : Fin d → ℤ), g (y + WithLp.toLp 2 (fun i ↦ 2 * (n i : ℝ))) = g y := Iff.rfl

/-- Characterization of `IsTwoZPeriodic`. -/
@[simp, grind =] theorem isTwoZPeriodic_iff {d : ℕ} {E : Type*}
    (g : EuclideanSpace ℝ (Fin d) → E) : IsTwoZPeriodic g ↔
      ∀ y (n : Fin d → ℤ), g (y + WithLp.toLp 2 (fun i ↦ 2 * (n i : ℝ))) = g y := Iff.rfl

/-- Every constant function on `EuclideanSpace ℝ (Fin d)` is `(2ℤ)^d`-periodic. -/
theorem isTwoZPeriodic_const {d : ℕ} {E : Type*} (c : E) :
    IsTwoZPeriodic (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := fun _ _ ↦ rfl

end UnitCellAndPeriodicity

/-! ### 2. Multiscale BGK Cell Problem and Transport Chain Rule -/
section MultiscaleBGK

/-- BGK relaxation collision operator `Q(f) = -(1 / τ̃) (f - M_{(ρ̃, ũ)})` (`\eqref{BGK}`). -/
def bgkCollisionOp (d : ℕ) (R T tauTilde rhoTilde : ℝ) (uTilde : EuclideanSpace ℝ (Fin d))
    (fVal : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / tauTilde) * (fVal - maxwellian d R T rhoTilde uTilde v)

/-- Unfolding lemma for `bgkCollisionOp`. -/
theorem bgkCollisionOp_def (d : ℕ) (R T tauTilde rhoTilde : ℝ) (uTilde : EuclideanSpace ℝ (Fin d))
    (fVal : ℝ) (v : EuclideanSpace ℝ (Fin d)) : bgkCollisionOp d R T tauTilde rhoTilde uTilde
      fVal v = -(1 / tauTilde) * (fVal - maxwellian d R T rhoTilde uTilde v) := rfl

/-- The BGK collision operator vanishes identically at the local Maxwellian equilibrium. -/
@[simp, grind =] theorem bgkCollisionOp_maxwellian (d : ℕ) (R T tauTilde rhoTilde : ℝ)
    (uTilde v : EuclideanSpace ℝ (Fin d)) :
    bgkCollisionOp d R T tauTilde rhoTilde uTilde (maxwellian d R T rhoTilde uTilde v) v = 0 := by
  simp [bgkCollisionOp_def]

/-- Multiscale kinetic transport operator `α (∂_t f̃ + v · ∇_x f̃) + v · ∇_y f̃`. -/
def msTransportOp {d : ℕ} (α : ℝ) (fTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x y v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  α * (deriv (fun s ↦ fTilde (s, x, y, v)) t + fderiv ℝ (fun z ↦ fTilde (t, z, y, v)) x v) +
    fderiv ℝ (fun z ↦ fTilde (t, x, z, v)) y v

/-- Unfolding lemma for `msTransportOp`. -/
theorem msTransportOp_def {d : ℕ} (α : ℝ) (fTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x y v : EuclideanSpace ℝ (Fin d)) : msTransportOp α fTilde t x y v =
      α * (deriv (fun s ↦ fTilde (s, x, y, v)) t + fderiv ℝ (fun z ↦ fTilde (t, z, y, v)) x v) +
        fderiv ℝ (fun z ↦ fTilde (t, x, z, v)) y v := rfl

/-- Coordinate expansion of a continuous linear map on `EuclideanSpace ℝ (Fin d)` along the
standard basis `EuclideanSpace.single i 1`. -/
theorem fderiv_apply_eq_sum_single {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : EuclideanSpace ℝ (Fin d) →L[ℝ] E) (v : EuclideanSpace ℝ (Fin d)) :
    L v = ∑ i : Fin d, v i • L (EuclideanSpace.single i 1) := by
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; change v j = (WithLp.ofLp (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ))) j
    rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]
  conv_lhs => rw [hv]; simp [map_sum, map_smul]

/-- Coordinate-sum expansion of `msTransportOp` (`\eqref{cell_problem_nondimensional}`). -/
theorem msTransportOp_coord_eq {d : ℕ} (α : ℝ) (fTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x y v : EuclideanSpace ℝ (Fin d)) : msTransportOp α fTilde t x y v =
      α * (deriv (fun s ↦ fTilde (s, x, y, v)) t + ∑ i : Fin d, v i * fderiv ℝ
        (fun z ↦ fTilde (t, z, y, v)) x (EuclideanSpace.single i 1)) + ∑ i : Fin d,
        v i * fderiv ℝ (fun z ↦ fTilde (t, x, z, v)) y (EuclideanSpace.single i 1) := by
  rw [msTransportOp_def]; simp only [fderiv_apply_eq_sum_single _ v, smul_eq_mul]

/-- Solution predicate for `\eqref{cell_problem_3}` (`lines 331–335`) with `(2ℤ)^d`-periodicity
in `y` (`line 355`) and `(t, x, y)`-differentiability. -/
def IsMultiscaleBGKSolution {d : ℕ} (R T α tauTilde : ℝ) (fTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (rhoTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < R ∧ 0 < T ∧ 0 < tauTilde ∧ (∀ t x v, IsTwoZPeriodic (fun y ↦ fTilde (t, x, y, v))) ∧
  (∀ t x y v, DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ fTilde (q.1, q.2.1, q.2.2, v)) (t, x, y)) ∧
  (∀ t x y v, msTransportOp α fTilde t x y v = bgkCollisionOp d R T tauTilde
    (rhoTilde (t, x, y)) (uTilde (t, x, y)) (fTilde (t, x, y, v)) v)

/-- Unfolding lemma for `IsMultiscaleBGKSolution`. -/
theorem isMultiscaleBGKSolution_def {d : ℕ} (R T α tauTilde : ℝ) (fTilde : ℝ ×
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (rhoTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (uTilde : ℝ ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsMultiscaleBGKSolution R T α tauTilde fTilde rhoTilde uTilde ↔
      0 < R ∧ 0 < T ∧ 0 < tauTilde ∧ (∀ t x v, IsTwoZPeriodic (fun y ↦ fTilde (t, x, y, v))) ∧
      (∀ t x y v, DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦ fTilde (q.1, q.2.1, q.2.2, v)) (t, x, y)) ∧
      (∀ t x y v, msTransportOp α fTilde t x y v = bgkCollisionOp d R T tauTilde
        (rhoTilde (t, x, y)) (uTilde (t, x, y)) (fTilde (t, x, y, v)) v) := Iff.rfl

/-- Characterization of `IsMultiscaleBGKSolution`. -/
@[simp, grind =] theorem isMultiscaleBGKSolution_iff {d : ℕ} (R T α tauTilde : ℝ)
    (fTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ) (rhoTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ) (uTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsMultiscaleBGKSolution R T α tauTilde fTilde rhoTilde uTilde ↔
      0 < R ∧ 0 < T ∧ 0 < tauTilde ∧ (∀ t x v, IsTwoZPeriodic (fun y ↦ fTilde (t, x, y, v))) ∧
      (∀ t x y v, DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦ fTilde (q.1, q.2.1, q.2.2, v)) (t, x, y)) ∧
      (∀ t x y v, msTransportOp α fTilde t x y v = bgkCollisionOp d R T tauTilde
        (rhoTilde (t, x, y)) (uTilde (t, x, y)) (fTilde (t, x, y, v)) v) := Iff.rfl

/-- Exact multiscale transport chain rule (`lines 306–314`) for
`f(t, x, v) = fTilde(t, x, α⁻¹ • x, v)`. -/
theorem multiscale_transport_chain_rule {d : ℕ} (α : ℝ)
    (fTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x v : EuclideanSpace ℝ (Fin d))
    (hdiff : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ fTilde (t, p.1, p.2, v)) (x, α⁻¹ • x)) :
    let f : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ fTilde (q.1, q.2.1, α⁻¹ • q.2.1, q.2.2)
    deriv (fun s ↦ f (s, x, v)) t + fderiv ℝ (fun z ↦ f (t, z, v)) x v =
      deriv (fun s ↦ fTilde (s, x, α⁻¹ • x, v)) t +
        fderiv ℝ (fun z ↦ fTilde (t, z, α⁻¹ • x, v)) x v +
        α⁻¹ * fderiv ℝ (fun z ↦ fTilde (t, x, z, v)) (α⁻¹ • x) v := by
  intro f; let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ fTilde (t, p.1, p.2, v)
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (z, α⁻¹ • z)
  have hφ : HasFDerivAt φ ((ContinuousLinearMap.id ℝ _).prod
      (α⁻¹ • ContinuousLinearMap.id ℝ _)) x :=
    (hasFDerivAt_id x).prodMk ((hasFDerivAt_id x).const_smul α⁻¹)
  have hcomp : HasFDerivAt (g ∘ φ) _ x := hdiff.hasFDerivAt.comp x hφ
  have hx1 : HasFDerivAt (g ∘ fun z ↦ (z, α⁻¹ • x))
      ((fderiv ℝ g (x, α⁻¹ • x)).comp ((ContinuousLinearMap.id ℝ _).prod 0)) x :=
    hdiff.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (α⁻¹ • x) x))
  have hy1 : HasFDerivAt (g ∘ fun z ↦ (x, z)) ((fderiv ℝ g (x, α⁻¹ • x)).comp
      ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).prod
        (ContinuousLinearMap.id ℝ _))) (α⁻¹ • x) := hdiff.hasFDerivAt.comp (α⁻¹ • x)
    ((hasFDerivAt_const x (α⁻¹ • x)).prodMk (hasFDerivAt_id (α⁻¹ • x)))
  change deriv (fun s ↦ f (s, x, v)) t + fderiv ℝ (g ∘ φ) x v = deriv (fun s ↦
      fTilde (s, x, α⁻¹ • x, v)) t + fderiv ℝ (g ∘ fun z ↦ (z, α⁻¹ • x)) x v +
    α⁻¹ * fderiv ℝ (g ∘ fun z ↦ (x, z)) (α⁻¹ • x) v
  rw [hcomp.fderiv, hx1.fderiv, hy1.fderiv]; simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply, zero_apply]
  rw [show (v, α⁻¹ • v) = (v, (0 : EuclideanSpace ℝ (Fin d))) + α⁻¹ •
    ((0 : EuclideanSpace ℝ (Fin d)), v) by ext <;> simp, map_add, map_smul, smul_eq_mul, add_assoc]

/-- Equivalence between `\eqref{cell_problem_3}` and `\eqref{cell_problem_2}` (`lines 310–314`). -/
theorem isMultiscaleBGKSolution_iff_cellProblem2 {d : ℕ} {R T α tauTilde : ℝ} (hα : α ≠ 0)
    (fTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ) (rhoTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ) (uTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsMultiscaleBGKSolution R T α tauTilde fTilde rhoTilde uTilde ↔
      0 < R ∧ 0 < T ∧ 0 < tauTilde ∧ (∀ t x v, IsTwoZPeriodic (fun y ↦ fTilde (t, x, y, v))) ∧
      (∀ t x y v, DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦ fTilde (q.1, q.2.1, q.2.2, v)) (t, x, y)) ∧
      (∀ t x y v, deriv (fun s ↦ fTilde (s, x, y, v)) t +
          fderiv ℝ (fun z ↦ fTilde (t, z, y, v)) x v +
          α⁻¹ * fderiv ℝ (fun z ↦ fTilde (t, x, z, v)) y v =
        (1 / α) * bgkCollisionOp d R T tauTilde (rhoTilde (t, x, y)) (uTilde (t, x, y))
          (fTilde (t, x, y, v)) v) := by
  rw [isMultiscaleBGKSolution_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₄_congr fun t x y v ↦ ?_
  rw [msTransportOp_def]; constructor <;> intro h
  · have hm := congrArg (fun r ↦ α⁻¹ * r) h
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hα, one_mul] at hm; rw [one_div]; exact hm
  · have hm := congrArg (fun r ↦ α * r) h
    rw [mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hα, one_mul,
      ← mul_assoc, mul_one_div_cancel hα, one_mul] at hm; linarith

/-- Any solution of `\eqref{cell_problem_3}` (`α ≠ 0`) solves `\eqref{cell_problem}` via
`f(t, x, v) = fTilde(t, x, α⁻¹ • x, v)`. -/
theorem IsMultiscaleBGKSolution.satisfies_cellProblem {d : ℕ} {R T α tauTilde : ℝ} (hα : α ≠ 0)
    {fTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ} {rhoTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ} {uTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsol : IsMultiscaleBGKSolution R T α tauTilde fTilde rhoTilde uTilde)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    let f : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ fTilde (q.1, q.2.1, α⁻¹ • q.2.1, q.2.2)
    deriv (fun s ↦ f (s, x, v)) t + fderiv ℝ (fun z ↦ f (t, z, v)) x v =
      (1 / α) * bgkCollisionOp d R T tauTilde (rhoTilde (t, x, α⁻¹ • x))
        (uTilde (t, x, α⁻¹ • x)) (f (t, x, v)) v := by
  obtain ⟨_, _, _, _, hdiff, hpde⟩ :=
    (isMultiscaleBGKSolution_iff_cellProblem2 hα fTilde rhoTilde uTilde).mp hsol
  have hxy := (hdiff t x (α⁻¹ • x) v).comp (x, α⁻¹ • x)
    ((differentiableAt_const t).prodMk differentiableAt_id)
  simpa only [multiscale_transport_chain_rule α fTilde t x v hxy] using hpde t x (α⁻¹ • x) v

end MultiscaleBGK

/-! ### 3. Irving–Kirkwood Stress, Chapman–Enskog Expansion, and `(CE_HM_Momentum)` -/
section IrvingKirkwoodAndChapmanEnskog

/-- Homogenized Cauchy stress tensor reconstructed by `\eqref{eq:expressCST}` (`lines 340–342`). -/
def irvingKirkwoodStress {d : ℕ} (fTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  -(1 / (2 : ℝ) ^ d) • Matrix.of fun i j ↦ ∫ y in unitCell d, ∫ v : EuclideanSpace ℝ (Fin d),
    (v j - uTilde (p.1, p.2, y) j) * (v i - uTilde (p.1, p.2, y) i) * fTilde (p.1, p.2, y, v)

/-- Unfolding lemma for `irvingKirkwoodStress`. -/
theorem irvingKirkwoodStress_def {d : ℕ} (fTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (uTilde : ℝ ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : irvingKirkwoodStress fTilde uTilde p =
      -(1 / (2 : ℝ) ^ d) • Matrix.of fun i j ↦ ∫ y in unitCell d, ∫ v : EuclideanSpace ℝ (Fin d),
        (v j - uTilde (p.1, p.2, y) j) * (v i - uTilde (p.1, p.2, y) i) *
          fTilde (p.1, p.2, y, v) := rfl

/-- Entrywise evaluation of `irvingKirkwoodStress`. -/
@[simp, grind =] theorem irvingKirkwoodStress_apply {d : ℕ} (fTilde : ℝ ×
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    irvingKirkwoodStress fTilde uTilde p i j = -(1 / (2 : ℝ) ^ d) * ∫ y in unitCell d,
      ∫ v : EuclideanSpace ℝ (Fin d), (v j - uTilde (p.1, p.2, y) j) *
        (v i - uTilde (p.1, p.2, y) i) * fTilde (p.1, p.2, y, v) := by
  simp [irvingKirkwoodStress_def]

/-- At `fTilde = M_{(ρ̃, ũ)}`, `irvingKirkwoodStress` equals the average of
`-leadingStressTensor`. -/
theorem irvingKirkwoodStress_maxwellian_eq {d : ℕ} (R T : ℝ)
    (rhoTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    irvingKirkwoodStress (fun q ↦ maxwellian d R T (rhoTilde (q.1, q.2.1, q.2.2.1))
        (uTilde (q.1, q.2.1, q.2.2.1)) q.2.2.2) uTilde p =
      -(1 / (2 : ℝ) ^ d) • Matrix.of fun i j ↦ ∫ y in unitCell d,
        leadingStressTensor d R T (rhoTilde (p.1, p.2, y)) (uTilde (p.1, p.2, y)) i j := by
  ext i j; simp [leadingStressTensor_def]

private lemma msTransportOp_linear_comb {d : ℕ} (α ε : ℝ) (f0 f1 : ℝ × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x y v : EuclideanSpace ℝ (Fin d))
    (hf0 : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ f0 (q.1, q.2.1, q.2.2, v)) (t, x, y))
    (hf1 : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ f1 (q.1, q.2.1, q.2.2, v)) (t, x, y)) :
    msTransportOp α (fun q ↦ f0 q + ε * f1 q) t x y v =
      msTransportOp α f0 t x y v + ε * msTransportOp α f1 t x y v := by
  let F0 : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ f0 (q.1, q.2.1, q.2.2, v)
  let F1 : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ f1 (q.1, q.2.1, q.2.2, v)
  have ht0 : DifferentiableAt ℝ (F0 ∘ fun s ↦ (s, (x, y))) t :=
    hf0.comp t (differentiableAt_id.prodMk (differentiableAt_const (x, y)))
  have ht1 : DifferentiableAt ℝ (F1 ∘ fun s ↦ (s, (x, y))) t :=
    hf1.comp t (differentiableAt_id.prodMk (differentiableAt_const (x, y)))
  have hx0 : DifferentiableAt ℝ (F0 ∘ fun z ↦ (t, z, y)) x := hf0.comp x
    ((differentiableAt_const t).prodMk (differentiableAt_id.prodMk (differentiableAt_const y)))
  have hx1 : DifferentiableAt ℝ (F1 ∘ fun z ↦ (t, z, y)) x := hf1.comp x
    ((differentiableAt_const t).prodMk (differentiableAt_id.prodMk (differentiableAt_const y)))
  have hy0 : DifferentiableAt ℝ (F0 ∘ fun z ↦ (t, x, z)) y := hf0.comp y
    ((differentiableAt_const t).prodMk ((differentiableAt_const x).prodMk differentiableAt_id))
  have hy1 : DifferentiableAt ℝ (F1 ∘ fun z ↦ (t, x, z)) y := hf1.comp y
    ((differentiableAt_const t).prodMk ((differentiableAt_const x).prodMk differentiableAt_id))
  dsimp only [Function.comp_def, F0, F1] at ht0 ht1 hx0 hx1 hy0 hy1
  rw [msTransportOp_def, msTransportOp_def, msTransportOp_def, deriv_fun_add ht0 (ht1.const_mul ε),
    deriv_const_mul ε ht1, (hx0.hasFDerivAt.fun_add (hx1.hasFDerivAt.const_mul ε)).fderiv,
    (hy0.hasFDerivAt.fun_add (hy1.hasFDerivAt.const_mul ε)).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- Exact polynomial-in-`ε` Chapman–Enskog equivalence (`\eqref{CE_Expansion}` +
`\eqref{cell_problem_nondimensional}` ↔ `\eqref{CE_HM}`, `lines 368–386`). -/
theorem ceExpansion_poly_iff {d : ℕ} (R T α tauHat : ℝ) (hτ : tauHat ≠ 0)
    (f0 f1 : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ) (rhoTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ) (uTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x y v : EuclideanSpace ℝ (Fin d))
    (hf0 : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ f0 (q.1, q.2.1, q.2.2, v)) (t, x, y))
    (hf1 : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ f1 (q.1, q.2.1, q.2.2, v)) (t, x, y)) :
    (f0 (t, x, y, v) = maxwellian d R T (rhoTilde (t, x, y)) (uTilde (t, x, y)) v ∧
        f1 (t, x, y, v) = -tauHat * msTransportOp α f0 t x y v) ↔
      ∀ ε : ℝ, ε ≠ 0 → msTransportOp α (fun q ↦ f0 q + ε * f1 q) t x y v -
        bgkCollisionOp d R T (ε * tauHat) (rhoTilde (t, x, y)) (uTilde (t, x, y))
          (f0 (t, x, y, v) + ε * f1 (t, x, y, v)) v = ε * msTransportOp α f1 t x y v := by
  constructor
  · rintro ⟨h0, h1⟩ ε hε
    rw [msTransportOp_linear_comb α ε f0 f1 t x y v hf0 hf1, bgkCollisionOp_def, h0, h1]
    field_simp [mul_ne_zero hε hτ]; ring
  · intro hpoly
    have hlin : ∀ ε : ℝ, ε ≠ 0 →
        (f0 (t, x, y, v) - maxwellian d R T (rhoTilde (t, x, y)) (uTilde (t, x, y)) v) +
          ε * (f1 (t, x, y, v) + tauHat * msTransportOp α f0 t x y v) = 0 := fun ε hε ↦ by
      have hp := hpoly ε hε
      rw [msTransportOp_linear_comb α ε f0 f1 t x y v hf0 hf1, bgkCollisionOp_def] at hp
      have hm := congrArg (fun r ↦ (ε * tauHat) * r) hp
      have hετ : ε * tauHat ≠ 0 := mul_ne_zero hε hτ
      have hcancel : (ε * tauHat) * (-(1 / (ε * tauHat)) * (f0 (t, x, y, v) + ε * f1 (t, x, y, v) -
          maxwellian d R T (rhoTilde (t, x, y)) (uTilde (t, x, y)) v)) = -(f0 (t, x, y, v) +
          ε * f1 (t, x, y, v) - maxwellian d R T (rhoTilde (t, x, y)) (uTilde (t, x, y)) v) := by
        field_simp [hετ]
      rw [mul_sub, hcancel] at hm; linarith
    have hpos := hlin 1 one_ne_zero; have hneg := hlin (-1) (neg_ne_zero.mpr one_ne_zero)
    constructor <;> linarith

/-- Asymptotic Chapman–Enskog derivation at `ε = 0` (`\eqref{CE_Expansion}` +
`\eqref{cell_problem_nondimensional}` → `\eqref{CE_HM}`, `lines 368–386`). -/
theorem ceExpansion_tendsto_eq {d : ℕ} {R T : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (α : ℝ)
    {tauHat : ℝ} (hτ : tauHat ≠ 0) (fEps : ℝ → ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (rhoEps : ℝ → ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (uEps : ℝ → ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (t : ℝ) (x y v : EuclideanSpace ℝ (Fin d)) {f1 : ℝ}
    (hf_deriv : HasDerivAt (fun ε ↦ fEps ε (t, x, y, v)) f1 0)
    (hρ_deriv : HasDerivAt (fun ε ↦ rhoEps ε (t, x, y)) 0 0)
    (hu_deriv : HasDerivAt (fun ε ↦ uEps ε (t, x, y)) 0 0)
    (hD_lim : Tendsto (fun ε ↦ msTransportOp α (fEps ε) t x y v) (𝓝[≠] 0)
      (𝓝 (msTransportOp α (fEps 0) t x y v)))
    (hpde : ∀ᶠ ε in 𝓝[≠] 0, msTransportOp α (fEps ε) t x y v =
      bgkCollisionOp d R T (ε * tauHat) (rhoEps ε (t, x, y)) (uEps ε (t, x, y))
        (fEps ε (t, x, y, v)) v) :
    fEps 0 (t, x, y, v) = maxwellian d R T (rhoEps 0 (t, x, y)) (uEps 0 (t, x, y)) v ∧
      f1 = -tauHat * msTransportOp α (fEps 0) t x y v := by
  have hM_deriv : HasDerivAt
      (fun ε ↦ maxwellian d R T (rhoEps ε (t, x, y)) (uEps ε (t, x, y)) v) 0 0 := by
    refine ((hasFDerivAt_maxwellian_comp hR hT hρ_deriv.hasFDerivAt
      hu_deriv.hasFDerivAt v).hasDerivAt).congr_deriv ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, smul_eq_mul, mul_zero, zero_add]; simp
  let g : ℝ → ℝ := fun ε ↦
    fEps ε (t, x, y, v) - maxwellian d R T (rhoEps ε (t, x, y)) (uEps ε (t, x, y)) v
  have hg_deriv : HasDerivAt g f1 0 := by simpa [g] using hf_deriv.fun_sub hM_deriv
  have hg_eq : ∀ᶠ ε in 𝓝[≠] 0, g ε = -(ε * tauHat) * msTransportOp α (fEps ε) t x y v := by
    filter_upwards [hpde, self_mem_nhdsWithin] with ε hε_pde hε_ne
    have hε0 : ε ≠ 0 := hε_ne; have hετ : ε * tauHat ≠ 0 := mul_ne_zero hε0 hτ
    rw [bgkCollisionOp_def] at hε_pde; have hm := congrArg (fun r ↦ -(ε * tauHat) * r) hε_pde
    change g ε = -(ε * tauHat) * msTransportOp α (fEps ε) t x y v
    dsimp only [g]; rw [hm]; field_simp [hετ]
  have hg_lim0 : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε ↦ -(ε * tauHat) * msTransportOp α (fEps ε) t x y v)
        (𝓝[≠] 0) (𝓝 (-(0 * tauHat) * msTransportOp α (fEps 0) t x y v)) :=
      ((tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).mul
        tendsto_const_nhds).neg.mul hD_lim
    simp only [zero_mul, neg_zero] at h1; exact h1.congr' (hg_eq.mono fun _ h ↦ h.symm)
  have hg0 : g 0 = 0 :=
    tendsto_nhds_unique (hg_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hg_lim0
  have hslope : Tendsto (fun ε ↦ g ε / ε) (𝓝[≠] 0) (𝓝 f1) :=
    hg_deriv.tendsto_slope_zero.congr fun ε ↦ by simp [g, hg0, div_eq_inv_mul]
  have hrhs_lim : Tendsto (fun ε ↦ g ε / ε) (𝓝[≠] 0)
      (𝓝 (-tauHat * msTransportOp α (fEps 0) t x y v)) := by
    refine (tendsto_const_nhds.mul hD_lim).congr' ?_
    filter_upwards [hg_eq, self_mem_nhdsWithin] with ε hε hε_ne
    have hε0 : ε ≠ 0 := hε_ne; rw [hε]; field_simp [hε0]
  exact ⟨sub_eq_zero.mp hg0, tendsto_nhds_unique hslope hrhs_lim⟩

private lemma deriv_coord_eq {d : ℕ} {u_fn : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hu : DifferentiableAt ℝ u_fn t) (m : Fin d) : deriv u_fn t m = deriv (fun s ↦ u_fn s m) t :=
  ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (u_fn t) m).comp_hasDerivAt t hu.hasDerivAt).deriv.symm

private lemma fderiv_coord_eq {d : ℕ} {u_fn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x δx : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u_fn x) (m : Fin d) :
    fderiv ℝ u_fn x δx m = fderiv ℝ (fun z ↦ u_fn z m) x δx :=
  congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L δx)
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (u_fn x) m).comp x hu.hasFDerivAt).fderiv.symm

/-- Connects dominated differentiation under `∫_v` (`MaxwellianMoments`) and `\eqref{T1}`
(`lines 421–425`) to `firstOrderStressTensor`. -/
theorem ceFirstOrderIntegral_eq_firstOrderStressTensor {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (eps tauHat alpha : ℝ) (rhoTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (hρ : ContDiffAt ℝ 1 rhoTilde (t, x, y))
    (hu : ContDiffAt ℝ 1 uTilde (t, x, y)) (hρ0 : rhoTilde (t, x, y) ≠ 0) (i j : Fin d) :
    let ρ₀ := rhoTilde (t, x, y); let u₀ := uTilde (t, x, y)
    let dtρ := deriv (fun s ↦ rhoTilde (s, x, y)) t
    let dtu := fun m ↦ deriv (fun s ↦ uTilde (s, x, y) m) t
    let gradXρ := fun l ↦ fderiv ℝ (fun z ↦ rhoTilde (t, z, y)) x (EuclideanSpace.single l 1)
    let gradYρ := fun l ↦ fderiv ℝ (fun z ↦ rhoTilde (t, x, z)) y (EuclideanSpace.single l 1)
    let jacXu := Matrix.of fun m l ↦
      fderiv ℝ (fun z ↦ uTilde (t, z, y) m) x (EuclideanSpace.single l 1)
    let jacYu := Matrix.of fun m l ↦
      fderiv ℝ (fun z ↦ uTilde (t, x, z) m) y (EuclideanSpace.single l 1)
    (-(tauHat * eps) * (alpha * (deriv (fun s ↦ ∫ v : EuclideanSpace ℝ (Fin d),
        (v j - u₀ j) * (v i - u₀ i) *
          maxwellian d R T (rhoTilde (s, x, y)) (uTilde (s, x, y)) v) t +
        ∑ l : Fin d, fderiv ℝ (fun z ↦ ∫ v : EuclideanSpace ℝ (Fin d),
          (v j - u₀ j) * (v i - u₀ i) * v l *
            maxwellian d R T (rhoTilde (t, z, y)) (uTilde (t, z, y)) v) x
          (EuclideanSpace.single l 1)) +
        ∑ l : Fin d, fderiv ℝ (fun z ↦ ∫ v : EuclideanSpace ℝ (Fin d),
          (v j - u₀ j) * (v i - u₀ i) * v l *
            maxwellian d R T (rhoTilde (t, x, z)) (uTilde (t, x, z)) v) y
          (EuclideanSpace.single l 1)) =
      firstOrderStressTensor d R T eps tauHat alpha ρ₀ u₀ dtρ dtu
        gradXρ gradYρ jacXu jacYu i j) ∧
    (-(tauHat * eps) * ∫ v : EuclideanSpace ℝ (Fin d),
        (v j - u₀ j) * (v i - u₀ i) * msTransportOp alpha (fun q ↦ maxwellian d R T
          (rhoTilde (q.1, q.2.1, q.2.2.1)) (uTilde (q.1, q.2.1, q.2.2.1)) q.2.2.2) t x y v =
      firstOrderStressTensor d R T eps tauHat alpha ρ₀ u₀ dtρ dtu
        gradXρ gradYρ jacXu jacYu i j) := by
  intro ρ₀ u₀ dtρ dtu gradXρ gradYρ jacXu jacYu
  have hρ_t : ContDiffAt ℝ 1 (fun s ↦ rhoTilde (s, x, y)) t :=
    hρ.comp t (contDiffAt_id.prodMk contDiffAt_const)
  have hu_t : ContDiffAt ℝ 1 (fun s ↦ uTilde (s, x, y)) t :=
    hu.comp t (contDiffAt_id.prodMk contDiffAt_const)
  have hρ_x : ContDiffAt ℝ 1 (fun z ↦ rhoTilde (t, z, y)) x :=
    hρ.comp x (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have hu_x : ContDiffAt ℝ 1 (fun z ↦ uTilde (t, z, y)) x :=
    hu.comp x (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have hρ_y : ContDiffAt ℝ 1 (fun z ↦ rhoTilde (t, x, z)) y :=
    hρ.comp y (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  have hu_y : ContDiffAt ℝ 1 (fun z ↦ uTilde (t, x, z)) y :=
    hu.comp y (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  have hdtu_eq : ∀ m, deriv (fun s ↦ uTilde (s, x, y)) t m = dtu m :=
    fun m ↦ deriv_coord_eq (hu_t.differentiableAt one_ne_zero) m
  have hjacX_eq : ∀ m l, fderiv ℝ (fun z ↦ uTilde (t, z, y)) x (EuclideanSpace.single l 1) m =
      jacXu m l := fun m l ↦ fderiv_coord_eq (hu_x.differentiableAt one_ne_zero) m
  have hjacY_eq : ∀ m l, fderiv ℝ (fun z ↦ uTilde (t, x, z)) y (EuclideanSpace.single l 1) m =
      jacYu m l := fun m l ↦ fderiv_coord_eq (hu_y.differentiableAt one_ne_zero) m
  obtain ⟨h3, _⟩ := hasDerivAt_integral_centeredSq_mul_maxwellian_eq_tildeA3 hR hT hρ_t hu_t hρ0 i j
  have hAx := sum_fderiv_integral_centeredSq_mul_vel_maxwellian_eq_tildeA1_add_tildeA2
    hR hT hρ_x hu_x hρ0 i j
  have hAy := sum_fderiv_integral_centeredSq_mul_vel_maxwellian_eq_tildeA1_add_tildeA2
    hR hT hρ_y hu_y hρ0 i j
  have hA4_eq : ceMomentTildeA1 d R T ρ₀ u₀ gradXρ i j + ceMomentTildeA2 d R T ρ₀ u₀ jacXu i j =
      ceMomentTildeA4 d R T ρ₀ u₀ gradXρ jacXu i j := by
    rw [ceMomentTildeA1_eq hR hT hρ0, ceMomentTildeA2_eq hR hT, ceMomentTildeA4_eq hR hT hρ0]
  constructor
  · rw [h3.deriv, hAx, hAy]; simp only [hdtu_eq, hjacX_eq, hjacY_eq]
    change -(tauHat * eps) * (alpha * (ceMomentTildeA3 d R T ρ₀ u₀ dtρ dtu i j +
        (ceMomentTildeA1 d R T ρ₀ u₀ gradXρ i j + ceMomentTildeA2 d R T ρ₀ u₀ jacXu i j)) +
        (ceMomentTildeA1 d R T ρ₀ u₀ gradYρ i j + ceMomentTildeA2 d R T ρ₀ u₀ jacYu i j)) =
      firstOrderStressTensor d R T eps tauHat alpha ρ₀ u₀ dtρ dtu gradXρ gradYρ jacXu jacYu i j
    rw [hA4_eq, firstOrderStressTensor_eq_tilde_sum hR hT]; ring
  · rw [firstOrderStressTensor_def]; congr 1
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_); dsimp only; rw [msTransportOp_coord_eq]
    have hdtM := (hasDerivAt_maxwellian_comp hR.ne' hT.ne'
      (hρ_t.differentiableAt one_ne_zero).hasDerivAt
      (hu_t.differentiableAt one_ne_zero).hasDerivAt hρ0 v).deriv
    have hdxM := sum_coord_mul_partialDeriv_maxwellian_eq hR.ne' hT.ne'
      (hρ_x.differentiableAt one_ne_zero) (hu_x.differentiableAt one_ne_zero) hρ0 v
    have hdyM := sum_coord_mul_partialDeriv_maxwellian_eq hR.ne' hT.ne'
      (hρ_y.differentiableAt one_ne_zero) (hu_y.differentiableAt one_ne_zero) hρ0 v
    simp only at hdtM hdxM hdyM; rw [hdtM, hdxM, hdyM]; simp only [hdtu_eq, hjacX_eq, hjacY_eq]; rfl

/-- Symmetric gradient tensor `M + Mᵀ + tr(M) • 1` appearing in `\eqref{T1b}` (`lines 512–518`). -/
def ceSymmGrad {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  M + (M)ᵀ + M.trace • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Unfolding lemma for `ceSymmGrad`. -/
theorem ceSymmGrad_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ceSymmGrad M = M + (M)ᵀ + M.trace • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

/-- Entrywise evaluation of `ceSymmGrad`. -/
@[simp, grind =] theorem ceSymmGrad_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    ceSymmGrad M a b = M a b + M b a + (∑ m : Fin d, M m m) * (if a = b then 1 else 0) := by
  simp [ceSymmGrad_def, Matrix.trace, Matrix.diag, Matrix.one_apply]

/-- Truncated Chapman–Enskog stress `-(1 / 2^d) ∫_{[-1,1]^d} (T^(0) + T^(1)) dy` (`line 523`). -/
def ceTruncatedStressMatrix {d : ℕ} (R T eps tauHat alpha : ℝ)
    (rhoTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  -(1 / (2 : ℝ) ^ d) • Matrix.of fun i j ↦ ∫ y in unitCell d,
    (leadingStressTensor d R T (rhoTilde (p.1, p.2, y)) (uTilde (p.1, p.2, y)) i j +
      firstOrderStressTensor d R T eps tauHat alpha (rhoTilde (p.1, p.2, y))
        (uTilde (p.1, p.2, y)) (deriv (fun s ↦ rhoTilde (s, p.2, y)) p.1)
        (fun m ↦ deriv (fun s ↦ uTilde (s, p.2, y) m) p.1)
        (fun l ↦ fderiv ℝ (fun z ↦ rhoTilde (p.1, z, y)) p.2 (EuclideanSpace.single l 1))
        (fun l ↦ fderiv ℝ (fun z ↦ rhoTilde (p.1, p.2, z)) y (EuclideanSpace.single l 1))
        (Matrix.of fun m l ↦
          fderiv ℝ (fun z ↦ uTilde (p.1, z, y) m) p.2 (EuclideanSpace.single l 1))
        (Matrix.of fun m l ↦
          fderiv ℝ (fun z ↦ uTilde (p.1, p.2, z) m) y (EuclideanSpace.single l 1)) i j)

/-- Unfolding lemma for `ceTruncatedStressMatrix`. -/
theorem ceTruncatedStressMatrix_def {d : ℕ} (R T eps tauHat alpha : ℝ)
    (rhoTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    ceTruncatedStressMatrix R T eps tauHat alpha rhoTilde uTilde p =
      -(1 / (2 : ℝ) ^ d) • Matrix.of fun i j ↦ ∫ y in unitCell d,
        (leadingStressTensor d R T (rhoTilde (p.1, p.2, y)) (uTilde (p.1, p.2, y)) i j +
          firstOrderStressTensor d R T eps tauHat alpha (rhoTilde (p.1, p.2, y))
            (uTilde (p.1, p.2, y)) (deriv (fun s ↦ rhoTilde (s, p.2, y)) p.1)
            (fun m ↦ deriv (fun s ↦ uTilde (s, p.2, y) m) p.1)
            (fun l ↦ fderiv ℝ (fun z ↦ rhoTilde (p.1, z, y)) p.2 (EuclideanSpace.single l 1))
            (fun l ↦ fderiv ℝ (fun z ↦ rhoTilde (p.1, p.2, z)) y (EuclideanSpace.single l 1))
            (Matrix.of fun m l ↦
              fderiv ℝ (fun z ↦ uTilde (p.1, z, y) m) p.2 (EuclideanSpace.single l 1))
            (Matrix.of fun m l ↦
              fderiv ℝ (fun z ↦ uTilde (p.1, p.2, z) m) y (EuclideanSpace.single l 1)) i j) := rfl

/-- Entrywise evaluation of `ceTruncatedStressMatrix`. -/
@[simp, grind =] theorem ceTruncatedStressMatrix_apply {d : ℕ} (R T eps tauHat alpha : ℝ)
    (rhoTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ceTruncatedStressMatrix R T eps tauHat alpha rhoTilde uTilde p i j =
      -(1 / (2 : ℝ) ^ d) * ∫ y in unitCell d,
        (leadingStressTensor d R T (rhoTilde (p.1, p.2, y)) (uTilde (p.1, p.2, y)) i j +
          firstOrderStressTensor d R T eps tauHat alpha (rhoTilde (p.1, p.2, y))
            (uTilde (p.1, p.2, y)) (deriv (fun s ↦ rhoTilde (s, p.2, y)) p.1)
            (fun m ↦ deriv (fun s ↦ uTilde (s, p.2, y) m) p.1)
            (fun l ↦ fderiv ℝ (fun z ↦ rhoTilde (p.1, z, y)) p.2 (EuclideanSpace.single l 1))
            (fun l ↦ fderiv ℝ (fun z ↦ rhoTilde (p.1, p.2, z)) y (EuclideanSpace.single l 1))
            (Matrix.of fun m l ↦
              fderiv ℝ (fun z ↦ uTilde (p.1, z, y) m) p.2 (EuclideanSpace.single l 1))
            (Matrix.of fun m l ↦
              fderiv ℝ (fun z ↦ uTilde (p.1, p.2, z) m) y (EuclideanSpace.single l 1)) i j) := by
  simp [ceTruncatedStressMatrix_def]

/-- Matrix integrand inside `\eqref{CE_HM_Momentum}` (`lines 531–539`, `+` restored). -/
def ceHMMIntegrand {d : ℕ} (R T eps tauHat alpha : ℝ)
    (rhoTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  let rho0 := rhoTilde (p.1, p.2, y); let u0 := uTilde (p.1, p.2, y)
  let dtρ := deriv (fun s ↦ rhoTilde (s, p.2, y)) p.1
  let gradXρ := fun l ↦ fderiv ℝ (fun z ↦ rhoTilde (p.1, z, y)) p.2 (EuclideanSpace.single l 1)
  let gradYρ := fun l ↦ fderiv ℝ (fun z ↦ rhoTilde (p.1, p.2, z)) y (EuclideanSpace.single l 1)
  let jacXu := Matrix.of fun m l ↦
    fderiv ℝ (fun z ↦ uTilde (p.1, z, y) m) p.2 (EuclideanSpace.single l 1)
  let jacYu := Matrix.of fun m l ↦
    fderiv ℝ (fun z ↦ uTilde (p.1, p.2, z) m) y (EuclideanSpace.single l 1);
  -(idealGasPressure R T rho0) • (1 : Matrix (Fin d) (Fin d) ℝ) +
    (eps * tauHat * R * T * rho0) •
      (ceSymmGrad jacYu + (∑ l : Fin d, (u0 l / rho0) * gradYρ l) • 1) +
    (eps * tauHat * alpha) • ((R * T * dtρ) • 1 +
      (R * T * rho0) • (ceSymmGrad jacXu + (∑ l : Fin d, (u0 l / rho0) * gradXρ l) • 1))

/-- Unfolding lemma for `ceHMMIntegrand`. -/
theorem ceHMMIntegrand_def {d : ℕ} (R T eps tauHat alpha : ℝ)
    (rhoTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    ceHMMIntegrand R T eps tauHat alpha rhoTilde uTilde p y =
      -(idealGasPressure R T (rhoTilde (p.1, p.2, y))) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (eps * tauHat * R * T * rhoTilde (p.1, p.2, y)) •
          (ceSymmGrad (Matrix.of fun m l ↦ fderiv ℝ (fun z ↦ uTilde (p.1, p.2, z) m) y
              (EuclideanSpace.single l 1)) +
            (∑ l : Fin d, (uTilde (p.1, p.2, y) l / rhoTilde (p.1, p.2, y)) *
              fderiv ℝ (fun z ↦ rhoTilde (p.1, p.2, z)) y (EuclideanSpace.single l 1)) • 1) +
        (eps * tauHat * alpha) • ((R * T * deriv (fun s ↦ rhoTilde (s, p.2, y)) p.1) • 1 +
          (R * T * rhoTilde (p.1, p.2, y)) •
            (ceSymmGrad (Matrix.of fun m l ↦ fderiv ℝ (fun z ↦ uTilde (p.1, z, y) m) p.2
                (EuclideanSpace.single l 1)) +
              (∑ l : Fin d, (uTilde (p.1, p.2, y) l / rhoTilde (p.1, p.2, y)) *
                fderiv ℝ (fun z ↦ rhoTilde (p.1, z, y)) p.2 (EuclideanSpace.single l 1)) • 1)) :=
  rfl

/-- Exact identification of `ceTruncatedStressMatrix` with the unit-cell average of
`ceHMMIntegrand` (`\eqref{CE_HM_Momentum}`, `lines 523–542`). -/
theorem ceTruncatedStressMatrix_eq_ceHMMIntegrand {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (eps tauHat alpha : ℝ) (rhoTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ) (uTilde : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (hρ0 : ∀ y ∈ unitCell d, rhoTilde (p.1, p.2, y) ≠ 0) :
    ceTruncatedStressMatrix R T eps tauHat alpha rhoTilde uTilde p =
      (1 / (2 : ℝ) ^ d) • Matrix.of fun i j ↦
        ∫ y in unitCell d, ceHMMIntegrand R T eps tauHat alpha rhoTilde uTilde p y i j := by
  ext i j
  simp only [ceTruncatedStressMatrix_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  let dtρ := fun y ↦ deriv (fun s ↦ rhoTilde (s, p.2, y)) p.1
  let dtu := fun y m ↦ deriv (fun s ↦ uTilde (s, p.2, y) m) p.1
  let gxρ := fun y l ↦ fderiv ℝ (fun z ↦ rhoTilde (p.1, z, y)) p.2 (EuclideanSpace.single l 1)
  let gyρ := fun y l ↦ fderiv ℝ (fun z ↦ rhoTilde (p.1, p.2, z)) y (EuclideanSpace.single l 1)
  let Jx := fun y ↦ Matrix.of fun m l ↦
    fderiv ℝ (fun z ↦ uTilde (p.1, z, y) m) p.2 (EuclideanSpace.single l 1)
  let Jy := fun y ↦ Matrix.of fun m l ↦
    fderiv ℝ (fun z ↦ uTilde (p.1, p.2, z) m) y (EuclideanSpace.single l 1)
  have hint : ∫ y in unitCell d, (leadingStressTensor d R T (rhoTilde (p.1, p.2, y))
        (uTilde (p.1, p.2, y)) i j + firstOrderStressTensor d R T eps tauHat alpha
        (rhoTilde (p.1, p.2, y)) (uTilde (p.1, p.2, y)) (dtρ y) (dtu y) (gxρ y) (gyρ y)
        (Jx y) (Jy y) i j) =
      ∫ y in unitCell d, -(ceHMMIntegrand R T eps tauHat alpha rhoTilde uTilde p y i j) := by
    refine setIntegral_congr_fun (measurableSet_unitCell d) fun y hy ↦ ?_
    have hT0 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j)
      (leadingStressTensor_matrix_eq hR hT (rhoTilde (p.1, p.2, y)) (uTilde (p.1, p.2, y)))
    have hT1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j)
      (firstOrderStressTensor_matrix_eq hR hT (hρ0 y hy) eps tauHat alpha (uTilde (p.1, p.2, y))
        (dtρ y) (dtu y) (gxρ y) (gyρ y) (Jx y) (Jy y))
    simp only [Matrix.of_apply] at hT0 hT1; rw [hT0, hT1]
    simp only [ceHMMIntegrand_def, ceSymmGrad_def, firstOrderStressTensorMicro_def,
      firstOrderStressTensorMacro_def, idealGasPressure_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul]; ring
  rw [hint, integral_neg]; ring

end IrvingKirkwoodAndChapmanEnskog

/-! ### 4. Unit-Cell Coordinate Moments on `[-1, 1]^d` -/
section UnitCellMoments

private lemma integral_unitCell_prod {d : ℕ} (f : Fin d → ℝ → ℝ) :
    (∫ y in unitCell d, ∏ k : Fin d, f k (y k)) =
      ∏ k : Fin d, ∫ t in Set.Icc (-1 : ℝ) 1, f k t := by
  have hpre := (PiLp.volume_preserving_ofLp (Fin d)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun x : Fin d → ℝ ↦ ∏ k : Fin d, f k (x k)) (Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1)
  rw [← unitCell_eq_preimage_ofLp] at hpre
  rw [hpre, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

private lemma integral_Icc_id : ∫ t in Set.Icc (-1 : ℝ) 1, t = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact intervalIntegral.integral_eq_zero_of_odd (g := fun t : ℝ ↦ t) (fun _ ↦ rfl) 1

private lemma integral_Icc_sq : ∫ t in Set.Icc (-1 : ℝ) 1, t ^ 2 = 2 / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_pow]; norm_num

/-- Unit-cell integral of a constant: `∫_{[-1,1]^d} c \, dy = 2^d • c`. -/
theorem integral_unitCell_const {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : E) : (∫ _y in unitCell d, c) = (2 : ℝ) ^ d • c := by
  rw [setIntegral_const, measureReal_unitCell]

/-- Unit-cell integral of any odd function `g(-y) = -g(y)` vanishes (`line 566`). -/
theorem integral_unitCell_odd {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin d) → E} (hodd : Function.Odd g) : (∫ y in unitCell d, g y) = 0 :=
  @MeasureTheory.integral_eq_zero_of_odd _ _ _ _ _ _ _ _
    (Measure.isNegInvariant_restrict (neg_unitCell d)) g hodd

/-- First coordinate moment on `unitCell d`: `∫_{[-1,1]^d} y_i \, dy = 0`. -/
theorem integral_unitCell_coord {d : ℕ} (i : Fin d) : (∫ y in unitCell d, y i) = 0 :=
  integral_unitCell_odd fun _ ↦ rfl

/-- Second coordinate moments on `unitCell d`:
`∫_{[-1,1]^d} y_i y_j \, dy = (2^d / 3) δ_{ij}` (`line 573`). -/
theorem integral_unitCell_coord_mul {d : ℕ} (i j : Fin d) :
    (∫ y in unitCell d, y i * y j) = if i = j then (2 : ℝ) ^ d / 3 else 0 := by
  by_cases hij : i = j
  · subst hij
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y i * y i) =
        fun y ↦ ∏ k : Fin d, (if k = i then (y k) ^ 2 else 1) := by funext y; simp [sq]
    rw [heq, integral_unitCell_prod (fun k t ↦ if k = i then t ^ 2 else (1 : ℝ))]
    have hprod : (∏ k : Fin d, ∫ t in Set.Icc (-1 : ℝ) 1, if k = i then t ^ 2 else (1 : ℝ)) =
        (∫ t in Set.Icc (-1 : ℝ) 1, t ^ 2) *
          ∏ k ∈ Finset.univ.erase i, ∫ _t in Set.Icc (-1 : ℝ) 1, (1 : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; simp only [ite_true]
      congr 1; exact Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
    rw [hprod, integral_Icc_sq, show (∏ k ∈ Finset.univ.erase i,
        ∫ _t in Set.Icc (-1 : ℝ) 1, (1 : ℝ)) = (2 : ℝ) ^ (d - 1) by
        simp only [setIntegral_const, Real.volume_real_Icc, smul_eq_mul, mul_one,
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
        norm_num]
    have hd : d = (d - 1) + 1 := (Nat.sub_add_cancel i.pos).symm
    conv_rhs => simp only [ite_true]; rw [hd, pow_succ]
    ring
  · have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y i * y j) =
        fun y ↦ ∏ k : Fin d, (if k = i then y k else if k = j then y k else 1) := by
      funext y; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; simp only [ite_true]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      simp only [Ne.symm hij, ite_false, ite_true]
      rw [Finset.prod_eq_one fun k hk ↦ by
        simp [Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk), Finset.ne_of_mem_erase hk],
        mul_one]
    rw [heq, integral_unitCell_prod (fun k t ↦ if k = i then t else if k = j then t else (1 : ℝ))]
    simp only [hij, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [integral_Icc_id])

/-- Third coordinate moments on `unitCell d` vanish: `∫_{[-1,1]^d} y_i y_j y_k \, dy = 0`. -/
theorem integral_unitCell_coord_triple {d : ℕ} (i j k : Fin d) :
    (∫ y in unitCell d, y i * y j * y k) = 0 := integral_unitCell_odd fun y ↦ by simp

end UnitCellMoments
end Papers.arxiv_2202_00327
