module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Foster, Timothy McNamara,
   Amritanshu Pandey, Larry Pileggi, "Actionable Three-Phase Infeasibility Optimization with
   Varying Slack Sources", arXiv:2212.03024, https://arxiv.org/abs/2212.03024. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ThreePhasePowerFlow.PowerFlow
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Three-Phase Rectangular AC Power Flow Equations

Steady-state rectangular current-voltage (I-V) network foundations for unbalanced three-phase AC
power flow and three-phase infeasibility analysis (TPIA) across `n` buses and three phases
`Phase := Fin 3`, proved under standard Lean axioms.

This module develops:
- Three-phase indexing (`Phase`, `phaseA`, `phaseB`, `phaseC`, `sum_phase_eq`) and rectangular
  nodal voltage states (`RectangularVoltage`) with real vector-space structure and explicit linear
  equivalences to complex bus-phase phasors (`RectangularVoltage.equivComplex`) and finite
  Euclidean space (`RectangularVoltage.equivEuclidean`).
- Squared nodal voltage magnitudes (`voltageMagSq`), the nonvanishing nodal voltage domain
  (`IsNonvanishingVoltage`), and rational constant-power PQ current injections (`nlCurrentRe`,
  `nlCurrentIm`) together with their linearity in `(P, Q)` and exact complex-power recovery and
  apparent-power identities on nonvanishing voltages.
- Coupled three-phase conductance/susceptance networks (`ThreePhaseNetwork`), per-phase
  block-diagonal networks (`ThreePhaseNetwork.ofPerPhase`), complex admittance bridges to
  `Optimization.ThreePhasePowerFlow.admittanceMatrix`, rectangular KCL nodal current mismatch
  equations (`linCurrentRe`, `linCurrentIm`, `kclMismatchRe`, `kclMismatchIm`), complex KCL
  equivalence, and AC power-flow feasibility (`IsPowerFlowSolution`).

## Main declarations

- `Papers.arxiv_2212_03024.Phase`, `Papers.arxiv_2212_03024.phaseA`,
  `Papers.arxiv_2212_03024.phaseB`, `Papers.arxiv_2212_03024.phaseC`,
  `Papers.arxiv_2212_03024.sum_phase_eq`
- `Papers.arxiv_2212_03024.RectangularVoltage`,
  `Papers.arxiv_2212_03024.RectangularVoltage.toComplex`,
  `Papers.arxiv_2212_03024.RectangularVoltage.ofComplex`,
  `Papers.arxiv_2212_03024.RectangularVoltage.equivComplex`,
  `Papers.arxiv_2212_03024.RectangularVoltage.equivEuclidean`
- `Papers.arxiv_2212_03024.voltageMagSq`,
  `Papers.arxiv_2212_03024.IsNonvanishingVoltage`,
  `Papers.arxiv_2212_03024.nlCurrentRe`,
  `Papers.arxiv_2212_03024.nlCurrentIm`,
  `Papers.arxiv_2212_03024.toComplex_mul_star_nlCurrent`,
  `Papers.arxiv_2212_03024.nlCurrent_sq_add_sq_mul_voltageMagSq`
- `Papers.arxiv_2212_03024.ThreePhaseNetwork`,
  `Papers.arxiv_2212_03024.ThreePhaseNetwork.ofPerPhase`,
  `Papers.arxiv_2212_03024.ThreePhaseNetwork.busPairAdmittance`,
  `Papers.arxiv_2212_03024.ThreePhaseNetwork.complexAdmittance`,
  `Papers.arxiv_2212_03024.linCurrentRe`,
  `Papers.arxiv_2212_03024.linCurrentIm`,
  `Papers.arxiv_2212_03024.kclMismatchRe`,
  `Papers.arxiv_2212_03024.kclMismatchIm`,
  `Papers.arxiv_2212_03024.complexAdmittance_mulVec_add_nlCurrent`,
  `Papers.arxiv_2212_03024.IsPowerFlowSolution`

## Source correspondence

Corresponds to `conference_101719.tex` (`arXiv:2212.03024`):
- Section III and Section III-A: three-phase phases (`Phase`, `phaseA`,
  `phaseB`, `phaseC`, `sum_phase_eq`), rectangular nodal voltage state vector (`RectangularVoltage`,
  `RectangularVoltage.equivComplex`, `RectangularVoltage.equivEuclidean`), rectangular KCL network
  equations `\label{eqn: PowerFlow-3}` and `\label{eqn: PowerFlow-4}` (`ThreePhaseNetwork`,
  `linCurrentRe`, `linCurrentIm`, `kclMismatchRe`, `kclMismatchIm`, `IsPowerFlowSolution`), and
  nonlinear PQ nodal current injections `\label{eqn: PowerFlow-1}` and `\label{eqn: PowerFlow-2}`
  (`voltageMagSq`, `IsNonvanishingVoltage`, `nlCurrentRe`, `nlCurrentIm`,
  `re_mul_nlCurrentRe_add_im_mul_nlCurrentIm`, `im_mul_nlCurrentRe_sub_re_mul_nlCurrentIm`,
  `toComplex_mul_star_nlCurrent`, `nlCurrent_sq_add_sq_mul_voltageMagSq`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2212_03024

/-! ### Three electrical phases -/

/-- Three electrical phases `{A, B, C}` of a distribution network, indexed by `Fin 3`. -/
abbrev Phase : Type := Fin 3

/-- Phase `A` (`0 : Fin 3`). -/
def phaseA : Phase := 0

/-- Phase `B` (`1 : Fin 3`). -/
def phaseB : Phase := 1

/-- Phase `C` (`2 : Fin 3`). -/
def phaseC : Phase := 2

/-- Explicit unfolding of `phaseA`. -/
lemma phaseA_def : phaseA = (0 : Fin 3) := rfl

/-- Explicit unfolding of `phaseB`. -/
lemma phaseB_def : phaseB = (1 : Fin 3) := rfl

/-- Explicit unfolding of `phaseC`. -/
lemma phaseC_def : phaseC = (2 : Fin 3) := rfl

/-- Summation over all three phases expands into the sum over `phaseA`, `phaseB`, and `phaseC`. -/
theorem sum_phase_eq {M : Type*} [AddCommMonoid M] (f : Phase → M) :
    (∑ φ : Phase, f φ) = f phaseA + f phaseB + f phaseC :=
  Fin.sum_univ_three f

/-! ### Rectangular three-phase nodal voltages -/

/-- Rectangular real and imaginary three-phase nodal voltages across `n` buses. -/
@[ext]
structure RectangularVoltage (n : ℕ) where
  /-- Real nodal voltage component at each bus and phase. -/
  re : Fin n → Phase → ℝ
  /-- Imaginary nodal voltage component at each bus and phase. -/
  im : Fin n → Phase → ℝ

namespace RectangularVoltage

/-- Zero rectangular nodal voltage profile across `n` buses. -/
instance instZero {n : ℕ} : Zero (RectangularVoltage n) :=
  ⟨⟨0, 0⟩⟩

/-- Pointwise addition of rectangular nodal voltage profiles. -/
instance instAdd {n : ℕ} : Add (RectangularVoltage n) :=
  ⟨fun U V ↦ ⟨U.re + V.re, U.im + V.im⟩⟩

/-- Pointwise negation of rectangular nodal voltage profiles. -/
instance instNeg {n : ℕ} : Neg (RectangularVoltage n) :=
  ⟨fun V ↦ ⟨-V.re, -V.im⟩⟩

/-- Pointwise subtraction of rectangular nodal voltage profiles. -/
instance instSub {n : ℕ} : Sub (RectangularVoltage n) :=
  ⟨fun U V ↦ ⟨U.re - V.re, U.im - V.im⟩⟩

/-- Real scalar multiplication on rectangular nodal voltage profiles. -/
instance instSMulReal {n : ℕ} : SMul ℝ (RectangularVoltage n) :=
  ⟨fun c V ↦ ⟨c • V.re, c • V.im⟩⟩

/-- Real part of the zero rectangular voltage profile. -/
@[simp]
lemma zero_re {n : ℕ} : (0 : RectangularVoltage n).re = 0 := rfl

/-- Imaginary part of the zero rectangular voltage profile. -/
@[simp]
lemma zero_im {n : ℕ} : (0 : RectangularVoltage n).im = 0 := rfl

/-- Real part of a sum of rectangular voltage profiles. -/
@[simp]
lemma add_re {n : ℕ} (U V : RectangularVoltage n) : (U + V).re = U.re + V.re := rfl

/-- Imaginary part of a sum of rectangular voltage profiles. -/
@[simp]
lemma add_im {n : ℕ} (U V : RectangularVoltage n) : (U + V).im = U.im + V.im := rfl

/-- Real part of a negated rectangular voltage profile. -/
@[simp]
lemma neg_re {n : ℕ} (V : RectangularVoltage n) : (-V).re = -V.re := rfl

/-- Imaginary part of a negated rectangular voltage profile. -/
@[simp]
lemma neg_im {n : ℕ} (V : RectangularVoltage n) : (-V).im = -V.im := rfl

/-- Real part of a difference of rectangular voltage profiles. -/
@[simp]
lemma sub_re {n : ℕ} (U V : RectangularVoltage n) : (U - V).re = U.re - V.re := rfl

/-- Imaginary part of a difference of rectangular voltage profiles. -/
@[simp]
lemma sub_im {n : ℕ} (U V : RectangularVoltage n) : (U - V).im = U.im - V.im := rfl

/-- Real part of a real-scaled rectangular voltage profile. -/
@[simp]
lemma smul_re {n : ℕ} (c : ℝ) (V : RectangularVoltage n) : (c • V).re = c • V.re := rfl

/-- Imaginary part of a real-scaled rectangular voltage profile. -/
@[simp]
lemma smul_im {n : ℕ} (c : ℝ) (V : RectangularVoltage n) : (c • V).im = c • V.im := rfl

/-- Abelian group structure on `RectangularVoltage n` under pointwise operations. -/
instance instAddCommGroup {n : ℕ} : AddCommGroup (RectangularVoltage n) where
  add_assoc U V W := by ext m φ <;> exact add_assoc _ _ _
  zero_add V := by ext m φ <;> exact zero_add _
  add_zero V := by ext m φ <;> exact add_zero _
  nsmul k V := ⟨k • V.re, k • V.im⟩
  nsmul_zero V := by ext m φ <;> exact zero_nsmul _
  nsmul_succ k V := by ext m φ <;> exact succ_nsmul _ k
  neg_add_cancel V := by ext m φ <;> exact neg_add_cancel _
  sub_eq_add_neg U V := by ext m φ <;> exact sub_eq_add_neg _ _
  zsmul k V := ⟨k • V.re, k • V.im⟩
  zsmul_zero' V := by ext m φ <;> exact zero_zsmul _
  zsmul_succ' k V := by ext m φ <;> exact SubNegMonoid.zsmul_succ' k _
  zsmul_neg' k V := by ext m φ <;> exact SubNegMonoid.zsmul_neg' k _
  add_comm U V := by ext m φ <;> exact add_comm _ _

/-- Real vector space structure on `RectangularVoltage n`. -/
instance instModuleReal {n : ℕ} : Module ℝ (RectangularVoltage n) where
  one_smul V := by ext m φ <;> exact one_mul _
  mul_smul a b V := by ext m φ <;> exact mul_assoc a b _
  smul_zero a := by ext m φ <;> exact mul_zero a
  smul_add a U V := by ext m φ <;> exact mul_add a _ _
  add_smul a b V := by ext m φ <;> exact add_mul a b _
  zero_smul V := by ext m φ <;> exact zero_mul _

/-- Complex phasor representation `V_R + i V_I` of a rectangular three-phase voltage profile. -/
def toComplex {n : ℕ} (V : RectangularVoltage n) (m : Fin n) (φ : Phase) : ℂ :=
  ⟨V.re m φ, V.im m φ⟩

lemma toComplex_def {n : ℕ} (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    V.toComplex m φ = ⟨V.re m φ, V.im m φ⟩ := rfl

@[simp]
lemma toComplex_re {n : ℕ} (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    (V.toComplex m φ).re = V.re m φ := rfl

@[simp]
lemma toComplex_im {n : ℕ} (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    (V.toComplex m φ).im = V.im m φ := rfl

@[simp]
lemma toComplex_zero {n : ℕ} : (0 : RectangularVoltage n).toComplex = 0 := by
  funext m φ; rfl

@[simp]
lemma toComplex_add {n : ℕ} (U V : RectangularVoltage n) :
    (U + V).toComplex = U.toComplex + V.toComplex := by
  funext m φ; rfl

@[simp]
lemma toComplex_neg {n : ℕ} (V : RectangularVoltage n) :
    (-V).toComplex = -V.toComplex := by
  funext m φ; rfl

@[simp]
lemma toComplex_sub {n : ℕ} (U V : RectangularVoltage n) :
    (U - V).toComplex = U.toComplex - V.toComplex := by
  funext m φ; rfl

@[simp]
lemma toComplex_smul {n : ℕ} (c : ℝ) (V : RectangularVoltage n) :
    (c • V).toComplex = c • V.toComplex := by
  funext m φ
  exact Complex.ext (by simp) (by simp)

/-- Rectangular voltage profile extracted from complex three-phase bus phasors `u`. -/
def ofComplex {n : ℕ} (u : Fin n → Phase → ℂ) : RectangularVoltage n :=
  ⟨fun m φ ↦ (u m φ).re, fun m φ ↦ (u m φ).im⟩

lemma ofComplex_def {n : ℕ} (u : Fin n → Phase → ℂ) :
    ofComplex u = ⟨fun m φ ↦ (u m φ).re, fun m φ ↦ (u m φ).im⟩ := rfl

@[simp]
lemma ofComplex_re {n : ℕ} (u : Fin n → Phase → ℂ) (m : Fin n) (φ : Phase) :
    (ofComplex u).re m φ = (u m φ).re := rfl

@[simp]
lemma ofComplex_im {n : ℕ} (u : Fin n → Phase → ℂ) (m : Fin n) (φ : Phase) :
    (ofComplex u).im m φ = (u m φ).im := rfl

@[simp]
lemma ofComplex_toComplex {n : ℕ} (V : RectangularVoltage n) :
    ofComplex V.toComplex = V := by
  ext m φ <;> rfl

@[simp]
lemma toComplex_ofComplex {n : ℕ} (u : Fin n → Phase → ℂ) :
    (ofComplex u).toComplex = u := by
  funext m φ; rfl

/-- Real-linear equivalence between `RectangularVoltage n` and complex bus-phase phasors
`Fin n → Phase → ℂ`. -/
def equivComplex (n : ℕ) : RectangularVoltage n ≃ₗ[ℝ] (Fin n → Phase → ℂ) where
  toFun := toComplex
  map_add' := by intro U V; exact toComplex_add U V
  map_smul' := by intro c V; exact toComplex_smul c V
  invFun := ofComplex
  left_inv := by intro V; exact ofComplex_toComplex V
  right_inv := by intro u; exact toComplex_ofComplex u

/-- Forward evaluation of `RectangularVoltage.equivComplex`. -/
@[simp]
lemma equivComplex_apply {n : ℕ} (V : RectangularVoltage n) :
    equivComplex n V = V.toComplex := rfl

/-- Inverse evaluation of `RectangularVoltage.equivComplex`. -/
@[simp]
lemma equivComplex_symm_apply {n : ℕ} (u : Fin n → Phase → ℂ) :
    (equivComplex n).symm u = ofComplex u := rfl

/-- Real-linear equivalence between `RectangularVoltage n` and the finite-dimensional Euclidean
space `EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)`, indexing coordinate `0` as `re` and coordinate
`1` as `im`. -/
noncomputable def equivEuclidean (n : ℕ) :
    RectangularVoltage n ≃ₗ[ℝ] EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) where
  toFun V := WithLp.toLp 2 fun p ↦ Fin.cases (V.re p.1.1 p.1.2) (fun _ ↦ V.im p.1.1 p.1.2) p.2
  map_add' U V := by
    ext ⟨⟨m, φ⟩, k⟩
    fin_cases k <;> rfl
  map_smul' c V := by
    ext ⟨⟨m, φ⟩, k⟩
    fin_cases k <;> rfl
  invFun x :=
    { re := fun m φ ↦ x ((m, φ), 0)
      im := fun m φ ↦ x ((m, φ), 1) }
  left_inv V := by
    ext m φ <;> rfl
  right_inv x := by
    ext ⟨⟨m, φ⟩, k⟩
    fin_cases k <;> rfl

/-- Evaluating `equivEuclidean n V` at `(p, 0)` extracts the real voltage `V.re p.1 p.2`. -/
@[simp]
lemma equivEuclidean_apply_zero {n : ℕ} (V : RectangularVoltage n) (p : Fin n × Phase) :
    equivEuclidean n V (p, 0) = V.re p.1 p.2 := rfl

/-- Evaluating `equivEuclidean n V` at `(p, 1)` extracts the imaginary voltage `V.im p.1 p.2`. -/
@[simp]
lemma equivEuclidean_apply_one {n : ℕ} (V : RectangularVoltage n) (p : Fin n × Phase) :
    equivEuclidean n V (p, 1) = V.im p.1 p.2 := rfl

/-- Real voltage coordinate of `(equivEuclidean n).symm x`. -/
@[simp]
lemma equivEuclidean_symm_re {n : ℕ}
    (x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) (m : Fin n) (φ : Phase) :
    ((equivEuclidean n).symm x).re m φ = x ((m, φ), 0) := rfl

/-- Imaginary voltage coordinate of `(equivEuclidean n).symm x`. -/
@[simp]
lemma equivEuclidean_symm_im {n : ℕ}
    (x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) (m : Fin n) (φ : Phase) :
    ((equivEuclidean n).symm x).im m φ = x ((m, φ), 1) := rfl

end RectangularVoltage

/-! ### Squared nodal voltage magnitude and nonvanishing voltage domain -/

/-- Squared voltage magnitude `(V.re m φ)^2 + (V.im m φ)^2` at bus `m` and phase `φ`. -/
def voltageMagSq {n : ℕ} (V : RectangularVoltage n) (m : Fin n) (φ : Phase) : ℝ :=
  (V.re m φ) ^ 2 + (V.im m φ) ^ 2

/-- Explicit unfolding of `voltageMagSq`. -/
lemma voltageMagSq_def {n : ℕ} (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    voltageMagSq V m φ = (V.re m φ) ^ 2 + (V.im m φ) ^ 2 := rfl

/-- Squared voltage magnitude of the zero voltage profile vanishes everywhere. -/
@[simp]
lemma voltageMagSq_zero {n : ℕ} (m : Fin n) (φ : Phase) :
    voltageMagSq (0 : RectangularVoltage n) m φ = 0 := by
  simp [voltageMagSq_def]

/-- Squared voltage magnitude is invariant under voltage negation. -/
@[simp]
lemma voltageMagSq_neg {n : ℕ} (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    voltageMagSq (-V) m φ = voltageMagSq V m φ := by
  simp [voltageMagSq_def]

/-- Squared voltage magnitude scales quadratically under real scalar multiplication. -/
theorem voltageMagSq_smul {n : ℕ} (c : ℝ) (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    voltageMagSq (c • V) m φ = c ^ 2 * voltageMagSq V m φ := by
  simp only [voltageMagSq_def, RectangularVoltage.smul_re, RectangularVoltage.smul_im,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Squared voltage magnitude is nonnegative at every bus and phase. -/
theorem voltageMagSq_nonneg {n : ℕ} (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    0 ≤ voltageMagSq V m φ :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `voltageMagSq V m φ = 0` holds if and only if both `V.re m φ = 0` and `V.im m φ = 0`. -/
theorem voltageMagSq_eq_zero_iff {n : ℕ} (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    voltageMagSq V m φ = 0 ↔ V.re m φ = 0 ∧ V.im m φ = 0 := by
  rw [voltageMagSq_def, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff]

/-- `0 < voltageMagSq V m φ` holds if and only if at least one of `V.re m φ` or `V.im m φ` is
nonzero. -/
theorem voltageMagSq_pos_iff {n : ℕ} (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    0 < voltageMagSq V m φ ↔ V.re m φ ≠ 0 ∨ V.im m φ ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, voltageMagSq_eq_zero_iff]
  have hnn := voltageMagSq_nonneg V m φ
  tauto

/-- `voltageMagSq V m φ` equals `Complex.normSq (V.toComplex m φ)`. -/
theorem voltageMagSq_eq_normSq_toComplex {n : ℕ} (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) :
    voltageMagSq V m φ = Complex.normSq (V.toComplex m φ) := by
  rw [voltageMagSq_def, Complex.normSq_apply, RectangularVoltage.toComplex_re,
    RectangularVoltage.toComplex_im, sq, sq]

/-- `voltageMagSq V m φ` equals the squared complex norm `‖V.toComplex m φ‖ ^ 2`. -/
theorem voltageMagSq_eq_sq_norm_toComplex {n : ℕ} (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) :
    voltageMagSq V m φ = ‖V.toComplex m φ‖ ^ 2 := by
  rw [Complex.sq_norm, voltageMagSq_eq_normSq_toComplex]

/-- Squared Euclidean norm of `RectangularVoltage.equivEuclidean n V` equals the total sum of
`voltageMagSq V m φ` across all buses and phases. -/
theorem norm_sq_equivEuclidean {n : ℕ} (V : RectangularVoltage n) :
    ‖RectangularVoltage.equivEuclidean n V‖ ^ 2 =
      ∑ m : Fin n, ∑ φ : Phase, voltageMagSq V m φ := by
  rw [EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    RectangularVoltage.equivEuclidean_apply_zero, RectangularVoltage.equivEuclidean_apply_one,
    Fintype.sum_prod_type]
  rfl

/-- Domain predicate requiring strictly positive squared voltage magnitude at every bus and
phase, ensuring all rational PQ current denominators are nonzero. -/
def IsNonvanishingVoltage {n : ℕ} (V : RectangularVoltage n) : Prop :=
  ∀ (m : Fin n) (φ : Phase), 0 < voltageMagSq V m φ

lemma isNonvanishingVoltage_def {n : ℕ} (V : RectangularVoltage n) :
    IsNonvanishingVoltage V = ∀ (m : Fin n) (φ : Phase), 0 < voltageMagSq V m φ := rfl

@[simp, grind =]
lemma isNonvanishingVoltage_iff {n : ℕ} (V : RectangularVoltage n) :
    IsNonvanishingVoltage V ↔ ∀ (m : Fin n) (φ : Phase), 0 < voltageMagSq V m φ := Iff.rfl

/-- `IsNonvanishingVoltage V` holds if and only if at every bus and phase either `V.re` or `V.im`
is nonzero. -/
theorem isNonvanishingVoltage_iff_ne_zero {n : ℕ} (V : RectangularVoltage n) :
    IsNonvanishingVoltage V ↔ ∀ (m : Fin n) (φ : Phase), V.re m φ ≠ 0 ∨ V.im m φ ≠ 0 := by
  simp only [isNonvanishingVoltage_iff, voltageMagSq_pos_iff]

/-- `IsNonvanishingVoltage V` holds if and only if `V.toComplex m φ ≠ 0` at every bus and phase. -/
theorem isNonvanishingVoltage_iff_toComplex_ne_zero {n : ℕ} (V : RectangularVoltage n) :
    IsNonvanishingVoltage V ↔ ∀ (m : Fin n) (φ : Phase), V.toComplex m φ ≠ 0 := by
  rw [isNonvanishingVoltage_iff_ne_zero]
  refine forall_congr' fun m ↦ forall_congr' fun φ ↦ ?_
  rw [ne_eq, ne_eq, ne_eq, Complex.ext_iff, Complex.zero_re, Complex.zero_im,
    RectangularVoltage.toComplex_re, RectangularVoltage.toComplex_im]
  tauto

/-- Nonvanishing voltages have nonzero `voltageMagSq` at every bus and phase. -/
theorem IsNonvanishingVoltage.voltageMagSq_ne_zero {n : ℕ} {V : RectangularVoltage n}
    (hV : IsNonvanishingVoltage V) (m : Fin n) (φ : Phase) :
    voltageMagSq V m φ ≠ 0 :=
  (hV m φ).ne'

/-! ### Nonlinear constant-power PQ current injections -/

/-- Real component `(P * V_R + Q * V_I) / (V_R^2 + V_I^2)` of the nonlinear PQ nodal current
injection at bus `m` and phase `φ`. -/
noncomputable def nlCurrentRe {n : ℕ} (P Q : Fin n → Phase → ℝ) (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) : ℝ :=
  (P m φ * V.re m φ + Q m φ * V.im m φ) / voltageMagSq V m φ

/-- Imaginary component `(P * V_I - Q * V_R) / (V_R^2 + V_I^2)` of the nonlinear PQ nodal current
injection at bus `m` and phase `φ`. -/
noncomputable def nlCurrentIm {n : ℕ} (P Q : Fin n → Phase → ℝ) (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) : ℝ :=
  (P m φ * V.im m φ - Q m φ * V.re m φ) / voltageMagSq V m φ

/-- Explicit unfolding of `nlCurrentRe`. -/
lemma nlCurrentRe_def {n : ℕ} (P Q : Fin n → Phase → ℝ) (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) :
    nlCurrentRe P Q V m φ = (P m φ * V.re m φ + Q m φ * V.im m φ) / voltageMagSq V m φ := rfl

/-- Explicit unfolding of `nlCurrentIm`. -/
lemma nlCurrentIm_def {n : ℕ} (P Q : Fin n → Phase → ℝ) (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) :
    nlCurrentIm P Q V m φ = (P m φ * V.im m φ - Q m φ * V.re m φ) / voltageMagSq V m φ := rfl

/-- Zero real and reactive power injections produce zero real nonlinear current. -/
@[simp]
lemma nlCurrentRe_zero_pq {n : ℕ} (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    nlCurrentRe 0 0 V m φ = 0 := by
  simp [nlCurrentRe_def]

/-- Zero real and reactive power injections produce zero imaginary nonlinear current. -/
@[simp]
lemma nlCurrentIm_zero_pq {n : ℕ} (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    nlCurrentIm 0 0 V m φ = 0 := by
  simp [nlCurrentIm_def]

/-- Additivity of `nlCurrentRe` with respect to `(P, Q)` at fixed nodal voltage `V`. -/
theorem nlCurrentRe_add_pq {n : ℕ} (P₁ P₂ Q₁ Q₂ : Fin n → Phase → ℝ)
    (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    nlCurrentRe (P₁ + P₂) (Q₁ + Q₂) V m φ =
      nlCurrentRe P₁ Q₁ V m φ + nlCurrentRe P₂ Q₂ V m φ := by
  simp only [nlCurrentRe_def, Pi.add_apply]
  ring

/-- Additivity of `nlCurrentIm` with respect to `(P, Q)` at fixed nodal voltage `V`. -/
theorem nlCurrentIm_add_pq {n : ℕ} (P₁ P₂ Q₁ Q₂ : Fin n → Phase → ℝ)
    (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    nlCurrentIm (P₁ + P₂) (Q₁ + Q₂) V m φ =
      nlCurrentIm P₁ Q₁ V m φ + nlCurrentIm P₂ Q₂ V m φ := by
  simp only [nlCurrentIm_def, Pi.add_apply]
  ring

/-- Subtraction linearity of `nlCurrentRe` with respect to `(P, Q)` at fixed nodal voltage `V`. -/
theorem nlCurrentRe_sub_pq {n : ℕ} (P₁ P₂ Q₁ Q₂ : Fin n → Phase → ℝ)
    (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    nlCurrentRe (P₁ - P₂) (Q₁ - Q₂) V m φ =
      nlCurrentRe P₁ Q₁ V m φ - nlCurrentRe P₂ Q₂ V m φ := by
  simp only [nlCurrentRe_def, Pi.sub_apply]
  ring

/-- Subtraction linearity of `nlCurrentIm` with respect to `(P, Q)` at fixed nodal voltage `V`. -/
theorem nlCurrentIm_sub_pq {n : ℕ} (P₁ P₂ Q₁ Q₂ : Fin n → Phase → ℝ)
    (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    nlCurrentIm (P₁ - P₂) (Q₁ - Q₂) V m φ =
      nlCurrentIm P₁ Q₁ V m φ - nlCurrentIm P₂ Q₂ V m φ := by
  simp only [nlCurrentIm_def, Pi.sub_apply]
  ring

/-- Negation linearity of `nlCurrentRe` with respect to `(P, Q)` at fixed nodal voltage `V`. -/
theorem nlCurrentRe_neg_pq {n : ℕ} (P Q : Fin n → Phase → ℝ)
    (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    nlCurrentRe (-P) (-Q) V m φ = -nlCurrentRe P Q V m φ := by
  simp only [nlCurrentRe_def, Pi.neg_apply]
  ring

/-- Negation linearity of `nlCurrentIm` with respect to `(P, Q)` at fixed nodal voltage `V`. -/
theorem nlCurrentIm_neg_pq {n : ℕ} (P Q : Fin n → Phase → ℝ)
    (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    nlCurrentIm (-P) (-Q) V m φ = -nlCurrentIm P Q V m φ := by
  simp only [nlCurrentIm_def, Pi.neg_apply]
  ring

/-- Real scalar homogeneity of `nlCurrentRe` with respect to `(P, Q)` at fixed nodal voltage `V`. -/
theorem nlCurrentRe_smul_pq {n : ℕ} (c : ℝ) (P Q : Fin n → Phase → ℝ)
    (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    nlCurrentRe (c • P) (c • Q) V m φ = c * nlCurrentRe P Q V m φ := by
  simp only [nlCurrentRe_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- Real scalar homogeneity of `nlCurrentIm` with respect to `(P, Q)` at fixed nodal voltage `V`. -/
theorem nlCurrentIm_smul_pq {n : ℕ} (c : ℝ) (P Q : Fin n → Phase → ℝ)
    (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    nlCurrentIm (c • P) (c • Q) V m φ = c * nlCurrentIm P Q V m φ := by
  simp only [nlCurrentIm_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- When `0 < voltageMagSq V m φ`, the rectangular real power pairing
`V_R * I^{NL}_R + V_I * I^{NL}_I` recovers `P m φ` exactly. -/
theorem re_mul_nlCurrentRe_add_im_mul_nlCurrentIm {n : ℕ} (P Q : Fin n → Phase → ℝ)
    {V : RectangularVoltage n} {m : Fin n} {φ : Phase} (hV : 0 < voltageMagSq V m φ) :
    V.re m φ * nlCurrentRe P Q V m φ + V.im m φ * nlCurrentIm P Q V m φ = P m φ := by
  have hne : voltageMagSq V m φ ≠ 0 := hV.ne'
  rw [nlCurrentRe_def, nlCurrentIm_def]
  field_simp [hne]
  rw [voltageMagSq_def]
  ring

/-- When `0 < voltageMagSq V m φ`, the rectangular reactive power pairing
`V_I * I^{NL}_R - V_R * I^{NL}_I` recovers `Q m φ` exactly. -/
theorem im_mul_nlCurrentRe_sub_re_mul_nlCurrentIm {n : ℕ} (P Q : Fin n → Phase → ℝ)
    {V : RectangularVoltage n} {m : Fin n} {φ : Phase} (hV : 0 < voltageMagSq V m φ) :
    V.im m φ * nlCurrentRe P Q V m φ - V.re m φ * nlCurrentIm P Q V m φ = Q m φ := by
  have hne : voltageMagSq V m φ ≠ 0 := hV.ne'
  rw [nlCurrentRe_def, nlCurrentIm_def]
  field_simp [hne]
  rw [voltageMagSq_def]
  ring

/-- When `0 < voltageMagSq V m φ`, multiplying the complex bus-phase voltage `V.toComplex m φ` by
the conjugate of `⟨nlCurrentRe P Q V m φ, nlCurrentIm P Q V m φ⟩` recovers the complex power
`⟨P m φ, Q m φ⟩`. -/
theorem toComplex_mul_star_nlCurrent {n : ℕ} (P Q : Fin n → Phase → ℝ)
    {V : RectangularVoltage n} {m : Fin n} {φ : Phase} (hV : 0 < voltageMagSq V m φ) :
    (V.toComplex m φ) * star (⟨nlCurrentRe P Q V m φ, nlCurrentIm P Q V m φ⟩ : ℂ) =
      ⟨P m φ, Q m φ⟩ := by
  refine Complex.ext ?_ ?_
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      RectangularVoltage.toComplex_re, RectangularVoltage.toComplex_im, mul_neg, sub_neg_eq_add]
    exact re_mul_nlCurrentRe_add_im_mul_nlCurrentIm P Q hV
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      RectangularVoltage.toComplex_re, RectangularVoltage.toComplex_im, mul_neg]
    rw [show -(V.re m φ * nlCurrentIm P Q V m φ) + V.im m φ * nlCurrentRe P Q V m φ =
        V.im m φ * nlCurrentRe P Q V m φ - V.re m φ * nlCurrentIm P Q V m φ by ring]
    exact im_mul_nlCurrentRe_sub_re_mul_nlCurrentIm P Q hV

/-- When `0 < voltageMagSq V m φ`, the squared current magnitude times `voltageMagSq V m φ` equals
the squared apparent power `(P m φ)^2 + (Q m φ)^2`. -/
theorem nlCurrent_sq_add_sq_mul_voltageMagSq {n : ℕ} (P Q : Fin n → Phase → ℝ)
    {V : RectangularVoltage n} {m : Fin n} {φ : Phase} (hV : 0 < voltageMagSq V m φ) :
    ((nlCurrentRe P Q V m φ) ^ 2 + (nlCurrentIm P Q V m φ) ^ 2) * voltageMagSq V m φ =
      (P m φ) ^ 2 + (Q m φ) ^ 2 := by
  have hne : voltageMagSq V m φ ≠ 0 := hV.ne'
  rw [nlCurrentRe_def, nlCurrentIm_def]
  field_simp [hne]
  rw [voltageMagSq_def]
  ring

/-! ### Three-phase AC network and rectangular KCL nodal equations -/

/-- Steady-state three-phase AC network across `n` buses with coupled bus-phase conductance and
susceptance matrices `G, B` and PQ nodal power injection parameters `P, Q`. -/
@[ext]
structure ThreePhaseNetwork (n : ℕ) where
  /-- Nodal conductance matrix indexed by bus-phase pairs. -/
  G : Matrix (Fin n × Phase) (Fin n × Phase) ℝ
  /-- Nodal susceptance matrix indexed by bus-phase pairs. -/
  B : Matrix (Fin n × Phase) (Fin n × Phase) ℝ
  /-- Nodal active power injection parameter at each bus and phase. -/
  P : Fin n → Phase → ℝ
  /-- Nodal reactive power injection parameter at each bus and phase. -/
  Q : Fin n → Phase → ℝ

namespace ThreePhaseNetwork

/-- Uncoupled per-phase three-phase network built from `n × n` conductance and susceptance
matrices `G₀, B₀` replicated diagonally across phases `{A, B, C}`. -/
def ofPerPhase {n : ℕ} (G₀ B₀ : Matrix (Fin n) (Fin n) ℝ)
    (P Q : Fin n → Phase → ℝ) : ThreePhaseNetwork n where
  G := Matrix.of fun p q ↦ if p.2 = q.2 then G₀ p.1 q.1 else 0
  B := Matrix.of fun p q ↦ if p.2 = q.2 then B₀ p.1 q.1 else 0
  P := P
  Q := Q

/-- Explicit unfolding of `ThreePhaseNetwork.ofPerPhase`. -/
lemma ofPerPhase_def {n : ℕ} (G₀ B₀ : Matrix (Fin n) (Fin n) ℝ)
    (P Q : Fin n → Phase → ℝ) :
    ofPerPhase G₀ B₀ P Q =
      ⟨Matrix.of fun p q ↦ if p.2 = q.2 then G₀ p.1 q.1 else 0,
        Matrix.of fun p q ↦ if p.2 = q.2 then B₀ p.1 q.1 else 0, P, Q⟩ := rfl

/-- Conductance entry of `ThreePhaseNetwork.ofPerPhase`. -/
@[simp]
lemma ofPerPhase_G_apply {n : ℕ} (G₀ B₀ : Matrix (Fin n) (Fin n) ℝ)
    (P Q : Fin n → Phase → ℝ) (p q : Fin n × Phase) :
    (ofPerPhase G₀ B₀ P Q).G p q = if p.2 = q.2 then G₀ p.1 q.1 else 0 := rfl

/-- Susceptance entry of `ThreePhaseNetwork.ofPerPhase`. -/
@[simp]
lemma ofPerPhase_B_apply {n : ℕ} (G₀ B₀ : Matrix (Fin n) (Fin n) ℝ)
    (P Q : Fin n → Phase → ℝ) (p q : Fin n × Phase) :
    (ofPerPhase G₀ B₀ P Q).B p q = if p.2 = q.2 then B₀ p.1 q.1 else 0 := rfl

/-- Active power profile of `ThreePhaseNetwork.ofPerPhase`. -/
@[simp]
lemma ofPerPhase_P {n : ℕ} (G₀ B₀ : Matrix (Fin n) (Fin n) ℝ)
    (P Q : Fin n → Phase → ℝ) :
    (ofPerPhase G₀ B₀ P Q).P = P := rfl

/-- Reactive power profile of `ThreePhaseNetwork.ofPerPhase`. -/
@[simp]
lemma ofPerPhase_Q {n : ℕ} (G₀ B₀ : Matrix (Fin n) (Fin n) ℝ)
    (P Q : Fin n → Phase → ℝ) :
    (ofPerPhase G₀ B₀ P Q).Q = Q := rfl

/-- Three-phase `3 × 3` complex admittance block between bus `i` and bus `j`, expressed via
`Optimization.ThreePhasePowerFlow.admittanceMatrix`. -/
def busPairAdmittance {n : ℕ} (net : ThreePhaseNetwork n) (i j : Fin n) :
    Matrix Phase Phase ℂ :=
  Optimization.ThreePhasePowerFlow.admittanceMatrix
    (Matrix.of fun φ ψ ↦ net.G (i, φ) (j, ψ))
    (Matrix.of fun φ ψ ↦ net.B (i, φ) (j, ψ))

/-- Explicit unfolding of `ThreePhaseNetwork.busPairAdmittance`. -/
lemma busPairAdmittance_def {n : ℕ} (net : ThreePhaseNetwork n) (i j : Fin n) :
    net.busPairAdmittance i j =
      Optimization.ThreePhasePowerFlow.admittanceMatrix
        (Matrix.of fun φ ψ ↦ net.G (i, φ) (j, ψ))
        (Matrix.of fun φ ψ ↦ net.B (i, φ) (j, ψ)) := rfl

/-- Phase-pair entry of `ThreePhaseNetwork.busPairAdmittance`. -/
@[simp]
lemma busPairAdmittance_apply {n : ℕ} (net : ThreePhaseNetwork n) (i j : Fin n) (φ ψ : Phase) :
    net.busPairAdmittance i j φ ψ = ⟨net.G (i, φ) (j, ψ), net.B (i, φ) (j, ψ)⟩ := rfl

/-- Full complex nodal admittance matrix `Y = G + i B` on `Fin n × Phase`. -/
def complexAdmittance {n : ℕ} (net : ThreePhaseNetwork n) :
    Matrix (Fin n × Phase) (Fin n × Phase) ℂ :=
  Matrix.of fun p q ↦ ⟨net.G p q, net.B p q⟩

/-- Explicit unfolding of `ThreePhaseNetwork.complexAdmittance`. -/
lemma complexAdmittance_def {n : ℕ} (net : ThreePhaseNetwork n) :
    net.complexAdmittance = Matrix.of fun p q ↦ ⟨net.G p q, net.B p q⟩ := rfl

/-- Entrywise evaluation of `ThreePhaseNetwork.complexAdmittance`. -/
@[simp]
lemma complexAdmittance_apply {n : ℕ} (net : ThreePhaseNetwork n) (p q : Fin n × Phase) :
    net.complexAdmittance p q = ⟨net.G p q, net.B p q⟩ := rfl

/-- Each `(i, j)` block of `net.complexAdmittance` agrees with `net.busPairAdmittance i j`. -/
theorem complexAdmittance_eq_busPairAdmittance {n : ℕ} (net : ThreePhaseNetwork n)
    (i j : Fin n) (φ ψ : Phase) :
    net.complexAdmittance (i, φ) (j, ψ) = net.busPairAdmittance i j φ ψ := rfl

end ThreePhaseNetwork

/-- Real component `(G V_R - B V_I)_{m, φ}` of the linear nodal admittance current at bus `m` and
phase `φ`. -/
def linCurrentRe {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) : ℝ :=
  (net.G *ᵥ Function.uncurry V.re) (m, φ) - (net.B *ᵥ Function.uncurry V.im) (m, φ)

/-- Imaginary component `(B V_R + G V_I)_{m, φ}` of the linear nodal admittance current at bus `m`
and phase `φ`. -/
def linCurrentIm {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) : ℝ :=
  (net.B *ᵥ Function.uncurry V.re) (m, φ) + (net.G *ᵥ Function.uncurry V.im) (m, φ)

/-- Explicit unfolding of `linCurrentRe`. -/
lemma linCurrentRe_def {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) :
    linCurrentRe net V m φ =
      (net.G *ᵥ Function.uncurry V.re) (m, φ) - (net.B *ᵥ Function.uncurry V.im) (m, φ) := rfl

/-- Explicit unfolding of `linCurrentIm`. -/
lemma linCurrentIm_def {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) :
    linCurrentIm net V m φ =
      (net.B *ᵥ Function.uncurry V.re) (m, φ) + (net.G *ᵥ Function.uncurry V.im) (m, φ) := rfl

private lemma uncurry_zero_eq {α β γ : Type*} [Zero γ] :
    Function.uncurry (0 : α → β → γ) = 0 := by
  ext ⟨a, b⟩
  rfl

private lemma uncurry_add_eq {α β γ : Type*} [Add γ] (f g : α → β → γ) :
    Function.uncurry (f + g) = Function.uncurry f + Function.uncurry g := by
  ext ⟨a, b⟩
  rfl

private lemma uncurry_smul_eq {α β R γ : Type*} [SMul R γ] (c : R) (f : α → β → γ) :
    Function.uncurry (c • f) = c • Function.uncurry f := by
  ext ⟨a, b⟩
  rfl

/-- `linCurrentRe` vanishes at the zero voltage profile. -/
@[simp]
lemma linCurrentRe_zero {n : ℕ} (net : ThreePhaseNetwork n) (m : Fin n) (φ : Phase) :
    linCurrentRe net 0 m φ = 0 := by
  simp [linCurrentRe_def, uncurry_zero_eq]

/-- `linCurrentIm` vanishes at the zero voltage profile. -/
@[simp]
lemma linCurrentIm_zero {n : ℕ} (net : ThreePhaseNetwork n) (m : Fin n) (φ : Phase) :
    linCurrentIm net 0 m φ = 0 := by
  simp [linCurrentIm_def, uncurry_zero_eq]

/-- `linCurrentRe` is additive in the voltage profile `V`. -/
theorem linCurrentRe_add {n : ℕ} (net : ThreePhaseNetwork n) (U V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) :
    linCurrentRe net (U + V) m φ = linCurrentRe net U m φ + linCurrentRe net V m φ := by
  simp only [linCurrentRe_def, RectangularVoltage.add_re, RectangularVoltage.add_im,
    uncurry_add_eq, Matrix.mulVec_add, Pi.add_apply]
  ring

/-- `linCurrentIm` is additive in the voltage profile `V`. -/
theorem linCurrentIm_add {n : ℕ} (net : ThreePhaseNetwork n) (U V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) :
    linCurrentIm net (U + V) m φ = linCurrentIm net U m φ + linCurrentIm net V m φ := by
  simp only [linCurrentIm_def, RectangularVoltage.add_re, RectangularVoltage.add_im,
    uncurry_add_eq, Matrix.mulVec_add, Pi.add_apply]
  ring

/-- `linCurrentRe` is homogeneous under real scalar multiplication on `V`. -/
theorem linCurrentRe_smul {n : ℕ} (net : ThreePhaseNetwork n) (c : ℝ) (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) :
    linCurrentRe net (c • V) m φ = c * linCurrentRe net V m φ := by
  simp only [linCurrentRe_def, RectangularVoltage.smul_re, RectangularVoltage.smul_im,
    uncurry_smul_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- `linCurrentIm` is homogeneous under real scalar multiplication on `V`. -/
theorem linCurrentIm_smul {n : ℕ} (net : ThreePhaseNetwork n) (c : ℝ) (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) :
    linCurrentIm net (c • V) m φ = c * linCurrentIm net V m φ := by
  simp only [linCurrentIm_def, RectangularVoltage.smul_re, RectangularVoltage.smul_im,
    uncurry_smul_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Real rectangular KCL nodal current mismatch `G V_R - B V_I + I^{NL}_R(V_R, V_I)` at bus `m`
and phase `φ`. -/
noncomputable def kclMismatchRe {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) : ℝ :=
  linCurrentRe net V m φ + nlCurrentRe net.P net.Q V m φ

/-- Imaginary rectangular KCL nodal current mismatch `B V_R + G V_I + I^{NL}_I(V_R, V_I)` at bus
`m` and phase `φ`. -/
noncomputable def kclMismatchIm {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) : ℝ :=
  linCurrentIm net V m φ + nlCurrentIm net.P net.Q V m φ

/-- Explicit unfolding of `kclMismatchRe`. -/
lemma kclMismatchRe_def {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) :
    kclMismatchRe net V m φ = linCurrentRe net V m φ + nlCurrentRe net.P net.Q V m φ := rfl

/-- Explicit unfolding of `kclMismatchIm`. -/
lemma kclMismatchIm_def {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) :
    kclMismatchIm net V m φ = linCurrentIm net V m φ + nlCurrentIm net.P net.Q V m φ := rfl

private lemma blockDiag_mulVec_apply {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → Phase → ℝ) (m : Fin n) (φ : Phase) :
    ((Matrix.of fun p q : Fin n × Phase ↦ if p.2 = q.2 then M₀ p.1 q.1 else 0) *ᵥ
        Function.uncurry u) (m, φ) =
      (M₀ *ᵥ fun k ↦ u k φ) m := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.uncurry_apply_pair,
    Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- On an uncoupled per-phase network `ThreePhaseNetwork.ofPerPhase G₀ B₀ P Q`, `linCurrentRe`
decouples per phase `φ`. -/
@[simp]
theorem linCurrentRe_ofPerPhase {n : ℕ} (G₀ B₀ : Matrix (Fin n) (Fin n) ℝ)
    (P Q : Fin n → Phase → ℝ) (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    linCurrentRe (ThreePhaseNetwork.ofPerPhase G₀ B₀ P Q) V m φ =
      (G₀ *ᵥ fun k ↦ V.re k φ) m - (B₀ *ᵥ fun k ↦ V.im k φ) m := by
  rw [linCurrentRe_def, ThreePhaseNetwork.ofPerPhase_def, blockDiag_mulVec_apply,
    blockDiag_mulVec_apply]

/-- On an uncoupled per-phase network `ThreePhaseNetwork.ofPerPhase G₀ B₀ P Q`, `linCurrentIm`
decouples per phase `φ`. -/
@[simp]
theorem linCurrentIm_ofPerPhase {n : ℕ} (G₀ B₀ : Matrix (Fin n) (Fin n) ℝ)
    (P Q : Fin n → Phase → ℝ) (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    linCurrentIm (ThreePhaseNetwork.ofPerPhase G₀ B₀ P Q) V m φ =
      (B₀ *ᵥ fun k ↦ V.re k φ) m + (G₀ *ᵥ fun k ↦ V.im k φ) m := by
  rw [linCurrentIm_def, ThreePhaseNetwork.ofPerPhase_def, blockDiag_mulVec_apply,
    blockDiag_mulVec_apply]

/-- On an uncoupled per-phase network `ThreePhaseNetwork.ofPerPhase G₀ B₀ P Q`, `kclMismatchRe`
reduces directly to the phase-`φ` rectangular real current balance equation. -/
@[simp]
theorem kclMismatchRe_ofPerPhase {n : ℕ} (G₀ B₀ : Matrix (Fin n) (Fin n) ℝ)
    (P Q : Fin n → Phase → ℝ) (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    kclMismatchRe (ThreePhaseNetwork.ofPerPhase G₀ B₀ P Q) V m φ =
      (G₀ *ᵥ fun k ↦ V.re k φ) m - (B₀ *ᵥ fun k ↦ V.im k φ) m + nlCurrentRe P Q V m φ := by
  rw [kclMismatchRe_def, linCurrentRe_ofPerPhase, ThreePhaseNetwork.ofPerPhase_P,
    ThreePhaseNetwork.ofPerPhase_Q]

/-- On an uncoupled per-phase network `ThreePhaseNetwork.ofPerPhase G₀ B₀ P Q`, `kclMismatchIm`
reduces directly to the phase-`φ` rectangular imaginary current balance equation. -/
@[simp]
theorem kclMismatchIm_ofPerPhase {n : ℕ} (G₀ B₀ : Matrix (Fin n) (Fin n) ℝ)
    (P Q : Fin n → Phase → ℝ) (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    kclMismatchIm (ThreePhaseNetwork.ofPerPhase G₀ B₀ P Q) V m φ =
      (B₀ *ᵥ fun k ↦ V.re k φ) m + (G₀ *ᵥ fun k ↦ V.im k φ) m + nlCurrentIm P Q V m φ := by
  rw [kclMismatchIm_def, linCurrentIm_ofPerPhase, ThreePhaseNetwork.ofPerPhase_P,
    ThreePhaseNetwork.ofPerPhase_Q]

/-- Complex linear nodal current `(Y *ᵥ V.toComplex) (m, φ)` equals
`⟨linCurrentRe net V m φ, linCurrentIm net V m φ⟩`. -/
theorem complexAdmittance_mulVec_toComplex {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    (net.complexAdmittance *ᵥ Function.uncurry V.toComplex) (m, φ) =
      ⟨linCurrentRe net V m φ, linCurrentIm net V m φ⟩ := by
  refine Complex.ext ?_ ?_
  · simp only [Matrix.mulVec, dotProduct, ThreePhaseNetwork.complexAdmittance_apply,
      Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib, linCurrentRe_def]
    rfl
  · simp only [Matrix.mulVec, dotProduct, ThreePhaseNetwork.complexAdmittance_apply,
      Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib, linCurrentIm_def, add_comm]
    rfl

/-- Complex KCL nodal mismatch `(Y *ᵥ V.toComplex) (m, φ) + (I^{NL}_R + i I^{NL}_I)` equals
`⟨kclMismatchRe net V m φ, kclMismatchIm net V m φ⟩`. -/
theorem complexAdmittance_mulVec_add_nlCurrent {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    (net.complexAdmittance *ᵥ Function.uncurry V.toComplex) (m, φ) +
        ⟨nlCurrentRe net.P net.Q V m φ, nlCurrentIm net.P net.Q V m φ⟩ =
      ⟨kclMismatchRe net V m φ, kclMismatchIm net V m φ⟩ := by
  rw [complexAdmittance_mulVec_toComplex]
  exact Complex.ext (by simp [kclMismatchRe_def]) (by simp [kclMismatchIm_def])

/-- Steady-state AC power-flow solution predicate: `V` has nonvanishing voltage magnitudes at all
buses and phases and satisfies zero real and imaginary KCL current mismatch everywhere. -/
def IsPowerFlowSolution {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n) : Prop :=
  IsNonvanishingVoltage V ∧
    ∀ (m : Fin n) (φ : Phase), kclMismatchRe net V m φ = 0 ∧ kclMismatchIm net V m φ = 0

/-- Explicit unfolding of `IsPowerFlowSolution`. -/
lemma isPowerFlowSolution_def {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n) :
    IsPowerFlowSolution net V =
      (IsNonvanishingVoltage V ∧
        ∀ (m : Fin n) (φ : Phase),
          kclMismatchRe net V m φ = 0 ∧ kclMismatchIm net V m φ = 0) := rfl

/-- Characterization of `IsPowerFlowSolution`. -/
@[simp, grind =]
lemma isPowerFlowSolution_iff {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n) :
    IsPowerFlowSolution net V ↔
      IsNonvanishingVoltage V ∧
        ∀ (m : Fin n) (φ : Phase),
          kclMismatchRe net V m φ = 0 ∧ kclMismatchIm net V m φ = 0 := Iff.rfl

/-- Complex KCL characterization of `IsPowerFlowSolution`. -/
theorem isPowerFlowSolution_iff_complex {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) :
    IsPowerFlowSolution net V ↔
      IsNonvanishingVoltage V ∧
        ∀ (m : Fin n) (φ : Phase),
          (net.complexAdmittance *ᵥ Function.uncurry V.toComplex) (m, φ) +
              ⟨nlCurrentRe net.P net.Q V m φ, nlCurrentIm net.P net.Q V m φ⟩ = 0 := by
  rw [isPowerFlowSolution_iff]
  refine and_congr_right' (forall_congr' fun m ↦ forall_congr' fun φ ↦ ?_)
  rw [complexAdmittance_mulVec_add_nlCurrent, Complex.ext_iff, Complex.zero_re, Complex.zero_im]

end Papers.arxiv_2212_03024
