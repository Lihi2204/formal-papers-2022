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

public import Papers.arxiv_2212_03024.PowerFlowLimits

import Mathlib.Algebra.Order.Chebyshev

/-!
# Three-Phase Infeasibility Optimization with Current, Power, and Admittance Slack Sources

Three-phase infeasibility analysis (TPIA) formulations across nodal slack currents (TPIA-I), nodal
slack active/reactive powers (TPIA-PQ and TPIA-Q), and nodal shunt slack conductances/susceptances
(TPIA-GB and TPIA-B), together with operational voltage and susceptance bounds, dispatched
apparent-power metrics, and actionable DER/STATCOM and shunt-capacitor network upgrades, proved
under standard Lean axioms.

## Main declarations

- General TPIA format: `Papers.arxiv_2212_03024.tpiaTotalObj`,
  `Papers.arxiv_2212_03024.SatisfiesSlackKCL`
- TPIA-I slack current formulation: `Papers.arxiv_2212_03024.SlackCurrent`,
  `Papers.arxiv_2212_03024.tpiaICostSummand`, `Papers.arxiv_2212_03024.tpiaIObj`,
  `Papers.arxiv_2212_03024.tpiaIComplexPower`, `Papers.arxiv_2212_03024.tpiaIActivePower`,
  `Papers.arxiv_2212_03024.tpiaIReactivePower`, `Papers.arxiv_2212_03024.IsTpiaIFeasible`,
  `Papers.arxiv_2212_03024.IsBoundedTpiaIFeasible`,
  `Papers.arxiv_2212_03024.uniqueSlackCurrent`,
  `Papers.arxiv_2212_03024.IsTpiaIReactiveOnly`,
  `Papers.arxiv_2212_03024.forall_isNonvanishingVoltage_tpiaIActivePower_eq_zero_iff`
- TPIA-PQ and TPIA-Q slack power formulations: `Papers.arxiv_2212_03024.SlackPower`,
  `Papers.arxiv_2212_03024.tpiaPQCostSummand`, `Papers.arxiv_2212_03024.tpiaPQObj`,
  `Papers.arxiv_2212_03024.tpiaQObj`, `Papers.arxiv_2212_03024.tpiaPQCurrentRe`,
  `Papers.arxiv_2212_03024.tpiaPQCurrentIm`, `Papers.arxiv_2212_03024.IsTpiaPQFeasible`,
  `Papers.arxiv_2212_03024.IsBoundedTpiaPQFeasible`, `Papers.arxiv_2212_03024.IsTpiaQFeasible`,
  `Papers.arxiv_2212_03024.IsBoundedTpiaQFeasible`,
  `Papers.arxiv_2212_03024.ThreePhaseNetwork.withPowerUpgrade`
- TPIA-GB and TPIA-B slack admittance formulations: `Papers.arxiv_2212_03024.SlackAdmittance`,
  `Papers.arxiv_2212_03024.SusceptanceBounds`,
  `Papers.arxiv_2212_03024.SatisfiesSusceptanceBounds`,
  `Papers.arxiv_2212_03024.tpiaGBCostSummand`, `Papers.arxiv_2212_03024.tpiaGBObj`,
  `Papers.arxiv_2212_03024.tpiaBObj`, `Papers.arxiv_2212_03024.tpiaGBCurrentRe`,
  `Papers.arxiv_2212_03024.tpiaGBCurrentIm`, `Papers.arxiv_2212_03024.IsTpiaGBFeasible`,
  `Papers.arxiv_2212_03024.IsBoundedTpiaGBFeasible`, `Papers.arxiv_2212_03024.IsTpiaBFeasible`,
  `Papers.arxiv_2212_03024.IsBoundedTpiaBFeasible`,
  `Papers.arxiv_2212_03024.ThreePhaseNetwork.withShuntUpgrade`,
  `Papers.arxiv_2212_03024.ThreePhaseNetwork.withCapacitorUpgrade`,
  `Papers.arxiv_2212_03024.isTpiaBFeasible_zero_withCapacitorUpgrade_of_isBoundedTpiaBFeasible`
- Dispatched slack power metrics: `Papers.arxiv_2212_03024.dispatchedComponentL1`,
  `Papers.arxiv_2212_03024.dispatchedApparentPowerL1`,
  `Papers.arxiv_2212_03024.dispatchedApparentPowerL1_sq_le_mul_sum_tpiaPQCostSummand`

## Source correspondence

Corresponds to `conference_101719.tex` (`arXiv:2212.03024`):
- Section III: per-phase susceptance rating bounds
  (`SusceptanceBounds`, `SatisfiesSusceptanceBounds`).
- Section III-B: general TPIA scaled sum-of-squares complex-power objective and
  slack-modified rectangular KCL equality constraints (`tpiaTotalObj`, `SatisfiesSlackKCL`).
- Section III-C: TPIA-I slack current variables, squared
  complex-power cost summand, post-processed complex/active/reactive slack power, unique slack
  current formula, and reactive-only bilinear voltage coupling (`SlackCurrent`,
  `tpiaICostSummand`, `tpiaIObj`, `tpiaICurrentRe`, `tpiaICurrentIm`, `tpiaIComplexPower`,
  `tpiaIActivePower`, `tpiaIReactivePower`, `IsTpiaIFeasible`, `IsBoundedTpiaIFeasible`,
  `uniqueSlackCurrent`, `IsTpiaIReactiveOnly`,
  `forall_isNonvanishingVoltage_tpiaIActivePower_eq_zero_iff`).
- Section III-D: TPIA-PQ and reactive-only TPIA-Q slack power formulations and
  DER/STATCOM power-injection network upgrades (`SlackPower`, `SlackPower.ofReactive`,
  `tpiaPQCostSummand`, `tpiaPQObj`, `tpiaQObj`, `tpiaPQCurrentRe`, `tpiaPQCurrentIm`,
  `IsTpiaPQFeasible`, `IsBoundedTpiaPQFeasible`, `IsTpiaQFeasible`, `IsBoundedTpiaQFeasible`,
  `ThreePhaseNetwork.withPowerUpgrade`).
- Section III-E: TPIA-GB and susceptance-only TPIA-B slack admittance formulations and
  diagonal shunt/capacitor network upgrades (`SlackAdmittance`, `SlackAdmittance.ofSusceptance`,
  `tpiaGBCostSummand`, `tpiaGBObj`, `tpiaBObj`, `tpiaGBCurrentRe`, `tpiaGBCurrentIm`,
  `IsTpiaGBFeasible`, `IsBoundedTpiaGBFeasible`, `IsTpiaBFeasible`, `IsBoundedTpiaBFeasible`,
  `ThreePhaseNetwork.withShuntUpgrade`, `ThreePhaseNetwork.withCapacitorUpgrade`).
- Section IV: subset-restricted slack resource placement across buses and
  phases (`SlackCurrent.SupportedOn`, `SlackPower.SupportedOn`, `SlackAdmittance.SupportedOn`).
- Section V-A and Section V-B: simple L1 sum of dispatched slack
  apparent power vs. sum-of-squares TPIA objective (`dispatchedComponentL1`,
  `dispatchedApparentPowerL1`, `dispatchedApparentPowerL1_sq_le_mul_sum_tpiaPQCostSummand`) and
  zero-slack power-flow restoration after installing TPIA-B shunt capacitors
  (`isTpiaBFeasible_zero_withCapacitorUpgrade_of_isBoundedTpiaBFeasible`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2212_03024

/-! ### General TPIA objective and slack-modified KCL equations -/

/-- General TPIA objective `∑ m, ∑ φ, α * g m φ` summing `α`-scaled nodal slack cost terms `g m φ`
over all `n` buses and all three electrical phases. -/
def tpiaTotalObj {n : ℕ} (α : ℝ) (g : Fin n → Phase → ℝ) : ℝ :=
  ∑ m : Fin n, ∑ φ : Phase, α * g m φ
lemma tpiaTotalObj_def {n : ℕ} (α : ℝ) (g : Fin n → Phase → ℝ) :
    tpiaTotalObj α g = ∑ m : Fin n, ∑ φ : Phase, α * g m φ := rfl
@[simp] lemma tpiaTotalObj_zero_left {n : ℕ} (g : Fin n → Phase → ℝ) :
    tpiaTotalObj 0 g = 0 := by simp [tpiaTotalObj_def]
@[simp] lemma tpiaTotalObj_zero_right {n : ℕ} (α : ℝ) :
    tpiaTotalObj α (0 : Fin n → Phase → ℝ) = 0 := by simp [tpiaTotalObj_def]

/-- Factoring the scalar multiplier `α` out of the double bus-phase sum in `tpiaTotalObj`. -/
theorem tpiaTotalObj_eq_mul_sum {n : ℕ} (α : ℝ) (g : Fin n → Phase → ℝ) :
    tpiaTotalObj α g = α * ∑ m : Fin n, ∑ φ : Phase, g m φ := by
  rw [tpiaTotalObj_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm

/-- Nonnegativity of `tpiaTotalObj α g` when `0 ≤ α` and every nodal cost summand `g m φ` is
nonnegative. -/
theorem tpiaTotalObj_nonneg {n : ℕ} {α : ℝ} {g : Fin n → Phase → ℝ}
    (hα : 0 ≤ α) (hg : ∀ m φ, 0 ≤ g m φ) : 0 ≤ tpiaTotalObj α g := by
  rw [tpiaTotalObj_def]
  exact Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun φ _ ↦ mul_nonneg hα (hg m φ)

/-- For strictly positive scaling `0 < α` and nonnegative cost summands `0 ≤ g m φ`, the scaled
objective `tpiaTotalObj α g` vanishes if and only if every `g m φ` vanishes. -/
theorem tpiaTotalObj_eq_zero_iff {n : ℕ} {α : ℝ} {g : Fin n → Phase → ℝ}
    (hα : 0 < α) (hg : ∀ m φ, 0 ≤ g m φ) :
    tpiaTotalObj α g = 0 ↔ ∀ m φ, g m φ = 0 := by
  rw [tpiaTotalObj_eq_mul_sum, mul_eq_zero, or_iff_right hα.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ Finset.sum_nonneg fun φ _ ↦ hg m φ)]
  refine forall_congr' fun m ↦ ?_
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun φ _ ↦ hg m φ)]

/-- Slack-augmented rectangular KCL network equality constraints requiring
`kclMismatchRe net V m φ - hRe m φ = 0` and `kclMismatchIm net V m φ - hIm m φ = 0` at every bus
`m` and phase `φ`. -/
def SatisfiesSlackKCL {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (hRe hIm : Fin n → Phase → ℝ) : Prop :=
  ∀ (m : Fin n) (φ : Phase),
    kclMismatchRe net V m φ - hRe m φ = 0 ∧ kclMismatchIm net V m φ - hIm m φ = 0
lemma satisfiesSlackKCL_def {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (hRe hIm : Fin n → Phase → ℝ) :
    SatisfiesSlackKCL net V hRe hIm =
      ∀ (m : Fin n) (φ : Phase),
        kclMismatchRe net V m φ - hRe m φ = 0 ∧ kclMismatchIm net V m φ - hIm m φ = 0 := rfl
@[simp, grind =] lemma satisfiesSlackKCL_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (hRe hIm : Fin n → Phase → ℝ) :
    SatisfiesSlackKCL net V hRe hIm ↔
      ∀ (m : Fin n) (φ : Phase),
        kclMismatchRe net V m φ - hRe m φ = 0 ∧ kclMismatchIm net V m φ - hIm m φ = 0 := Iff.rfl

/-- `SatisfiesSlackKCL` holds if and only if the real and imaginary KCL mismatches equal the slack
current injections `hRe` and `hIm` at every bus and phase. -/
theorem satisfiesSlackKCL_iff_eq {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (hRe hIm : Fin n → Phase → ℝ) :
    SatisfiesSlackKCL net V hRe hIm ↔
      ∀ (m : Fin n) (φ : Phase),
        kclMismatchRe net V m φ = hRe m φ ∧ kclMismatchIm net V m φ = hIm m φ := by
  simp only [satisfiesSlackKCL_iff, sub_eq_zero]

/-- With zero slack current injections, `SatisfiesSlackKCL net V 0 0` reduces to zero real and
imaginary KCL mismatches at every bus and phase. -/
theorem satisfiesSlackKCL_zero_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) :
    SatisfiesSlackKCL net V 0 0 ↔
      ∀ (m : Fin n) (φ : Phase),
        kclMismatchRe net V m φ = 0 ∧ kclMismatchIm net V m φ = 0 := by simp

/-! ### TPIA-I slack current formulation -/

/-- Rectangular real and imaginary three-phase nodal slack current variables across `n` buses. -/
@[ext]
structure SlackCurrent (n : ℕ) where
  /-- Real nodal slack current injection at each bus and phase. -/
  iRe : Fin n → Phase → ℝ
  /-- Imaginary nodal slack current injection at each bus and phase. -/
  iIm : Fin n → Phase → ℝ

namespace SlackCurrent

/-- Zero slack current profile across `n` buses. -/
instance instZero {n : ℕ} : Zero (SlackCurrent n) := ⟨⟨0, 0⟩⟩
/-- Pointwise addition of slack current profiles. -/
instance instAdd {n : ℕ} : Add (SlackCurrent n) := ⟨fun s t ↦ ⟨s.iRe + t.iRe, s.iIm + t.iIm⟩⟩
/-- Pointwise negation of slack current profiles. -/
instance instNeg {n : ℕ} : Neg (SlackCurrent n) := ⟨fun s ↦ ⟨-s.iRe, -s.iIm⟩⟩
/-- Pointwise subtraction of slack current profiles. -/
instance instSub {n : ℕ} : Sub (SlackCurrent n) := ⟨fun s t ↦ ⟨s.iRe - t.iRe, s.iIm - t.iIm⟩⟩
/-- Real scalar multiplication on slack current profiles. -/
instance instSMulReal {n : ℕ} : SMul ℝ (SlackCurrent n) := ⟨fun c s ↦ ⟨c • s.iRe, c • s.iIm⟩⟩

@[simp] lemma zero_iRe {n : ℕ} : (0 : SlackCurrent n).iRe = 0 := rfl
@[simp] lemma zero_iIm {n : ℕ} : (0 : SlackCurrent n).iIm = 0 := rfl
@[simp] lemma add_iRe {n : ℕ} (s t : SlackCurrent n) : (s + t).iRe = s.iRe + t.iRe := rfl
@[simp] lemma add_iIm {n : ℕ} (s t : SlackCurrent n) : (s + t).iIm = s.iIm + t.iIm := rfl
@[simp] lemma neg_iRe {n : ℕ} (s : SlackCurrent n) : (-s).iRe = -s.iRe := rfl
@[simp] lemma neg_iIm {n : ℕ} (s : SlackCurrent n) : (-s).iIm = -s.iIm := rfl
@[simp] lemma sub_iRe {n : ℕ} (s t : SlackCurrent n) : (s - t).iRe = s.iRe - t.iRe := rfl
@[simp] lemma sub_iIm {n : ℕ} (s t : SlackCurrent n) : (s - t).iIm = s.iIm - t.iIm := rfl
@[simp] lemma smul_iRe {n : ℕ} (c : ℝ) (s : SlackCurrent n) : (c • s).iRe = c • s.iRe := rfl
@[simp] lemma smul_iIm {n : ℕ} (c : ℝ) (s : SlackCurrent n) : (c • s).iIm = c • s.iIm := rfl

/-- Abelian group structure on `SlackCurrent n` under pointwise operations. -/
instance instAddCommGroup {n : ℕ} : AddCommGroup (SlackCurrent n) :=
  { add_assoc := fun _ _ _ ↦ by ext _ _ <;> exact add_assoc _ _ _
    zero_add := fun _ ↦ by ext _ _ <;> exact zero_add _
    add_zero := fun _ ↦ by ext _ _ <;> exact add_zero _
    nsmul := fun k s ↦ ⟨k • s.iRe, k • s.iIm⟩
    nsmul_zero := fun _ ↦ by ext _ _ <;> exact zero_nsmul _
    nsmul_succ := fun k _ ↦ by ext _ _ <;> exact succ_nsmul _ k
    neg_add_cancel := fun _ ↦ by ext _ _ <;> exact neg_add_cancel _
    sub_eq_add_neg := fun _ _ ↦ by ext _ _ <;> exact sub_eq_add_neg _ _
    zsmul := fun k s ↦ ⟨k • s.iRe, k • s.iIm⟩
    zsmul_zero' := fun _ ↦ by ext _ _ <;> exact zero_zsmul _
    zsmul_succ' := fun k _ ↦ by ext _ _ <;> exact SubNegMonoid.zsmul_succ' k _
    zsmul_neg' := fun k _ ↦ by ext _ _ <;> exact SubNegMonoid.zsmul_neg' k _
    add_comm := fun _ _ ↦ by ext _ _ <;> exact add_comm _ _ }

/-- Real vector space structure on `SlackCurrent n`. -/
instance instModuleReal {n : ℕ} : Module ℝ (SlackCurrent n) where
  one_smul _ := by ext _ _ <;> exact one_mul _
  mul_smul a b _ := by ext _ _ <;> exact mul_assoc a b _
  smul_zero a := by ext _ _ <;> exact mul_zero a
  smul_add a _ _ := by ext _ _ <;> exact mul_add a _ _
  add_smul a b _ := by ext _ _ <;> exact add_mul a b _
  zero_smul _ := by ext _ _ <;> exact zero_mul _

/-- Complex phasor representation `i_{fR} + i i_{fI}` of a slack current profile. -/
def toComplex {n : ℕ} (s : SlackCurrent n) (m : Fin n) (φ : Phase) : ℂ := ⟨s.iRe m φ, s.iIm m φ⟩
lemma toComplex_def {n : ℕ} (s : SlackCurrent n) (m : Fin n) (φ : Phase) :
    s.toComplex m φ = ⟨s.iRe m φ, s.iIm m φ⟩ := rfl
@[simp] lemma toComplex_re {n : ℕ} (s : SlackCurrent n) (m : Fin n) (φ : Phase) :
    (s.toComplex m φ).re = s.iRe m φ := rfl
@[simp] lemma toComplex_im {n : ℕ} (s : SlackCurrent n) (m : Fin n) (φ : Phase) :
    (s.toComplex m φ).im = s.iIm m φ := rfl
@[simp] lemma toComplex_zero {n : ℕ} : (0 : SlackCurrent n).toComplex = 0 := by funext _ _; rfl

/-- Real-linear equivalence between `SlackCurrent n` and the finite-dimensional Euclidean space
`EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)`, indexing coordinate `0` as `iRe` and `1` as `iIm`. -/
noncomputable def equivEuclidean (n : ℕ) :
    SlackCurrent n ≃ₗ[ℝ] EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) where
  toFun s := WithLp.toLp 2 fun p ↦ Fin.cases (s.iRe p.1.1 p.1.2) (fun _ ↦ s.iIm p.1.1 p.1.2) p.2
  map_add' _ _ := by ext ⟨⟨_, _⟩, k⟩; fin_cases k <;> rfl
  map_smul' _ _ := by ext ⟨⟨_, _⟩, k⟩; fin_cases k <;> rfl
  invFun x := ⟨fun m φ ↦ x ((m, φ), 0), fun m φ ↦ x ((m, φ), 1)⟩
  left_inv _ := by ext _ _ <;> rfl
  right_inv _ := by ext ⟨⟨_, _⟩, k⟩; fin_cases k <;> rfl
@[simp] lemma equivEuclidean_apply_zero {n : ℕ} (s : SlackCurrent n) (p : Fin n × Phase) :
    equivEuclidean n s (p, 0) = s.iRe p.1 p.2 := rfl
@[simp] lemma equivEuclidean_apply_one {n : ℕ} (s : SlackCurrent n) (p : Fin n × Phase) :
    equivEuclidean n s (p, 1) = s.iIm p.1 p.2 := rfl
@[simp] lemma equivEuclidean_symm_iRe {n : ℕ}
    (x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) (m : Fin n) (φ : Phase) :
    ((equivEuclidean n).symm x).iRe m φ = x ((m, φ), 0) := rfl
@[simp] lemma equivEuclidean_symm_iIm {n : ℕ}
    (x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) (m : Fin n) (φ : Phase) :
    ((equivEuclidean n).symm x).iIm m φ = x ((m, φ), 1) := rfl

/-- Squared Euclidean norm of `SlackCurrent.equivEuclidean n s` equals the sum of squared current
magnitudes across all buses and phases. -/
theorem norm_sq_equivEuclidean {n : ℕ} (s : SlackCurrent n) :
    ‖equivEuclidean n s‖ ^ 2 =
      ∑ m : Fin n, ∑ φ : Phase, ((s.iRe m φ) ^ 2 + (s.iIm m φ) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, equivEuclidean_apply_zero,
    equivEuclidean_apply_one, Fintype.sum_prod_type]

/-- Support restriction requiring `s.iRe m φ = 0` and `s.iIm m φ = 0` outside a candidate bus-phase
set `S`. -/
def SupportedOn {n : ℕ} (S : Set (Fin n × Phase)) (s : SlackCurrent n) : Prop :=
  ∀ (m : Fin n) (φ : Phase), (m, φ) ∉ S → s.iRe m φ = 0 ∧ s.iIm m φ = 0
lemma supportedOn_def {n : ℕ} (S : Set (Fin n × Phase)) (s : SlackCurrent n) :
    SupportedOn S s =
      ∀ (m : Fin n) (φ : Phase), (m, φ) ∉ S → s.iRe m φ = 0 ∧ s.iIm m φ = 0 := rfl
@[simp, grind =] lemma supportedOn_iff {n : ℕ} (S : Set (Fin n × Phase)) (s : SlackCurrent n) :
    SupportedOn S s ↔
      ∀ (m : Fin n) (φ : Phase), (m, φ) ∉ S → s.iRe m φ = 0 ∧ s.iIm m φ = 0 := Iff.rfl

end SlackCurrent

/-- Nodal TPIA-I cost summand `((s.iRe m φ)^2 + (s.iIm m φ)^2) * voltageMagSq V m φ`, equal to the
squared complex slack power magnitude at bus `m` and phase `φ`. -/
def tpiaICostSummand {n : ℕ} (V : RectangularVoltage n) (s : SlackCurrent n)
    (m : Fin n) (φ : Phase) : ℝ :=
  ((s.iRe m φ) ^ 2 + (s.iIm m φ) ^ 2) * voltageMagSq V m φ
lemma tpiaICostSummand_def {n : ℕ} (V : RectangularVoltage n) (s : SlackCurrent n)
    (m : Fin n) (φ : Phase) :
    tpiaICostSummand V s m φ = ((s.iRe m φ) ^ 2 + (s.iIm m φ) ^ 2) * voltageMagSq V m φ := rfl
@[simp] lemma tpiaICostSummand_zero_right {n : ℕ} (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) : tpiaICostSummand V 0 m φ = 0 := by simp [tpiaICostSummand_def]
@[simp] lemma tpiaICostSummand_zero_left {n : ℕ} (s : SlackCurrent n) (m : Fin n) (φ : Phase) :
    tpiaICostSummand 0 s m φ = 0 := by simp [tpiaICostSummand_def]

/-- `tpiaICostSummand` is nonnegative at every bus and phase. -/
theorem tpiaICostSummand_nonneg {n : ℕ} (V : RectangularVoltage n) (s : SlackCurrent n)
    (m : Fin n) (φ : Phase) : 0 ≤ tpiaICostSummand V s m φ :=
  mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (voltageMagSq_nonneg V m φ)

/-- When `0 < voltageMagSq V m φ`, `tpiaICostSummand V s m φ = 0` holds if and only if both real
and imaginary slack currents at `(m, φ)` vanish. -/
theorem tpiaICostSummand_eq_zero_iff {n : ℕ} {V : RectangularVoltage n} (s : SlackCurrent n)
    {m : Fin n} {φ : Phase} (hV : 0 < voltageMagSq V m φ) :
    tpiaICostSummand V s m φ = 0 ↔ s.iRe m φ = 0 ∧ s.iIm m φ = 0 := by
  rw [tpiaICostSummand_def, mul_eq_zero, or_iff_left hV.ne',
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

/-- TPIA-I total objective `tpiaTotalObj α (tpiaICostSummand V s)`. -/
def tpiaIObj {n : ℕ} (α : ℝ) (V : RectangularVoltage n) (s : SlackCurrent n) : ℝ :=
  tpiaTotalObj α (tpiaICostSummand V s)
lemma tpiaIObj_def {n : ℕ} (α : ℝ) (V : RectangularVoltage n) (s : SlackCurrent n) :
    tpiaIObj α V s = tpiaTotalObj α (tpiaICostSummand V s) := rfl
@[simp] lemma tpiaIObj_zero_slack {n : ℕ} (α : ℝ) (V : RectangularVoltage n) :
    tpiaIObj α V 0 = 0 := by simp [tpiaIObj_def, tpiaTotalObj_def]
@[simp] lemma tpiaIObj_zero_alpha {n : ℕ} (V : RectangularVoltage n) (s : SlackCurrent n) :
    tpiaIObj 0 V s = 0 := tpiaTotalObj_zero_left _

/-- Nonnegativity of `tpiaIObj α V s` for `0 ≤ α`. -/
theorem tpiaIObj_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (V : RectangularVoltage n)
    (s : SlackCurrent n) : 0 ≤ tpiaIObj α V s :=
  tpiaTotalObj_nonneg hα (tpiaICostSummand_nonneg V s)

/-- On nonvanishing voltages with `0 < α`, `tpiaIObj α V s = 0` holds if and only if `s = 0`. -/
theorem tpiaIObj_eq_zero_iff {n : ℕ} {α : ℝ} {V : RectangularVoltage n} (hα : 0 < α)
    (hV : IsNonvanishingVoltage V) (s : SlackCurrent n) : tpiaIObj α V s = 0 ↔ s = 0 := by
  rw [tpiaIObj_def, tpiaTotalObj_eq_zero_iff hα (tpiaICostSummand_nonneg V s)]
  refine ⟨fun h ↦ SlackCurrent.ext
      (funext fun m ↦ funext fun φ ↦ ((tpiaICostSummand_eq_zero_iff s (hV m φ)).mp (h m φ)).1)
      (funext fun m ↦ funext fun φ ↦ ((tpiaICostSummand_eq_zero_iff s (hV m φ)).mp (h m φ)).2), ?_⟩
  rintro rfl m φ; exact tpiaICostSummand_zero_right V m φ

/-- Real KCL slack current injection `h_r` in TPIA-I, given directly by `s.iRe`. -/
def tpiaICurrentRe {n : ℕ} (s : SlackCurrent n) (m : Fin n) (φ : Phase) : ℝ := s.iRe m φ
/-- Imaginary KCL slack current injection `h_i` in TPIA-I, given directly by `s.iIm`. -/
def tpiaICurrentIm {n : ℕ} (s : SlackCurrent n) (m : Fin n) (φ : Phase) : ℝ := s.iIm m φ
lemma tpiaICurrentRe_def {n : ℕ} (s : SlackCurrent n) (m : Fin n) (φ : Phase) :
    tpiaICurrentRe s m φ = s.iRe m φ := rfl
lemma tpiaICurrentIm_def {n : ℕ} (s : SlackCurrent n) (m : Fin n) (φ : Phase) :
    tpiaICurrentIm s m φ = s.iIm m φ := rfl
@[simp] lemma tpiaICurrentRe_zero {n : ℕ} : tpiaICurrentRe (0 : SlackCurrent n) = 0 := rfl
@[simp] lemma tpiaICurrentIm_zero {n : ℕ} : tpiaICurrentIm (0 : SlackCurrent n) = 0 := rfl

/-- Post-processed complex slack power `S_f = V * conj(I_f)` in TPIA-I at bus `m` and phase `φ`. -/
def tpiaIComplexPower {n : ℕ} (V : RectangularVoltage n) (s : SlackCurrent n)
    (m : Fin n) (φ : Phase) : ℂ :=
  V.toComplex m φ * star (s.toComplex m φ)
/-- Post-processed active (real) slack power `V_R * i_{fR} + V_I * i_{fI}` in TPIA-I at bus `m` and
phase `φ`. -/
def tpiaIActivePower {n : ℕ} (V : RectangularVoltage n) (s : SlackCurrent n)
    (m : Fin n) (φ : Phase) : ℝ :=
  V.re m φ * s.iRe m φ + V.im m φ * s.iIm m φ
/-- Post-processed reactive slack power `V_I * i_{fR} - V_R * i_{fI}` in TPIA-I at bus `m` and
phase `φ`. -/
def tpiaIReactivePower {n : ℕ} (V : RectangularVoltage n) (s : SlackCurrent n)
    (m : Fin n) (φ : Phase) : ℝ :=
  V.im m φ * s.iRe m φ - V.re m φ * s.iIm m φ
lemma tpiaIComplexPower_def {n : ℕ} (V : RectangularVoltage n) (s : SlackCurrent n)
    (m : Fin n) (φ : Phase) :
    tpiaIComplexPower V s m φ = V.toComplex m φ * star (s.toComplex m φ) := rfl
lemma tpiaIActivePower_def {n : ℕ} (V : RectangularVoltage n) (s : SlackCurrent n)
    (m : Fin n) (φ : Phase) :
    tpiaIActivePower V s m φ = V.re m φ * s.iRe m φ + V.im m φ * s.iIm m φ := rfl
lemma tpiaIReactivePower_def {n : ℕ} (V : RectangularVoltage n) (s : SlackCurrent n)
    (m : Fin n) (φ : Phase) :
    tpiaIReactivePower V s m φ = V.im m φ * s.iRe m φ - V.re m φ * s.iIm m φ := rfl

/-- Real part of `tpiaIComplexPower` equals `tpiaIActivePower`. -/
@[simp] theorem re_tpiaIComplexPower {n : ℕ} (V : RectangularVoltage n) (s : SlackCurrent n)
    (m : Fin n) (φ : Phase) :
    (tpiaIComplexPower V s m φ).re = tpiaIActivePower V s m φ := by
  simp only [tpiaIComplexPower_def, tpiaIActivePower_def, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, RectangularVoltage.toComplex_re,
    RectangularVoltage.toComplex_im, SlackCurrent.toComplex_re, SlackCurrent.toComplex_im,
    mul_neg, sub_neg_eq_add]

/-- Imaginary part of `tpiaIComplexPower` equals `tpiaIReactivePower`. -/
@[simp] theorem im_tpiaIComplexPower {n : ℕ} (V : RectangularVoltage n) (s : SlackCurrent n)
    (m : Fin n) (φ : Phase) :
    (tpiaIComplexPower V s m φ).im = tpiaIReactivePower V s m φ := by
  simp only [tpiaIComplexPower_def, tpiaIReactivePower_def, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, RectangularVoltage.toComplex_re,
    RectangularVoltage.toComplex_im, SlackCurrent.toComplex_re, SlackCurrent.toComplex_im,
    mul_neg]; ring

/-- Sum of squares of post-processed active and reactive slack power equals `tpiaICostSummand`. -/
theorem tpiaIActivePower_sq_add_tpiaIReactivePower_sq {n : ℕ} (V : RectangularVoltage n)
    (s : SlackCurrent n) (m : Fin n) (φ : Phase) :
    (tpiaIActivePower V s m φ) ^ 2 + (tpiaIReactivePower V s m φ) ^ 2 =
      tpiaICostSummand V s m φ := by
  rw [tpiaIActivePower_def, tpiaIReactivePower_def, tpiaICostSummand_def, voltageMagSq_def]; ring

/-- Squared complex magnitude `Complex.normSq (tpiaIComplexPower V s m φ)` equals
`tpiaICostSummand V s m φ`. -/
theorem normSq_tpiaIComplexPower {n : ℕ} (V : RectangularVoltage n) (s : SlackCurrent n)
    (m : Fin n) (φ : Phase) :
    Complex.normSq (tpiaIComplexPower V s m φ) = tpiaICostSummand V s m φ := by
  rw [Complex.normSq_apply, re_tpiaIComplexPower, im_tpiaIComplexPower, ← sq, ← sq,
    tpiaIActivePower_sq_add_tpiaIReactivePower_sq]

/-- Unbounded TPIA-I feasibility predicate on nonvanishing voltages. -/
def IsTpiaIFeasible {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (s : SlackCurrent n) : Prop :=
  IsNonvanishingVoltage V ∧ SatisfiesSlackKCL net V (tpiaICurrentRe s) (tpiaICurrentIm s)
@[simp, grind =] lemma isTpiaIFeasible_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (s : SlackCurrent n) :
    IsTpiaIFeasible net V s ↔
      IsNonvanishingVoltage V ∧
        SatisfiesSlackKCL net V (tpiaICurrentRe s) (tpiaICurrentIm s) := Iff.rfl

/-- Voltage-bounded TPIA-I feasibility predicate. -/
def IsBoundedTpiaIFeasible {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (V : RectangularVoltage n) (s : SlackCurrent n) : Prop :=
  SatisfiesVoltageBounds bounds V ∧ IsTpiaIFeasible net V s
@[simp, grind =] lemma isBoundedTpiaIFeasible_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (V : RectangularVoltage n) (s : SlackCurrent n) :
    IsBoundedTpiaIFeasible net bounds V s ↔
      SatisfiesVoltageBounds bounds V ∧ IsTpiaIFeasible net V s := Iff.rfl

/-- Unique slack current profile determined directly by the rectangular KCL mismatch of
`(net, V)`. -/
noncomputable def uniqueSlackCurrent {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) : SlackCurrent n :=
  ⟨kclMismatchRe net V, kclMismatchIm net V⟩
lemma uniqueSlackCurrent_def {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n) :
    uniqueSlackCurrent net V = ⟨kclMismatchRe net V, kclMismatchIm net V⟩ := rfl
@[simp] lemma uniqueSlackCurrent_iRe {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) : (uniqueSlackCurrent net V).iRe = kclMismatchRe net V := rfl
@[simp] lemma uniqueSlackCurrent_iIm {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) : (uniqueSlackCurrent net V).iIm = kclMismatchIm net V := rfl

/-- A slack current vector `s` satisfies the TPIA-I KCL equations at `(net, V)` if and only if
`s = uniqueSlackCurrent net V`. -/
theorem satisfiesSlackKCL_tpiaI_iff_eq_uniqueSlackCurrent {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (s : SlackCurrent n) :
    SatisfiesSlackKCL net V (tpiaICurrentRe s) (tpiaICurrentIm s) ↔
      s = uniqueSlackCurrent net V := by
  rw [satisfiesSlackKCL_iff_eq]
  refine ⟨fun h ↦ SlackCurrent.ext (funext fun m ↦ funext fun φ ↦ (h m φ).1.symm)
    (funext fun m ↦ funext fun φ ↦ (h m φ).2.symm), ?_⟩
  rintro rfl _ _; exact ⟨rfl, rfl⟩

/-- `IsTpiaIFeasible net V s` holds if and only if `V` is nonvanishing and
`s = uniqueSlackCurrent net V`. -/
theorem isTpiaIFeasible_iff_eq_uniqueSlackCurrent {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (s : SlackCurrent n) :
    IsTpiaIFeasible net V s ↔ IsNonvanishingVoltage V ∧ s = uniqueSlackCurrent net V := by
  rw [isTpiaIFeasible_iff, satisfiesSlackKCL_tpiaI_iff_eq_uniqueSlackCurrent]

/-- Zero-slack TPIA-I feasibility is equivalent to `IsPowerFlowSolution`. -/
theorem isTpiaIFeasible_zero_iff_isPowerFlowSolution {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) :
    IsTpiaIFeasible net V 0 ↔ IsPowerFlowSolution net V := by
  rw [isTpiaIFeasible_iff, tpiaICurrentRe_zero, tpiaICurrentIm_zero, satisfiesSlackKCL_zero_iff,
    isPowerFlowSolution_iff]

/-- Zero-slack voltage-bounded TPIA-I feasibility is equivalent to `IsBoundedPowerFlowSolution`. -/
theorem isBoundedTpiaIFeasible_zero_iff_isBoundedPowerFlowSolution {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) (V : RectangularVoltage n) :
    IsBoundedTpiaIFeasible net bounds V 0 ↔ IsBoundedPowerFlowSolution net bounds V := by
  rw [isBoundedTpiaIFeasible_iff, isTpiaIFeasible_zero_iff_isPowerFlowSolution,
    isBoundedPowerFlowSolution_iff]

/-- Bilinear voltage-dependent constraint restricting a TPIA-I slack current profile `s` to inject
zero active power at every bus and phase under voltage `V`. -/
def IsTpiaIReactiveOnly {n : ℕ} (V : RectangularVoltage n) (s : SlackCurrent n) : Prop :=
  ∀ (m : Fin n) (φ : Phase), tpiaIActivePower V s m φ = 0
lemma isTpiaIReactiveOnly_def {n : ℕ} (V : RectangularVoltage n) (s : SlackCurrent n) :
    IsTpiaIReactiveOnly V s = ∀ (m : Fin n) (φ : Phase), tpiaIActivePower V s m φ = 0 := rfl
@[simp, grind =] lemma isTpiaIReactiveOnly_iff {n : ℕ} (V : RectangularVoltage n)
    (s : SlackCurrent n) :
    IsTpiaIReactiveOnly V s ↔ ∀ (m : Fin n) (φ : Phase), tpiaIActivePower V s m φ = 0 := Iff.rfl

/-- A slack current pair `(s.iRe m φ, s.iIm m φ)` produces zero active power across all
nonvanishing voltage profiles if and only if both current components vanish; consequently, TPIA-I
cannot restrict slack injections to purely reactive power via variable elimination alone without
introducing bilinear voltage-current equality constraints. -/
theorem forall_isNonvanishingVoltage_tpiaIActivePower_eq_zero_iff {n : ℕ} (s : SlackCurrent n)
    (m : Fin n) (φ : Phase) :
    (∀ V : RectangularVoltage n, IsNonvanishingVoltage V → tpiaIActivePower V s m φ = 0) ↔
      s.iRe m φ = 0 ∧ s.iIm m φ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hRe, hIm⟩ V _ ↦ by simp [tpiaIActivePower_def, hRe, hIm]⟩
  have h₁ := h ⟨fun _ _ ↦ 1, fun _ _ ↦ 0⟩
    ((isNonvanishingVoltage_iff _).mpr fun _ _ ↦ by rw [voltageMagSq_def]; norm_num)
  have h₂ := h ⟨fun _ _ ↦ 0, fun _ _ ↦ 1⟩
    ((isNonvanishingVoltage_iff _).mpr fun _ _ ↦ by rw [voltageMagSq_def]; norm_num)
  rw [tpiaIActivePower_def] at h₁ h₂
  simp only [one_mul, zero_mul, add_zero, zero_add] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-! ### TPIA-PQ and TPIA-Q slack power formulations -/

/-- Nodal active and reactive three-phase slack power variables across `n` buses. -/
@[ext]
structure SlackPower (n : ℕ) where
  /-- Active (real) nodal slack power variable at each bus and phase. -/
  pSlack : Fin n → Phase → ℝ
  /-- Reactive nodal slack power variable at each bus and phase. -/
  qSlack : Fin n → Phase → ℝ

namespace SlackPower

/-- Zero slack power profile across `n` buses. -/
instance instZero {n : ℕ} : Zero (SlackPower n) := ⟨⟨0, 0⟩⟩
/-- Pointwise addition of slack power profiles. -/
instance instAdd {n : ℕ} : Add (SlackPower n) :=
  ⟨fun s t ↦ ⟨s.pSlack + t.pSlack, s.qSlack + t.qSlack⟩⟩
/-- Pointwise negation of slack power profiles. -/
instance instNeg {n : ℕ} : Neg (SlackPower n) := ⟨fun s ↦ ⟨-s.pSlack, -s.qSlack⟩⟩
/-- Pointwise subtraction of slack power profiles. -/
instance instSub {n : ℕ} : Sub (SlackPower n) :=
  ⟨fun s t ↦ ⟨s.pSlack - t.pSlack, s.qSlack - t.qSlack⟩⟩
/-- Real scalar multiplication on slack power profiles. -/
instance instSMulReal {n : ℕ} : SMul ℝ (SlackPower n) := ⟨fun c s ↦ ⟨c • s.pSlack, c • s.qSlack⟩⟩

@[simp] lemma zero_pSlack {n : ℕ} : (0 : SlackPower n).pSlack = 0 := rfl
@[simp] lemma zero_qSlack {n : ℕ} : (0 : SlackPower n).qSlack = 0 := rfl
@[simp] lemma add_pSlack {n : ℕ} (s t : SlackPower n) : (s + t).pSlack = s.pSlack + t.pSlack := rfl
@[simp] lemma add_qSlack {n : ℕ} (s t : SlackPower n) : (s + t).qSlack = s.qSlack + t.qSlack := rfl
@[simp] lemma neg_pSlack {n : ℕ} (s : SlackPower n) : (-s).pSlack = -s.pSlack := rfl
@[simp] lemma neg_qSlack {n : ℕ} (s : SlackPower n) : (-s).qSlack = -s.qSlack := rfl
@[simp] lemma sub_pSlack {n : ℕ} (s t : SlackPower n) : (s - t).pSlack = s.pSlack - t.pSlack := rfl
@[simp] lemma sub_qSlack {n : ℕ} (s t : SlackPower n) : (s - t).qSlack = s.qSlack - t.qSlack := rfl
@[simp] lemma smul_pSlack {n : ℕ} (c : ℝ) (s : SlackPower n) : (c • s).pSlack = c • s.pSlack := rfl
@[simp] lemma smul_qSlack {n : ℕ} (c : ℝ) (s : SlackPower n) : (c • s).qSlack = c • s.qSlack := rfl

/-- Abelian group structure on `SlackPower n` under pointwise operations. -/
instance instAddCommGroup {n : ℕ} : AddCommGroup (SlackPower n) :=
  { add_assoc := fun _ _ _ ↦ by ext _ _ <;> exact add_assoc _ _ _
    zero_add := fun _ ↦ by ext _ _ <;> exact zero_add _
    add_zero := fun _ ↦ by ext _ _ <;> exact add_zero _
    nsmul := fun k s ↦ ⟨k • s.pSlack, k • s.qSlack⟩
    nsmul_zero := fun _ ↦ by ext _ _ <;> exact zero_nsmul _
    nsmul_succ := fun k _ ↦ by ext _ _ <;> exact succ_nsmul _ k
    neg_add_cancel := fun _ ↦ by ext _ _ <;> exact neg_add_cancel _
    sub_eq_add_neg := fun _ _ ↦ by ext _ _ <;> exact sub_eq_add_neg _ _
    zsmul := fun k s ↦ ⟨k • s.pSlack, k • s.qSlack⟩
    zsmul_zero' := fun _ ↦ by ext _ _ <;> exact zero_zsmul _
    zsmul_succ' := fun k _ ↦ by ext _ _ <;> exact SubNegMonoid.zsmul_succ' k _
    zsmul_neg' := fun k _ ↦ by ext _ _ <;> exact SubNegMonoid.zsmul_neg' k _
    add_comm := fun _ _ ↦ by ext _ _ <;> exact add_comm _ _ }

/-- Real vector space structure on `SlackPower n`. -/
instance instModuleReal {n : ℕ} : Module ℝ (SlackPower n) where
  one_smul _ := by ext _ _ <;> exact one_mul _
  mul_smul a b _ := by ext _ _ <;> exact mul_assoc a b _
  smul_zero a := by ext _ _ <;> exact mul_zero a
  smul_add a _ _ := by ext _ _ <;> exact mul_add a _ _
  add_smul a b _ := by ext _ _ <;> exact add_mul a b _
  zero_smul _ := by ext _ _ <;> exact zero_mul _

/-- Complex apparent power representation `P_s + i Q_s` of a slack power profile. -/
def toComplex {n : ℕ} (s : SlackPower n) (m : Fin n) (φ : Phase) : ℂ := ⟨s.pSlack m φ, s.qSlack m φ⟩
lemma toComplex_def {n : ℕ} (s : SlackPower n) (m : Fin n) (φ : Phase) :
    s.toComplex m φ = ⟨s.pSlack m φ, s.qSlack m φ⟩ := rfl
@[simp] lemma toComplex_re {n : ℕ} (s : SlackPower n) (m : Fin n) (φ : Phase) :
    (s.toComplex m φ).re = s.pSlack m φ := rfl
@[simp] lemma toComplex_im {n : ℕ} (s : SlackPower n) (m : Fin n) (φ : Phase) :
    (s.toComplex m φ).im = s.qSlack m φ := rfl
@[simp] lemma toComplex_zero {n : ℕ} : (0 : SlackPower n).toComplex = 0 := by funext _ _; rfl

/-- Real-linear equivalence between `SlackPower n` and the finite-dimensional Euclidean space
`EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)`, indexing coordinate `0` as `pSlack` and `1` as
`qSlack`. -/
noncomputable def equivEuclidean (n : ℕ) :
    SlackPower n ≃ₗ[ℝ] EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) where
  toFun s :=
    WithLp.toLp 2 fun p ↦ Fin.cases (s.pSlack p.1.1 p.1.2) (fun _ ↦ s.qSlack p.1.1 p.1.2) p.2
  map_add' _ _ := by ext ⟨⟨_, _⟩, k⟩; fin_cases k <;> rfl
  map_smul' _ _ := by ext ⟨⟨_, _⟩, k⟩; fin_cases k <;> rfl
  invFun x := ⟨fun m φ ↦ x ((m, φ), 0), fun m φ ↦ x ((m, φ), 1)⟩
  left_inv _ := by ext _ _ <;> rfl
  right_inv _ := by ext ⟨⟨_, _⟩, k⟩; fin_cases k <;> rfl
@[simp] lemma equivEuclidean_apply_zero {n : ℕ} (s : SlackPower n) (p : Fin n × Phase) :
    equivEuclidean n s (p, 0) = s.pSlack p.1 p.2 := rfl
@[simp] lemma equivEuclidean_apply_one {n : ℕ} (s : SlackPower n) (p : Fin n × Phase) :
    equivEuclidean n s (p, 1) = s.qSlack p.1 p.2 := rfl
@[simp] lemma equivEuclidean_symm_pSlack {n : ℕ}
    (x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) (m : Fin n) (φ : Phase) :
    ((equivEuclidean n).symm x).pSlack m φ = x ((m, φ), 0) := rfl
@[simp] lemma equivEuclidean_symm_qSlack {n : ℕ}
    (x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) (m : Fin n) (φ : Phase) :
    ((equivEuclidean n).symm x).qSlack m φ = x ((m, φ), 1) := rfl

/-- Squared Euclidean norm of `SlackPower.equivEuclidean n s` equals the sum of squared apparent
slack powers across all buses and phases. -/
theorem norm_sq_equivEuclidean {n : ℕ} (s : SlackPower n) :
    ‖equivEuclidean n s‖ ^ 2 =
      ∑ m : Fin n, ∑ φ : Phase, ((s.pSlack m φ) ^ 2 + (s.qSlack m φ) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, equivEuclidean_apply_zero,
    equivEuclidean_apply_one, Fintype.sum_prod_type]

/-- Support restriction requiring `s.pSlack m φ = 0` and `s.qSlack m φ = 0` outside a candidate
bus-phase set `S`. -/
def SupportedOn {n : ℕ} (S : Set (Fin n × Phase)) (s : SlackPower n) : Prop :=
  ∀ (m : Fin n) (φ : Phase), (m, φ) ∉ S → s.pSlack m φ = 0 ∧ s.qSlack m φ = 0
lemma supportedOn_def {n : ℕ} (S : Set (Fin n × Phase)) (s : SlackPower n) :
    SupportedOn S s =
      ∀ (m : Fin n) (φ : Phase), (m, φ) ∉ S → s.pSlack m φ = 0 ∧ s.qSlack m φ = 0 := rfl
@[simp, grind =] lemma supportedOn_iff {n : ℕ} (S : Set (Fin n × Phase)) (s : SlackPower n) :
    SupportedOn S s ↔
      ∀ (m : Fin n) (φ : Phase), (m, φ) ∉ S → s.pSlack m φ = 0 ∧ s.qSlack m φ = 0 := Iff.rfl

/-- Purely reactive slack power profile `⟨0, qSlack⟩` modeling reactive compensation devices such
as STATCOMs in TPIA-Q. -/
def ofReactive {n : ℕ} (qSlack : Fin n → Phase → ℝ) : SlackPower n := ⟨0, qSlack⟩
lemma ofReactive_def {n : ℕ} (qSlack : Fin n → Phase → ℝ) : ofReactive qSlack = ⟨0, qSlack⟩ := rfl
@[simp] lemma ofReactive_pSlack {n : ℕ} (qSlack : Fin n → Phase → ℝ) :
    (ofReactive qSlack).pSlack = 0 := rfl
@[simp] lemma ofReactive_qSlack {n : ℕ} (qSlack : Fin n → Phase → ℝ) :
    (ofReactive qSlack).qSlack = qSlack := rfl
@[simp] lemma ofReactive_zero {n : ℕ} : ofReactive (0 : Fin n → Phase → ℝ) = 0 := rfl

/-- Predicate stating that a slack power profile has zero active power `s.pSlack = 0` everywhere. -/
def IsReactiveOnly {n : ℕ} (s : SlackPower n) : Prop := s.pSlack = 0
lemma isReactiveOnly_def {n : ℕ} (s : SlackPower n) : s.IsReactiveOnly = (s.pSlack = 0) := rfl
@[simp, grind =] lemma isReactiveOnly_iff {n : ℕ} (s : SlackPower n) :
    s.IsReactiveOnly ↔ s.pSlack = 0 := Iff.rfl

/-- `s.IsReactiveOnly` holds if and only if `s = SlackPower.ofReactive qSlack` for some `qSlack`. -/
theorem isReactiveOnly_iff_exists_ofReactive {n : ℕ} (s : SlackPower n) :
    s.IsReactiveOnly ↔ ∃ qSlack : Fin n → Phase → ℝ, s = ofReactive qSlack := by
  rw [isReactiveOnly_iff]
  exact ⟨fun h ↦ ⟨s.qSlack, SlackPower.ext h rfl⟩, fun ⟨_, h⟩ ↦ by rw [h]; rfl⟩

end SlackPower

/-- Nodal TPIA-PQ cost summand `(s.pSlack m φ)^2 + (s.qSlack m φ)^2` at bus `m` and phase `φ`. -/
def tpiaPQCostSummand {n : ℕ} (s : SlackPower n) (m : Fin n) (φ : Phase) : ℝ :=
  (s.pSlack m φ) ^ 2 + (s.qSlack m φ) ^ 2
lemma tpiaPQCostSummand_def {n : ℕ} (s : SlackPower n) (m : Fin n) (φ : Phase) :
    tpiaPQCostSummand s m φ = (s.pSlack m φ) ^ 2 + (s.qSlack m φ) ^ 2 := rfl
@[simp] lemma tpiaPQCostSummand_zero {n : ℕ} (m : Fin n) (φ : Phase) :
    tpiaPQCostSummand (0 : SlackPower n) m φ = 0 := by simp [tpiaPQCostSummand_def]
@[simp] lemma tpiaPQCostSummand_ofReactive {n : ℕ} (qSlack : Fin n → Phase → ℝ)
    (m : Fin n) (φ : Phase) :
    tpiaPQCostSummand (SlackPower.ofReactive qSlack) m φ = (qSlack m φ) ^ 2 := by
  simp [tpiaPQCostSummand_def]

/-- `tpiaPQCostSummand` is nonnegative at every bus and phase. -/
theorem tpiaPQCostSummand_nonneg {n : ℕ} (s : SlackPower n) (m : Fin n) (φ : Phase) :
    0 ≤ tpiaPQCostSummand s m φ :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `tpiaPQCostSummand s m φ = 0` holds if and only if both `s.pSlack m φ = 0` and
`s.qSlack m φ = 0`. -/
theorem tpiaPQCostSummand_eq_zero_iff {n : ℕ} (s : SlackPower n) (m : Fin n) (φ : Phase) :
    tpiaPQCostSummand s m φ = 0 ↔ s.pSlack m φ = 0 ∧ s.qSlack m φ = 0 := by
  rw [tpiaPQCostSummand_def, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff]

/-- TPIA-PQ total objective `tpiaTotalObj α (tpiaPQCostSummand s)`, purely quadratic in `s`. -/
def tpiaPQObj {n : ℕ} (α : ℝ) (s : SlackPower n) : ℝ :=
  tpiaTotalObj α (tpiaPQCostSummand s)
lemma tpiaPQObj_def {n : ℕ} (α : ℝ) (s : SlackPower n) :
    tpiaPQObj α s = tpiaTotalObj α (tpiaPQCostSummand s) := rfl
@[simp] lemma tpiaPQObj_zero_slack {n : ℕ} (α : ℝ) :
    tpiaPQObj α (0 : SlackPower n) = 0 := by simp [tpiaPQObj_def, tpiaTotalObj_def]
@[simp] lemma tpiaPQObj_zero_alpha {n : ℕ} (s : SlackPower n) :
    tpiaPQObj 0 s = 0 := tpiaTotalObj_zero_left _

/-- `tpiaPQObj α s` equals `α * ‖SlackPower.equivEuclidean n s‖ ^ 2`. -/
theorem tpiaPQObj_eq_mul_norm_sq_equivEuclidean {n : ℕ} (α : ℝ) (s : SlackPower n) :
    tpiaPQObj α s = α * ‖SlackPower.equivEuclidean n s‖ ^ 2 := by
  rw [tpiaPQObj_def, tpiaTotalObj_eq_mul_sum, SlackPower.norm_sq_equivEuclidean]; rfl

/-- Nonnegativity of `tpiaPQObj α s` for `0 ≤ α`. -/
theorem tpiaPQObj_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (s : SlackPower n) :
    0 ≤ tpiaPQObj α s :=
  tpiaTotalObj_nonneg hα (tpiaPQCostSummand_nonneg s)

/-- For `0 < α`, `tpiaPQObj α s = 0` holds if and only if `s = 0`. -/
theorem tpiaPQObj_eq_zero_iff {n : ℕ} {α : ℝ} (hα : 0 < α) (s : SlackPower n) :
    tpiaPQObj α s = 0 ↔ s = 0 := by
  rw [tpiaPQObj_def, tpiaTotalObj_eq_zero_iff hα (tpiaPQCostSummand_nonneg s)]
  refine ⟨fun h ↦ SlackPower.ext
      (funext fun m ↦ funext fun φ ↦ ((tpiaPQCostSummand_eq_zero_iff s m φ).mp (h m φ)).1)
      (funext fun m ↦ funext fun φ ↦ ((tpiaPQCostSummand_eq_zero_iff s m φ).mp (h m φ)).2), ?_⟩
  rintro rfl m φ; exact tpiaPQCostSummand_zero m φ

/-- Real KCL current injection `I^s_R` from slack power variables `s` at voltage `V`. -/
noncomputable def tpiaPQCurrentRe {n : ℕ} (V : RectangularVoltage n) (s : SlackPower n)
    (m : Fin n) (φ : Phase) : ℝ :=
  nlCurrentRe s.pSlack s.qSlack V m φ
/-- Imaginary KCL current injection `I^s_I` from slack power variables `s` at voltage `V`. -/
noncomputable def tpiaPQCurrentIm {n : ℕ} (V : RectangularVoltage n) (s : SlackPower n)
    (m : Fin n) (φ : Phase) : ℝ :=
  nlCurrentIm s.pSlack s.qSlack V m φ
lemma tpiaPQCurrentRe_def {n : ℕ} (V : RectangularVoltage n) (s : SlackPower n)
    (m : Fin n) (φ : Phase) : tpiaPQCurrentRe V s m φ = nlCurrentRe s.pSlack s.qSlack V m φ := rfl
lemma tpiaPQCurrentIm_def {n : ℕ} (V : RectangularVoltage n) (s : SlackPower n)
    (m : Fin n) (φ : Phase) : tpiaPQCurrentIm V s m φ = nlCurrentIm s.pSlack s.qSlack V m φ := rfl
@[simp] lemma tpiaPQCurrentRe_zero {n : ℕ} (V : RectangularVoltage n) :
    tpiaPQCurrentRe V (0 : SlackPower n) = 0 := by ext m φ; simp [tpiaPQCurrentRe_def]
@[simp] lemma tpiaPQCurrentIm_zero {n : ℕ} (V : RectangularVoltage n) :
    tpiaPQCurrentIm V (0 : SlackPower n) = 0 := by ext m φ; simp [tpiaPQCurrentIm_def]

/-- On `0 < voltageMagSq V m φ`, `V * conj(I^s)` recovers the complex slack power
`s.toComplex m φ`. -/
theorem toComplex_mul_star_tpiaPQCurrent {n : ℕ} {V : RectangularVoltage n} (s : SlackPower n)
    {m : Fin n} {φ : Phase} (hV : 0 < voltageMagSq V m φ) :
    V.toComplex m φ * star (⟨tpiaPQCurrentRe V s m φ, tpiaPQCurrentIm V s m φ⟩ : ℂ) =
      s.toComplex m φ := by
  rw [tpiaPQCurrentRe_def, tpiaPQCurrentIm_def, toComplex_mul_star_nlCurrent s.pSlack s.qSlack hV,
    SlackPower.toComplex_def]

/-- On `0 < voltageMagSq V m φ`, the squared TPIA-PQ current magnitude times `voltageMagSq V m φ`
equals `tpiaPQCostSummand s m φ`. -/
theorem tpiaPQCurrent_sq_add_sq_mul_voltageMagSq {n : ℕ} {V : RectangularVoltage n}
    (s : SlackPower n) {m : Fin n} {φ : Phase} (hV : 0 < voltageMagSq V m φ) :
    ((tpiaPQCurrentRe V s m φ) ^ 2 + (tpiaPQCurrentIm V s m φ) ^ 2) * voltageMagSq V m φ =
      tpiaPQCostSummand s m φ := by
  rw [tpiaPQCurrentRe_def, tpiaPQCurrentIm_def, tpiaPQCostSummand_def,
    nlCurrent_sq_add_sq_mul_voltageMagSq s.pSlack s.qSlack hV]

/-- Unbounded TPIA-PQ feasibility predicate on nonvanishing voltages. -/
def IsTpiaPQFeasible {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (s : SlackPower n) : Prop :=
  IsNonvanishingVoltage V ∧ SatisfiesSlackKCL net V (tpiaPQCurrentRe V s) (tpiaPQCurrentIm V s)
@[simp, grind =] lemma isTpiaPQFeasible_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (s : SlackPower n) :
    IsTpiaPQFeasible net V s ↔
      IsNonvanishingVoltage V ∧
        SatisfiesSlackKCL net V (tpiaPQCurrentRe V s) (tpiaPQCurrentIm V s) := Iff.rfl

/-- Voltage-bounded TPIA-PQ feasibility predicate. -/
def IsBoundedTpiaPQFeasible {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (V : RectangularVoltage n) (s : SlackPower n) : Prop :=
  SatisfiesVoltageBounds bounds V ∧ IsTpiaPQFeasible net V s
@[simp, grind =] lemma isBoundedTpiaPQFeasible_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (V : RectangularVoltage n) (s : SlackPower n) :
    IsBoundedTpiaPQFeasible net bounds V s ↔
      SatisfiesVoltageBounds bounds V ∧ IsTpiaPQFeasible net V s := Iff.rfl

/-- Reactive-only TPIA-Q feasibility predicate setting `pSlack = 0` via `SlackPower.ofReactive`. -/
def IsTpiaQFeasible {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (qSlack : Fin n → Phase → ℝ) : Prop :=
  IsTpiaPQFeasible net V (SlackPower.ofReactive qSlack)
lemma isTpiaQFeasible_def {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (qSlack : Fin n → Phase → ℝ) :
    IsTpiaQFeasible net V qSlack = IsTpiaPQFeasible net V (SlackPower.ofReactive qSlack) := rfl
@[simp, grind =] lemma isTpiaQFeasible_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (qSlack : Fin n → Phase → ℝ) :
    IsTpiaQFeasible net V qSlack ↔
      IsNonvanishingVoltage V ∧
        SatisfiesSlackKCL net V
          (tpiaPQCurrentRe V (SlackPower.ofReactive qSlack))
          (tpiaPQCurrentIm V (SlackPower.ofReactive qSlack)) := Iff.rfl

/-- Voltage-bounded reactive-only TPIA-Q feasibility predicate. -/
def IsBoundedTpiaQFeasible {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (V : RectangularVoltage n) (qSlack : Fin n → Phase → ℝ) : Prop :=
  IsBoundedTpiaPQFeasible net bounds V (SlackPower.ofReactive qSlack)
lemma isBoundedTpiaQFeasible_def {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (V : RectangularVoltage n) (qSlack : Fin n → Phase → ℝ) :
    IsBoundedTpiaQFeasible net bounds V qSlack =
      IsBoundedTpiaPQFeasible net bounds V (SlackPower.ofReactive qSlack) := rfl
@[simp, grind =] lemma isBoundedTpiaQFeasible_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (V : RectangularVoltage n) (qSlack : Fin n → Phase → ℝ) :
    IsBoundedTpiaQFeasible net bounds V qSlack ↔
      SatisfiesVoltageBounds bounds V ∧ IsTpiaQFeasible net V qSlack := Iff.rfl

/-- Reactive-only TPIA-Q objective `tpiaPQObj α (SlackPower.ofReactive qSlack)`. -/
def tpiaQObj {n : ℕ} (α : ℝ) (qSlack : Fin n → Phase → ℝ) : ℝ :=
  tpiaPQObj α (SlackPower.ofReactive qSlack)
lemma tpiaQObj_def {n : ℕ} (α : ℝ) (qSlack : Fin n → Phase → ℝ) :
    tpiaQObj α qSlack = tpiaPQObj α (SlackPower.ofReactive qSlack) := rfl
@[simp] lemma tpiaQObj_zero_slack {n : ℕ} (α : ℝ) :
    tpiaQObj α (0 : Fin n → Phase → ℝ) = 0 := by
  rw [tpiaQObj_def, SlackPower.ofReactive_zero, tpiaPQObj_zero_slack]
@[simp] lemma tpiaQObj_zero_alpha {n : ℕ} (qSlack : Fin n → Phase → ℝ) :
    tpiaQObj 0 qSlack = 0 := tpiaPQObj_zero_alpha _

/-- `tpiaQObj α qSlack` equals the scaled sum of squared reactive slack injections. -/
theorem tpiaQObj_eq_tpiaTotalObj_sq {n : ℕ} (α : ℝ) (qSlack : Fin n → Phase → ℝ) :
    tpiaQObj α qSlack = tpiaTotalObj α (fun m φ ↦ (qSlack m φ) ^ 2) := by
  simp only [tpiaQObj_def, tpiaPQObj_def, tpiaTotalObj_def, tpiaPQCostSummand_ofReactive]

/-- Nonnegativity of `tpiaQObj α qSlack` for `0 ≤ α`. -/
theorem tpiaQObj_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (qSlack : Fin n → Phase → ℝ) :
    0 ≤ tpiaQObj α qSlack :=
  tpiaPQObj_nonneg hα (SlackPower.ofReactive qSlack)

/-- For `0 < α`, `tpiaQObj α qSlack = 0` holds if and only if `qSlack = 0`. -/
theorem tpiaQObj_eq_zero_iff {n : ℕ} {α : ℝ} (hα : 0 < α) (qSlack : Fin n → Phase → ℝ) :
    tpiaQObj α qSlack = 0 ↔ qSlack = 0 := by
  rw [tpiaQObj_def, tpiaPQObj_eq_zero_iff hα, SlackPower.ext_iff]; simp

/-- Actionable DER/STATCOM power-upgraded three-phase network obtained by subtracting the
dispatched slack power `(s.pSlack, s.qSlack)` from the nodal load parameters `(net.P, net.Q)`. -/
def ThreePhaseNetwork.withPowerUpgrade {n : ℕ} (net : ThreePhaseNetwork n)
    (s : SlackPower n) : ThreePhaseNetwork n :=
  ⟨net.G, net.B, net.P - s.pSlack, net.Q - s.qSlack⟩
lemma ThreePhaseNetwork.withPowerUpgrade_def {n : ℕ} (net : ThreePhaseNetwork n)
    (s : SlackPower n) :
    net.withPowerUpgrade s = ⟨net.G, net.B, net.P - s.pSlack, net.Q - s.qSlack⟩ := rfl
@[simp] lemma ThreePhaseNetwork.withPowerUpgrade_G {n : ℕ} (net : ThreePhaseNetwork n)
    (s : SlackPower n) : (net.withPowerUpgrade s).G = net.G := rfl
@[simp] lemma ThreePhaseNetwork.withPowerUpgrade_B {n : ℕ} (net : ThreePhaseNetwork n)
    (s : SlackPower n) : (net.withPowerUpgrade s).B = net.B := rfl
@[simp] lemma ThreePhaseNetwork.withPowerUpgrade_P {n : ℕ} (net : ThreePhaseNetwork n)
    (s : SlackPower n) : (net.withPowerUpgrade s).P = net.P - s.pSlack := rfl
@[simp] lemma ThreePhaseNetwork.withPowerUpgrade_Q {n : ℕ} (net : ThreePhaseNetwork n)
    (s : SlackPower n) : (net.withPowerUpgrade s).Q = net.Q - s.qSlack := rfl
@[simp] lemma ThreePhaseNetwork.withPowerUpgrade_zero {n : ℕ} (net : ThreePhaseNetwork n) :
    net.withPowerUpgrade 0 = net := by ext <;> simp [ThreePhaseNetwork.withPowerUpgrade_def]

/-- Subtracting `tpiaPQCurrentRe V s m φ` from the real KCL mismatch of `net` equals the real KCL
mismatch of the power-upgraded network `net.withPowerUpgrade s`. -/
theorem kclMismatchRe_sub_tpiaPQCurrentRe {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (s : SlackPower n) (m : Fin n) (φ : Phase) :
    kclMismatchRe net V m φ - tpiaPQCurrentRe V s m φ =
      kclMismatchRe (net.withPowerUpgrade s) V m φ := by
  rw [kclMismatchRe_def, kclMismatchRe_def, tpiaPQCurrentRe_def, linCurrentRe_def, linCurrentRe_def,
    ThreePhaseNetwork.withPowerUpgrade_G, ThreePhaseNetwork.withPowerUpgrade_B,
    ThreePhaseNetwork.withPowerUpgrade_P, ThreePhaseNetwork.withPowerUpgrade_Q,
    nlCurrentRe_sub_pq]; ring

/-- Subtracting `tpiaPQCurrentIm V s m φ` from the imaginary KCL mismatch of `net` equals the
imaginary KCL mismatch of the power-upgraded network `net.withPowerUpgrade s`. -/
theorem kclMismatchIm_sub_tpiaPQCurrentIm {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (s : SlackPower n) (m : Fin n) (φ : Phase) :
    kclMismatchIm net V m φ - tpiaPQCurrentIm V s m φ =
      kclMismatchIm (net.withPowerUpgrade s) V m φ := by
  rw [kclMismatchIm_def, kclMismatchIm_def, tpiaPQCurrentIm_def, linCurrentIm_def, linCurrentIm_def,
    ThreePhaseNetwork.withPowerUpgrade_G, ThreePhaseNetwork.withPowerUpgrade_B,
    ThreePhaseNetwork.withPowerUpgrade_P, ThreePhaseNetwork.withPowerUpgrade_Q,
    nlCurrentIm_sub_pq]; ring

/-- `(V, s)` is TPIA-PQ feasible for `net` if and only if `V` is a steady-state AC power-flow
solution of `net.withPowerUpgrade s`. -/
theorem isTpiaPQFeasible_iff_isPowerFlowSolution_withPowerUpgrade {n : ℕ}
    (net : ThreePhaseNetwork n) (V : RectangularVoltage n) (s : SlackPower n) :
    IsTpiaPQFeasible net V s ↔ IsPowerFlowSolution (net.withPowerUpgrade s) V := by
  rw [isTpiaPQFeasible_iff, satisfiesSlackKCL_iff, isPowerFlowSolution_iff]
  refine and_congr_right' (forall_congr' fun m ↦ forall_congr' fun φ ↦ ?_)
  rw [kclMismatchRe_sub_tpiaPQCurrentRe, kclMismatchIm_sub_tpiaPQCurrentIm]

/-- `(V, s)` is voltage-bounded TPIA-PQ feasible for `net` if and only if `V` is a voltage-bounded
AC power-flow solution of `net.withPowerUpgrade s`. -/
theorem isBoundedTpiaPQFeasible_iff_isBoundedPowerFlowSolution_withPowerUpgrade {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) (V : RectangularVoltage n)
    (s : SlackPower n) :
    IsBoundedTpiaPQFeasible net bounds V s ↔
      IsBoundedPowerFlowSolution (net.withPowerUpgrade s) bounds V := by
  rw [isBoundedTpiaPQFeasible_iff, isTpiaPQFeasible_iff_isPowerFlowSolution_withPowerUpgrade,
    isBoundedPowerFlowSolution_iff]

/-- Unbounded reactive-only TPIA-Q feasibility of `(V, qSlack)` is equivalent to AC power-flow
feasibility on `net.withPowerUpgrade (SlackPower.ofReactive qSlack)`. -/
theorem isTpiaQFeasible_iff_isPowerFlowSolution_withPowerUpgrade {n : ℕ}
    (net : ThreePhaseNetwork n) (V : RectangularVoltage n) (qSlack : Fin n → Phase → ℝ) :
    IsTpiaQFeasible net V qSlack ↔
      IsPowerFlowSolution (net.withPowerUpgrade (SlackPower.ofReactive qSlack)) V :=
  isTpiaPQFeasible_iff_isPowerFlowSolution_withPowerUpgrade
    net V (SlackPower.ofReactive qSlack)

/-- Reactive-only TPIA-Q feasibility of `(V, qSlack)` is equivalent to voltage-bounded AC
power-flow feasibility after installing reactive compensation `SlackPower.ofReactive qSlack`. -/
theorem isBoundedTpiaQFeasible_iff_isBoundedPowerFlowSolution_withPowerUpgrade {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) (V : RectangularVoltage n)
    (qSlack : Fin n → Phase → ℝ) :
    IsBoundedTpiaQFeasible net bounds V qSlack ↔
      IsBoundedPowerFlowSolution (net.withPowerUpgrade (SlackPower.ofReactive qSlack)) bounds V :=
  isBoundedTpiaPQFeasible_iff_isBoundedPowerFlowSolution_withPowerUpgrade
    net bounds V (SlackPower.ofReactive qSlack)

/-! ### TPIA-GB and TPIA-B slack admittance formulations -/

/-- Nodal shunt slack conductance and susceptance variables across `n` buses. -/
@[ext]
structure SlackAdmittance (n : ℕ) where
  /-- Nodal slack conductance variable at each bus and phase. -/
  gSlack : Fin n → Phase → ℝ
  /-- Nodal slack susceptance variable at each bus and phase. -/
  bSlack : Fin n → Phase → ℝ

namespace SlackAdmittance

/-- Zero slack admittance profile across `n` buses. -/
instance instZero {n : ℕ} : Zero (SlackAdmittance n) := ⟨⟨0, 0⟩⟩
/-- Pointwise addition of slack admittance profiles. -/
instance instAdd {n : ℕ} : Add (SlackAdmittance n) :=
  ⟨fun s t ↦ ⟨s.gSlack + t.gSlack, s.bSlack + t.bSlack⟩⟩
/-- Pointwise negation of slack admittance profiles. -/
instance instNeg {n : ℕ} : Neg (SlackAdmittance n) := ⟨fun s ↦ ⟨-s.gSlack, -s.bSlack⟩⟩
/-- Pointwise subtraction of slack admittance profiles. -/
instance instSub {n : ℕ} : Sub (SlackAdmittance n) :=
  ⟨fun s t ↦ ⟨s.gSlack - t.gSlack, s.bSlack - t.bSlack⟩⟩
/-- Real scalar multiplication on slack admittance profiles. -/
instance instSMulReal {n : ℕ} : SMul ℝ (SlackAdmittance n) :=
  ⟨fun c s ↦ ⟨c • s.gSlack, c • s.bSlack⟩⟩

@[simp] lemma zero_gSlack {n : ℕ} : (0 : SlackAdmittance n).gSlack = 0 := rfl
@[simp] lemma zero_bSlack {n : ℕ} : (0 : SlackAdmittance n).bSlack = 0 := rfl
@[simp] lemma add_gSlack {n : ℕ} (s t : SlackAdmittance n) :
    (s + t).gSlack = s.gSlack + t.gSlack := rfl
@[simp] lemma add_bSlack {n : ℕ} (s t : SlackAdmittance n) :
    (s + t).bSlack = s.bSlack + t.bSlack := rfl
@[simp] lemma neg_gSlack {n : ℕ} (s : SlackAdmittance n) : (-s).gSlack = -s.gSlack := rfl
@[simp] lemma neg_bSlack {n : ℕ} (s : SlackAdmittance n) : (-s).bSlack = -s.bSlack := rfl
@[simp] lemma sub_gSlack {n : ℕ} (s t : SlackAdmittance n) :
    (s - t).gSlack = s.gSlack - t.gSlack := rfl
@[simp] lemma sub_bSlack {n : ℕ} (s t : SlackAdmittance n) :
    (s - t).bSlack = s.bSlack - t.bSlack := rfl
@[simp] lemma smul_gSlack {n : ℕ} (c : ℝ) (s : SlackAdmittance n) :
    (c • s).gSlack = c • s.gSlack := rfl
@[simp] lemma smul_bSlack {n : ℕ} (c : ℝ) (s : SlackAdmittance n) :
    (c • s).bSlack = c • s.bSlack := rfl

/-- Abelian group structure on `SlackAdmittance n` under pointwise operations. -/
instance instAddCommGroup {n : ℕ} : AddCommGroup (SlackAdmittance n) :=
  { add_assoc := fun _ _ _ ↦ by ext _ _ <;> exact add_assoc _ _ _
    zero_add := fun _ ↦ by ext _ _ <;> exact zero_add _
    add_zero := fun _ ↦ by ext _ _ <;> exact add_zero _
    nsmul := fun k s ↦ ⟨k • s.gSlack, k • s.bSlack⟩
    nsmul_zero := fun _ ↦ by ext _ _ <;> exact zero_nsmul _
    nsmul_succ := fun k _ ↦ by ext _ _ <;> exact succ_nsmul _ k
    neg_add_cancel := fun _ ↦ by ext _ _ <;> exact neg_add_cancel _
    sub_eq_add_neg := fun _ _ ↦ by ext _ _ <;> exact sub_eq_add_neg _ _
    zsmul := fun k s ↦ ⟨k • s.gSlack, k • s.bSlack⟩
    zsmul_zero' := fun _ ↦ by ext _ _ <;> exact zero_zsmul _
    zsmul_succ' := fun k _ ↦ by ext _ _ <;> exact SubNegMonoid.zsmul_succ' k _
    zsmul_neg' := fun k _ ↦ by ext _ _ <;> exact SubNegMonoid.zsmul_neg' k _
    add_comm := fun _ _ ↦ by ext _ _ <;> exact add_comm _ _ }

/-- Real vector space structure on `SlackAdmittance n`. -/
instance instModuleReal {n : ℕ} : Module ℝ (SlackAdmittance n) where
  one_smul _ := by ext _ _ <;> exact one_mul _
  mul_smul a b _ := by ext _ _ <;> exact mul_assoc a b _
  smul_zero a := by ext _ _ <;> exact mul_zero a
  smul_add a _ _ := by ext _ _ <;> exact mul_add a _ _
  add_smul a b _ := by ext _ _ <;> exact add_mul a b _
  zero_smul _ := by ext _ _ <;> exact zero_mul _

/-- Real-linear equivalence between `SlackAdmittance n` and the finite-dimensional Euclidean space
`EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)`, indexing coordinate `0` as `gSlack` and `1` as
`bSlack`. -/
noncomputable def equivEuclidean (n : ℕ) :
    SlackAdmittance n ≃ₗ[ℝ] EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) where
  toFun s :=
    WithLp.toLp 2 fun p ↦ Fin.cases (s.gSlack p.1.1 p.1.2) (fun _ ↦ s.bSlack p.1.1 p.1.2) p.2
  map_add' _ _ := by ext ⟨⟨_, _⟩, k⟩; fin_cases k <;> rfl
  map_smul' _ _ := by ext ⟨⟨_, _⟩, k⟩; fin_cases k <;> rfl
  invFun x := ⟨fun m φ ↦ x ((m, φ), 0), fun m φ ↦ x ((m, φ), 1)⟩
  left_inv _ := by ext _ _ <;> rfl
  right_inv _ := by ext ⟨⟨_, _⟩, k⟩; fin_cases k <;> rfl
@[simp] lemma equivEuclidean_apply_zero {n : ℕ} (s : SlackAdmittance n) (p : Fin n × Phase) :
    equivEuclidean n s (p, 0) = s.gSlack p.1 p.2 := rfl
@[simp] lemma equivEuclidean_apply_one {n : ℕ} (s : SlackAdmittance n) (p : Fin n × Phase) :
    equivEuclidean n s (p, 1) = s.bSlack p.1 p.2 := rfl
@[simp] lemma equivEuclidean_symm_gSlack {n : ℕ}
    (x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) (m : Fin n) (φ : Phase) :
    ((equivEuclidean n).symm x).gSlack m φ = x ((m, φ), 0) := rfl
@[simp] lemma equivEuclidean_symm_bSlack {n : ℕ}
    (x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) (m : Fin n) (φ : Phase) :
    ((equivEuclidean n).symm x).bSlack m φ = x ((m, φ), 1) := rfl

/-- Squared Euclidean norm of `SlackAdmittance.equivEuclidean n s` equals the sum of squared
admittance magnitudes across all buses and phases. -/
theorem norm_sq_equivEuclidean {n : ℕ} (s : SlackAdmittance n) :
    ‖equivEuclidean n s‖ ^ 2 =
      ∑ m : Fin n, ∑ φ : Phase, ((s.gSlack m φ) ^ 2 + (s.bSlack m φ) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, equivEuclidean_apply_zero,
    equivEuclidean_apply_one, Fintype.sum_prod_type]

/-- Support restriction requiring `s.gSlack m φ = 0` and `s.bSlack m φ = 0` outside a candidate
bus-phase set `S`. -/
def SupportedOn {n : ℕ} (S : Set (Fin n × Phase)) (s : SlackAdmittance n) : Prop :=
  ∀ (m : Fin n) (φ : Phase), (m, φ) ∉ S → s.gSlack m φ = 0 ∧ s.bSlack m φ = 0
lemma supportedOn_def {n : ℕ} (S : Set (Fin n × Phase)) (s : SlackAdmittance n) :
    SupportedOn S s =
      ∀ (m : Fin n) (φ : Phase), (m, φ) ∉ S → s.gSlack m φ = 0 ∧ s.bSlack m φ = 0 := rfl
@[simp, grind =] lemma supportedOn_iff {n : ℕ} (S : Set (Fin n × Phase)) (s : SlackAdmittance n) :
    SupportedOn S s ↔
      ∀ (m : Fin n) (φ : Phase), (m, φ) ∉ S → s.gSlack m φ = 0 ∧ s.bSlack m φ = 0 := Iff.rfl

/-- Purely capacitive/inductive shunt susceptance profile `⟨0, bSlack⟩` with `gSlack = 0`,
modeling shunt capacitor banks in TPIA-B. -/
def ofSusceptance {n : ℕ} (bSlack : Fin n → Phase → ℝ) : SlackAdmittance n := ⟨0, bSlack⟩
lemma ofSusceptance_def {n : ℕ} (bSlack : Fin n → Phase → ℝ) :
    ofSusceptance bSlack = ⟨0, bSlack⟩ := rfl
@[simp] lemma ofSusceptance_gSlack {n : ℕ} (bSlack : Fin n → Phase → ℝ) :
    (ofSusceptance bSlack).gSlack = 0 := rfl
@[simp] lemma ofSusceptance_bSlack {n : ℕ} (bSlack : Fin n → Phase → ℝ) :
    (ofSusceptance bSlack).bSlack = bSlack := rfl
@[simp] lemma ofSusceptance_zero {n : ℕ} : ofSusceptance (0 : Fin n → Phase → ℝ) = 0 := rfl

/-- Predicate stating that a slack admittance profile has zero conductance `s.gSlack = 0`
everywhere. -/
def IsSusceptanceOnly {n : ℕ} (s : SlackAdmittance n) : Prop := s.gSlack = 0
lemma isSusceptanceOnly_def {n : ℕ} (s : SlackAdmittance n) :
    s.IsSusceptanceOnly = (s.gSlack = 0) := rfl
@[simp, grind =] lemma isSusceptanceOnly_iff {n : ℕ} (s : SlackAdmittance n) :
    s.IsSusceptanceOnly ↔ s.gSlack = 0 := Iff.rfl

/-- `s.IsSusceptanceOnly` holds if and only if `s = SlackAdmittance.ofSusceptance bSlack` for some
`bSlack`. -/
theorem isSusceptanceOnly_iff_exists_ofSusceptance {n : ℕ} (s : SlackAdmittance n) :
    s.IsSusceptanceOnly ↔ ∃ bSlack : Fin n → Phase → ℝ, s = ofSusceptance bSlack := by
  rw [isSusceptanceOnly_iff]
  exact ⟨fun h ↦ ⟨s.bSlack, SlackAdmittance.ext h rfl⟩, fun ⟨_, h⟩ ↦ by rw [h]; rfl⟩

end SlackAdmittance

/-- Nodal TPIA-GB cost summand `((s.gSlack m φ)^2 + (s.bSlack m φ)^2) * (voltageMagSq V m φ)^2` at
bus `m` and phase `φ`. -/
def tpiaGBCostSummand {n : ℕ} (V : RectangularVoltage n) (s : SlackAdmittance n)
    (m : Fin n) (φ : Phase) : ℝ :=
  ((s.gSlack m φ) ^ 2 + (s.bSlack m φ) ^ 2) * (voltageMagSq V m φ) ^ 2
lemma tpiaGBCostSummand_def {n : ℕ} (V : RectangularVoltage n) (s : SlackAdmittance n)
    (m : Fin n) (φ : Phase) :
    tpiaGBCostSummand V s m φ =
      ((s.gSlack m φ) ^ 2 + (s.bSlack m φ) ^ 2) * (voltageMagSq V m φ) ^ 2 := rfl
@[simp] lemma tpiaGBCostSummand_zero_right {n : ℕ} (V : RectangularVoltage n)
    (m : Fin n) (φ : Phase) : tpiaGBCostSummand V 0 m φ = 0 := by simp [tpiaGBCostSummand_def]
@[simp] lemma tpiaGBCostSummand_zero_left {n : ℕ} (s : SlackAdmittance n)
    (m : Fin n) (φ : Phase) : tpiaGBCostSummand 0 s m φ = 0 := by simp [tpiaGBCostSummand_def]
@[simp] lemma tpiaGBCostSummand_ofSusceptance {n : ℕ} (V : RectangularVoltage n)
    (bSlack : Fin n → Phase → ℝ) (m : Fin n) (φ : Phase) :
    tpiaGBCostSummand V (SlackAdmittance.ofSusceptance bSlack) m φ =
      (bSlack m φ) ^ 2 * (voltageMagSq V m φ) ^ 2 := by simp [tpiaGBCostSummand_def]

/-- `tpiaGBCostSummand` is nonnegative at every bus and phase. -/
theorem tpiaGBCostSummand_nonneg {n : ℕ} (V : RectangularVoltage n) (s : SlackAdmittance n)
    (m : Fin n) (φ : Phase) : 0 ≤ tpiaGBCostSummand V s m φ :=
  mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

/-- When `0 < voltageMagSq V m φ`, `tpiaGBCostSummand V s m φ = 0` holds if and only if both
`s.gSlack m φ = 0` and `s.bSlack m φ = 0`. -/
theorem tpiaGBCostSummand_eq_zero_iff {n : ℕ} {V : RectangularVoltage n} (s : SlackAdmittance n)
    {m : Fin n} {φ : Phase} (hV : 0 < voltageMagSq V m φ) :
    tpiaGBCostSummand V s m φ = 0 ↔ s.gSlack m φ = 0 ∧ s.bSlack m φ = 0 := by
  rw [tpiaGBCostSummand_def, mul_eq_zero, or_iff_left (pow_ne_zero 2 hV.ne'),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

/-- TPIA-GB total objective `tpiaTotalObj α (tpiaGBCostSummand V s)`. -/
def tpiaGBObj {n : ℕ} (α : ℝ) (V : RectangularVoltage n) (s : SlackAdmittance n) : ℝ :=
  tpiaTotalObj α (tpiaGBCostSummand V s)
lemma tpiaGBObj_def {n : ℕ} (α : ℝ) (V : RectangularVoltage n) (s : SlackAdmittance n) :
    tpiaGBObj α V s = tpiaTotalObj α (tpiaGBCostSummand V s) := rfl
@[simp] lemma tpiaGBObj_zero_slack {n : ℕ} (α : ℝ) (V : RectangularVoltage n) :
    tpiaGBObj α V 0 = 0 := by simp [tpiaGBObj_def, tpiaTotalObj_def]
@[simp] lemma tpiaGBObj_zero_alpha {n : ℕ} (V : RectangularVoltage n) (s : SlackAdmittance n) :
    tpiaGBObj 0 V s = 0 := tpiaTotalObj_zero_left _

/-- Nonnegativity of `tpiaGBObj α V s` for `0 ≤ α`. -/
theorem tpiaGBObj_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (V : RectangularVoltage n)
    (s : SlackAdmittance n) : 0 ≤ tpiaGBObj α V s :=
  tpiaTotalObj_nonneg hα (tpiaGBCostSummand_nonneg V s)

/-- On nonvanishing voltages with `0 < α`, `tpiaGBObj α V s = 0` holds if and only if `s = 0`. -/
theorem tpiaGBObj_eq_zero_iff {n : ℕ} {α : ℝ} {V : RectangularVoltage n} (hα : 0 < α)
    (hV : IsNonvanishingVoltage V) (s : SlackAdmittance n) : tpiaGBObj α V s = 0 ↔ s = 0 := by
  rw [tpiaGBObj_def, tpiaTotalObj_eq_zero_iff hα (tpiaGBCostSummand_nonneg V s)]
  refine ⟨fun h ↦ SlackAdmittance.ext
      (funext fun m ↦ funext fun φ ↦ ((tpiaGBCostSummand_eq_zero_iff s (hV m φ)).mp (h m φ)).1)
      (funext fun m ↦ funext fun φ ↦ ((tpiaGBCostSummand_eq_zero_iff s (hV m φ)).mp (h m φ)).2),
    ?_⟩
  rintro rfl m φ; exact tpiaGBCostSummand_zero_right V m φ

/-- Real KCL current injection `-G_s * V_R + B_s * V_I` from shunt slack admittance `s` at voltage
`V`. -/
def tpiaGBCurrentRe {n : ℕ} (V : RectangularVoltage n) (s : SlackAdmittance n)
    (m : Fin n) (φ : Phase) : ℝ :=
  -s.gSlack m φ * V.re m φ + s.bSlack m φ * V.im m φ
/-- Imaginary KCL current injection `-G_s * V_I - B_s * V_R` from shunt slack admittance `s` at
voltage `V`. -/
def tpiaGBCurrentIm {n : ℕ} (V : RectangularVoltage n) (s : SlackAdmittance n)
    (m : Fin n) (φ : Phase) : ℝ :=
  -s.gSlack m φ * V.im m φ - s.bSlack m φ * V.re m φ
lemma tpiaGBCurrentRe_def {n : ℕ} (V : RectangularVoltage n) (s : SlackAdmittance n)
    (m : Fin n) (φ : Phase) :
    tpiaGBCurrentRe V s m φ = -s.gSlack m φ * V.re m φ + s.bSlack m φ * V.im m φ := rfl
lemma tpiaGBCurrentIm_def {n : ℕ} (V : RectangularVoltage n) (s : SlackAdmittance n)
    (m : Fin n) (φ : Phase) :
    tpiaGBCurrentIm V s m φ = -s.gSlack m φ * V.im m φ - s.bSlack m φ * V.re m φ := rfl
@[simp] lemma tpiaGBCurrentRe_zero {n : ℕ} (V : RectangularVoltage n) :
    tpiaGBCurrentRe V (0 : SlackAdmittance n) = 0 := by ext m φ; simp [tpiaGBCurrentRe_def]
@[simp] lemma tpiaGBCurrentIm_zero {n : ℕ} (V : RectangularVoltage n) :
    tpiaGBCurrentIm V (0 : SlackAdmittance n) = 0 := by ext m φ; simp [tpiaGBCurrentIm_def]

/-- Complex power `V * conj(I_{GB})` injected by shunt slack admittance `s` equals
`⟨-s.gSlack m φ * voltageMagSq V m φ, s.bSlack m φ * voltageMagSq V m φ⟩`. -/
theorem toComplex_mul_star_tpiaGBCurrent {n : ℕ} (V : RectangularVoltage n)
    (s : SlackAdmittance n) (m : Fin n) (φ : Phase) :
    V.toComplex m φ * star (⟨tpiaGBCurrentRe V s m φ, tpiaGBCurrentIm V s m φ⟩ : ℂ) =
      ⟨-s.gSlack m φ * voltageMagSq V m φ, s.bSlack m φ * voltageMagSq V m φ⟩ := by
  refine Complex.ext ?_ ?_
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      RectangularVoltage.toComplex_re, RectangularVoltage.toComplex_im, tpiaGBCurrentRe_def,
      tpiaGBCurrentIm_def, voltageMagSq_def, mul_neg, sub_neg_eq_add]; ring
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      RectangularVoltage.toComplex_re, RectangularVoltage.toComplex_im, tpiaGBCurrentRe_def,
      tpiaGBCurrentIm_def, voltageMagSq_def, mul_neg]; ring

/-- Multiplying the squared TPIA-GB current magnitude by `voltageMagSq V m φ` yields
`tpiaGBCostSummand V s m φ`. -/
theorem tpiaGBCurrent_sq_add_sq_mul_voltageMagSq {n : ℕ} (V : RectangularVoltage n)
    (s : SlackAdmittance n) (m : Fin n) (φ : Phase) :
    ((tpiaGBCurrentRe V s m φ) ^ 2 + (tpiaGBCurrentIm V s m φ) ^ 2) * voltageMagSq V m φ =
      tpiaGBCostSummand V s m φ := by
  rw [tpiaGBCurrentRe_def, tpiaGBCurrentIm_def, tpiaGBCostSummand_def, voltageMagSq_def]; ring

/-- Unbounded TPIA-GB feasibility predicate on nonvanishing voltages. -/
def IsTpiaGBFeasible {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (s : SlackAdmittance n) : Prop :=
  IsNonvanishingVoltage V ∧ SatisfiesSlackKCL net V (tpiaGBCurrentRe V s) (tpiaGBCurrentIm V s)
@[simp, grind =] lemma isTpiaGBFeasible_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (s : SlackAdmittance n) :
    IsTpiaGBFeasible net V s ↔
      IsNonvanishingVoltage V ∧
        SatisfiesSlackKCL net V (tpiaGBCurrentRe V s) (tpiaGBCurrentIm V s) := Iff.rfl

/-- Voltage-bounded TPIA-GB feasibility predicate. -/
def IsBoundedTpiaGBFeasible {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (V : RectangularVoltage n) (s : SlackAdmittance n) : Prop :=
  SatisfiesVoltageBounds bounds V ∧ IsTpiaGBFeasible net V s
@[simp, grind =] lemma isBoundedTpiaGBFeasible_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (V : RectangularVoltage n) (s : SlackAdmittance n) :
    IsBoundedTpiaGBFeasible net bounds V s ↔
      SatisfiesVoltageBounds bounds V ∧ IsTpiaGBFeasible net V s := Iff.rfl

/-- Susceptance-only TPIA-B feasibility predicate setting `gSlack = 0` via
`SlackAdmittance.ofSusceptance`. -/
def IsTpiaBFeasible {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (bSlack : Fin n → Phase → ℝ) : Prop :=
  IsTpiaGBFeasible net V (SlackAdmittance.ofSusceptance bSlack)
lemma isTpiaBFeasible_def {n : ℕ} (net : ThreePhaseNetwork n) (V : RectangularVoltage n)
    (bSlack : Fin n → Phase → ℝ) :
    IsTpiaBFeasible net V bSlack =
      IsTpiaGBFeasible net V (SlackAdmittance.ofSusceptance bSlack) := rfl
@[simp, grind =] lemma isTpiaBFeasible_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (bSlack : Fin n → Phase → ℝ) :
    IsTpiaBFeasible net V bSlack ↔
      IsNonvanishingVoltage V ∧
        SatisfiesSlackKCL net V
          (tpiaGBCurrentRe V (SlackAdmittance.ofSusceptance bSlack))
          (tpiaGBCurrentIm V (SlackAdmittance.ofSusceptance bSlack)) := Iff.rfl

/-- Voltage-bounded susceptance-only TPIA-B feasibility predicate. -/
def IsBoundedTpiaBFeasible {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (V : RectangularVoltage n) (bSlack : Fin n → Phase → ℝ) : Prop :=
  IsBoundedTpiaGBFeasible net bounds V (SlackAdmittance.ofSusceptance bSlack)
lemma isBoundedTpiaBFeasible_def {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (V : RectangularVoltage n) (bSlack : Fin n → Phase → ℝ) :
    IsBoundedTpiaBFeasible net bounds V bSlack =
      IsBoundedTpiaGBFeasible net bounds V (SlackAdmittance.ofSusceptance bSlack) := rfl
@[simp, grind =] lemma isBoundedTpiaBFeasible_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (V : RectangularVoltage n) (bSlack : Fin n → Phase → ℝ) :
    IsBoundedTpiaBFeasible net bounds V bSlack ↔
      SatisfiesVoltageBounds bounds V ∧ IsTpiaBFeasible net V bSlack := Iff.rfl

/-- Susceptance-only TPIA-B objective `tpiaGBObj α V (SlackAdmittance.ofSusceptance bSlack)`. -/
def tpiaBObj {n : ℕ} (α : ℝ) (V : RectangularVoltage n) (bSlack : Fin n → Phase → ℝ) : ℝ :=
  tpiaGBObj α V (SlackAdmittance.ofSusceptance bSlack)
lemma tpiaBObj_def {n : ℕ} (α : ℝ) (V : RectangularVoltage n) (bSlack : Fin n → Phase → ℝ) :
    tpiaBObj α V bSlack = tpiaGBObj α V (SlackAdmittance.ofSusceptance bSlack) := rfl
@[simp] lemma tpiaBObj_zero_slack {n : ℕ} (α : ℝ) (V : RectangularVoltage n) :
    tpiaBObj α V 0 = 0 := by
  rw [tpiaBObj_def, SlackAdmittance.ofSusceptance_zero, tpiaGBObj_zero_slack]
@[simp] lemma tpiaBObj_zero_alpha {n : ℕ} (V : RectangularVoltage n) (bSlack : Fin n → Phase → ℝ) :
    tpiaBObj 0 V bSlack = 0 := tpiaGBObj_zero_alpha V _

/-- `tpiaBObj α V bSlack` equals the scaled sum of `(bSlack m φ)^2 * (voltageMagSq V m φ)^2`. -/
theorem tpiaBObj_eq_tpiaTotalObj {n : ℕ} (α : ℝ) (V : RectangularVoltage n)
    (bSlack : Fin n → Phase → ℝ) :
    tpiaBObj α V bSlack =
      tpiaTotalObj α (fun m φ ↦ (bSlack m φ) ^ 2 * (voltageMagSq V m φ) ^ 2) := by
  simp only [tpiaBObj_def, tpiaGBObj_def, tpiaTotalObj_def, tpiaGBCostSummand_ofSusceptance]

/-- Nonnegativity of `tpiaBObj α V bSlack` for `0 ≤ α`. -/
theorem tpiaBObj_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (V : RectangularVoltage n)
    (bSlack : Fin n → Phase → ℝ) : 0 ≤ tpiaBObj α V bSlack :=
  tpiaGBObj_nonneg hα V (SlackAdmittance.ofSusceptance bSlack)

/-- On nonvanishing voltages with `0 < α`, `tpiaBObj α V bSlack = 0` holds if and only if
`bSlack = 0`. -/
theorem tpiaBObj_eq_zero_iff {n : ℕ} {α : ℝ} {V : RectangularVoltage n} (hα : 0 < α)
    (hV : IsNonvanishingVoltage V) (bSlack : Fin n → Phase → ℝ) :
    tpiaBObj α V bSlack = 0 ↔ bSlack = 0 := by
  rw [tpiaBObj_def, tpiaGBObj_eq_zero_iff hα hV, SlackAdmittance.ext_iff]; simp

/-- Actionable shunt-upgraded three-phase network obtained by installing diagonal shunt conductance
`s.gSlack` and susceptance `s.bSlack` into `(net.G, net.B)`. -/
def ThreePhaseNetwork.withShuntUpgrade {n : ℕ} (net : ThreePhaseNetwork n)
    (s : SlackAdmittance n) : ThreePhaseNetwork n :=
  ⟨net.G + Matrix.diagonal (Function.uncurry s.gSlack),
    net.B + Matrix.diagonal (Function.uncurry s.bSlack), net.P, net.Q⟩
lemma ThreePhaseNetwork.withShuntUpgrade_def {n : ℕ} (net : ThreePhaseNetwork n)
    (s : SlackAdmittance n) :
    net.withShuntUpgrade s =
      ⟨net.G + Matrix.diagonal (Function.uncurry s.gSlack),
        net.B + Matrix.diagonal (Function.uncurry s.bSlack), net.P, net.Q⟩ := rfl
@[simp] lemma ThreePhaseNetwork.withShuntUpgrade_G {n : ℕ} (net : ThreePhaseNetwork n)
    (s : SlackAdmittance n) :
    (net.withShuntUpgrade s).G = net.G + Matrix.diagonal (Function.uncurry s.gSlack) := rfl
@[simp] lemma ThreePhaseNetwork.withShuntUpgrade_B {n : ℕ} (net : ThreePhaseNetwork n)
    (s : SlackAdmittance n) :
    (net.withShuntUpgrade s).B = net.B + Matrix.diagonal (Function.uncurry s.bSlack) := rfl
@[simp] lemma ThreePhaseNetwork.withShuntUpgrade_P {n : ℕ} (net : ThreePhaseNetwork n)
    (s : SlackAdmittance n) : (net.withShuntUpgrade s).P = net.P := rfl
@[simp] lemma ThreePhaseNetwork.withShuntUpgrade_Q {n : ℕ} (net : ThreePhaseNetwork n)
    (s : SlackAdmittance n) : (net.withShuntUpgrade s).Q = net.Q := rfl
@[simp] lemma ThreePhaseNetwork.withShuntUpgrade_zero {n : ℕ} (net : ThreePhaseNetwork n) :
    net.withShuntUpgrade 0 = net := by
  have hz : Function.uncurry (0 : Fin n → Phase → ℝ) = 0 := by ext ⟨_, _⟩; rfl
  ext <;> simp [ThreePhaseNetwork.withShuntUpgrade_def, hz]

/-- Actionable shunt-capacitor-upgraded three-phase network obtained by installing diagonal shunt
susceptances `bSlack` into `net.B` while keeping `net.G`, `net.P`, and `net.Q` unchanged. -/
def ThreePhaseNetwork.withCapacitorUpgrade {n : ℕ} (net : ThreePhaseNetwork n)
    (bSlack : Fin n → Phase → ℝ) : ThreePhaseNetwork n :=
  net.withShuntUpgrade (SlackAdmittance.ofSusceptance bSlack)
lemma ThreePhaseNetwork.withCapacitorUpgrade_def {n : ℕ} (net : ThreePhaseNetwork n)
    (bSlack : Fin n → Phase → ℝ) :
    net.withCapacitorUpgrade bSlack =
      net.withShuntUpgrade (SlackAdmittance.ofSusceptance bSlack) := rfl

/-- Subtracting `tpiaGBCurrentRe V s m φ` from the real KCL mismatch of `net` equals the real KCL
mismatch of the shunt-upgraded network `net.withShuntUpgrade s`. -/
theorem kclMismatchRe_sub_tpiaGBCurrentRe {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (s : SlackAdmittance n) (m : Fin n) (φ : Phase) :
    kclMismatchRe net V m φ - tpiaGBCurrentRe V s m φ =
      kclMismatchRe (net.withShuntUpgrade s) V m φ := by
  rw [kclMismatchRe_def, kclMismatchRe_def, linCurrentRe_def, linCurrentRe_def,
    ThreePhaseNetwork.withShuntUpgrade_G, ThreePhaseNetwork.withShuntUpgrade_B,
    ThreePhaseNetwork.withShuntUpgrade_P, ThreePhaseNetwork.withShuntUpgrade_Q,
    Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply,
    Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, Function.uncurry_apply_pair,
    Function.uncurry_apply_pair, Function.uncurry_apply_pair, Function.uncurry_apply_pair,
    tpiaGBCurrentRe_def]; ring

/-- Subtracting `tpiaGBCurrentIm V s m φ` from the imaginary KCL mismatch of `net` equals the
imaginary KCL mismatch of the shunt-upgraded network `net.withShuntUpgrade s`. -/
theorem kclMismatchIm_sub_tpiaGBCurrentIm {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) (s : SlackAdmittance n) (m : Fin n) (φ : Phase) :
    kclMismatchIm net V m φ - tpiaGBCurrentIm V s m φ =
      kclMismatchIm (net.withShuntUpgrade s) V m φ := by
  rw [kclMismatchIm_def, kclMismatchIm_def, linCurrentIm_def, linCurrentIm_def,
    ThreePhaseNetwork.withShuntUpgrade_G, ThreePhaseNetwork.withShuntUpgrade_B,
    ThreePhaseNetwork.withShuntUpgrade_P, ThreePhaseNetwork.withShuntUpgrade_Q,
    Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply,
    Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, Function.uncurry_apply_pair,
    Function.uncurry_apply_pair, Function.uncurry_apply_pair, Function.uncurry_apply_pair,
    tpiaGBCurrentIm_def]; ring

/-- `(V, s)` is TPIA-GB feasible for `net` if and only if `V` is a steady-state AC power-flow
solution of `net.withShuntUpgrade s`. -/
theorem isTpiaGBFeasible_iff_isPowerFlowSolution_withShuntUpgrade {n : ℕ}
    (net : ThreePhaseNetwork n) (V : RectangularVoltage n) (s : SlackAdmittance n) :
    IsTpiaGBFeasible net V s ↔ IsPowerFlowSolution (net.withShuntUpgrade s) V := by
  rw [isTpiaGBFeasible_iff, satisfiesSlackKCL_iff, isPowerFlowSolution_iff]
  refine and_congr_right' (forall_congr' fun m ↦ forall_congr' fun φ ↦ ?_)
  rw [kclMismatchRe_sub_tpiaGBCurrentRe, kclMismatchIm_sub_tpiaGBCurrentIm]

/-- `(V, s)` is voltage-bounded TPIA-GB feasible for `net` if and only if `V` is a voltage-bounded
AC power-flow solution of `net.withShuntUpgrade s`. -/
theorem isBoundedTpiaGBFeasible_iff_isBoundedPowerFlowSolution_withShuntUpgrade {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) (V : RectangularVoltage n)
    (s : SlackAdmittance n) :
    IsBoundedTpiaGBFeasible net bounds V s ↔
      IsBoundedPowerFlowSolution (net.withShuntUpgrade s) bounds V := by
  rw [isBoundedTpiaGBFeasible_iff, isTpiaGBFeasible_iff_isPowerFlowSolution_withShuntUpgrade,
    isBoundedPowerFlowSolution_iff]

/-- Zero-slack TPIA-GB feasibility is equivalent to `IsPowerFlowSolution`. -/
theorem isTpiaGBFeasible_zero_iff_isPowerFlowSolution {n : ℕ} (net : ThreePhaseNetwork n)
    (V : RectangularVoltage n) :
    IsTpiaGBFeasible net V 0 ↔ IsPowerFlowSolution net V := by
  rw [isTpiaGBFeasible_iff_isPowerFlowSolution_withShuntUpgrade,
    ThreePhaseNetwork.withShuntUpgrade_zero]

/-- `(V, bSlack)` is TPIA-B feasible for `net` if and only if `V` is a steady-state AC power-flow
solution of `net.withCapacitorUpgrade bSlack`. -/
theorem isTpiaBFeasible_iff_isPowerFlowSolution_withCapacitorUpgrade {n : ℕ}
    (net : ThreePhaseNetwork n) (V : RectangularVoltage n) (bSlack : Fin n → Phase → ℝ) :
    IsTpiaBFeasible net V bSlack ↔ IsPowerFlowSolution (net.withCapacitorUpgrade bSlack) V :=
  isTpiaGBFeasible_iff_isPowerFlowSolution_withShuntUpgrade
    net V (SlackAdmittance.ofSusceptance bSlack)

/-- `(V, bSlack)` is voltage-bounded TPIA-B feasible for `net` if and only if `V` is a
voltage-bounded AC power-flow solution of `net.withCapacitorUpgrade bSlack`. -/
theorem isBoundedTpiaBFeasible_iff_isBoundedPowerFlowSolution_withCapacitorUpgrade {n : ℕ}
    (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) (V : RectangularVoltage n)
    (bSlack : Fin n → Phase → ℝ) :
    IsBoundedTpiaBFeasible net bounds V bSlack ↔
      IsBoundedPowerFlowSolution (net.withCapacitorUpgrade bSlack) bounds V :=
  isBoundedTpiaGBFeasible_iff_isBoundedPowerFlowSolution_withShuntUpgrade
    net bounds V (SlackAdmittance.ofSusceptance bSlack)

/-- Installing the susceptances `bSlack` from a voltage-bounded TPIA-B solution `(V, bSlack)` into
`net` produces an upgraded network `net.withCapacitorUpgrade bSlack` on which `(V, 0)` is a
zero-slack feasible solution of unbounded TPIA-B satisfying `SatisfiesVoltageBounds bounds V`,
`IsPowerFlowSolution`, and vanishing objective `tpiaBObj α V 0 = 0`. -/
theorem isTpiaBFeasible_zero_withCapacitorUpgrade_of_isBoundedTpiaBFeasible {n : ℕ}
    {net : ThreePhaseNetwork n} {bounds : VoltageBounds n} {V : RectangularVoltage n}
    {bSlack : Fin n → Phase → ℝ}
    (hFeas : IsBoundedTpiaBFeasible net bounds V bSlack) :
    IsTpiaBFeasible (net.withCapacitorUpgrade bSlack) V 0 ∧
      SatisfiesVoltageBounds bounds V ∧
      IsPowerFlowSolution (net.withCapacitorUpgrade bSlack) V ∧
      ∀ α : ℝ, tpiaBObj α V 0 = 0 := by
  have hBoundedPF : IsBoundedPowerFlowSolution (net.withCapacitorUpgrade bSlack) bounds V :=
    (isBoundedTpiaBFeasible_iff_isBoundedPowerFlowSolution_withCapacitorUpgrade
      net bounds V bSlack).mp hFeas
  rw [isBoundedPowerFlowSolution_iff] at hBoundedPF
  obtain ⟨hBounds, hPF⟩ := hBoundedPF
  have hZeroFeas : IsTpiaBFeasible (net.withCapacitorUpgrade bSlack) V 0 := by
    rw [isTpiaBFeasible_def, SlackAdmittance.ofSusceptance_zero]
    exact (isTpiaGBFeasible_zero_iff_isPowerFlowSolution _ V).mpr hPF
  exact ⟨hZeroFeas, hBounds, hPF, fun α ↦ tpiaBObj_zero_slack α V⟩

/-! ### Dispatched slack power L1 reporting metrics and Cauchy-Schwarz objective bound -/

private lemma sq_sum_bus_phase_le {n : ℕ} (u : Fin n → Phase → ℝ) :
    (∑ m : Fin n, ∑ φ : Phase, u m φ) ^ 2 ≤
      (3 * n : ℝ) * ∑ m : Fin n, ∑ φ : Phase, (u m φ) ^ 2 := by
  have hsum : (∑ m : Fin n, ∑ φ : Phase, u m φ) = ∑ p : Fin n × Phase, Function.uncurry u p :=
    (Fintype.sum_prod_type (Function.uncurry u)).symm
  have hsq : (∑ m : Fin n, ∑ φ : Phase, (u m φ) ^ 2) =
      ∑ p : Fin n × Phase, (Function.uncurry u p) ^ 2 :=
    (Fintype.sum_prod_type fun p ↦ (Function.uncurry u p) ^ 2).symm
  rw [hsum, hsq]
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n × Phase)))
    (f := Function.uncurry u)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat] at h
  linarith

/-- Total L1 sum `∑ m, ∑ φ, |w m φ|` of a per-bus, per-phase slack component across the feeder. -/
def dispatchedComponentL1 {n : ℕ} (w : Fin n → Phase → ℝ) : ℝ :=
  ∑ m : Fin n, ∑ φ : Phase, |w m φ|
lemma dispatchedComponentL1_def {n : ℕ} (w : Fin n → Phase → ℝ) :
    dispatchedComponentL1 w = ∑ m : Fin n, ∑ φ : Phase, |w m φ| := rfl
@[simp] lemma dispatchedComponentL1_zero {n : ℕ} :
    dispatchedComponentL1 (0 : Fin n → Phase → ℝ) = 0 := by simp [dispatchedComponentL1_def]

/-- Nonnegativity of `dispatchedComponentL1`. -/
theorem dispatchedComponentL1_nonneg {n : ℕ} (w : Fin n → Phase → ℝ) :
    0 ≤ dispatchedComponentL1 w := by
  rw [dispatchedComponentL1_def]
  exact Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun φ _ ↦ abs_nonneg (w m φ)

/-- `dispatchedComponentL1 w = 0` holds if and only if `w = 0`. -/
theorem dispatchedComponentL1_eq_zero_iff {n : ℕ} (w : Fin n → Phase → ℝ) :
    dispatchedComponentL1 w = 0 ↔ w = 0 := by
  rw [dispatchedComponentL1_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ Finset.sum_nonneg fun φ _ ↦ abs_nonneg (w m φ))]
  refine ⟨fun h ↦ funext fun m ↦ funext fun φ ↦ abs_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp (h m (Finset.mem_univ m))
      φ (Finset.mem_univ φ)), ?_⟩
  rintro rfl; simp

/-- Simple sum `∑ m, ∑ φ, √((p m φ)^2 + (q m φ)^2)` of complex slack apparent power magnitudes
dispatched across all buses and phases. -/
noncomputable def dispatchedApparentPowerL1 {n : ℕ} (p q : Fin n → Phase → ℝ) : ℝ :=
  ∑ m : Fin n, ∑ φ : Phase, √((p m φ) ^ 2 + (q m φ) ^ 2)
lemma dispatchedApparentPowerL1_def {n : ℕ} (p q : Fin n → Phase → ℝ) :
    dispatchedApparentPowerL1 p q =
      ∑ m : Fin n, ∑ φ : Phase, √((p m φ) ^ 2 + (q m φ) ^ 2) := rfl
@[simp] lemma dispatchedApparentPowerL1_zero {n : ℕ} :
    dispatchedApparentPowerL1 (0 : Fin n → Phase → ℝ) 0 = 0 := by
  simp [dispatchedApparentPowerL1_def]

/-- Nonnegativity of `dispatchedApparentPowerL1`. -/
theorem dispatchedApparentPowerL1_nonneg {n : ℕ} (p q : Fin n → Phase → ℝ) :
    0 ≤ dispatchedApparentPowerL1 p q := by
  rw [dispatchedApparentPowerL1_def]
  exact Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun φ _ ↦ Real.sqrt_nonneg _

/-- `dispatchedApparentPowerL1 p q = 0` holds if and only if both `p = 0` and `q = 0`. -/
theorem dispatchedApparentPowerL1_eq_zero_iff {n : ℕ} (p q : Fin n → Phase → ℝ) :
    dispatchedApparentPowerL1 p q = 0 ↔ p = 0 ∧ q = 0 := by
  rw [dispatchedApparentPowerL1_def,
    Finset.sum_eq_zero_iff_of_nonneg
      (fun m _ ↦ Finset.sum_nonneg fun φ _ ↦ Real.sqrt_nonneg _)]
  have hterm : ∀ (m : Fin n) (φ : Phase),
      √((p m φ) ^ 2 + (q m φ) ^ 2) = 0 ↔ p m φ = 0 ∧ q m φ = 0 := fun m φ ↦ by
    rw [Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]
  simp only [Finset.mem_univ, forall_true_left]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hp, hq⟩ m ↦ by subst hp; subst hq; simp⟩
  · ext m φ
    exact ((hterm m φ).mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _).mp
      (h m) φ (Finset.mem_univ φ))).1
  · ext m φ
    exact ((hterm m φ).mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _).mp
      (h m) φ (Finset.mem_univ φ))).2

/-- `dispatchedComponentL1 p` is bounded above by `dispatchedApparentPowerL1 p q`. -/
theorem dispatchedComponentL1_le_dispatchedApparentPowerL1_left {n : ℕ}
    (p q : Fin n → Phase → ℝ) :
    dispatchedComponentL1 p ≤ dispatchedApparentPowerL1 p q := by
  rw [dispatchedComponentL1_def, dispatchedApparentPowerL1_def]
  refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun φ _ ↦ ?_
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- `dispatchedComponentL1 q` is bounded above by `dispatchedApparentPowerL1 p q`. -/
theorem dispatchedComponentL1_le_dispatchedApparentPowerL1_right {n : ℕ}
    (p q : Fin n → Phase → ℝ) :
    dispatchedComponentL1 q ≤ dispatchedApparentPowerL1 p q := by
  rw [dispatchedComponentL1_def, dispatchedApparentPowerL1_def]
  refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun φ _ ↦ ?_
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Cauchy-Schwarz bound comparing the squared simple sum of dispatched apparent power magnitudes
`dispatchedApparentPowerL1 s.pSlack s.qSlack` against `(3 * n)` times the sum-of-squares TPIA-PQ
cost `∑ m, ∑ φ, tpiaPQCostSummand s m φ`. -/
theorem dispatchedApparentPowerL1_sq_le_mul_sum_tpiaPQCostSummand {n : ℕ} (s : SlackPower n) :
    (dispatchedApparentPowerL1 s.pSlack s.qSlack) ^ 2 ≤
      (3 * n : ℝ) * ∑ m : Fin n, ∑ φ : Phase, tpiaPQCostSummand s m φ := by
  rw [dispatchedApparentPowerL1_def]
  refine le_trans (sq_sum_bus_phase_le fun m φ ↦ √((s.pSlack m φ) ^ 2 + (s.qSlack m φ) ^ 2)) ?_
  refine le_of_eq (congrArg ((3 * n : ℝ) * ·) ?_)
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), tpiaPQCostSummand_def]

/-- Scaled Cauchy-Schwarz comparison between `dispatchedApparentPowerL1` and `tpiaPQObj α s` for
`0 ≤ α`. -/
theorem mul_dispatchedApparentPowerL1_sq_le_tpiaPQObj {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (s : SlackPower n) :
    α * (dispatchedApparentPowerL1 s.pSlack s.qSlack) ^ 2 ≤
      (3 * n : ℝ) * tpiaPQObj α s := by
  rw [tpiaPQObj_def, tpiaTotalObj_eq_mul_sum, ← mul_assoc, mul_comm (3 * n : ℝ) α, mul_assoc]
  exact mul_le_mul_of_nonneg_left (dispatchedApparentPowerL1_sq_le_mul_sum_tpiaPQCostSummand s) hα

end Papers.arxiv_2212_03024
