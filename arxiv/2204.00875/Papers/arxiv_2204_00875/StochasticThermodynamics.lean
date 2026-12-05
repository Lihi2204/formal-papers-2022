module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "Lower bound for
   entropy production rate in stochastic systems far from equilibrium", arXiv:2204.00875 (v1),
   https://arxiv.org/abs/2204.00875v1, DOI: https://doi.org/10.1103/PhysRevE.106.L032101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00875.InvolutionTheorem

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Application III: Stochastic Thermodynamics (Eqs. (24)–(28))

This module formalizes Application III (Eqs. (24)–(28)) of Domingos S. P. Salazar,
*Lower bound for entropy production rate in stochastic systems far from equilibrium*
(`arXiv:2204.00875v1`, `paper.tex`, lines 244–267):

* Discrete-time trajectories $\Gamma = (x_0, \dots, x_N)$ (`Trajectory D N`) and time-reversed
  trajectories $\Gamma^\dagger = (x_N, \dots, x_0)$ (`reverseTrajectory`).
* Forward and backward trajectory entropy productions
  $\langle \Sigma \rangle_F = D(P_F \mid P_B^\dagger)$ and
  $\langle \Sigma \rangle_B = D(P_B \mid P_F^\dagger)$ (Eq. (24)).
* Extended trajectory-arrow distribution $P(\Gamma, \sigma)$ (`jointTrajectoryPMF`) on
  `Trajectory D N × Bool` with time-reversal involution
  $m(\Gamma, \sigma) = (\Gamma^\dagger, -\sigma)$ (`trajectoryArrowFlip`).
* Exact identities $2 D(P \mid P') = \langle \Sigma \rangle_F + \langle \Sigma \rangle_B$ (Eq. (25))
  and $\Delta(P, P') = \frac{1}{2} \sum_\Gamma |P_F(\Gamma) - P_B(\Gamma^\dagger)|$ (Eq. (26)).
* Trajectory entropy-production lower bound
  $B(\Delta(P_F, P_B^\dagger)) \le (\langle \Sigma \rangle_F + \langle \Sigma \rangle_B) / 2$
  (Eq. (27)) and irreversible work lower bound
  $\langle W_{\mathrm{irr}} \rangle_F + \langle W_{\mathrm{irr}} \rangle_B \ge 2 k_B T B(w)$
  (Eq. (28)).

## Main declarations

* `Papers.arxiv_2204_00875.Trajectory`, `Papers.arxiv_2204_00875.reverseTrajectory`:
  discrete-time trajectories and time-reversal involution.
* `Papers.arxiv_2204_00875.forwardEntropyProd`, `Papers.arxiv_2204_00875.backwardEntropyProd`:
  forward and backward trajectory entropy production (Eq. (24)).
* `Papers.arxiv_2204_00875.jointTrajectoryPMF`,
  `Papers.arxiv_2204_00875.trajectoryArrowFlip`: extended distribution and involution.
* `Papers.arxiv_2204_00875.tvDistHalf_jointTrajectoryPMF`,
  `Papers.arxiv_2204_00875.two_mul_klDiv_jointTrajectoryPMF_eq`,
  `Papers.arxiv_2204_00875.toReal_klDiv_jointTrajectoryPMF_eq`: Eqs. (25)–(26).
* `Papers.arxiv_2204_00875.stochastic_thermo_entropy_bound`,
  `Papers.arxiv_2204_00875.stochastic_thermo_entropy_bound_toReal`,
  `Papers.arxiv_2204_00875.irreversible_work_sum_bound`: Eqs. (27)–(28).

## Source correspondence

`paper.tex` (`arXiv:2204.00875v1`, lines 244–267):
* Eq. (24): `Trajectory`, `reverseTrajectory`, `forwardEntropyProd`, `backwardEntropyProd`,
  `forwardEntropyProd_toReal_eq_tsum`, `backwardEntropyProd_toReal_eq_tsum`.
* Eqs. (25)–(26): `jointTrajectoryPMF`, `trajectoryArrowFlip`,
  `tvDistHalf_jointTrajectoryPMF`, `two_mul_klDiv_jointTrajectoryPMF_eq`,
  `toReal_klDiv_jointTrajectoryPMF_eq`.
* Eqs. (27)–(28): `stochastic_thermo_entropy_bound`, `stochastic_thermo_entropy_bound_toReal`,
  `irreversible_work_sum_bound`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2204_00875

open InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal

/-! ### Private `PMF` relative-entropy and product-sum helpers -/

section DiscreteKLHelpers

private lemma lintegral_pmf_eq_tsum {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : PMF α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂P.toMeasure = ∑' a : α, P a * f a := by
  have hsum : Measure.sum (fun a : α ↦ P.toMeasure {a} • Measure.dirac a) = P.toMeasure :=
    Measure.sum_smul_dirac P.toMeasure
  rw [← hsum, lintegral_sum_measure]
  refine tsum_congr fun a ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable_top f),
    P.toMeasure_apply_singleton a (measurableSet_singleton a), smul_eq_mul]

private lemma klDiv_pmf_eq_tsum_klFun {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : PMF α) (hac : P.toMeasure ≪ Q.toMeasure) :
    klDiv P.toMeasure Q.toMeasure =
      ∑' a : α, Q a * ENNReal.ofReal (klFun ((P a).toReal / (Q a).toReal)) := by
  rw [klDiv_eq_lintegral_klFun_of_ac hac, lintegral_pmf_eq_tsum]
  refine tsum_congr fun a ↦ ?_
  by_cases hQa : Q a = 0
  · simp [hQa]
  · rw [toReal_rnDeriv_pmf P Q hQa]

private lemma toReal_klDiv_pmf_eq_tsum_mul_log {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : PMF α) (hfin : klDiv P.toMeasure Q.toMeasure ≠ ∞) :
    (klDiv P.toMeasure Q.toMeasure).toReal =
      ∑' a : α, (P a).toReal * Real.log ((P a).toReal / (Q a).toReal) := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hfin
  have hsupp := (pmf_toMeasure_ac_iff P Q).mp hac
  rw [toReal_klDiv_of_measure_eq hac (by simp), PMF.integral_eq_tsum P _ hint]
  refine tsum_congr fun a ↦ ?_
  simp only [smul_eq_mul]
  by_cases hPa : P a = 0
  · simp [hPa]
  · have hQa : Q a ≠ 0 := fun h ↦ hPa (hsupp a h)
    rw [llr_def]
    dsimp only
    rw [toReal_rnDeriv_pmf P Q hQa]

private lemma tsum_bool_prod_ennreal {α : Type*} (f : α × Bool → ℝ≥0∞) :
    ∑' s : α × Bool, f s = (∑' a : α, f (a, false)) + ∑' a : α, f (a, true) := by
  rw [← Equiv.tsum_eq (Equiv.prodComm Bool α) f, tsum_prod', tsum_bool]
  rfl

private lemma tsum_bool_prod_real {α : Type*} {f : α × Bool → ℝ}
    (hf_nonneg : ∀ s, 0 ≤ f s)
    (hf0 : Summable (fun a : α ↦ f (a, false))) (hf1 : Summable (fun a : α ↦ f (a, true))) :
    ∑' s : α × Bool, f s = (∑' a : α, f (a, false)) + ∑' a : α, f (a, true) := by
  have hsum_prod : Summable (fun p : Bool × α ↦ f (p.2, p.1)) :=
    (summable_prod_of_nonneg fun p ↦ hf_nonneg (p.2, p.1)).mpr
      ⟨fun b ↦ by cases b <;> assumption, Summable.of_finite⟩
  rw [← Equiv.tsum_eq (Equiv.prodComm Bool α) f]
  exact hsum_prod.tsum_prod.trans (tsum_bool _)

end DiscreteKLHelpers

/-! ### Application III: Stochastic Thermodynamics (Eqs. (24)–(28)) -/

section StochasticThermodynamics

/-- Discrete-time trajectories $\Gamma = (x_0, \dots, x_N)$ of length `N + 1` in domain `D`
(`paper.tex:244`). -/
abbrev Trajectory (D : Type*) (N : ℕ) : Type _ := Fin (N + 1) → D

/-- Time-reversed trajectory $\Gamma^\dagger = (x_N, \dots, x_0)$ (`paper.tex:244`). -/
def reverseTrajectory {D : Type*} {N : ℕ} (Γ : Trajectory D N) : Trajectory D N :=
  fun k ↦ Γ (Fin.rev k)

/-- Definitional unfolding of `reverseTrajectory`. -/
theorem reverseTrajectory_def {D : Type*} {N : ℕ} (Γ : Trajectory D N) :
    reverseTrajectory Γ = fun k ↦ Γ (Fin.rev k) := by rfl

/-- Pointwise evaluation of `reverseTrajectory`. -/
@[simp]
theorem reverseTrajectory_apply {D : Type*} {N : ℕ} (Γ : Trajectory D N) (k : Fin (N + 1)) :
    reverseTrajectory Γ k = Γ (Fin.rev k) := by rfl

/-- Trajectory time-reversal is an involution: $(\Gamma^\dagger)^\dagger = \Gamma$. -/
theorem reverseTrajectory_involutive (D : Type*) (N : ℕ) :
    Function.Involutive (reverseTrajectory (D := D) (N := N)) := fun Γ ↦ by
  ext k; simp [reverseTrajectory_def]

/-- Double time-reversal returns the original trajectory. -/
@[simp]
theorem reverseTrajectory_reverseTrajectory {D : Type*} {N : ℕ} (Γ : Trajectory D N) :
    reverseTrajectory (reverseTrajectory Γ) = Γ :=
  reverseTrajectory_involutive D N Γ

/-- Forward trajectory entropy production $\langle \Sigma \rangle_F = D(P_F \mid P_B^\dagger)$
(Eq. (24)). -/
noncomputable def forwardEntropyProd {D : Type*} [MeasurableSpace D] {N : ℕ}
    (P_F P_B : PMF (Trajectory D N)) : ℝ≥0∞ :=
  klDiv P_F.toMeasure (P_B.map reverseTrajectory).toMeasure

/-- Definitional unfolding of `forwardEntropyProd`. -/
theorem forwardEntropyProd_def {D : Type*} [MeasurableSpace D] {N : ℕ}
    (P_F P_B : PMF (Trajectory D N)) :
    forwardEntropyProd P_F P_B =
      klDiv P_F.toMeasure (P_B.map reverseTrajectory).toMeasure := by rfl

/-- Backward trajectory entropy production $\langle \Sigma \rangle_B = D(P_B \mid P_F^\dagger)$
(`paper.tex:249`). -/
noncomputable def backwardEntropyProd {D : Type*} [MeasurableSpace D] {N : ℕ}
    (P_F P_B : PMF (Trajectory D N)) : ℝ≥0∞ :=
  klDiv P_B.toMeasure (P_F.map reverseTrajectory).toMeasure

/-- Definitional unfolding of `backwardEntropyProd`. -/
theorem backwardEntropyProd_def {D : Type*} [MeasurableSpace D] {N : ℕ}
    (P_F P_B : PMF (Trajectory D N)) :
    backwardEntropyProd P_F P_B =
      klDiv P_B.toMeasure (P_F.map reverseTrajectory).toMeasure := by rfl

/-- Symmetry under swapping forward and backward trajectory distributions (`paper.tex:249`). -/
theorem backwardEntropyProd_eq_forwardEntropyProd_swap {D : Type*} [MeasurableSpace D] {N : ℕ}
    (P_F P_B : PMF (Trajectory D N)) :
    backwardEntropyProd P_F P_B = forwardEntropyProd P_B P_F := by rfl

/-- Series expansion of `forwardEntropyProd` when finite (Eq. (24)). -/
theorem forwardEntropyProd_toReal_eq_tsum {D : Type*} [Countable D] [MeasurableSpace D]
    [MeasurableSingletonClass D] {N : ℕ} (P_F P_B : PMF (Trajectory D N))
    (hfin : forwardEntropyProd P_F P_B ≠ ∞) :
    (forwardEntropyProd P_F P_B).toReal =
      ∑' Γ : Trajectory D N,
        (P_F Γ).toReal * Real.log ((P_F Γ).toReal / (P_B (reverseTrajectory Γ)).toReal) := by
  rw [forwardEntropyProd_def, toReal_klDiv_pmf_eq_tsum_mul_log P_F _ hfin]
  refine tsum_congr fun Γ ↦ ?_
  rw [pmf_map_involutive_apply P_B (reverseTrajectory_involutive D N) Γ]

/-- Series expansion of `backwardEntropyProd` when finite (`paper.tex:249`). -/
theorem backwardEntropyProd_toReal_eq_tsum {D : Type*} [Countable D] [MeasurableSpace D]
    [MeasurableSingletonClass D] {N : ℕ} (P_F P_B : PMF (Trajectory D N))
    (hfin : backwardEntropyProd P_F P_B ≠ ∞) :
    (backwardEntropyProd P_F P_B).toReal =
      ∑' Γ : Trajectory D N,
        (P_B Γ).toReal * Real.log ((P_B Γ).toReal / (P_F (reverseTrajectory Γ)).toReal) :=
  forwardEntropyProd_toReal_eq_tsum P_B P_F hfin

private lemma jointTrajectoryPMF_hasSum {D : Type*} {N : ℕ}
    (P_F P_B : PMF (Trajectory D N)) :
    HasSum (fun s : Trajectory D N × Bool ↦
      ENNReal.ofReal (1 / 2) * (if s.2 then P_F s.1 else P_B s.1)) 1 := by
  have hsum : ∑' s : Trajectory D N × Bool,
      ENNReal.ofReal (1 / 2) * (if s.2 then P_F s.1 else P_B s.1) = 1 := by
    rw [tsum_bool_prod_ennreal]
    simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.tsum_mul_left,
      P_F.tsum_coe, P_B.tsum_coe, mul_one, ← two_mul,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact hsum ▸ CompleteLattice.summable.hasSum

/-- Extended trajectory-arrow distribution $P(\Gamma, \sigma)$ on `Trajectory D N × Bool` with
$P(\Gamma, \mathrm{true}) = \frac{1}{2} P_F(\Gamma)$ and
$P(\Gamma, \mathrm{false}) = \frac{1}{2} P_B(\Gamma)$ (`paper.tex:251`). -/
noncomputable def jointTrajectoryPMF {D : Type*} {N : ℕ}
    (P_F P_B : PMF (Trajectory D N)) : PMF (Trajectory D N × Bool) :=
  ⟨fun s ↦ ENNReal.ofReal (1 / 2) * (if s.2 then P_F s.1 else P_B s.1),
    jointTrajectoryPMF_hasSum P_F P_B⟩

/-- Definitional unfolding of `jointTrajectoryPMF`. -/
theorem jointTrajectoryPMF_def {D : Type*} {N : ℕ} (P_F P_B : PMF (Trajectory D N))
    (s : Trajectory D N × Bool) :
    jointTrajectoryPMF P_F P_B s =
      ENNReal.ofReal (1 / 2) * (if s.2 then P_F s.1 else P_B s.1) := by rfl

/-- Mass assigned to forward arrow `b = true`: `P(Γ, +1) = (1 / 2) * P_F(Γ)`. -/
@[simp]
theorem jointTrajectoryPMF_true {D : Type*} {N : ℕ}
    (P_F P_B : PMF (Trajectory D N)) (Γ : Trajectory D N) :
    jointTrajectoryPMF P_F P_B (Γ, true) = ENNReal.ofReal (1 / 2) * P_F Γ := by rfl

/-- Mass assigned to backward arrow `b = false`: `P(Γ, -1) = (1 / 2) * P_B(Γ)`. -/
@[simp]
theorem jointTrajectoryPMF_false {D : Type*} {N : ℕ}
    (P_F P_B : PMF (Trajectory D N)) (Γ : Trajectory D N) :
    jointTrajectoryPMF P_F P_B (Γ, false) = ENNReal.ofReal (1 / 2) * P_B Γ := by rfl

/-- Extended time-reversal involution $m(\Gamma, \sigma) = (\Gamma^\dagger, -\sigma)$ on
`Trajectory D N × Bool` (`paper.tex:251`). -/
def trajectoryArrowFlip {D : Type*} {N : ℕ} (s : Trajectory D N × Bool) :
    Trajectory D N × Bool :=
  (reverseTrajectory s.1, !s.2)

/-- Definitional unfolding of `trajectoryArrowFlip`. -/
theorem trajectoryArrowFlip_def {D : Type*} {N : ℕ} (s : Trajectory D N × Bool) :
    trajectoryArrowFlip s = (reverseTrajectory s.1, !s.2) := by rfl

/-- Evaluation of `trajectoryArrowFlip` on a pair `(Γ, b)`. -/
@[simp]
theorem trajectoryArrowFlip_apply {D : Type*} {N : ℕ} (Γ : Trajectory D N) (b : Bool) :
    trajectoryArrowFlip (Γ, b) = (reverseTrajectory Γ, !b) := by rfl

/-- `trajectoryArrowFlip` is an involution on `Trajectory D N × Bool`. -/
theorem trajectoryArrowFlip_involutive (D : Type*) (N : ℕ) :
    Function.Involutive (trajectoryArrowFlip (D := D) (N := N)) := fun ⟨Γ, b⟩ ↦ by
  simp [trajectoryArrowFlip_def]

/-- **Extended total-variation identity (Eq. (26))**:
$\Delta(P, P') = \frac{1}{2} \sum_\Gamma |P_F(\Gamma) - P_B(\Gamma^\dagger)|$. -/
theorem tvDistHalf_jointTrajectoryPMF {D : Type*} [Countable D] [MeasurableSpace D]
    [MeasurableSingletonClass D] {N : ℕ} (P_F P_B : PMF (Trajectory D N)) :
    tvDistHalf (jointTrajectoryPMF P_F P_B).toMeasure
        ((jointTrajectoryPMF P_F P_B).map trajectoryArrowFlip).toMeasure =
      tvDistHalf P_F.toMeasure (P_B.map reverseTrajectory).toMeasure := by
  set J := jointTrajectoryPMF P_F P_B
  set m := trajectoryArrowFlip (D := D) (N := N)
  have hm := trajectoryArrowFlip_involutive D N
  have hr := reverseTrajectory_involutive D N
  have hsum_F : Summable (fun Γ : Trajectory D N ↦ (P_F Γ).toReal) :=
    ENNReal.summable_toReal P_F.tsum_coe_ne_top
  have hsum_B : Summable (fun Γ : Trajectory D N ↦ (P_B Γ).toReal) :=
    ENNReal.summable_toReal P_B.tsum_coe_ne_top
  have hsum_Brev : Summable (fun Γ : Trajectory D N ↦ (P_B (reverseTrajectory Γ)).toReal) :=
    hr.toPerm.summable_iff.mpr hsum_B
  have hsum_Frev : Summable (fun Γ : Trajectory D N ↦ (P_F (reverseTrajectory Γ)).toReal) :=
    hr.toPerm.summable_iff.mpr hsum_F
  have hterm1 (Γ : Trajectory D N) :
      |(J (Γ, true)).toReal - ((J.map m) (Γ, true)).toReal| =
        (1 / 2 : ℝ) * |(P_F Γ).toReal - (P_B (reverseTrajectory Γ)).toReal| := by
    rw [pmf_map_involutive_apply J hm]
    simp only [J, trajectoryArrowFlip_apply, Bool.not_true, jointTrajectoryPMF_true,
      jointTrajectoryPMF_false, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hterm0 (Γ : Trajectory D N) :
      |(J (Γ, false)).toReal - ((J.map m) (Γ, false)).toReal| =
        (1 / 2 : ℝ) * |(P_F (reverseTrajectory Γ)).toReal - (P_B Γ).toReal| := by
    rw [pmf_map_involutive_apply J hm]
    simp only [J, trajectoryArrowFlip_apply, Bool.not_false, jointTrajectoryPMF_true,
      jointTrajectoryPMF_false, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_sub_comm]
  have hs1 : Summable (fun Γ : Trajectory D N ↦
      |(J (Γ, true)).toReal - ((J.map m) (Γ, true)).toReal|) := by
    simp_rw [hterm1]
    exact (hsum_F.sub hsum_Brev).abs.const_smul (1 / 2 : ℝ)
  have hs0 : Summable (fun Γ : Trajectory D N ↦
      |(J (Γ, false)).toReal - ((J.map m) (Γ, false)).toReal|) := by
    simp_rw [hterm0]
    exact (hsum_Frev.sub hsum_B).abs.const_smul (1 / 2 : ℝ)
  rw [tvDistHalf_pmf_eq_half_tsum, tvDistHalf_pmf_eq_half_tsum]
  congr 1
  have hsplit := tsum_bool_prod_real
    (f := fun s : Trajectory D N × Bool ↦ |(J s).toReal - ((J.map m) s).toReal|)
    (fun _ ↦ abs_nonneg _) hs0 hs1
  rw [hsplit]
  simp only [hterm0, hterm1, pmf_map_involutive_apply P_B hr]
  rw [tsum_mul_left, tsum_mul_left]
  have hrev_eq : ∑' Γ : Trajectory D N, |(P_F (reverseTrajectory Γ)).toReal - (P_B Γ).toReal| =
      ∑' Γ : Trajectory D N, |(P_F Γ).toReal - (P_B (reverseTrajectory Γ)).toReal| := by
    refine (tsum_congr fun Γ ↦ ?_).trans
      (Equiv.tsum_eq hr.toPerm (fun Γ ↦ |(P_F Γ).toReal - (P_B (reverseTrajectory Γ)).toReal|))
    simp [Function.Involutive.coe_toPerm, hr Γ]
  rw [hrev_eq]
  ring

/-- **Extended relative-entropy identity (Eq. (25), unconditional `ℝ≥0∞` form)**:
$2 D(P \mid P') = \langle \Sigma \rangle_F + \langle \Sigma \rangle_B$. -/
theorem two_mul_klDiv_jointTrajectoryPMF_eq {D : Type*} [Countable D] [MeasurableSpace D]
    [MeasurableSingletonClass D] {N : ℕ} (P_F P_B : PMF (Trajectory D N)) :
    2 * klDiv (jointTrajectoryPMF P_F P_B).toMeasure
        ((jointTrajectoryPMF P_F P_B).map trajectoryArrowFlip).toMeasure =
      forwardEntropyProd P_F P_B + backwardEntropyProd P_F P_B := by
  let J := jointTrajectoryPMF P_F P_B
  let m := trajectoryArrowFlip (D := D) (N := N)
  let Q_F := P_B.map reverseTrajectory
  let Q_B := P_F.map reverseTrajectory
  have hm := trajectoryArrowFlip_involutive D N
  have hr := reverseTrajectory_involutive D N
  have hhalf_ne : ENNReal.ofReal (1 / 2) ≠ 0 := by norm_num
  have hac_iff : J.toMeasure ≪ (J.map m).toMeasure ↔
      (P_F.toMeasure ≪ Q_F.toMeasure ∧ P_B.toMeasure ≪ Q_B.toMeasure) := by
    rw [pmf_toMeasure_ac_iff, pmf_toMeasure_ac_iff, pmf_toMeasure_ac_iff]
    constructor
    · intro h
      refine ⟨fun Γ hQF ↦ ?_, fun Γ hQB ↦ ?_⟩
      · have h0 := h (Γ, true) (by
          rw [pmf_map_involutive_apply J hm]
          simp only [J, trajectoryArrowFlip_apply, Bool.not_true, jointTrajectoryPMF_false]
          have hQF' : P_B (reverseTrajectory Γ) = 0 := by
            simpa [Q_F, pmf_map_involutive_apply P_B hr] using hQF
          simp [hQF'])
        simp only [J, jointTrajectoryPMF_true, mul_eq_zero, hhalf_ne, false_or] at h0
        exact h0
      · have h0 := h (Γ, false) (by
          rw [pmf_map_involutive_apply J hm]
          simp only [J, trajectoryArrowFlip_apply, Bool.not_false, jointTrajectoryPMF_true]
          have hQB' : P_F (reverseTrajectory Γ) = 0 := by
            simpa [Q_B, pmf_map_involutive_apply P_F hr] using hQB
          simp [hQB'])
        simp only [J, jointTrajectoryPMF_false, mul_eq_zero, hhalf_ne, false_or] at h0
        exact h0
    · rintro ⟨hF, hB⟩ ⟨Γ, b⟩ h0
      rw [pmf_map_involutive_apply J hm] at h0
      cases b
      · simp only [J, trajectoryArrowFlip_apply, Bool.not_false, jointTrajectoryPMF_true,
          mul_eq_zero, hhalf_ne, false_or] at h0
        have hQB : Q_B Γ = 0 := by simpa [Q_B, pmf_map_involutive_apply P_F hr] using h0
        simp [J, hB Γ hQB]
      · simp only [J, trajectoryArrowFlip_apply, Bool.not_true, jointTrajectoryPMF_false,
          mul_eq_zero, hhalf_ne, false_or] at h0
        have hQF : Q_F Γ = 0 := by simpa [Q_F, pmf_map_involutive_apply P_B hr] using h0
        simp [J, hF Γ hQF]
  by_cases hac : P_F.toMeasure ≪ Q_F.toMeasure ∧ P_B.toMeasure ≪ Q_B.toMeasure
  · have hJ_ac : J.toMeasure ≪ (J.map m).toMeasure := hac_iff.mpr hac
    rw [forwardEntropyProd_def, backwardEntropyProd_def,
      klDiv_pmf_eq_tsum_klFun J (J.map m) hJ_ac,
      klDiv_pmf_eq_tsum_klFun P_F Q_F hac.1,
      klDiv_pmf_eq_tsum_klFun P_B Q_B hac.2]
    have hsplit := tsum_bool_prod_ennreal (fun s : Trajectory D N × Bool ↦
      (J.map m) s * ENNReal.ofReal (klFun ((J s).toReal / ((J.map m) s).toReal)))
    rw [hsplit]
    have hfalse_eq :
        (∑' Γ : Trajectory D N, (J.map m) (Γ, false) *
          ENNReal.ofReal (klFun ((J (Γ, false)).toReal / ((J.map m) (Γ, false)).toReal))) =
        ENNReal.ofReal (1 / 2) *
          ∑' Γ : Trajectory D N,
            Q_B Γ * ENNReal.ofReal (klFun ((P_B Γ).toReal / (Q_B Γ).toReal)) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun Γ ↦ ?_
      rw [pmf_map_involutive_apply J hm]
      simp only [J, Q_B, trajectoryArrowFlip_apply, Bool.not_false, jointTrajectoryPMF_false,
        jointTrajectoryPMF_true, pmf_map_involutive_apply P_F hr, ENNReal.toReal_mul]
      rw [mul_div_mul_left _ _ (ENNReal.toReal_ne_zero.mpr ⟨hhalf_ne, ENNReal.ofReal_ne_top⟩),
        mul_assoc]
    have htrue_eq :
        (∑' Γ : Trajectory D N, (J.map m) (Γ, true) *
          ENNReal.ofReal (klFun ((J (Γ, true)).toReal / ((J.map m) (Γ, true)).toReal))) =
        ENNReal.ofReal (1 / 2) *
          ∑' Γ : Trajectory D N,
            Q_F Γ * ENNReal.ofReal (klFun ((P_F Γ).toReal / (Q_F Γ).toReal)) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun Γ ↦ ?_
      rw [pmf_map_involutive_apply J hm]
      simp only [J, Q_F, trajectoryArrowFlip_apply, Bool.not_true, jointTrajectoryPMF_true,
        jointTrajectoryPMF_false, pmf_map_involutive_apply P_B hr, ENNReal.toReal_mul]
      rw [mul_div_mul_left _ _ (ENNReal.toReal_ne_zero.mpr ⟨hhalf_ne, ENNReal.ofReal_ne_top⟩),
        mul_assoc]
    rw [hfalse_eq, htrue_eq, ← mul_add, ← mul_assoc,
      show (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num,
      one_mul, add_comm]
  · have hJ_nac : ¬ J.toMeasure ≪ (J.map m).toMeasure := fun h ↦ hac (hac_iff.mp h)
    rw [klDiv_of_not_ac hJ_nac, ENNReal.mul_top (by norm_num),
      forwardEntropyProd_def, backwardEntropyProd_def]
    rcases not_and_or.mp hac with hF | hB
    · rw [klDiv_of_not_ac hF, top_add]
    · rw [klDiv_of_not_ac hB, add_top]

/-- **Extended relative-entropy identity (Eq. (25), finite real form)**:
when both forward and backward entropy productions are finite,
$D(P \mid P') = (\langle \Sigma \rangle_F + \langle \Sigma \rangle_B) / 2$. -/
theorem toReal_klDiv_jointTrajectoryPMF_eq {D : Type*} [Countable D] [MeasurableSpace D]
    [MeasurableSingletonClass D] {N : ℕ} (P_F P_B : PMF (Trajectory D N))
    (hF_fin : forwardEntropyProd P_F P_B ≠ ∞)
    (hB_fin : backwardEntropyProd P_F P_B ≠ ∞) :
    (klDiv (jointTrajectoryPMF P_F P_B).toMeasure
        ((jointTrajectoryPMF P_F P_B).map trajectoryArrowFlip).toMeasure).toReal =
      ((forwardEntropyProd P_F P_B).toReal + (backwardEntropyProd P_F P_B).toReal) / 2 := by
  have h2 := congrArg ENNReal.toReal (two_mul_klDiv_jointTrajectoryPMF_eq P_F P_B)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add hF_fin hB_fin] at h2
  linarith

/-- **Stochastic thermodynamics entropy-production bound (Eq. (27), unconditional `ℝ≥0∞` form)**:
$B(\Delta(P_F, P_B^\dagger)) \le (\langle \Sigma \rangle_F + \langle \Sigma \rangle_B) / 2$. -/
theorem stochastic_thermo_entropy_bound {D : Type*} [Countable D] [MeasurableSpace D]
    [MeasurableSingletonClass D] {N : ℕ} (P_F P_B : PMF (Trajectory D N)) :
    eInvolutionKLBound (tvDistHalf P_F.toMeasure (P_B.map reverseTrajectory).toMeasure) ≤
      (forwardEntropyProd P_F P_B + backwardEntropyProd P_F P_B) / 2 := by
  rw [← tvDistHalf_jointTrajectoryPMF P_F P_B, ← two_mul_klDiv_jointTrajectoryPMF_eq P_F P_B,
    div_eq_mul_inv, mul_comm (2 : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  exact eInvolutionKLBound_tvDistHalf_le_klDiv_pmf (jointTrajectoryPMF P_F P_B)
    (trajectoryArrowFlip_involutive D N)

/-- **Stochastic thermodynamics entropy-production bound (Eq. (27), finite real form)**:
$B(\Delta(P_F, P_B^\dagger)) \le (\langle \Sigma \rangle_F + \langle \Sigma \rangle_B) / 2$. -/
theorem stochastic_thermo_entropy_bound_toReal {D : Type*} [Countable D] [MeasurableSpace D]
    [MeasurableSingletonClass D] {N : ℕ} (P_F P_B : PMF (Trajectory D N))
    (hF_fin : forwardEntropyProd P_F P_B ≠ ∞)
    (hB_fin : backwardEntropyProd P_F P_B ≠ ∞) :
    involutionKLBound (tvDistHalf P_F.toMeasure (P_B.map reverseTrajectory).toMeasure) ≤
      ((forwardEntropyProd P_F P_B).toReal + (backwardEntropyProd P_F P_B).toReal) / 2 := by
  have hJ_fin : klDiv (jointTrajectoryPMF P_F P_B).toMeasure
      ((jointTrajectoryPMF P_F P_B).map trajectoryArrowFlip).toMeasure ≠ ∞ := by
    intro htop
    have h := two_mul_klDiv_jointTrajectoryPMF_eq P_F P_B
    rw [htop, ENNReal.mul_top (by norm_num)] at h
    exact (ENNReal.add_ne_top.mpr ⟨hF_fin, hB_fin⟩) h.symm
  rw [← tvDistHalf_jointTrajectoryPMF P_F P_B,
    ← toReal_klDiv_jointTrajectoryPMF_eq P_F P_B hF_fin hB_fin]
  exact involutionKLBound_tvDistHalf_le_toReal_klDiv_pmf (jointTrajectoryPMF P_F P_B)
    (trajectoryArrowFlip_involutive D N) hJ_fin

/-- **Irreversible work sum lower bound (Eq. (28))**:
when $\langle \Sigma \rangle_{F, B} = (k_B T)^{-1} (\langle W \rangle_{F, B} - \Delta F_{F, B})$,
$\langle W_{\mathrm{irr}} \rangle_F + \langle W_{\mathrm{irr}} \rangle_B \ge 2 k_B T B(w)$. -/
theorem irreversible_work_sum_bound {D : Type*} [Countable D] [MeasurableSpace D]
    [MeasurableSingletonClass D] {N : ℕ} (P_F P_B : PMF (Trajectory D N))
    (hF_fin : forwardEntropyProd P_F P_B ≠ ∞)
    (hB_fin : backwardEntropyProd P_F P_B ≠ ∞)
    {kB T avgW_F ΔF_F avgW_B ΔF_B : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hF : (forwardEntropyProd P_F P_B).toReal = (kB * T)⁻¹ * (avgW_F - ΔF_F))
    (hB : (backwardEntropyProd P_F P_B).toReal = (kB * T)⁻¹ * (avgW_B - ΔF_B)) :
    2 * kB * T *
        involutionKLBound (tvDistHalf P_F.toMeasure (P_B.map reverseTrajectory).toMeasure) ≤
      (avgW_F - ΔF_F) + (avgW_B - ΔF_B) := by
  have hb := stochastic_thermo_entropy_bound_toReal P_F P_B hF_fin hB_fin
  rw [hF, hB] at hb
  have hkBT : 0 < kB * T := mul_pos hkB hT
  have hmul := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * (kB * T))
  have hrhs : 2 * (kB * T) * (((kB * T)⁻¹ * (avgW_F - ΔF_F) + (kB * T)⁻¹ * (avgW_B - ΔF_B)) / 2) =
      (avgW_F - ΔF_F) + (avgW_B - ΔF_B) := by
    field_simp [hkBT.ne']
  linarith

end StochasticThermodynamics

end Papers.arxiv_2204_00875
