module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bezuglyi, Palle E. T. Jorgensen,
   "IFS measures on generalized Bratteli diagrams", arXiv:2210.14059,
   https://arxiv.org/abs/2210.14059. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2210_14059.MeasurableBD

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.WithDensity

/-!
# IFS measures on measurable Bratteli diagrams

This module formalizes Section 4.2 of Sergey Bezuglyi and Palle E. T. Jorgensen, *"IFS measures on
generalized Bratteli diagrams"* (`arXiv:2210.14059`), under standard Lean axioms: both the
collapse of the literal un-disintegrated integral equation for non-atomic edge measures and the
repaired disintegrated IFS characterization, uniqueness, and shift-invariance theory.

## Main declarations

* `sigmaFinite_countable_pos_fiber`, `literal_mbd_operator_eq_zero`, `eq_zero_of_literal_mbd_ifs`:
  for `σ`-finite `μ` on `B.MPathSpace`, at most countably many fibers `B.fiber y` carry positive
  measure; when `NullSingletonClass p.snd`, the literal operator vanishes and forces `μ = 0`.
* `unitIntervalBD`, `unitIntervalProdLebesgue`, `unitInterval_literal_ifs_eq_zero`,
  `unitInterval_literal_operator_univ_eq_zero`: unit-interval counterexample and mass loss.
* `IsDisintegratedIFS`, `isDisintegratedIFS_cyl2`, `isDisintegratedIFS_harmonic`,
  `isDisintegratedIFS_sigmaFinite`: disintegrated IFS formulation, length-2 cylinder formula,
  necessity of `p.condKernel`-harmonicity, and `σ`-finiteness from `p.fst`-a.e. finite fiber mass.
* `doobKernel`, `trajPathKernel`, `doobFiberKernel`, `doobIFSMeasure`, `sigmaFinite_doobIFSMeasure`,
  `exists_isDisintegratedIFS_of_kernel`, `exists_isDisintegratedIFS`,
  `isFiniteMeasure_doobIFSMeasure_iff`, `isProbabilityMeasure_doobIFSMeasure_iff`: sufficiency via
  Doob `h`-transforms and Ionescu-Tulcea trajectories for finite-valued harmonic `q` (`q x < ⊤`).
* `isDisintegratedIFS_unique`, `isDisintegratedIFS_shift_invariant_iff`,
  `isDisintegratedIFS_shift_invariant_iff_one`,
  `unitInterval_exists_shift_invariant_disintegratedIFS`: uniqueness of `(μ, μFiber)` when
  `p.snd ≪ p.fst`, shift-invariance characterization, and a shift-invariant `[0, 1]` witness.

## Source correspondence

* Section 4.2 (`\label{eq:dis}`, Condition (i) lines 1548–1554): `IsDisintegratedIFS`,
  `isDisintegratedIFS_sigmaFinite`, and `sigmaFinite_doobIFSMeasure`.
* Section 4.2 (`\label{eq-IFS for MBD}`, `\label{thm IFS MBD}`, `\label{eq P-MBD}`,
  `\label{eq_cyl set 2}`): `eq_zero_of_literal_mbd_ifs`, `isDisintegratedIFS_cyl2`,
  `isDisintegratedIFS_harmonic`, `exists_isDisintegratedIFS`, and `isDisintegratedIFS_unique`.
* Section 4.2 Remark 4.8: `literal_mbd_operator_eq_zero`,
  `unitInterval_literal_operator_univ_eq_zero`.
* Section 4.2 Remark 4.9: `isDisintegratedIFS_shift_invariant_iff`,
  `isDisintegratedIFS_shift_invariant_iff_one`,
  `unitInterval_exists_shift_invariant_disintegratedIFS`.
-/

open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter Preorder
open scoped ENNReal unitInterval

public section

namespace Papers.arxiv_2210_14059

private def prependSeq {α : Type*} (w : α) (f : ℕ → α) : ℕ → α | 0 => w | n + 1 => f n

private lemma measurable_prependSeq {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : α × (ℕ → α) => prependSeq p.1 p.2) :=
  Measurable.of_eval fun
    | 0 => measurable_fst | k + 1 => (measurable_pi_apply k).comp measurable_snd

private lemma measure_inter_support_eq {Ω : Type*} [MeasurableSpace Ω] (η : Measure Ω)
    {A F : Set Ω} (hF : η Fᶜ = 0) : η (A ∩ F) = η A := by
  classical
  have hsub : A ⊆ (A ∩ F) ∪ Fᶜ := fun z hz => if h : z ∈ F then Or.inl ⟨hz, h⟩ else Or.inr h
  exact le_antisymm (measure_mono Set.inter_subset_left)
    ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hF, add_zero])))

private lemma measure_eq_of_inter_support {Ω : Type*} [MeasurableSpace Ω] (η : Measure Ω)
    {S₁ S₂ F : Set Ω} (hF : η Fᶜ = 0) (heq : S₁ ∩ F = S₂ ∩ F) : η S₁ = η S₂ := by
  rw [← measure_inter_support_eq η hF, heq, measure_inter_support_eq η hF]

/-! ### Section 1: Collapse of the literal un-disintegrated equation and `[0, 1]` counterexample -/

/-- For any `σ`-finite Borel measure `μ` on `B.MPathSpace`, at most countably many vertex fibers
`B.fiber y` can have positive `μ`-measure. -/
theorem sigmaFinite_countable_pos_fiber (B : StationaryMeasurableBratteli)
    (μ : Measure B.MPathSpace) [SigmaFinite μ] : Set.Countable {y : B.X | 0 < μ (B.fiber y)} := by
  open scoped Function in
  let S := spanningSets μ
  let A : ℕ → ℕ → Set B.X := fun n k => {y | ((k : ℝ≥0∞) + 1)⁻¹ ≤ μ (B.fiber y ∩ S n)}
  have h_sub : {y : B.X | 0 < μ (B.fiber y)} ⊆ ⋃ n : ℕ, ⋃ k : ℕ, A n k := fun y hy => by
    have h_cov : B.fiber y = ⋃ n : ℕ, (B.fiber y ∩ S n) := by
      rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < μ (B.fiber y ∩ S n) := by
      by_contra! hall
      exact (not_lt_of_ge (h_cov ▸ (measure_iUnion_le _).trans
        (by simp [fun n => le_antisymm (hall n) bot_le]))) hy
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hn.ne'
    rcases k with _ | k
    · simp at hk
    · exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨k, by
        simpa [A, Nat.cast_add, Nat.cast_one] using hk.le⟩⟩
  refine Set.Countable.mono h_sub (Set.countable_iUnion fun n => Set.countable_iUnion fun k => ?_)
  suffices h_fin : (A n k).Finite from h_fin.countable
  by_contra hinf
  have hpos : (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ :=
    ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_mul_gt hpos.ne' (measure_spanningSets_lt_top μ n).ne
  obtain ⟨F, hFA, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf M
  have h_disj : Pairwise (Function.onFun Disjoint fun y : B.X => B.fiber y ∩ S n) :=
    fun _ _ hy => ((B.fiber_disjoint hy).mono_left Set.inter_subset_left).mono_right
      Set.inter_subset_left
  have h_sum_eq : ∑ y ∈ F, μ (B.fiber y ∩ S n) = μ (⋃ y ∈ F, (B.fiber y ∩ S n)) :=
    (measure_biUnion_finset (h_disj.set_pairwise (F : Set B.X))
      fun y _ => (B.measurableSet_fiber y).inter (measurableSet_spanningSets μ n)).symm
  exact (not_lt_of_ge (((by rw [Finset.sum_const, nsmul_eq_mul, hFcard] :
      (M : ℝ≥0∞) * _ = _).trans_le (Finset.sum_le_sum fun y hy => hFA hy)).trans
    (h_sum_eq ▸ measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)))) hM

/-- Whenever `p` has non-atomic second marginal (`NullSingletonClass p.snd`), the literal integral
`∫⁻ e, μ (B.tau e ⁻¹' A ∩ B.domEdge e) ∂p` vanishes for every `σ`-finite measure `μ`. -/
theorem literal_mbd_operator_eq_zero (B : StationaryMeasurableBratteli)
    (p : Measure (B.X × B.X)) [NullSingletonClass p.snd]
    (μ : Measure B.MPathSpace) [SigmaFinite μ] (A : Set B.MPathSpace) :
    ∫⁻ e, μ (B.tau e ⁻¹' A ∩ B.domEdge e) ∂p = 0 := by
  let S : Set B.X := {y : B.X | 0 < μ (B.fiber y)}
  have hS_cnt : S.Countable := sigmaFinite_countable_pos_fiber B μ
  have h_pre_null : p (Prod.snd ⁻¹' S) = 0 := by
    rw [← Measure.map_apply measurable_snd hS_cnt.measurableSet]; exact hS_cnt.measure_zero p.snd
  have h_not : ∀ᵐ e ∂p, e.2 ∉ S := by rw [ae_iff]; convert h_pre_null using 2; ext; simp
  rw [lintegral_congr_ae (by
    filter_upwards [h_not] with e he
    have h0 : μ (B.domEdge e) = 0 := by
      rw [B.domEdge_eq_fiber]; simpa [S, not_lt, nonpos_iff_eq_zero] using he
    exact le_antisymm ((measure_mono Set.inter_subset_right).trans h0.le) bot_le), lintegral_zero]

/-- If `p` has non-atomic second marginal (`NullSingletonClass p.snd`), then the only `σ`-finite
Borel measure `μ` on `B.MPathSpace` satisfying `μ A = ∫⁻ e, μ (B.tau e ⁻¹' A ∩ B.domEdge e) ∂p` is
`μ = 0`. -/
theorem eq_zero_of_literal_mbd_ifs (B : StationaryMeasurableBratteli)
    (p : Measure (B.X × B.X)) [NullSingletonClass p.snd] (μ : Measure B.MPathSpace) [SigmaFinite μ]
    (h_eq : ∀ A : Set B.MPathSpace, MeasurableSet A →
      μ A = ∫⁻ e, μ (B.tau e ⁻¹' A ∩ B.domEdge e) ∂p) : μ = 0 := by
  ext A hA; rw [h_eq A hA, literal_mbd_operator_eq_zero, FunLike.coe_zero, Pi.zero_apply]

/-- Complete stationary measurable Bratteli diagram on `[0, 1]` with `E = Set.univ`. -/
abbrev unitIntervalBD : StationaryMeasurableBratteli where
  X := I; instMeasurable := inferInstance
  instStandardBorel := by have hpol : PolishSpace I := isClosed_Icc.polishSpace; infer_instance
  instNonempty := ⟨0⟩; E := Set.univ; measurableSet_E := MeasurableSet.univ
  surjective_s := fun x => ⟨x, trivial⟩; surjective_r := fun y => ⟨y, trivial⟩

/-- Product Lebesgue probability measure on `unitIntervalBD.X × unitIntervalBD.X`. -/
noncomputable def unitIntervalProdLebesgue : Measure (unitIntervalBD.X × unitIntervalBD.X) :=
  (volume : Measure I).prod (volume : Measure I)

private instance : IsProbabilityMeasure unitIntervalProdLebesgue := by
  unfold unitIntervalProdLebesgue; infer_instance

/-- Second marginal of `unitIntervalProdLebesgue` is Lebesgue measure on `[0, 1]`. -/
theorem unitIntervalProdLebesgue_snd : unitIntervalProdLebesgue.snd = (volume : Measure I) := by
  rw [unitIntervalProdLebesgue, Measure.snd_prod]

/-- First marginal of `unitIntervalProdLebesgue` is Lebesgue measure on `[0, 1]`. -/
theorem unitIntervalProdLebesgue_fst : unitIntervalProdLebesgue.fst = (volume : Measure I) := by
  rw [unitIntervalProdLebesgue, Measure.fst_prod]

private instance : NullSingletonClass unitIntervalProdLebesgue.snd := by
  rw [unitIntervalProdLebesgue_snd]; infer_instance

/-- Counterexample on `[0, 1]`: no nonzero `σ`-finite Borel measure on `unitIntervalBD.MPathSpace`
satisfies the literal un-disintegrated IFS equation wrt `unitIntervalProdLebesgue`. -/
theorem unitInterval_literal_ifs_eq_zero (μ : Measure unitIntervalBD.MPathSpace) [SigmaFinite μ]
    (h_eq : ∀ A : Set unitIntervalBD.MPathSpace, MeasurableSet A →
      μ A = ∫⁻ e, μ (unitIntervalBD.tau e ⁻¹' A ∩ unitIntervalBD.domEdge e)
        ∂unitIntervalProdLebesgue) : μ = 0 :=
  eq_zero_of_literal_mbd_ifs unitIntervalBD unitIntervalProdLebesgue μ h_eq

/-- Total mass loss of the literal operator on `[0, 1]`: `L(ν)(univ) = 0` for `σ`-finite `ν`. -/
theorem unitInterval_literal_operator_univ_eq_zero
    (ν : Measure unitIntervalBD.MPathSpace) [SigmaFinite ν] :
    (∫⁻ e, ν (unitIntervalBD.tau e ⁻¹' Set.univ ∩ unitIntervalBD.domEdge e)
      ∂unitIntervalProdLebesgue) = 0 :=
  literal_mbd_operator_eq_zero unitIntervalBD unitIntervalProdLebesgue ν Set.univ

/-! ### Section 2: Repaired disintegrated IFS theorem, uniqueness, and shift invariance -/

/-- A Borel measure `μ` on `B.MPathSpace` and a kernel `μFiber : Kernel B.X B.MPathSpace`
form a disintegrated IFS solution with respect to `p : Measure (B.X × B.X)` when `μ`
disintegrates as `∫⁻ x, μFiber x · ∂p.fst`, each `μFiber x` is supported on `B.fiber x`, and
`μ A = ∫⁻ e, (μFiber e.2) (τ_e⁻¹ A ∩ D_e) ∂p`. -/
structure IsDisintegratedIFS (B : StationaryMeasurableBratteli) (μ : Measure B.MPathSpace)
    (p : Measure (B.X × B.X)) (μFiber : Kernel B.X B.MPathSpace) : Prop where
  /-- Disintegration of `μ` along `p.fst`. -/
  disint : ∀ A : Set B.MPathSpace, MeasurableSet A → μ A = ∫⁻ x, μFiber x A ∂p.fst
  /-- Each fiber measure `μFiber x` is supported on `B.fiber x`. -/
  fiber_support : ∀ x : B.X, μFiber x (B.fiber x)ᶜ = 0
  /-- Disintegrated IFS integral identity across `p`. -/
  ifs_eq : ∀ A : Set B.MPathSpace, MeasurableSet A →
    μ A = ∫⁻ e, (μFiber e.2) (B.tau e ⁻¹' A ∩ B.domEdge e) ∂p

private lemma fiber_eq_univ_of_support (B : StationaryMeasurableBratteli)
    (η : Measure B.MPathSpace) (x : B.X) (hsupp : η (B.fiber x)ᶜ = 0) :
    η (B.fiber x) = η Set.univ := by
  rw [← measure_inter_support_eq η hsupp (A := Set.univ), Set.univ_inter]

private lemma measurable_fiberMass (B : StationaryMeasurableBratteli)
    (μFiber : Kernel B.X B.MPathSpace) (hsupp : ∀ x, μFiber x (B.fiber x)ᶜ = 0) :
    Measurable fun x => μFiber x (B.fiber x) := by
  rw [show (fun x => μFiber x (B.fiber x)) = fun x => μFiber x Set.univ from
    funext fun x => fiber_eq_univ_of_support B (μFiber x) x (hsupp x)]
  exact μFiber.measurable_coe MeasurableSet.univ

private lemma fiber_eval_coord0 (B : StationaryMeasurableBratteli) (η : Measure B.MPathSpace)
    (x : B.X) (hsupp : η (B.fiber x)ᶜ = 0) (C : Set B.X) :
    η {z : B.MPathSpace | z.val 0 ∈ C} = C.indicator (fun _ => η (B.fiber x)) x := by
  by_cases hx : x ∈ C
  · rw [Set.indicator_of_mem hx, ← measure_inter_support_eq η hsupp]; congr 1; ext z
    simp only [mem_inter_iff, mem_ofPred_eq, B.mem_fiber]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩
  · rw [Set.indicator_of_notMem hx]
    have hsub : {z : B.MPathSpace | z.val 0 ∈ C} ⊆ (B.fiber x)ᶜ := fun z hz h0 => hx (h0 ▸ hz)
    exact le_antisymm ((measure_mono hsub).trans hsupp.le) bot_le

private lemma tau_preimage_cyl2_inter (B : StationaryMeasurableBratteli)
    {e : B.X × B.X} (he : e ∈ B.E) (C₀ C₁ : Set B.X) :
    B.tau e ⁻¹' B.measurableCylinder 1 ![C₀, C₁] ∩ B.domEdge e =
      @ite _ (e ∈ C₀ ×ˢ C₁) (Classical.propDecidable _) (B.domEdge e) ∅ := by
  classical
  ext z; by_cases he12 : e ∈ C₀ ×ˢ C₁
  · simp only [he12, ↓reduceIte, mem_inter_iff, mem_preimage, B.mem_measurableCylinder]
    refine ⟨fun h => h.2, fun hz => ⟨fun i => ?_, hz⟩⟩
    fin_cases i <;> [simpa [B.tau_val_zero he hz] using he12.1;
      simpa [B.tau_val_succ he hz 0, (B.mem_domEdge e z).1 hz] using he12.2]
  · simp only [he12, ↓reduceIte, mem_inter_iff, mem_preimage, B.mem_measurableCylinder,
      mem_empty_iff_false, iff_false]
    rintro ⟨hcyl, hz⟩; have h0 := hcyl 0; have h1 := hcyl 1
    rw [Fin.val_zero, B.tau_val_zero he hz] at h0
    rw [Fin.val_one, B.tau_val_succ he hz 0, (B.mem_domEdge e z).1 hz] at h1; exact he12 ⟨h0, h1⟩

/-- Explicit length-2 cylinder formula for any disintegrated IFS solution `(μ, μFiber)`. -/
theorem isDisintegratedIFS_cyl2 (B : StationaryMeasurableBratteli)
    (μ : Measure B.MPathSpace) (p : Measure (B.X × B.X)) [IsFiniteMeasure p] (hpE : p B.Eᶜ = 0)
    (μFiber : Kernel B.X B.MPathSpace) (hIFS : IsDisintegratedIFS B μ p μFiber)
    {C₀ C₁ : Set B.X} (hC₀ : MeasurableSet C₀) (hC₁ : MeasurableSet C₁) :
    μ (B.measurableCylinder 1 ![C₀, C₁]) =
      ∫⁻ x₀ in C₀, ∫⁻ x₁ in C₁, μFiber x₁ (B.fiber x₁) ∂(p.condKernel x₀) ∂p.fst := by
  let A : Set B.MPathSpace := B.measurableCylinder 1 ![C₀, C₁]
  have hA : MeasurableSet A := B.measurableSet_measurableCylinder 1 fun i => by
    fin_cases i <;> assumption
  have h_ae : ∀ᵐ e ∂p, (μFiber e.2) (B.tau e ⁻¹' A ∩ B.domEdge e) =
      (C₀ ×ˢ C₁).indicator (fun e : B.X × B.X => μFiber e.2 (B.fiber e.2)) e := by
    filter_upwards [ae_iff.2 (by simpa [Set.compl_def] using hpE)] with e he
    rw [tau_preimage_cyl2_inter B he C₀ C₁]
    by_cases he12 : e ∈ C₀ ×ˢ C₁
    · simp [he12, B.domEdge_eq_fiber]
    · simp [he12]
  rw [hIFS.ifs_eq A hA, lintegral_congr_ae h_ae, lintegral_indicator (hC₀.prod hC₁),
    ← Measure.setLIntegral_condKernel (f := fun e : B.X × B.X => μFiber e.2 (B.fiber e.2))
      ((measurable_fiberMass B μFiber hIFS.fiber_support).comp measurable_snd) hC₀ hC₁]

/-- Forward direction of the disintegrated IFS theorem: for any disintegrated IFS solution
`(μ, μFiber)`, `q x := μFiber x (B.fiber x)` is harmonic for `p.condKernel` (`p.fst`-a.e.). -/
theorem isDisintegratedIFS_harmonic (B : StationaryMeasurableBratteli)
    (μ : Measure B.MPathSpace) (p : Measure (B.X × B.X)) [IsFiniteMeasure p] (hpE : p B.Eᶜ = 0)
    (μFiber : Kernel B.X B.MPathSpace) (hIFS : IsDisintegratedIFS B μ p μFiber) :
    ∀ᵐ x ∂p.fst, ∫⁻ y, μFiber y (B.fiber y) ∂(p.condKernel x) = μFiber x (B.fiber x) := by
  let q : B.X → ℝ≥0∞ := fun x => μFiber x (B.fiber x)
  have hq : Measurable q := measurable_fiberMass B μFiber hIFS.fiber_support
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hq.lintegral_kernel hq fun C₀ hC₀ _ => ?_
  let A : Set B.MPathSpace := B.measurableCylinder 1 ![C₀, Set.univ]
  have hA : MeasurableSet A := B.measurableSet_measurableCylinder 1 fun i => by
    fin_cases i <;> [exact hC₀; exact MeasurableSet.univ]
  have h_lhs : μ A = ∫⁻ x in C₀, q x ∂p.fst := by
    rw [hIFS.disint A hA, ← lintegral_indicator hC₀,
      show A = {z : B.MPathSpace | z.val 0 ∈ C₀} by ext z; simp [A, Fin.forall_fin_two]]
    refine lintegral_congr fun x => ?_
    rw [fiber_eval_coord0 B (μFiber x) x (hIFS.fiber_support x) C₀]
    by_cases hx : x ∈ C₀ <;> simp [hx, q]
  have h_rhs := isDisintegratedIFS_cyl2 B μ p hpE μFiber hIFS hC₀ MeasurableSet.univ
  simp only [A, Measure.restrict_univ] at h_lhs h_rhs; exact h_rhs.symm.trans h_lhs

private def doobGoodSet (B : StationaryMeasurableBratteli) (κ₀ : Kernel B.X B.X)
    (q : B.X → ℝ≥0∞) : Set B.X := {x | 0 < q x ∧ q x < ⊤ ∧ ∫⁻ y, q y ∂(κ₀ x) = q x}

private lemma measurableSet_doobGoodSet (B : StationaryMeasurableBratteli) (κ₀ : Kernel B.X B.X)
    (q : B.X → ℝ≥0∞) (hq : Measurable q) : MeasurableSet (doobGoodSet B κ₀ q) :=
  (measurableSet_lt measurable_const hq).inter
    ((measurableSet_lt hq measurable_const).inter (measurableSet_eq_fun hq.lintegral_kernel hq))

/-- Doob `h`-transformed Markov kernel for `κ₀` and measurable weight `q : B.X → ℝ≥0∞`. -/
noncomputable def doobKernel (B : StationaryMeasurableBratteli) (κ₀ : Kernel B.X B.X)
    [IsMarkovKernel κ₀] (q : B.X → ℝ≥0∞) (hq : Measurable q) : Kernel B.X B.X := by
  classical
  exact Kernel.piecewise (measurableSet_doobGoodSet B κ₀ q hq)
    (κ₀.withDensity (fun x y => q y * (q x)⁻¹)) κ₀

private lemma doobKernel_apply_of_good (B : StationaryMeasurableBratteli) (κ₀ : Kernel B.X B.X)
    [IsMarkovKernel κ₀] (q : B.X → ℝ≥0∞) (hq : Measurable q) {x : B.X}
    (hx_pos : 0 < q x) (hx_top : q x < ⊤) (hx_harm : ∫⁻ y, q y ∂(κ₀ x) = q x) :
    doobKernel B κ₀ q hq x = (κ₀ x).withDensity (fun y => q y * (q x)⁻¹) := by
  classical
  rw [doobKernel, Kernel.piecewise_apply,
    ite_eq_left_iff.mpr (fun hc => absurd ⟨hx_pos, hx_top, hx_harm⟩ hc)]
  exact Kernel.withDensity_apply κ₀ (show Measurable (Function.uncurry fun x y => q y * (q x)⁻¹)
    from (hq.comp measurable_snd).mul (hq.comp measurable_fst).inv) x

private lemma doobKernel_apply_of_not_good (B : StationaryMeasurableBratteli) (κ₀ : Kernel B.X B.X)
    [IsMarkovKernel κ₀] (q : B.X → ℝ≥0∞) (hq : Measurable q)
    {x : B.X} (hx : x ∉ doobGoodSet B κ₀ q) : doobKernel B κ₀ q hq x = κ₀ x := by
  classical
  rw [doobKernel, Kernel.piecewise_apply, ite_eq_right_iff.mpr fun hc => absurd hc hx]

private lemma doobKernel_ac (B : StationaryMeasurableBratteli) (κ₀ : Kernel B.X B.X)
    [IsMarkovKernel κ₀] (q : B.X → ℝ≥0∞) (hq : Measurable q) (x : B.X) :
    doobKernel B κ₀ q hq x ≪ κ₀ x := by
  by_cases hx : x ∈ doobGoodSet B κ₀ q
  · rw [doobKernel_apply_of_good B κ₀ q hq hx.1 hx.2.1 hx.2.2]
    exact withDensity_absolutelyContinuous _ _
  · rw [doobKernel_apply_of_not_good B κ₀ q hq hx]

instance instIsMarkovKernelDoobKernel (B : StationaryMeasurableBratteli) (κ₀ : Kernel B.X B.X)
    [IsMarkovKernel κ₀] (q : B.X → ℝ≥0∞) (hq : Measurable q) :
    IsMarkovKernel (doobKernel B κ₀ q hq) := by
  refine ⟨fun x => ⟨?_⟩⟩; by_cases hx : x ∈ doobGoodSet B κ₀ q
  · rw [doobKernel_apply_of_good B κ₀ q hq hx.1 hx.2.1 hx.2.2,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_mul_const _ hq, hx.2.2]
    exact ENNReal.mul_inv_cancel hx.1.ne' hx.2.1.ne
  · rw [doobKernel_apply_of_not_good B κ₀ q hq hx]; exact measure_univ

private noncomputable def stepKernel (B : StationaryMeasurableBratteli) (κ : Kernel B.X B.X)
    (n : ℕ) : Kernel (Π i : Finset.Iic n, (fun _ : ℕ => B.X) i.1) ((fun _ : ℕ => B.X) (n + 1)) :=
  κ.comap (fun f => f ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

private instance (B : StationaryMeasurableBratteli) (κ : Kernel B.X B.X)
    [IsMarkovKernel κ] (n : ℕ) : IsMarkovKernel (stepKernel B κ n) := by
  rw [stepKernel]; infer_instance

/-- Ionescu-Tulcea Markov trajectory kernel on `ℕ → B.X` with transition kernel `κ`. -/
noncomputable def trajPathKernel (B : StationaryMeasurableBratteli)
    (κ : Kernel B.X B.X) [IsMarkovKernel κ] : Kernel B.X (ℕ → B.X) :=
  (Kernel.traj (X := fun _ => B.X) (stepKernel B κ) 0).comap
    (fun x _ => x) (Measurable.of_eval fun _ => measurable_id)

private instance (B : StationaryMeasurableBratteli) (κ : Kernel B.X B.X)
    [IsMarkovKernel κ] : IsMarkovKernel (trajPathKernel B κ) := by
  rw [trajPathKernel]; infer_instance

private def prependFin {α : Type*} (x₀ : α) {N : ℕ}
    (f : Π _ : Finset.Iic N, α) (i : Finset.Iic (N + 1)) : α :=
  if _ : i.1 = 0 then x₀ else f ⟨i.1 - 1, Finset.mem_Iic.2
    (Nat.le_of_lt_succ (by have hi := Finset.mem_Iic.1 i.2; omega))⟩

private lemma measurable_prependFin {α : Type*} [MeasurableSpace α] (x₀ : α) {N : ℕ} :
    Measurable (prependFin x₀ (N := N)) :=
  Measurable.of_eval fun i => by
    dsimp only [prependFin]; split_ifs <;> [exact measurable_const; exact measurable_pi_apply _]

private lemma partialTraj_succ_eval {B : StationaryMeasurableBratteli}
    (κ : Kernel B.X B.X) [IsMarkovKernel κ] (m : ℕ) (u : Π _ : Finset.Iic m, B.X) :
    Kernel.partialTraj (X := fun _ => B.X) (stepKernel B κ) m (m + 1) u =
      (stepKernel B κ m u).map (fun z => _root_.IicProdIoc (X := fun _ => B.X) m (m + 1)
        (u, _root_.MeasurableEquiv.piSingleton (X := fun _ => B.X) m z)) := by
  have hm1 : Measurable (_root_.IicProdIoc (X := fun _ => B.X) m (m + 1)) :=
    _root_.measurable_IicProdIoc
  have hm2 : Measurable (_root_.MeasurableEquiv.piSingleton (X := fun _ => B.X) m) := by fun_prop
  rw [Kernel.partialTraj_succ_self, Kernel.map_apply _ hm1, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map hm1 measurable_prodMk_left, Kernel.map_apply _ hm2,
    Measure.map_map (hm1.comp measurable_prodMk_left) hm2]; rfl

private lemma partialTraj_prepend (B : StationaryMeasurableBratteli)
    (κ : Kernel B.X B.X) [IsMarkovKernel κ] (x₀ : B.X) (N : ℕ) :
    Kernel.partialTraj (X := fun _ => B.X) (stepKernel B κ) 0 (N + 1) (fun _ => x₀) =
      (κ x₀).bind (fun x₁ => (Kernel.partialTraj (X := fun _ => B.X)
        (stepKernel B κ) 0 N (fun _ => x₁)).map (prependFin x₀)) := by
  induction N with
  | zero =>
    have hm0 : Measurable (fun x₁ : B.X => prependFin x₀ (N := 0) (fun _ => x₁)) :=
      (measurable_prependFin x₀).comp (Measurable.of_eval fun _ => measurable_id)
    rw [partialTraj_succ_eval, show stepKernel B κ 0 (fun _ => x₀) = κ x₀ from rfl,
      show (κ x₀).bind (fun x₁ => (Kernel.partialTraj (X := fun _ => B.X)
          (stepKernel B κ) 0 0 (fun _ => x₁)).map (prependFin x₀)) =
          (κ x₀).map (fun x₁ => prependFin x₀ (fun _ => x₁)) by
        rw [← Measure.bind_dirac_eq_map _ hm0]
        exact Measure.bind_congr_right (ae_of_all _ fun x₁ => by
          simp_rw [Kernel.partialTraj_self, Kernel.id_apply,
            Measure.map_dirac' (measurable_prependFin x₀)])]
    congr 1; funext x₁; ext ⟨i, hi⟩; cases i with
    | zero => simp [_root_.IicProdIoc, prependFin]
    | succ m =>
      have hm : m = 0 := by rw [Finset.mem_Iic] at hi; omega
      subst hm; simp [_root_.IicProdIoc, prependFin, _root_.MeasurableEquiv.piSingleton]
  | succ k ih =>
    have hm1 : Measurable (fun x₁ : B.X => (Kernel.partialTraj (X := fun _ => B.X)
        (stepKernel B κ) 0 k (fun _ => x₁)).map (prependFin x₀)) :=
      (Measure.measurable_map _ (measurable_prependFin x₀)).comp
        ((Kernel.partialTraj (X := fun _ => B.X) (stepKernel B κ) 0 k).measurable.comp
          (Measurable.of_eval fun _ => measurable_id))
    nth_rw 1 [Kernel.partialTraj_succ_eq_comp (Nat.zero_le (k + 1))]
    rw [Kernel.comp_apply, ih,
      Measure.bind_bind hm1.aemeasurable (Kernel.measurable _).aemeasurable]
    refine Measure.bind_congr_right (ae_of_all _ fun x₁ => ?_); dsimp only
    rw [Measure.bind_map (measurable_prependFin x₀).aemeasurable (Kernel.measurable _).aemeasurable]
    have h_step : ∀ y : Π _ : Finset.Iic k, B.X,
        Kernel.partialTraj (X := fun _ => B.X) (stepKernel B κ) (k + 1) (k + 2) (prependFin x₀ y) =
          (Kernel.partialTraj (X := fun _ => B.X) (stepKernel B κ) k (k + 1) y).map
            (prependFin x₀) := fun y => by
      have hm_comp : Measurable fun z : B.X => _root_.IicProdIoc (X := fun _ => B.X) k (k + 1)
          (y, _root_.MeasurableEquiv.piSingleton (X := fun _ => B.X) k z) :=
        _root_.measurable_IicProdIoc.comp (measurable_prodMk_left.comp
          (_root_.MeasurableEquiv.piSingleton (X := fun _ => B.X) k).measurable)
      rw [partialTraj_succ_eval, partialTraj_succ_eval,
        Measure.map_map (measurable_prependFin x₀) hm_comp,
        show stepKernel B κ (k + 1) (prependFin x₀ y) = stepKernel B κ k y by
          simp [stepKernel, prependFin]]
      congr 1; funext z; ext ⟨i, hi⟩; rcases i with _ | m
      · simp [_root_.IicProdIoc, prependFin]
      · simp only [Function.comp_apply, _root_.IicProdIoc, prependFin, Finset.mem_Iic] at hi ⊢
        by_cases hm : m ≤ k
        · simp [hm, Nat.succ_le_succ hm]
        · have hmeq : m = k + 1 := by omega
          subst hmeq; simp [hm, show ¬ k + 2 ≤ k + 1 by omega, _root_.MeasurableEquiv.piSingleton]
    rw [Measure.bind_congr_right (ae_of_all _ h_step),
      ← Measure.map_bind (Kernel.measurable _).aemeasurable (measurable_prependFin x₀).aemeasurable,
      ← Kernel.comp_apply, ← Kernel.partialTraj_succ_eq_comp (Nat.zero_le k)]
private lemma trajPathKernel_prepend (B : StationaryMeasurableBratteli)
    (κ : Kernel B.X B.X) [IsMarkovKernel κ] (x₀ : B.X) :
    trajPathKernel B κ x₀ =
      (κ x₀).bind (fun x₁ => (trajPathKernel B κ x₁).map (prependSeq x₀)) := by
  have hm_prep : Measurable (prependSeq x₀ : (ℕ → B.X) → ℕ → B.X) :=
    measurable_prependSeq.comp measurable_prodMk_left
  have hm_fn : Measurable (fun x₁ : B.X => (trajPathKernel B κ x₁).map (prependSeq x₀)) :=
    (Measure.measurable_map _ hm_prep).comp (trajPathKernel B κ).measurable
  have h_map : ∀ N : ℕ, ((κ x₀).bind (fun x₁ =>
      (trajPathKernel B κ x₁).map (prependSeq x₀))).map (frestrictLe N) =
        Kernel.partialTraj (X := fun _ => B.X) (stepKernel B κ) 0 N (fun _ => x₀) := fun N => by
    rw [Measure.map_bind hm_fn.aemeasurable (measurable_frestrictLe N).aemeasurable]
    cases N with
    | zero =>
      rw [Kernel.partialTraj_self, Kernel.id_apply]
      have h0 : ∀ x₁ : B.X, ((trajPathKernel B κ x₁).map (prependSeq x₀)).map (frestrictLe 0) =
          Measure.dirac (fun _ => x₀) := fun x₁ => by
        rw [Measure.map_map (measurable_frestrictLe 0) hm_prep,
          show (frestrictLe (π := fun _ => B.X) 0) ∘ (prependSeq x₀) = fun _ _ => x₀ by
            ext f i; simp [Nat.le_zero.1 (Finset.mem_Iic.1 i.2), prependSeq],
          Measure.map_const, measure_univ, one_smul]
      simp_rw [h0]; change (κ x₀).bind (fun _ => Measure.dirac fun _ => x₀) = _
      rw [Measure.bind_const, measure_univ, one_smul]
    | succ M =>
      rw [partialTraj_prepend]; refine Measure.bind_congr_right (ae_of_all _ fun x₁ => ?_)
      have h_eq : frestrictLe (M + 1) ∘ prependSeq x₀ = prependFin x₀ ∘ frestrictLe M := by
        funext f; ext ⟨k, hk⟩; cases k <;> simp [prependFin, prependSeq]
      dsimp only; rw [Measure.map_map (measurable_frestrictLe (M + 1)) hm_prep, h_eq,
        ← Measure.map_map (measurable_prependFin x₀) (measurable_frestrictLe M),
        trajPathKernel, Kernel.comap_apply, Kernel.traj_map_frestrictLe_apply]
  have h_cyl : ∀ (N : ℕ) (S : Set (Π _ : Finset.Iic N, B.X)), MeasurableSet S →
      (trajPathKernel B κ x₀) (frestrictLe N ⁻¹' S) =
        ((κ x₀).bind (fun x₁ => (trajPathKernel B κ x₁).map (prependSeq x₀)))
          (frestrictLe N ⁻¹' S) := fun N S hS => by
    rw [← Measure.map_apply (measurable_frestrictLe N) hS,
      ← Measure.map_apply (measurable_frestrictLe N) hS, h_map N,
      trajPathKernel, Kernel.comap_apply, Kernel.traj_map_frestrictLe_apply]
  refine ext_of_generate_finite (measurableCylinders fun _ : ℕ => B.X)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun t ht => by
      rw [measurableCylinders_nat] at ht; simp only [mem_iUnion, mem_singleton_iff] at ht
      rcases ht with ⟨N, S, hS, rfl⟩; exact h_cyl N S hS) (h_cyl 0 Set.univ MeasurableSet.univ)
private lemma trajPathKernel_coord0_compl (B : StationaryMeasurableBratteli)
    (κ : Kernel B.X B.X) [IsMarkovKernel κ] (x : B.X) :
    trajPathKernel B κ x {f : ℕ → B.X | f 0 ≠ x} = 0 := by
  have hm : (trajPathKernel B κ x).map (frestrictLe 0) = Measure.dirac (fun _ => x) := by
    rw [trajPathKernel, Kernel.comap_apply, Kernel.traj_map_frestrictLe_apply,
      Kernel.partialTraj_self, Kernel.id_apply]
  let idx0 : Finset.Iic 0 := ⟨0, Finset.mem_Iic.2 le_rfl⟩
  let T : Set (Π _ : Finset.Iic 0, B.X) := (fun u => u idx0) ⁻¹' {x}ᶜ
  have hT : MeasurableSet T := (measurable_pi_apply idx0) (measurableSet_singleton x).compl
  rw [show {f : ℕ → B.X | f 0 ≠ x} = frestrictLe 0 ⁻¹' T by ext f; simp [T, idx0],
    ← Measure.map_apply (measurable_frestrictLe 0) hT, hm, Measure.dirac_apply' _ hT]; simp [T]
private lemma trajPathKernel_bad_step (B : StationaryMeasurableBratteli)
    (κ : Kernel B.X B.X) [IsMarkovKernel κ] (n : ℕ) (x : B.X) :
    trajPathKernel B κ x {f : ℕ → B.X | (f n, f (n + 1)) ∉ B.E} =
      match n with
      | 0 => κ x {y | (x, y) ∉ B.E}
      | k + 1 => ∫⁻ x₁, trajPathKernel B κ x₁ {f : ℕ → B.X | (f k, f (k + 1)) ∉ B.E} ∂(κ x) := by
  have hm_prep : Measurable (prependSeq x : (ℕ → B.X) → ℕ → B.X) :=
    measurable_prependSeq.comp measurable_prodMk_left
  have hm_ev : ∀ m : ℕ, MeasurableSet {f : ℕ → B.X | (f m, f (m + 1)) ∉ B.E} := fun m =>
    B.measurableSet_E.compl.preimage ((measurable_pi_apply m).prodMk (measurable_pi_apply (m + 1)))
  have hm_fn : Measurable (fun x₁ : B.X => (trajPathKernel B κ x₁).map (prependSeq x)) :=
    (Measure.measurable_map _ hm_prep).comp (trajPathKernel B κ).measurable
  rw [trajPathKernel_prepend, Measure.bind_apply (hm_ev n) hm_fn.aemeasurable]; cases n with
  | zero =>
    have h_ae : ∀ x₁ : B.X,
        ((trajPathKernel B κ x₁).map (prependSeq x)) {f : ℕ → B.X | (f 0, f 1) ∉ B.E} =
          {y | (x, y) ∉ B.E}.indicator 1 x₁ := fun x₁ => by
      rw [Measure.map_apply hm_prep (hm_ev 0),
        show prependSeq x ⁻¹' {f | (f 0, f 1) ∉ B.E} = {g : ℕ → B.X | (x, g 0) ∉ B.E} by
          ext g; simp [prependSeq]]
      by_cases hE : (x, x₁) ∈ B.E
      · rw [Set.indicator_of_notMem (by simp [hE])]
        have hsub : {g : ℕ → B.X | (x, g 0) ∉ B.E} ⊆ {g : ℕ → B.X | g 0 ≠ x₁} :=
          fun g hg h0 => hg (by simpa [h0] using hE)
        exact le_antisymm ((measure_mono hsub).trans (trajPathKernel_coord0_compl B κ x₁).le) bot_le
      · rw [Set.indicator_of_mem hE, Pi.one_apply, ← measure_univ (μ := trajPathKernel B κ x₁)]
        refine measure_eq_of_inter_support _ (F := {g : ℕ → B.X | g 0 = x₁})
          (by rw [Set.compl_def]; exact trajPathKernel_coord0_compl B κ x₁) ?_
        ext g; simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hE, h⟩⟩
    simp_rw [h_ae]
    exact lintegral_indicator_one (B.measurableSet_E.preimage measurable_prodMk_left).compl
  | succ k =>
    refine lintegral_congr fun x₁ => ?_; rw [Measure.map_apply hm_prep (hm_ev (k + 1))]; rfl
private lemma trajPathKernel_pathSet_compl_of_inv (B : StationaryMeasurableBratteli)
    (κ : Kernel B.X B.X) [IsMarkovKernel κ] (G : Set B.X)
    (hGE : ∀ x ∈ G, κ x {y | (x, y) ∉ B.E} = 0) (hGG : ∀ x ∈ G, κ x Gᶜ = 0) :
    ∀ x ∈ G, trajPathKernel B κ x B.pathSetᶜ = 0 := by
  have h_step : ∀ n : ℕ, ∀ x ∈ G,
      trajPathKernel B κ x {f : ℕ → B.X | (f n, f (n + 1)) ∉ B.E} = 0 := fun n => by
    induction n with
    | zero => intro x hx; rw [trajPathKernel_bad_step B κ 0 x]; exact hGE x hx
    | succ k ih =>
      intro x hx; rw [trajPathKernel_bad_step B κ (k + 1) x]; dsimp only
      rw [lintegral_congr_ae (by filter_upwards [ae_iff.2 (hGG x hx)] with x₁ hx₁; exact ih x₁ hx₁),
        lintegral_zero]
  intro x hx; rw [show B.pathSetᶜ = ⋃ n : ℕ, {f : ℕ → B.X | (f n, f (n + 1)) ∉ B.E} by ext f; simp]
  exact measure_iUnion_null fun n => h_step n x hx
private lemma trajPathKernel_pathSet_compl_of_ac (B : StationaryMeasurableBratteli)
    (p : Measure (B.X × B.X)) [IsProbabilityMeasure p] (hpE : p B.Eᶜ = 0) (hp_ac : p.snd ≪ p.fst)
    (κ : Kernel B.X B.X) [IsMarkovKernel κ] (hκ_ac : ∀ x, κ x ≪ p.condKernel x) :
    ∀ᵐ x ∂p.fst, trajPathKernel B κ x B.pathSetᶜ = 0 := by
  let S₀ : Set B.X := {x | p.condKernel x {y | (x, y) ∉ B.E} ≠ 0}
  have hS₀_meas : MeasurableSet S₀ :=
    ((Kernel.measurable_kernel_prodMk_left B.measurableSet_E.compl)
      (measurableSet_singleton 0)).compl
  let S_seq : ℕ → Set B.X := Nat.rec S₀ (fun _ S => S ∪ {x | p.condKernel x S ≠ 0})
  have hS_meas : ∀ n, MeasurableSet (S_seq n) := fun n => by
    induction n with
    | zero => exact hS₀_meas
    | succ _ ih =>
      exact ih.union (((p.condKernel.measurable_coe ih) (measurableSet_singleton 0)).compl)
  have hS_null : ∀ n, p.fst (S_seq n) = 0 := fun n => by
    induction n with
    | zero => exact ae_iff.1 (remark_edge_disintegration B p hpE).2
    | succ k ih =>
      have hsnd : p.snd (S_seq k) = 0 := hp_ac ih
      rw [Measure.snd, Measure.map_apply measurable_snd (hS_meas k),
        show Prod.snd ⁻¹' S_seq k = Set.univ ×ˢ S_seq k by ext; simp,
        ← Measure.setLIntegral_condKernel_eq_measure_prod MeasurableSet.univ (hS_meas k),
        Measure.restrict_univ] at hsnd
      exact measure_union_null ih
        (ae_iff.1 ((lintegral_eq_zero_iff (Kernel.measurable_coe p.condKernel (hS_meas k))).1 hsnd))
  have h_ae_mem : ∀ᵐ x ∂p.fst, x ∈ (⋃ n : ℕ, S_seq n)ᶜ := by
    rw [ae_iff, Set.compl_def]; convert measure_iUnion_null hS_null using 2; ext; simp
  filter_upwards [h_ae_mem] with x hx
  refine trajPathKernel_pathSet_compl_of_inv B κ (⋃ n : ℕ, S_seq n)ᶜ
    (fun y hy => hκ_ac y (by simpa [S₀] using fun h0 : y ∈ S₀ => hy (Set.mem_iUnion.2 ⟨0, h0⟩)))
    (fun y hy => by rw [compl_compl]; exact hκ_ac y (measure_iUnion_null fun n => by
      by_contra hne; exact hy (Set.mem_iUnion.2 ⟨n + 1, Or.inr hne⟩))) x hx

/-- Doob-transformed fiber kernel on `B.MPathSpace` scaling `trajPathKernel` by `q x`. -/
noncomputable def doobFiberKernel (B : StationaryMeasurableBratteli) (κ₀ : Kernel B.X B.X)
    [IsMarkovKernel κ₀] (q : B.X → ℝ≥0∞) (hq : Measurable q) : Kernel B.X B.MPathSpace where
  toFun x := q x • ((trajPathKernel B (doobKernel B κ₀ q hq)).comapRight
    B.measurableEmbedding_val x)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs => by
    simp_rw [smul_apply, smul_eq_mul]
    exact hq.mul (((trajPathKernel B (doobKernel B κ₀ q hq)).comapRight
      B.measurableEmbedding_val).measurable_coe hs)

private lemma doobFiberKernel_apply (B : StationaryMeasurableBratteli) (κ₀ : Kernel B.X B.X)
    [IsMarkovKernel κ₀] (q : B.X → ℝ≥0∞) (hq : Measurable q) (x : B.X) (A : Set B.MPathSpace) :
    doobFiberKernel B κ₀ q hq x A =
      q x * (trajPathKernel B (doobKernel B κ₀ q hq) x).comap Subtype.val A := rfl
private lemma doobFiberKernel_le_q (B : StationaryMeasurableBratteli) (κ₀ : Kernel B.X B.X)
    [IsMarkovKernel κ₀] (q : B.X → ℝ≥0∞) (hq : Measurable q) (x : B.X) (A : Set B.MPathSpace) :
    doobFiberKernel B κ₀ q hq x A ≤ q x := by
  refine (measure_mono (Set.subset_univ A)).trans ?_
  rw [doobFiberKernel_apply, Measure.comap_apply _ Subtype.val_injective
    B.measurableEmbedding_val.measurableSet_image' _ MeasurableSet.univ]
  exact mul_le_of_le_one_right' ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
private lemma doobFiberKernel_fiber_support (B : StationaryMeasurableBratteli)
    (κ₀ : Kernel B.X B.X) [IsMarkovKernel κ₀] (q : B.X → ℝ≥0∞) (hq : Measurable q) (x : B.X) :
    doobFiberKernel B κ₀ q hq x (B.fiber x)ᶜ = 0 := by
  rw [doobFiberKernel_apply, Measure.comap_apply _ Subtype.val_injective
      B.measurableEmbedding_val.measurableSet_image' _ (B.measurableSet_fiber x).compl,
    le_antisymm ((measure_mono (by rintro _ ⟨_, hz, rfl⟩; exact hz)).trans
      (trajPathKernel_coord0_compl _ _ x).le) bot_le, mul_zero]
private lemma doobFiberKernel_fiber_eq_of_pathSet (B : StationaryMeasurableBratteli)
    (κ₀ : Kernel B.X B.X) [IsMarkovKernel κ₀] (q : B.X → ℝ≥0∞) (hq : Measurable q) {x : B.X}
    (hP : trajPathKernel B (doobKernel B κ₀ q hq) x B.pathSetᶜ = 0) :
    doobFiberKernel B κ₀ q hq x (B.fiber x) = q x := by
  rw [fiber_eq_univ_of_support B _ x (doobFiberKernel_fiber_support B κ₀ q hq x),
    doobFiberKernel_apply, Measure.comap_apply _ Subtype.val_injective
      B.measurableEmbedding_val.measurableSet_image' _ MeasurableSet.univ,
    Set.image_univ, show Set.range (Subtype.val : B.MPathSpace → ℕ → B.X) = B.pathSet from
      Subtype.range_coe, (prob_compl_eq_zero_iff B.measurableSet_pathSet).1 hP, mul_one]

/-- Path-space measure `μ := p.fst.bind (doobFiberKernel B κ₀ q hq)` on `B.MPathSpace`. -/
noncomputable def doobIFSMeasure (B : StationaryMeasurableBratteli) (p : Measure (B.X × B.X))
    (κ₀ : Kernel B.X B.X) [IsMarkovKernel κ₀] (q : B.X → ℝ≥0∞) (hq : Measurable q) :
    Measure B.MPathSpace := p.fst.bind (doobFiberKernel B κ₀ q hq)
private lemma doobIFSMeasure_apply (B : StationaryMeasurableBratteli) (p : Measure (B.X × B.X))
    (κ₀ : Kernel B.X B.X) [IsMarkovKernel κ₀] (q : B.X → ℝ≥0∞) (hq : Measurable q)
    {A : Set B.MPathSpace} (hA : MeasurableSet A) :
    doobIFSMeasure B p κ₀ q hq A = ∫⁻ x, doobFiberKernel B κ₀ q hq x A ∂p.fst := by
  rw [doobIFSMeasure, Measure.bind_apply hA (doobFiberKernel B κ₀ q hq).measurable.aemeasurable]
private def fiberSpanSet (B : StationaryMeasurableBratteli) (μFiber : Kernel B.X B.MPathSpace) :
    ℕ → Set B.X | 0 => {x | μFiber x (B.fiber x) = ⊤} | n + 1 => {x | μFiber x (B.fiber x) ≤ n}
private lemma fiberSpanSet_props (B : StationaryMeasurableBratteli)
    (p : Measure (B.X × B.X)) [IsFiniteMeasure p] (μ : Measure B.MPathSpace)
    (μFiber : Kernel B.X B.MPathSpace)
    (hdis : ∀ A : Set B.MPathSpace, MeasurableSet A → μ A = ∫⁻ x, μFiber x A ∂p.fst)
    (hsupp : ∀ x : B.X, μFiber x (B.fiber x)ᶜ = 0) (hfin : ∀ᵐ x ∂p.fst, μFiber x (B.fiber x) < ⊤) :
    (∀ k, MeasurableSet (fiberSpanSet B μFiber k)) ∧ (⋃ k, fiberSpanSet B μFiber k) = Set.univ ∧
      (∀ k, μ {z : B.MPathSpace | z.val 0 ∈ fiberSpanSet B μFiber k} < ⊤) := by
  let q : B.X → ℝ≥0∞ := fun x => μFiber x (B.fiber x)
  have hq : Measurable q := measurable_fiberMass B μFiber hsupp
  have hm : ∀ k, MeasurableSet (fiberSpanSet B μFiber k) := fun
    | 0 => hq (measurableSet_singleton ⊤) | _ + 1 => measurableSet_le hq measurable_const
  refine ⟨hm, ?_, fun k => ?_⟩
  · ext x; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx : q x = ⊤
    · exact ⟨0, hx⟩
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx; exact ⟨n + 1, hn.le⟩
  · rw [hdis {z | z.val 0 ∈ fiberSpanSet B μFiber k} ((B.measurable_eval 0) (hm k)),
      show (∫⁻ x, μFiber x {z : B.MPathSpace | z.val 0 ∈ fiberSpanSet B μFiber k} ∂p.fst) =
        ∫⁻ x in fiberSpanSet B μFiber k, q x ∂p.fst by
        rw [← lintegral_indicator (hm k)]
        exact lintegral_congr fun x => fiber_eval_coord0 B (μFiber x) x (hsupp x) _]
    cases k with
    | zero =>
      have h0 : p.fst (fiberSpanSet B μFiber 0) = 0 := by
        simpa [fiberSpanSet, q, not_lt, top_le_iff] using ae_iff.1 hfin
      rw [setLIntegral_measure_zero _ _ h0]; exact ENNReal.zero_lt_top
    | succ n =>
      refine (setLIntegral_mono measurable_const fun x (hx : q x ≤ n) => hx).trans_lt ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (measure_lt_top p.fst _)

/-- Any disintegrated IFS measure `μ` whose fiber masses are `p.fst`-a.e. finite is `σ`-finite. -/
theorem isDisintegratedIFS_sigmaFinite (B : StationaryMeasurableBratteli)
    (μ : Measure B.MPathSpace) (p : Measure (B.X × B.X)) [IsFiniteMeasure p]
    (μFiber : Kernel B.X B.MPathSpace) (hIFS : IsDisintegratedIFS B μ p μFiber)
    (hq_lt_top : ∀ᵐ x ∂p.fst, μFiber x (B.fiber x) < ⊤) : SigmaFinite μ := by
  obtain ⟨_, hcov, hlt⟩ := fiberSpanSet_props B p μ μFiber hIFS.disint hIFS.fiber_support hq_lt_top
  exact ⟨⟨⟨fun k => {z | z.val 0 ∈ fiberSpanSet B μFiber k}, fun _ => trivial, hlt, by
    ext z; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact Set.mem_iUnion.1 (hcov ▸ Set.mem_univ (z.val 0))⟩⟩⟩

/-- When `p` is finite and `∀ x, q x < ⊤`, `doobIFSMeasure B p κ₀ q hq_meas` is `σ`-finite. -/
theorem sigmaFinite_doobIFSMeasure (B : StationaryMeasurableBratteli)
    (p : Measure (B.X × B.X)) [IsFiniteMeasure p] (κ₀ : Kernel B.X B.X) [IsMarkovKernel κ₀]
    (q : B.X → ℝ≥0∞) (hq_meas : Measurable q) (hq_fin : ∀ x : B.X, q x < ⊤) :
    SigmaFinite (doobIFSMeasure B p κ₀ q hq_meas) := by
  obtain ⟨_, hcov, hlt⟩ := fiberSpanSet_props B p (doobIFSMeasure B p κ₀ q hq_meas)
    (doobFiberKernel B κ₀ q hq_meas) (fun _ hA => doobIFSMeasure_apply B p κ₀ q hq_meas hA)
    (doobFiberKernel_fiber_support B κ₀ q hq_meas)
    (ae_of_all _ fun x => (doobFiberKernel_le_q B κ₀ q hq_meas x _).trans_lt (hq_fin x))
  exact ⟨⟨⟨fun k => {z | z.val 0 ∈ fiberSpanSet B (doobFiberKernel B κ₀ q hq_meas) k},
    fun _ => trivial, hlt, by
      ext z; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      exact Set.mem_iUnion.1 (hcov ▸ Set.mem_univ (z.val 0))⟩⟩⟩

private lemma tau_val_eq_prependSeq (B : StationaryMeasurableBratteli)
    {x₀ x₁ : B.X} (hE : (x₀, x₁) ∈ B.E) {y : B.MPathSpace} (hyD : y ∈ B.domEdge (x₀, x₁)) :
    (B.tau (x₀, x₁) y).val = prependSeq x₀ y.val :=
  funext fun | 0 => B.tau_val_zero hE hyD | k + 1 => B.tau_val_succ hE hyD k

private lemma doobIFS_core (B : StationaryMeasurableBratteli)
    (p : Measure (B.X × B.X)) [IsProbabilityMeasure p] (hpE : p B.Eᶜ = 0)
    (κ₀ : Kernel B.X B.X) [IsMarkovKernel κ₀] (hκ₀ : p.fst ⊗ₘ κ₀ = p)
    (q : B.X → ℝ≥0∞) (hq_meas : Measurable q) (hq_ae_fin : ∀ᵐ x ∂p.fst, q x < ⊤)
    (hq_harm : ∀ᵐ x ∂p.fst, ∫⁻ y, q y ∂(κ₀ x) = q x) :
    IsDisintegratedIFS B (doobIFSMeasure B p κ₀ q hq_meas) p
      (doobFiberKernel B κ₀ q hq_meas) := by
  let κ := doobKernel B κ₀ q hq_meas
  let η : Kernel B.X B.MPathSpace := (trajPathKernel B κ).comapRight B.measurableEmbedding_val
  let μFiber := doobFiberKernel B κ₀ q hq_meas
  refine ⟨fun A hA => doobIFSMeasure_apply B p κ₀ q hq_meas hA,
    doobFiberKernel_fiber_support B κ₀ q hq_meas, fun A hA => ?_⟩
  have hp_ae_E : ∀ᵐ x₀ ∂p.fst, κ₀ x₀ {x₁ | (x₀, x₁) ∉ B.E} = 0 := by
    filter_upwards [(Measure.ae_compProd_iff B.measurableSet_E).1
      (by rw [hκ₀, ae_iff]; simpa [Set.compl_def] using hpE)] with x₀ hx₀; exact ae_iff.1 hx₀
  have h_step : ∀ᵐ x₀ ∂p.fst,
      μFiber x₀ A = ∫⁻ x₁, μFiber x₁ (B.tau (x₀, x₁) ⁻¹' A ∩ B.domEdge (x₀, x₁)) ∂(κ₀ x₀) := by
    filter_upwards [hq_ae_fin, hq_harm, hp_ae_E] with x₀ hx_top hx_harm hx₀_E
    by_cases hx_pos : q x₀ = 0
    · rw [doobFiberKernel_apply, hx_pos, zero_mul, ← lintegral_zero (μ := κ₀ x₀)]
      refine (lintegral_congr_ae ?_).symm
      filter_upwards [(lintegral_eq_zero_iff hq_meas).1 (hx_harm.trans hx_pos)] with x₁ hx₁
      rw [doobFiberKernel_apply, hx₁, Pi.zero_apply, zero_mul]
    · have hx_pos' : 0 < q x₀ := pos_iff_ne_zero.2 hx_pos
      have hA_im : MeasurableSet (Subtype.val '' A) :=
        B.measurableEmbedding_val.measurableSet_image.2 hA
      have hm_prep : Measurable (prependSeq x₀ : (ℕ → B.X) → ℕ → B.X) :=
        measurable_prependSeq.comp measurable_prodMk_left
      have hm_fn : Measurable (fun x₁ : B.X => (trajPathKernel B κ x₁).map (prependSeq x₀)) :=
        (Measure.measurable_map _ hm_prep).comp (trajPathKernel B κ).measurable
      have h_wd := lintegral_withDensity_eq_lintegral_mul (κ₀ x₀)
        (hq_meas.mul_const (q x₀)⁻¹) ((Measure.measurable_coe hA_im).comp hm_fn)
      dsimp only [Function.comp_def, Pi.mul_apply] at h_wd
      have hm_prod : Measurable fun x₁ => q x₁ * (q x₀)⁻¹ *
          ((trajPathKernel B κ x₁).map (prependSeq x₀)) (Subtype.val '' A) :=
        (hq_meas.mul_const _).mul ((Measure.measurable_coe hA_im).comp hm_fn)
      rw [doobFiberKernel_apply, Measure.comap_apply _ Subtype.val_injective
        B.measurableEmbedding_val.measurableSet_image' _ hA, trajPathKernel_prepend,
        Measure.bind_apply hA_im hm_fn.aemeasurable,
        doobKernel_apply_of_good B κ₀ q hq_meas hx_pos' hx_top hx_harm, h_wd,
        ← lintegral_const_mul (q x₀) hm_prod]
      refine lintegral_congr_ae ?_; filter_upwards [ae_iff.2 hx₀_E] with x₁ hE
      have h_eq_sets : (prependSeq x₀ ⁻¹' (Subtype.val '' A)) ∩ {f : ℕ → B.X | f 0 = x₁} =
          (Subtype.val '' (B.tau (x₀, x₁) ⁻¹' A ∩ B.domEdge (x₀, x₁))) ∩
            {f : ℕ → B.X | f 0 = x₁} := by
        ext f; simp only [mem_inter_iff, mem_preimage, mem_image, mem_ofPred_eq,
          StationaryMeasurableBratteli.mem_domEdge]
        refine ⟨fun ⟨⟨z, hzA, hzf⟩, hf0⟩ => ?_, fun ⟨⟨y, ⟨hyA, hyD⟩, hfy⟩, _⟩ =>
          ⟨⟨B.tau (x₀, x₁) y, hyA, hfy ▸ tau_val_eq_prependSeq B hE hyD⟩, hfy ▸ hyD⟩⟩
        have h_path : f ∈ B.pathSet := by
          rw [B.mem_pathSet]; intro n
          rw [show f n = z.val (n + 1) from by simpa [prependSeq] using (congrFun hzf (n + 1)).symm,
            show f (n + 1) = z.val (n + 2) from by
              simpa [prependSeq] using (congrFun hzf (n + 2)).symm]
          exact z.prop (n + 1)
        have htau : B.tau (x₀, x₁) ⟨f, h_path⟩ = z := by
          ext n; rw [tau_val_eq_prependSeq B hE ((B.mem_domEdge (x₀, x₁) ⟨f, h_path⟩).2 hf0)]
          exact (congrFun hzf n).symm
        exact ⟨⟨⟨f, h_path⟩, ⟨htau ▸ hzA, hf0⟩, rfl⟩, hf0⟩
      rw [show ((trajPathKernel B κ x₁).map (prependSeq x₀)) (Subtype.val '' A) =
          (trajPathKernel B κ x₁).comap Subtype.val
            (B.tau (x₀, x₁) ⁻¹' A ∩ B.domEdge (x₀, x₁)) by
          rw [Measure.map_apply hm_prep hA_im, Measure.comap_apply _ Subtype.val_injective
            B.measurableEmbedding_val.measurableSet_image' _
            ((B.measurable_tau (x₀, x₁) hA).inter (B.measurableSet_domEdge (x₀, x₁)))]
          exact measure_eq_of_inter_support _
            (by rw [Set.compl_def]; exact trajPathKernel_coord0_compl B κ x₁) h_eq_sets,
        doobFiberKernel_apply, show q x₀ * (q x₁ * (q x₀)⁻¹ *
          (trajPathKernel B κ x₁).comap Subtype.val _) = (q x₀ * (q x₀)⁻¹) *
          (q x₁ * (trajPathKernel B κ x₁).comap Subtype.val _) by ring,
        ENNReal.mul_inv_cancel hx_pos'.ne' hx_top.ne, one_mul]
  have hm_int : Measurable fun e : B.X × B.X => μFiber e.2 (B.tau e ⁻¹' A ∩ B.domEdge e) :=
    (hq_meas.comp measurable_snd).mul
      (Kernel.measurable_kernel_prodMk_left (κ := η.comap Prod.snd measurable_snd)
        ((B.measurable_tau_uncurry hA).inter B.measurableSet_mem_domEdge_prod))
  have h_cp := Measure.lintegral_compProd (μ := p.fst) (κ := κ₀) hm_int
  rw [hκ₀] at h_cp; rw [doobIFSMeasure_apply B p κ₀ q hq_meas hA, lintegral_congr_ae h_step]
  exact h_cp.symm

/-- Converse of the disintegrated IFS theorem using a Markov kernel `κ₀` supported on `B.E` and
any finite-valued measurable `κ₀`-harmonic `q : B.X → ℝ≥0∞` (`∀ x, q x < ⊤`). -/
theorem exists_isDisintegratedIFS_of_kernel (B : StationaryMeasurableBratteli)
    (p : Measure (B.X × B.X)) [IsProbabilityMeasure p] (hpE : p B.Eᶜ = 0)
    (κ₀ : Kernel B.X B.X) [IsMarkovKernel κ₀] (hκ₀ : p.fst ⊗ₘ κ₀ = p)
    (hκ₀E : ∀ x : B.X, κ₀ x {y | (x, y) ∉ B.E} = 0)
    (q : B.X → ℝ≥0∞) (hq_meas : Measurable q) (hq_fin : ∀ x : B.X, q x < ⊤)
    (hq_harm : ∀ᵐ x ∂p.fst, ∫⁻ y, q y ∂(κ₀ x) = q x) :
    let μFiber := doobFiberKernel B κ₀ q hq_meas; let μ := doobIFSMeasure B p κ₀ q hq_meas
    SigmaFinite μ ∧ IsDisintegratedIFS B μ p μFiber ∧ (∀ x : B.X, μFiber x (B.fiber x) = q x) ∧
      (∀ C₀ C₁ : Set B.X, MeasurableSet C₀ → MeasurableSet C₁ →
        μ (B.measurableCylinder 1 ![C₀, C₁]) =
          ∫⁻ x₀ in C₀, ∫⁻ x₁ in C₁, q x₁ ∂(κ₀ x₀) ∂p.fst) := by
  intro μFiber μ
  have hIFS := doobIFS_core B p hpE κ₀ hκ₀ q hq_meas (ae_of_all _ hq_fin) hq_harm
  have h_mass : ∀ x : B.X, μFiber x (B.fiber x) = q x := fun x =>
    doobFiberKernel_fiber_eq_of_pathSet B κ₀ q hq_meas (trajPathKernel_pathSet_compl_of_inv B _
      Set.univ (fun y _ => doobKernel_ac B κ₀ q hq_meas y (hκ₀E y)) (fun y _ => by simp) x trivial)
  refine ⟨sigmaFinite_doobIFSMeasure B p κ₀ q hq_meas hq_fin, hIFS, h_mass,
    fun C₀ C₁ hC₀ hC₁ => ?_⟩
  let A : Set B.MPathSpace := B.measurableCylinder 1 ![C₀, C₁]
  have h_ae : ∀ᵐ e ∂p, (μFiber e.2) (B.tau e ⁻¹' A ∩ B.domEdge e) =
      (C₀ ×ˢ C₁).indicator (fun e : B.X × B.X => q e.2) e := by
    filter_upwards [ae_iff.2 (by simpa [Set.compl_def] using hpE)] with e he
    rw [tau_preimage_cyl2_inter B he C₀ C₁]
    by_cases he12 : e ∈ C₀ ×ˢ C₁
    · simp [he12, B.domEdge_eq_fiber, h_mass]
    · simp [he12]
  have h_cp := Measure.setLIntegral_compProd (μ := p.fst) (κ := κ₀)
    (f := fun e : B.X × B.X => q e.2) (hq_meas.comp measurable_snd) hC₀ hC₁
  rw [hκ₀] at h_cp
  rw [hIFS.ifs_eq A (B.measurableSet_measurableCylinder 1 fun i => by fin_cases i <;> assumption),
    lintegral_congr_ae h_ae, lintegral_indicator (hC₀.prod hC₁), h_cp]

/-- Converse of the disintegrated IFS theorem using `p.condKernel` when `p.snd ≪ p.fst`, valid
for every finite-valued measurable `p.condKernel`-harmonic `q : B.X → ℝ≥0∞` (`∀ x, q x < ⊤`). -/
theorem exists_isDisintegratedIFS (B : StationaryMeasurableBratteli)
    (p : Measure (B.X × B.X)) [IsProbabilityMeasure p] (hpE : p B.Eᶜ = 0) (hp_ac : p.snd ≪ p.fst)
    (q : B.X → ℝ≥0∞) (hq_meas : Measurable q) (hq_fin : ∀ x : B.X, q x < ⊤)
    (hq_harm : ∀ᵐ x ∂p.fst, ∫⁻ y, q y ∂(p.condKernel x) = q x) :
    let μFiber := doobFiberKernel B p.condKernel q hq_meas
    let μ := doobIFSMeasure B p p.condKernel q hq_meas
    SigmaFinite μ ∧ IsDisintegratedIFS B μ p μFiber ∧ (∀ᵐ x ∂p.fst, μFiber x (B.fiber x) = q x) ∧
      (∀ C₀ C₁ : Set B.X, MeasurableSet C₀ → MeasurableSet C₁ →
        μ (B.measurableCylinder 1 ![C₀, C₁]) =
          ∫⁻ x₀ in C₀, ∫⁻ x₁ in C₁, q x₁ ∂(p.condKernel x₀) ∂p.fst) := by
  intro μFiber μ
  have hIFS := doobIFS_core B p hpE p.condKernel (p.disintegrate p.condKernel) q hq_meas
    (ae_of_all _ hq_fin) hq_harm
  have h_mass_fst : ∀ᵐ x ∂p.fst, μFiber x (B.fiber x) = q x := by
    filter_upwards [trajPathKernel_pathSet_compl_of_ac B p hpE hp_ac _
      (doobKernel_ac B p.condKernel q hq_meas)] with x hx
    exact doobFiberKernel_fiber_eq_of_pathSet B p.condKernel q hq_meas hx
  refine ⟨sigmaFinite_doobIFSMeasure B p p.condKernel q hq_meas hq_fin, hIFS, h_mass_fst,
    fun C₀ C₁ hC₀ hC₁ => ?_⟩
  rw [isDisintegratedIFS_cyl2 B μ p hpE μFiber hIFS hC₀ hC₁]
  have h_ae_p : ∀ᵐ e ∂p, μFiber e.2 (B.fiber e.2) = q e.2 := by
    rw [ae_iff, show {e : B.X × B.X | ¬ μFiber e.2 (B.fiber e.2) = q e.2} =
        Prod.snd ⁻¹' {y | μFiber y (B.fiber y) = q y}ᶜ from rfl,
      ← Measure.map_apply measurable_snd
        ((measurableSet_eq_fun (measurable_fiberMass B μFiber hIFS.fiber_support) hq_meas).compl)]
    exact ae_iff.1 (hp_ac h_mass_fst)
  rw [← p.disintegrate p.condKernel] at h_ae_p; refine setLIntegral_congr_fun_ae hC₀ ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd h_ae_p] with x₀ hx₀ _
  exact setLIntegral_congr_fun_ae hC₁ (by filter_upwards [hx₀] with x₁ hx₁ _; exact hx₁)

/-- Total mass identity `μ(univ) = ∫⁻ x, q x ∂p.fst` for `doobIFSMeasure` when `p.snd ≪ p.fst`. -/
theorem doobIFSMeasure_univ_eq (B : StationaryMeasurableBratteli)
    (p : Measure (B.X × B.X)) [IsProbabilityMeasure p] (hpE : p B.Eᶜ = 0)
    (hp_ac : p.snd ≪ p.fst) (q : B.X → ℝ≥0∞) (hq_meas : Measurable q) :
    doobIFSMeasure B p p.condKernel q hq_meas Set.univ = ∫⁻ x, q x ∂p.fst := by
  rw [doobIFSMeasure_apply B p p.condKernel q hq_meas MeasurableSet.univ]
  refine lintegral_congr_ae ?_
  filter_upwards [trajPathKernel_pathSet_compl_of_ac B p hpE hp_ac _
    (doobKernel_ac B p.condKernel q hq_meas)] with x hx
  rw [← fiber_eq_univ_of_support B _ x (doobFiberKernel_fiber_support B p.condKernel q hq_meas x)]
  exact doobFiberKernel_fiber_eq_of_pathSet B p.condKernel q hq_meas hx

/-- When `p.snd ≪ p.fst`, `doobIFSMeasure` is finite iff `∫⁻ x, q x ∂p.fst < ⊤`. -/
theorem isFiniteMeasure_doobIFSMeasure_iff (B : StationaryMeasurableBratteli)
    (p : Measure (B.X × B.X)) [IsProbabilityMeasure p] (hpE : p B.Eᶜ = 0)
    (hp_ac : p.snd ≪ p.fst) (q : B.X → ℝ≥0∞) (hq_meas : Measurable q) :
    IsFiniteMeasure (doobIFSMeasure B p p.condKernel q hq_meas) ↔ ∫⁻ x, q x ∂p.fst < ⊤ := by
  rw [isFiniteMeasure_iff, doobIFSMeasure_univ_eq B p hpE hp_ac q hq_meas]

/-- When `p.snd ≪ p.fst`, `doobIFSMeasure` is a probability measure iff `∫⁻ x, q x ∂p.fst = 1`. -/
theorem isProbabilityMeasure_doobIFSMeasure_iff (B : StationaryMeasurableBratteli)
    (p : Measure (B.X × B.X)) [IsProbabilityMeasure p] (hpE : p B.Eᶜ = 0)
    (hp_ac : p.snd ≪ p.fst) (q : B.X → ℝ≥0∞) (hq_meas : Measurable q) :
    IsProbabilityMeasure (doobIFSMeasure B p p.condKernel q hq_meas) ↔ ∫⁻ x, q x ∂p.fst = 1 := by
  rw [isProbabilityMeasure_iff, doobIFSMeasure_univ_eq B p hpE hp_ac q hq_meas]

private lemma isDisintegratedIFS_shift_step (B : StationaryMeasurableBratteli)
    (ν : Measure B.MPathSpace) (p : Measure (B.X × B.X)) [IsFiniteMeasure p] (hpE : p B.Eᶜ = 0)
    (η : Kernel B.X B.MPathSpace) (hIFS : IsDisintegratedIFS B ν p η)
    {A' : Set B.MPathSpace} (hA' : MeasurableSet A') :
    ∀ᵐ x₀ ∂p.fst, η x₀ (B.shift ⁻¹' A') = ∫⁻ x₁, η x₁ A' ∂(p.condKernel x₀) := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (η.measurable_coe (B.measurable_shift hA'))
    ((η.measurable_coe hA').lintegral_kernel) fun B₀ hB₀ _ => ?_
  let A : Set B.MPathSpace := {z | z.val 0 ∈ B₀ ∧ B.shift z ∈ A'}
  have hA : MeasurableSet A := ((B.measurable_eval 0) hB₀).inter (B.measurable_shift hA')
  have h_lhs : ν A = ∫⁻ x₀ in B₀, η x₀ (B.shift ⁻¹' A') ∂p.fst := by
    rw [hIFS.disint A hA, ← lintegral_indicator hB₀]; refine lintegral_congr fun x₀ => ?_
    by_cases hx₀ : x₀ ∈ B₀
    · rw [Set.indicator_of_mem hx₀]; refine measure_eq_of_inter_support (η x₀)
        (hIFS.fiber_support x₀) ?_
      ext z; simp only [A, mem_inter_iff, mem_ofPred_eq, B.mem_fiber, mem_preimage]
      exact ⟨fun ⟨⟨_, hS⟩, h0⟩ => ⟨hS, h0⟩, fun ⟨hS, h0⟩ => ⟨⟨by rwa [h0], hS⟩, h0⟩⟩
    · rw [Set.indicator_of_notMem hx₀]
      have hsub : A ⊆ (B.fiber x₀)ᶜ :=
        fun z (hz : z.val 0 ∈ B₀ ∧ B.shift z ∈ A') (h0 : z.val 0 = x₀) => hx₀ (h0 ▸ hz.1)
      exact le_antisymm ((measure_mono hsub).trans (hIFS.fiber_support x₀).le) bot_le
  have h_rhs : ν A = ∫⁻ x₀ in B₀, ∫⁻ x₁, η x₁ A' ∂(p.condKernel x₀) ∂p.fst := by
    rw [hIFS.ifs_eq A hA]
    have h_ae : ∀ᵐ e ∂p, (η e.2) (B.tau e ⁻¹' A ∩ B.domEdge e) =
        (B₀ ×ˢ Set.univ).indicator (fun e : B.X × B.X => η e.2 A') e := by
      filter_upwards [ae_iff.2 (by simpa [Set.compl_def] using hpE)] with e he
      by_cases he1 : e.1 ∈ B₀
      · rw [Set.indicator_of_mem (Set.mk_mem_prod he1 (Set.mem_univ _)),
          show B.tau e ⁻¹' A ∩ B.domEdge e = A' ∩ B.domEdge e by
            ext z; simp only [A, mem_inter_iff, mem_preimage, mem_ofPred_eq]
            exact ⟨fun ⟨⟨_, hS⟩, hD⟩ => ⟨by rwa [B.shift_tau he hD] at hS, hD⟩,
              fun ⟨hA', hD⟩ => ⟨⟨by simpa [B.tau_val_zero he hD] using he1,
                by rwa [B.shift_tau he hD]⟩, hD⟩⟩, B.domEdge_eq_fiber]
        exact measure_inter_support_eq (η e.2) (hIFS.fiber_support e.2)
      · rw [Set.indicator_of_notMem fun (h : e ∈ B₀ ×ˢ Set.univ) => he1 h.1,
          show B.tau e ⁻¹' A ∩ B.domEdge e = ∅ by
            ext z; simp only [A, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false,
              iff_false]
            rintro ⟨⟨hz0, _⟩, hD⟩; exact he1 (by simpa [B.tau_val_zero he hD] using hz0),
          measure_empty]
    rw [lintegral_congr_ae h_ae, lintegral_indicator (hB₀.prod MeasurableSet.univ),
      ← Measure.setLIntegral_condKernel_univ_right (f := fun e : B.X × B.X => η e.2 A')
        ((η.measurable_coe hA').comp measurable_snd) hB₀]
  exact h_lhs.symm.trans h_rhs

/-- Uniqueness in the disintegrated IFS theorem: when `p.snd ≪ p.fst` and
`∀ᵐ x ∂p.fst, μFiber x (B.fiber x) < ⊤`, equal `p.fst`-a.e. fiber masses imply `μ = μ'` and
`μFiber =ᵐ[p.fst] μFiber'`. -/
theorem isDisintegratedIFS_unique (B : StationaryMeasurableBratteli)
    (p : Measure (B.X × B.X)) [IsProbabilityMeasure p] (hpE : p B.Eᶜ = 0) (hp_ac : p.snd ≪ p.fst)
    {μ μ' : Measure B.MPathSpace} {μFiber μFiber' : Kernel B.X B.MPathSpace}
    (hIFS : IsDisintegratedIFS B μ p μFiber) (hIFS' : IsDisintegratedIFS B μ' p μFiber')
    (hq_lt_top : ∀ᵐ x ∂p.fst, μFiber x (B.fiber x) < ⊤)
    (hq_eq : ∀ᵐ x ∂p.fst, μFiber x (B.fiber x) = μFiber' x (B.fiber x)) :
    μ = μ' ∧ μFiber =ᵐ[p.fst] μFiber' := by
  have h_cyl_fiber : ∀ (N : ℕ) (C : Fin (N + 1) → Set B.X), (∀ i, MeasurableSet (C i)) →
      ∀ᵐ x ∂p.fst, μFiber x (B.measurableCylinder N C) = μFiber' x (B.measurableCylinder N C) := by
    intro N; induction N with
    | zero =>
      intro C _; rw [show B.measurableCylinder 0 C = {z : B.MPathSpace | z.val 0 ∈ C 0} by
        ext z; simp [Fin.forall_fin_one]]
      filter_upwards [hq_eq] with x hx
      rw [fiber_eval_coord0 B (μFiber x) x (hIFS.fiber_support x) (C 0),
        fiber_eval_coord0 B (μFiber' x) x (hIFS'.fiber_support x) (C 0), hx]
    | succ M ih =>
      intro C hC; let C' : Fin (M + 1) → Set B.X := fun i => C i.succ
      let A' : Set B.MPathSpace := B.measurableCylinder M C'
      have hA' : MeasurableSet A' := B.measurableSet_measurableCylinder M fun i => hC i.succ
      let S : Set B.X := {y | ¬ μFiber y A' = μFiber' y A'}
      have hS_meas : MeasurableSet S :=
        (measurableSet_eq_fun (μFiber.measurable_coe hA') (μFiber'.measurable_coe hA')).compl
      have hS_snd : p.snd S = 0 := hp_ac (ae_iff.1 (ih C' fun i => hC i.succ))
      rw [Measure.snd, Measure.map_apply measurable_snd hS_meas,
        show Prod.snd ⁻¹' S = Set.univ ×ˢ S by ext; simp,
        ← Measure.setLIntegral_condKernel_eq_measure_prod MeasurableSet.univ hS_meas,
        Measure.restrict_univ] at hS_snd
      have h_shift_eq : ∀ᵐ x₀ ∂p.fst,
          μFiber x₀ (B.shift ⁻¹' A') = μFiber' x₀ (B.shift ⁻¹' A') := by
        filter_upwards [isDisintegratedIFS_shift_step B μ p hpE μFiber hIFS hA',
          isDisintegratedIFS_shift_step B μ' p hpE μFiber' hIFS' hA',
          (lintegral_eq_zero_iff (Kernel.measurable_coe p.condKernel hS_meas)).1 hS_snd]
          with x₀ hx1 hx2 hxS
        rw [hx1, hx2]; exact lintegral_congr_ae (ae_iff.2 (show p.condKernel x₀ S = 0 from hxS))
      filter_upwards [h_shift_eq] with x₀ hx₀
      have h_cyl_split : ∀ (η : Measure B.MPathSpace), η (B.fiber x₀)ᶜ = 0 →
          η (B.measurableCylinder (M + 1) C) =
            @ite _ (x₀ ∈ C 0) (Classical.propDecidable _) (η (B.shift ⁻¹' A')) 0 := by
        classical
        intro η hsupp; rw [show B.measurableCylinder (M + 1) C =
            {z : B.MPathSpace | z.val 0 ∈ C 0} ∩ B.shift ⁻¹' A' by
          ext z; simp only [B.mem_measurableCylinder, Fin.forall_fin_succ, Fin.val_zero,
            Fin.val_succ, mem_inter_iff, mem_ofPred_eq, mem_preimage, A', C', B.shift_val]]
        by_cases hx0 : x₀ ∈ C 0
        · rw [ite_eq_left_iff.mpr fun hc => absurd hx0 hc]
          refine measure_eq_of_inter_support η hsupp ?_
          ext z; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, B.mem_fiber]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ => ⟨⟨h3 ▸ hx0, h2⟩, h3⟩⟩
        · rw [ite_eq_right_iff.mpr fun hc => absurd hc hx0]
          have hsub : {z : B.MPathSpace | z.val 0 ∈ C 0} ∩ B.shift ⁻¹' A' ⊆ (B.fiber x₀)ᶜ :=
            fun z hz (h0 : z.val 0 = x₀) => hx0 (h0 ▸ hz.1)
          exact le_antisymm ((measure_mono hsub).trans hsupp.le) bot_le
      rw [h_cyl_split (μFiber x₀) (hIFS.fiber_support x₀),
        h_cyl_split (μFiber' x₀) (hIFS'.fiber_support x₀), hx₀]
  obtain ⟨hm_span, hcov_span, hfin_span⟩ :=
    fiberSpanSet_props B p μ μFiber hIFS.disint hIFS.fiber_support hq_lt_top
  have hμ_eq : μ = μ' := B.measure_eq_of_cylinders_of_spanning (fiberSpanSet B μFiber) hm_span
    hcov_span hfin_span fun N C hC => by
      rw [hIFS.disint _ (B.measurableSet_measurableCylinder N hC),
        hIFS'.disint _ (B.measurableSet_measurableCylinder N hC)]
      exact lintegral_congr_ae (h_cyl_fiber N C hC)
  have _ : SigmaFinite μ := isDisintegratedIFS_sigmaFinite B μ p μFiber hIFS hq_lt_top
  refine ⟨hμ_eq, ?_⟩
  let π : B.MPathSpace → B.X := fun z => z.val 0; have hπ : Measurable π := B.measurable_eval 0
  have hπ_ac : μ.map π ≪ p.fst := fun s hs_null => by
    obtain ⟨t, ht_sub, ht_meas, ht_null⟩ := exists_measurable_superset_of_null hs_null
    have hpre_null : μ (π ⁻¹' t) = 0 := by
      rw [hIFS.disint _ (hπ ht_meas)]
      have ht_ae : ∀ᵐ x ∂p.fst, x ∉ t := by rw [ae_iff]; convert ht_null using 2; ext; simp
      rw [lintegral_congr_ae (by
        filter_upwards [ht_ae] with x hx
        rw [show π ⁻¹' t = {z : B.MPathSpace | z.val 0 ∈ t} from rfl,
          fiber_eval_coord0 B (μFiber x) x (hIFS.fiber_support x) t, Set.indicator_of_notMem hx]),
        lintegral_zero]
    rw [← Measure.map_apply hπ ht_meas] at hpre_null
    exact le_antisymm ((measure_mono ht_sub).trans_eq hpre_null) bot_le
  exact (simmonsDisintegration_unique hπ μ p.fst hπ_ac μFiber
    (ae_of_all p.fst fun x => hIFS.fiber_support x) hIFS.disint).trans
    (simmonsDisintegration_unique hπ μ p.fst hπ_ac μFiber'
      (ae_of_all p.fst fun x => hIFS'.fiber_support x)
      (fun A hA => hμ_eq ▸ hIFS'.disint A hA)).symm

/-- Shift-invariance characterization for disintegrated IFS measures with `p.fst`-a.e. finite
fiber masses: `μ.map B.shift = μ` iff `p.snd.withDensity q = p.fst.withDensity q` on Borel sets. -/
theorem isDisintegratedIFS_shift_invariant_iff (B : StationaryMeasurableBratteli)
    (μ : Measure B.MPathSpace) (p : Measure (B.X × B.X)) [IsProbabilityMeasure p]
    (hpE : p B.Eᶜ = 0) (μFiber : Kernel B.X B.MPathSpace) (hIFS : IsDisintegratedIFS B μ p μFiber)
    (hq_lt_top : ∀ᵐ x ∂p.fst, μFiber x (B.fiber x) < ⊤) :
    μ.map B.shift = μ ↔ ∀ C : Set B.X, MeasurableSet C →
      ∫⁻ x, ∫⁻ y in C, μFiber y (B.fiber y) ∂(p.condKernel x) ∂p.fst =
        ∫⁻ y in C, μFiber y (B.fiber y) ∂p.fst := by
  let q : B.X → ℝ≥0∞ := fun x => μFiber x (B.fiber x)
  have hq : Measurable q := measurable_fiberMass B μFiber hIFS.fiber_support
  have h_shift_eval : ∀ A : Set B.MPathSpace, MeasurableSet A →
      (μ.map B.shift) A = ∫⁻ y, μFiber y A ∂p.snd := fun A hA => by
    rw [Measure.map_apply B.measurable_shift hA, hIFS.ifs_eq _ (B.measurable_shift hA)]
    have h_ae : ∀ᵐ e ∂p,
        (μFiber e.2) (B.tau e ⁻¹' (B.shift ⁻¹' A) ∩ B.domEdge e) = μFiber e.2 A := by
      filter_upwards [ae_iff.2 (by simpa [Set.compl_def] using hpE)] with e he
      rw [B.tau_preimage_shift_inter he A, B.domEdge_eq_fiber]
      exact measure_inter_support_eq (μFiber e.2) (hIFS.fiber_support e.2)
    rw [lintegral_congr_ae h_ae, Measure.snd,
      lintegral_map (μFiber.measurable_coe hA) measurable_snd]
  have h_snd_eq : ∀ C : Set B.X, MeasurableSet C →
      ∫⁻ y in C, q y ∂p.snd = ∫⁻ x, ∫⁻ y in C, q y ∂(p.condKernel x) ∂p.fst := fun C hC => by
    rw [Measure.snd, setLIntegral_map hC hq measurable_snd,
      show Prod.snd ⁻¹' C = Set.univ ×ˢ C by ext; simp,
      ← Measure.setLIntegral_condKernel (f := fun e : B.X × B.X => q e.2)
        (hq.comp measurable_snd) MeasurableSet.univ hC, Measure.restrict_univ]
  refine ⟨fun h_inv C hC => ?_, fun hC_eq => ?_⟩
  · let A : Set B.MPathSpace := {z | z.val 0 ∈ C}
    have hA : MeasurableSet A := (B.measurable_eval 0) hC
    have h1 : (μ.map B.shift) A = ∫⁻ y in C, q y ∂p.snd := by
      rw [h_shift_eval A hA, ← lintegral_indicator hC]
      exact lintegral_congr fun y => fiber_eval_coord0 B (μFiber y) y (hIFS.fiber_support y) C
    have h2 : μ A = ∫⁻ y in C, q y ∂p.fst := by
      rw [hIFS.disint A hA, ← lintegral_indicator hC]
      exact lintegral_congr fun y => fiber_eval_coord0 B (μFiber y) y (hIFS.fiber_support y) C
    rw [← h_snd_eq C hC, ← h1, ← h2, h_inv]
  · have h_wd : p.snd.withDensity q = p.fst.withDensity q := by
      ext C hC; rw [withDensity_apply _ hC, withDensity_apply _ hC, h_snd_eq C hC, hC_eq C hC]
    let T : Set B.X := {x | q x = ⊤}; have hT : MeasurableSet T := hq (measurableSet_singleton ⊤)
    have hp_fst_T : p.fst T = 0 := by simpa [T, q, not_lt, top_le_iff] using ae_iff.1 hq_lt_top
    have hp_snd_T : p.snd T = 0 := by
      have h0 : (p.snd.withDensity q) T = 0 := by
        rw [h_wd, withDensity_apply _ hT, setLIntegral_measure_zero T _ hp_fst_T]
      rw [withDensity_apply _ hT, show ∫⁻ x in T, q x ∂p.snd = ⊤ * p.snd T by
        rw [← setLIntegral_const T ⊤]; exact setLIntegral_congr_fun hT fun x hx => hx,
        mul_eq_zero] at h0
      exact h0.resolve_left ENNReal.top_ne_zero
    ext A hA; rw [h_shift_eval A hA, hIFS.disint A hA]; classical
    let f : B.X → ℝ≥0∞ := fun x => if 0 < q x ∧ q x < ⊤ then μFiber x A / q x else 0
    have hf : Measurable f := Measurable.ite
      ((measurableSet_lt measurable_const hq).inter (measurableSet_lt hq measurable_const))
      ((μFiber.measurable_coe hA).div hq) measurable_const
    have h_fac : ∀ x ∉ T, μFiber x A = (q * f) x := fun x hx => by
      have hx_lt : q x < ⊤ := lt_top_iff_ne_top.2 hx
      by_cases hq0 : q x = 0
      · have h_le : μFiber x A ≤ 0 := (measure_mono (Set.subset_univ _)).trans_eq
          ((fiber_eq_univ_of_support B (μFiber x) x (hIFS.fiber_support x)).symm.trans hq0)
        dsimp only [Pi.mul_apply]; rw [hq0, zero_mul]; exact le_antisymm h_le bot_le
      · dsimp only [Pi.mul_apply, f]
        rw [ite_eq_left_iff.mpr fun hc => absurd ⟨pos_iff_ne_zero.2 hq0, hx_lt⟩ hc]
        exact (ENNReal.mul_div_cancel hq0 hx_lt.ne).symm
    have h_nT_snd : ∀ᵐ x ∂p.snd, x ∉ T := by rw [ae_iff]; convert hp_snd_T using 2; ext; simp
    have h_nT_fst : ∀ᵐ x ∂p.fst, x ∉ T := by rw [ae_iff]; convert hp_fst_T using 2; ext; simp
    rw [lintegral_congr_ae (h_nT_snd.mono h_fac), lintegral_congr_ae (h_nT_fst.mono h_fac),
      ← lintegral_withDensity_eq_lintegral_mul _ hq hf,
      ← lintegral_withDensity_eq_lintegral_mul _ hq hf, h_wd]

/-- Shift invariance when fiber masses equal `1` everywhere: `μ.map B.shift = μ ↔ p.snd = p.fst`. -/
theorem isDisintegratedIFS_shift_invariant_iff_one (B : StationaryMeasurableBratteli)
    (μ : Measure B.MPathSpace) (p : Measure (B.X × B.X)) [IsProbabilityMeasure p]
    (hpE : p B.Eᶜ = 0) (μFiber : Kernel B.X B.MPathSpace) (hIFS : IsDisintegratedIFS B μ p μFiber)
    (hq1 : ∀ x : B.X, μFiber x (B.fiber x) = 1) : μ.map B.shift = μ ↔ p.snd = p.fst := by
  rw [isDisintegratedIFS_shift_invariant_iff B μ p hpE μFiber hIFS
    (ae_of_all _ fun x => by simp [hq1 x])]
  simp_rw [hq1, setLIntegral_one]
  have h_eq_snd : ∀ C : Set B.X, MeasurableSet C →
      ∫⁻ x, (p.condKernel x) C ∂p.fst = p.snd C := fun C hC => by
    have h1 := Measure.setLIntegral_condKernel_eq_measure_prod (ρ := p) MeasurableSet.univ hC
    rw [Measure.restrict_univ] at h1; rw [h1, Measure.snd, Measure.map_apply measurable_snd hC]
    congr 1; ext; simp
  refine ⟨fun hC_all => ?_, fun hp C hC => by rw [h_eq_snd C hC, hp]⟩
  ext C hC; rw [← hC_all C hC, h_eq_snd C hC]

/-- Concrete continuous witness on `[0, 1]`: shift-invariant probability disintegrated IFS
solution for `unitIntervalProdLebesgue` with unit fiber masses and product Lebesgue cylinder law. -/
theorem unitInterval_exists_shift_invariant_disintegratedIFS :
    ∃ (μ : Measure unitIntervalBD.MPathSpace)
      (μFiber : Kernel unitIntervalBD.X unitIntervalBD.MPathSpace),
      IsProbabilityMeasure μ ∧
        IsDisintegratedIFS unitIntervalBD μ unitIntervalProdLebesgue μFiber ∧
        (∀ x : unitIntervalBD.X, μFiber x (unitIntervalBD.fiber x) = 1) ∧
        μ.map unitIntervalBD.shift = μ ∧
        (∀ C₀ C₁ : Set unitIntervalBD.X, MeasurableSet C₀ → MeasurableSet C₁ →
          μ (unitIntervalBD.measurableCylinder 1 ![C₀, C₁]) =
            (volume : Measure I) C₀ * (volume : Measure I) C₁) := by
  let p := unitIntervalProdLebesgue; let q : unitIntervalBD.X → ℝ≥0∞ := fun _ => 1
  have hpE : p unitIntervalBD.Eᶜ = 0 := by simp
  obtain ⟨_, hIFS, hmass, hcyl⟩ := exists_isDisintegratedIFS_of_kernel unitIntervalBD p hpE
    p.condKernel (p.disintegrate p.condKernel) (fun x => by simp) q measurable_const
    (fun _ => ENNReal.one_lt_top) (ae_of_all _ fun _ => by simp [q])
  let μFiber := doobFiberKernel unitIntervalBD p.condKernel q measurable_const
  let μ := doobIFSMeasure unitIntervalBD p p.condKernel q measurable_const
  have hprob : IsProbabilityMeasure μ :=
    (isProbabilityMeasure_doobIFSMeasure_iff unitIntervalBD p hpE
      (by rw [unitIntervalProdLebesgue_snd, unitIntervalProdLebesgue_fst]) q measurable_const).2
      (by simp [q])
  refine ⟨μ, μFiber, hprob, hIFS, hmass, ?_, fun C₀ C₁ hC₀ hC₁ => ?_⟩
  · rw [isDisintegratedIFS_shift_invariant_iff_one unitIntervalBD μ p hpE μFiber hIFS hmass,
      unitIntervalProdLebesgue_snd, unitIntervalProdLebesgue_fst]
  · rw [hcyl C₀ C₁ hC₀ hC₁, Measure.setLIntegral_condKernel (ρ := p)
      (f := fun _ => (1 : ℝ≥0∞)) measurable_const hC₀ hC₁, setLIntegral_one,
      show p = (volume : Measure I).prod (volume : Measure I) from rfl, Measure.prod_prod]

end Papers.arxiv_2210_14059
