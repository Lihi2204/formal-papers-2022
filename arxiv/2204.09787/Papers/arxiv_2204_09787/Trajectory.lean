module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v2), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09787.Operators

import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Trajectory-to-History Disintegration and Conditional Densities

This module formalizes trajectory truncation, the observation-to-full-history map,
trajectory-to-history disintegration, conditional density measurability and integrability, and
uniform domination of transition densities under Assumption 2.1 for `arXiv:2204.09787v2`.

## Main declarations

* `Papers.arxiv_2204_09787.obsToFullHist`, `Papers.arxiv_2204_09787.obsRefMeasure`,
  `Papers.arxiv_2204_09787.trajTrunc`: observation-to-history reconstruction, reference product
  measure on observation histories, and trajectory prefix truncation.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.measurePreserving_trajTrunc`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.traj_trunc_integral`: measure-preserving truncation and
  invariance of prefix trajectory expectations.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.traj_disintegration_lintegral`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.traj_disintegration`: trajectory-to-history
  disintegration.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.condStateGivenSigma_integral_one`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.condObsGivenSigma_integral_one`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.sigmaStateJoint_emit_eq`: conditional density
  normalization and emission factorization.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.transDensity_le_sum_ψ`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.integrable_prefixJointDensity_mul_trans_of_A1`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.bridge_property_ae`:
  uniform transition density bound, product integrability, and almost-every-history Bridge
  Property under Assumption 2.1.

## Source correspondence

* `body.tex` §2–§3.1 and `appendix.tex` §C.1, §F.4.

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2204_09787

/-! ### History Measurability and Trajectory-to-History Maps -/

section Disintegration

/-- A nonnegative `AEStronglyMeasurable` function whose `ENNReal.ofReal` lintegral is finite is
`Integrable`. -/
lemma integrable_of_lintegral_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : AEStronglyMeasurable f μ) (hnn : ∀ x, 0 ≤ f x)
    (hlt : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ∞) : Integrable f μ :=
  ⟨hm, by simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (hnn _)] using hlt⟩

/-- Scaling a normalized nonnegative lintegral by a nonnegative constant `c` equals
`ENNReal.ofReal c`. -/
lemma lintegral_ofReal_mul_eq_of_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℝ} {f : α → ℝ} (hc : 0 ≤ c) (hf : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1) :
    ∫⁻ x, ENNReal.ofReal (c * f x) ∂μ = ENNReal.ofReal c := by
  simp_rw [ENNReal.ofReal_mul hc]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hf, mul_one]

private lemma integrable_mul_prob_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α → ℝ} {k : β × α → ℝ} (hf : Integrable f μ) (hk_m : Measurable k)
    (hk_nn : ∀ b a, 0 ≤ k (b, a)) (hk_int : ∀ a, ∫ b, k (b, a) ∂ν = 1) :
    Integrable (fun p : α × β ↦ f p.1 * k (p.2, p.1)) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : α × β ↦ f p.1 * k (p.2, p.1)) (μ.prod ν) :=
    hf.aestronglyMeasurable.comp_fst.mul
      (hk_m.comp (measurable_snd.prodMk measurable_fst)).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨ae_of_all _ fun a ↦ by
    dsimp only; exact (integrable_of_integral_eq_one (hk_int a)).const_mul _, ?_⟩
  rw [show (fun a : α ↦ ∫ b : β, ‖f a * k (b, a)‖ ∂ν) = fun a ↦ ‖f a‖ from funext fun a ↦ by
    simp_rw [norm_mul, Real.norm_of_nonneg (hk_nn _ a)]
    rw [integral_const_mul, hk_int, mul_one]]
  exact hf.norm

/-- General measurability criterion for maps into `FullHist O A h` when `A` is finite and
has measurable singletons. -/
lemma measurable_to_fullHist {X O A : Type*} [MeasurableSpace X] [MeasurableSpace O]
    [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A] {h : ℕ}
    {φ : X → FullHist O A h}
    (hobs : Measurable fun x ↦ (φ x).obs) (hacts : Measurable fun x ↦ (φ x).acts) :
    Measurable φ := by
  classical
  let _ := Fintype.ofFinite A
  by_cases hA : IsEmpty A
  · rcases h with _ | (_ | k)
    · by_cases hX : IsEmpty X
      · exact measurable_of_empty φ
      · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hX
        rw [show φ = fun _ ↦ φ x₀ from funext fun x ↦ by ext i <;> exact Fin.elim0 i]
        exact measurable_const
    · by_cases hO : IsEmpty O
      · exact @measurable_of_empty _ _ _ _ ⟨fun x ↦ hO.elim ((φ x).obs 0)⟩ φ
      · rw [show φ = fun x ↦ fullHistSnoc (⟨Fin.elim0, Fin.elim0⟩ : PreActionHist O A 0)
            ((φ x).obs 0) from funext fun x ↦ by
          ext i
          · fin_cases i; simp only [fullHistSnoc_obs]
            exact (Fin.snoc_last (α := fun _ ↦ O) ((φ x).obs 0) Fin.elim0).symm
          · exact Fin.elim0 i]
        exact ((measurable_fullHistSnoc 0).comp (measurable_const.prodMk measurable_id)).comp
          ((measurable_pi_apply 0).comp hobs)
    · exact @measurable_of_empty _ _ _ _ ⟨fun x ↦ hA.elim ((φ x).acts ⟨0, by omega⟩)⟩ φ
  · obtain ⟨a₀⟩ := not_isEmpty_iff.mp hA
    let π₀ : DetPolicy O A := ⟨fun _ _ ↦ a₀, fun _ ↦ measurable_const⟩
    let ov : (Fin (h - 1) → A) → ℕ → Option A := fun acts₀ k ↦
      if hk : 1 ≤ k ∧ k - 1 < h - 1 then some (acts₀ ⟨k - 1, hk.2⟩) else none
    intro s hs
    have hpre : φ ⁻¹' s = ⋃ acts₀ : Fin (h - 1) → A, {x | (φ x).acts = acts₀} ∩
        (fun x ↦ Traj.toFullHist (S := PUnit.{1}) π₀ (ov acts₀)
          (fun i ↦ (PUnit.unit, (φ x).obs i))) ⁻¹' s := by
      ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ ⟨(φ x).acts, rfl, ?_⟩, fun ⟨acts₀, hax, hx⟩ ↦ ?_⟩
      · rwa [show Traj.toFullHist (S := PUnit.{1}) π₀ (ov (φ x).acts)
            (fun i ↦ (PUnit.unit, (φ x).obs i)) = φ x from by
          ext i <;> simp [ov, Traj.toFullHist_obs, Traj.toFullHist_acts]]
      · rwa [show Traj.toFullHist (S := PUnit.{1}) π₀ (ov acts₀)
            (fun i ↦ (PUnit.unit, (φ x).obs i)) = φ x from by
          ext i <;> simp [ov, Traj.toFullHist_obs, Traj.toFullHist_acts, hax]] at hx
    rw [hpre]
    exact MeasurableSet.iUnion fun acts₀ ↦ MeasurableSet.inter (hacts (measurableSet_singleton _))
      (((measurable_traj_toFullHist (S := PUnit.{1}) π₀ _ h).comp
        (Measurable.of_eval fun i ↦ measurable_const.prodMk ((measurable_pi_apply i).comp hobs)))
        hs)

/-- Measurability of `PreActionHist.obs`. -/
lemma measurable_preActionHist_obs {O A : Type*} [MeasurableSpace O] [MeasurableSpace A]
    (h : ℕ) : Measurable (PreActionHist.obs (O := O) (A := A) (h := h)) := by
  by_cases hO : IsEmpty O
  · rcases h with _ | m
    · rw [show PreActionHist.obs (O := O) (A := A) (h := 0) = fun _ ↦ Fin.elim0 from
        funext fun _ ↦ funext fun i ↦ Fin.elim0 i]; exact measurable_const
    · exact @measurable_of_empty _ _ _ _ ⟨fun σ ↦ hO.elim (σ.obs 0)⟩ _
  · obtain ⟨o₀⟩ := not_isEmpty_iff.mp hO
    refine Measurable.of_eval fun i ↦ ?_
    rw [show (fun σ : PreActionHist O A h ↦ σ.obs i) = fun σ ↦ (fullHistSnoc σ o₀).obs i.castSucc
      from funext fun σ ↦ by simp [fullHistSnoc_obs]]
    exact ((measurable_pi_apply i.castSucc).comp (measurable_fullHist_obs (h + 1))).comp
      ((measurable_fullHistSnoc h).comp (measurable_id.prodMk measurable_const))

/-- Measurability of `PreActionHist.acts`. -/
lemma measurable_preActionHist_acts {O A : Type*} [MeasurableSpace O] [MeasurableSpace A]
    (h : ℕ) : Measurable (PreActionHist.acts (O := O) (A := A) (h := h)) := by
  by_cases hO : IsEmpty O
  · rcases h with _ | m
    · rw [show PreActionHist.acts (O := O) (A := A) (h := 0) = fun _ ↦ Fin.elim0 from
        funext fun _ ↦ funext fun i ↦ Fin.elim0 i]; exact measurable_const
    · exact @measurable_of_empty _ _ _ _ ⟨fun σ ↦ hO.elim (σ.obs 0)⟩ _
  · obtain ⟨o₀⟩ := not_isEmpty_iff.mp hO
    refine Measurable.of_eval fun i ↦ ?_
    rw [show (fun σ : PreActionHist O A h ↦ σ.acts i) =
        fun σ ↦ (fullHistSnoc σ o₀).acts (i.cast (by omega)) from
      funext fun σ ↦ by simp [fullHistSnoc_acts]]
    exact ((measurable_pi_apply (i.cast (by omega))).comp (measurable_fullHist_acts (h + 1))).comp
      ((measurable_fullHistSnoc h).comp (measurable_id.prodMk measurable_const))

/-- Measurability of a real-valued function parameterized by a finite measurable action map. -/
lemma measurable_act_choice {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Finite A] [MeasurableSingletonClass A] {fa : X → A} {F : A → X → ℝ}
    (ha : Measurable fa) (hF : ∀ a, Measurable (F a)) : Measurable fun x ↦ F (fa x) x := by
  classical
  let _ := Fintype.ofFinite A
  rw [show (fun x ↦ F (fa x) x) = fun x ↦ ∑ a : A, if fa x = a then F a x else 0 from
    funext fun x ↦ by simp]
  exact Finset.measurable_sum Finset.univ fun a _ ↦
    Measurable.ite (ha (measurableSet_singleton a)) (hF a) measurable_const

/-- Reconstruct the full history $\overline{\tau}_h$ generated by observation history $\tau_h$
under deterministic policy $\pi$ (matching `Traj.toFullHist π (fun _ ↦ none)` identically). -/
def obsToFullHist {O A : Type*} [MeasurableSpace O] [MeasurableSpace A]
    (π : DetPolicy O A) (h : ℕ) (τo : ObsHist O h) : FullHist O A h where
  obs := τo
  acts i := π.act (i.1 + 1) fun j : Fin (i.1 + 1) ↦ τo (Fin.castLE (by omega) j)

@[simp] lemma obsToFullHist_obs {O A : Type*} [MeasurableSpace O] [MeasurableSpace A]
    (π : DetPolicy O A) (h : ℕ) (τo : ObsHist O h) : (obsToFullHist π h τo).obs = τo := by rfl

@[simp] lemma obsToFullHist_acts {O A : Type*} [MeasurableSpace O] [MeasurableSpace A]
    (π : DetPolicy O A) (h : ℕ) (τo : ObsHist O h) (i : Fin (h - 1)) :
    (obsToFullHist π h τo).acts i =
      π.act (i.1 + 1) fun j : Fin (i.1 + 1) ↦ τo (Fin.castLE (by omega) j) := by rfl

lemma traj_toFullHist_eq_obsToFullHist {S O A : Type*} [MeasurableSpace O] [MeasurableSpace A]
    (π : DetPolicy O A) {h : ℕ} (ω : Traj S O h) :
    Traj.toFullHist π (fun _ ↦ none) ω = obsToFullHist π h ω.toObsHist := by
  ext i <;> simp [Traj.toFullHist_obs, Traj.toFullHist_acts]

lemma measurable_obsToFullHist {O A : Type*} [MeasurableSpace O] [MeasurableSpace A]
    (π : DetPolicy O A) (h : ℕ) : Measurable (obsToFullHist π h) := by
  rw [show obsToFullHist π h = fun τo ↦ Traj.toFullHist (S := PUnit.{1}) π (fun _ ↦ none)
      (fun i ↦ (PUnit.unit, τo i)) from funext fun τo ↦ by
    ext i <;> simp [Traj.toFullHist_obs, Traj.toFullHist_acts]]
  exact (measurable_traj_toFullHist (S := PUnit.{1}) π (fun _ ↦ none) h).comp
    (Measurable.of_eval fun i ↦ measurable_const.prodMk (measurable_pi_apply i))

/-- Reference $\sigma$-finite product measure on `ObsHist O h`. -/
def obsRefMeasure {O : Type*} [MeasurableSpace O] (μO : Measure O) (h : ℕ) :
    Measure (ObsHist O h) := Measure.pi fun _ : Fin h ↦ μO

lemma obsRefMeasure_def {O : Type*} [MeasurableSpace O] (μO : Measure O) (h : ℕ) :
    obsRefMeasure μO h = Measure.pi fun _ : Fin h ↦ μO := by rfl

scoped instance instSigmaFiniteObsRefMeasure {O : Type*} [MeasurableSpace O]
    (μO : Measure O) [SigmaFinite μO] (h : ℕ) : SigmaFinite (obsRefMeasure μO h) := by
  dsimp [obsRefMeasure]; infer_instance

/-- Truncate a trajectory of length `n` to its prefix of length `m ≤ n`. -/
def trajTrunc {S O : Type*} {m n : ℕ} (hmn : m ≤ n) (ω : Traj S O n) : Traj S O m :=
  fun i ↦ ω (Fin.castLE hmn i)

@[simp] lemma trajTrunc_apply {S O : Type*} {m n : ℕ} (hmn : m ≤ n)
    (ω : Traj S O n) (i : Fin m) : trajTrunc hmn ω i = ω (Fin.castLE hmn i) := by rfl

lemma measurable_trajTrunc {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]
    {m n : ℕ} (hmn : m ≤ n) : Measurable (trajTrunc (S := S) (O := O) hmn) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hmn i)

lemma obsToFullHist_snoc {O A : Type*} [MeasurableSpace O] [MeasurableSpace A]
    (π : DetPolicy O A) (m : ℕ) (τo : ObsHist O (m + 1)) (o : O) :
    obsToFullHist π (m + 2) (Fin.snoc τo o) =
      fullHistSnoc ((obsToFullHist π (m + 1) τo).snocAction (π.act (m + 1) τo)) o := by
  ext i
  · simp [fullHistSnoc_obs, FullHist.snocAction_obs]
  · simp only [obsToFullHist_acts, fullHistSnoc_acts, FullHist.snocAction_acts]
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [Fin.cast_last, Fin.snoc_last, Fin.val_last]
      congr 1; ext j; exact Fin.snoc_castSucc (α := fun _ ↦ O) o τo j
    · simp only [Fin.cast_castSucc, Fin.snoc_castSucc, Fin.val_castSucc]
      congr 1; ext j; exact Fin.snoc_castSucc (α := fun _ ↦ O) o τo (Fin.castLE (by omega) j)

lemma measurable_snoc_step {X O A : Type*} [MeasurableSpace X] [MeasurableSpace O]
    [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A] {m : ℕ}
    {fτ : X → FullHist O A (m + 1)} {fa : X → A} {fo : X → O}
    (hτ : Measurable fτ) (ha : Measurable fa) (ho : Measurable fo) :
    Measurable fun x ↦ fullHistSnoc ((fτ x).snocAction (fa x)) (fo x) :=
  measurable_to_fullHist
    (Measurable.of_eval fun j ↦ Fin.lastCases
      (by simp only [fullHistSnoc_obs, Fin.snoc_last]; exact ho)
      (fun k ↦ by
        simp only [fullHistSnoc_obs, FullHist.snocAction_obs, Fin.snoc_castSucc]
        exact (measurable_pi_apply k).comp ((measurable_fullHist_obs (m + 1)).comp hτ)) j)
    (Measurable.of_eval fun j ↦ Fin.lastCases
      (by simp only [fullHistSnoc_acts, FullHist.snocAction_acts, Fin.cast_last, Fin.snoc_last]
          exact ha)
      (fun k ↦ by
        simp only [fullHistSnoc_acts, FullHist.snocAction_acts, Fin.cast_castSucc,
          Fin.snoc_castSucc]
        exact (measurable_pi_apply _).comp ((measurable_fullHist_acts (m + 1)).comp hτ)) j)

lemma measurable_tailMirror {O A : Type*} [MeasurableSpace O] [MeasurableSpace A]
    [Finite A] [MeasurableSingletonClass A] (m : ℕ) :
    Measurable (fun p : FullHist O A (m + 1) × O ↦ tailMirror p.1 p.2) :=
  measurable_to_fullHist
    (Measurable.of_eval fun j ↦ Fin.lastCases
      (by simp only [tailMirror_obs, Fin.snoc_last]; exact measurable_snd)
      (fun k ↦ by
        simp only [tailMirror_obs, Fin.snoc_castSucc]
        exact (measurable_pi_apply k.castSucc).comp
          ((measurable_fullHist_obs (m + 1)).comp measurable_fst)) j)
    (by
      rw [show (fun p : FullHist O A (m + 1) × O ↦ (tailMirror p.1 p.2).acts) = fun p ↦ p.1.acts
        from funext fun p ↦ tailMirror_acts p.1 p.2]
      exact (measurable_fullHist_acts (m + 1)).comp measurable_fst)

/-- Recovering the prefix `FullHist O A (m + 1)` and appended action `a` from
`τ.snocAction a`. -/
lemma snocAction_proj_eq {O A : Type*} {m : ℕ} (τ : FullHist O A (m + 1)) (a : A) :
    (⟨(τ.snocAction a).obs, fun i ↦ (τ.snocAction a).acts i.castSucc⟩ : FullHist O A (m + 1)) = τ ∧
      (τ.snocAction a).acts (Fin.last m) = a :=
  ⟨by ext i <;> simp [FullHist.snocAction_obs, FullHist.snocAction_acts],
    by simp [FullHist.snocAction_acts]⟩

end Disintegration

namespace EpisodicPOMDP

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ)

/-- The `ENNReal.ofReal` lintegral of `M.emitDensity θ h · s` over `M.μO` equals `1`. -/
lemma lintegral_emit_eq_one (θ : Θ) (h : ℕ) (s : S) :
    ∫⁻ o : O, ENNReal.ofReal (M.emitDensity θ h o s) ∂M.μO = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one (M.emit_integral θ h s))
    (ae_of_all _ fun o ↦ M.emit_nonneg θ h o s), M.emit_integral, ENNReal.ofReal_one]

/-- The `ENNReal.ofReal` lintegral of `M.transDensity θ h · s a` over `M.μS` equals `1`. -/
lemma lintegral_trans_eq_one (θ : Θ) (h : ℕ) (s : S) (a : A) :
    ∫⁻ s' : S, ENNReal.ofReal (M.transDensity θ h s' s a) ∂M.μS = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_of_integral_eq_one (M.trans_integral θ h s a))
    (ae_of_all _ fun s' ↦ M.trans_nonneg θ h s' s a), M.trans_integral, ENNReal.ofReal_one]

private lemma lintegral_mul_trans_emit' (θ : Θ) (h : ℕ) (s : S) (a : A) :
    ∫⁻ p : S × O, ENNReal.ofReal (M.transDensity θ h p.1 s a * M.emitDensity θ (h + 1) p.2 p.1)
      ∂(M.μS.prod M.μO) = 1 := by
  have hm : Measurable (fun p : S × O ↦
      ENNReal.ofReal (M.transDensity θ h p.1 s a * M.emitDensity θ (h + 1) p.2 p.1)) :=
    (((M.measurable_trans θ h a).comp (measurable_fst.prodMk measurable_const)).mul
      ((M.measurable_emit θ (h + 1)).comp (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
  rw [MeasureTheory.lintegral_prod _ hm.aemeasurable]
  simp_rw [fun s' ↦ lintegral_ofReal_mul_eq_of_one (M.trans_nonneg θ h s' s a)
    (M.lintegral_emit_eq_one θ (h + 1) s')]
  exact M.lintegral_trans_eq_one θ h s a

/-- Integrating `twoStepObsDensity θ h a s o₁ o₂` over `o₂` recovers `emitDensity θ h o₁ s`. -/
lemma lintegral_twoStepObsDensity_o2 (θ : Θ) (h : ℕ) (a : A) (s : S) (o₁ : O) :
    ∫⁻ o₂ : O, ENNReal.ofReal (M.twoStepObsDensity θ h a s o₁ o₂) ∂M.μO =
      ENNReal.ofReal (M.emitDensity θ h o₁ s) := by
  have hm_t2 : Measurable (fun q : O × S ↦ M.transDensity θ h q.2 s a *
      M.emitDensity θ (h + 1) q.1 q.2) :=
    ((M.measurable_trans θ h a).comp (measurable_snd.prodMk measurable_const)).mul
      ((M.measurable_emit θ (h + 1)).comp (measurable_fst.prodMk measurable_snd))
  have hton : ∫⁻ o₂ : O, ∫⁻ s' : S, ENNReal.ofReal (M.transDensity θ h s' s a *
      M.emitDensity θ (h + 1) o₂ s') ∂M.μS ∂M.μO = 1 := by
    rw [← MeasureTheory.lintegral_prod _ hm_t2.ennreal_ofReal.aemeasurable,
      MeasureTheory.lintegral_prod_symm _ hm_t2.ennreal_ofReal.aemeasurable]
    simp_rw [fun s' ↦ lintegral_ofReal_mul_eq_of_one (M.trans_nonneg θ h s' s a)
      (M.lintegral_emit_eq_one θ (h + 1) s')]
    exact M.lintegral_trans_eq_one θ h s a
  have hae : ∀ᵐ o₂ ∂M.μO, ENNReal.ofReal (∫ s', M.transDensity θ h s' s a *
      M.emitDensity θ (h + 1) o₂ s' ∂M.μS) = ∫⁻ s' : S,
      ENNReal.ofReal (M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o₂ s') ∂M.μS := by
    filter_upwards [ae_lt_top hm_t2.ennreal_ofReal.lintegral_prod_right'
      (by rw [hton]; exact ENNReal.one_ne_top)] with o₂ ho₂
    exact ofReal_integral_eq_lintegral_ofReal (integrable_of_lintegral_lt_top
      (hm_t2.comp (measurable_const (a := o₂) |>.prodMk measurable_id)).aestronglyMeasurable
      (fun _ ↦ mul_nonneg (M.trans_nonneg _ _ _ _ _) (M.emit_nonneg _ _ _ _)) ho₂)
      (ae_of_all _ fun _ ↦ mul_nonneg (M.trans_nonneg _ _ _ _ _) (M.emit_nonneg _ _ _ _))
  simp_rw [M.twoStepObsDensity_apply, ENNReal.ofReal_mul (M.emit_nonneg θ h o₁ s)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_congr_ae hae, hton, mul_one]

/-- Two-step observation density integrates to `1` over `(o₁, o₂)` for any measurable action map. -/
lemma lintegral_twoStepObsDensity_policy [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (h : ℕ) {aTilde : O → A} (ha : Measurable aTilde) (s : S) :
    ∫⁻ p : O × O, ENNReal.ofReal (M.twoStepObsDensity θ h (aTilde p.1) s p.1 p.2)
      ∂(M.μO.prod M.μO) = 1 := by
  have hm : Measurable (fun p : O × O ↦
      ENNReal.ofReal (M.twoStepObsDensity θ h (aTilde p.1) s p.1 p.2)) :=
    (measurable_act_choice (ha.comp measurable_fst) fun a ↦
      (M.measurable_twoStepObsDensity θ h a).comp (measurable_const.prodMk measurable_id))
      |>.ennreal_ofReal
  rw [MeasureTheory.lintegral_prod _ hm.aemeasurable]
  simp_rw [M.lintegral_twoStepObsDensity_o2]; exact M.lintegral_emit_eq_one θ h s

private lemma mp_traj_snoc (m : ℕ) :
    MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ S × O) (Fin.last (m + 1))).symm
      ((M.μS.prod M.μO).prod (trajRefMeasure M.μS M.μO (m + 1)))
      (trajRefMeasure M.μS M.μO (m + 2)) := by
  rw [trajRefMeasure_def, trajRefMeasure_def]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ M.μS.prod M.μO)
    (Fin.last (m + 1))).symm

/-- Symmetric `piFinSuccAbove (Fin.last (m + 1))` preserves `M.μO.prod (obsRefMeasure M.μO (m + 1))`
onto `obsRefMeasure M.μO (m + 2)`. -/
lemma mp_obs_snoc (m : ℕ) :
    MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ O) (Fin.last (m + 1))).symm
      (M.μO.prod (obsRefMeasure M.μO (m + 1))) (obsRefMeasure M.μO (m + 2)) := by
  rw [obsRefMeasure_def, obsRefMeasure_def]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ M.μO) (Fin.last (m + 1))).symm

lemma measurePreserving_traj_init [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (ov : ℕ → Option A) (m : ℕ) :
    MeasurePreserving (Traj.init (S := S) (O := O) (h := m + 1))
      (M.trajMeasureDo θ π ov (m + 2)) (M.trajMeasureDo θ π ov (m + 1)) := by
  refine ⟨measurable_traj_init (m + 1), ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_traj_init (m + 1)) hs, M.trajMeasureDo_def, M.trajMeasureDo_def,
    withDensity_apply _ ((measurable_traj_init (m + 1)) hs), withDensity_apply _ hs]
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ S × O) (Fin.last (m + 1))).symm
  have he_init : ∀ (p : S × O) (ω : Traj S O (m + 1)), Traj.init (e (p, ω)) = ω := fun p ω ↦ by
    ext i <;> simp [Traj.init_apply, e, MeasurableEquiv.piFinSuccAbove]
  have he_last : ∀ (p : S × O) (ω : Traj S O (m + 1)), (e (p, ω)) (Fin.last (m + 1)) = p :=
    fun p ω ↦ Fin.insertNth_apply_same (α := fun _ ↦ S × O) (Fin.last (m + 1)) p ω
  rw [← lintegral_indicator ((measurable_traj_init (m + 1)) hs), ← lintegral_indicator hs,
    ← (M.mp_traj_snoc m).lintegral_comp_emb e.measurableEmbedding]
  have hm_pair : Measurable (fun q : (S × O) × Traj S O (m + 1) ↦
      (Traj.init ⁻¹' s).indicator (fun ω ↦ ENNReal.ofReal (M.trajJointDensityDo θ π ov ω)) (e q)) :=
    ((M.measurable_trajJointDensityDo θ π ov (m + 2)).ennreal_ofReal.indicator
      ((measurable_traj_init (m + 1)) hs)).comp e.measurable
  rw [MeasureTheory.lintegral_prod_symm _ hm_pair.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ s
  · have hmem : ∀ p : S × O, e (p, ω) ∈ Traj.init ⁻¹' s := fun p ↦ by
      change Traj.init (e (p, ω)) ∈ s; rwa [he_init p ω]
    rw [Set.indicator_of_mem hω, lintegral_congr fun p ↦ Set.indicator_of_mem (hmem p) _]
    rw [show (fun p : S × O ↦ ENNReal.ofReal (M.trajJointDensityDo θ π ov (e (p, ω)))) =
        fun p ↦ ENNReal.ofReal (M.trajJointDensityDo θ π ov ω *
          (M.transDensity θ (m + 1) p.1 ω.lastState
            ((ov (m + 1)).getD (π.act (m + 1) ω.toObsHist)) * M.emitDensity θ (m + 2) p.2 p.1))
        from funext fun p ↦ by
          rw [M.trajJointDensityDo_succ_succ, Traj.lastState_def, Traj.lastObs_def,
            he_init p ω, he_last p ω, mul_assoc]]
    exact lintegral_ofReal_mul_eq_of_one (M.trajJointDensityDo_nonneg ..)
      (M.lintegral_mul_trans_emit' θ (m + 1) ω.lastState _)
  · have hnot : ∀ p : S × O, e (p, ω) ∉ Traj.init ⁻¹' s := fun p hp ↦ by
      change Traj.init (e (p, ω)) ∈ s at hp; rw [he_init p ω] at hp; exact hω hp
    rw [Set.indicator_of_notMem hω, lintegral_congr fun p ↦ Set.indicator_of_notMem (hnot p) _,
      lintegral_zero]

lemma measurePreserving_trajTrunc [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (ov : ℕ → Option A) {m n : ℕ} (hmn : m ≤ n) :
    MeasurePreserving (trajTrunc (S := S) (O := O) (Nat.succ_le_succ hmn))
      (M.trajMeasureDo θ π ov (n + 1)) (M.trajMeasureDo θ π ov (m + 1)) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [show trajTrunc (S := S) (O := O) (le_refl (m + 1)) = id from
      funext fun _ ↦ funext fun _ ↦ rfl]
    exact MeasurePreserving.id _
  | succ k hmk ih =>
    rw [show trajTrunc (S := S) (O := O) (Nat.succ_le_succ (Nat.le_succ_of_le hmk)) =
        trajTrunc (S := S) (O := O) (Nat.succ_le_succ hmk) ∘ Traj.init from
      funext fun ω ↦ funext fun i ↦ by simp [trajTrunc_apply, Traj.init_apply]]
    exact ih.comp (M.measurePreserving_traj_init θ π ov k)

/-- Truncation invariance of trajectory expectations: integrating a measurable function of the
`(m + 1)`-step prefix over `Traj S O (M.H + 1)` equals integrating over `Traj S O (m + 1)`. -/
theorem traj_trunc_integral [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) {m : ℕ} (hm : m ≤ M.H)
    {g : FullHist O A (m + 1) → ℝ} (hg : Measurable g) :
    ∫ ω : Traj S O (M.H + 1),
      g (Traj.toFullHist π (fun _ ↦ none) (trajTrunc (Nat.succ_le_succ hm) ω))
      ∂(M.trajMeasure θ π (M.H + 1)) =
      ∫ ω : Traj S O (m + 1), g (Traj.toFullHist π (fun _ ↦ none) ω)
        ∂(M.trajMeasure θ π (m + 1)) := by
  have hmp := M.measurePreserving_trajTrunc θ π (fun _ ↦ none) hm
  have hfm : AEStronglyMeasurable
      (fun ω : Traj S O (m + 1) ↦ g (Traj.toFullHist π (fun _ ↦ none) ω))
      (Measure.map (trajTrunc (Nat.succ_le_succ hm))
        (M.trajMeasureDo θ π (fun _ ↦ none) (M.H + 1))) :=
    (hg.comp (measurable_traj_toFullHist π (fun _ ↦ none) (m + 1))).aestronglyMeasurable
  rw [M.trajMeasure_def, M.trajMeasure_def, ← hmp.map_eq,
    integral_map (measurable_trajTrunc (Nat.succ_le_succ hm)).aemeasurable hfm]

lemma prefixJointDensity_fullHistSnoc (θ : Θ) (m : ℕ) (σ : PreActionHist O A m) (o : O) (s : S) :
    M.prefixJointDensity θ (m + 1) (fullHistSnoc σ o) s =
      M.sigmaStateJointDensity θ m σ s * M.emitDensity θ (m + 1) o s := by
  cases m with
  | zero =>
    rw [M.prefixJointDensity_one, M.sigmaStateJointDensity_zero, fullHistSnoc_obs,
      show Fin.snoc (α := fun _ ↦ O) σ.obs o 0 = o from Fin.snoc_last (α := fun _ ↦ O) o σ.obs]
  | succ m' =>
    rw [M.prefixJointDensity_succ_succ, M.sigmaStateJointDensity_succ, lastObs_fullHistSnoc]
    congr 2; ext s'
    rw [show (⟨Fin.init (fullHistSnoc σ o).obs, fun i ↦ (fullHistSnoc σ o).acts i.castSucc⟩ :
        FullHist O A (m' + 1)) = ⟨σ.obs, fun i ↦ σ.acts i.castSucc⟩ from by
          ext i <;> simp [fullHistSnoc_obs, fullHistSnoc_acts],
      show (fullHistSnoc σ o).acts (Fin.last m') = σ.acts (Fin.last m') from by
        simp [fullHistSnoc_acts]]

lemma measurable_prefixJointDensity [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (h : ℕ) :
    Measurable (fun p : FullHist O A h × S ↦ M.prefixJointDensity θ h p.1 p.2) := by
  induction h with
  | zero =>
    rw [show (fun p : FullHist O A 0 × S ↦ M.prefixJointDensity θ 0 p.1 p.2) = fun _ ↦ 1 from
      funext fun p ↦ M.prefixJointDensity_zero θ p.1 p.2]; exact measurable_const
  | succ n ih =>
    cases n with
    | zero =>
      rw [show (fun p : FullHist O A 1 × S ↦ M.prefixJointDensity θ 1 p.1 p.2) =
          fun p ↦ M.initDensity p.2 * M.emitDensity θ 1 (p.1.obs 0) p.2 from
        funext fun p ↦ M.prefixJointDensity_one θ p.1 p.2]
      exact (M.measurable_init.comp measurable_snd).mul ((M.measurable_emit θ 1).comp
        (((measurable_pi_apply 0).comp ((measurable_fullHist_obs 1).comp measurable_fst)).prodMk
          measurable_snd))
    | succ h =>
      have hprev : Measurable (fun τ : FullHist O A (h + 2) ↦
          (⟨Fin.init τ.obs, fun i ↦ τ.acts i.castSucc⟩ : FullHist O A (h + 1))) :=
        measurable_to_fullHist
          (Measurable.of_eval fun i ↦
            (measurable_pi_apply i.castSucc).comp (measurable_fullHist_obs (h + 2)))
          (Measurable.of_eval fun i ↦
            (measurable_pi_apply i.castSucc).comp (measurable_fullHist_acts (h + 2)))
      have hker : Measurable (fun q : (FullHist O A (h + 2) × S) × S ↦
          M.prefixJointDensity θ (h + 1) ⟨Fin.init q.1.1.obs, fun i ↦ q.1.1.acts i.castSucc⟩ q.2 *
          M.transDensity θ (h + 1) q.1.2 q.2 (q.1.1.acts (Fin.last h))) :=
        (ih.comp ((hprev.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).mul
          (measurable_act_choice (((measurable_pi_apply (Fin.last h)).comp
            (measurable_fullHist_acts (h + 2))).comp (measurable_fst.comp measurable_fst))
            fun a ↦ (M.measurable_trans θ (h + 1) a).comp
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      rw [show (fun p : FullHist O A (h + 2) × S ↦ M.prefixJointDensity θ (h + 2) p.1 p.2) =
          fun p ↦ (∫ s, M.prefixJointDensity θ (h + 1)
            ⟨Fin.init p.1.obs, fun i ↦ p.1.acts i.castSucc⟩ s *
            M.transDensity θ (h + 1) p.2 s (p.1.acts (Fin.last h)) ∂M.μS) *
            M.emitDensity θ (h + 2) p.1.lastObs p.2 from
        funext fun p ↦ M.prefixJointDensity_succ_succ θ h p.1 p.2]
      exact hker.stronglyMeasurable.integral_prod_right'.measurable.mul
        ((M.measurable_emit θ (h + 2)).comp
          (((measurable_lastObs (h + 1)).comp measurable_fst).prodMk measurable_snd))

lemma traj_disintegration_lintegral [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m : ℕ) :
    ∀ (g : FullHist O A (m + 1) × S → ℝ≥0∞), Measurable g →
      ∫⁻ ω : Traj S O (m + 1), g (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState)
        ∂(M.trajMeasure θ π (m + 1)) =
      ∫⁻ τo : ObsHist O (m + 1), ∫⁻ s : S, g (obsToFullHist π (m + 1) τo, s) *
          ENNReal.ofReal (M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) τo) s)
        ∂M.μS ∂(obsRefMeasure M.μO (m + 1)) := by
  induction m with
  | zero =>
    intro g hg
    have hm_g : Measurable (fun ω : Traj S O 1 ↦
        g (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState)) :=
      hg.comp ((measurable_traj_toFullHist π (fun _ ↦ none) 1).prodMk (measurable_traj_lastState 0))
    rw [M.trajMeasure_def, M.trajMeasureDo_def, lintegral_withDensity_eq_lintegral_mul _
      (M.measurable_trajJointDensityDo θ π (fun _ ↦ none) 1).ennreal_ofReal hm_g]
    let eT := MeasurableEquiv.funUnique (Fin 1) (S × O)
    let eO := MeasurableEquiv.funUnique (Fin 1) O
    have hmpT : MeasurePreserving eT (trajRefMeasure M.μS M.μO 1) (M.μS.prod M.μO) := by
      rw [trajRefMeasure_def]; exact measurePreserving_funUnique (M.μS.prod M.μO) (Fin 1)
    have hmpO : MeasurePreserving eO (obsRefMeasure M.μO 1) M.μO := by
      rw [obsRefMeasure_def]; exact measurePreserving_funUnique M.μO (Fin 1)
    let fSO : S × O → ℝ≥0∞ := fun p ↦ g (obsToFullHist π 1 (fun _ ↦ p.2), p.1) *
      ENNReal.ofReal (M.prefixJointDensity θ 1 (obsToFullHist π 1 (fun _ ↦ p.2)) p.1)
    have hm_fSO : Measurable fSO :=
      (hg.comp (((measurable_obsToFullHist π 1).comp
        (Measurable.of_eval fun _ ↦ measurable_snd)).prodMk measurable_fst)).mul
        (((M.measurable_prefixJointDensity θ 1).comp (((measurable_obsToFullHist π 1).comp
          (Measurable.of_eval fun _ ↦ measurable_snd)).prodMk measurable_fst)).ennreal_ofReal)
    change (∫⁻ ω : Traj S O 1, ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) ω) *
        g (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState) ∂(trajRefMeasure M.μS M.μO 1)) = _
    rw [show (∫⁻ ω : Traj S O 1, ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) ω) *
        g (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState) ∂(trajRefMeasure M.μS M.μO 1)) =
        ∫⁻ p : S × O, fSO p ∂(M.μS.prod M.μO) from by
      rw [← hmpT.lintegral_comp_emb eT.measurableEmbedding]
      refine lintegral_congr fun ω ↦ ?_
      have hobs : ω.toObsHist = fun _ : Fin 1 ↦ (ω 0).2 := by
        ext i; fin_cases i; simp [Traj.toObsHist_apply]
      rw [traj_toFullHist_eq_obsToFullHist, hobs, show ω.lastState = (ω 0).1 from by
        rw [Traj.lastState_def]; rfl, mul_comm]; simp [fSO, eT, M.prefixJointDensity_one]]
    rw [MeasureTheory.lintegral_prod_symm _ hm_fSO.aemeasurable,
      ← hmpO.lintegral_comp_emb eO.measurableEmbedding]
    refine lintegral_congr fun τo ↦ ?_
    have hτo : (fun _ : Fin 1 ↦ τo default) = τo := by ext i; fin_cases i; rfl
    simp only [fSO, eO, MeasurableEquiv.funUnique_apply, hτo]
  | succ m ih =>
    intro g hg
    have hm_g : Measurable (fun ω : Traj S O (m + 2) ↦
        g (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState)) :=
      hg.comp ((measurable_traj_toFullHist π (fun _ ↦ none) (m + 2)).prodMk
        (measurable_traj_lastState (m + 1)))
    rw [M.trajMeasure_def, M.trajMeasureDo_def, lintegral_withDensity_eq_lintegral_mul _
      (M.measurable_trajJointDensityDo θ π (fun _ ↦ none) (m + 2)).ennreal_ofReal hm_g]
    let eT := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ S × O) (Fin.last (m + 1))).symm
    have heT_init : ∀ (p : S × O) (ω : Traj S O (m + 1)), Traj.init (eT (p, ω)) = ω := fun p ω ↦ by
      ext i <;> simp [Traj.init_apply, eT, MeasurableEquiv.piFinSuccAbove]
    have heT_last : ∀ (p : S × O) (ω : Traj S O (m + 1)), (eT (p, ω)) (Fin.last (m + 1)) = p :=
      fun p ω ↦ Fin.insertNth_apply_same (α := fun _ ↦ S × O) (Fin.last (m + 1)) p ω
    have heT_obs : ∀ (p : S × O) (ω : Traj S O (m + 1)),
        Traj.toObsHist (eT (p, ω)) = Fin.snoc (Traj.toObsHist ω) p.2 := fun p ω ↦ by
      ext i; refine Fin.lastCases (by simp [Traj.toObsHist_apply, heT_last]) (fun k ↦ ?_) i
      simp only [Traj.toObsHist_apply, Fin.snoc_castSucc]
      simpa [Traj.init_apply] using congrArg (fun t : Traj S O (m + 1) ↦ (t k).2) (heT_init p ω)
    have hm_pair : Measurable (fun q : (S × O) × Traj S O (m + 1) ↦
        ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT q)) *
          g (Traj.toFullHist π (fun _ ↦ none) (eT q), Traj.lastState (eT q))) :=
      (((M.measurable_trajJointDensityDo θ π (fun _ ↦ none) (m + 2)).ennreal_ofReal).mul hm_g).comp
        eT.measurable
    change (∫⁻ ω : Traj S O (m + 2), ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) ω) *
        g (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState)
        ∂(trajRefMeasure M.μS M.μO (m + 2))) = _
    rw [← (M.mp_traj_snoc m).lintegral_comp_emb eT.measurableEmbedding,
      MeasureTheory.lintegral_prod_symm _ hm_pair.aemeasurable]
    let K : FullHist O A (m + 1) × S → (S × O) → ℝ≥0∞ := fun x p ↦
      ENNReal.ofReal (M.transDensity θ (m + 1) p.1 x.2 (π.act (m + 1) x.1.toObsHist) *
        M.emitDensity θ (m + 2) p.2 p.1) *
        g (fullHistSnoc (x.1.snocAction (π.act (m + 1) x.1.toObsHist)) p.2, p.1)
    have hm_K : Measurable (Function.uncurry K) := by
      have hact : Measurable (fun q : (FullHist O A (m + 1) × S) × (S × O) ↦
          π.act (m + 1) q.1.1.toObsHist) :=
        (π.measurable_act (m + 1)).comp
          ((measurable_toObsHist (m + 1)).comp (measurable_fst.comp measurable_fst))
      exact ((measurable_act_choice hact fun a ↦ (M.measurable_trans θ (m + 1) a).comp
          ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))).mul
        ((M.measurable_emit θ (m + 2)).comp ((measurable_snd.comp measurable_snd).prodMk
          (measurable_fst.comp measurable_snd)))).ennreal_ofReal.mul
        (hg.comp ((measurable_snoc_step (measurable_fst.comp measurable_fst) hact
          (measurable_snd.comp measurable_snd)).prodMk (measurable_fst.comp measurable_snd)))
    let hbar : FullHist O A (m + 1) × S → ℝ≥0∞ := fun x ↦ ∫⁻ p : S × O, K x p ∂(M.μS.prod M.μO)
    have hm_hbar : Measurable hbar := hm_K.lintegral_prod_right'
    have hstep1 : ∫⁻ ω : Traj S O (m + 1), ∫⁻ p : S × O,
          ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT (p, ω))) *
            g (Traj.toFullHist π (fun _ ↦ none) (eT (p, ω)), Traj.lastState (eT (p, ω)))
          ∂(M.μS.prod M.μO) ∂(trajRefMeasure M.μS M.μO (m + 1)) =
        ∫⁻ ω : Traj S O (m + 1), hbar (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState)
          ∂(M.trajMeasure θ π (m + 1)) := by
      have hm_hω : Measurable (fun ω : Traj S O (m + 1) ↦
          hbar (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState)) :=
        hm_hbar.comp ((measurable_traj_toFullHist π (fun _ ↦ none) (m + 1)).prodMk
          (measurable_traj_lastState m))
      rw [M.trajMeasure_def, M.trajMeasureDo_def, lintegral_withDensity_eq_lintegral_mul _
        (M.measurable_trajJointDensityDo θ π (fun _ ↦ none) (m + 1)).ennreal_ofReal hm_hω]
      refine lintegral_congr fun ω ↦ ?_
      change (∫⁻ p : S × O, ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT (p, ω))) *
          g (Traj.toFullHist π (fun _ ↦ none) (eT (p, ω)), Traj.lastState (eT (p, ω)))
          ∂(M.μS.prod M.μO)) = _
      rw [Pi.mul_apply, show hbar (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState) =
          ∫⁻ p : S × O, K (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState) p ∂(M.μS.prod M.μO)
          from rfl, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun p ↦ ?_
      rw [M.trajJointDensityDo_succ_succ, Traj.lastState_def, Traj.lastObs_def, heT_init, heT_last,
        mul_assoc, ENNReal.ofReal_mul (M.trajJointDensityDo_nonneg ..),
        traj_toFullHist_eq_obsToFullHist, heT_obs, obsToFullHist_snoc,
        ← traj_toFullHist_eq_obsToFullHist]; simp [K, mul_assoc]
    rw [hstep1, ih hbar hm_hbar]
    have hm_pt : Measurable (fun q : (ObsHist O (m + 1) × S) × S ↦
        M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) q.1.1) q.2 *
        M.transDensity θ (m + 1) q.1.2 q.2 (π.act (m + 1) q.1.1)) :=
      ((M.measurable_prefixJointDensity θ (m + 1)).comp
        (((measurable_obsToFullHist π (m + 1)).comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd)).mul
        (measurable_act_choice
          ((π.measurable_act (m + 1)).comp (measurable_fst.comp measurable_fst))
          fun a ↦ (M.measurable_trans θ (m + 1) a).comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hpt_lint : ∫⁻ p : ObsHist O (m + 1) × S, ∫⁻ s : S,
        ENNReal.ofReal (M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) p.1) s *
          M.transDensity θ (m + 1) p.2 s (π.act (m + 1) p.1)) ∂M.μS
        ∂((obsRefMeasure M.μO (m + 1)).prod M.μS) = 1 := by
      rw [MeasureTheory.lintegral_prod _ hm_pt.ennreal_ofReal.lintegral_prod_right'.aemeasurable]
      simp_rw [fun τo ↦ show ∫⁻ s' : S, ∫⁻ s : S, ENNReal.ofReal (M.prefixJointDensity θ (m + 1)
          (obsToFullHist π (m + 1) τo) s * M.transDensity θ (m + 1) s' s (π.act (m + 1) τo))
          ∂M.μS ∂M.μS = ∫⁻ s : S, ENNReal.ofReal (M.prefixJointDensity θ (m + 1)
          (obsToFullHist π (m + 1) τo) s) ∂M.μS by
        have hm_ss : Measurable (fun q : S × S ↦ ENNReal.ofReal (M.prefixJointDensity θ (m + 1)
            (obsToFullHist π (m + 1) τo) q.2 *
            M.transDensity θ (m + 1) q.1 q.2 (π.act (m + 1) τo))) :=
          hm_pt.ennreal_ofReal.comp
            ((measurable_const (a := τo) |>.prodMk measurable_fst).prodMk measurable_snd)
        rw [← MeasureTheory.lintegral_prod _ hm_ss.aemeasurable,
          MeasureTheory.lintegral_prod_symm _ hm_ss.aemeasurable]
        exact lintegral_congr fun s ↦ lintegral_ofReal_mul_eq_of_one
          (M.prefixJointDensity_nonneg θ (m + 1) _ s) (M.lintegral_trans_eq_one θ (m + 1) s _)]
      have := M.isProbabilityMeasure_trajMeasure θ π (m + 1)
      simpa only [one_mul, lintegral_const, measure_univ] using
        (ih (fun _ ↦ 1) measurable_const).symm
    have hpt_ae : ∀ᵐ τo ∂(obsRefMeasure M.μO (m + 1)), ∀ᵐ s' ∂M.μS,
        ∫⁻ s : S, ENNReal.ofReal (M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) τo) s *
          M.transDensity θ (m + 1) s' s (π.act (m + 1) τo)) ∂M.μS =
        ENNReal.ofReal (∫ s : S, M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) τo) s *
          M.transDensity θ (m + 1) s' s (π.act (m + 1) τo) ∂M.μS) := by
      filter_upwards [Measure.ae_ae_of_ae_prod (ae_lt_top hm_pt.ennreal_ofReal.lintegral_prod_right'
        (by rw [hpt_lint]; exact ENNReal.one_ne_top))] with τo hτo
      filter_upwards [hτo] with s' hs'
      exact (ofReal_integral_eq_lintegral_ofReal (integrable_of_lintegral_lt_top
        (hm_pt.comp (measurable_const (a := (τo, s')) |>.prodMk measurable_id)).aestronglyMeasurable
        (fun s ↦ mul_nonneg (M.prefixJointDensity_nonneg θ (m + 1) _ s)
          (M.trans_nonneg θ (m + 1) s' s _)) hs')
        (ae_of_all _ fun s ↦ mul_nonneg (M.prefixJointDensity_nonneg θ (m + 1) _ s)
          (M.trans_nonneg θ (m + 1) s' s _))).symm
    let eO := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ O) (Fin.last (m + 1))).symm
    have heO_eq : ∀ o' τo, eO (o', τo) = Fin.snoc τo o' := fun o' τo ↦ by
      ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [eO, MeasurableEquiv.piFinSuccAbove]
    have hm_inner_eO : Measurable (fun p : O × ObsHist O (m + 1) ↦ ∫⁻ s' : S,
        g (obsToFullHist π (m + 2) (eO p), s') *
          ENNReal.ofReal (M.prefixJointDensity θ (m + 2) (obsToFullHist π (m + 2) (eO p)) s')
        ∂M.μS) :=
      (((hg.comp (((measurable_obsToFullHist π (m + 2)).comp measurable_fst).prodMk
          measurable_snd)).mul (((M.measurable_prefixJointDensity θ (m + 2)).comp
          (((measurable_obsToFullHist π (m + 2)).comp measurable_fst).prodMk
            measurable_snd)).ennreal_ofReal)).lintegral_prod_right').comp eO.measurable
    rw [← (M.mp_obs_snoc m).lintegral_comp_emb eO.measurableEmbedding,
      MeasureTheory.lintegral_prod_symm _ hm_inner_eO.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hpt_ae] with τo hτo
    let τ := obsToFullHist π (m + 1) τo
    have hm_s_p : Measurable (fun q : S × (S × O) ↦
        K (τ, q.1) q.2 * ENNReal.ofReal (M.prefixJointDensity θ (m + 1) τ q.1)) :=
      (hm_K.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).mul
        (((M.measurable_prefixJointDensity θ (m + 1)).comp
          (measurable_const.prodMk measurable_fst)).ennreal_ofReal)
    have hstep_l :
        ∫⁻ s : S, hbar (τ, s) * ENNReal.ofReal (M.prefixJointDensity θ (m + 1) τ s) ∂M.μS =
        ∫⁻ o' : O, ∫⁻ s' : S, ∫⁻ s : S, K (τ, s) (s', o') *
          ENNReal.ofReal (M.prefixJointDensity θ (m + 1) τ s) ∂M.μS ∂M.μS ∂M.μO := by
      have hmul : ∀ s : S, hbar (τ, s) * ENNReal.ofReal (M.prefixJointDensity θ (m + 1) τ s) =
          ∫⁻ p : S × O, K (τ, s) p * ENNReal.ofReal (M.prefixJointDensity θ (m + 1) τ s)
            ∂(M.μS.prod M.μO) := fun s ↦ (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
      simp_rw [hmul]
      rw [← MeasureTheory.lintegral_prod _ hm_s_p.aemeasurable,
        MeasureTheory.lintegral_prod_symm _ hm_s_p.aemeasurable]
      exact MeasureTheory.lintegral_prod_symm _
        ((hm_s_p.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right').aemeasurable
    rw [hstep_l]
    refine lintegral_congr fun o' ↦ ?_
    rw [heO_eq o' τo]
    refine lintegral_congr_ae ?_
    filter_upwards [hτo] with s' hs'
    have hsnoc_eq := obsToFullHist_snoc π m τo o'
    have hproj := snocAction_proj_eq τ (π.act (m + 1) τo)
    have hdens : M.prefixJointDensity θ (m + 2) (obsToFullHist π (m + 2) (Fin.snoc τo o')) s' =
        (∫ s : S, M.prefixJointDensity θ (m + 1) τ s *
          M.transDensity θ (m + 1) s' s (π.act (m + 1) τo) ∂M.μS) *
          M.emitDensity θ (m + 2) o' s' := by
      rw [hsnoc_eq, M.prefixJointDensity_fullHistSnoc, M.sigmaStateJointDensity_succ,
        hproj.1, hproj.2]
    have hm_t : Measurable (fun s : S ↦ ENNReal.ofReal (M.prefixJointDensity θ (m + 1) τ s *
        M.transDensity θ (m + 1) s' s (π.act (m + 1) τo))) :=
      hm_pt.ennreal_ofReal.comp (measurable_const (a := (τo, s')) |>.prodMk measurable_id)
    rw [show (fun s : S ↦ K (τ, s) (s', o') * ENNReal.ofReal (M.prefixJointDensity θ (m + 1) τ s)) =
        fun s ↦ (g (obsToFullHist π (m + 2) (Fin.snoc τo o'), s') *
          ENNReal.ofReal (M.emitDensity θ (m + 2) o' s')) *
          ENNReal.ofReal (M.prefixJointDensity θ (m + 1) τ s *
            M.transDensity θ (m + 1) s' s (π.act (m + 1) τo)) from funext fun s ↦ by
      simp only [K, hsnoc_eq, τ, FullHist.toObsHist_def, obsToFullHist_obs]
      rw [ENNReal.ofReal_mul (M.trans_nonneg θ (m + 1) s' s _),
        ENNReal.ofReal_mul (M.prefixJointDensity_nonneg θ (m + 1) _ s)]; ring,
      lintegral_const_mul _ hm_t, hs', hdens, ENNReal.ofReal_mul (integral_nonneg fun s ↦
        mul_nonneg (M.prefixJointDensity_nonneg θ (m + 1) _ s) (M.trans_nonneg θ (m + 1) s' s _))]
    ring

lemma lintegral_prefixJointDensity [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m : ℕ) :
    ∫⁻ τo : ObsHist O (m + 1), ∫⁻ s : S,
      ENNReal.ofReal (M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) τo) s)
      ∂M.μS ∂(obsRefMeasure M.μO (m + 1)) = 1 := by
  have := M.isProbabilityMeasure_trajMeasure θ π (m + 1)
  simpa only [one_mul, lintegral_const, measure_univ] using
    (M.traj_disintegration_lintegral θ π m (fun _ ↦ 1) measurable_const).symm

lemma integrable_prefixJointDensity_ae [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m : ℕ) :
    ∀ᵐ τo ∂(obsRefMeasure M.μO (m + 1)),
      Integrable (M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) τo)) M.μS := by
  have hm : Measurable (fun p : ObsHist O (m + 1) × S ↦
      M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) p.1) p.2) :=
    (M.measurable_prefixJointDensity θ (m + 1)).comp
      ((measurable_obsToFullHist π (m + 1)).prodMap measurable_id)
  filter_upwards [ae_lt_top hm.ennreal_ofReal.lintegral_prod_right'
    (by rw [M.lintegral_prefixJointDensity θ π m]; exact ENNReal.one_ne_top)] with τo hτo
  exact integrable_of_lintegral_lt_top
    (hm.comp (measurable_const (a := τo) |>.prodMk measurable_id)).aestronglyMeasurable
    (M.prefixJointDensity_nonneg θ (m + 1) _) hτo

private lemma traj_disintegration_nonneg [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m : ℕ) {u : FullHist O A (m + 1) × S → ℝ}
    (hu_meas : Measurable u) (hu_nn : ∀ x, 0 ≤ u x) {B : ℝ} (hu_bdd : ∀ x, u x ≤ B) :
    Integrable (fun p : ObsHist O (m + 1) × S ↦ u (obsToFullHist π (m + 1) p.1, p.2) *
        M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) p.1) p.2)
      ((obsRefMeasure M.μO (m + 1)).prod M.μS) ∧
    ∫ ω : Traj S O (m + 1), u (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState)
      ∂(M.trajMeasure θ π (m + 1)) =
    ∫ τo : ObsHist O (m + 1), ∫ s : S, u (obsToFullHist π (m + 1) τo, s) *
        M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) τo) s
      ∂M.μS ∂(obsRefMeasure M.μO (m + 1)) := by
  have hm_prod : Measurable (fun p : ObsHist O (m + 1) × S ↦ u (obsToFullHist π (m + 1) p.1, p.2) *
      M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) p.1) p.2) :=
    (hu_meas.comp ((measurable_obsToFullHist π (m + 1)).prodMap measurable_id)).mul
      ((M.measurable_prefixJointDensity θ (m + 1)).comp
        ((measurable_obsToFullHist π (m + 1)).prodMap measurable_id))
  have hlint_eq : ∫⁻ ω : Traj S O (m + 1),
        ENNReal.ofReal (u (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState))
        ∂(M.trajMeasure θ π (m + 1)) =
      ∫⁻ p : ObsHist O (m + 1) × S, ENNReal.ofReal (u (obsToFullHist π (m + 1) p.1, p.2) *
        M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) p.1) p.2)
        ∂((obsRefMeasure M.μO (m + 1)).prod M.μS) := by
    rw [MeasureTheory.lintegral_prod _ hm_prod.ennreal_ofReal.aemeasurable,
      M.traj_disintegration_lintegral θ π m (fun x ↦ ENNReal.ofReal (u x)) hu_meas.ennreal_ofReal]
    exact lintegral_congr fun τo ↦ lintegral_congr fun s ↦ (ENNReal.ofReal_mul (hu_nn _)).symm
  have hint_prod : Integrable
      (fun p : ObsHist O (m + 1) × S ↦ u (obsToFullHist π (m + 1) p.1, p.2) *
      M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) p.1) p.2)
      ((obsRefMeasure M.μO (m + 1)).prod M.μS) :=
    integrable_of_lintegral_lt_top hm_prod.aestronglyMeasurable
      (fun _ ↦ mul_nonneg (hu_nn _) (M.prefixJointDensity_nonneg θ (m + 1) _ _)) (by
        rw [← hlint_eq]; have := M.isProbabilityMeasure_trajMeasure θ π (m + 1)
        exact (lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (hu_bdd _)).trans_lt
          (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top))
  refine ⟨hint_prod, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (μ := M.trajMeasure θ π (m + 1))
      (ae_of_all _ fun _ ↦ hu_nn _)
      (hu_meas.comp ((measurable_traj_toFullHist π (fun _ ↦ none) (m + 1)).prodMk
        (measurable_traj_lastState m))).aestronglyMeasurable, hlint_eq,
    ← integral_eq_lintegral_of_nonneg_ae (μ := (obsRefMeasure M.μO (m + 1)).prod M.μS)
      (ae_of_all _ fun _ ↦ mul_nonneg (hu_nn _) (M.prefixJointDensity_nonneg θ (m + 1) _ _))
      hm_prod.aestronglyMeasurable, integral_prod _ hint_prod]

/-- Product integrability and trajectory-to-history disintegration for bounded measurable
functions of `(FullHist O A (m + 1), S)`. -/
lemma traj_disintegration_full [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m : ℕ) {g : FullHist O A (m + 1) × S → ℝ}
    (hg_meas : Measurable g) {B : ℝ} (hg_bdd : ∀ x, |g x| ≤ B) :
    Integrable (fun p : ObsHist O (m + 1) × S ↦ g (obsToFullHist π (m + 1) p.1, p.2) *
      M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) p.1) p.2)
      ((obsRefMeasure M.μO (m + 1)).prod M.μS) ∧
    ∫ ω : Traj S O (m + 1), g (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState)
      ∂(M.trajMeasure θ π (m + 1)) =
    ∫ τo : ObsHist O (m + 1), ∫ s : S, g (obsToFullHist π (m + 1) τo, s) *
        M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) τo) s
      ∂M.μS ∂(obsRefMeasure M.μO (m + 1)) := by
  let gp : FullHist O A (m + 1) × S → ℝ := fun x ↦ max (g x) 0
  let gn : FullHist O A (m + 1) × S → ℝ := fun x ↦ max (-g x) 0
  have hgp_m : Measurable gp := hg_meas.max measurable_const
  have hgn_m : Measurable gn := hg_meas.neg.max measurable_const
  have hgp_b : ∀ x, gp x ≤ max B 0 := fun x ↦ max_le_max ((le_abs_self _).trans (hg_bdd x)) le_rfl
  have hgn_b : ∀ x, gn x ≤ max B 0 := fun x ↦ max_le_max ((neg_le_abs _).trans (hg_bdd x)) le_rfl
  obtain ⟨hp_int, hp_eq⟩ :=
    M.traj_disintegration_nonneg θ π m hgp_m (fun _ ↦ le_max_right _ _) hgp_b
  obtain ⟨hn_int, hn_eq⟩ :=
    M.traj_disintegration_nonneg θ π m hgn_m (fun _ ↦ le_max_right _ _) hgn_b
  have hsub : ∀ x, g x = gp x - gn x := fun x ↦ by
    dsimp [gp, gn]; cases le_total 0 (g x) with
    | inl h => simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    | inr h => simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have := M.isProbabilityMeasure_trajMeasure θ π (m + 1)
  have hg_int : Integrable (fun p : ObsHist O (m + 1) × S ↦ g (obsToFullHist π (m + 1) p.1, p.2) *
      M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) p.1) p.2)
      ((obsRefMeasure M.μO (m + 1)).prod M.μS) :=
    (hp_int.sub hn_int).congr (ae_of_all _ fun p ↦ by dsimp only [Pi.sub_apply]; rw [hsub]; ring)
  refine ⟨hg_int, ?_⟩
  have hL : ∫ ω : Traj S O (m + 1), g (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState)
        ∂(M.trajMeasure θ π (m + 1)) =
      (∫ ω : Traj S O (m + 1), gp (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState)
        ∂(M.trajMeasure θ π (m + 1))) -
      ∫ ω : Traj S O (m + 1), gn (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState)
        ∂(M.trajMeasure θ π (m + 1)) := by
    simp_rw [hsub]
    exact integral_sub
      (Integrable.of_mem_Icc 0 (max B 0) ((hg_meas.max measurable_const).comp
        ((measurable_traj_toFullHist π (fun _ ↦ none) (m + 1)).prodMk
          (measurable_traj_lastState m))).aemeasurable
        (ae_of_all _ fun _ ↦ ⟨le_max_right _ _, hgp_b _⟩))
      (Integrable.of_mem_Icc 0 (max B 0) ((hg_meas.neg.max measurable_const).comp
        ((measurable_traj_toFullHist π (fun _ ↦ none) (m + 1)).prodMk
          (measurable_traj_lastState m))).aemeasurable
        (ae_of_all _ fun _ ↦ ⟨le_max_right _ _, hgn_b _⟩))
  rw [hL, hp_eq, hn_eq, ← integral_prod _ hg_int, ← integral_prod _ hp_int,
    ← integral_prod _ hn_int, ← integral_sub hp_int hn_int]
  congr 1; ext p; rw [hsub]; ring

/-- Trajectory-to-history disintegration for bounded measurable functions of
`(FullHist O A (m + 1), S)`. -/
theorem traj_disintegration [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m : ℕ) {g : FullHist O A (m + 1) × S → ℝ}
    (hg_meas : Measurable g) {B : ℝ} (hg_bdd : ∀ x, |g x| ≤ B) :
    ∫ ω : Traj S O (m + 1), g (Traj.toFullHist π (fun _ ↦ none) ω, ω.lastState)
      ∂(M.trajMeasure θ π (m + 1)) =
    ∫ τo : ObsHist O (m + 1), ∫ s : S, g (obsToFullHist π (m + 1) τo, s) *
        M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) τo) s
      ∂M.μS ∂(obsRefMeasure M.μO (m + 1)) :=
  (M.traj_disintegration_full θ π m hg_meas hg_bdd).2

/-! ### Conditional Density Properties and Assumption 2.1 Domination -/

lemma sigmaStateJointDensity_nonneg (θ : Θ) (h : ℕ) (σ : PreActionHist O A h) (s : S) :
    0 ≤ M.sigmaStateJointDensity θ h σ s := by
  cases h with
  | zero => rw [M.sigmaStateJointDensity_zero]; exact M.init_nonneg s
  | succ m =>
    rw [M.sigmaStateJointDensity_succ]
    exact integral_nonneg fun s' ↦
      mul_nonneg (M.prefixJointDensity_nonneg θ (m + 1) _ s') (M.trans_nonneg θ (m + 1) s s' _)

lemma sigmaMarginalDensity_nonneg (θ : Θ) (h : ℕ) (σ : PreActionHist O A h) :
    0 ≤ M.sigmaMarginalDensity θ h σ := by
  rw [M.sigmaMarginalDensity_def]; exact integral_nonneg (M.sigmaStateJointDensity_nonneg θ h σ)

/-- Measurability of `M.condObsGivenSigma θ h (f ·)` given joint measurability of
`M.sigmaStateJointDensity θ h (f ·)`. -/
lemma measurable_condObs_of_joint {X : Type*} [MeasurableSpace X]
    (θ : Θ) (h : ℕ) (f : X → PreActionHist O A h)
    (hm_j : Measurable (fun p : X × S ↦ M.sigmaStateJointDensity θ h (f p.1) p.2)) :
    Measurable (fun p : X × O ↦ M.condObsGivenSigma θ h (f p.1) p.2) := by
  have hm_m : Measurable (fun x : X ↦ M.sigmaMarginalDensity θ h (f x)) := by
    rw [show (fun x ↦ M.sigmaMarginalDensity θ h (f x)) =
        fun x ↦ ∫ s, M.sigmaStateJointDensity θ h (f x) s ∂M.μS from
      funext fun x ↦ M.sigmaMarginalDensity_def θ h (f x)]
    exact hm_j.stronglyMeasurable.integral_prod_right'.measurable
  have hm_cs : Measurable (fun p : X × S ↦ M.condStateGivenSigma θ h (f p.1) p.2) := by
    rw [show (fun p : X × S ↦ M.condStateGivenSigma θ h (f p.1) p.2) =
        fun p ↦ if M.sigmaMarginalDensity θ h (f p.1) = 0 then M.initDensity p.2
          else M.sigmaStateJointDensity θ h (f p.1) p.2 / M.sigmaMarginalDensity θ h (f p.1) from
      funext fun p ↦ M.condStateGivenSigma_def θ h (f p.1) p.2]
    exact Measurable.ite ((hm_m.comp measurable_fst) (measurableSet_singleton 0))
      (M.measurable_init.comp measurable_snd) (hm_j.div (hm_m.comp measurable_fst))
  rw [show (fun p : X × O ↦ M.condObsGivenSigma θ h (f p.1) p.2) =
      fun p ↦ ∫ s, M.emitDensity θ (h + 1) p.2 s * M.condStateGivenSigma θ h (f p.1) s ∂M.μS from
    funext fun p ↦ M.condObsGivenSigma_apply θ h (f p.1) p.2]
  exact (((M.measurable_emit θ (h + 1)).comp ((measurable_snd.comp measurable_fst).prodMk
    measurable_snd)).mul (hm_cs.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
    |>.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_sigmaStateJointDensity [Finite A] [MeasurableSingletonClass A] (θ : Θ) (h : ℕ) :
    Measurable (fun p : PreActionHist O A h × S ↦ M.sigmaStateJointDensity θ h p.1 p.2) := by
  cases h with
  | zero =>
    rw [show (fun p : PreActionHist O A 0 × S ↦ M.sigmaStateJointDensity θ 0 p.1 p.2) =
        fun p ↦ M.initDensity p.2 from funext fun p ↦ M.sigmaStateJointDensity_zero θ p.1 p.2]
    exact M.measurable_init.comp measurable_snd
  | succ m =>
    have hτ : Measurable (fun σ : PreActionHist O A (m + 1) ↦
        (⟨σ.obs, fun i ↦ σ.acts i.castSucc⟩ : FullHist O A (m + 1))) :=
      measurable_to_fullHist (measurable_preActionHist_obs (m + 1))
        (Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp
          (measurable_preActionHist_acts (m + 1)))
    have hker : Measurable (fun q : (PreActionHist O A (m + 1) × S) × S ↦
        M.prefixJointDensity θ (m + 1) ⟨q.1.1.obs, fun i ↦ q.1.1.acts i.castSucc⟩ q.2 *
        M.transDensity θ (m + 1) q.1.2 q.2 (q.1.1.acts (Fin.last m))) :=
      ((M.measurable_prefixJointDensity θ (m + 1)).comp
        ((hτ.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).mul
        (measurable_act_choice (((measurable_pi_apply (Fin.last m)).comp
          (measurable_preActionHist_acts (m + 1))).comp (measurable_fst.comp measurable_fst))
          fun a ↦ (M.measurable_trans θ (m + 1) a).comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    rw [show (fun p : PreActionHist O A (m + 1) × S ↦ M.sigmaStateJointDensity θ (m + 1) p.1 p.2) =
        fun p ↦ ∫ s, M.prefixJointDensity θ (m + 1) ⟨p.1.obs, fun i ↦ p.1.acts i.castSucc⟩ s *
          M.transDensity θ (m + 1) p.2 s (p.1.acts (Fin.last m)) ∂M.μS from
      funext fun p ↦ M.sigmaStateJointDensity_succ θ m p.1 p.2]
    exact hker.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_condObsGivenSigma [Finite A] [MeasurableSingletonClass A] (θ : Θ) (h : ℕ) :
    Measurable (fun p : PreActionHist O A h × O ↦ M.condObsGivenSigma θ h p.1 p.2) :=
  M.measurable_condObs_of_joint θ h id (M.measurable_sigmaStateJointDensity θ h)

lemma condStateGivenSigma_nonneg (θ : Θ) (h : ℕ) (σ : PreActionHist O A h) (s : S) :
    0 ≤ M.condStateGivenSigma θ h σ s := by
  rw [M.condStateGivenSigma_def]; split_ifs
  · exact M.init_nonneg s
  · exact div_nonneg (M.sigmaStateJointDensity_nonneg θ h σ s) (M.sigmaMarginalDensity_nonneg θ h σ)

private lemma integrable_sigmaStateJointDensity_of_ne_zero (θ : Θ) (h : ℕ)
    (σ : PreActionHist O A h) (h0 : M.sigmaMarginalDensity θ h σ ≠ 0) :
    Integrable (M.sigmaStateJointDensity θ h σ) M.μS := by
  by_contra hn; rw [M.sigmaMarginalDensity_def] at h0; exact h0 (integral_undef hn)

lemma integrable_condStateGivenSigma (θ : Θ) (h : ℕ) (σ : PreActionHist O A h) :
    Integrable (M.condStateGivenSigma θ h σ) M.μS := by
  by_cases h0 : M.sigmaMarginalDensity θ h σ = 0
  · rw [show M.condStateGivenSigma θ h σ = M.initDensity from
      funext fun s ↦ by rw [M.condStateGivenSigma_def]; simp only [h0, ↓reduceIte]]
    exact integrable_of_integral_eq_one M.init_integral
  · have hint : Integrable (M.sigmaStateJointDensity θ h σ) M.μS :=
      M.integrable_sigmaStateJointDensity_of_ne_zero θ h σ h0
    rw [show M.condStateGivenSigma θ h σ =
        fun s ↦ M.sigmaStateJointDensity θ h σ s / M.sigmaMarginalDensity θ h σ from
      funext fun s ↦ by rw [M.condStateGivenSigma_def]; simp only [h0, ↓reduceIte]]
    exact hint.div_const _

lemma condStateGivenSigma_integral_one (θ : Θ) (h : ℕ) (σ : PreActionHist O A h) :
    ∫ s, M.condStateGivenSigma θ h σ s ∂M.μS = 1 := by
  by_cases h0 : M.sigmaMarginalDensity θ h σ = 0
  · rw [show M.condStateGivenSigma θ h σ = M.initDensity from
      funext fun s ↦ by rw [M.condStateGivenSigma_def]; simp only [h0, ↓reduceIte], M.init_integral]
  · rw [show M.condStateGivenSigma θ h σ =
        fun s ↦ M.sigmaStateJointDensity θ h σ s / M.sigmaMarginalDensity θ h σ from
      funext fun s ↦ by rw [M.condStateGivenSigma_def]; simp only [h0, ↓reduceIte],
      integral_div, ← M.sigmaMarginalDensity_def, div_self h0]

lemma condObsGivenSigma_nonneg (θ : Θ) (h : ℕ) (σ : PreActionHist O A h) (o : O) :
    0 ≤ M.condObsGivenSigma θ h σ o := by
  rw [M.condObsGivenSigma_apply]
  exact integral_nonneg fun s ↦ mul_nonneg (M.emit_nonneg θ (h + 1) o s)
    (M.condStateGivenSigma_nonneg θ h σ s)

lemma integrable_condObsGivenSigma (θ : Θ) (h : ℕ) (σ : PreActionHist O A h) :
    Integrable (M.condObsGivenSigma θ h σ) M.μO := by
  rw [show M.condObsGivenSigma θ h σ = M.emissionFun θ (h + 1) (M.condStateGivenSigma θ h σ) from
    funext fun o ↦ by rw [M.condObsGivenSigma_apply, M.emissionFun_apply]]
  exact M.integrable_emissionFun (M.integrable_condStateGivenSigma θ h σ)

lemma condObsGivenSigma_integral_one (θ : Θ) (h : ℕ) (σ : PreActionHist O A h) :
    ∫ o, M.condObsGivenSigma θ h σ o ∂M.μO = 1 := by
  have hp := integrable_mul_prob_kernel (M.integrable_condStateGivenSigma θ h σ)
    (M.measurable_emit θ (h + 1)) (M.emit_nonneg θ (h + 1)) (M.emit_integral θ (h + 1))
  simp_rw [M.condObsGivenSigma_apply, mul_comm (M.emitDensity θ (h + 1) _ _)]
  rw [← integral_integral_swap hp]
  simp_rw [integral_const_mul, M.emit_integral, mul_one]
  exact M.condStateGivenSigma_integral_one θ h σ

/-- Unnormalized emission integral equals marginal times conditional observation density. -/
lemma sigmaStateJoint_emit_eq (θ : Θ) (h : ℕ) (σ : PreActionHist O A h) (o : O)
    (hint : Integrable (M.sigmaStateJointDensity θ h σ) M.μS) :
    ∫ s', M.sigmaStateJointDensity θ h σ s' * M.emitDensity θ (h + 1) o s' ∂M.μS =
      M.sigmaMarginalDensity θ h σ * M.condObsGivenSigma θ h σ o := by
  by_cases h0 : M.sigmaMarginalDensity θ h σ = 0
  · rw [h0, zero_mul]
    have hae : M.sigmaStateJointDensity θ h σ =ᵐ[M.μS] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun s ↦ M.sigmaStateJointDensity_nonneg θ h σ s) hint).mp
        (by rwa [← M.sigmaMarginalDensity_def])
    have hae0 : (fun s' ↦ M.sigmaStateJointDensity θ h σ s' * M.emitDensity θ (h + 1) o s') =ᵐ[M.μS]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae] with s' hs'; rw [hs', Pi.zero_apply, zero_mul]
    rw [integral_congr_ae hae0, integral_zero]
  · rw [M.condObsGivenSigma_apply, ← integral_const_mul]
    congr 1; ext s'; rw [M.condStateGivenSigma_def]; simp only [h0, ↓reduceIte]; field_simp [h0]

lemma integrable_sigmaStateJointDensity_of_prefix (θ : Θ) (m : ℕ)
    (σ : PreActionHist O A (m + 1))
    (hint : Integrable (M.prefixJointDensity θ (m + 1) ⟨σ.obs, fun i ↦ σ.acts i.castSucc⟩) M.μS) :
    Integrable (M.sigmaStateJointDensity θ (m + 1) σ) M.μS ∧
      M.sigmaMarginalDensity θ (m + 1) σ =
        ∫ s, M.prefixJointDensity θ (m + 1) ⟨σ.obs, fun i ↦ σ.acts i.castSucc⟩ s ∂M.μS := by
  have hp := integrable_mul_prob_kernel hint (M.measurable_trans θ (m + 1) (σ.acts (Fin.last m)))
    (fun s' s ↦ M.trans_nonneg θ (m + 1) s' s _) (fun s ↦ M.trans_integral θ (m + 1) s _)
  refine ⟨hp.integral_prod_right.congr (ae_of_all _ fun s' ↦
    (M.sigmaStateJointDensity_succ θ m σ s').symm), ?_⟩
  rw [M.sigmaMarginalDensity_def]; simp_rw [M.sigmaStateJointDensity_succ]
  rw [← integral_integral_swap hp]
  simp_rw [integral_const_mul, M.trans_integral, mul_one]

/-- Uniform domination of transition densities by the sum of state basis densities under
Assumption 2.1 (`HasLinearApprox`). -/
lemma transDensity_le_sum_ψ {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    {h : ℕ} (hpos : 1 ≤ h) (hle : h ≤ M.H) (θ : Θ) (s' s : S) (a : A) :
    M.transDensity θ h s' s a ≤ ∑ i : Fin ds, A1.ψ i s' := by
  let T : Set (S → ℝ) := {f | ∀ x : S, f x ≤ ∑ i : Fin ds, A1.ψ i x}
  have hconv : Convex ℝ T := fun f hf g hg u v hu hv huv x ↦ by
    calc (u • f + v • g) x = u * f x + v * g x := rfl
      _ ≤ u * (∑ i : Fin ds, A1.ψ i x) + v * (∑ i : Fin ds, A1.ψ i x) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf x) hu) (mul_le_mul_of_nonneg_left (hg x) hv)
      _ = ∑ i : Fin ds, A1.ψ i x := by rw [← add_mul, huv, one_mul]
  have hsub : Set.range A1.ψ ⊆ T := by
    rintro _ ⟨i, rfl⟩ x; exact Finset.single_le_sum (fun j _ ↦ A1.ψ_nonneg j x) (Finset.mem_univ i)
  have hmem := A1.forward_mem_hull; rw [M.forwardStateDensitySet_def] at hmem
  exact convexHull_min hsub hconv (hmem (Or.inr ⟨h, θ, s, a, hpos, hle, rfl⟩)) s'

lemma integrable_prefixJointDensity_mul_trans_of_A1 {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    (θ : Θ) {m : ℕ} (hle : m + 1 ≤ M.H) (τ : FullHist O A (m + 1)) (a : A)
    (hint : Integrable (M.prefixJointDensity θ (m + 1) τ) M.μS) (s' : S) :
    Integrable (fun s ↦ M.prefixJointDensity θ (m + 1) τ s * M.transDensity θ (m + 1) s' s a)
      M.μS := by
  refine (hint.norm.const_mul (∑ i : Fin ds, A1.ψ i s')).mono'
    (hint.aestronglyMeasurable.mul ((M.measurable_trans θ (m + 1) a).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.prefixJointDensity_nonneg θ (m + 1) τ s),
    abs_of_nonneg (M.trans_nonneg θ (m + 1) s' s a), Real.norm_eq_abs,
    abs_of_nonneg (M.prefixJointDensity_nonneg θ (m + 1) τ s), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (M.transDensity_le_sum_ψ A1 (by omega) hle θ s' s a) (M.prefixJointDensity_nonneg θ (m + 1) τ s)

/-- Almost-every-prefix-history version of the Bridge Property (Lemma F.1) under Assumption 2.1,
discharging the pointwise integrability hypothesis `hint` via `integrable_prefixJointDensity_ae`. -/
theorem bridge_property_ae [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) {m : ℕ} (hle : m + 2 ≤ M.H) :
    ∀ᵐ τo ∂(obsRefMeasure M.μO (m + 1)), ∀ s : S,
      ∫ o, A2.Z θ (m + 2) s o *
        M.condObsGivenSigma θ (m + 1)
          ((obsToFullHist π (m + 1) τo).snocAction (π.act (m + 1) τo)) o ∂M.μO =
        M.condStateGivenSigma θ (m + 1)
          ((obsToFullHist π (m + 1) τo).snocAction (π.act (m + 1) τo)) s := by
  filter_upwards [M.integrable_prefixJointDensity_ae θ π m] with τo hτo s
  let τ := obsToFullHist π (m + 1) τo
  let a := π.act (m + 1) τo
  let σ := τ.snocAction a
  have hproj := snocAction_proj_eq τ a
  refine M.bridge_property A2 hle σ (fun k hk s' ↦ ?_) s
  obtain rfl : k = m := by omega
  rw [hproj.1, hproj.2]
  exact M.integrable_prefixJointDensity_mul_trans_of_A1 A1 θ (by omega) τ a hτo s'

end EpisodicPOMDP

end Papers.arxiv_2204_09787
