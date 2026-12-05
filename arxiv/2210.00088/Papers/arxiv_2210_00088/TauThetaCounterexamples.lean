module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamadou Lamine Diop, William Kengne,
   "Statistical learning for $\psi$-weakly dependent processes", arXiv:2210.00088,
   https://arxiv.org/abs/2210.00088. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00088.Defs

import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Independence.InfinitePi

/-!
# Section 4.1 $\tau$-vs-$\theta$ Necessity Counterexamples

Formalizes the Section 4.1 necessity counterexamples of Diop and Kengne,
"Statistical learning for $\psi$-weakly dependent processes" (`arXiv:2210.00088`, CC BY 4.0),
showing that both `‖g₁‖_∞ ≤ 1` and `StrictMono t` are necessary for the $\theta(r) \le \tau(r)$
covariance comparison (`Stat_learn_weak_dep_v28_bis.tex`, line 731 / Definition 2.1):

- `tau_ge_theta_without_bdd_one_false`: without `∀ x, |g₁ x| ≤ 1`, a stationary ergodic bounded
  `ℤ → Bool`-driven process can violate
  `|cov[g₁ ∘ Z_s, g₂ ∘ Z_t; P]| ≤ v * l1TupleLip g₂ * (tauCoeff Z P r).toReal`.
- `tau_ge_theta_monotone_false`: if `t` is merely `Monotone` (repeating a coordinate), then a
  stationary ergodic bounded process with `g₁ ∈ Λ₁` satisfying `‖g₁‖_∞ ≤ 1` and `g₂ ∈ Λ₁` can
  still violate the bound.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `tau_ge_theta_without_bdd_one_false`: necessity of `‖g₁‖_∞ ≤ 1`.
- `tau_ge_theta_monotone_false`: necessity of `StrictMono t`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2210_00088

section Section4Counterexamples

private lemma continuous_of_inLambdaOne {E : Type*} [NormedAddCommGroup E] {w : ℕ}
    {g : (Fin w → E) → ℝ} (hg : InLambdaOne E g) : Continuous g := by
  rw [Metric.continuous_iff]
  intro x ε hε
  by_cases hw : w = 0
  · refine ⟨1, one_pos, fun y _ ↦ ?_⟩
    have hxy : x = y := funext fun i ↦ Fin.elim0 (hw ▸ i)
    subst hxy; simpa using hε
  · refine ⟨ε / w, div_pos hε (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw)), fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := (inLambdaOne_iff.mp hg).2 y x
    rw [l1TupleDist_def] at h1
    have hne : (Finset.univ : Finset (Fin w)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hw⟩⟩
    calc |g y - g x| ≤ ∑ i : Fin w, ‖y i - x i‖ := h1
      _ < ∑ _i : Fin w, (ε / w) := Finset.sum_lt_sum_of_nonempty hne
          fun i _ ↦ by simpa [dist_eq_norm] using (dist_le_pi_dist y x i).trans_lt hy
      _ = ε := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hw)

private def fairBoolMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩

private instance instIsProbabilityMeasure_fairBoolMeasure :
    IsProbabilityMeasure fairBoolMeasure := by
  dsimp only [fairBoolMeasure]; infer_instance

private lemma fairBoolMeasure_map_not : fairBoolMeasure.map (! ·) = fairBoolMeasure := by
  dsimp only [fairBoolMeasure]
  rw [ProbabilityTheory.map_bernoulliMeasure]
  simp only [Bool.not_true, Bool.not_false, ProbabilityTheory.bernoulliMeasure_def]
  have hp : (⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ : unitInterval) =
      unitInterval.symm ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ := by
    ext; simp; norm_num
  conv_lhs => rw [hp, unitInterval.symm_symm]
  exact add_comm _ _

private lemma integral_fairBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  dsimp only [fairBoolMeasure]
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  dsimp only
  simp only [smul_eq_mul]
  ring

private def fairBoolProdMeasure : Measure (Bool × Bool) :=
  fairBoolMeasure.prod fairBoolMeasure

private instance instIsProbabilityMeasure_fairBoolProdMeasure :
    IsProbabilityMeasure fairBoolProdMeasure := by
  dsimp only [fairBoolProdMeasure]; infer_instance

private lemma fairBoolProdMeasure_map_flipSnd (c : Bool) :
    fairBoolProdMeasure.map (fun p : Bool × Bool ↦ (p.1, p.2 != c)) = fairBoolProdMeasure := by
  cases c
  · simp [Measure.map_id']
  · dsimp only [fairBoolProdMeasure]
    have hmap : (fun p : Bool × Bool ↦ (p.1, p.2 != true)) = Prod.map id (! ·) := by
      ext ⟨a, b⟩ <;> simp
    rw [hmap, ← Measure.map_prod_map _ _ measurable_id (measurable_of_countable _),
      Measure.map_id, fairBoolMeasure_map_not]

private lemma fairBoolProdMeasure_map_fst :
    fairBoolProdMeasure.map Prod.fst = fairBoolMeasure := by
  dsimp only [fairBoolProdMeasure]
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma isTwoSidedErgodic_of_semiconj_pi {β E : Type*} [MeasurableSpace β]
    [MeasurableSpace E] (μ : Measure β) [IsProbabilityMeasure μ] (Z : ℤ → (ℤ → β) → E)
    (hZ : ∀ t : ℤ, Measurable (Z t))
    (hcomm : ∀ (ω : ℤ → β) (t : ℤ), Z t (ProbabilityTheory.intShift β ω) = Z (t + 1) ω) :
    IsTwoSidedErgodic Z (Measure.infinitePi fun _ : ℤ ↦ μ) := by
  rw [isTwoSidedErgodic_iff]
  refine ⟨hZ, ?_⟩
  let Φ : (ℤ → β) → (ℤ → E) := fun ω t ↦ Z t ω
  have hΦ : Measurable Φ := Measurable.of_eval hZ
  have hmp : MeasurePreserving Φ (Measure.infinitePi fun _ : ℤ ↦ μ)
      ((Measure.infinitePi fun _ : ℤ ↦ μ).map Φ) := ⟨hΦ, rfl⟩
  have herg := ProbabilityTheory.ergodic_intShift_infinitePi_const μ
  refine hmp.ergodic_of_ergodic_semiconj herg ProbabilityTheory.measurable_intShift ?_
  intro ω; ext t; exact hcomm ω t

private lemma map_restrict_prodMk_eq_prod_of_indep_local {Ω α β : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[m] X) (hY : Measurable Y)
    (hindep : ProbabilityTheory.Indep (mβ.comap Y) m μ) {A : Set Ω}
    (hA : MeasurableSet[m] A) :
    (μ.restrict A).map (fun ω ↦ (X ω, Y ω)) = ((μ.restrict A).map X).prod (μ.map Y) := by
  have hX' : Measurable X := hX.mono hm le_rfl
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  simp only [Measure.map_apply (hX'.prodMk hY) (hs.prod ht), Measure.map_apply hX' hs,
    Measure.map_apply hY ht, Measure.restrict_apply' (hm A hA), Set.mk_preimage_prod]
  rw [mul_comm, ← (ProbabilityTheory.Indep_iff _ _ μ).1 hindep _ _ ⟨t, ht, rfl⟩
    ((hX hs).inter hA)]
  congr 1; ac_rfl

private lemma measurable_prod_of_countable {γ δ α : Type*} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [Countable γ] [MeasurableSpace δ] [MeasurableSpace α]
    {g : γ → δ → α} (hg : ∀ w, Measurable (g w)) :
    Measurable (fun p : γ × δ ↦ g p.1 p.2) := by
  intro s hs
  have hpre : (fun p : γ × δ ↦ g p.1 p.2) ⁻¹' s = ⋃ w : γ, ({w} ×ˢ (g w ⁻¹' s)) := by
    ext ⟨a, b⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun w ↦ (measurableSet_singleton w).prod (hg w hs)

private lemma condDistrib_ae_eq_of_indep_flip {Ω E γ δ : Type*} {mV : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
    [StandardBorelSpace E] [MeasurableSpace γ] [MeasurableSingletonClass γ] [Countable γ]
    [MeasurableSpace δ] {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    (hmV_le : mV ≤ mΩ) {l : ℕ}
    {U : Ω → Fin l → E} (hU_meas : Measurable U)
    {W : Ω → γ} (hW_meas : Measurable[mV] W)
    {Y : Ω → δ} (hY_meas : Measurable Y)
    (hind : ProbabilityTheory.Indep (MeasurableSpace.comap Y inferInstance) mV P)
    (T : γ → δ → δ) (hT_meas : ∀ w, Measurable (T w))
    (hT_mp : ∀ w, MeasurePreserving (T w) (P.map Y) (P.map Y))
    (φ : γ → δ → Fin l → E) (hφ_meas : ∀ w, Measurable (φ w))
    (hU_eq : ∀ ω, U ω = φ (W ω) (T (W ω) (Y ω))) :
    (@ProbabilityTheory.condDistrib Ω Ω (Fin l → E) inferInstance inferInstance inferInstance
        mΩ (mV ⊓ mΩ) U id P inferInstance) =ᵐ[P]
      (fun ω ↦ (P.map Y).map (φ (W ω))) ∧
      (@Measure.map Ω (Fin l → E) mΩ inferInstance U P) =
        ((@Measure.map Ω γ mΩ inferInstance W P).prod (P.map Y)).map
          (fun p : γ × δ ↦ φ p.1 p.2) := by
  let κ₀ : γ → Measure (Fin l → E) := fun w ↦ (P.map Y).map (φ w)
  have hW_inf : @Measurable Ω γ (mV ⊓ mΩ) _ W := hW_meas.mono (le_inf le_rfl hmV_le) le_rfl
  have hW_mΩ : Measurable W := hW_meas.mono hmV_le le_rfl
  let κ : @ProbabilityTheory.Kernel Ω (Fin l → E) (mV ⊓ mΩ) inferInstance :=
    @ProbabilityTheory.Kernel.mk Ω (Fin l → E) (mV ⊓ mΩ) inferInstance (fun ω ↦ κ₀ (W ω))
      (@Measure.measurable_of_measurable_coe (Fin l → E) Ω inferInstance (mV ⊓ mΩ) _ fun s _ ↦
        (measurable_of_countable fun w ↦ κ₀ w s).comp hW_inf)
  have : @ProbabilityTheory.IsFiniteKernel Ω (Fin l → E) (mV ⊓ mΩ) inferInstance κ := by
    refine @ProbabilityTheory.IsFiniteKernel.mk Ω (Fin l → E) (mV ⊓ mΩ) inferInstance κ
      ⟨1, ENNReal.one_lt_top, ?_⟩
    intro ω
    change κ₀ (W ω) Set.univ ≤ 1
    have hP_Y : IsProbabilityMeasure (P.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure ((P.map Y).map (φ (W ω))) :=
      (Measure.isProbabilityMeasure_map_iff (μ := P.map Y)
        (hφ_meas (W ω)).aemeasurable).mpr hP_Y
    simp
  have hid_meas : @Measurable Ω Ω mΩ (mV ⊓ mΩ) id :=
    (@measurable_id Ω (mV ⊓ mΩ)).mono inf_le_right le_rfl
  have hWY_meas : Measurable (fun ω ↦ (W ω, Y ω)) := hW_mΩ.prodMk hY_meas
  have hind_inf : ProbabilityTheory.Indep (MeasurableSpace.comap Y inferInstance) (mV ⊓ mΩ) P :=
    ProbabilityTheory.indep_of_indep_of_le_right hind inf_le_left
  have hcompProd : @Measure.map Ω (Ω × (Fin l → E)) mΩ ((mV ⊓ mΩ).prod inferInstance)
      (fun ω ↦ (id ω, U ω)) P = (@Measure.map Ω Ω mΩ (mV ⊓ mΩ) id P) ⊗ₘ κ := by
    have hprod_meas : @Measurable Ω (Ω × (Fin l → E)) mΩ ((mV ⊓ mΩ).prod inferInstance)
        (fun ω ↦ (id ω, U ω)) :=
      @Measurable.prodMk Ω mΩ Ω (Fin l → E) (mV ⊓ mΩ) inferInstance id U hid_meas hU_meas
    have hprod_aemeas :=
      @Measurable.aemeasurable Ω (Ω × (Fin l → E)) mΩ ((mV ⊓ mΩ).prod inferInstance) _ P
        hprod_meas
    have hprod_prob : IsProbabilityMeasure (@Measure.map Ω (Ω × (Fin l → E)) mΩ
        ((mV ⊓ mΩ).prod inferInstance) (fun ω ↦ (id ω, U ω)) P) :=
      (@Measure.isProbabilityMeasure_map_iff Ω (Ω × (Fin l → E)) mΩ
        ((mV ⊓ mΩ).prod inferInstance) P _ hprod_aemeas).mpr inferInstance
    have : IsFiniteMeasure (@Measure.map Ω (Ω × (Fin l → E)) mΩ ((mV ⊓ mΩ).prod inferInstance)
        (fun ω ↦ (id ω, U ω)) P) := inferInstance
    refine @Measure.ext_prod Ω (Fin l → E) (mV ⊓ mΩ) inferInstance _ _ _ fun {A} {B} hA hB ↦ ?_
    rw [@Measure.map_apply Ω (Ω × (Fin l → E)) mΩ ((mV ⊓ mΩ).prod inferInstance) P
      (fun ω ↦ (id ω, U ω)) hprod_meas (A ×ˢ B) (hA.prod hB)]
    have hpre : (fun ω ↦ (id ω, U ω)) ⁻¹' (A ×ˢ B) = U ⁻¹' B ∩ A := by
      ext ω; simp [and_comm]
    rw [hpre, ← Measure.restrict_apply (hU_meas hB)]
    let S_B : Set (γ × δ) := {p | φ p.1 (T p.1 p.2) ∈ B}
    have hS_B : MeasurableSet S_B :=
      measurable_prod_of_countable (fun w ↦ (hφ_meas w).comp (hT_meas w)) hB
    have hU_pre : U ⁻¹' B = (fun ω ↦ (W ω, Y ω)) ⁻¹' S_B := by
      ext ω; simp [S_B, hU_eq ω]
    have hprod_res : (P.restrict A).map (fun ω ↦ (W ω, Y ω)) =
        ((P.restrict A).map W).prod (P.map Y) :=
      map_restrict_prodMk_eq_prod_of_indep_local inf_le_right hW_inf hY_meas hind_inf hA
    have hLHS : (P.restrict A) (U ⁻¹' B) = ∫⁻ ω in A, κ ω B ∂P := by
      rw [hU_pre, ← Measure.map_apply hWY_meas hS_B, hprod_res, Measure.prod_apply hS_B]
      have hsec : ∀ w : γ, (P.map Y) (Prod.mk w ⁻¹' S_B) = κ₀ w B := fun w ↦ by
        have h1 : Prod.mk w ⁻¹' S_B = T w ⁻¹' (φ w ⁻¹' B) := rfl
        rw [h1, ← Measure.map_apply (hT_meas w) (hφ_meas w hB), (hT_mp w).map_eq,
          ← Measure.map_apply (hφ_meas w) hB]
      simp_rw [hsec]
      rw [lintegral_map (measurable_of_countable fun w ↦ κ₀ w B) hW_mΩ]
      rfl
    have hid_aemeas :=
      @Measurable.aemeasurable Ω Ω mΩ (mV ⊓ mΩ) id P hid_meas
    have hmap_id_prob : IsProbabilityMeasure (@Measure.map Ω Ω mΩ (mV ⊓ mΩ) id P) :=
      (@Measure.isProbabilityMeasure_map_iff Ω Ω mΩ (mV ⊓ mΩ) P id hid_aemeas).mpr inferInstance
    have hRHS : ((@Measure.map Ω Ω mΩ (mV ⊓ mΩ) id P) ⊗ₘ κ) (A ×ˢ B) = ∫⁻ ω in A, κ ω B ∂P := by
      rw [Measure.compProd_apply_prod (mα := mV ⊓ mΩ) hA hB,
        ← lintegral_indicator (m := mV ⊓ mΩ) hA,
        @lintegral_map Ω Ω mΩ (mV ⊓ mΩ) P _ id ((κ.measurable_coe hB).indicator hA) hid_meas]
      dsimp only [id_eq]
      exact @lintegral_indicator Ω mΩ P A ((inf_le_right : mV ⊓ mΩ ≤ mΩ) A hA) (fun a ↦ κ a B)
    exact hLHS.trans hRHS.symm
  refine ⟨?_, ?_⟩
  · exact @ae_of_ae_map Ω Ω mΩ (mV ⊓ mΩ) P id
      (@Measurable.aemeasurable Ω Ω mΩ (mV ⊓ mΩ) id P hid_meas) _
      (ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
        (mα := mΩ) (mβ := mV ⊓ mΩ) (μ := P) (X := id) (Y := U) (κ := κ)
        hid_meas hU_meas hcompProd)
  · ext B hB
    rw [Measure.map_apply hU_meas hB]
    let S_B : Set (γ × δ) := {p | φ p.1 (T p.1 p.2) ∈ B}
    have hS_B : MeasurableSet S_B :=
      measurable_prod_of_countable (fun w ↦ (hφ_meas w).comp (hT_meas w)) hB
    have hU_pre : U ⁻¹' B = (fun ω ↦ (W ω, Y ω)) ⁻¹' S_B := by
      ext ω; simp [S_B, hU_eq ω]
    have hprod_univ : P.map (fun ω ↦ (W ω, Y ω)) = (P.map W).prod (P.map Y) := by
      simpa using map_restrict_prodMk_eq_prod_of_indep_local inf_le_right hW_inf hY_meas hind_inf
        MeasurableSet.univ
    rw [hU_pre, ← Measure.map_apply hWY_meas hS_B, hprod_univ, Measure.prod_apply hS_B,
      Measure.map_apply (measurable_prod_of_countable hφ_meas) hB,
      Measure.prod_apply (measurable_prod_of_countable hφ_meas hB)]
    refine lintegral_congr fun w ↦ ?_
    have h1 : Prod.mk w ⁻¹' S_B = T w ⁻¹' (φ w ⁻¹' B) := rfl
    rw [h1, ← Measure.map_apply (hT_meas w) (hφ_meas w hB), (hT_mp w).map_eq]
    rfl

private lemma tauPairCoeff_eq_zero_of_const_condDistrib {Ω E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [StandardBorelSpace E] {mΩ : MeasurableSpace Ω}
    {mV : MeasurableSpace Ω} {l : ℕ} {U : Ω → Fin l → E} {P : @Measure Ω mΩ}
    [IsProbabilityMeasure P] (ν : Measure (Fin l → E))
    (hκ : (@ProbabilityTheory.condDistrib Ω Ω (Fin l → E) inferInstance inferInstance inferInstance
        mΩ (mV ⊓ mΩ) U id P inferInstance) =ᵐ[P] fun _ ↦ ν)
    (hmap : @Measure.map Ω (Fin l → E) mΩ inferInstance U P = ν) :
    tauPairCoeff mV U P = 0 := by
  rw [tauPairCoeff_def]
  have hzero : (fun ω ↦ ⨆ (h : {h : (Fin l → E) → ℝ // InLambdaOne E h}),
      ENNReal.ofReal |(∫ x, h.1 x ∂(@ProbabilityTheory.condDistrib Ω Ω (Fin l → E)
        inferInstance inferInstance inferInstance mΩ (mV ⊓ mΩ) U id P inferInstance ω)) -
        ∫ x, h.1 x ∂(@Measure.map Ω (Fin l → E) mΩ inferInstance U P)|) =ᵐ[P] fun _ ↦ 0 := by
    filter_upwards [hκ] with ω hω
    exact le_antisymm (iSup_le fun h ↦ by simp [hω, hmap]) zero_le
  rw [lintegral_congr_ae hzero, lintegral_zero]

/-- Necessity of `‖g₁‖_∞ ≤ 1` in `tau_ge_theta_of_bdd_one` (`L731` / Definition 2.1):
without `∀ x, |g₁ x| ≤ 1`, a stationary ergodic bounded `ℤ → Bool`-driven process can violate
`|cov[g₁ ∘ Z_s, g₂ ∘ Z_t; P]| ≤ v * l1TupleLip g₂ * (tauCoeff Z P r).toReal`. -/
theorem tau_ge_theta_without_bdd_one_false :
    ∃ (P : Measure (ℤ → Bool)) (Z : ℤ → (ℤ → Bool) → ℝ) (hP : IsProbabilityMeasure P),
      IsTwoSidedStationary Z P ∧ IsTwoSidedErgodic Z P ∧
      (∀ t ω, |Z t ω| ≤ 101) ∧
      ∃ (u v r : ℕ) (g₁ : (Fin u → ℝ) → ℝ) (g₂ : (Fin v → ℝ) → ℝ)
        (s : Fin u → ℤ) (t : Fin v → ℤ),
        1 ≤ u ∧ 1 ≤ v ∧ InLambdaOne ℝ g₁ ∧ InLambdaOne ℝ g₂ ∧
        Monotone s ∧ StrictMono t ∧ (∀ i j, s i + (r : ℤ) ≤ t j) ∧
        (v : ℝ) * l1TupleLip g₂ * (@tauCoeff (ℤ → Bool) _ ℝ _ _ _ Z P hP r).toReal <
          |cov[fun ω ↦ g₁ (fun i ↦ Z (s i) ω), fun ω ↦ g₂ (fun j ↦ Z (t j) ω); P]| := by
  let P : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ fairBoolMeasure
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let ξ : ℤ → (ℤ → Bool) → ℝ := fun t ω ↦ if ω t then 1 else -1
  let Z : ℤ → (ℤ → Bool) → ℝ := fun t ω ↦ 100 * ξ t ω + ξ (t - 1) ω
  have hξ_meas : ∀ t, Measurable (ξ t) := fun t ↦
    (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (measurable_pi_apply t)
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦
    (measurable_const.mul (hξ_meas t)).add (hξ_meas (t - 1))
  have hZ_bdd : ∀ t ω, |Z t ω| ≤ 101 := fun t ω ↦ by
    dsimp only [Z, ξ]; cases ω t <;> cases ω (t - 1) <;> norm_num
  have hZ_erg : IsTwoSidedErgodic Z P :=
    isTwoSidedErgodic_of_semiconj_pi fairBoolMeasure Z hZ_meas fun ω t ↦ by
      simp only [Z, ξ, ProbabilityTheory.intShift_apply]
      simp only [show t - 1 + 1 = t by ring, add_sub_cancel_right]
      by_cases h1 : ω (t + 1) = true <;> by_cases h2 : ω t = true <;> simp [h1, h2]
  have hZ_stat : IsTwoSidedStationary Z P := hZ_erg.isTwoSidedStationary
  let clip101 : ℝ → ℝ := fun a ↦ max (-101) (min 101 a)
  have hclip_lip : ∀ a b : ℝ, |clip101 a - clip101 b| ≤ |a - b| := fun a b ↦ by
    dsimp only [clip101]
    simp only [max_comm (-101 : ℝ)]
    exact (abs_max_sub_max_le_abs (min 101 a) (min 101 b) (-101)).trans
      (by simpa using abs_min_sub_min_le_max (101 : ℝ) a (101 : ℝ) b)
  have hclip_bdd : ∀ a : ℝ, |clip101 a| ≤ 101 := fun a ↦ by
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclip_id : ∀ a : ℝ, |a| ≤ 101 → clip101 a = a := fun a ha ↦ by
    rcases abs_le.mp ha with ⟨ha1, ha2⟩
    dsimp only [clip101]
    rw [min_eq_right ha2, max_eq_right ha1]
  let g₁ : (Fin 1 → ℝ) → ℝ := fun x ↦ clip101 (x 0)
  have hg₁ : InLambdaOne ℝ g₁ := by
    rw [inLambdaOne_iff]
    refine ⟨⟨101, fun x ↦ hclip_bdd (x 0)⟩, fun x y ↦ ?_⟩
    simpa [l1TupleDist_def] using hclip_lip (x 0) (y 0)
  let s : Fin 1 → ℤ := ![0]
  let t : Fin 1 → ℤ := ![1]
  have hs : Monotone s := fun a b _ ↦ by fin_cases a; fin_cases b; rfl
  have ht : StrictMono t := fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (by decide)
  have hst : ∀ i j : Fin 1, s i + (1 : ℤ) ≤ t j := fun i j ↦ by
    fin_cases i; fin_cases j; simp [s, t]
  have hg_Z : ∀ (k : ℤ) (ω : ℤ → Bool), g₁ (fun _ : Fin 1 ↦ Z k ω) = Z k ω := fun k ω ↦
    hclip_id (Z k ω) (hZ_bdd k ω)
  have hξ_mem : ∀ k, MemLp (ξ k) 2 P := fun k ↦
    MemLp.of_bound (hξ_meas k).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      dsimp only [ξ]; cases ω k <;> norm_num)
  have hξ_int : ∀ k, ∫ ω, ξ k ω ∂P = 0 := fun k ↦ by
    have hmap : P.map (fun ω ↦ ω k) = fairBoolMeasure := Measure.infinitePi_map_eval _ k
    let fn : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else -1
    have hm : Measurable fn := measurable_of_countable fn
    have hint : ∫ b, fn b ∂(P.map fun ω ↦ ω k) = ∫ ω, fn (ω k) ∂P :=
      integral_map (measurable_pi_apply k).aemeasurable hm.aestronglyMeasurable
    rw [hmap, integral_fairBoolMeasure] at hint
    change ∫ ω, fn (ω k) ∂P = 0
    rw [← hint]
    dsimp only [fn]
    norm_num
  have hξ_sq : ∀ k, ∫ ω, ξ k ω * ξ k ω ∂P = 1 := fun k ↦ by
    have hmap : P.map (fun ω ↦ ω k) = fairBoolMeasure := Measure.infinitePi_map_eval _ k
    let fn : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else -1) * (if b then (1 : ℝ) else -1)
    have hm : Measurable fn := measurable_of_countable fn
    have hint : ∫ b, fn b ∂(P.map fun ω ↦ ω k) = ∫ ω, fn (ω k) ∂P :=
      integral_map (measurable_pi_apply k).aemeasurable hm.aestronglyMeasurable
    rw [hmap, integral_fairBoolMeasure] at hint
    change ∫ ω, fn (ω k) ∂P = 1
    rw [← hint]
    dsimp only [fn]
    norm_num
  have hξ_indep : ProbabilityTheory.iIndepFun ξ P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ↦ fairBoolMeasure)).comp
      (fun _ ↦ fun b : Bool ↦ if b then (1 : ℝ) else -1) fun _ ↦ measurable_of_countable _
  have hcov_pair : ∀ {a b : ℤ}, a ≠ b → cov[ξ a, ξ b; P] = 0 := fun hab ↦
    (hξ_indep.indepFun hab).covariance_eq_zero (hξ_mem _) (hξ_mem _)
  have hcov_self : ∀ k, cov[ξ k, ξ k; P] = 1 := fun k ↦ by
    rw [ProbabilityTheory.covariance_eq_sub (hξ_mem k) (hξ_mem k), hξ_int k]
    simpa [Pi.mul_apply] using hξ_sq k
  have hcov_eq : cov[fun ω ↦ g₁ (fun i ↦ Z (s i) ω), fun ω ↦ g₁ (fun j ↦ Z (t j) ω); P] =
      100 := by
    have hs' : ∀ ω, (fun i : Fin 1 ↦ Z (s i) ω) = fun _ ↦ Z 0 ω := fun ω ↦ by
      funext i; fin_cases i; rfl
    have ht' : ∀ ω, (fun j : Fin 1 ↦ Z (t j) ω) = fun _ ↦ Z 1 ω := fun ω ↦ by
      funext j; fin_cases j; rfl
    have hs0 : (fun ω ↦ g₁ (fun i ↦ Z (s i) ω)) = (100 : ℝ) • ξ 0 + ξ (-1) := by
      ext ω; rw [hs' ω, hg_Z 0 ω]; simp [Z, smul_eq_mul]
    have ht0 : (fun ω ↦ g₁ (fun j ↦ Z (t j) ω)) = (100 : ℝ) • ξ 1 + ξ 0 := by
      ext ω; rw [ht' ω, hg_Z 1 ω]; simp [Z, smul_eq_mul]
    rw [hs0, ht0,
      ProbabilityTheory.covariance_add_left ((hξ_mem 0).const_smul (100 : ℝ)) (hξ_mem (-1))
        (((hξ_mem 1).const_smul (100 : ℝ)).add (hξ_mem 0)),
      ProbabilityTheory.covariance_add_right ((hξ_mem 0).const_smul (100 : ℝ))
        ((hξ_mem 1).const_smul (100 : ℝ)) (hξ_mem 0),
      ProbabilityTheory.covariance_add_right (hξ_mem (-1))
        ((hξ_mem 1).const_smul (100 : ℝ)) (hξ_mem 0),
      ProbabilityTheory.covariance_smul_left, ProbabilityTheory.covariance_smul_right,
      ProbabilityTheory.covariance_smul_left, ProbabilityTheory.covariance_smul_right,
      hcov_pair (by decide : (0 : ℤ) ≠ 1), hcov_self 0,
      hcov_pair (by decide : (-1 : ℤ) ≠ 1), hcov_pair (by decide : (-1 : ℤ) ≠ 0)]
    norm_num
  have htau_le : tauCoeff Z P 1 ≤ 2 := by
    rw [tauCoeff_def]
    refine iSup₂_le fun l hl ↦ iSup₂_le fun i t' ↦ iSup₂_le fun ht' hit' ↦ ?_
    have hm_past_eq : twoSidedPastSigma Z i = ProbabilityTheory.innovationFiltration Bool i := by
      refine le_antisymm ?_ ?_
      · rw [twoSidedPastSigma_def, ProbabilityTheory.innovationFiltration_def]
        refine iSup₂_le fun k hk ↦ (Measurable.comap_le ?_)
        refine (measurable_const.mul ?_).add ?_
        · exact (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
            (TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun k (x : ℤ → Bool) ↦ x k)
              (Set.mem_Iic.mpr hk))
        · exact (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
            (TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun k (x : ℤ → Bool) ↦ x k)
              (Set.mem_Iic.mpr (by omega)))
      · rw [ProbabilityTheory.innovationFiltration_def, TauCeti.Probability.blockSigma_def]
        refine iSup₂_le fun k hk ↦ ?_
        have hk_rec : (fun ω : ℤ → Bool ↦ ω k) =
            (fun r : ℝ ↦ decide (0 < r)) ∘ Z k := by
          ext ω; dsimp only [Function.comp_apply, Z, ξ]
          cases ω k <;> cases ω (k - 1) <;> norm_num
        rw [hk_rec]
        have hm_comp : Measurable (fun r : ℝ ↦ decide (0 < r)) := by
          rw [show (fun r : ℝ ↦ decide (0 < r)) = fun r ↦ if 0 < r then true else false from by
            ext r; by_cases h : 0 < r <;> simp [h]]
          exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
        calc MeasurableSpace.comap ((fun r : ℝ ↦ decide (0 < r)) ∘ Z k) inferInstance
            = MeasurableSpace.comap (Z k)
                (MeasurableSpace.comap (fun r : ℝ ↦ decide (0 < r)) inferInstance) :=
              (MeasurableSpace.comap_comp).symm
          _ ≤ MeasurableSpace.comap (Z k) inferInstance :=
              MeasurableSpace.comap_mono hm_comp.comap_le
          _ ≤ twoSidedPastSigma Z i := by
              rw [twoSidedPastSigma_def]
              exact le_iSup₂_of_le k hk le_rfl
    let U : (ℤ → Bool) → Fin l → ℝ := fun ω a ↦ Z (t' a) ω
    have hU_meas : Measurable U := Measurable.of_eval fun a ↦ hZ_meas (t' a)
    let W : (ℤ → Bool) → Bool := fun ω ↦ ω i
    have hW_meas : Measurable[twoSidedPastSigma Z i] W := by
      rw [hm_past_eq, ProbabilityTheory.innovationFiltration_def]
      exact TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun k (x : ℤ → Bool) ↦ x k) (Set.mem_Iic.mpr le_rfl)
    let Y : (ℤ → Bool) → (Set.Ioi i → Bool) := (Set.Ioi i).domRestrict
    have hY_meas : Measurable Y := Set.measurable_restrict (Set.Ioi i)
    have hind : ProbabilityTheory.Indep (MeasurableSpace.comap Y inferInstance)
        (twoSidedPastSigma Z i) P := by
      have hY_comap : MeasurableSpace.comap Y inferInstance =
          ProbabilityTheory.futureInnovationFiltration Bool i := by
        rw [ProbabilityTheory.futureInnovationFiltration_def,
          TauCeti.Probability.blockSigma_eq_comap_restrict]
        rfl
      rw [hm_past_eq, hY_comap]
      exact (ProbabilityTheory.indep_innovationFiltration_futureInnovationFiltration
        (fun _ : ℤ ↦ fairBoolMeasure) i).symm
    have ht_gt : ∀ a : Fin l, i < t' a := fun a ↦ by
      have h0 : i + 1 ≤ t' ⟨0, hl⟩ := hit'
      have h1 : t' ⟨0, hl⟩ ≤ t' a := ht'.monotone (Nat.zero_le a.1)
      omega
    let φ : Bool → (Set.Ioi i → Bool) → Fin l → ℝ := fun b y a ↦
      100 * (if y ⟨t' a, ht_gt a⟩ then 1 else -1) +
        if h : t' a - 1 = i then (if b then 1 else -1)
        else (if y ⟨t' a - 1, lt_of_le_of_ne (by have := ht_gt a; omega) (Ne.symm h)⟩ then 1
          else -1)
    have hφ_meas : ∀ b, Measurable (φ b) := fun b ↦ Measurable.of_eval fun a ↦ by
      dsimp only [φ]
      refine (measurable_const.mul
        ((measurable_of_countable (fun c : Bool ↦ if c then (1 : ℝ) else -1)).comp
          (measurable_pi_apply _))).add ?_
      by_cases h : t' a - 1 = i
      · simp only [h, ↓reduceDIte]
        exact measurable_const
      · simp only [h, ↓reduceDIte]
        exact (measurable_of_countable (fun c : Bool ↦ if c then (1 : ℝ) else -1)).comp
          (measurable_pi_apply _)
    have hU_eq : ∀ ω, U ω = φ (W ω) (Y ω) := fun ω ↦ by
      ext a
      dsimp only [U, Z, ξ, φ, W, Y, Set.domRestrict]
      by_cases h : t' a - 1 = i
      · rw [dite_eq_left h]
        by_cases h1 : ω (t' a) = true <;> by_cases h2 : ω i = true <;> simp [h, h1, h2]
      · rw [dite_eq_right h]
        by_cases h1 : ω (t' a) = true <;> by_cases h2 : ω (t' a - 1) = true <;> simp [h1, h2]
    have hmV_le : twoSidedPastSigma Z i ≤ (inferInstance : MeasurableSpace (ℤ → Bool)) := by
      rw [hm_past_eq]; exact ProbabilityTheory.innovationFiltration_le Bool i
    obtain ⟨hκ, hmapU⟩ := condDistrib_ae_eq_of_indep_flip hmV_le hU_meas hW_meas hY_meas hind
      (fun _ ↦ id) (fun _ ↦ measurable_id) (fun _ ↦ MeasurePreserving.id _) φ hφ_meas hU_eq
    have hW_map : P.map W = fairBoolMeasure := Measure.infinitePi_map_eval _ i
    have hν_prob : IsProbabilityMeasure (P.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
    have hpair_le : tauPairCoeff (twoSidedPastSigma Z i) U P ≤ 2 := by
      rw [tauPairCoeff_def]
      refine (lintegral_mono_ae (g := fun _ ↦ 2) ?_).trans (by simp)
      filter_upwards [hκ] with ω hω
      rw [hω]
      refine iSup_le fun h ↦ (ENNReal.ofReal_le_ofReal (q := (2 : ℝ)) ?_).trans (by norm_num)
      obtain ⟨B, hB⟩ := (inLambdaOne_iff.mp h.2).1
      have hh_cont : Continuous h.1 := continuous_of_inLambdaOne h.2
      let fh : Bool → ℝ := fun b ↦ ∫ y, h.1 (φ b y) ∂(P.map Y)
      have hfh_int : ∀ b, Integrable (fun y ↦ h.1 (φ b y)) (P.map Y) := fun b ↦
        Integrable.of_bound (hh_cont.measurable.comp (hφ_meas b)).aestronglyMeasurable B
          (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hB _)
      have hI1 : ∫ x, h.1 x ∂((P.map Y).map (φ (W ω))) = fh (W ω) :=
        integral_map (hφ_meas (W ω)).aemeasurable hh_cont.measurable.aestronglyMeasurable
      have hint_prod : Integrable (fun p : Bool × (Set.Ioi i → Bool) ↦ h.1 (φ p.1 p.2))
          ((P.map W).prod (P.map Y)) :=
        Integrable.of_bound
          (hh_cont.measurable.comp (measurable_prod_of_countable hφ_meas)).aestronglyMeasurable
          B (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hB _)
      have hI2 : ∫ x, h.1 x ∂(P.map U) = ∫ b, fh b ∂fairBoolMeasure := by
        rw [hmapU, integral_map (measurable_prod_of_countable hφ_meas).aemeasurable
            hh_cont.measurable.aestronglyMeasurable,
          integral_prod (fun p : Bool × (Set.Ioi i → Bool) ↦ h.1 (φ p.1 p.2)) hint_prod,
          hW_map]
      have hdist_le : ∀ y : Set.Ioi i → Bool, l1TupleDist (φ true y) (φ false y) ≤ 2 := fun y ↦ by
        rw [l1TupleDist_def]
        have hsum_step : ∀ a : Fin l,
            ‖φ true y a - φ false y a‖ ≤ if t' a = i + 1 then (2 : ℝ) else 0 := fun a ↦ by
          dsimp only [φ]
          by_cases h : t' a - 1 = i
          · have hta : t' a = i + 1 := by omega
            simp [hta]
            norm_num
          · have hta : t' a ≠ i + 1 := by omega
            simp [h, hta]
        calc ∑ a : Fin l, ‖φ true y a - φ false y a‖
            ≤ ∑ a : Fin l, (if t' a = i + 1 then (2 : ℝ) else 0) :=
              Finset.sum_le_sum fun a _ ↦ hsum_step a
          _ ≤ 2 := by
              by_cases hex : ∃ a₀ : Fin l, t' a₀ = i + 1
              · obtain ⟨a₀, ha₀⟩ := hex
                rw [Finset.sum_eq_single a₀]
                · simp [ha₀]
                · intro a _ ha
                  have hne : t' a ≠ i + 1 := ha₀ ▸ ht'.injective.ne ha
                  simp [hne]
                · intro hmem; exact absurd (Finset.mem_univ a₀) hmem
              · push Not at hex
                simp [hex]
      have hdiff_tf : |fh true - fh false| ≤ 2 := by
        dsimp only [fh]
        rw [← integral_sub (hfh_int true) (hfh_int false)]
        refine abs_integral_le_integral_abs.trans ?_
        have hpt : ∀ y, |h.1 (φ true y) - h.1 (φ false y)| ≤ 2 := fun y ↦
          ((inLambdaOne_iff.mp h.2).2 _ _).trans (hdist_le y)
        exact (integral_mono ((hfh_int true).sub (hfh_int false)).abs (integrable_const 2)
          hpt).trans (by simp)
      have hdiff_bb : ∀ b b' : Bool, |fh b - fh b'| ≤ 2 := fun b b' ↦ by
        cases b <;> cases b'
        · simp
        · rw [abs_sub_comm]; exact hdiff_tf
        · exact hdiff_tf
        · simp
      have hconst : ∫ _ : Bool, fh (W ω) ∂fairBoolMeasure = fh (W ω) := by
        rw [integral_fairBoolMeasure]; ring
      rw [hI1, hI2, ← hconst,
        ← integral_sub (integrable_const _) (Integrable.of_finite (μ := fairBoolMeasure) (f := fh))]
      refine abs_integral_le_integral_abs.trans ?_
      exact (integral_mono
        ((integrable_const _).sub (Integrable.of_finite (μ := fairBoolMeasure) (f := fh))).abs
        (integrable_const 2) fun b' ↦ hdiff_bb (W ω) b').trans (by simp)
    have hl_ge : (1 : ℝ≥0∞) ≤ (l : ℝ≥0∞) := by exact_mod_cast hl
    calc (l : ℝ≥0∞)⁻¹ * tauPairCoeff (twoSidedPastSigma Z i) U P
        ≤ 1⁻¹ * 2 := mul_le_mul (ENNReal.inv_le_inv.mpr hl_ge) hpair_le (by simp) (by simp)
      _ = 2 := by simp
  refine ⟨P, Z, hP_prob, hZ_stat, hZ_erg, hZ_bdd, 1, 1, 1, g₁, g₁, s, t,
    le_rfl, le_rfl, hg₁, hg₁, hs, ht, hst, ?_⟩
  have htoReal : (tauCoeff Z P 1).toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono (by simp) htau_le
  have hLip_le : l1TupleLip g₁ ≤ 1 := l1TupleLip_le_one_of_inLambdaOne hg₁
  rw [hcov_eq, show |(100 : ℝ)| = 100 by norm_num]
  simp only [Nat.cast_one, one_mul]
  nlinarith [l1TupleLip_nonneg g₁, ENNReal.toReal_nonneg (a := tauCoeff Z P 1)]

/-- Necessity of `StrictMono t` in `tau_ge_theta_of_bdd_one` (`L731` / Definition 2.1):
if `t` is merely `Monotone` (repeating a coordinate), then a stationary ergodic bounded process
with `g₁ ∈ Λ₁` satisfying `‖g₁‖_∞ ≤ 1` and `g₂ ∈ Λ₁` can violate
`|cov[g₁ ∘ Z_s, g₂ ∘ Z_t; P]| ≤ v * l1TupleLip g₂ * (tauCoeff Z P r).toReal`. -/
theorem tau_ge_theta_monotone_false :
    ∃ (P : Measure (ℤ → Bool × Bool))
      (Z : ℤ → (ℤ → Bool × Bool) → EuclideanSpace ℝ (Fin 3))
      (hP : IsProbabilityMeasure P),
      IsTwoSidedStationary Z P ∧ IsTwoSidedErgodic Z P ∧
      (∀ t ω, ‖Z t ω‖ ≤ 102) ∧
      ∃ (u v r : ℕ) (g₁ : (Fin u → EuclideanSpace ℝ (Fin 3)) → ℝ)
        (g₂ : (Fin v → EuclideanSpace ℝ (Fin 3)) → ℝ)
        (s : Fin u → ℤ) (t : Fin v → ℤ),
        1 ≤ u ∧ 1 ≤ v ∧ InLambdaOne _ g₁ ∧ (∀ x, |g₁ x| ≤ 1) ∧ InLambdaOne _ g₂ ∧
        Monotone s ∧ Monotone t ∧ (∀ i j, s i + (r : ℤ) ≤ t j) ∧
        (v : ℝ) * l1TupleLip g₂ *
            (@tauCoeff (ℤ → Bool × Bool) _ (EuclideanSpace ℝ (Fin 3)) _ _ _ Z P hP r).toReal <
          |cov[fun ω ↦ g₁ (fun i ↦ Z (s i) ω), fun ω ↦ g₂ (fun j ↦ Z (t j) ω); P]| := by
  let P : Measure (ℤ → Bool × Bool) := Measure.infinitePi fun _ : ℤ ↦ fairBoolProdMeasure
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let Z : ℤ → (ℤ → Bool × Bool) → EuclideanSpace ℝ (Fin 3) := fun t ω ↦
    !₂[if (ω t).1 then 1 else -1, if (ω t).2 then 1 else 0,
      100 * if ((ω (t - 1)).2 != (ω (t - 12)).1) then 1 else 0]
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦ by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun j ↦ ?_)
    fin_cases j
    · exact (measurable_of_countable (fun p : Bool × Bool ↦ if p.1 then (1 : ℝ) else -1)).comp
        (measurable_pi_apply t)
    · exact (measurable_of_countable (fun p : Bool × Bool ↦ if p.2 then (1 : ℝ) else 0)).comp
        (measurable_pi_apply t)
    · refine measurable_const.mul ?_
      have hpair : Measurable (fun ω : ℤ → Bool × Bool ↦ (ω (t - 1), ω (t - 12))) :=
        (measurable_pi_apply (t - 1)).prodMk (measurable_pi_apply (t - 12))
      exact (measurable_of_countable
        (fun q : (Bool × Bool) × (Bool × Bool) ↦ if (q.1.2 != q.2.1) then (1 : ℝ) else 0)).comp
        hpair
  have hZ_bdd : ∀ t ω, ‖Z t ω‖ ≤ 102 := fun t ω ↦ by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [Fin.sum_univ_three]
    have h0 : ‖Z t ω 0‖ ^ 2 ≤ 1 := by
      simp only [Z, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
      cases (ω t).1 <;> norm_num
    have h1 : ‖Z t ω 1‖ ^ 2 ≤ 1 := by
      simp only [Z, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      cases (ω t).2 <;> norm_num
    have h2 : ‖Z t ω 2‖ ^ 2 ≤ 10000 := by
      simp only [Z, Matrix.cons_val_two, Real.norm_eq_abs, sq_abs]
      cases ((ω (t - 1)).2 != (ω (t - 12)).1) <;> norm_num
    linarith
  have hZ_erg : IsTwoSidedErgodic Z P :=
    isTwoSidedErgodic_of_semiconj_pi fairBoolProdMeasure Z hZ_meas fun ω t ↦ by
      simp only [Z, ProbabilityTheory.intShift_apply]
      congr 1
      ext j
      fin_cases j
      · rfl
      · rfl
      · simp only [show t - 1 + 1 = t by ring, add_sub_cancel_right,
          show t - 12 + 1 = t + 1 - 12 by ring]
        by_cases h1 : (ω t).2 = true <;> by_cases h2 : (ω (t + 1 - 12)).1 = true <;>
          simp [h1, h2]
  have hZ_stat : IsTwoSidedStationary Z P := hZ_erg.isTwoSidedStationary
  let g₁ : (Fin 1 → EuclideanSpace ℝ (Fin 3)) → ℝ := fun x ↦ max (-1) (min 1 (x 0 0))
  have hg₁_bdd : ∀ x, |g₁ x| ≤ 1 := fun x ↦ by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hg₁ : InLambdaOne _ g₁ := by
    rw [inLambdaOne_iff]
    refine ⟨⟨1, hg₁_bdd⟩, fun x y ↦ ?_⟩
    have h1 : |g₁ x - g₁ y| ≤ |x 0 0 - y 0 0| := by
      dsimp only [g₁]
      simp only [max_comm (-1 : ℝ)]
      exact (abs_max_sub_max_le_abs (min 1 (x 0 0)) (min 1 (y 0 0)) (-1)).trans
        (by simpa using abs_min_sub_min_le_max (1 : ℝ) (x 0 0) (1 : ℝ) (y 0 0))
    have h2 : |x 0 0 - y 0 0| ≤ ‖x 0 - y 0‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x 0 - y 0) 0
    simpa [l1TupleDist_def] using h1.trans h2
  let g₂ : (Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ := fun z ↦
    2 * |max 0 (min 1 (((z 0) 1 + (z 1) 1) / 2)) - max 0 (min 1 ((z 2) 2 / 100))|
  have hg₂ : InLambdaOne _ g₂ := by
    rw [inLambdaOne_iff]
    refine ⟨⟨2, fun z ↦ ?_⟩, fun z z' ↦ ?_⟩
    · let a := max (0 : ℝ) (min 1 (((z 0) 1 + (z 1) 1) / 2))
      let b := max (0 : ℝ) (min 1 ((z 2) 2 / 100))
      have ha0 : 0 ≤ a := le_max_left _ _
      have ha1 : a ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hb0 : 0 ≤ b := le_max_left _ _
      have hb1 : b ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_abs]
      have hab : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · let a := max (0 : ℝ) (min 1 (((z 0) 1 + (z 1) 1) / 2))
      let a' := max (0 : ℝ) (min 1 (((z' 0) 1 + (z' 1) 1) / 2))
      let b := max (0 : ℝ) (min 1 ((z 2) 2 / 100))
      let b' := max (0 : ℝ) (min 1 ((z' 2) 2 / 100))
      have ha : |a - a'| ≤ (1 / 2 : ℝ) * (‖z 0 - z' 0‖ + ‖z 1 - z' 1‖) := by
        have hcl : |a - a'| ≤ |((z 0) 1 + (z 1) 1) / 2 - ((z' 0) 1 + (z' 1) 1) / 2| := by
          dsimp only [a, a']
          simp only [max_comm (0 : ℝ)]
          have hmin : |min (1 : ℝ) (((z 0) 1 + (z 1) 1) / 2) -
              min (1 : ℝ) (((z' 0) 1 + (z' 1) 1) / 2)| ≤
              |((z 0) 1 + (z 1) 1) / 2 - ((z' 0) 1 + (z' 1) 1) / 2| := by
            simpa using abs_min_sub_min_le_max (1 : ℝ) (((z 0) 1 + (z 1) 1) / 2)
              (1 : ℝ) (((z' 0) 1 + (z' 1) 1) / 2)
          exact (abs_max_sub_max_le_abs (min 1 (((z 0) 1 + (z 1) 1) / 2))
            (min 1 (((z' 0) 1 + (z' 1) 1) / 2)) (0 : ℝ)).trans hmin
        have hlin : |((z 0) 1 + (z 1) 1) / 2 - ((z' 0) 1 + (z' 1) 1) / 2| ≤
            (1 / 2 : ℝ) * (‖z 0 - z' 0‖ + ‖z 1 - z' 1‖) := by
          rw [show ((z 0) 1 + (z 1) 1) / 2 - ((z' 0) 1 + (z' 1) 1) / 2 =
              (1 / 2 : ℝ) * (((z 0 - z' 0) 1) + ((z 1 - z' 1) 1)) by simp; ring,
            abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have p0 : |(z 0 - z' 0) 1| ≤ ‖z 0 - z' 0‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z 0 - z' 0) 1
          have p1 : |(z 1 - z' 1) 1| ≤ ‖z 1 - z' 1‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z 1 - z' 1) 1
          nlinarith [abs_add_le ((z 0 - z' 0) 1) ((z 1 - z' 1) 1)]
        exact hcl.trans hlin
      have hb : |b - b'| ≤ (1 / 2 : ℝ) * ‖z 2 - z' 2‖ := by
        have hcl : |b - b'| ≤ |(z 2) 2 / 100 - (z' 2) 2 / 100| := by
          dsimp only [b, b']
          simp only [max_comm (0 : ℝ)]
          have hmin : |min (1 : ℝ) ((z 2) 2 / 100) - min (1 : ℝ) ((z' 2) 2 / 100)| ≤
              |(z 2) 2 / 100 - (z' 2) 2 / 100| := by
            simpa using abs_min_sub_min_le_max (1 : ℝ) ((z 2) 2 / 100)
              (1 : ℝ) ((z' 2) 2 / 100)
          exact (abs_max_sub_max_le_abs (min 1 ((z 2) 2 / 100))
            (min 1 ((z' 2) 2 / 100)) (0 : ℝ)).trans hmin
        have p2 : |(z 2 - z' 2) 2| ≤ ‖z 2 - z' 2‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z 2 - z' 2) 2
        rw [show (z 2) 2 / 100 - (z' 2) 2 / 100 = (1 / 100 : ℝ) * ((z 2 - z' 2) 2) by simp; ring,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)] at hcl
        nlinarith [norm_nonneg (z 2 - z' 2)]
      calc |g₂ z - g₂ z'|
          = 2 * |(|a - b|) - (|a' - b'|)| := by
              rw [show g₂ z - g₂ z' = 2 * (|a - b| - |a' - b'|) by
                  dsimp only [g₂, a, b, a', b']; ring,
                abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * |(a - b) - (a' - b')| :=
              mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (by norm_num)
        _ ≤ 2 * (|a - a'| + |b - b'|) := by
              rw [show (a - b) - (a' - b') = (a - a') - (b - b') by ring]
              exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
        _ ≤ 2 * ((1 / 2 : ℝ) * (‖z 0 - z' 0‖ + ‖z 1 - z' 1‖) + (1 / 2 : ℝ) * ‖z 2 - z' 2‖) := by
              linarith
        _ = l1TupleDist z z' := by
              rw [l1TupleDist_def, Fin.sum_univ_three]; ring
  let s : Fin 1 → ℤ := ![0]
  let t : Fin 3 → ℤ := ![11, 11, 12]
  have hs : Monotone s := fun a b _ ↦ by fin_cases a; fin_cases b; rfl
  have ht : Monotone t := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  have hst : ∀ i : Fin 1, ∀ j : Fin 3, s i + (11 : ℤ) ≤ t j := fun i j ↦ by
    fin_cases i; fin_cases j <;> simp [s, t]
  let X0 : (ℤ → Bool × Bool) → ℝ := fun ω ↦ if (ω 0).1 then 1 else -1
  have hg1_eq : (fun ω ↦ g₁ (fun i ↦ Z (s i) ω)) = X0 := by
    ext ω
    dsimp only [g₁, X0]
    rw [show s 0 = 0 from rfl]
    dsimp only [Z]
    simp only [Matrix.cons_val_zero]
    by_cases h0 : (ω 0).1 = true <;> simp [h0]
  have hg2_eq : (fun ω ↦ g₂ (fun j ↦ Z (t j) ω)) = fun ω ↦ 1 + X0 ω := by
    ext ω
    dsimp only [g₂, X0]
    rw [show t 0 = 11 from rfl, show t 1 = 11 from rfl, show t 2 = 12 from rfl]
    dsimp only [Z]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      show (12 : ℤ) - 1 = 11 by norm_num, show (12 : ℤ) - 12 = 0 by norm_num]
    by_cases h0 : (ω 0).1 = true <;> by_cases h11 : (ω 11).2 = true <;> simp [h0, h11] <;> norm_num
  have hX0_meas : Measurable X0 :=
    (measurable_of_countable (fun p : Bool × Bool ↦ if p.1 then (1 : ℝ) else -1)).comp
      (measurable_pi_apply 0)
  have hX0_mem : MemLp X0 2 P := MemLp.of_bound hX0_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by dsimp only [X0]; cases (ω 0).1 <;> norm_num)
  have hX0_map : P.map (fun ω : ℤ → Bool × Bool ↦ (ω 0).1) = fairBoolMeasure := by
    have h1 : (fun ω : ℤ → Bool × Bool ↦ (ω 0).1) = Prod.fst ∘ fun ω ↦ ω 0 := rfl
    rw [h1, ← Measure.map_map measurable_fst (measurable_pi_apply 0), Measure.infinitePi_map_eval,
      fairBoolProdMeasure_map_fst]
  have hX0_int : ∫ ω, X0 ω ∂P = 0 := by
    let fn : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else -1
    have hm : Measurable fn := measurable_of_countable fn
    have hint : ∫ b, fn b ∂(P.map fun ω : ℤ → Bool × Bool ↦ (ω 0).1) =
        ∫ ω, fn (ω 0).1 ∂P :=
      integral_map (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
        hm.aestronglyMeasurable
    rw [hX0_map, integral_fairBoolMeasure] at hint
    change ∫ ω, fn (ω 0).1 ∂P = 0
    rw [← hint]
    dsimp only [fn]
    norm_num
  have hX0_sq : ∫ ω, X0 ω * X0 ω ∂P = 1 := by
    let fn : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else -1) * (if b then (1 : ℝ) else -1)
    have hm : Measurable fn := measurable_of_countable fn
    have hint : ∫ b, fn b ∂(P.map fun ω : ℤ → Bool × Bool ↦ (ω 0).1) =
        ∫ ω, fn (ω 0).1 ∂P :=
      integral_map (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
        hm.aestronglyMeasurable
    rw [hX0_map, integral_fairBoolMeasure] at hint
    change ∫ ω, fn (ω 0).1 ∂P = 1
    rw [← hint]
    dsimp only [fn]
    norm_num
  have hcov_eq :
      cov[fun ω ↦ g₁ (fun i ↦ Z (s i) ω), fun ω ↦ g₂ (fun j ↦ Z (t j) ω); P] = 1 := by
    rw [hg1_eq, hg2_eq,
      ProbabilityTheory.covariance_const_add_right (hX0_mem.integrable one_le_two),
      ProbabilityTheory.covariance_eq_sub hX0_mem hX0_mem, hX0_int]
    simpa [Pi.mul_apply] using hX0_sq
  have htau_le : tauCoeff Z P 11 ≤ 1 / 4 := by
    rw [tauCoeff_def]
    refine iSup₂_le fun l hl ↦ iSup₂_le fun i t' ↦ iSup₂_le fun ht' hit' ↦ ?_
    have hm_past_eq :
        twoSidedPastSigma Z i = ProbabilityTheory.innovationFiltration (Bool × Bool) i := by
      refine le_antisymm ?_ ?_
      · rw [twoSidedPastSigma_def, ProbabilityTheory.innovationFiltration_def]
        refine iSup₂_le fun k hk ↦ (Measurable.comap_le ?_)
        let m := TauCeti.Probability.blockSigma (fun k (x : ℤ → Bool × Bool) ↦ x k) (Set.Iic i)
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp
          ((@measurable_pi_iff (ℤ → Bool × Bool) (Fin 3) (fun _ ↦ ℝ) m inferInstance _).mpr
            fun j ↦ ?_)
        fin_cases j
        · exact (measurable_of_countable (fun p : Bool × Bool ↦ if p.1 then (1 : ℝ) else -1)).comp
            (TauCeti.Probability.measurable_blockSigma_of_mem
              (Z := fun k (x : ℤ → Bool × Bool) ↦ x k) (Set.mem_Iic.mpr hk))
        · exact (measurable_of_countable (fun p : Bool × Bool ↦ if p.2 then (1 : ℝ) else 0)).comp
            (TauCeti.Probability.measurable_blockSigma_of_mem
              (Z := fun k (x : ℤ → Bool × Bool) ↦ x k) (Set.mem_Iic.mpr hk))
        · let g3 : (Bool × Bool) × (Bool × Bool) → ℝ := fun q ↦
            if (q.1.2 != q.2.1) then 1 else 0
          have hg3 : Measurable g3 := measurable_of_countable g3
          have hpair : Measurable[m] (fun x : ℤ → Bool × Bool ↦ (x (k - 1), x (k - 12))) :=
            @Measurable.prodMk (ℤ → Bool × Bool) m (Bool × Bool) (Bool × Bool)
              inferInstance inferInstance _ _
              (TauCeti.Probability.measurable_blockSigma_of_mem
                (Z := fun k (x : ℤ → Bool × Bool) ↦ x k) (Set.mem_Iic.mpr (by omega)))
              (TauCeti.Probability.measurable_blockSigma_of_mem
                (Z := fun k (x : ℤ → Bool × Bool) ↦ x k) (Set.mem_Iic.mpr (by omega)))
          exact measurable_const.mul (hg3.comp hpair)
      · rw [ProbabilityTheory.innovationFiltration_def, TauCeti.Probability.blockSigma_def]
        refine iSup₂_le fun k hk ↦ ?_
        let recFn : EuclideanSpace ℝ (Fin 3) → Bool × Bool :=
          fun z ↦ (decide (0 < z 0), decide (0 < z 1))
        have hk_rec : (fun ω : ℤ → Bool × Bool ↦ ω k) = recFn ∘ Z k := by
          ext ω
          · dsimp only [Function.comp_apply, recFn, Z]
            simp only [Matrix.cons_val_zero]
            by_cases h1 : (ω k).1 = true <;> simp [h1]
          · dsimp only [Function.comp_apply, recFn, Z]
            simp only [Matrix.cons_val_one]
            by_cases h2 : (ω k).2 = true <;> simp [h2]
        rw [hk_rec]
        have hm_0 : Measurable (fun r : ℝ ↦ decide (0 < r)) := by
          rw [show (fun r : ℝ ↦ decide (0 < r)) = fun r ↦ if 0 < r then true else false from by
            ext r; by_cases h : 0 < r <;> simp [h]]
          exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
        have hm_comp : Measurable recFn :=
          (hm_0.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable).prodMk
            (hm_0.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).measurable)
        calc MeasurableSpace.comap (recFn ∘ Z k) inferInstance
            = MeasurableSpace.comap (Z k) (MeasurableSpace.comap recFn inferInstance) :=
              (MeasurableSpace.comap_comp).symm
          _ ≤ MeasurableSpace.comap (Z k) inferInstance :=
              MeasurableSpace.comap_mono hm_comp.comap_le
          _ ≤ twoSidedPastSigma Z i := by
              rw [twoSidedPastSigma_def]
              exact le_iSup₂_of_le k hk le_rfl
    let U : (ℤ → Bool × Bool) → Fin l → EuclideanSpace ℝ (Fin 3) := fun ω a ↦ Z (t' a) ω
    have hU_meas : Measurable U := Measurable.of_eval fun a ↦ hZ_meas (t' a)
    let W : (ℤ → Bool × Bool) → Bool × Bool := fun ω ↦ ((ω (i - 1)).1, (ω i).1)
    have hW_meas : Measurable[twoSidedPastSigma Z i] W := by
      rw [hm_past_eq, ProbabilityTheory.innovationFiltration_def]
      exact @Measurable.prodMk (ℤ → Bool × Bool)
        (TauCeti.Probability.blockSigma (fun k (x : ℤ → Bool × Bool) ↦ x k) (Set.Iic i))
        Bool Bool inferInstance inferInstance _ _
        ((measurable_of_countable (fun p : Bool × Bool ↦ p.1)).comp
          (TauCeti.Probability.measurable_blockSigma_of_mem
            (Z := fun k (x : ℤ → Bool × Bool) ↦ x k) (Set.mem_Iic.mpr (by omega))))
        ((measurable_of_countable (fun p : Bool × Bool ↦ p.1)).comp
          (TauCeti.Probability.measurable_blockSigma_of_mem
            (Z := fun k (x : ℤ → Bool × Bool) ↦ x k) (Set.mem_Iic.mpr le_rfl)))
    let Y : (ℤ → Bool × Bool) → (Set.Ioi i → Bool × Bool) := (Set.Ioi i).domRestrict
    have hY_meas : Measurable Y := Set.measurable_restrict (Set.Ioi i)
    have hind : ProbabilityTheory.Indep (MeasurableSpace.comap Y inferInstance)
        (twoSidedPastSigma Z i) P := by
      have hY_comap : MeasurableSpace.comap Y inferInstance =
          ProbabilityTheory.futureInnovationFiltration (Bool × Bool) i := by
        rw [ProbabilityTheory.futureInnovationFiltration_def,
          TauCeti.Probability.blockSigma_eq_comap_restrict]
        rfl
      rw [hm_past_eq, hY_comap]
      exact (ProbabilityTheory.indep_innovationFiltration_futureInnovationFiltration
        (fun _ : ℤ ↦ fairBoolProdMeasure) i).symm
    have hmV_le : twoSidedPastSigma Z i ≤ (inferInstance : MeasurableSpace (ℤ → Bool × Bool)) := by
      rw [hm_past_eq]; exact ProbabilityTheory.innovationFiltration_le (Bool × Bool) i
    have hY_law : P.map Y = Measure.infinitePi fun _ : Set.Ioi i ↦ fairBoolProdMeasure := by
      dsimp only [P, Y]
      exact Measure.infinitePi_map_restrict' (fun _ : ℤ ↦ fairBoolProdMeasure)
    have hflip_mp : ∀ (m : ℤ) (c : Bool),
        MeasurePreserving (fun y (k : Set.Ioi i) ↦
          if k.1 = m then ((y k).1, (y k).2 != c) else y k) (P.map Y) (P.map Y) := fun m c ↦ by
      rw [hY_law]
      let f : Set.Ioi i → Bool × Bool → Bool × Bool := fun k p ↦
        if k.1 = m then (p.1, p.2 != c) else p
      have hf_meas : ∀ k, Measurable (f k) := fun k ↦ measurable_of_countable (f k)
      refine ⟨Measurable.of_eval fun k ↦ (hf_meas k).comp (measurable_pi_apply k), ?_⟩
      change (Measure.infinitePi fun _ : Set.Ioi i ↦ fairBoolProdMeasure).map
          (fun y k ↦ f k (y k)) =
        Measure.infinitePi fun _ : Set.Ioi i ↦ fairBoolProdMeasure
      rw [Measure.infinitePi_map_pi (fun _ : Set.Ioi i ↦ fairBoolProdMeasure) hf_meas]
      congr 1; funext k
      dsimp only [f]
      split_ifs
      · exact fairBoolProdMeasure_map_flipSnd c
      · exact Measure.map_id
    have ht_gt : ∀ a : Fin l, i < t' a := fun a ↦ by
      have h0 : i + 11 ≤ t' ⟨0, hl⟩ := hit'
      have h1 : t' ⟨0, hl⟩ ≤ t' a := ht'.monotone (Nat.zero_le a.1)
      omega
    have ht_ge11 : ∀ a : Fin l, i + 11 ≤ t' a := fun a ↦
      hit'.trans (ht'.monotone (Fin.le_def.mpr (Nat.zero_le a.1)))
    have ht1_gt : ∀ a : Fin l, i < t' a - 1 := fun a ↦ by
      have := ht_ge11 a; omega
    have ht12_gt : ∀ a : Fin l, t' a ≠ i + 11 → t' a ≠ i + 12 → i < t' a - 12 :=
      fun a h11 h12 ↦ by
        have := ht_ge11 a; omega
    let T₁₀ : Bool → (Set.Ioi i → Bool × Bool) → (Set.Ioi i → Bool × Bool) :=
      fun b₁ y k ↦ if k.1 = i + 10 then ((y k).1, (y k).2 != b₁) else y k
    let T₁₁ : Bool → (Set.Ioi i → Bool × Bool) → (Set.Ioi i → Bool × Bool) :=
      fun b₂ y k ↦ if k.1 = i + 11 then ((y k).1, (y k).2 != b₂) else y k
    have hT₁₀_meas : ∀ b₁, Measurable (T₁₀ b₁) := fun b₁ ↦
      Measurable.of_eval fun k ↦
        (measurable_of_countable (fun p : Bool × Bool ↦
          if k.1 = i + 10 then (p.1, p.2 != b₁) else p)).comp (measurable_pi_apply k)
    have hT₁₁_meas : ∀ b₂, Measurable (T₁₁ b₂) := fun b₂ ↦
      Measurable.of_eval fun k ↦
        (measurable_of_countable (fun p : Bool × Bool ↦
          if k.1 = i + 11 then (p.1, p.2 != b₂) else p)).comp (measurable_pi_apply k)
    have hT₁₀_mp : ∀ b₁, MeasurePreserving (T₁₀ b₁) (P.map Y) (P.map Y) := fun b₁ ↦
      hflip_mp (i + 10) b₁
    have hT₁₁_mp : ∀ b₂, MeasurePreserving (T₁₁ b₂) (P.map Y) (P.map Y) := fun b₂ ↦
      hflip_mp (i + 11) b₂
    have hT₁₀_fst : ∀ b₁ y k, (T₁₀ b₁ y k).1 = (y k).1 := fun b₁ y k ↦ by
      dsimp only [T₁₀]; split_ifs <;> rfl
    have hT₁₁_fst : ∀ b₂ y k, (T₁₁ b₂ y k).1 = (y k).1 := fun b₂ y k ↦ by
      dsimp only [T₁₁]; split_ifs <;> rfl
    let φ₁ : Bool → (Set.Ioi i → Bool × Bool) → Fin l → EuclideanSpace ℝ (Fin 3) :=
      fun b₂ y a ↦
        !₂[if (y ⟨t' a, ht_gt a⟩).1 then 1 else -1,
          if (y ⟨t' a, ht_gt a⟩).2 then 1 else 0,
          100 * if ((y ⟨t' a - 1, ht1_gt a⟩).2 !=
            (if h11 : t' a = i + 11 then false
            else if h12 : t' a = i + 12 then b₂
            else (y ⟨t' a - 12, ht12_gt a h11 h12⟩).1)) then 1 else 0]
    have hφ₁_meas : ∀ b₂, Measurable (φ₁ b₂) := fun b₂ ↦ Measurable.of_eval fun a ↦ by
      dsimp only [φ₁]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun j ↦ ?_)
      fin_cases j
      · exact (measurable_of_countable (fun p : Bool × Bool ↦ if p.1 then (1 : ℝ) else -1)).comp
          (measurable_pi_apply _)
      · exact (measurable_of_countable (fun p : Bool × Bool ↦ if p.2 then (1 : ℝ) else 0)).comp
          (measurable_pi_apply _)
      · refine measurable_const.mul ?_
        by_cases h11 : t' a = i + 11
        · simp_rw [dite_eq_left h11]
          exact (measurable_of_countable
            (fun p : Bool × Bool ↦ if (p.2 != false) then (1 : ℝ) else 0)).comp
            (measurable_pi_apply _)
        · by_cases h12 : t' a = i + 12
          · simp_rw [dite_eq_right h11, dite_eq_left h12]
            exact (measurable_of_countable
              (fun p : Bool × Bool ↦ if (p.2 != b₂) then (1 : ℝ) else 0)).comp
              (measurable_pi_apply _)
          · simp_rw [dite_eq_right h11, dite_eq_right h12]
            let g3 : (Bool × Bool) × (Bool × Bool) → ℝ := fun q ↦
              if (q.1.2 != q.2.1) then 1 else 0
            have hpair : Measurable fun y : Set.Ioi i → Bool × Bool ↦
                (y ⟨t' a - 1, ht1_gt a⟩, y ⟨t' a - 12, ht12_gt a h11 h12⟩) :=
              (measurable_pi_apply _).prodMk (measurable_pi_apply _)
            exact (measurable_of_countable g3).comp hpair
    by_cases hboth : (i + 11 ∈ Set.range t') ∧ (i + 12 ∈ Set.range t')
    · rcases hboth with ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩
      have ha₁₂ : a₁ ≠ a₂ := fun heq ↦ by
        have : i + 11 = i + 12 := ha₁.symm.trans (heq ▸ ha₂)
        omega
      have hl2 : 2 ≤ l := by
        have hcard : 1 < (Finset.univ : Finset (Fin l)).card :=
          Finset.one_lt_card_iff.mpr ⟨a₁, a₂, Finset.mem_univ _, Finset.mem_univ _, ha₁₂⟩
        have h1l : 1 < l := by simpa using hcard
        omega
      have hU_eq : ∀ ω, U ω = φ₁ (W ω).2 (T₁₀ (W ω).1 (Y ω)) := fun ω ↦ by
        funext a
        dsimp only [U, Z, φ₁]
        apply congrArg (WithLp.toLp 2)
        funext j
        fin_cases j
        · dsimp only [Matrix.cons_val_zero]
          refine congrArg (fun b : Bool ↦ if b then (1 : ℝ) else -1) ?_
          rw [hT₁₀_fst]; rfl
        · dsimp only [Matrix.cons_val_one]
          refine congrArg (fun b : Bool ↦ if b then (1 : ℝ) else 0) ?_
          have hne10 : t' a ≠ i + 10 := by
            have := ht_ge11 a; omega
          have hT10_a : T₁₀ (W ω).1 (Y ω) ⟨t' a, ht_gt a⟩ = Y ω ⟨t' a, ht_gt a⟩ := by
            dsimp only [T₁₀]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hne10
          rw [hT10_a]; rfl
        · dsimp only [Matrix.cons_val_two]
          refine congrArg (fun b : Bool ↦ (100 : ℝ) * if b then 1 else 0) ?_
          by_cases h11 : t' a = i + 11
          · rw [dite_eq_left h11]
            have hT10_a1 : (T₁₀ (W ω).1 (Y ω) ⟨t' a - 1, ht1_gt a⟩).2 =
                ((ω (i + 10)).2 != (ω (i - 1)).1) := by
              dsimp only [T₁₀, W, Y, Set.domRestrict]
              rw [ite_eq_left_iff.mpr fun _ ↦ by omega]
              rw [show t' a - 1 = i + 10 by omega]
            rw [hT10_a1, show t' a - 1 = i + 10 by omega, show t' a - 12 = i - 1 by omega]
            cases ((ω (i + 10)).2 != (ω (i - 1)).1) <;> rfl
          · by_cases h12 : t' a = i + 12
            · rw [dite_eq_right h11, dite_eq_left h12]
              have hT10_a1 : (T₁₀ (W ω).1 (Y ω) ⟨t' a - 1, ht1_gt a⟩).2 = (ω (t' a - 1)).2 := by
                dsimp only [T₁₀, Y, Set.domRestrict]
                rw [ite_eq_right_iff.mpr fun h ↦ by omega]
              rw [hT10_a1]
              dsimp only [W]
              rw [show t' a - 12 = i by omega]
            · rw [dite_eq_right h11, dite_eq_right h12, hT₁₀_fst]
              have hT10_a1 : (T₁₀ (W ω).1 (Y ω) ⟨t' a - 1, ht1_gt a⟩).2 = (ω (t' a - 1)).2 := by
                dsimp only [T₁₀, Y, Set.domRestrict]
                rw [ite_eq_right_iff.mpr fun h ↦ by omega]
              rw [hT10_a1]; rfl
      obtain ⟨hκ, hmapU⟩ := condDistrib_ae_eq_of_indep_flip hmV_le hU_meas hW_meas hY_meas hind
        (fun w ↦ T₁₀ w.1) (fun w ↦ hT₁₀_meas w.1) (fun w ↦ hT₁₀_mp w.1)
        (fun w ↦ φ₁ w.2) (fun w ↦ hφ₁_meas w.2) hU_eq
      have hW_snd : (P.map W).map Prod.snd = fairBoolMeasure := by
        rw [Measure.map_map measurable_snd (hW_meas.mono hmV_le le_rfl)]
        have hcomp : Prod.snd ∘ W = Prod.fst ∘ fun ω : ℤ → Bool × Bool ↦ ω i := rfl
        rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply i),
          Measure.infinitePi_map_eval, fairBoolProdMeasure_map_fst]
      have hν_prob : IsProbabilityMeasure (P.map Y) :=
        (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
      have hpair_le : tauPairCoeff (twoSidedPastSigma Z i) U P ≤ 1 / 2 := by
        rw [tauPairCoeff_def]
        refine (lintegral_mono_ae (g := fun _ ↦ 1 / 2) ?_).trans (by simp)
        filter_upwards [hκ] with ω hω
        rw [hω]
        have h12 : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
        refine iSup_le fun h ↦ (ENNReal.ofReal_le_ofReal (q := (1 / 2 : ℝ)) ?_).trans_eq h12
        obtain ⟨B, hB⟩ := (inLambdaOne_iff.mp h.2).1
        have hh_cont : Continuous h.1 := continuous_of_inLambdaOne h.2
        let fh : Bool → ℝ := fun b ↦ ∫ y, h.1 (φ₁ b y) ∂(P.map Y)
        have hfh_int : ∀ b, Integrable (fun y ↦ h.1 (φ₁ b y)) (P.map Y) := fun b ↦
          Integrable.of_bound (hh_cont.measurable.comp (hφ₁_meas b)).aestronglyMeasurable B
            (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hB _)
        have hI1 : ∫ x, h.1 x ∂((P.map Y).map (φ₁ (W ω).2)) = fh (W ω).2 :=
          integral_map (hφ₁_meas (W ω).2).aemeasurable hh_cont.measurable.aestronglyMeasurable
        have hφ_prod : Measurable (fun p : (Bool × Bool) × (Set.Ioi i → Bool × Bool) ↦
            φ₁ p.1.2 p.2) :=
          measurable_prod_of_countable (γ := Bool × Bool) (δ := Set.Ioi i → Bool × Bool)
            (fun w ↦ hφ₁_meas w.2)
        have hint_prod : Integrable
            (fun p : (Bool × Bool) × (Set.Ioi i → Bool × Bool) ↦ h.1 (φ₁ p.1.2 p.2))
            ((P.map W).prod (P.map Y)) :=
          Integrable.of_bound (hh_cont.measurable.comp hφ_prod).aestronglyMeasurable
            B (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hB _)
        have hI2 : ∫ x, h.1 x ∂(P.map U) =
            (1 / 2 : ℝ) * fh true + (1 / 2 : ℝ) * fh false := by
          rw [hmapU, integral_map hφ_prod.aemeasurable hh_cont.measurable.aestronglyMeasurable,
            integral_prod
              (fun p : (Bool × Bool) × (Set.Ioi i → Bool × Bool) ↦ h.1 (φ₁ p.1.2 p.2))
              hint_prod]
          change ∫ w : Bool × Bool, fh w.2 ∂(P.map W) = _
          rw [← integral_map measurable_snd.aemeasurable
              (measurable_of_countable fh).aestronglyMeasurable,
            hW_snd, integral_fairBoolMeasure]
        have hfh_flip : fh false = ∫ y, h.1 (φ₁ false (T₁₁ true y)) ∂(P.map Y) := by
          dsimp only [fh]
          conv_lhs => rw [← (hT₁₁_mp true).map_eq]
          exact integral_map (hT₁₁_meas true).aemeasurable
            (hh_cont.measurable.comp (hφ₁_meas false)).aestronglyMeasurable
        have hdist_le : ∀ y : Set.Ioi i → Bool × Bool,
            l1TupleDist (φ₁ true y) (φ₁ false (T₁₁ true y)) ≤ 1 := fun y ↦ by
          let idx11 : Set.Ioi i := ⟨i + 11, Set.mem_Ioi.mpr (by omega)⟩
          rw [l1TupleDist_def, Finset.sum_eq_single a₁]
          · dsimp only [φ₁, T₁₁]
            have hdiff : φ₁ true y a₁ - φ₁ false (T₁₁ true y) a₁ =
                !₂[0, (if (y idx11).2 then (1 : ℝ) else 0) -
                  (if !(y idx11).2 then 1 else 0), 0] := by
              dsimp only [φ₁]
              ext j
              fin_cases j
              · rw [PiLp.sub_apply]
                change (if (y ⟨t' a₁, ht_gt a₁⟩).1 then (1 : ℝ) else -1) -
                    (if (T₁₁ true y ⟨t' a₁, ht_gt a₁⟩).1 then 1 else -1) = 0
                rw [hT₁₁_fst, sub_self]
              · rw [PiLp.sub_apply]; dsimp only
                have hy_a1 : y ⟨t' a₁, ht_gt a₁⟩ = y idx11 := congrArg y (Subtype.ext ha₁)
                have hT11_a1 : (T₁₁ true y ⟨t' a₁, ht_gt a₁⟩).2 = !(y idx11).2 := by
                  dsimp only [T₁₁]
                  rw [ite_eq_left_iff.mpr (fun hne ↦ absurd ha₁ hne), hy_a1]
                  cases (y idx11).2 <;> rfl
                rw [hT11_a1, hy_a1]
                rfl
              · rw [PiLp.sub_apply]
                have hT11_a1 : T₁₁ true y ⟨t' a₁ - 1, ht1_gt a₁⟩ =
                    y ⟨t' a₁ - 1, ht1_gt a₁⟩ := by
                  dsimp only [T₁₁]; exact ite_eq_right_iff.mpr fun h ↦ by omega
                refine sub_eq_zero.mpr ?_
                change (100 : ℝ) * (if ((y ⟨t' a₁ - 1, ht1_gt a₁⟩).2 !=
                    if h11 : t' a₁ = i + 11 then false else
                      if h12 : t' a₁ = i + 12 then true else
                        (y ⟨t' a₁ - 12, ht12_gt a₁ h11 h12⟩).1) then 1 else 0) =
                  (100 : ℝ) * (if ((T₁₁ true y ⟨t' a₁ - 1, ht1_gt a₁⟩).2 !=
                    if h11 : t' a₁ = i + 11 then false else
                      if h12 : t' a₁ = i + 12 then false else
                        (T₁₁ true y ⟨t' a₁ - 12, ht12_gt a₁ h11 h12⟩).1) then 1 else 0)
                simp_rw [dite_eq_left ha₁]
                rw [hT11_a1]
            rw [hdiff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Real.norm_eq_abs, norm_zero, sq, mul_zero, zero_add]
            cases (y idx11).2 <;> norm_num
          · intro a _ ha
            have hne11 : t' a ≠ i + 11 := ha₁ ▸ ht'.injective.ne ha
            have heq : φ₁ true y a = φ₁ false (T₁₁ true y) a := by
              dsimp only [φ₁]
              apply congrArg (WithLp.toLp 2)
              funext j; fin_cases j
              · dsimp only [Matrix.cons_val_zero]
                refine congrArg (fun b : Bool ↦ if b then (1 : ℝ) else -1) ?_
                rw [hT₁₁_fst]
              · dsimp only [Matrix.cons_val_one]
                refine congrArg (fun b : Bool ↦ if b then (1 : ℝ) else 0) ?_
                have hT11_a : T₁₁ true y ⟨t' a, ht_gt a⟩ = y ⟨t' a, ht_gt a⟩ := by
                  dsimp only [T₁₁]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne11
                rw [hT11_a]
              · dsimp only [Matrix.cons_val_two]
                refine congrArg (fun b : Bool ↦ (100 : ℝ) * if b then 1 else 0) ?_
                by_cases h11 : t' a = i + 11
                · exact absurd h11 hne11
                · by_cases h12 : t' a = i + 12
                  · simp_rw [dite_eq_right h11, dite_eq_left h12]
                    have hy_a1 : y ⟨t' a - 1, ht1_gt a⟩ = y idx11 :=
                      congrArg y (Subtype.ext (show t' a - 1 = i + 11 by omega))
                    have hT11_a1 : (T₁₁ true y ⟨t' a - 1, ht1_gt a⟩).2 = !(y idx11).2 := by
                      dsimp only [T₁₁]
                      rw [ite_eq_left_iff.mpr (fun _ ↦ by omega), hy_a1]
                      rfl
                    rw [hT11_a1, hy_a1]
                    cases (y idx11).2 <;> rfl
                  · simp_rw [dite_eq_right h11, dite_eq_right h12]
                    rw [hT₁₁_fst]
                    have hT11_a1 : T₁₁ true y ⟨t' a - 1, ht1_gt a⟩ =
                        y ⟨t' a - 1, ht1_gt a⟩ := by
                      dsimp only [T₁₁]; exact ite_eq_right_iff.mpr fun h ↦ by omega
                    rw [hT11_a1]
            simp [heq]
          · intro hmem; exact absurd (Finset.mem_univ a₁) hmem
        have hdiff_tf : |fh true - fh false| ≤ 1 := by
          have h_comp : Integrable (fun y ↦ h.1 (φ₁ false (T₁₁ true y))) (P.map Y) :=
            (hT₁₁_mp true).integrable_comp_of_integrable (hfh_int false)
          rw [hfh_flip]
          dsimp only [fh]
          rw [← integral_sub (hfh_int true) h_comp]
          refine abs_integral_le_integral_abs.trans ?_
          have hpt : ∀ y, |h.1 (φ₁ true y) - h.1 (φ₁ false (T₁₁ true y))| ≤ 1 := fun y ↦
            ((inLambdaOne_iff.mp h.2).2 _ _).trans (hdist_le y)
          exact (integral_mono ((hfh_int true).sub h_comp).abs
            (integrable_const 1) hpt).trans (by simp)
        rw [hI1, hI2]
        cases (W ω).2
        · rw [show fh false - ((1 / 2 : ℝ) * fh true + (1 / 2 : ℝ) * fh false) =
              -(1 / 2 : ℝ) * (fh true - fh false) by ring, abs_mul,
            show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
          linarith
        · rw [show fh true - ((1 / 2 : ℝ) * fh true + (1 / 2 : ℝ) * fh false) =
              (1 / 2 : ℝ) * (fh true - fh false) by ring, abs_mul,
            show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
          linarith
      have hl_ge : (2 : ℝ≥0∞) ≤ (l : ℝ≥0∞) := by exact_mod_cast hl2
      calc (l : ℝ≥0∞)⁻¹ * tauPairCoeff (twoSidedPastSigma Z i) U P
          ≤ (2 : ℝ≥0∞)⁻¹ * (1 / 2 : ℝ≥0∞) :=
            mul_le_mul (ENNReal.inv_le_inv.mpr hl_ge) hpair_le (by simp) (by simp)
        _ = 1 / 4 := by
            simp only [one_div]
            rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
              show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
    · have hnot : ¬ (i + 11 ∈ Set.range t') ∨ ¬ (i + 12 ∈ Set.range t') := by tauto
      let T : Bool × Bool → (Set.Ioi i → Bool × Bool) → (Set.Ioi i → Bool × Bool) :=
        fun w y ↦ if h11 : i + 11 ∈ Set.range t' then T₁₀ w.1 y else T₁₁ w.2 (T₁₀ w.1 y)
      have hT_meas : ∀ w, Measurable (T w) := fun w ↦ by
        dsimp only [T]; split_ifs
        · exact hT₁₀_meas w.1
        · exact (hT₁₁_meas w.2).comp (hT₁₀_meas w.1)
      have hT_mp : ∀ w, MeasurePreserving (T w) (P.map Y) (P.map Y) := fun w ↦ by
        dsimp only [T]; split_ifs
        · exact hT₁₀_mp w.1
        · exact (hT₁₁_mp w.2).comp (hT₁₀_mp w.1)
      have hU_eq : ∀ ω, U ω = φ₁ false (T (W ω) (Y ω)) := fun ω ↦ by
        funext a
        dsimp only [U, Z, φ₁]
        apply congrArg (WithLp.toLp 2)
        funext j
        by_cases h11_mem : i + 11 ∈ Set.range t'
        · have h12_nmem : i + 12 ∉ Set.range t' := by tauto
          have hT_eq : T (W ω) (Y ω) = T₁₀ (W ω).1 (Y ω) := by
            dsimp only [T]; exact dite_eq_left h11_mem
          rw [hT_eq]
          fin_cases j
          · dsimp only [Matrix.cons_val_zero]
            refine congrArg (fun b : Bool ↦ if b then (1 : ℝ) else -1) ?_
            rw [hT₁₀_fst]; rfl
          · dsimp only [Matrix.cons_val_one]
            refine congrArg (fun b : Bool ↦ if b then (1 : ℝ) else 0) ?_
            have hne10 : t' a ≠ i + 10 := by
              have := ht_ge11 a; omega
            have hT10_a : T₁₀ (W ω).1 (Y ω) ⟨t' a, ht_gt a⟩ = Y ω ⟨t' a, ht_gt a⟩ := by
              dsimp only [T₁₀]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne10
            rw [hT10_a]; rfl
          · dsimp only [Matrix.cons_val_two]
            refine congrArg (fun b : Bool ↦ (100 : ℝ) * if b then 1 else 0) ?_
            by_cases h11 : t' a = i + 11
            · rw [dite_eq_left h11]
              have hT10_a1 : (T₁₀ (W ω).1 (Y ω) ⟨t' a - 1, ht1_gt a⟩).2 =
                  ((ω (i + 10)).2 != (ω (i - 1)).1) := by
                dsimp only [T₁₀, W, Y, Set.domRestrict]
                rw [ite_eq_left_iff.mpr fun _ ↦ by omega]
                rw [show t' a - 1 = i + 10 by omega]
              rw [hT10_a1, show t' a - 1 = i + 10 by omega, show t' a - 12 = i - 1 by omega]
              cases ((ω (i + 10)).2 != (ω (i - 1)).1) <;> rfl
            · have hne12 : t' a ≠ i + 12 := fun h ↦ h12_nmem ⟨a, h⟩
              rw [dite_eq_right h11, dite_eq_right hne12, hT₁₀_fst]
              have hT10_a1 : (T₁₀ (W ω).1 (Y ω) ⟨t' a - 1, ht1_gt a⟩).2 = (ω (t' a - 1)).2 := by
                dsimp only [T₁₀, Y, Set.domRestrict]
                rw [ite_eq_right_iff.mpr fun h ↦ by omega]
              rw [hT10_a1]; rfl
        · have hT_eq : T (W ω) (Y ω) = T₁₁ (W ω).2 (T₁₀ (W ω).1 (Y ω)) := by
            dsimp only [T]; exact dite_eq_right h11_mem
          rw [hT_eq]
          have hne11 : t' a ≠ i + 11 := fun h ↦ h11_mem ⟨a, h⟩
          have hne10 : t' a ≠ i + 10 := by
            have := ht_ge11 a; omega
          fin_cases j
          · dsimp only [Matrix.cons_val_zero]
            refine congrArg (fun b : Bool ↦ if b then (1 : ℝ) else -1) ?_
            rw [hT₁₁_fst, hT₁₀_fst]; rfl
          · dsimp only [Matrix.cons_val_one]
            refine congrArg (fun b : Bool ↦ if b then (1 : ℝ) else 0) ?_
            have hT11_a : T₁₁ (W ω).2 (T₁₀ (W ω).1 (Y ω)) ⟨t' a, ht_gt a⟩ =
                T₁₀ (W ω).1 (Y ω) ⟨t' a, ht_gt a⟩ := by
              dsimp only [T₁₁]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne11
            have hT10_a : T₁₀ (W ω).1 (Y ω) ⟨t' a, ht_gt a⟩ = Y ω ⟨t' a, ht_gt a⟩ := by
              dsimp only [T₁₀]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne10
            rw [hT11_a, hT10_a]; rfl
          · dsimp only [Matrix.cons_val_two]
            refine congrArg (fun b : Bool ↦ (100 : ℝ) * if b then 1 else 0) ?_
            by_cases h11 : t' a = i + 11
            · exact absurd h11 hne11
            · by_cases h12 : t' a = i + 12
              · rw [dite_eq_right h11, dite_eq_left h12]
                have hT11_a1 : (T₁₁ (W ω).2 (T₁₀ (W ω).1 (Y ω)) ⟨t' a - 1, ht1_gt a⟩).2 =
                    ((ω (i + 11)).2 != (ω i).1) := by
                  have hT10_a1 : (T₁₀ (W ω).1 (Y ω) ⟨t' a - 1, ht1_gt a⟩).2 =
                      (ω (t' a - 1)).2 := by
                    dsimp only [T₁₀, Y, Set.domRestrict]
                    rw [ite_eq_right_iff.mpr fun h ↦ by omega]
                  dsimp only [T₁₁, W]
                  rw [ite_eq_left_iff.mpr fun _ ↦ by omega, hT10_a1]
                  dsimp only
                  rw [show t' a - 1 = i + 11 by omega]
                rw [hT11_a1, show t' a - 1 = i + 11 by omega, show t' a - 12 = i by omega]
                cases ((ω (i + 11)).2 != (ω i).1) <;> rfl
              · rw [dite_eq_right h11, dite_eq_right h12, hT₁₁_fst, hT₁₀_fst]
                have hT11_a1 : (T₁₁ (W ω).2 (T₁₀ (W ω).1 (Y ω)) ⟨t' a - 1, ht1_gt a⟩).2 =
                    (ω (t' a - 1)).2 := by
                  have hT10_a1 : (T₁₀ (W ω).1 (Y ω) ⟨t' a - 1, ht1_gt a⟩).2 =
                      (ω (t' a - 1)).2 := by
                    dsimp only [T₁₀, Y, Set.domRestrict]
                    rw [ite_eq_right_iff.mpr fun h ↦ by omega]
                  dsimp only [T₁₁]
                  rw [ite_eq_right_iff.mpr fun h ↦ by omega, hT10_a1]
                rw [hT11_a1]; rfl
      obtain ⟨hκ, hmapU⟩ := condDistrib_ae_eq_of_indep_flip hmV_le hU_meas hW_meas hY_meas hind
        T hT_meas hT_mp (fun _ ↦ φ₁ false) (fun _ ↦ hφ₁_meas false) hU_eq
      have hmap_const : P.map U = (P.map Y).map (φ₁ false) := by
        have : IsProbabilityMeasure (P.map W) :=
          (Measure.isProbabilityMeasure_map_iff (hW_meas.mono hmV_le le_rfl).aemeasurable).mpr
            inferInstance
        have : IsProbabilityMeasure (P.map Y) :=
          (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
        have hφ_const : Measurable (fun p : (Bool × Bool) × (Set.Ioi i → Bool × Bool) ↦
            φ₁ false p.2) :=
          measurable_prod_of_countable (γ := Bool × Bool) (δ := Set.Ioi i → Bool × Bool)
            fun _ ↦ hφ₁_meas false
        rw [hmapU]
        ext s hs
        rw [Measure.map_apply hφ_const hs, Measure.prod_apply (hφ_const hs),
          Measure.map_apply (hφ₁_meas false) hs]
        have hpre : ∀ w : Bool × Bool,
            Prod.mk w ⁻¹' ((fun p : (Bool × Bool) × (Set.Ioi i → Bool × Bool) ↦
              φ₁ false p.2) ⁻¹' s) = φ₁ false ⁻¹' s := fun _ ↦ rfl
        simp_rw [hpre]
        rw [lintegral_const, measure_univ, mul_one]
      rw [tauPairCoeff_eq_zero_of_const_condDistrib ((P.map Y).map (φ₁ false)) hκ hmap_const,
        mul_zero]
      exact zero_le
  refine ⟨P, Z, hP_prob, hZ_stat, hZ_erg, hZ_bdd, 1, 3, 11, g₁, g₂, s, t,
    le_rfl, by omega, hg₁, hg₁_bdd, hg₂, hs, ht, hst, ?_⟩
  have htoReal : (tauCoeff Z P 11).toReal ≤ 1 / 4 := by
    have h1 : (1 / 4 : ℝ≥0∞) ≠ ⊤ := by simp
    have h2 := ENNReal.toReal_mono h1 htau_le
    simpa [ENNReal.toReal_div] using h2
  have hLip_le : l1TupleLip g₂ ≤ 1 := l1TupleLip_le_one_of_inLambdaOne hg₂
  rw [hcov_eq, abs_one]
  simp only [Nat.cast_ofNat]
  nlinarith [l1TupleLip_nonneg g₂, ENNReal.toReal_nonneg (a := tauCoeff Z P 11)]

end Section4Counterexamples

end Papers.arxiv_2210_00088
