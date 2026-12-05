module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "Collective behavior
   under catastrophes", arXiv:2211.00751 (v1), https://arxiv.org/abs/2211.00751. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00751.Model
public import Papers.arxiv_2211_00751.Renewal
public import TauCeti.Probability.Process.PathLaw.FiniteMarginals
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Synchronous coupling, stationary distribution, and covariance under catastrophes

Formalization of Sections 1, 3, and 4 of Rinaldo B. Schinazi, *Collective evolution under
catastrophes* (`arXiv:2211.00751`), proved under standard Lean axioms:

* Synchronous coupling & convergence (`catastropheTrajectory_eq_of_exists_catastrophe`,
  `abs_box_prob_sub_le_two_mul_pow`, `theorem_2`, `theorem_2_prefix`, `theorem_2_deterministic`,
  `theorem_2_general`, `theorem_2_general_prefix`).
* Stationary geometric product mixture, invariance via $p u \phi(u) + (1 - p) u = \phi(u)$, and
  uniqueness (`maxUniformMeasure`, `stationaryMeasure`, `stationaryMeasure_box_eq_phiLimit`,
  `ae_mem_Ioo_of_box_eq_phiLimit`, `eq_stationaryMeasure_of_box_eq_phiLimit`, `corollary_1_step`,
  `corollary_1`, `corollary_1_general`, `ae_mem_Ioo_of_stationary`, `stationaryMeasure_unique`,
  `stationaryMeasure_unique_general`).
* Exact formula and strict positivity for the stationary two-site indicator covariance
  (`stationary_indicator_covariance`, `stationary_indicator_covariance_pos`,
  `stationary_indicator_covariance_general`), plus joint non-vacuity witness
  (`theorem_2_and_corollary_1_nonvacuity`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2211_00751

/-! ### Finite-dimensional distributions from i.i.d. uniform initial states -/
/-- The i.i.d. uniform product probability measure on $(0, 1)^{\mathbb{N}}$. -/
noncomputable def iidUniformMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1

/-- Unfolding lemma for `iidUniformMeasure`. -/
theorem iidUniformMeasure_def :
    iidUniformMeasure =
      Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1 := by
  rw [iidUniformMeasure]

instance isProbabilityMeasure_iidUniformMeasure : IsProbabilityMeasure iidUniformMeasure := by
  unfold iidUniformMeasure
  infer_instance

/-- The i.i.d. uniform product probability measure on $(0, 1)^{\mathbb{N} \times \mathbb{N}}$
for the site innovations. -/
noncomputable def innovationArrayMeasure : Measure (ℕ → ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ =>
    TauCeti.Probability.uniformMeasure 0 1

/-- Unfolding lemma for `innovationArrayMeasure`. -/
theorem innovationArrayMeasure_def :
    innovationArrayMeasure =
      Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ =>
        TauCeti.Probability.uniformMeasure 0 1 := by
  rw [innovationArrayMeasure]

instance isProbabilityMeasure_innovationArrayMeasure :
    IsProbabilityMeasure innovationArrayMeasure := by
  unfold innovationArrayMeasure
  infer_instance
private abbrev boxSet {n : ℕ} (ι : Fin n → ℕ) (u : Fin n → ℝ) : Set (ℕ → ℝ) :=
  {η : ℕ → ℝ | ∀ k : Fin n, η (ι k) ≤ u k}
private abbrev trajBoxSet {n : ℕ} (ι : Fin n → ℕ) (u : Fin n → ℝ) (t : ℕ) : Set CanonicalSpace :=
  {ω : CanonicalSpace | ∀ k : Fin n, catastropheTrajectory ω.1 ω.2.1 ω.2.2 t (ι k) ≤ u k}
private theorem map_snd_prod_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [SFinite ν] :
    (μ.prod ν).map Prod.snd = ν := by rw [Measure.map_snd_prod, measure_univ, one_smul]
private theorem map_fst_prod_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] :
    (μ.prod ν).map Prod.fst = μ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
private theorem measurableSet_box {n : ℕ} (ι : Fin n → ℕ) (u : Fin n → ℝ) :
    MeasurableSet (boxSet ι u) := by
  rw [boxSet, Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => (measurable_pi_apply (ι k)) measurableSet_Iic
private theorem measurable_measure_prodMk_left {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [SigmaFinite ν] {S : Set (α × β)} (hS : MeasurableSet S) :
    Measurable (fun a : α => ν (Prod.mk a ⁻¹' S)) := by
  rw [show (fun a => ν (Prod.mk a ⁻¹' S)) = fun a => ∫⁻ b, S.indicator 1 (a, b) ∂ν from
    funext fun a => (lintegral_indicator_one (hS.preimage measurable_prodMk_left)).symm]
  exact Measurable.lintegral_prod_right' (Measurable.indicator measurable_const hS)
private theorem measurableSet_Ioo_pi {ι : Type*} [Countable ι] :
    MeasurableSet {f : ι → ℝ | ∀ i, f i ∈ Ioo (0 : ℝ) 1} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioo
private theorem prod_mem_Icc {n : ℕ} {u : Fin n → ℝ} (hu : ∀ k, u k ∈ Icc (0 : ℝ) 1) :
    0 ≤ ∏ k : Fin n, u k ∧ ∏ k : Fin n, u k ≤ 1 := by
  refine ⟨Finset.prod_nonneg fun k _ => (hu k).1, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]; have h0 := (hu 0).1; have h1 := (hu 0).2
    have ht0 : 0 ≤ ∏ k : Fin n, u k.succ := Finset.prod_nonneg fun k _ => (hu k.succ).1
    have ht1 : ∏ k : Fin n, u k.succ ≤ 1 := ih fun k => hu k.succ; nlinarith
private theorem prod_lt_one_of_mem_Ioo {m : ℕ} {u : Fin (m + 1) → ℝ}
    (hu : ∀ k, u k ∈ Ioo (0 : ℝ) 1) : ∏ k : Fin (m + 1), u k < 1 := by
  induction m with
  | zero => simpa using (hu 0).2
  | succ m ih =>
    rw [Fin.prod_univ_succ]; have ht0 : 0 ≤ ∏ k : Fin (m + 1), u k.succ :=
      Finset.prod_nonneg fun k _ => le_of_lt (hu k.succ).1
    have ht1 : ∏ k : Fin (m + 1), u k.succ < 1 := ih fun k => hu k.succ
    nlinarith [(hu 0).1, (hu 0).2]
private theorem infinitePi_coord {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (k : ℕ) {S : Set α} (hS : MeasurableSet S) :
    (Measure.infinitePi fun _ : ℕ => ν) {f : ℕ → α | f k ∈ S} = ν S := by
  rw [show {f : ℕ → α | f k ∈ S} = pi (({k} : Finset ℕ) : Set ℕ) (fun _ => S) by ext f; simp,
    Measure.infinitePi_pi (fun _ : ℕ => ν) fun _ _ => hS, Finset.prod_singleton]
private theorem infinitePi_ae_mem_Ioo {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ η ∂Measure.infinitePi fun _ : ℕ => ν, ∀ n, η n ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_all_iff]; intro n; rw [ae_iff]
  exact (infinitePi_coord ν n measurableSet_Ioo.compl).trans (ae_iff.mp hν)
private theorem catastropheTrajectory_le_iff (η₀ : ℕ → ℝ) (B : ℕ → Bool) (U : ℕ → ℕ → ℝ)
    (t m : ℕ) (c : ℝ) : catastropheTrajectory η₀ B U t m ≤ c ↔
      if lastCatastropheTime B t = 0 then η₀ m ≤ c ∧ ∀ s < t, U s m ≤ c
      else ∀ s ∈ Finset.Ico (lastCatastropheTime B t - 1) t, U s m ≤ c := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hle := lastCatastropheTime_le B t
    by_cases hBt : B t = false
    · simp [catastropheTrajectory_succ, catastropheStep_false, hBt, lastCatastropheTime_succ,
        show Finset.Ico t (t + 1) = {t} by ext s; simp]
    · have hBt_true : B t = true := by cases h : B t <;> simp_all
      by_cases hr : lastCatastropheTime B t = 0
      · simp only [catastropheTrajectory_succ, catastropheStep_true, hBt_true,
          lastCatastropheTime_succ, Bool.true_eq_false, ↓reduceIte, hr, max_le_iff, ih]
        exact ⟨fun ⟨⟨h0, hs⟩, ht⟩ => ⟨h0, fun s hs' => (Nat.lt_succ_iff_lt_or_eq.mp hs').elim
          (hs s) (fun h => h ▸ ht)⟩, fun hall => ⟨⟨hall.1, fun s hs =>
            hall.2 s (hs.trans (Nat.lt_succ_self t))⟩, hall.2 t (Nat.lt_succ_self t)⟩⟩
      · simp only [catastropheTrajectory_succ, catastropheStep_true, hBt_true,
          lastCatastropheTime_succ, Bool.true_eq_false, ↓reduceIte, hr, max_le_iff, ih,
          show Finset.Ico (lastCatastropheTime B t - 1) (t + 1) =
            insert t (Finset.Ico (lastCatastropheTime B t - 1) t) by ext s; simp; omega,
          Finset.forall_mem_insert, and_comm]
private noncomputable def siteThreshold {n : ℕ} (ι : Fin n → ℕ) (u : Fin n → ℝ) (m : ℕ) : ℝ :=
  if h : ∃ k : Fin n, ι k = m then u h.choose else 1
private theorem siteThreshold_apply {n : ℕ} {ι : Fin n → ℕ} (hι : Function.Injective ι)
    (u : Fin n → ℝ) (k : Fin n) : siteThreshold ι u (ι k) = u k := by
  have hex : ∃ j : Fin n, ι j = ι k := ⟨k, rfl⟩
  simp only [siteThreshold, dite_eq_left hex]; exact congrArg u (hι hex.choose_spec)
private theorem boxSet_eq_pi {n : ℕ} {ι : Fin n → ℕ} (hι : Function.Injective ι) (u : Fin n → ℝ) :
    boxSet ι u = pi ((Finset.univ.image ι : Finset ℕ) : Set ℕ)
      (fun m => Iic (siteThreshold ι u m)) := by
  ext η; simp only [boxSet, mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
    Finset.mem_univ, true_and, mem_Iic]
  exact ⟨fun h m ⟨k, hk⟩ => hk ▸ siteThreshold_apply hι u k ▸ h k,
    fun h k => siteThreshold_apply hι u k ▸ h (ι k) ⟨k, rfl⟩⟩
private theorem infinitePi_uniform_box {n : ℕ} {ι : Fin n → ℕ} (hι : Function.Injective ι)
    {u : Fin n → ℝ} (hu : ∀ k, u k ∈ Icc (0 : ℝ) 1) :
    (Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1) (boxSet ι u) =
      ENNReal.ofReal (∏ k : Fin n, u k) := by
  rw [boxSet_eq_pi hι, Measure.infinitePi_pi _ fun _ _ => measurableSet_Iic,
    Finset.prod_image (fun a _ b _ h => hι h),
    ENNReal.ofReal_prod_of_nonneg (s := Finset.univ) fun k _ => (hu k).1]
  exact Finset.prod_congr rfl fun k _ => by
    rw [siteThreshold_apply hι u k, uniformMeasure_zero_one_Iic (hu k).2]
private theorem iidUniform_fiber_box (B : ℕ → Bool) (t : ℕ) {n : ℕ} {ι : Fin n → ℕ}
    (hι : Function.Injective ι) {u : Fin n → ℝ} (hu : ∀ k, u k ∈ Icc (0 : ℝ) 1) :
    (iidUniformMeasure.prod innovationArrayMeasure)
      {q : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | ∀ k : Fin n, catastropheTrajectory q.1 B q.2 t (ι k) ≤ u k} =
    ENNReal.ofReal ((∏ k : Fin n, u k) ^ (t + 1 - lastCatastropheTime B t)) := by
  have hm := measurableSet_box ι u; have h0 := (prod_mem_Icc hu).1
  by_cases hr : lastCatastropheTime B t = 0
  · rw [show {q : (ℕ → ℝ) × (ℕ → ℕ → ℝ) |
          ∀ k : Fin n, catastropheTrajectory q.1 B q.2 t (ι k) ≤ u k} =
        boxSet ι u ×ˢ Set.pi (Finset.range t : Set ℕ) (fun _ => boxSet ι u) by
          ext ⟨η₀, U⟩; simp only [boxSet, mem_ofPred_eq, catastropheTrajectory_le_iff, hr,
            ↓reduceIte, mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
          exact ⟨fun h => ⟨fun k => (h k).1, fun s hs k => (h k).2 s hs⟩,
            fun ⟨h0, hU⟩ k => ⟨h0 k, fun s hs => hU s hs k⟩⟩,
      Measure.prod_prod, innovationArrayMeasure,
      Measure.infinitePi_pi _ fun _ _ => hm, Finset.prod_const, Finset.card_range,
      infinitePi_uniform_box hι hu, iidUniformMeasure, infinitePi_uniform_box hι hu,
      ← ENNReal.ofReal_pow h0 t, ← ENNReal.ofReal_mul h0, hr, Nat.sub_zero, pow_succ']
  · have hle := lastCatastropheTime_le B t
    rw [show {q : (ℕ → ℝ) × (ℕ → ℕ → ℝ) |
          ∀ k : Fin n, catastropheTrajectory q.1 B q.2 t (ι k) ≤ u k} =
        univ ×ˢ Set.pi (Finset.Ico (lastCatastropheTime B t - 1) t : Set ℕ)
          (fun _ => boxSet ι u) by
          ext ⟨η₀, U⟩; simp only [boxSet, mem_ofPred_eq, catastropheTrajectory_le_iff, hr,
            ↓reduceIte, mem_prod, mem_univ, true_and, Set.mem_pi, Finset.mem_coe, Finset.mem_Ico]
          exact ⟨fun h s hs k => h k s hs, fun hU k s hs => hU s hs k⟩,
      Measure.prod_prod, measure_univ, one_mul, innovationArrayMeasure,
      Measure.infinitePi_pi _ fun _ _ => hm, Finset.prod_const, Nat.card_Ico,
      show t - (lastCatastropheTime B t - 1) = t + 1 - lastCatastropheTime B t by omega,
      infinitePi_uniform_box hι hu, ← ENNReal.ofReal_pow h0]
private theorem canonicalMeasure_iidUniform_box {p : unitInterval} (hp : p ≠ 1) (t : ℕ) {n : ℕ}
    {ι : Fin n → ℕ} (hι : Function.Injective ι) {u : Fin n → ℝ} (hu : ∀ k, u k ∈ Icc (0 : ℝ) 1) :
    (canonicalMeasure iidUniformMeasure p).real (trajBoxSet ι u t) =
      phiTime (p : ℝ) t (∏ k : Fin n, u k) := by
  let E := trajBoxSet ι u t; let uProd : ℝ := ∏ k : Fin n, u k
  have hE : MeasurableSet E := (measurable_catastropheTrajectory t) (measurableSet_box ι u)
  obtain ⟨hu0, hu1⟩ := prod_mem_Icc hu
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (Subtype.coe_ne_coe.mpr hp)
  have hup_lt : uProd * (p : ℝ) < 1 := by nlinarith [p.2.1]
  have hm_th : Measurable (fun B : ℕ → Bool => thetaProcess uProd uProd B t) := by
    rw [show (fun B => thetaProcess uProd uProd B t) =
      fun B => uProd ^ (t + 1 - lastCatastropheTime B t) from
        funext (thetaProcess_eq_pow uProd · t)]
    exact Measurable.of_discrete.comp
      (Measurable.of_discrete.comp (measurable_lastCatastropheTime t))
  have hint_th : Integrable (fun B => thetaProcess uProd uProd B t) (bernoulliSeqMeasure p) :=
    Integrable.of_bound hm_th.aestronglyMeasurable 1 (ae_of_all _ fun B => by
      rw [thetaProcess_eq_pow, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu0 _)]
      exact pow_le_one₀ hu0 hu1)
  rw [measureReal_def, show canonicalMeasure iidUniformMeasure p E = ∫⁻ B, (iidUniformMeasure.prod
        innovationArrayMeasure) {q : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | (q.1, B, q.2) ∈ E}
        ∂(bernoulliSeqMeasure p) by
      rw [canonicalMeasure_def, Measure.prod_apply hE,
        lintegral_congr fun η₀ => Measure.prod_apply (hE.preimage measurable_prodMk_left),
        lintegral_lintegral_swap (measurable_measure_prodMk_left innovationArrayMeasure
          (hE.preimage ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).aemeasurable]
      exact lintegral_congr fun B => (Measure.prod_apply
        (hE.preimage (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).symm,
    show (fun B => (iidUniformMeasure.prod innovationArrayMeasure)
        {q : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | (q.1, B, q.2) ∈ E}) =
      fun B => ENNReal.ofReal (thetaProcess uProd uProd B t) from
        funext fun B => (thetaProcess_eq_pow uProd B t).symm ▸ iidUniform_fiber_box B t hι hu,
    ← ofReal_integral_eq_lintegral_ofReal hint_th (ae_of_all _ fun B => by
      change 0 ≤ thetaProcess uProd uProd B t; rw [thetaProcess_eq_pow]; exact pow_nonneg hu0 _),
    integral_thetaProcess_eq_phiTime p hup_lt.ne t,
    ENNReal.toReal_ofReal (phiTime_nonneg p.2.1 p.2.2 hu0 hup_lt t)]

/-! ### Synchronous coupling and convergence to equilibrium -/
/-- Coupling coalescence: if a catastrophe occurs before time $t$, trajectories driven by the
same $(B, U)$ coincide at every site regardless of initial states $\eta_0, \eta_0'$. -/
theorem catastropheTrajectory_eq_of_exists_catastrophe {B : ℕ → Bool} {t : ℕ}
    (h : ∃ s < t, B s = false) (η₀ η₀' : ℕ → ℝ) (U : ℕ → ℕ → ℝ) (n : ℕ) :
    catastropheTrajectory η₀ B U t n = catastropheTrajectory η₀' B U t n := by
  induction t with
  | zero => rcases h with ⟨s, hs, _⟩; omega
  | succ t ih =>
    rcases h with ⟨s, hs, hBs⟩; by_cases hst : s = t
    · subst hst; simp [catastropheTrajectory_succ, catastropheStep_false, hBs]
    · have := ih ⟨s, by omega, hBs⟩; simp [catastropheTrajectory_succ, catastropheStep_def, this]
/-- Probability under `bernoulliSeqMeasure p` of no catastrophe during the first $t$ steps. -/
theorem bernoulliSeqMeasure_forall_true_real (p : unitInterval) (t : ℕ) :
    (bernoulliSeqMeasure p).real {B : ℕ → Bool | ∀ s < t, B s = true} = (p : ℝ) ^ t := by
  rw [show {B : ℕ → Bool | ∀ s < t, B s = true} =
      pi (Finset.range t : Set ℕ) (fun _ => ({true} : Set Bool)) by ext B; simp,
    bernoulliSeqMeasure_def, measureReal_def,
    Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton true, Finset.prod_const,
    Finset.card_range, catastropheBernoulli_singleton_true, ← ENNReal.ofReal_pow p.2.1 t,
    ENNReal.toReal_ofReal (pow_nonneg p.2.1 t)]
/-- Synchronous coupling bound: for any initial probability measure $\mu_0$ on
$\mathbb{N} \to \mathbb{R}$, the finite-dimensional c.d.f. at time $t$ differs from
$\phi_t(\prod_{k=1}^n u_k)$ by at most $2 p^t$. -/
theorem abs_box_prob_sub_le_two_mul_pow (μ₀ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ₀]
    (p : unitInterval) (t : ℕ) {n : ℕ} {ι : Fin n → ℕ} (hι : Function.Injective ι)
    {u : Fin n → ℝ} (hu : ∀ k, u k ∈ Ioo (0 : ℝ) 1) :
    |(canonicalMeasure μ₀ p).real
        {ω : CanonicalSpace | ∀ k : Fin n, catastropheTrajectory ω.1 ω.2.1 ω.2.2 t (ι k) ≤ u k} -
      phiTime (p : ℝ) t (∏ k : Fin n, u k)| ≤ 2 * (p : ℝ) ^ t := by
  by_cases hp1 : p = 1
  · subst hp1; obtain ⟨hu0, hu1⟩ := prod_mem_Icc fun k => Ioo_subset_Icc_self (hu k)
    cases n with
    | zero =>
      change |(canonicalMeasure μ₀ 1).real (trajBoxSet ι u t) - _| ≤ _
      rw [show trajBoxSet ι u t = univ by ext ω; simp, probReal_univ]; simp [phiTime_def]
    | succ m =>
      have hlt : ∏ k : Fin (m + 1), u k < 1 := prod_lt_one_of_mem_Ioo hu
      have h0 : 0 ≤ (canonicalMeasure μ₀ 1).real (trajBoxSet ι u t) := measureReal_nonneg
      have h1 : (canonicalMeasure μ₀ 1).real (trajBoxSet ι u t) ≤ 1 :=
        (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      have := phiTime_nonneg zero_le_one le_rfl hu0 (by simpa using hlt) t
      have := phiTime_le_one zero_le_one hu0 hu1 (by simpa using hlt) t
      change |(canonicalMeasure μ₀ 1).real (trajBoxSet ι u t) - phiTime 1 t _| ≤ 2 * (1 : ℝ) ^ t
      rw [abs_le]; simp only [one_pow, mul_one]; constructor <;> linarith
  · let Couple := (ℕ → ℝ) × CanonicalSpace
    let P : Measure Couple := μ₀.prod (canonicalMeasure iidUniformMeasure p)
    let Bbox := trajBoxSet ι u t
    have hBbox : MeasurableSet Bbox := measurable_catastropheTrajectory t (measurableSet_box ι u)
    let NoCat : Set Couple := (fun q : Couple => q.2.2.1) ⁻¹' {B : ℕ → Bool | ∀ s < t, B s = true}
    have hcoal : ∀ q : Couple, q ∉ NoCat →
        catastropheTrajectory (Prod.map id Prod.snd q).1 (Prod.map id Prod.snd q).2.1
          (Prod.map id Prod.snd q).2.2 t =
        catastropheTrajectory q.2.1 q.2.2.1 q.2.2.2 t := by
      intro q hnc
      simp only [NoCat, mem_preimage, mem_ofPred_eq, not_forall, Bool.not_eq_true] at hnc
      rcases hnc with ⟨s, hs, hBs⟩
      exact funext fun k => catastropheTrajectory_eq_of_exists_catastrophe ⟨s, hs, hBs⟩ _ _ _ k
    have hsub : ∀ {f g : Couple → CanonicalSpace}, (∀ q, q ∉ NoCat →
        catastropheTrajectory (f q).1 (f q).2.1 (f q).2.2 t =
        catastropheTrajectory (g q).1 (g q).2.1 (g q).2.2 t) →
        f ⁻¹' Bbox ⊆ g ⁻¹' Bbox ∪ NoCat := fun hfg q hq => by
      by_cases hnc : q ∈ NoCat; · exact Or.inr hnc
      refine Or.inl ?_; simp only [Bbox, trajBoxSet, mem_preimage, mem_ofPred_eq] at hq ⊢
      intro k; rw [← hfg q hnc]; exact hq k
    have hNoCat : P.real NoCat = (p : ℝ) ^ t := by
      have hm_nc : MeasurableSet {B : ℕ → Bool | ∀ s < t, B s = true} := by
        rw [show {B : ℕ → Bool | ∀ s < t, B s = true} =
          pi (Finset.range t : Set ℕ) (fun _ => ({true} : Set Bool)) by ext B; simp]
        exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton true
      change P.real ((Prod.fst ∘ Prod.snd ∘ Prod.snd) ⁻¹' {B : ℕ → Bool | ∀ s < t, B s = true}) = _
      rw [measureReal_def, ← Measure.map_apply (measurable_fst.comp
          (measurable_snd.comp measurable_snd)) hm_nc,
        ← Measure.map_map measurable_fst (measurable_snd.comp measurable_snd),
        ← Measure.map_map measurable_snd measurable_snd]
      dsimp only [P]; rw [map_snd_prod_prob, canonicalMeasure_def, map_snd_prod_prob,
        map_fst_prod_prob, ← measureReal_def, bernoulliSeqMeasure_forall_true_real]
    have hb₁ := (measureReal_mono (hsub hcoal)).trans (measureReal_union_le (μ := P) _ NoCat)
    have hb₂ := (measureReal_mono (hsub fun q h => (hcoal q h).symm)).trans
      (measureReal_union_le (μ := P) _ NoCat)
    change |(canonicalMeasure μ₀ p).real Bbox - _| ≤ _
    rw [show (canonicalMeasure μ₀ p).real Bbox = P.real (Prod.map id Prod.snd ⁻¹' Bbox) by
        symm; dsimp only [P]; rw [measureReal_def, ← Measure.map_apply (measurable_id.prodMap
          measurable_snd) hBbox, ← Measure.map_prod_map μ₀ _ measurable_id measurable_snd,
          Measure.map_id, canonicalMeasure_def, map_snd_prod_prob, ← measureReal_def,
          ← canonicalMeasure_def],
      show phiTime (p : ℝ) t (∏ k : Fin n, u k) = P.real (Prod.snd ⁻¹' Bbox) by
        dsimp only [P]; rw [measureReal_def, ← Measure.map_apply measurable_snd hBbox,
          map_snd_prod_prob, ← measureReal_def]
        exact (canonicalMeasure_iidUniform_box hp1 t hι fun k => Ioo_subset_Icc_self (hu k)).symm,
      abs_le]
    rw [hNoCat] at hb₁ hb₂; constructor <;> linarith
/-- Convergence of finite-dimensional c.d.f.s to $\phi(\prod_{k=1}^n u_k)$ as $t \to \infty$ for
any initial probability measure $\mu_0$ on $\mathbb{N} \to \mathbb{R}$ when $p < 1$. -/
theorem theorem_2 (μ₀ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ₀]
    {p : unitInterval} (hp : p ≠ 1) {n : ℕ} {ι : Fin n → ℕ} (hι : Function.Injective ι)
    {u : Fin n → ℝ} (hu : ∀ k, u k ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun t => (canonicalMeasure μ₀ p).real
        {ω : CanonicalSpace | ∀ k : Fin n, catastropheTrajectory ω.1 ω.2.1 ω.2.2 t (ι k) ≤ u k})
      atTop (nhds (phiLimit (p : ℝ) (∏ k : Fin n, u k))) := by
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (Subtype.coe_ne_coe.mpr hp)
  obtain ⟨hu0, hu1⟩ := prod_mem_Icc fun k => Ioo_subset_Icc_self (hu k)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one p.2.1 hp_lt).const_mul (2 : ℝ)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_phiTime_atTop p.2.1 hp_lt hu0 hu1))).trans_eq
      (by norm_num))
  rw [Real.norm_eq_abs]; exact (abs_sub_le _ (phiTime (p : ℝ) t (∏ k : Fin n, u k)) _).trans
    (add_le_add_left (abs_box_prob_sub_le_two_mul_pow μ₀ p t hι hu) _)

/-- Prefix specialization of Theorem 2 for the first $n$ sites $0, \dots, n - 1$. -/
theorem theorem_2_prefix (μ₀ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ₀]
    {p : unitInterval} (hp : p ≠ 1) {n : ℕ} {u : Fin n → ℝ} (hu : ∀ k, u k ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun t => (canonicalMeasure μ₀ p).real
        {ω : CanonicalSpace | ∀ k : Fin n, catastropheTrajectory ω.1 ω.2.1 ω.2.2 t k.val ≤ u k})
      atTop (nhds (phiLimit (p : ℝ) (∏ k : Fin n, u k))) :=
  theorem_2 μ₀ hp Fin.val_injective hu

/-- Convergence of finite-dimensional c.d.f.s to equilibrium from any deterministic initial state
$x_0 : \mathbb{N} \to \mathbb{R}$ when $p < 1$. -/
theorem theorem_2_deterministic (x₀ : ℕ → ℝ) {p : unitInterval} (hp : p ≠ 1) {n : ℕ}
    {ι : Fin n → ℕ} (hι : Function.Injective ι) {u : Fin n → ℝ} (hu : ∀ k, u k ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun t => (canonicalMeasure (Measure.dirac x₀) p).real
        {ω : CanonicalSpace | ∀ k : Fin n, catastropheTrajectory ω.1 ω.2.1 ω.2.2 t (ι k) ≤ u k})
      atTop (nhds (phiLimit (p : ℝ) (∏ k : Fin n, u k))) :=
  theorem_2 (Measure.dirac x₀) hp hι hu

private theorem map_triple_eq_canonicalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : unitInterval}
    {η₀ : Ω → ℕ → ℝ} {B : Ω → ℕ → Bool} {U : Ω → ℕ → ℕ → ℝ}
    (hη₀ : Measurable η₀) (hB : Measurable B) (hU : Measurable U)
    (hB_law : P.map B = bernoulliSeqMeasure p) (hU_law : P.map U = innovationArrayMeasure)
    (hindep₁ : IndepFun η₀ (fun ω => (B ω, U ω)) P) (hindep₂ : IndepFun B U P) :
    P.map (fun ω => (η₀ ω, B ω, U ω)) = canonicalMeasure (P.map η₀) p := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hη₀.aemeasurable (hB.prodMk hU).aemeasurable).mp
      hindep₁,
    (indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hU.aemeasurable).mp hindep₂,
    hB_law, hU_law, canonicalMeasure_def, innovationArrayMeasure_def]

/-- General probability space version of Theorem 2: on any probability space $(\Omega, P)$
carrying a measurable initial configuration $\eta_0 : \Omega \to (\mathbb{N} \to \mathbb{R})$,
an i.i.d. Bernoulli($p$) environment sequence $B$, and an i.i.d. Uniform$(0, 1)$ innovation array
$U$ such that $\eta_0, B, U$ are mutually independent, finite-dimensional c.d.f.s converge to
$\phi(\prod_{k=1}^n u_k)$ as $t \to \infty$ when $p \ne 1$. -/
theorem theorem_2_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : unitInterval} (hp : p ≠ 1) {η₀ : Ω → ℕ → ℝ} {B : Ω → ℕ → Bool} {U : Ω → ℕ → ℕ → ℝ}
    (hη₀ : Measurable η₀) (hB : Measurable B) (hU : Measurable U)
    (hB_law : P.map B = bernoulliSeqMeasure p) (hU_law : P.map U = innovationArrayMeasure)
    (hindep₁ : IndepFun η₀ (fun ω => (B ω, U ω)) P) (hindep₂ : IndepFun B U P)
    {n : ℕ} {ι : Fin n → ℕ} (hι : Function.Injective ι)
    {u : Fin n → ℝ} (hu : ∀ k, u k ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun t => P.real
        {ω | ∀ k : Fin n, catastropheTrajectory (η₀ ω) (B ω) (U ω) t (ι k) ≤ u k})
      atTop (nhds (phiLimit (p : ℝ) (∏ k : Fin n, u k))) := by
  have hΦ : Measurable (fun ω : Ω => (η₀ ω, B ω, U ω)) := hη₀.prodMk (hB.prodMk hU)
  have hmap := map_triple_eq_canonicalMeasure hη₀ hB hU hB_law hU_law hindep₁ hindep₂
  have : IsProbabilityMeasure (P.map η₀) :=
    ⟨by rw [Measure.map_apply hη₀ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine (theorem_2 (P.map η₀) hp hι hu).congr fun t => ?_
  have hs : MeasurableSet
      {ω : CanonicalSpace | ∀ k : Fin n, catastropheTrajectory ω.1 ω.2.1 ω.2.2 t (ι k) ≤ u k} :=
    (measurable_catastropheTrajectory t) (measurableSet_box ι u)
  rw [← hmap, map_measureReal_apply hΦ hs]
  rfl

/-- Prefix specialization of `theorem_2_general` for the first $n$ sites $0, \dots, n - 1$. -/
theorem theorem_2_general_prefix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 1)
    {η₀ : Ω → ℕ → ℝ} {B : Ω → ℕ → Bool} {U : Ω → ℕ → ℕ → ℝ}
    (hη₀ : Measurable η₀) (hB : Measurable B) (hU : Measurable U)
    (hB_law : P.map B = bernoulliSeqMeasure p) (hU_law : P.map U = innovationArrayMeasure)
    (hindep₁ : IndepFun η₀ (fun ω => (B ω, U ω)) P) (hindep₂ : IndepFun B U P)
    {n : ℕ} {u : Fin n → ℝ} (hu : ∀ k, u k ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun t => P.real
        {ω | ∀ k : Fin n, catastropheTrajectory (η₀ ω) (B ω) (U ω) t k.val ≤ u k})
      atTop (nhds (phiLimit (p : ℝ) (∏ k : Fin n, u k))) :=
  theorem_2_general hp hη₀ hB hU hB_law hU_law hindep₁ hindep₂ Fin.val_injective hu

/-! ### Stationary distribution, invariance, and uniqueness -/
/-- The law of $U^{1/k}$ for $U \sim \mathrm{Uniform}(0, 1)$ (maximum of $k$ i.i.d. uniforms). -/
noncomputable def maxUniformMeasure (k : ℕ) : Measure ℝ :=
  (TauCeti.Probability.uniformMeasure 0 1).map (· ^ ((k : ℝ)⁻¹))

/-- Unfolding lemma for `maxUniformMeasure`. -/
theorem maxUniformMeasure_def (k : ℕ) :
    maxUniformMeasure k = (TauCeti.Probability.uniformMeasure 0 1).map (· ^ ((k : ℝ)⁻¹)) := by
  rw [maxUniformMeasure]

instance isProbabilityMeasure_maxUniformMeasure (k : ℕ) :
    IsProbabilityMeasure (maxUniformMeasure k) := by
  have hm : Measurable (fun x : ℝ => x ^ ((k : ℝ)⁻¹)) := measurable_id.pow_const _
  exact ⟨by
    rw [maxUniformMeasure, Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- For $k \ge 1$, almost every sample of `maxUniformMeasure k` lies in $(0, 1)$. -/
theorem maxUniformMeasure_ae_mem_Ioo {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ x ∂maxUniformMeasure k, x ∈ Ioo (0 : ℝ) 1 := by
  have hm : Measurable (fun x : ℝ => x ^ ((k : ℝ)⁻¹)) := measurable_id.pow_const _
  rw [maxUniformMeasure]
  refine (ae_map_iff hm.aemeasurable measurableSet_Ioo).mpr ?_
  filter_upwards [uniformMeasure_zero_one_ae_mem_Ioo] with x hx
  have hk_pos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  exact ⟨Real.rpow_pos_of_pos hx.1 _,
    (Real.rpow_lt_rpow hx.1.le hx.2 hk_pos).trans_eq (Real.one_rpow _)⟩

/-- For $k \ge 1$ and $u \in [0, 1]$, the c.d.f. of `maxUniformMeasure k` at $u$ is $u^k$. -/
theorem maxUniformMeasure_real_Iic {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (maxUniformMeasure k).real (Iic u) = u ^ k := by
  have hm : Measurable (fun x : ℝ => x ^ ((k : ℝ)⁻¹)) := measurable_id.pow_const _
  rw [maxUniformMeasure, map_measureReal_apply hm measurableSet_Iic]
  have hae : (fun x : ℝ => x ^ ((k : ℝ)⁻¹)) ⁻¹' Iic u =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
      Iic (u ^ k) := by
    filter_upwards [uniformMeasure_zero_one_ae_mem_Ioo] with x hx
    simp only [mem_preimage, mem_Iic]
    rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hx.1.le _) hu0
      (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < k), ← Real.rpow_mul hx.1.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one, Real.rpow_natCast]
  rw [measureReal_congr hae,
    uniformMeasure_zero_one_real_Iic (pow_nonneg hu0 k) (pow_le_one₀ hu0 hu1)]

/-- Stationary geometric mixture $\sum_{j=0}^\infty (1 - p) p^j \bigotimes_{n \in \mathbb{N}}
\mathrm{Law}(U^{1/(j+1)})$. -/
noncomputable def stationaryMeasure (p : unitInterval) : Measure (ℕ → ℝ) :=
  Measure.sum fun j : ℕ => ENNReal.ofReal ((1 - (p : ℝ)) * (p : ℝ) ^ j) •
    Measure.infinitePi fun _ : ℕ => maxUniformMeasure (j + 1)

/-- Unfolding lemma for `stationaryMeasure`. -/
theorem stationaryMeasure_def (p : unitInterval) :
    stationaryMeasure p =
      Measure.sum fun j : ℕ => ENNReal.ofReal ((1 - (p : ℝ)) * (p : ℝ) ^ j) •
        Measure.infinitePi fun _ : ℕ => maxUniformMeasure (j + 1) := by
  rw [stationaryMeasure]
/-- For $p < 1$, `stationaryMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_stationaryMeasure {p : unitInterval} (hp : p ≠ 1) :
    IsProbabilityMeasure (stationaryMeasure p) := by
  refine ⟨?_⟩; have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (Subtype.coe_ne_coe.mpr hp)
  have hsum : HasSum (fun j : ℕ => (1 - (p : ℝ)) * (p : ℝ) ^ j) 1 := by
    convert (hasSum_geometric_of_lt_one p.2.1 hp_lt).mul_left (1 - (p : ℝ)) using 1
    field_simp [sub_ne_zero.mpr hp_lt.ne']
  rw [stationaryMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (sub_nonneg.mpr p.2.2)
    (pow_nonneg p.2.1 j)) hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]
/-- Almost every configuration under `stationaryMeasure p` takes all site values in $(0, 1)$. -/
theorem stationaryMeasure_ae_mem_Ioo (p : unitInterval) :
    ∀ᵐ η ∂stationaryMeasure p, ∀ n, η n ∈ Ioo (0 : ℝ) 1 := by
  have hm : MeasurableSet {η : ℕ → ℝ | ¬∀ n, η n ∈ Ioo (0 : ℝ) 1} :=
    (measurableSet_Ioo_pi (ι := ℕ)).compl
  rw [ae_iff, stationaryMeasure, Measure.sum_apply _ hm]; simp only [smul_apply, smul_eq_mul,
    fun j => ae_iff.mp (infinitePi_ae_mem_Ioo (maxUniformMeasure_ae_mem_Ioo (Nat.succ_pos j))),
    mul_zero, tsum_zero]
/-- Finite-dimensional c.d.f. of `stationaryMeasure p` on injective $\iota$ and $u_k \in [0, 1]$. -/
theorem stationaryMeasure_box_eq_phiLimit {p : unitInterval} (hp : p ≠ 1) {n : ℕ}
    {ι : Fin n → ℕ} (hι : Function.Injective ι) {u : Fin n → ℝ} (hu : ∀ k, u k ∈ Icc (0 : ℝ) 1) :
    (stationaryMeasure p).real {η : ℕ → ℝ | ∀ k : Fin n, η (ι k) ≤ u k} =
      phiLimit (p : ℝ) (∏ k : Fin n, u k) := by
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (Subtype.coe_ne_coe.mpr hp)
  obtain ⟨hu0, hu1⟩ := prod_mem_Icc hu; have hsum := hasSum_phiLimit p.2.1 hp_lt hu0 hu1
  change (stationaryMeasure p).real (boxSet ι u) = _
  rw [measureReal_def, stationaryMeasure, Measure.sum_apply _ (measurableSet_box ι u),
    tsum_congr (fun j => by
      rw [boxSet_eq_pi hι, smul_apply, smul_eq_mul,
        Measure.infinitePi_pi _ fun _ _ => measurableSet_Iic,
        Finset.prod_image (fun a _ b _ h => hι h), Finset.prod_congr rfl (fun k _ => by
          rw [siteThreshold_apply hι, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
            ENNReal.ofReal_ne_top, ← measureReal_def,
            maxUniformMeasure_real_Iic (Nat.succ_pos j) (hu k).1 (hu k).2,
            ENNReal.toReal_ofReal (pow_nonneg (hu k).1 _)]),
        ← ENNReal.ofReal_prod_of_nonneg (s := Finset.univ) fun k _ => pow_nonneg (hu k).1 _,
        Finset.prod_pow,
        ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr p.2.2) (pow_nonneg p.2.1 j))]),
    ← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg
      (mul_nonneg (sub_nonneg.mpr p.2.2) (pow_nonneg p.2.1 j)) (pow_nonneg hu0 _)) hsum.summable,
    hsum.tsum_eq, ENNReal.toReal_ofReal (phiLimit_nonneg_and_le_one p.2.1 hp_lt hu0 hu1).1]
/-- Automatic $(0, 1)^{\mathbb{N}}$ support: any probability measure $\mu$ on
$\mathbb{N} \to \mathbb{R}$ whose prefix c.d.f.s match $\phi(\prod_{k=1}^n u_k)$ on $(0, 1)^n$
($p \ne 1$) is supported almost surely on $(0, 1)^{\mathbb{N}}$. -/
theorem ae_mem_Ioo_of_box_eq_phiLimit {p : unitInterval} (hp : p ≠ 1)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hμ_box : ∀ (n : ℕ) (u : Fin n → ℝ), (∀ k, u k ∈ Ioo (0 : ℝ) 1) →
      μ.real {η : ℕ → ℝ | ∀ k : Fin n, η k.1 ≤ u k} = phiLimit (p : ℝ) (∏ k : Fin n, u k)) :
    ∀ᵐ η ∂μ, ∀ n, η n ∈ Ioo (0 : ℝ) 1 := by
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (Subtype.coe_ne_coe.mpr hp)
  have hp_ne : 1 - (p : ℝ) ≠ 0 := sub_ne_zero.mpr hp_lt.ne'
  have hcont : ∀ x ∈ Icc (0 : ℝ) 1, ContinuousAt (phiLimit (p : ℝ)) x := fun x hx => by
    have hden : 1 - x * (p : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (by nlinarith [hx.1, hx.2, p.2.1, hp_lt])
    rw [show phiLimit (p : ℝ) = fun t => t * (1 - (p : ℝ)) / (1 - t * (p : ℝ)) from
      funext (phiLimit_def (p : ℝ))]
    exact (continuousAt_id.mul continuousAt_const).div
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) hden
  have hphi_one : phiLimit (p : ℝ) 1 = 1 := by
    rw [phiLimit_def]; simp [div_self hp_ne]
  have hphi_zero : phiLimit (p : ℝ) 0 = 0 := by rw [phiLimit_def]; simp
  let c : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hc_mem : ∀ k : ℕ, c k ∈ Ioo (0 : ℝ) 1 := fun k => by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk_gt : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨sub_pos.mpr ((div_lt_one hk_pos).mpr hk_gt), sub_lt_self 1 (by positivity)⟩
  have hc_tendsto : Tendsto c atTop (nhds 1) := by
    have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [c] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hlt1 : ∀ m : ℕ, ∀ᵐ η ∂μ, η m < 1 := fun m => by
    let S : Set (ℕ → ℝ) := {η : ℕ → ℝ | η m < 1}
    have hS : MeasurableSet S := measurable_pi_apply m measurableSet_Iio
    have hle : ∀ k : ℕ, phiLimit (p : ℝ) (c k ^ (m + 1)) ≤ μ.real S := fun k => by
      have hsub : {η : ℕ → ℝ | ∀ j : Fin (m + 1), η j.1 ≤ c k} ⊆ S :=
        fun η hη => (hη ⟨m, Nat.lt_succ_self m⟩).trans_lt (hc_mem k).2
      have hbox := hμ_box (m + 1) (fun _ => c k) (fun _ => hc_mem k)
      simp only [Finset.prod_const, Finset.card_fin] at hbox
      exact hbox ▸ measureReal_mono hsub
    have hlim : Tendsto (fun k : ℕ => phiLimit (p : ℝ) (c k ^ (m + 1))) atTop (nhds 1) := by
      rw [← hphi_one]
      refine (hcont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp ?_
      simpa using hc_tendsto.pow (m + 1)
    have hS_eq : μ.real S = 1 := le_antisymm
      ((measureReal_mono (subset_univ S)).trans_eq probReal_univ)
      (le_of_tendsto hlim (Eventually.of_forall hle))
    rw [ae_iff]
    change μ Sᶜ = 0
    have hsum : μ S + μ Sᶜ = 1 := by rw [measure_add_measure_compl hS, measure_univ]
    have hsum_real : μ.real S + μ.real Sᶜ = 1 := by
      rw [measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top μ S) (measure_ne_top μ Sᶜ), hsum, ENNReal.toReal_one]
    have hSc_real : μ.real Sᶜ = 0 := by linarith
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hSc_real
    exact hSc_real.resolve_right (measure_ne_top μ Sᶜ)
  have hsingle : ∀ m : ℕ, ∀ δ ∈ Ioo (0 : ℝ) 1,
      μ.real {η : ℕ → ℝ | η m ≤ δ} = phiLimit (p : ℝ) δ := fun m δ hδ => by
    let F : ℕ → Set (ℕ → ℝ) := fun k => {η : ℕ → ℝ | (∀ j : Fin m, η j.1 ≤ c k) ∧ η m ≤ δ}
    have hF_box : ∀ k : ℕ, μ.real (F k) = phiLimit (p : ℝ) (c k ^ m * δ) := fun k => by
      let u : Fin (m + 1) → ℝ := Fin.snoc (fun _ : Fin m => c k) δ
      have hu : ∀ j : Fin (m + 1), u j ∈ Ioo (0 : ℝ) 1 := Fin.forall_fin_succ'.mpr
        ⟨fun j => by simpa [u] using hc_mem k, by simpa [u] using hδ⟩
      have hF_eq : F k = {η : ℕ → ℝ | ∀ j : Fin (m + 1), η j.1 ≤ u j} := by
        ext η; simp [F, u, Fin.forall_fin_succ']
      have hprod : (∏ j : Fin (m + 1), u j) = c k ^ m * δ := by
        rw [Fin.prod_univ_castSucc]
        simp [u]
      rw [hF_eq, hμ_box (m + 1) u hu, hprod]
    have hF_mono : Monotone F := fun a b hab η hη => ⟨fun j => (hη.1 j).trans
      (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hab 2)) 1), hη.2⟩
    have hae_lt : ∀ᵐ η ∂μ, ∀ j : Fin m, η j.1 < 1 := ae_all_iff.mpr fun j => hlt1 j.1
    have hae_eq : (⋃ k : ℕ, F k : Set (ℕ → ℝ)) =ᵐ[μ] {η : ℕ → ℝ | η m ≤ δ} := by
      filter_upwards [hae_lt] with η hη
      simp only [mem_iUnion, mem_ofPred_eq, F]
      refine ⟨fun ⟨k, _, hm⟩ => hm, fun hm => ?_⟩
      have hex : ∀ j : Fin m, ∃ k : ℕ, η j.1 ≤ c k := fun j => by
        obtain ⟨k, hk⟩ := exists_nat_gt ((1 - η j.1)⁻¹)
        have hinv : 1 / ((k : ℝ) + 2) ≤ 1 - η j.1 := by
          rw [one_div, inv_le_comm₀ (by positivity) (sub_pos.mpr (hη j))]; linarith
        exact ⟨k, by dsimp [c]; linarith⟩
      choose k hk using hex
      refine ⟨Finset.univ.sup k, fun j => (hk j).trans (sub_le_sub_left
        (one_div_le_one_div_of_le (by positivity) ?_) 1), hm⟩
      exact_mod_cast Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ j)) 2
    have hmeas_eq : μ {η : ℕ → ℝ | η m ≤ δ} = ⨆ k : ℕ, μ (F k) := by
      rw [← measure_congr hae_eq, hF_mono.measure_iUnion]
    have hmeas_mono : Monotone (fun k : ℕ => μ (F k)) := fun a b hab => measure_mono (hF_mono hab)
    have htend_meas : Tendsto (fun k : ℕ => μ.real (F k)) atTop
        (nhds (μ.real {η : ℕ → ℝ | η m ≤ δ})) := by
      rw [measureReal_def, hmeas_eq]
      exact (ENNReal.tendsto_toReal (hmeas_eq ▸ measure_ne_top μ _)).comp
        (tendsto_atTop_iSup hmeas_mono)
    have htend_phi : Tendsto (fun k : ℕ => μ.real (F k)) atTop (nhds (phiLimit (p : ℝ) δ)) := by
      simp_rw [hF_box]
      refine (hcont δ (Ioo_subset_Icc_self hδ)).tendsto.comp ?_
      simpa using (hc_tendsto.pow m).mul_const δ
    exact tendsto_nhds_unique htend_meas htend_phi
  have hgt0 : ∀ m : ℕ, ∀ᵐ η ∂μ, 0 < η m := fun m => by
    let Z : Set (ℕ → ℝ) := {η : ℕ → ℝ | η m ≤ 0}
    have hZ_le : ∀ r : ℕ, μ.real Z ≤ phiLimit (p : ℝ) (1 / ((r : ℝ) + 2)) := fun r => by
      have hr_pos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
      have hr_gt : (1 : ℝ) < (r : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
      have hr_mem : 1 / ((r : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 :=
        ⟨by positivity, (div_lt_one hr_pos).mpr hr_gt⟩
      have hsub : Z ⊆ {η : ℕ → ℝ | η m ≤ 1 / ((r : ℝ) + 2)} := fun η hη => hη.trans hr_mem.1.le
      exact (measureReal_mono hsub).trans_eq (hsingle m _ hr_mem)
    have hZ_lim : Tendsto (fun r : ℕ => phiLimit (p : ℝ) (1 / ((r : ℝ) + 2))) atTop (nhds 0) := by
      rw [← hphi_zero]
      exact (hcont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    have hZ_real : μ.real Z = 0 := le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds hZ_lim (Eventually.of_forall hZ_le))
      measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hZ_real
    have hZ_zero : μ Z = 0 := hZ_real.resolve_right (measure_ne_top μ Z)
    rw [ae_iff]
    simpa [Z, not_lt] using hZ_zero
  rw [ae_all_iff]
  intro m
  exact (hgt0 m).and (hlt1 m)

/-- Finite-dimensional c.d.f. determination: any probability measure $\mu$ on
$\mathbb{N} \to \mathbb{R}$ with prefix c.d.f.s $\phi(\prod_{k=1}^n u_k)$ on $(0, 1)^n$
equals `stationaryMeasure p`. -/
theorem eq_stationaryMeasure_of_box_eq_phiLimit {p : unitInterval} (hp : p ≠ 1)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hμ_box : ∀ (n : ℕ) (u : Fin n → ℝ), (∀ k, u k ∈ Ioo (0 : ℝ) 1) →
      μ.real {η : ℕ → ℝ | ∀ k : Fin n, η k.1 ≤ u k} = phiLimit (p : ℝ) (∏ k : Fin n, u k)) :
    μ = stationaryMeasure p := by
  have hμ_ae : ∀ᵐ η ∂μ, ∀ n, η n ∈ Ioo (0 : ℝ) 1 :=
    ae_mem_Ioo_of_box_eq_phiLimit hp μ hμ_box
  have := isProbabilityMeasure_stationaryMeasure hp
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n => ?_
  let πn := TauCeti.Probability.prefixProj ℝ n
  have hmπ : Measurable πn := TauCeti.Probability.measurable_prefixProj n
  let ν₁ := μ.map πn; let ν₂ := (stationaryMeasure p).map πn
  have hν_ae : ∀ {ρ : Measure (ℕ → ℝ)}, (∀ᵐ η ∂ρ, ∀ m, η m ∈ Ioo (0 : ℝ) 1) →
      ∀ᵐ y ∂ρ.map πn, ∀ k : Fin n, y k ∈ Ioo (0 : ℝ) 1 :=
    fun hρ => (ae_map_iff hmπ.aemeasurable measurableSet_Ioo_pi).mpr (hρ.mono fun η hη k => hη k.1)
  have hIic_oo : ∀ u : Fin n → ℝ, (∀ k, u k ∈ Ioo (0 : ℝ) 1) →
      ν₁ (Iic u) = ν₂ (Iic u) := fun u hu => by
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν₁ _) (measure_ne_top ν₂ _)]
    dsimp only [ν₁, ν₂]; rw [Measure.map_apply hmπ measurableSet_Iic,
      Measure.map_apply hmπ measurableSet_Iic, ← measureReal_def, ← measureReal_def,
      show πn ⁻¹' Iic u = boxSet Fin.val u by ext η; simp [πn, Pi.le_def],
      hμ_box n u hu, stationaryMeasure_box_eq_phiLimit hp Fin.val_injective
        fun k => Ioo_subset_Icc_self (hu k)]
  have hIic_all : ∀ u : Fin n → ℝ, ν₁ (Iic u) = ν₂ (Iic u) := fun u => by
    by_cases hpos : ∀ k : Fin n, 0 < u k
    · let cap : ℕ → Fin n → ℝ := fun m k => min (u k) (1 - 1 / ((m : ℝ) + 2))
      have hae_eq : ∀ {ν : Measure (Fin n → ℝ)}, (∀ᵐ y ∂ν, ∀ k : Fin n, y k ∈ Ioo (0 : ℝ) 1) →
          ν (Iic u) = ν (⋃ m : ℕ, Iic (cap m)) := fun hν => by
        refine measure_congr ?_; filter_upwards [hν] with y hy
        simp only [mem_Iic, Pi.le_def, mem_iUnion]
        refine ⟨fun hyu => ?_, fun ⟨m, hym⟩ k => (hym k).trans (min_le_left _ _)⟩
        have hex : ∀ k : Fin n, ∃ m : ℕ, y k ≤ 1 - 1 / ((m : ℝ) + 2) := fun k => by
          obtain ⟨m, hm⟩ := exists_nat_gt ((1 - y k)⁻¹)
          have hinv : 1 / ((m : ℝ) + 2) ≤ 1 - y k := by
            rw [one_div, inv_le_comm₀ (by positivity) (sub_pos.mpr (hy k).2)]; linarith
          exact ⟨m, by linarith⟩
        choose m hm using hex; refine ⟨(Finset.univ.sup m : ℕ), fun k => le_min (hyu k) ?_⟩
        have hle : (m k : ℝ) + 2 ≤ ((Finset.univ.sup m : ℕ) : ℝ) + 2 := by
          exact_mod_cast Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ k)) 2
        linarith [hm k, one_div_le_one_div_of_le (a := (m k : ℝ) + 2) (by positivity) hle]
      have hmono : Monotone (fun m => Iic (cap m)) := fun a b hab y hy k =>
        (hy k).trans (min_le_min le_rfl (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hab 2)) 1))
      rw [hae_eq (hν_ae hμ_ae), hae_eq (hν_ae (stationaryMeasure_ae_mem_Ioo p)),
        hmono.measure_iUnion, hmono.measure_iUnion]
      refine iSup_congr fun m => hIic_oo (cap m) fun k => ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      exact ⟨lt_min (hpos k) (sub_pos.mpr ((div_lt_one hm_pos).mpr (by linarith))),
        (min_le_right _ _).trans_lt (sub_lt_self 1 (by positivity))⟩
    · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, u k₀ ≤ 0 := by
        by_contra hno; exact hpos fun k => lt_of_not_ge fun hle => hno ⟨k, hle⟩
      have hzero : ∀ {ν : Measure (Fin n → ℝ)}, (∀ᵐ y ∂ν, ∀ k : Fin n, y k ∈ Ioo (0 : ℝ) 1) →
          ν (Iic u) = 0 := fun hν => measure_mono_null
        (t := {y : Fin n → ℝ | ¬∀ k, y k ∈ Ioo (0 : ℝ) 1})
        (fun y hy hall => not_lt.mpr ((hy k₀).trans hk₀) (hall k₀).1) (ae_iff.mp hν)
      rw [hzero (hν_ae hμ_ae), hzero (hν_ae (stationaryMeasure_ae_mem_Ioo p))]
  refine Measure.ext_of_generateFrom_of_cover_subset (generateFrom_eq_pi
      (fun _ => (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)).symm)
      (fun _ => ⟨fun m : ℕ => Iic (m : ℝ), fun m => ⟨m, rfl⟩, by
        ext x; simpa using ⟨⌈|x|⌉₊, (le_abs_self x).trans (Nat.le_ceil _)⟩⟩)).symm
    (IsPiSystem.pi fun _ => isPiSystem_Iic) (by rintro _ ⟨m, rfl⟩; exact ⟨fun _ => Iic (m : ℝ),
      fun _ _ => ⟨(m : ℝ), rfl⟩, by ext y; simp [Pi.le_def]⟩)
    (countable_range (fun m : ℕ => Iic (fun _ : Fin n => (m : ℝ))))
    (by rw [sUnion_range]; ext y; simpa [Pi.le_def] using
        ⟨⌈∑ k : Fin n, |y k|⌉₊, fun k => ((le_abs_self (y k)).trans (Finset.single_le_sum
          (fun j _ => abs_nonneg (y j)) (Finset.mem_univ k))).trans (Nat.le_ceil _)⟩)
    (by rintro _ ⟨m, rfl⟩; exact measure_ne_top ν₁ _)
    (by rintro _ ⟨f, hf, rfl⟩; choose u hu using fun i : Fin n => hf i (mem_univ i)
        rw [show pi univ f = Iic u by ext y; simp [← hu, Pi.le_def], hIic_all u])
private theorem canonicalMeasure_ae_U_mem_Ioo (μ₀ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ₀]
    (p : unitInterval) :
    ∀ᵐ ω ∂canonicalMeasure μ₀ p, ∀ s m, ω.2.2 s m ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro m; rw [ae_iff,
    show {ω : CanonicalSpace | ω.2.2 s m ∉ Ioo (0 : ℝ) 1} =
      univ ×ˢ (univ ×ˢ Set.pi (({s} : Finset ℕ) : Set ℕ)
        (fun _ => Set.pi (({m} : Finset ℕ) : Set ℕ) (fun _ => (Ioo (0 : ℝ) 1)ᶜ))) by
          ext ω; simp, canonicalMeasure_def, Measure.prod_prod, Measure.prod_prod,
    Measure.infinitePi_pi _ fun _ _ => MeasurableSet.pi (Finset.countable_toSet _) fun _ _ =>
      measurableSet_Ioo.compl]
  simp only [Finset.prod_singleton, Measure.infinitePi_pi _ fun _ _ => measurableSet_Ioo.compl,
    measure_univ]
  change 1 * (1 * (TauCeti.Probability.uniformMeasure 0 1) {x : ℝ | x ∉ Ioo (0 : ℝ) 1}) = 0
  rw [ae_iff.mp uniformMeasure_zero_one_ae_mem_Ioo, mul_zero, mul_zero]

/-- One-step stationarity: if $\eta_0$ has law `stationaryMeasure p` ($p < 1$), so does $\eta_1$. -/
theorem corollary_1_step {p : unitInterval} (hp : p ≠ 1) :
    (canonicalMeasure (stationaryMeasure p) p).map
      (fun ω : CanonicalSpace => catastropheTrajectory ω.1 ω.2.1 ω.2.2 1) =
    stationaryMeasure p := by
  have := isProbabilityMeasure_stationaryMeasure hp
  let stepOne : CanonicalSpace → (ℕ → ℝ) := fun ω => catastropheTrajectory ω.1 ω.2.1 ω.2.2 1
  have : IsProbabilityMeasure ((canonicalMeasure (stationaryMeasure p) p).map stepOne) :=
    ⟨by rw [Measure.map_apply (measurable_catastropheTrajectory 1) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  refine eq_stationaryMeasure_of_box_eq_phiLimit hp _ fun n u hu => ?_
  let E : Set CanonicalSpace := stepOne ⁻¹' boxSet Fin.val u
  let Ctrue : Set CanonicalSpace := {ω : CanonicalSpace | ω.2.1 0 = true}
  have hCtrue : MeasurableSet Ctrue := by
    change MeasurableSet (((fun f : ℕ → Bool => f 0) ∘ Prod.fst ∘ Prod.snd) ⁻¹' {true})
    exact ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))
      (measurableSet_singleton true)
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (Subtype.coe_ne_coe.mpr hp)
  obtain ⟨hu0, hu1⟩ := prod_mem_Icc fun k => Ioo_subset_Icc_self (hu k)
  have hup_lt : (∏ k : Fin n, u k) * (p : ℝ) < 1 := by nlinarith [p.2.1]
  have hBox_prod : ∀ (S₀ : Set (ℕ → ℝ)) (b : Bool), (canonicalMeasure (stationaryMeasure p) p).real
        (S₀ ×ˢ ({B : ℕ → Bool | B 0 = b} ×ˢ {U : ℕ → ℕ → ℝ | ∀ k : Fin n, U 0 k.1 ≤ u k})) =
      (stationaryMeasure p).real S₀ * ((catastropheBernoulli p) {b}).toReal * ∏ k : Fin n, u k := by
    intro S₀ b; rw [canonicalMeasure_def, ← innovationArrayMeasure_def, measureReal_def,
      Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← measureReal_def,
      show ((bernoulliSeqMeasure p) {B : ℕ → Bool | B 0 = b}).toReal =
        ((catastropheBernoulli p) {b}).toReal by
          rw [bernoulliSeqMeasure_def]
          change ((Measure.infinitePi fun _ : ℕ => catastropheBernoulli p)
            {B : ℕ → Bool | B 0 ∈ ({b} : Set Bool)}).toReal = _
          rw [infinitePi_coord (catastropheBernoulli p) 0 (measurableSet_singleton b)],
      show (innovationArrayMeasure {U : ℕ → ℕ → ℝ | ∀ k : Fin n, U 0 k.1 ≤ u k}).toReal =
        ∏ k : Fin n, u k by
          change (innovationArrayMeasure {U : ℕ → ℕ → ℝ | U 0 ∈ boxSet Fin.val u}).toReal = _
          rw [innovationArrayMeasure_def, infinitePi_coord _ 0 (measurableSet_box Fin.val u),
            infinitePi_uniform_box Fin.val_injective fun k => Ioo_subset_Icc_self (hu k),
            ENNReal.toReal_ofReal hu0], mul_assoc]
  rw [measureReal_def, Measure.map_apply (measurable_catastropheTrajectory 1)
      (measurableSet_box Fin.val u), ← measureReal_def, ← measureReal_inter_add_sdiff hCtrue,
    Set.sdiff_eq, show Ctrueᶜ = {ω : CanonicalSpace | ω.2.1 0 = false} by ext ω; simp [Ctrue],
    show E ∩ Ctrue = boxSet Fin.val u ×ˢ ({B : ℕ → Bool | B 0 = true} ×ˢ
        {U : ℕ → ℕ → ℝ | ∀ k : Fin n, U 0 k.1 ≤ u k}) by
      ext ⟨η₀, B, U⟩; simp only [E, boxSet, Ctrue, stepOne, mem_inter_iff, mem_preimage,
        mem_ofPred_eq, catastropheTrajectory_succ, catastropheTrajectory_zero, mem_prod]
      refine ⟨fun ⟨h1, hB⟩ => ?_, fun ⟨hη, hB, hU⟩ => ?_⟩
      · simp only [hB, catastropheStep_true, max_le_iff] at h1
        exact ⟨fun k => (h1 k).1, hB, fun k => (h1 k).2⟩
      · simp only [hB, catastropheStep_true, max_le_iff] at *
        exact ⟨fun k => ⟨hη k, hU k⟩, trivial⟩,
    show E ∩ {ω : CanonicalSpace | ω.2.1 0 = false} = univ ×ˢ ({B : ℕ → Bool | B 0 = false} ×ˢ
        {U : ℕ → ℕ → ℝ | ∀ k : Fin n, U 0 k.1 ≤ u k}) by
      ext ⟨η₀, B, U⟩; simp only [E, boxSet, stepOne, mem_inter_iff, mem_preimage, mem_ofPred_eq,
        catastropheTrajectory_succ, catastropheTrajectory_zero, mem_prod, mem_univ, true_and]
      exact ⟨fun ⟨h1, hB⟩ => ⟨hB,
        fun k => by simpa [hB, catastropheStep_false] using h1 k⟩,
        fun ⟨hB, hU⟩ => ⟨fun k => by simp [hB, catastropheStep_false, hU k], hB⟩⟩,
    hBox_prod, hBox_prod, probReal_univ, catastropheBernoulli_singleton_true,
    catastropheBernoulli_singleton_false, ENNReal.toReal_ofReal p.2.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2),
    stationaryMeasure_box_eq_phiLimit hp Fin.val_injective fun k => Ioo_subset_Icc_self (hu k),
    show phiLimit (p : ℝ) (∏ k : Fin n, u k) * (p : ℝ) * ∏ k : Fin n, u k +
        1 * (1 - (p : ℝ)) * ∏ k : Fin n, u k =
      (p : ℝ) * (∏ k : Fin n, u k) * phiLimit (p : ℝ) (∏ k : Fin n, u k) +
        (1 - (p : ℝ)) * (∏ k : Fin n, u k) by ring, phiLimit_fixed_point hup_lt.ne]
private theorem catastropheTrajectory_add_one (η₀ : ℕ → ℝ) (B : ℕ → Bool) (U : ℕ → ℕ → ℝ) (t : ℕ) :
    catastropheTrajectory η₀ B U (t + 1) = catastropheTrajectory (catastropheTrajectory η₀ B U 1)
        (TauCeti.Probability.shift Bool B) (TauCeti.Probability.shift (ℕ → ℝ) U) t := by
  induction t with | zero => rfl | succ t ih => rw [catastropheTrajectory_succ, ih]; rfl
private theorem infinitePi_map_zero_shift {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] : (Measure.infinitePi fun _ : ℕ => ν).map
        (fun f : ℕ → α => (f 0, TauCeti.Probability.shift α f)) =
      ν.prod (Measure.infinitePi fun _ : ℕ => ν) := by
  have hind : IndepFun (fun f : ℕ → α => f 0) (TauCeti.Probability.shift α)
      (Measure.infinitePi fun _ : ℕ => ν) := TauCeti.Probability.indepFun_of_measurable_blockSigma
      ((iIndepFun_infinitePi (X := fun _ y => y) fun _ => measurable_id).precomp
        Subtype.val_injective) (fun _ _ => measurable_pi_apply _)
      (Set.disjoint_singleton_left.mpr fun h : 0 ∈ range Nat.succ =>
        Nat.succ_ne_zero _ h.choose_spec)
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun j (ω : ℕ → α) => ω j) rfl)
      (@Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma _ _) _ _ fun i =>
        TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun j (ω : ℕ → α) => ω j) (Set.mem_range_self i))
  rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
      TauCeti.Probability.measurable_shift.aemeasurable, Measure.infinitePi_map_eval]
  congr 1; exact Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective
private theorem measurable_catastropheStep :
    Measurable (fun q : (ℕ → ℝ) × Bool × (ℕ → ℝ) => catastropheStep q.2.1 q.1 q.2.2) :=
  measurable_pi_iff.mpr fun n =>
    Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
      (((measurable_pi_apply n).comp measurable_fst).max
        ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)))
      ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))
private theorem map_catastropheTrajectory_succ (μ₀ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ₀]
    (p : unitInterval) (t : ℕ) : (canonicalMeasure μ₀ p).map
      (fun ω : CanonicalSpace => catastropheTrajectory ω.1 ω.2.1 ω.2.2 (t + 1)) =
    (canonicalMeasure ((canonicalMeasure μ₀ p).map
        (fun ω : CanonicalSpace => catastropheTrajectory ω.1 ω.2.1 ω.2.2 1)) p).map
      (fun ω : CanonicalSpace => catastropheTrajectory ω.1 ω.2.1 ω.2.2 t) := by
  let stepOne : CanonicalSpace → (ℕ → ℝ) := fun ω => catastropheTrajectory ω.1 ω.2.1 ω.2.2 1
  let split {α : Type} (f : ℕ → α) : α × (ℕ → α) := (f 0, TauCeti.Probability.shift α f)
  have hsplit : ∀ {α : Type} [MeasurableSpace α], Measurable (@split α) :=
    fun {_ _} => (measurable_pi_apply 0).prodMk TauCeti.Probability.measurable_shift
  let Φ := Prod.map (id : (ℕ → ℝ) → ℕ → ℝ) (Prod.map (@split Bool) (@split (ℕ → ℝ)))
  have hΦ : Measurable Φ := measurable_id.prodMap (hsplit.prodMap hsplit)
  let B₀ := catastropheBernoulli p; let B' := bernoulliSeqMeasure p
  let U₀ := iidUniformMeasure; let U' := innovationArrayMeasure
  have hΦ_map : (canonicalMeasure μ₀ p).map Φ = μ₀.prod ((B₀.prod B').prod (U₀.prod U')) := by
    rw [canonicalMeasure_def, ← Measure.map_prod_map μ₀ _ measurable_id (hsplit.prodMap hsplit),
      Measure.map_id, ← Measure.map_prod_map _ _ hsplit hsplit, bernoulliSeqMeasure_def,
      infinitePi_map_zero_shift B₀]
    dsimp only [B', U₀, U']
    rw [innovationArrayMeasure_def,
      infinitePi_map_zero_shift (Measure.infinitePi fun _ : ℕ =>
        TauCeti.Probability.uniformMeasure 0 1),
      ← bernoulliSeqMeasure_def, ← iidUniformMeasure_def]
  let stepOne₀ : (ℕ → ℝ) × Bool × (ℕ → ℝ) → (ℕ → ℝ) := fun q => catastropheStep q.2.1 q.1 q.2.2
  let rearr : (ℕ → ℝ) × (Bool × (ℕ → Bool)) × ((ℕ → ℝ) × (ℕ → ℕ → ℝ)) →
      ((ℕ → ℝ) × Bool × (ℕ → ℝ)) × (ℕ → Bool) × (ℕ → ℕ → ℝ) :=
    fun q => ((q.1, q.2.1.1, q.2.2.1), (q.2.1.2, q.2.2.2))
  have hrearr : Measurable rearr := (measurable_fst.prodMk
      ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  let g := Prod.map stepOne₀ (id : (ℕ → Bool) × (ℕ → ℕ → ℝ) → _) ∘ rearr
  have hg : Measurable g := (measurable_catastropheStep.prodMap measurable_id).comp hrearr
  have hrearr_map : ((canonicalMeasure μ₀ p).map Φ).map rearr =
      (μ₀.prod (B₀.prod U₀)).prod (B'.prod U') := by
    symm; refine Measure.prod_eq fun U V hU hV => ?_
    rw [Measure.map_apply hrearr (hU.prod hV), hΦ_map, Measure.prod_apply (hrearr (hU.prod hV)),
      Measure.prod_apply hU]
    simp_rw [show ∀ η₀, ((B₀.prod B').prod (U₀.prod U')) (Prod.mk η₀ ⁻¹' (rearr ⁻¹' (U ×ˢ V))) =
        (B₀.prod U₀) (Prod.mk η₀ ⁻¹' U) * (B'.prod U') V from fun η₀ => by
      have hm_s := (hrearr (hU.prod hV)).preimage (measurable_prodMk_left (x := η₀))
      have hmU := hU.preimage (measurable_prodMk_left (x := η₀))
      rw [Measure.prod_apply hm_s, Measure.prod_apply hmU,
        lintegral_prod _ (measurable_measure_prodMk_left _ hm_s).aemeasurable,
        ← lintegral_mul_const _ (measurable_measure_prodMk_left _ hmU)]
      refine lintegral_congr fun b₀ => ?_
      simp_rw [show ∀ bs,
          (U₀.prod U') (Prod.mk (b₀, bs) ⁻¹' (Prod.mk η₀ ⁻¹' (rearr ⁻¹' (U ×ˢ V)))) =
          U₀ (Prod.mk b₀ ⁻¹' (Prod.mk η₀ ⁻¹' U)) * U' (Prod.mk bs ⁻¹' V) from fun bs => by
        rw [show Prod.mk (b₀, bs) ⁻¹' (Prod.mk η₀ ⁻¹' (rearr ⁻¹' (U ×ˢ V))) =
          (Prod.mk b₀ ⁻¹' (Prod.mk η₀ ⁻¹' U)) ×ˢ (Prod.mk bs ⁻¹' V) by ext ⟨u₀, U''⟩; simp [rearr],
          Measure.prod_prod]]
      rw [lintegral_const_mul _ (measurable_measure_prodMk_left _ hV), Measure.prod_apply hV]]
    rw [lintegral_mul_const _ (measurable_measure_prodMk_left _ hU)]
  have hstep1_map : (canonicalMeasure μ₀ p).map stepOne =
      (μ₀.prod ((catastropheBernoulli p).prod iidUniformMeasure)).map stepOne₀ := by
    rw [show stepOne = (stepOne₀ ∘ Prod.fst) ∘ rearr ∘ Φ by ext ω n; rfl,
      ← Measure.map_map (measurable_catastropheStep.comp measurable_fst) (hrearr.comp hΦ),
      ← Measure.map_map hrearr hΦ, hrearr_map,
      ← Measure.map_map measurable_catastropheStep measurable_fst, map_fst_prod_prob]
  rw [show (fun ω : CanonicalSpace => catastropheTrajectory ω.1 ω.2.1 ω.2.2 (t + 1)) =
      (fun ω : CanonicalSpace => catastropheTrajectory ω.1 ω.2.1 ω.2.2 t) ∘ g ∘ Φ by
      ext ω n; rw [catastropheTrajectory_add_one]; rfl,
    ← Measure.map_map (measurable_catastropheTrajectory t) (hg.comp hΦ), ← Measure.map_map hg hΦ,
    ← Measure.map_map (measurable_catastropheStep.prodMap measurable_id) hrearr,
    hrearr_map, ← Measure.map_prod_map _ _ measurable_catastropheStep measurable_id,
    Measure.map_id, ← hstep1_map]
  dsimp only [B', U']; rw [innovationArrayMeasure_def, ← canonicalMeasure_def]
private theorem map_catastropheTrajectory_eq_of_step {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ]
    {p : unitInterval} (hstat : (canonicalMeasure μ p).map
      (fun ω : CanonicalSpace => catastropheTrajectory ω.1 ω.2.1 ω.2.2 1) = μ) (t : ℕ) :
    (canonicalMeasure μ p).map
      (fun ω : CanonicalSpace => catastropheTrajectory ω.1 ω.2.1 ω.2.2 t) = μ := by
  induction t with | zero => simp only [catastropheTrajectory_zero]; rw [canonicalMeasure_def,
    map_fst_prod_prob] | succ t ih => rw [map_catastropheTrajectory_succ, hstat, ih]
/-- Multi-step stationarity: starting from `stationaryMeasure p` ($p < 1$), $\eta_t$ has law
`stationaryMeasure p` for all $t \ge 0$. -/
theorem corollary_1 {p : unitInterval} (hp : p ≠ 1) (t : ℕ) :
    (canonicalMeasure (stationaryMeasure p) p).map
      (fun ω : CanonicalSpace => catastropheTrajectory ω.1 ω.2.1 ω.2.2 t) =
    stationaryMeasure p := by
  have := isProbabilityMeasure_stationaryMeasure hp; exact
    map_catastropheTrajectory_eq_of_step (corollary_1_step hp) t

/-- General probability space version of Corollary 1: on any probability space $(\Omega, P)$
carrying a measurable initial configuration $\eta_0 : \Omega \to (\mathbb{N} \to \mathbb{R})$ with
law `stationaryMeasure p` ($p \ne 1$), an i.i.d. Bernoulli($p$) environment sequence $B$, and an
i.i.d. Uniform$(0, 1)$ innovation array $U$ such that $\eta_0, B, U$ are mutually independent,
$\eta_t$ has law `stationaryMeasure p` for all $t \ge 0$. -/
theorem corollary_1_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 1)
    {η₀ : Ω → ℕ → ℝ} {B : Ω → ℕ → Bool} {U : Ω → ℕ → ℕ → ℝ}
    (hη₀ : Measurable η₀) (hB : Measurable B) (hU : Measurable U)
    (hη₀_law : P.map η₀ = stationaryMeasure p)
    (hB_law : P.map B = bernoulliSeqMeasure p) (hU_law : P.map U = innovationArrayMeasure)
    (hindep₁ : IndepFun η₀ (fun ω => (B ω, U ω)) P) (hindep₂ : IndepFun B U P) :
    ∀ t : ℕ, P.map (fun ω => catastropheTrajectory (η₀ ω) (B ω) (U ω) t) =
      stationaryMeasure p := by
  intro t
  have hΦ : Measurable (fun ω : Ω => (η₀ ω, B ω, U ω)) := hη₀.prodMk (hB.prodMk hU)
  have hmap := map_triple_eq_canonicalMeasure hη₀ hB hU hB_law hU_law hindep₁ hindep₂
  rw [hη₀_law] at hmap
  rw [show (fun ω : Ω => catastropheTrajectory (η₀ ω) (B ω) (U ω) t) =
      (fun ω : CanonicalSpace => catastropheTrajectory ω.1 ω.2.1 ω.2.2 t) ∘
        (fun ω : Ω => (η₀ ω, B ω, U ω)) from rfl,
    ← Measure.map_map (measurable_catastropheTrajectory t) hΦ, hmap]
  exact corollary_1 hp t

private theorem catastropheTrajectory_mem_Ioo_of_exists_catastrophe {η₀ : ℕ → ℝ} {B : ℕ → Bool}
    {U : ℕ → ℕ → ℝ} {t n : ℕ} (hcat : ∃ s < t, B s = false)
    (hU : ∀ s < t, U s n ∈ Ioo (0 : ℝ) 1) :
    catastropheTrajectory η₀ B U t n ∈ Ioo (0 : ℝ) 1 := by
  induction t with
  | zero => rcases hcat with ⟨s, hs, _⟩; omega
  | succ t ih =>
    by_cases hBt : B t = false
    · simp only [catastropheTrajectory_succ, catastropheStep_false, hBt]
      exact hU t (Nat.lt_succ_self t)
    · have hBt_true : B t = true := by cases h : B t <;> simp_all
      rcases hcat with ⟨s, hs, hBs⟩
      have hst : s < t := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | rfl
        · exact h
        · simp [hBt_true] at hBs
      have hprev := ih ⟨s, hst, hBs⟩ fun r hr => hU r (hr.trans (Nat.lt_succ_self t))
      have hcur := hU t (Nat.lt_succ_self t)
      simp only [catastropheTrajectory_succ, catastropheStep_true, hBt_true]
      exact ⟨lt_max_of_lt_left hprev.1, max_lt hprev.2 hcur.2⟩

/-- Any probability measure $\mu$ on $\mathbb{N} \to \mathbb{R}$ that is invariant under one step
of the dynamics ($p \ne 1$) is supported almost surely on $(0, 1)^{\mathbb{N}}$. -/
theorem ae_mem_Ioo_of_stationary {p : unitInterval} (hp : p ≠ 1) (μ : Measure (ℕ → ℝ))
    [IsProbabilityMeasure μ]
    (hstat : (canonicalMeasure μ p).map
      (fun ω : CanonicalSpace => catastropheTrajectory ω.1 ω.2.1 ω.2.2 1) = μ) :
    ∀ᵐ η ∂μ, ∀ n, η n ∈ Ioo (0 : ℝ) 1 := by
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (Subtype.coe_ne_coe.mpr hp)
  have hinv := map_catastropheTrajectory_eq_of_step hstat
  rw [ae_all_iff]
  intro n
  let S : Set (ℕ → ℝ) := {η : ℕ → ℝ | η n ∉ Ioo (0 : ℝ) 1}
  have hS : MeasurableSet S := ((measurable_pi_apply n) measurableSet_Ioo).compl
  have hbound : ∀ t : ℕ, μ.real S ≤ (p : ℝ) ^ t := fun t => by
    let NoCat : Set CanonicalSpace := {ω : CanonicalSpace | ∀ s < t, ω.2.1 s = true}
    let BadU : Set CanonicalSpace := {ω : CanonicalSpace | ¬∀ s m, ω.2.2 s m ∈ Ioo (0 : ℝ) 1}
    have hsub : (fun ω : CanonicalSpace => catastropheTrajectory ω.1 ω.2.1 ω.2.2 t) ⁻¹' S ⊆
        NoCat ∪ BadU := fun ω hω => by
      by_cases hnc : ω ∈ NoCat
      · exact Or.inl hnc
      · refine Or.inr ?_
        intro hU
        simp only [NoCat, mem_ofPred_eq, not_forall, Bool.not_eq_true] at hnc
        rcases hnc with ⟨s, hs, hBs⟩
        exact hω
          (catastropheTrajectory_mem_Ioo_of_exists_catastrophe ⟨s, hs, hBs⟩ fun r _ => hU r n)
    have hNoCat : (canonicalMeasure μ p).real NoCat = (p : ℝ) ^ t := by
      rw [show NoCat = univ ×ˢ ({B : ℕ → Bool | ∀ s < t, B s = true} ×ˢ univ) by
          ext ω; simp [NoCat],
        measureReal_def, canonicalMeasure_def, Measure.prod_prod, Measure.prod_prod]
      simp only [measure_univ, one_mul, mul_one]
      rw [← measureReal_def, bernoulliSeqMeasure_forall_true_real]
    have hBadU : (canonicalMeasure μ p).real BadU = 0 := by
      rw [measureReal_def, ae_iff.mp (canonicalMeasure_ae_U_mem_Ioo μ p), ENNReal.toReal_zero]
    have hle := (measureReal_mono hsub).trans
      (measureReal_union_le (μ := canonicalMeasure μ p) NoCat BadU)
    rw [hNoCat, hBadU, add_zero] at hle
    conv_lhs => rw [← hinv t, map_measureReal_apply (measurable_catastropheTrajectory t) hS]
    exact hle
  have hle0 : μ.real S ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one p.2.1 hp_lt) (Eventually.of_forall hbound)
  have hreal0 : μ.real S = 0 := le_antisymm hle0 measureReal_nonneg
  rw [ae_iff]
  change μ S = 0
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
  exact hreal0.resolve_right (measure_ne_top μ S)

/-- Uniqueness of the stationary distribution: any probability measure $\mu$ on
$\mathbb{N} \to \mathbb{R}$ that is invariant under one step equals `stationaryMeasure p`. -/
theorem stationaryMeasure_unique {p : unitInterval} (hp : p ≠ 1)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hstat : (canonicalMeasure μ p).map
      (fun ω : CanonicalSpace => catastropheTrajectory ω.1 ω.2.1 ω.2.2 1) = μ) :
    μ = stationaryMeasure p := by
  have hinv := map_catastropheTrajectory_eq_of_step hstat
  refine eq_stationaryMeasure_of_box_eq_phiLimit hp μ fun n u hu => ?_
  have hlim := theorem_2 μ hp Fin.val_injective hu
  change Tendsto (fun t : ℕ => (canonicalMeasure μ p).real (trajBoxSet Fin.val u t)) _ _ at hlim
  rw [show (fun t : ℕ => (canonicalMeasure μ p).real (trajBoxSet Fin.val u t)) =
      fun _ => μ.real (boxSet Fin.val u) by
        ext t; conv_rhs => rw [← hinv t, measureReal_def,
          Measure.map_apply (measurable_catastropheTrajectory t) (measurableSet_box Fin.val u),
          ← measureReal_def]
        rfl] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- General probability space uniqueness of the stationary distribution: on any probability space
$(\Omega, P)$ carrying a measurable initial configuration $\eta_0 : \Omega \to (\mathbb{N} \to
\mathbb{R})$ with law $\mu$, an i.i.d. Bernoulli($p$) environment sequence $B$ ($p \ne 1$), and
an i.i.d. Uniform$(0, 1)$ innovation array $U$ such that $\eta_0, B, U$ are mutually independent
and the one-step state $\eta_1$ also has law $\mu$, we have $\mu = \text{stationaryMeasure } p$.
-/
theorem stationaryMeasure_unique_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 1) (μ : Measure (ℕ → ℝ))
    {η₀ : Ω → ℕ → ℝ} {B : Ω → ℕ → Bool} {U : Ω → ℕ → ℕ → ℝ}
    (hη₀ : Measurable η₀) (hB : Measurable B) (hU : Measurable U)
    (hη₀_law : P.map η₀ = μ)
    (hB_law : P.map B = bernoulliSeqMeasure p) (hU_law : P.map U = innovationArrayMeasure)
    (hindep₁ : IndepFun η₀ (fun ω => (B ω, U ω)) P) (hindep₂ : IndepFun B U P)
    (hstat : P.map (fun ω => catastropheTrajectory (η₀ ω) (B ω) (U ω) 1) = μ) :
    μ = stationaryMeasure p := by
  have : IsProbabilityMeasure μ :=
    ⟨by rw [← hη₀_law, Measure.map_apply hη₀ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine stationaryMeasure_unique hp μ ?_
  have hΦ : Measurable (fun ω : Ω => (η₀ ω, B ω, U ω)) := hη₀.prodMk (hB.prodMk hU)
  have hmap := map_triple_eq_canonicalMeasure hη₀ hB hU hB_law hU_law hindep₁ hindep₂
  rw [hη₀_law] at hmap
  rw [← hmap, Measure.map_map (measurable_catastropheTrajectory 1) hΦ]
  exact hstat

/-! ### Stationary two-site indicator covariance -/
/-- Stationary covariance of $\mathbf{1}_{\{\eta(i_1) \le u_1\}}$ and
$\mathbf{1}_{\{\eta(i_2) \le u_2\}}$ at distinct sites $i_1 \ne i_2$ for $p < 1$ and
$u_1, u_2 \in (0, 1)$. -/
theorem stationary_indicator_covariance {p : unitInterval} (hp1 : p ≠ 1) {i₁ i₂ : ℕ}
    (hi : i₁ ≠ i₂) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hu₂ : u₂ ∈ Ioo (0 : ℝ) 1) :
    ProbabilityTheory.covariance (fun η : ℕ → ℝ => (Iic u₁).indicator (1 : ℝ → ℝ) (η i₁))
        (fun η : ℕ → ℝ => (Iic u₂).indicator (1 : ℝ → ℝ) (η i₂))
        (stationaryMeasure p) = (1 - (p : ℝ)) * (p : ℝ) * u₁ * u₂ * ((1 - u₁) * (1 - u₂)) /
        ((1 - u₁ * u₂ * (p : ℝ)) * (1 - u₁ * (p : ℝ)) * (1 - u₂ * (p : ℝ))) := by
  have := isProbabilityMeasure_stationaryMeasure hp1
  let S₁ : Set (ℕ → ℝ) := {η : ℕ → ℝ | η i₁ ≤ u₁}; let S₂ : Set (ℕ → ℝ) := {η : ℕ → ℝ | η i₂ ≤ u₂}
  have hS₁ : MeasurableSet S₁ := measurable_pi_apply i₁ measurableSet_Iic
  have hS₂ : MeasurableSet S₂ := measurable_pi_apply i₂ measurableSet_Iic
  have hlp : ∀ {S : Set (ℕ → ℝ)}, MeasurableSet S → MemLp (S.indicator (1 : (ℕ → ℝ) → ℝ)) 2
      (stationaryMeasure p) := fun {S} hS => MemLp.of_bound
    (measurable_const.indicator hS).aestronglyMeasurable 1
    (ae_of_all _ fun η => by by_cases hη : η ∈ S <;> simp [hη])
  have hbox1 : ∀ (i : ℕ) {u : ℝ}, u ∈ Ioo (0 : ℝ) 1 →
      (stationaryMeasure p).real {η : ℕ → ℝ | η i ≤ u} = phiLimit (p : ℝ) u := fun i {u} hu => by
    simpa using stationaryMeasure_box_eq_phiLimit hp1 (ι := fun _ : Fin 1 => i)
      (u := fun _ : Fin 1 => u) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => Ioo_subset_Icc_self hu)
  have hι : Function.Injective (![i₁, i₂] : Fin 2 → ℕ) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hlt12 : u₁ * u₂ < 1 := by nlinarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2]
  have hInd (i : ℕ) (u : ℝ) : (fun η : ℕ → ℝ => (Iic u).indicator (1 : ℝ → ℝ) (η i)) =
      {η : ℕ → ℝ | η i ≤ u}.indicator 1 := by ext η; simp [Set.indicator]
  rw [hInd i₁ u₁, hInd i₂ u₂, covariance_eq_sub (hlp hS₁) (hlp hS₂),
    show (S₁.indicator (1 : (ℕ → ℝ) → ℝ)) * (S₂.indicator 1) = (S₁ ∩ S₂).indicator 1 by
      ext η; by_cases h1 : η ∈ S₁ <;> by_cases h2 : η ∈ S₂ <;> simp [h1, h2],
    integral_indicator_one (hS₁.inter hS₂), integral_indicator_one hS₁, integral_indicator_one hS₂,
    show (stationaryMeasure p).real (S₁ ∩ S₂) = phiLimit (p : ℝ) (u₁ * u₂) by
      rw [show S₁ ∩ S₂ = boxSet ![i₁, i₂] ![u₁, u₂] by
        ext η; simp [boxSet, S₁, S₂, Fin.forall_fin_two]]
      simpa [boxSet, Fin.prod_univ_two] using stationaryMeasure_box_eq_phiLimit hp1 hι
        (u := ![u₁, u₂]) fun k => by fin_cases k <;> exact Ioo_subset_Icc_self ‹_›,
    hbox1 i₁ hu₁, hbox1 i₂ hu₂, stationary_indicator_cov_formula
      (by have : 0 ≤ u₁ * u₂ := mul_nonneg hu₁.1.le hu₂.1.le; nlinarith [hlt12, p.2.1, p.2.2])
      (by nlinarith [hu₁.1, hu₁.2, p.2.1, p.2.2]) (by nlinarith [hu₂.1, hu₂.2, p.2.1, p.2.2])]
/-- Strict positivity of the stationary two-site indicator covariance for $p, u_1, u_2 \in (0, 1)$
and distinct sites $i_1 \ne i_2$. -/
theorem stationary_indicator_covariance_pos {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : p ≠ 1) {i₁ i₂ : ℕ} (hi : i₁ ≠ i₂) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Ioo (0 : ℝ) 1) :
    0 < ProbabilityTheory.covariance (fun η : ℕ → ℝ => (Iic u₁).indicator (1 : ℝ → ℝ) (η i₁))
      (fun η : ℕ → ℝ => (Iic u₂).indicator (1 : ℝ → ℝ) (η i₂)) (stationaryMeasure p) := by
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (Subtype.coe_ne_coe.mpr hp1)
  rw [stationary_indicator_covariance hp1 hi hu₁ hu₂, ← stationary_indicator_cov_formula
    (by nlinarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2, p.2.1, mul_lt_mul_of_pos_left hu₂.2 hu₁.1])
      (by nlinarith [hu₁.1, hu₁.2, p.2.1]) (by nlinarith [hu₂.1, hu₂.2, p.2.1])]
  exact stationary_indicator_cov_pos hp0 hp_lt hu₁.1 hu₁.2 hu₂.1 hu₂.2

/-- General probability space stationary two-site indicator covariance: on any probability space
$(\Omega, P)$ carrying a measurable configuration $\eta : \Omega \to (\mathbb{N} \to \mathbb{R})$
with law `stationaryMeasure p` ($0 < p < 1$), for distinct sites $i_1 \ne i_2$ and
$u_1, u_2 \in (0, 1)$, the covariance of $\mathbf{1}_{\{\eta(i_1) \le u_1\}}$ and
$\mathbf{1}_{\{\eta(i_2) \le u_2\}}$ equals the exact rational formula and is strictly positive. -/
theorem stationary_indicator_covariance_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : p ≠ 1) {η : Ω → ℕ → ℝ} (hη : Measurable η)
    (hη_law : P.map η = stationaryMeasure p) {i₁ i₂ : ℕ} (hi : i₁ ≠ i₂)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hu₂ : u₂ ∈ Ioo (0 : ℝ) 1) :
    ProbabilityTheory.covariance (fun ω => (Iic u₁).indicator (1 : ℝ → ℝ) (η ω i₁))
        (fun ω => (Iic u₂).indicator (1 : ℝ → ℝ) (η ω i₂)) P =
      (1 - (p : ℝ)) * (p : ℝ) * u₁ * u₂ * ((1 - u₁) * (1 - u₂)) /
        ((1 - u₁ * u₂ * (p : ℝ)) * (1 - u₁ * (p : ℝ)) * (1 - u₂ * (p : ℝ))) ∧
    0 < ProbabilityTheory.covariance (fun ω => (Iic u₁).indicator (1 : ℝ → ℝ) (η ω i₁))
        (fun ω => (Iic u₂).indicator (1 : ℝ → ℝ) (η ω i₂)) P := by
  let f₁ : (ℕ → ℝ) → ℝ := fun x => (Iic u₁).indicator (1 : ℝ → ℝ) (x i₁)
  let f₂ : (ℕ → ℝ) → ℝ := fun x => (Iic u₂).indicator (1 : ℝ → ℝ) (x i₂)
  have hf₁ : Measurable f₁ :=
    (measurable_one.indicator measurableSet_Iic).comp (measurable_pi_apply i₁)
  have hf₂ : Measurable f₂ :=
    (measurable_one.indicator measurableSet_Iic).comp (measurable_pi_apply i₂)
  have hcov : ProbabilityTheory.covariance (fun ω => (Iic u₁).indicator (1 : ℝ → ℝ) (η ω i₁))
      (fun ω => (Iic u₂).indicator (1 : ℝ → ℝ) (η ω i₂)) P =
      ProbabilityTheory.covariance f₁ f₂ (stationaryMeasure p) := by
    have hmap := ProbabilityTheory.covariance_map
      (μ := P) (Z := η) hf₁.aestronglyMeasurable hf₂.aestronglyMeasurable hη.aemeasurable
    rw [hη_law] at hmap
    exact hmap.symm
  rw [hcov]
  exact ⟨stationary_indicator_covariance hp1 hi hu₁ hu₂,
    stationary_indicator_covariance_pos hp0 hp1 hi hu₁ hu₂⟩

/-- Unconditional non-degenerate joint-hypothesis witness on `CanonicalSpace` at
$p = 1/2$, distinct sites $i_1 = 0 \ne 1 = i_2$, and thresholds $u_1 = 1/2, u_2 = 1/3$,
instantiating all hypotheses and conclusions of `theorem_2_general`, `corollary_1_general`,
`stationaryMeasure_unique_general`, and `stationary_indicator_covariance_pos`. -/
theorem theorem_2_and_corollary_1_nonvacuity :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let P : Measure CanonicalSpace := canonicalMeasure (stationaryMeasure p) p
    let η₀ : CanonicalSpace → ℕ → ℝ := Prod.fst
    let B : CanonicalSpace → ℕ → Bool := Prod.fst ∘ Prod.snd
    let U : CanonicalSpace → ℕ → ℕ → ℝ := Prod.snd ∘ Prod.snd
    let i₁ : ℕ := 0
    let i₂ : ℕ := 1
    let u₁ : ℝ := 1 / 2
    let u₂ : ℝ := 1 / 3
    0 < (p : ℝ) ∧ p ≠ 1 ∧ IsProbabilityMeasure P ∧
      Measurable η₀ ∧ Measurable B ∧ Measurable U ∧
      P.map η₀ = stationaryMeasure p ∧
      P.map B = bernoulliSeqMeasure p ∧
      P.map U = innovationArrayMeasure ∧
      IndepFun η₀ (fun ω => (B ω, U ω)) P ∧
      IndepFun B U P ∧
      P.map (fun ω => catastropheTrajectory (η₀ ω) (B ω) (U ω) 1) = stationaryMeasure p ∧
      i₁ ≠ i₂ ∧ u₁ ∈ Ioo (0 : ℝ) 1 ∧ u₂ ∈ Ioo (0 : ℝ) 1 ∧
      Tendsto (fun t => P.real
        {ω | ∀ k : Fin 2,
          catastropheTrajectory (η₀ ω) (B ω) (U ω) t (![i₁, i₂] k) ≤ ![u₁, u₂] k})
        atTop (nhds (phiLimit (p : ℝ) (∏ k : Fin 2, ![u₁, u₂] k))) ∧
      (∀ t : ℕ, P.map (fun ω => catastropheTrajectory (η₀ ω) (B ω) (U ω) t) =
        stationaryMeasure p) ∧
      (∀ μ : Measure (ℕ → ℝ), P.map η₀ = μ →
        P.map (fun ω => catastropheTrajectory (η₀ ω) (B ω) (U ω) 1) = μ →
        μ = stationaryMeasure p) ∧
      0 < ProbabilityTheory.covariance
        (fun η : ℕ → ℝ => (Iic u₁).indicator (1 : ℝ → ℝ) (η i₁))
        (fun η : ℕ → ℝ => (Iic u₂).indicator (1 : ℝ → ℝ) (η i₂))
        (stationaryMeasure p) ∧
      0 < ProbabilityTheory.covariance
        (fun ω : CanonicalSpace => (Iic u₁).indicator (1 : ℝ → ℝ) (η₀ ω i₁))
        (fun ω : CanonicalSpace => (Iic u₂).indicator (1 : ℝ → ℝ) (η₀ ω i₂)) P := by
  intro p P η₀ B U i₁ i₂ u₁ u₂
  have hp0 : 0 < (p : ℝ) := by norm_num [p]
  have hp1 : p ≠ 1 := by
    intro h
    have hval : (p : ℝ) = (1 : ℝ) := congrArg Subtype.val h
    norm_num [p] at hval
  have hstat_prob : IsProbabilityMeasure (stationaryMeasure p) :=
    isProbabilityMeasure_stationaryMeasure hp1
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_canonicalMeasure (stationaryMeasure p) p
  have hη₀ : Measurable η₀ := measurable_fst
  have hB : Measurable B := measurable_fst.comp measurable_snd
  have hU : Measurable U := measurable_snd.comp measurable_snd
  have hP_eq :
      P = (stationaryMeasure p).prod ((bernoulliSeqMeasure p).prod innovationArrayMeasure) := by
    dsimp [P]
    rw [canonicalMeasure_def, innovationArrayMeasure_def]
  have hη₀_law : P.map η₀ = stationaryMeasure p := by
    rw [hP_eq]; exact map_fst_prod_prob _ _
  have hBU_law :
      P.map (fun ω => (B ω, U ω)) = (bernoulliSeqMeasure p).prod innovationArrayMeasure := by
    rw [hP_eq]; exact map_snd_prod_prob _ _
  have hB_law : P.map B = bernoulliSeqMeasure p := by
    change P.map (Prod.fst ∘ fun ω : CanonicalSpace => (B ω, U ω)) = _
    rw [← Measure.map_map measurable_fst (hB.prodMk hU), hBU_law]
    exact map_fst_prod_prob _ _
  have hU_law : P.map U = innovationArrayMeasure := by
    change P.map (Prod.snd ∘ fun ω : CanonicalSpace => (B ω, U ω)) = _
    rw [← Measure.map_map measurable_snd (hB.prodMk hU), hBU_law]
    exact map_snd_prod_prob _ _
  have hindep₁ : IndepFun η₀ (fun ω => (B ω, U ω)) P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map hη₀.aemeasurable
      (hB.prodMk hU).aemeasurable).mpr ?_
    rw [show (fun ω : CanonicalSpace => (η₀ ω, (B ω, U ω))) = id from rfl,
      Measure.map_id, hη₀_law, hBU_law, ← hP_eq]
  have hindep₂ : IndepFun B U P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hU.aemeasurable).mpr ?_
    rw [hBU_law, hB_law, hU_law]
  have hcor : ∀ t : ℕ, P.map (fun ω => catastropheTrajectory (η₀ ω) (B ω) (U ω) t) =
      stationaryMeasure p :=
    corollary_1_general hp1 hη₀ hB hU hη₀_law hB_law hU_law hindep₁ hindep₂
  have hstat : P.map (fun ω => catastropheTrajectory (η₀ ω) (B ω) (U ω) 1) =
      stationaryMeasure p := hcor 1
  have hi : i₁ ≠ i₂ := by decide
  have hu₁ : u₁ ∈ Ioo (0 : ℝ) 1 := by norm_num [u₁]
  have hu₂ : u₂ ∈ Ioo (0 : ℝ) 1 := by norm_num [u₂]
  have hι : Function.Injective (![i₁, i₂] : Fin 2 → ℕ) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hu : ∀ k : Fin 2, ![u₁, u₂] k ∈ Ioo (0 : ℝ) 1 := fun k => by
    fin_cases k <;> assumption
  exact ⟨hp0, hp1, hP_prob, hη₀, hB, hU, hη₀_law, hB_law, hU_law, hindep₁, hindep₂, hstat,
    hi, hu₁, hu₂,
    theorem_2_general hp1 hη₀ hB hU hB_law hU_law hindep₁ hindep₂ hι hu,
    hcor,
    fun μ h1 h2 =>
      stationaryMeasure_unique_general hp1 μ hη₀ hB hU h1 hB_law hU_law hindep₁ hindep₂ h2,
    stationary_indicator_covariance_pos hp0 hp1 hi hu₁ hu₂,
    (stationary_indicator_covariance_general hp0 hp1 hη₀ hη₀_law hi hu₁ hu₂).2⟩

end Papers.arxiv_2211_00751
