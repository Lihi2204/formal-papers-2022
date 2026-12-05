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

public import Mathlib.Probability.CDF
public import Papers.arxiv_2211_00751.Model
public import TauCeti.Probability.DeFinetti.Representation
public import TauCeti.Probability.Exchangeability.ConditionallyIID.Moments
public import TauCeti.Probability.Exchangeability.IID
public import TauCeti.Probability.Exchangeability.Map

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2211_00751.Renewal
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext

/-!
# Exchangeability, de Finetti representation, and fixed-time joint distributions

Formalizes Sections 2.1, 2.3, 2.4, and Theorem 1 of Rinaldo B. Schinazi,
*Collective evolution under catastrophes* (`arXiv:2211.00751`).

## Main declarations

* `deFinetti_indicator`, `exchangeable_catastropheTrajectory`, `exchangeable_siteIndicator`,
  and `deFinetti_siteIndicator` — exchangeability along the dynamics and de Finetti
  representation
  $\mathbb{P}(Z_0 = z_0, \dots, Z_{n-1} = z_{n-1}) = \mathbb{E}[T^{s_n}(1 - T)^{n - s_n}]$.
* `conditionalEnvMeasure`, `cond_iIndepFun_catastropheTrajectory`,
  `cond_site_cdf_eq_thetaProcess`, and `cond_block_cdf_eq_prod_thetaProcess` — conditional
  independence of sites given $B$ and conditional marginal and joint c.d.f.s via $\Theta_t$.
* `prod_thetaProcess_eq`, `siteIndicator_deFinetti_eq_thetaProcess`, `theorem_1`,
  `theorem_1_prefix`, `theorem_1_canonical`, `single_site_cdf_eq_phiTime`,
  `cdf_site_eq_phiTime`, and `theorem_1_nonvacuity` — multiplicative identity for $\Theta_t$,
  explicit de Finetti parameter identification, Theorem 1 on canonical and general spaces,
  single-site marginal c.d.f.s, and joint-hypothesis non-vacuity witness.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2211_00751

/-! ### Permutation invariance and exchangeability of $(\eta_t)$ and $(\mathbf{I}_t(n, u))$ -/

private def catastropheFinSites {m : ℕ} (x : Fin m → ℝ) (B : ℕ → Bool) (v : ℕ → Fin m → ℝ) :
    ℕ → Fin m → ℝ
  | 0 => x
  | t + 1 => fun i => if B t then max (catastropheFinSites x B v t i) (v t i) else v t i
private theorem catastropheTrajectory_comp_fin {m : ℕ} (η₀ : ℕ → ℝ) (B : ℕ → Bool)
    (U : ℕ → ℕ → ℝ) (k : Fin m → ℕ) (t : ℕ) :
    (fun i : Fin m => catastropheTrajectory η₀ B U t (k i)) =
      catastropheFinSites (fun i => η₀ (k i)) B (fun s i => U s (k i)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    ext i; simp only [catastropheTrajectory_succ, catastropheStep_def, catastropheFinSites, ← ih]
private theorem measurable_catastropheFinSites {m : ℕ} (t : ℕ) :
    Measurable fun z : (Fin m → ℝ) × (ℕ → Bool) × (ℕ → Fin m → ℝ) =>
      catastropheFinSites z.1 z.2.1 z.2.2 t := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
    refine measurable_pi_iff.mpr fun i => ?_
    have hB : Measurable fun z : (Fin m → ℝ) × (ℕ → Bool) × (ℕ → Fin m → ℝ) => z.2.1 t :=
      (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
    have hU : Measurable fun z : (Fin m → ℝ) × (ℕ → Bool) × (ℕ → Fin m → ℝ) => z.2.2 t i :=
      (measurable_pi_apply i).comp
        ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))
    exact Measurable.ite (hB (measurableSet_singleton true))
      (((measurable_pi_apply i).comp ih).max hU) hU
private theorem measurable_catastropheTrajectory_eval (t n : ℕ) :
    Measurable fun ω : CanonicalSpace => catastropheTrajectory ω.1 ω.2.1 ω.2.2 t n :=
  (measurable_pi_apply n).comp (measurable_catastropheTrajectory t)
private theorem measurable_siteIndicator_eval (t n : ℕ) (u : ℝ) :
    Measurable fun ω : CanonicalSpace =>
      siteIndicator (catastropheTrajectory ω.1 ω.2.1 ω.2.2 t) u n :=
  (measurable_one.indicator measurableSet_Iic).comp (measurable_catastropheTrajectory_eval t n)

section Exchangeability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η₀ : Ω → ℕ → ℝ} {B : Ω → ℕ → Bool} {U : Ω → ℕ → ℕ → ℝ}
  (hη₀_meas : ∀ n, Measurable fun ω => η₀ ω n) (hB_meas : ∀ t, Measurable fun ω => B ω t)
  (hU_meas : ∀ t n, Measurable fun ω => U ω t n)
  (hη₀ : TauCeti.Probability.Exchangeable P fun n ω => η₀ ω n)
  (hindep₁ : IndepFun η₀ (fun ω => (B ω, U ω)) P) (hindep₂ : IndepFun B U P)
  (hU_time : iIndepFun (fun t ω => U ω t) P) (hU_space : ∀ t, iIndepFun (fun n ω => U ω t n) P)
  (hU_ident : ∀ t n, IdentDistrib (fun ω => U ω t n) (fun ω => U ω t 0) P P)

private theorem measurable_env_triple (hη₀_meas : ∀ n, Measurable fun ω => η₀ ω n)
    (hB_meas : ∀ t, Measurable fun ω => B ω t) (hU_meas : ∀ t n, Measurable fun ω => U ω t n) :
    Measurable fun ω => (η₀ ω, B ω, U ω) :=
  (measurable_pi_iff.mpr hη₀_meas).prodMk ((measurable_pi_iff.mpr hB_meas).prodMk
    (measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr (hU_meas s)))

include hη₀_meas hB_meas hU_meas hη₀ hindep₁ hindep₂ hU_time hU_space hU_ident

/-- If the initial configuration `η₀` is exchangeable and `(η₀, B, U)` are mutually independent
with `(U t ·)_{n : ℕ}` i.i.d. across sites for each `t`, then `(η_t(n))_{n : ℕ}` is exchangeable
for every `t : ℕ`. -/
theorem exchangeable_catastropheTrajectory : ∀ t : ℕ, TauCeti.Probability.Exchangeable P
    fun n ω => catastropheTrajectory (η₀ ω) (B ω) (U ω) t n := by
  have mη₀ := measurable_pi_iff.mpr hη₀_meas; have mB := measurable_pi_iff.mpr hB_meas
  have mU : Measurable U := measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr (hU_meas t)
  have hU_law : P.map U = Measure.infinitePi fun t => P.map fun ω => U ω t :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map fun t => measurable_pi_iff.mpr (hU_meas t)).mp hU_time
  have hjoint : P.map (fun ω => (η₀ ω, B ω, U ω)) = (P.map η₀).prod ((P.map B).prod (P.map U)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map mη₀.aemeasurable (mB.prodMk mU).aemeasurable).mp
        hindep₁, (indepFun_iff_map_prod_eq_prod_map_map mB.aemeasurable mU.aemeasurable).mp hindep₂]
  intro t m σ
  let proj : (Fin m → ℕ) → CanonicalSpace → (Fin m → ℝ) × (ℕ → Bool) × (ℕ → Fin m → ℝ) :=
    fun k z => (fun i => z.1 (k i), z.2.1, fun s i => z.2.2 s (k i))
  have mproj : ∀ k : Fin m → ℕ, Measurable (proj k) := fun k =>
    (measurable_pi_iff.mpr fun i => (measurable_pi_apply (k i)).comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_pi_iff.mpr fun s =>
        measurable_pi_iff.mpr fun i => (measurable_pi_apply (k i)).comp
          ((measurable_pi_apply s).comp (measurable_snd.comp measurable_snd))))
  have hproj_law : ∀ k : Fin m → ℕ, (P.map fun ω => (η₀ ω, B ω, U ω)).map (proj k) =
      (TauCeti.Probability.blockLaw P (fun n ω => η₀ ω n) k).prod ((P.map B).prod
        (Measure.infinitePi fun s => TauCeti.Probability.blockLaw P (fun n ω => U ω s n) k)) :=
    fun k => by
    have m1 : Measurable fun x : ℕ → ℝ => fun i : Fin m => x (k i) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (k i)
    have m3 : Measurable fun u : ℕ → ℕ → ℝ => fun s (i : Fin m) => u s (k i) :=
      measurable_pi_iff.mpr fun s => m1.comp (measurable_pi_apply s)
    have : ∀ s, IsProbabilityMeasure (P.map fun ω => U ω s) := fun s =>
      ⟨by simp [Measure.map_apply (measurable_pi_iff.mpr (hU_meas s)) MeasurableSet.univ]⟩
    rw [hjoint, show proj k = Prod.map (fun x : ℕ → ℝ => fun i : Fin m => x (k i))
        (Prod.map id (fun u : ℕ → ℕ → ℝ => fun s (i : Fin m) => u s (k i))) from rfl,
      ← Measure.map_prod_map _ _ m1 (measurable_id.prodMap m3),
      ← Measure.map_prod_map _ _ measurable_id m3, Measure.map_id, Measure.map_map m1 mη₀,
      hU_law, Measure.infinitePi_map_pi (μ := fun s => P.map fun ω => U ω s) (hf := fun _ => m1)]
    simp_rw [fun s => show (P.map fun ω => U ω s).map (fun x : ℕ → ℝ => fun i : Fin m => x (k i)) =
      TauCeti.Probability.blockLaw P (fun n ω => U ω s n) k by
      rw [TauCeti.Probability.blockLaw_def, Measure.map_map m1 (measurable_pi_iff.mpr (hU_meas s))]
      rfl]
    rw [TauCeti.Probability.blockLaw_def]; rfl
  have hfin : ∀ k : Fin m → ℕ,
      TauCeti.Probability.blockLaw P (fun n ω => catastropheTrajectory (η₀ ω) (B ω) (U ω) t n) k =
        ((P.map fun ω => (η₀ ω, B ω, U ω)).map (proj k)).map
          fun z => catastropheFinSites z.1 z.2.1 z.2.2 t := fun k => by
    rw [TauCeti.Probability.blockLaw_def,
      Measure.map_map (measurable_catastropheFinSites t) (mproj k),
      Measure.map_map ((measurable_catastropheFinSites t).comp (mproj k))
        (measurable_env_triple hη₀_meas hB_meas hU_meas)]
    exact congrArg (Measure.map · P)
      (funext fun ω => catastropheTrajectory_comp_fin (η₀ ω) (B ω) (U ω) k t)
  rw [TauCeti.Probability.prefixLaw_def, hfin, hfin, hproj_law, hproj_law, hη₀ m σ]; congr 4
  exact funext fun s =>
    (TauCeti.Probability.Exchangeable.of_iIndepFun_identDistrib (hU_space s) (hU_ident s)) m σ

/-- For every $t \ge 0$ and $u \in \mathbb{R}$, the threshold indicator sequence
$(\mathbf{I}_t(n, u))_{n \in \mathbb{N}}$ is exchangeable. -/
theorem exchangeable_siteIndicator (t : ℕ) (u : ℝ) : TauCeti.Probability.Exchangeable P
    fun n ω => siteIndicator (catastropheTrajectory (η₀ ω) (B ω) (U ω) t) u n :=
  (exchangeable_catastropheTrajectory hη₀_meas hB_meas hU_meas hη₀
    hindep₁ hindep₂ hU_time hU_space hU_ident t).map_values
      (measurable_one.indicator measurableSet_Iic) fun n =>
        ((measurable_catastropheTrajectory_eval t n).comp
          (measurable_env_triple hη₀_meas hB_meas hU_meas)).aemeasurable

end Exchangeability

/-- General de Finetti representation for any exchangeable $\{0, 1\}$-valued indicator sequence
$(Z_n)_{n \in \mathbb{N}}$ (equation (1) in `arXiv:2211.00751`, Section 2.1): existence of a unique
mixing law $\pi$ on `ProbabilityMeasure ℝ`, a directing random probability measure $\nu$, and a
$[0, 1]$-valued random variable $T$ satisfying
$\mathbb{P}(Z_0 = z_0, \dots, Z_{n-1} = z_{n-1}) = \mathbb{E}[T^{s_n}(1 - T)^{n - s_n}]$. -/
theorem deFinetti_indicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ n, Measurable (Z n))
    (hZ_exch : TauCeti.Probability.Exchangeable P Z)
    (hZ_bool : ∀ n ω, Z n ω = 0 ∨ Z n ω = 1) :
    (∃! π : ProbabilityMeasure (ProbabilityMeasure ℝ),
      TauCeti.Probability.pathLaw P Z = (π : Measure (ProbabilityMeasure ℝ)).bind
        fun Q => Measure.infinitePi fun _ : ℕ => (Q : Measure ℝ)) ∧
    (∃ (ν : Ω → ProbabilityMeasure ℝ) (T : Ω → ℝ),
      TauCeti.Probability.ConditionallyIIDWith P Z ν ∧ Measurable T ∧
      (∀ ω, 0 ≤ T ω ∧ T ω ≤ 1) ∧
      ∀ (n : ℕ) (z : Fin n → ℝ), (∀ i, z i = 0 ∨ z i = 1) →
        let s := (Finset.univ.filter fun i : Fin n => z i = 1).card
        P.real {ω | ∀ i : Fin n, Z i.val ω = z i} = ∫ ω, T ω ^ s * (1 - T ω) ^ (n - s) ∂P) := by
  refine ⟨TauCeti.Probability.deFinetti_mixture hZ_exch fun n => (hZ_meas n).aemeasurable, ?_⟩
  obtain ⟨ν, hν⟩ := (TauCeti.Probability.conditionallyIID_of_exchangeable hZ_exch
    fun n => (hZ_meas n).aemeasurable).exists_directing
  let T : Ω → ℝ := fun ω => ((ν ω : Measure ℝ) {1}).toReal
  have hS_meas : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  have hae_supp : ∀ᵐ ω ∂P, (ν ω : Measure ℝ) ({0, 1}ᶜ) = 0 := by
    refine (lintegral_eq_zero_iff
      ((TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply hS_meas.compl).comp
        hν.measurable_directing)).mp ?_
    have hempty : Z 0 ⁻¹' ({0, 1} : Set ℝ)ᶜ = ∅ := by
      ext ω
      simp only [mem_preimage, mem_compl_iff, mem_insert_iff, mem_singleton_iff,
        mem_empty_iff_false, iff_false, not_not]
      exact hZ_bool 0 ω
    simpa [hempty] using (hν.lintegral_mul_indicator_single 0 (g := fun _ => (1 : ℝ≥0∞))
      measurable_const hS_meas.compl).symm
  refine ⟨ν, T, hν, (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply_toReal
      (measurableSet_singleton 1)).comp hν.measurable_directing,
    fun _ => ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩, fun n z hz => by
    dsimp only
    set s := (Finset.univ.filter fun i : Fin n => z i = 1).card
    have hrect : P.real {ω | ∀ i : Fin n, Z i.val ω = z i} =
        (∫⁻ ω, ∏ i : Fin n, (ν ω : Measure ℝ) {z i} ∂P).toReal := by
      have h1 := (TauCeti.Probability.mixedIIDWith_of_conditionallyIIDWith hν).blockLaw_univ_pi
        Fin.val Fin.val_injective (fun i => {z i}) fun _ => measurableSet_singleton _
      have h2 := TauCeti.Probability.blockLaw_apply_rectangle P Z Fin.val
        (fun i => (hZ_meas i.val).aemeasurable) (fun i => {z i}) fun _ =>
          measurableSet_singleton _
      simp only [mem_singleton_iff] at h2
      rw [measureReal_def, ← h2, h1]
    have hprod_meas : Measurable fun ω => ∏ i : Fin n, (ν ω : Measure ℝ) {z i} :=
      Finset.measurable_prod Finset.univ fun i _ =>
        (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply
          (measurableSet_singleton (z i))).comp hν.measurable_directing
    rw [hrect, ← integral_toReal hprod_meas.aemeasurable
      (ae_of_all _ fun ω => (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _).lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hae_supp] with ω hω
    have hzero_val : ((ν ω : Measure ℝ) {0}).toReal = 1 - T ω := by
      have huniv : (ν ω : Measure ℝ) ({0} ∪ {1}) = 1 := by
        have h1 : (ν ω : Measure ℝ) ({0, 1} ∪ {0, 1}ᶜ) = 1 := by rw [union_compl_self, measure_univ]
        rwa [measure_union disjoint_compl_right hS_meas.compl, hω, add_zero,
          show ({0, 1} : Set ℝ) = {0} ∪ {1} by ext x; simp [or_comm]] at h1
      rw [measure_union (by simp) (measurableSet_singleton 1)] at huniv
      have h2 := congrArg ENNReal.toReal huniv
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h2
      linarith
    rw [ENNReal.toReal_prod,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => z i = 1),
      Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.prod_const,
      Finset.prod_congr rfl (fun i hi => by
        rcases hz i with h0 | h1
        · rw [h0, hzero_val]
        · exact absurd h1 (Finset.mem_filter.mp hi).2), Finset.prod_const,
      show (Finset.univ.filter (fun i : Fin n => ¬ z i = 1)).card = n - s by
        rw [show Finset.univ.filter (fun i : Fin n => ¬ z i = 1) =
            Finset.univ \ Finset.univ.filter (fun i : Fin n => z i = 1) by ext i; simp,
          Finset.card_sdiff]
        simp [s]]⟩

section Exchangeability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η₀ : Ω → ℕ → ℝ} {B : Ω → ℕ → Bool} {U : Ω → ℕ → ℕ → ℝ}
  (hη₀_meas : ∀ n, Measurable fun ω => η₀ ω n) (hB_meas : ∀ t, Measurable fun ω => B ω t)
  (hU_meas : ∀ t n, Measurable fun ω => U ω t n)
  (hη₀ : TauCeti.Probability.Exchangeable P fun n ω => η₀ ω n)
  (hindep₁ : IndepFun η₀ (fun ω => (B ω, U ω)) P) (hindep₂ : IndepFun B U P)
  (hU_time : iIndepFun (fun t ω => U ω t) P) (hU_space : ∀ t, iIndepFun (fun n ω => U ω t n) P)
  (hU_ident : ∀ t n, IdentDistrib (fun ω => U ω t n) (fun ω => U ω t 0) P P)

include hη₀_meas hB_meas hU_meas hη₀ hindep₁ hindep₂ hU_time hU_space hU_ident

/-- De Finetti representation for the exchangeable indicator sequence
$Z_n = \mathbf{1}_{\{\eta_t(n) \le u\}}$: existence of a unique mixing law $\pi$ on
`ProbabilityMeasure ℝ`, a directing random probability measure $\nu$, and a $[0, 1]$-valued
random variable $T$ satisfying
$\mathbb{P}(Z_0 = z_0, \dots, Z_{n-1} = z_{n-1}) = \mathbb{E}[T^{s_n}(1 - T)^{n - s_n}]$. -/
theorem deFinetti_siteIndicator (t : ℕ) (u : ℝ) :
    let Z : ℕ → Ω → ℝ := fun n ω => siteIndicator (catastropheTrajectory (η₀ ω) (B ω) (U ω) t) u n
    (∃! π : ProbabilityMeasure (ProbabilityMeasure ℝ),
      TauCeti.Probability.pathLaw P Z = (π : Measure (ProbabilityMeasure ℝ)).bind
        fun Q => Measure.infinitePi fun _ : ℕ => (Q : Measure ℝ)) ∧
    (∃ (ν : Ω → ProbabilityMeasure ℝ) (T : Ω → ℝ),
      TauCeti.Probability.ConditionallyIIDWith P Z ν ∧ Measurable T ∧
      (∀ ω, 0 ≤ T ω ∧ T ω ≤ 1) ∧
      ∀ (n : ℕ) (z : Fin n → ℝ), (∀ i, z i = 0 ∨ z i = 1) →
        let s := (Finset.univ.filter fun i : Fin n => z i = 1).card
        P.real {ω | ∀ i : Fin n, Z i.val ω = z i} = ∫ ω, T ω ^ s * (1 - T ω) ^ (n - s) ∂P) := by
  intro Z
  have hZ_meas : ∀ n, Measurable (Z n) := fun n =>
    (measurable_siteIndicator_eval t n u).comp (measurable_env_triple hη₀_meas hB_meas hU_meas)
  have hZ_exch : TauCeti.Probability.Exchangeable P Z := exchangeable_siteIndicator
    hη₀_meas hB_meas hU_meas hη₀ hindep₁ hindep₂ hU_time hU_space hU_ident t u
  exact deFinetti_indicator hZ_meas hZ_exch fun n ω => siteIndicator_zero_or_one _ u n

end Exchangeability

/-! ### Conditional independence across sites and identification of $\Theta_t(u)$ -/

/-- The conditional probability measure over `(η₀, U)` given the environment sequence `B`,
with i.i.d. `TauCeti.Probability.uniformMeasure 0 1` initial values and innovations. -/
noncomputable def conditionalEnvMeasure : Measure ((ℕ → ℝ) × (ℕ → ℕ → ℝ)) :=
  (Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1).prod
    (Measure.infinitePi fun _ : ℕ =>
      Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1)

/-- Unfolding lemma for `conditionalEnvMeasure`. -/
theorem conditionalEnvMeasure_def :
    conditionalEnvMeasure =
      (Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1).prod
        (Measure.infinitePi fun _ : ℕ =>
          Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1) := by
  rw [conditionalEnvMeasure]

instance isProbabilityMeasure_conditionalEnvMeasure :
    IsProbabilityMeasure conditionalEnvMeasure := by unfold conditionalEnvMeasure; infer_instance

private noncomputable abbrev uniformPi : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1

private def siteEval (B : ℕ → Bool) : ℕ → ℝ × (ℕ → ℝ) → ℝ
  | 0, d => d.1
  | t + 1, d => if B t then max (siteEval B t d) (d.2 t) else d.2 t
private theorem catastropheTrajectory_eq_siteEval (η₀ : ℕ → ℝ) (B : ℕ → Bool)
    (U : ℕ → ℕ → ℝ) (t k : ℕ) :
    catastropheTrajectory η₀ B U t k = siteEval B t (η₀ k, fun s => U s k) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [catastropheTrajectory_succ, catastropheStep_def, siteEval, ih]
private theorem measurable_siteEval (B : ℕ → Bool) (t : ℕ) : Measurable (siteEval B t) := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
    refine Measurable.ite (measurable_const (a := B t) (measurableSet_singleton true)) ?_ ?_
    · exact ih.max ((measurable_pi_apply t).comp measurable_snd)
    · exact (measurable_pi_apply t).comp measurable_snd
private theorem measurable_siteData :
    Measurable fun z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) => fun k => (z.1 k, fun s => z.2 s k) :=
  measurable_pi_iff.mpr fun k => ((measurable_pi_apply k).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun s =>
      (measurable_pi_apply k).comp ((measurable_pi_apply s).comp measurable_snd))
private theorem lintegral_finset_prod_uniformPi (I : Finset ℕ) (f : ℕ → ℝ → ℝ≥0∞)
    (hf : ∀ k ∈ I, Measurable (f k)) :
    ∫⁻ x : ℕ → ℝ, ∏ k ∈ I, f k (x k) ∂uniformPi =
      ∏ k ∈ I, ∫⁻ a : ℝ, f k a ∂(TauCeti.Probability.uniformMeasure 0 1) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have mfa : Measurable fun x : ℕ → ℝ => f a (x a) :=
      (hf a (Finset.mem_insert_self a I)).comp (measurable_pi_apply a)
    have mfI : Measurable fun x : ℕ → ℝ => ∏ k ∈ I, f k (x k) := Finset.measurable_prod I
      fun k hk => (hf k (Finset.mem_insert_of_mem hk)).comp (measurable_pi_apply k)
    have hi := (iIndepFun_infinitePi (P := fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1)
      (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)).indepFun_finset
      {a} I (Finset.disjoint_singleton_left.mpr ha) fun i => measurable_pi_apply i
    have hind : IndepFun (fun x : ℕ → ℝ => f a (x a))
        (fun x : ℕ → ℝ => ∏ k ∈ I, f k (x k)) uniformPi := by
      rw [show (fun x : ℕ → ℝ => ∏ k ∈ I, f k (x k)) =
          (fun g : (i : I) → ℝ => ∏ k ∈ I.attach, f k.1 (g k)) ∘ fun x (i : I) => x i.val from
        funext fun x => (Finset.prod_attach I fun k => f k (x k)).symm]
      exact hi.comp ((hf a (Finset.mem_insert_self a I)).comp
          (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset ℕ))))
        (Finset.measurable_prod I.attach fun k _ =>
          (hf k.1 (Finset.mem_insert_of_mem k.2)).comp (measurable_pi_apply k))
    simp_rw [Finset.prod_insert ha]
    change ∫⁻ x : ℕ → ℝ,
      (fun p : ℝ≥0∞ × ℝ≥0∞ => p.1 * p.2) (f a (x a), ∏ k ∈ I, f k (x k)) ∂uniformPi = _
    rw [← lintegral_map (μ := uniformPi) (f := fun p : ℝ≥0∞ × ℝ≥0∞ => p.1 * p.2)
        (measurable_fst.mul measurable_snd) (mfa.prodMk mfI),
      (indepFun_iff_map_prod_eq_prod_map_map mfa.aemeasurable mfI.aemeasurable).mp hind,
      lintegral_prod_mul (f := fun x => x) (g := fun x => x)
        measurable_id.aemeasurable measurable_id.aemeasurable,
      lintegral_map (f := fun x => x) measurable_id mfa,
      lintegral_map (f := fun x => x) measurable_id mfI,
      ← lintegral_map (hf a (Finset.mem_insert_self a I)) (measurable_pi_apply a),
      Measure.infinitePi_map_eval, ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]
private theorem conditionalEnvMeasure_map_all_sites :
    conditionalEnvMeasure.map
        (fun z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) => fun k => (z.1 k, fun s => z.2 s k)) =
      Measure.infinitePi fun _ : ℕ =>
        (TauCeti.Probability.uniformMeasure 0 1).prod uniformPi := by
  let μU : Measure (ℕ → ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => uniformPi
  have m_sw : Measurable fun u : ℕ → ℕ → ℝ => fun k s => u s k :=
    measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr fun s =>
      (measurable_pi_apply k).comp (measurable_pi_apply s)
  have m_zip : Measurable fun p : (ℕ → ℝ) × (ℕ → ℕ → ℝ) => fun k => (p.1 k, p.2 k) :=
    measurable_pi_iff.mpr fun k => ((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)
  have hswap : μU.map (fun u : ℕ → ℕ → ℝ => fun k s => u s k) = μU := by
    rw [show (fun u : ℕ → ℕ → ℝ => fun k s => u s k) = (MeasurableEquiv.curry ℕ ℕ ℝ) ∘
          ((MeasurableEquiv.piCongrLeft (fun _ : ℕ × ℕ => ℝ) (Equiv.prodComm ℕ ℕ)) ∘
            (MeasurableEquiv.curry ℕ ℕ ℝ).symm) from by ext u k s; rfl,
      ← Measure.map_map (MeasurableEquiv.curry _ _ _).measurable
        ((MeasurableEquiv.piCongrLeft _ _).measurable.comp
          (MeasurableEquiv.curry _ _ _).symm.measurable),
      ← Measure.map_map (MeasurableEquiv.piCongrLeft _ _).measurable
        (MeasurableEquiv.curry _ _ _).symm.measurable,
      Measure.infinitePi_map_curry_symm
        (μ := fun _ _ : ℕ => TauCeti.Probability.uniformMeasure 0 1),
      Measure.infinitePi_map_piCongrLeft
        (fun _ : ℕ × ℕ => TauCeti.Probability.uniformMeasure 0 1) (Equiv.prodComm ℕ ℕ),
      Measure.infinitePi_map_curry
        (μ := fun _ _ : ℕ => TauCeti.Probability.uniformMeasure 0 1)]
  have h1 : conditionalEnvMeasure.map (fun z k => (z.1 k, fun s => z.2 s k)) =
      (uniformPi.prod μU).map (fun p : (ℕ → ℝ) × (ℕ → ℕ → ℝ) => fun k => (p.1 k, p.2 k)) := by
    unfold conditionalEnvMeasure
    rw [show (fun z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) => fun k => (z.1 k, fun s => z.2 s k)) =
        (fun p : (ℕ → ℝ) × (ℕ → ℕ → ℝ) => fun k => (p.1 k, p.2 k)) ∘
          Prod.map id (fun u : ℕ → ℕ → ℝ => fun k s => u s k) from rfl,
      ← Measure.map_map m_zip ((measurable_id (α := ℕ → ℝ)).prodMap m_sw),
      ← Measure.map_prod_map uniformPi μU (measurable_id (α := ℕ → ℝ)) m_sw, Measure.map_id, hswap]
  rw [h1]; refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hm_set : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | ∀ k ∈ s, (p.1 k, p.2 k) ∈ t k} :=
    m_zip (MeasurableSet.pi s.countable_toSet fun k _ => ht k)
  rw [Measure.map_apply m_zip (MeasurableSet.pi s.countable_toSet fun k _ => ht k)]
  change (uniformPi.prod μU) {p | ∀ k ∈ s, (p.1 k, p.2 k) ∈ t k} = _
  rw [← lintegral_indicator_one hm_set,
    lintegral_prod _ (measurable_one.indicator hm_set).aemeasurable]
  have hinner : ∀ x : ℕ → ℝ,
      ∫⁻ v : ℕ → ℕ → ℝ, ({p : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | ∀ k ∈ s, (p.1 k, p.2 k) ∈ t k}).indicator
        (1 : (ℕ → ℝ) × (ℕ → ℕ → ℝ) → ℝ≥0∞) (x, v) ∂μU =
      ∏ k ∈ s, ∫⁻ w : ℕ → ℝ,
        (t k).indicator (1 : ℝ × (ℕ → ℝ) → ℝ≥0∞) (x k, w) ∂uniformPi := fun x => by
    have hm_k : ∀ k ∈ s, MeasurableSet {w : ℕ → ℝ | (x k, w) ∈ t k} := fun k _ =>
      (measurable_prodMk_left (x := x k)) (ht k)
    have heq : (fun v : ℕ → ℕ → ℝ =>
        ({p : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | ∀ k ∈ s, (p.1 k, p.2 k) ∈ t k}).indicator
          (1 : (ℕ → ℝ) × (ℕ → ℕ → ℝ) → ℝ≥0∞) (x, v)) =
        (Set.pi (s : Set ℕ) fun k => {w : ℕ → ℝ | (x k, w) ∈ t k}).indicator 1 := by
      ext v; by_cases hv : ∀ k ∈ s, (x k, v k) ∈ t k
      · rw [Set.indicator_of_mem (a := (x, v)) hv,
          Set.indicator_of_mem (by simpa [Set.mem_pi] using hv)]; rfl
      · rw [Set.indicator_of_notMem (a := (x, v)) hv,
          Set.indicator_of_notMem (by simpa [Set.mem_pi] using hv)]
    rw [heq, lintegral_indicator_one (MeasurableSet.pi s.countable_toSet hm_k),
      Measure.infinitePi_pi _ hm_k]
    exact Finset.prod_congr rfl fun k hk => by rw [← lintegral_indicator_one (hm_k k hk)]; rfl
  simp_rw [hinner]
  rw [lintegral_finset_prod_uniformPi s _ fun k _ =>
    (measurable_one.indicator (ht k)).lintegral_prod_right']
  exact Finset.prod_congr rfl fun k _ => by
    rw [← lintegral_prod _ (measurable_one.indicator (ht k)).aemeasurable,
      lintegral_indicator_one (ht k)]
private theorem conditionalEnvMeasure_map_siteData (k : ℕ) :
    conditionalEnvMeasure.map (fun z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) => (z.1 k, fun s => z.2 s k)) =
      (TauCeti.Probability.uniformMeasure 0 1).prod uniformPi := by
  rw [show (fun z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) => (z.1 k, fun s => z.2 s k)) =
      (fun f : ℕ → ℝ × (ℕ → ℝ) => f k) ∘ (fun z => fun j => (z.1 j, fun s => z.2 s j)) from rfl,
    ← Measure.map_map (measurable_pi_apply k) measurable_siteData,
    conditionalEnvMeasure_map_all_sites, Measure.infinitePi_map_eval]
private theorem iIndepFun_siteData_conditionalEnvMeasure :
    iIndepFun (fun k (z : (ℕ → ℝ) × (ℕ → ℕ → ℝ)) => (z.1 k, fun s => z.2 s k))
      conditionalEnvMeasure := by
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (P := conditionalEnvMeasure)
    (X := fun k (z : (ℕ → ℝ) × (ℕ → ℕ → ℝ)) => (z.1 k, fun s => z.2 s k))
    fun k => (measurable_pi_apply k).comp measurable_siteData).mpr ?_
  simp_rw [conditionalEnvMeasure_map_siteData]; exact conditionalEnvMeasure_map_all_sites

/-- Conditioned on `B : ℕ → Bool`, the site coordinates `η_t(0), η_t(1), ...` are mutually
independent under `conditionalEnvMeasure` for every `t : ℕ`. -/
theorem cond_iIndepFun_catastropheTrajectory (B : ℕ → Bool) (t : ℕ) :
    iIndepFun (fun k (z : (ℕ → ℝ) × (ℕ → ℕ → ℝ)) => catastropheTrajectory z.1 B z.2 t k)
      conditionalEnvMeasure := by
  rw [show (fun k (z : (ℕ → ℝ) × (ℕ → ℕ → ℝ)) => catastropheTrajectory z.1 B z.2 t k) =
      fun k z => siteEval B t (z.1 k, fun s => z.2 s k) from
    funext fun k => funext fun z => catastropheTrajectory_eq_siteEval z.1 B z.2 t k]
  exact iIndepFun_siteData_conditionalEnvMeasure.comp (fun _ => siteEval B t)
    (fun _ => measurable_siteEval B t)

private def siteEvalFin (B : ℕ → Bool) : (t : ℕ) → ℝ → (Fin t → ℝ) → ℝ
  | 0, x, _ => x
  | t + 1, x, v =>
      if B t then max (siteEvalFin B t x fun s => v s.castSucc) (v (Fin.last t))
      else v (Fin.last t)
private theorem catastropheTrajectory_eq_siteEvalFin (η₀ : ℕ → ℝ) (B : ℕ → Bool)
    (U : ℕ → ℕ → ℝ) (t k : ℕ) :
    catastropheTrajectory η₀ B U t k = siteEvalFin B t (η₀ k) (fun s : Fin t => U s.val k) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [catastropheTrajectory_succ, catastropheStep_def, siteEvalFin, ih,
      Fin.val_castSucc, Fin.val_last]
private theorem measurable_siteEvalFin (B : ℕ → Bool) (t : ℕ) :
    Measurable fun p : ℝ × (Fin t → ℝ) => siteEvalFin B t p.1 p.2 := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
    have hm1 : Measurable fun p : ℝ × (Fin (t + 1) → ℝ) =>
        siteEvalFin B t p.1 (fun s : Fin t => p.2 s.castSucc) := ih.comp (measurable_fst.prodMk
      (measurable_pi_iff.mpr fun s => (measurable_pi_apply s.castSucc).comp measurable_snd))
    have hm2 : Measurable fun p : ℝ × (Fin (t + 1) → ℝ) => p.2 (Fin.last t) :=
      (measurable_pi_apply (Fin.last t)).comp measurable_snd
    exact Measurable.ite (measurable_const (a := B t) (measurableSet_singleton true))
      (hm1.max hm2) hm2

/-- Conditioned on `B : ℕ → Bool`, each site coordinate `η_t(k)` has marginal c.d.f.
$\mathbb{P}_{\eta_0, U}(\eta_t(k) \le u) = \Theta_t(u)$ for $u \in [0, 1]$. -/
theorem cond_site_cdf_eq_thetaProcess (B : ℕ → Bool) (t k : ℕ) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    conditionalEnvMeasure.real
      {z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | catastropheTrajectory z.1 B z.2 t k ≤ u} =
      thetaProcess u u B t := by
  let singleSite : Measure (ℝ × (ℕ → ℝ)) :=
    (TauCeti.Probability.uniformMeasure 0 1).prod uniformPi
  let siteMap : (ℕ → ℝ) × (ℕ → ℕ → ℝ) → ℝ × (ℕ → ℝ) := fun z => (z.1 k, fun s => z.2 s k)
  have m_site : Measurable siteMap := (measurable_pi_apply k).comp measurable_siteData
  have hU_entry : ∀ s : ℕ, conditionalEnvMeasure.map (fun z => z.2 s k) =
      TauCeti.Probability.uniformMeasure 0 1 :=
    fun s => by
    rw [show (fun z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) => z.2 s k) =
          ((fun w : ℕ → ℝ => w s) ∘ Prod.snd) ∘ siteMap from rfl,
      ← Measure.map_map ((measurable_pi_apply s).comp measurable_snd) m_site,
      conditionalEnvMeasure_map_siteData k,
      ← Measure.map_map (measurable_pi_apply s) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]
  induction t with
  | zero =>
    have hX0 : conditionalEnvMeasure.map (fun z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) => z.1 k) =
        TauCeti.Probability.uniformMeasure 0 1 := by
      rw [show (fun z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) => z.1 k) = Prod.fst ∘ siteMap from rfl,
        ← Measure.map_map measurable_fst m_site, conditionalEnvMeasure_map_siteData k,
        Measure.map_fst_prod, measure_univ, one_smul]
    rw [show {z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | catastropheTrajectory z.1 B z.2 0 k ≤ u} =
        (fun z => z.1 k) ⁻¹' Set.Iic u from rfl,
      ← map_measureReal_apply (f := fun z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) => z.1 k)
        ((measurable_pi_apply k).comp measurable_fst) measurableSet_Iic,
      hX0, uniformMeasure_zero_one_real_Iic hu0 hu1, thetaProcess_zero]
  | succ t ih =>
    rw [thetaProcess_succ]; by_cases hBt : B t = true
    · simp only [hBt, ↓reduceIte]
      let X : (ℕ → ℝ) × (ℕ → ℕ → ℝ) → ℝ := fun z => catastropheTrajectory z.1 B z.2 t k
      let Y : (ℕ → ℝ) × (ℕ → ℕ → ℝ) → ℝ := fun z => z.2 t k
      have hindep_XY : IndepFun X Y conditionalEnvMeasure := by
        let fEval : ℝ × (ℕ → ℝ) → ℝ := fun d => siteEvalFin B t d.1 fun s : Fin t => d.2 s.val
        let fDt : ℝ × (ℕ → ℝ) → ℝ := fun d => d.2 t
        have hm_eval : Measurable fEval := (measurable_siteEvalFin B t).comp
          (measurable_fst.prodMk (measurable_pi_iff.mpr fun s : Fin t =>
            (measurable_pi_apply s.val).comp measurable_snd))
        have hm_dt : Measurable fDt := (measurable_pi_apply t).comp measurable_snd
        have hind_site : IndepFun fEval fDt singleSite := by
          have hfin := (iIndepFun_infinitePi
            (P := fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1)
            (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)).indepFun_finset
            (Finset.range t) {t} (by simp) fun i => measurable_pi_apply i
          rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro S T hS hT
          have hsec : ∀ a : ℝ, uniformPi (Prod.mk a ⁻¹' (fEval ⁻¹' S ∩ fDt ⁻¹' T)) =
              uniformPi (Prod.mk a ⁻¹' (fEval ⁻¹' S)) *
                (TauCeti.Probability.uniformMeasure 0 1) T := fun a => by
            have h1 := (indepFun_iff_measure_inter_preimage_eq_mul.mp (hfin.comp
              ((measurable_siteEvalFin B t).comp ((measurable_const (a := a)).prodMk
                (measurable_pi_iff.mpr fun s : Fin t => measurable_pi_apply
                  (⟨s.val, Finset.mem_range.mpr s.isLt⟩ : Finset.range t))))
              (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ))))) S T
              hS hT
            change uniformPi (Prod.mk a ⁻¹' (fEval ⁻¹' S ∩ fDt ⁻¹' T)) = uniformPi
              (Prod.mk a ⁻¹' (fEval ⁻¹' S)) * uniformPi ((fun w : ℕ → ℝ => w t) ⁻¹' T) at h1
            rwa [← Measure.map_apply (measurable_pi_apply t) hT, Measure.infinitePi_map_eval] at h1
          rw [Measure.prod_apply ((hm_eval hS).inter (hm_dt hT)), Measure.prod_apply (hm_eval hS),
            ← Measure.map_apply hm_dt hT,
            show singleSite.map fDt = TauCeti.Probability.uniformMeasure 0 1 by
              rw [show fDt = (fun w : ℕ → ℝ => w t) ∘ Prod.snd from rfl,
                ← Measure.map_map (measurable_pi_apply t) measurable_snd,
                Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]]
          simp_rw [hsec]; exact lintegral_mul_const' _ _ (measure_ne_top _ _)
        rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro S T hS hT
        rw [show X = fEval ∘ siteMap from
            funext fun z => catastropheTrajectory_eq_siteEvalFin z.1 B z.2 t k,
          show Y = fDt ∘ siteMap from rfl, Set.preimage_comp, Set.preimage_comp,
          ← Set.preimage_inter, ← Measure.map_apply m_site ((hm_eval hS).inter (hm_dt hT)),
          ← Measure.map_apply m_site (hm_eval hS), ← Measure.map_apply m_site (hm_dt hT),
          conditionalEnvMeasure_map_siteData k]
        exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_site) S T hS hT
      have hX_cdf : conditionalEnvMeasure.real (X ⁻¹' Set.Iic u) = thetaProcess u u B t := ih
      rw [show {z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | catastropheTrajectory z.1 B z.2 (t + 1) k ≤ u} =
          X ⁻¹' Set.Iic u ∩ Y ⁻¹' Set.Iic u from by
            ext z; simp [catastropheTrajectory_succ, catastropheStep_true, hBt, X, Y],
        measureReal_def, hindep_XY.measure_inter_preimage_eq_mul (s := Set.Iic u) (t := Set.Iic u)
          measurableSet_Iic measurableSet_Iic, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, hX_cdf,
        ← map_measureReal_apply (f := fun z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) => z.2 t k)
          ((measurable_pi_apply k).comp ((measurable_pi_apply t).comp measurable_snd))
          measurableSet_Iic, hU_entry t, uniformMeasure_zero_one_real_Iic hu0 hu1, mul_comm]
    · have hBt_false : B t = false := by cases h : B t <;> simp_all
      simp only [hBt_false, Bool.false_eq_true, ↓reduceIte]
      have hpre : {z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | catastropheTrajectory z.1 B z.2 (t + 1) k ≤ u} =
          (fun z => z.2 t k) ⁻¹' Set.Iic u := by
        ext z; simp [catastropheTrajectory_succ, catastropheStep_false, hBt_false]
      rw [hpre, ← map_measureReal_apply (f := fun z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) => z.2 t k)
          ((measurable_pi_apply k).comp ((measurable_pi_apply t).comp measurable_snd))
          measurableSet_Iic, hU_entry t, uniformMeasure_zero_one_real_Iic hu0 hu1]

/-- Conditioned on `B : ℕ → Bool`,
$\mathbb{P}_{\eta_0, U}(\forall j : \mathrm{Fin}\ n, \eta_t(\iota(j)) \le u_j) =
\prod_{j : \mathrm{Fin}\ n} \Theta_t(u_j)$. -/
theorem cond_block_cdf_eq_prod_thetaProcess (B : ℕ → Bool) (t : ℕ) {n : ℕ}
    {ι : Fin n → ℕ} (hι : Function.Injective ι) {u : Fin n → ℝ}
    (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) :
    conditionalEnvMeasure.real
      {z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | ∀ j : Fin n, catastropheTrajectory z.1 B z.2 t (ι j) ≤ u j} =
      ∏ j : Fin n, thetaProcess (u j) (u j) B t := by
  rw [show {z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) |
        ∀ j : Fin n, catastropheTrajectory z.1 B z.2 t (ι j) ≤ u j} =
        ⋂ j : Fin n, (fun z => catastropheTrajectory z.1 B z.2 t (ι j)) ⁻¹' Set.Iic (u j)
      from by ext z; simp, measureReal_def,
    ((cond_iIndepFun_catastropheTrajectory B t).precomp hι).meas_iInter
      fun j => ⟨Set.Iic (u j), measurableSet_Iic, rfl⟩, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ => by
    rw [← measureReal_def]; exact cond_site_cdf_eq_thetaProcess B t (ι j) (hu j).1 (hu j).2

/-! ### Multiplicative identity and Theorem 1 -/

/-- Multiplicative identity $\prod_{k=1}^n \Theta_t(u_k) = \Theta_t(\prod_{k=1}^n u_k)$. -/
theorem prod_thetaProcess_eq {n : ℕ} (u : Fin n → ℝ) (B : ℕ → Bool) (t : ℕ) :
    ∏ k : Fin n, thetaProcess (u k) (u k) B t =
      thetaProcess (∏ k : Fin n, u k) (∏ k : Fin n, u k) B t := by
  simp only [thetaProcess_eq_pow, Finset.prod_pow]

private theorem thetaProcess_one (B : ℕ → Bool) (t : ℕ) : thetaProcess 1 1 B t = 1 := by
  induction t with | zero => rfl | succ t ih => simp [thetaProcess_succ, ih]
private theorem phiTime_one (p : ℝ) (t : ℕ) : phiTime p t 1 = 1 := by
  by_cases hp : p = 1; · simp [phiTime_def, hp]
  have hden : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  simp only [phiTime_def, one_mul, one_pow]; field_simp [hden]; ring
private theorem prod_mem_Ioo_of_pos {n : ℕ} (hn : 1 ≤ n) {u : Fin n → ℝ}
    (hu : ∀ k, u k ∈ Set.Ioo (0 : ℝ) 1) : (∏ k : Fin n, u k) ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨Finset.prod_pos fun k _ => (hu k).1, ?_⟩
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Fin.prod_univ_succ]; rcases Nat.eq_zero_or_pos n with rfl | hn'; · simpa using (hu 0).2
    have hlt : (∏ k : Fin n, u k.succ) < 1 := ih hn' fun k => hu k.succ
    have hpos : 0 < ∏ k : Fin n, u k.succ := Finset.prod_pos fun k _ => (hu k.succ).1
    nlinarith [(hu 0).1, (hu 0).2, hlt, hpos]
private theorem canonicalMeasure_real_eq_integral_conditionalEnvMeasure (p : unitInterval)
    {E : Set CanonicalSpace} (hE : MeasurableSet E) :
    (canonicalMeasure uniformPi p).real E =
      ∫ B, conditionalEnvMeasure.real {z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | (z.1, B, z.2) ∈ E} ∂
        (bernoulliSeqMeasure p) := by
  let μB := bernoulliSeqMeasure p
  let μU : Measure (ℕ → ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => uniformPi
  have hE' : MeasurableSet {q : ((ℕ → ℝ) × (ℕ → Bool)) × (ℕ → ℕ → ℝ) | (q.1.1, q.1.2, q.2) ∈ E} :=
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) hE
  have hmeas_sec : Measurable (Function.uncurry fun (x : ℕ → ℝ) (B : ℕ → Bool) =>
      μU {u : ℕ → ℕ → ℝ | (x, B, u) ∈ E}) := by
    rw [show (Function.uncurry fun (x : ℕ → ℝ) (B : ℕ → Bool) =>
        μU {u : ℕ → ℕ → ℝ | (x, B, u) ∈ E}) = fun q : (ℕ → ℝ) × (ℕ → Bool) =>
          ∫⁻ u : ℕ → ℕ → ℝ,
            ({q : ((ℕ → ℝ) × (ℕ → Bool)) × (ℕ → ℕ → ℝ) | (q.1.1, q.1.2, q.2) ∈ E}).indicator
              (1 : ((ℕ → ℝ) × (ℕ → Bool)) × (ℕ → ℕ → ℝ) → ℝ≥0∞) (q, u) ∂μU from
      funext fun ⟨x, B⟩ => (lintegral_indicator_one (measurable_prodMk_left hE')).symm]
    exact (measurable_one.indicator hE').lintegral_prod_right'
  have hinner2 : ∀ B : ℕ → Bool, conditionalEnvMeasure
      {z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | (z.1, B, z.2) ∈ E} = ∫⁻ x : ℕ → ℝ, μU {u | (x, B, u) ∈ E} ∂
        uniformPi := fun B =>
    Measure.prod_apply ((measurable_fst.prodMk (measurable_const.prodMk measurable_snd)) hE)
  have htot : (canonicalMeasure uniformPi p) E = ∫⁻ B : ℕ → Bool,
      conditionalEnvMeasure {z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | (z.1, B, z.2) ∈ E} ∂μB := by
    rw [canonicalMeasure_def]
    change (uniformPi.prod (μB.prod μU)) E = _
    rw [Measure.prod_apply hE]
    simp_rw [fun x => Measure.prod_apply (μ := μB) (ν := μU)
      (hE.preimage (measurable_prodMk_left (x := x))), hinner2]
    exact lintegral_lintegral_swap hmeas_sec.aemeasurable
  rw [measureReal_def, htot, ← integral_toReal
    (by rw [funext hinner2]; exact hmeas_sec.lintegral_prod_left'.aemeasurable)
    (ae_of_all _ fun _ => measure_lt_top _ _)]; rfl
private theorem measurableSet_trajectory_block (t n : ℕ) (ι : Fin n → ℕ) (u : Fin n → ℝ) :
    MeasurableSet {z : CanonicalSpace |
      ∀ k : Fin n, catastropheTrajectory z.1 z.2.1 z.2.2 t (ι k) ≤ u k} := by
  rw [show {z : CanonicalSpace | ∀ k : Fin n, catastropheTrajectory z.1 z.2.1 z.2.2 t (ι k) ≤ u k} =
      ⋂ k : Fin n, (fun z : CanonicalSpace => catastropheTrajectory z.1 z.2.1 z.2.2 t (ι k)) ⁻¹'
        Set.Iic (u k) from by ext z; simp]
  exact MeasurableSet.iInter fun k => (measurable_catastropheTrajectory_eval t (ι k))
    measurableSet_Iic

/-- On the canonical product space, starting from i.i.d. uniform initial fitnesses on $(0, 1)$,
at any fixed time $t \ge 0$, any injective site selection $\iota$, and any $u \in (0, 1)^n$,
$\mathbb{P}(\forall k, \eta_t(\iota(k)) \le u_k) = \phi_t(\prod_{k=1}^n u_k)$. -/
theorem theorem_1_canonical (p : unitInterval) (t n : ℕ) {ι : Fin n → ℕ}
    (hι : Function.Injective ι) {u : Fin n → ℝ} (hu : ∀ k, u k ∈ Set.Ioo (0 : ℝ) 1) :
    (canonicalMeasure
        (Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1) p).real
      {ω : CanonicalSpace | ∀ k : Fin n, catastropheTrajectory ω.1 ω.2.1 ω.2.2 t (ι k) ≤ u k} =
      phiTime (p : ℝ) t (∏ k : Fin n, u k) := by
  rw [canonicalMeasure_real_eq_integral_conditionalEnvMeasure p
      (measurableSet_trajectory_block t n ι u),
    integral_congr_ae (ae_of_all _ fun B : ℕ → Bool => by
      change conditionalEnvMeasure.real
        {z : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | ∀ k : Fin n, catastropheTrajectory z.1 B z.2 t (ι k) ≤ u k} =
        thetaProcess (∏ k : Fin n, u k) (∏ k : Fin n, u k) B t
      rw [cond_block_cdf_eq_prod_thetaProcess B t hι fun k => ⟨(hu k).1.le, (hu k).2.le⟩,
        prod_thetaProcess_eq])]
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [thetaProcess_one, phiTime_one]
  have hprod := prod_mem_Ioo_of_pos hn hu
  exact integral_thetaProcess_eq_phiTime p
    (ne_of_lt (by nlinarith [hprod.1, hprod.2, p.2.1, p.2.2])) t

section GeneralTheorem1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : unitInterval} {η₀ : Ω → ℕ → ℝ} {B : Ω → ℕ → Bool} {U : Ω → ℕ → ℕ → ℝ}
  (hη₀_meas : ∀ n, Measurable fun ω => η₀ ω n) (hB_meas : ∀ t, Measurable fun ω => B ω t)
  (hU_meas : ∀ t n, Measurable fun ω => U ω t n)
  (hη₀_law : P.map η₀ = Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1)
  (hB_law : P.map B = bernoulliSeqMeasure p)
  (hU_law : P.map U = Measure.infinitePi fun _ : ℕ =>
    Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1)
  (hindep₁ : IndepFun η₀ (fun ω => (B ω, U ω)) P) (hindep₂ : IndepFun B U P)

include hη₀_meas hB_meas hU_meas hη₀_law hB_law hU_law hindep₁ hindep₂

/-- On a general probability space, if $(\eta_0(n))_{n \in \mathbb{N}}$ is i.i.d. uniform on
$(0, 1)$, $(B_t)_{t \ge 0}$ is i.i.d. Bernoulli($p$), $(U_t(n))_{t, n \in \mathbb{N}}$ is i.i.d.
uniform on $(0, 1)$, and $(\eta_0, B, U)$ are mutually independent, then for every $t \ge 0$, every
injective site map $\iota : \mathrm{Fin}\ n \to \mathbb{N}$, and every $u \in (0, 1)^n$,
$\mathbb{P}(\forall k, \eta_t(\iota(k)) \le u_k) = \phi_t(\prod_{k=1}^n u_k)$. -/
theorem theorem_1 (t n : ℕ) {ι : Fin n → ℕ} (hι : Function.Injective ι)
    {u : Fin n → ℝ} (hu : ∀ k, u k ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | ∀ k : Fin n, catastropheTrajectory (η₀ ω) (B ω) (U ω) t (ι k) ≤ u k} =
      phiTime (p : ℝ) t (∏ k : Fin n, u k) := by
  have mη₀ := measurable_pi_iff.mpr hη₀_meas; have mB := measurable_pi_iff.mpr hB_meas
  have mU : Measurable U := measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr (hU_meas s)
  have hmap : P.map (fun ω : Ω => (η₀ ω, B ω, U ω)) = canonicalMeasure uniformPi p := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map mη₀.aemeasurable (mB.prodMk mU).aemeasurable).mp
        hindep₁, (indepFun_iff_map_prod_eq_prod_map_map mB.aemeasurable mU.aemeasurable).mp hindep₂,
      hη₀_law, hB_law, hU_law, canonicalMeasure_def]
  rw [show {ω | ∀ k : Fin n, catastropheTrajectory (η₀ ω) (B ω) (U ω) t (ι k) ≤ u k} =
      (fun ω => (η₀ ω, B ω, U ω)) ⁻¹' {z : CanonicalSpace |
        ∀ k : Fin n, catastropheTrajectory z.1 z.2.1 z.2.2 t (ι k) ≤ u k} from rfl,
    ← map_measureReal_apply (measurable_env_triple hη₀_meas hB_meas hU_meas)
      (measurableSet_trajectory_block t n ι u), hmap]
  exact theorem_1_canonical p t n hι hu

/-- Prefix specialization for the first $n$ sites $0, \dots, n - 1$. -/
theorem theorem_1_prefix (t n : ℕ) {u : Fin n → ℝ} (hu : ∀ k, u k ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | ∀ k : Fin n, catastropheTrajectory (η₀ ω) (B ω) (U ω) t k.val ≤ u k} =
      phiTime (p : ℝ) t (∏ k : Fin n, u k) :=
  theorem_1 hη₀_meas hB_meas hU_meas hη₀_law hB_law hU_law hindep₁ hindep₂ t n Fin.val_injective hu

/-- Single-site marginal c.d.f. identity: for every $t \ge 0$, site $k \in \mathbb{N}$, and
$u \in (0, 1)$, $\mathbb{P}(\eta_t(k) \le u) = \phi_t(u)$. -/
theorem single_site_cdf_eq_phiTime (t k : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | catastropheTrajectory (η₀ ω) (B ω) (U ω) t k ≤ u} = phiTime (p : ℝ) t u := by
  simpa only [Fin.forall_fin_one, Fin.prod_univ_one] using theorem_1 hη₀_meas hB_meas hU_meas
    hη₀_law hB_law hU_law hindep₁ hindep₂ t 1 (ι := fun _ : Fin 1 => k)
    (fun a b _ => Subsingleton.elim a b) (fun _ => hu)

/-- `ProbabilityTheory.cdf` form of the single-site marginal c.d.f. identity: the cumulative
distribution function of $\eta_t(k)$ evaluated at $u \in (0, 1)$ equals $\phi_t(u)$. -/
theorem cdf_site_eq_phiTime (t k : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.cdf (P.map fun ω => catastropheTrajectory (η₀ ω) (B ω) (U ω) t k) u =
      phiTime (p : ℝ) t u := by
  let traj : Ω → ℝ := fun ω => catastropheTrajectory (η₀ ω) (B ω) (U ω) t k
  have hm : Measurable traj := (measurable_catastropheTrajectory_eval t k).comp
    (measurable_env_triple hη₀_meas hB_meas hU_meas)
  have : IsProbabilityMeasure (P.map traj) := ⟨by simp [Measure.map_apply hm MeasurableSet.univ]⟩
  rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
  exact single_site_cdf_eq_phiTime hη₀_meas hB_meas hU_meas hη₀_law hB_law hU_law hindep₁
    hindep₂ t k hu

/-- Explicit identification of the de Finetti directing parameter in equation (1) as
$T = \Theta_t(u)$ (equations (1)–(2) in `arXiv:2211.00751`, Section 2.1 and Section 2.4):
$\mathbb{P}(Z_0 = z_0, \dots, Z_{n-1} = z_{n-1}) =
\mathbb{E}[\Theta_t(u)^{s_n} (1 - \Theta_t(u))^{n - s_n}]$. -/
theorem siteIndicator_deFinetti_eq_thetaProcess (t : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) (z : Fin n → ℝ) (hz : ∀ i, z i = 0 ∨ z i = 1) :
    let Z : ℕ → Ω → ℝ :=
      fun k ω => siteIndicator (catastropheTrajectory (η₀ ω) (B ω) (U ω) t) u k
    let T : Ω → ℝ := fun ω => thetaProcess u u (B ω) t
    let s := (Finset.univ.filter fun i : Fin n => z i = 1).card
    P.real {ω | ∀ i : Fin n, Z i.val ω = z i} = ∫ ω, T ω ^ s * (1 - T ω) ^ (n - s) ∂P := by
  intro Z T s
  have mη₀ := measurable_pi_iff.mpr hη₀_meas
  have mB := measurable_pi_iff.mpr hB_meas
  have mU : Measurable U := measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr (hU_meas j)
  have hmap : P.map (fun ω : Ω => (η₀ ω, B ω, U ω)) = canonicalMeasure uniformPi p := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map mη₀.aemeasurable (mB.prodMk mU).aemeasurable).mp
        hindep₁,
      (indepFun_iff_map_prod_eq_prod_map_map mB.aemeasurable mU.aemeasurable).mp hindep₂,
      hη₀_law, hB_law, hU_law, canonicalMeasure_def]
  let A : Fin n → Set ℝ := fun i => if z i = 1 then Set.Iic u else (Set.Iic u)ᶜ
  have hA_meas : ∀ i : Fin n, MeasurableSet (A i) := fun i => by
    dsimp [A]; split_ifs <;> [exact measurableSet_Iic; exact measurableSet_Iic.compl]
  let E : Set CanonicalSpace :=
    ⋂ i : Fin n, (fun q : CanonicalSpace => catastropheTrajectory q.1 q.2.1 q.2.2 t i.val) ⁻¹' A i
  have hE_meas : MeasurableSet E := MeasurableSet.iInter fun i =>
    (measurable_catastropheTrajectory_eval t i.val) (hA_meas i)
  have hpre : {ω | ∀ i : Fin n, Z i.val ω = z i} =
      (fun ω => (η₀ ω, B ω, U ω)) ⁻¹' E := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, Set.mem_iInter, Z, siteIndicator_apply]
    refine forall_congr' fun i => ?_
    rcases hz i with h0 | h1
    · have hAi : A i = (Set.Iic u)ᶜ := by simp [A, h0]
      rw [hAi, h0]
      simp only [Set.mem_compl_iff, Set.mem_Iic]
      constructor
      · intro hval hle
        rw [Set.indicator_of_mem hle, Pi.one_apply] at hval
        norm_num at hval
      · intro hnot
        exact Set.indicator_of_notMem hnot _
    · have hAi : A i = Set.Iic u := by simp [A, h1]
      rw [hAi, h1]
      simp only [Set.mem_Iic]
      constructor
      · intro hval
        by_contra hnot
        rw [Set.indicator_of_notMem hnot] at hval
        norm_num at hval
      · intro hle
        exact Set.indicator_of_mem hle _
  have hm_th : Measurable fun b : ℕ → Bool =>
      thetaProcess u u b t ^ s * (1 - thetaProcess u u b t) ^ (n - s) := by
    have hm0 : Measurable fun b : ℕ → Bool => thetaProcess u u b t := by
      rw [show (fun b => thetaProcess u u b t) =
          fun b => u ^ (t + 1 - lastCatastropheTime b t) from
        funext (thetaProcess_eq_pow u · t)]
      exact Measurable.of_discrete.comp
        (Measurable.of_discrete.comp (measurable_lastCatastropheTime t))
    exact (hm0.pow_const s).mul ((measurable_const.sub hm0).pow_const (n - s))
  have hfiber : ∀ b : ℕ → Bool,
      conditionalEnvMeasure.real {q : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | (q.1, b, q.2) ∈ E} =
        thetaProcess u u b t ^ s * (1 - thetaProcess u u b t) ^ (n - s) := fun b => by
    have hset : {q : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | (q.1, b, q.2) ∈ E} =
        ⋂ i : Fin n, (fun q : (ℕ → ℝ) × (ℕ → ℕ → ℝ) =>
          catastropheTrajectory q.1 b q.2 t i.val) ⁻¹' A i := by
      ext q; simp [E]
    have hm_q : ∀ i : Fin n, Measurable fun q : (ℕ → ℝ) × (ℕ → ℕ → ℝ) =>
        catastropheTrajectory q.1 b q.2 t i.val := fun i =>
      (measurable_catastropheTrajectory_eval t i.val).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    rw [hset, measureReal_def,
      ((cond_iIndepFun_catastropheTrajectory b t).precomp Fin.val_injective).meas_iInter
        fun i => ⟨A i, hA_meas i, rfl⟩,
      ENNReal.toReal_prod]
    have hfactor : ∀ i : Fin n,
        ((conditionalEnvMeasure
          ((fun q : (ℕ → ℝ) × (ℕ → ℕ → ℝ) =>
            catastropheTrajectory q.1 b q.2 t i.val) ⁻¹' A i)).toReal) =
          if z i = 1 then thetaProcess u u b t else 1 - thetaProcess u u b t := fun i => by
      rw [← measureReal_def]
      by_cases hi : z i = 1
      · simp only [A, hi, ↓reduceIte]
        exact cond_site_cdf_eq_thetaProcess b t i.val hu.1.le hu.2.le
      · simp only [A, hi, ↓reduceIte]
        rw [Set.preimage_compl, probReal_compl_eq_one_sub ((hm_q i) measurableSet_Iic)]
        have hcdf := cond_site_cdf_eq_thetaProcess b t i.val hu.1.le hu.2.le
        change 1 - conditionalEnvMeasure.real
          ((fun q : (ℕ → ℝ) × (ℕ → ℕ → ℝ) =>
            catastropheTrajectory q.1 b q.2 t i.val) ⁻¹' Set.Iic u) = _
        rw [show ((fun q : (ℕ → ℝ) × (ℕ → ℕ → ℝ) =>
            catastropheTrajectory q.1 b q.2 t i.val) ⁻¹' Set.Iic u) =
            {q : (ℕ → ℝ) × (ℕ → ℕ → ℝ) | catastropheTrajectory q.1 b q.2 t i.val ≤ u} from rfl,
          hcdf]
    simp_rw [hfactor]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => z i = 1),
      Finset.prod_congr rfl (fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2),
      Finset.prod_const,
      Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2),
      Finset.prod_const,
      show (Finset.univ.filter (fun i : Fin n => ¬ z i = 1)).card = n - s by
        rw [show Finset.univ.filter (fun i : Fin n => ¬ z i = 1) =
            Finset.univ \ Finset.univ.filter (fun i : Fin n => z i = 1) by ext i; simp,
          Finset.card_sdiff]
        simp [s]]
  rw [hpre, ← map_measureReal_apply (measurable_env_triple hη₀_meas hB_meas hU_meas) hE_meas,
    hmap, canonicalMeasure_real_eq_integral_conditionalEnvMeasure p hE_meas]
  simp_rw [hfiber]
  rw [← hB_law, integral_map mB.aemeasurable hm_th.aestronglyMeasurable]

end GeneralTheorem1

/-- Unconditional non-degenerate joint-hypothesis witness on `CanonicalSpace` at $p = 1/2$,
$t = 2$, $n = 2$, $\iota = ![0, 1]$, and $u = ![1/2, 1/3]$, instantiating all hypotheses of
`Exchangeability` and `GeneralTheorem1` together with the `theorem_1` conclusion. -/
theorem theorem_1_nonvacuity :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let P : Measure CanonicalSpace :=
      canonicalMeasure (Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1) p
    let η₀ : CanonicalSpace → ℕ → ℝ := Prod.fst
    let B : CanonicalSpace → ℕ → Bool := Prod.fst ∘ Prod.snd
    let U : CanonicalSpace → ℕ → ℕ → ℝ := Prod.snd ∘ Prod.snd
    let t : ℕ := 2
    let n : ℕ := 2
    let ι : Fin n → ℕ := ![0, 1]
    let u : Fin n → ℝ := ![1 / 2, 1 / 3]
    IsProbabilityMeasure P ∧
      (∀ k, Measurable fun ω => η₀ ω k) ∧
      (∀ s, Measurable fun ω => B ω s) ∧
      (∀ s k, Measurable fun ω => U ω s k) ∧
      TauCeti.Probability.Exchangeable P (fun k ω => η₀ ω k) ∧
      P.map η₀ = (Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1) ∧
      P.map B = bernoulliSeqMeasure p ∧
      P.map U = (Measure.infinitePi fun _ : ℕ =>
        Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1) ∧
      IndepFun η₀ (fun ω => (B ω, U ω)) P ∧
      IndepFun B U P ∧
      iIndepFun (fun s ω => U ω s) P ∧
      (∀ s, iIndepFun (fun k ω => U ω s k) P) ∧
      (∀ s k, IdentDistrib (fun ω => U ω s k) (fun ω => U ω s 0) P P) ∧
      Function.Injective ι ∧
      (∀ k, u k ∈ Set.Ioo (0 : ℝ) 1) ∧
      P.real {ω | ∀ k : Fin n, catastropheTrajectory (η₀ ω) (B ω) (U ω) t (ι k) ≤ u k} =
        phiTime (p : ℝ) t (∏ k : Fin n, u k) := by
  intro p P η₀ B U t n ι u
  let μ₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1
  let μU : Measure (ℕ → ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => μ₀
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_canonicalMeasure μ₀ p
  have hη₀_m : Measurable η₀ := measurable_fst
  have hB_m : Measurable B := measurable_fst.comp measurable_snd
  have hU_m : Measurable U := measurable_snd.comp measurable_snd
  have hη₀_meas : ∀ k, Measurable fun ω => η₀ ω k := fun k => (measurable_pi_apply k).comp hη₀_m
  have hB_meas : ∀ s, Measurable fun ω => B ω s := fun s => (measurable_pi_apply s).comp hB_m
  have hU_meas : ∀ s k, Measurable fun ω => U ω s k := fun s k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply s).comp hU_m)
  have hP_eq : P = μ₀.prod ((bernoulliSeqMeasure p).prod μU) := canonicalMeasure_def μ₀ p
  have hη₀_law : P.map η₀ = μ₀ := by
    rw [hP_eq, show η₀ = Prod.fst from rfl, Measure.map_fst_prod, measure_univ, one_smul]
  have hBU_law : P.map (fun ω => (B ω, U ω)) = (bernoulliSeqMeasure p).prod μU := by
    rw [hP_eq, show (fun ω : CanonicalSpace => (B ω, U ω)) = Prod.snd from rfl,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hB_law : P.map B = bernoulliSeqMeasure p := by
    change P.map (Prod.fst ∘ fun ω : CanonicalSpace => (B ω, U ω)) = _
    rw [← Measure.map_map measurable_fst (hB_m.prodMk hU_m), hBU_law, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hU_law : P.map U = μU := by
    change P.map (Prod.snd ∘ fun ω : CanonicalSpace => (B ω, U ω)) = _
    rw [← Measure.map_map measurable_snd (hB_m.prodMk hU_m), hBU_law, Measure.map_snd_prod,
      measure_univ, one_smul]
  have hindep₁ : IndepFun η₀ (fun ω => (B ω, U ω)) P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map hη₀_m.aemeasurable
      (hB_m.prodMk hU_m).aemeasurable).mpr ?_
    rw [show (fun ω : CanonicalSpace => (η₀ ω, (B ω, U ω))) = id from rfl,
      Measure.map_id, hη₀_law, hBU_law, ← hP_eq]
  have hindep₂ : IndepFun B U P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map hB_m.aemeasurable hU_m.aemeasurable).mpr ?_
    rw [hBU_law, hB_law, hU_law]
  have hη₀_indep : iIndepFun (fun k ω => η₀ ω k) P := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map hη₀_meas).mpr ?_
    have hm_eval : ∀ k, P.map (fun ω => η₀ ω k) = TauCeti.Probability.uniformMeasure 0 1 :=
      fun k => by
      rw [show (fun ω => η₀ ω k) = (fun x : ℕ → ℝ => x k) ∘ η₀ from rfl,
        ← Measure.map_map (measurable_pi_apply k) hη₀_m, hη₀_law, Measure.infinitePi_map_eval]
    simp_rw [hm_eval]
    exact hη₀_law
  have hη₀_ident : ∀ k, IdentDistrib (fun ω => η₀ ω k) (fun ω => η₀ ω 0) P P := fun k => by
    refine ⟨(hη₀_meas k).aemeasurable, (hη₀_meas 0).aemeasurable, ?_⟩
    rw [show (fun ω => η₀ ω k) = (fun x : ℕ → ℝ => x k) ∘ η₀ from rfl,
      show (fun ω => η₀ ω 0) = (fun x : ℕ → ℝ => x 0) ∘ η₀ from rfl,
      ← Measure.map_map (measurable_pi_apply k) hη₀_m,
      ← Measure.map_map (measurable_pi_apply 0) hη₀_m, hη₀_law,
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hη₀_exch : TauCeti.Probability.Exchangeable P (fun k ω => η₀ ω k) :=
    TauCeti.Probability.Exchangeable.of_iIndepFun_identDistrib hη₀_indep hη₀_ident
  have hU_time : iIndepFun (fun s ω => U ω s) P := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map fun s =>
      measurable_pi_iff.mpr (hU_meas s)).mpr ?_
    have hm_row : ∀ s, P.map (fun ω => U ω s) = μ₀ := fun s => by
      rw [show (fun ω => U ω s) = (fun u : ℕ → ℕ → ℝ => u s) ∘ U from rfl,
        ← Measure.map_map (measurable_pi_apply s) hU_m, hU_law, Measure.infinitePi_map_eval]
    simp_rw [hm_row]
    exact hU_law
  have hU_space : ∀ s, iIndepFun (fun k ω => U ω s k) P := fun s => by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map (hU_meas s)).mpr ?_
    have hm_row : P.map (fun ω => U ω s) = μ₀ := by
      rw [show (fun ω => U ω s) = (fun u : ℕ → ℕ → ℝ => u s) ∘ U from rfl,
        ← Measure.map_map (measurable_pi_apply s) hU_m, hU_law, Measure.infinitePi_map_eval]
    have hm_entry : ∀ k, P.map (fun ω => U ω s k) = TauCeti.Probability.uniformMeasure 0 1 :=
      fun k => by
      rw [show (fun ω => U ω s k) = (fun x : ℕ → ℝ => x k) ∘ (fun ω => U ω s) from rfl,
        ← Measure.map_map (measurable_pi_apply k) (measurable_pi_iff.mpr (hU_meas s)), hm_row,
        Measure.infinitePi_map_eval]
    simp_rw [hm_entry]
    exact hm_row
  have hU_ident : ∀ s k, IdentDistrib (fun ω => U ω s k) (fun ω => U ω s 0) P P := fun s k => by
    have hm_row : P.map (fun ω => U ω s) = μ₀ := by
      rw [show (fun ω => U ω s) = (fun u : ℕ → ℕ → ℝ => u s) ∘ U from rfl,
        ← Measure.map_map (measurable_pi_apply s) hU_m, hU_law, Measure.infinitePi_map_eval]
    refine ⟨(hU_meas s k).aemeasurable, (hU_meas s 0).aemeasurable, ?_⟩
    rw [show (fun ω => U ω s k) = (fun x : ℕ → ℝ => x k) ∘ (fun ω => U ω s) from rfl,
      show (fun ω => U ω s 0) = (fun x : ℕ → ℝ => x 0) ∘ (fun ω => U ω s) from rfl,
      ← Measure.map_map (measurable_pi_apply k) (measurable_pi_iff.mpr (hU_meas s)),
      ← Measure.map_map (measurable_pi_apply 0) (measurable_pi_iff.mpr (hU_meas s)),
      hm_row, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hι : Function.Injective ι := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [ι]
  have hu : ∀ k : Fin n, u k ∈ Set.Ioo (0 : ℝ) 1 := fun k => by
    fin_cases k <;> norm_num [u]
  exact ⟨hP_prob, hη₀_meas, hB_meas, hU_meas, hη₀_exch, hη₀_law, hB_law, hU_law,
    hindep₁, hindep₂, hU_time, hU_space, hU_ident, hι, hu,
    theorem_1 hη₀_meas hB_meas hU_meas hη₀_law hB_law hU_law hindep₁ hindep₂ t n hι hu⟩

end Papers.arxiv_2211_00751
