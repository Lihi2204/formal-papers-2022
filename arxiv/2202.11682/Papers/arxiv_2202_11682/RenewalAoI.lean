module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omur Ozel, Aylin Yener, Sennur Ulukus,
"State Amplification and Masking While Timely Updating", arXiv:2202.11682 (v1),
https://arxiv.org/abs/2202.11682. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2202_11682.Model
import PaperLib.MeasureTheory.Integral.Pratt
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Renewal AoI Convergence and Concentration Bounds

Formalization of channel-input-driven Age of Information (`latestUpdateTime`, `channelInstAoI`),
Fig. 2 cycle-by-cycle correspondence, renewal convergence of Eqs. (2)–(3) to Eq. (4) for i.i.d.
`InterUpdatePMF`, and finite-horizon Chernoff/Hoeffding and strong-law concentration bounds for
`arXiv:2202.11682v1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2202_11682

/-! ### 1. Channel-Input-Driven AoI & Fig. 2 Cycle Correspondence -/

section CycleCorrespondence

/-- Latest update timestamp $u(t)$ induced by $X$: largest $s \le t$ with $X(s) = 1$, or $0$. -/
def latestUpdateTime (X : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if X (t + 1) = 1 then t + 1 else latestUpdateTime X t
/-- At slot $t = 0$, the latest update timestamp is $0$. -/
@[simp, grind =] lemma latestUpdateTime_zero (X : ℕ → ℕ) : latestUpdateTime X 0 = 0 := by rfl
/-- One-step recurrence for `latestUpdateTime`. -/
@[simp, grind =] lemma latestUpdateTime_succ (X : ℕ → ℕ) (t : ℕ) :
    latestUpdateTime X (t + 1) = if X (t + 1) = 1 then t + 1 else latestUpdateTime X t := by rfl

/-- The latest update timestamp never exceeds the current slot: $u(t) \le t$. -/
theorem latestUpdateTime_le (X : ℕ → ℕ) (t : ℕ) : latestUpdateTime X t ≤ t := by
  induction t with | zero => simp | succ t ih => rw [latestUpdateTime_succ]; split_ifs <;> omega

/-- If an update occurs at slot $t$ ($X(t) = 1$), then `latestUpdateTime X t = t`. -/
theorem latestUpdateTime_eq_self_of_eq_one {X : ℕ → ℕ} {t : ℕ} (ht : X t = 1) :
    latestUpdateTime X t = t := by cases t <;> simp [ht]

/-- If `latestUpdateTime X a = a` and no update in $(a, t]$, `latestUpdateTime X t = a`. -/
theorem latestUpdateTime_eq_of_no_update {X : ℕ → ℕ} {a t : ℕ}
    (ha : latestUpdateTime X a = a) (hat : a ≤ t) (hno : ∀ s, a < s → s ≤ t → X s ≠ 1) :
    latestUpdateTime X t = a := by
  induction t, hat using Nat.le_induction with | base => exact ha | succ k hk ih =>
    rw [latestUpdateTime_succ, ite_eq_right_iff.mpr fun h ↦
      absurd h (hno (k + 1) (Nat.lt_succ_of_le hk) le_rfl)]
    exact ih fun s has hsk ↦ hno s has (hsk.trans (Nat.le_succ k))

/-- Instantaneous Age of Information $A(t) = t - u(t)$ induced by channel input sequence $X$. -/
def channelInstAoI (X : ℕ → ℕ) (t : ℕ) : ℕ := instAoI (latestUpdateTime X) t
/-- Definitional unfolding of `channelInstAoI`. -/
lemma channelInstAoI_def (X : ℕ → ℕ) (t : ℕ) :
    channelInstAoI X t = instAoI (latestUpdateTime X) t := by rfl
/-- At slot $t = 0$, the instantaneous AoI is $0$. -/
@[simp, grind =] theorem channelInstAoI_zero (X : ℕ → ℕ) : channelInstAoI X 0 = 0 := by
  simp [channelInstAoI_def]

/-- At any update slot ($X(t) = 1$), the instantaneous AoI resets to $0$. -/
theorem channelInstAoI_eq_zero_of_eq_one {X : ℕ → ℕ} {t : ℕ} (ht : X t = 1) :
    channelInstAoI X t = 0 := by simp [channelInstAoI_def, latestUpdateTime_eq_self_of_eq_one ht]

/-- One-step AoI evolution: resets to $0$ on $X(t+1) = 1$, otherwise increments by $1$. -/
theorem channelInstAoI_succ (X : ℕ → ℕ) (t : ℕ) :
    channelInstAoI X (t + 1) = if X (t + 1) = 1 then 0 else channelInstAoI X t + 1 := by
  simp only [channelInstAoI_def, instAoI_def, latestUpdateTime_succ]
  split_ifs <;> [simp; (have := latestUpdateTime_le X t; omega)]

/-- Within cycle $[u_i, u_{i+1})$, the latest update timestamp stays fixed at $u_i$. -/
theorem latestUpdateTime_eq_on_Ico {X u : ℕ → ℕ} {i t : ℕ}
    (hat : latestUpdateTime X (u i) = u i) (hno : ∀ s, u i < s → s < u (i + 1) → X s ≠ 1)
    (ht : t ∈ Finset.Ico (u i) (u (i + 1))) : latestUpdateTime X t = u i := by
  rw [Finset.mem_Ico] at ht
  exact latestUpdateTime_eq_of_no_update hat ht.1 fun s hs1 hs2 ↦ hno s hs1 (hs2.trans_lt ht.2)

/-- Within cycle $[u_i, u_{i+1})$, instantaneous AoI ramps linearly as $A(t) = t - u_i$. -/
theorem channelInstAoI_eq_on_Ico {X u : ℕ → ℕ} {i t : ℕ}
    (hat : latestUpdateTime X (u i) = u i) (hno : ∀ s, u i < s → s < u (i + 1) → X s ≠ 1)
    (ht : t ∈ Finset.Ico (u i) (u (i + 1))) : channelInstAoI X t = t - u i := by
  rw [channelInstAoI_def, instAoI_def, latestUpdateTime_eq_on_Ico hat hno ht]

/-- Maximum instantaneous AoI over $[u_i, u_{i+1})$ equals $V_i - 1$ ($V_i = u_{i+1} - u_i$). -/
theorem sup'_channelInstAoI_Ico {X u : ℕ → ℕ} {i : ℕ}
    (hat : latestUpdateTime X (u i) = u i) (hlt : u i < u (i + 1))
    (hno : ∀ s, u i < s → s < u (i + 1) → X s ≠ 1) :
    (Finset.Ico (u i) (u (i + 1))).sup' (Finset.nonempty_Ico.mpr hlt) (channelInstAoI X) =
      u (i + 1) - u i - 1 := by
  refine le_antisymm (Finset.sup'_le _ _ fun t ht ↦ ?_) ?_
  · rw [channelInstAoI_eq_on_Ico hat hno ht]; rw [Finset.mem_Ico] at ht; omega
  · have hm : u (i + 1) - 1 ∈ Finset.Ico (u i) (u (i + 1)) := by rw [Finset.mem_Ico]; omega
    calc u (i + 1) - u i - 1 = u (i + 1) - 1 - u i := by omega
      _ = channelInstAoI X (u (i + 1) - 1) := (channelInstAoI_eq_on_Ico hat hno hm).symm
      _ ≤ _ := Finset.le_sup' (channelInstAoI X) hm

/-- Cast to $\mathbb{R}$, maximum AoI over $[u_i, u_{i+1})$ is `cyclePeakAoI (u (i + 1) - u i)`. -/
theorem cast_sup'_channelInstAoI_Ico {X u : ℕ → ℕ} {i : ℕ}
    (hat : latestUpdateTime X (u i) = u i) (hlt : u i < u (i + 1))
    (hno : ∀ s, u i < s → s < u (i + 1) → X s ≠ 1) :
    (((Finset.Ico (u i) (u (i + 1))).sup'
        (Finset.nonempty_Ico.mpr hlt) (channelInstAoI X) : ℕ) : ℝ) =
      cyclePeakAoI (u (i + 1) - u i) := by
  rw [sup'_channelInstAoI_Ico hat hlt hno, cyclePeakAoI_def, Nat.cast_sub (by omega), Nat.cast_one]

/-- Cumulative AoI over $[u_i, u_{i+1})$ equals `cycleAoISum (u (i + 1) - u i)`. -/
theorem sum_channelInstAoI_Ico_eq_cycleAoISum {X u : ℕ → ℕ} {i : ℕ}
    (hat : latestUpdateTime X (u i) = u i) (hlt : u i < u (i + 1))
    (hno : ∀ s, u i < s → s < u (i + 1) → X s ≠ 1) :
    ∑ t ∈ Finset.Ico (u i) (u (i + 1)), (channelInstAoI X t : ℝ) =
      cycleAoISum (u (i + 1) - u i) := by
  rw [Finset.sum_Ico_eq_sum_range, cycleAoISum_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hm : u i + k ∈ Finset.Ico (u i) (u (i + 1)) := by
    rw [Finset.mem_Ico]; rw [Finset.mem_range] at hk; omega
  rw [channelInstAoI_eq_on_Ico hat hno hm, Nat.add_sub_cancel_left]

private lemma latestUpdateTime_at_seq {X u : ℕ → ℕ} (hu0 : u 0 = 0)
    (hupd : ∀ i, 0 < i → X (u i) = 1) : ∀ i, latestUpdateTime X (u i) = u i
  | 0 => by simp [hu0]
  | i + 1 => latestUpdateTime_eq_self_of_eq_one (hupd (i + 1) (Nat.succ_pos i))

/-- Total AoI over $[0, u_n)$ equals $\sum_{i < n} \mathrm{cycleAoISum}(V_i)$. -/
theorem sum_channelInstAoI_range_eq {X u : ℕ → ℕ} (hu0 : u 0 = 0)
    (hmono : ∀ i, u i < u (i + 1)) (hupd : ∀ i, 0 < i → X (u i) = 1)
    (hno : ∀ i s, u i < s → s < u (i + 1) → X s ≠ 1) (n : ℕ) :
    ∑ t ∈ Finset.range (u n), (channelInstAoI X t : ℝ) =
      ∑ i : Fin n, cycleAoISum (u (i + 1) - u i) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ cycleAoISum (u (i + 1) - u i))]
  induction n with | zero => simp [hu0] | succ n ih =>
    rw [← Finset.sum_range_add_sum_Ico _ (hmono n).le, Finset.sum_range_succ, ih,
      sum_channelInstAoI_Ico_eq_cycleAoISum (latestUpdateTime_at_seq hu0 hupd n) (hmono n) (hno n)]

/-- Finite-horizon time-average AoI identity (Eq. (3)) over $n > 0$ cycles. -/
theorem avg_channelInstAoI_range_eq {X u : ℕ → ℕ} (hu0 : u 0 = 0)
    (hmono : ∀ i, u i < u (i + 1)) (hupd : ∀ i, 0 < i → X (u i) = 1)
    (hno : ∀ i s, u i < s → s < u (i + 1) → X s ≠ 1) {n : ℕ} (hn : 0 < n) :
    (∑ t ∈ Finset.range (u n), (channelInstAoI X t : ℝ)) / (u n : ℝ) =
      (∑ i : Fin n, ((u (i + 1) - u i : ℕ) : ℝ) ^ 2) /
        (2 * ∑ i : Fin n, ((u (i + 1) - u i : ℕ) : ℝ)) - 1 / 2 := by
  have hnat : ∀ m, u m = ∑ i ∈ Finset.range m, (u (i + 1) - u i) := fun m ↦ by
    induction m with | zero => simp [hu0] | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]; have := hmono k; omega
  have hun : (u n : ℝ) = ∑ i : Fin n, ((u (i + 1) - u i : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((u (i + 1) - u i : ℕ) : ℝ))]; exact_mod_cast hnat n
  rw [sum_channelInstAoI_range_eq hu0 hmono hupd hno n, hun]
  exact finset_avgAoI_offset_eq _ (by
    rw [← hun]; exact Nat.cast_ne_zero.mpr (match n with
      | k + 1 => (lt_of_le_of_lt (Nat.zero_le _) (hmono k)).ne'))

/-- Finite-horizon empirical average peak AoI identity (Eq. (2)) over $n > 0$ cycles. -/
theorem avg_sup'_channelInstAoI_eq {X u : ℕ → ℕ} (hu0 : u 0 = 0)
    (hmono : ∀ i, u i < u (i + 1)) (hupd : ∀ i, 0 < i → X (u i) = 1)
    (hno : ∀ i s, u i < s → s < u (i + 1) → X s ≠ 1) {n : ℕ} (hn : 0 < n) :
    (∑ i : Fin n, (((Finset.Ico (u i) (u (i + 1))).sup'
        (Finset.nonempty_Ico.mpr (hmono i)) (channelInstAoI X) : ℕ) : ℝ)) / (n : ℝ) =
      (∑ i : Fin n, ((u (i + 1) - u i : ℕ) : ℝ)) / (n : ℝ) - 1 := by
  have hcongr : (∑ i : Fin n, (((Finset.Ico (u i) (u (i + 1))).sup'
        (Finset.nonempty_Ico.mpr (hmono i)) (channelInstAoI X) : ℕ) : ℝ)) =
      ∑ i : Fin n, cyclePeakAoI (u (i + 1) - u i) := Finset.sum_congr rfl fun i _ ↦
    cast_sup'_channelInstAoI_Ico (latestUpdateTime_at_seq hu0 hupd i) (hmono i) (hno i)
  rw [hcongr]; exact finset_avgPeakAoI_offset_eq hn (fun i : Fin n ↦ u (i + 1) - u i)

/-- Convenience version of `avg_channelInstAoI_range_eq` for $X(t) = 1 \iff \exists i, u(i) = t$. -/
theorem avg_channelInstAoI_range_eq_of_iff {X u : ℕ → ℕ} (hu0 : u 0 = 0)
    (hmono : ∀ i, u i < u (i + 1)) (hX : ∀ t, X t = 1 ↔ ∃ i, u i = t)
    {n : ℕ} (hn : 0 < n) :
    (∑ t ∈ Finset.range (u n), (channelInstAoI X t : ℝ)) / (u n : ℝ) =
      (∑ i : Fin n, ((u (i + 1) - u i : ℕ) : ℝ) ^ 2) /
        (2 * ∑ i : Fin n, ((u (i + 1) - u i : ℕ) : ℝ)) - 1 / 2 := by
  have hsm : StrictMono u := strictMono_nat_of_lt_succ hmono
  refine avg_channelInstAoI_range_eq hu0 hmono (fun i _ ↦ (hX (u i)).mpr ⟨i, rfl⟩)
    (fun i s hs1 hs2 h1 ↦ ?_) hn
  rcases (hX s).mp h1 with ⟨j, rfl⟩
  have h1' := hsm.lt_iff_lt.mp hs1; have h2' := hsm.lt_iff_lt.mp hs2; omega

end CycleCorrespondence

/-! ### 2. Renewal Convergence of Eqs. (2)–(3) to Eq. (4) for i.i.d. `InterUpdatePMF` -/

section RenewalConvergence

/-- Canonical i.i.d. product probability measure $\mu_V = p_V^{\otimes \mathbb{N}}$. -/
def interUpdateSeqMeasure (V : InterUpdatePMF) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ ↦ V.pmf.toMeasure)
/-- Definitional unfolding of `interUpdateSeqMeasure`. -/
lemma interUpdateSeqMeasure_def (V : InterUpdatePMF) :
    interUpdateSeqMeasure V = Measure.infinitePi (fun _ : ℕ ↦ V.pmf.toMeasure) := by rfl
/-- `interUpdateSeqMeasure V` is a probability measure. -/
instance instIsProbabilityMeasureInterUpdateSeqMeasure (V : InterUpdatePMF) :
    IsProbabilityMeasure (interUpdateSeqMeasure V) := by
  rw [interUpdateSeqMeasure_def]; infer_instance

/-- $i$-th coordinate inter-update duration viewed as a real-valued random variable. -/
def interUpdateRV (i : ℕ) (ω : ℕ → ℕ) : ℝ := (ω i : ℝ)
/-- Definitional unfolding of `interUpdateRV`. -/
lemma interUpdateRV_def (i : ℕ) : interUpdateRV i = fun ω : ℕ → ℕ ↦ (ω i : ℝ) := by rfl
/-- Pointwise evaluation of `interUpdateRV`. -/
@[simp, grind =] lemma interUpdateRV_apply (i : ℕ) (ω : ℕ → ℕ) :
    interUpdateRV i ω = (ω i : ℝ) := by rfl

private lemma integral_eval_infinitePi {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] (i : ℕ) {f : α → ℝ} (hf : Measurable f) :
    ∫ ω : ℕ → α, f (ω i) ∂Measure.infinitePi (fun _ ↦ Q) = ∫ x, f x ∂Q := by
  have hmap := Measure.infinitePi_map_eval (fun _ : ℕ ↦ Q) i
  conv_rhs => rw [← hmap]
  exact (integral_map (measurable_pi_apply i).aemeasurable
    (hmap ▸ hf.aestronglyMeasurable)).symm

private lemma lintegral_ofReal_pmf_nat (p : PMF ℕ) (f : ℕ → ℝ) (hf_nn : ∀ v, 0 ≤ f v)
    (hf_sum : Summable (fun v : ℕ ↦ (p v).toReal * f v)) :
    ∫⁻ v, ENNReal.ofReal (f v) ∂p.toMeasure = ENNReal.ofReal (∑' v : ℕ, (p v).toReal * f v) := by
  rw [← setLIntegral_univ, show (Set.univ : Set ℕ) = ⋃ v : ℕ, {v} by ext v; simp,
    lintegral_iUnion (fun v ↦ measurableSet_singleton v)
      (fun _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)]
  simp_rw [lintegral_singleton, p.toMeasure_apply_singleton _ (measurableSet_singleton _),
    fun v ↦ show ENNReal.ofReal (f v) * p v = ENNReal.ofReal ((p v).toReal * f v) by
      rw [mul_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (p.apply_ne_top v)]]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun v ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nn v))
    hf_sum).symm

private lemma integrable_pmf_nat (p : PMF ℕ) (f : ℕ → ℝ) (hf_nn : ∀ v, 0 ≤ f v)
    (hf_sum : Summable (fun v : ℕ ↦ (p v).toReal * f v)) : Integrable f p.toMeasure := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, show (fun v ↦ ENNReal.ofReal ‖f v‖) =
      fun v ↦ ENNReal.ofReal (f v) by ext v; rw [Real.norm_of_nonneg (hf_nn v)],
    lintegral_ofReal_pmf_nat p f hf_nn hf_sum]; exact ENNReal.ofReal_lt_top

private lemma integral_pmf_nat (p : PMF ℕ) (f : ℕ → ℝ) (hf_nn : ∀ v, 0 ≤ f v)
    (hf_sum : Summable (fun v : ℕ ↦ (p v).toReal * f v)) :
    ∫ v, f v ∂p.toMeasure = ∑' v : ℕ, (p v).toReal * f v := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn)
      Measurable.of_discrete.aestronglyMeasurable, lintegral_ofReal_pmf_nat p f hf_nn hf_sum,
    ENNReal.toReal_ofReal (tsum_nonneg fun v ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nn v))]

/-- Each coordinate duration `interUpdateRV i` is integrable under `interUpdateSeqMeasure V`. -/
theorem integrable_interUpdateRV (V : InterUpdatePMF) (i : ℕ) :
    Integrable (interUpdateRV i) (interUpdateSeqMeasure V) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ V.pmf.toMeasure) i).integrable_comp_of_integrable
    (integrable_pmf_nat V.pmf _ (fun v ↦ Nat.cast_nonneg v) V.summable_firstMoment)

/-- Each squared duration `(interUpdateRV i) ^ 2` is integrable under `interUpdateSeqMeasure V`. -/
theorem integrable_sq_interUpdateRV (V : InterUpdatePMF) (i : ℕ) :
    Integrable (fun ω ↦ (interUpdateRV i ω) ^ 2) (interUpdateSeqMeasure V) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ V.pmf.toMeasure) i).integrable_comp_of_integrable
    (integrable_pmf_nat V.pmf _ (fun _ ↦ sq_nonneg _) V.summable_secondMoment)

/-- Expectation of each coordinate duration equals `V.firstMoment`. -/
theorem integral_interUpdateRV (V : InterUpdatePMF) (i : ℕ) :
    ∫ ω, interUpdateRV i ω ∂interUpdateSeqMeasure V = V.firstMoment := by
  rw [interUpdateRV_def, interUpdateSeqMeasure_def,
    integral_eval_infinitePi _ i Measurable.of_discrete,
    integral_pmf_nat V.pmf _ (fun v ↦ Nat.cast_nonneg v) V.summable_firstMoment,
    InterUpdatePMF.firstMoment_def]

/-- Second moment of each coordinate duration equals `V.secondMoment`. -/
theorem integral_sq_interUpdateRV (V : InterUpdatePMF) (i : ℕ) :
    ∫ ω, (interUpdateRV i ω) ^ 2 ∂interUpdateSeqMeasure V = V.secondMoment := by
  simp only [interUpdateRV_apply, interUpdateSeqMeasure_def]
  rw [integral_eval_infinitePi _ i (f := fun v : ℕ ↦ (v : ℝ) ^ 2) Measurable.of_discrete,
    integral_pmf_nat V.pmf _ (fun _ ↦ sq_nonneg _) V.summable_secondMoment,
    InterUpdatePMF.secondMoment_def]

/-- Exact finite-horizon peak AoI expectation identity (Eq. (2)) for i.i.d. `V` and $n > 0$. -/
theorem integral_avgPeakAoI_eq (V : InterUpdatePMF) {n : ℕ} (hn : 0 < n) :
    (1 / (n : ℝ)) *
        (∫ ω, (∑ i ∈ Finset.range n, interUpdateRV i ω) ∂interUpdateSeqMeasure V) - 1 =
      V.peakAoI - 1 := by
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ integrable_interUpdateRV V i]
  simp_rw [integral_interUpdateRV, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [one_div, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul,
    InterUpdatePMF.peakAoI_def]

/-- Renewal convergence of average peak AoI expectation (Eq. (2)) to `V.peakAoI - 1`. -/
theorem tendsto_integral_avgPeakAoI (V : InterUpdatePMF) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        (∫ ω, (∑ i ∈ Finset.range n, interUpdateRV i ω) ∂interUpdateSeqMeasure V) - 1)
      atTop (𝓝 (V.peakAoI - 1)) :=
  tendsto_atTop_of_eventually_const (i₀ := 1) fun _ hn ↦ integral_avgPeakAoI_eq V hn

/-- Equivalent statement of `tendsto_integral_avgPeakAoI` converging to `V.peakAoIOffset`. -/
theorem tendsto_integral_avgPeakAoIOffset (V : InterUpdatePMF) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        (∫ ω, (∑ i ∈ Finset.range n, interUpdateRV i ω) ∂interUpdateSeqMeasure V) - 1)
      atTop (𝓝 V.peakAoIOffset) := by
  simpa only [InterUpdatePMF.peakAoIOffset_def, InterUpdatePMF.peakAoI_def] using
    tendsto_integral_avgPeakAoI V

/-- Empirical renewal average AoI functional $\frac{\sum_{i < n} V_i^2}{2 \sum_{i < n} V_i}$. -/
def sampleAvgAoI (n : ℕ) (ω : ℕ → ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, (interUpdateRV i ω) ^ 2) / (2 * ∑ i ∈ Finset.range n, interUpdateRV i ω)
/-- Definitional unfolding of `sampleAvgAoI`. -/
lemma sampleAvgAoI_def (n : ℕ) : sampleAvgAoI n = fun ω : ℕ → ℕ ↦
    (∑ i ∈ Finset.range n, (interUpdateRV i ω) ^ 2) /
      (2 * ∑ i ∈ Finset.range n, interUpdateRV i ω) := by rfl
/-- Pointwise evaluation of `sampleAvgAoI`. -/
@[simp, grind =] lemma sampleAvgAoI_apply (n : ℕ) (ω : ℕ → ℕ) : sampleAvgAoI n ω =
    (∑ i ∈ Finset.range n, (interUpdateRV i ω) ^ 2) /
      (2 * ∑ i ∈ Finset.range n, interUpdateRV i ω) := by rfl

/-- Under `interUpdateSeqMeasure V`, almost every path satisfies $1 \le \omega_i$ for all $i$. -/
theorem ae_one_le_interUpdateSeqMeasure (V : InterUpdatePMF) :
    ∀ᵐ ω ∂interUpdateSeqMeasure V, ∀ i : ℕ, 1 ≤ ω i := by
  rw [ae_all_iff]; intro i; rw [ae_iff]
  rw [show {ω : ℕ → ℕ | ¬1 ≤ ω i} = (fun ω : ℕ → ℕ ↦ ω i) ⁻¹' {0} by ext ω; simp,
    ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 0),
    interUpdateSeqMeasure_def, Measure.infinitePi_map_eval,
    V.pmf.toMeasure_apply_singleton 0 (measurableSet_singleton 0), V.apply_zero]

private lemma measurable_sampleAvgAoI (n : ℕ) : Measurable (sampleAvgAoI n) :=
  (Finset.measurable_sum _ fun i _ ↦
    (Measurable.of_discrete.comp (measurable_pi_apply i)).pow_const 2).div
    ((Finset.measurable_sum _ fun i _ ↦ Measurable.of_discrete.comp
      (measurable_pi_apply i)).const_mul 2)

private lemma ae_slln_sq (V : InterUpdatePMF) : ∀ᵐ ω ∂interUpdateSeqMeasure V,
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (ω i : ℝ) ^ 2)
      atTop (𝓝 V.secondMoment) := by
  have h := TauCeti.Probability.strong_law_ae_infinitePi V.pmf.toMeasure
    (integrable_pmf_nat V.pmf _ (fun _ ↦ sq_nonneg _) V.summable_secondMoment)
  rw [integral_pmf_nat V.pmf _ (fun _ ↦ sq_nonneg _) V.summable_secondMoment,
    ← InterUpdatePMF.secondMoment_def, ← interUpdateSeqMeasure_def] at h
  simpa only [smul_eq_mul] using h

/-- Almost-sure convergence of `sampleAvgAoI n` (Eq. (3)) to `V.avgAoI` (Eq. (4)). -/
theorem ae_tendsto_sampleAvgAoI (V : InterUpdatePMF) :
    ∀ᵐ ω ∂interUpdateSeqMeasure V, Tendsto (fun n : ℕ ↦ sampleAvgAoI n ω) atTop (𝓝 V.avgAoI) := by
  have h1 := TauCeti.Probability.strong_law_ae_infinitePi V.pmf.toMeasure
    (integrable_pmf_nat V.pmf _ (fun v ↦ Nat.cast_nonneg v) V.summable_firstMoment)
  rw [integral_pmf_nat V.pmf _ (fun v ↦ Nat.cast_nonneg v) V.summable_firstMoment,
    ← InterUpdatePMF.firstMoment_def, ← interUpdateSeqMeasure_def] at h1
  filter_upwards [h1, ae_slln_sq V] with ω h1 h2
  have hdiv := h2.div (tendsto_const_nhds (x := (2 : ℝ)).mul
    (by simpa only [smul_eq_mul] using h1)) (mul_pos zero_lt_two V.firstMoment_pos).ne'
  refine (InterUpdatePMF.avgAoI_def V ▸ hdiv).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  dsimp only [Pi.div_apply]; simp only [sampleAvgAoI_apply, interUpdateRV_apply]
  rw [show (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (ω i : ℝ) ^ 2) / (2 * ((n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, (ω i : ℝ))) = ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (ω i : ℝ) ^ 2) /
      ((n : ℝ)⁻¹ * (2 * ∑ i ∈ Finset.range n, (ω i : ℝ))) by ring, mul_div_mul_left _ _ hn0]

private lemma ae_sampleAvgAoI_le (V : InterUpdatePMF) (n : ℕ) :
    sampleAvgAoI n ≤ᵐ[interUpdateSeqMeasure V]
      fun ω ↦ (1 / (2 * (n : ℝ))) * ∑ i ∈ Finset.range n, (interUpdateRV i ω) ^ 2 := by
  filter_upwards [ae_one_le_interUpdateSeqMeasure V] with ω hω
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  · have h1 : ∑ _i ∈ Finset.range n, (1 : ℝ) ≤ ∑ i ∈ Finset.range n, interUpdateRV i ω :=
      Finset.sum_le_sum fun i _ ↦ by rw [interUpdateRV_apply]; exact Nat.one_le_cast.mpr (hω i)
    have hsum_ge : (n : ℝ) ≤ ∑ i ∈ Finset.range n, interUpdateRV i ω := by simpa using h1
    simp only [sampleAvgAoI_apply, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity) (by linarith)

/-- Integrability of the finite-horizon empirical average AoI `sampleAvgAoI n`. -/
theorem integrable_sampleAvgAoI (V : InterUpdatePMF) (n : ℕ) :
    Integrable (sampleAvgAoI n) (interUpdateSeqMeasure V) := by
  have hb_int : Integrable (fun ω ↦ (1 / (2 * (n : ℝ))) *
      ∑ i ∈ Finset.range n, (interUpdateRV i ω) ^ 2) (interUpdateSeqMeasure V) :=
    (MeasureTheory.integrable_finsetSum _ fun i _ ↦ integrable_sq_interUpdateRV V i).const_mul _
  refine hb_int.mono' (measurable_sampleAvgAoI n).aestronglyMeasurable ?_
  filter_upwards [ae_sampleAvgAoI_le V n] with ω hω
  have hnn : 0 ≤ sampleAvgAoI n ω := by
    simp only [sampleAvgAoI_apply, interUpdateRV_apply]; positivity
  rwa [Real.norm_of_nonneg hnn]

/-- Renewal convergence of expected average AoI (Eq. (3)) to `V.avgAoI` (Eq. (4)) via Pratt. -/
theorem tendsto_integral_sampleAvgAoI (V : InterUpdatePMF) :
    Tendsto (fun n : ℕ ↦ ∫ ω, sampleAvgAoI n ω ∂interUpdateSeqMeasure V) atTop (𝓝 V.avgAoI) := by
  let μV := interUpdateSeqMeasure V
  let b : ℕ → (ℕ → ℕ) → ℝ := fun n ω ↦
    (1 / (2 * (n : ℝ))) * ∑ i ∈ Finset.range n, (interUpdateRV i ω) ^ 2
  have hb_lim : ∀ᵐ ω ∂μV, Tendsto (fun n ↦ b n ω) atTop (𝓝 (V.secondMoment / 2)) :=
    (ae_slln_sq V).mono fun ω hω ↦ ((tendsto_const_nhds (x := (1 / 2 : ℝ)).mul hω).congr fun n ↦
      by simp only [b, interUpdateRV_apply]; ring).trans (by rw [one_div_mul_eq_div])
  have hb_int_lim : Tendsto (fun n ↦ ∫ ω, b n ω ∂μV) atTop (𝓝 (V.secondMoment / 2)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [b]; rw [integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun i _ ↦ integrable_sq_interUpdateRV V i]
    simp_rw [integral_sq_interUpdateRV, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  simpa only [integral_const, probReal_univ, one_smul] using
    MeasureTheory.tendsto_integral_of_le_of_tendsto_integral (μ := μV) (a := fun _ _ ↦ (0 : ℝ))
      (f := sampleAvgAoI) (b := b) (a₀ := fun _ ↦ (0 : ℝ)) (f₀ := fun _ ↦ V.avgAoI)
      (b₀ := fun _ ↦ V.secondMoment / 2)
      (fun n ↦ (measurable_sampleAvgAoI n).aestronglyMeasurable) (fun _ ↦ integrable_zero _ _ _)
      (fun n ↦ (MeasureTheory.integrable_finsetSum _
        fun i _ ↦ integrable_sq_interUpdateRV V i).const_mul _)
      (integrable_zero _ _ _) (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ by
        simp only [sampleAvgAoI_apply, interUpdateRV_apply]; positivity) (ae_sampleAvgAoI_le V)
      (Eventually.of_forall fun _ ↦ tendsto_const_nhds) (ae_tendsto_sampleAvgAoI V) hb_lim
      (by simp) (by simpa only [integral_const, probReal_univ, one_smul] using hb_int_lim)

/-- Renewal convergence of offset average AoI expectation (Eq. (3)) to `V.avgAoI - 1 / 2`. -/
theorem tendsto_integral_sampleAvgAoIOffset (V : InterUpdatePMF) :
    Tendsto (fun n : ℕ ↦ (∫ ω, sampleAvgAoI n ω ∂interUpdateSeqMeasure V) - 1 / 2)
      atTop (𝓝 (V.avgAoI - 1 / 2)) := (tendsto_integral_sampleAvgAoI V).sub_const (1 / 2)

end RenewalConvergence

/-! ### 3. Energy Arrival & Inter-Update Concentration Bounds -/

section ConcentrationBounds

/-- Canonical i.i.d. $\mathrm{Bernoulli}(q)$ energy arrival measure. -/
def energySeqMeasure (q : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ (InformationTheory.bernoulliPMF q).toMeasure)
/-- Definitional unfolding of `energySeqMeasure`. -/
lemma energySeqMeasure_def (q : ℝ) : energySeqMeasure q =
    Measure.infinitePi (fun _ : ℕ ↦ (InformationTheory.bernoulliPMF q).toMeasure) := by rfl
/-- `energySeqMeasure q` is a probability measure. -/
instance instIsProbabilityMeasureEnergySeqMeasure (q : ℝ) :
    IsProbabilityMeasure (energySeqMeasure q) := by rw [energySeqMeasure_def]; infer_instance

/-- Energy arrival indicator random variable $E_i \in \{0, 1\} \subset \mathbb{R}$ at slot $i$. -/
def energyRV (i : ℕ) (ω : ℕ → Bool) : ℝ := if ω i then 1 else 0
/-- Definitional unfolding of `energyRV`. -/
lemma energyRV_def (i : ℕ) : energyRV i = fun ω : ℕ → Bool ↦ if ω i then 1 else 0 := by rfl
/-- Pointwise evaluation of `energyRV`. -/
@[simp, grind =] lemma energyRV_apply (i : ℕ) (ω : ℕ → Bool) :
    energyRV i ω = if ω i then 1 else 0 := by rfl

private lemma measurable_energyRV (i : ℕ) : Measurable (energyRV i) :=
  (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
    (measurable_pi_apply i)

private lemma ae_mem_Icc_bool (q : ℝ) : ∀ᵐ b ∂(InformationTheory.bernoulliPMF q).toMeasure,
    (if b then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 :=
  Eventually.of_forall fun b ↦ by cases b <;> simp

private lemma integral_bool_bernoulliPMF {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂(InformationTheory.bernoulliPMF q).toMeasure = q := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun b ↦ by cases b <;> simp)
      Measurable.of_discrete.aestronglyMeasurable, ← setLIntegral_univ,
    show (Set.univ : Set Bool) = {true} ∪ {false} by ext b; cases b <;> simp,
    lintegral_union (measurableSet_singleton false) (by simp), lintegral_singleton,
    lintegral_singleton]
  simp [(InformationTheory.bernoulliPMF q).toMeasure_apply_singleton true
    (measurableSet_singleton true), InformationTheory.bernoulliPMF_apply_true hq0 hq1,
    ENNReal.toReal_ofReal hq0]

/-- Each energy arrival `energyRV i` is integrable under `energySeqMeasure q`. -/
theorem integrable_energyRV (q : ℝ) (i : ℕ) : Integrable (energyRV i) (energySeqMeasure q) :=
  Integrable.of_mem_Icc 0 1 (measurable_energyRV i).aemeasurable
    (Eventually.of_forall fun ω ↦ by cases h : ω i <;> simp [energyRV_apply, h])

/-- Expected energy arrival at slot $i$ equals $q$ for $q \in [0, 1]$. -/
theorem integral_energyRV {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : ℕ) :
    ∫ ω, energyRV i ω ∂energySeqMeasure q = q := by
  simp_rw [energyRV_apply]
  rw [energySeqMeasure_def, integral_eval_infinitePi _ i
    (f := fun b : Bool ↦ if b then (1 : ℝ) else 0) Measurable.of_discrete,
    integral_bool_bernoulliPMF hq0 hq1]

/-- Second moment of energy arrival `energyRV i` equals $q$ for $q \in [0, 1]$. -/
theorem integral_sq_energyRV {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : ℕ) :
    ∫ ω, (energyRV i ω) ^ 2 ∂energySeqMeasure q = q := by
  rw [show (fun ω ↦ (energyRV i ω) ^ 2) = energyRV i by
    ext ω; cases h : ω i <;> simp [energyRV_apply, h], integral_energyRV hq0 hq1 i]

/-- Variance of energy arrival `energyRV i` equals $q(1 - q)$ for $q \in [0, 1]$. -/
theorem variance_energyRV {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : ℕ) :
    ProbabilityTheory.variance (energyRV i) (energySeqMeasure q) = q * (1 - q) := by
  have hmem : MemLp (energyRV i) 2 (energySeqMeasure q) := MemLp.of_bound
    (measurable_energyRV i).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by cases h : ω i <;> simp [energyRV_apply, h])
  rw [ProbabilityTheory.variance_eq_sub hmem,
    show (energyRV i ^ 2) = fun ω ↦ (energyRV i ω) ^ 2 from rfl,
    integral_sq_energyRV hq0 hq1 i, integral_energyRV hq0 hq1 i]; ring

private lemma measure_sum_range_ge_le_of_mem_Icc_centered_infinitePi {α : Type*}
    [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q] {f : α → ℝ}
    (hf_meas : Measurable f) {a₀ b₀ : ℝ} (hf_mem : ∀ᵐ a ∂Q, f a ∈ Set.Icc a₀ b₀)
    (t : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Measure.infinitePi (fun _ : ℕ ↦ Q)
        {ω | B ≤ ∑ i ∈ Finset.range t, (f (ω i) - ∫ a, f a ∂Q)} ≤
      ENNReal.ofReal (Real.exp (-2 * B ^ 2 / (t * (b₀ - a₀) ^ 2))) := by
  let μ := Measure.infinitePi (fun _ : ℕ ↦ Q)
  let m : ℝ := ∫ a, f a ∂Q; let c : ℝ≥0 := (‖b₀ - a₀‖₊ / 2) ^ 2
  have hsubG : ∀ i : ℕ, HasSubgaussianMGF (fun ω ↦ f (ω i) - m) c μ := fun i ↦ by
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
      (hf_meas.comp (measurable_pi_apply i)).aemeasurable
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).quasiMeasurePreserving.ae hf_mem)
    change HasSubgaussianMGF (fun ω ↦ f (ω i) - ∫ x, f (x i) ∂μ) c μ at hsg
    rwa [integral_eval_infinitePi Q i hf_meas] at hsg
  have htail := ProbabilityTheory.HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).comp
      (fun _ a ↦ f a - m) (fun _ ↦ hf_meas.sub_const m))
    (fun i _ ↦ hsubG i) hB (n := t)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]; refine ENNReal.ofReal_le_ofReal ?_
  have hexp : -B ^ 2 / ((2 : ℝ) * (t : ℝ) * (c : ℝ)) = -2 * B ^ 2 / ((t : ℝ) * (b₀ - a₀) ^ 2) := by
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs,
      div_pow, sq_abs]
    rcases eq_or_ne (t : ℝ) 0 with ht0 | ht0; · simp [ht0]
    · rcases eq_or_ne (b₀ - a₀) 0 with hba | hba <;> [simp [hba]; field_simp]
  rwa [hexp] at htail

/-- Upper-tail Hoeffding bound for bounded i.i.d. sums under `Measure.infinitePi`. -/
theorem measure_sum_range_ge_le_of_mem_Icc_infinitePi {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q] {f : α → ℝ} (hf_meas : Measurable f)
    {a₀ b₀ : ℝ} (hf_mem : ∀ᵐ a ∂Q, f a ∈ Set.Icc a₀ b₀) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Measure.infinitePi (fun _ : ℕ ↦ Q)
        {ω | (n : ℝ) * (∫ a, f a ∂Q) + B ≤ ∑ i ∈ Finset.range n, f (ω i)} ≤
      ENNReal.ofReal (Real.exp (-2 * B ^ 2 / ((n : ℝ) * (b₀ - a₀) ^ 2))) := by
  rw [show {ω : ℕ → α | (n : ℝ) * (∫ a, f a ∂Q) + B ≤ ∑ i ∈ Finset.range n, f (ω i)} =
      {ω : ℕ → α | B ≤ ∑ i ∈ Finset.range n, (f (ω i) - ∫ a, f a ∂Q)} by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  exact measure_sum_range_ge_le_of_mem_Icc_centered_infinitePi Q hf_meas hf_mem n hB

/-- Lower-tail Hoeffding bound for bounded i.i.d. sums under `Measure.infinitePi`. -/
theorem measure_sum_range_le_le_of_mem_Icc_infinitePi {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q] {f : α → ℝ} (hf_meas : Measurable f)
    {a₀ b₀ : ℝ} (hf_mem : ∀ᵐ a ∂Q, f a ∈ Set.Icc a₀ b₀) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Measure.infinitePi (fun _ : ℕ ↦ Q)
        {ω | ∑ i ∈ Finset.range n, f (ω i) ≤ (n : ℝ) * (∫ a, f a ∂Q) - B} ≤
      ENNReal.ofReal (Real.exp (-2 * B ^ 2 / ((n : ℝ) * (b₀ - a₀) ^ 2))) := by
  have hsum (ω : ℕ → α) : ∑ i ∈ Finset.range n, ((-f) (ω i) - ∫ a, (-f) a ∂Q) =
      (n : ℝ) * (∫ a, f a ∂Q) - ∑ i ∈ Finset.range n, f (ω i) := by
    simp only [Pi.neg_apply, integral_neg, sub_neg_eq_add, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [show {ω : ℕ → α | ∑ i ∈ Finset.range n, f (ω i) ≤ (n : ℝ) * (∫ a, f a ∂Q) - B} =
      {ω : ℕ → α | B ≤ ∑ i ∈ Finset.range n, ((-f) (ω i) - ∫ a, (-f) a ∂Q)} by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsum]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  simpa only [show (-a₀ - -b₀) ^ 2 = (b₀ - a₀) ^ 2 by ring] using
    measure_sum_range_ge_le_of_mem_Icc_centered_infinitePi Q hf_meas.neg
      (hf_mem.mono fun _ ha ↦ ⟨neg_le_neg ha.2, neg_le_neg ha.1⟩) n hB

/-- Uniform finite-horizon prefix lower-tail Hoeffding inequality under `Measure.infinitePi`. -/
theorem measure_exists_prefix_sum_le_of_mem_Icc_infinitePi {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q] {f : α → ℝ} (hf_meas : Measurable f)
    {a₀ b₀ : ℝ} (hf_mem : ∀ᵐ a ∂Q, f a ∈ Set.Icc a₀ b₀) (n : ℕ) {B : ℝ} (hB : 0 < B) :
    Measure.infinitePi (fun _ : ℕ ↦ Q)
        {ω | ∃ t ≤ n, ∑ i ∈ Finset.range t, f (ω i) ≤ (t : ℝ) * (∫ a, f a ∂Q) - B} ≤
      ENNReal.ofReal ((n : ℝ) * Real.exp (-2 * B ^ 2 / ((n : ℝ) * (b₀ - a₀) ^ 2))) := by
  have hsub : {ω : ℕ → α | ∃ t ≤ n, ∑ i ∈ Finset.range t, f (ω i) ≤ (t : ℝ) * (∫ a, f a ∂Q) - B} ⊆
      ⋃ t ∈ Finset.Icc 1 n,
        {ω : ℕ → α | ∑ i ∈ Finset.range t, f (ω i) ≤ (t : ℝ) * (∫ a, f a ∂Q) - B} := by
    rintro ω ⟨t, htn, ht⟩; rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp only [Finset.range_zero, Finset.sum_empty, CharP.cast_eq_zero, zero_mul,
        zero_sub] at ht; linarith
    · exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht0, htn⟩, ht⟩
  have hterm : ∀ t ∈ Finset.Icc 1 n,
      Measure.infinitePi (fun _ : ℕ ↦ Q)
          {ω | ∑ i ∈ Finset.range t, f (ω i) ≤ (t : ℝ) * (∫ a, f a ∂Q) - B} ≤
        ENNReal.ofReal (Real.exp (-2 * B ^ 2 / ((n : ℝ) * (b₀ - a₀) ^ 2))) := fun t ht ↦ by
    rw [Finset.mem_Icc] at ht
    refine (measure_sum_range_le_le_of_mem_Icc_infinitePi Q hf_meas hf_mem t hB.le).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    rcases eq_or_ne (b₀ - a₀) 0 with hba | hba; · simp [hba]
    · have hba2 : 0 < (b₀ - a₀) ^ 2 := sq_pos_of_ne_zero hba
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * B ^ 2)
        (mul_pos (Nat.cast_pos.mpr ht.1) hba2)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.2) hba2.le)
      rw [show -2 * B ^ 2 / ((t : ℝ) * (b₀ - a₀) ^ 2) = -(2 * B ^ 2 / ((t : ℝ) * (b₀ - a₀) ^ 2))
        by ring, show -2 * B ^ 2 / ((n : ℝ) * (b₀ - a₀) ^ 2) =
        -(2 * B ^ 2 / ((n : ℝ) * (b₀ - a₀) ^ 2)) by ring]; linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hterm).trans_eq ?_))
  simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, ENNReal.ofReal_mul]

/-- Single-horizon lower-tail Chernoff/Hoeffding bound for `Bernoulli(q)` energy arrivals. -/
theorem measure_sum_energyRV_le_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) {B : ℝ}
    (hB : 0 ≤ B) :
    energySeqMeasure q {ω | ∑ i ∈ Finset.range n, energyRV i ω ≤ (n : ℝ) * q - B} ≤
      ENNReal.ofReal (Real.exp (-2 * B ^ 2 / (n : ℝ))) := by
  have hbd := measure_sum_range_le_le_of_mem_Icc_infinitePi
    (InformationTheory.bernoulliPMF q).toMeasure Measurable.of_discrete (ae_mem_Icc_bool q) n hB
  rw [integral_bool_bernoulliPMF hq0 hq1] at hbd
  simpa only [energySeqMeasure_def, energyRV_apply, sub_zero, one_pow, mul_one] using hbd

/-- Single-horizon upper-tail Chernoff/Hoeffding bound for `Bernoulli(q)` energy arrivals. -/
theorem measure_sum_energyRV_ge_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) {B : ℝ}
    (hB : 0 ≤ B) :
    energySeqMeasure q {ω | (n : ℝ) * q + B ≤ ∑ i ∈ Finset.range n, energyRV i ω} ≤
      ENNReal.ofReal (Real.exp (-2 * B ^ 2 / (n : ℝ))) := by
  have hbd := measure_sum_range_ge_le_of_mem_Icc_infinitePi
    (InformationTheory.bernoulliPMF q).toMeasure Measurable.of_discrete (ae_mem_Icc_bool q) n hB
  rw [integral_bool_bernoulliPMF hq0 hq1] at hbd
  simpa only [energySeqMeasure_def, energyRV_apply, sub_zero, one_pow, mul_one] using hbd

/-- Two-sided single-horizon Chernoff/Hoeffding bound for `Bernoulli(q)` energy arrivals. -/
theorem measure_abs_sum_energyRV_ge_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ)
    {B : ℝ} (hB : 0 ≤ B) :
    energySeqMeasure q {ω | B ≤ |∑ i ∈ Finset.range n, energyRV i ω - (n : ℝ) * q|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * B ^ 2 / (n : ℝ))) := by
  have hsub : {ω : ℕ → Bool | B ≤ |∑ i ∈ Finset.range n, energyRV i ω - (n : ℝ) * q|} ⊆
      {ω | ∑ i ∈ Finset.range n, energyRV i ω ≤ (n : ℝ) * q - B} ∪
        {ω | (n : ℝ) * q + B ≤ ∑ i ∈ Finset.range n, energyRV i ω} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω; rw [Set.mem_union]
    rcases le_total (∑ i ∈ Finset.range n, energyRV i ω) ((n : ℝ) * q) with h | h
    · left; change _ ≤ _; linarith [abs_of_nonpos (sub_nonpos.mpr h)]
    · right; change _ ≤ _; linarith [abs_of_nonneg (sub_nonneg.mpr h)]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    (measure_sum_energyRV_le_le hq0 hq1 n hB) (measure_sum_energyRV_ge_le hq0 hq1 n hB)).trans_eq
    (by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul])))

private lemma exp_neg_two_le_exp_neg_quarter (n : ℕ) (B : ℝ) :
    Real.exp (-2 * B ^ 2 / (n : ℝ)) ≤ Real.exp (-B ^ 2 / (4 * (n : ℝ))) := by
  refine Real.exp_le_exp.mpr ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiv : B ^ 2 / (4 * (n : ℝ)) ≤ 2 * B ^ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hpos) hpos]; nlinarith [sq_nonneg B]
    linarith [show -2 * B ^ 2 / (n : ℝ) = -(2 * B ^ 2 / (n : ℝ)) by ring,
      show -B ^ 2 / (4 * (n : ℝ)) = -(B ^ 2 / (4 * (n : ℝ))) by ring]

/-- Sharp finite-horizon uniform prefix Chernoff bound for i.i.d. `Bernoulli(q)` arrivals. -/
theorem measure_exists_prefix_energy_le_sharp {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) {B : ℝ} (hB : 0 < B) :
    energySeqMeasure q
        {ω | ∃ t ≤ n, (∑ i ∈ Finset.range t, (if ω i then (1 : ℝ) else 0)) ≤ (t : ℝ) * q - B} ≤
      ENNReal.ofReal ((n : ℝ) * Real.exp (-2 * B ^ 2 / (n : ℝ))) := by
  have hbd := measure_exists_prefix_sum_le_of_mem_Icc_infinitePi
    (InformationTheory.bernoulliPMF q).toMeasure Measurable.of_discrete (ae_mem_Icc_bool q) n hB
  rw [integral_bool_bernoulliPMF hq0 hq1] at hbd
  simpa only [energySeqMeasure_def, sub_zero, one_pow, mul_one] using hbd

/-- Finite-horizon uniform prefix Chernoff bound for `Bernoulli(q)` with `-B^2 / (4n)`. -/
theorem measure_exists_prefix_energy_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) {B : ℝ} (hB : 0 < B) :
    energySeqMeasure q
        {ω | ∃ t ≤ n, (∑ i ∈ Finset.range t, (if ω i then (1 : ℝ) else 0)) ≤ (t : ℝ) * q - B} ≤
      ENNReal.ofReal ((n : ℝ) * Real.exp (-B ^ 2 / (4 * (n : ℝ)))) :=
  (measure_exists_prefix_energy_le_sharp hq0 hq1 n hB).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (exp_neg_two_le_exp_neg_quarter n B) (Nat.cast_nonneg n)))

/-- Law identification of `Fin N` projection of `Measure.infinitePi` with `PMF.pi`. -/
theorem map_infinitePi_fin_eq_toMeasure_pi {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (N : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)).map
        (fun (ω : ℕ → α) (i : Fin N) ↦ ω i.1) = (PMF.pi (fun _ : Fin N ↦ p)).toMeasure := by
  rw [show (Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)).map
      (fun (ω : ℕ → α) (i : Fin N) ↦ ω i.1) = Measure.pi (fun _ : Fin N ↦ p.toMeasure) by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]]
  refine Measure.ext_of_singleton fun e ↦ ?_
  rw [(PMF.pi (fun _ : Fin N ↦ p)).toMeasure_apply_singleton e (measurableSet_singleton e),
    PMF.pi_apply, show ({e} : Set (Fin N → α)) = Set.pi Set.univ fun i ↦ {e i} by
      ext g; simp [funext_iff], Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ p.toMeasure_apply_singleton _ (measurableSet_singleton _)

/-- Finite-block specialization of `map_infinitePi_fin_eq_toMeasure_pi` for `bernoulliPMF q`. -/
theorem map_energySeqMeasure_fin (q : ℝ) (N : ℕ) :
    (energySeqMeasure q).map (fun (ω : ℕ → Bool) (i : Fin N) ↦ ω i.1) =
      (PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toMeasure := by
  rw [energySeqMeasure_def]; exact map_infinitePi_fin_eq_toMeasure_pi _ N

/-- Finite-block uniform prefix Hoeffding bound under `PMF.pi`. -/
theorem measure_exists_prefix_sum_le_of_mem_Icc_pi_pmf {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α) {f : α → ℝ}
    {a₀ b₀ : ℝ} (hf_mem : ∀ a ∈ p.support, f a ∈ Set.Icc a₀ b₀) (m : ℕ) {B : ℝ} (hB : 0 < B) :
    (PMF.pi (fun _ : Fin m ↦ p)).toMeasure
        {x : Fin m → α | ∃ t ≤ m,
          (∑ i ∈ Finset.range t, if h : i < m then f (x ⟨i, h⟩) else 0) ≤
            (t : ℝ) * (∫ a, f a ∂p.toMeasure) - B} ≤
      ENNReal.ofReal ((m : ℝ) * Real.exp (-2 * B ^ 2 / ((m : ℝ) * (b₀ - a₀) ^ 2))) := by
  let S : Set (Fin m → α) := {x | ∃ t ≤ m,
    (∑ i ∈ Finset.range t, if h : i < m then f (x ⟨i, h⟩) else 0) ≤
      (t : ℝ) * (∫ a, f a ∂p.toMeasure) - B}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋃ t ∈ Finset.range (m + 1), {x | (∑ i ∈ Finset.range t,
      if h : i < m then f (x ⟨i, h⟩) else 0) ≤ (t : ℝ) * (∫ a, f a ∂p.toMeasure) - B} by
      ext x; simp [S]]
    exact Finset.measurableSet_biUnion _ fun t _ ↦ measurableSet_le (Finset.measurable_sum _
      fun i _ ↦ by split_ifs <;> [exact Measurable.of_discrete.comp (measurable_pi_apply _);
        exact measurable_const]) measurable_const
  have hpre : (fun (ω : ℕ → α) (i : Fin m) ↦ ω i.1) ⁻¹' S = {ω : ℕ → α | ∃ t ≤ m,
      ∑ i ∈ Finset.range t, f (ω i) ≤ (t : ℝ) * (∫ a, f a ∂p.toMeasure) - B} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
    refine exists_congr fun t ↦ and_congr_right fun htm ↦ ?_
    rw [show (∑ i ∈ Finset.range t, if h : i < m then f (ω i) else 0) =
        ∑ i ∈ Finset.range t, f (ω i) from Finset.sum_congr rfl fun i hi ↦ by
      split_ifs with hlt <;> [rfl; exact absurd ((Finset.mem_range.mp hi).trans_le htm) hlt]]
  have hae_mem : ∀ᵐ a ∂p.toMeasure, f a ∈ Set.Icc a₀ b₀ := by
    rw [ae_iff]; exact (p.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete).mpr
      (Set.disjoint_left.mpr fun a ha hna ↦ hna (hf_mem a ha))
  rw [← map_infinitePi_fin_eq_toMeasure_pi p m,
    Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply i.1) hS_meas, hpre]
  exact measure_exists_prefix_sum_le_of_mem_Icc_infinitePi p.toMeasure Measurable.of_discrete
    hae_mem m hB

/-- Finite-block uniform prefix Chernoff bound on `PMF.pi` of `bernoulliPMF q`. -/
theorem measure_exists_prefix_energy_le_pi_bernoulli {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (N : ℕ) {B : ℝ} (hB : 0 < B) :
    (PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toMeasure
        {E : Fin N → Bool | ∃ t ≤ N,
          (∑ i ∈ Finset.range t, if h : i < N then (if E ⟨i, h⟩ then (1 : ℝ) else 0) else 0) ≤
            (t : ℝ) * q - B} ≤
      ENNReal.ofReal ((N : ℝ) * Real.exp (-B ^ 2 / (4 * (N : ℝ)))) := by
  have hbd := measure_exists_prefix_sum_le_of_mem_Icc_pi_pmf (InformationTheory.bernoulliPMF q)
    (f := fun b : Bool ↦ if b then (1 : ℝ) else 0) (a₀ := 0) (b₀ := 1)
    (fun b _ ↦ by cases b <;> simp) N hB
  rw [integral_bool_bernoulliPMF hq0 hq1] at hbd
  refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
  simpa only [sub_zero, one_pow, mul_one] using
    mul_le_mul_of_nonneg_left (exp_neg_two_le_exp_neg_quarter N B) (Nat.cast_nonneg N)

private lemma tendsto_measure_abs_div_sub_of_slln (V : InterUpdatePMF) {g : ℕ → ℝ}
    (hg_nn : ∀ v, 0 ≤ g v) (hg_sum : Summable (fun v : ℕ ↦ (V.pmf v).toReal * g v))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ ↦ interUpdateSeqMeasure V
        {ω | ε ≤ |(∑ i ∈ Finset.range m, g (ω i)) / (m : ℝ) - ∑' v, (V.pmf v).toReal * g v|})
      atTop (𝓝 0) := by
  let f : ℕ → (ℕ → ℕ) → ℝ := fun m ω ↦ (∑ i ∈ Finset.range m, g (ω i)) / (m : ℝ)
  have hf_meas : ∀ m, AEStronglyMeasurable (f m) (interUpdateSeqMeasure V) := fun m ↦
    ((Finset.measurable_sum _ fun i _ ↦ Measurable.of_discrete.comp
      (measurable_pi_apply i)).div_const (m : ℝ)).aestronglyMeasurable
  have hf_ae : ∀ᵐ ω ∂interUpdateSeqMeasure V,
      Tendsto (fun m ↦ f m ω) atTop (𝓝 (∑' v, (V.pmf v).toReal * g v)) := by
    have hslln := TauCeti.Probability.strong_law_ae_infinitePi V.pmf.toMeasure
      (integrable_pmf_nat V.pmf g hg_nn hg_sum)
    rw [integral_pmf_nat V.pmf g hg_nn hg_sum, ← interUpdateSeqMeasure_def] at hslln
    exact hslln.mono fun ω hω ↦ hω.congr fun m ↦ by simp [f, smul_eq_mul, div_eq_inv_mul]
  simpa only [f, Real.norm_eq_abs] using (MeasureTheory.tendstoInMeasure_iff_norm).mp
    (MeasureTheory.tendstoInMeasure_of_tendsto_ae hf_meas hf_ae) ε hε

/-- Strong-law concentration for `interUpdateRV` averages around `V.firstMoment`. -/
theorem tendsto_measure_abs_div_sub_firstMoment (V : InterUpdatePMF) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ ↦ interUpdateSeqMeasure V
        {ω | ε ≤ |(∑ i ∈ Finset.range m, interUpdateRV i ω) / (m : ℝ) - V.firstMoment|})
      atTop (𝓝 0) := by
  simpa only [← V.firstMoment_def, interUpdateRV_apply] using
    tendsto_measure_abs_div_sub_of_slln V (fun v ↦ Nat.cast_nonneg v) V.summable_firstMoment hε

/-- Strong-law concentration bound for `(interUpdateRV i)^2` around `V.secondMoment`. -/
theorem tendsto_measure_abs_div_sub_secondMoment (V : InterUpdatePMF) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ ↦ interUpdateSeqMeasure V
        {ω | ε ≤ |(∑ i ∈ Finset.range m, (interUpdateRV i ω) ^ 2) / (m : ℝ) - V.secondMoment|})
      atTop (𝓝 0) := by
  simpa only [← V.secondMoment_def, interUpdateRV_apply] using
    tendsto_measure_abs_div_sub_of_slln V (fun _ ↦ sq_nonneg _) V.summable_secondMoment hε

end ConcentrationBounds

end Papers.arxiv_2202_11682

end
