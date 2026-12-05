module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Unknown Markovian Source", arXiv:2210.09681 (v1),
   https://arxiv.org/abs/2210.09681. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Kernel.PMF
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Symmetric Markovian Source, Belief Evolution, and MAoII Structure
Formalizes the system model, belief evolution, conditional Age of Incorrect Information (AoII)
distribution, and monotonicity/oscillation properties of the Mean Age of Incorrect Information
(MAoII) sequence from Kriouile and Assaad, *"Minimizing the Age of Incorrect Information for
Unknown Markovian Source"* (`arXiv:2210.09681v1`).
## Main declarations
* `sourcePMF`, `sourceKernel`, `IsVolatileSource`, `SourceChannelSpace`, `jointMeasure`,
  `sourceState`, `channelGood`, `CausalPolicy`, `lastReceptionTime`, `monitorEstimate`,
  `lastCorrectTime`, `aoiiRV`: symmetric `N`-state source, Bernoulli(`ρ`) channel, and trajectories.
* `beliefSeq`, `beliefSeq_eq`, `cond_monitorEstimate_eq_sourceState`, `belief_evolution_succ`,
  `cond_aoiiRV_eq_zero`, `cond_aoiiRV_eq_of_pos_le`, `maoiiSeq`, `integral_aoiiRV_eq_maoiiSeq`,
  `maoiiSeq_eq`, `maoiiSeq_succ_sub`, `maoiiSeq_nonneg`, `maoiiSeq_lt_limit`, `tendsto_maoiiSeq`,
  `maoiiSeq_monotone`, `maoiiSeq_strictMono`, `two_states_of_lt_abs`, `maoiiSeq_even_strictMono`,
  `maoiiSeq_odd_strictAnti`, `maoiiSeq_even_le_odd`, `abs_maoiiSeq_add_two_sub_antitone`:
  belief recursion, conditional AoII law, and monotone/oscillating MAoII regimes (noting `r < 1`
  for strictness and convergence at `N = 2`, since `p = 0, r = 1` alternates between `0` and `1`).
-/
@[expose] public section
noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory
namespace Papers.arxiv_2210_09681
/-! ### Section 1: Symmetric Markovian Source and Unreliable Channel -/
section SystemModel
section
variable (N : ℕ) [NeZero N] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
  (hpr : p + (N - 1 : ℝ) * r = 1)
/-- Symmetric `N`-state Markov transition row PMF with self-transition `p` and off-diagonal `r`. -/
def sourcePMF (x : Fin N) : PMF (Fin N) :=
  PMF.ofFintype (fun y ↦ if y = x then ENNReal.ofReal p else ENNReal.ofReal r) (by
    classical
    have hx : x ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ x
    rw [← Finset.add_sum_erase _ _ hx, ite_eq_left rfl,
      Finset.sum_congr rfl fun y hy ↦ ite_eq_right (Finset.ne_of_mem_erase hy),
      Finset.sum_const, Finset.card_erase_of_mem hx, Finset.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add hp (mul_nonneg (Nat.cast_nonneg _) hr),
      Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne N)), Nat.cast_one, hpr, ENNReal.ofReal_one])
@[simp] theorem sourcePMF_apply (x y : Fin N) :
    sourcePMF N p r hp hr hpr x y = if y = x then ENNReal.ofReal p else ENNReal.ofReal r := rfl
theorem sourcePMF_apply_self (x : Fin N) :
    sourcePMF N p r hp hr hpr x x = ENNReal.ofReal p := by simp
theorem sourcePMF_apply_ne {x y : Fin N} (hyx : y ≠ x) :
    sourcePMF N p r hp hr hpr x y = ENNReal.ofReal r := by simp [hyx]
/-- Homogeneous Markov transition kernel on `Fin N` induced by `sourcePMF`. -/
def sourceKernel : Kernel (Fin N) (Fin N) := Kernel.ofPMF (sourcePMF N p r hp hr hpr)
instance instIsMarkovKernelSourceKernel : IsMarkovKernel (sourceKernel N p r hp hr hpr) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF (sourcePMF N p r hp hr hpr)))
theorem sourceKernel_apply (x : Fin N) :
    sourceKernel N p r hp hr hpr x = (sourcePMF N p r hp hr hpr x).toMeasure :=
  Kernel.ofPMF_apply _ x
@[simp] theorem sourceKernel_apply_singleton (x y : Fin N) :
    sourceKernel N p r hp hr hpr x {y} = if y = x then ENNReal.ofReal p else ENNReal.ofReal r := by
  rw [sourceKernel, Kernel.ofPMF_apply_singleton, sourcePMF_apply]
theorem sourceKernel_apply_singleton_self (x : Fin N) :
    sourceKernel N p r hp hr hpr x {x} = ENNReal.ofReal p := by simp
theorem sourceKernel_apply_singleton_ne {x y : Fin N} (hyx : y ≠ x) :
    sourceKernel N p r hp hr hpr x {y} = ENNReal.ofReal r := by simp [hyx]
@[simp] theorem sourceKernel_apply_compl_singleton (x z : Fin N) :
    sourceKernel N p r hp hr hpr x ({z}ᶜ) =
      if x = z then ENNReal.ofReal (1 - p) else ENNReal.ofReal (1 - r) := by
  rw [measure_compl (measurableSet_singleton z) (measure_ne_top _ _), measure_univ,
    sourceKernel_apply_singleton]; by_cases hxz : x = z
  · subst hxz; simp only [↓reduceIte]; rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp]
  · simp only [hxz, Ne.symm hxz, ↓reduceIte]; rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr]
end
theorem le_one_of_sum_eq_one (N : ℕ) [NeZero N] {p r : ℝ} (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) : p ≤ 1 := by
  have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  linarith [mul_nonneg (sub_nonneg.mpr hN) hr]
theorem le_inv_sub_one (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hp : 0 ≤ p)
    (hpr : p + (N - 1 : ℝ) * r = 1) : r ≤ 1 / (N - 1 : ℝ) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  rw [le_div_iff₀ hN1, mul_comm]; linarith
theorem r_le_one_of_sum_eq_one (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hp : 0 ≤ p)
    (hpr : p + (N - 1 : ℝ) * r = 1) : r ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  exact (le_inv_sub_one N hN hp hpr).trans (div_le_one_of_le₀ hN1 (by positivity))
/-- Volatility condition `(N - 1) * r ≥ 4 * p` for a symmetric `N`-state Markovian source. -/
def IsVolatileSource (N : ℕ) (p r : ℝ) : Prop := (N - 1 : ℝ) * r ≥ 4 * p
theorem isVolatileSource_def (N : ℕ) (p r : ℝ) :
    IsVolatileSource N p r = ((N - 1 : ℝ) * r ≥ 4 * p) := rfl
@[simp] theorem isVolatileSource_iff (N : ℕ) (p r : ℝ) :
    IsVolatileSource N p r ↔ 4 * p ≤ (N - 1 : ℝ) * r := Iff.rfl
theorem two_le_of_isVolatileSource {N : ℕ} {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (hvol : IsVolatileSource N p r) : 2 ≤ N := by
  rw [isVolatileSource_iff] at hvol; by_contra hlt
  have hle : N ≤ 1 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt); interval_cases N
  · simp only [Nat.cast_zero, zero_sub, neg_one_mul] at hvol; linarith
  · simp only [Nat.cast_one, sub_self, zero_mul] at hvol hpr; linarith
theorem le_one_fifth_of_isVolatileSource {N : ℕ} {p r : ℝ}
    (hpr : p + (N - 1 : ℝ) * r = 1) (hvol : IsVolatileSource N p r) : p ≤ 1 / 5 := by
  rw [isVolatileSource_iff] at hvol; linarith
theorem pos_of_isVolatileSource {N : ℕ} (hN : 2 ≤ N) {p r : ℝ}
    (hpr : p + (N - 1 : ℝ) * r = 1) (hvol : IsVolatileSource N p r) : 0 < r := by
  have hp : p ≤ 1 / 5 := le_one_fifth_of_isVolatileSource hpr hvol
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  nlinarith
/-- Canonical sample space `(ℕ → Fin N) × (ℕ → Bool)` for source and channel realizations. -/
abbrev SourceChannelSpace (N : ℕ) : Type := (ℕ → Fin N) × (ℕ → Bool)
/-- Product Bernoulli(`ρ`) measure on channel realization trajectories `ℕ → Bool`. -/
def channelMeasure (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨ρ, hρ₀, hρ₁⟩)
instance instIsProbabilityMeasureChannelMeasure (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    IsProbabilityMeasure (channelMeasure ρ hρ₀ hρ₁) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
@[simp] theorem channelMeasure_map_eval (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (t : ℕ) :
    (channelMeasure ρ hρ₀ hρ₁).map (fun c ↦ c t) = bernoulliMeasure true false ⟨ρ, hρ₀, hρ₁⟩ :=
  Measure.infinitePi_map_eval _ t
@[simp] theorem channelMeasure_singleton_true (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (t : ℕ) :
    channelMeasure ρ hρ₀ hρ₁ {c | c t = true} = ENNReal.ofReal ρ := by
  rw [show {c : ℕ → Bool | c t = true} = (fun c ↦ c t) ⁻¹' {true} from rfl,
    ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton true),
    channelMeasure_map_eval, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton
      true)
      rfl (by decide)]; simp only [ENNReal.ofReal_eq_coe_nnreal hρ₀]; congr 1
@[simp] theorem channelMeasure_singleton_false (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (t : ℕ) :
    channelMeasure ρ hρ₀ hρ₁ {c | c t = false} = ENNReal.ofReal (1 - ρ) := by
  rw [show {c : ℕ → Bool | c t = false} = ((fun c : ℕ → Bool ↦ c t) ⁻¹' {true})ᶜ by ext c; simp,
    measure_compl ((measurable_pi_apply t) (measurableSet_singleton true)) (measure_ne_top _ _),
    measure_univ, show (channelMeasure ρ hρ₀ hρ₁) ((fun c : ℕ → Bool ↦ c t) ⁻¹' {true}) =
      ENNReal.ofReal ρ from channelMeasure_singleton_true ρ hρ₀ hρ₁ t, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 hρ₀]
/-- Source state coordinate process `X(t, ω) = ω.1 t`. -/
def sourceState (N : ℕ) (t : ℕ) (ω : SourceChannelSpace N) : Fin N := ω.1 t
/-- Channel realization coordinate process `c(t, ω) = ω.2 t`. -/
def channelGood (N : ℕ) (t : ℕ) (ω : SourceChannelSpace N) : Bool := ω.2 t
@[simp] theorem sourceState_apply (N t : ℕ) (ω : SourceChannelSpace N) :
    sourceState N t ω = ω.1 t := rfl
@[simp] theorem channelGood_apply (N t : ℕ) (ω : SourceChannelSpace N) :
    channelGood N t ω = ω.2 t := rfl
@[fun_prop] theorem measurable_sourceState (N t : ℕ) : Measurable (sourceState N t) :=
  (measurable_pi_apply t).comp measurable_fst
@[fun_prop] theorem measurable_channelGood (N t : ℕ) : Measurable (channelGood N t) :=
  (measurable_pi_apply t).comp measurable_snd
section
variable (N : ℕ) [NeZero N] (μ₀ : Measure (Fin N)) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
  (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
/-- Canonical joint probability measure on `SourceChannelSpace N`. -/
def jointMeasure : Measure (SourceChannelSpace N) :=
  (TauCeti.Probability.markovChainLaw μ₀ (sourceKernel N p r hp hr hpr)).prod (channelMeasure ρ
    hρ₀ hρ₁)
theorem jointMeasure_def : jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ =
    (TauCeti.Probability.markovChainLaw μ₀ (sourceKernel N p r hp hr hpr)).prod
      (channelMeasure ρ hρ₀ hρ₁) := rfl
@[simp] theorem jointMeasure_map_fst : (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁).map Prod.fst =
    TauCeti.Probability.markovChainLaw μ₀ (sourceKernel N p r hp hr hpr) := Measure.fst_prod
theorem jointMeasure_map_sourceState_zero :
    (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁).map (sourceState N 0) = μ₀ := by
  change (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁).map ((fun x : ℕ → Fin N ↦ x 0) ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_pi_apply 0) measurable_fst, jointMeasure_map_fst,
    TauCeti.Probability.markovChainLaw_map_eval_zero]
theorem jointMeasure_map_sourceState (t : ℕ) : (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁).map
    (sourceState N t) = (sourceKernel N p r hp hr hpr ^ t) ∘ₘ μ₀ := by
  change (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁).map ((fun x : ℕ → Fin N ↦ x t) ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_pi_apply t) measurable_fst, jointMeasure_map_fst,
    Measure.markovChainLaw_map_eval]
section
variable [IsProbabilityMeasure μ₀]
instance instIsProbabilityMeasureJointMeasure :
    IsProbabilityMeasure (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁) :=
  inferInstanceAs (IsProbabilityMeasure ((TauCeti.Probability.markovChainLaw μ₀ _).prod _))
@[simp] theorem jointMeasure_map_snd : (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁).map Prod.snd =
    channelMeasure ρ hρ₀ hρ₁ := Measure.snd_prod
theorem jointMeasure_map_channelGood (t : ℕ) : (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁).map
    (channelGood N t) = bernoulliMeasure true false ⟨ρ, hρ₀, hρ₁⟩ := by
  change (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁).map ((fun c : ℕ → Bool ↦ c t) ∘ Prod.snd) = _
  rw [← Measure.map_map (measurable_pi_apply t) measurable_snd, jointMeasure_map_snd,
    channelMeasure_map_eval]
theorem indepFun_fst_snd_jointMeasure : (Prod.fst : SourceChannelSpace N → ℕ → Fin N)
    ⟂ᵢ[jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁] (Prod.snd : SourceChannelSpace N → ℕ → Bool) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  rw [show (Prod.fst : SourceChannelSpace N → ℕ → Fin N) ⁻¹' s = s ×ˢ Set.univ by ext; simp,
    show (Prod.snd : SourceChannelSpace N → ℕ → Bool) ⁻¹' t = Set.univ ×ˢ t by ext; simp,
    Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, jointMeasure, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
theorem indepFun_sourceState_channelGood (t s : ℕ) :
    sourceState N t ⟂ᵢ[jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁] channelGood N s :=
  (indepFun_fst_snd_jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁).comp
    (measurable_pi_apply t) (measurable_pi_apply s)
theorem iIndepFun_channelGood :
    iIndepFun (channelGood N) (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁) := by
  have hpi : iIndepFun (fun (t : ℕ) (c : ℕ → Bool) ↦ c t) (channelMeasure ρ hρ₀ hρ₁) :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢; intro S sets hsets
  rw [show (⋂ i ∈ S, channelGood N i ⁻¹' sets i) = Set.univ ×ˢ (⋂ i ∈ S,
      (fun c : ℕ → Bool ↦ c i) ⁻¹' sets i) by ext ω; simp,
    jointMeasure, Measure.prod_prod, measure_univ, one_mul, hpi S hsets]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [show channelGood N i ⁻¹' sets i = Set.univ ×ˢ ((fun c : ℕ → Bool ↦ c i) ⁻¹' sets i) by
      ext; simp, Measure.prod_prod, measure_univ, one_mul]
end
end
end SystemModel

/-! ### Section 2: Causal Scheduling Policies and Trajectory Recursions -/
section CausalPolicies
/-- A causal scheduling policy chooses at each slot `t` whether to schedule (`true`) or remain
idle (`false`) as a deterministic function of past reception outcomes for slots `< t`. -/
@[ext]
structure CausalPolicy (N : ℕ) where
  /-- Action at slot `t` given reception outcomes `Fin t → Option (Fin N)` for slots `< t`. -/
  act : (t : ℕ) → (Fin t → Option (Fin N)) → Bool
section
variable {N : ℕ} (φ : CausalPolicy N) (X : ℕ → Fin N) (c : ℕ → Bool)
/-- Reception outcome at slot `t` along source trajectory `X` and channel trajectory `c`. -/
def obsOutcome : ℕ → Option (Fin N)
  | 0 => some (X 0)
  | t + 1 => if φ.act (t + 1) (fun i : Fin (t + 1) ↦ obsOutcome i.1) && c (t + 1) then
      some (X (t + 1)) else none
termination_by t => t
decreasing_by exact i.2
/-- Monitor observation history `Fin t → Option (Fin N)` prior to slot `t`. -/
def obsHistory (t : ℕ) : Fin t → Option (Fin N) := fun i ↦ obsOutcome φ X c i.1
@[simp] theorem obsOutcome_zero : obsOutcome φ X c 0 = some (X 0) := by rw [obsOutcome]
@[simp] theorem obsOutcome_succ (t : ℕ) : obsOutcome φ X c (t + 1) =
    if φ.act (t + 1) (obsHistory φ X c (t + 1)) && c (t + 1) then some (X (t + 1)) else none := by
  rw [obsOutcome]; rfl
@[simp] theorem obsHistory_apply (t : ℕ) (i : Fin t) :
    obsHistory φ X c t i = obsOutcome φ X c i.1 := rfl
/-- Time-stamp `g(t)` of the last successfully received packet up to slot `t`. -/
def lastReceptionTime : ℕ → ℕ
  | 0 => 0
  | t + 1 => if φ.act (t + 1) (obsHistory φ X c (t + 1)) && c (t + 1) then t + 1
    else lastReceptionTime t
@[simp] theorem lastReceptionTime_zero : lastReceptionTime φ X c 0 = 0 := rfl
@[simp] theorem lastReceptionTime_succ (t : ℕ) : lastReceptionTime φ X c (t + 1) =
    if φ.act (t + 1) (obsHistory φ X c (t + 1)) && c (t + 1) then t + 1
    else lastReceptionTime φ X c t := rfl
theorem lastReceptionTime_le (t : ℕ) : lastReceptionTime φ X c t ≤ t := by
  induction t with | zero => simp | succ t ih => rw [lastReceptionTime_succ]; split_ifs <;> omega
theorem obsOutcome_lastReceptionTime (t : ℕ) : obsOutcome φ X c (lastReceptionTime φ X c t) =
    some (X (lastReceptionTime φ X c t)) := by induction t with
  | zero => simp | succ t ih => rw [lastReceptionTime_succ]; split_ifs with h <;> simp [h, ih]
theorem obsOutcome_eq_none_of_lt {t s : ℕ} (h1 : lastReceptionTime φ X c t < s) (h2 : s ≤ t) :
    obsOutcome φ X c s = none := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [lastReceptionTime_succ] at h1; split_ifs at h1 with h
    · omega
    · obtain rfl | hlt := Nat.eq_or_lt_of_le h2
      · simp [h]
      · exact ih h1 (Nat.lt_succ_iff.mp hlt)
/-- Monitor estimate `X̂(t) = X(g(t))` of the source state at slot `t`. -/
def monitorEstimate (t : ℕ) : Fin N := X (lastReceptionTime φ X c t)
@[simp] theorem monitorEstimate_apply (t : ℕ) :
    monitorEstimate φ X c t = X (lastReceptionTime φ X c t) := rfl
@[simp] theorem monitorEstimate_zero : monitorEstimate φ X c 0 = X 0 := rfl
theorem monitorEstimate_succ (t : ℕ) : monitorEstimate φ X c (t + 1) =
    if φ.act (t + 1) (obsHistory φ X c (t + 1)) && c (t + 1) then X (t + 1)
    else monitorEstimate φ X c t := by
  simp only [monitorEstimate_apply, lastReceptionTime_succ]; split_ifs <;> rfl
/-- Last time instant `V(t) = max {s ≤ t : X(s) = X̂(t)}` at which the source matched `X̂(t)`. -/
def lastCorrectTime (t : ℕ) : ℕ :=
  (Finset.range (t + 1)).sup (fun s ↦ if X s = monitorEstimate φ X c t then s else 0)
theorem lastCorrectTime_def (t : ℕ) : lastCorrectTime φ X c t =
    (Finset.range (t + 1)).sup (fun s ↦ if X s = monitorEstimate φ X c t then s else 0) := rfl
theorem lastCorrectTime_le (t : ℕ) : lastCorrectTime φ X c t ≤ t := by
  refine Finset.sup_le fun s hs ↦ ?_
  split_ifs; exacts [Nat.lt_succ_iff.mp (Finset.mem_range.mp hs), Nat.zero_le t]
theorem le_lastCorrectTime {t s : ℕ} (hst : s ≤ t) (hxs : X s = monitorEstimate φ X c t) :
    s ≤ lastCorrectTime φ X c t := by
  rw [lastCorrectTime]; simpa [hxs] using Finset.le_sup (f := fun u ↦
    if X u = monitorEstimate φ X c t then u else 0) (Finset.mem_range.mpr (Nat.lt_succ_of_le hst))
theorem lastReceptionTime_le_lastCorrectTime (t : ℕ) :
    lastReceptionTime φ X c t ≤ lastCorrectTime φ X c t :=
  le_lastCorrectTime φ X c (lastReceptionTime_le φ X c t) rfl
theorem sourceState_lastCorrectTime (t : ℕ) :
    X (lastCorrectTime φ X c t) = monitorEstimate φ X c t := by
  obtain ⟨s, _, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range (t + 1))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ t)⟩
    (fun u ↦ if X u = monitorEstimate φ X c t then u else 0)
  change lastCorrectTime φ X c t = _ at hsup; by_cases hxs : X s = monitorEstimate φ X c t
  · rw [ite_eq_left hxs] at hsup; rw [hsup, hxs]
  · rw [ite_eq_right hxs] at hsup
    rw [hsup, ← Nat.eq_zero_of_le_zero (hsup ▸ lastReceptionTime_le_lastCorrectTime φ X c t)]; rfl
theorem lastCorrectTime_eq_iff (t k : ℕ) : lastCorrectTime φ X c t = k ↔
    k ≤ t ∧ X k = monitorEstimate φ X c t ∧ ∀ s, k < s → s ≤ t → X s ≠ monitorEstimate φ X c t := by
  refine ⟨?_, fun ⟨hkt, hxk, hmax⟩ ↦ le_antisymm ?_ (le_lastCorrectTime φ X c hkt hxk)⟩
  · rintro rfl; exact ⟨lastCorrectTime_le φ X c t, sourceState_lastCorrectTime φ X c t,
      fun s hlt hle hxs ↦ absurd (le_lastCorrectTime φ X c hle hxs) (Nat.not_le_of_gt hlt)⟩
  · by_contra hlt; exact hmax _ (Nat.not_le.mp hlt) (lastCorrectTime_le φ X c t)
      (sourceState_lastCorrectTime φ X c t)
/-- Age of Incorrect Information random variable `A(t) = t - V(t)`. -/
def aoiiRV (t : ℕ) : ℕ := t - lastCorrectTime φ X c t
@[simp] theorem aoiiRV_apply (t : ℕ) : aoiiRV φ X c t = t - lastCorrectTime φ X c t := rfl
theorem aoiiRV_le (t : ℕ) : aoiiRV φ X c t ≤ t - lastReceptionTime φ X c t :=
  Nat.sub_le_sub_left (lastReceptionTime_le_lastCorrectTime φ X c t) t
theorem aoiiRV_le_self (t : ℕ) : aoiiRV φ X c t ≤ t := Nat.sub_le t _
theorem aoiiRV_eq_iff (t k : ℕ) : aoiiRV φ X c t = k ↔
    k ≤ t ∧ X (t - k) = monitorEstimate φ X c t ∧ ∀ j < k, X (t - j) ≠ monitorEstimate φ X c t := by
  rw [aoiiRV_apply]; have hvt := lastCorrectTime_le φ X c t; refine ⟨fun hk ↦ ?_, fun ⟨_, hxk,
    hmin⟩ ↦ ?_⟩
  · have hv : lastCorrectTime φ X c t = t - k := by omega
    rw [lastCorrectTime_eq_iff] at hv
    exact ⟨hk ▸ Nat.sub_le t _, hv.2.1, fun j _ hxj ↦ hv.2.2 (t - j) (by omega) (Nat.sub_le t j)
      hxj⟩
  · suffices hv : lastCorrectTime φ X c t = t - k by omega
    rw [lastCorrectTime_eq_iff]; refine ⟨Nat.sub_le t k, hxk, fun s _ _ hxs ↦ ?_⟩
    rw [← show t - (t - s) = s by omega] at hxs; exact hmin (t - s) (by omega) hxs
end
private def prefixProjJoint (N t : ℕ) (ω : SourceChannelSpace N) : (Fin (t + 1) → Fin N) ×
    (Fin (t + 1) → Bool) := (fun i ↦ ω.1 i.1, fun i ↦ ω.2 i.1)
@[fun_prop] private theorem measurable_prefixProjJoint (N t : ℕ) : Measurable (prefixProjJoint N
  t) :=
  (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_snd)
private theorem obsOutcome_congr {N : ℕ} (φ : CausalPolicy N) {X₁ X₂ : ℕ → Fin N}
    {c₁ c₂ : ℕ → Bool} {t : ℕ} (hX : ∀ s ≤ t, X₁ s = X₂ s) (hc : ∀ s ≤ t, c₁ s = c₂ s) :
    obsOutcome φ X₁ c₁ t = obsOutcome φ X₂ c₂ t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => simp [hX 0 le_rfl]
    | succ t =>
      simp only [obsOutcome_succ]
      rw [show obsHistory φ X₁ c₁ (t + 1) = obsHistory φ X₂ c₂ (t + 1) from funext fun i ↦
        ih i.1 i.2 (fun s hs ↦ hX s (by omega)) (fun s hs ↦ hc s (by omega)),
        hc (t + 1) le_rfl, hX (t + 1) le_rfl]
private theorem obsHistory_congr {N : ℕ} (φ : CausalPolicy N) {X₁ X₂ : ℕ → Fin N}
    {c₁ c₂ : ℕ → Bool} {t : ℕ} (hX : ∀ s ≤ t, X₁ s = X₂ s) (hc : ∀ s ≤ t, c₁ s = c₂ s) :
    obsHistory φ X₁ c₁ (t + 1) = obsHistory φ X₂ c₂ (t + 1) :=
  funext fun i ↦ obsOutcome_congr φ (fun s hs ↦ hX s (by omega)) (fun s hs ↦ hc s (by omega))
private theorem lastReceptionTime_congr {N : ℕ} (φ : CausalPolicy N) {X₁ X₂ : ℕ → Fin N}
    {c₁ c₂ : ℕ → Bool} {t : ℕ} (hX : ∀ s ≤ t, X₁ s = X₂ s) (hc : ∀ s ≤ t, c₁ s = c₂ s) :
    lastReceptionTime φ X₁ c₁ t = lastReceptionTime φ X₂ c₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [lastReceptionTime_succ]
    rw [obsHistory_congr φ (fun s hs ↦ hX s (Nat.le_succ_of_le hs))
      (fun s hs ↦ hc s (Nat.le_succ_of_le hs)), hc (t + 1) le_rfl,
      ih (fun s hs ↦ hX s (Nat.le_succ_of_le hs)) (fun s hs ↦ hc s (Nat.le_succ_of_le hs))]
private def extendFin {α : Type*} (t : ℕ) (f : Fin (t + 1) → α) (s : ℕ) : α :=
  if hs : s < t + 1 then f ⟨s, hs⟩ else f ⟨t, Nat.lt_succ_self t⟩
private theorem extendFin_eq {α : Type*} (t : ℕ) (f : Fin (t + 1) → α) {s : ℕ} (hs : s ≤ t) :
    extendFin t f s = f ⟨s, Nat.lt_succ_of_le hs⟩ := dite_eq_left (Nat.lt_succ_of_le hs)
private theorem monitorEstimate_prefixProj {N : ℕ} (φ : CausalPolicy N) (t : ℕ)
    (ω : SourceChannelSpace N) : monitorEstimate φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t = monitorEstimate φ (extendFin t (prefixProjJoint N t ω).1)
      (extendFin t (prefixProjJoint N t ω).2) t := by
  simp only [monitorEstimate_apply]
  rw [show lastReceptionTime φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t =
      lastReceptionTime φ (extendFin t (prefixProjJoint N t ω).1)
        (extendFin t (prefixProjJoint N t ω).2) t from lastReceptionTime_congr φ (fun _ hs ↦
        (extendFin_eq t (prefixProjJoint N t ω).1 hs).symm) (fun _ hs ↦
        (extendFin_eq t (prefixProjJoint N t ω).2 hs).symm)]
  exact (extendFin_eq t (prefixProjJoint N t ω).1 (lastReceptionTime_le _ _ _ t)).symm
private theorem measurable_comp_prefixProjJoint {N t : ℕ} {α : Type*}
    [MeasurableSpace α] (f : SourceChannelSpace N → α)
    (g : (Fin (t + 1) → Fin N) × (Fin (t + 1) → Bool) → α)
    (hfg : ∀ ω, f ω = g (prefixProjJoint N t ω)) : Measurable f :=
  (show f = g ∘ prefixProjJoint N t from funext hfg) ▸
    (measurable_of_countable g).comp (measurable_prefixProjJoint N t)
theorem measurableSet_obsHistory_eq {N : ℕ} (φ : CausalPolicy N) (t : ℕ)
    (h : Fin (t + 1) → Option (Fin N)) : MeasurableSet {ω : SourceChannelSpace N |
      obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) = h} := by
  rw [show {ω : SourceChannelSpace N | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h} = prefixProjJoint N t ⁻¹'
      {p : (Fin (t + 1) → Fin N) × (Fin (t + 1) → Bool) |
        obsHistory φ (extendFin t p.1) (extendFin t p.2) (t + 1) = h} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [show obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) =
        obsHistory φ (extendFin t (prefixProjJoint N t ω).1)
          (extendFin t (prefixProjJoint N t ω).2) (t + 1) from obsHistory_congr φ (fun _ hs ↦
          (extendFin_eq t (prefixProjJoint N t ω).1 hs).symm) (fun _ hs ↦
          (extendFin_eq t (prefixProjJoint N t ω).2 hs).symm)]]
  exact (measurable_prefixProjJoint N t) (Set.to_countable _).measurableSet
@[fun_prop] theorem measurable_lastReceptionTime {N : ℕ} (φ : CausalPolicy N) (t : ℕ) :
    Measurable (fun ω : SourceChannelSpace N ↦ lastReceptionTime φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t) := measurable_comp_prefixProjJoint _
  (fun p ↦ lastReceptionTime φ (extendFin t p.1) (extendFin t p.2) t) (fun ω ↦
    lastReceptionTime_congr φ (fun _ hs ↦ (extendFin_eq t (prefixProjJoint N t ω).1 hs).symm)
      (fun _ hs ↦ (extendFin_eq t (prefixProjJoint N t ω).2 hs).symm))
@[fun_prop] theorem measurable_monitorEstimate {N : ℕ} (φ : CausalPolicy N) (t : ℕ) :
    Measurable (fun ω : SourceChannelSpace N ↦ monitorEstimate φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t) := measurable_comp_prefixProjJoint _
  (fun p ↦ monitorEstimate φ (extendFin t p.1) (extendFin t p.2) t)
  (monitorEstimate_prefixProj φ t)
@[fun_prop] theorem measurable_aoiiRV {N : ℕ} (φ : CausalPolicy N) (t : ℕ) :
    Measurable (fun ω : SourceChannelSpace N ↦ aoiiRV φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t) := measurable_comp_prefixProjJoint _
  (fun p ↦ aoiiRV φ (extendFin t p.1) (extendFin t p.2) t) (fun ω ↦ by
    simp only [aoiiRV_apply, lastCorrectTime]; congr 1; refine Finset.sup_congr rfl fun s hs ↦ ?_
    rw [monitorEstimate_prefixProj φ t ω, extendFin_eq t (prefixProjJoint N t ω).1
      (Nat.le_of_lt_succ (Finset.mem_range.mp hs))]; rfl)
end CausalPolicies

/-! ### Section 3: Belief Evolution and Conditional Distribution of AoII -/
section BeliefAndAoII
/-- Deterministic belief sequence `π_k` representing conditional correctness probability. -/
def beliefSeq (p r : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => p * beliefSeq p r k + r * (1 - beliefSeq p r k)
@[simp] theorem beliefSeq_zero (p r : ℝ) : beliefSeq p r 0 = 1 := rfl
@[simp] theorem beliefSeq_succ (p r : ℝ) (k : ℕ) :
    beliefSeq p r (k + 1) = p * beliefSeq p r k + r * (1 - beliefSeq p r k) := rfl
theorem beliefSeq_bounds {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hp1 : p ≤ 1) (hr1 : r ≤ 1)
    (k : ℕ) : 0 ≤ beliefSeq p r k ∧ beliefSeq p r k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [beliefSeq_succ]
    refine ⟨add_nonneg (mul_nonneg hp ih.1) (mul_nonneg hr (sub_nonneg.mpr ih.2)), ?_⟩
    calc p * beliefSeq p r k + r * (1 - beliefSeq p r k)
        ≤ 1 * beliefSeq p r k + 1 * (1 - beliefSeq p r k) := by
          gcongr; exacts [ih.1, sub_nonneg.mpr ih.2]
      _ = 1 := by ring
theorem beliefSeq_nonneg {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hp1 : p ≤ 1) (hr1 : r ≤ 1)
    (k : ℕ) : 0 ≤ beliefSeq p r k := (beliefSeq_bounds hp hr hp1 hr1 k).1
theorem beliefSeq_le_one {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hp1 : p ≤ 1) (hr1 : r ≤ 1)
    (k : ℕ) : beliefSeq p r k ≤ 1 := (beliefSeq_bounds hp hr hp1 hr1 k).2
private theorem beliefSeq_bounds_of_sum {N : ℕ} [NeZero N] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (k : ℕ) : 0 ≤ beliefSeq p r k ∧ beliefSeq p r k ≤ 1 := by
  have hN0 := NeZero.ne N; by_cases hN1 : N = 1
  · subst hN1; simp only [Nat.cast_one, sub_self, zero_mul, add_zero] at hpr; subst hpr
    rw [show beliefSeq 1 r k = 1 by induction k with | zero => rfl | succ _ ih => simp [ih]]
    norm_num
  · exact beliefSeq_bounds hp hr (le_one_of_sum_eq_one N hr hpr)
      (r_le_one_of_sum_eq_one N (by omega) hp hpr) k
private theorem one_sub_p_mul_pow_nonneg {N : ℕ} [NeZero N] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (m : ℕ) : 0 ≤ (1 - p) * (1 - r) ^ m := by
  have hN0 := NeZero.ne N; by_cases hN1 : N = 1
  · subst hN1; simp only [Nat.cast_one, sub_self, zero_mul, add_zero] at hpr; simp [hpr]
  · exact mul_nonneg (sub_nonneg.mpr (le_one_of_sum_eq_one N hr hpr))
      (pow_nonneg (sub_nonneg.mpr (r_le_one_of_sum_eq_one N (by omega) hp hpr)) m)
/-- Closed-form expression `π_k = 1 / N + ((N - 1) / N) * (p - r) ^ k`. -/
theorem beliefSeq_eq (N : ℕ) [NeZero N] {p r : ℝ} (hpr : p + (N - 1 : ℝ) * r = 1) (k : ℕ) :
    beliefSeq p r k = 1 / (N : ℝ) + ((N - 1 : ℝ) / N) * (p - r) ^ k := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N); induction k with
  | zero => simp only [beliefSeq_zero, pow_zero, mul_one]; field_simp; ring
  | succ k ih => rw [beliefSeq_succ, ih, show p = 1 - (N - 1 : ℝ) * r by linarith]; field_simp; ring
private def markovTailWeight {N : ℕ} (κ : Kernel (Fin N) (Fin N)) (m : ℕ)
    (Q : (Fin (m + 1) → Fin N) → Prop) : ℝ≥0∞ :=
  ∑ v : Fin (m + 1) → Fin N, Set.indicator {v | Q v}
    (fun v ↦ ∏ j : Fin m, κ (v j.castSucc) {v j.succ}) v
private theorem sum_indicator_ne {N : ℕ} (κ : Kernel (Fin N) (Fin N))
    (z xhat : Fin N) (P : Fin N → Prop) (hP : ∀ y, P y ↔ y ≠ xhat) :
    (∑ y : Fin N, Set.indicator {y | P y} (fun y ↦ κ z {y}) y) = κ z ({xhat}ᶜ) := by
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter]
  rw [show Finset.univ.filter P = Finset.univ.filter (· ≠ xhat) by ext y; simp [hP],
    show ({xhat}ᶜ : Set (Fin N)) = ⋃ y ∈ Finset.univ.filter (· ≠ xhat), ({y} : Set (Fin N)) by
      ext y; simp, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun y _ ↦ measurableSet_singleton y)]
private theorem sum_mul_ite_const {N m : ℕ} (κ : Kernel (Fin N) (Fin N))
    (P : (Fin (m + 1) → Fin N) → Prop) [DecidablePred P] (c : ℝ≥0∞) :
    (∑ u : Fin (m + 1) → Fin N, (∏ j : Fin m, κ (u j.castSucc) {u j.succ}) *
      (if P u then c else 0)) = markovTailWeight κ m P * c := by
  rw [markovTailWeight, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp [mul_comm]
private theorem sum_fin_one_eq_single {N : ℕ} (xhat : Fin N) (f : (Fin 1 → Fin N) → ℝ≥0∞)
    (hf : ∀ u : Fin 1 → Fin N, u 0 ≠ xhat → f u = 0) : (∑ u : Fin 1 → Fin N, f u) =
    f (fun _ ↦ xhat) := Finset.sum_eq_single (fun _ ↦ xhat) (fun u _ hu ↦ hf u fun h ↦
  hu (funext fun i ↦ by rw [Fin.fin_one_eq_zero i, h])) (fun h ↦ (h (Finset.mem_univ _)).elim)
private def snocVec {N m : ℕ} (u : Fin (m + 1) → Fin N) (y : Fin N) : Fin (m + 2) → Fin N :=
  Fin.snoc u y
@[simp] private theorem snocVec_castSucc {N m : ℕ} (u : Fin (m + 1) → Fin N) (y : Fin N)
    (j : Fin (m + 1)) : snocVec u y j.castSucc = u j := by simp [snocVec]
@[simp] private theorem snocVec_zero {N m : ℕ} (u : Fin (m + 1) → Fin N) (y : Fin N) :
    snocVec u y 0 = u 0 := snocVec_castSucc u y 0
@[simp] private theorem snocVec_last {N m : ℕ} (u : Fin (m + 1) → Fin N) (y : Fin N) :
    snocVec u y (Fin.last (m + 1)) = y := by simp [snocVec]
private theorem snocVec_val_last {N m : ℕ} (u : Fin (m + 1) → Fin N) (y : Fin N)
    {i : Fin (m + 2)} (hi : i.1 = m + 1) :
    snocVec u y i = y := by rw [show i = Fin.last (m + 1) from Fin.ext hi, snocVec_last]
private theorem snocVec_val_castSucc {N m : ℕ} (u : Fin (m + 1) → Fin N) (y : Fin N)
    {i : Fin (m + 2)} (j : Fin (m + 1)) (hij : i.1 = j.1) :
    snocVec u y i = u j := by rw [show i = j.castSucc from Fin.ext hij, snocVec_castSucc]
private def snocEquiv (N m : ℕ) : (Fin (m + 1) → Fin N) × Fin N ≃ (Fin (m + 2) → Fin N) where
  toFun p := snocVec p.1 p.2
  invFun v := (Fin.init v, v (Fin.last (m + 1)))
  left_inv p := Prod.ext (funext fun _ ↦ by simp [Fin.init, snocVec]) (snocVec_last p.1 p.2)
  right_inv v := by simp [snocVec]
private theorem prod_snocVec {N m : ℕ} (κ : Kernel (Fin N) (Fin N))
    (u : Fin (m + 1) → Fin N) (y : Fin N) :
    (∏ j : Fin (m + 1), κ (snocVec u y j.castSucc) {snocVec u y j.succ}) =
      (∏ j : Fin m, κ (u j.castSucc) {u j.succ}) * κ (u (Fin.last m)) {y} := by
  rw [Fin.prod_univ_castSucc]; congr 1
  · exact Finset.prod_congr rfl fun j _ ↦ by
      rw [Fin.succ_castSucc, snocVec_castSucc, snocVec_castSucc]
  · rw [snocVec_castSucc, Fin.succ_last m, snocVec_last]
private theorem markovTailWeight_succ {N : ℕ} (κ : Kernel (Fin N) (Fin N)) (m : ℕ)
    (Q : (Fin (m + 2) → Fin N) → Prop) : markovTailWeight κ (m + 1) Q =
      ∑ u : Fin (m + 1) → Fin N, (∏ j : Fin m, κ (u j.castSucc) {u j.succ}) *
        ∑ y : Fin N, Set.indicator {y | Q (snocVec u y)} (fun y ↦ κ (u (Fin.last m)) {y}) y := by
  classical
  rw [markovTailWeight, ← Equiv.sum_comp (snocEquiv N m), Fintype.sum_prod_type]
  dsimp only [snocEquiv, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]; rw [prod_snocVec]; split_ifs <;> simp
private theorem markovTailWeight_eq_one {N : ℕ} (κ : Kernel (Fin N) (Fin N)) [IsMarkovKernel κ]
    (xhat : Fin N) (m : ℕ) : markovTailWeight κ m (fun v ↦ v 0 = xhat) = 1 := by
  classical
  induction m with
  | zero => rw [markovTailWeight, sum_fin_one_eq_single xhat _ (fun u hu ↦ by simp [hu])]; simp
  | succ m ih =>
    rw [markovTailWeight_succ]
    simp_rw [show ∀ u : Fin (m + 1) → Fin N, (∑ y : Fin N, Set.indicator
        {y | snocVec u y 0 = xhat} (fun y ↦ κ (u (Fin.last m)) {y}) y) =
        if u 0 = xhat then 1 else 0 from fun u ↦ by
      simp only [snocVec_zero, Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases hu : u 0 = xhat <;> simp [hu]]
    simpa [markovTailWeight, Set.indicator_apply] using ih
private theorem markovTailWeight_hit {N : ℕ} [NeZero N] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (xhat : Fin N) (m : ℕ) :
    markovTailWeight (sourceKernel N p r hp hr hpr) m
      (fun v ↦ v 0 = xhat ∧ v (Fin.last m) = xhat) = ENNReal.ofReal (beliefSeq p r m) := by
  classical
  let κ := sourceKernel N p r hp hr hpr; induction m with
  | zero => rw [markovTailWeight, sum_fin_one_eq_single xhat _ (fun u hu ↦ by simp [hu])]; simp
  | succ m ih =>
    have hb := beliefSeq_bounds_of_sum hp hr hpr m; rw [markovTailWeight_succ]
    have hinner : ∀ u : Fin (m + 1) → Fin N, (∑ y : Fin N, Set.indicator
        {y | snocVec u y 0 = xhat ∧ snocVec u y (Fin.last (m + 1)) = xhat}
        (fun y ↦ κ (u (Fin.last m)) {y}) y) =
        if u 0 = xhat then κ (u (Fin.last m)) {xhat} else 0 := fun u ↦ by
      simp only [snocVec_zero, snocVec_last, Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases hu : u 0 = xhat
      · simp only [hu, true_and]; rw [Finset.sum_eq_single xhat]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hu, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun u _ ↦ congrArg _ (hinner u)]
    have h2 : markovTailWeight κ m (fun u ↦ u 0 = xhat ∧ u (Fin.last m) ≠ xhat) =
        ENNReal.ofReal (1 - beliefSeq p r m) := by
      have hadd : markovTailWeight κ m (fun u ↦ u 0 = xhat ∧ u (Fin.last m) = xhat) +
          markovTailWeight κ m (fun u ↦ u 0 = xhat ∧ u (Fin.last m) ≠ xhat) = 1 := by
        rw [markovTailWeight, markovTailWeight, ← Finset.sum_add_distrib,
          ← markovTailWeight_eq_one κ xhat m, markovTailWeight]
        refine Finset.sum_congr rfl fun u _ ↦ ?_; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        by_cases hu0 : u 0 = xhat <;> by_cases hul : u (Fin.last m) = xhat <;> simp [hu0, hul]
      rw [add_comm, ih, ← ENNReal.ofReal_one] at hadd
      rw [ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top hadd, ← ENNReal.ofReal_sub 1 hb.1]
    rw [show (∑ u : Fin (m + 1) → Fin N, (∏ j : Fin m, κ (u j.castSucc) {u j.succ}) *
          (if u 0 = xhat then κ (u (Fin.last m)) {xhat} else 0)) =
        ENNReal.ofReal (beliefSeq p r m) * ENNReal.ofReal p +
          ENNReal.ofReal (1 - beliefSeq p r m) * ENNReal.ofReal r by
        rw [← ih, ← h2, ← sum_mul_ite_const, ← sum_mul_ite_const, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_; dsimp only [κ]
        by_cases hu0 : u 0 = xhat <;> by_cases hul : u (Fin.last m) = xhat <;>
          simp [hu0, hul, Ne.symm], beliefSeq_succ, ← ENNReal.ofReal_mul hb.1,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hb.2),
      ← ENNReal.ofReal_add (mul_nonneg hb.1 hp) (mul_nonneg (sub_nonneg.mpr hb.2) hr)]; ring_nf
private def hitAvoidPred {N : ℕ} (xhat : Fin N) (q k : ℕ) (v : Fin (q + k + 1) → Fin N) : Prop :=
  v 0 = xhat ∧ v ⟨q, Nat.lt_succ_of_le (Nat.le_add_right q k)⟩ = xhat ∧
    ∀ j : Fin k, v ⟨q + k - j.1, by omega⟩ ≠ xhat
private theorem hitAvoidPred_one {N : ℕ} (xhat : Fin N) (q : ℕ) (u : Fin (q + 1) → Fin N)
    (y : Fin N) : hitAvoidPred xhat q 1 (snocVec u y) ↔ (u 0 = xhat ∧ u (Fin.last q) = xhat) ∧
      y ≠ xhat := by
  simp only [hitAvoidPred, snocVec_zero, Fin.forall_fin_one, Fin.val_zero, Nat.sub_zero]
  rw [snocVec_val_castSucc u y (Fin.last q) (by simp), snocVec_val_last u y (by simp)]; tauto
private theorem hitAvoidPred_succ {N : ℕ} (xhat : Fin N) (q k : ℕ) (u : Fin (q + k + 1) → Fin N)
    (y : Fin N) : hitAvoidPred xhat q (k + 1) (snocVec u y) ↔ hitAvoidPred xhat q k u ∧
      y ≠ xhat := by
  rw [hitAvoidPred, hitAvoidPred, snocVec_zero, snocVec_val_castSucc u y
    ⟨q, Nat.lt_succ_of_le (Nat.le_add_right q k)⟩ rfl]
  refine ⟨fun ⟨h0, hq, hj⟩ ↦ ⟨⟨h0, hq, fun j ↦ ?_⟩, ?_⟩, fun ⟨⟨h0, hq, hj⟩, hy⟩ ↦
    ⟨h0, hq, fun j ↦ ?_⟩⟩
  · have hj' := hj j.succ; rwa [snocVec_val_castSucc u y ⟨q + k - j.1, by omega⟩
      (by simp; omega)] at hj'
  · have hj0 := hj 0; rwa [snocVec_val_last u y (by simp; omega)] at hj0
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rwa [snocVec_val_last u y (by simp; omega)]
    · rw [snocVec_val_castSucc u y ⟨q + k - j'.1, by omega⟩ (by simp; omega)]; exact hj j'
private theorem markovTailWeight_hit_avoid {N : ℕ} [NeZero N] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (xhat : Fin N) (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    markovTailWeight (sourceKernel N p r hp hr hpr) m
      (fun v ↦ v 0 = xhat ∧ v ⟨m - k, Nat.lt_succ_of_le (Nat.sub_le m k)⟩ = xhat ∧
        ∀ j : Fin k, v ⟨m - j.1, by omega⟩ ≠ xhat) =
      ENNReal.ofReal (beliefSeq p r (m - k) * (1 - p) * (1 - r) ^ (k - 1)) := by
  classical
  let κ := sourceKernel N p r hp hr hpr; obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hkm
  simp_rw [Nat.add_sub_cancel q k]; change markovTailWeight κ (q + k) (hitAvoidPred xhat q k) = _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk1); induction n with
  | zero =>
    rw [markovTailWeight_succ]; simp only [Nat.sub_self, pow_zero, mul_one]
    have hinner : ∀ u : Fin (q + 1) → Fin N, (∑ y : Fin N, Set.indicator
        {y | hitAvoidPred xhat q 1 (snocVec u y)} (fun y ↦ κ (u (Fin.last q)) {y}) y) =
        if u 0 = xhat ∧ u (Fin.last q) = xhat then ENNReal.ofReal (1 - p) else 0 := fun u ↦ by
      by_cases hu : u 0 = xhat ∧ u (Fin.last q) = xhat
      · simp only [hu, and_self, ↓reduceIte]; rw [sum_indicator_ne κ _ xhat _
          (fun y ↦ by simp [hitAvoidPred_one, hu]), sourceKernel_apply_compl_singleton,
          ite_eq_left rfl]
      · simp only [hu, ↓reduceIte]; exact Finset.sum_eq_zero fun y _ ↦
          Set.indicator_of_notMem (by simp [hitAvoidPred_one, hu]) _
    simp_rw [hinner, sum_mul_ite_const]; rw [markovTailWeight_hit p r hp hr hpr xhat q,
      ← ENNReal.ofReal_mul (beliefSeq_bounds_of_sum hp hr hpr q).1]
  | succ n ihn =>
    change markovTailWeight κ ((q + (n + 1)) + 1) (hitAvoidPred xhat q ((n + 1) + 1)) = _
    rw [markovTailWeight_succ]
    have hinner : ∀ u : Fin (q + (n + 1) + 1) → Fin N, (∑ y : Fin N, Set.indicator
        {y | hitAvoidPred xhat q ((n + 1) + 1) (snocVec u y)}
        (fun y ↦ κ (u (Fin.last (q + (n + 1)))) {y}) y) =
        if hitAvoidPred xhat q (n + 1) u then ENNReal.ofReal (1 - r) else 0 := fun u ↦ by
      by_cases hu : hitAvoidPred xhat q (n + 1) u
      · simp only [hu, ↓reduceIte]
        have hne : u (Fin.last (q + (n + 1))) ≠ xhat := by
          have hj0 := hu.2.2 0; rwa [show (⟨q + (n + 1) - (0 : Fin (n + 1)).1, by omega⟩ :
            Fin (q + (n + 1) + 1)) = Fin.last (q + (n + 1)) from Fin.ext (by simp)] at hj0
        rw [sum_indicator_ne κ _ xhat _ (fun y ↦ by simp [hitAvoidPred_succ, hu]),
          sourceKernel_apply_compl_singleton, ite_eq_right hne]
      · simp only [hu, ↓reduceIte]; exact Finset.sum_eq_zero fun y _ ↦
          Set.indicator_of_notMem (by simp [hitAvoidPred_succ, hu]) _
    simp_rw [hinner, sum_mul_ite_const]
    have hnn : 0 ≤ beliefSeq p r q * (1 - p) * (1 - r) ^ n := (by
      rw [mul_assoc]; exact mul_nonneg (beliefSeq_bounds_of_sum hp hr hpr q).1
        (one_sub_p_mul_pow_nonneg hp hr hpr n))
    rw [ihn (Nat.succ_pos n) (Nat.le_add_left _ _),
      Nat.add_sub_cancel n 1, Nat.add_sub_cancel (n + 1) 1, ← ENNReal.ofReal_mul hnn]; ring_nf
private theorem markovChainLaw_prefix_set {N : ℕ} (μ₀ : Measure (Fin N))
    (κ : Kernel (Fin N) (Fin N)) [IsMarkovKernel κ] (n : ℕ) (P : (Fin (n + 1) → Fin N) → Prop) :
    TauCeti.Probability.markovChainLaw μ₀ κ {X | P (fun i : Fin (n + 1) ↦ X i.1)} =
      ∑ w : Fin (n + 1) → Fin N, Set.indicator {w | P w}
        (fun w ↦ μ₀ {w 0} * ∏ i : Fin n, κ (w i.castSucc) {w i.succ}) w := by
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter]
  rw [show {X : ℕ → Fin N | P (fun i : Fin (n + 1) ↦ X i.1)} =
      (fun (X : ℕ → Fin N) (i : Fin (n + 1)) ↦ X i.1) ⁻¹'
        (Finset.univ.filter P : Set (Fin (n + 1) → Fin N)) by ext X; simp,
    ← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
      (Finset.measurableSet _),
    show (Finset.univ.filter P : Set (Fin (n + 1) → Fin N)) =
      ⋃ w ∈ Finset.univ.filter P, ({w} : Set (Fin (n + 1) → Fin N)) by ext w; simp,
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun w _ ↦ measurableSet_singleton w)]
  exact Finset.sum_congr rfl fun w _ ↦
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton μ₀ κ n w
private theorem markovChainLaw_prefix_tail_weighted {N : ℕ} (μ₀ : Measure (Fin N))
    (κ : Kernel (Fin N) (Fin N)) [IsMarkovKernel κ] (g : ℕ) (xhat : Fin N)
    (P_pre : (Fin (g + 1) → Fin N) → Prop) (hP : ∀ u, P_pre u → u (Fin.last g) = xhat) :
    ∀ (m : ℕ) (Q : (Fin (m + 1) → Fin N) → Prop) (_hQ : ∀ v, Q v → v 0 = xhat)
      (f : Fin N → ℝ≥0∞), (∑ w : Fin (g + m + 1) → Fin N, Set.indicator
        {w | P_pre (fun i ↦ w ⟨i.1, by omega⟩) ∧ Q (fun j ↦ w ⟨g + j.1, by omega⟩)}
        (fun w ↦ μ₀ {w 0} * (∏ i : Fin (g + m), κ (w i.castSucc) {w i.succ}) *
          f (w (Fin.last (g + m)))) w) =
      TauCeti.Probability.markovChainLaw μ₀ κ {X | P_pre (fun i : Fin (g + 1) ↦ X i.1)} *
        (∑ v : Fin (m + 1) → Fin N, Set.indicator {v | Q v}
          (fun v ↦ (∏ j : Fin m, κ (v j.castSucc) {v j.succ}) * f (v (Fin.last m))) v) := by
  classical
  intro m; induction m with
  | zero =>
    intro Q hQ f
    have hL : (∑ w : Fin (g + 0 + 1) → Fin N, Set.indicator
        {w | P_pre (fun i ↦ w ⟨i.1, by omega⟩) ∧ Q (fun j ↦ w ⟨g + j.1, by omega⟩)}
        (fun w ↦ μ₀ {w 0} * (∏ i : Fin (g + 0), κ (w i.castSucc) {w i.succ}) *
          f (w (Fin.last (g + 0)))) w) = ∑ w : Fin (g + 1) → Fin N,
        if P_pre w ∧ Q (fun _ ↦ xhat) then
          (μ₀ {w 0} * ∏ i : Fin g, κ (w i.castSucc) {w i.succ}) * f xhat else 0 :=
      Finset.sum_congr rfl fun w _ ↦ by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        change (if P_pre w ∧ Q (fun j : Fin 1 ↦ w ⟨g + j.1, by omega⟩) then _ else 0) = _
        by_cases hPw : P_pre w
        · have hwg : w (Fin.last (g + 0)) = xhat := hP w hPw
          rw [show (fun j : Fin 1 ↦ w ⟨g + j.1, by omega⟩) = fun _ ↦ xhat from
            funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; exact hwg, hwg]; rfl
        · simp [hPw]
    have hR : (∑ v : Fin 1 → Fin N, Set.indicator {v | Q v} (fun v ↦
        (∏ j : Fin 0, κ (v j.castSucc) {v j.succ}) * f (v (Fin.last 0))) v) =
        if Q (fun _ ↦ xhat) then f xhat else 0 := by
      rw [sum_fin_one_eq_single xhat _ (fun v hv ↦ Set.indicator_of_notMem (fun hQv ↦
        hv (hQ v hQv)) _)]; simp [Set.indicator_apply]
    rw [hL, hR]; by_cases hQx : Q (fun _ ↦ xhat)
    · simp only [hQx, and_true, ↓reduceIte]; simp_rw [show ∀ w : Fin (g + 1) → Fin N,
        (if P_pre w then (μ₀ {w 0} * ∏ i : Fin g, κ (w i.castSucc) {w i.succ}) * f xhat else 0) =
        (if P_pre w then μ₀ {w 0} * ∏ i : Fin g, κ (w i.castSucc) {w i.succ} else 0) * f xhat
        from fun w ↦ by split_ifs <;> simp, ← Finset.sum_mul,
        markovChainLaw_prefix_set μ₀ κ g P_pre, Set.indicator_apply, Set.mem_ofPred_eq]
    · simp [hQx]
  | succ m ih =>
    intro Q hQ f; erw [← Equiv.sum_comp (snocEquiv N (g + m)), Fintype.sum_prod_type]
    dsimp only [snocEquiv, Equiv.coe_fn_mk]; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_comm]
    have hstep : ∀ y : Fin N, (∑ u : Fin (g + m + 1) → Fin N, if P_pre (fun i ↦
        snocVec u y ⟨i.1, by omega⟩) ∧ Q (fun j ↦ snocVec u y ⟨g + j.1, by omega⟩) then
        μ₀ {snocVec u y 0} * (∏ i : Fin (g + m + 1),
          κ (snocVec u y i.castSucc) {snocVec u y i.succ}) *
          f (snocVec u y (Fin.last (g + m + 1))) else 0) =
        TauCeti.Probability.markovChainLaw μ₀ κ {X | P_pre (fun i : Fin (g + 1) ↦ X i.1)} *
          ∑ v : Fin (m + 1) → Fin N, if Q (snocVec v y) then
            (∏ j : Fin m, κ (v j.castSucc) {v j.succ}) * (κ (v (Fin.last m)) {y} * f y) else 0 :=
      fun y ↦ by
        have h_ih := ih (fun v ↦ Q (snocVec v y)) (fun v hv ↦ by simpa using hQ (snocVec v y) hv)
          (fun z ↦ κ z {y} * f y)
        simp only [Set.indicator_apply, Set.mem_ofPred_eq] at h_ih; rw [← h_ih]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [show (fun i : Fin (g + 1) ↦ snocVec u y ⟨i.1, by omega⟩) =
            fun i : Fin (g + 1) ↦ u ⟨i.1, by omega⟩ from
            funext fun i ↦ snocVec_val_castSucc u y ⟨i.1, by omega⟩ rfl,
          show (fun j : Fin (m + 2) ↦ snocVec u y ⟨g + j.1, by omega⟩) =
            snocVec (fun j : Fin (m + 1) ↦ u ⟨g + j.1, by omega⟩) y from funext fun j ↦
            Fin.lastCases (by rw [snocVec_last, snocVec_val_last u y (by simp; omega)])
              (fun j' ↦ by rw [snocVec_castSucc, snocVec_val_castSucc u y ⟨g + j'.1, by omega⟩
                (by simp)]) j, snocVec_zero, prod_snocVec, snocVec_last]; split_ifs <;> [ring; rfl]
    erw [Finset.sum_congr rfl fun y _ ↦ hstep y]; rw [← Finset.mul_sum]; congr 1
    have hR_sum : (∑ v : Fin (m + 2) → Fin N, Set.indicator {v | Q v}
        (fun v ↦ (∏ j : Fin (m + 1), κ (v j.castSucc) {v j.succ}) * f (v (Fin.last (m + 1)))) v) =
        ∑ v : Fin (m + 1) → Fin N, ∑ y : Fin N, if Q (snocVec v y) then
          (∏ j : Fin m, κ (v j.castSucc) {v j.succ}) * (κ (v (Fin.last m)) {y} * f y) else 0 := by
      rw [← Equiv.sum_comp (snocEquiv N m), Fintype.sum_prod_type]
      dsimp only [snocEquiv, Equiv.coe_fn_mk]; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [prod_snocVec, snocVec_last]; split_ifs <;> simp [mul_assoc]
    rw [Finset.sum_comm]; exact hR_sum.symm
private theorem markovChainLaw_prefix_tail_factor {N : ℕ} (μ₀ : Measure (Fin N))
    (κ : Kernel (Fin N) (Fin N)) [IsMarkovKernel κ] {g t : ℕ} (_hgt : g ≤ t) (xhat : Fin N)
    (P_pre : (Fin (g + 1) → Fin N) → Prop) (hP : ∀ u, P_pre u → u (Fin.last g) = xhat)
    (Q : (Fin (t - g + 1) → Fin N) → Prop) (hQ : ∀ v, Q v → v 0 = xhat) :
    TauCeti.Probability.markovChainLaw μ₀ κ ({X | P_pre (fun i : Fin (g + 1) ↦ X i.1)} ∩
        {X | Q (fun j : Fin (t - g + 1) ↦ X (g + j.1))}) =
      TauCeti.Probability.markovChainLaw μ₀ κ {X | P_pre (fun i : Fin (g + 1) ↦ X i.1)} *
        markovTailWeight κ (t - g) Q := by
  let PQ : (Fin (g + (t - g) + 1) → Fin N) → Prop :=
    fun w ↦ P_pre (fun i ↦ w ⟨i.1, by omega⟩) ∧ Q (fun j ↦ w ⟨g + j.1, by omega⟩)
  rw [show ({X : ℕ → Fin N | P_pre (fun i : Fin (g + 1) ↦ X i.1)} ∩
      {X : ℕ → Fin N | Q (fun j : Fin (t - g + 1) ↦ X (g + j.1))}) =
      {X : ℕ → Fin N | PQ (fun i : Fin (g + (t - g) + 1) ↦ X i.1)} from rfl,
    markovChainLaw_prefix_set μ₀ κ (g + (t - g))]
  simpa [markovTailWeight, PQ] using markovChainLaw_prefix_tail_weighted μ₀ κ g xhat P_pre hP
    (t - g) Q hQ (fun _ ↦ 1)
private def histLastRec {N : ℕ} (t : ℕ) (h : Fin (t + 1) → Option (Fin N)) : ℕ :=
  (Finset.univ : Finset (Fin (t + 1))).sup (fun i ↦ if (h i).isSome then i.1 else 0)
private theorem histLastRec_le {N : ℕ} (t : ℕ) (h : Fin (t + 1) → Option (Fin N)) :
    histLastRec t h ≤ t :=
  Finset.sup_le fun i _ ↦ by split_ifs; exacts [Nat.lt_succ_iff.mp i.2, Nat.zero_le t]
private theorem histLastRec_eq_lastReceptionTime {N : ℕ} (φ : CausalPolicy N)
    (X : ℕ → Fin N) (c : ℕ → Bool) (t : ℕ) :
    histLastRec t (obsHistory φ X c (t + 1)) = lastReceptionTime φ X c t := by
  induction t with
  | zero =>
    rw [histLastRec, lastReceptionTime_zero,
      (Finset.univ_unique : (Finset.univ : Finset (Fin 1)) = {0}), Finset.sup_singleton]; simp
  | succ t ih =>
    rw [histLastRec, Fin.univ_succ, Finset.sup_cons]
    simp only [Fin.val_zero, Finset.sup_map, Function.comp_def, lastReceptionTime_succ]
    change max (if (obsOutcome φ X c 0).isSome then 0 else 0) (Finset.univ.sup fun x : Fin (t + 1) ↦
      if (obsOutcome φ X c x.succ.1).isSome then x.succ.1 else 0) = _
    simp only [ite_self, Nat.zero_max]; split_ifs with hact
    · refine le_antisymm (Finset.sup_le fun i _ ↦ by split_ifs <;> omega) ?_
      have hle := Finset.le_sup (f := fun i : Fin (t + 1) ↦
        if (obsOutcome φ X c i.succ.1).isSome then i.succ.1 else 0) (Finset.mem_univ (Fin.last t))
      rwa [ite_eq_left (by simp [obsOutcome_succ, hact] :
        (obsOutcome φ X c (Fin.last t).succ.1).isSome = true)] at hle
    · rw [← ih, histLastRec]; refine le_antisymm (Finset.sup_le fun i _ ↦ ?_)
        (Finset.sup_le fun j _ ↦ ?_)
      · refine Fin.lastCases (by simp [obsOutcome_succ, hact]) (fun j ↦ ?_) i
        simpa [obsHistory_apply] using Finset.le_sup (f := fun k : Fin (t + 1) ↦
          if (obsHistory φ X c (t + 1) k).isSome then k.1 else 0) (Finset.mem_univ j.succ)
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simp
        · exact Finset.le_sup (f := fun k : Fin (t + 1) ↦
            if (obsOutcome φ X c k.succ.1).isSome then k.succ.1 else 0)
            (Finset.mem_univ j'.castSucc)
private theorem eq_of_obsOutcome_eq_some {N : ℕ} (φ : CausalPolicy N)
    (X : ℕ → Fin N) (c : ℕ → Bool) {s : ℕ} {y : Fin N}
    (hs : obsOutcome φ X c s = some y) : X s = y := by
  cases s with
  | zero => simpa using hs
  | succ m => rw [obsOutcome_succ] at hs; split_ifs at hs; exact Option.some.inj hs
private theorem obsHistory_factor_props {N : ℕ} (φ : CausalPolicy N) (t : ℕ)
    (h : Fin (t + 1) → Option (Fin N)) (g : ℕ) (hg : g = histLastRec t h)
    (hne : ∃ ω : SourceChannelSpace N,
      obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) = h) :
    g ≤ t ∧ ∃ (xhat : Fin N) (P_pre : (Fin (g + 1) → Fin N) → Prop) (E_c : Set (ℕ → Bool)),
      MeasurableSet E_c ∧ (∀ u, P_pre u → u (Fin.last g) = xhat) ∧
      (∀ ω : SourceChannelSpace N, obsHistory φ (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) (t + 1) = h ↔
          P_pre (fun i : Fin (g + 1) ↦ ω.1 i.1) ∧ ω.2 ∈ E_c) ∧
      (∀ ω : SourceChannelSpace N, obsHistory φ (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) (t + 1) = h →
          lastReceptionTime φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t = g ∧
          monitorEstimate φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t = xhat ∧
          ω.1 g = xhat) := by
  subst hg; obtain ⟨ω₀, hω₀⟩ := hne; have hg_le := histLastRec_le t h
  let xhat := ω₀.1 (histLastRec t h)
  have hhg : h ⟨histLastRec t h, Nat.lt_succ_of_le hg_le⟩ = some xhat := by
    simp [xhat, obsHistory_apply, ← hω₀, histLastRec_eq_lastReceptionTime,
      obsOutcome_lastReceptionTime]
  have hh0 : h ⟨0, Nat.zero_lt_succ t⟩ = some (ω₀.1 0) := by
    simpa [obsHistory_apply, obsOutcome_zero] using (congrFun hω₀ ⟨0, Nat.zero_lt_succ t⟩).symm
  let P_pre : (Fin (histLastRec t h + 1) → Fin N) → Prop := fun u ↦
    ∀ i, match h ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hg_le)⟩ with
      | some y => u i = y | none => True
  let d_step : Fin t → Bool := fun s ↦
    φ.act (s.1 + 1) fun j ↦ h ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ s.2)⟩
  let E_c : Set (ℕ → Bool) := {c | ∀ s : Fin t, match h s.succ with
    | some _ => d_step s = true ∧ c (s.1 + 1) = true
    | none => d_step s = true → c (s.1 + 1) = false}
  have hEc_meas : MeasurableSet E_c := by
    rw [show E_c = ⋂ s : Fin t, (fun c : ℕ → Bool ↦ c (s.1 + 1)) ⁻¹' {b : Bool | match h s.succ
      with | some _ => d_step s = true ∧ b = true | none => d_step s = true → b = false} by
      ext c; simp [E_c]]
    exact MeasurableSet.iInter fun s ↦
      (measurable_pi_apply (s.1 + 1)) (Set.to_countable _).measurableSet
  refine ⟨hg_le, xhat, P_pre, E_c, hEc_meas, fun u hu ↦ by
      have hug := hu (Fin.last (histLastRec t h))
      rwa [show (⟨(Fin.last (histLastRec t h)).1, Nat.lt_of_lt_of_le
        (Fin.last (histLastRec t h)).2 (Nat.succ_le_succ hg_le)⟩ : Fin (t + 1)) =
        ⟨histLastRec t h, Nat.lt_succ_of_le hg_le⟩ from rfl, hhg] at hug,
    fun ω ↦ ⟨fun hω ↦ ⟨fun i ↦ ?_, fun s ↦ ?_⟩, fun ⟨hpre, hc⟩ ↦ ?_⟩, fun ω hω ↦ ?_⟩
  · have hi := congrFun hω ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hg_le)⟩
    simp only [obsHistory_apply] at hi
    cases hcase : h ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hg_le)⟩ with
    | none => trivial | some y => rw [hcase] at hi; exact eq_of_obsOutcome_eq_some φ _ _ hi
  · have hs := congrFun hω s.succ; simp only [obsHistory_apply, Fin.val_succ, obsOutcome_succ] at hs
    rw [show obsHistory φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (s.1 + 1) =
        fun j ↦ h ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ s.2)⟩ from
      funext fun j ↦ congrFun hω ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ s.2)⟩] at hs
    change (if d_step s && ω.2 (s.1 + 1) then some (ω.1 (s.1 + 1)) else none) = h s.succ at hs
    cases hcase : h s.succ with
    | some y => rw [hcase] at hs; split_ifs at hs with hcond; simpa using hcond
    | none =>
      rw [hcase] at hs; intro hd; by_contra hc; simp [hd, Bool.eq_true_of_not_eq_false hc] at hs
  · refine (fun k ↦ ?_ : ∀ k (hk : k ≤ t), obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (k + 1) = fun i : Fin (k + 1) ↦ h ⟨i.1, Nat.lt_succ_of_le
        (Nat.le_trans (Nat.lt_succ_iff.mp i.2) hk)⟩) t le_rfl
    induction k with
    | zero =>
      intro _; funext i; rw [Fin.fin_one_eq_zero i]
      have hu0 := hpre ⟨0, Nat.zero_lt_succ (histLastRec t h)⟩
      rw [show (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt (Nat.zero_lt_succ _))
        (Nat.succ_le_succ hg_le)⟩ : Fin (t + 1)) = ⟨0, Nat.zero_lt_succ t⟩ from rfl, hh0] at hu0
      dsimp only at hu0; simpa [obsOutcome_zero, hu0] using hh0.symm
    | succ k ih =>
      intro hk; specialize ih (Nat.le_of_succ_le hk); funext i
      refine Fin.lastCases ?_ (fun j ↦ congrFun ih j) i
      simp only [obsHistory_apply, Fin.val_last, obsOutcome_succ]; rw [ih]
      let s : Fin t := ⟨k, Nat.lt_of_succ_le hk⟩; have hcs := hc s
      change (if d_step s && ω.2 (s.1 + 1) then some (ω.1 (s.1 + 1)) else none) = h s.succ
      cases hcase : h s.succ with
      | none => rw [hcase] at hcs; by_cases hd : d_step s = true <;> simp [hd, hcs]
      | some y =>
        rw [hcase] at hcs
        have hle_g : k + 1 ≤ histLastRec t h := by
          simpa [histLastRec, hcase] using Finset.le_sup (f := fun idx : Fin (t + 1) ↦
            if (h idx).isSome then idx.1 else 0) (Finset.mem_univ s.succ)
        have hug := hpre ⟨k + 1, Nat.lt_succ_of_le hle_g⟩
        rw [show (⟨k + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hle_g)
          (Nat.succ_le_succ hg_le)⟩ : Fin (t + 1)) = s.succ from rfl, hcase] at hug
        dsimp only [s] at hcs hug ⊢; simp [hcs, hug]
  · have hgω : lastReceptionTime φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t =
        histLastRec t h := by rw [← hω, histLastRec_eq_lastReceptionTime]
    have hxg : ω.1 (histLastRec t h) = xhat := eq_of_obsOutcome_eq_some φ _ _
      (hhg ▸ congrFun hω ⟨histLastRec t h, Nat.lt_succ_of_le hg_le⟩)
    exact ⟨hgω, (hgω ▸ hxg : ω.1 (lastReceptionTime φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t) = xhat), hxg⟩
section
variable {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀]
  (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hpr : p + (N - 1 : ℝ) * r = 1)
  (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (φ : CausalPolicy N)
private theorem obsHistory_cond_tail (t : ℕ) (h : Fin (t + 1) → Option (Fin N)) (g : ℕ)
    (hg : g = histLastRec t h) {C_set : Set (SourceChannelSpace N)} {E_chan : Set (ℕ → Bool)}
    (hEc : MeasurableSet E_chan) (hC_eq : C_set = {ω | ω.2 ∈ E_chan}) {t' : ℕ} (ht' : t ≤ t')
    (hc : jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ ({ω | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h} ∩ C_set) ≠ 0) :
    g ≤ t' ∧ ∃ xhat : Fin N, (∀ ω : SourceChannelSpace N, obsHistory φ (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) (t + 1) = h →
        lastReceptionTime φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t = g ∧
        monitorEstimate φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t = xhat ∧
        ω.1 g = xhat) ∧
      ∀ (E : Set (SourceChannelSpace N)) (Q : (Fin (t' - g + 1) → Fin N) → Prop),
        (∀ v, Q v → v 0 = xhat) → (∀ ω : SourceChannelSpace N,
          obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) = h →
          ω ∈ C_set → (ω ∈ E ↔ Q (fun j : Fin (t' - g + 1) ↦ ω.1 (g + j.1)))) →
        (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)[E | {ω | obsHistory φ
          (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) = h} ∩ C_set] =
          markovTailWeight (sourceKernel N p r hp hr hpr) (t' - g) Q := by
  subst hC_eq; let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
  let H_set : Set (SourceChannelSpace N) :=
    {ω | obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) = h}
  obtain ⟨hg_le, xhat, P_pre, E_c, hEc0, hP, hiff, hval⟩ := obsHistory_factor_props φ t h g hg
    (by by_contra hnone; push Not at hnone; exact hc (by
      change μ (H_set ∩ {ω | ω.2 ∈ E_chan}) = 0
      rw [show H_set = ∅ from Set.eq_empty_iff_forall_notMem.mpr hnone,
        Set.empty_inter, measure_empty]))
  refine ⟨hg_le.trans ht', xhat, hval, fun E Q hQ hinter_eq ↦ ?_⟩
  let A_X : Set (ℕ → Fin N) := {X | P_pre (fun i : Fin (g + 1) ↦ X i.1)}
  let B_X : Set (ℕ → Fin N) := {X | Q (fun j : Fin (t' - g + 1) ↦ X (g + j.1))}
  have hAX : MeasurableSet A_X := by
    classical
    exact (show A_X = (fun (X : ℕ → Fin N) (i : Fin (g + 1)) ↦ X i.1) ⁻¹'
      (Finset.univ.filter P_pre : Set (Fin (g + 1) → Fin N)) by ext X; simp [A_X]) ▸
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (Finset.measurableSet _)
  have hprod : H_set ∩ {ω | ω.2 ∈ E_chan} = A_X ×ˢ (E_c ∩ E_chan) := Set.ext fun ⟨X, c⟩ ↦ by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, H_set, A_X, hiff (X, c),
      and_assoc]
  change μ[E | H_set ∩ {ω | ω.2 ∈ E_chan}] = _
  rw [cond_apply (hprod ▸ hAX.prod (hEc0.inter hEc)), show (H_set ∩ {ω | ω.2 ∈ E_chan}) ∩ E =
      (H_set ∩ {ω | ω.2 ∈ E_chan}) ∩ {ω | Q (fun j : Fin (t' - g + 1) ↦ ω.1 (g + j.1))} from
    Set.ext fun ω ↦ by simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, H_set]; exact
      ⟨fun ⟨⟨hω, hcω⟩, hE⟩ ↦ ⟨⟨hω, hcω⟩, (hinter_eq ω hω hcω).mp hE⟩,
        fun ⟨⟨hω, hcω⟩, hQω⟩ ↦ ⟨⟨hω, hcω⟩, (hinter_eq ω hω hcω).mpr hQω⟩⟩, hprod,
    show (A_X ×ˢ (E_c ∩ E_chan)) ∩ {ω : SourceChannelSpace N |
        Q (fun j : Fin (t' - g + 1) ↦ ω.1 (g + j.1))} = (A_X ∩ B_X) ×ˢ (E_c ∩ E_chan) from
      Set.ext fun ⟨X, c⟩ ↦ (by
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, A_X, B_X]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩)]
  rw [hprod] at hc; dsimp only [μ, jointMeasure] at hc ⊢; rw [Measure.prod_prod] at hc
  rw [Measure.prod_prod, Measure.prod_prod]; dsimp only [A_X, B_X] at hc ⊢
  rw [markovChainLaw_prefix_tail_factor μ₀ (sourceKernel N p r hp hr hpr) (hg_le.trans ht')
      xhat P_pre hP Q hQ, mul_assoc (TauCeti.Probability.markovChainLaw μ₀ _ _),
    mul_comm (markovTailWeight _ (t' - g) Q) (channelMeasure ρ hρ₀ hρ₁ (E_c ∩ E_chan)),
    ← mul_assoc (TauCeti.Probability.markovChainLaw μ₀ _ _), ← mul_assoc, ENNReal.inv_mul_cancel hc
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), one_mul]
private theorem obsHistory_cond_hit (t : ℕ) (h : Fin (t + 1) → Option (Fin N))
    {C_set : Set (SourceChannelSpace N)} {E_chan : Set (ℕ → Bool)} (hEc : MeasurableSet E_chan)
    (hC_eq : C_set = {ω | ω.2 ∈ E_chan}) {t' : ℕ} (ht' : t ≤ t')
    (hc : jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ ({ω | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h} ∩ C_set) ≠ 0) (E : Set (SourceChannelSpace N))
    (hE : ∀ (ω : SourceChannelSpace N) (xhat : Fin N), obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h → ω ∈ C_set →
      monitorEstimate φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t = xhat →
      (ω ∈ E ↔ ω.1 t' = xhat)) :
    let g := (Finset.univ : Finset (Fin (t + 1))).sup (fun i ↦ if (h i).isSome then i.1 else 0)
    (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)[E | {ω | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h} ∩ C_set] =
      ENNReal.ofReal (beliefSeq p r (t' - g)) := by
  intro g; obtain ⟨hg_le, xhat, hval, htail⟩ :=
    obsHistory_cond_tail μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ t h g rfl hEc hC_eq ht' hc
  exact (htail E (fun v ↦ v 0 = xhat ∧ v (Fin.last (t' - g)) = xhat) (fun _ hv ↦ hv.1)
    (fun ω hω hcω ↦ by rw [hE ω xhat hω hcω (hval ω hω).2.1]; simp only [Fin.val_zero,
      Fin.val_last, Nat.add_sub_of_le hg_le, Nat.add_zero, (hval ω hω).2.2, true_and])).trans
    (markovTailWeight_hit p r hp hr hpr xhat (t' - g))
end
section
variable (N : ℕ) [NeZero N] (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀]
  (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hpr : p + (N - 1 : ℝ) * r = 1)
  (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (φ : CausalPolicy N) (t : ℕ)
/-- Conditional probability that `X̂(t) = X(t)` given observation history equals `π_{t - g(t)}`. -/
theorem cond_monitorEstimate_eq_sourceState (h : Fin (t + 1) → Option (Fin N))
    (hc : jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ {ω | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h} ≠ 0) :
    let g := (Finset.univ : Finset (Fin (t + 1))).sup (fun i ↦ if (h i).isSome then i.1 else 0)
    (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)[{ω | monitorEstimate φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t = sourceState N t ω} | {ω | obsHistory φ
      (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) = h}] =
      ENNReal.ofReal (beliefSeq p r (t - g)) := by
  intro g; simpa using obsHistory_cond_hit μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ t h MeasurableSet.univ
    (by ext; simp : (Set.univ : Set (SourceChannelSpace N)) = {ω | ω.2 ∈ Set.univ})
    le_rfl (by simpa using hc) {ω | monitorEstimate φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t = sourceState N t ω} (fun ω xhat _ _ hm ↦ by
      change monitorEstimate φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t =
        sourceState N t ω ↔ ω.1 t = xhat; rw [hm]; exact eq_comm)
/-- **One-step belief evolution (Lemma 1).** -/
theorem belief_evolution_succ (h : Fin (t + 1) → Option (Fin N)) (cNext : Bool)
    (hc : jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ ({ω | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h} ∩ {ω | channelGood N (t + 1) ω = cNext}) ≠ 0) :
    let g := (Finset.univ : Finset (Fin (t + 1))).sup (fun i ↦ if (h i).isSome then i.1 else 0)
    let πt := beliefSeq p r (t - g)
    (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)[{ω | monitorEstimate φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = sourceState N (t + 1) ω} | {ω | obsHistory φ
      (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) = h} ∩
      {ω | channelGood N (t + 1) ω = cNext}] =
      if φ.act (t + 1) h && cNext then 1 else ENNReal.ofReal (πt * p + r * (1 - πt)) := by
  intro g πt; let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
  let H_set : Set (SourceChannelSpace N) :=
    {ω | obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) = h}
  let C_set : Set (SourceChannelSpace N) := {ω | channelGood N (t + 1) ω = cNext}
  cases hact : φ.act (t + 1) h && cNext
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hres := obsHistory_cond_hit μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ t h
      ((measurable_pi_apply (t + 1)) (measurableSet_singleton cNext)) rfl (Nat.le_succ t) hc
      {ω | monitorEstimate φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) =
        sourceState N (t + 1) ω} (fun ω xhat hω hcω hm ↦ by
        change monitorEstimate φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) =
          sourceState N (t + 1) ω ↔ ω.1 (t + 1) = xhat
        have hcω' : channelGood N (t + 1) ω = cNext := hcω
        have hm' : monitorEstimate φ (fun s ↦ ω.1 s) (fun s ↦ channelGood N s ω) t = xhat := hm
        rw [monitorEstimate_succ, hω, hcω', hact]
        simp only [Bool.false_eq_true, ↓reduceIte, sourceState_apply]; rw [hm', eq_comm])
    change μ[{ω | monitorEstimate φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω)
      (t + 1) = sourceState N (t + 1) ω} | H_set ∩ C_set] =
      ENNReal.ofReal (beliefSeq p r (t.succ - g)) at hres
    have hgt : g ≤ t := histLastRec_le t h
    rw [hres, show t.succ - g = (t - g) + 1 by rw [Nat.succ_eq_add_one, Nat.sub_add_comm hgt],
      beliefSeq_succ]; dsimp only [πt]; ring_nf
  · simp only [↓reduceIte]
    have hHC_meas : MeasurableSet (H_set ∩ C_set) := (measurableSet_obsHistory_eq φ t h).inter
      ((measurable_channelGood N (t + 1)) (measurableSet_singleton cNext))
    rw [cond_apply hHC_meas, show (H_set ∩ C_set) ∩ {ω | monitorEstimate φ
        (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) =
          sourceState N (t + 1) ω} = H_set ∩ C_set from Set.ext fun ω ↦ by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, H_set, C_set, and_iff_left_iff_imp]
      rintro ⟨hω, hcω⟩; rw [monitorEstimate_succ, hω, hcω, hact]; rfl]
    exact ENNReal.inv_mul_cancel hc (measure_ne_top μ _)
/-- When the policy remains idle at slot `t + 1` given `h`, belief evolves unconditionally. -/
theorem belief_evolution_succ_of_idle (h : Fin (t + 1) → Option (Fin N))
    (hidle : φ.act (t + 1) h = false) (hc : jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
      {ω | obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) = h} ≠ 0) :
    let g := (Finset.univ : Finset (Fin (t + 1))).sup (fun i ↦ if (h i).isSome then i.1 else 0)
    let πt := beliefSeq p r (t - g)
    (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)[{ω | monitorEstimate φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = sourceState N (t + 1) ω} | {ω | obsHistory φ
      (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) = h}] =
      ENNReal.ofReal (πt * p + r * (1 - πt)) := by
  intro g πt; have hres := obsHistory_cond_hit μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ t h MeasurableSet.univ
    (by ext; simp : (Set.univ : Set (SourceChannelSpace N)) = {ω | ω.2 ∈ Set.univ})
    (Nat.le_succ t) (by simpa using hc) {ω | monitorEstimate φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = sourceState N (t + 1) ω} (fun ω xhat hω _ hm ↦ by
      change monitorEstimate φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) =
        sourceState N (t + 1) ω ↔ ω.1 (t + 1) = xhat
      have hm' : monitorEstimate φ (fun s ↦ ω.1 s) (fun s ↦ channelGood N s ω) t = xhat := hm
      rw [monitorEstimate_succ, hω, hidle, Bool.false_and]
      simp only [Bool.false_eq_true, ↓reduceIte, sourceState_apply]; rw [hm', eq_comm])
  simp only [Set.inter_univ] at hres; have hgt : g ≤ t := histLastRec_le t h
  rw [hres, show t.succ - g = (t - g) + 1 by rw [Nat.succ_eq_add_one, Nat.sub_add_comm hgt],
    beliefSeq_succ]; dsimp only [πt]; ring_nf
/-- Conditional probability that `A(t) = 0` given observation history equals `π_{t - g(t)}`. -/
theorem cond_aoiiRV_eq_zero (h : Fin (t + 1) → Option (Fin N)) (hc : jointMeasure N μ₀ p r hp hr hpr
      ρ hρ₀ hρ₁ {ω | obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω)
      (t + 1) = h} ≠ 0) :
    let g := (Finset.univ : Finset (Fin (t + 1))).sup (fun i ↦ if (h i).isSome then i.1 else 0)
    (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)[{ω | aoiiRV φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t = 0} | {ω | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h}] = ENNReal.ofReal (beliefSeq p r (t - g)) := by
  intro g; rw [show {ω : SourceChannelSpace N | aoiiRV φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t = 0} = {ω : SourceChannelSpace N | monitorEstimate φ
      (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t = sourceState N t ω} by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, aoiiRV_eq_iff]; simp [eq_comm]]
  exact cond_monitorEstimate_eq_sourceState N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ t h hc
/-- **Conditional distribution of AoII (Lemma 2).** -/
theorem cond_aoiiRV_eq_of_pos_le (h : Fin (t + 1) → Option (Fin N))
    (hc : jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ {ω | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h} ≠ 0) (k : ℕ) (hk1 : 1 ≤ k)
    (hkle : k ≤ t - (Finset.univ : Finset (Fin (t + 1))).sup
      (fun i ↦ if (h i).isSome then i.1 else 0)) :
    let g := (Finset.univ : Finset (Fin (t + 1))).sup (fun i ↦ if (h i).isSome then i.1 else 0)
    (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)[{ω | aoiiRV φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t = k} | {ω | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h}] =
      ENNReal.ofReal (beliefSeq p r (t - g - k) * (1 - p) * (1 - r) ^ (k - 1)) := by
  intro g; obtain ⟨_, xhat, hval, htail⟩ :=
    obsHistory_cond_tail μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ t h g rfl MeasurableSet.univ
      (by ext; simp : (Set.univ : Set (SourceChannelSpace N)) = {ω | ω.2 ∈ Set.univ})
      le_rfl (by simpa using hc)
  have hres := htail {ω | aoiiRV φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t = k} (fun v ↦ v 0 = xhat ∧
      v ⟨(t - g) - k, Nat.lt_succ_of_le (Nat.sub_le (t - g) k)⟩ = xhat ∧
      ∀ j : Fin k, v ⟨(t - g) - j.1, by omega⟩ ≠ xhat) (fun _ hv ↦ hv.1) (fun ω hω _ ↦ by
    simp only [Set.mem_ofPred_eq, Fin.val_zero, Nat.add_zero, (hval ω hω).2.2, true_and]
    rw [aoiiRV_eq_iff, (hval ω hω).2.1]
    refine ⟨fun ⟨_, hxk, hmin⟩ ↦ ⟨?_, fun j ↦ ?_⟩, fun ⟨hxk, hmin⟩ ↦ ⟨by omega, ?_, fun j hj ↦ ?_⟩⟩
    · simpa [sourceState_apply, show g + (t - g - k) = t - k by omega] using hxk
    · simpa [sourceState_apply, show g + (t - g - j.1) = t - j.1 by omega] using hmin j.1 j.2
    · simpa [sourceState_apply, show g + (t - g - k) = t - k by omega] using hxk
    · simpa [sourceState_apply, show g + (t - g - j) = t - j by omega] using hmin ⟨j, hj⟩)
  simp only [Set.inter_univ] at hres
  exact hres.trans (markovTailWeight_hit_avoid p r hp hr hpr xhat (t - g) k hk1 hkle)
theorem cond_aoiiRV_eq_of_pos_lt (h : Fin (t + 1) → Option (Fin N))
    (hc : jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ {ω | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h} ≠ 0) (k : ℕ) (hk1 : 1 ≤ k)
    (hklt : k < t - (Finset.univ : Finset (Fin (t + 1))).sup
      (fun i ↦ if (h i).isSome then i.1 else 0)) :
    let g := (Finset.univ : Finset (Fin (t + 1))).sup (fun i ↦ if (h i).isSome then i.1 else 0)
    (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)[{ω | aoiiRV φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t = k} | {ω | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h}] =
      ENNReal.ofReal (beliefSeq p r (t - k - g) * (1 - p) * (1 - r) ^ (k - 1)) := by
  intro g; rw [Nat.sub_right_comm t k g]
  exact cond_aoiiRV_eq_of_pos_le N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ t h hc k hk1 (Nat.le_of_lt hklt)
theorem cond_aoiiRV_eq_sub (h : Fin (t + 1) → Option (Fin N))
    (hc : jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ {ω | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h} ≠ 0)
    (hgt : (Finset.univ : Finset (Fin (t + 1))).sup (fun i ↦ if (h i).isSome then i.1 else 0) < t) :
    let g := (Finset.univ : Finset (Fin (t + 1))).sup (fun i ↦ if (h i).isSome then i.1 else 0)
    (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)[{ω | aoiiRV φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t = t - g} | {ω | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h}] =
      ENNReal.ofReal ((1 - p) * (1 - r) ^ (t - g - 1)) := by
  intro g; have hres := cond_aoiiRV_eq_of_pos_le N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ t h hc
    (t - g) (Nat.sub_pos_of_lt hgt) le_rfl
  change _ = ENNReal.ofReal (beliefSeq p r ((t - g) - (t - g)) * (1 - p) * (1 - r) ^ (t - g - 1))
    at hres; simpa [Nat.sub_self, beliefSeq_zero, one_mul] using hres
omit [IsProbabilityMeasure μ₀] in
theorem cond_aoiiRV_eq_zero_of_lt (h : Fin (t + 1) → Option (Fin N))
    (hc : jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ {ω | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h} ≠ 0) (k : ℕ)
    (hk : t - (Finset.univ : Finset (Fin (t + 1))).sup
      (fun i ↦ if (h i).isSome then i.1 else 0) < k) :
    (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)[{ω | aoiiRV φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t = k} | {ω | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h}] = 0 := by
  let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
  let H_set : Set (SourceChannelSpace N) :=
    {ω | obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) = h}
  obtain ⟨_, _, _, _, _, _, _, hval⟩ := obsHistory_factor_props φ t h (histLastRec t h) rfl (by
    by_contra hnone; push Not at hnone; exact hc (by change μ H_set = 0; rw [show H_set = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr hnone, measure_empty]))
  rw [cond_apply (measurableSet_obsHistory_eq φ t h), show H_set ∩ {ω | aoiiRV φ (fun s ↦
      sourceState N s ω) (fun s ↦ channelGood N s ω) t = k} = ∅ from Set.ext fun ω ↦ by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      H_set]; intro hω ha
    have hle := aoiiRV_le φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t
    rw [(hval ω hω).1, ha] at hle; exact absurd hle (Nat.not_le_of_gt hk), measure_empty,
    mul_zero]
end
/-- Deterministic MAoII sequence `a_j = ∑_{k=0}^j k (1 - p) (1 - r)^{k - 1} π_{j - k}`. -/
def maoiiSeq (_N : ℕ) (p r : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1), (k : ℝ) * (1 - p) * (1 - r) ^ (k - 1) * beliefSeq p r (j - k)
@[simp] theorem maoiiSeq_zero (N : ℕ) (p r : ℝ) : maoiiSeq N p r 0 = 0 := by simp [maoiiSeq]
theorem maoiiSeq_succ (N : ℕ) (p r : ℝ) (j : ℕ) : maoiiSeq N p r (j + 1) =
    (p - r) * maoiiSeq N p r j + (1 - p) * ∑ k ∈ Finset.range (j + 1), (1 - r) ^ k := by
  rw [maoiiSeq, Finset.sum_range_succ]
  have h1 : (∑ k ∈ Finset.range (j + 1), (k : ℝ) * (1 - p) * (1 - r) ^ (k - 1) *
      beliefSeq p r (j + 1 - k)) = (p - r) * maoiiSeq N p r j + (1 - p) *
      (r * ∑ k ∈ Finset.range (j + 1), (k : ℝ) * (1 - r) ^ (k - 1)) := by
    rw [maoiiSeq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), beliefSeq_succ]; ring
  have h2 : r * (∑ k ∈ Finset.range (j + 1), (k : ℝ) * (1 - r) ^ (k - 1)) =
      (∑ k ∈ Finset.range (j + 1), (1 - r) ^ k) - ((j + 1 : ℕ) : ℝ) * (1 - r) ^ j := by
    clear h1; induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ (fun k ↦ (k : ℝ) * (1 - r) ^ (k - 1)) (j + 1), mul_add, ih,
        Finset.sum_range_succ (fun k ↦ (1 - r) ^ k) (j + 1)]
      simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ']; ring
  rw [h1, h2, Nat.add_sub_cancel j 1, Nat.sub_self, beliefSeq_zero, mul_one]; ring
section
variable (N : ℕ) [NeZero N] (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀]
  (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hpr : p + (N - 1 : ℝ) * r = 1)
  (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (φ : CausalPolicy N) (t : ℕ)
/-- Conditional expectation of `A(t)` given observation history equals
`maoiiSeq N p r (t - g(t))`. -/
theorem cond_integral_aoiiRV_eq_maoiiSeq (h : Fin (t + 1) → Option (Fin N))
    (hc : jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ {ω | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h} ≠ 0) :
    let g := (Finset.univ : Finset (Fin (t + 1))).sup (fun i ↦ if (h i).isSome then i.1 else 0)
    ∫ ω, (aoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ)
      ∂(jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)[|{ω |
        obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) = h}] =
      maoiiSeq N p r (t - g) := by
  intro g; let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
  let μc := μ[|{ω | obsHistory φ (fun s ↦ sourceState N s ω)
    (fun s ↦ channelGood N s ω) (t + 1) = h}]
  let f : SourceChannelSpace N → ℕ :=
    fun ω ↦ aoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t
  have hf_meas : Measurable f := measurable_aoiiRV φ t
  have hf_eq : ∀ ω, (f ω : ℝ) = ∑ k ∈ Finset.range (t + 1),
      ({ω | f ω = k} : Set (SourceChannelSpace N)).indicator (fun _ ↦ (k : ℝ)) ω := fun ω ↦ by
    rw [Finset.sum_eq_single (f ω)]
    · simp
    · exact fun k _ hk ↦ by simp [Ne.symm hk]
    · exact fun hm ↦ (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le (aoiiRV_le_self _ _ _ t)))).elim
  change (∫ ω, (f ω : ℝ) ∂μc) = _; simp_rw [hf_eq]
  rw [integral_finsetSum (Finset.range (t + 1)) (f := fun k : ℕ ↦ ({ω | f ω = k} :
      Set (SourceChannelSpace N)).indicator (fun _ ↦ (k : ℝ))) (fun k _ ↦
      (integrable_const (k : ℝ)).indicator (hf_meas (measurableSet_singleton k))),
    Finset.sum_congr rfl (fun k _ ↦ by
      have hmk : MeasurableSet {ω | f ω = k} := hf_meas (measurableSet_singleton k)
      rw [integral_indicator_const (k : ℝ) hmk, Measure.real_def, smul_eq_mul] : ∀ k ∈
      Finset.range (t + 1), (∫ ω, ({ω | f ω = k} : Set (SourceChannelSpace N)).indicator
        (fun _ ↦ (k : ℝ)) ω ∂μc) = (μc {ω | f ω = k}).toReal * (k : ℝ)),
    ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ (Nat.sub_le t g)),
    show (∑ k ∈ Finset.Ico (t - g + 1) (t + 1), (μc {ω | f ω = k}).toReal * (k : ℝ)) = 0 from
      Finset.sum_eq_zero fun k hk ↦ by
        have h0 := cond_aoiiRV_eq_zero_of_lt N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ t h hc k
          (Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1)
        change μc {ω | f ω = k} = 0 at h0; simp [h0], add_zero, maoiiSeq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ t - g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); cases k with
  | zero => dsimp only [g]; simp
  | succ m =>
    have hprob : μc {ω | f ω = m + 1} = ENNReal.ofReal (beliefSeq p r (t - g - (m + 1)) *
        (1 - p) * (1 - r) ^ m) := cond_aoiiRV_eq_of_pos_le N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ t h hc
      (m + 1) (Nat.succ_pos m) hkle
    dsimp only [g] at hprob ⊢
    rw [hprob, Nat.add_sub_cancel, ENNReal.toReal_ofReal (by
      rw [mul_assoc]; exact mul_nonneg (beliefSeq_bounds_of_sum hp hr hpr _).1
        (one_sub_p_mul_pow_nonneg hp hr hpr m))]; ring
/-- Expectation of `A(t)` equals the expectation of `maoiiSeq N p r (t - g(t))`. -/
theorem integral_aoiiRV_eq_maoiiSeq : ∫ ω, (aoiiRV φ (fun s ↦ sourceState N s ω)
    (fun s ↦ channelGood N s ω) t : ℝ) ∂(jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁) =
    ∫ ω, maoiiSeq N p r (t - lastReceptionTime φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t) ∂(jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁) := by
  let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
  let H : SourceChannelSpace N → (Fin (t + 1) → Option (Fin N)) := fun ω ↦
    obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1)
  let f₁ : SourceChannelSpace N → ℝ := fun ω ↦
    (aoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ)
  let f₂ : SourceChannelSpace N → ℝ := fun ω ↦ maoiiSeq N p r
    (t - lastReceptionTime φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t)
  have hf₁ : Integrable f₁ μ := Integrable.of_bound ((measurable_of_countable (fun n : ℕ ↦
      (n : ℝ))).comp (measurable_aoiiRV φ t)).aestronglyMeasurable (t : ℝ) (ae_of_all μ fun ω ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.mpr (aoiiRV_le_self _ _ _ t))
  have hf₂ : Integrable f₂ μ := Integrable.of_bound ((measurable_of_countable (fun g : ℕ ↦
      maoiiSeq N p r (t - g))).comp (measurable_lastReceptionTime φ t)).aestronglyMeasurable
    (∑ j ∈ Finset.range (t + 1), |maoiiSeq N p r (t - j)|) (ae_of_all μ fun ω ↦
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (maoiiSeq N p r (t - j)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (lastReceptionTime_le _ _ _ t))))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (t + 1) → Option (Fin N))) :
      Set (Fin (t + 1) → Option (Fin N))) (fun h ↦ {ω | H ω = h}) := fun h₁ _ h₂ _ hne ↦ by
    dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro ω h₁ h₂; exact hne (h₁.symm.trans h₂)
  rw [← setIntegral_univ (f := f₁) (μ := μ), ← setIntegral_univ (f := f₂) (μ := μ), show
      (Set.univ : Set (SourceChannelSpace N)) = ⋃ h ∈ (Finset.univ :
        Finset (Fin (t + 1) → Option (Fin N))), {ω | H ω = h} by ext ω; simp,
    integral_biUnion_finset Finset.univ (fun h _ ↦ measurableSet_obsHistory_eq φ t h) hdisj
      (fun _ _ ↦ hf₁.integrableOn), integral_biUnion_finset Finset.univ
      (fun h _ ↦ measurableSet_obsHistory_eq φ t h) hdisj (fun _ _ ↦ hf₂.integrableOn)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_; by_cases hc : μ {ω | H ω = h} = 0
  · rw [setIntegral_measure_zero _ hc, setIntegral_measure_zero _ hc]
  · have hcond_eq : ∀ (f : SourceChannelSpace N → ℝ), (∫ ω in {ω | H ω = h}, f ω ∂μ) =
        (μ {ω | H ω = h}).toReal * ∫ ω, f ω ∂(μ[|{ω | H ω = h}]) := fun f ↦ by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hc, measure_ne_top μ _⟩), one_mul]
    rw [hcond_eq f₁, hcond_eq f₂, show (∫ ω, f₁ ω ∂(μ[|{ω | H ω = h}])) = maoiiSeq N p r
      (t - (Finset.univ : Finset (Fin (t + 1))).sup (fun i ↦ if (h i).isSome then i.1 else 0)) from
      cond_integral_aoiiRV_eq_maoiiSeq N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ t h hc]
    congr 1; have _ := cond_isProbabilityMeasure hc
    rw [integral_congr_ae (by
      filter_upwards [ae_cond_mem (measurableSet_obsHistory_eq φ t h)] with ω hω
      change maoiiSeq N p r (t - lastReceptionTime φ (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) t) = maoiiSeq N p r (t - histLastRec t h)
      rw [← hω, histLastRec_eq_lastReceptionTime] :
      ∀ᵐ ω ∂(μ[|{ω | H ω = h}]), f₂ ω = maoiiSeq N p r (t - (Finset.univ :
        Finset (Fin (t + 1))).sup (fun i ↦ if (h i).isSome then i.1 else 0))),
      integral_const, probReal_univ, one_smul]
end
/-- **Closed-form MAoII sequence (Eq. 33).** -/
theorem maoiiSeq_eq (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (j : ℕ) : maoiiSeq N p r j =
      (N - 1 : ℝ) / (N * r) + (p - r) ^ (j + 1) / (N * r) - (1 - r) ^ (j + 1) / r := by
  have hN0 : (N : ℝ) ≠ 0 := (by have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith)
  have hr0 := hr.ne'; induction j with
  | zero => rw [maoiiSeq_zero, show p = 1 - (N - 1 : ℝ) * r by linarith]; field_simp; ring
  | succ j ih =>
    rw [maoiiSeq_succ, ih]
    have hgeom : r * (∑ k ∈ Finset.range (j + 1), (1 - r) ^ k) = 1 - (1 - r) ^ (j + 1) := by
      clear ih; induction j with | zero => simp | succ j ih' =>
        rw [Finset.sum_range_succ, mul_add, ih']; ring
    rw [calc (1 - p) * (∑ k ∈ Finset.range (j + 1), (1 - r) ^ k)
          = (N - 1 : ℝ) * (r * ∑ k ∈ Finset.range (j + 1), (1 - r) ^ k) := by
              rw [show 1 - p = (N - 1 : ℝ) * r by linarith]; ring
        _ = (N - 1 : ℝ) * (1 - (1 - r) ^ (j + 1)) := by rw [hgeom],
      show p = 1 - (N - 1 : ℝ) * r by linarith]; field_simp; ring
end BeliefAndAoII
/-! ### Section 4: Structural Properties of the MAoII Sequence (Appendix C) -/
section StructuralProperties
/-- One-step difference `a_{j+1} - a_j = (1 - r) ^ (j + 1) - (p - r) ^ (j + 1)`. -/
theorem maoiiSeq_succ_sub (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (j : ℕ) :
    maoiiSeq N p r (j + 1) - maoiiSeq N p r j = (1 - r) ^ (j + 1) - (p - r) ^ (j + 1) := by
  have hN0 : (N : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  have hr0 := hr.ne'; rw [maoiiSeq_eq N hN hr hpr (j + 1), maoiiSeq_eq N hN hr hpr j,
    show p = 1 - (N - 1 : ℝ) * r by linarith]; field_simp; ring
theorem maoiiSeq_nonneg (N : ℕ) [NeZero N] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (j : ℕ) : 0 ≤ maoiiSeq N p r j :=
  Finset.sum_nonneg fun k _ ↦ (by
    rw [mul_assoc (k : ℝ) (1 - p)]; exact mul_nonneg
      (mul_nonneg (Nat.cast_nonneg k) (one_sub_p_mul_pow_nonneg hp hr hpr _))
      (beliefSeq_bounds_of_sum hp hr hpr _).1)
theorem maoiiSeq_lt_limit (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| ≤ 1 - r) (j : ℕ) :
    maoiiSeq N p r j < (N - 1 : ℝ) / (N * r) := by
  rw [maoiiSeq_eq N hN hr hpr j]; have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := (by linarith); have hr0 := hr.ne'
  have hNr : 0 < (N : ℝ) * r := (by positivity)
  have h1r : 0 < (1 - r) ^ (j + 1) := pow_pos (sub_pos.mpr hr1) (j + 1)
  have hpow : (p - r) ^ (j + 1) ≤ (1 - r) ^ (j + 1) := (le_trans (le_abs_self _)
    (abs_pow (p - r) (j + 1)).le).trans (pow_le_pow_left₀ (abs_nonneg _) habs (j + 1))
  have hnum : (p - r) ^ (j + 1) < (N : ℝ) * (1 - r) ^ (j + 1) := (by nlinarith)
  linarith [div_pos (sub_pos.mpr hnum) hNr, show (N - 1 : ℝ) / (N * r) - ((N - 1 : ℝ) / (N * r) +
    (p - r) ^ (j + 1) / (N * r) - (1 - r) ^ (j + 1) / r) =
    ((N : ℝ) * (1 - r) ^ (j + 1) - (p - r) ^ (j + 1)) / ((N : ℝ) * r) by field_simp; ring]
theorem maoiiSeq_lt_inv_r (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (j : ℕ) : maoiiSeq N p r j < 1 / r := by
  rw [maoiiSeq_eq N hN hr hpr j]; have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := (by linarith); have hr0 := hr.ne'
  have hp1 : p ≤ 1 - r := (by nlinarith)
  have hpow : (p - r) ^ (j + 1) < 1 := (le_trans (le_abs_self _)
    (abs_pow (p - r) (j + 1)).le).trans_lt
    (pow_lt_one₀ (abs_nonneg _) (abs_lt.mpr ⟨by linarith, by linarith⟩) (Nat.succ_ne_zero j))
  have h1r : 0 < (1 - r) ^ (j + 1) := pow_pos (sub_pos.mpr hr1) (j + 1)
  have hNr : 0 < (N : ℝ) * r := (by positivity)
  linarith [add_pos (div_pos (sub_pos.mpr hpow) hNr) (div_pos h1r hr),
    show 1 / r - ((N - 1 : ℝ) / (N * r) + (p - r) ^ (j + 1) / (N * r) - (1 - r) ^ (j + 1) / r) =
      (1 - (p - r) ^ (j + 1)) / ((N : ℝ) * r) + (1 - r) ^ (j + 1) / r by field_simp; ring]
theorem tendsto_maoiiSeq (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) :
    Filter.Tendsto (maoiiSeq N p r) Filter.atTop (nhds ((N - 1 : ℝ) / (N * r))) := by
  change Filter.Tendsto (fun j : ℕ ↦ maoiiSeq N p r j) Filter.atTop (nhds ((N - 1 : ℝ) / (N * r)))
  simp_rw [maoiiSeq_eq N hN hr hpr]
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; have hp1 : p ≤ 1 - r := (by nlinarith)
  have h1 : Filter.Tendsto (fun j : ℕ ↦ (p - r) ^ (j + 1)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]; simpa [Function.comp_def, abs_pow] using
      (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one
        (abs_nonneg _) (abs_lt.mpr ⟨by linarith, by linarith⟩))
  simpa using ((tendsto_const_nhds (x := (N - 1 : ℝ) / (N * r))).add
    (h1.div_const ((N : ℝ) * r))).sub (((Filter.tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr1.le) (by linarith))).div_const r)
/-- **Monotone regime (`|p - r| ≤ 1 - r`).** -/
theorem maoiiSeq_monotone (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| ≤ 1 - r) : Monotone (maoiiSeq N p r) :=
  monotone_nat_of_le_succ fun j ↦ by
    rw [← sub_nonneg, maoiiSeq_succ_sub N hN hr hpr j, sub_nonneg]
    exact (le_trans (le_abs_self _) (abs_pow (p - r) (j + 1)).le).trans
      (pow_le_pow_left₀ (abs_nonneg _) habs (j + 1))
theorem maoiiSeq_strictMono (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| < 1 - r) : StrictMono (maoiiSeq N p r) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    rw [← sub_pos, maoiiSeq_succ_sub N hN hr hpr j, sub_pos]
    exact (le_trans (le_abs_self _) (abs_pow (p - r) (j + 1)).le).trans_lt
      (pow_lt_pow_left₀ habs (abs_nonneg _) (Nat.succ_ne_zero j))
private theorem r_sub_p_of_lt_abs {p r : ℝ} (hr : 0 ≤ r) (hp_le : p ≤ 1 - r)
    (habs : 1 - r < |p - r|) : 1 - r < r - p := by
  rcases le_total 0 (p - r) with h | h <;> [(rw [abs_of_nonneg h] at habs);
    (rw [abs_of_nonpos h] at habs)] <;> linarith
/-- In the oscillating regime `1 - r < |p - r|`, `N = 2`. -/
theorem two_states_of_lt_abs (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|) : N = 2 := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; have hp_le : p ≤ 1 - r := (by nlinarith)
  have hlt := r_sub_p_of_lt_abs hr.le hp_le habs; have hgt2 : 2 < (N + 1 : ℝ) * r := (by linarith)
  have hnr_pos : 0 < (N - 1 : ℝ) * r := mul_pos (by linarith) hr
  have hprod : 2 * ((N - 1 : ℝ) * r) < ((N + 1 : ℝ) * r) * 1 := (by nlinarith)
  have hlt3 : N < 3 := (by exact_mod_cast (by nlinarith : (N : ℝ) < 3)); omega
/-- Two-step difference `a_{j+2} - a_j`. -/
theorem maoiiSeq_add_two_sub (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (j : ℕ) : maoiiSeq N p r (j + 2) - maoiiSeq N p r j =
      (1 - r) ^ (j + 1) * (2 - r) - (p - r) ^ (j + 1) * (1 + p - r) := by
  rw [show maoiiSeq N p r (j + 2) - maoiiSeq N p r j = (maoiiSeq N p r (j + 2) -
      maoiiSeq N p r (j + 1)) + (maoiiSeq N p r (j + 1) - maoiiSeq N p r j) by ring,
    maoiiSeq_succ_sub N hN hr hpr (j + 1), maoiiSeq_succ_sub N hN hr hpr j,
    pow_succ (1 - r) (j + 1), pow_succ (p - r) (j + 1)]; ring
private theorem maoiiSeq_even_sub_eq {p r : ℝ} (hr : 0 < r) (hpr : p + (2 - 1 : ℝ) * r = 1)
    (k : ℕ) : maoiiSeq 2 p r (2 * k + 2) - maoiiSeq 2 p r (2 * k) =
      p ^ (2 * k + 1) * (1 + p) + (1 - 2 * p) ^ (2 * k + 1) * (2 * p) := by
  have hdiff := maoiiSeq_add_two_sub 2 le_rfl hr hpr (2 * k); norm_num at hpr
  rw [hdiff, show 1 - r = p by linarith, show 2 - r = 1 + p by linarith, show p - r =
    -(1 - 2 * p) by linarith, show 1 + p - r = 2 * p by linarith, Odd.neg_pow ⟨k, rfl⟩]; ring
private theorem maoiiSeq_odd_sub_eq {p r : ℝ} (hr : 0 < r) (hpr : p + (2 - 1 : ℝ) * r = 1)
    (k : ℕ) : maoiiSeq 2 p r (2 * k + 3) - maoiiSeq 2 p r (2 * k + 1) =
      p ^ (2 * k + 2) * (1 + p) - (1 - 2 * p) ^ (2 * k + 2) * (2 * p) := by
  have hdiff := maoiiSeq_add_two_sub 2 le_rfl hr hpr (2 * k + 1); norm_num at hpr
  rw [hdiff, show 1 - r = p by linarith, show 2 - r = 1 + p by linarith, show p - r =
    -(1 - 2 * p) by linarith, show 1 + p - r = 2 * p by linarith,
    show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Even.neg_pow ⟨k + 1, by ring⟩]
/-- Even subsequence `k ↦ a_{2k}` is monotone increasing in `1 - r < |p - r|`. -/
theorem maoiiSeq_even_monotone (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|) :
    Monotone (fun k ↦ maoiiSeq N p r (2 * k)) := by
  obtain rfl := two_states_of_lt_abs N hN hp hr hpr habs
  have hpr2 : p + r = 1 := (by norm_num at hpr; exact hpr)
  have h12p : 0 ≤ 1 - 2 * p := (by linarith [r_sub_p_of_lt_abs hr.le (by linarith) habs])
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [Nat.mul_succ, ← sub_nonneg, maoiiSeq_even_sub_eq hr hpr k]; positivity
theorem maoiiSeq_even_strictMono (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|) :
    StrictMono (fun k ↦ maoiiSeq N p r (2 * k)) := by
  obtain rfl := two_states_of_lt_abs N hN hp hr hpr habs
  have hpr2 : p + r = 1 := (by norm_num at hpr; exact hpr); have hp_pos : 0 < p := (by linarith)
  have h12p : 0 < 1 - 2 * p := (by linarith [r_sub_p_of_lt_abs hr.le (by linarith) habs])
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [Nat.mul_succ, ← sub_pos, maoiiSeq_even_sub_eq hr hpr k]; positivity
private theorem maoiiSeq_odd_sub_neg {p : ℝ} (hp : 0 ≤ p) (hp5 : p ≤ 1 / 5) (k : ℕ) :
    p ^ (2 * k + 2) * (1 + p) ≤ (1 - 2 * p) ^ (2 * k + 2) * (2 * p) := by
  have h12p : 0 ≤ 1 - 2 * p := (by linarith)
  have hle1 : p ^ (2 * k + 1) ≤ (1 - 2 * p) ^ (2 * k + 1) :=
    pow_le_pow_left₀ hp (by linarith) (2 * k + 1)
  have hle2 : 1 + p ≤ 2 * (1 - 2 * p) := (by linarith)
  calc p ^ (2 * k + 2) * (1 + p) = p * (p ^ (2 * k + 1) * (1 + p)) := by rw [pow_succ']; ring
    _ ≤ p * ((1 - 2 * p) ^ (2 * k + 1) * (2 * (1 - 2 * p))) := by gcongr
    _ = (1 - 2 * p) ^ (2 * k + 2) * (2 * p) := by rw [pow_succ (1 - 2 * p) (2 * k + 1)]; ring
/-- Odd subsequence `k ↦ a_{2k+1}` is antitone in the oscillating volatile regime. -/
theorem maoiiSeq_odd_antitone (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|) (hvol : IsVolatileSource N p r) :
    Antitone (fun k ↦ maoiiSeq N p r (2 * k + 1)) := by
  obtain rfl := two_states_of_lt_abs N hN hp hr hpr habs; refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, ← sub_nonpos, maoiiSeq_odd_sub_eq hr hpr k,
    sub_nonpos]; exact maoiiSeq_odd_sub_neg hp (le_one_fifth_of_isVolatileSource hpr hvol) k
theorem maoiiSeq_odd_strictAnti (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource N p r) : StrictAnti (fun k ↦ maoiiSeq N p r (2 * k + 1)) := by
  obtain rfl := two_states_of_lt_abs N hN hp hr hpr habs
  have hpr2 : p + r = 1 := (by norm_num at hpr; exact hpr); have hp_pos : 0 < p := (by linarith)
  have hp5 := le_one_fifth_of_isVolatileSource hpr hvol; have h12p : 0 < 1 - 2 * p := (by linarith)
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, ← sub_neg,
    maoiiSeq_odd_sub_eq hr hpr k, sub_neg]
  have hprod : p ^ (2 * k + 1) * (1 + p) < (1 - 2 * p) ^ (2 * k + 1) * (2 * (1 - 2 * p)) :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (pow_lt_pow_left₀ (by linarith) hp
      (Nat.succ_ne_zero (2 * k))) (by linarith) (by positivity) (by positivity)
  calc p ^ (2 * k + 2) * (1 + p) = p * (p ^ (2 * k + 1) * (1 + p)) := by rw [pow_succ']; ring
    _ < p * ((1 - 2 * p) ^ (2 * k + 1) * (2 * (1 - 2 * p))) := mul_lt_mul_of_pos_left hprod hp_pos
    _ = (1 - 2 * p) ^ (2 * k + 2) * (2 * p) := by rw [pow_succ (1 - 2 * p) (2 * k + 1)]; ring
theorem maoiiSeq_even_le_odd (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|) (hvol : IsVolatileSource N p r)
    (k m : ℕ) : maoiiSeq N p r (2 * k) ≤ maoiiSeq N p r (2 * m + 1) := by
  obtain rfl := two_states_of_lt_abs N hN hp hr hpr habs
  have hp5 : p ≤ 1 / 5 := le_one_fifth_of_isVolatileSource hpr hvol
  have h12p : 0 ≤ 1 - 2 * p := by linarith
  have hpr2 : p + r = 1 := by norm_num at hpr; exact hpr
  rw [maoiiSeq_eq 2 le_rfl hr hpr (2 * k), maoiiSeq_eq 2 le_rfl hr hpr (2 * m + 1),
    show 1 - r = p by linarith, show p - r = -(1 - 2 * p) by linarith, Odd.neg_pow ⟨k, rfl⟩,
    show 2 * m + 1 + 1 = 2 * (m + 1) by ring, Even.neg_pow ⟨m + 1, by ring⟩]
  have hr0 : r ≠ 0 := hr.ne'; have h2r_pos : 0 < (2 : ℝ) * r := by positivity
  have h1 : 0 ≤ (1 - 2 * p) ^ (2 * k + 1) := by positivity
  have h2 : 0 ≤ p ^ (2 * k + 1) := by positivity
  have h9 : (2 : ℝ) * p ^ (2 * (m + 1)) ≤ (1 - 2 * p) ^ (2 * (m + 1)) :=
    calc (2 : ℝ) * p ^ (2 * (m + 1)) ≤ 9 ^ (m + 1) * p ^ (2 * (m + 1)) := by
          gcongr; exact (by norm_num : (2 : ℝ) ≤ 9 ^ 1).trans
            (pow_le_pow_right₀ (by norm_num) (Nat.succ_pos m))
      _ = (3 * p) ^ (2 * (m + 1)) := by
          rw [mul_pow, ← show (9 : ℝ) ^ (m + 1) = 3 ^ (2 * (m + 1)) by rw [pow_mul]; norm_num]
      _ ≤ (1 - 2 * p) ^ (2 * (m + 1)) := pow_le_pow_left₀ (by positivity) (by linarith) _
  linarith [show ((↑(2 : ℕ) : ℝ) - 1) / (↑(2 : ℕ) * r) + (-(1 - 2 * p) ^ (2 * k + 1)) /
      (↑(2 : ℕ) * r) - p ^ (2 * k + 1) / r =
      1 / (2 * r) + (-(1 - 2 * p) ^ (2 * k + 1) - 2 * p ^ (2 * k + 1)) / (2 * r) by
      norm_num; field_simp; ring,
    show ((↑(2 : ℕ) : ℝ) - 1) / (↑(2 : ℕ) * r) + (1 - 2 * p) ^ (2 * (m + 1)) /
      (↑(2 : ℕ) * r) - p ^ (2 * (m + 1)) / r =
      1 / (2 * r) + ((1 - 2 * p) ^ (2 * (m + 1)) - 2 * p ^ (2 * (m + 1))) / (2 * r) by
      norm_num; field_simp; ring,
    div_nonpos_of_nonpos_of_nonneg (by linarith :
      -(1 - 2 * p) ^ (2 * k + 1) - 2 * p ^ (2 * k + 1) ≤ 0) h2r_pos.le,
    div_nonneg (sub_nonneg.mpr h9) h2r_pos.le]
theorem maoiiSeq_even_lt_odd (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource N p r) (k m : ℕ) : maoiiSeq N p r (2 * k) < maoiiSeq N p r (2 * m +
      1) :=
  (maoiiSeq_even_strictMono N hN hp hr hr1 hpr habs (Nat.lt_succ_self k)).trans_le
    (maoiiSeq_even_le_odd N hN hp hr hpr habs hvol (k + 1) m)
/-- In the oscillating volatile regime, `|a_{j+2} - a_j|` is antitone in `j`. -/
theorem abs_maoiiSeq_add_two_sub_antitone (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|) (hvol : IsVolatileSource N p r) :
    Antitone (fun j ↦ |maoiiSeq N p r (j + 2) - maoiiSeq N p r j|) := by
  obtain rfl := two_states_of_lt_abs N hN hp hr hpr habs
  have hp5 := le_one_fifth_of_isVolatileSource hpr hvol; have h12p : 0 ≤ 1 - 2 * p := (by linarith)
  have heven_abs : ∀ k : ℕ, |maoiiSeq 2 p r (2 * k + 2) - maoiiSeq 2 p r (2 * k)| =
      p ^ (2 * k + 1) * (1 + p) + (1 - 2 * p) ^ (2 * k + 1) * (2 * p) := fun k ↦ by
    have hnn : 0 ≤ maoiiSeq 2 p r (2 * k + 2) - maoiiSeq 2 p r (2 * k) :=
      sub_nonneg.mpr (maoiiSeq_even_monotone 2 le_rfl hp hr hpr habs (Nat.le_succ k))
    rw [abs_of_nonneg hnn, maoiiSeq_even_sub_eq hr hpr k]
  have hodd_abs : ∀ k : ℕ, |maoiiSeq 2 p r (2 * k + 3) - maoiiSeq 2 p r (2 * k + 1)| =
      (1 - 2 * p) ^ (2 * k + 2) * (2 * p) - p ^ (2 * k + 2) * (1 + p) := fun k ↦ by
    have hnp : maoiiSeq 2 p r (2 * k + 3) - maoiiSeq 2 p r (2 * k + 1) ≤ 0 :=
      sub_nonpos.mpr (maoiiSeq_odd_antitone 2 le_rfl hp hr hpr habs hvol (Nat.le_succ k))
    rw [abs_of_nonpos hnp, maoiiSeq_odd_sub_eq hr hpr k]; ring
  refine antitone_nat_of_succ_le fun j ↦ ?_; rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring, heven_abs k, hodd_abs k]
    linarith [show 0 ≤ p ^ (2 * k + 1) * (1 + p) ^ 2 + (1 - 2 * p) ^ (2 * k + 1) * (2 * p) ^ 2 by
        positivity, show (p ^ (2 * k + 1) * (1 + p) + (1 - 2 * p) ^ (2 * k + 1) * (2 * p)) -
        ((1 - 2 * p) ^ (2 * k + 2) * (2 * p) - p ^ (2 * k + 2) * (1 + p)) =
        p ^ (2 * k + 1) * (1 + p) ^ 2 + (1 - 2 * p) ^ (2 * k + 1) * (2 * p) ^ 2 by
        rw [pow_succ p (2 * k + 1), pow_succ (1 - 2 * p) (2 * k + 1)]; ring]
  · rw [hodd_abs k, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, heven_abs (k + 1)]
    have h1 : p ^ (2 * k) ≤ (1 - 2 * p) ^ (2 * k) := pow_le_pow_left₀ hp (by linarith) _
    have h3 : (p * (1 + p)) ^ 2 ≤ ((1 - 2 * p) * (2 * p)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    linarith [mul_le_mul h1 h3 (by positivity) (by positivity), show ((1 - 2 * p) ^
        (2 * (k + 1)) * (2 * p) - p ^ (2 * (k + 1)) * (1 + p)) - (p ^ (2 * (k + 1) + 1) * (1 + p)
        + (1 - 2 * p) ^ (2 * (k + 1) + 1) * (2 * p)) = (1 - 2 * p) ^ (2 * k) *
        ((1 - 2 * p) * (2 * p)) ^ 2 - p ^ (2 * k) * (p * (1 + p)) ^ 2 by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring]; ring]
/-! ### Benchmark Sanity Checks -/
theorem benchmark_two_state_volatile : IsVolatileSource 2 (1 / 5 : ℝ) (4 / 5) ∧
    maoiiSeq 2 (1 / 5) (4 / 5) 0 < maoiiSeq 2 (1 / 5) (4 / 5) 2 ∧
    maoiiSeq 2 (1 / 5) (4 / 5) 3 < maoiiSeq 2 (1 / 5) (4 / 5) 1 := by
  refine ⟨by norm_num [IsVolatileSource], ?_, ?_⟩
  · simpa using @maoiiSeq_even_strictMono 2 le_rfl (1 / 5) (4 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 1 Nat.zero_lt_one
  · simpa using @maoiiSeq_odd_strictAnti 2 le_rfl (1 / 5) (4 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [IsVolatileSource]) 0 1 Nat.zero_lt_one
theorem benchmark_three_state_monotone : IsVolatileSource 3 (1 / 9 : ℝ) (4 / 9) ∧ StrictMono
    (maoiiSeq 3 (1 / 9) (4 / 9)) := ⟨by norm_num [IsVolatileSource], @maoiiSeq_strictMono 3
  (by omega) (1 / 9) (4 / 9) (by norm_num) (by norm_num) (by norm_num)⟩
end StructuralProperties
end Papers.arxiv_2210_09681
end
