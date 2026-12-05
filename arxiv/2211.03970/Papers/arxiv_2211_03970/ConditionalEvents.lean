module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Nguyen, Hai Pham, Sashank J. Reddi,
   Barnabás Póczos, "On the Algorithmic Stability and Generalization of Adaptive Optimization
   Methods", arXiv:2211.03970 (v1), https://arxiv.org/abs/2211.03970. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03970.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Real

/-!
# Prefix Adaptation, Conditional Step Averaging, Inverse Square-Root Bounds, and Loss Decomposition

Finite-prefix measurability and Bochner integrability on `aomIndexMeasure`, event probability
bounds, conditional one-step expectation averaging, Supportive Lemma 4, and Section 4 Lemma 2
(loss-stability decomposition) for `arXiv:2211.03970v1` (*On the Algorithmic Stability and
Generalization of Adaptive Optimization Methods*, Nguyen, Pham, Reddi, and Póczos), proved under
standard Lean axioms.

## Main declarations

- **Finite-prefix adaptation & event bounds**: `prefixProj`, `DependsOnPrefix`,
  `dependsOnPrefix_aomTraj`, `dependsOnPrefix_adamwTraj`, `DependsOnPrefix.measurable`,
  `DependsOnPrefix.integrable`, `aomTraj_eq_of_mem_noHitEvent`, `adamwTraj_eq_of_mem_noHitEvent`,
  `noHitEvent_subset_zeroStateDistEvent`, `zeroStateDistEvent_subset_zeroParamDistEvent`,
  `zeroParamDistEvent_zero_eq_zeroStateDistEvent`, `zeroParamDistEvent_one_eq_zeroStateDistEvent`,
  `measureReal_noHitEvent`, `measureReal_compl_noHitEvent_le`, `cond_integral_step_eq_sum`,
  `cond_integral_step_le_of_differAtOne`.
- **Supportive Lemma 4**: `norm_le_mul_norm_of_coord_le`, `abs_inv_sqrt_sub_le`,
  `norm_vecInvSqrtEps_sub_le`, `norm_vecInvSqrtEps_aomTraj_sub_le`.
- **Lemma 2 (loss-difference stability decomposition)**: `integral_abs_loss_sub_le_of_subset`,
  `integral_abs_loss_sub_le_condParamDist`, `integral_abs_loss_sub_le_stateCondParamDist`,
  `integral_abs_loss_sub_le_noHitCondParamDist`.

## Source correspondence

Read against `main.tex` (`arXiv:2211.03970v1`):
- Section 4 Lemma 2 (lines 538–543) & Appendix B (lines 2031–2041):
  `integral_abs_loss_sub_le_condParamDist`, `integral_abs_loss_sub_le_stateCondParamDist`,
  `integral_abs_loss_sub_le_noHitCondParamDist`.
- Supportive Lemma 4 (lines 2337–2354): `norm_vecInvSqrtEps_sub_le`,
  `norm_vecInvSqrtEps_aomTraj_sub_le`.
-/

@[expose] public section

namespace Papers.arxiv_2211_03970

open MeasureTheory ProbabilityTheory Finset Set BigOperators
open scoped ENNReal

/-! ### Prefix adaptation, event probabilities, and conditional step-independence -/

section PrefixAndEvents

variable {Z : Type*} {d : ℕ}

@[simp, grind =]
theorem mem_noHitEvent {n : ℕ} {iStar : Fin n} {t₀ : ℕ} {ω : ℕ → Fin n} :
    ω ∈ noHitEvent iStar t₀ ↔ ∀ s < t₀, ω s ≠ iStar := Iff.rfl

@[simp, grind =]
theorem mem_zeroParamDistEvent {n : ℕ}
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {t₀ : ℕ} {ω : ℕ → Fin n} :
    ω ∈ zeroParamDistEvent traj traj' t₀ ↔ paramDist traj traj' ω t₀ = 0 := Iff.rfl

@[simp, grind =]
theorem mem_zeroStateDistEvent {n : ℕ}
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {t₀ : ℕ} {ω : ℕ → Fin n} :
    ω ∈ zeroStateDistEvent traj traj' t₀ ↔
      paramDist traj traj' ω t₀ = 0 ∧ secondMomentDist traj traj' ω t₀ = 0 := Iff.rfl

/-- Projection of an infinite index stream `ω : ℕ → Fin n` onto its first `t` coordinates. -/
def prefixProj {n : ℕ} (t : ℕ) (ω : ℕ → Fin n) : Fin t → Fin n := fun s ↦ ω s.val

@[simp, grind =]
theorem prefixProj_apply {n : ℕ} (t : ℕ) (ω : ℕ → Fin n) (s : Fin t) :
    prefixProj t ω s = ω s.val := rfl

/-- Measurability of the finite-prefix projection `prefixProj t`. -/
theorem measurable_prefixProj {n : ℕ} (t : ℕ) : Measurable (prefixProj (n := n) t) :=
  measurable_pi_iff.mpr fun s ↦ measurable_pi_apply s.val

/-- Predicate stating that `Φ : (ℕ → Fin n) → α` depends only on `ω 0, ..., ω (t - 1)`. -/
def DependsOnPrefix {α : Type*} {n : ℕ} (t : ℕ) (Φ : (ℕ → Fin n) → α) : Prop :=
  ∀ ω ω', (∀ s < t, ω s = ω' s) → Φ ω = Φ ω'

@[simp, grind =]
theorem dependsOnPrefix_iff {α : Type*} {n : ℕ} (t : ℕ) (Φ : (ℕ → Fin n) → α) :
    DependsOnPrefix t Φ ↔ ∀ ω ω', (∀ s < t, ω s = ω' s) → Φ ω = Φ ω' := Iff.rfl

/-- Monotonicity of `DependsOnPrefix` in the horizon `t`. -/
theorem DependsOnPrefix.mono {α : Type*} {n : ℕ} {t₁ t₂ : ℕ} {Φ : (ℕ → Fin n) → α}
    (h : t₁ ≤ t₂) (hΦ : DependsOnPrefix t₁ Φ) : DependsOnPrefix t₂ Φ :=
  fun ω ω' hω ↦ hΦ ω ω' fun s hs ↦ hω s (hs.trans_le h)

/-- Constant maps depend on any prefix length `t`. -/
theorem dependsOnPrefix_const {α : Type*} {n : ℕ} (t : ℕ) (c : α) :
    DependsOnPrefix (n := n) t (fun _ω ↦ c) := fun _ω _ω' _h ↦ rfl

/-- Post-composition preserves `DependsOnPrefix`. -/
theorem DependsOnPrefix.comp {α β : Type*} {n : ℕ} {t : ℕ} {Φ : (ℕ → Fin n) → α}
    (g : α → β) (hΦ : DependsOnPrefix t Φ) : DependsOnPrefix t (fun ω ↦ g (Φ ω)) :=
  fun ω ω' hω ↦ congrArg g (hΦ ω ω' hω)

/-- Binary composition preserves `DependsOnPrefix`. -/
theorem DependsOnPrefix.comp₂ {α β γ : Type*} {n : ℕ} {t : ℕ}
    {Φ : (ℕ → Fin n) → α} {Ψ : (ℕ → Fin n) → β} (g : α → β → γ)
    (hΦ : DependsOnPrefix t Φ) (hΨ : DependsOnPrefix t Ψ) :
    DependsOnPrefix t (fun ω ↦ g (Φ ω) (Ψ ω)) :=
  fun ω ω' hω ↦ by dsimp only; rw [hΦ ω ω' hω, hΨ ω ω' hω]

/-- Coordinate evaluation `ω ↦ ω s` depends on prefix `t` whenever `s < t`. -/
theorem dependsOnPrefix_eval {n : ℕ} {s t : ℕ} (hst : s < t) :
    DependsOnPrefix (n := n) t (fun ω ↦ ω s) := fun _ω _ω' hω ↦ hω s hst

/-- At step `t`, `aomTraj η β ε f init S ω t` depends only on `ω 0, ..., ω (t - 1)`. -/
theorem dependsOnPrefix_aomTraj {n : ℕ} (η β : ℕ → ℝ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (S : Fin n → Z) (t : ℕ) :
    DependsOnPrefix t (fun ω ↦ aomTraj η β ε f init S ω t) := by
  induction t with
  | zero => exact dependsOnPrefix_const 0 init
  | succ t ih =>
    intro ω ω' hω
    have hprev := ih ω ω' fun s hs ↦ hω s (Nat.lt_succ_of_lt hs)
    simp only [aomTraj_succ, hω t (Nat.lt_succ_self t), hprev]

/-- At step `t`, `adamwTraj η β lam ε f init S ω t` depends only on `ω 0, ..., ω (t - 1)`. -/
theorem dependsOnPrefix_adamwTraj {n : ℕ} (η β : ℕ → ℝ) (lam ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (S : Fin n → Z) (t : ℕ) :
    DependsOnPrefix t (fun ω ↦ adamwTraj η β lam ε f init S ω t) := by
  induction t with
  | zero => exact dependsOnPrefix_const 0 init
  | succ t ih =>
    intro ω ω' hω
    have hprev := ih ω ω' fun s hs ↦ hω s (Nat.lt_succ_of_lt hs)
    simp only [adamwTraj_succ, hω t (Nat.lt_succ_self t), hprev]

/-- Prefix dependence of `paramDist` from prefix dependence of the two trajectories. -/
theorem DependsOnPrefix.paramDist {n : ℕ} {t : ℕ}
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (h1 : DependsOnPrefix t (fun ω ↦ traj ω t)) (h2 : DependsOnPrefix t (fun ω ↦ traj' ω t)) :
    DependsOnPrefix t (fun ω ↦ paramDist traj traj' ω t) :=
  fun ω ω' hω ↦ by simp only [paramDist_def, h1 ω ω' hω, h2 ω ω' hω]

/-- Prefix dependence of `secondMomentDist` from prefix dependence of the two trajectories. -/
theorem DependsOnPrefix.secondMomentDist {n : ℕ} {t : ℕ}
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (h1 : DependsOnPrefix t (fun ω ↦ traj ω t)) (h2 : DependsOnPrefix t (fun ω ↦ traj' ω t)) :
    DependsOnPrefix t (fun ω ↦ secondMomentDist traj traj' ω t) :=
  fun ω ω' hω ↦ by simp only [secondMomentDist_def, h1 ω ω' hω, h2 ω ω' hω]

/-- Membership in `noHitEvent iStar t₀` depends only on the first `t₀` sampled indices. -/
theorem dependsOnPrefix_mem_noHitEvent {n : ℕ} (iStar : Fin n) (t₀ : ℕ) :
    DependsOnPrefix t₀ (fun ω ↦ ω ∈ noHitEvent iStar t₀) :=
  fun _ω _ω' hω ↦
    propext ⟨fun h s hs ↦ hω s hs ▸ h s hs, fun h s hs ↦ (hω s hs).symm ▸ h s hs⟩

/-- Membership in `zeroParamDistEvent traj traj' t₀` depends only on prefix `t₀`. -/
theorem DependsOnPrefix.mem_zeroParamDistEvent {n : ℕ} {t₀ : ℕ}
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (h1 : DependsOnPrefix t₀ (fun ω ↦ traj ω t₀))
    (h2 : DependsOnPrefix t₀ (fun ω ↦ traj' ω t₀)) :
    DependsOnPrefix t₀ (fun ω ↦ ω ∈ zeroParamDistEvent traj traj' t₀) :=
  (h1.paramDist h2).comp (fun r ↦ r = 0)

/-- Membership in `zeroStateDistEvent traj traj' t₀` depends only on prefix `t₀`. -/
theorem DependsOnPrefix.mem_zeroStateDistEvent {n : ℕ} {t₀ : ℕ}
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (h1 : DependsOnPrefix t₀ (fun ω ↦ traj ω t₀))
    (h2 : DependsOnPrefix t₀ (fun ω ↦ traj' ω t₀)) :
    DependsOnPrefix t₀ (fun ω ↦ ω ∈ zeroStateDistEvent traj traj' t₀) :=
  (h1.paramDist h2).comp₂ (fun a b ↦ a = 0 ∧ b = 0) (h1.secondMomentDist h2)

private def prefixExtend {n : ℕ} [NeZero n] (t : ℕ) (u : Fin t → Fin n) : ℕ → Fin n :=
  fun s ↦ if hs : s < t then u ⟨s, hs⟩ else 0

private lemma dependsOnPrefix_eq_comp_prefixProj {α : Type*} {n : ℕ} [NeZero n] {t : ℕ}
    {Φ : (ℕ → Fin n) → α} (hΦ : DependsOnPrefix t Φ) (ω : ℕ → Fin n) :
    Φ ω = Φ (prefixExtend t (prefixProj t ω)) :=
  hΦ ω _ fun s hs ↦ by simp [prefixExtend, hs]

/-- Any map depending on a finite prefix `t` is measurable into any measurable space `α`. -/
theorem DependsOnPrefix.measurable {α : Type*} [MeasurableSpace α] {n : ℕ} {t : ℕ}
    {Φ : (ℕ → Fin n) → α} (hΦ : DependsOnPrefix t Φ) : Measurable Φ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (ℕ → Fin 0) := ⟨fun ω ↦ nomatch ω 0⟩
    exact Measurable.of_discrete
  · have : NeZero n := ⟨hn.ne'⟩
    have hcomp : Φ = (fun u : Fin t → Fin n ↦ Φ (prefixExtend t u)) ∘ prefixProj t :=
      funext (dependsOnPrefix_eq_comp_prefixProj hΦ)
    exact hcomp ▸ Measurable.of_discrete.comp (measurable_prefixProj t)

/-- Any event `E : Set (ℕ → Fin n)` determined by prefix `t₀` is measurable. -/
theorem DependsOnPrefix.measurableSet {n : ℕ} {t₀ : ℕ} {E : Set (ℕ → Fin n)}
    (hE : DependsOnPrefix t₀ (fun ω ↦ ω ∈ E)) : MeasurableSet E := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (ℕ → Fin 0) := ⟨fun ω ↦ nomatch ω 0⟩
    exact MeasurableSet.of_discrete
  · have : NeZero n := ⟨hn.ne'⟩
    have hpre : E = prefixProj t₀ ⁻¹' {u : Fin t₀ → Fin n | prefixExtend t₀ u ∈ E} :=
      Set.ext fun ω ↦ Eq.to_iff (dependsOnPrefix_eq_comp_prefixProj hE ω)
    exact hpre ▸ MeasurableSet.of_discrete.preimage (measurable_prefixProj t₀)

/-- Any norm-valued map depending on a finite prefix `t` is uniformly bounded over `ℕ → Fin n`. -/
theorem DependsOnPrefix.exists_norm_le {β : Type*} [NormedAddCommGroup β] {n : ℕ} {t : ℕ}
    {Φ : (ℕ → Fin n) → β} (hΦ : DependsOnPrefix t Φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖Φ ω‖ ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, le_rfl, fun ω ↦ nomatch ω 0⟩
  · have : NeZero n := ⟨hn.ne'⟩
    refine ⟨∑ u : Fin t → Fin n, ‖Φ (prefixExtend t u)‖, sum_nonneg fun _ _ ↦ norm_nonneg _,
      fun ω ↦ ?_⟩
    rw [dependsOnPrefix_eq_comp_prefixProj hΦ ω]
    exact single_le_sum (f := fun u : Fin t → Fin n ↦ ‖Φ (prefixExtend t u)‖)
      (fun _ _ ↦ norm_nonneg _) (mem_univ (prefixProj t ω))

/-- Any `NormedAddCommGroup`-valued map depending on a finite prefix `t` is Bochner-integrable
with respect to every finite measure on `ℕ → Fin n` (including `aomIndexMeasure n` and
`(aomIndexMeasure n)[|E]`). -/
theorem DependsOnPrefix.integrable {β : Type*} [NormedAddCommGroup β] {n : ℕ} {t : ℕ}
    {Φ : (ℕ → Fin n) → β} (hΦ : DependsOnPrefix t Φ)
    (μ : Measure (ℕ → Fin n)) [IsFiniteMeasure μ] : Integrable Φ μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (ℕ → Fin 0) := ⟨fun ω ↦ nomatch ω 0⟩
    exact Integrable.of_isEmpty
  · have : NeZero n := ⟨hn.ne'⟩
    let g : (Fin t → Fin n) → β := fun u ↦ Φ (prefixExtend t u)
    have hmp := measurable_prefixProj (n := n) t
    have : IsFiniteMeasure (μ.map (prefixProj t)) :=
      ⟨by rw [Measure.map_apply hmp .univ]; exact measure_lt_top μ _⟩
    have hg : Integrable g (μ.map (prefixProj t)) := Integrable.of_finite
    have hcomp : g ∘ prefixProj t = Φ :=
      funext fun ω ↦ (dependsOnPrefix_eq_comp_prefixProj hΦ ω).symm
    exact hcomp ▸ (integrable_map_measure hg.aestronglyMeasurable hmp.aemeasurable).mp hg

/-- On `noHitEvent iStar t₀`, `aomTraj` on `S` and `S'` coincide at all steps `s ≤ t₀`. -/
theorem aomTraj_eq_of_mem_noHitEvent {n : ℕ} (η β : ℕ → ℝ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) {S S' : Fin n → Z}
    {iStar : Fin n} (hS : DifferAtOne S S' iStar) {t₀ : ℕ} {ω : ℕ → Fin n}
    (hω : ω ∈ noHitEvent iStar t₀) :
    ∀ s ≤ t₀, aomTraj η β ε f init S ω s = aomTraj η β ε f init S' ω s
  | 0, _ => rfl
  | s + 1, hs => by
    have hs_lt : s < t₀ := Nat.lt_of_succ_le hs
    simp only [aomTraj_succ, hS (ω s) (hω s hs_lt),
      aomTraj_eq_of_mem_noHitEvent η β ε f init hS hω s hs_lt.le]

/-- On `noHitEvent iStar t₀`, `adamwTraj` on `S` and `S'` coincide at all steps `s ≤ t₀`. -/
theorem adamwTraj_eq_of_mem_noHitEvent {n : ℕ} (η β : ℕ → ℝ) (lam ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) {S S' : Fin n → Z}
    {iStar : Fin n} (hS : DifferAtOne S S' iStar) {t₀ : ℕ} {ω : ℕ → Fin n}
    (hω : ω ∈ noHitEvent iStar t₀) :
    ∀ s ≤ t₀, adamwTraj η β lam ε f init S ω s = adamwTraj η β lam ε f init S' ω s
  | 0, _ => rfl
  | s + 1, hs => by
    have hs_lt : s < t₀ := Nat.lt_of_succ_le hs
    simp only [adamwTraj_succ, hS (ω s) (hω s hs_lt),
      adamwTraj_eq_of_mem_noHitEvent η β lam ε f init hS hω s hs_lt.le]

/-- Inclusion `noHitEvent iStar t₀ ⊆ zeroStateDistEvent traj traj' t₀` from trajectory agreement. -/
theorem noHitEvent_subset_zeroStateDistEvent {n : ℕ}
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {iStar : Fin n} {t₀ : ℕ} (heq : ∀ ω ∈ noHitEvent iStar t₀, traj ω t₀ = traj' ω t₀) :
    noHitEvent iStar t₀ ⊆ zeroStateDistEvent traj traj' t₀ :=
  fun ω hω ↦ by simp [mem_zeroStateDistEvent, paramDist_def, secondMomentDist_def, heq ω hω]

/-- Full state coincidence at `t₀` implies parameter coincidence at `t₀`. -/
theorem zeroStateDistEvent_subset_zeroParamDistEvent {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (t₀ : ℕ) : zeroStateDistEvent traj traj' t₀ ⊆ zeroParamDistEvent traj traj' t₀ :=
  fun _ω hω ↦ hω.1

/-- At `t₀ = 0`, `zeroParamDistEvent` and `zeroStateDistEvent` coincide on `aomTraj` starting from
the same initialization `init`. -/
theorem zeroParamDistEvent_zero_eq_zeroStateDistEvent {n : ℕ} (η β : ℕ → ℝ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (S S' : Fin n → Z) :
    zeroParamDistEvent (aomTraj η β ε f init S) (aomTraj η β ε f init S') 0 =
      zeroStateDistEvent (aomTraj η β ε f init S) (aomTraj η β ε f init S') 0 := by
  ext ω
  simp [mem_zeroParamDistEvent, mem_zeroStateDistEvent, paramDist_def, secondMomentDist_def]

/-- At `t₀ = 1`, `zeroParamDistEvent` and `zeroStateDistEvent` coincide on `aomTraj` whenever
`η 1 ≠ 0`, `0 ≤ β 1 ≤ 1`, `0 ≤ init.2`, and `0 < ε` (since `g ↦ g / √(a + (1 - β₁) g²)` determines
`g²` uniquely for `a > 0`). -/
theorem zeroParamDistEvent_one_eq_zeroStateDistEvent {n : ℕ} (η β : ℕ → ℝ) {ε : ℝ}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (S S' : Fin n → Z)
    (hη : η 1 ≠ 0) (hβ0 : 0 ≤ β 1) (hβ1 : β 1 ≤ 1)
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 < ε) :
    zeroParamDistEvent (aomTraj η β ε f init S) (aomTraj η β ε f init S') 1 =
      zeroStateDistEvent (aomTraj η β ε f init S) (aomTraj η β ε f init S') 1 := by
  ext ω
  refine ⟨fun hparam ↦ ⟨hparam, ?_⟩, fun hst ↦ hst.1⟩
  rw [mem_zeroParamDistEvent, paramDist_def, norm_eq_zero, sub_eq_zero] at hparam
  rw [secondMomentDist_def, norm_eq_zero, sub_eq_zero]
  ext j
  have hx := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp j) hparam
  simp only [aomTraj_succ, aomTraj_zero, aomStep_def, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, vecAdaptiveDir_ofLp, vecSq_ofLp] at hx ⊢
  set g := (gradient (fun y ↦ f y (S (ω 0))) init.1).ofLp j
  set g' := (gradient (fun y ↦ f y (S' (ω 0))) init.1).ofLp j
  set a := β 1 * init.2.ofLp j + ε
  have ha_pos : 0 < a := add_pos_of_nonneg_of_pos (mul_nonneg hβ0 (hinit j)) hε
  have h1_pos : 0 < β 1 * init.2.ofLp j + (1 - β 1) * g ^ 2 + ε := by
    have : 0 ≤ (1 - β 1) * g ^ 2 := mul_nonneg (sub_nonneg.mpr hβ1) (sq_nonneg g)
    linarith
  have h2_pos : 0 < β 1 * init.2.ofLp j + (1 - β 1) * g' ^ 2 + ε := by
    have : 0 ≤ (1 - β 1) * g' ^ 2 := mul_nonneg (sub_nonneg.mpr hβ1) (sq_nonneg g')
    linarith
  have hdiv_eq : g / Real.sqrt (β 1 * init.2.ofLp j + (1 - β 1) * g ^ 2 + ε) =
      g' / Real.sqrt (β 1 * init.2.ofLp j + (1 - β 1) * g' ^ 2 + ε) :=
    mul_left_cancel₀ hη (by linarith)
  have hsq_eq := congrArg (fun r : ℝ ↦ r ^ 2) hdiv_eq
  dsimp only at hsq_eq
  rw [div_pow, div_pow, Real.sq_sqrt h1_pos.le, Real.sq_sqrt h2_pos.le,
    div_eq_div_iff h1_pos.ne' h2_pos.ne'] at hsq_eq
  have hgsq : g ^ 2 = g' ^ 2 := by nlinarith
  rw [hgsq]

/-- Nonnegativity of `condParamDist`. -/
theorem condParamDist_nonneg {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (t₀ t : ℕ) : 0 ≤ condParamDist traj traj' t₀ t :=
  condParamDist_def traj traj' t₀ t ▸ integral_nonneg fun ω ↦
    paramDist_def traj traj' ω t ▸ norm_nonneg _

/-- Nonnegativity of `condSecondMomentDist`. -/
theorem condSecondMomentDist_nonneg {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (t₀ t : ℕ) : 0 ≤ condSecondMomentDist traj traj' t₀ t :=
  condSecondMomentDist_def traj traj' t₀ t ▸ integral_nonneg fun ω ↦
    secondMomentDist_def traj traj' ω t ▸ norm_nonneg _

/-- Nonnegativity of `stateCondParamDist`. -/
theorem stateCondParamDist_nonneg {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (t₀ t : ℕ) : 0 ≤ stateCondParamDist traj traj' t₀ t :=
  stateCondParamDist_def traj traj' t₀ t ▸ integral_nonneg fun ω ↦
    paramDist_def traj traj' ω t ▸ norm_nonneg _

/-- Nonnegativity of `stateCondSecondMomentDist`. -/
theorem stateCondSecondMomentDist_nonneg {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (t₀ t : ℕ) : 0 ≤ stateCondSecondMomentDist traj traj' t₀ t :=
  stateCondSecondMomentDist_def traj traj' t₀ t ▸ integral_nonneg fun ω ↦
    secondMomentDist_def traj traj' ω t ▸ norm_nonneg _

/-- Nonnegativity of `noHitCondParamDist`. -/
theorem noHitCondParamDist_nonneg {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (iStar : Fin n) (t₀ t : ℕ) : 0 ≤ noHitCondParamDist traj traj' iStar t₀ t :=
  noHitCondParamDist_def traj traj' iStar t₀ t ▸ integral_nonneg fun ω ↦
    paramDist_def traj traj' ω t ▸ norm_nonneg _

/-- Nonnegativity of `noHitCondSecondMomentDist`. -/
theorem noHitCondSecondMomentDist_nonneg {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (iStar : Fin n) (t₀ t : ℕ) : 0 ≤ noHitCondSecondMomentDist traj traj' iStar t₀ t :=
  noHitCondSecondMomentDist_def traj traj' iStar t₀ t ▸ integral_nonneg fun ω ↦
    secondMomentDist_def traj traj' ω t ▸ norm_nonneg _

private lemma cond_integral_eq_zero_of_forall_mem {n : ℕ} {E : Set (ℕ → Fin n)}
    (hm : MeasurableSet E) {g : (ℕ → Fin n) → ℝ} (hg : ∀ ω ∈ E, g ω = 0) :
    (∫ ω, g ω ∂(aomIndexMeasure n)[|E]) = 0 :=
  (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ((ae_cond_mem hm).mono hg)).trans (integral_zero _ _)

/-- At `t = t₀`, `condParamDist traj traj' t₀ t₀ = 0` for prefix-adapted trajectories. -/
theorem condParamDist_self {n : ℕ}
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {t₀ : ℕ} (h1 : DependsOnPrefix t₀ (fun ω ↦ traj ω t₀))
    (h2 : DependsOnPrefix t₀ (fun ω ↦ traj' ω t₀)) : condParamDist traj traj' t₀ t₀ = 0 :=
  condParamDist_def traj traj' t₀ t₀ ▸
    cond_integral_eq_zero_of_forall_mem (h1.mem_zeroParamDistEvent h2).measurableSet fun _ h ↦ h

/-- At `t = t₀`, `stateCondParamDist traj traj' t₀ t₀ = 0` for prefix-adapted trajectories. -/
theorem stateCondParamDist_self {n : ℕ}
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {t₀ : ℕ} (h1 : DependsOnPrefix t₀ (fun ω ↦ traj ω t₀))
    (h2 : DependsOnPrefix t₀ (fun ω ↦ traj' ω t₀)) : stateCondParamDist traj traj' t₀ t₀ = 0 :=
  stateCondParamDist_def traj traj' t₀ t₀ ▸
    cond_integral_eq_zero_of_forall_mem (h1.mem_zeroStateDistEvent h2).measurableSet fun _ h ↦ h.1

/-- At `t = t₀`, `stateCondSecondMomentDist traj traj' t₀ t₀ = 0` for prefix-adapted trajectories.
-/
theorem stateCondSecondMomentDist_self {n : ℕ}
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {t₀ : ℕ} (h1 : DependsOnPrefix t₀ (fun ω ↦ traj ω t₀))
    (h2 : DependsOnPrefix t₀ (fun ω ↦ traj' ω t₀)) :
    stateCondSecondMomentDist traj traj' t₀ t₀ = 0 :=
  stateCondSecondMomentDist_def traj traj' t₀ t₀ ▸
    cond_integral_eq_zero_of_forall_mem (h1.mem_zeroStateDistEvent h2).measurableSet fun _ h ↦ h.2

/-- At `t = t₀`, `noHitCondParamDist traj traj' iStar t₀ t₀ = 0` when `traj, traj'` agree at `t₀`.
-/
theorem noHitCondParamDist_self {n : ℕ}
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {iStar : Fin n} {t₀ : ℕ} (heq : ∀ ω ∈ noHitEvent iStar t₀, traj ω t₀ = traj' ω t₀) :
    noHitCondParamDist traj traj' iStar t₀ t₀ = 0 :=
  noHitCondParamDist_def traj traj' iStar t₀ t₀ ▸
    cond_integral_eq_zero_of_forall_mem (dependsOnPrefix_mem_noHitEvent iStar t₀).measurableSet
      fun ω hω ↦ by simp [paramDist_def, heq ω hω]

/-- At `t = t₀`, `noHitCondSecondMomentDist traj traj' iStar t₀ t₀ = 0` when `traj, traj'` agree at
`t₀`. -/
theorem noHitCondSecondMomentDist_self {n : ℕ}
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {iStar : Fin n} {t₀ : ℕ} (heq : ∀ ω ∈ noHitEvent iStar t₀, traj ω t₀ = traj' ω t₀) :
    noHitCondSecondMomentDist traj traj' iStar t₀ t₀ = 0 :=
  noHitCondSecondMomentDist_def traj traj' iStar t₀ t₀ ▸
    cond_integral_eq_zero_of_forall_mem (dependsOnPrefix_mem_noHitEvent iStar t₀).measurableSet
      fun ω hω ↦ by simp [secondMomentDist_def, heq ω hω]

/-- Projecting `aomIndexMeasure n` onto the first `m` steps produces the `m`-fold uniform product
measure on `Fin m → Fin n`. -/
theorem measurePreserving_prefixProj (n : ℕ) [NeZero n] (m : ℕ) :
    MeasurePreserving (prefixProj (n := n) m) (aomIndexMeasure n)
      (Measure.pi (fun _i : Fin m ↦ uniformOn (Set.univ : Set (Fin n)))) := by
  refine ⟨measurable_prefixProj m, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : prefixProj m ⁻¹' Set.univ.pi s =
      (Finset.range m : Set ℕ).pi (fun k ↦ if hk : k < m then s ⟨k, hk⟩ else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.mem_coe,
      Finset.mem_range, prefixProj_apply]
    exact ⟨fun h k hk ↦ by simpa [hk] using h ⟨k, hk⟩,
      fun h ⟨k, hk⟩ ↦ by simpa [hk] using h k hk⟩
  rw [Measure.map_apply (measurable_prefixProj m) (.univ_pi hs), hpre, aomIndexMeasure_def,
    Measure.infinitePi_pi]
  · rw [← Fin.prod_univ_eq_prod_range]
    exact prod_congr rfl fun ⟨k, hk⟩ _ ↦ by simp [hk]
  · intro k hk
    rw [Finset.mem_range] at hk
    simp only [hk, ↓reduceDIte]
    exact hs ⟨k, hk⟩

private lemma uniformOn_univ_singleton_fin {n : ℕ} (j : Fin n) :
    uniformOn (Set.univ : Set (Fin n)) {j} = 1 / (n : ℝ≥0∞) := by
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]

private lemma measureReal_uniformOn_univ_singleton_fin {n : ℕ} (j : Fin n) :
    (uniformOn (Set.univ : Set (Fin n))).real {j} = 1 / (n : ℝ) := by
  rw [measureReal_def, uniformOn_univ_singleton_fin j, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]

/-- Exact probability $\mathbb{P}(I > t_0) = (1 - 1 / n)^{t_0}$ under `aomIndexMeasure n`. -/
theorem measureReal_noHitEvent {n : ℕ} (hn : 0 < n) (iStar : Fin n) (t₀ : ℕ) :
    (aomIndexMeasure n).real (noHitEvent iStar t₀) = (1 - 1 / (n : ℝ)) ^ t₀ := by
  have : NeZero n := ⟨hn.ne'⟩
  let ν := uniformOn (Set.univ : Set (Fin n))
  have hpre : noHitEvent iStar t₀ =
      prefixProj t₀ ⁻¹' Set.univ.pi (fun _i : Fin t₀ ↦ ({iStar}ᶜ : Set (Fin n))) := by
    ext ω; simp [Fin.forall_iff]
  have hmp := measurePreserving_prefixProj n t₀
  have hmeas : MeasurableSet (Set.univ.pi fun _i : Fin t₀ ↦ ({iStar}ᶜ : Set (Fin n))) :=
    .univ_pi fun _i ↦ MeasurableSet.of_discrete
  have hcompl : ν.real ({iStar}ᶜ) = 1 - 1 / (n : ℝ) := by
    have hadd := measureReal_add_measureReal_compl₀ (μ := ν)
      (s := ({iStar} : Set (Fin n))) MeasurableSet.of_discrete.nullMeasurableSet
    rw [probReal_univ, measureReal_uniformOn_univ_singleton_fin iStar] at hadd
    linarith
  rw [hpre, ← map_measureReal_apply hmp.measurable hmeas, hmp.map_eq, measureReal_def,
    Measure.pi_pi]
  simp only [prod_const, card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [← measureReal_def, hcompl]

/-- For `n ≥ 2`, `noHitEvent iStar t₀` has strictly positive real probability. -/
theorem measureReal_noHitEvent_pos {n : ℕ} (hn : 2 ≤ n) (iStar : Fin n) (t₀ : ℕ) :
    0 < (aomIndexMeasure n).real (noHitEvent iStar t₀) := by
  rw [measureReal_noHitEvent (by omega) iStar t₀]
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv : 1 / (n : ℝ) < 1 := (div_lt_one (by positivity)).mpr hn'
  exact pow_pos (by linarith) t₀

/-- For `n ≥ 2`, `noHitEvent iStar t₀` has nonzero `aomIndexMeasure n` measure. -/
theorem measure_noHitEvent_ne_zero {n : ℕ} (hn : 2 ≤ n) (iStar : Fin n) (t₀ : ℕ) :
    aomIndexMeasure n (noHitEvent iStar t₀) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  exact (measureReal_ne_zero_iff (by finiteness)).mp (measureReal_noHitEvent_pos hn iStar t₀).ne'

/-- For `n ≥ 2`, any event containing `noHitEvent iStar t₀` has nonzero measure. -/
theorem measure_ne_zero_of_noHitEvent_subset {n : ℕ} (hn : 2 ≤ n) {iStar : Fin n} {t₀ : ℕ}
    {E : Set (ℕ → Fin n)} (hsub : noHitEvent iStar t₀ ⊆ E) : aomIndexMeasure n E ≠ 0 :=
  fun h0 ↦ measure_noHitEvent_ne_zero hn iStar t₀ (measure_mono_null hsub h0)

/-- Union bound $\mathbb{P}(\{I > t_0\}^c) \le t_0 / n$ for all `0 < n` (including `n = 1`). -/
theorem measureReal_compl_noHitEvent_le {n : ℕ} (hn : 0 < n) (iStar : Fin n) (t₀ : ℕ) :
    (aomIndexMeasure n).real (noHitEvent iStar t₀)ᶜ ≤ (t₀ : ℝ) / (n : ℝ) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hcompl : (noHitEvent iStar t₀)ᶜ =
      ⋃ s ∈ Finset.range t₀, (Function.eval s ⁻¹' ({iStar} : Set (Fin n))) := by
    ext ω; simp [mem_noHitEvent]
  rw [hcompl]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ s : ℕ,
      (aomIndexMeasure n).real (Function.eval s ⁻¹' ({iStar} : Set (Fin n))) = 1 / (n : ℝ) := by
    intro s
    rw [aomIndexMeasure_def]
    have hmp := measurePreserving_eval_infinitePi
      (fun _k : ℕ ↦ uniformOn (Set.univ : Set (Fin n))) s
    rw [← map_measureReal_apply hmp.measurable MeasurableSet.of_discrete, hmp.map_eq]
    exact measureReal_uniformOn_univ_singleton_fin iStar
  simp [hterm, sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Complement bound $\mathbb{P}(\{\delta_{t_0} = 0 \wedge \sigma_{t_0} = 0\}^c) \le t_0 / n$. -/
theorem measureReal_compl_zeroStateDistEvent_le {n : ℕ} (hn : 0 < n)
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {iStar : Fin n} {t₀ : ℕ} (heq : ∀ ω ∈ noHitEvent iStar t₀, traj ω t₀ = traj' ω t₀) :
    (aomIndexMeasure n).real (zeroStateDistEvent traj traj' t₀)ᶜ ≤ (t₀ : ℝ) / (n : ℝ) := by
  have : NeZero n := ⟨hn.ne'⟩
  exact (measureReal_mono (compl_subset_compl.mpr (noHitEvent_subset_zeroStateDistEvent heq))).trans
    (measureReal_compl_noHitEvent_le hn iStar t₀)

/-- Complement bound $\mathbb{P}(\{\delta_{t_0} = 0\}^c) \le t_0 / n$. -/
theorem measureReal_compl_zeroParamDistEvent_le {n : ℕ} (hn : 0 < n)
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {iStar : Fin n} {t₀ : ℕ} (heq : ∀ ω ∈ noHitEvent iStar t₀, traj ω t₀ = traj' ω t₀) :
    (aomIndexMeasure n).real (zeroParamDistEvent traj traj' t₀)ᶜ ≤ (t₀ : ℝ) / (n : ℝ) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hsub := (noHitEvent_subset_zeroStateDistEvent heq).trans
    (zeroStateDistEvent_subset_zeroParamDistEvent traj traj' t₀)
  exact (measureReal_mono (compl_subset_compl.mpr hsub)).trans
    (measureReal_compl_noHitEvent_le hn iStar t₀)

private lemma integral_comp_prefixProj_eq_sum {n : ℕ} (hn : 0 < n) (m : ℕ)
    (G : (Fin m → Fin n) → ℝ) :
    (∫ ω, G (prefixProj m ω) ∂aomIndexMeasure n) =
      ((n : ℝ)⁻¹) ^ m * ∑ u : Fin m → Fin n, G u := by
  have : NeZero n := ⟨hn.ne'⟩
  have hmp := measurePreserving_prefixProj n m
  have hae : AEStronglyMeasurable G ((aomIndexMeasure n).map (prefixProj m)) := by
    rw [hmp.map_eq]; exact Integrable.of_finite.aestronglyMeasurable
  rw [(integral_map hmp.measurable.aemeasurable hae).symm, hmp.map_eq,
    integral_fintype Integrable.of_finite]
  have hsing : ∀ u : Fin m → Fin n,
      (Measure.pi (fun _i : Fin m ↦ uniformOn (Set.univ : Set (Fin n)))).real {u} =
        ((n : ℝ)⁻¹) ^ m := fun u ↦ by
    have hset : ({u} : Set (Fin m → Fin n)) = Set.univ.pi (fun i ↦ {u i}) := by
      ext v; simp [funext_iff]
    rw [measureReal_def, hset, Measure.pi_pi]
    simp only [uniformOn_univ_singleton_fin, one_div, prod_const, card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [smul_eq_mul, hsing, ← mul_sum]

/-- Unconditional one-step expectation averaging on `aomIndexMeasure n`. -/
theorem integral_step_eq_sum_aomIndexMeasure {n : ℕ} (hn : 0 < n) {t : ℕ}
    {Φ : (ℕ → Fin n) → Fin n → ℝ} (hΦ : ∀ j : Fin n, DependsOnPrefix t (fun ω ↦ Φ ω j)) :
    (∫ ω, Φ ω (ω t) ∂aomIndexMeasure n) =
      ∫ ω, ((n : ℝ)⁻¹ * ∑ j : Fin n, Φ ω j) ∂aomIndexMeasure n := by
  have : NeZero n := ⟨hn.ne'⟩
  let g : (Fin t → Fin n) → Fin n → ℝ := fun u j ↦ Φ (prefixExtend t u) j
  let glhs : (Fin (t + 1) → Fin n) → ℝ := fun v ↦ g (Fin.init v) (v (Fin.last t))
  let grhs : (Fin t → Fin n) → ℝ := fun u ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, g u j
  have hlhs : ∀ ω, Φ ω (ω t) = glhs (prefixProj (t + 1) ω) := fun ω ↦ by
    have hinit : Fin.init (prefixProj (t + 1) ω) = prefixProj t ω := funext fun _ ↦ rfl
    simpa only [glhs, g, hinit, prefixProj_apply, Fin.val_last] using
      dependsOnPrefix_eq_comp_prefixProj (hΦ (ω t)) ω
  have hrhs : ∀ ω, (n : ℝ)⁻¹ * ∑ j : Fin n, Φ ω j = grhs (prefixProj t ω) := fun ω ↦
    congrArg ((n : ℝ)⁻¹ * ·)
      (sum_congr rfl fun j _ ↦ dependsOnPrefix_eq_comp_prefixProj (hΦ j) ω)
  have hlhs_int : (∫ ω, Φ ω (ω t) ∂aomIndexMeasure n) =
      ∫ ω, glhs (prefixProj (t + 1) ω) ∂aomIndexMeasure n :=
    integral_congr_ae (ae_of_all _ hlhs)
  have hrhs_int : (∫ ω, ((n : ℝ)⁻¹ * ∑ j : Fin n, Φ ω j) ∂aomIndexMeasure n) =
      ∫ ω, grhs (prefixProj t ω) ∂aomIndexMeasure n :=
    integral_congr_ae (ae_of_all _ hrhs)
  rw [hlhs_int, hrhs_int, integral_comp_prefixProj_eq_sum hn (t + 1) glhs,
    integral_comp_prefixProj_eq_sum hn t grhs]
  have hsum : (∑ v : Fin (t + 1) → Fin n, glhs v) =
      ∑ u : Fin t → Fin n, ∑ j : Fin n, g u j := by
    dsimp only [glhs]
    rw [← (Fin.snocEquiv (fun _i : Fin (t + 1) ↦ Fin n)).sum_comp]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.init_snoc, Fin.snoc_last]
    rw [Fintype.sum_prod_type, sum_comm]
  dsimp only [grhs]
  rw [hsum, pow_succ, ← mul_sum, ← mul_assoc, mul_comm (((n : ℝ)⁻¹) ^ t) (n : ℝ)⁻¹, mul_assoc]

/-- Conditional one-step expectation averaging on `(aomIndexMeasure n)[|E]`: for any event `E`
determined by prefix `t₀` (`t₀ ≤ t`) and any `Ψ · j` determined by prefix `t`, `ω t` is
conditionally uniform on `Fin n` given `E`. -/
theorem cond_integral_step_eq_sum {n : ℕ} (hn : 0 < n) {t₀ t : ℕ} (ht : t₀ ≤ t)
    {E : Set (ℕ → Fin n)} (hE : DependsOnPrefix t₀ (fun ω ↦ ω ∈ E))
    {Ψ : (ℕ → Fin n) → Fin n → ℝ} (hΨ : ∀ j : Fin n, DependsOnPrefix t (fun ω ↦ Ψ ω j)) :
    (∫ ω, Ψ ω (ω t) ∂(aomIndexMeasure n)[|E]) =
      ∫ ω, ((n : ℝ)⁻¹ * ∑ j : Fin n, Ψ ω j) ∂(aomIndexMeasure n)[|E] := by
  let Φ : (ℕ → Fin n) → Fin n → ℝ := fun ω j ↦ E.indicator (fun ω' ↦ Ψ ω' j) ω
  have hEt : DependsOnPrefix t (fun ω ↦ ω ∈ E) := hE.mono ht
  have hΦ : ∀ j : Fin n, DependsOnPrefix t (fun ω ↦ Φ ω j) := fun j ω ω' hω ↦ by
    have hmem : (ω ∈ E) = (ω' ∈ E) := hEt ω ω' hω
    by_cases h : ω ∈ E
    · have h' : ω' ∈ E := hmem ▸ h; simp [Φ, h, h', hΨ j ω ω' hω]
    · have h' : ω' ∉ E := fun hc ↦ h (hmem.symm ▸ hc); simp [Φ, h, h']
  have hind_lhs : (fun ω ↦ Φ ω (ω t)) = E.indicator (fun ω ↦ Ψ ω (ω t)) :=
    funext fun ω ↦ by by_cases h : ω ∈ E <;> simp [Φ, h]
  have hind_rhs : (fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, Φ ω j) =
      E.indicator (fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, Ψ ω j) :=
    funext fun ω ↦ by by_cases h : ω ∈ E <;> simp [Φ, h]
  have hset : (∫ ω in E, Ψ ω (ω t) ∂aomIndexMeasure n) =
      ∫ ω in E, ((n : ℝ)⁻¹ * ∑ j : Fin n, Ψ ω j) ∂aomIndexMeasure n := by
    rw [← integral_indicator hE.measurableSet, ← integral_indicator hE.measurableSet,
      ← hind_lhs, ← hind_rhs]
    exact integral_step_eq_sum_aomIndexMeasure hn hΦ
  change (∫ ω, Ψ ω (ω t) ∂((aomIndexMeasure n E)⁻¹ • (aomIndexMeasure n).restrict E)) =
    ∫ ω, ((n : ℝ)⁻¹ * ∑ j : Fin n, Ψ ω j)
      ∂((aomIndexMeasure n E)⁻¹ • (aomIndexMeasure n).restrict E)
  rw [integral_smul_measure, integral_smul_measure, hset]

/-- Conditional one-step linear recurrence template under single-coordinate perturbation: valid for
all `0 < n` (including `n = 1` and zero-probability events `E`) whenever `0 ≤ C`. -/
theorem cond_integral_step_le_of_differAtOne {n : ℕ} (hn : 0 < n) (iStar : Fin n)
    {t₀ t : ℕ} (ht : t₀ ≤ t) {E : Set (ℕ → Fin n)} (hE : DependsOnPrefix t₀ (fun ω ↦ ω ∈ E))
    {Ψ : (ℕ → Fin n) → Fin n → ℝ} (hΨ : ∀ j : Fin n, DependsOnPrefix t (fun ω ↦ Ψ ω j))
    {X Y : (ℕ → Fin n) → ℝ} (hX : DependsOnPrefix t X) (hY : DependsOnPrefix t Y)
    {A B C : ℝ} (hC : 0 ≤ C)
    (hsame : ∀ ω (j : Fin n), j ≠ iStar → Ψ ω j ≤ A * X ω + B * Y ω)
    (hdiff : ∀ ω, Ψ ω iStar ≤ C) :
    (∫ ω, Ψ ω (ω t) ∂(aomIndexMeasure n)[|E]) ≤
      (1 - 1 / (n : ℝ)) *
          (A * ∫ ω, X ω ∂(aomIndexMeasure n)[|E] + B * ∫ ω, Y ω ∂(aomIndexMeasure n)[|E]) +
        (1 / (n : ℝ)) * C := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [cond_integral_step_eq_sum hn ht hE hΨ]
  have hpt : ∀ ω, (n : ℝ)⁻¹ * ∑ j : Fin n, Ψ ω j ≤
      (1 - 1 / (n : ℝ)) * (A * X ω + B * Y ω) + (1 / (n : ℝ)) * C := fun ω ↦ by
    have hsplit : ∑ j : Fin n, Ψ ω j = Ψ ω iStar + ∑ j ∈ Finset.univ.erase iStar, Ψ ω j :=
      (add_sum_erase Finset.univ (fun j ↦ Ψ ω j) (mem_univ iStar)).symm
    have herase : ∑ j ∈ Finset.univ.erase iStar, Ψ ω j ≤
        ((n : ℝ) - 1) * (A * X ω + B * Y ω) := by
      calc ∑ j ∈ Finset.univ.erase iStar, Ψ ω j
        _ ≤ ∑ _j ∈ Finset.univ.erase iStar, (A * X ω + B * Y ω) :=
            sum_le_sum fun j hj ↦ hsame ω j (ne_of_mem_erase hj)
        _ = ((Finset.univ.erase iStar).card : ℝ) * (A * X ω + B * Y ω) := by
            simp only [sum_const, nsmul_eq_mul]
        _ = ((n : ℝ) - 1) * (A * X ω + B * Y ω) := by
            rw [card_erase_of_mem (mem_univ iStar), card_univ, Fintype.card_fin,
              Nat.cast_sub hn, Nat.cast_one]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    calc (n : ℝ)⁻¹ * ∑ j : Fin n, Ψ ω j
      _ ≤ (n : ℝ)⁻¹ * (C + ((n : ℝ) - 1) * (A * X ω + B * Y ω)) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (add_le_add (hdiff ω) herase) (inv_nonneg.mpr hn_pos.le)
      _ = (1 - 1 / (n : ℝ)) * (A * X ω + B * Y ω) + (1 / (n : ℝ)) * C := by
          field_simp [hn_ne]; ring
  have hint_lhs : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, Ψ ω j) (aomIndexMeasure n)[|E] :=
    Integrable.const_mul (integrable_finsetSum _ fun j _ ↦ (hΨ j).integrable _) _
  have hX_int : Integrable X (aomIndexMeasure n)[|E] := hX.integrable _
  have hY_int : Integrable Y (aomIndexMeasure n)[|E] := hY.integrable _
  have hlin_int : Integrable (fun ω ↦ A * X ω + B * Y ω) (aomIndexMeasure n)[|E] :=
    (hX_int.const_mul A).add (hY_int.const_mul B)
  calc (∫ ω, ((n : ℝ)⁻¹ * ∑ j : Fin n, Ψ ω j) ∂(aomIndexMeasure n)[|E])
    _ ≤ ∫ ω, ((1 - 1 / (n : ℝ)) * (A * X ω + B * Y ω) + (1 / (n : ℝ)) * C)
          ∂(aomIndexMeasure n)[|E] :=
        integral_mono hint_lhs ((hlin_int.const_mul _).add (integrable_const _)) hpt
    _ = (1 - 1 / (n : ℝ)) *
          (A * ∫ ω, X ω ∂(aomIndexMeasure n)[|E] + B * ∫ ω, Y ω ∂(aomIndexMeasure n)[|E]) +
          ((aomIndexMeasure n)[|E]).real Set.univ * ((1 / (n : ℝ)) * C) := by
        rw [integral_add (hlin_int.const_mul _) (integrable_const _), integral_const_mul,
          integral_add (hX_int.const_mul A) (hY_int.const_mul B), integral_const_mul,
          integral_const_mul, integral_const, smul_eq_mul]
    _ ≤ (1 - 1 / (n : ℝ)) *
          (A * ∫ ω, X ω ∂(aomIndexMeasure n)[|E] + B * ∫ ω, Y ω ∂(aomIndexMeasure n)[|E]) +
          (1 / (n : ℝ)) * C := by
        have hmul := mul_le_mul_of_nonneg_right
          (measureReal_le_one (μ := (aomIndexMeasure n)[|E]) (s := Set.univ))
          (mul_nonneg (by positivity) hC : 0 ≤ (1 / (n : ℝ)) * C)
        linarith

end PrefixAndEvents

/-! ### Supportive Lemma 4: Lipschitz property of coordinatewise inverse square-root -/

section Lemma4

variable {Z : Type*} {d : ℕ}

/-- Coordinatewise domination `|u_j| ≤ c |w_j|` implies Euclidean norm bound `‖u‖ ≤ c ‖w‖`. -/
theorem norm_le_mul_norm_of_coord_le {u w : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j : Fin d, |u.ofLp j| ≤ c * |w.ofLp j|) : ‖u‖ ≤ c * ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg u) (mul_nonneg hc (norm_nonneg w)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa [mul_pow, sq_abs] using (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hc (abs_nonneg _))).mpr (h j)

/-- Scalar inverse square-root Lipschitz bound on `[γ, ∞)` (`γ > 0`). -/
theorem abs_inv_sqrt_sub_le {a b γ : ℝ} (hγ : 0 < γ) (ha : γ ≤ a) (hb : γ ≤ b) :
    |1 / Real.sqrt a - 1 / Real.sqrt b| ≤ 1 / (2 * Real.sqrt γ * γ) * |a - b| := by
  have ha_pos : 0 < a := hγ.trans_le ha
  have hb_pos : 0 < b := hγ.trans_le hb
  have hsq_γ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hsq_a : Real.sqrt γ ≤ Real.sqrt a := Real.sqrt_le_sqrt ha
  have hsq_b : Real.sqrt γ ≤ Real.sqrt b := Real.sqrt_le_sqrt hb
  let denom := Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)
  have hdenom_ge : 2 * Real.sqrt γ * γ ≤ denom := by
    have hprod : γ ≤ Real.sqrt a * Real.sqrt b :=
      (Real.mul_self_sqrt hγ.le).symm.trans_le
        (mul_le_mul hsq_a hsq_b hsq_γ.le (hsq_γ.trans_le hsq_a).le)
    calc 2 * Real.sqrt γ * γ = γ * (2 * Real.sqrt γ) := by ring
      _ ≤ (Real.sqrt a * Real.sqrt b) * (Real.sqrt a + Real.sqrt b) :=
          mul_le_mul hprod (by linarith) (by positivity) (by positivity)
  have hdenom_pos : 0 < denom := lt_of_lt_of_le (by positivity) hdenom_ge
  have hid : (1 / Real.sqrt a - 1 / Real.sqrt b) * denom = b - a := by
    have hsa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
    have hsb_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
    dsimp only [denom]
    calc (1 / Real.sqrt a - 1 / Real.sqrt b) *
            (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b))
      _ = (Real.sqrt b - Real.sqrt a) * (Real.sqrt a + Real.sqrt b) := by
          field_simp [hsa_ne, hsb_ne]
      _ = (Real.sqrt b) ^ 2 - (Real.sqrt a) ^ 2 := by ring
      _ = b - a := by rw [Real.sq_sqrt hb_pos.le, Real.sq_sqrt ha_pos.le]
  have habs_eq : |1 / Real.sqrt a - 1 / Real.sqrt b| = |a - b| / denom := by
    rw [eq_div_iff hdenom_pos.ne', ← abs_of_pos hdenom_pos, ← abs_mul, hid, abs_sub_comm]
  rw [habs_eq, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hdenom_ge

/-- Supportive Lemma 4 (repaired exponent): for $v, v' \ge \mathrm{lam1}$ with
$0 < \mathrm{lam1} + \epsilon$,
$\|(v + \epsilon)^{-1/2} - (v' + \epsilon)^{-1/2}\|_2 \le
\frac{1}{2\sqrt{\mathrm{lam1} + \epsilon}(\mathrm{lam1} + \epsilon)} \|v - v'\|_2$. -/
theorem norm_vecInvSqrtEps_sub_le {ε lam1 : ℝ} (hlam : 0 < lam1 + ε)
    {v v' : EuclideanSpace ℝ (Fin d)} (hv : ∀ j : Fin d, lam1 ≤ v.ofLp j)
    (hv' : ∀ j : Fin d, lam1 ≤ v'.ofLp j) :
    ‖vecInvSqrtEps ε v - vecInvSqrtEps ε v'‖ ≤
      1 / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε)) * ‖v - v'‖ :=
  norm_le_mul_norm_of_coord_le (by positivity) fun j ↦ by
    simpa [PiLp.sub_apply, vecInvSqrtEps_ofLp, add_sub_add_right_eq_sub] using
      abs_inv_sqrt_sub_le hlam (a := v.ofLp j + ε) (b := v'.ofLp j + ε)
        (by linarith [hv j]) (by linarith [hv' j])

/-- Trajectory specialization of Supportive Lemma 4 along `aomTraj` at step `t + 1`. -/
theorem norm_vecInvSqrtEps_aomTraj_sub_le {n : ℕ} (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {S S' : Fin n → Z}
    {lam1 lam2 : ℝ}
    (hbnd : HasSecondMomentBounds (aomTraj η β ε f init S) (aomTraj η β ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) (ω : ℕ → Fin n) (t : ℕ) :
    ‖vecInvSqrtEps ε (aomTraj η β ε f init S ω (t + 1)).2 -
        vecInvSqrtEps ε (aomTraj η β ε f init S' ω (t + 1)).2‖ ≤
      1 / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε)) *
        secondMomentDist (aomTraj η β ε f init S) (aomTraj η β ε f init S') ω (t + 1) :=
  secondMomentDist_def (aomTraj η β ε f init S) (aomTraj η β ε f init S') ω (t + 1) ▸
    norm_vecInvSqrtEps_sub_le hlam
      (fun j ↦ (hbnd.2.2 ω (t + 1) j (Nat.succ_le_succ (Nat.zero_le t))).1)
      (fun j ↦ (hbnd.2.2 ω (t + 1) j (Nat.succ_le_succ (Nat.zero_le t))).2.2.1)

end Lemma4

/-! ### Lemma 2: Conditional expectation decomposition of loss stability -/

section Lemma2

variable {Z : Type*} {d : ℕ}

private lemma setIntegral_le_cond_integral {n : ℕ} [NeZero n] {E : Set (ℕ → Fin n)}
    {g : (ℕ → Fin n) → ℝ} (hg_nn : ∀ ω, 0 ≤ g ω) :
    (∫ ω in E, g ω ∂aomIndexMeasure n) ≤ ∫ ω, g ω ∂(aomIndexMeasure n)[|E] := by
  let ν := aomIndexMeasure n
  by_cases hE0 : ν E = 0
  · rw [Measure.restrict_eq_zero.mpr hE0, integral_zero_measure]; exact integral_nonneg hg_nn
  · have hinv : ν.real E * ((ν E)⁻¹).toReal = 1 := by
      rw [measureReal_def, ← ENNReal.toReal_mul, ENNReal.mul_inv_cancel hE0 (measure_ne_top ν E),
        ENNReal.toReal_one]
    have hcond_eq : (∫ ω, g ω ∂ν[|E]) = ((ν E)⁻¹).toReal * ∫ ω in E, g ω ∂ν := by
      change (∫ ω, g ω ∂((ν E)⁻¹ • ν.restrict E)) = _; rw [integral_smul_measure, smul_eq_mul]
    calc (∫ ω in E, g ω ∂ν)
      _ = ν.real E * ∫ ω, g ω ∂ν[|E] := by rw [hcond_eq, ← mul_assoc, hinv, one_mul]
      _ ≤ 1 * ∫ ω, g ω ∂ν[|E] :=
          mul_le_mul_of_nonneg_right measureReal_le_one (integral_nonneg hg_nn)
      _ = ∫ ω, g ω ∂ν[|E] := one_mul _

/-- General prefix-adapted form of Lemma 2: applicable to both `aomTraj`
and `adamwTraj` and any prefix-`t₀` conditioning event `E ⊇ noHitEvent iStar t₀`. -/
theorem integral_abs_loss_sub_le_of_subset {n : ℕ} (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L M : ℝ}
    (hf_lip : IsSmoothLipschitzLoss f μ L) (hf_bdd : IsBoundedLoss f M)
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {iStar : Fin n} {t₀ T : ℕ} {E : Set (ℕ → Fin n)}
    (hT1 : DependsOnPrefix T (fun ω ↦ (traj ω T).1))
    (hT2 : DependsOnPrefix T (fun ω ↦ (traj' ω T).1))
    (hE : DependsOnPrefix t₀ (fun ω ↦ ω ∈ E)) (hsub : noHitEvent iStar t₀ ⊆ E) (z : Z) :
    (∫ ω, |f (traj ω T).1 z - f (traj' ω T).1 z| ∂aomIndexMeasure n) ≤
      2 * M * ((t₀ : ℝ) / (n : ℝ)) +
        μ * ∫ ω, paramDist traj traj' ω T ∂(aomIndexMeasure n)[|E] := by
  have : NeZero n := ⟨hn.ne'⟩
  let g : (ℕ → Fin n) → ℝ := fun ω ↦ |f (traj ω T).1 z - f (traj' ω T).1 z|
  have hg_dep : DependsOnPrefix T g := fun ω ω' hω ↦ by
    have e1 : (traj ω T).1 = (traj ω' T).1 := hT1 ω ω' hω
    have e2 : (traj' ω T).1 = (traj' ω' T).1 := hT2 ω ω' hω
    dsimp only [g]; rw [e1, e2]
  have hg_int : Integrable g (aomIndexMeasure n) := hg_dep.integrable _
  have hδ_dep : DependsOnPrefix T (fun ω ↦ paramDist traj traj' ω T) := fun ω ω' hω ↦ by
    have e1 : (traj ω T).1 = (traj ω' T).1 := hT1 ω ω' hω
    have e2 : (traj' ω T).1 = (traj' ω' T).1 := hT2 ω ω' hω
    simp only [paramDist_def, e1, e2]
  rw [← integral_add_compl hE.measurableSet hg_int]
  have h1 : (∫ ω in E, g ω ∂aomIndexMeasure n) ≤
      μ * ∫ ω, paramDist traj traj' ω T ∂(aomIndexMeasure n)[|E] := by
    calc (∫ ω in E, g ω ∂aomIndexMeasure n)
      _ ≤ ∫ ω in E, (μ * paramDist traj traj' ω T) ∂aomIndexMeasure n :=
          integral_mono hg_int.integrableOn ((hδ_dep.integrable _).const_mul μ).integrableOn
            fun ω ↦ paramDist_def traj traj' ω T ▸ hf_lip.2.2.2.1 z _ _
      _ = μ * ∫ ω in E, paramDist traj traj' ω T ∂aomIndexMeasure n := integral_const_mul _ _
      _ ≤ μ * ∫ ω, paramDist traj traj' ω T ∂(aomIndexMeasure n)[|E] :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_cond_integral fun ω ↦ paramDist_def traj traj' ω T ▸ norm_nonneg _)
            hf_lip.1
  have h2 : (∫ ω in Eᶜ, g ω ∂aomIndexMeasure n) ≤ 2 * M * ((t₀ : ℝ) / (n : ℝ)) := by
    have hgbdd : ∀ ω, g ω ≤ 2 * M := fun ω ↦
      (abs_sub _ _).trans (by linarith [hf_bdd.2 (traj ω T).1 z, hf_bdd.2 (traj' ω T).1 z])
    have hEc : (aomIndexMeasure n).real Eᶜ ≤ (t₀ : ℝ) / (n : ℝ) :=
      (measureReal_mono (compl_subset_compl.mpr hsub)).trans
        (measureReal_compl_noHitEvent_le hn iStar t₀)
    calc (∫ ω in Eᶜ, g ω ∂aomIndexMeasure n)
      _ ≤ ∫ _ω in Eᶜ, (2 * M) ∂aomIndexMeasure n :=
          integral_mono hg_int.integrableOn (integrable_const _).integrableOn hgbdd
      _ = 2 * M * (aomIndexMeasure n).real Eᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * M * ((t₀ : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hEc (by linarith [hf_bdd.1])
  linarith

/-- Lemma 2 for `aomTraj` and `condParamDist`. -/
theorem integral_abs_loss_sub_le_condParamDist {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L M : ℝ}
    (hf_lip : IsSmoothLipschitzLoss f μ L) (hf_bdd : IsBoundedLoss f M)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar) (t₀ T : ℕ) (z : Z) :
    (∫ ω, |f (aomTraj η β ε f init S ω T).1 z - f (aomTraj η β ε f init S' ω T).1 z|
        ∂aomIndexMeasure n) ≤
      2 * M * ((t₀ : ℝ) / (n : ℝ)) +
        μ * condParamDist (aomTraj η β ε f init S) (aomTraj η β ε f init S') t₀ T :=
  condParamDist_def (aomTraj η β ε f init S) (aomTraj η β ε f init S') t₀ T ▸
    integral_abs_loss_sub_le_of_subset hn hf_lip hf_bdd
      ((dependsOnPrefix_aomTraj η β ε f init S T).comp Prod.fst)
      ((dependsOnPrefix_aomTraj η β ε f init S' T).comp Prod.fst)
      ((dependsOnPrefix_aomTraj η β ε f init S t₀).mem_zeroParamDistEvent
        (dependsOnPrefix_aomTraj η β ε f init S' t₀))
      ((noHitEvent_subset_zeroStateDistEvent fun _ω hω ↦
        aomTraj_eq_of_mem_noHitEvent η β ε f init hS hω t₀ le_rfl).trans
        (zeroStateDistEvent_subset_zeroParamDistEvent _ _ t₀)) z

/-- Lemma 2 for `aomTraj` conditioned on `zeroStateDistEvent`. -/
theorem integral_abs_loss_sub_le_stateCondParamDist {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L M : ℝ}
    (hf_lip : IsSmoothLipschitzLoss f μ L) (hf_bdd : IsBoundedLoss f M)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar) (t₀ T : ℕ) (z : Z) :
    (∫ ω, |f (aomTraj η β ε f init S ω T).1 z - f (aomTraj η β ε f init S' ω T).1 z|
        ∂aomIndexMeasure n) ≤
      2 * M * ((t₀ : ℝ) / (n : ℝ)) +
        μ * stateCondParamDist (aomTraj η β ε f init S) (aomTraj η β ε f init S') t₀ T :=
  stateCondParamDist_def (aomTraj η β ε f init S) (aomTraj η β ε f init S') t₀ T ▸
    integral_abs_loss_sub_le_of_subset hn hf_lip hf_bdd
      ((dependsOnPrefix_aomTraj η β ε f init S T).comp Prod.fst)
      ((dependsOnPrefix_aomTraj η β ε f init S' T).comp Prod.fst)
      ((dependsOnPrefix_aomTraj η β ε f init S t₀).mem_zeroStateDistEvent
        (dependsOnPrefix_aomTraj η β ε f init S' t₀))
      (noHitEvent_subset_zeroStateDistEvent fun _ω hω ↦
        aomTraj_eq_of_mem_noHitEvent η β ε f init hS hω t₀ le_rfl) z

/-- Lemma 2 for `aomTraj` conditioned on `noHitEvent iStar t₀`. -/
theorem integral_abs_loss_sub_le_noHitCondParamDist {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L M : ℝ}
    (hf_lip : IsSmoothLipschitzLoss f μ L) (hf_bdd : IsBoundedLoss f M)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (S S' : Fin n → Z) (iStar : Fin n) (t₀ T : ℕ) (z : Z) :
    (∫ ω, |f (aomTraj η β ε f init S ω T).1 z - f (aomTraj η β ε f init S' ω T).1 z|
        ∂aomIndexMeasure n) ≤
      2 * M * ((t₀ : ℝ) / (n : ℝ)) +
        μ * noHitCondParamDist (aomTraj η β ε f init S) (aomTraj η β ε f init S') iStar t₀ T :=
  noHitCondParamDist_def (aomTraj η β ε f init S) (aomTraj η β ε f init S') iStar t₀ T ▸
    integral_abs_loss_sub_le_of_subset hn hf_lip hf_bdd
      ((dependsOnPrefix_aomTraj η β ε f init S T).comp Prod.fst)
      ((dependsOnPrefix_aomTraj η β ε f init S' T).comp Prod.fst)
      (dependsOnPrefix_mem_noHitEvent iStar t₀) Subset.rfl z

end Lemma2

end Papers.arxiv_2211_03970
