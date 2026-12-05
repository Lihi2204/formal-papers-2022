module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Neely, "Random Variables with
   Measurability Constraints with Application to Opportunistic Scheduling", arXiv:2207.02345,
   https://arxiv.org/abs/2207.02345. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2207_02345.Representation

import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Causal Stochastic Control Policies and Measurable Choice

This module formalizes the causal stochastic control theory for Michael J. Neely, *Random Variables
with Measurability Constraints with Application to Opportunistic Scheduling* (`arXiv:2207.02345`,
Section I-A and Section IV before IV-A), proved under standard Lean axioms.

Given a state sequence `S : ℕ → Ω → Ω_S`, a randomization $\sigma$-algebra `G : MeasurableSpace Ω`,
and a set-valued constraint `C : Ω_S → Set Ω_X`, we characterize all causally measurable
constrained decision sequences `X : ℕ → Ω → Ω_X` (satisfying `IsCausalMeasurable S G X` and
`∀ k ω, X k ω ∈ C (S k ω)`):
1. First via "boiled" `[0, 1]`-valued state encodings `θ k : Ω_S → unitInterval` and a single
   `G`-measurable randomization `R : Ω → unitInterval`.
2. Next via state-history measurable functions `g k (S 0, …, S k, R)`.
3. Next by instantiating `HasMeasurableChoice` and `IsMeasurableConstraintGraph` on countable
   discrete state spaces and on resource-allocation reward graphs `p ↦ (p, f (s, p))`.
4. Finally by proving the full equivalence with constrained causal policies `v k (S 0, …, S k, R)`
   taking values strictly inside `C (S k)` everywhere on the state-history domain.

## Main declarations

- **Boiled `[0, 1]` causal representation**:
  `isCausalMeasurable_iff_exists_boiled_rep`,
  `isCausalMeasurable_iff_exists_boiled_rep_of_nonempty`,
  `isCausalMeasurable_and_mem_iff_exists_boiled_rep`,
  `isCausalMeasurable_and_mem_iff_exists_boiled_rep_of_nonempty`.
- **State-history causal representation**:
  `isCausalMeasurable_and_mem_iff_exists_history_rep`,
  `isCausalMeasurable_and_mem_iff_exists_history_rep_of_nonempty`.
- **Concrete instantiations of measurable choice and constraint graph measurability**:
  `hasMeasurableChoice_and_isMeasurableConstraintGraph_of_countable_discrete`,
  `resourceRewardConstraint`, `resourceRewardConstraint_def`, `mem_resourceRewardConstraint_iff`,
  `hasMeasurableChoice_resourceRewardConstraint`,
  `hasMeasurableChoice_resourceRewardConstraint_of_zero_mem`,
  `isMeasurableConstraintGraph_resourceRewardConstraint`,
  `hasMeasurableChoice_and_isMeasurableConstraintGraph_resourceRewardConstraint`.
- **Full constrained policy characterization**:
  `isCausalMeasurable_and_mem_iff_exists_policy`.

## Source correspondence

- `random-variable-representation17.tex`:
  - Section I-A (lines 119–144, Equations `\eqref{eq:causal-measurable}`–`\eqref{eq:over-boil}`):
    boiled `[0, 1]` causal policy characterization:
    `isCausalMeasurable_iff_exists_boiled_rep`,
    `isCausalMeasurable_and_mem_iff_exists_boiled_rep`.
  - Section IV (lines 568–585, Equations `\eqref{eq:control1}`–`\eqref{eq:Xg}`):
    boiled and state-history causal representations:
    `isCausalMeasurable_and_mem_iff_exists_boiled_rep`,
    `isCausalMeasurable_and_mem_iff_exists_history_rep`.
  - Section IV (lines 588–608, Assumptions 1–2 and Equation `\eqref{eq:example-12}`):
    countable discrete and resource-reward instantiations:
    `hasMeasurableChoice_and_isMeasurableConstraintGraph_of_countable_discrete`,
    `resourceRewardConstraint`, `hasMeasurableChoice_resourceRewardConstraint`,
    `hasMeasurableChoice_resourceRewardConstraint_of_zero_mem`,
    `isMeasurableConstraintGraph_resourceRewardConstraint`,
    `hasMeasurableChoice_and_isMeasurableConstraintGraph_resourceRewardConstraint`.
  - Section IV (lines 611–638, Lemma 4 and Equations `\eqref{eq:desired-v}`–`\eqref{eq:Xv}`):
    constrained causal policy characterization:
    `isCausalMeasurable_and_mem_iff_exists_policy`.
-/

public section

open scoped MeasureTheory

namespace Papers.arxiv_2207_02345

/-! ### Private causal sigma-algebra and product helpers -/

/-- Index family `ℕ ⊕ Unit` for state coordinates `Sum.inl n` and randomization `Sum.inr ()`. -/
@[instance_reducible]
private def causalIdxSigma {Ω Ω_S : Type*} [mS : MeasurableSpace Ω_S]
    (S : ℕ → Ω → Ω_S) (G : MeasurableSpace Ω) : ℕ ⊕ Unit → MeasurableSpace Ω
  | Sum.inl n => mS.comap (S n)
  | Sum.inr () => G

/-- Subset of `ℕ ⊕ Unit` active up to step `k : ℕ`: state times `n ≤ k` plus `Sum.inr ()`. -/
private def causalIdxSub (k : ℕ) : Set (ℕ ⊕ Unit) :=
  (Sum.inl '' {n : ℕ | n ≤ k}) ∪ {Sum.inr ()}

private theorem causalSigma_eq_iSup_subtype {Ω Ω_S : Type*} [MeasurableSpace Ω_S]
    (S : ℕ → Ω → Ω_S) (G : MeasurableSpace Ω) (k : ℕ) :
    causalSigma S G k = ⨆ j : causalIdxSub k, causalIdxSigma S G j.1 := by
  rw [causalSigma_def]
  apply le_antisymm
  · refine sup_le (iSup_le fun i ↦ ?_) ?_
    · have hi : Sum.inl i.1 ∈ causalIdxSub k :=
        Or.inl ⟨i.1, Nat.lt_succ_iff.mp i.2, rfl⟩
      exact le_iSup (fun j : causalIdxSub k ↦ causalIdxSigma S G j.1) ⟨Sum.inl i.1, hi⟩
    · have hr : Sum.inr () ∈ causalIdxSub k := Or.inr rfl
      exact le_iSup (fun j : causalIdxSub k ↦ causalIdxSigma S G j.1) ⟨Sum.inr (), hr⟩
  · refine iSup_le fun j ↦ ?_
    rcases j with ⟨j, hj⟩
    rcases hj with ⟨n, hn, rfl⟩ | rfl
    · exact le_sup_of_le_left
        (le_iSup (fun i : Fin (k + 1) ↦ (inferInstance : MeasurableSpace Ω_S).comap (S i))
          ⟨n, Nat.lt_succ_of_le hn⟩)
    · exact le_sup_right

/-- Measurable packing of `(y, r) : (Fin (k + 1) → unitInterval) × unitInterval` into any
coordinate slice `J₀ ⊆ causalIdxSub k`. -/
private noncomputable def packBoiledSlice {k : ℕ} {J₀ : Set (ℕ ⊕ Unit)} :
    ((Fin (k + 1) → unitInterval) × unitInterval) → (J₀ → unitInterval) :=
  fun p j ↦
    match j.1 with
    | Sum.inl n =>
      if hn : n ≤ k then p.1 ⟨n, Nat.lt_succ_of_le hn⟩ else 0
    | Sum.inr () => p.2

private theorem measurable_packBoiledSlice {k : ℕ} {J₀ : Set (ℕ ⊕ Unit)} :
    Measurable (packBoiledSlice (k := k) (J₀ := J₀)) := by
  refine Measurable.of_eval fun j ↦ ?_
  dsimp only [packBoiledSlice]
  rcases hj : j.1 with n | u
  · by_cases hn : n ≤ k
    · simp only [hn, ↓reduceDIte]
      exact (measurable_pi_apply (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (k + 1))).comp measurable_fst
    · simp only [hn, ↓reduceDIte]
      exact measurable_const
  · cases u
    exact measurable_snd

private theorem packBoiledSlice_apply {Ω Ω_S : Type*} {k : ℕ} {J₀ : Set (ℕ ⊕ Unit)}
    (hJ₀ : J₀ ⊆ causalIdxSub k) (θ : ℕ → Ω_S → unitInterval) (S : ℕ → Ω → Ω_S)
    (R : Ω → unitInterval) (Y : ℕ ⊕ Unit → Ω → unitInterval)
    (hY_state : ∀ n ω, Y (Sum.inl n) ω = θ n (S n ω))
    (hY_rand : Y (Sum.inr ()) = R) (ω : Ω) :
    packBoiledSlice (k := k) (J₀ := J₀) (fun i : Fin (k + 1) ↦ θ i (S i ω), R ω) =
      fun j : J₀ ↦ Y j.1 ω := by
  ext j
  dsimp only [packBoiledSlice]
  rcases hj : j.1 with n | u
  · have hn : n ≤ k := by
      have hmem := hJ₀ j.2
      rw [hj] at hmem
      rcases hmem with ⟨m, hm, hmeq⟩ | hmem
      · cases hmeq
        exact hm
      · simp at hmem
    simp only [hn, ↓reduceDIte]
    exact congrArg Subtype.val (hY_state n ω).symm
  · cases u
    simp [hY_rand]

private theorem measurable_prod_state_rand_causalSigma {Ω Ω_S : Type*}
    [MeasurableSpace Ω_S] {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω}
    {R : Ω → unitInterval} (hR : Measurable[G] R) (k : ℕ) :
    Measurable[causalSigma S G k] (fun ω ↦ (fun i : Fin (k + 1) ↦ S i ω, R ω)) := by
  let _ : MeasurableSpace Ω := causalSigma S G k
  have hS_eval : Measurable (fun ω (i : Fin (k + 1)) ↦ S i ω) :=
    Measurable.of_eval fun i ↦ measurable_state_causalSigma_of_fin i
  have hR_causal : Measurable R := hR.mono le_causalSigma_right le_rfl
  exact hS_eval.prodMk hR_causal

/-! ### Boiled `[0, 1]` causal policy representation -/

/-- Boiled `[0, 1]` characterization of causal measurability without constraints: a decision
sequence `X : ℕ → Ω → Ω_X` into a nonempty standard Borel space is causally measurable with respect
to `(S, G)` if and only if there exist a single `G`-measurable `R : Ω → unitInterval`, measurable
state-boiling maps `θ k : Ω_S → unitInterval`, and measurable functions `h k` such that
`X k ω = h k (fun i ↦ θ i (S i ω), R ω)` for every `k` and `ω`. -/
theorem isCausalMeasurable_iff_exists_boiled_rep
    {Ω Ω_S Ω_X : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    [StandardBorelSpace Ω_X] [Nonempty Ω_X]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω} {X : ℕ → Ω → Ω_X} :
    IsCausalMeasurable S G X ↔
      ∃ (R : Ω → unitInterval) (θ : ℕ → Ω_S → unitInterval)
        (h : ∀ k : ℕ, ((Fin (k + 1) → unitInterval) × unitInterval) → Ω_X),
        Measurable[G] R ∧ (∀ k, Measurable (θ k)) ∧ (∀ k, Measurable (h k)) ∧
          ∀ (k : ℕ) (ω : Ω), X k ω = h k (fun i ↦ θ i (S i ω), R ω) := by
  refine ⟨fun hX ↦ ?_, ?_⟩
  · have hX_iSup : ∀ k : ℕ, Measurable[⨆ j : causalIdxSub k, causalIdxSigma S G j.1] (X k) := by
      intro k
      rw [← causalSigma_eq_iSup_subtype]
      exact hX.measurable_step k
    obtain ⟨Y, hY_meas, hrep⟩ :=
      (forall_measurable_iSup_subtype_iff_exists_unitInterval_rep
        (K := ℕ) (V := fun _ ↦ Ω_X) (causalIdxSigma S G) causalIdxSub X).mp hX_iSup
    have hY_inl : ∀ n : ℕ, ∃ θn : Ω_S → unitInterval, Measurable θn ∧ Y (Sum.inl n) = θn ∘ S n :=
      fun n ↦ (hY_meas (Sum.inl n)).exists_eq_measurable_comp
    choose θ hθ_meas hY_eq using hY_inl
    let R : Ω → unitInterval := Y (Sum.inr ())
    have hR_meas : Measurable[G] R := hY_meas (Sum.inr ())
    have hrep_k : ∀ k : ℕ, ∃ hk : ((Fin (k + 1) → unitInterval) × unitInterval) → Ω_X,
        Measurable hk ∧ ∀ ω : Ω, X k ω = hk (fun i ↦ θ i (S i ω), R ω) := by
      intro k
      obtain ⟨J₀, hJ₀_sub, -, h₀, hh₀_meas, hX_eq⟩ := hrep k
      let hk : ((Fin (k + 1) → unitInterval) × unitInterval) → Ω_X :=
        h₀ ∘ packBoiledSlice (k := k) (J₀ := J₀)
      refine ⟨hk, hh₀_meas.comp measurable_packBoiledSlice, fun ω ↦ ?_⟩
      rw [hX_eq ω]
      dsimp only [hk, Function.comp_apply]
      rw [packBoiledSlice_apply hJ₀_sub θ S R Y (fun n ω ↦ congr_fun (hY_eq n) ω) rfl ω]
    choose h hh_meas hX_rep using hrep_k
    exact ⟨R, θ, h, hR_meas, hθ_meas, hh_meas, hX_rep⟩
  · rintro ⟨R, θ, h, hR_meas, hθ_meas, hh_meas, hX_rep⟩
    rw [isCausalMeasurable_iff]
    intro k
    have hEq : X k = fun ω ↦ h k (fun i ↦ θ i (S i ω), R ω) := funext (hX_rep k)
    rw [hEq]
    let _ : MeasurableSpace Ω := causalSigma S G k
    have hθS : Measurable (fun ω (i : Fin (k + 1)) ↦ θ i (S i ω)) :=
      Measurable.of_eval fun i ↦ (hθ_meas i).comp (measurable_state_causalSigma_of_fin i)
    have hR_causal : Measurable R := hR_meas.mono le_causalSigma_right le_rfl
    exact (hh_meas k).comp (hθS.prodMk hR_causal)

/-- Variant of `isCausalMeasurable_iff_exists_boiled_rep` assuming `[Nonempty Ω]` in place of
`[Nonempty Ω_X]`. -/
theorem isCausalMeasurable_iff_exists_boiled_rep_of_nonempty
    {Ω Ω_S Ω_X : Type*} [Nonempty Ω] [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    [StandardBorelSpace Ω_X]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω} {X : ℕ → Ω → Ω_X} :
    IsCausalMeasurable S G X ↔
      ∃ (R : Ω → unitInterval) (θ : ℕ → Ω_S → unitInterval)
        (h : ∀ k : ℕ, ((Fin (k + 1) → unitInterval) × unitInterval) → Ω_X),
        Measurable[G] R ∧ (∀ k, Measurable (θ k)) ∧ (∀ k, Measurable (h k)) ∧
          ∀ (k : ℕ) (ω : Ω), X k ω = h k (fun i ↦ θ i (S i ω), R ω) := by
  have _ : Nonempty Ω_X := ⟨X 0 (Classical.arbitrary Ω)⟩
  exact isCausalMeasurable_iff_exists_boiled_rep

/-- Boiled `[0, 1]` characterization of causally measurable constrained policies:
`IsCausalMeasurable S G X ∧ ∀ k ω, X k ω ∈ C (S k ω)` holds if and only if there exist a
`G`-measurable `R : Ω → unitInterval`, measurable state-boiling maps `θ k : Ω_S → unitInterval`, and
measurable maps `h k` representing `X k ω = h k (fun i ↦ θ i (S i ω), R ω)` and satisfying
`h k (fun i ↦ θ i (S i ω), R ω) ∈ C (S k ω)` for every `k` and `ω`. -/
theorem isCausalMeasurable_and_mem_iff_exists_boiled_rep
    {Ω Ω_S Ω_X : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    [StandardBorelSpace Ω_X] [Nonempty Ω_X]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω} {C : Ω_S → Set Ω_X} {X : ℕ → Ω → Ω_X} :
    (IsCausalMeasurable S G X ∧ ∀ k ω, X k ω ∈ C (S k ω)) ↔
      ∃ (R : Ω → unitInterval) (θ : ℕ → Ω_S → unitInterval)
        (h : ∀ k : ℕ, ((Fin (k + 1) → unitInterval) × unitInterval) → Ω_X),
        Measurable[G] R ∧ (∀ k, Measurable (θ k)) ∧ (∀ k, Measurable (h k)) ∧
          (∀ (k : ℕ) (ω : Ω), X k ω = h k (fun i ↦ θ i (S i ω), R ω)) ∧
          (∀ (k : ℕ) (ω : Ω), h k (fun i ↦ θ i (S i ω), R ω) ∈ C (S k ω)) := by
  refine ⟨fun ⟨hX, hC⟩ ↦ ?_, ?_⟩
  · obtain ⟨R, θ, h, hR_meas, hθ_meas, hh_meas, hX_rep⟩ :=
      isCausalMeasurable_iff_exists_boiled_rep.mp hX
    refine ⟨R, θ, h, hR_meas, hθ_meas, hh_meas, hX_rep, fun k ω ↦ ?_⟩
    rw [← hX_rep k ω]
    exact hC k ω
  · rintro ⟨R, θ, h, hR_meas, hθ_meas, hh_meas, hX_rep, hmem⟩
    refine ⟨isCausalMeasurable_iff_exists_boiled_rep.mpr
      ⟨R, θ, h, hR_meas, hθ_meas, hh_meas, hX_rep⟩, fun k ω ↦ ?_⟩
    rw [hX_rep k ω]
    exact hmem k ω

/-- Variant of `isCausalMeasurable_and_mem_iff_exists_boiled_rep` assuming `[Nonempty Ω]` in place
of `[Nonempty Ω_X]`. -/
theorem isCausalMeasurable_and_mem_iff_exists_boiled_rep_of_nonempty
    {Ω Ω_S Ω_X : Type*} [Nonempty Ω] [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    [StandardBorelSpace Ω_X]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω} {C : Ω_S → Set Ω_X} {X : ℕ → Ω → Ω_X} :
    (IsCausalMeasurable S G X ∧ ∀ k ω, X k ω ∈ C (S k ω)) ↔
      ∃ (R : Ω → unitInterval) (θ : ℕ → Ω_S → unitInterval)
        (h : ∀ k : ℕ, ((Fin (k + 1) → unitInterval) × unitInterval) → Ω_X),
        Measurable[G] R ∧ (∀ k, Measurable (θ k)) ∧ (∀ k, Measurable (h k)) ∧
          (∀ (k : ℕ) (ω : Ω), X k ω = h k (fun i ↦ θ i (S i ω), R ω)) ∧
          (∀ (k : ℕ) (ω : Ω), h k (fun i ↦ θ i (S i ω), R ω) ∈ C (S k ω)) := by
  have _ : Nonempty Ω_X := ⟨X 0 (Classical.arbitrary Ω)⟩
  exact isCausalMeasurable_and_mem_iff_exists_boiled_rep

/-! ### State-history causal representation -/

/-- State-history characterization of causally measurable constrained policies:
`IsCausalMeasurable S G X ∧ ∀ k ω, X k ω ∈ C (S k ω)` holds if and only if there exist a
`G`-measurable `R : Ω → unitInterval` and measurable functions
`g k : ((Fin (k + 1) → Ω_S) × unitInterval) → Ω_X` such that
`X k ω = g k (fun i ↦ S i ω, R ω)` and `g k (fun i ↦ S i ω, R ω) ∈ C (S k ω)` for all `k` and
`ω`. -/
theorem isCausalMeasurable_and_mem_iff_exists_history_rep
    {Ω Ω_S Ω_X : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    [StandardBorelSpace Ω_X] [Nonempty Ω_X]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω} {C : Ω_S → Set Ω_X} {X : ℕ → Ω → Ω_X} :
    (IsCausalMeasurable S G X ∧ ∀ k ω, X k ω ∈ C (S k ω)) ↔
      ∃ (R : Ω → unitInterval)
        (g : ∀ k : ℕ, ((Fin (k + 1) → Ω_S) × unitInterval) → Ω_X),
        Measurable[G] R ∧ (∀ k, Measurable (g k)) ∧
          (∀ (k : ℕ) (ω : Ω), X k ω = g k (fun i ↦ S i ω, R ω)) ∧
          (∀ (k : ℕ) (ω : Ω), g k (fun i ↦ S i ω, R ω) ∈ C (S k ω)) := by
  refine ⟨fun hXC ↦ ?_, ?_⟩
  · obtain ⟨R, θ, h, hR_meas, hθ_meas, hh_meas, hX_rep, hmem⟩ :=
      isCausalMeasurable_and_mem_iff_exists_boiled_rep.mp hXC
    let g : ∀ k : ℕ, ((Fin (k + 1) → Ω_S) × unitInterval) → Ω_X :=
      fun k p ↦ h k (fun i ↦ θ i (p.1 i), p.2)
    have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦ by
      refine (hh_meas k).comp (Measurable.prodMk ?_ measurable_snd)
      exact Measurable.of_eval fun i ↦
        (hθ_meas i).comp ((measurable_pi_apply i).comp measurable_fst)
    exact ⟨R, g, hR_meas, hg_meas, hX_rep, hmem⟩
  · rintro ⟨R, g, hR_meas, hg_meas, hX_rep, hmem⟩
    refine ⟨isCausalMeasurable_iff.mpr fun k ↦ ?_, fun k ω ↦ ?_⟩
    · have hEq : X k = fun ω ↦ g k (fun i ↦ S i ω, R ω) := funext (hX_rep k)
      rw [hEq]
      let _ : MeasurableSpace Ω := causalSigma S G k
      exact (hg_meas k).comp (measurable_prod_state_rand_causalSigma hR_meas k)
    · rw [hX_rep k ω]
      exact hmem k ω

/-- Variant of `isCausalMeasurable_and_mem_iff_exists_history_rep` assuming `[Nonempty Ω]` in place
of `[Nonempty Ω_X]`. -/
theorem isCausalMeasurable_and_mem_iff_exists_history_rep_of_nonempty
    {Ω Ω_S Ω_X : Type*} [Nonempty Ω] [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    [StandardBorelSpace Ω_X]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω} {C : Ω_S → Set Ω_X} {X : ℕ → Ω → Ω_X} :
    (IsCausalMeasurable S G X ∧ ∀ k ω, X k ω ∈ C (S k ω)) ↔
      ∃ (R : Ω → unitInterval)
        (g : ∀ k : ℕ, ((Fin (k + 1) → Ω_S) × unitInterval) → Ω_X),
        Measurable[G] R ∧ (∀ k, Measurable (g k)) ∧
          (∀ (k : ℕ) (ω : Ω), X k ω = g k (fun i ↦ S i ω, R ω)) ∧
          (∀ (k : ℕ) (ω : Ω), g k (fun i ↦ S i ω, R ω) ∈ C (S k ω)) := by
  have _ : Nonempty Ω_X := ⟨X 0 (Classical.arbitrary Ω)⟩
  exact isCausalMeasurable_and_mem_iff_exists_history_rep

/-! ### Concrete instantiations of measurable choice and constraint graph measurability -/

/-- On a countable discrete measurable state space `Ω_S`, any correspondence `C : Ω_S → Set Ω_X`
with nonempty measurable fibers satisfies both `HasMeasurableChoice C` and
`IsMeasurableConstraintGraph C`. -/
theorem hasMeasurableChoice_and_isMeasurableConstraintGraph_of_countable_discrete
    {Ω_S Ω_X : Type*} [MeasurableSpace Ω_S] [DiscreteMeasurableSpace Ω_S] [Countable Ω_S]
    [MeasurableSpace Ω_X] {C : Ω_S → Set Ω_X}
    (hC_ne : ∀ s, (C s).Nonempty) (hC_meas : ∀ s, MeasurableSet (C s)) :
    HasMeasurableChoice C ∧ IsMeasurableConstraintGraph C :=
  ⟨HasMeasurableChoice.of_discrete hC_ne, IsMeasurableConstraintGraph.of_countable_discrete hC_meas⟩

/-- Constraint set of resource-reward pairs `(p, f (s, p))` for `p ∈ Ω_P` in Euclidean spaces
`EuclideanSpace ℝ (Fin a)` and `EuclideanSpace ℝ (Fin b)`. -/
def resourceRewardConstraint {Ω_S : Type*} {a b : ℕ}
    (Ω_P : Set (EuclideanSpace ℝ (Fin a)))
    (f : Ω_S × Ω_P → EuclideanSpace ℝ (Fin b)) (s : Ω_S) :
    Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :=
  {x | ∃ hp : x.1 ∈ Ω_P, x.2 = f (s, ⟨x.1, hp⟩)}

/-- Definitional unfolding of `resourceRewardConstraint`. -/
theorem resourceRewardConstraint_def {Ω_S : Type*} {a b : ℕ}
    (Ω_P : Set (EuclideanSpace ℝ (Fin a)))
    (f : Ω_S × Ω_P → EuclideanSpace ℝ (Fin b)) (s : Ω_S) :
    resourceRewardConstraint Ω_P f s =
      {x | ∃ hp : x.1 ∈ Ω_P, x.2 = f (s, ⟨x.1, hp⟩)} := by
  rfl

/-- Membership equivalence for `resourceRewardConstraint`. -/
@[simp, grind =]
theorem mem_resourceRewardConstraint_iff {Ω_S : Type*} {a b : ℕ}
    {Ω_P : Set (EuclideanSpace ℝ (Fin a))}
    {f : Ω_S × Ω_P → EuclideanSpace ℝ (Fin b)} {s : Ω_S}
    {x : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)} :
    x ∈ resourceRewardConstraint Ω_P f s ↔ ∃ hp : x.1 ∈ Ω_P, x.2 = f (s, ⟨x.1, hp⟩) := by
  rfl

/-- `resourceRewardConstraint Ω_P f` satisfies `HasMeasurableChoice` whenever `Ω_P` is nonempty and
`f` is measurable. -/
theorem hasMeasurableChoice_resourceRewardConstraint
    {Ω_S : Type*} [MeasurableSpace Ω_S] {a b : ℕ}
    {Ω_P : Set (EuclideanSpace ℝ (Fin a))} (hΩ_P_ne : Ω_P.Nonempty)
    {f : Ω_S × Ω_P → EuclideanSpace ℝ (Fin b)} (hf : Measurable f) :
    HasMeasurableChoice (resourceRewardConstraint Ω_P f) := by
  obtain ⟨p₀, hp₀⟩ := hΩ_P_ne
  refine hasMeasurableChoice_iff.mpr ⟨fun s ↦ (p₀, f (s, ⟨p₀, hp₀⟩)), ?_, fun s ↦ ⟨hp₀, rfl⟩⟩
  exact measurable_const.prodMk (hf.comp (measurable_id.prodMk measurable_const))

/-- Specialization of `hasMeasurableChoice_resourceRewardConstraint` with explicit choice
`ψ s = (0, f (s, 0))` when `0 ∈ Ω_P`. -/
theorem hasMeasurableChoice_resourceRewardConstraint_of_zero_mem
    {Ω_S : Type*} [MeasurableSpace Ω_S] {a b : ℕ}
    {Ω_P : Set (EuclideanSpace ℝ (Fin a))} (h0 : (0 : EuclideanSpace ℝ (Fin a)) ∈ Ω_P)
    {f : Ω_S × Ω_P → EuclideanSpace ℝ (Fin b)} (hf : Measurable f) :
    HasMeasurableChoice (resourceRewardConstraint Ω_P f) :=
  hasMeasurableChoice_resourceRewardConstraint ⟨0, h0⟩ hf

/-- `resourceRewardConstraint Ω_P f` has a measurable constraint graph whenever `Ω_P` is measurable
and `f` is measurable. -/
theorem isMeasurableConstraintGraph_resourceRewardConstraint
    {Ω_S : Type*} [MeasurableSpace Ω_S] {a b : ℕ}
    {Ω_P : Set (EuclideanSpace ℝ (Fin a))} (hΩ_P_meas : MeasurableSet Ω_P)
    {f : Ω_S × Ω_P → EuclideanSpace ℝ (Fin b)} (hf : Measurable f) :
    IsMeasurableConstraintGraph (resourceRewardConstraint Ω_P f) := by
  rw [isMeasurableConstraintGraph_iff]
  let ι : Ω_S × Ω_P × EuclideanSpace ℝ (Fin b) →
      Ω_S × (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :=
    fun q ↦ (q.1, (q.2.1.1, q.2.2))
  have hsub : MeasurableEmbedding (Subtype.val : Ω_P → EuclideanSpace ℝ (Fin a)) :=
    MeasurableEmbedding.subtype_coe hΩ_P_meas
  have hinner : MeasurableEmbedding
      (Prod.map (Subtype.val : Ω_P → EuclideanSpace ℝ (Fin a))
        (id : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin b))) :=
    hsub.prodMap MeasurableEmbedding.id
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.id.prodMap hinner
  let g : Ω_S × Ω_P × EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin b) :=
    fun q ↦ q.2.2 - f (q.1, q.2.1)
  have hg : Measurable g :=
    (measurable_snd.comp measurable_snd).sub
      (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hS₀ : MeasurableSet (g ⁻¹' {(0 : EuclideanSpace ℝ (Fin b))}) :=
    hg (measurableSet_singleton 0)
  have himg : {p : Ω_S × (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) |
      p.2 ∈ resourceRewardConstraint Ω_P f p.1} =
      ι '' (g ⁻¹' {(0 : EuclideanSpace ℝ (Fin b))}) := by
    ext ⟨s, p, r⟩
    simp only [Set.mem_ofPred_eq, mem_resourceRewardConstraint_iff, Set.mem_image,
      Set.mem_preimage, Set.mem_singleton_iff, ι, g, Prod.ext_iff]
    refine ⟨fun ⟨hp, hr⟩ ↦ ⟨(s, ⟨p, hp⟩, r), sub_eq_zero.mpr hr, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨⟨s', ⟨p', hp'⟩, r'⟩, hr', rfl, rfl, rfl⟩
    exact ⟨hp', sub_eq_zero.mp hr'⟩
  rw [himg]
  exact (hι.measurableSet_image).mpr hS₀

/-- Combined instantiation of `HasMeasurableChoice` and `IsMeasurableConstraintGraph` for
`resourceRewardConstraint Ω_P f` under measurable `Ω_P`, `Ω_P.Nonempty`, and measurable `f`. -/
theorem hasMeasurableChoice_and_isMeasurableConstraintGraph_resourceRewardConstraint
    {Ω_S : Type*} [MeasurableSpace Ω_S] {a b : ℕ}
    {Ω_P : Set (EuclideanSpace ℝ (Fin a))} (hΩ_P_meas : MeasurableSet Ω_P)
    (hΩ_P_ne : Ω_P.Nonempty)
    {f : Ω_S × Ω_P → EuclideanSpace ℝ (Fin b)} (hf : Measurable f) :
    HasMeasurableChoice (resourceRewardConstraint Ω_P f) ∧
      IsMeasurableConstraintGraph (resourceRewardConstraint Ω_P f) :=
  ⟨hasMeasurableChoice_resourceRewardConstraint hΩ_P_ne hf,
    isMeasurableConstraintGraph_resourceRewardConstraint hΩ_P_meas hf⟩

/-! ### Full characterization of causal and measurable constrained policies -/

/-- Characterization of all causally measurable constrained policies under `HasMeasurableChoice C`
and `IsMeasurableConstraintGraph C`: `IsCausalMeasurable S G X ∧ ∀ k ω, X k ω ∈ C (S k ω)` holds
if and only if there exist a `G`-measurable random variable `R : Ω → unitInterval` and measurable
policies `v k : ((Fin (k + 1) → Ω_S) × unitInterval) → Ω_X` taking values strictly inside
`C (s (Fin.last k))` everywhere and satisfying `X k ω = v k (fun i ↦ S i ω, R ω)` for all `k`
and `ω`. -/
theorem isCausalMeasurable_and_mem_iff_exists_policy
    {Ω Ω_S Ω_X : Type*} [MeasurableSpace Ω_S]
    [MeasurableSpace Ω_X] [StandardBorelSpace Ω_X]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω}
    {C : Ω_S → Set Ω_X} {X : ℕ → Ω → Ω_X}
    (hC_choice : HasMeasurableChoice C)
    (hC_graph : IsMeasurableConstraintGraph C) :
    (IsCausalMeasurable S G X ∧ ∀ k ω, X k ω ∈ C (S k ω)) ↔
      ∃ (R : Ω → unitInterval)
        (v : ∀ k : ℕ, ((Fin (k + 1) → Ω_S) × unitInterval) → Ω_X),
        Measurable[G] R ∧
        (∀ k, Measurable (v k)) ∧
        (∀ (k : ℕ) (s : Fin (k + 1) → Ω_S) (r : unitInterval),
          v k (s, r) ∈ C (s (Fin.last k))) ∧
        (∀ (k : ℕ) (ω : Ω), X k ω = v k (fun i ↦ S i ω, R ω)) := by
  classical
  refine ⟨fun ⟨hX, hC⟩ ↦ ?_, ?_⟩
  · rcases isEmpty_or_nonempty Ω_S with hS_empty | hS_ne
    · have _ : IsEmpty Ω := ⟨fun ω ↦ hS_empty.false (S 0 ω)⟩
      let R : Ω → unitInterval := fun ω ↦ isEmptyElim ω
      let v : ∀ k : ℕ, ((Fin (k + 1) → Ω_S) × unitInterval) → Ω_X :=
        fun _ p ↦ isEmptyElim (p.1 0)
      have hv_empty : ∀ k : ℕ, IsEmpty ((Fin (k + 1) → Ω_S) × unitInterval) :=
        fun k ↦ ⟨fun p ↦ hS_empty.false (p.1 0)⟩
      refine ⟨R, v, ?_, fun k ↦ ?_, fun _ s _ ↦ isEmptyElim (s 0), fun _ ω ↦ isEmptyElim ω⟩
      · let _ : MeasurableSpace Ω := G
        exact Subsingleton.measurable
      · have _ := hv_empty k
        exact Subsingleton.measurable
    · have _ : Nonempty Ω_X := by
        obtain ⟨x, -⟩ := hC_choice.nonempty (Classical.arbitrary Ω_S)
        exact ⟨x⟩
      obtain ⟨ψ, hψ_meas, hψ_mem⟩ := hasMeasurableChoice_iff.mp hC_choice
      obtain ⟨R, g, hR_meas, hg_meas, hX_rep, -⟩ :=
        isCausalMeasurable_and_mem_iff_exists_history_rep.mp ⟨hX, hC⟩
      let A : ∀ k : ℕ, Set ((Fin (k + 1) → Ω_S) × unitInterval) := fun k ↦
        {p | g k p ∈ C (p.1 (Fin.last k))}
      have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
        hC_graph.measurableSet_mem
          ((measurable_pi_apply (Fin.last k)).comp measurable_fst) (hg_meas k)
      let v : ∀ k : ℕ, ((Fin (k + 1) → Ω_S) × unitInterval) → Ω_X := fun k ↦
        (A k).piecewise (g k) (fun p ↦ ψ (p.1 (Fin.last k)))
      have hv_meas : ∀ k : ℕ, Measurable (v k) := fun k ↦
        Measurable.piecewise (hA_meas k) (hg_meas k)
          (hψ_meas.comp ((measurable_pi_apply (Fin.last k)).comp measurable_fst))
      refine ⟨R, v, hR_meas, hv_meas, fun k s r ↦ ?_, fun k ω ↦ ?_⟩
      · dsimp only [v, Set.piecewise]
        split_ifs with hp
        · exact hp
        · exact hψ_mem (s (Fin.last k))
      · dsimp only [v, Set.piecewise]
        have hmem : (fun i : Fin (k + 1) ↦ S i ω, R ω) ∈ A k := by
          dsimp only [A, Set.mem_ofPred_eq]
          change g k (fun i : Fin (k + 1) ↦ S i ω, R ω) ∈ C (S k ω)
          rw [← hX_rep k ω]
          exact hC k ω
        simp only [hmem, ↓reduceIte]
        exact hX_rep k ω
  · rintro ⟨R, v, hR_meas, hv_meas, hv_mem, hX_rep⟩
    refine ⟨isCausalMeasurable_iff.mpr fun k ↦ ?_, fun k ω ↦ ?_⟩
    · have hEq : X k = fun ω ↦ v k (fun i ↦ S i ω, R ω) := funext (hX_rep k)
      rw [hEq]
      let _ : MeasurableSpace Ω := causalSigma S G k
      exact (hv_meas k).comp (measurable_prod_state_rand_causalSigma hR_meas k)
    · rw [hX_rep k ω]
      simpa [Fin.last] using hv_mem k (fun i : Fin (k + 1) ↦ S i ω) (R ω)

end Papers.arxiv_2207_02345
