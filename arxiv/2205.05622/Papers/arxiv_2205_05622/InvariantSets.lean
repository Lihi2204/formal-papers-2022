module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Decardi-Nelson, Jinfeng Liu,
   "Computing control invariant sets of nonlinear systems: decomposition and distributed
   computing", arXiv:2205.05622 (v1), https://arxiv.org/abs/2205.05622. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Data.Fin.VecNotation

/-!
# Invariant Sets and Cascade Dynamical Systems

Formalization of Section 2.1--2.2 and Definition 7 (`arXiv:2205.05622v1`): forward invariant sets,
control invariant sets (including feedback-law characterization), largest control invariant sets,
robust control invariant sets, infinite-horizon trajectory characterization via
`Dynamics.stateRollout`, and general $N$-subsystem cascade dynamics.

## Main declarations

- `IsForwardInvariantSet`, `stateRollout_mem_of_isForwardInvariantSet`
- `HasFeedbackLawInvariant`, `hasFeedbackLawInvariant_iff_isControlInvariantSet`
- `largestControlInvariantSet`, `IsLargestControlInvariantSet`,
  `isGreatest_largestControlInvariantSet`, `isLargestControlInvariantSet_iff_eq`,
  `mem_largestControlInvariantSet_iff_exists_trajectory`
- `HasFeedbackLawRobustInvariant`, `hasFeedbackLawRobustInvariant_iff_isRobustControlInvariantSet`,
  `largestRobustControlInvariantSet`, `isGreatest_largestRobustControlInvariantSet`
- `cascadeStep`, `cascade_first_proj_isControlInvariantSet`

## Source correspondence

In `main.tex` (`arXiv:2205.05622v1`):
- : `IsForwardInvariantSet`,
  `stateRollout_mem_of_isForwardInvariantSet`.
- : `HasFeedbackLawInvariant`,
  `hasFeedbackLawInvariant_iff_isControlInvariantSet`, `isControlInvariantSet_sUnion`.
- : `largestControlInvariantSet`,
  `IsLargestControlInvariantSet`, `isGreatest_largestControlInvariantSet`,
  `isLargestControlInvariantSet_iff_eq`, `mem_largestControlInvariantSet_iff_exists_trajectory`.
- , : `cascadeStep`,
  `cascade_first_proj_isControlInvariantSet`.
- Section 3.1 unlabelled Definition (Robust control invariant set, line 392):
  `HasFeedbackLawRobustInvariant`, `hasFeedbackLawRobustInvariant_iff_isRobustControlInvariantSet`,
  `largestRobustControlInvariantSet`, `isGreatest_largestRobustControlInvariantSet`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Dynamics

/-- Discrete-time state rollout along a time-varying controlled dynamics `f` and control
sequence `u` starting from `x₀`. -/
def stateRollout {X U : Type*} (f : ℕ → X → U → X) (x₀ : X) (u : ℕ → U) : ℕ → X
  | 0 => x₀
  | k + 1 => f k (stateRollout f x₀ u k) (u k)

@[simp] theorem stateRollout_zero {X U : Type*} (f : ℕ → X → U → X) (x₀ : X) (u : ℕ → U) :
    stateRollout f x₀ u 0 = x₀ := rfl

@[simp] theorem stateRollout_succ {X U : Type*}
    (f : ℕ → X → U → X) (x₀ : X) (u : ℕ → U) (k : ℕ) :
    stateRollout f x₀ u (k + 1) = f k (stateRollout f x₀ u k) (u k) := rfl

theorem stateRollout_add {X U : Type*} (f : ℕ → X → U → X) (x₀ : X) (u : ℕ → U) (m n : ℕ) :
    stateRollout f x₀ u (m + n) =
      stateRollout (fun k ↦ f (m + k)) (stateRollout f x₀ u m) (fun k ↦ u (m + k)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, stateRollout_succ, ih, stateRollout_succ]

end Dynamics

namespace Papers.arxiv_2205_05622

section InvariantSets
variable {X U W : Type*}

/-- **Definition 1**: `R ⊆ 𝕏` is a forward (positively)
invariant set of `x⁺ = f x` if `f x ∈ R` for every `x ∈ R`. Bridges directly to
`Dynamics.IsPositiveInvariantSet`. -/
abbrev IsForwardInvariantSet (f : X → X) (𝕏 R : Set X) : Prop :=
  Dynamics.IsPositiveInvariantSet f 𝕏 R

/-- Definitional unfolding of `IsForwardInvariantSet`. -/
lemma isForwardInvariantSet_iff {f : X → X} {𝕏 R : Set X} :
    IsForwardInvariantSet f 𝕏 R ↔ R ⊆ 𝕏 ∧ ∀ x ∈ R, f x ∈ R := .rfl

/-- Every forward invariant set stays inside `R` (and `𝕏`) along all discrete time steps
`k : ℕ` of `Dynamics.stateRollout`. -/
theorem stateRollout_mem_of_isForwardInvariantSet {f : X → X} {𝕏 R : Set X}
    (hR : IsForwardInvariantSet f 𝕏 R) {x₀ : X} (hx₀ : x₀ ∈ R) (u : ℕ → Unit) (k : ℕ) :
    Dynamics.stateRollout (fun _ x _ ↦ f x) x₀ u k ∈ R := by
  induction k with
  | zero => exact hx₀
  | succ k ih => exact hR.2 _ ih

/-- **Definition 2** (, closed-loop feedback formulation):
`R ⊆ 𝕏` admits a feedback control law `μ : X → U` taking values in `𝕌` on `R` such that `R` is
forward invariant for `x ↦ f x (μ x)`. -/
def HasFeedbackLawInvariant (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (R : Set X) : Prop :=
  ∃ μ : X → U, (∀ x ∈ R, μ x ∈ 𝕌) ∧ IsForwardInvariantSet (fun x ↦ f x (μ x)) 𝕏 R

/-- Unfolding characterization of `HasFeedbackLawInvariant`. -/
lemma hasFeedbackLawInvariant_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {R : Set X} :
    HasFeedbackLawInvariant f 𝕏 𝕌 R ↔
      ∃ μ : X → U, (∀ x ∈ R, μ x ∈ 𝕌) ∧ R ⊆ 𝕏 ∧ ∀ x ∈ R, f x (μ x) ∈ R := .rfl

/-- Equivalence between feedback-law control invariance (`HasFeedbackLawInvariant`) and pointwise
existence control invariance (`Dynamics.IsControlInvariantSet`) when `U` is nonempty. -/
theorem hasFeedbackLawInvariant_iff_isControlInvariantSet [Nonempty U] {f : X → U → X}
    {𝕏 : Set X} {𝕌 : Set U} {R : Set X} :
    HasFeedbackLawInvariant f 𝕏 𝕌 R ↔ Dynamics.IsControlInvariantSet f 𝕏 𝕌 R := by
  constructor
  · rintro ⟨μ, hμ, hsub, hstep⟩
    exact ⟨hsub, fun x hx ↦ ⟨μ x, hμ x hx, hstep x hx⟩⟩
  · intro h
    classical
    refine ⟨fun x ↦ if hx : x ∈ R then Classical.choose (h.2 x hx) else Classical.arbitrary U,
      fun x hx ↦ ?_, h.1, fun x hx ↦ ?_⟩
    · dsimp only; split_ifs; exact (Classical.choose_spec (h.2 x hx)).1
    · dsimp only; split_ifs; exact (Classical.choose_spec (h.2 x hx)).2

/-- On any nonempty set `R`, `Dynamics.IsControlInvariantSet` yields `HasFeedbackLawInvariant`
without assuming `[Nonempty U]` separately. -/
theorem hasFeedbackLawInvariant_of_nonempty {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {R : Set X}
    (hne : R.Nonempty) (h : Dynamics.IsControlInvariantSet f 𝕏 𝕌 R) :
    HasFeedbackLawInvariant f 𝕏 𝕌 R := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨u₀, -, -⟩ := h.2 x₀ hx₀
  have : Nonempty U := ⟨u₀⟩
  exact hasFeedbackLawInvariant_iff_isControlInvariantSet.mpr h

/-- Arbitrary unions of control invariant sets are control invariant. -/
theorem isControlInvariantSet_sUnion {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {𝒮 : Set (Set X)}
    (h𝒮 : ∀ R ∈ 𝒮, Dynamics.IsControlInvariantSet f 𝕏 𝕌 R) :
    Dynamics.IsControlInvariantSet f 𝕏 𝕌 (⋃₀ 𝒮) := by
  let g : X → U → Unit → X := fun x u _ ↦ f x u
  have h𝒮' : ∀ R ∈ 𝒮, Dynamics.IsRobustControlInvariantSet g 𝕏 𝕌 {Unit.unit} R := by
    intro R hR
    exact (Dynamics.isRobustControlInvariantSet_singleton_iff g 𝕏 𝕌 R Unit.unit).mpr (h𝒮 R hR)
  exact (Dynamics.isRobustControlInvariantSet_singleton_iff g 𝕏 𝕌 (⋃₀ 𝒮) Unit.unit).mp
    (Dynamics.isRobustControlInvariantSet_sUnion h𝒮')

/-- The empty set is always control invariant in any state constraint `𝕏`. -/
theorem isControlInvariantSet_empty (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) :
    Dynamics.IsControlInvariantSet f 𝕏 𝕌 ∅ :=
  ⟨Set.empty_subset 𝕏, fun _ hx ↦ False.elim hx⟩

/-- **Definition 3**: the largest control invariant
set $R_X$ contained in `𝕏`, defined as the union of all control invariant sets inside `𝕏`. -/
def largestControlInvariantSet (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) : Set X :=
  ⋃₀ {R : Set X | Dynamics.IsControlInvariantSet f 𝕏 𝕌 R}

/-- Predicate stating that `R` is the largest (with respect to inclusion) control invariant set of
`f` inside `𝕏` under `𝕌`. -/
def IsLargestControlInvariantSet (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (R : Set X) : Prop :=
  IsGreatest {S : Set X | Dynamics.IsControlInvariantSet f 𝕏 𝕌 S} R

/-- The set `largestControlInvariantSet f 𝕏 𝕌` is contained in `𝕏`. -/
theorem largestControlInvariantSet_subset (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) :
    largestControlInvariantSet f 𝕏 𝕌 ⊆ 𝕏 :=
  Set.sUnion_subset fun _ hR ↦ hR.1

/-- The set `largestControlInvariantSet f 𝕏 𝕌` is itself control invariant. -/
theorem isControlInvariantSet_largestControlInvariantSet (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) :
    Dynamics.IsControlInvariantSet f 𝕏 𝕌 (largestControlInvariantSet f 𝕏 𝕌) :=
  isControlInvariantSet_sUnion fun _ hR ↦ hR

/-- Every control invariant set inside `𝕏` is a subset of `largestControlInvariantSet f 𝕏 𝕌`. -/
theorem subset_largestControlInvariantSet {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {R : Set X}
    (hR : Dynamics.IsControlInvariantSet f 𝕏 𝕌 R) :
    R ⊆ largestControlInvariantSet f 𝕏 𝕌 :=
  Set.subset_sUnion_of_mem hR

/-- `largestControlInvariantSet f 𝕏 𝕌` is the greatest element of the family of control invariant
sets contained in `𝕏`. -/
theorem isGreatest_largestControlInvariantSet (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) :
    IsGreatest {R : Set X | Dynamics.IsControlInvariantSet f 𝕏 𝕌 R}
      (largestControlInvariantSet f 𝕏 𝕌) :=
  ⟨isControlInvariantSet_largestControlInvariantSet f 𝕏 𝕌,
    fun _ hR ↦ subset_largestControlInvariantSet hR⟩

/-- Uniqueness characterization: `R` is the largest control invariant set if and only if
`R = largestControlInvariantSet f 𝕏 𝕌`. -/
theorem isLargestControlInvariantSet_iff_eq {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {R : Set X} :
    IsLargestControlInvariantSet f 𝕏 𝕌 R ↔ R = largestControlInvariantSet f 𝕏 𝕌 :=
  ⟨fun h ↦ h.unique (isGreatest_largestControlInvariantSet f 𝕏 𝕌),
    fun h ↦ h ▸ isGreatest_largestControlInvariantSet f 𝕏 𝕌⟩

/-- Monotonicity of `largestControlInvariantSet` in the state constraint `𝕏`. -/
theorem largestControlInvariantSet_mono_state {f : X → U → X} {𝕏₁ 𝕏₂ : Set X} {𝕌 : Set U}
    (hX : 𝕏₁ ⊆ 𝕏₂) :
    largestControlInvariantSet f 𝕏₁ 𝕌 ⊆ largestControlInvariantSet f 𝕏₂ 𝕌 :=
  subset_largestControlInvariantSet
    ⟨(largestControlInvariantSet_subset f 𝕏₁ 𝕌).trans hX,
      (isControlInvariantSet_largestControlInvariantSet f 𝕏₁ 𝕌).2⟩

/-- Monotonicity of `largestControlInvariantSet` in the input constraint `𝕌`. -/
theorem largestControlInvariantSet_mono_input {f : X → U → X} {𝕏 : Set X} {𝕌₁ 𝕌₂ : Set U}
    (hU : 𝕌₁ ⊆ 𝕌₂) :
    largestControlInvariantSet f 𝕏 𝕌₁ ⊆ largestControlInvariantSet f 𝕏 𝕌₂ :=
  subset_largestControlInvariantSet
    ⟨largestControlInvariantSet_subset f 𝕏 𝕌₁, fun x hx ↦
      let ⟨u, hu, hstep⟩ := (isControlInvariantSet_largestControlInvariantSet f 𝕏 𝕌₁).2 x hx
      ⟨u, hU hu, hstep⟩⟩

/-- Every point `x₀ ∈ largestControlInvariantSet f 𝕏 𝕌` admits an infinite admissible control
sequence `u : ℕ → U` whose `Dynamics.stateRollout` stays in `largestControlInvariantSet f 𝕏 𝕌`
for all `k : ℕ`. -/
theorem exists_trajectory_mem_largestControlInvariantSet {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U}
    {x₀ : X} (hx₀ : x₀ ∈ largestControlInvariantSet f 𝕏 𝕌) :
    ∃ u : ℕ → U, (∀ k, u k ∈ 𝕌) ∧
      ∀ k, Dynamics.stateRollout (fun _ ↦ f) x₀ u k ∈ largestControlInvariantSet f 𝕏 𝕌 := by
  obtain ⟨μ, hμU, -, hμstep⟩ :=
    hasFeedbackLawInvariant_of_nonempty ⟨x₀, hx₀⟩
      (isControlInvariantSet_largestControlInvariantSet f 𝕏 𝕌)
  let xSeq : ℕ → X := Nat.rec x₀ (fun _ y ↦ f y (μ y))
  have hxSeq_mem : ∀ k, xSeq k ∈ largestControlInvariantSet f 𝕏 𝕌 := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ k ih => exact hμstep _ ih
  let u : ℕ → U := fun k ↦ μ (xSeq k)
  have hroll : ∀ k, Dynamics.stateRollout (fun _ ↦ f) x₀ u k = xSeq k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [Dynamics.stateRollout_succ, ih, u, xSeq]
  refine ⟨u, fun k ↦ hμU _ (hxSeq_mem k), fun k ↦ ?_⟩
  rw [hroll k]
  exact hxSeq_mem k

/-- **Infinite-horizon trajectory characterization** of `largestControlInvariantSet`: `x₀` belongs
to $R_X$ if and only if there exists an infinite admissible control sequence `u : ℕ → U` keeping
the rolled-out state trajectory inside `𝕏` for all `k : ℕ`. -/
theorem mem_largestControlInvariantSet_iff_exists_trajectory {f : X → U → X} {𝕏 : Set X}
    {𝕌 : Set U} {x₀ : X} :
    x₀ ∈ largestControlInvariantSet f 𝕏 𝕌 ↔
      ∃ u : ℕ → U, (∀ k, u k ∈ 𝕌) ∧
        ∀ k, Dynamics.stateRollout (fun _ ↦ f) x₀ u k ∈ 𝕏 := by
  constructor
  · intro hx₀
    obtain ⟨u, hu, htraj⟩ := exists_trajectory_mem_largestControlInvariantSet hx₀
    exact ⟨u, hu, fun k ↦ largestControlInvariantSet_subset f 𝕏 𝕌 (htraj k)⟩
  · rintro ⟨u, hu, htraj⟩
    let Ω : Set X := {y | ∃ v : ℕ → U, (∀ k, v k ∈ 𝕌) ∧
      ∀ k, Dynamics.stateRollout (fun _ ↦ f) y v k ∈ 𝕏}
    have hΩ : Dynamics.IsControlInvariantSet f 𝕏 𝕌 Ω := by
      refine ⟨fun y ⟨v, _, hvtraj⟩ ↦ hvtraj 0, fun y ⟨v, hvU, hvtraj⟩ ↦ ?_⟩
      refine ⟨v 0, hvU 0, fun k ↦ v (k + 1), fun k ↦ hvU (k + 1), fun k ↦ ?_⟩
      have hshift := Dynamics.stateRollout_add (fun _ ↦ f) y v 1 k
      simp only [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero] at hshift
      have hcomm : (fun j ↦ v (1 + j)) = fun j ↦ v (j + 1) := by
        funext j; simp [Nat.add_comm]
      rw [hcomm, Nat.add_comm 1 k] at hshift
      rw [← hshift]
      exact hvtraj (k + 1)
    exact subset_largestControlInvariantSet hΩ ⟨u, hu, htraj⟩

/-- **Definition 7** (Section 3.1, Robust control invariant set, closed-loop feedback law):
`R ⊆ 𝕏` admits a feedback control law `μ : X → U` taking values in `𝕌` on `R` such that
`f x (μ x) w ∈ R` for all `x ∈ R` and all uncertainties `w ∈ 𝕎`. -/
def HasFeedbackLawRobustInvariant (f : X → U → W → X) (𝕏 : Set X) (𝕌 : Set U) (𝕎 : Set W)
    (R : Set X) : Prop :=
  ∃ μ : X → U, (∀ x ∈ R, μ x ∈ 𝕌) ∧
    Dynamics.IsRobustPositiveInvariantSet (fun x w ↦ f x (μ x) w) 𝕏 𝕎 R

/-- Equivalence between closed-loop feedback robust control invariance and
`Dynamics.IsRobustControlInvariantSet` when `U` is nonempty. -/
theorem hasFeedbackLawRobustInvariant_iff_isRobustControlInvariantSet [Nonempty U]
    {f : X → U → W → X} {𝕏 : Set X} {𝕌 : Set U} {𝕎 : Set W} {R : Set X} :
    HasFeedbackLawRobustInvariant f 𝕏 𝕌 𝕎 R ↔ Dynamics.IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 R := by
  constructor
  · rintro ⟨μ, hμ, hinv⟩
    exact hinv.isRobustControlInvariantSet_of_policy hμ
  · intro h
    classical
    refine ⟨fun x ↦ if hx : x ∈ R then Classical.choose (h.2 x hx) else Classical.arbitrary U,
      fun x hx ↦ ?_, h.1, fun x hx w hw ↦ ?_⟩
    · dsimp only; split_ifs; exact (Classical.choose_spec (h.2 x hx)).1
    · dsimp only; split_ifs; exact (Classical.choose_spec (h.2 x hx)).2 w hw

/-- The largest robust control invariant set inside `𝕏` under control constraints `𝕌` and
disturbance constraints `𝕎`. -/
def largestRobustControlInvariantSet (f : X → U → W → X) (𝕏 : Set X) (𝕌 : Set U)
    (𝕎 : Set W) : Set X :=
  ⋃₀ {R : Set X | Dynamics.IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 R}

/-- `largestRobustControlInvariantSet` is the greatest robust control invariant set inside `𝕏`. -/
theorem isGreatest_largestRobustControlInvariantSet (f : X → U → W → X) (𝕏 : Set X) (𝕌 : Set U)
    (𝕎 : Set W) :
    IsGreatest {R : Set X | Dynamics.IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 R}
      (largestRobustControlInvariantSet f 𝕏 𝕌 𝕎) :=
  ⟨Dynamics.isRobustControlInvariantSet_sUnion fun _ hR ↦ hR,
    fun _ hR ↦ Set.subset_sUnion_of_mem hR⟩

/-- Singleton disturbance `{w₀}` reduces `largestRobustControlInvariantSet` to
`largestControlInvariantSet`. -/
theorem largestRobustControlInvariantSet_singleton (f : X → U → W → X) (𝕏 : Set X) (𝕌 : Set U)
    (w₀ : W) :
    largestRobustControlInvariantSet f 𝕏 𝕌 {w₀} =
      largestControlInvariantSet (fun x u ↦ f x u w₀) 𝕏 𝕌 := by
  ext x
  simp only [largestRobustControlInvariantSet, largestControlInvariantSet, Set.mem_sUnion,
    Set.mem_ofPred_eq, Dynamics.isRobustControlInvariantSet_singleton_iff]

/-- Shrinking the disturbance set enlarges the largest robust control invariant set. -/
theorem largestRobustControlInvariantSet_anti_disturbance {f : X → U → W → X} {𝕏 : Set X}
    {𝕌 : Set U} {𝕎₁ 𝕎₂ : Set W} (hW : 𝕎₁ ⊆ 𝕎₂) :
    largestRobustControlInvariantSet f 𝕏 𝕌 𝕎₂ ⊆
      largestRobustControlInvariantSet f 𝕏 𝕌 𝕎₁ := by
  intro x hx
  rcases Set.mem_sUnion.mp hx with ⟨R, hR, hxR⟩
  exact Set.mem_sUnion.mpr ⟨R, hR.mono_disturbance hW, hxR⟩

end InvariantSets

section CascadeSystems

/-- **Cascade system dynamics**: for `N` subsystems indexed by
`Fin N` with local state spaces `X_sub i`, input spaces `U_sub i`, local dynamics `f_loc i`, and
upstream-to-downstream coupling maps `g_cpl k hk`, subsystem `0` evolves independently as
`f_loc 0 (x 0) (u 0)` while subsystem `k + 1` evolves as
`f_loc (k + 1) (x (k + 1)) (u (k + 1)) + g_cpl k hk (x ⟨k, ...⟩)`. -/
def cascadeStep {N : ℕ} {X_sub U_sub : Fin N → Type*} [∀ i, Add (X_sub i)]
    (f_loc : ∀ i, X_sub i → U_sub i → X_sub i)
    (g_cpl : ∀ (k : ℕ) (hk : k + 1 < N),
      X_sub ⟨k, Nat.lt_of_succ_lt hk⟩ → X_sub ⟨k + 1, hk⟩)
    (x : ∀ i, X_sub i) (u : ∀ i, U_sub i) : ∀ i, X_sub i
  | ⟨0, h⟩ => f_loc ⟨0, h⟩ (x ⟨0, h⟩) (u ⟨0, h⟩)
  | ⟨k + 1, hk⟩ =>
    f_loc ⟨k + 1, hk⟩ (x ⟨k + 1, hk⟩) (u ⟨k + 1, hk⟩) +
      g_cpl k hk (x ⟨k, Nat.lt_of_succ_lt hk⟩)

/-- Evaluation of `cascadeStep` on the independent first subsystem (`0 : Fin N`). -/
@[simp] lemma cascadeStep_zero {N : ℕ} [NeZero N] {X_sub U_sub : Fin N → Type*}
    [∀ i, Add (X_sub i)] (f_loc : ∀ i, X_sub i → U_sub i → X_sub i)
    (g_cpl : ∀ (k : ℕ) (hk : k + 1 < N),
      X_sub ⟨k, Nat.lt_of_succ_lt hk⟩ → X_sub ⟨k + 1, hk⟩)
    (x : ∀ i, X_sub i) (u : ∀ i, U_sub i) :
    cascadeStep f_loc g_cpl x u 0 = f_loc 0 (x 0) (u 0) := rfl

/-- Evaluation of `cascadeStep` on a downstream subsystem `k + 1`. -/
@[simp] lemma cascadeStep_succ {N : ℕ} {X_sub U_sub : Fin N → Type*}
    [∀ i, Add (X_sub i)] (f_loc : ∀ i, X_sub i → U_sub i → X_sub i)
    (g_cpl : ∀ (k : ℕ) (hk : k + 1 < N),
      X_sub ⟨k, Nat.lt_of_succ_lt hk⟩ → X_sub ⟨k + 1, hk⟩)
    (x : ∀ i, X_sub i) (u : ∀ i, U_sub i) (k : ℕ) (hk : k + 1 < N) :
    cascadeStep f_loc g_cpl x u ⟨k + 1, hk⟩ =
      f_loc ⟨k + 1, hk⟩ (x ⟨k + 1, hk⟩) (u ⟨k + 1, hk⟩) +
        g_cpl k hk (x ⟨k, Nat.lt_of_succ_lt hk⟩) := rfl

/-- Projection of a full-system state or set onto subsystem `i`. -/
def projSub {N : ℕ} {S : Fin N → Type*} (i : Fin N) (s : Set (∀ j, S j)) : Set (S i) :=
  (fun x : ∀ j, S j ↦ x i) '' s

@[simp] lemma mem_projSub_iff {N : ℕ} {S : Fin N → Type*} (i : Fin N) (s : Set (∀ j, S j))
    (y : S i) : y ∈ projSub i s ↔ ∃ x ∈ s, x i = y := .rfl

/-- Because the first subsystem in a cascade system is autonomous (`cascadeStep_zero`), the
projection onto subsystem `0` of any control invariant set `R` for `cascadeStep` is a control
invariant set for `f_loc 0` inside `projSub 0 𝕏` under `projSub 0 𝕌`. -/
theorem cascade_first_proj_isControlInvariantSet {N : ℕ} [NeZero N]
    {X_sub U_sub : Fin N → Type*} [∀ i, Add (X_sub i)]
    (f_loc : ∀ i, X_sub i → U_sub i → X_sub i)
    (g_cpl : ∀ (k : ℕ) (hk : k + 1 < N),
      X_sub ⟨k, Nat.lt_of_succ_lt hk⟩ → X_sub ⟨k + 1, hk⟩)
    {𝕏 : Set (∀ i, X_sub i)} {𝕌 : Set (∀ i, U_sub i)} {R : Set (∀ i, X_sub i)}
    (hR : Dynamics.IsControlInvariantSet (cascadeStep f_loc g_cpl) 𝕏 𝕌 R) :
    Dynamics.IsControlInvariantSet (f_loc 0) (projSub 0 𝕏) (projSub 0 𝕌) (projSub 0 R) := by
  refine ⟨Set.image_mono hR.1, ?_⟩
  rintro _ ⟨x, hxR, rfl⟩
  obtain ⟨u, hu, hstep⟩ := hR.2 x hxR
  exact ⟨u 0, ⟨u, hu, rfl⟩, ⟨cascadeStep f_loc g_cpl x u, hstep, cascadeStep_zero ..⟩⟩

/-- Consequently, the projection onto subsystem `0` of `largestControlInvariantSet` for a cascade
system is contained in `largestControlInvariantSet` for subsystem `0`. -/
theorem cascade_first_proj_largestControlInvariantSet_subset {N : ℕ} [NeZero N]
    {X_sub U_sub : Fin N → Type*} [∀ i, Add (X_sub i)]
    (f_loc : ∀ i, X_sub i → U_sub i → X_sub i)
    (g_cpl : ∀ (k : ℕ) (hk : k + 1 < N),
      X_sub ⟨k, Nat.lt_of_succ_lt hk⟩ → X_sub ⟨k + 1, hk⟩)
    (𝕏 : Set (∀ i, X_sub i)) (𝕌 : Set (∀ i, U_sub i)) :
    projSub 0 (largestControlInvariantSet (cascadeStep f_loc g_cpl) 𝕏 𝕌) ⊆
      largestControlInvariantSet (f_loc 0) (projSub 0 𝕏) (projSub 0 𝕌) :=
  subset_largestControlInvariantSet
    (cascade_first_proj_isControlInvariantSet f_loc g_cpl
      (isControlInvariantSet_largestControlInvariantSet (cascadeStep f_loc g_cpl) 𝕏 𝕌))

end CascadeSystems

end Papers.arxiv_2205_05622
