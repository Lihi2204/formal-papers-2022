module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto,
   "Non-Returning Finite Automata With Translucent Letters", arXiv:2208.14729,
   https://arxiv.org/abs/2208.14729, DOI: https://doi.org/10.4204/EPTCS.367.10. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14729.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Normal Form for Non-Returning Automata and Simulation of `NFAwtl`

This module formalizes:
- Example 8 (`Ex2`, `main.tex:527-539`): an `nrNFAwtl` exhibiting an infinite computation, and
  how loop-elimination aborts the cycle while preserving acceptance.
- Proposition 9 (`LemNFnrNFAwtl`, `main.tex:562-566`): every `nrNFAwtl` can be converted into an
  equivalent `nrNFAwtl` that never enters an infinite computation, accepts only after erasing its
  entire tape, and preserves determinism.
- Theorem 10 (`ThmNFAwtlInnrNFAwtl`, `main.tex:573-611`): every `NFAwtl` can be simulated by an
  equivalent `nrNFAwtl`, preserving determinism.
-/

public section

namespace Papers.arxiv_2208_14729

open NrNFAwtl

/-! ## Step-Indexed Computations and Normal-Form Properties -/

/-- `StepsN A n c₁ c₂` holds when `A` goes from `c₁` to `c₂` in exactly `n` steps. -/
inductive NrNFAwtl.StepsN {Q α : Type*} (A : NrNFAwtl Q α) :
    ℕ → Config Q α → Config Q α → Prop where
  /-- Zero steps: reflexive. -/
  | zero {c : Config Q α} : StepsN A 0 c c
  /-- One step followed by `n` steps. -/
  | succ {n : ℕ} {c₁ c₂ c₃ : Config Q α} :
      A.Step c₁ c₂ → StepsN A n c₂ c₃ → StepsN A (n + 1) c₁ c₃

/-- `Steps` is equivalent to `∃ n, StepsN A n`. -/
theorem NrNFAwtl.steps_iff_exists_stepsN {Q α : Type*} {A : NrNFAwtl Q α}
    {c₁ c₂ : Config Q α} : A.Steps c₁ c₂ ↔ ∃ n, A.StepsN n c₁ c₂ := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .zero⟩
    | head hstep _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, .succ hstep hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero => exact .refl
    | succ hstep _ ih => exact .head hstep ih

/-- An `NrNFAwtl` has no infinite computation if no infinite sequence of steps exists. -/
def NrNFAwtl.NoInfiniteComp {Q α : Type*} (A : NrNFAwtl Q α) : Prop :=
  ¬ ∃ f : ℕ → Config Q α, ∀ n, A.Step (f n) (f (n + 1))

/-- Characterization of `NoInfiniteComp`. -/
theorem NrNFAwtl.noInfiniteComp_iff {Q α : Type*} {A : NrNFAwtl Q α} :
    A.NoInfiniteComp ↔ ¬ ∃ f : ℕ → Config Q α, ∀ n, A.Step (f n) (f (n + 1)) := Iff.rfl

/-- An `NrNFAwtl` accepts only after reading and deleting its tape contents completely. -/
def NrNFAwtl.AcceptsOnlyEmpty {Q α : Type*} (A : NrNFAwtl Q α) : Prop :=
  ∀ q₀ ∈ A.init, ∀ w x q u,
    A.Steps (.running [] q₀ w) (.running x q u) →
    A.Step (.running x q u) .accept → x = [] ∧ u = []

/-- Characterization of `AcceptsOnlyEmpty`. -/
theorem NrNFAwtl.acceptsOnlyEmpty_iff {Q α : Type*} {A : NrNFAwtl Q α} :
    A.AcceptsOnlyEmpty ↔
      ∀ q₀ ∈ A.init, ∀ w x q u,
        A.Steps (.running [] q₀ w) (.running x q u) →
        A.Step (.running x q u) .accept → x = [] ∧ u = [] := Iff.rfl

/-- If a natural-valued measure strictly decreases at every step, then `A` has no infinite
computation and every `k`-step run from `c` satisfies `k ≤ μ c`. -/
theorem NrNFAwtl.stepsN_le_of_measure {Q α : Type*} {A : NrNFAwtl Q α}
    (μ : Config Q α → ℕ) (hμ : ∀ c₁ c₂, A.Step c₁ c₂ → μ c₂ < μ c₁)
    {k : ℕ} {c₁ c₂ : Config Q α} (h : A.StepsN k c₁ c₂) :
    k + μ c₂ ≤ μ c₁ := by
  induction h with
  | zero => omega
  | succ hstep _ ih =>
    have hlt := hμ _ _ hstep
    omega

/-- A strictly decreasing natural measure rules out infinite computations. -/
theorem NrNFAwtl.noInfiniteComp_of_measure {Q α : Type*} {A : NrNFAwtl Q α}
    (μ : Config Q α → ℕ) (hμ : ∀ c₁ c₂, A.Step c₁ c₂ → μ c₂ < μ c₁) :
    A.NoInfiniteComp := by
  rintro ⟨f, hf⟩
  have hbound : ∀ k, k + μ (f k) ≤ μ (f 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt := hμ _ _ (hf k)
      omega
  have := hbound (μ (f 0) + 1)
  omega

/-! ## Construction 1: Eliminating Infinite Computations (`main.tex:515-525`) -/

/-- Loop-eliminating construction `B` from `main.tex:515-520`: records states at which `◁` was
reached since the last letter deletion, aborting if a state repeats. -/
def NrNFAwtl.noLoop {Q α : Type*} (A : NrNFAwtl Q α) : NrNFAwtl (Q × Set Q) α where
  tau qs := A.tau qs.1
  init := { qs | qs.1 ∈ A.init ∧ qs.2 = ∅ }
  delta qs a := { p | p.1 ∈ A.delta qs.1 a ∧ p.2 = ∅ }
  deltaEnd qs :=
    match A.deltaEnd qs.1 with
    | .accept => .accept
    | .cont T => .cont { p | p.1 ∈ T ∧ qs.1 ∉ qs.2 ∧ p.2 = insert qs.1 qs.2 }
  translucent_delta qs a ha := by
    ext p
    simp [A.translucent_delta qs.1 a ha]

private noncomputable def noLoopMeasure {Q α : Type*} :
    Config (Q × Set Q) α → ℕ
  | .running x qs w => (x ++ w).length * (Nat.card Q + 1) + (Nat.card Q - qs.2.ncard) + 1
  | .accept => 0
  | .reject => 0

private theorem noLoop_measure_lt {Q α : Type*} [Finite Q] (A : NrNFAwtl Q α)
    {c₁ c₂ : Config (Q × Set Q) α} (h : (A.noLoop).Step c₁ c₂) :
    noLoopMeasure c₂ < noLoopMeasure c₁ := by
  cases h with
  | @read q₁ q₂ x u v a _ _ _ =>
    dsimp [noLoopMeasure]
    have hlen : (x ++ u ++ v).length + 1 = (x ++ (u ++ a :: v)).length := by
      simp only [List.length_append, List.length_cons]
      omega
    rw [← hlen, Nat.add_mul, Nat.one_mul]
    omega
  | rejectLetter _ _ _ =>
    dsimp [noLoopMeasure]; omega
  | @restart q₁ q₂ x w S _ hEnd hq₂ =>
    dsimp [noLoopMeasure]
    simp only [NrNFAwtl.noLoop] at hEnd
    cases hA : A.deltaEnd q₁.1 with
    | accept => rw [hA] at hEnd; cases hEnd
    | cont T =>
      rw [hA] at hEnd
      cases hEnd
      obtain ⟨_, hnotmem, hS₂⟩ := hq₂
      have hfin : q₁.2.Finite := Set.toFinite _
      have hinc : q₂.2.ncard = q₁.2.ncard + 1 := by
        rw [hS₂, Set.ncard_insert_of_notMem hnotmem hfin]
      have hlt : q₁.2.ncard < Nat.card Q := by
        have hle : (insert q₁.1 q₁.2).ncard ≤ Nat.card Q := by
          simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ (insert q₁.1 q₁.2))
            (Set.toFinite _)
        rw [Set.ncard_insert_of_notMem hnotmem hfin] at hle
        omega
      omega
  | acceptEnd _ _ =>
    dsimp [noLoopMeasure]; omega
  | rejectEnd _ _ =>
    dsimp [noLoopMeasure]; omega

/-- For finite `Q`, `A.noLoop` never enters an infinite computation. -/
theorem NrNFAwtl.noLoop_noInfiniteComp {Q α : Type*} [Finite Q] (A : NrNFAwtl Q α) :
    (A.noLoop).NoInfiniteComp :=
  noInfiniteComp_of_measure noLoopMeasure (fun _ _ h => noLoop_measure_lt A h)

/-- Step bound for `A.noLoop` starting from an initial configuration on word `w`. -/
theorem NrNFAwtl.noLoop_stepsN_le {Q α : Type*} [Finite Q] (A : NrNFAwtl Q α)
    {q₀ : Q} {w : List α} {k : ℕ} {c : Config (Q × Set Q) α}
    (h : (A.noLoop).StepsN k (.running [] (q₀, ∅) w) c) :
    k ≤ (w.length + 1) * (Nat.card Q + 1) := by
  have h1 := stepsN_le_of_measure noLoopMeasure (fun _ _ hs => noLoop_measure_lt A hs) h
  dsimp [noLoopMeasure] at h1
  simp only [Set.ncard_empty, Nat.sub_zero] at h1
  have : w.length * (Nat.card Q + 1) + Nat.card Q + 1 = (w.length + 1) * (Nat.card Q + 1) := by
    ring
  omega

/-- Characterization of initial states of `A.noLoop`. -/
theorem NrNFAwtl.mem_noLoop_init_iff {Q α : Type*} {A : NrNFAwtl Q α} {qs : Q × Set Q} :
    qs ∈ (A.noLoop).init ↔ qs.1 ∈ A.init ∧ qs.2 = ∅ := Iff.rfl

/-- `A.noLoop` preserves determinism. -/
theorem NrNFAwtl.noLoop_isDet {Q α : Type*} {A : NrNFAwtl Q α} (hdet : A.IsDet) :
    (A.noLoop).IsDet := by
  rw [isDet_iff] at hdet ⊢
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q₀, hq₀, huniq⟩ := hdet.1
    refine ⟨(q₀, ∅), ⟨hq₀, rfl⟩, ?_⟩
    rintro ⟨q, S⟩ ⟨hq, rfl⟩
    exact Prod.ext (huniq q hq) rfl
  · rintro ⟨q, S⟩ a ⟨p₁, S₁⟩ ⟨hp₁, rfl⟩ ⟨p₂, S₂⟩ ⟨hp₂, rfl⟩
    exact Prod.ext (hdet.2.1 q a hp₁ hp₂) rfl
  · rintro ⟨q, S⟩ T hEnd ⟨p₁, S₁⟩ hp₁ ⟨p₂, S₂⟩ hp₂
    simp only [noLoop] at hEnd
    cases hA : A.deltaEnd q with
    | accept => rw [hA] at hEnd; cases hEnd
    | cont T₀ =>
      rw [hA] at hEnd
      cases hEnd
      exact Prod.ext (hdet.2.2 q T₀ hA hp₁.1 hp₂.1) (hp₁.2.2.trans hp₂.2.2.symm)

private def projNoLoopConfig {Q α : Type*} : Config (Q × Set Q) α → Config Q α
  | .running x qs w => .running x qs.1 w
  | .accept => .accept
  | .reject => .reject

private theorem noLoop_step_proj {Q α : Type*} {A : NrNFAwtl Q α}
    {c₁ c₂ : Config (Q × Set Q) α} (h : (A.noLoop).Step c₁ c₂) :
    A.Step (projNoLoopConfig c₁) (projNoLoopConfig c₂) ∨ c₂ = .reject := by
  cases h with
  | read hu ha hq' => exact Or.inl (.read hu ha hq'.1)
  | rejectLetter _ _ _ => exact Or.inr rfl
  | @restart q₁ q₂ x w S hw hEnd hq' =>
    simp only [noLoop] at hEnd
    cases hA : A.deltaEnd q₁.1 with
    | accept => rw [hA] at hEnd; cases hEnd
    | cont T =>
      rw [hA] at hEnd; cases hEnd
      exact Or.inl (.restart hw hA hq'.1)
  | @acceptEnd q₁ x w hw hEnd =>
    simp only [noLoop] at hEnd
    cases hA : A.deltaEnd q₁.1 with
    | accept => exact Or.inl (.acceptEnd hw hA)
    | cont T => rw [hA] at hEnd; cases hEnd
  | rejectEnd _ _ => exact Or.inr rfl

private theorem noLoop_steps_accept_proj {Q α : Type*} {A : NrNFAwtl Q α}
    {c : Config (Q × Set Q) α} (h : (A.noLoop).Steps c .accept) :
    A.Steps (projNoLoopConfig c) .accept := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hstep hrest ih =>
    rcases noLoop_step_proj hstep with hA | rfl
    · exact .head hA ih
    · cases hrest using Relation.ReflTransGen.head_induction_on with
      | head hbad _ => exact False.elim (not_step_reject hbad)

/-- `A.noLoop` accepts the exact same language as `A`. -/
theorem NrNFAwtl.noLoop_language {Q α : Type*} (A : NrNFAwtl Q α) :
    (A.noLoop).language = A.language := by
  classical
  ext w
  simp only [mem_language_iff, accepts_iff]
  constructor
  · rintro ⟨⟨q₀, S₀⟩, ⟨hq₀, _⟩, hsteps⟩
    exact ⟨q₀, hq₀, noLoop_steps_accept_proj hsteps⟩
  · rintro ⟨q₀, hq₀, hsteps⟩
    suffices ∀ n x q w S,
        A.StepsN n (.running x q w) .accept →
        (∀ m < n, ¬ A.StepsN m (.running x q w) .accept) →
        (∀ p ∈ S, x = [] ∧ ∀ T, A.deltaEnd p = .cont T →
          ∀ r ∈ T, ∀ k < n, ¬ A.StepsN k (.running [] r w) .accept) →
        (A.noLoop).Steps (.running x (q, S) w) .accept by
      have hex : ∃ n, A.StepsN n (.running [] q₀ w) .accept :=
        steps_iff_exists_stepsN.mp hsteps
      let n := Nat.find hex
      have hn : A.StepsN n (.running [] q₀ w) .accept := Nat.find_spec hex
      have hmin : ∀ m < n, ¬ A.StepsN m (.running [] q₀ w) .accept :=
        fun m hm => Nat.find_min hex hm
      exact ⟨(q₀, ∅), ⟨hq₀, rfl⟩, this n [] q₀ w ∅ hn hmin (by simp)⟩
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x q w S hn hmin hinv
      cases hn with
      | @succ n' _ c₂ _ hstep hrest =>
        cases hstep with
        | @read _ q' _ u v a hu ha hq' =>
          have hex' : ∃ m, A.StepsN m (.running (x ++ u) q' v) .accept := ⟨n', hrest⟩
          let m := Nat.find hex'
          have hm_le : m ≤ n' := Nat.find_min' hex' hrest
          have hsub := ih m (by omega) (x ++ u) q' v ∅ (Nat.find_spec hex')
            (fun k hk => Nat.find_min hex' hk) (by simp)
          exact .head (.read hu ha ⟨hq', rfl⟩) hsub
        | rejectLetter _ _ _ =>
          cases hrest with
          | succ hbad _ => exact False.elim (not_step_reject hbad)
        | @restart _ q' _ _ T hw hEnd hq' =>
          have hq_notmem : q ∉ S := by
            intro hqS
            obtain ⟨hx, hforb⟩ := hinv q hqS
            subst hx
            simp only [List.nil_append] at hrest
            exact hforb T hEnd q' hq' n' (Nat.lt_succ_self n') hrest
          have hex' : ∃ m, A.StepsN m (.running [] q' (x ++ w)) .accept := ⟨n', hrest⟩
          let m := Nat.find hex'
          have hm_le : m ≤ n' := Nat.find_min' hex' hrest
          have hinv' : ∀ p ∈ insert q S, ([] : List α) = [] ∧ ∀ T', A.deltaEnd p = .cont T' →
              ∀ r ∈ T', ∀ k < m, ¬ A.StepsN k (.running [] r (x ++ w)) .accept := by
            intro p hp
            refine ⟨rfl, ?_⟩
            rcases Set.mem_insert_iff.mp hp with rfl | hpS
            · intro T' hEnd' r hr k hk hrun
              rw [hEnd] at hEnd'; cases hEnd'
              exact hmin (k + 1) (by omega) (.succ (.restart hw hEnd hr) hrun)
            · obtain ⟨hx, hforb⟩ := hinv p hpS
              subst hx
              simpa only [List.nil_append] using
                fun T' hEnd' r hr k hk => hforb T' hEnd' r hr k (by omega)
          have hsub := ih m (by omega) [] q' (x ++ w) (insert q S) (Nat.find_spec hex')
            (fun k hk => Nat.find_min hex' hk) hinv'
          have hstep' : (A.noLoop).Step (.running x (q, S) w)
              (.running [] (q', insert q S) (x ++ w)) :=
            .restart (S := { p | p.1 ∈ T ∧ q ∉ S ∧ p.2 = insert q S })
              hw (by simp [noLoop, hEnd]) ⟨hq', hq_notmem, rfl⟩
          exact .head hstep' hsub
        | acceptEnd hw hEnd =>
          exact .head (.acceptEnd hw (by simp [noLoop, hEnd])) .refl
        | rejectEnd _ _ =>
          cases hrest with
          | succ hbad _ => exact False.elim (not_step_reject hbad)

/-! ## Construction 2: Complete Tape Erasure Before Accepting (`main.tex:541-560`) -/

/-- Complete-erasing construction `C` from `main.tex:544-554`: adds a fresh state `none` (`q_e`)
with `τ(q_e) = ∅` that erases all remaining letters before accepting. -/
def NrNFAwtl.completeErase {Q α : Type*} (A : NrNFAwtl Q α) : NrNFAwtl (Option Q) α where
  tau
    | some q => A.tau q
    | none => ∅
  init := Option.some '' A.init
  delta
    | some q, a => Option.some '' A.delta q a
    | none, _ => {none}
  deltaEnd
    | some q =>
      match A.deltaEnd q with
      | .accept => .cont {none}
      | .cont S => .cont (Option.some '' S)
    | none => .accept
  translucent_delta q a ha := by
    cases q with
    | none => cases ha
    | some q => simp [A.translucent_delta q a ha]

/-- `A.completeErase` preserves determinism. -/
theorem NrNFAwtl.completeErase_isDet {Q α : Type*} {A : NrNFAwtl Q α} (hdet : A.IsDet) :
    (A.completeErase).IsDet := by
  rw [isDet_iff] at hdet ⊢
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q₀, hq₀, huniq⟩ := hdet.1
    refine ⟨some q₀, ⟨q₀, hq₀, rfl⟩, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    exact congrArg Option.some (huniq q hq)
  · intro q a x hx y hy
    cases q with
    | none =>
      simp only [completeErase, Set.mem_singleton_iff] at hx hy
      exact hx.trans hy.symm
    | some q =>
      rcases hx with ⟨r₁, hr₁, rfl⟩
      rcases hy with ⟨r₂, hr₂, rfl⟩
      exact congrArg Option.some (hdet.2.1 q a hr₁ hr₂)
  · intro q S hEnd x hx y hy
    cases q with
    | none => simp [completeErase] at hEnd
    | some q =>
      simp only [completeErase] at hEnd
      cases hA : A.deltaEnd q with
      | accept =>
        rw [hA] at hEnd; cases hEnd
        simp only [Set.mem_singleton_iff] at hx hy
        exact hx.trans hy.symm
      | cont S₀ =>
        rw [hA] at hEnd; cases hEnd
        rcases hx with ⟨r₁, hr₁, rfl⟩
        rcases hy with ⟨r₂, hr₂, rfl⟩
        exact congrArg Option.some (hdet.2.2 q S₀ hA hr₁ hr₂)

/-- From state `none` (`q_e`) with any suffix `w`, `completeErase` erases `w` and accepts. -/
private theorem completeErase_none_accepts {Q α : Type*} (A : NrNFAwtl Q α)
    (x w : List α) : (A.completeErase).Steps (.running x none w) .accept := by
  induction w with
  | nil =>
    exact .head (.acceptEnd (by simp) rfl) .refl
  | cons a v ih =>
    have hstep : (A.completeErase).Step (.running x none ([] ++ a :: v))
        (.running (x ++ []) none v) :=
      .read (by simp) (by simp [completeErase]) (by simp [completeErase])
    simp only [List.nil_append, List.append_nil] at hstep
    exact .head hstep ih

/-- Reachable configurations of `completeErase A` in state `none` always have `left = []`. -/
private theorem completeErase_none_left_nil {Q α : Type*} (A : NrNFAwtl Q α)
    {q₀ : Q} {w : List α} {x u : List α}
    (h : (A.completeErase).Steps (.running [] (some q₀) w) (.running x none u)) :
    x = [] := by
  suffices ∀ c₁ c₂, (A.completeErase).Steps c₁ c₂ →
      (∀ x₁ u₁, c₁ = .running x₁ none u₁ → x₁ = []) →
      (∀ x₂ u₂, c₂ = .running x₂ none u₂ → x₂ = []) by
    exact this _ _ h (fun _ _ hc => by cases hc) x u rfl
  intro c₁ c₂ hsteps
  induction hsteps with
  | refl => intro h1; exact h1
  | tail _ hstep ih =>
    intro h1 x₂ u₂ hc₂
    have hmid := ih h1
    subst hc₂
    cases hstep with
    | @read q₁ _ x₁ u₁ _ a hu _ hq' =>
      cases q₁ with
      | some q₁ =>
        simp only [completeErase, Set.mem_image, reduceCtorEq, and_false, exists_false] at hq'
      | none =>
        have hx₁ := hmid x₁ _ rfl
        have hu₁ : u₁ = [] := by
          cases u₁ with
          | nil => rfl
          | cons b bs => exact False.elim (hu b List.mem_cons_self)
        simp [hx₁, hu₁]
    | restart _ _ _ => rfl

/-- `A.completeErase` accepts only after reading and deleting its tape completely. -/
theorem NrNFAwtl.completeErase_acceptsOnlyEmpty {Q α : Type*} (A : NrNFAwtl Q α) :
    (A.completeErase).AcceptsOnlyEmpty := by
  rintro _ ⟨q₀, _, rfl⟩ w x q u hreach hacc
  cases hacc with
  | acceptEnd hw hEnd =>
    cases q with
    | some q =>
      simp only [completeErase] at hEnd
      cases hA : A.deltaEnd q <;> rw [hA] at hEnd <;> cases hEnd
    | none =>
      refine ⟨completeErase_none_left_nil A hreach, ?_⟩
      cases u with
      | nil => rfl
      | cons b bs => exact False.elim (hw b List.mem_cons_self)

private def completeEraseConfig {Q α : Type*} : Config Q α → Config (Option Q) α
  | .running x q w => .running x (some q) w
  | .accept => .accept
  | .reject => .reject

/-- `A.completeErase` accepts the same language as `A`. -/
theorem NrNFAwtl.completeErase_language {Q α : Type*} (A : NrNFAwtl Q α) :
    (A.completeErase).language = A.language := by
  ext w
  simp only [mem_language_iff, accepts_iff]
  constructor
  · rintro ⟨_, ⟨q₀, hq₀, rfl⟩, hsteps⟩
    refine ⟨q₀, hq₀, ?_⟩
    suffices ∀ c, (A.completeErase).Steps c .accept →
        ∀ x q u, c = .running x (some q) u → A.Steps (.running x q u) .accept by
      exact this _ hsteps [] q₀ w rfl
    intro c hsteps
    induction hsteps using Relation.ReflTransGen.head_induction_on with
    | refl => intro x q u hc; cases hc
    | head hstep hrest ih =>
      intro x q u hc
      subst hc
      cases hstep with
      | read hu ha hq' =>
        rcases hq' with ⟨r, hr, rfl⟩
        exact .head (.read hu ha hr) (ih _ _ _ rfl)
      | rejectLetter _ _ _ =>
        cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (not_step_reject hbad)
      | @restart _ q' _ _ S hw hEnd hq' =>
        simp only [completeErase] at hEnd
        cases hA : A.deltaEnd q with
        | accept =>
          rw [hA] at hEnd; cases hEnd
          exact .head (.acceptEnd hw hA) .refl
        | cont S₀ =>
          rw [hA] at hEnd; cases hEnd
          rcases hq' with ⟨r, hr, rfl⟩
          exact .head (.restart hw hA hr) (ih _ _ _ rfl)
      | acceptEnd _ hEnd =>
        simp only [completeErase] at hEnd
        cases hA : A.deltaEnd q <;> rw [hA] at hEnd <;> cases hEnd
      | rejectEnd _ _ =>
        cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (not_step_reject hbad)
  · rintro ⟨q₀, hq₀, hsteps⟩
    refine ⟨some q₀, ⟨q₀, hq₀, rfl⟩, ?_⟩
    suffices ∀ c, A.Steps c .accept → (A.completeErase).Steps (completeEraseConfig c) .accept by
      exact this _ hsteps
    intro c hsteps
    induction hsteps using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head hstep hrest ih =>
      cases hstep with
      | read hu ha hq' =>
        exact .head (.read hu ha ⟨_, hq', rfl⟩) ih
      | rejectLetter _ _ _ =>
        cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (not_step_reject hbad)
      | restart hw hEnd hq' =>
        exact .head (.restart hw (by simp [completeErase, hEnd])
          (Set.mem_image_of_mem Option.some hq')) ih
      | acceptEnd hw hEnd =>
        refine .head (.restart hw (by simp [completeErase, hEnd]) (Set.mem_singleton none)) ?_
        exact completeErase_none_accepts A [] _
      | rejectEnd _ _ =>
        cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (not_step_reject hbad)

/-- `completeErase` preserves `NoInfiniteComp`. -/
theorem NrNFAwtl.completeErase_noInfiniteComp {Q α : Type*} {A : NrNFAwtl Q α}
    (hno : A.NoInfiniteComp) : (A.completeErase).NoInfiniteComp := by
  rintro ⟨f, hf⟩
  have hnone_fin : ∀ w k x, f k = .running x none w → False := by
    intro w
    induction w with
    | nil =>
      intro k x hfk
      have hs := hf k
      generalize hc : f k = c₀ at hs
      generalize hc₂ : f (k + 1) = c₂ at hs
      rw [hfk] at hc
      cases hs with
      | @read _ _ _ u _ _ _ _ _ =>
        injection hc with _ _ hEq; cases u <;> simp at hEq
      | @rejectLetter _ _ u _ _ _ _ _ =>
        injection hc with _ _ hEq; cases u <;> simp at hEq
      | restart _ hEnd _ =>
        injection hc with _ hq _; subst hq; simp [completeErase] at hEnd
      | acceptEnd _ _ => exact not_step_accept (hc₂ ▸ hf (k + 1))
      | rejectEnd _ hEnd =>
        injection hc with _ hq _; subst hq; simp [completeErase] at hEnd
    | cons a v ih =>
      intro k x hfk
      have hs := hf k
      generalize hc : f k = c₀ at hs
      generalize hc₂ : f (k + 1) = c₂ at hs
      rw [hfk] at hc
      cases hs with
      | @read q₁ q' x₁ u v' a' hu ha hq' =>
        injection hc with hx hq hEq
        subst hx hq
        have hu' : u = [] := by
          cases u with
          | nil => rfl
          | cons b _ => exact False.elim (hu b List.mem_cons_self)
        subst hu'
        simp only [List.nil_append, List.cons.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        simp only [completeErase, Set.mem_singleton_iff] at hq'
        subst hq'
        exact ih (k + 1) (x ++ []) hc₂
      | rejectLetter _ _ hδ =>
        injection hc with _ hq _; subst hq
        have : none ∈ (∅ : Set (Option Q)) := hδ ▸ Set.mem_singleton none
        exact this
      | restart hw _ _ =>
        injection hc with _ hq hEq; subst hq
        exact hw a (hEq ▸ List.mem_cons_self)
      | acceptEnd hw _ =>
        injection hc with _ hq hEq; subst hq
        exact hw a (hEq ▸ List.mem_cons_self)
      | rejectEnd hw _ =>
        injection hc with _ hq hEq; subst hq
        exact hw a (hEq ▸ List.mem_cons_self)
  have hsome : ∀ k, ∃ x q w, f k = .running x (some q) w := by
    intro k
    cases hfk : f k with
    | accept => exact False.elim (not_step_accept (hfk ▸ hf k))
    | reject => exact False.elim (not_step_reject (hfk ▸ hf k))
    | running x q w =>
      cases q with
      | none => exact False.elim (hnone_fin w k x hfk)
      | some q => exact ⟨x, q, w, rfl⟩
  let g : ℕ → Config Q α := fun k =>
    match f k with
    | .running x (some q) w => .running x q w
    | _ => .reject
  apply hno
  refine ⟨g, fun k => ?_⟩
  obtain ⟨x₁, q₁, w₁, h₁⟩ := hsome k
  obtain ⟨x₂, q₂, w₂, h₂⟩ := hsome (k + 1)
  have hstep := hf k
  rw [h₁, h₂] at hstep
  dsimp only [g]
  rw [h₁, h₂]
  cases hstep with
  | read hu ha hq' =>
    rcases hq' with ⟨r, hr, hrEq⟩
    cases hrEq
    exact .read hu ha hr
  | restart hw hEnd hq' =>
    simp only [completeErase] at hEnd
    cases hA : A.deltaEnd q₁ with
    | accept =>
      rw [hA] at hEnd; cases hEnd
      simp only [Set.mem_singleton_iff] at hq'
      cases hq'
    | cont S₀ =>
      rw [hA] at hEnd; cases hEnd
      rcases hq' with ⟨r, hr, hrEq⟩
      cases hrEq
      exact .restart hw hA hr

/-- **Proposition 9 (`LemNFnrNFAwtl`, `main.tex:562-566`)**: Every finite-state `nrNFAwtl` `A`
can be converted into an equivalent finite-state `nrNFAwtl` `C` that never enters an infinite
computation, accepts only after reading and deleting its tape contents completely, and is
deterministic whenever `A` is deterministic. -/
theorem lemNFnrNFAwtl.{u, v} {Q : Type u} {α : Type v} [Finite Q] (A : NrNFAwtl Q α) :
    ∃ (Q' : Type u) (_ : Finite Q') (C : NrNFAwtl Q' α),
      C.language = A.language ∧ C.NoInfiniteComp ∧ C.AcceptsOnlyEmpty ∧ (A.IsDet → C.IsDet) := by
  refine ⟨Option (Q × Set Q), inferInstance, A.noLoop.completeErase, ?_, ?_, ?_, ?_⟩
  · rw [completeErase_language, noLoop_language]
  · exact completeErase_noInfiniteComp (noLoop_noInfiniteComp A)
  · exact completeErase_acceptsOnlyEmpty A.noLoop
  · intro hdet
    exact completeErase_isDet (noLoop_isDet hdet)

/-! ## Theorem 10: Simulating an `NFAwtl` by an `nrNFAwtl` (`main.tex:573-611`) -/

/-- The simulating `nrNFAwtl` `B` constructed from an `NFAwtl` `A` (`main.tex:579-586`):
`Sum.inl q` represents `q ∈ Q` and `Sum.inr q` represents the auxiliary returning state `q'`. -/
noncomputable def NFAwtl.toNrNFAwtl {Q α : Type*} (A : NFAwtl Q α) : NrNFAwtl (Q ⊕ Q) α where
  tau
    | .inl q => A.tau q
    | .inr _ => Set.univ
  init := Sum.inl '' A.init
  delta
    | .inl q, a => Sum.inr '' A.delta q a
    | .inr _, _ => ∅
  deltaEnd
    | .inl q => by classical exact if q ∈ A.accept then .accept else .cont ∅
    | .inr q => .cont {.inl q}
  translucent_delta q a ha := by
    cases q with
    | inl q => simp [A.translucent_delta q a ha]
    | inr _ => rfl

/-- `A.toNrNFAwtl` preserves determinism. -/
theorem NFAwtl.toNrNFAwtl_isDet {Q α : Type*} {A : NFAwtl Q α} (hdet : A.IsDet) :
    A.toNrNFAwtl.IsDet := by
  classical
  rw [NFAwtl.isDet_iff] at hdet
  rw [NrNFAwtl.isDet_iff]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q₀, hq₀, huniq⟩ := hdet.1
    refine ⟨.inl q₀, ⟨q₀, hq₀, rfl⟩, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    exact congrArg Sum.inl (huniq q hq)
  · intro q a x hx y hy
    cases q with
    | inr _ => exact hx.elim
    | inl q =>
      rcases hx with ⟨r₁, hr₁, rfl⟩
      rcases hy with ⟨r₂, hr₂, rfl⟩
      exact congrArg Sum.inr (hdet.2 q a hr₁ hr₂)
  · intro q S hEnd x hx y hy
    cases q with
    | inl q =>
      by_cases hq : q ∈ A.accept
      · simp only [toNrNFAwtl, hq, ↓reduceIte] at hEnd; cases hEnd
      · simp only [toNrNFAwtl, hq, ↓reduceIte, EndAction.cont.injEq] at hEnd
        subst hEnd
        exact hx.elim
    | inr q =>
      simp only [toNrNFAwtl, EndAction.cont.injEq] at hEnd
      subst hEnd
      simp only [Set.mem_singleton_iff] at hx hy
      exact hx.trans hy.symm

/-- `A.toNrNFAwtl` accepts the exact same language as `A`. -/
theorem NFAwtl.toNrNFAwtl_language {Q α : Type*} (A : NFAwtl Q α) :
    A.toNrNFAwtl.language = A.language := by
  classical
  ext w
  simp only [NrNFAwtl.mem_language_iff, NrNFAwtl.accepts_iff,
    NFAwtl.mem_language_iff, NFAwtl.accepts_iff]
  constructor
  · rintro ⟨_, ⟨q₀, hq₀, rfl⟩, hsteps⟩
    refine ⟨q₀, hq₀, ?_⟩
    suffices ∀ c, A.toNrNFAwtl.Steps c .accept →
        ∀ x q u, (c = .running x (.inl q) u → x = [] → A.Steps (.running q u) .accept) ∧
          (c = .running x (.inr q) u → A.Steps (.running q (x ++ u)) .accept) by
      exact (this _ hsteps [] q₀ w).1 rfl rfl
    intro c hsteps
    induction hsteps using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro x q u
      exact ⟨fun hc _ => (by cases hc), fun hc => (by cases hc)⟩
    | head hstep hrest ih =>
      intro x q u
      constructor
      · intro hc hx; subst hc hx
        cases hstep with
        | @read _ q' _ u₁ v a hu ha hq' =>
          rcases hq' with ⟨r, hr, rfl⟩
          have hsub := (ih ([] ++ u₁) r v).2 rfl
          simp only [List.nil_append] at hsub
          exact .head (.read hu ha hr) hsub
        | rejectLetter _ _ _ =>
          cases hrest using Relation.ReflTransGen.head_induction_on with
          | head hbad _ => exact False.elim (NrNFAwtl.not_step_reject hbad)
        | restart _ hEnd hq' =>
          by_cases hq : q ∈ A.accept
          · simp only [toNrNFAwtl, hq, ↓reduceIte] at hEnd; cases hEnd
          · simp only [toNrNFAwtl, hq, ↓reduceIte, EndAction.cont.injEq] at hEnd
            subst hEnd
            exact hq'.elim
        | acceptEnd hw hEnd =>
          by_cases hq : q ∈ A.accept
          · exact .head (.acceptEnd hw hq) .refl
          · simp [toNrNFAwtl, hq] at hEnd
        | rejectEnd _ _ =>
          cases hrest using Relation.ReflTransGen.head_induction_on with
          | head hbad _ => exact False.elim (NrNFAwtl.not_step_reject hbad)
      · intro hc; subst hc
        cases hstep with
        | read _ ha _ => exact False.elim (ha trivial)
        | rejectLetter _ ha _ => exact False.elim (ha trivial)
        | restart _ hEnd hq' =>
          simp only [toNrNFAwtl, EndAction.cont.injEq] at hEnd
          subst hEnd
          simp only [Set.mem_singleton_iff] at hq'
          subst hq'
          exact (ih [] q (x ++ u)).1 rfl rfl
        | acceptEnd _ hEnd => simp [toNrNFAwtl] at hEnd
        | rejectEnd _ hEnd => simp [toNrNFAwtl] at hEnd
  · rintro ⟨q₀, hq₀, hsteps⟩
    refine ⟨.inl q₀, ⟨q₀, hq₀, rfl⟩, ?_⟩
    suffices ∀ c, A.Steps c .accept →
        ∀ q u, c = .running q u → A.toNrNFAwtl.Steps (.running [] (.inl q) u) .accept by
      exact this _ hsteps q₀ w rfl
    intro c hsteps
    induction hsteps using Relation.ReflTransGen.head_induction_on with
    | refl => intro q u hc; cases hc
    | head hstep hrest ih =>
      intro q u hc; subst hc
      cases hstep with
      | @read _ q' u₁ v a hu ha hq' =>
        have h1 : A.toNrNFAwtl.Step (.running [] (.inl q) (u₁ ++ a :: v))
            (.running ([] ++ u₁) (.inr q') v) :=
          .read hu ha ⟨q', hq', rfl⟩
        have h2 : A.toNrNFAwtl.Step (.running ([] ++ u₁) (.inr q') v)
            (.running [] (.inl q') (([] ++ u₁) ++ v)) :=
          .restart (fun _ _ => trivial) rfl (Set.mem_singleton (Sum.inl q'))
        simp only [List.nil_append] at h1 h2
        exact .head h1 (.head h2 (ih q' (u₁ ++ v) rfl))
      | rejectLetter _ _ _ =>
        cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
      | acceptEnd hw hq =>
        exact .head (.acceptEnd hw (by simp [toNrNFAwtl, hq])) .refl
      | rejectEnd _ _ =>
        cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)

/-- **Theorem 10 (`ThmNFAwtlInnrNFAwtl`, `main.tex:573-576`)**: From any `NFAwtl` `A`, one can
construct an `nrNFAwtl` `B` with `L(B) = L(A)`, and if `A` is deterministic then so is `B`. -/
theorem thmNFAwtlInNrNFAwtl {Q α : Type*} (A : NFAwtl Q α) :
    ∃ (B : NrNFAwtl (Q ⊕ Q) α), B.language = A.language ∧ (A.IsDet → B.IsDet) :=
  ⟨A.toNrNFAwtl, A.toNrNFAwtl_language, A.toNrNFAwtl_isDet⟩

/-- Class-level inclusion `L(NFAwtl) ⊆ L(nrNFAwtl)` from Theorem 10. -/
theorem inNFAwtl_subset_inNrNFAwtl {α : Type*} {L : Language α} (h : InNFAwtl L) :
    InNrNFAwtl L := by
  obtain ⟨Q, _, A, rfl⟩ := inNFAwtl_iff.mp h
  rw [← A.toNrNFAwtl_language]
  exact inNrNFAwtl_of_finite A.toNrNFAwtl

/-- Class-level inclusion `L(DFAwtl) ⊆ L(nrDFAwtl)` from Theorem 10. -/
theorem inDFAwtl_subset_inNrDFAwtl {α : Type*} {L : Language α} (h : InDFAwtl L) :
    InNrDFAwtl L := by
  obtain ⟨Q, _, A, hdet, rfl⟩ := inDFAwtl_iff.mp h
  rw [← A.toNrNFAwtl_language]
  exact inNrDFAwtl_of_finite A.toNrNFAwtl (A.toNrNFAwtl_isDet hdet)

/-! ## Example 8 (`Ex2`, `main.tex:527-539`) -/

/-- Two-letter alphabet `{a, b}` used in Example 8 and Proposition 14. -/
inductive AB where
  /-- Letter `a`. -/
  | a
  /-- Letter `b`. -/
  | b
  deriving DecidableEq

/-- `Finite` instance for `AB`. -/
instance : Finite AB :=
  Finite.of_equiv Bool
    { toFun := fun b => if b then .a else .b
      invFun := fun | .a => true | .b => false
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Three-state set `{p, q, r}` for Example 8 (`Ex2`). -/
inductive Ex2State where
  /-- State `p`. -/
  | p
  /-- State `q`. -/
  | q
  /-- State `r`. -/
  | r
  deriving DecidableEq

/-- `Finite` instance for `Ex2State`. -/
instance : Finite Ex2State :=
  Finite.of_equiv (Fin 3)
    { toFun := fun | 0 => .p | 1 => .q | 2 => .r
      invFun := fun | .p => 0 | .q => 1 | .r => 2
      left_inv := fun i => by
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- The 3-state `nrNFAwtl` of Example 8 (`Ex2`, `main.tex:527-539`). -/
def ex2Auto : NrNFAwtl Ex2State AB where
  tau _ := {.a}
  init := {.p}
  delta
    | .p, .b => {.q}
    | _, _ => ∅
  deltaEnd
    | .p => .cont {.q, .r}
    | .q => .cont {.p}
    | .r => .accept
  translucent_delta s c hc := by
    cases s <;> cases c <;> simp_all

/-- Example 8 (`Ex2`): on `aabaa`, `ex2Auto` admits an infinite computation cycling between
`p aaaa ◁` and `q aaaa ◁`. -/
theorem ex2_infinite_comp :
    ∃ f : ℕ → Config Ex2State AB,
      f 0 = .running [] .p [.a, .a, .b, .a, .a] ∧ ∀ n, ex2Auto.Step (f n) (f (n + 1)) := by
  let f : ℕ → Config Ex2State AB
    | 0 => .running [] .p [.a, .a, .b, .a, .a]
    | 1 => .running [.a, .a] .q [.a, .a]
    | n + 2 => if n % 2 = 0 then .running [] .p [.a, .a, .a, .a]
               else .running [] .q [.a, .a, .a, .a]
  refine ⟨f, rfl, fun n => ?_⟩
  match n with
  | 0 =>
    exact Step.read (x := []) (u := [AB.a, AB.a]) (a := AB.b) (v := [AB.a, AB.a])
      (by simp [ex2Auto]) (by simp [ex2Auto]) (by simp [ex2Auto])
  | 1 =>
    exact Step.restart (x := [AB.a, AB.a]) (w := [AB.a, AB.a])
      (by simp [ex2Auto]) rfl (by simp)
  | n + 2 =>
    dsimp only [f]
    split_ifs with h1 h2
    · omega
    · exact Step.restart (x := []) (w := [AB.a, AB.a, AB.a, AB.a])
        (by simp [ex2Auto]) rfl (by simp)
    · exact Step.restart (x := []) (w := [AB.a, AB.a, AB.a, AB.a])
        (by simp [ex2Auto]) rfl (by simp)
    · omega

/-- Example 8 (`Ex2`): on `aabaa`, the loop-eliminated automaton `ex2Auto.noLoop` rejects the
repeating branch while still accepting `aabaa` via state `r`. -/
theorem ex2_noLoop_branch_rejects_and_accepts :
    (ex2Auto.noLoop).Steps (.running [] (.p, ∅) [.a, .a, .b, .a, .a]) .reject ∧
    [.a, .a, .b, .a, .a] ∈ (ex2Auto.noLoop).language := by
  constructor
  · have h1 : (ex2Auto.noLoop).Step (.running [] (.p, ∅) [.a, .a, .b, .a, .a])
        (.running [.a, .a] (.q, ∅) [.a, .a]) :=
      Step.read (x := []) (u := [AB.a, AB.a]) (a := AB.b) (v := [AB.a, AB.a])
        (by simp [noLoop, ex2Auto]) (by simp [noLoop, ex2Auto]) (by simp [noLoop, ex2Auto])
    have h2 : (ex2Auto.noLoop).Step (.running [.a, .a] (.q, ∅) [.a, .a])
        (.running [] (.p, {.q}) [.a, .a, .a, .a]) :=
      Step.restart (by simp [noLoop, ex2Auto]) rfl (by simp)
    have h3 : (ex2Auto.noLoop).Step (.running [] (.p, {.q}) [.a, .a, .a, .a])
        (.running [] (.q, {.p, .q}) [.a, .a, .a, .a]) :=
      Step.restart (by simp [noLoop, ex2Auto]) rfl (by simp)
    have h4 : (ex2Auto.noLoop).Step (.running [] (.q, {.p, .q}) [.a, .a, .a, .a]) .reject := by
      refine Step.rejectEnd (by simp [noLoop, ex2Auto]) ?_
      simp only [noLoop, ex2Auto, EndAction.cont.injEq]
      ext ⟨s, S⟩
      simp
    exact .head h1 (.head h2 (.head h3 (.head h4 .refl)))
  · rw [noLoop_language, mem_language_iff, accepts_iff]
    refine ⟨.p, rfl, ?_⟩
    have h1 : ex2Auto.Step (.running [] .p [.a, .a, .b, .a, .a])
        (.running [.a, .a] .q [.a, .a]) :=
      Step.read (x := []) (u := [AB.a, AB.a]) (a := AB.b) (v := [AB.a, AB.a])
        (by simp [ex2Auto]) (by simp [ex2Auto]) (by simp [ex2Auto])
    have h2 : ex2Auto.Step (.running [.a, .a] .q [.a, .a])
        (.running [] .p [.a, .a, .a, .a]) :=
      Step.restart (by simp [ex2Auto]) rfl (by simp)
    have h3 : ex2Auto.Step (.running [] .p [.a, .a, .a, .a])
        (.running [] .r [.a, .a, .a, .a]) :=
      Step.restart (by simp [ex2Auto]) rfl (by simp)
    have h4 : ex2Auto.Step (.running [] .r [.a, .a, .a, .a]) .accept :=
      Step.acceptEnd (by simp [ex2Auto]) rfl
    exact .head h1 (.head h2 (.head h3 (.head h4 .refl)))

end Papers.arxiv_2208_14729
