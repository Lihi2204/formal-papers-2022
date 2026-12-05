module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoze Wu, Aleksandar Zeljić, Guy Katz,
   Clark Barrett, "Efficient Neural Network Analysis with Sum-of-Infeasibilities",
   arXiv:2203.11201 (v1), https://arxiv.org/abs/2203.11201. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11201.Algorithm

/-!
# ReLU Branching, Bound Tightening, and Complete Verification (Algorithm 1)

Formalizes bound-constrained branch sub-problems (`branchQuery`), active/inactive ReLU splitting
(`NeuronBounds.splitActive`, `NeuronBounds.splitInactive`), sound bound refinement
(`BoundsRefines`), strict termination via unfixed ReLU count (`numUnfixed`), Algorithm 1
(`completeSearch`), and its end-to-end instantiation with `deepSoISolve`
(`completeSearchWithDeepSoI`).

## Main declarations

- `InNeuronBounds`, `branchQuery`, `soundBounds_branchQuery`, `branchQuery_models_iff`,
  `branchQuery_isSat_iff_of_soundBounds`: branch sub-problem queries with automatic `SoundBounds`.
- `NeuronBounds.splitActive`, `NeuronBounds.splitInactive`, `numUnfixed`,
  `numUnfixed_splitActive_lt`, `numUnfixed_splitInactive_lt`, `branchQuery_isSat_iff_split`:
  active/inactive ReLU branching, strict measure decrease, and branching equisatisfiability.
- `BoundsRefines`, `boundsRefines_refl`, `branchQuery_isSat_iff_of_refines`,
  `numUnfixed_le_of_refines`: sound bound tightening contract preserving equisatisfiability and
  decreasing unfixed ReLU count.
- `completeSearch`, `completeSearch_sound_and_complete`, `completeSearchWithDeepSoI`,
  `completeSearchWithDeepSoI_iff_isSat`: Algorithm 1 complete verification and full soundness and
  completeness theorem (`(completeSearchWithDeepSoI ...).isSome ↔ q.IsSat`).

## Source correspondence

From `arXiv:2203.11201v1`, Sections 3 and 5 (`30background.tex`, `32complete.tex`):
- `30background.tex:116-172` (Algorithm 1, ): `branchQuery`, `BoundsRefines`,
  `completeSearch`, `completeSearch_sound_and_complete`.
- `32complete.tex:129-160` (Section 5.2): `NeuronBounds.splitActive`, `NeuronBounds.splitInactive`,
  `completeSearchWithDeepSoI`, `completeSearchWithDeepSoI_iff_isSat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_11201

open VerificationQuery

/-! ### ReLU Branching, Bound Tightening, and Algorithm 1 Complete Verification -/

section BranchingAndCompleteSearch

variable {N : Type*} {net : ReluNetwork N}

/-- An assignment respects pre-activation bounds `b` at every ReLU neuron. -/
def InNeuronBounds (net : ReluNetwork N) (b : NeuronBounds net) (α : Assignment net) : Prop :=
  ∀ r : net.ReluNeuron,
    b.lower r ≤ preVal net α r.1 r.2.not_isInput ∧
      preVal net α r.1 r.2.not_isInput ≤ b.upper r

lemma inNeuronBounds_def (net : ReluNetwork N) (b : NeuronBounds net) (α : Assignment net) :
    InNeuronBounds net b α =
      (∀ r : net.ReluNeuron,
        b.lower r ≤ preVal net α r.1 r.2.not_isInput ∧
          preVal net α r.1 r.2.not_isInput ≤ b.upper r) :=
  rfl

/-- Sub-problem verification query induced by branch bounds `b`: restricts the input specification
`P_in` to inputs whose forward evaluation keeps every ReLU pre-activation within `[l(r), u(r)]`. -/
noncomputable def branchQuery [Fintype N] (q : VerificationQuery net) (b : NeuronBounds net) :
    VerificationQuery net where
  prop :=
    { pin := fun x ↦ q.prop.pin x ∧
        ∀ r : net.ReluNeuron,
          b.lower r ≤ net.evalPre x r.1 ∧ net.evalPre x r.1 ≤ b.upper r
      pout := q.prop.pout }

/-- Every assignment satisfying `branchQuery q b` automatically respects `b` (hence `SoundBounds`
holds unconditionally for `branchQuery q b`). -/
theorem soundBounds_branchQuery [Fintype N] (q : VerificationQuery net) (b : NeuronBounds net) :
    SoundBounds (branchQuery q b) b := by
  intro α hα r
  have heq := (affineHolds_and_reluHolds_iff_eq_canonical net α).mp ⟨hα.1, hα.2.1⟩
  have hpin := hα.2.2.1.2 r
  have hpre : preVal net α r.1 r.2.not_isInput = net.evalPre (inputOf net α) r.1 := by
    conv_lhs => rw [heq]
    rfl
  rw [hpre]
  exact hpin

/-- Exact characterization of solutions to `branchQuery q b`: `q.Models α ∧ InNeuronBounds net b α`.
-/
theorem branchQuery_models_iff [Fintype N] (q : VerificationQuery net) (b : NeuronBounds net)
    (α : Assignment net) :
    (branchQuery q b).Models α ↔ q.Models α ∧ InNeuronBounds net b α := by
  constructor
  · intro hα
    have hq : q.Models α := ⟨hα.1, hα.2.1, hα.2.2.1.1, hα.2.2.2⟩
    exact ⟨hq, soundBounds_branchQuery q b α hα⟩
  · rintro ⟨hq, hin⟩
    refine ⟨hq.1, hq.2.1, ⟨hq.2.2.1, fun r ↦ ?_⟩, hq.2.2.2⟩
    have heq := (affineHolds_and_reluHolds_iff_eq_canonical net α).mp ⟨hq.1, hq.2.1⟩
    have hpre : net.evalPre (inputOf net α) r.1 = preVal net α r.1 r.2.not_isInput := by
      conv_rhs => rw [heq]
      rfl
    rw [hpre]
    exact hin r

/-- At the root query with validated `SoundBounds q b`, `branchQuery q b` is equisatisfiable with
`q`. -/
theorem branchQuery_isSat_iff_of_soundBounds [Fintype N] {q : VerificationQuery net}
    {b : NeuronBounds net} (hb : SoundBounds q b) :
    (branchQuery q b).IsSat ↔ q.IsSat := by
  refine exists_congr fun α ↦ ?_
  rw [branchQuery_models_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hb α h⟩⟩

/-- Active branch of `NeuronBounds` splitting on unfixed ReLU `r` (`0 ≤ r^b`). -/
def NeuronBounds.splitActive [DecidableEq N] (b : NeuronBounds net) (r : net.ReluNeuron)
    (hr : b.IsUnfixed r) : NeuronBounds net where
  lower s := if s = r then 0 else b.lower s
  upper := b.upper
  lower_le_upper s := by
    by_cases hs : s = r
    · subst hs; simp [hr.2.le]
    · simp [hs, b.lower_le_upper s]

/-- Inactive branch of `NeuronBounds` splitting on unfixed ReLU `r` (`r^b ≤ 0`). -/
def NeuronBounds.splitInactive [DecidableEq N] (b : NeuronBounds net) (r : net.ReluNeuron)
    (hr : b.IsUnfixed r) : NeuronBounds net where
  lower := b.lower
  upper s := if s = r then 0 else b.upper s
  lower_le_upper s := by
    by_cases hs : s = r
    · subst hs; simp [hr.1.le]
    · simp [hs, b.lower_le_upper s]

@[simp, grind =]
lemma NeuronBounds.splitActive_lower [DecidableEq N] (b : NeuronBounds net) (r : net.ReluNeuron)
    (hr : b.IsUnfixed r) (s : net.ReluNeuron) :
    (b.splitActive r hr).lower s = if s = r then 0 else b.lower s :=
  rfl

@[simp, grind =]
lemma NeuronBounds.splitActive_upper [DecidableEq N] (b : NeuronBounds net) (r : net.ReluNeuron)
    (hr : b.IsUnfixed r) (s : net.ReluNeuron) :
    (b.splitActive r hr).upper s = b.upper s :=
  rfl

@[simp, grind =]
lemma NeuronBounds.splitInactive_lower [DecidableEq N] (b : NeuronBounds net) (r : net.ReluNeuron)
    (hr : b.IsUnfixed r) (s : net.ReluNeuron) :
    (b.splitInactive r hr).lower s = b.lower s :=
  rfl

@[simp, grind =]
lemma NeuronBounds.splitInactive_upper [DecidableEq N] (b : NeuronBounds net) (r : net.ReluNeuron)
    (hr : b.IsUnfixed r) (s : net.ReluNeuron) :
    (b.splitInactive r hr).upper s = if s = r then 0 else b.upper s :=
  rfl

/-- Number of unfixed (crossing) ReLU neurons under `b`. -/
noncomputable def numUnfixed [Fintype N] (b : NeuronBounds net) : ℕ :=
  (@Finset.filter net.ReluNeuron (fun r ↦ b.IsUnfixed r) (fun _ ↦ Classical.propDecidable _)
    Finset.univ).card

lemma numUnfixed_eq_zero_iff [Fintype N] (b : NeuronBounds net) :
    numUnfixed b = 0 ↔ ∀ r : net.ReluNeuron, b.IsFixed r := by
  classical
  simp only [numUnfixed, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, NeuronBounds.isUnfixed_iff_not_isFixed, not_not]

/-- Splitting on an unfixed ReLU in the active branch strictly decreases `numUnfixed`. -/
theorem numUnfixed_splitActive_lt [Fintype N] [DecidableEq N] (b : NeuronBounds net)
    (r : net.ReluNeuron) (hr : b.IsUnfixed r) :
    numUnfixed (b.splitActive r hr) < numUnfixed b := by
  classical
  refine Finset.card_lt_card ⟨fun s hs ↦ ?_, fun hsub ↦ ?_⟩
  · have hmem := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩
    by_cases hsr : s = r
    · subst hsr
      exfalso
      have hl : (b.splitActive s hr).lower s = 0 := by simp [NeuronBounds.splitActive]
      exact (ne_of_lt hmem.1) hl
    · have hl : (b.splitActive r hr).lower s = b.lower s := by simp [NeuronBounds.splitActive, hsr]
      have hu : (b.splitActive r hr).upper s = b.upper s := rfl
      exact ⟨hl ▸ hmem.1, hu ▸ hmem.2⟩
  · have hmem := (Finset.mem_filter.mp
      (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩))).2
    have hl : (b.splitActive r hr).lower r = 0 := by simp [NeuronBounds.splitActive]
    exact (ne_of_lt hmem.1) hl

/-- Splitting on an unfixed ReLU in the inactive branch strictly decreases `numUnfixed`. -/
theorem numUnfixed_splitInactive_lt [Fintype N] [DecidableEq N] (b : NeuronBounds net)
    (r : net.ReluNeuron) (hr : b.IsUnfixed r) :
    numUnfixed (b.splitInactive r hr) < numUnfixed b := by
  classical
  refine Finset.card_lt_card ⟨fun s hs ↦ ?_, fun hsub ↦ ?_⟩
  · have hmem := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩
    by_cases hsr : s = r
    · subst hsr
      exfalso
      have hu : (b.splitInactive s hr).upper s = 0 := by simp [NeuronBounds.splitInactive]
      exact (ne_of_gt hmem.2) hu
    · have hl : (b.splitInactive r hr).lower s = b.lower s := rfl
      have hu : (b.splitInactive r hr).upper s = b.upper s := by
        simp [NeuronBounds.splitInactive, hsr]
      exact ⟨hl ▸ hmem.1, hu ▸ hmem.2⟩
  · have hmem := (Finset.mem_filter.mp
      (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩))).2
    have hu : (b.splitInactive r hr).upper r = 0 := by simp [NeuronBounds.splitInactive]
    exact (ne_of_gt hmem.2) hu

/-- Equisatisfiability under ReLU branching: `branchQuery q b` is satisfiable if and only if at
least one of its active or inactive branches is satisfiable. -/
theorem branchQuery_isSat_iff_split [Fintype N] [DecidableEq N] (q : VerificationQuery net)
    (b : NeuronBounds net) (r : net.ReluNeuron) (hr : b.IsUnfixed r) :
    (branchQuery q b).IsSat ↔
      (branchQuery q (b.splitActive r hr)).IsSat ∨
        (branchQuery q (b.splitInactive r hr)).IsSat := by
  constructor
  · rintro ⟨α, hα⟩
    rw [branchQuery_models_iff] at hα
    rcases le_total 0 (preVal net α r.1 r.2.not_isInput) with hge | hle
    · refine Or.inl ⟨α, (branchQuery_models_iff q _ α).mpr ⟨hα.1, fun s ↦ ?_⟩⟩
      by_cases hs : s = r
      · subst hs
        simpa [NeuronBounds.splitActive] using ⟨hge, (hα.2 s).2⟩
      · simpa [NeuronBounds.splitActive, hs] using hα.2 s
    · refine Or.inr ⟨α, (branchQuery_models_iff q _ α).mpr ⟨hα.1, fun s ↦ ?_⟩⟩
      by_cases hs : s = r
      · subst hs
        simpa [NeuronBounds.splitInactive] using ⟨(hα.2 s).1, hle⟩
      · simpa [NeuronBounds.splitInactive, hs] using hα.2 s
  · rintro (⟨α, hα⟩ | ⟨α, hα⟩)
    · rw [branchQuery_models_iff] at hα
      refine ⟨α, (branchQuery_models_iff q b α).mpr ⟨hα.1, fun s ↦ ?_⟩⟩
      have hs := hα.2 s
      by_cases heq : s = r
      · subst heq
        simp only [NeuronBounds.splitActive, ↓reduceIte] at hs
        exact ⟨hr.1.le.trans hs.1, hs.2⟩
      · simpa [NeuronBounds.splitActive, heq] using hs
    · rw [branchQuery_models_iff] at hα
      refine ⟨α, (branchQuery_models_iff q b α).mpr ⟨hα.1, fun s ↦ ?_⟩⟩
      have hs := hα.2 s
      by_cases heq : s = r
      · subst heq
        simp only [NeuronBounds.splitInactive, ↓reduceIte] at hs
        exact ⟨hs.1, hs.2.trans hr.2.le⟩
      · simpa [NeuronBounds.splitInactive, heq] using hs

/-- Sound bound refinement: `b'` tightens `b` interval-wise while preserving every solution of
`branchQuery q b`. -/
def BoundsRefines [Fintype N] (q : VerificationQuery net) (b b' : NeuronBounds net) : Prop :=
  (∀ α : Assignment net, (branchQuery q b).Models α → InNeuronBounds net b' α) ∧
    (∀ r : net.ReluNeuron, b.lower r ≤ b'.lower r ∧ b'.upper r ≤ b.upper r)

theorem boundsRefines_refl [Fintype N] (q : VerificationQuery net) (b : NeuronBounds net) :
    BoundsRefines q b b :=
  ⟨fun α hα ↦ soundBounds_branchQuery q b α hα, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Sound bound tightening preserves exact satisfiability of `branchQuery`. -/
theorem branchQuery_isSat_iff_of_refines [Fintype N] {q : VerificationQuery net}
    {b b' : NeuronBounds net} (href : BoundsRefines q b b') :
    (branchQuery q b').IsSat ↔ (branchQuery q b).IsSat := by
  refine exists_congr fun α ↦ ?_
  simp only [branchQuery_models_iff]
  constructor
  · rintro ⟨hq, hin'⟩
    refine ⟨hq, fun r ↦ ?_⟩
    exact ⟨(href.2 r).1.trans (hin' r).1, (hin' r).2.trans (href.2 r).2⟩
  · rintro ⟨hq, hin⟩
    exact ⟨hq, href.1 α ((branchQuery_models_iff q b α).mpr ⟨hq, hin⟩)⟩

/-- Sound bound tightening never increases the count of unfixed ReLUs. -/
theorem numUnfixed_le_of_refines [Fintype N] {q : VerificationQuery net}
    {b b' : NeuronBounds net} (href : BoundsRefines q b b') :
    numUnfixed b' ≤ numUnfixed b := by
  classical
  refine Finset.card_le_card fun r hr ↦ ?_
  have hmem := (Finset.mem_filter.mp hr).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ r,
    ⟨lt_of_le_of_lt (href.2 r).1 hmem.1, lt_of_lt_of_le hmem.2 (href.2 r).2⟩⟩

/-- Exhaustive branch-and-bound verification procedure: applies `tighten`, invokes the node
procedure (`nodeCheck`) on `b₁` (falling back to exact leaf resolution when all ReLUs are fixed),
and if inconclusive branches on an unfixed ReLU neuron via `branchPick`, terminating strictly by
decreasing `numUnfixed`. -/
noncomputable def completeSearch [Fintype N] [DecidableEq N] (q : VerificationQuery net)
    (tighten : NeuronBounds net → NeuronBounds net)
    (htight : ∀ b₁, BoundsRefines q b₁ (tighten b₁))
    (nodeCheck : NeuronBounds net → DeepSoIOutcome net)
    (branchPick : (b₁ : NeuronBounds net) → ℕ →
      (∃ r : net.ReluNeuron, b₁.IsUnfixed r) → { r : net.ReluNeuron // b₁.IsUnfixed r })
    (b : NeuronBounds net) (depth : ℕ) : Option (Assignment net) :=
  let b₁ := tighten b
  match nodeCheck b₁ with
  | .sat α => some α
  | .unsat => none
  | .unknown =>
    @dite _ (∃ r : net.ReluNeuron, b₁.IsUnfixed r) (Classical.propDecidable _)
      (fun h ↦
        let r := (branchPick b₁ depth h).1
        let hr := (branchPick b₁ depth h).2
        match completeSearch q tighten htight nodeCheck branchPick
            (b₁.splitActive r hr) (depth + 1) with
        | some α => some α
        | none =>
          completeSearch q tighten htight nodeCheck branchPick
            (b₁.splitInactive r hr) (depth + 1))
      (fun _ ↦
        @dite _ (∃ α : Assignment net, (branchQuery q b₁).Models α) (Classical.propDecidable _)
          (fun hsat ↦ some (Classical.choose hsat))
          (fun _ ↦ none))
termination_by numUnfixed b
decreasing_by
  · exact lt_of_lt_of_le (numUnfixed_splitActive_lt b₁ r hr) (numUnfixed_le_of_refines (htight b))
  · exact lt_of_lt_of_le (numUnfixed_splitInactive_lt b₁ r hr) (numUnfixed_le_of_refines (htight b))

/-- One-step unfolding equation for `completeSearch`. -/
theorem completeSearch_eq [Fintype N] [DecidableEq N] (q : VerificationQuery net)
    (tighten : NeuronBounds net → NeuronBounds net)
    (htight : ∀ b₁, BoundsRefines q b₁ (tighten b₁))
    (nodeCheck : NeuronBounds net → DeepSoIOutcome net)
    (branchPick : (b₁ : NeuronBounds net) → ℕ →
      (∃ r : net.ReluNeuron, b₁.IsUnfixed r) → { r : net.ReluNeuron // b₁.IsUnfixed r })
    (b : NeuronBounds net) (depth : ℕ) :
    completeSearch q tighten htight nodeCheck branchPick b depth =
      let b₁ := tighten b
      match nodeCheck b₁ with
      | .sat α => some α
      | .unsat => none
      | .unknown =>
        @dite _ (∃ r : net.ReluNeuron, b₁.IsUnfixed r) (Classical.propDecidable _)
          (fun h ↦
            let r := (branchPick b₁ depth h).1
            let hr := (branchPick b₁ depth h).2
            match completeSearch q tighten htight nodeCheck branchPick
                (b₁.splitActive r hr) (depth + 1) with
            | some α => some α
            | none =>
              completeSearch q tighten htight nodeCheck branchPick
                (b₁.splitInactive r hr) (depth + 1))
          (fun _ ↦
            @dite _ (∃ α : Assignment net, (branchQuery q b₁).Models α)
              (Classical.propDecidable _)
              (fun hsat ↦ some (Classical.choose hsat))
              (fun _ ↦ none)) :=
  completeSearch.eq_1 q tighten htight nodeCheck branchPick b depth

/-- Soundness and completeness of `completeSearch` for any node bounds `b` and any sound
sub-problem solver `nodeCheck`. -/
theorem completeSearch_sound_and_complete [Fintype N] [DecidableEq N]
    {q : VerificationQuery net} (tighten : NeuronBounds net → NeuronBounds net)
    (htight : ∀ b₁, BoundsRefines q b₁ (tighten b₁))
    (nodeCheck : NeuronBounds net → DeepSoIOutcome net)
    (hnodeSat : ∀ b₁ α, nodeCheck b₁ = .sat α → (branchQuery q b₁).Models α)
    (hnodeUnsat : ∀ b₁, nodeCheck b₁ = .unsat → (branchQuery q b₁).IsUnsat)
    (branchPick : (b₁ : NeuronBounds net) → ℕ →
      (∃ r : net.ReluNeuron, b₁.IsUnfixed r) → { r : net.ReluNeuron // b₁.IsUnfixed r })
    (b : NeuronBounds net) (depth : ℕ) :
    (∀ α, completeSearch q tighten htight nodeCheck branchPick b depth = some α →
      (branchQuery q b).Models α ∧ q.Models α ∧ q.IsSat ∧ ¬ q.prop.Holds) ∧
    (completeSearch q tighten htight nodeCheck branchPick b depth = none →
      (branchQuery q b).IsUnsat) ∧
    ((completeSearch q tighten htight nodeCheck branchPick b depth).isSome ↔
      (branchQuery q b).IsSat) := by
  have hmain : ∀ (k : ℕ) (b : NeuronBounds net) (depth : ℕ), numUnfixed b = k →
      (∀ α, completeSearch q tighten htight nodeCheck branchPick b depth = some α →
        (branchQuery q b).Models α) ∧
      (completeSearch q tighten htight nodeCheck branchPick b depth = none →
        (branchQuery q b).IsUnsat) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b depth hk
      rw [completeSearch.eq_1]
      dsimp only
      let b₁ := tighten b
      have href : BoundsRefines q b b₁ := htight b
      have hmodels_back : ∀ α, (branchQuery q b₁).Models α → (branchQuery q b).Models α := by
        intro α hα
        rw [branchQuery_models_iff] at hα ⊢
        exact ⟨hα.1, fun r ↦ ⟨(href.2 r).1.trans (hα.2 r).1, (hα.2 r).2.trans (href.2 r).2⟩⟩
      cases hres : nodeCheck b₁ with
      | sat α₀ =>
        refine ⟨fun α h ↦ ?_, fun h ↦ absurd h (by simp)⟩
        cases h
        exact hmodels_back α₀ (hnodeSat b₁ α₀ hres)
      | unsat =>
        refine ⟨fun _ h ↦ absurd h (by simp), fun _ hsat ↦ ?_⟩
        rw [← branchQuery_isSat_iff_of_refines href] at hsat
        exact hnodeUnsat b₁ hres hsat
      | unknown =>
        dsimp only
        by_cases h_unfix : ∃ r : net.ReluNeuron, b₁.IsUnfixed r
        · rw [dite_eq_left h_unfix]
          let r := (branchPick b₁ depth h_unfix).1
          let hr := (branchPick b₁ depth h_unfix).2
          have hdecA : numUnfixed (b₁.splitActive r hr) < k :=
            hk ▸ lt_of_lt_of_le (numUnfixed_splitActive_lt b₁ r hr)
              (numUnfixed_le_of_refines href)
          have hdecI : numUnfixed (b₁.splitInactive r hr) < k :=
            hk ▸ lt_of_lt_of_le (numUnfixed_splitInactive_lt b₁ r hr)
              (numUnfixed_le_of_refines href)
          have ihA := ih _ hdecA (b₁.splitActive r hr) (depth + 1) rfl
          have ihI := ih _ hdecI (b₁.splitInactive r hr) (depth + 1) rfl
          have hbackA : ∀ α, (branchQuery q (b₁.splitActive r hr)).Models α →
              (branchQuery q b₁).Models α := by
            intro α hα
            rw [branchQuery_models_iff] at hα ⊢
            refine ⟨hα.1, fun s ↦ ?_⟩
            by_cases hs : s = r
            · subst hs
              have hsr := hα.2 r
              simp only [NeuronBounds.splitActive, ↓reduceIte] at hsr
              exact ⟨hr.1.le.trans hsr.1, hsr.2⟩
            · simpa [NeuronBounds.splitActive, hs] using hα.2 s
          have hbackI : ∀ α, (branchQuery q (b₁.splitInactive r hr)).Models α →
              (branchQuery q b₁).Models α := by
            intro α hα
            rw [branchQuery_models_iff] at hα ⊢
            refine ⟨hα.1, fun s ↦ ?_⟩
            by_cases hs : s = r
            · subst hs
              have hsr := hα.2 r
              simp only [NeuronBounds.splitInactive, ↓reduceIte] at hsr
              exact ⟨hsr.1, hsr.2.trans hr.2.le⟩
            · simpa [NeuronBounds.splitInactive, hs] using hα.2 s
          cases hA : completeSearch q tighten htight nodeCheck branchPick
              (b₁.splitActive r hr) (depth + 1) with
          | some α =>
            refine ⟨fun α' h' ↦ ?_, fun h' ↦ absurd h' (by simp)⟩
            cases h'
            exact hmodels_back α (hbackA α (ihA.1 α hA))
          | none =>
            refine ⟨fun α' h' ↦ hmodels_back α' (hbackI α' (ihI.1 α' h')), fun h' hsat ↦ ?_⟩
            rw [← branchQuery_isSat_iff_of_refines href,
              branchQuery_isSat_iff_split q b₁ r hr] at hsat
            rcases hsat with hs | hs
            · exact ihA.2 hA hs
            · exact ihI.2 h' hs
        · rw [dite_eq_right h_unfix]
          by_cases hsat : ∃ α : Assignment net, (branchQuery q b₁).Models α
          · rw [dite_eq_left hsat]
            refine ⟨fun α h ↦ ?_, fun h ↦ absurd h (by simp)⟩
            cases h
            exact hmodels_back _ (Classical.choose_spec hsat)
          · rw [dite_eq_right hsat]
            refine ⟨fun _ h ↦ absurd h (by simp), fun _ hsat' ↦ ?_⟩
            rw [← branchQuery_isSat_iff_of_refines href] at hsat'
            exact hsat hsat'
  obtain ⟨hsat_res, hunsat_res⟩ := hmain (numUnfixed b) b depth rfl
  refine ⟨fun α h ↦ ?_, hunsat_res, ?_⟩
  · have hm := hsat_res α h
    have hq : q.Models α := ((branchQuery_models_iff q b α).mp hm).1
    exact ⟨hm, hq, ⟨α, hq⟩, (isSat_iff_not_holds q).mp ⟨α, hq⟩⟩
  · cases hc : completeSearch q tighten htight nodeCheck branchPick b depth with
    | none =>
      rw [Option.isSome_none]
      exact iff_of_false Bool.false_ne_true (hunsat_res hc)
    | some α =>
      have hm := hsat_res α hc
      simp only [Option.isSome_some, true_iff]
      exact ⟨α, hm⟩

/-- Complete branch-and-bound verification instantiated directly with `deepSoISolve` at every
search node. -/
noncomputable def completeSearchWithDeepSoI [Fintype N] [DecidableEq N]
    (q : VerificationQuery net) (tighten : NeuronBounds net → NeuronBounds net)
    (htight : ∀ b₁, BoundsRefines q b₁ (tighten b₁))
    (T : ℕ) (optSat : (b₁ : NeuronBounds net) → ActivationPattern net → Assignment net × ℝ)
    (steps : List (ActivationPattern net × (ℝ → ℝ → Bool)))
    (branchPick : (b₁ : NeuronBounds net) → ℕ →
      (∃ r : net.ReluNeuron, b₁.IsUnfixed r) → { r : net.ReluNeuron // b₁.IsUnfixed r })
    (b : NeuronBounds net) (depth : ℕ) : Option (Assignment net) :=
  completeSearch q tighten htight
    (fun b₁ ↦ deepSoISolve (branchQuery q b₁) b₁ T (optSat b₁) steps)
    branchPick b depth

/-- End-to-end soundness and completeness of `completeSearchWithDeepSoI` at root bounds `b`
satisfying `SoundBounds q b`: returns `some α` iff `q.IsSat` (with exact counterexample
`q.Models α`) and `none` iff `q.IsUnsat ∧ q.prop.Holds`. -/
theorem completeSearchWithDeepSoI_iff_isSat [Fintype N] [DecidableEq N]
    {q : VerificationQuery net} {b : NeuronBounds net} (hb : SoundBounds q b)
    (tighten : NeuronBounds net → NeuronBounds net)
    (htight : ∀ b₁, BoundsRefines q b₁ (tighten b₁))
    (T : ℕ) (optSat : (b₁ : NeuronBounds net) → ActivationPattern net → Assignment net × ℝ)
    (hopt : ∀ b₁, PlanetSat (branchQuery q b₁) b₁ → ∀ π,
      PlanetModels (branchQuery q b₁) b₁ (optSat b₁ π).1 ∧
      (optSat b₁ π).2 = phaseCostFun net π (optSat b₁ π).1 ∧
      (optSat b₁ π).2 = patternCost net (branchQuery q b₁) b₁ π)
    (steps : List (ActivationPattern net × (ℝ → ℝ → Bool)))
    (hgreedy : ∀ p ∈ steps, ∀ c c' : ℝ, c' ≤ c → p.2 c c' = true)
    (branchPick : (b₁ : NeuronBounds net) → ℕ →
      (∃ r : net.ReluNeuron, b₁.IsUnfixed r) → { r : net.ReluNeuron // b₁.IsUnfixed r }) :
    (∀ α, completeSearchWithDeepSoI q tighten htight T optSat steps branchPick b 0 = some α →
      q.Models α ∧ q.IsSat ∧ ¬ q.prop.Holds) ∧
    (completeSearchWithDeepSoI q tighten htight T optSat steps branchPick b 0 = none →
      q.IsUnsat ∧ q.prop.Holds) ∧
    ((completeSearchWithDeepSoI q tighten htight T optSat steps branchPick b 0).isSome ↔
      q.IsSat) := by
  have hmain := completeSearch_sound_and_complete tighten htight
    (fun b₁ ↦ deepSoISolve (branchQuery q b₁) b₁ T (optSat b₁) steps)
    (fun b₁ α h ↦
      (deepSoISolve_sound (soundBounds_branchQuery q b₁) T (hopt b₁) steps hgreedy).1 α h |>.1)
    (fun b₁ h ↦
      (deepSoISolve_sound (soundBounds_branchQuery q b₁) T (hopt b₁) steps hgreedy).2 h |>.1)
    branchPick b 0
  dsimp [completeSearchWithDeepSoI]
  refine ⟨fun α h ↦ (hmain.1 α h).2, fun h ↦ ?_, ?_⟩
  · have hu : q.IsUnsat := fun hsat ↦
      hmain.2.1 h ((branchQuery_isSat_iff_of_soundBounds hb).mpr hsat)
    exact ⟨hu, (isUnsat_iff_holds q).mp hu⟩
  · rw [hmain.2.2, branchQuery_isSat_iff_of_soundBounds hb]

end BranchingAndCompleteSearch

end Papers.arxiv_2203_11201
