module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Hendrik Lorenz, Florian Wörz, "Towards
   an Understanding of Long-Tailed Runtimes of SLS Algorithms", arXiv:2210.13159 (v1),
   https://arxiv.org/abs/2210.13159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2210_13159.SRWAModel

/-!
# SRWA Walk Events and Markov Shift Factorizations

Initial, clause-selection, walk-position, and variable-flip events along `SRWA` trajectories,
together with trajectory-shift lemmas and one-step/prefix Markov factorizations.

## Main declarations

- `initEvent`, `selInd`, `firstSelEvent`, `neverSelEvent`, `walkAtEvent`, `flipAtEvent`,
  `consPath`, `shiftN`, `assignPath`, `srwaUniformPathLaw_cond_initEvent`,
  `markovChainLaw_dirac_lintegral_unfold`, `markovChainLaw_dirac_setLIntegral_prefixProj_shiftN`,
  `srwaPathLaw_prefix_inter_next_eq_mul`, `srwaPathLaw_of_evalCNF_true`.

## Source correspondence

`main.tex`: `\label{def:Aalpha}`,
`\label{def:FirstSelAndNeverSel}`, `\label{def:ScIndVar}`,
`\label{def:FromAlphaToBetaInC}`, `\label{ex:WalkNotation}`, `\label{def:FlipAlphacbetax}`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_13159

open BooleanFunction

section EventsAndShift

variable {n : ℕ}

/-- Initial assignment event $A(\alpha) = \{\omega \mid (\omega_0).\mathrm{assign} = \alpha\}$. -/
def initEvent (α : Fin n → Bool) : Set (ℕ → SRWAState n) := {ω | (ω 0).assign = α}
lemma initEvent_def (α : Fin n → Bool) : initEvent α = {ω | (ω 0).assign = α} := by rw [initEvent]
@[simp] lemma mem_initEvent_iff {α : Fin n → Bool} {ω : ℕ → SRWAState n} :
    ω ∈ initEvent α ↔ (ω 0).assign = α := by rw [initEvent_def]; rfl

/-- Selector indicator `Sel(c)`: `1` iff a clause of `L` was chosen at step `c`. -/
def selInd (L : CNFFormula n) (c : ℕ) (ω : ℕ → SRWAState n) : ℕ :=
  if ∃ K ∈ L, (ω c).chosen = some K then 1 else 0
lemma selInd_def (L : CNFFormula n) (c : ℕ) :
    selInd L c = fun ω ↦ if ∃ K ∈ L, (ω c).chosen = some K then 1 else 0 := by ext ω; rw [selInd]
@[simp] lemma selInd_apply (L : CNFFormula n) (c : ℕ) (ω : ℕ → SRWAState n) :
    selInd L c ω = if ∃ K ∈ L, (ω c).chosen = some K then 1 else 0 := by rw [selInd_def]
lemma selInd_eq_zero_or_one (L : CNFFormula n) (c : ℕ) (ω : ℕ → SRWAState n) :
    selInd L c ω = 0 ∨ selInd L c ω = 1 := by rw [selInd_apply]; split_ifs <;> simp

/-- Event $\mathrm{FirstSel}(c + 1)$ that the first selection from `L` occurs in step `c + 1`. -/
def firstSelEvent (L : CNFFormula n) (c : ℕ) : Set (ℕ → SRWAState n) :=
  {ω | selInd L (c + 1) ω = 1 ∧ ∀ j ∈ Finset.Icc 1 c, selInd L j ω = 0}
lemma firstSelEvent_def (L : CNFFormula n) (c : ℕ) : firstSelEvent L c =
    {ω | selInd L (c + 1) ω = 1 ∧ ∀ j ∈ Finset.Icc 1 c, selInd L j ω = 0} := by rw [firstSelEvent]
@[simp] lemma mem_firstSelEvent_iff {L : CNFFormula n} {c : ℕ} {ω : ℕ → SRWAState n} :
    ω ∈ firstSelEvent L c ↔ selInd L (c + 1) ω = 1 ∧ ∀ j ∈ Finset.Icc 1 c, selInd L j ω = 0 := by
  rw [firstSelEvent_def]; rfl
lemma firstSelEvent_eq_inter (L : CNFFormula n) (c : ℕ) : firstSelEvent L c =
    {ω | selInd L (c + 1) ω = 1} ∩ ⋂ j ∈ Finset.Icc 1 c, {ω | selInd L j ω = 0} := by ext ω; simp

/-- Event $\mathrm{NeverSel}$ that no clause from `L` is ever selected at any step `c ≥ 1`. -/
def neverSelEvent (L : CNFFormula n) : Set (ℕ → SRWAState n) :=
  {ω | ∀ c : ℕ, 1 ≤ c → selInd L c ω = 0}
lemma neverSelEvent_def (L : CNFFormula n) :
    neverSelEvent L = {ω | ∀ c : ℕ, 1 ≤ c → selInd L c ω = 0} := by rw [neverSelEvent]
@[simp] lemma mem_neverSelEvent_iff {L : CNFFormula n} {ω : ℕ → SRWAState n} :
    ω ∈ neverSelEvent L ↔ ∀ c : ℕ, 1 ≤ c → selInd L c ω = 0 := by rw [neverSelEvent_def]; rfl

/-- Walk-position event $\mathrm{From}_\alpha\mathrm{To}_\beta\mathrm{In}_c$. -/
def walkAtEvent (c : ℕ) (β : Fin n → Bool) : Set (ℕ → SRWAState n) := {ω | (ω c).assign = β}
lemma walkAtEvent_def (c : ℕ) (β : Fin n → Bool) :
    walkAtEvent c β = {ω | (ω c).assign = β} := by rw [walkAtEvent]
@[simp] lemma mem_walkAtEvent_iff {c : ℕ} {β : Fin n → Bool} {ω : ℕ → SRWAState n} :
    ω ∈ walkAtEvent c β ↔ (ω c).assign = β := by rw [walkAtEvent_def]; rfl

/-- Flip event $\mathrm{Flip}_\alpha(c, \beta, x)$: `β` at `c` and `flipVar β x` at `c + 1`. -/
def flipAtEvent (c : ℕ) (β : Fin n → Bool) (x : Fin n) : Set (ℕ → SRWAState n) :=
  {ω | (ω c).assign = β ∧ (ω (c + 1)).assign = flipVar β x}
lemma flipAtEvent_def (c : ℕ) (β : Fin n → Bool) (x : Fin n) :
    flipAtEvent c β x = {ω | (ω c).assign = β ∧ (ω (c + 1)).assign = flipVar β x} := by
  rw [flipAtEvent]
@[simp] lemma mem_flipAtEvent_iff {c : ℕ} {β : Fin n → Bool} {x : Fin n} {ω : ℕ → SRWAState n} :
    ω ∈ flipAtEvent c β x ↔ (ω c).assign = β ∧ (ω (c + 1)).assign = flipVar β x := by
  rw [flipAtEvent_def]; rfl

lemma measurable_evalState (c : ℕ) : Measurable (fun ω : ℕ → SRWAState n ↦ ω c) :=
  measurable_pi_apply c
lemma measurable_selInd (L : CNFFormula n) (c : ℕ) : Measurable (selInd L c) := by
  rw [show selInd L c = (fun s : SRWAState n ↦ if ∃ K ∈ L, s.chosen = some K then 1 else 0) ∘
    fun ω ↦ ω c by ext ω; simp]
  exact measurable_from_top.comp (measurable_evalState c)
lemma measurableSet_initEvent (α : Fin n → Bool) :
    MeasurableSet (initEvent α : Set (ℕ → SRWAState n)) :=
  (measurable_from_top.comp (measurable_evalState 0)) (measurableSet_singleton α)
lemma measurableSet_walkAtEvent (c : ℕ) (β : Fin n → Bool) :
    MeasurableSet (walkAtEvent c β : Set (ℕ → SRWAState n)) :=
  (measurable_from_top.comp (measurable_evalState c)) (measurableSet_singleton β)
lemma measurableSet_flipAtEvent (c : ℕ) (β : Fin n → Bool) (x : Fin n) :
    MeasurableSet (flipAtEvent c β x : Set (ℕ → SRWAState n)) :=
  (measurableSet_walkAtEvent c β).inter (measurableSet_walkAtEvent (c + 1) (flipVar β x))
lemma measurableSet_selInd_eq (L : CNFFormula n) (c v : ℕ) :
    MeasurableSet {ω : ℕ → SRWAState n | selInd L c ω = v} :=
  (measurable_selInd L c) (measurableSet_singleton v)
lemma measurableSet_firstSelEvent (L : CNFFormula n) (c : ℕ) :
    MeasurableSet (firstSelEvent L c) := by
  rw [firstSelEvent_eq_inter]; exact (measurableSet_selInd_eq L (c + 1) 1).inter
    (Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_selInd_eq L j 0)
lemma measurableSet_neverSelEvent (L : CNFFormula n) : MeasurableSet (neverSelEvent L) := by
  rw [show neverSelEvent L = ⋂ c : ℕ, ⋂ (_ : 1 ≤ c), {ω | selInd L c ω = 0} by ext ω; simp]
  exact MeasurableSet.iInter fun c ↦ MeasurableSet.iInter fun _ ↦ measurableSet_selInd_eq L c 0

lemma pairwise_disjoint_initEvent : Pairwise (Disjoint on (initEvent : (Fin n → Bool) → _)) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
lemma iUnion_initEvent : (⋃ α : Fin n → Bool, initEvent α) = Set.univ := by ext ω; simp
lemma pairwise_disjoint_walkAtEvent (c : ℕ) :
    Pairwise (Disjoint on (walkAtEvent c : (Fin n → Bool) → _)) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
lemma iUnion_walkAtEvent (c : ℕ) : (⋃ β : Fin n → Bool, walkAtEvent c β) = Set.univ := by
  ext ω; simp

lemma pairwise_disjoint_firstSelEvent_neverSelEvent (L : CNFFormula n) :
    Pairwise (Disjoint on fun o : Option ℕ ↦
      Option.elim o (neverSelEvent L) (firstSelEvent L)) := by
  intro o₁ o₂ hne; change Disjoint _ _; rw [Set.disjoint_left]; intro ω h1 h2
  rcases o₁ with _ | c₁ <;> rcases o₂ with _ | c₂
  · exact (hne rfl).elim
  · have := mem_neverSelEvent_iff.mp h1 (c₂ + 1) (Nat.succ_pos c₂)
    have := (mem_firstSelEvent_iff.mp h2).1; omega
  · have := mem_neverSelEvent_iff.mp h2 (c₁ + 1) (Nat.succ_pos c₁)
    have := (mem_firstSelEvent_iff.mp h1).1; omega
  · rcases Nat.lt_trichotomy c₁ c₂ with hlt | rfl | hgt
    · have := (mem_firstSelEvent_iff.mp h2).2 (c₁ + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos c₁, hlt⟩)
      have := (mem_firstSelEvent_iff.mp h1).1; omega
    · exact (hne rfl).elim
    · have := (mem_firstSelEvent_iff.mp h1).2 (c₂ + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos c₂, hgt⟩)
      have := (mem_firstSelEvent_iff.mp h2).1; omega

lemma iUnion_firstSelEvent_union_neverSelEvent (L : CNFFormula n) :
    (⋃ o : Option ℕ, Option.elim o (neverSelEvent L) (firstSelEvent L)) = Set.univ := by
  ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hex : ∃ m : ℕ, 1 ≤ m ∧ selInd L m ω = 1
  · classical let m := Nat.find hex; have hm := Nat.find_spec hex
    refine ⟨some (m - 1), ?_⟩
    rw [Option.elim_some, mem_firstSelEvent_iff, Nat.sub_add_cancel hm.1]
    exact ⟨hm.2, fun j hj ↦ (selInd_eq_zero_or_one L j ω).resolve_right fun h1 ↦
      Nat.find_min hex (Nat.lt_of_le_pred hm.1 (Finset.mem_Icc.mp hj).2)
        ⟨(Finset.mem_Icc.mp hj).1, h1⟩⟩
  · push Not at hex
    exact ⟨none, Option.elim_none _ _ ▸ mem_neverSelEvent_iff.mpr fun c hc ↦
      (selInd_eq_zero_or_one L c ω).resolve_right (hex c hc)⟩

/-- Uniform probability of initial assignment `α`. -/
lemma srwaUniformPathLaw_initEvent (G : CNFFormula n) (hG : SatisfiableCNF G)
    (α : Fin n → Bool) : srwaUniformPathLaw G hG (initEvent α) = (2 ^ n : ℝ≥0∞)⁻¹ := by
  rw [show initEvent α = (fun ω : ℕ → SRWAState n ↦ ω 0) ⁻¹' {s | s.assign = α} from rfl,
    ← Measure.map_apply (measurable_evalState 0) .of_discrete, srwaUniformPathLaw_def,
    TauCeti.Probability.markovChainLaw_map_eval_zero, srwaUniformInitLaw_def,
    Measure.map_apply (measurable_of_countable _) .of_discrete,
    show (fun γ : Fin n → Bool ↦ (⟨γ, none⟩ : SRWAState n)) ⁻¹' {s | s.assign = α} = {α} by
      ext γ; simp,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton α), uniformFintypePMF_apply]
  simp
lemma srwaUniformPathLaw_real_initEvent (G : CNFFormula n) (hG : SatisfiableCNF G)
    (α : Fin n → Bool) : (srwaUniformPathLaw G hG).real (initEvent α) = (2 : ℝ)⁻¹ ^ n := by
  rw [measureReal_def, srwaUniformPathLaw_initEvent G hG α, ENNReal.toReal_inv]; simp

/-- Conditioning `srwaUniformPathLaw G hG` on `initEvent α` yields `srwaPathLaw G hG α`. -/
lemma srwaUniformPathLaw_cond_initEvent (G : CNFFormula n) (hG : SatisfiableCNF G)
    (α : Fin n → Bool) : (srwaUniformPathLaw G hG)[|initEvent α] = srwaPathLaw G hG α := by
  rw [srwaPathLaw_def]
  have hlaw : HasLaw (fun ω m ↦ ω m)
      (TauCeti.Probability.markovChainLaw (srwaInitLaw α) (srwaKernel G hG))
      ((srwaUniformPathLaw G hG)[|initEvent α]) := by
    rw [TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton _ _
      (fun m ↦ (measurable_evalState m).aemeasurable)]
    intro m w
    rw [TauCeti.Probability.prefixLaw_singleton_eq_measure
        (fun i ↦ (measurable_evalState i).aemeasurable),
      cond_apply (measurableSet_initEvent α), srwaUniformPathLaw_initEvent G hG α]
    by_cases h0 : (w 0).assign = α
    · have hsub : {ω : ℕ → SRWAState n | ∀ i : Fin (m + 1), ω i.1 = w i} ⊆ initEvent α :=
        fun ω hω ↦ (congrArg SRWAState.assign (hω 0)).trans h0
      rw [inter_eq_right.mpr hsub, ← TauCeti.Probability.prefixLaw_singleton_eq_measure
          (fun i ↦ (measurable_evalState i).aemeasurable),
        srwaUniformPathLaw_def, Measure.markovChainLaw_prefixLaw_singleton]
      by_cases hc : (w 0).chosen = none
      · rw [srwaUniformInitLaw_apply_singleton, ite_eq_left_iff.mpr fun nh ↦ (nh hc).elim,
          srwaInitLaw_def, Measure.dirac_apply' _ .of_discrete,
          Set.indicator_of_mem (Set.mem_singleton_iff.mpr (SRWAState.ext h0 hc).symm),
          Pi.one_apply, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
      · simp [srwaUniformInitLaw_apply_singleton, hc, srwaInitLaw_def,
          Measure.dirac_apply' _ .of_discrete, SRWAState.ext_iff]
    · have hinter : initEvent α ∩ {ω : ℕ → SRWAState n | ∀ i : Fin (m + 1), ω i.1 = w i} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, mem_initEvent_iff, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hinit hω ↦ h0 ((congrArg SRWAState.assign (hω 0)).symm.trans hinit)
      rw [hinter]; simp [srwaInitLaw_def, Measure.dirac_apply' _ .of_discrete, SRWAState.ext_iff,
        h0]
  have hm := hlaw.map_eq; change Measure.map id _ = _ at hm; rwa [Measure.map_id] at hm

/-- Prepends state `s₀` to an infinite trajectory `ω`. -/
def consPath {α : Type*} (s₀ : α) (ω : ℕ → α) : ℕ → α | 0 => s₀ | t + 1 => ω t
lemma consPath_def {α : Type*} (s₀ : α) (ω : ℕ → α) :
    consPath s₀ ω = fun t ↦ match t with | 0 => s₀ | t + 1 => ω t := by ext t; cases t <;> rfl
@[simp] lemma consPath_zero {α : Type*} (s₀ : α) (ω : ℕ → α) : consPath s₀ ω 0 = s₀ := by
  rw [consPath_def]
@[simp] lemma consPath_succ {α : Type*} (s₀ : α) (ω : ℕ → α) (t : ℕ) :
    consPath s₀ ω (t + 1) = ω t := by rw [consPath_def]
lemma measurable_consPath {α : Type*} [MeasurableSpace α] (s₀ : α) : Measurable (consPath s₀) :=
  measurable_pi_iff.mpr fun t ↦ by cases t <;> simp [measurable_const, measurable_pi_apply]
lemma consPath_shift_eq {α : Type*} {ω : ℕ → α} {s₀ : α} (h : ω 0 = s₀) :
    consPath s₀ (TauCeti.Probability.shift α ω) = ω := by
  ext t; cases t <;> simp [TauCeti.Probability.shift_apply, h]

/-- Shifts an infinite trajectory by `c` steps. -/
def shiftN (α : Type*) (c : ℕ) (ω : ℕ → α) : ℕ → α := fun k ↦ ω (k + c)
lemma shiftN_def (α : Type*) (c : ℕ) : shiftN α c = fun ω k ↦ ω (k + c) := by ext ω k; rw [shiftN]
@[simp] lemma shiftN_apply {α : Type*} (c k : ℕ) (ω : ℕ → α) : shiftN α c ω k = ω (k + c) := by
  rw [shiftN_def]
lemma shiftN_zero {α : Type*} (ω : ℕ → α) : shiftN α 0 ω = ω := by ext k; simp
lemma shiftN_succ_consPath {α : Type*} (c : ℕ) (s₀ : α) (ω : ℕ → α) :
    shiftN α (c + 1) (consPath s₀ ω) = shiftN α c ω := by ext k; simp [← Nat.add_assoc]
lemma measurable_shiftN {α : Type*} [MeasurableSpace α] (c : ℕ) : Measurable (shiftN α c) := by
  rw [shiftN_def]; exact measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + c)

/-- Extracts the assignment sequence of a path in `ℕ → SRWAState n`. -/
def assignPath (ω : ℕ → SRWAState n) : ℕ → (Fin n → Bool) := fun t ↦ (ω t).assign
lemma assignPath_def : (assignPath (n := n)) = fun ω t ↦ (ω t).assign := by
  ext ω t; rw [assignPath]
@[simp] lemma assignPath_apply (ω : ℕ → SRWAState n) (t : ℕ) : assignPath ω t = (ω t).assign := by
  rw [assignPath_def]
lemma measurable_assignPath : Measurable (assignPath (n := n)) :=
  measurable_pi_iff.mpr fun t ↦ measurable_from_top.comp (measurable_evalState t)
lemma assignPath_consPath (s₀ : SRWAState n) (ω : ℕ → SRWAState n) :
    assignPath (consPath s₀ ω) = consPath s₀.assign (assignPath ω) := by ext t; cases t <;> simp

/-- One-step Markov shift for `markovChainLaw (Measure.dirac s₀) κ`. -/
lemma markovChainLaw_dirac_map_shift {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] (s₀ : α) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ).map (TauCeti.Probability.shift α) =
      TauCeti.Probability.markovChainLaw (κ s₀) κ := by
  let μ₀ := TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ
  have hlaw : HasLaw (fun ω m ↦ TauCeti.Probability.shift α ω m)
      (TauCeti.Probability.markovChainLaw (κ s₀) κ) μ₀ := by
    rw [TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton _ _
      (fun m ↦ (measurable_pi_apply (m + 1)).aemeasurable)]
    intro m w
    rw [TauCeti.Probability.prefixLaw_singleton_eq_measure
        (fun i ↦ (measurable_pi_apply (i + 1)).aemeasurable)]
    have heqset : {ω : ℕ → α | ∀ i : Fin (m + 1), ω (i.1 + 1) = w i} =ᵐ[μ₀]
        {ω : ℕ → α | ∀ j : Fin (m + 2), ω j.1 = (Fin.cons s₀ w : Fin (m + 2) → α) j} := by
      filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ s₀] with ω hω
      refine ⟨fun h j ↦ ?_, fun h i ↦ h i.succ⟩
      exact Fin.cases hω (fun i ↦ h i) j
    rw [show {ω : ℕ → α | ∀ i : Fin (m + 1), TauCeti.Probability.shift α ω i.1 = w i} =
        {ω : ℕ → α | ∀ i : Fin (m + 1), ω (i.1 + 1) = w i} by
      ext ω; simp [TauCeti.Probability.shift_apply],
      measure_congr heqset, ← TauCeti.Probability.prefixLaw_singleton_eq_measure
        (fun i ↦ (measurable_pi_apply i).aemeasurable),
      Measure.markovChainLaw_prefixLaw_singleton, Fin.prod_univ_succ]
    simp [Fin.cons_zero, Fin.cons_succ]
  exact hlaw.map_eq

/-- One-step unfolding of `∫⁻ ω, f ω ∂markovChainLaw (Measure.dirac s₀) κ` on a finite space. -/
lemma markovChainLaw_dirac_lintegral_unfold {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] (s₀ : α)
    {f : (ℕ → α) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ) =
      ∑ s₁ : α, κ s₀ {s₁} *
        ∫⁻ ω', f (consPath s₀ ω') ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₁) κ) := by
  let μ₀ := TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ
  have h1 : ∫⁻ ω, f ω ∂μ₀ = ∫⁻ ω, (f ∘ consPath s₀) (TauCeti.Probability.shift _ ω) ∂μ₀ :=
    lintegral_congr_ae <| (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ s₀).mono
      fun ω h ↦ by dsimp only [Function.comp_apply]; rw [consPath_shift_eq h]
  rw [h1, ← lintegral_map (hf.comp (measurable_consPath s₀)) TauCeti.Probability.measurable_shift,
    markovChainLaw_dirac_map_shift, Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind κ.markovChainKernel.aemeasurable
      (hf.comp (measurable_consPath s₀)).aemeasurable]
  simp_rw [Function.comp_apply, ProbabilityTheory.Kernel.markovChainKernel_apply]
  rw [lintegral_countable',
    tsum_eq_sum (s := Finset.univ) (fun x hx ↦ (hx (Finset.mem_univ x)).elim)]
  exact Finset.sum_congr rfl fun s₁ _ ↦ mul_comm _ _

/-- Quotient-path law invariance when a Markov kernel depends only on a projection `proj`. -/
lemma markovChainLaw_dirac_map_projPath_congr {S Q : Type*} [MeasurableSpace S] [Finite S]
    [MeasurableSingletonClass S] [MeasurableSpace Q] (κ : Kernel S S) [IsMarkovKernel κ]
    (proj : S → Q) (hproj_meas : Measurable proj)
    (hproj : ∀ s₁ s₂, proj s₁ = proj s₂ → κ s₁ = κ s₂) {s₁ s₂ : S} (hs : proj s₁ = proj s₂) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac s₁) κ).map (fun ω t ↦ proj (ω t)) =
      (TauCeti.Probability.markovChainLaw (Measure.dirac s₂) κ).map (fun ω t ↦ proj (ω t)) := by
  let _ := Fintype.ofFinite S
  have hm : Measurable (fun (ω : ℕ → S) (t : ℕ) ↦ proj (ω t)) :=
    measurable_pi_iff.mpr fun t ↦ hproj_meas.comp (measurable_pi_apply t)
  ext E hE
  rw [Measure.map_apply hm hE, Measure.map_apply hm hE, ← setLIntegral_one, ← setLIntegral_one,
    ← lintegral_indicator (hm hE), ← lintegral_indicator (hm hE)]
  have hind : (fun ω : ℕ → S ↦ ((fun ω t ↦ proj (ω t)) ⁻¹' E).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) ω) =
      (E.indicator fun _ ↦ (1 : ℝ≥0∞)) ∘ fun (ω : ℕ → S) (t : ℕ) ↦ proj (ω t) := rfl
  rw [hind, markovChainLaw_dirac_lintegral_unfold κ s₁
      ((Measurable.indicator measurable_const hE).comp hm),
    markovChainLaw_dirac_lintegral_unfold κ s₂
      ((Measurable.indicator measurable_const hE).comp hm)]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [congrArg (fun m : Measure S ↦ m {s'}) (hproj s₁ s₂ hs)]; congr 1
  exact lintegral_congr fun ω' ↦ congrArg (E.indicator fun _ ↦ 1) (funext fun t ↦ by
    cases t <;> simp [hs])

/-- Multi-step Markov factorization on a prefix cylinder fixing `proj (w (Fin.last c)) = q₀`. -/
lemma markovChainLaw_dirac_setLIntegral_prefixProj_shiftN {S Q : Type*} [MeasurableSpace S]
    [Finite S] [MeasurableSingletonClass S] [MeasurableSpace Q] (κ : Kernel S S)
    [IsMarkovKernel κ] (proj : S → Q) (hproj_meas : Measurable proj)
    (hproj : ∀ s₁ s₂, proj s₁ = proj s₂ → κ s₁ = κ s₂)
    (c : ℕ) (s₀ rep : S) (q₀ : Q) (hrep : proj rep = q₀)
    {A : Set (Fin (c + 1) → S)} (hA : MeasurableSet A)
    (hlast : ∀ w ∈ A, proj (w (Fin.last c)) = q₀) {g : (ℕ → Q) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in TauCeti.Probability.prefixProj S (c + 1) ⁻¹' A, g (fun t ↦ proj (shiftN S c ω t))
      ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ) =
      TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ
          (TauCeti.Probability.prefixProj S (c + 1) ⁻¹' A) *
        ∫⁻ ω, g (fun t ↦ proj (ω t))
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac rep) κ) := by
  let _ := Fintype.ofFinite S
  have hmproj : Measurable (fun (ω : ℕ → S) (t : ℕ) ↦ proj (ω t)) :=
    measurable_pi_iff.mpr fun t ↦ hproj_meas.comp (measurable_pi_apply t)
  induction c generalizing s₀ with
  | zero =>
    let μ₀ := TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ
    have hae := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ s₀
    have hpre : ∀ ω, ω 0 = s₀ → TauCeti.Probability.prefixProj S 1 ω = fun _ ↦ s₀ := fun ω hω ↦ by
      ext i; rw [TauCeti.Probability.prefixProj_apply, Fin.fin_one_eq_zero i]; exact hω
    by_cases hin : (fun _ : Fin 1 ↦ s₀) ∈ A
    · have hset : (TauCeti.Probability.prefixProj S 1 ⁻¹' A) =ᵐ[μ₀] Set.univ :=
        hae.mono fun ω hω ↦ ⟨fun _ ↦ trivial, fun _ ↦ by simpa [hpre ω hω] using hin⟩
      have hmmap : ∫⁻ ω, g (fun t ↦ proj (ω t)) ∂μ₀ = ∫⁻ ω, g (fun t ↦ proj (ω t))
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac rep) κ) := by
        rw [← lintegral_map hg hmproj, ← lintegral_map hg hmproj,
          markovChainLaw_dirac_map_projPath_congr κ proj hproj_meas hproj
            ((hlast _ hin).trans hrep.symm)]
      rw [setLIntegral_congr hset, setLIntegral_univ, measure_congr hset, measure_univ, one_mul]
      simpa [shiftN_zero] using hmmap
    · have hset : (TauCeti.Probability.prefixProj S 1 ⁻¹' A) =ᵐ[μ₀] ∅ :=
        hae.mono fun ω hω ↦ ⟨fun h ↦ hin (by rwa [← hpre ω hω]), False.elim⟩
      rw [setLIntegral_congr hset, setLIntegral_empty, measure_congr hset,
        measure_empty, zero_mul]
  | succ c ih =>
    let fCons : (Fin (c + 1) → S) → Fin (c + 2) → S := fun v ↦ Fin.cons s₀ v
    let As : Set (Fin (c + 1) → S) := {v | fCons v ∈ A}
    have hmCons : Measurable fCons := measurable_pi_iff.mpr fun i ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp [fCons]
      · simpa [fCons, Fin.cons_succ] using measurable_pi_apply j
    have hmAs : MeasurableSet As := hmCons hA
    have hmPre := (TauCeti.Probability.measurable_prefixProj (c + 2)) hA
    have hmPre' := (TauCeti.Probability.measurable_prefixProj (c + 1)) hmAs
    have hpre_cons : ∀ ω' : ℕ → S, TauCeti.Probability.prefixProj S (c + 2) (consPath s₀ ω') =
        fCons (TauCeti.Probability.prefixProj S (c + 1) ω') := fun ω' ↦ by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;>
        simp [fCons, TauCeti.Probability.prefixProj_apply]
    have hL := markovChainLaw_dirac_lintegral_unfold κ s₀ (f := (TauCeti.Probability.prefixProj S
      (c + 2) ⁻¹' A).indicator fun ω ↦ g (fun t ↦ proj (shiftN S (c + 1) ω t)))
      (Measurable.indicator (hg.comp (hmproj.comp (measurable_shiftN (c + 1)))) hmPre)
    have hM := markovChainLaw_dirac_lintegral_unfold κ s₀ (f := (TauCeti.Probability.prefixProj S
      (c + 2) ⁻¹' A).indicator fun _ ↦ (1 : ℝ≥0∞)) (Measurable.indicator measurable_const hmPre)
    rw [lintegral_indicator hmPre] at hL; rw [lintegral_indicator hmPre, setLIntegral_one] at hM
    rw [hL, hM, Finset.sum_mul]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    have hpre_iff : ∀ ω' : ℕ → S,
        consPath s₀ ω' ∈ TauCeti.Probability.prefixProj S (c + 2) ⁻¹' A ↔
          ω' ∈ TauCeti.Probability.prefixProj S (c + 1) ⁻¹' As := fun ω' ↦ by simp [As, hpre_cons]
    have hcongr1 : (fun ω' ↦ (TauCeti.Probability.prefixProj S (c + 2) ⁻¹' A).indicator
        (fun ω ↦ g (fun t ↦ proj (shiftN S (c + 1) ω t))) (consPath s₀ ω')) =
        (TauCeti.Probability.prefixProj S (c + 1) ⁻¹' As).indicator
          (fun ω' ↦ g (fun t ↦ proj (shiftN S c ω' t))) := by
      ext ω'; by_cases hmem : ω' ∈ TauCeti.Probability.prefixProj S (c + 1) ⁻¹' As
      · simp [hmem, (hpre_iff ω').mpr hmem, ← Nat.add_assoc]
      · simp [hmem, (hpre_iff ω').not.mpr hmem]
    have hcongr2 : (fun ω' ↦ (TauCeti.Probability.prefixProj S (c + 2) ⁻¹' A).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (consPath s₀ ω')) =
        (TauCeti.Probability.prefixProj S (c + 1) ⁻¹' As).indicator fun _ ↦ 1 := by
      ext ω'; by_cases hmem : ω' ∈ TauCeti.Probability.prefixProj S (c + 1) ⁻¹' As <;>
        simp [hmem, (hpre_iff ω').mpr, (hpre_iff ω').not.mpr]
    rw [hcongr1, hcongr2, lintegral_indicator hmPre', lintegral_indicator hmPre',
      setLIntegral_one,
      ih s₁ hmAs (fun v hv ↦ by simpa [fCons, Fin.cons_succ] using hlast (fCons v) hv),
      mul_assoc]

/-- One-step unfolding of `srwaPathLaw` when `evalCNF G α = false`. -/
lemma srwaPathLaw_unfold_lintegral (G : CNFFormula n) (hG : SatisfiableCNF G)
    {α : Fin n → Bool} (hunsat : evalCNF G α = false)
    {f : (ℕ → SRWAState n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(srwaPathLaw G hG α) = ((unsatClauses G α).card : ℝ≥0∞)⁻¹ *
      ∑ K ∈ unsatClauses G α, (K.card : ℝ≥0∞)⁻¹ * ∑ u ∈ K, ∫⁻ ω', f (consPath ⟨α, none⟩ ω')
        ∂(TauCeti.Probability.markovChainLaw (Measure.dirac ⟨flipVar α u.var, some K⟩)
          (srwaKernel G hG)) := by
  let g : SRWAState n → ℝ≥0∞ := fun s₁ ↦ ∫⁻ ω', f (consPath ⟨α, none⟩ ω')
    ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₁) (srwaKernel G hG))
  have h1 := markovChainLaw_dirac_lintegral_unfold (srwaKernel G hG) ⟨α, none⟩ hf
  rw [← srwaInitLaw_def, ← srwaPathLaw_def] at h1; rw [h1]
  have hsum : (∑ s₁ : SRWAState n, srwaKernel G hG ⟨α, none⟩ {s₁} * g s₁) =
      ∫⁻ s₁, g s₁ ∂(srwaStepPMF G hG ⟨α, none⟩).toMeasure := by
    rw [lintegral_countable']; simp_rw [srwaKernel_apply_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rw [tsum_eq_sum (s := Finset.univ) (fun x hx ↦ (hx (Finset.mem_univ x)).elim)]
    exact Finset.sum_congr rfl fun s₁ _ ↦ mul_comm _ _
  rw [hsum]; exact lintegral_srwaStepPMF_of_evalCNF_false hG (s := ⟨α, none⟩) hunsat g

lemma srwaPathLaw_unfold_set (G : CNFFormula n) (hG : SatisfiableCNF G)
    {α : Fin n → Bool} (hunsat : evalCNF G α = false) {E : Set (ℕ → SRWAState n)}
    (hE : MeasurableSet E) : srwaPathLaw G hG α E = ((unsatClauses G α).card : ℝ≥0∞)⁻¹ *
      ∑ K ∈ unsatClauses G α, (K.card : ℝ≥0∞)⁻¹ * ∑ u ∈ K, TauCeti.Probability.markovChainLaw
        (Measure.dirac ⟨flipVar α u.var, some K⟩) (srwaKernel G hG)
        (consPath ⟨α, none⟩ ⁻¹' E) := by
  rw [← setLIntegral_one, ← lintegral_indicator hE,
    srwaPathLaw_unfold_lintegral G hG hunsat (Measurable.indicator measurable_const hE)]
  congr 1; refine Finset.sum_congr rfl fun K _ ↦ ?_; congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  change ∫⁻ ω', (consPath ⟨α, none⟩ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω' ∂_ = _
  rw [lintegral_indicator (measurable_consPath ⟨α, none⟩ hE), setLIntegral_one]

/-- Product factorization of `srwaPathLaw` on a prefix event fixing `(ω t).assign = β`. -/
lemma srwaPathLaw_prefix_inter_next_eq_mul (G : CNFFormula n) (hG : SatisfiableCNF G)
    (α β : Fin n → Bool) (t : ℕ) {A : Set (Fin (t + 1) → SRWAState n)}
    (hβ : ∀ w ∈ A, (w (Fin.last t)).assign = β) (S : Set (SRWAState n)) :
    srwaPathLaw G hG α
        ((TauCeti.Probability.prefixProj (SRWAState n) (t + 1) ⁻¹' A) ∩ {ω | ω (t + 1) ∈ S}) =
      srwaPathLaw G hG α (TauCeti.Probability.prefixProj (SRWAState n) (t + 1) ⁻¹' A) *
        srwaKernel G hG ⟨β, none⟩ S := by
  have hprod : Measurable
      (fun ω : ℕ → SRWAState n ↦ ((fun i : Fin (t + 1) ↦ ω i.1), ω (t + 1))) :=
    (TauCeti.Probability.measurable_prefixProj (t + 1)).prodMk (measurable_evalState (t + 1))
  rw [show (TauCeti.Probability.prefixProj (SRWAState n) (t + 1) ⁻¹' A) ∩
        {ω | ω (t + 1) ∈ S} =
      (fun ω : ℕ → SRWAState n ↦ ((fun i : Fin (t + 1) ↦ ω i.1), ω (t + 1))) ⁻¹' (A ×ˢ S)
      from rfl,
    ← Measure.map_apply hprod (.prod .of_discrete .of_discrete), srwaPathLaw_def,
    TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd]
  rw [show (TauCeti.Probability.markovChainLaw (srwaInitLaw α) (srwaKernel G hG)).map
        (fun x (i : Fin (t + 1)) ↦ x i.1) =
      TauCeti.Probability.prefixLaw (srwaPathLaw G hG α) (fun i x ↦ x i) (t + 1) by
        rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def, srwaPathLaw_def],
    TauCeti.Probability.prefixLaw_compProd_apply_prod (κ := srwaKernel G hG)
      (X := fun (i : ℕ) (x : ℕ → SRWAState n) ↦ x i) (fun i ↦ measurable_evalState i) t
      .of_discrete .of_discrete]
  have hcongr : ∫⁻ ω in (fun ω (i : Fin (t + 1)) ↦ ω i.1) ⁻¹' A,
        srwaKernel G hG (ω t) S ∂(srwaPathLaw G hG α) =
      ∫⁻ _ in (fun ω (i : Fin (t + 1)) ↦ ω i.1) ⁻¹' A,
        srwaKernel G hG ⟨β, none⟩ S ∂(srwaPathLaw G hG α) :=
    setLIntegral_congr_fun ((TauCeti.Probability.measurable_prefixProj (t + 1)) .of_discrete)
      fun ω hω ↦ congrArg (fun m : Measure _ ↦ m S) (srwaKernel_congr_assign G hG (hβ _ hω))
  rw [hcongr, setLIntegral_const, mul_comm, srwaPathLaw_def]; rfl

/-- When `evalCNF G α = true`, `srwaPathLaw G hG α` is concentrated on the constant path. -/
lemma srwaPathLaw_of_evalCNF_true (G : CNFFormula n) (hG : SatisfiableCNF G)
    {α : Fin n → Bool} (hsat : evalCNF G α = true) :
    srwaPathLaw G hG α = Measure.dirac (fun _ ↦ ⟨α, none⟩) := by
  let μ := srwaPathLaw G hG α
  have hpref : ∀ t : ℕ, μ {ω | ω t = ⟨α, none⟩} = 1 := fun t ↦ by
    have hmpre : Measurable (fun (ω : ℕ → SRWAState n) (i : Fin (t + 1)) ↦ ω i.1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_evalState i.1
    have hmap : μ {ω | ∀ i : Fin (t + 1), ω i.1 = ⟨α, none⟩} = 1 := by
      rw [show {ω : ℕ → SRWAState n | ∀ i : Fin (t + 1), ω i.1 = ⟨α, none⟩} =
          (fun (ω : ℕ → SRWAState n) (i : Fin (t + 1)) ↦ ω i.1) ⁻¹' {fun _ ↦ ⟨α, none⟩} by
            ext ω; simp [funext_iff],
        ← Measure.map_apply hmpre .of_discrete]
      dsimp only [μ]; rw [srwaPathLaw_def,
        TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton, srwaInitLaw_def,
        Measure.dirac_apply' _ (MeasurableSet.singleton _),
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, one_mul]
      exact Finset.prod_eq_one fun _ _ ↦ by
        rw [srwaKernel_apply_singleton,
          srwaStepPMF_apply_of_evalCNF_true hG (s := ⟨α, none⟩) hsat]; simp
    exact le_antisymm prob_le_one (hmap ▸ measure_mono fun _ h ↦ h (Fin.last t))
  have hae : ∀ᵐ ω ∂μ, ω = fun _ ↦ ⟨α, none⟩ := (ae_all_iff.mpr fun t ↦ by
    have hm : MeasurableSet {ω : ℕ → SRWAState n | ω t = ⟨α, none⟩} :=
      (measurableSet_singleton _).preimage (measurable_evalState t)
    rw [ae_iff, show {a : ℕ → SRWAState n | ¬a t = ⟨α, none⟩} = ({ω | ω t = ⟨α, none⟩})ᶜ from rfl,
      measure_compl hm (measure_ne_top _ _), measure_univ, hpref t]; simp).mono fun _ h ↦
        funext h
  ext S hS; rw [Measure.dirac_apply' _ hS]
  by_cases hmem : (fun _ : ℕ ↦ (⟨α, none⟩ : SRWAState n)) ∈ S
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    exact (prob_compl_eq_zero_iff (μ := μ) hS).mp (measure_mono_null (show Sᶜ ⊆ {ω | ω ≠ _} from
      fun ω hω heq ↦ hω (heq.symm ▸ hmem)) (ae_iff.mp hae))
  · rw [Set.indicator_of_notMem hmem]
    simpa using ae_iff.mp (hae.mono fun _ hω hs ↦ hmem (hω ▸ hs))

end EventsAndShift

end Papers.arxiv_2210_13159
