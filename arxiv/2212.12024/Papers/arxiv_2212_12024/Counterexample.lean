module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Colcombet, Nathanaël Fijalkow,
   Florian Horn, "Playing Safe, Ten Years Later", arXiv:2212.12024,
   https://arxiv.org/abs/2212.12024, DOI: https://doi.org/10.46298/lmcs-20(1:10)2024. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12024.Defs
public import Papers.arxiv_2212_12024.UpperBounds
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFounded

/-!
# Counterexample Without Uncolored / Neutral Transitions

Under the literal arena definition in Section 2 of Thomas Colcombet, Nathanaël Fijalkow, and
Florian Horn, *"Playing Safe, Ten Years Later"* (`arXiv:2212.12024`, LMCS 20(1:10), 2024),
every edge carries a color `c : E → A` with no uncolored (`ε`) transitions. In Figure 2
(`main.tex:613-615`), however, the lower-bound construction relies on uncolored transitions from
`v'_0` to `v_1, ..., v_K`.

This module proves that without a neutral letter (or uncolored transitions), the literal
Lower Bound Lemma (`main.tex:552-557`), Theorem 1 (`thm:main`, `main.tex:286-292`), and
Half-Positionality Corollary (`main.tex:299-303`) all fail on the regular 2-word safety
objective `W = { b a b^ω, b b^ω }` over `Bool` (`counterexampleObj`):
* `Res(W)` has 3 elements and width `2` (hence is finite, well-founded, and not linearly ordered),
* yet `W` is half-positional over ALL arenas (`mem(W) = memFD(W) = 1`).

## Main results

* `isSafety_counterexampleObj`, `residuals_counterexampleObj_finite`,
  `posetWidth_residuals_counterexampleObj`, `not_isChain_residuals_counterexampleObj`.
* `counterexampleObj_halfPositional`, `mem_counterexampleObj`, `memFD_counterexampleObj`.
* `not_lower_bound_without_neutral_letter`, `not_main_theorem_without_neutral_letter`,
  `not_halfPositional_iff_linear_without_neutral_letter`.
-/

public section

namespace Papers.arxiv_2212_12024

open Cslib Cslib.ωSequence Cslib.ωLanguage

universe v

/-- The regular 2-word safety objective `{ b a b^ω, b b^ω }` over `Bool` (with `true = b` and
`false = a`): letter `0` is `true` and every letter from index `2` onwards is `true`. -/
def counterexampleObj : ωLanguage Bool :=
  ⟨{ ρ : ωSequence Bool | ρ 0 = true ∧ ∀ i : ℕ, ρ (i + 2) = true }⟩

private def counterexampleL1 : ωLanguage Bool :=
  ⟨{ ρ : ωSequence Bool | ∀ i : ℕ, ρ (i + 1) = true }⟩

private def counterexampleL2 : ωLanguage Bool :=
  ⟨{ ρ : ωSequence Bool | ∀ i : ℕ, ρ i = true }⟩

/-- `counterexampleObj` is a safety objective `Safe(P)`. -/
theorem counterexampleObj_eq_safeObj :
    counterexampleObj =
      safeObj { w : List Bool |
        w[0]? = some false ∨ ∃ i : ℕ, w[i + 2]? = some false } := by
  apply ωLanguage.mem_ext
  intro ρ
  rw [mem_safeObj]
  change (ρ 0 = true ∧ ∀ i : ℕ, ρ (i + 2) = true) ↔
    ∀ n : ℕ, ¬ ((ρ.take (n + 1))[0]? = some false ∨
      ∃ i : ℕ, (ρ.take (n + 1))[i + 2]? = some false)
  constructor
  · rintro ⟨h0, h2⟩ n (hbad0 | ⟨i, hbadi⟩)
    · rw [ωSequence.getElem?_take (Nat.zero_lt_succ n), h0] at hbad0
      exact Bool.noConfusion (Option.some.inj hbad0)
    · by_cases hi : i + 2 < n + 1
      · rw [ωSequence.getElem?_take hi, h2 i] at hbadi
        exact Bool.noConfusion (Option.some.inj hbadi)
      · have hnone : (ρ.take (n + 1))[i + 2]? = none :=
          List.getElem?_eq_none (by simp; omega)
        rw [hnone] at hbadi
        simp at hbadi
  · intro hsafe
    refine ⟨?_, fun i ↦ ?_⟩
    · cases h0 : ρ 0
      · exfalso
        apply hsafe 0
        left
        rw [ωSequence.getElem?_take (Nat.zero_lt_succ 0), h0]
      · rfl
    · cases hi : ρ (i + 2)
      · exfalso
        apply hsafe (i + 2)
        right
        refine ⟨i, ?_⟩
        rw [ωSequence.getElem?_take (Nat.lt_succ_self (i + 2)), hi]
      · rfl

/-- `counterexampleObj` satisfies `Cslib.ωLanguage.IsSafety`. -/
theorem isSafety_counterexampleObj : counterexampleObj.IsSafety := by
  rw [counterexampleObj_eq_safeObj]
  exact isSafety_safeObj _

private lemma stepQuotient_counterexampleObj_true :
    stepQuotient counterexampleObj true = counterexampleL1 := by
  apply ωLanguage.mem_ext
  intro ρ
  rw [mem_stepQuotient]
  change ((true ::ω ρ) 0 = true ∧ ∀ i, (true ::ω ρ) (i + 2) = true) ↔ ∀ i, ρ (i + 1) = true
  simp [ωSequence.get_zero_cons, ωSequence.get_succ_cons]

private lemma stepQuotient_counterexampleObj_false :
    stepQuotient counterexampleObj false = ⊥ := by
  apply ωLanguage.mem_ext
  intro ρ
  rw [mem_stepQuotient]
  change ((false ::ω ρ) 0 = true ∧ ∀ i, (false ::ω ρ) (i + 2) = true) ↔ False
  simp [ωSequence.get_zero_cons]

private lemma stepQuotient_counterexampleL1 (b : Bool) :
    stepQuotient counterexampleL1 b = counterexampleL2 := by
  apply ωLanguage.mem_ext
  intro ρ
  rw [mem_stepQuotient]
  change (∀ i, (b ::ω ρ) (i + 1) = true) ↔ ∀ i, ρ i = true
  simp [ωSequence.get_succ_cons]

private lemma stepQuotient_counterexampleL2_true :
    stepQuotient counterexampleL2 true = counterexampleL2 := by
  apply ωLanguage.mem_ext
  intro ρ
  rw [mem_stepQuotient]
  change (∀ i, (true ::ω ρ) i = true) ↔ ∀ i, ρ i = true
  constructor
  · intro h i
    simpa [ωSequence.get_succ_cons] using h (i + 1)
  · intro h i
    cases i with
    | zero => rfl
    | succ i => exact h i

private lemma stepQuotient_counterexampleL2_false :
    stepQuotient counterexampleL2 false = ⊥ := by
  apply ωLanguage.mem_ext
  intro ρ
  rw [mem_stepQuotient]
  change (∀ i, (false ::ω ρ) i = true) ↔ False
  constructor
  · intro h
    have h0 := h 0
    simp [ωSequence.get_zero_cons] at h0
  · exact False.elim

private lemma counterexampleL2_le_obj : counterexampleL2 ≤ counterexampleObj := by
  intro ρ hρ
  exact ⟨hρ 0, fun i ↦ hρ (i + 2)⟩

private lemma counterexampleL2_le_L1 : counterexampleL2 ≤ counterexampleL1 := by
  intro ρ hρ i
  exact hρ (i + 1)

/-- `counterexampleObj` is non-empty (`b^ω ∈ counterexampleObj`). -/
theorem counterexampleObj_ne_bot : counterexampleObj ≠ ⊥ := by
  intro h
  have hmem : ωSequence.const true ∈ counterexampleObj := ⟨rfl, fun _ ↦ rfl⟩
  rw [h] at hmem
  exact ωLanguage.notMem_bot _ hmem

private lemma counterexampleL1_ne_bot : counterexampleL1 ≠ ⊥ := by
  intro h
  have hmem : ωSequence.const true ∈ counterexampleL1 := fun _ ↦ rfl
  rw [h] at hmem
  exact ωLanguage.notMem_bot _ hmem

private lemma counterexampleL2_ne_bot : counterexampleL2 ≠ ⊥ := by
  intro h
  have hmem : ωSequence.const true ∈ counterexampleL2 := fun _ ↦ rfl
  rw [h] at hmem
  exact ωLanguage.notMem_bot _ hmem

private lemma counterexampleObj_not_le_L1 : ¬ counterexampleObj ≤ counterexampleL1 := by
  intro hle
  let ρ : ωSequence Bool := true ::ω (false ::ω ωSequence.const true)
  have hmem : ρ ∈ counterexampleObj := ⟨rfl, fun _ ↦ rfl⟩
  have h1 := hle hmem 0
  simp [ρ, ωSequence.get_succ_cons, ωSequence.get_zero_cons] at h1

private lemma counterexampleL1_not_le_obj : ¬ counterexampleL1 ≤ counterexampleObj := by
  intro hle
  let ρ : ωSequence Bool := false ::ω ωSequence.const true
  have hmem : ρ ∈ counterexampleL1 := fun _ ↦ rfl
  have h0 := (hle hmem).1
  simp [ρ, ωSequence.get_zero_cons] at h0

private lemma residuals_counterexampleObj_eq :
    residuals counterexampleObj = {counterexampleObj, counterexampleL1, counterexampleL2} := by
  ext L
  rw [mem_residuals_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hLne, w, rfl⟩
    have hcase : ∀ w : List Bool,
        leftQuotient counterexampleObj w = counterexampleObj ∨
        leftQuotient counterexampleObj w = counterexampleL1 ∨
        leftQuotient counterexampleObj w = counterexampleL2 ∨
        leftQuotient counterexampleObj w = ⊥ := by
      intro l
      induction l using List.reverseRecOn with
      | nil => left; exact leftQuotient_nil _
      | append_singleton l a ih =>
        rw [← stepQuotient_leftQuotient]
        rcases ih with h | h | h | h <;> rw [h]
        · cases a
          · exact Or.inr (Or.inr (Or.inr stepQuotient_counterexampleObj_false))
          · exact Or.inr (Or.inl stepQuotient_counterexampleObj_true)
        · exact Or.inr (Or.inr (Or.inl (stepQuotient_counterexampleL1 a)))
        · cases a
          · exact Or.inr (Or.inr (Or.inr stepQuotient_counterexampleL2_false))
          · exact Or.inr (Or.inr (Or.inl stepQuotient_counterexampleL2_true))
        · exact Or.inr (Or.inr (Or.inr (stepQuotient_bot a)))
    rcases hcase w with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (hLne h).elim
  · rintro (rfl | rfl | rfl)
    · exact ⟨counterexampleObj_ne_bot, [], (leftQuotient_nil _).symm⟩
    · refine ⟨counterexampleL1_ne_bot, [true], ?_⟩
      rw [← stepQuotient_eq_leftQuotient, stepQuotient_counterexampleObj_true]
    · refine ⟨counterexampleL2_ne_bot, [true, true], ?_⟩
      change counterexampleL2 = leftQuotient counterexampleObj ([true] ++ [true])
      rw [← stepQuotient_leftQuotient, ← stepQuotient_eq_leftQuotient,
        stepQuotient_counterexampleObj_true, stepQuotient_counterexampleL1]

/-- `counterexampleObj` is regular: its set of residuals is finite (cardinality 3). -/
theorem residuals_counterexampleObj_finite : (residuals counterexampleObj).Finite := by
  rw [residuals_counterexampleObj_eq]
  exact Set.toFinite _

/-- `(Res(counterexampleObj), ⊆)` is well-founded. -/
theorem residuals_counterexampleObj_wellFounded :
    WellFounded ((· < ·) : residuals counterexampleObj → residuals counterexampleObj → Prop) := by
  have : Finite (residuals counterexampleObj) := residuals_counterexampleObj_finite.to_subtype
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- The width of `(Res(counterexampleObj), ⊆)` is `2` (hence it is not a linear order). -/
theorem posetWidth_residuals_counterexampleObj :
    posetWidth (residuals counterexampleObj) = 2 := by
  apply le_antisymm
  · rw [posetWidth_le_iff]
    intro t ht hanti
    rw [residuals_counterexampleObj_eq] at ht
    by_cases h2 : counterexampleL2 ∈ t
    · have hsub : t ⊆ {counterexampleL2} := by
        intro x hx
        simp only [Set.mem_singleton_iff]
        by_contra hne
        have hmem := ht hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact hanti h2 hx (Ne.symm hne) counterexampleL2_le_obj
        · exact hanti h2 hx (Ne.symm hne) counterexampleL2_le_L1
        · exact hne rfl
      calc
        t.encard ≤ ({counterexampleL2} : Set (ωLanguage Bool)).encard := Set.encard_le_encard hsub
        _ = 1 := Set.encard_singleton _
        _ ≤ 2 := by decide
    · have hsub : t ⊆ {counterexampleObj, counterexampleL1} := by
        intro x hx
        have hmem := ht hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
        rcases hmem with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (h2 hx).elim
      have hne01 : counterexampleObj ≠ counterexampleL1 :=
        fun h ↦ counterexampleObj_not_le_L1 (le_of_eq h)
      calc
        t.encard ≤ ({counterexampleObj, counterexampleL1} : Set (ωLanguage Bool)).encard :=
          Set.encard_le_encard hsub
        _ = 2 := Set.encard_pair hne01
  · have hne01 : counterexampleObj ≠ counterexampleL1 :=
      fun h ↦ counterexampleObj_not_le_L1 (le_of_eq h)
    have hsub : ({counterexampleObj, counterexampleL1} : Set (ωLanguage Bool)) ⊆
        residuals counterexampleObj := by
      rw [residuals_counterexampleObj_eq]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have hanti : IsAntichain (· ≤ ·) ({counterexampleObj, counterexampleL1} :
        Set (ωLanguage Bool)) := by
      intro a ha b hb hab
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact counterexampleObj_not_le_L1
      · exact counterexampleL1_not_le_obj
      · exact (hab rfl).elim
    calc
      (2 : ℕ∞) = ({counterexampleObj, counterexampleL1} : Set (ωLanguage Bool)).encard :=
        (Set.encard_pair hne01).symm
      _ ≤ posetWidth (residuals counterexampleObj) := encard_le_posetWidth hsub hanti

/-- `(Res(counterexampleObj), ⊆)` is not linearly ordered. -/
theorem not_isChain_residuals_counterexampleObj :
    ¬ IsChain (· ≤ ·) (residuals counterexampleObj) := by
  rw [← posetWidth_le_one_iff_isChain, posetWidth_residuals_counterexampleObj]
  decide

private lemma counterexampleObj_color_true_of_step {𝒜 : Arena.{0, v} Bool} {e : 𝒜.E}
    (hne : stepQuotient counterexampleObj (𝒜.color e) ≠ ⊥) : 𝒜.color e = true := by
  cases hc : 𝒜.color e
  · exfalso
    rw [hc, stepQuotient_counterexampleObj_false] at hne
    exact hne rfl
  · rfl

private lemma counterexampleL2_color_true_of_step {𝒜 : Arena.{0, v} Bool} {e : 𝒜.E}
    (hne : stepQuotient counterexampleL2 (𝒜.color e) ≠ ⊥) : 𝒜.color e = true := by
  cases hc : 𝒜.color e
  · exfalso
    rw [hc, stepQuotient_counterexampleL2_false] at hne
    exact hne rfl
  · rfl

/-- Key counterexample theorem: `counterexampleObj = { b a b^ω, b b^ω }` is half-positional over
ALL arenas (finite or infinite degree), even though `posetWidth (residuals counterexampleObj) = 2`.
-/
theorem counterexampleObj_halfPositional : IsHalfPositional.{0, v} counterexampleObj := by
  classical
  rw [isHalfPositional_iff]
  intro 𝒜 v₀ hwin₀
  let W2 := fun v : 𝒜.V ↦ EveWins 𝒜 counterexampleL2 v
  let W1 := fun v : 𝒜.V ↦ EveWins 𝒜 counterexampleL1 v
  let pick : 𝒜.V → 𝒜.E := fun v ↦
    if h2 : 𝒜.isEve v ∧ W2 v then
      (eveWins_step_eve h2.1 h2.2).choose
    else if h0 : 𝒜.isEve v ∧ v = v₀ then
      (eveWins_step_eve (h0.2 ▸ h0.1) hwin₀).choose
    else if h1 : 𝒜.isEve v ∧ W1 v then
      (eveWins_step_eve h1.1 h1.2).choose
    else
      (𝒜.noDeadEnd v).choose
  have hpick_src : ∀ v, 𝒜.src (pick v) = v := by
    intro v
    dsimp only [pick]
    split_ifs with h2 h0 h1
    · exact (eveWins_step_eve h2.1 h2.2).choose_spec.1
    · exact (eveWins_step_eve (h0.2 ▸ h0.1) hwin₀).choose_spec.1.trans h0.2.symm
    · exact (eveWins_step_eve h1.1 h1.2).choose_spec.1
    · exact (𝒜.noDeadEnd v).choose_spec
  let σ : PositionalStrategy 𝒜 :=
    { nextMove := pick
      src_nextMove := fun v _ ↦ hpick_src v }
  have hpick_W2 : ∀ v (hv : 𝒜.isEve v) (hw : W2 v),
      pick v = (eveWins_step_eve hv hw).choose := by
    intro v hv hw
    dsimp only [pick]
    split_ifs with h2
    · rfl
    all_goals exact (h2 ⟨hv, hw⟩).elim
  have hpick_v0 : ∀ (hv : 𝒜.isEve v₀) (hn2 : ¬ W2 v₀),
      pick v₀ = (eveWins_step_eve hv hwin₀).choose := by
    intro hv hn2
    dsimp only [pick]
    split_ifs with h2 h0
    · exact (hn2 h2.2).elim
    · rfl
    · exact (h0 ⟨hv, rfl⟩).elim
    · exact (h0 ⟨hv, rfl⟩).elim
  have hpick_W1 : ∀ v (hv : 𝒜.isEve v) (hn2 : ¬ W2 v) (hne : v ≠ v₀) (hw1 : W1 v),
      pick v = (eveWins_step_eve hv hw1).choose := by
    intro v hv hn2 hne hw1
    dsimp only [pick]
    split_ifs with h2 h0 h1
    · exact (hn2 h2.2).elim
    · exact (hne h0.2).elim
    · rfl
    · exact (h1 ⟨hv, hw1⟩).elim
  refine ⟨σ, isWinning_iff_consistent.2 fun π hπ ↦ ?_⟩
  have hstay2 : ∀ k : ℕ, W2 (𝒜.playVertex v₀ π k) →
      ∀ d : ℕ, W2 (𝒜.playVertex v₀ π (k + d)) ∧ 𝒜.color (π (k + d)) = true := by
    intro k hk d
    induction d with
    | zero =>
      rw [Nat.add_zero]
      refine ⟨hk, ?_⟩
      have hsrc := Arena.src_eq_playVertex hπ.isPlayFrom k
      by_cases heve : 𝒜.isEve (𝒜.playVertex v₀ π k)
      · have hek : π k = pick (𝒜.playVertex v₀ π k) := by
          have hk' := hπ.step_eve k (hsrc.symm ▸ heve)
          simpa [PositionalStrategy.toEveStrategy_next, σ, hsrc] using hk'
        rw [hek, hpick_W2 _ heve hk]
        exact counterexampleL2_color_true_of_step (eveWins_step_eve heve hk).choose_spec.2.1
      · exact counterexampleL2_color_true_of_step (eveWins_step_adam heve hk hsrc).1
    | succ d ih =>
      have hsrc := Arena.src_eq_playVertex hπ.isPlayFrom (k + d)
      have hnext2 : W2 (𝒜.playVertex v₀ π (k + (d + 1))) := by
        rw [← Nat.add_assoc, Arena.playVertex_succ]
        by_cases heve : 𝒜.isEve (𝒜.playVertex v₀ π (k + d))
        · have hek : π (k + d) = pick (𝒜.playVertex v₀ π (k + d)) := by
            have hk' := hπ.step_eve (k + d) (hsrc.symm ▸ heve)
            simpa [PositionalStrategy.toEveStrategy_next, σ, hsrc] using hk'
          have hspec := (eveWins_step_eve heve ih.1).choose_spec
          rw [← hpick_W2 _ heve ih.1, ← hek] at hspec
          have hcol := counterexampleL2_color_true_of_step hspec.2.1
          have hw := hspec.2.2
          rw [hcol, stepQuotient_counterexampleL2_true] at hw
          exact hw
        · have hspec := eveWins_step_adam heve ih.1 hsrc
          have hcol := counterexampleL2_color_true_of_step hspec.1
          have hw := hspec.2
          rw [hcol, stepQuotient_counterexampleL2_true] at hw
          exact hw
      refine ⟨hnext2, ?_⟩
      have hsrc' := Arena.src_eq_playVertex hπ.isPlayFrom (k + (d + 1))
      by_cases heve : 𝒜.isEve (𝒜.playVertex v₀ π (k + (d + 1)))
      · have hek : π (k + (d + 1)) = pick (𝒜.playVertex v₀ π (k + (d + 1))) := by
          have hk' := hπ.step_eve (k + (d + 1)) (hsrc'.symm ▸ heve)
          simpa [PositionalStrategy.toEveStrategy_next, σ, hsrc'] using hk'
        rw [hek, hpick_W2 _ heve hnext2]
        exact counterexampleL2_color_true_of_step (eveWins_step_eve heve hnext2).choose_spec.2.1
      · exact counterexampleL2_color_true_of_step (eveWins_step_adam heve hnext2 hsrc').1
  change (π.map 𝒜.color) 0 = true ∧ ∀ i : ℕ, (π.map 𝒜.color) (i + 2) = true
  by_cases h2 : W2 v₀
  · have h0 := hstay2 0 (by simpa using h2)
    refine ⟨(h0 0).2, fun i ↦ ?_⟩
    simpa [ωSequence.get_map] using (h0 (i + 2)).2
  · have hsrc0 : 𝒜.src (π 0) = v₀ := hπ.isPlayFrom.src_zero
    have hstep0 : 𝒜.color (π 0) = true ∧ W1 (𝒜.playVertex v₀ π 1) ∧
        (𝒜.isEve (𝒜.playVertex v₀ π 1) → 𝒜.playVertex v₀ π 1 ≠ v₀) := by
      rw [Arena.playVertex_succ]
      by_cases heve0 : 𝒜.isEve v₀
      · have he0 : π 0 = pick v₀ := by
          have h0 := hπ.step_eve 0 (hsrc0.symm ▸ heve0)
          simpa [PositionalStrategy.toEveStrategy_next, σ, hsrc0] using h0
        have hspec := (eveWins_step_eve heve0 hwin₀).choose_spec
        rw [← hpick_v0 heve0 h2, ← he0] at hspec
        have hcol0 := counterexampleObj_color_true_of_step hspec.2.1
        have hw1 : W1 (𝒜.tgt (π 0)) := by
          have hw := hspec.2.2
          rwa [hcol0, stepQuotient_counterexampleObj_true] at hw
        have hne_v0 : 𝒜.tgt (π 0) ≠ v₀ := by
          intro hloop
          apply h2
          let σ_loop : EveStrategy 𝒜 :=
            { next := fun _ v ↦ if v = v₀ then π 0 else (𝒜.noDeadEnd v).choose
              src_next := fun _ v _ ↦ by
                split_ifs with h
                · exact hsrc0.trans h.symm
                · exact (𝒜.noDeadEnd v).choose_spec }
          refine eveWins_iff.2 ⟨σ_loop, isWinning_iff_consistent.2 fun ρ hρ ↦ ?_⟩
          have hall : ∀ k, ρ k = π 0 := by
            intro k
            induction k with
            | zero =>
              have hr0 := hρ.step_eve 0 (by rw [hρ.isPlayFrom.src_zero]; exact heve0)
              simpa [σ_loop, hρ.isPlayFrom.src_zero] using hr0
            | succ k ih =>
              have hsrck : 𝒜.src (ρ (k + 1)) = v₀ := by
                rw [hρ.isPlayFrom.src_succ k, ih, hloop]
              have hrk := hρ.step_eve (k + 1) (hsrck.symm ▸ heve0)
              simpa [σ_loop, hsrck] using hrk
          intro k
          change 𝒜.color (ρ k) = true
          rw [hall k, hcol0]
        exact ⟨hcol0, hw1, fun _ ↦ hne_v0⟩
      · have hspec := eveWins_step_adam heve0 hwin₀ hsrc0
        have hcol0 := counterexampleObj_color_true_of_step hspec.1
        have hw1 : W1 (𝒜.tgt (π 0)) := by
          have hw := hspec.2
          rwa [hcol0, stepQuotient_counterexampleObj_true] at hw
        exact ⟨hcol0, hw1, fun heve1 hloop ↦ heve0 (hloop ▸ heve1)⟩
    refine ⟨hstep0.1, fun i ↦ ?_⟩
    have h2_at_2 : W2 (𝒜.playVertex v₀ π 2) := by
      by_cases h2_1 : W2 (𝒜.playVertex v₀ π 1)
      · simpa using (hstay2 1 h2_1 1).1
      · rw [Arena.playVertex_succ]
        have hsrc1 := Arena.src_eq_playVertex hπ.isPlayFrom 1
        by_cases heve1 : 𝒜.isEve (𝒜.playVertex v₀ π 1)
        · have he1 : π 1 = pick (𝒜.playVertex v₀ π 1) := by
            have h1 := hπ.step_eve 1 (hsrc1.symm ▸ heve1)
            simpa [PositionalStrategy.toEveStrategy_next, σ, hsrc1] using h1
          have hspec := (eveWins_step_eve heve1 hstep0.2.1).choose_spec
          rw [← hpick_W1 _ heve1 h2_1 (hstep0.2.2 heve1) hstep0.2.1, ← he1] at hspec
          have hw := hspec.2.2
          rwa [stepQuotient_counterexampleL1] at hw
        · have hspec := eveWins_step_adam heve1 hstep0.2.1 hsrc1
          have hw := hspec.2
          rwa [stepQuotient_counterexampleL1] at hw
    have hstay := (hstay2 2 h2_at_2 i).2
    simpa [ωSequence.get_map, Nat.add_comm] using hstay

/-- `mem(counterexampleObj) = 1` over all arenas. -/
theorem mem_counterexampleObj : mem.{0, v} counterexampleObj = 1 :=
  (isHalfPositional_iff_mem_eq_one counterexampleObj_ne_bot).1 counterexampleObj_halfPositional

/-- `memFD(counterexampleObj) = 1` over finite-degree arenas. -/
theorem memFD_counterexampleObj : memFD.{0, v} counterexampleObj = 1 := by
  rw [← isHalfPositionalFD_iff_memFD_eq_one counterexampleObj_ne_bot, isHalfPositionalFD_iff]
  intro 𝒜 _ v₀ hwin
  exact (isHalfPositional_iff.1 counterexampleObj_halfPositional) 𝒜 v₀ hwin

/-- **Disproof of the literal Lower Bound Lemma (`main.tex:552-557`)** under Section 2's
`c : E → A` arena definition without uncolored/neutral transitions: for `counterexampleObj`,
Eve wins with `1 < 2 = posetWidth (residuals counterexampleObj)` memory state in every game. -/
theorem not_lower_bound_without_neutral_letter :
    ¬ (∀ (A : Type) [Finite A] (W : ωLanguage A), W.IsSafety → W ≠ ⊥ →
        ∃ (𝒜 : Arena.{0, v} A) (_ : 𝒜.FiniteDegree) (v₀ : 𝒜.V),
          EveWins 𝒜 W v₀ ∧
            ∀ (ℳ : Memory.{0, v, v} 𝒜) (ν : MemoryStrategy 𝒜 ℳ),
              ν.toEveStrategy.IsWinning W v₀ →
                posetWidth (residuals W) ≤ ENat.card ℳ.State) := by
  intro h
  obtain ⟨𝒜, _, v₀, hwin, hlb⟩ := h Bool counterexampleObj isSafety_counterexampleObj
    counterexampleObj_ne_bot
  obtain ⟨σ, hσ⟩ := (isHalfPositional_iff.1 counterexampleObj_halfPositional) 𝒜 v₀ hwin
  let ℳ : Memory.{0, v, v} 𝒜 :=
    { State := ULift.{v} PUnit
      init := ULift.up PUnit.unit
      update := fun _ _ ↦ ULift.up PUnit.unit }
  let ν : MemoryStrategy 𝒜 ℳ :=
    { nextMove := fun x _ ↦ σ.nextMove x
      src_nextMove := fun x _ hx ↦ σ.src_nextMove x hx }
  have hEq : ν.toEveStrategy = σ.toEveStrategy := by
    ext h' x
    simp [MemoryStrategy.toEveStrategy_next, PositionalStrategy.toEveStrategy_next, ν]
  have hle := hlb ℳ ν (hEq ▸ hσ)
  rw [posetWidth_residuals_counterexampleObj] at hle
  have hcard : ENat.card (ULift.{v} PUnit) = 1 := by
    rw [ENat.card_congr Equiv.ulift]
    simp
  rw [hcard] at hle
  exact absurd hle (by decide)

/-- **Disproof of literal Theorem 1 (`thm:main`, `main.tex:286-292`)** under Section 2's literal
`c : E → A` arena definition: both `memFD W = posetWidth (residuals W)` and well-founded
`mem W = posetWidth (residuals W)` fail on the regular safety objective `counterexampleObj`. -/
theorem not_main_theorem_without_neutral_letter :
    (¬ ∀ (A : Type) [Finite A] (W : ωLanguage A), W.IsSafety →
        memFD.{0, v} W = posetWidth (residuals W)) ∧
    (¬ ∀ (A : Type) [Finite A] (W : ωLanguage A), W.IsSafety →
        WellFounded ((· < ·) : residuals W → residuals W → Prop) →
        mem.{0, v} W = posetWidth (residuals W)) := by
  constructor
  · intro h
    have heq := h Bool counterexampleObj isSafety_counterexampleObj
    rw [memFD_counterexampleObj, posetWidth_residuals_counterexampleObj] at heq
    exact absurd heq (by decide)
  · intro h
    have heq := h Bool counterexampleObj isSafety_counterexampleObj
      residuals_counterexampleObj_wellFounded
    rw [mem_counterexampleObj, posetWidth_residuals_counterexampleObj] at heq
    exact absurd heq (by decide)

/-- **Disproof of the literal Half-Positionality Corollary (`main.tex:299-303`)** under Section 2's
literal `c : E → A` arena definition: `counterexampleObj` is half-positional over all arenas,
yet `(Res(counterexampleObj), ⊆)` is not linearly ordered. -/
theorem not_halfPositional_iff_linear_without_neutral_letter :
    (¬ ∀ (A : Type) [Finite A] (W : ωLanguage A), W.IsSafety →
        (IsHalfPositionalFD.{0, v} W ↔ IsChain (· ≤ ·) (residuals W))) ∧
    (¬ ∀ (A : Type) [Finite A] (W : ωLanguage A), W.IsSafety →
        WellFounded ((· < ·) : residuals W → residuals W → Prop) →
        (IsHalfPositional.{0, v} W ↔ IsChain (· ≤ ·) (residuals W))) := by
  constructor
  · intro h
    have hiff := h Bool counterexampleObj isSafety_counterexampleObj
    have hfd : IsHalfPositionalFD.{0, v} counterexampleObj := by
      rw [isHalfPositionalFD_iff]
      intro 𝒜 _ v₀ hwin
      exact (isHalfPositional_iff.1 counterexampleObj_halfPositional) 𝒜 v₀ hwin
    exact not_isChain_residuals_counterexampleObj (hiff.1 hfd)
  · intro h
    have hiff := h Bool counterexampleObj isSafety_counterexampleObj
      residuals_counterexampleObj_wellFounded
    exact not_isChain_residuals_counterexampleObj (hiff.1 counterexampleObj_halfPositional)

end Papers.arxiv_2212_12024
