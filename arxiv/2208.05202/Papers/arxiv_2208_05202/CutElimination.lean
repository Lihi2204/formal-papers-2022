module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Rosalie
   Iemhoff, Raheleh Jalali, "Uniform Lyndon Interpolation for Basic Non-normal Modal and
   Conditional Logics", arXiv:2208.05202, https://arxiv.org/abs/2208.05202. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Multiset.Filter
public import Papers.arxiv_2208_05202.AdmissibleRules

import Mathlib.Data.Multiset.Fold

/-!
# Gentzen Mix and Cut Elimination

Admissibility of Gentzen's multi-cut (mix) and cut rules across all 17
modal and conditional sequent calculi `SequentSystem k` from Sections 2.2 and 3 of Akbar Tabatabai,
Iemhoff, and Jalali (arXiv:2208.05202), proved under standard Lean axioms.

## Main declarations

- Cut elimination (`SequentProves`): `mix`, `cut`, `cut_single`, `cut_singleton`,
  `cut_left_single`, `cut_right_single`, `cut_mp`, `cut_iff_trans`.

## Source correspondence

From `arXiv:2208.05202`
`Uniform_Lyndon_Interpolation_for_Basic_Non-normal_Modal_and_Conditional_Logics.tex`:
- Section 3 (lines 676–871, Theorem ): admissibility of cut in all modal and
  conditional calculi.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2208_05202

/-! ### Private Multiset Filter and Max-Weight Helpers -/

section Helpers

private lemma multiset_filter_map_inj {β : Type u} {γ : Type v} {f : β → γ}
    (hf : Function.Injective f) (x : β) (l : List β)
    [DecidablePred (· ≠ x)] [DecidablePred (· ≠ f x)] :
    (Multiset.ofList (l.map f)).filter (· ≠ f x) =
      Multiset.ofList ((l.filter (· ≠ x)).map f) := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    by_cases hy : y = x
    · rw [List.filter_cons_of_neg (by simp [hy]), List.map_cons]
      exact (Multiset.filter_cons_of_neg (Multiset.ofList (ys.map f)) (by simp [hy])).trans ih
    · have hfy : f y ≠ f x := fun heq ↦ hy (hf heq)
      rw [List.filter_cons_of_pos (by simp [hy]), List.map_cons, List.map_cons]
      change (f y ::ₘ Multiset.ofList (ys.map f)).filter (· ≠ f x) = _
      rw [Multiset.filter_cons_of_pos (p := (· ≠ f x)) (Multiset.ofList (ys.map f)) hfy, ih]; rfl

private lemma multiset_filter_snd_le_map_filter_pair {α : Type u} {β : Type v}
    (a : α) (b : β) (l : List (α × β)) [DecidablePred (· ≠ b)] [DecidablePred (· ≠ (a, b))] :
    (Multiset.ofList (l.map Prod.snd)).filter (· ≠ b) ≤
      Multiset.ofList ((l.filter (· ≠ (a, b))).map Prod.snd) := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    by_cases hp2 : p.2 = b
    · rw [List.map_cons]
      change (p.2 ::ₘ Multiset.ofList (ps.map Prod.snd)).filter (· ≠ b) ≤ _
      rw [Multiset.filter_cons_of_neg (Multiset.ofList (ps.map Prod.snd)) (by simp [hp2])]
      by_cases hp : p = (a, b)
      · rw [List.filter_cons_of_neg (by simp [hp])]; exact ih
      · rw [List.filter_cons_of_pos (by simp [hp]), List.map_cons]
        exact le_trans ih (Multiset.le_cons_self _ _)
    · have hp : p ≠ (a, b) := fun heq ↦ hp2 (congrArg Prod.snd heq)
      rw [List.map_cons, List.filter_cons_of_pos (by simp [hp]), List.map_cons]
      change (p.2 ::ₘ Multiset.ofList (ps.map Prod.snd)).filter (· ≠ b) ≤ _
      rw [Multiset.filter_cons_of_pos (Multiset.ofList (ps.map Prod.snd)) hp2]
      exact Multiset.cons_le_cons p.2 ih

private def multisetMaxWeight {α : Type u} {k : LogicKind} (s : Multiset (Form α k)) : ℕ :=
  (s.map Form.weight).fold max 0

@[simp] private lemma multisetMaxWeight_cons {α : Type u} {k : LogicKind}
    (φ : Form α k) (s : Multiset (Form α k)) :
    multisetMaxWeight (φ ::ₘ s) = max φ.weight (multisetMaxWeight s) := by simp [multisetMaxWeight]

private lemma multisetMaxWeight_le_iff {α : Type u} {k : LogicKind}
    (s : Multiset (Form α k)) (m : ℕ) : multisetMaxWeight s ≤ m ↔ ∀ φ ∈ s, φ.weight ≤ m := by
  induction s using Multiset.induction with
  | empty => simp [multisetMaxWeight]
  | cons _ _ ih => simp [multisetMaxWeight_cons, max_le_iff, ih]

private lemma multisetMaxWeight_lt_iff {α : Type u} {k : LogicKind}
    (s : Multiset (Form α k)) {m : ℕ} (hm : 0 < m) :
    multisetMaxWeight s < m ↔ ∀ φ ∈ s, φ.weight < m := by
  induction s using Multiset.induction with
  | empty => simp [multisetMaxWeight, hm]
  | cons _ _ ih => simp [multisetMaxWeight_cons, max_lt_iff, ih]

private def seqMaxWeight {α : Type u} {k : LogicKind} (S : Sequent α k) : ℕ :=
  max (multisetMaxWeight S.antecedent) (multisetMaxWeight S.succedent)

private lemma seqMaxWeight_le_iff {α : Type u} {k : LogicKind} (S : Sequent α k) (m : ℕ) :
    seqMaxWeight S ≤ m ↔
      (∀ φ ∈ S.antecedent, φ.weight ≤ m) ∧ (∀ φ ∈ S.succedent, φ.weight ≤ m) := by
  simp [seqMaxWeight, max_le_iff, multisetMaxWeight_le_iff]

private lemma seqMaxWeight_lt_iff {α : Type u} {k : LogicKind}
    (S : Sequent α k) {m : ℕ} (hm : 0 < m) : seqMaxWeight S < m ↔
      (∀ φ ∈ S.antecedent, φ.weight < m) ∧ (∀ φ ∈ S.succedent, φ.weight < m) := by
  simp [seqMaxWeight, max_lt_iff, multisetMaxWeight_lt_iff _ hm]

private lemma weight_le_seqMaxWeight_left {α : Type u} {k : LogicKind}
    {S : Sequent α k} {φ : Form α k} (h : φ ∈ S.antecedent) : φ.weight ≤ seqMaxWeight S :=
  ((seqMaxWeight_le_iff S _).mp le_rfl).1 φ h

private lemma weight_le_seqMaxWeight_right {α : Type u} {k : LogicKind}
    {S : Sequent α k} {φ : Form α k} (h : φ ∈ S.succedent) : φ.weight ≤ seqMaxWeight S :=
  ((seqMaxWeight_le_iff S _).mp le_rfl).2 φ h

private lemma seqMaxWeight_le_of_le {α : Type u} {k : LogicKind}
    {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form α k)} {M : ℕ} (hΓ : Γ₁ ≤ Γ₂) (hΔ : Δ₁ ≤ Δ₂)
    (h : seqMaxWeight ⟨Γ₂, Δ₂⟩ ≤ M) : seqMaxWeight ⟨Γ₁, Δ₁⟩ ≤ M := by
  rw [seqMaxWeight_le_iff] at h ⊢
  exact ⟨fun φ hφ ↦ h.1 φ (Multiset.mem_of_le hΓ hφ),
    fun φ hφ ↦ h.2 φ (Multiset.mem_of_le hΔ hφ)⟩

private lemma seqMaxWeight_add_le {α : Type u} {k : LogicKind}
    {S₁ S₂ : Sequent α k} {M : ℕ} (h₁ : seqMaxWeight S₁ ≤ M) (h₂ : seqMaxWeight S₂ ≤ M) :
    seqMaxWeight (S₁.comp S₂) ≤ M := by
  rw [seqMaxWeight_le_iff] at h₁ h₂ ⊢
  simp only [Sequent.comp_antecedent, Sequent.comp_succedent, Multiset.mem_add]
  exact ⟨fun φ h ↦ h.elim (h₁.1 φ) (h₂.1 φ), fun φ h ↦ h.elim (h₁.2 φ) (h₂.2 φ)⟩

private lemma seqMaxWeight_cons_left_le {α : Type u} {k : LogicKind}
    {χ : Form α k} {Γ Δ : Multiset (Form α k)} {M : ℕ} (hχ : χ.weight ≤ M)
    (hS : seqMaxWeight ⟨Γ, Δ⟩ ≤ M) : seqMaxWeight ⟨χ ::ₘ Γ, Δ⟩ ≤ M := by
  rw [seqMaxWeight_le_iff] at hS ⊢
  exact ⟨fun _ h ↦ by rcases Multiset.mem_cons.mp h with rfl | hm; exacts [hχ, hS.1 _ hm], hS.2⟩

private lemma seqMaxWeight_cons_right_le {α : Type u} {k : LogicKind}
    {χ : Form α k} {Γ Δ : Multiset (Form α k)} {M : ℕ} (hχ : χ.weight ≤ M)
    (hS : seqMaxWeight ⟨Γ, Δ⟩ ≤ M) : seqMaxWeight ⟨Γ, χ ::ₘ Δ⟩ ≤ M := by
  rw [seqMaxWeight_le_iff] at hS ⊢
  exact ⟨hS.1, fun _ h ↦ by rcases Multiset.mem_cons.mp h with rfl | hm; exacts [hχ, hS.2 _ hm]⟩

private lemma seqMaxWeight_lt_singleton {α : Type u} {k : LogicKind}
    {a b : Form α k} {M : ℕ} (ha : a.weight < M) (hb : b.weight < M) :
    seqMaxWeight ⟨{a}, {b}⟩ < M := by
  have hm : 0 < M := by have := Form.one_le_weight a; omega
  rw [seqMaxWeight_lt_iff _ hm]; simp [ha, hb]

private lemma seqMaxWeight_lt_zero_singleton {α : Type u} {k : LogicKind}
    {b : Form α k} {M : ℕ} (hb : b.weight < M) : seqMaxWeight ⟨0, {b}⟩ < M := by
  have hm : 0 < M := by have := Form.one_le_weight b; omega
  rw [seqMaxWeight_lt_iff _ hm]; simp [hb]

end Helpers

namespace SequentProves

/-! ### Admissibility of Cut (`Theorem \ref{thmcutadmll}`) -/

section MixAux

variable {α : Type u}

private lemma filter_ne_eq_self {β : Type u} [DecidableEq β] {s : Multiset β} {φ : β}
    (h : φ ∉ s) : s.filter (· ≠ φ) = s :=
  Multiset.filter_eq_self.mpr fun _ hx heq ↦ h (heq ▸ hx)

private lemma filter_cons_ne_le {β : Type u} [DecidableEq β] (a : β) (s : Multiset β) :
    (a ::ₘ s).filter (· ≠ a) ≤ s := by
  rw [Multiset.filter_cons_of_neg (p := (· ≠ a)) s (by simp)]; exact Multiset.filter_le _ _

private lemma filter_cons_ne_of_ne {β : Type u} [DecidableEq β] {a b : β} (s : Multiset β)
    (h : a ≠ b) : (a ::ₘ s).filter (· ≠ b) = a ::ₘ s.filter (· ≠ b) :=
  Multiset.filter_cons_of_pos (p := (· ≠ b)) s h

private lemma filter_cons_ne_self {β : Type u} [DecidableEq β] (a : β) (s : Multiset β) :
    (a ::ₘ s).filter (· ≠ a) = s.filter (· ≠ a) :=
  Multiset.filter_cons_of_neg (p := (· ≠ a)) s (by simp)

private lemma box_inj : Function.Injective (Form.box : Form α .modal → Form α .modal) :=
  fun _ _ h ↦ Form.box.inj h

private lemma filter_cons_le {β : Type u} [DecidableEq β] (a b : β) (s : Multiset β) :
    (a ::ₘ s).filter (· ≠ b) ≤ a ::ₘ s.filter (· ≠ b) := by
  by_cases h : a ≠ b
  · rw [Multiset.filter_cons_of_pos (p := (· ≠ b)) s h]
  · rw [Multiset.filter_cons_of_neg (p := (· ≠ b)) s h]; exact Multiset.le_cons_self _ _

private lemma filter_cons₂_le {β : Type u} [DecidableEq β] (a b c : β) (s : Multiset β) :
    (a ::ₘ b ::ₘ s).filter (· ≠ c) ≤ a ::ₘ b ::ₘ s.filter (· ≠ c) :=
  le_trans (filter_cons_le a c (b ::ₘ s)) (Multiset.cons_le_cons a (filter_cons_le b c s))

private lemma weaken_left_filter_cons [DecidableEq α] {k : LogicKind} {G : SequentSystem k}
    {a φ : Form α k} {Γ₁ Γ₂ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ₁ + (a ::ₘ Γ₂).filter (· ≠ φ), Δ⟩) :
    SequentProves G ⟨a ::ₘ (Γ₁ + Γ₂.filter (· ≠ φ)), Δ⟩ :=
  weaken_of_le (by rw [← Multiset.add_cons]; exact add_le_add le_rfl (filter_cons_le a φ Γ₂))
    le_rfl h

private lemma weaken_left_filter_cons₂ [DecidableEq α] {k : LogicKind} {G : SequentSystem k}
    {a b φ : Form α k} {Γ₁ Γ₂ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ₁ + (a ::ₘ b ::ₘ Γ₂).filter (· ≠ φ), Δ⟩) :
    SequentProves G ⟨a ::ₘ b ::ₘ (Γ₁ + Γ₂.filter (· ≠ φ)), Δ⟩ :=
  weaken_of_le (by
    rw [← Multiset.add_cons, ← Multiset.add_cons]
    exact add_le_add le_rfl (filter_cons₂_le a b φ Γ₂)) le_rfl h

private lemma weaken_right_filter_cons [DecidableEq α] {k : LogicKind} {G : SequentSystem k}
    {a φ : Form α k} {Γ Δ₁ Δ₂ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, (a ::ₘ Δ₁).filter (· ≠ φ) + Δ₂⟩) :
    SequentProves G ⟨Γ, a ::ₘ (Δ₁.filter (· ≠ φ) + Δ₂)⟩ :=
  weaken_of_le le_rfl
    (by rw [← Multiset.cons_add]; exact add_le_add (filter_cons_le a φ Δ₁) le_rfl) h

private lemma weaken_right_filter_cons₂ [DecidableEq α] {k : LogicKind} {G : SequentSystem k}
    {a b φ : Form α k} {Γ Δ₁ Δ₂ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, (a ::ₘ b ::ₘ Δ₁).filter (· ≠ φ) + Δ₂⟩) :
    SequentProves G ⟨Γ, a ::ₘ b ::ₘ (Δ₁.filter (· ≠ φ) + Δ₂)⟩ :=
  weaken_of_le le_rfl (by
    rw [← Multiset.cons_add, ← Multiset.cons_add]
    exact add_le_add (filter_cons₂_le a b φ Δ₁) le_rfl) h

private lemma smw_unL {k : LogicKind} {a P : Form α k} {Γ Δ : Multiset (Form α k)} {M : ℕ}
    (ha : a.weight ≤ P.weight) (h : seqMaxWeight ⟨P ::ₘ Γ, Δ⟩ ≤ M) :
    seqMaxWeight ⟨a ::ₘ Γ, Δ⟩ ≤ M :=
  seqMaxWeight_cons_left_le (le_trans ha (le_trans (weight_le_seqMaxWeight_left
    (S := ⟨P ::ₘ Γ, Δ⟩) (Multiset.mem_cons_self _ _)) h))
    (seqMaxWeight_le_of_le (Multiset.le_cons_self _ _) le_rfl h)

private lemma smw_binL {k : LogicKind} {a b P : Form α k} {Γ Δ : Multiset (Form α k)} {M : ℕ}
    (ha : a.weight ≤ P.weight) (hb : b.weight ≤ P.weight)
    (h : seqMaxWeight ⟨P ::ₘ Γ, Δ⟩ ≤ M) : seqMaxWeight ⟨a ::ₘ b ::ₘ Γ, Δ⟩ ≤ M :=
  seqMaxWeight_cons_left_le (le_trans ha (le_trans (weight_le_seqMaxWeight_left
    (S := ⟨P ::ₘ Γ, Δ⟩) (Multiset.mem_cons_self _ _)) h)) (smw_unL hb h)

private lemma smw_unR {k : LogicKind} {a P : Form α k} {Γ Δ : Multiset (Form α k)} {M : ℕ}
    (ha : a.weight ≤ P.weight) (h : seqMaxWeight ⟨Γ, P ::ₘ Δ⟩ ≤ M) :
    seqMaxWeight ⟨Γ, a ::ₘ Δ⟩ ≤ M :=
  seqMaxWeight_cons_right_le (le_trans ha (le_trans (weight_le_seqMaxWeight_right
    (S := ⟨Γ, P ::ₘ Δ⟩) (Multiset.mem_cons_self _ _)) h))
    (seqMaxWeight_le_of_le le_rfl (Multiset.le_cons_self _ _) h)

private lemma smw_binR {k : LogicKind} {a b P : Form α k} {Γ Δ : Multiset (Form α k)} {M : ℕ}
    (ha : a.weight ≤ P.weight) (hb : b.weight ≤ P.weight)
    (h : seqMaxWeight ⟨Γ, P ::ₘ Δ⟩ ≤ M) : seqMaxWeight ⟨Γ, a ::ₘ b ::ₘ Δ⟩ ≤ M :=
  seqMaxWeight_cons_right_le (le_trans ha (le_trans (weight_le_seqMaxWeight_right
    (S := ⟨Γ, P ::ₘ Δ⟩) (Multiset.mem_cons_self _ _)) h)) (smw_unR hb h)

private lemma smw_impL_left {k : LogicKind} {A B : Form α k} {Γ Δ : Multiset (Form α k)} {M : ℕ}
    (h : seqMaxWeight ⟨A.imp B ::ₘ Γ, Δ⟩ ≤ M) : seqMaxWeight ⟨Γ, A ::ₘ Δ⟩ ≤ M :=
  seqMaxWeight_cons_right_le (le_trans (Form.weight_lt_imp_left A B).le (le_trans
    (weight_le_seqMaxWeight_left (S := ⟨A.imp B ::ₘ Γ, Δ⟩) (Multiset.mem_cons_self _ _)) h))
    (seqMaxWeight_le_of_le (Multiset.le_cons_self _ _) le_rfl h)

private lemma smw_impR {k : LogicKind} {A B : Form α k} {Γ Δ : Multiset (Form α k)} {M : ℕ}
    (h : seqMaxWeight ⟨Γ, A.imp B ::ₘ Δ⟩ ≤ M) : seqMaxWeight ⟨A ::ₘ Γ, B ::ₘ Δ⟩ ≤ M :=
  seqMaxWeight_cons_left_le (le_trans (Form.weight_lt_imp_left A B).le (le_trans
    (weight_le_seqMaxWeight_right (S := ⟨Γ, A.imp B ::ₘ Δ⟩) (Multiset.mem_cons_self _ _)) h))
    (smw_unR (Form.weight_lt_imp_right A B).le h)

private lemma smw_mix_LR [DecidableEq α] {k : LogicKind} {P : Form α k}
    {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form α k)} {M : ℕ} (hS₁ : seqMaxWeight ⟨Γ₁, P ::ₘ Δ₁⟩ ≤ M)
    (hS₂ : seqMaxWeight ⟨P ::ₘ Γ₂, Δ₂⟩ ≤ M) :
    seqMaxWeight ⟨Γ₁ + Γ₂.filter (· ≠ P), Δ₁.filter (· ≠ P) + Δ₂⟩ ≤ M :=
  seqMaxWeight_le_of_le (add_le_add le_rfl (Multiset.filter_le _ _))
    (add_le_add (Multiset.filter_le _ _) le_rfl) (seqMaxWeight_add_le
      (seqMaxWeight_le_of_le le_rfl (Multiset.le_cons_self _ _) hS₁)
      (seqMaxWeight_le_of_le (Multiset.le_cons_self _ _) le_rfl hS₂))

private lemma contract_add_self {k : LogicKind} {G : SequentSystem k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ + Γ, Δ + Δ⟩) : SequentProves G ⟨Γ, Δ⟩ := by
  have h1 : SequentProves G ⟨Γ + Γ + 0, Δ + Δ + 0⟩ := by simpa using h
  simpa using contractL_add Γ (contractR_add Δ h1)

private lemma contract_add_cons_left {k : LogicKind} {G : SequentSystem k} {φ : Form α k}
    {Γ Δ : Multiset (Form α k)} (h : SequentProves G ⟨Γ + (φ ::ₘ Γ), Δ + Δ⟩) :
    SequentProves G ⟨φ ::ₘ Γ, Δ⟩ := by
  rw [Multiset.add_cons] at h
  have h1 : SequentProves G ⟨Γ + Γ + {φ}, Δ + Δ + 0⟩ := by
    rwa [add_zero, add_comm (Γ + Γ) {φ}, Multiset.singleton_add]
  have h2 := contractL_add Γ (contractR_add Δ h1)
  rwa [add_zero, add_comm Γ {φ}, Multiset.singleton_add] at h2

private lemma contract_add_cons_right {k : LogicKind} {G : SequentSystem k} {φ : Form α k}
    {Γ Δ : Multiset (Form α k)} (h : SequentProves G ⟨Γ + Γ, Δ + (φ ::ₘ Δ)⟩) :
    SequentProves G ⟨Γ, φ ::ₘ Δ⟩ := by
  rw [Multiset.add_cons] at h
  have h1 : SequentProves G ⟨Γ + Γ + 0, Δ + Δ + {φ}⟩ := by
    rwa [add_zero, add_comm (Δ + Δ) {φ}, Multiset.singleton_add]
  have h2 := contractR_add Δ (contractL_add Γ h1)
  rwa [add_zero, add_comm Δ {φ}, Multiset.singleton_add] at h2

private lemma box_right_lt {ψ : Form α .modal} {Γ Δ : Multiset (Form α .modal)} {M : ℕ}
    (h : seqMaxWeight ⟨Γ, ψ.box ::ₘ Δ⟩ ≤ M) : ψ.weight < M :=
  lt_of_lt_of_le (Form.weight_lt_box ψ)
    ((weight_le_seqMaxWeight_right (S := ⟨Γ, ψ.box ::ₘ Δ⟩) (Multiset.mem_cons_self _ _)).trans h)

private lemma cond_left_lt {φ ψ : Form α .conditional} {Γ Δ : Multiset (Form α .conditional)}
    {M : ℕ} (h : seqMaxWeight ⟨Γ, φ.cond ψ ::ₘ Δ⟩ ≤ M) : φ.weight < M :=
  lt_of_lt_of_le (Form.weight_lt_cond_left φ ψ)
    ((weight_le_seqMaxWeight_right (S := ⟨Γ, φ.cond ψ ::ₘ Δ⟩)
      (Multiset.mem_cons_self _ _)).trans h)

private lemma cond_right_lt {φ ψ : Form α .conditional} {Γ Δ : Multiset (Form α .conditional)}
    {M : ℕ} (h : seqMaxWeight ⟨Γ, φ.cond ψ ::ₘ Δ⟩ ≤ M) : ψ.weight < M :=
  lt_of_lt_of_le (Form.weight_lt_cond_right φ ψ)
    ((weight_le_seqMaxWeight_right (S := ⟨Γ, φ.cond ψ ::ₘ Δ⟩)
      (Multiset.mem_cons_self _ _)).trans h)

private def IsRightActive : {k : LogicKind} → {G : SequentSystem k} → {S : Sequent α k} →
    SequentDeriv G S → Form α k → Prop
  | _, _, _, .andR A B _ _ _ _, φ => φ = A.and B
  | _, _, _, .orR A B _ _ _, φ => φ = A.or B
  | _, _, _, .impR A B _ _ _, φ => φ = A.imp B
  | _, _, _, .ruleE _ _ ψ _ _, φ | _, _, _, .ruleM _ _ ψ _, φ | _, _, _, .ruleN _ ψ _, φ
  | _, _, _, .ruleMC _ _ _ ψ _, φ | _, _, _, .ruleEC _ _ _ ψ _ _ _ _, φ
  | _, _, _, .ruleNW _ ψ _ _ _, φ => φ = ψ.box
  | _, _, _, .ruleCE _ φ₀ _ ψ₀ _ _ _ _ _, φ | _, _, _, .ruleCM _ φ₀ _ ψ₀ _ _ _ _, φ
  | _, _, _, .ruleCMC _ _ _ φ₀ ψ₀ _ _ _, φ | _, _, _, .ruleCN _ φ₀ ψ₀ _, φ
  | _, _, _, .ruleCKID _ _ φ₀ ψ₀ _ _ _, φ => φ = φ₀.cond ψ₀
  | _, _, _, .ruleCKCEM _ _ lJ φ₀ ψ₀ _ _ _ _ _, φ
  | _, _, _, .ruleCKCEMID _ _ lJ φ₀ ψ₀ _ _ _ _ _, φ =>
    φ = φ₀.cond ψ₀ ∨ φ ∈ Multiset.ofList (lJ.map fun p ↦ p.1.cond p.2)
  | _, _, _, _, _ => False

private def IsLeftActive : {k : LogicKind} → {G : SequentSystem k} → {S : Sequent α k} →
    SequentDeriv G S → Form α k → Prop
  | _, _, _, .andL A B _ _ _, φ => φ = A.and B
  | _, _, _, .orL A B _ _ _ _, φ => φ = A.or B
  | _, _, _, .impL A B _ _ _ _, φ => φ = A.imp B
  | _, _, _, .ruleE _ ψ _ _ _, φ | _, _, _, .ruleM _ ψ _ _, φ => φ = ψ.box
  | _, _, _, .ruleMC _ l _ _ _, φ | _, _, _, .ruleEC _ l _ _ _ _ _ _, φ =>
    φ ∈ Multiset.ofList (l.map Form.box)
  | _, _, _, .ruleCE _ _ φ₁ _ ψ₁ _ _ _ _, φ | _, _, _, .ruleCM _ _ φ₁ _ ψ₁ _ _ _, φ =>
    φ = φ₁.cond ψ₁
  | _, _, _, .ruleCMC _ l _ _ _ _ _ _, φ | _, _, _, .ruleCKID _ l _ _ _ _ _, φ
  | _, _, _, .ruleCKCEM _ l _ _ _ _ _ _ _ _, φ
  | _, _, _, .ruleCKCEMID _ l _ _ _ _ _ _ _ _, φ =>
    φ ∈ Multiset.ofList (l.map fun p ↦ p.1.cond p.2)
  | _, _, _, _, _ => False

private lemma mix_step_left [DecidableEq α] {k : LogicKind} {G : SequentSystem k} {M w h : ℕ}
    (ihH : ∀ h' < h, ∀ {S₁ S₂ : Sequent α k} (d₁ : SequentDeriv G S₁) (d₂ : SequentDeriv G S₂)
      {φ : Form α k}, seqMaxWeight S₁ ≤ M → seqMaxWeight S₂ ≤ M → φ.weight ≤ w →
      d₁.height + d₂.height ≤ h' →
      SequentProves G ⟨S₁.antecedent + S₂.antecedent.filter (· ≠ φ),
        S₁.succedent.filter (· ≠ φ) + S₂.succedent⟩)
    {S₁ S₂ : Sequent α k} (d₁ : SequentDeriv G S₁) (d₂ : SequentDeriv G S₂) {φ : Form α k}
    (hS₁ : seqMaxWeight S₁ ≤ M) (hS₂ : seqMaxWeight S₂ ≤ M) (hφ : φ.weight ≤ w)
    (hh : d₁.height + d₂.height ≤ h) (hna : ¬ IsRightActive d₁ φ) :
    SequentProves G ⟨S₁.antecedent + S₂.antecedent.filter (· ≠ φ),
      S₁.succedent.filter (· ≠ φ) + S₂.succedent⟩ := by
  have hp₁ : SequentProves G S₁ := ⟨d₁⟩
  cases d₁ with
  | ax a Γ₁ Δ₁ =>
    dsimp only
    by_cases heq : Form.atom a = φ
    · subst heq
      by_cases hm : Form.atom a ∈ S₂.antecedent
      · have hle : Form.atom a ::ₘ S₂.antecedent.filter (· ≠ .atom a) ≤
            Form.atom a ::ₘ Γ₁ + S₂.antecedent.filter (· ≠ .atom a) := by
          rw [Multiset.cons_add]; exact Multiset.cons_le_cons _ (Multiset.le_add_left _ _)
        exact weaken_of_le hle (Multiset.le_add_left _ _) (contractL_filter (.atom a) hm ⟨d₂⟩)
      · have hf : S₂.antecedent.filter (· ≠ .atom a) = S₂.antecedent :=
          Multiset.filter_eq_self.mpr fun _ hx h ↦ hm (h ▸ hx)
        exact weaken_of_le (by rw [hf]; exact Multiset.le_add_left _ _)
          (Multiset.le_add_left _ _) ⟨d₂⟩
    · rw [Multiset.filter_cons_of_pos (p := (· ≠ φ)) _ heq, Multiset.cons_add, Multiset.cons_add]
      exact ax a _ _
  | botL Γ₁ Δ₁ => dsimp only; rw [Multiset.cons_add]; exact botL _ _
  | andL A B Γ₁ Δ₁ d₁' =>
    dsimp only; rw [Multiset.cons_add]; refine andL ?_
    simpa [Multiset.cons_add] using ihH _ (by have : (1 + d₁'.height) + d₂.height ≤ h := hh; omega)
      d₁' d₂ (smw_binL (Form.weight_lt_and_left A B).le (Form.weight_lt_and_right A B).le hS₁)
      hS₂ hφ le_rfl
  | andR A B Γ₁ Δ₁ d₁A d₁B =>
    have hne : A.and B ≠ φ := fun h ↦ hna h.symm
    have hht : d₁A.height + d₂.height < h ∧ d₁B.height + d₂.height < h := by
      have : (1 + max d₁A.height d₁B.height) + d₂.height ≤ h := hh; omega
    dsimp only; rw [Multiset.filter_cons_of_pos (p := (· ≠ φ)) _ hne, Multiset.cons_add]
    exact andR
      (weaken_right_filter_cons (ihH _ hht.1 d₁A d₂
        (smw_unR (Form.weight_lt_and_left A B).le hS₁) hS₂ hφ le_rfl))
      (weaken_right_filter_cons (ihH _ hht.2 d₁B d₂
        (smw_unR (Form.weight_lt_and_right A B).le hS₁) hS₂ hφ le_rfl))
  | orL A B Γ₁ Δ₁ d₁A d₁B =>
    have hht : d₁A.height + d₂.height < h ∧ d₁B.height + d₂.height < h := by
      have : (1 + max d₁A.height d₁B.height) + d₂.height ≤ h := hh; omega
    dsimp only; rw [Multiset.cons_add]
    have h1 := ihH _ hht.1 d₁A d₂ (smw_unL (Form.weight_lt_or_left A B).le hS₁) hS₂ hφ le_rfl
    have h2 := ihH _ hht.2 d₁B d₂ (smw_unL (Form.weight_lt_or_right A B).le hS₁) hS₂ hφ le_rfl
    exact orL (by simpa [Multiset.cons_add] using h1) (by simpa [Multiset.cons_add] using h2)
  | orR A B Γ₁ Δ₁ d₁' =>
    have hne : A.or B ≠ φ := fun h ↦ hna h.symm
    dsimp only; rw [Multiset.filter_cons_of_pos (p := (· ≠ φ)) _ hne, Multiset.cons_add]
    exact orR (weaken_right_filter_cons₂ (ihH _
      (by have : (1 + d₁'.height) + d₂.height ≤ h := hh; omega) d₁' d₂
      (smw_binR (Form.weight_lt_or_left A B).le (Form.weight_lt_or_right A B).le hS₁)
      hS₂ hφ le_rfl))
  | impL A B Γ₁ Δ₁ d₁A d₁B =>
    have hht : d₁A.height + d₂.height < h ∧ d₁B.height + d₂.height < h := by
      have : (1 + max d₁A.height d₁B.height) + d₂.height ≤ h := hh; omega
    dsimp only; rw [Multiset.cons_add]
    have h1 := ihH _ hht.1 d₁A d₂ (smw_impL_left hS₁) hS₂ hφ le_rfl
    have h2 := ihH _ hht.2 d₁B d₂ (smw_unL (Form.weight_lt_imp_right A B).le hS₁) hS₂ hφ le_rfl
    exact impL (weaken_right_filter_cons h1) (by simpa [Multiset.cons_add] using h2)
  | impR A B Γ₁ Δ₁ d₁' =>
    have hne : A.imp B ≠ φ := fun h ↦ hna h.symm
    dsimp only; rw [Multiset.filter_cons_of_pos (p := (· ≠ φ)) _ hne, Multiset.cons_add]
    have h1 := ihH _ (by have : (1 + d₁'.height) + d₂.height ≤ h := hh; omega) d₁' d₂
      (smw_impR hS₁) hS₂ hφ le_rfl
    exact impR (weaken_right_filter_cons (by simpa [Multiset.cons_add] using h1))
  | weakL hG A Γ₁ Δ₁ d₁' =>
    dsimp only; rw [Multiset.cons_add]
    exact weakL hG A (ihH _ (by have : (1 + d₁'.height) + d₂.height ≤ h := hh; omega) d₁' d₂
      (seqMaxWeight_le_of_le (Multiset.le_cons_self _ _) le_rfl hS₁) hS₂ hφ le_rfl)
  | weakR hG A Γ₁ Δ₁ d₁' =>
    dsimp only
    exact weaken_of_le le_rfl
      (add_le_add (Multiset.filter_le_filter _ (Multiset.le_cons_self _ _)) le_rfl)
      (ihH _ (by have : (1 + d₁'.height) + d₂.height ≤ h := hh; omega) d₁' d₂
        (seqMaxWeight_le_of_le le_rfl (Multiset.le_cons_self _ _) hS₁) hS₂ hφ le_rfl)
  | ruleEC hEC l hl ψ Γ₀ Δ₀ p qs =>
    have hne : ψ.box ≠ φ := fun h ↦ hna h.symm
    dsimp only
    rw [Multiset.filter_cons_of_pos (p := (· ≠ φ)) _ hne, add_right_comm, Multiset.cons_add]
    exact ruleEC hEC l hl (Γ₀ + S₂.antecedent.filter (· ≠ φ)) (Δ₀.filter (· ≠ φ) + S₂.succedent)
      ⟨p⟩ fun x hx ↦ ⟨qs x hx⟩
  | ruleNW hNW ψ Γ₀ Δ₀ p =>
    have hne : ψ.box ≠ φ := fun h ↦ hna h.symm
    dsimp only; rw [Multiset.filter_cons_of_pos (p := (· ≠ φ)) _ hne, Multiset.cons_add]
    exact ruleNW hNW (Γ₀ + S₂.antecedent.filter (· ≠ φ)) (Δ₀.filter (· ≠ φ) + S₂.succedent) ⟨p⟩
  | ruleE _ _ _ _ _ | ruleM _ _ _ _ | ruleN _ _ _ | ruleMC _ _ _ _ _
  | ruleCE _ _ _ _ _ _ _ _ _ | ruleCM _ _ _ _ _ _ _ _ | ruleCMC _ _ _ _ _ _ _ _
  | ruleCN _ _ _ _ | ruleCKID _ _ _ _ _ _ _
  | ruleCKCEM _ _ _ _ _ _ _ _ _ _ | ruleCKCEMID _ _ _ _ _ _ _ _ _ _ =>
    dsimp only
    refine weaken_of_le (Multiset.le_add_right _ _) ?_ hp₁
    rw [filter_ne_eq_self fun hm ↦ hna (by
      simp only [IsRightActive]
      first | exact Multiset.mem_singleton.mp hm | exact Multiset.mem_cons.mp hm)]
    exact Multiset.le_add_right _ _

private lemma mix_step_right [DecidableEq α] {k : LogicKind} {G : SequentSystem k} {M w h : ℕ}
    (ihH : ∀ h' < h, ∀ {S₁ S₂ : Sequent α k} (d₁ : SequentDeriv G S₁) (d₂ : SequentDeriv G S₂)
      {φ : Form α k}, seqMaxWeight S₁ ≤ M → seqMaxWeight S₂ ≤ M → φ.weight ≤ w →
      d₁.height + d₂.height ≤ h' →
      SequentProves G ⟨S₁.antecedent + S₂.antecedent.filter (· ≠ φ),
        S₁.succedent.filter (· ≠ φ) + S₂.succedent⟩)
    {S₁ S₂ : Sequent α k} (d₁ : SequentDeriv G S₁) (d₂ : SequentDeriv G S₂) {φ : Form α k}
    (hS₁ : seqMaxWeight S₁ ≤ M) (hS₂ : seqMaxWeight S₂ ≤ M) (hφ : φ.weight ≤ w)
    (hh : d₁.height + d₂.height ≤ h) (hna : ¬ IsLeftActive d₂ φ) :
    SequentProves G ⟨S₁.antecedent + S₂.antecedent.filter (· ≠ φ),
      S₁.succedent.filter (· ≠ φ) + S₂.succedent⟩ := by
  have hp₂ : SequentProves G S₂ := ⟨d₂⟩
  cases d₂ with
  | ax a Γ₂ Δ₂ =>
    dsimp only
    by_cases heq : Form.atom a = φ
    · subst heq
      by_cases hm : Form.atom a ∈ S₁.succedent
      · have hle : Form.atom a ::ₘ S₁.succedent.filter (· ≠ .atom a) ≤
            S₁.succedent.filter (· ≠ .atom a) + (Form.atom a ::ₘ Δ₂) := by
          rw [Multiset.add_cons]; exact Multiset.cons_le_cons _ (Multiset.le_add_right _ _)
        exact weaken_of_le (Multiset.le_add_right _ _) hle (contractR_filter (.atom a) hm ⟨d₁⟩)
      · have hf : S₁.succedent.filter (· ≠ .atom a) = S₁.succedent :=
          Multiset.filter_eq_self.mpr fun _ hx h ↦ hm (h ▸ hx)
        exact weaken_of_le (Multiset.le_add_right _ _)
          (by rw [hf]; exact Multiset.le_add_right _ _) ⟨d₁⟩
    · rw [Multiset.filter_cons_of_pos (p := (· ≠ φ)) _ heq, Multiset.add_cons, Multiset.add_cons]
      exact ax a _ _
  | botL Γ₂ Δ₂ =>
    dsimp only
    by_cases heq : (Form.bot : Form α k) = φ
    · subst heq
      exact weaken_of_le (Multiset.le_add_right _ _) (Multiset.le_add_right _ _)
        (bot_elim_filter ⟨d₁⟩)
    · rw [Multiset.filter_cons_of_pos (p := (· ≠ φ)) _ heq, Multiset.add_cons]; exact botL _ _
  | andL A B Γ₂ Δ₂ d₂' =>
    have hne : A.and B ≠ φ := fun h ↦ hna h.symm
    dsimp only; rw [Multiset.filter_cons_of_pos (p := (· ≠ φ)) _ hne, Multiset.add_cons]
    exact andL (weaken_left_filter_cons₂ (ihH _
      (by have : d₁.height + (1 + d₂'.height) ≤ h := hh; omega) d₁ d₂' hS₁
      (smw_binL (Form.weight_lt_and_left A B).le (Form.weight_lt_and_right A B).le hS₂)
      hφ le_rfl))
  | andR A B Γ₂ Δ₂ d₂A d₂B =>
    have hht : d₁.height + d₂A.height < h ∧ d₁.height + d₂B.height < h := by
      have : d₁.height + (1 + max d₂A.height d₂B.height) ≤ h := hh; omega
    dsimp only; rw [Multiset.add_cons]
    have h1 := ihH _ hht.1 d₁ d₂A hS₁ (smw_unR (Form.weight_lt_and_left A B).le hS₂) hφ le_rfl
    have h2 := ihH _ hht.2 d₁ d₂B hS₁ (smw_unR (Form.weight_lt_and_right A B).le hS₂) hφ le_rfl
    exact andR (by simpa [Multiset.add_cons] using h1) (by simpa [Multiset.add_cons] using h2)
  | orL A B Γ₂ Δ₂ d₂A d₂B =>
    have hne : A.or B ≠ φ := fun h ↦ hna h.symm
    have hht : d₁.height + d₂A.height < h ∧ d₁.height + d₂B.height < h := by
      have : d₁.height + (1 + max d₂A.height d₂B.height) ≤ h := hh; omega
    dsimp only; rw [Multiset.filter_cons_of_pos (p := (· ≠ φ)) _ hne, Multiset.add_cons]
    exact orL
      (weaken_left_filter_cons (ihH _ hht.1 d₁ d₂A hS₁
        (smw_unL (Form.weight_lt_or_left A B).le hS₂) hφ le_rfl))
      (weaken_left_filter_cons (ihH _ hht.2 d₁ d₂B hS₁
        (smw_unL (Form.weight_lt_or_right A B).le hS₂) hφ le_rfl))
  | orR A B Γ₂ Δ₂ d₂' =>
    dsimp only; rw [Multiset.add_cons]; refine orR ?_
    simpa [Multiset.add_cons] using ihH _
      (by have : d₁.height + (1 + d₂'.height) ≤ h := hh; omega) d₁ d₂' hS₁
      (smw_binR (Form.weight_lt_or_left A B).le (Form.weight_lt_or_right A B).le hS₂) hφ le_rfl
  | impL A B Γ₂ Δ₂ d₂A d₂B =>
    have hne : A.imp B ≠ φ := fun h ↦ hna h.symm
    have hht : d₁.height + d₂A.height < h ∧ d₁.height + d₂B.height < h := by
      have : d₁.height + (1 + max d₂A.height d₂B.height) ≤ h := hh; omega
    dsimp only; rw [Multiset.filter_cons_of_pos (p := (· ≠ φ)) _ hne, Multiset.add_cons]
    have h1 := ihH _ hht.1 d₁ d₂A hS₁ (smw_impL_left hS₂) hφ le_rfl
    have h2 := ihH _ hht.2 d₁ d₂B hS₁ (smw_unL (Form.weight_lt_imp_right A B).le hS₂) hφ le_rfl
    exact impL (by simpa [Multiset.add_cons] using h1) (weaken_left_filter_cons h2)
  | impR A B Γ₂ Δ₂ d₂' =>
    dsimp only; rw [Multiset.add_cons]; refine impR (weaken_left_filter_cons ?_)
    simpa [Multiset.add_cons] using ihH _
      (by have : d₁.height + (1 + d₂'.height) ≤ h := hh; omega) d₁ d₂' hS₁
      (smw_impR hS₂) hφ le_rfl
  | weakL hG A Γ₂ Δ₂ d₂' =>
    dsimp only
    exact weaken_of_le
      (add_le_add le_rfl (Multiset.filter_le_filter _ (Multiset.le_cons_self _ _))) le_rfl
      (ihH _ (by have : d₁.height + (1 + d₂'.height) ≤ h := hh; omega) d₁ d₂' hS₁
        (seqMaxWeight_le_of_le (Multiset.le_cons_self _ _) le_rfl hS₂) hφ le_rfl)
  | weakR hG A Γ₂ Δ₂ d₂' =>
    dsimp only; rw [Multiset.add_cons]
    exact weakR hG A (ihH _ (by have : d₁.height + (1 + d₂'.height) ≤ h := hh; omega) d₁ d₂' hS₁
      (seqMaxWeight_le_of_le le_rfl (Multiset.le_cons_self _ _) hS₂) hφ le_rfl)
  | ruleEC hEC l hl ψ Γ₀ Δ₀ p qs =>
    have hf : (Multiset.ofList (l.map Form.box)).filter (· ≠ φ) =
        Multiset.ofList (l.map Form.box) :=
      Multiset.filter_eq_self.mpr fun _ hm h ↦ hna (h ▸ hm)
    dsimp only; rw [Multiset.filter_add, hf, ← add_assoc, Multiset.add_cons]
    exact ruleEC hEC l hl (S₁.antecedent + Γ₀.filter (· ≠ φ)) (S₁.succedent.filter (· ≠ φ) + Δ₀)
      ⟨p⟩ fun x hx ↦ ⟨qs x hx⟩
  | ruleNW hNW ψ Γ₀ Δ₀ p =>
    dsimp only; rw [Multiset.add_cons]
    exact ruleNW hNW (S₁.antecedent + Γ₀.filter (· ≠ φ)) (S₁.succedent.filter (· ≠ φ) + Δ₀) ⟨p⟩
  | ruleE _ _ _ _ _ | ruleM _ _ _ _ | ruleN _ _ _ | ruleMC _ _ _ _ _
  | ruleCE _ _ _ _ _ _ _ _ _ | ruleCM _ _ _ _ _ _ _ _ | ruleCMC _ _ _ _ _ _ _ _
  | ruleCN _ _ _ _ | ruleCKID _ _ _ _ _ _ _
  | ruleCKCEM _ _ _ _ _ _ _ _ _ _ | ruleCKCEMID _ _ _ _ _ _ _ _ _ _ =>
    dsimp only
    refine weaken_of_le ?_ (Multiset.le_add_left _ _) hp₂
    rw [filter_ne_eq_self fun hm ↦ hna (by
      simp only [IsLeftActive]
      first | exact Multiset.mem_singleton.mp hm | exact hm | simp at hm)]
    exact Multiset.le_add_left _ _

private lemma box_list_weights_le {l : List (Form α .modal)} {Δ : Multiset (Form α .modal)}
    {M : ℕ} (h : seqMaxWeight ⟨Multiset.ofList (l.map Form.box), Δ⟩ ≤ M) :
    ∀ x ∈ l, x.box.weight ≤ M :=
  fun x hx ↦ ((seqMaxWeight_le_iff _ _).mp h).1 x.box (by simp [hx])

private lemma seqMaxWeight_lt_modal_list {l : List (Form α .modal)} {B : Form α .modal} {M : ℕ}
    (hB : B.weight < M) (hl : ∀ x ∈ l, x.box.weight ≤ M) :
    seqMaxWeight ⟨Multiset.ofList l, {B}⟩ < M := by
  have hm : 0 < M := by have := Form.one_le_weight B; omega
  rw [seqMaxWeight_lt_iff _ hm]
  exact ⟨fun x hx ↦ lt_of_lt_of_le (Form.weight_lt_box x) (hl x (Multiset.mem_coe.mp hx)),
    by simpa using hB⟩

private lemma mix_modal_principal [DecidableEq α] {G : SequentSystem .modal} {M : ℕ}
    (cutM : ∀ {ψ : Form α .modal} {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form α .modal)},
      seqMaxWeight ⟨Γ₁, ψ ::ₘ Δ₁⟩ < M → seqMaxWeight ⟨ψ ::ₘ Γ₂, Δ₂⟩ < M →
      SequentProves G ⟨Γ₁, ψ ::ₘ Δ₁⟩ → SequentProves G ⟨ψ ::ₘ Γ₂, Δ₂⟩ →
      SequentProves G ⟨Γ₁ + Γ₂, Δ₁ + Δ₂⟩)
    (mixM : ∀ {T₁ T₂ : Sequent α .modal} (ψ : Form α .modal),
      seqMaxWeight T₁ < M → seqMaxWeight T₂ < M → SequentProves G T₁ → SequentProves G T₂ →
      SequentProves G ⟨T₁.antecedent + T₂.antecedent.filter (· ≠ ψ),
        T₁.succedent.filter (· ≠ ψ) + T₂.succedent⟩)
    {S₁ S₂ : Sequent α .modal} (d₁ : SequentDeriv G S₁) (d₂ : SequentDeriv G S₂)
    {C : Form α .modal} (hS₁ : seqMaxWeight S₁ ≤ M) (hS₂ : seqMaxWeight S₂ ≤ M)
    (ha₁ : IsRightActive d₁ C.box) (ha₂ : IsLeftActive d₂ C.box) :
    SequentProves G ⟨S₁.antecedent + S₂.antecedent.filter (· ≠ C.box),
      S₁.succedent.filter (· ≠ C.box) + S₂.succedent⟩ := by
  have cutM₁ : ∀ {a ψ b : Form α .modal}, a.weight < M → ψ.weight < M → b.weight < M →
      SequentProves G ⟨{a}, {ψ}⟩ → SequentProves G ⟨{ψ}, {b}⟩ → SequentProves G ⟨{a}, {b}⟩ :=
    fun ha hψ hb p₁ p₂ ↦ by
      simpa using cutM (seqMaxWeight_lt_singleton ha hψ) (seqMaxWeight_lt_singleton hψ hb) p₁ p₂
  cases d₁ with
  | ruleE hE₁ A₁ B₁ p₁ q₁ =>
    obtain rfl := Form.box.inj ha₁
    have hA₁w : A₁.weight < M := lt_of_lt_of_le (Form.weight_lt_box A₁)
      ((weight_le_seqMaxWeight_left (S := ⟨{A₁.box}, {C.box}⟩) (by simp)).trans hS₁)
    have hCw := box_right_lt hS₁
    cases d₂ with
    | ruleE _ A₂ B₂ p₂ q₂ =>
      obtain rfl := Form.box.inj ha₂; have hB₂w := box_right_lt hS₂
      simpa [Multiset.filter_singleton] using
        ruleE hE₁ (cutM₁ hA₁w hCw hB₂w ⟨p₁⟩ ⟨p₂⟩) (cutM₁ hB₂w hCw hA₁w ⟨q₂⟩ ⟨q₁⟩)
    | ruleM h₂ _ _ _ | ruleMC h₂ _ _ _ _ | ruleEC h₂ _ _ _ _ _ _ _ =>
      exact False.elim (by
        cases G <;> first | exact Bool.false_ne_true hE₁ | exact Bool.false_ne_true h₂)
    | _ => simp [IsLeftActive] at ha₂
  | ruleM hM₁ A₁ B₁ p₁ =>
    obtain rfl := Form.box.inj ha₁
    have hA₁w : A₁.weight < M := lt_of_lt_of_le (Form.weight_lt_box A₁)
      ((weight_le_seqMaxWeight_left (S := ⟨{A₁.box}, {C.box}⟩) (by simp)).trans hS₁)
    have hCw := box_right_lt hS₁
    cases d₂ with
    | ruleM _ A₂ B₂ p₂ =>
      obtain rfl := Form.box.inj ha₂; have hB₂w := box_right_lt hS₂
      simpa [Multiset.filter_singleton] using ruleM hM₁ (cutM₁ hA₁w hCw hB₂w ⟨p₁⟩ ⟨p₂⟩)
    | ruleE h₂ _ _ _ _ | ruleMC h₂ _ _ _ _ | ruleEC h₂ _ _ _ _ _ _ _ =>
      exact False.elim (by
        cases G <;> first | exact Bool.false_ne_true hM₁ | exact Bool.false_ne_true h₂)
    | _ => simp [IsLeftActive] at ha₂
  | ruleN hN₁ B₁ p₁ =>
    obtain rfl := Form.box.inj ha₁; have hCw := box_right_lt hS₁
    cases d₂ with
    | ruleE _ A₂ B₂ p₂ _ | ruleM _ A₂ B₂ p₂ =>
      obtain rfl := Form.box.inj ha₂; have hB₂w := box_right_lt hS₂
      have hc : SequentProves G ⟨0, {B₂}⟩ := by
        simpa using cutM (seqMaxWeight_lt_zero_singleton hCw)
          (seqMaxWeight_lt_singleton hCw hB₂w) ⟨p₁⟩ ⟨p₂⟩
      simpa [Multiset.filter_singleton] using ruleN hN₁ hc
    | ruleMC hMC₂ l₂ _ B₂ p₂ =>
      have hm : SequentProves G ⟨Multiset.ofList (l₂.filter (· ≠ C)), {B₂}⟩ := by
        simpa [Multiset.filter_coe, Multiset.filter_singleton] using mixM C
          (seqMaxWeight_lt_zero_singleton hCw)
          (seqMaxWeight_lt_modal_list (box_right_lt hS₂) (box_list_weights_le hS₂)) ⟨p₁⟩ ⟨p₂⟩
      dsimp only
      rw [zero_add, multiset_filter_map_inj box_inj C l₂,
        show ({C.box} : Multiset _).filter (· ≠ C.box) = 0 by simp [Multiset.filter_singleton],
        zero_add]
      by_cases hl₂' : l₂.filter (· ≠ C) = []
      · have hm0 : SequentProves G ⟨0, {B₂}⟩ := by rw [hl₂'] at hm; simpa using hm
        rw [hl₂']; simpa using ruleN hN₁ hm0
      · exact ruleMC hMC₂ (l₂.filter (· ≠ C)) hl₂' hm
    | ruleEC h₂ _ _ _ _ _ _ _ =>
      exact False.elim (by
        cases G <;> first | exact Bool.false_ne_true hN₁ | exact Bool.false_ne_true h₂)
    | _ => simp [IsLeftActive] at ha₂
  | ruleMC hMC₁ l₁ hl₁ B₁ p₁ =>
    obtain rfl := Form.box.inj ha₁; have hCw := box_right_lt hS₁
    cases d₂ with
    | ruleMC _ l₂ _ B₂ p₂ =>
      have hm : SequentProves G ⟨Multiset.ofList (l₁ ++ l₂.filter (· ≠ C)), {B₂}⟩ := by
        simpa [Multiset.filter_coe, Multiset.filter_singleton, Multiset.coe_add] using mixM C
          (seqMaxWeight_lt_modal_list hCw (box_list_weights_le hS₁))
          (seqMaxWeight_lt_modal_list (box_right_lt hS₂) (box_list_weights_le hS₂)) ⟨p₁⟩ ⟨p₂⟩
      dsimp only
      rw [multiset_filter_map_inj box_inj C l₂, Multiset.coe_add, ← List.map_append,
        show ({C.box} : Multiset _).filter (· ≠ C.box) = 0 by simp [Multiset.filter_singleton],
        zero_add]
      exact ruleMC hMC₁ (l₁ ++ l₂.filter (· ≠ C)) (List.append_ne_nil_of_left_ne_nil hl₁ _) hm
    | ruleE h₂ _ _ _ _ | ruleM h₂ _ _ _ | ruleEC h₂ _ _ _ _ _ _ _ =>
      exact False.elim (by
        cases G <;> first | exact Bool.false_ne_true hMC₁ | exact Bool.false_ne_true h₂)
    | _ => simp [IsLeftActive] at ha₂
  | ruleEC hEC₁ l₁ hl₁ B₁ Γ₁ Δ₁ p₁ qs₁ =>
    obtain rfl := Form.box.inj ha₁; have hCw := box_right_lt hS₁
    cases d₂ with
    | ruleEC _ l₂ _ B₂ Γ₂ Δ₂ p₂ qs₂ =>
      have hB₂w := box_right_lt hS₂
      have hw₁ := box_list_weights_le (seqMaxWeight_le_of_le (Multiset.le_add_left _ _) le_rfl hS₁)
      have hw₂ := box_list_weights_le (seqMaxWeight_le_of_le (Multiset.le_add_left _ _) le_rfl hS₂)
      have hCmem : C ∈ l₂ := by
        rw [IsLeftActive, Multiset.mem_coe, List.mem_map] at ha₂
        obtain ⟨x, hx, hxc⟩ := ha₂; exact Form.box.inj hxc ▸ hx
      have hm : SequentProves G ⟨Multiset.ofList (l₁ ++ l₂.filter (· ≠ C)), {B₂}⟩ := by
        simpa [Multiset.filter_coe, Multiset.filter_singleton, Multiset.coe_add] using mixM C
          (seqMaxWeight_lt_modal_list hCw hw₁) (seqMaxWeight_lt_modal_list hB₂w hw₂) ⟨p₁⟩ ⟨p₂⟩
      dsimp only
      rw [Multiset.filter_add, multiset_filter_map_inj box_inj C l₂,
        Multiset.filter_cons_of_neg Δ₁ (by simp), add_assoc, add_left_comm (Multiset.ofList _),
        ← add_assoc, Multiset.coe_add, ← List.map_append, Multiset.add_cons]
      refine ruleEC hEC₁ (l₁ ++ l₂.filter (· ≠ C)) (List.append_ne_nil_of_left_ne_nil hl₁ _)
        (Γ₁ + Γ₂.filter (· ≠ C.box)) (Δ₁.filter (· ≠ C.box) + Δ₂) hm fun x hx ↦ ?_
      rcases List.mem_append.mp hx with hx₁ | hx₂
      · exact cutM₁ hB₂w hCw (lt_of_lt_of_le (Form.weight_lt_box x) (hw₁ x hx₁))
          ⟨qs₂ C hCmem⟩ ⟨qs₁ x hx₁⟩
      · exact ⟨qs₂ x (List.mem_of_mem_filter hx₂)⟩
    | ruleE h₂ _ _ _ _ | ruleM h₂ _ _ _ | ruleMC h₂ _ _ _ _ =>
      exact False.elim (by
        cases G <;> first | exact Bool.false_ne_true hEC₁ | exact Bool.false_ne_true h₂)
    | _ => simp [IsLeftActive] at ha₂
  | ruleNW hNW₁ B₁ Γ₁ Δ₁ p₁ =>
    obtain rfl := Form.box.inj ha₁; have hCw := box_right_lt hS₁
    cases d₂ with
    | ruleEC hEC₂ l₂ _ B₂ Γ₂ Δ₂ p₂ qs₂ =>
      have hw₂ := box_list_weights_le (seqMaxWeight_le_of_le (Multiset.le_add_left _ _) le_rfl hS₂)
      have hm : SequentProves G ⟨Multiset.ofList (l₂.filter (· ≠ C)), {B₂}⟩ := by
        simpa [Multiset.filter_coe, Multiset.filter_singleton] using mixM C
          (seqMaxWeight_lt_zero_singleton hCw)
          (seqMaxWeight_lt_modal_list (box_right_lt hS₂) hw₂) ⟨p₁⟩ ⟨p₂⟩
      dsimp only
      rw [Multiset.filter_add, multiset_filter_map_inj box_inj C l₂,
        Multiset.filter_cons_of_neg Δ₁ (by simp), Multiset.add_cons]
      by_cases hl₂' : l₂.filter (· ≠ C) = []
      · have hm0 : SequentProves G ⟨0, {B₂}⟩ := by rw [hl₂'] at hm; simpa using hm
        rw [hl₂', List.map_nil, Multiset.coe_nil, add_zero]
        exact ruleNW hNW₁ (Γ₁ + Γ₂.filter (· ≠ C.box)) (Δ₁.filter (· ≠ C.box) + Δ₂) hm0
      · rw [← add_assoc]
        exact ruleEC hEC₂ (l₂.filter (· ≠ C)) hl₂' (Γ₁ + Γ₂.filter (· ≠ C.box))
          (Δ₁.filter (· ≠ C.box) + Δ₂) hm fun x hx ↦ ⟨qs₂ x (List.mem_of_mem_filter hx)⟩
    | ruleE h₂ _ _ _ _ | ruleM h₂ _ _ _ | ruleMC h₂ _ _ _ _ =>
      exact False.elim (by
        cases G <;> first | exact Bool.false_ne_true hNW₁ | exact Bool.false_ne_true h₂)
    | _ => simp [IsLeftActive] at ha₂
  | _ => simp [IsRightActive] at ha₁

private lemma cond_inj :
    Function.Injective (fun p : Form α .conditional × Form α .conditional ↦ p.1.cond p.2) :=
  fun _ _ h ↦ Prod.ext (Form.cond.inj h).1 (Form.cond.inj h).2

private lemma mem_cond_list {l : List (Form α .conditional × Form α .conditional)}
    {C D : Form α .conditional}
    (h : C.cond D ∈ Multiset.ofList (l.map fun p ↦ p.1.cond p.2)) : (C, D) ∈ l := by
  rw [Multiset.mem_coe, List.mem_map] at h
  obtain ⟨⟨x₁, x₂⟩, hp, hpe⟩ := h; obtain ⟨rfl, rfl⟩ := Form.cond.inj hpe; exact hp

private lemma cond_list_weights_le {l : List (Form α .conditional × Form α .conditional)}
    {Δ : Multiset (Form α .conditional)} {M : ℕ}
    (h : seqMaxWeight ⟨Multiset.ofList (l.map fun p ↦ p.1.cond p.2), Δ⟩ ≤ M) :
    ∀ p ∈ l, (p.1.cond p.2).weight ≤ M :=
  fun p hp ↦ ((seqMaxWeight_le_iff _ _).mp h).1 (p.1.cond p.2) (by simp [hp])

private lemma cond_list_weights_right_le {l : List (Form α .conditional × Form α .conditional)}
    {Γ : Multiset (Form α .conditional)} {ψ : Form α .conditional} {M : ℕ}
    (h : seqMaxWeight ⟨Γ, ψ ::ₘ Multiset.ofList (l.map fun p ↦ p.1.cond p.2)⟩ ≤ M) :
    ∀ p ∈ l, (p.1.cond p.2).weight ≤ M :=
  fun p hp ↦ ((seqMaxWeight_le_iff _ _).mp h).2 (p.1.cond p.2) (by simp [hp])

private lemma seqMaxWeight_lt_cond_list
    {lI lJ : List (Form α .conditional × Form α .conditional)}
    {Γ₀ Δ₀ : Multiset (Form α .conditional)} {M : ℕ} (hM : 0 < M)
    (hΓ₀ : ∀ x ∈ Γ₀, x.weight < M) (hΔ₀ : ∀ x ∈ Δ₀, x.weight < M)
    (hlI : ∀ p ∈ lI, (p.1.cond p.2).weight ≤ M) (hlJ : ∀ p ∈ lJ, (p.1.cond p.2).weight ≤ M) :
    seqMaxWeight ⟨Γ₀ + Multiset.ofList (lI.map Prod.snd),
      Δ₀ + Multiset.ofList (lJ.map Prod.snd)⟩ < M := by
  rw [seqMaxWeight_lt_iff _ hM]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Multiset.mem_add.mp hx with hx | hx
    · exact hΓ₀ x hx
    · rw [Multiset.mem_coe, List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx; exact lt_of_lt_of_le (Form.weight_lt_cond_right p.1 p.2) (hlI p hp)
  · rcases Multiset.mem_add.mp hx with hx | hx
    · exact hΔ₀ x hx
    · rw [Multiset.mem_coe, List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx; exact lt_of_lt_of_le (Form.weight_lt_cond_right p.1 p.2) (hlJ p hp)

private lemma cut_cond_list_left {G : SequentSystem .conditional} {M : ℕ}
    (cutM₁ : ∀ {a ψ b : Form α .conditional}, a.weight < M → ψ.weight < M → b.weight < M →
      SequentProves G ⟨{a}, {ψ}⟩ → SequentProves G ⟨{ψ}, {b}⟩ → SequentProves G ⟨{a}, {b}⟩)
    {φ₁ φ₂ : Form α .conditional} (hφ₁w : φ₁.weight < M) (hφ₂w : φ₂.weight < M)
    (h₂₁ : SequentProves G ⟨{φ₂}, {φ₁}⟩)
    {l₁ l₂' l₂ : List (Form α .conditional × Form α .conditional)} (hsub : ∀ p ∈ l₂', p ∈ l₂)
    (hw₁ : ∀ p ∈ l₁, (p.1.cond p.2).weight ≤ M)
    (ps₁ : ∀ p ∈ l₁, SequentProves G ⟨{φ₁}, {p.1}⟩)
    (qs₁ : ∀ p ∈ l₂, SequentProves G ⟨{φ₂}, {p.1}⟩) :
    ∀ p ∈ l₁ ++ l₂', SequentProves G ⟨{φ₂}, {p.1}⟩ := fun p hp ↦ by
  rcases List.mem_append.mp hp with h | h
  · exact cutM₁ hφ₂w hφ₁w (lt_of_lt_of_le (Form.weight_lt_cond_left p.1 p.2) (hw₁ p h))
      h₂₁ (ps₁ p h)
  · exact qs₁ p (hsub p h)

private lemma cut_cond_list_right {G : SequentSystem .conditional} {M : ℕ}
    (cutM₁ : ∀ {a ψ b : Form α .conditional}, a.weight < M → ψ.weight < M → b.weight < M →
      SequentProves G ⟨{a}, {ψ}⟩ → SequentProves G ⟨{ψ}, {b}⟩ → SequentProves G ⟨{a}, {b}⟩)
    {φ₁ φ₂ : Form α .conditional} (hφ₁w : φ₁.weight < M) (hφ₂w : φ₂.weight < M)
    (h₁₂ : SequentProves G ⟨{φ₁}, {φ₂}⟩)
    {l₁ l₂' l₂ : List (Form α .conditional × Form α .conditional)} (hsub : ∀ p ∈ l₂', p ∈ l₂)
    (hw₁ : ∀ p ∈ l₁, (p.1.cond p.2).weight ≤ M)
    (ps₂ : ∀ p ∈ l₁, SequentProves G ⟨{p.1}, {φ₁}⟩)
    (qs₂ : ∀ p ∈ l₂, SequentProves G ⟨{p.1}, {φ₂}⟩) :
    ∀ p ∈ l₁ ++ l₂', SequentProves G ⟨{p.1}, {φ₂}⟩ := fun p hp ↦ by
  rcases List.mem_append.mp hp with h | h
  · exact cutM₁ (lt_of_lt_of_le (Form.weight_lt_cond_left p.1 p.2) (hw₁ p h)) hφ₁w hφ₂w
      (ps₂ p h) h₁₂
  · exact qs₂ p (hsub p h)

private lemma mix_ckcem_aux [DecidableEq α] {G : SequentSystem .conditional} {M : ℕ}
    (mixM : ∀ {T₁ T₂ : Sequent α .conditional} (ψ : Form α .conditional),
      seqMaxWeight T₁ < M → seqMaxWeight T₂ < M → SequentProves G T₁ → SequentProves G T₂ →
      SequentProves G ⟨T₁.antecedent + T₂.antecedent.filter (· ≠ ψ),
        T₁.succedent.filter (· ≠ ψ) + T₂.succedent⟩)
    (cutM₁ : ∀ {a ψ b : Form α .conditional}, a.weight < M → ψ.weight < M → b.weight < M →
      SequentProves G ⟨{a}, {ψ}⟩ → SequentProves G ⟨{ψ}, {b}⟩ → SequentProves G ⟨{a}, {b}⟩)
    (Γp_of : Form α .conditional → Multiset (Form α .conditional))
    (hΓp_le : ∀ φ, Γp_of φ ≤ {φ})
    (hΓp_subst : ∀ a b : Form α .conditional, a.weight < M → b.weight < M →
      SequentProves G ⟨{a}, {b}⟩ → ∀ {Γ Δ : Multiset (Form α .conditional)},
      seqMaxWeight ⟨Γp_of b + Γ, Δ⟩ < M →
      SequentProves G ⟨Γp_of b + Γ, Δ⟩ → SequentProves G ⟨Γp_of a + Γ, Δ⟩)
    (hmk : ∀ (lI lJ : List (Form α .conditional × Form α .conditional))
      (φ₀ ψ₀ : Form α .conditional),
      (∀ p ∈ lI, SequentProves G ⟨{φ₀}, {p.1}⟩) → (∀ p ∈ lI, SequentProves G ⟨{p.1}, {φ₀}⟩) →
      (∀ p ∈ lJ, SequentProves G ⟨{φ₀}, {p.1}⟩) → (∀ p ∈ lJ, SequentProves G ⟨{p.1}, {φ₀}⟩) →
      SequentProves G ⟨Γp_of φ₀ + Multiset.ofList (lI.map Prod.snd),
        ψ₀ ::ₘ Multiset.ofList (lJ.map Prod.snd)⟩ →
      SequentProves G ⟨Multiset.ofList (lI.map fun p ↦ p.1.cond p.2),
        φ₀.cond ψ₀ ::ₘ Multiset.ofList (lJ.map fun p ↦ p.1.cond p.2)⟩)
    {lI₁ lJ₁ lI₂ lJ₂ : List (Form α .conditional × Form α .conditional)}
    {φ₁ ψ₁ φ₂ ψ₂ C D : Form α .conditional}
    (hS₁ : seqMaxWeight ⟨Multiset.ofList (lI₁.map fun p ↦ p.1.cond p.2),
      φ₁.cond ψ₁ ::ₘ Multiset.ofList (lJ₁.map fun p ↦ p.1.cond p.2)⟩ ≤ M)
    (hS₂ : seqMaxWeight ⟨Multiset.ofList (lI₂.map fun p ↦ p.1.cond p.2),
      φ₂.cond ψ₂ ::ₘ Multiset.ofList (lJ₂.map fun p ↦ p.1.cond p.2)⟩ ≤ M)
    (ha₁ : C.cond D = φ₁.cond ψ₁ ∨
      C.cond D ∈ Multiset.ofList (lJ₁.map fun p ↦ p.1.cond p.2))
    (ha₂ : C.cond D ∈ Multiset.ofList (lI₂.map fun p ↦ p.1.cond p.2))
    (ps₁ : ∀ p ∈ lI₁, SequentProves G ⟨{φ₁}, {p.1}⟩)
    (ps₂ : ∀ p ∈ lI₁, SequentProves G ⟨{p.1}, {φ₁}⟩)
    (ps₃ : ∀ p ∈ lJ₁, SequentProves G ⟨{φ₁}, {p.1}⟩)
    (ps₄ : ∀ p ∈ lJ₁, SequentProves G ⟨{p.1}, {φ₁}⟩)
    (p₅ : SequentProves G ⟨Γp_of φ₁ + Multiset.ofList (lI₁.map Prod.snd),
      ψ₁ ::ₘ Multiset.ofList (lJ₁.map Prod.snd)⟩)
    (qs₁ : ∀ p ∈ lI₂, SequentProves G ⟨{φ₂}, {p.1}⟩)
    (qs₂ : ∀ p ∈ lI₂, SequentProves G ⟨{p.1}, {φ₂}⟩)
    (qs₃ : ∀ p ∈ lJ₂, SequentProves G ⟨{φ₂}, {p.1}⟩)
    (qs₄ : ∀ p ∈ lJ₂, SequentProves G ⟨{p.1}, {φ₂}⟩)
    (q₅ : SequentProves G ⟨Γp_of φ₂ + Multiset.ofList (lI₂.map Prod.snd),
      ψ₂ ::ₘ Multiset.ofList (lJ₂.map Prod.snd)⟩) :
    SequentProves G ⟨Multiset.ofList (lI₁.map fun p ↦ p.1.cond p.2) +
        (Multiset.ofList (lI₂.map fun p ↦ p.1.cond p.2)).filter (· ≠ C.cond D),
      (φ₁.cond ψ₁ ::ₘ Multiset.ofList (lJ₁.map fun p ↦ p.1.cond p.2)).filter (· ≠ C.cond D) +
        (φ₂.cond ψ₂ ::ₘ Multiset.ofList (lJ₂.map fun p ↦ p.1.cond p.2))⟩ := by
  have hCD_mem : (C, D) ∈ lI₂ := mem_cond_list ha₂
  have hw₁ := cond_list_weights_le hS₁; have hwJ₁ := cond_list_weights_right_le hS₁
  have hw₂ := cond_list_weights_le hS₂; have hwJ₂ := cond_list_weights_right_le hS₂
  have hφ₁w := cond_left_lt hS₁; have hψ₁w := cond_right_lt hS₁
  have hφ₂w := cond_left_lt hS₂; have hψ₂w := cond_right_lt hS₂
  have hM : 0 < M := by have := Form.one_le_weight φ₁; omega
  have hsm₁ : seqMaxWeight ⟨Γp_of φ₁ + Multiset.ofList (lI₁.map Prod.snd),
      {ψ₁} + Multiset.ofList (lJ₁.map Prod.snd)⟩ < M :=
    seqMaxWeight_lt_cond_list hM (fun x hx ↦ (Multiset.mem_singleton.mp (Multiset.mem_of_le
      (hΓp_le φ₁) hx)) ▸ hφ₁w) (by simp [hψ₁w]) hw₁ hwJ₁
  have hsm₂ : seqMaxWeight ⟨Γp_of φ₂ + Multiset.ofList (lI₂.map Prod.snd),
      {ψ₂} + Multiset.ofList (lJ₂.map Prod.snd)⟩ < M :=
    seqMaxWeight_lt_cond_list hM (fun x hx ↦ (Multiset.mem_singleton.mp (Multiset.mem_of_le
      (hΓp_le φ₂) hx)) ▸ hφ₂w) (by simp [hψ₂w]) hw₂ hwJ₂
  have hsm_mix : ∀ (a : Form α .conditional), a.weight < M →
      SequentProves G ⟨Γp_of a + Multiset.ofList (lI₁.map Prod.snd),
        ψ₁ ::ₘ Multiset.ofList (lJ₁.map Prod.snd)⟩ →
      SequentProves G ⟨Γp_of a + Multiset.ofList (lI₂.map Prod.snd),
        ψ₂ ::ₘ Multiset.ofList (lJ₂.map Prod.snd)⟩ →
      SequentProves G ⟨Γp_of a + Multiset.ofList ((lI₁ ++ lI₂.filter (· ≠ (C, D))).map Prod.snd),
        (ψ₁ ::ₘ Multiset.ofList (lJ₁.map Prod.snd)).filter (· ≠ D) +
          (ψ₂ ::ₘ Multiset.ofList (lJ₂.map Prod.snd))⟩ := by
    intro a ha p q
    have hpa : seqMaxWeight ⟨Γp_of a + Multiset.ofList (lI₁.map Prod.snd),
        {ψ₁} + Multiset.ofList (lJ₁.map Prod.snd)⟩ < M :=
      seqMaxWeight_lt_cond_list hM (fun x hx ↦ (Multiset.mem_singleton.mp
        (Multiset.mem_of_le (hΓp_le a) hx)) ▸ ha) (by simp [hψ₁w]) hw₁ hwJ₁
    have hqa : seqMaxWeight ⟨Γp_of a + Multiset.ofList (lI₂.map Prod.snd),
        {ψ₂} + Multiset.ofList (lJ₂.map Prod.snd)⟩ < M :=
      seqMaxWeight_lt_cond_list hM (fun x hx ↦ (Multiset.mem_singleton.mp
        (Multiset.mem_of_le (hΓp_le a) hx)) ▸ ha) (by simp [hψ₂w]) hw₂ hwJ₂
    have hm := mixM D (by simpa [Multiset.singleton_add] using hpa)
      (by simpa [Multiset.singleton_add] using hqa) p q
    have hle : Γp_of a + Multiset.ofList (lI₁.map Prod.snd) +
        (Γp_of a + Multiset.ofList (lI₂.map Prod.snd)).filter (· ≠ D) ≤
        Γp_of a + Γp_of a + Multiset.ofList ((lI₁ ++ lI₂.filter (· ≠ (C, D))).map Prod.snd) := by
      rw [Multiset.filter_add, List.map_append, ← Multiset.coe_add]
      have h1 : (Γp_of a).filter (· ≠ D) ≤ Γp_of a := Multiset.filter_le _ _
      have h2 := multiset_filter_snd_le_map_filter_pair C D lI₂
      calc
        Γp_of a + Multiset.ofList (lI₁.map Prod.snd) +
            ((Γp_of a).filter (· ≠ D) + (Multiset.ofList (lI₂.map Prod.snd)).filter (· ≠ D))
          = Γp_of a + (Γp_of a).filter (· ≠ D) + (Multiset.ofList (lI₁.map Prod.snd) +
              (Multiset.ofList (lI₂.map Prod.snd)).filter (· ≠ D)) := by ac_rfl
        _ ≤ Γp_of a + Γp_of a + (Multiset.ofList (lI₁.map Prod.snd) +
              Multiset.ofList ((lI₂.filter (· ≠ (C, D))).map Prod.snd)) :=
            add_le_add (add_le_add le_rfl h1) (add_le_add le_rfl h2)
    exact contractL_add (Γp_of a) (weaken_of_le hle le_rfl hm)
  rw [multiset_filter_map_inj (f := fun p : Form α .conditional × Form α .conditional ↦
      p.1.cond p.2) cond_inj (C, D), Multiset.coe_add, ← List.map_append]
  by_cases heq : C.cond D = φ₁.cond ψ₁
  · obtain ⟨rfl, rfl⟩ := Form.cond.inj heq
    have h₁₂ := qs₂ (C, D) hCD_mem; have h₂₁ := qs₁ (C, D) hCD_mem
    have hp₅' : SequentProves G ⟨Γp_of φ₂ + Multiset.ofList (lI₁.map Prod.snd),
        D ::ₘ Multiset.ofList (lJ₁.map Prod.snd)⟩ := by
      simpa [Multiset.singleton_add] using hΓp_subst φ₂ C hφ₂w hφ₁w h₂₁
        (by simpa [Multiset.singleton_add] using hsm₁) (by simpa using p₅)
    have hm5 : SequentProves G ⟨Γp_of φ₂ + Multiset.ofList ((lI₁ ++ lI₂.filter (· ≠ (C, D))).map
        Prod.snd), Multiset.ofList ((lJ₁.filter (· ≠ (C, D))).map Prod.snd) +
        (ψ₂ ::ₘ Multiset.ofList (lJ₂.map Prod.snd))⟩ :=
      weaken_of_le le_rfl (add_le_add (by
        rw [Multiset.filter_cons_of_neg (p := (· ≠ D)) _ (by simp)]
        exact multiset_filter_snd_le_map_filter_pair C D lJ₁) le_rfl) (hsm_mix φ₂ hφ₂w hp₅' q₅)
    rw [Multiset.add_cons, Multiset.coe_add, ← List.map_append] at hm5
    rw [Multiset.filter_cons_of_neg (p := (· ≠ C.cond D)) _ (by simp), multiset_filter_map_inj
      (f := fun p : Form α .conditional × Form α .conditional ↦ p.1.cond p.2) cond_inj (C, D),
      Multiset.add_cons, Multiset.coe_add, ← List.map_append]
    exact hmk (lI₁ ++ lI₂.filter (· ≠ (C, D))) (lJ₁.filter (· ≠ (C, D)) ++ lJ₂) φ₂ ψ₂
      (cut_cond_list_left cutM₁ hφ₁w hφ₂w h₂₁ (fun _ h ↦ List.mem_of_mem_filter h) hw₁ ps₁ qs₁)
      (cut_cond_list_right cutM₁ hφ₁w hφ₂w h₁₂ (fun _ h ↦ List.mem_of_mem_filter h) hw₁ ps₂ qs₂)
      (cut_cond_list_left cutM₁ hφ₁w hφ₂w h₂₁ (fun _ h ↦ h)
        (fun p hp ↦ hwJ₁ p (List.mem_of_mem_filter hp))
        (fun p hp ↦ ps₃ p (List.mem_of_mem_filter hp)) qs₃)
      (cut_cond_list_right cutM₁ hφ₁w hφ₂w h₁₂ (fun _ h ↦ h)
        (fun p hp ↦ hwJ₁ p (List.mem_of_mem_filter hp))
        (fun p hp ↦ ps₄ p (List.mem_of_mem_filter hp)) qs₄) hm5
  · have hJ₁_mem : (C, D) ∈ lJ₁ := mem_cond_list (ha₁.resolve_left heq)
    have hCw : C.weight < M := lt_of_lt_of_le (Form.weight_lt_cond_left C D) (hwJ₁ (C, D) hJ₁_mem)
    have h₁₂ := cutM₁ hφ₁w hCw hφ₂w (ps₃ (C, D) hJ₁_mem) (qs₂ (C, D) hCD_mem)
    have h₂₁ := cutM₁ hφ₂w hCw hφ₁w (qs₁ (C, D) hCD_mem) (ps₄ (C, D) hJ₁_mem)
    have hq₅' : SequentProves G ⟨Γp_of φ₁ + Multiset.ofList (lI₂.map Prod.snd),
        ψ₂ ::ₘ Multiset.ofList (lJ₂.map Prod.snd)⟩ := by
      simpa [Multiset.singleton_add] using hΓp_subst φ₁ φ₂ hφ₁w hφ₂w h₁₂
        (by simpa [Multiset.singleton_add] using hsm₂) (by simpa using q₅)
    have hm5 : SequentProves G ⟨Γp_of φ₁ + Multiset.ofList ((lI₁ ++ lI₂.filter (· ≠ (C, D))).map
        Prod.snd), ψ₁ ::ₘ Multiset.ofList ((lJ₁.filter (· ≠ (C, D))).map Prod.snd) +
        (ψ₂ ::ₘ Multiset.ofList (lJ₂.map Prod.snd))⟩ :=
      weaken_of_le le_rfl (add_le_add (le_trans (filter_cons_le ψ₁ D _)
        (Multiset.cons_le_cons ψ₁ (multiset_filter_snd_le_map_filter_pair C D lJ₁))) le_rfl)
        (hsm_mix φ₁ hφ₁w p₅ hq₅')
    have hcons₁ : ψ₂ ::ₘ Multiset.ofList (lJ₂.map Prod.snd) =
        Multiset.ofList (((φ₂, ψ₂) :: lJ₂).map Prod.snd) := rfl
    have hcons₂ : φ₂.cond ψ₂ ::ₘ Multiset.ofList (lJ₂.map fun p ↦ p.1.cond p.2) =
        Multiset.ofList (((φ₂, ψ₂) :: lJ₂).map fun p ↦ p.1.cond p.2) := rfl
    rw [Multiset.cons_add, hcons₁, Multiset.coe_add, ← List.map_append] at hm5
    rw [Multiset.filter_cons_of_pos (p := (· ≠ C.cond D)) _ (Ne.symm heq),
      multiset_filter_map_inj (f := fun p : Form α .conditional × Form α .conditional ↦
        p.1.cond p.2) cond_inj (C, D), Multiset.cons_add, hcons₂, Multiset.coe_add,
      ← List.map_append]
    refine hmk (lI₁ ++ lI₂.filter (· ≠ (C, D))) (lJ₁.filter (· ≠ (C, D)) ++ (φ₂, ψ₂) :: lJ₂) φ₁ ψ₁
      (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) hm5
    · rcases List.mem_append.mp hp with h | h
      · exact ps₁ p h
      · exact cutM₁ hφ₁w hφ₂w (lt_of_lt_of_le (Form.weight_lt_cond_left p.1 p.2)
          (hw₂ p (List.mem_of_mem_filter h))) h₁₂ (qs₁ p (List.mem_of_mem_filter h))
    · rcases List.mem_append.mp hp with h | h
      · exact ps₂ p h
      · exact cutM₁ (lt_of_lt_of_le (Form.weight_lt_cond_left p.1 p.2)
          (hw₂ p (List.mem_of_mem_filter h))) hφ₂w hφ₁w (qs₂ p (List.mem_of_mem_filter h)) h₂₁
    · rcases List.mem_append.mp hp with h | h
      · exact ps₃ p (List.mem_of_mem_filter h)
      · rcases List.mem_cons.mp h with rfl | h'
        · exact h₁₂
        · exact cutM₁ hφ₁w hφ₂w (lt_of_lt_of_le (Form.weight_lt_cond_left p.1 p.2) (hwJ₂ p h'))
            h₁₂ (qs₃ p h')
    · rcases List.mem_append.mp hp with h | h
      · exact ps₄ p (List.mem_of_mem_filter h)
      · rcases List.mem_cons.mp h with rfl | h'
        · exact h₂₁
        · exact cutM₁ (lt_of_lt_of_le (Form.weight_lt_cond_left p.1 p.2) (hwJ₂ p h')) hφ₂w hφ₁w
            (qs₄ p h') h₂₁

private lemma mix_cond_principal [DecidableEq α] {G : SequentSystem .conditional} {M : ℕ}
    (cutM : ∀ {ψ : Form α .conditional} {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form α .conditional)},
      seqMaxWeight ⟨Γ₁, ψ ::ₘ Δ₁⟩ < M → seqMaxWeight ⟨ψ ::ₘ Γ₂, Δ₂⟩ < M →
      SequentProves G ⟨Γ₁, ψ ::ₘ Δ₁⟩ → SequentProves G ⟨ψ ::ₘ Γ₂, Δ₂⟩ →
      SequentProves G ⟨Γ₁ + Γ₂, Δ₁ + Δ₂⟩)
    (mixM : ∀ {T₁ T₂ : Sequent α .conditional} (ψ : Form α .conditional),
      seqMaxWeight T₁ < M → seqMaxWeight T₂ < M → SequentProves G T₁ → SequentProves G T₂ →
      SequentProves G ⟨T₁.antecedent + T₂.antecedent.filter (· ≠ ψ),
        T₁.succedent.filter (· ≠ ψ) + T₂.succedent⟩)
    {S₁ S₂ : Sequent α .conditional} (d₁ : SequentDeriv G S₁) (d₂ : SequentDeriv G S₂)
    {C D : Form α .conditional} (hS₁ : seqMaxWeight S₁ ≤ M) (hS₂ : seqMaxWeight S₂ ≤ M)
    (ha₁ : IsRightActive d₁ (C.cond D)) (ha₂ : IsLeftActive d₂ (C.cond D)) :
    SequentProves G ⟨S₁.antecedent + S₂.antecedent.filter (· ≠ C.cond D),
      S₁.succedent.filter (· ≠ C.cond D) + S₂.succedent⟩ := by
  have cutM₁ : ∀ {a ψ b : Form α .conditional}, a.weight < M → ψ.weight < M → b.weight < M →
      SequentProves G ⟨{a}, {ψ}⟩ → SequentProves G ⟨{ψ}, {b}⟩ → SequentProves G ⟨{a}, {b}⟩ :=
    fun ha hψ hb p₁ p₂ ↦ by
      simpa using cutM (seqMaxWeight_lt_singleton ha hψ) (seqMaxWeight_lt_singleton hψ hb) p₁ p₂
  cases d₁ with
  | ruleCE hCE₁ φ₀₁ A₁ ψ₀₁ B₁ p₁ p₂ p₃ p₄ =>
    obtain ⟨rfl, rfl⟩ := Form.cond.inj ha₁
    have hCw := cond_left_lt hS₁; have hDw := cond_right_lt hS₁
    have hA₁w : A₁.weight < M := lt_of_lt_of_le (Form.weight_lt_cond_left A₁ B₁)
      ((weight_le_seqMaxWeight_left (S := ⟨{A₁.cond B₁}, _⟩) (by simp)).trans hS₁)
    have hB₁w : B₁.weight < M := lt_of_lt_of_le (Form.weight_lt_cond_right A₁ B₁)
      ((weight_le_seqMaxWeight_left (S := ⟨{A₁.cond B₁}, _⟩) (by simp)).trans hS₁)
    cases d₂ with
    | ruleCE _ φ₀₂ A₂ ψ₀₂ B₂ q₁ q₂ q₃ q₄ =>
      obtain ⟨rfl, rfl⟩ := Form.cond.inj ha₂
      have hφ₂w := cond_left_lt hS₂; have hψ₂w := cond_right_lt hS₂
      simpa [Multiset.filter_singleton] using ruleCE hCE₁ (cutM₁ hφ₂w hCw hA₁w ⟨q₁⟩ ⟨p₁⟩)
        (cutM₁ hA₁w hCw hφ₂w ⟨p₂⟩ ⟨q₂⟩) (cutM₁ hψ₂w hDw hB₁w ⟨q₃⟩ ⟨p₃⟩)
        (cutM₁ hB₁w hDw hψ₂w ⟨p₄⟩ ⟨q₄⟩)
    | ruleCM h₂ _ _ _ _ _ _ _ | ruleCMC h₂ _ _ _ _ _ _ _ | ruleCKID h₂ _ _ _ _ _ _
    | ruleCKCEM h₂ _ _ _ _ _ _ _ _ _ | ruleCKCEMID h₂ _ _ _ _ _ _ _ _ _ =>
      exact False.elim (by
        cases G <;> first | exact Bool.false_ne_true hCE₁ | exact Bool.false_ne_true h₂)
    | _ => simp [IsLeftActive] at ha₂
  | ruleCM hCM₁ φ₀₁ A₁ ψ₀₁ B₁ p₁ p₂ p₃ =>
    obtain ⟨rfl, rfl⟩ := Form.cond.inj ha₁
    have hCw := cond_left_lt hS₁; have hDw := cond_right_lt hS₁
    have hA₁w : A₁.weight < M := lt_of_lt_of_le (Form.weight_lt_cond_left A₁ B₁)
      ((weight_le_seqMaxWeight_left (S := ⟨{A₁.cond B₁}, _⟩) (by simp)).trans hS₁)
    have hB₁w : B₁.weight < M := lt_of_lt_of_le (Form.weight_lt_cond_right A₁ B₁)
      ((weight_le_seqMaxWeight_left (S := ⟨{A₁.cond B₁}, _⟩) (by simp)).trans hS₁)
    cases d₂ with
    | ruleCM _ φ₀₂ A₂ ψ₀₂ B₂ q₁ q₂ q₃ =>
      obtain ⟨rfl, rfl⟩ := Form.cond.inj ha₂
      have hφ₂w := cond_left_lt hS₂; have hψ₂w := cond_right_lt hS₂
      simpa [Multiset.filter_singleton] using ruleCM hCM₁ (cutM₁ hφ₂w hCw hA₁w ⟨q₁⟩ ⟨p₁⟩)
        (cutM₁ hA₁w hCw hφ₂w ⟨p₂⟩ ⟨q₂⟩) (cutM₁ hB₁w hDw hψ₂w ⟨p₃⟩ ⟨q₃⟩)
    | ruleCE h₂ _ _ _ _ _ _ _ _ | ruleCMC h₂ _ _ _ _ _ _ _ | ruleCKID h₂ _ _ _ _ _ _
    | ruleCKCEM h₂ _ _ _ _ _ _ _ _ _ | ruleCKCEMID h₂ _ _ _ _ _ _ _ _ _ =>
      exact False.elim (by
        cases G <;> first | exact Bool.false_ne_true hCM₁ | exact Bool.false_ne_true h₂)
    | _ => simp [IsLeftActive] at ha₂
  | ruleCMC hCMC₁ l₁ hl₁ φ₁ ψ₁ ps₁ ps₂ p₃ =>
    obtain ⟨rfl, rfl⟩ := Form.cond.inj ha₁
    have hCw := cond_left_lt hS₁; have hDw := cond_right_lt hS₁
    cases d₂ with
    | ruleCMC _ l₂ _ φ₂ ψ₂ qs₁ qs₂ q₃ =>
      have hmem : (C, D) ∈ l₂ := mem_cond_list (by simpa [IsLeftActive] using ha₂)
      have hφ₂w := cond_left_lt hS₂; have hψ₂w := cond_right_lt hS₂
      have hw₁ := cond_list_weights_le hS₁; have hw₂ := cond_list_weights_le hS₂
      have hm₁ : seqMaxWeight ⟨Multiset.ofList (l₁.map Prod.snd), {D}⟩ < M := by
        simpa using seqMaxWeight_lt_cond_list (Γ₀ := 0) (Δ₀ := {D}) (lJ := [])
          (by have := Form.one_le_weight C; omega) (by simp) (by simp [hDw]) hw₁ (by simp)
      have hm₂ : seqMaxWeight ⟨Multiset.ofList (l₂.map Prod.snd), {ψ₂}⟩ < M := by
        simpa using seqMaxWeight_lt_cond_list (Γ₀ := 0) (Δ₀ := {ψ₂}) (lJ := [])
          (by have := Form.one_le_weight φ₂; omega) (by simp) (by simp [hψ₂w]) hw₂ (by simp)
      have hm' : SequentProves G ⟨Multiset.ofList ((l₁ ++ l₂.filter (· ≠ (C, D))).map Prod.snd),
          {ψ₂}⟩ :=
        weaken_of_le (by
          dsimp only; rw [List.map_append, ← Multiset.coe_add]
          exact add_le_add le_rfl (multiset_filter_snd_le_map_filter_pair C D l₂))
          (by dsimp only; rw [Multiset.filter_singleton]; simp) (mixM D hm₁ hm₂ ⟨p₃⟩ ⟨q₃⟩)
      dsimp only
      rw [multiset_filter_map_inj (f := fun p : Form α .conditional × Form α .conditional ↦
          p.1.cond p.2) cond_inj (C, D), Multiset.coe_add, ← List.map_append,
        show ({C.cond D} : Multiset _).filter (· ≠ C.cond D) = 0 by
          simp [Multiset.filter_singleton], zero_add]
      exact ruleCMC hCMC₁ (l₁ ++ l₂.filter (· ≠ (C, D))) (List.append_ne_nil_of_left_ne_nil hl₁ _)
        (cut_cond_list_left cutM₁ hCw hφ₂w ⟨qs₁ _ hmem⟩ (fun _ h ↦ List.mem_of_mem_filter h)
          hw₁ (fun p hp ↦ ⟨ps₁ p hp⟩) (fun p hp ↦ ⟨qs₁ p hp⟩))
        (cut_cond_list_right cutM₁ hCw hφ₂w ⟨qs₂ _ hmem⟩ (fun _ h ↦ List.mem_of_mem_filter h)
          hw₁ (fun p hp ↦ ⟨ps₂ p hp⟩) (fun p hp ↦ ⟨qs₂ p hp⟩)) hm'
    | ruleCE h₂ _ _ _ _ _ _ _ _ | ruleCM h₂ _ _ _ _ _ _ _ | ruleCKID h₂ _ _ _ _ _ _
    | ruleCKCEM h₂ _ _ _ _ _ _ _ _ _ | ruleCKCEMID h₂ _ _ _ _ _ _ _ _ _ =>
      exact False.elim (by
        cases G <;> first | exact Bool.false_ne_true hCMC₁ | exact Bool.false_ne_true h₂)
    | _ => simp [IsLeftActive] at ha₂
  | ruleCN hCN₁ φ₁ ψ₁ p₁ =>
    obtain ⟨rfl, rfl⟩ := Form.cond.inj ha₁; have hDw := cond_right_lt hS₁
    cases d₂ with
    | ruleCE _ φ₀₂ A₂ ψ₀₂ B₂ _ _ _ q₄ | ruleCM _ φ₀₂ A₂ ψ₀₂ B₂ _ _ q₄ =>
      obtain ⟨rfl, rfl⟩ := Form.cond.inj ha₂; have hψ₂w := cond_right_lt hS₂
      have hc : SequentProves G ⟨0, {ψ₀₂}⟩ := by
        simpa using cutM (seqMaxWeight_lt_zero_singleton hDw)
          (seqMaxWeight_lt_singleton hDw hψ₂w) ⟨p₁⟩ ⟨q₄⟩
      simpa [Multiset.filter_singleton] using ruleCN hCN₁ φ₀₂ hc
    | ruleCMC hCMC₂ l₂ _ φ₂ ψ₂ qs₁ qs₂ q₃ =>
      have hψ₂w := cond_right_lt hS₂; have hw₂ := cond_list_weights_le hS₂
      have hm₂ : seqMaxWeight ⟨Multiset.ofList (l₂.map Prod.snd), {ψ₂}⟩ < M := by
        simpa using seqMaxWeight_lt_cond_list (Γ₀ := 0) (Δ₀ := {ψ₂}) (lJ := [])
          (by have := Form.one_le_weight ψ₂; omega) (by simp) (by simp [hψ₂w]) hw₂ (by simp)
      have hm' : SequentProves G ⟨Multiset.ofList ((l₂.filter (· ≠ (C, D))).map Prod.snd),
          {ψ₂}⟩ :=
        weaken_of_le
          (by dsimp only; rw [zero_add]; exact multiset_filter_snd_le_map_filter_pair C D l₂)
          (by dsimp only; rw [Multiset.filter_singleton]; simp)
          (mixM D (seqMaxWeight_lt_zero_singleton hDw) hm₂ ⟨p₁⟩ ⟨q₃⟩)
      dsimp only
      rw [zero_add, multiset_filter_map_inj
          (f := fun p : Form α .conditional × Form α .conditional ↦ p.1.cond p.2) cond_inj (C, D),
        show ({C.cond D} : Multiset _).filter (· ≠ C.cond D) = 0 by
          simp [Multiset.filter_singleton], zero_add]
      by_cases hl₂' : l₂.filter (· ≠ (C, D)) = []
      · have hm0 : SequentProves G ⟨0, {ψ₂}⟩ := by rw [hl₂'] at hm'; simpa using hm'
        rw [hl₂']; simpa using ruleCN hCN₁ φ₂ hm0
      · exact ruleCMC hCMC₂ (l₂.filter (· ≠ (C, D))) hl₂'
          (fun p hp ↦ ⟨qs₁ p (List.mem_of_mem_filter hp)⟩)
          (fun p hp ↦ ⟨qs₂ p (List.mem_of_mem_filter hp)⟩) hm'
    | ruleCKID h₂ _ _ _ _ _ _ | ruleCKCEM h₂ _ _ _ _ _ _ _ _ _
    | ruleCKCEMID h₂ _ _ _ _ _ _ _ _ _ =>
      exact False.elim (by
        cases G <;> first | exact Bool.false_ne_true hCN₁ | exact Bool.false_ne_true h₂)
    | _ => simp [IsLeftActive] at ha₂
  | ruleCKID hK₁ l₁ φ₁ ψ₁ ps₁ ps₂ p₃ =>
    obtain ⟨rfl, rfl⟩ := Form.cond.inj ha₁
    have hCw := cond_left_lt hS₁; have hDw := cond_right_lt hS₁
    cases d₂ with
    | ruleCKID _ l₂ φ₂ ψ₂ qs₁ qs₂ q₃ =>
      have hmem : (C, D) ∈ l₂ := mem_cond_list (by simpa [IsLeftActive] using ha₂)
      have hφ₂w := cond_left_lt hS₂; have hψ₂w := cond_right_lt hS₂
      have hw₁ := cond_list_weights_le hS₁; have hw₂ := cond_list_weights_le hS₂
      have hM₁ : 0 < M := by have := Form.one_le_weight C; omega
      have hsm₁ : seqMaxWeight ⟨C ::ₘ Multiset.ofList (l₁.map Prod.snd), {D}⟩ < M := by
        simpa [Multiset.singleton_add] using seqMaxWeight_lt_cond_list (Γ₀ := {C}) (Δ₀ := {D})
          (lJ := []) hM₁ (by simp [hCw]) (by simp [hDw]) hw₁ (by simp)
      have hsm₂ : seqMaxWeight ⟨φ₂ ::ₘ Multiset.ofList (l₁.map Prod.snd), {D}⟩ < M := by
        simpa [Multiset.singleton_add] using seqMaxWeight_lt_cond_list (Γ₀ := {φ₂}) (Δ₀ := {D})
          (lJ := []) hM₁ (by simp [hφ₂w]) (by simp [hDw]) hw₁ (by simp)
      have hsm₃ : seqMaxWeight ⟨φ₂ ::ₘ Multiset.ofList (l₂.map Prod.snd), {ψ₂}⟩ < M := by
        simpa [Multiset.singleton_add] using seqMaxWeight_lt_cond_list (Γ₀ := {φ₂}) (Δ₀ := {ψ₂})
          (lJ := []) hM₁ (by simp [hφ₂w]) (by simp [hψ₂w]) hw₂ (by simp)
      have hp₃' : SequentProves G ⟨φ₂ ::ₘ Multiset.ofList (l₁.map Prod.snd), {D}⟩ := by
        simpa [Multiset.singleton_add] using cutM (seqMaxWeight_lt_singleton hφ₂w hCw)
          hsm₁ ⟨qs₁ _ hmem⟩ ⟨p₃⟩
      have hm := mixM D hsm₂ hsm₃ hp₃' ⟨q₃⟩
      have hcon : SequentProves G ⟨φ₂ ::ₘ Multiset.ofList ((l₁ ++ l₂.filter (· ≠ (C, D))).map
          Prod.snd), {ψ₂}⟩ := by
        refine contractL (weaken_of_le ?_ (by dsimp only; rw [Multiset.filter_singleton]; simp) hm)
        rw [Multiset.cons_add, List.map_append, ← Multiset.coe_add]
        refine Multiset.cons_le_cons φ₂ ?_
        rw [← Multiset.add_cons]
        exact add_le_add le_rfl (le_trans (filter_cons_le φ₂ D _)
          (Multiset.cons_le_cons φ₂ (multiset_filter_snd_le_map_filter_pair C D l₂)))
      dsimp only
      rw [multiset_filter_map_inj (f := fun p : Form α .conditional × Form α .conditional ↦
          p.1.cond p.2) cond_inj (C, D), Multiset.coe_add, ← List.map_append,
        show ({C.cond D} : Multiset _).filter (· ≠ C.cond D) = 0 by
          simp [Multiset.filter_singleton], zero_add]
      exact ruleCKID hK₁ (l₁ ++ l₂.filter (· ≠ (C, D)))
        (cut_cond_list_left cutM₁ hCw hφ₂w ⟨qs₁ _ hmem⟩ (fun _ h ↦ List.mem_of_mem_filter h)
          hw₁ (fun p hp ↦ ⟨ps₁ p hp⟩) (fun p hp ↦ ⟨qs₁ p hp⟩))
        (cut_cond_list_right cutM₁ hCw hφ₂w ⟨qs₂ _ hmem⟩ (fun _ h ↦ List.mem_of_mem_filter h)
          hw₁ (fun p hp ↦ ⟨ps₂ p hp⟩) (fun p hp ↦ ⟨qs₂ p hp⟩)) hcon
    | ruleCE h₂ _ _ _ _ _ _ _ _ | ruleCM h₂ _ _ _ _ _ _ _ | ruleCMC h₂ _ _ _ _ _ _ _
    | ruleCKCEM h₂ _ _ _ _ _ _ _ _ _ | ruleCKCEMID h₂ _ _ _ _ _ _ _ _ _ =>
      exact False.elim (by
        cases G <;> first | exact Bool.false_ne_true hK₁ | exact Bool.false_ne_true h₂)
    | _ => simp [IsLeftActive] at ha₂
  | ruleCKCEM hK₁ lI₁ lJ₁ φ₁ ψ₁ ps₁ ps₂ ps₃ ps₄ p₅ =>
    cases d₂ with
    | ruleCKCEM _ lI₂ lJ₂ φ₂ ψ₂ qs₁ qs₂ qs₃ qs₄ q₅ =>
      exact mix_ckcem_aux mixM cutM₁ (fun _ ↦ 0) (fun _ ↦ Multiset.zero_le _)
        (fun _ _ _ _ _ _ _ _ h ↦ h)
        (fun lI lJ φ₀ ψ₀ h₁ h₂ h₃ h₄ h₅ ↦ ruleCKCEM hK₁ lI lJ h₁ h₂ h₃ h₄ (by simpa using h₅))
        hS₁ hS₂ ha₁ ha₂ (fun p hp ↦ ⟨ps₁ p hp⟩) (fun p hp ↦ ⟨ps₂ p hp⟩) (fun p hp ↦ ⟨ps₃ p hp⟩)
        (fun p hp ↦ ⟨ps₄ p hp⟩) (by simpa using ⟨p₅⟩) (fun p hp ↦ ⟨qs₁ p hp⟩)
        (fun p hp ↦ ⟨qs₂ p hp⟩) (fun p hp ↦ ⟨qs₃ p hp⟩) (fun p hp ↦ ⟨qs₄ p hp⟩)
        (by simpa using ⟨q₅⟩)
    | ruleCE h₂ _ _ _ _ _ _ _ _ | ruleCM h₂ _ _ _ _ _ _ _ | ruleCMC h₂ _ _ _ _ _ _ _
    | ruleCKID h₂ _ _ _ _ _ _ | ruleCKCEMID h₂ _ _ _ _ _ _ _ _ _ =>
      exact False.elim (by
        cases G <;> first | exact Bool.false_ne_true hK₁ | exact Bool.false_ne_true h₂)
    | _ => simp [IsLeftActive] at ha₂
  | ruleCKCEMID hK₁ lI₁ lJ₁ φ₁ ψ₁ ps₁ ps₂ ps₃ ps₄ p₅ =>
    cases d₂ with
    | ruleCKCEMID _ lI₂ lJ₂ φ₂ ψ₂ qs₁ qs₂ qs₃ qs₄ q₅ =>
      exact mix_ckcem_aux mixM cutM₁ (fun φ ↦ {φ}) (fun _ ↦ le_rfl)
        (fun a b ha hb hab Γ Δ hsm h ↦ by
          simpa [Multiset.singleton_add] using cutM (seqMaxWeight_lt_singleton ha hb)
            (by simpa [Multiset.singleton_add] using hsm) hab
            (by simpa [Multiset.singleton_add] using h))
        (fun lI lJ φ₀ ψ₀ h₁ h₂ h₃ h₄ h₅ ↦
          ruleCKCEMID hK₁ lI lJ h₁ h₂ h₃ h₄ (by simpa [Multiset.singleton_add] using h₅))
        hS₁ hS₂ ha₁ ha₂ (fun p hp ↦ ⟨ps₁ p hp⟩) (fun p hp ↦ ⟨ps₂ p hp⟩) (fun p hp ↦ ⟨ps₃ p hp⟩)
        (fun p hp ↦ ⟨ps₄ p hp⟩) (by simpa [Multiset.singleton_add] using ⟨p₅⟩)
        (fun p hp ↦ ⟨qs₁ p hp⟩) (fun p hp ↦ ⟨qs₂ p hp⟩) (fun p hp ↦ ⟨qs₃ p hp⟩)
        (fun p hp ↦ ⟨qs₄ p hp⟩) (by simpa [Multiset.singleton_add] using ⟨q₅⟩)
    | ruleCE h₂ _ _ _ _ _ _ _ _ | ruleCM h₂ _ _ _ _ _ _ _ | ruleCMC h₂ _ _ _ _ _ _ _
    | ruleCKID h₂ _ _ _ _ _ _ | ruleCKCEM h₂ _ _ _ _ _ _ _ _ _ =>
      exact False.elim (by
        cases G <;> first | exact Bool.false_ne_true hK₁ | exact Bool.false_ne_true h₂)
    | _ => simp [IsLeftActive] at ha₂
  | _ => simp [IsRightActive] at ha₁

private lemma ne_of_weight_lt {α : Type u} {k : LogicKind} {φ ψ : Form α k}
    (h : φ.weight < ψ.weight) : φ ≠ ψ :=
  fun heq ↦ h.ne (congrArg Form.weight heq)

private lemma mix_aux [DecidableEq α] {k : LogicKind} (G : SequentSystem k) :
    ∀ M w h : ℕ, ∀ {S₁ S₂ : Sequent α k} (d₁ : SequentDeriv G S₁) (d₂ : SequentDeriv G S₂)
      {φ : Form α k}, seqMaxWeight S₁ ≤ M → seqMaxWeight S₂ ≤ M → φ.weight ≤ w →
      d₁.height + d₂.height ≤ h →
      SequentProves G ⟨S₁.antecedent + S₂.antecedent.filter (· ≠ φ),
        S₁.succedent.filter (· ≠ φ) + S₂.succedent⟩ := by
  intro M; induction M using Nat.strong_induction_on with
  | ind M ihM =>
    intro w; induction w using Nat.strong_induction_on with
    | ind w ihW =>
      intro h; induction h using Nat.strong_induction_on with
      | ind h ihH =>
        intro S₁ S₂ d₁ d₂ φ hS₁ hS₂ hφ hh
        have mixM : ∀ {T₁ T₂ : Sequent α k} (ψ : Form α k),
            seqMaxWeight T₁ < M → seqMaxWeight T₂ < M → SequentProves G T₁ → SequentProves G T₂ →
            SequentProves G ⟨T₁.antecedent + T₂.antecedent.filter (· ≠ ψ),
              T₁.succedent.filter (· ≠ ψ) + T₂.succedent⟩ := by
          intro T₁ T₂ ψ hT₁ hT₂ ⟨e₁⟩ ⟨e₂⟩
          exact ihM (max (seqMaxWeight T₁) (seqMaxWeight T₂)) (max_lt hT₁ hT₂)
            ψ.weight (e₁.height + e₂.height) e₁ e₂ (le_max_left _ _) (le_max_right _ _)
            le_rfl le_rfl
        have cutM : ∀ {ψ : Form α k} {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form α k)},
            seqMaxWeight ⟨Γ₁, ψ ::ₘ Δ₁⟩ < M → seqMaxWeight ⟨ψ ::ₘ Γ₂, Δ₂⟩ < M →
            SequentProves G ⟨Γ₁, ψ ::ₘ Δ₁⟩ → SequentProves G ⟨ψ ::ₘ Γ₂, Δ₂⟩ →
            SequentProves G ⟨Γ₁ + Γ₂, Δ₁ + Δ₂⟩ := fun hT₁ hT₂ p₁ p₂ ↦
          weaken_of_le (add_le_add le_rfl (filter_cons_ne_le _ _))
            (add_le_add (filter_cons_ne_le _ _) le_rfl) (mixM _ hT₁ hT₂ p₁ p₂)
        have cutW : ∀ {ψ : Form α k} {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form α k)},
            ψ.weight < w → seqMaxWeight ⟨Γ₁, ψ ::ₘ Δ₁⟩ ≤ M → seqMaxWeight ⟨ψ ::ₘ Γ₂, Δ₂⟩ ≤ M →
            SequentProves G ⟨Γ₁, ψ ::ₘ Δ₁⟩ → SequentProves G ⟨ψ ::ₘ Γ₂, Δ₂⟩ →
            SequentProves G ⟨Γ₁ + Γ₂, Δ₁ + Δ₂⟩ := fun hψ hT₁ hT₂ ⟨e₁⟩ ⟨e₂⟩ ↦
          weaken_of_le (add_le_add le_rfl (filter_cons_ne_le _ _))
            (add_le_add (filter_cons_ne_le _ _) le_rfl)
            (ihW _ hψ (e₁.height + e₂.height) e₁ e₂ hT₁ hT₂ le_rfl le_rfl)
        by_cases ha₁ : IsRightActive d₁ φ
        swap; · exact mix_step_left (fun h' hh' {_ _} d₁' d₂' ↦ ihH h' hh' d₁' d₂')
                  d₁ d₂ hS₁ hS₂ hφ hh ha₁
        by_cases ha₂ : IsLeftActive d₂ φ
        swap; · exact mix_step_right (fun h' hh' {_ _} d₁' d₂' ↦ ihH h' hh' d₁' d₂')
                  d₁ d₂ hS₁ hS₂ hφ hh ha₂
        cases φ with
        | atom _ | bot => cases d₁ <;> simp [IsRightActive] at ha₁
        | box C => exact mix_modal_principal cutM mixM d₁ d₂ hS₁ hS₂ ha₁ ha₂
        | cond C D => exact mix_cond_principal cutM mixM d₁ d₂ hS₁ hS₂ ha₁ ha₂
        | and A B =>
          cases d₁ with
          | andR A₁ B₁ Γ₁ Δ₁ d₁A d₁B =>
            obtain ⟨rfl, rfl⟩ := Form.and.inj ha₁
            cases d₂ with
            | andL A₂ B₂ Γ₂ Δ₂ d₂' =>
              obtain ⟨rfl, rfl⟩ := Form.and.inj ha₂
              let d₁₀ : SequentDeriv G ⟨Γ₁, A.and B ::ₘ Δ₁⟩ := .andR A B Γ₁ Δ₁ d₁A d₁B
              let d₂₀ : SequentDeriv G ⟨A.and B ::ₘ Γ₂, Δ₂⟩ := .andL A B Γ₂ Δ₂ d₂'
              have hAw := lt_of_lt_of_le (Form.weight_lt_and_left A B) hφ
              have hBw := lt_of_lt_of_le (Form.weight_lt_and_right A B) hφ
              have hA_M : A.weight ≤ M := le_trans (Form.weight_lt_and_left A B).le
                ((weight_le_seqMaxWeight_right (S := ⟨Γ₁, A.and B ::ₘ Δ₁⟩) (by simp)).trans hS₁)
              have hB_M : B.weight ≤ M := le_trans (Form.weight_lt_and_right A B).le
                ((weight_le_seqMaxWeight_right (S := ⟨Γ₁, A.and B ::ₘ Δ₁⟩) (by simp)).trans hS₁)
              have hAne := ne_of_weight_lt (Form.weight_lt_and_left A B)
              have hBne := ne_of_weight_lt (Form.weight_lt_and_right A B)
              have hh' : (1 + max d₁A.height d₁B.height) + (1 + d₂'.height) ≤ h := hh
              have hht : d₁A.height + d₂₀.height < h ∧ d₁B.height + d₂₀.height < h ∧
                  d₁₀.height + d₂'.height < h := by
                change d₁A.height + (1 + d₂'.height) < h ∧ d₁B.height + (1 + d₂'.height) < h ∧
                  (1 + max d₁A.height d₁B.height) + d₂'.height < h; omega
              let Γ' := Γ₁ + Γ₂.filter (· ≠ A.and B); let Δ' := Δ₁.filter (· ≠ A.and B) + Δ₂
              have hA : SequentProves G ⟨Γ', A ::ₘ Δ'⟩ := by
                have t := ihH _ hht.1 d₁A d₂₀ (smw_unR (Form.weight_lt_and_left A B).le hS₁)
                  hS₂ hφ le_rfl
                dsimp only at t
                simpa [filter_cons_ne_of_ne _ hAne, filter_cons_ne_self, Multiset.cons_add] using t
              have hB : SequentProves G ⟨Γ', B ::ₘ Δ'⟩ := by
                have t := ihH _ hht.2.1 d₁B d₂₀ (smw_unR (Form.weight_lt_and_right A B).le hS₁)
                  hS₂ hφ le_rfl
                dsimp only at t
                simpa [filter_cons_ne_of_ne _ hBne, filter_cons_ne_self, Multiset.cons_add] using t
              have hAB : SequentProves G ⟨A ::ₘ B ::ₘ Γ', Δ'⟩ := by
                have t := ihH _ hht.2.2 d₁₀ d₂' hS₁ (smw_binL (Form.weight_lt_and_left A B).le
                  (Form.weight_lt_and_right A B).le hS₂) hφ le_rfl
                dsimp only at t
                simpa [filter_cons_ne_of_ne _ hAne, filter_cons_ne_of_ne _ hBne,
                  filter_cons_ne_self, Multiset.add_cons] using t
              have hΓΔ := smw_mix_LR hS₁ hS₂
              dsimp only
              rw [filter_cons_ne_self (A.and B) Γ₂, filter_cons_ne_self (A.and B) Δ₁]
              have hAΓ := contract_add_cons_left (cutW hBw (seqMaxWeight_cons_right_le hB_M hΓΔ)
                (seqMaxWeight_cons_left_le hB_M (seqMaxWeight_cons_left_le hA_M hΓΔ))
                hB (Multiset.cons_swap A B Γ' ▸ hAB))
              exact contract_add_self (cutW hAw (seqMaxWeight_cons_right_le hA_M hΓΔ)
                (seqMaxWeight_cons_left_le hA_M hΓΔ) hA hAΓ)
            | _ => simp [IsLeftActive] at ha₂
          | _ => simp [IsRightActive] at ha₁
        | or A B =>
          cases d₁ with
          | orR A₁ B₁ Γ₁ Δ₁ d₁' =>
            obtain ⟨rfl, rfl⟩ := Form.or.inj ha₁
            cases d₂ with
            | orL A₂ B₂ Γ₂ Δ₂ d₂A d₂B =>
              obtain ⟨rfl, rfl⟩ := Form.or.inj ha₂
              let d₁₀ : SequentDeriv G ⟨Γ₁, A.or B ::ₘ Δ₁⟩ := .orR A B Γ₁ Δ₁ d₁'
              let d₂₀ : SequentDeriv G ⟨A.or B ::ₘ Γ₂, Δ₂⟩ := .orL A B Γ₂ Δ₂ d₂A d₂B
              have hAw := lt_of_lt_of_le (Form.weight_lt_or_left A B) hφ
              have hBw := lt_of_lt_of_le (Form.weight_lt_or_right A B) hφ
              have hA_M : A.weight ≤ M := le_trans (Form.weight_lt_or_left A B).le
                ((weight_le_seqMaxWeight_right (S := ⟨Γ₁, A.or B ::ₘ Δ₁⟩) (by simp)).trans hS₁)
              have hB_M : B.weight ≤ M := le_trans (Form.weight_lt_or_right A B).le
                ((weight_le_seqMaxWeight_right (S := ⟨Γ₁, A.or B ::ₘ Δ₁⟩) (by simp)).trans hS₁)
              have hAne := ne_of_weight_lt (Form.weight_lt_or_left A B)
              have hBne := ne_of_weight_lt (Form.weight_lt_or_right A B)
              have hh' : (1 + d₁'.height) + (1 + max d₂A.height d₂B.height) ≤ h := hh
              have hht : d₁'.height + d₂₀.height < h ∧ d₁₀.height + d₂A.height < h ∧
                  d₁₀.height + d₂B.height < h := by
                change d₁'.height + (1 + max d₂A.height d₂B.height) < h ∧
                  (1 + d₁'.height) + d₂A.height < h ∧ (1 + d₁'.height) + d₂B.height < h; omega
              let Γ' := Γ₁ + Γ₂.filter (· ≠ A.or B); let Δ' := Δ₁.filter (· ≠ A.or B) + Δ₂
              have hAB : SequentProves G ⟨Γ', A ::ₘ B ::ₘ Δ'⟩ := by
                have t := ihH _ hht.1 d₁' d₂₀ (smw_binR (Form.weight_lt_or_left A B).le
                  (Form.weight_lt_or_right A B).le hS₁) hS₂ hφ le_rfl
                dsimp only at t
                simpa [filter_cons_ne_of_ne _ hAne, filter_cons_ne_of_ne _ hBne,
                  filter_cons_ne_self, Multiset.cons_add] using t
              have hA : SequentProves G ⟨A ::ₘ Γ', Δ'⟩ := by
                have t := ihH _ hht.2.1 d₁₀ d₂A hS₁ (smw_unL (Form.weight_lt_or_left A B).le hS₂)
                  hφ le_rfl
                dsimp only at t
                simpa [filter_cons_ne_of_ne _ hAne, filter_cons_ne_self, Multiset.add_cons] using t
              have hB : SequentProves G ⟨B ::ₘ Γ', Δ'⟩ := by
                have t := ihH _ hht.2.2 d₁₀ d₂B hS₁ (smw_unL (Form.weight_lt_or_right A B).le hS₂)
                  hφ le_rfl
                dsimp only at t
                simpa [filter_cons_ne_of_ne _ hBne, filter_cons_ne_self, Multiset.add_cons] using t
              have hΓΔ := smw_mix_LR hS₁ hS₂
              dsimp only
              rw [filter_cons_ne_self (A.or B) Γ₂, filter_cons_ne_self (A.or B) Δ₁]
              have hcutB : SequentProves G ⟨Γ' + Γ', Δ' + (A ::ₘ Δ')⟩ := by
                simpa [Multiset.cons_add, Multiset.add_cons] using cutW hBw
                  (seqMaxWeight_cons_right_le hB_M (seqMaxWeight_cons_right_le hA_M hΓΔ))
                  (seqMaxWeight_cons_left_le hB_M hΓΔ) (Multiset.cons_swap A B Δ' ▸ hAB) hB
              have hAΔ := contract_add_cons_right hcutB
              exact contract_add_self (cutW hAw (seqMaxWeight_cons_right_le hA_M hΓΔ)
                (seqMaxWeight_cons_left_le hA_M hΓΔ) hAΔ hA)
            | _ => simp [IsLeftActive] at ha₂
          | _ => simp [IsRightActive] at ha₁
        | imp A B =>
          cases d₁ with
          | impR A₁ B₁ Γ₁ Δ₁ d₁' =>
            obtain ⟨rfl, rfl⟩ := Form.imp.inj ha₁
            cases d₂ with
            | impL A₂ B₂ Γ₂ Δ₂ d₂A d₂B =>
              obtain ⟨rfl, rfl⟩ := Form.imp.inj ha₂
              let d₁₀ : SequentDeriv G ⟨Γ₁, A.imp B ::ₘ Δ₁⟩ := .impR A B Γ₁ Δ₁ d₁'
              let d₂₀ : SequentDeriv G ⟨A.imp B ::ₘ Γ₂, Δ₂⟩ := .impL A B Γ₂ Δ₂ d₂A d₂B
              have hAw := lt_of_lt_of_le (Form.weight_lt_imp_left A B) hφ
              have hBw := lt_of_lt_of_le (Form.weight_lt_imp_right A B) hφ
              have hA_M : A.weight ≤ M := le_trans (Form.weight_lt_imp_left A B).le
                ((weight_le_seqMaxWeight_right (S := ⟨Γ₁, A.imp B ::ₘ Δ₁⟩) (by simp)).trans hS₁)
              have hB_M : B.weight ≤ M := le_trans (Form.weight_lt_imp_right A B).le
                ((weight_le_seqMaxWeight_right (S := ⟨Γ₁, A.imp B ::ₘ Δ₁⟩) (by simp)).trans hS₁)
              have hBne := ne_of_weight_lt (Form.weight_lt_imp_right A B)
              have hh' : (1 + d₁'.height) + (1 + max d₂A.height d₂B.height) ≤ h := hh
              have hht : d₁₀.height + d₂A.height < h ∧ d₁₀.height + d₂B.height < h ∧
                  d₁'.height + d₂₀.height < h := by
                change (1 + d₁'.height) + d₂A.height < h ∧ (1 + d₁'.height) + d₂B.height < h ∧
                  d₁'.height + (1 + max d₂A.height d₂B.height) < h; omega
              let Γ' := Γ₁ + Γ₂.filter (· ≠ A.imp B); let Δ' := Δ₁.filter (· ≠ A.imp B) + Δ₂
              have h₁ : SequentProves G ⟨Γ', A ::ₘ Δ'⟩ := by
                have t := ihH _ hht.1 d₁₀ d₂A hS₁ (smw_impL_left hS₂) hφ le_rfl
                dsimp only at t; simpa [filter_cons_ne_self, Multiset.add_cons] using t
              have h₂ : SequentProves G ⟨B ::ₘ Γ', Δ'⟩ := by
                have t := ihH _ hht.2.1 d₁₀ d₂B hS₁
                  (smw_unL (Form.weight_lt_imp_right A B).le hS₂) hφ le_rfl
                dsimp only at t
                simpa [filter_cons_ne_of_ne _ hBne, filter_cons_ne_self, Multiset.add_cons] using t
              have hAB : SequentProves G ⟨A ::ₘ Γ', B ::ₘ Δ'⟩ := by
                have t := ihH _ hht.2.2 d₁' d₂₀ (smw_impR hS₁) hS₂ hφ le_rfl
                dsimp only at t
                simpa [filter_cons_ne_of_ne _ hBne, filter_cons_ne_self, Multiset.cons_add] using t
              have hΓΔ := smw_mix_LR hS₁ hS₂
              dsimp only
              rw [filter_cons_ne_self (A.imp B) Γ₂, filter_cons_ne_self (A.imp B) Δ₁]
              have hBΔ := contract_add_cons_right (cutW hAw (seqMaxWeight_cons_right_le hA_M hΓΔ)
                (seqMaxWeight_cons_left_le hA_M (seqMaxWeight_cons_right_le hB_M hΓΔ)) h₁ hAB)
              exact contract_add_self (cutW hBw (seqMaxWeight_cons_right_le hB_M hΓΔ)
                (seqMaxWeight_cons_left_le hB_M hΓΔ) hBΔ h₂)
            | _ => simp [IsLeftActive] at ha₂
          | _ => simp [IsRightActive] at ha₁

end MixAux

section CutRules

variable {α : Type u} {k : LogicKind} {G : SequentSystem k}

/-- Gentzen's multi-cut (mix) rule, admissible in every calculus `G`. -/
theorem mix (φ : Form α k) [hdec : DecidablePred (· ≠ φ)] {S₁ S₂ : Sequent α k}
    (h₁ : SequentProves G S₁) (h₂ : SequentProves G S₂) :
    SequentProves G ⟨S₁.antecedent + S₂.antecedent.filter (· ≠ φ),
      S₁.succedent.filter (· ≠ φ) + S₂.succedent⟩ := by
  classical
  obtain ⟨d₁⟩ := h₁; obtain ⟨d₂⟩ := h₂
  have hm := mix_aux G (max (seqMaxWeight S₁) (seqMaxWeight S₂)) φ.weight (d₁.height + d₂.height)
    d₁ d₂ (le_max_left _ _) (le_max_right _ _) le_rfl le_rfl
  convert hm

/-- Admissibility of the cut rule (`Theorem \ref{thmcutadmll}`): if
$G \vdash \Gamma_1 \Rightarrow \varphi, \Delta_1$ and
$G \vdash \varphi, \Gamma_2 \Rightarrow \Delta_2$, then
$G \vdash \Gamma_1, \Gamma_2 \Rightarrow \Delta_1, \Delta_2$. -/
theorem cut {φ : Form α k} {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form α k)}
    (h₁ : SequentProves G ⟨Γ₁, φ ::ₘ Δ₁⟩) (h₂ : SequentProves G ⟨φ ::ₘ Γ₂, Δ₂⟩) :
    SequentProves G ⟨Γ₁ + Γ₂, Δ₁ + Δ₂⟩ := by
  classical
  exact weaken_of_le
    (add_le_add le_rfl
      (by rw [Multiset.filter_cons_of_neg _ (by simp)]; exact Multiset.filter_le _ _))
    (add_le_add
      (by rw [Multiset.filter_cons_of_neg _ (by simp)]; exact Multiset.filter_le _ _) le_rfl)
    (mix φ h₁ h₂)

/-- Cut on a single formula between arbitrary side contexts. -/
theorem cut_single {φ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h₁ : SequentProves G ⟨Γ, {φ}⟩) (h₂ : SequentProves G ⟨{φ}, Δ⟩) :
    SequentProves G ⟨Γ, Δ⟩ := by
  simpa using cut h₁ h₂

/-- Transitivity of single-formula sequent derivability via cut. -/
theorem cut_singleton {φ ψ χ : Form α k}
    (h₁ : SequentProves G ⟨{φ}, {ψ}⟩) (h₂ : SequentProves G ⟨{ψ}, {χ}⟩) :
    SequentProves G ⟨{φ}, {χ}⟩ := by
  simpa using cut h₁ h₂

/-- Left-unit cut eliminating an unconditionally provable assumption. -/
theorem cut_left_single {φ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h₁ : SequentProves G ⟨0, {φ}⟩) (h₂ : SequentProves G ⟨φ ::ₘ Γ, Δ⟩) :
    SequentProves G ⟨Γ, Δ⟩ := by
  simpa using cut h₁ h₂

/-- Right-unit cut eliminating a refutable conclusion formula. -/
theorem cut_right_single {φ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h₁ : SequentProves G ⟨Γ, φ ::ₘ Δ⟩) (h₂ : SequentProves G ⟨{φ}, 0⟩) :
    SequentProves G ⟨Γ, Δ⟩ := by
  simpa using cut h₁ h₂

/-- Admissibility of modus ponens in sequent form via inversion and cut. -/
theorem cut_mp {φ ψ : Form α k}
    (h₁ : SequentProves G ⟨0, {φ.imp ψ}⟩) (h₂ : SequentProves G ⟨0, {φ}⟩) :
    SequentProves G ⟨0, {ψ}⟩ :=
  cut_single h₂ (inv_impR h₁)

/-- Transitivity of provable equivalence `φ.iff ψ` via inversion and cut. -/
theorem cut_iff_trans {φ ψ χ : Form α k}
    (h₁ : SequentProves G ⟨0, {φ.iff ψ}⟩) (h₂ : SequentProves G ⟨0, {ψ.iff χ}⟩) :
    SequentProves G ⟨0, {φ.iff χ}⟩ := by
  rw [Form.iff_def] at h₁ h₂ ⊢
  exact andR
    (impR (cut_singleton (inv_impR (inv_andR_left h₁)) (inv_impR (inv_andR_left h₂))))
    (impR (cut_singleton (inv_impR (inv_andR_right h₂)) (inv_impR (inv_andR_right h₁))))

end CutRules

end SequentProves

end Papers.arxiv_2208_05202
