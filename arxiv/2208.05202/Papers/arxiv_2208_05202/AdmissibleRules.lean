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
public import Papers.arxiv_2208_05202.Sequent

import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Replicate

/-!
# Propositional Inversions and Admissible Structural Rules

Admissibility of propositional inversions, $\bot$-elimination ( (ii)),
and contraction ( (i)) across all 17 modal and conditional sequent
calculi `SequentSystem k` from Sections 2.2 and 3 of Akbar Tabatabai, Iemhoff, and Jalali
(arXiv:2208.05202), proved under standard Lean axioms.

## Main declarations

- Weakening helper: `SequentProves.weaken_of_le`.
- Propositional inversions (`SequentProves`): `inv_andL`, `inv_andR_left`, `inv_andR_right`,
  `inv_orL_left`, `inv_orL_right`, `inv_orR`, `inv_impL_left`, `inv_impL_right`, `inv_impR`.
- $\bot$-elimination (`SequentProves`): `bot_elim`, `bot_elim_filter`.
- Contraction (`SequentProves`): `contractL`, `contractR`, `contractL_add`, `contractR_add`,
  `contractL_filter`, `contractR_filter`.

## Source correspondence

From `arXiv:2208.05202`
`Uniform_Lyndon_Interpolation_for_Basic_Non-normal_Modal_and_Conditional_Logics.tex`:
- Section 3 (lines 655–672, Lemma ): admissibility of contraction and
  $\bot$-elimination in all modal and conditional calculi.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2208_05202

/-! ### Private Multiset and List Helpers -/

section Helpers

private lemma exists_cons_of_cons_eq_cons {β : Type u} {p φ : β} {Γ' Γ : Multiset β}
    (hp : p ≠ φ) (h : p ::ₘ Γ' = φ ::ₘ Γ) : ∃ Γ₀, Γ = p ::ₘ Γ₀ ∧ Γ' = φ ::ₘ Γ₀ := by
  have hm : p ∈ φ ::ₘ Γ := h ▸ Multiset.mem_cons_self p Γ'
  simp only [Multiset.mem_cons, hp, false_or] at hm
  obtain ⟨Γ₀, rfl⟩ := Multiset.exists_cons_of_mem hm
  exact ⟨Γ₀, rfl, (Multiset.cons_inj_right p).mp (by simpa [Multiset.cons_swap] using h)⟩

private lemma exists_cons_of_cons_eq_cons_cons {β : Type u} {p φ : β} {Γ' Γ : Multiset β}
    (hp : p ≠ φ) (h : p ::ₘ Γ' = φ ::ₘ φ ::ₘ Γ) :
    ∃ Γ₀, Γ = p ::ₘ Γ₀ ∧ Γ' = φ ::ₘ φ ::ₘ Γ₀ := by
  obtain ⟨Γ₁, h₁, rfl⟩ := exists_cons_of_cons_eq_cons hp h
  obtain ⟨Γ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons hp.symm h₁
  exact ⟨Γ₀, rfl, rfl⟩

private lemma multiset_add_eq_cons_cons_of_not_mem {β : Type u} {φ : β}
    {Γ₀ s Γ : Multiset β} (hmem : φ ∉ Γ₀) (h : Γ₀ + s = φ ::ₘ φ ::ₘ Γ) :
    ∃ s', s = φ ::ₘ φ ::ₘ s' ∧ Γ = Γ₀ + s' := by
  obtain ⟨s₁, rfl⟩ := Multiset.exists_cons_of_mem
    ((Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self φ _)).resolve_left hmem)
  have h1 : Γ₀ + s₁ = φ ::ₘ Γ :=
    (Multiset.cons_inj_right φ).mp ((Multiset.add_cons φ Γ₀ s₁).symm.trans h)
  obtain ⟨s₂, rfl⟩ := Multiset.exists_cons_of_mem
    ((Multiset.mem_add.mp (h1 ▸ Multiset.mem_cons_self φ _)).resolve_left hmem)
  exact ⟨s₂, rfl,
    ((Multiset.cons_inj_right φ).mp ((Multiset.add_cons φ Γ₀ s₂).symm.trans h1)).symm⟩

private lemma multiset_eq_replicate_count_add_filter {β : Type u} (x : β) (s : Multiset β)
    [DecidablePred (· ≠ x)] : ∃ n : ℕ, s = Multiset.replicate n x + s.filter (· ≠ x) := by
  classical
  refine ⟨s.count x, ?_⟩; ext y
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  by_cases h : x = y <;> simp [h, Ne.symm]

private lemma list_erase_of_map_eq_cons {β : Type u} {γ : Type v}
    (f : β → γ) {φ : γ} {l : List β} {Γ : Multiset γ}
    (h : Multiset.ofList (l.map f) = φ ::ₘ Γ) :
    ∃ x ∈ l, f x = φ ∧ ∃ l' : List β, (∀ y ∈ l', y ∈ l) ∧
      Multiset.ofList (l'.map f) = Γ ∧ Multiset.ofList l = x ::ₘ Multiset.ofList l' := by
  classical
  have hmem : φ ∈ Multiset.ofList (l.map f) := h ▸ Multiset.mem_cons_self φ Γ
  rw [Multiset.mem_coe, List.mem_map] at hmem; obtain ⟨x, hx, rfl⟩ := hmem
  let l' := l.erase x
  have hl : Multiset.ofList l = x ::ₘ Multiset.ofList l' :=
    Multiset.coe_eq_coe.mpr (List.perm_cons_erase hx)
  have hlmap : Multiset.ofList (l.map f) = f x ::ₘ Multiset.ofList (l'.map f) := by
    change Multiset.map f (Multiset.ofList l) = f x ::ₘ Multiset.map f (Multiset.ofList l')
    rw [hl, Multiset.map_cons]
  exact ⟨x, hx, rfl, l', fun _ hz ↦ List.mem_of_mem_erase hz,
    (Multiset.cons_inj_right (f x)).mp (hlmap.symm.trans h), hl⟩

private lemma list_erase_of_map_eq_cons_cons {β : Type u} {γ : Type v}
    (f : β → γ) (hf : Function.Injective f) {φ : γ} {l : List β} {Γ : Multiset γ}
    (h : Multiset.ofList (l.map f) = φ ::ₘ φ ::ₘ Γ) :
    ∃ x ∈ l, f x = φ ∧ ∃ l' : List β, x ∈ l' ∧ l' ≠ [] ∧ (∀ y ∈ l', y ∈ l) ∧
      Multiset.ofList (l'.map f) = φ ::ₘ Γ ∧
        Multiset.ofList l = x ::ₘ Multiset.ofList l' := by
  obtain ⟨x, hx, rfl, l', hsub, hΓ', hl'⟩ := list_erase_of_map_eq_cons f h
  have hmem' : f x ∈ Multiset.ofList (l'.map f) := hΓ' ▸ Multiset.mem_cons_self (f x) Γ
  rw [Multiset.mem_coe, List.mem_map] at hmem'; obtain ⟨y, hy, hyx⟩ := hmem'
  rw [hf hyx] at hy
  exact ⟨x, hx, rfl, l', hy, List.ne_nil_of_mem hy, hsub, hΓ', hl'⟩

private def IsBoxOrCond {α : Type u} {k : LogicKind} : Form α k → Prop
  | .box _ | .cond _ _ => True | _ => False

@[simp] private lemma isBoxOrCond_box {α : Type u} (φ : Form α .modal) : IsBoxOrCond φ.box :=
  trivial
@[simp] private lemma isBoxOrCond_cond {α : Type u} (φ ψ : Form α .conditional) :
    IsBoxOrCond (φ.cond ψ) := trivial

private lemma swap_two {β : Type u} (a b : β) (s : Multiset β) :
    a ::ₘ b ::ₘ b ::ₘ s = b ::ₘ b ::ₘ a ::ₘ s := by
  rw [Multiset.cons_swap a b, Multiset.cons_swap a b]

private lemma swap3 {β : Type u} (a b c : β) (s : Multiset β) :
    a ::ₘ b ::ₘ c ::ₘ s = c ::ₘ a ::ₘ b ::ₘ s := by
  rw [Multiset.cons_swap b c, Multiset.cons_swap a c]

private lemma swap3_two {β : Type u} (a b c : β) (s : Multiset β) :
    a ::ₘ b ::ₘ c ::ₘ c ::ₘ s = c ::ₘ c ::ₘ a ::ₘ b ::ₘ s := by
  rw [swap_two b c, Multiset.cons_swap a c, Multiset.cons_swap a c]

end Helpers

namespace SequentProves

section InversionsAndContraction

variable {α : Type u} {k : LogicKind} {G : SequentSystem k}

/-! ### Weakening Helper and Propositional Inversion Lemmas -/

/-- Weakening from sub-multisets on both sides of a sequent. -/
theorem weaken_of_le {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form α k)}
    (hΓ : Γ₁ ≤ Γ₂) (hΔ : Δ₁ ≤ Δ₂) (h : SequentProves G ⟨Γ₁, Δ₁⟩) :
    SequentProves G ⟨Γ₂, Δ₂⟩ := by
  obtain ⟨Γ', rfl⟩ := Multiset.le_iff_exists_add.mp hΓ
  obtain ⟨Δ', rfl⟩ := Multiset.le_iff_exists_add.mp hΔ
  simpa [Sequent.comp_def] using weaken h ⟨Γ', Δ'⟩

private lemma inv_left_aux {P : Form α k} (hAtom : ∀ a, P ≠ .atom a) (hBot : P ≠ .bot)
    (hMC : ¬ IsBoxOrCond P) (Γ_out Δ_out : Multiset (Form α k))
    (hAnd : ∀ A B Γ' Δ', P = A.and B →
      SequentProves G ⟨A ::ₘ B ::ₘ Γ', Δ'⟩ → SequentProves G ⟨Γ_out + Γ', Δ_out + Δ'⟩)
    (hOr : ∀ A B Γ' Δ', P = A.or B → SequentProves G ⟨A ::ₘ Γ', Δ'⟩ →
      SequentProves G ⟨B ::ₘ Γ', Δ'⟩ → SequentProves G ⟨Γ_out + Γ', Δ_out + Δ'⟩)
    (hImp : ∀ A B Γ' Δ', P = A.imp B → SequentProves G ⟨Γ', A ::ₘ Δ'⟩ →
      SequentProves G ⟨B ::ₘ Γ', Δ'⟩ → SequentProves G ⟨Γ_out + Γ', Δ_out + Δ'⟩) :
    ∀ (n : ℕ) {S : Sequent α k} (d : SequentDeriv G S), d.height ≤ n →
      ∀ {Γ Δ : Multiset (Form α k)}, S = ⟨P ::ₘ Γ, Δ⟩ →
      SequentProves G ⟨Γ_out + Γ, Δ_out + Δ⟩ := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S d hd Γ Δ hS
    cases d with
    | ax a Γ' Δ' =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      obtain ⟨Γ₀, rfl, _⟩ := exists_cons_of_cons_eq_cons (hAtom a).symm hA
      rw [Multiset.add_cons, Multiset.add_cons]; exact ax a (Γ_out + Γ₀) (Δ_out + Δ')
    | botL Γ' Δ' =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      obtain ⟨Γ₀, rfl, _⟩ := exists_cons_of_cons_eq_cons hBot.symm hA
      rw [Multiset.add_cons]; exact botL (Γ_out + Γ₀) (Δ_out + Δ')
    | andL A B Γ' Δ' d₁ =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      by_cases heq : A.and B = P
      · obtain rfl : Γ' = Γ := (Multiset.cons_inj_right P).mp (by simpa [heq] using hA)
        exact hAnd A B Γ' Δ' heq.symm ⟨d₁⟩
      · obtain ⟨Γ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons heq hA
        have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
          (Sequent.ext (swap3 A B P Γ₀) rfl)
        rw [Multiset.add_cons]
        exact andL (by rw [← Multiset.add_cons, ← Multiset.add_cons]; exact h1)
    | andR A B Γ' Δ' d₁ d₂ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      rw [Multiset.add_cons]
      exact andR (by rw [← Multiset.add_cons]; exact ih _ hh.1 d₁ le_rfl rfl)
        (by rw [← Multiset.add_cons]; exact ih _ hh.2 d₂ le_rfl rfl)
    | orL A B Γ' Δ' d₁ d₂ =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      by_cases heq : A.or B = P
      · obtain rfl : Γ' = Γ := (Multiset.cons_inj_right P).mp (by simpa [heq] using hA)
        exact hOr A B Γ' Δ' heq.symm ⟨d₁⟩ ⟨d₂⟩
      · obtain ⟨Γ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons heq hA
        have hh : d₁.height < n ∧ d₂.height < n := by
          have : 1 + max d₁.height d₂.height ≤ n := hd; omega
        have h1 := ih _ hh.1 d₁ le_rfl (Sequent.ext (Multiset.cons_swap A P Γ₀) rfl)
        have h2 := ih _ hh.2 d₂ le_rfl (Sequent.ext (Multiset.cons_swap B P Γ₀) rfl)
        rw [Multiset.add_cons]
        exact orL (by rw [← Multiset.add_cons]; exact h1) (by rw [← Multiset.add_cons]; exact h2)
    | orR A B Γ' Δ' d₁ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS
      have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl rfl
      rw [Multiset.add_cons]; exact orR (by rw [← Multiset.add_cons, ← Multiset.add_cons]; exact h1)
    | impL A B Γ' Δ' d₁ d₂ =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      by_cases heq : A.imp B = P
      · obtain rfl : Γ' = Γ := (Multiset.cons_inj_right P).mp (by simpa [heq] using hA)
        exact hImp A B Γ' Δ' heq.symm ⟨d₁⟩ ⟨d₂⟩
      · obtain ⟨Γ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons heq hA
        have hh : d₁.height < n ∧ d₂.height < n := by
          have : 1 + max d₁.height d₂.height ≤ n := hd; omega
        have h1 := ih _ hh.1 d₁ le_rfl rfl
        have h2 := ih _ hh.2 d₂ le_rfl (Sequent.ext (Multiset.cons_swap B P Γ₀) rfl)
        rw [Multiset.add_cons]
        exact impL (by rw [← Multiset.add_cons]; exact h1) (by rw [← Multiset.add_cons]; exact h2)
    | impR A B Γ' Δ' d₁ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS
      have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
        (Sequent.ext (Multiset.cons_swap A P Γ) rfl)
      rw [Multiset.add_cons]
      exact impR (by rw [← Multiset.add_cons, ← Multiset.add_cons]; exact h1)
    | weakL hG A Γ' Δ' d₁ =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      by_cases heq : A = P
      · obtain rfl : Γ' = Γ := (Multiset.cons_inj_right P).mp (by simpa [heq] using hA)
        exact weaken_of_le (Multiset.le_add_left _ _) (Multiset.le_add_left _ _) ⟨d₁⟩
      · obtain ⟨Γ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons heq hA
        rw [Multiset.add_cons]
        exact weakL hG A (ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl rfl)
    | weakR hG A Γ' Δ' d₁ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS; rw [Multiset.add_cons]
      exact weakR hG A (ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl rfl)
    | ruleEC hEC l hl ψ Γ₀ Δ₀ p qs =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      have hm : P ∈ Γ₀ + Multiset.ofList (l.map Form.box) := hA ▸ Multiset.mem_cons_self P Γ
      rw [Multiset.mem_add, Multiset.mem_coe, List.mem_map] at hm
      rcases hm with hm | ⟨x, _, rfl⟩
      · obtain ⟨Γ₀', rfl⟩ := Multiset.exists_cons_of_mem hm
        have hΓ : Γ₀' + Multiset.ofList (l.map Form.box) = Γ :=
          (Multiset.cons_inj_right P).mp ((Multiset.cons_add P Γ₀' _).symm.trans hA)
        subst hΓ; rw [← add_assoc, Multiset.add_cons]
        exact ruleEC hEC l hl (Γ_out + Γ₀') (Δ_out + Δ₀) ⟨p⟩ fun φ hφ ↦ ⟨qs φ hφ⟩
      · exact False.elim (hMC (isBoxOrCond_box x))
    | ruleNW hNW ψ Γ₀ Δ₀ p =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS; rw [Multiset.add_cons]
      exact ruleNW hNW (Γ_out + Γ) (Δ_out + Δ₀) ⟨p⟩
    | ruleE _ φ _ _ _ | ruleM _ φ _ _ | ruleCE _ _ φ _ _ _ _ _ _ | ruleCM _ _ φ _ _ _ _ _ =>
      obtain ⟨hA, _⟩ := Sequent.mk.inj hS
      have hm : P ∈ ({_} : Multiset (Form α _)) := hA ▸ Multiset.mem_cons_self P Γ
      rw [Multiset.mem_singleton] at hm; subst hm; exact False.elim (hMC (by simp))
    | ruleN _ _ _ | ruleCN _ _ _ _ =>
      obtain ⟨hA, _⟩ := Sequent.mk.inj hS; exact False.elim (Multiset.cons_ne_zero hA.symm)
    | ruleMC _ l _ _ _ =>
      obtain ⟨hA, _⟩ := Sequent.mk.inj hS
      have hm : P ∈ Multiset.ofList (l.map Form.box) := hA ▸ Multiset.mem_cons_self P Γ
      rw [Multiset.mem_coe, List.mem_map] at hm
      obtain ⟨x, _, rfl⟩ := hm; exact False.elim (hMC (isBoxOrCond_box x))
    | ruleCMC _ l _ _ _ _ _ _ | ruleCKID _ l _ _ _ _ _
    | ruleCKCEM _ l _ _ _ _ _ _ _ _ | ruleCKCEMID _ l _ _ _ _ _ _ _ _ =>
      obtain ⟨hA, _⟩ := Sequent.mk.inj hS
      have hm : P ∈ Multiset.ofList (l.map fun p ↦ p.1.cond p.2) :=
        hA ▸ Multiset.mem_cons_self P Γ
      rw [Multiset.mem_coe, List.mem_map] at hm
      obtain ⟨x, _, rfl⟩ := hm; exact False.elim (hMC (isBoxOrCond_cond x.1 x.2))

private lemma inv_right_aux {P : Form α k} (hAtom : ∀ a, P ≠ .atom a)
    (hMC : ¬ IsBoxOrCond P) (Γ_out Δ_out : Multiset (Form α k))
    (hAnd : ∀ A B Γ' Δ', P = A.and B → SequentProves G ⟨Γ', A ::ₘ Δ'⟩ →
      SequentProves G ⟨Γ', B ::ₘ Δ'⟩ → SequentProves G ⟨Γ_out + Γ', Δ_out + Δ'⟩)
    (hOr : ∀ A B Γ' Δ', P = A.or B →
      SequentProves G ⟨Γ', A ::ₘ B ::ₘ Δ'⟩ → SequentProves G ⟨Γ_out + Γ', Δ_out + Δ'⟩)
    (hImp : ∀ A B Γ' Δ', P = A.imp B →
      SequentProves G ⟨A ::ₘ Γ', B ::ₘ Δ'⟩ → SequentProves G ⟨Γ_out + Γ', Δ_out + Δ'⟩) :
    ∀ (n : ℕ) {S : Sequent α k} (d : SequentDeriv G S), d.height ≤ n →
      ∀ {Γ Δ : Multiset (Form α k)}, S = ⟨Γ, P ::ₘ Δ⟩ →
      SequentProves G ⟨Γ_out + Γ, Δ_out + Δ⟩ := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S d hd Γ Δ hS
    cases d with
    | ax a Γ' Δ' =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      obtain ⟨Δ₀, rfl, _⟩ := exists_cons_of_cons_eq_cons (hAtom a).symm hΔ
      rw [Multiset.add_cons, Multiset.add_cons]; exact ax a (Γ_out + Γ') (Δ_out + Δ₀)
    | botL Γ' Δ' =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS
      rw [Multiset.add_cons]; exact botL (Γ_out + Γ') (Δ_out + Δ)
    | andL A B Γ' Δ' d₁ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS
      have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl rfl
      rw [Multiset.add_cons]
      exact andL (by rw [← Multiset.add_cons, ← Multiset.add_cons]; exact h1)
    | andR A B Γ' Δ' d₁ d₂ =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      by_cases heq : A.and B = P
      · obtain rfl : Δ' = Δ := (Multiset.cons_inj_right P).mp (by simpa [heq] using hΔ)
        exact hAnd A B Γ' Δ' heq.symm ⟨d₁⟩ ⟨d₂⟩
      · obtain ⟨Δ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons heq hΔ
        have hh : d₁.height < n ∧ d₂.height < n := by
          have : 1 + max d₁.height d₂.height ≤ n := hd; omega
        have h1 := ih _ hh.1 d₁ le_rfl (Sequent.ext rfl (Multiset.cons_swap A P Δ₀))
        have h2 := ih _ hh.2 d₂ le_rfl (Sequent.ext rfl (Multiset.cons_swap B P Δ₀))
        rw [Multiset.add_cons]
        exact andR (by rw [← Multiset.add_cons]; exact h1) (by rw [← Multiset.add_cons]; exact h2)
    | orL A B Γ' Δ' d₁ d₂ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      rw [Multiset.add_cons]
      exact orL (by rw [← Multiset.add_cons]; exact ih _ hh.1 d₁ le_rfl rfl)
        (by rw [← Multiset.add_cons]; exact ih _ hh.2 d₂ le_rfl rfl)
    | orR A B Γ' Δ' d₁ =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      by_cases heq : A.or B = P
      · obtain rfl : Δ' = Δ := (Multiset.cons_inj_right P).mp (by simpa [heq] using hΔ)
        exact hOr A B Γ' Δ' heq.symm ⟨d₁⟩
      · obtain ⟨Δ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons heq hΔ
        have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
          (Sequent.ext rfl (swap3 A B P Δ₀))
        rw [Multiset.add_cons]
        exact orR (by rw [← Multiset.add_cons, ← Multiset.add_cons]; exact h1)
    | impL A B Γ' Δ' d₁ d₂ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      have h1 := ih _ hh.1 d₁ le_rfl (Sequent.ext rfl (Multiset.cons_swap A P Δ))
      have h2 := ih _ hh.2 d₂ le_rfl rfl
      rw [Multiset.add_cons]
      exact impL (by rw [← Multiset.add_cons]; exact h1) (by rw [← Multiset.add_cons]; exact h2)
    | impR A B Γ' Δ' d₁ =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      by_cases heq : A.imp B = P
      · obtain rfl : Δ' = Δ := (Multiset.cons_inj_right P).mp (by simpa [heq] using hΔ)
        exact hImp A B Γ' Δ' heq.symm ⟨d₁⟩
      · obtain ⟨Δ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons heq hΔ
        have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
          (Sequent.ext rfl (Multiset.cons_swap B P Δ₀))
        rw [Multiset.add_cons]
        exact impR (by rw [← Multiset.add_cons, ← Multiset.add_cons]; exact h1)
    | weakL hG A Γ' Δ' d₁ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS; rw [Multiset.add_cons]
      exact weakL hG A (ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl rfl)
    | weakR hG A Γ' Δ' d₁ =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      by_cases heq : A = P
      · obtain rfl : Δ' = Δ := (Multiset.cons_inj_right P).mp (by simpa [heq] using hΔ)
        exact weaken_of_le (Multiset.le_add_left _ _) (Multiset.le_add_left _ _) ⟨d₁⟩
      · obtain ⟨Δ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons heq hΔ
        rw [Multiset.add_cons]
        exact weakR hG A (ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl rfl)
    | ruleEC hEC l hl ψ Γ₀ Δ₀ p qs =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      have hne : ψ.box ≠ P := fun h ↦ hMC (h ▸ isBoxOrCond_box ψ)
      obtain ⟨Δ₀', rfl, _⟩ := exists_cons_of_cons_eq_cons hne hΔ
      rw [← add_assoc, Multiset.add_cons]
      exact ruleEC hEC l hl (Γ_out + Γ₀) (Δ_out + Δ₀') ⟨p⟩ fun φ hφ ↦ ⟨qs φ hφ⟩
    | ruleNW hNW ψ Γ₀ Δ₀ p =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      have hne : ψ.box ≠ P := fun h ↦ hMC (h ▸ isBoxOrCond_box ψ)
      obtain ⟨Δ₀', rfl, _⟩ := exists_cons_of_cons_eq_cons hne hΔ; rw [Multiset.add_cons]
      exact ruleNW hNW (Γ_out + Γ₀) (Δ_out + Δ₀') ⟨p⟩
    | ruleE _ _ ψ _ _ | ruleM _ _ ψ _ | ruleN _ ψ _ | ruleMC _ _ _ ψ _ =>
      obtain ⟨_, hΔ⟩ := Sequent.mk.inj hS
      have hm : P ∈ ({ψ.box} : Multiset (Form α .modal)) := hΔ ▸ Multiset.mem_cons_self P Δ
      rw [Multiset.mem_singleton] at hm; subst hm; exact False.elim (hMC (isBoxOrCond_box ψ))
    | ruleCE _ φ₀ _ ψ₀ _ _ _ _ _ | ruleCM _ φ₀ _ ψ₀ _ _ _ _
    | ruleCMC _ _ _ φ₀ ψ₀ _ _ _ | ruleCN _ φ₀ ψ₀ _ | ruleCKID _ _ φ₀ ψ₀ _ _ _ =>
      obtain ⟨_, hΔ⟩ := Sequent.mk.inj hS
      have hm : P ∈ ({φ₀.cond ψ₀} : Multiset (Form α .conditional)) :=
        hΔ ▸ Multiset.mem_cons_self P Δ
      rw [Multiset.mem_singleton] at hm; subst hm; exact False.elim (hMC (isBoxOrCond_cond φ₀ ψ₀))
    | ruleCKCEM _ _ lJ φ₀ ψ₀ _ _ _ _ _ | ruleCKCEMID _ _ lJ φ₀ ψ₀ _ _ _ _ _ =>
      obtain ⟨_, hΔ⟩ := Sequent.mk.inj hS
      have hm : P ∈ φ₀.cond ψ₀ ::ₘ Multiset.ofList (lJ.map fun p ↦ p.1.cond p.2) :=
        hΔ ▸ Multiset.mem_cons_self P Δ
      rw [Multiset.mem_cons, Multiset.mem_coe, List.mem_map] at hm
      rcases hm with rfl | ⟨x, _, rfl⟩
      · exact False.elim (hMC (isBoxOrCond_cond φ₀ ψ₀))
      · exact False.elim (hMC (isBoxOrCond_cond x.1 x.2))

/-- Inversion of $(L\land)$: if $\Gamma, \varphi \land \psi \Rightarrow \Delta$ is provable, then
so is $\Gamma, \varphi, \psi \Rightarrow \Delta$. -/
theorem inv_andL {φ ψ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨φ.and ψ ::ₘ Γ, Δ⟩) : SequentProves G ⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩ :=
  h.elim fun d ↦ by
    simpa using inv_left_aux (P := φ.and ψ) (fun _ hc ↦ by cases hc) (by intro hc; cases hc)
      (fun hc ↦ hc) {φ, ψ} 0
      (fun _ _ _ _ hEq h1 ↦ by cases hEq; exact weaken_of_le (by simp) (by simp) h1)
      (fun _ _ _ _ hEq ↦ by cases hEq) (fun _ _ _ _ hEq ↦ by cases hEq) d.height d le_rfl rfl

/-- Left inversion of $(R\land)$: if $\Gamma \Rightarrow \varphi \land \psi, \Delta$ is provable,
then so is $\Gamma \Rightarrow \varphi, \Delta$. -/
theorem inv_andR_left {φ ψ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, φ.and ψ ::ₘ Δ⟩) : SequentProves G ⟨Γ, φ ::ₘ Δ⟩ :=
  h.elim fun d ↦ by
    simpa using inv_right_aux (P := φ.and ψ) (fun _ hc ↦ by cases hc) (fun hc ↦ hc) 0 {φ}
      (fun _ _ _ _ hEq h1 _ ↦ by cases hEq; exact weaken_of_le (by simp) (by simp) h1)
      (fun _ _ _ _ hEq ↦ by cases hEq) (fun _ _ _ _ hEq ↦ by cases hEq) d.height d le_rfl rfl

/-- Right inversion of $(R\land)$: if $\Gamma \Rightarrow \varphi \land \psi, \Delta$ is provable,
then so is $\Gamma \Rightarrow \psi, \Delta$. -/
theorem inv_andR_right {φ ψ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, φ.and ψ ::ₘ Δ⟩) : SequentProves G ⟨Γ, ψ ::ₘ Δ⟩ :=
  h.elim fun d ↦ by
    simpa using inv_right_aux (P := φ.and ψ) (fun _ hc ↦ by cases hc) (fun hc ↦ hc) 0 {ψ}
      (fun _ _ _ _ hEq _ h2 ↦ by cases hEq; exact weaken_of_le (by simp) (by simp) h2)
      (fun _ _ _ _ hEq ↦ by cases hEq) (fun _ _ _ _ hEq ↦ by cases hEq) d.height d le_rfl rfl

/-- Left inversion of $(L\lor)$: if $\Gamma, \varphi \lor \psi \Rightarrow \Delta$ is provable,
then so is $\Gamma, \varphi \Rightarrow \Delta$. -/
theorem inv_orL_left {φ ψ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨φ.or ψ ::ₘ Γ, Δ⟩) : SequentProves G ⟨φ ::ₘ Γ, Δ⟩ :=
  h.elim fun d ↦ by
    simpa using inv_left_aux (P := φ.or ψ) (fun _ hc ↦ by cases hc) (by intro hc; cases hc)
      (fun hc ↦ hc) {φ} 0 (fun _ _ _ _ hEq ↦ by cases hEq)
      (fun _ _ _ _ hEq h1 _ ↦ by cases hEq; exact weaken_of_le (by simp) (by simp) h1)
      (fun _ _ _ _ hEq ↦ by cases hEq) d.height d le_rfl rfl

/-- Right inversion of $(L\lor)$: if $\Gamma, \varphi \lor \psi \Rightarrow \Delta$ is provable,
then so is $\Gamma, \psi \Rightarrow \Delta$. -/
theorem inv_orL_right {φ ψ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨φ.or ψ ::ₘ Γ, Δ⟩) : SequentProves G ⟨ψ ::ₘ Γ, Δ⟩ :=
  h.elim fun d ↦ by
    simpa using inv_left_aux (P := φ.or ψ) (fun _ hc ↦ by cases hc) (by intro hc; cases hc)
      (fun hc ↦ hc) {ψ} 0 (fun _ _ _ _ hEq ↦ by cases hEq)
      (fun _ _ _ _ hEq _ h2 ↦ by cases hEq; exact weaken_of_le (by simp) (by simp) h2)
      (fun _ _ _ _ hEq ↦ by cases hEq) d.height d le_rfl rfl

/-- Inversion of $(R\lor)$: if $\Gamma \Rightarrow \varphi \lor \psi, \Delta$ is provable, then
so is $\Gamma \Rightarrow \varphi, \psi, \Delta$. -/
theorem inv_orR {φ ψ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, φ.or ψ ::ₘ Δ⟩) : SequentProves G ⟨Γ, φ ::ₘ ψ ::ₘ Δ⟩ :=
  h.elim fun d ↦ by
    simpa using inv_right_aux (P := φ.or ψ) (fun _ hc ↦ by cases hc) (fun hc ↦ hc) 0 {φ, ψ}
      (fun _ _ _ _ hEq ↦ by cases hEq)
      (fun _ _ _ _ hEq h1 ↦ by cases hEq; exact weaken_of_le (by simp) (by simp) h1)
      (fun _ _ _ _ hEq ↦ by cases hEq) d.height d le_rfl rfl

/-- Left inversion of $(L\to)$: if $\Gamma, \varphi \to \psi \Rightarrow \Delta$ is provable,
then so is $\Gamma \Rightarrow \varphi, \Delta$. -/
theorem inv_impL_left {φ ψ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨φ.imp ψ ::ₘ Γ, Δ⟩) : SequentProves G ⟨Γ, φ ::ₘ Δ⟩ :=
  h.elim fun d ↦ by
    simpa using inv_left_aux (P := φ.imp ψ) (fun _ hc ↦ by cases hc) (by intro hc; cases hc)
      (fun hc ↦ hc) 0 {φ} (fun _ _ _ _ hEq ↦ by cases hEq) (fun _ _ _ _ hEq ↦ by cases hEq)
      (fun _ _ _ _ hEq h1 _ ↦ by cases hEq; exact weaken_of_le (by simp) (by simp) h1)
      d.height d le_rfl rfl

/-- Right inversion of $(L\to)$: if $\Gamma, \varphi \to \psi \Rightarrow \Delta$ is provable,
then so is $\Gamma, \psi \Rightarrow \Delta$. -/
theorem inv_impL_right {φ ψ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨φ.imp ψ ::ₘ Γ, Δ⟩) : SequentProves G ⟨ψ ::ₘ Γ, Δ⟩ :=
  h.elim fun d ↦ by
    simpa using inv_left_aux (P := φ.imp ψ) (fun _ hc ↦ by cases hc) (by intro hc; cases hc)
      (fun hc ↦ hc) {ψ} 0 (fun _ _ _ _ hEq ↦ by cases hEq) (fun _ _ _ _ hEq ↦ by cases hEq)
      (fun _ _ _ _ hEq _ h2 ↦ by cases hEq; exact weaken_of_le (by simp) (by simp) h2)
      d.height d le_rfl rfl

/-- Inversion of $(R\to)$: if $\Gamma \Rightarrow \varphi \to \psi, \Delta$ is provable, then
so is $\Gamma, \varphi \Rightarrow \psi, \Delta$. -/
theorem inv_impR {φ ψ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, φ.imp ψ ::ₘ Δ⟩) : SequentProves G ⟨φ ::ₘ Γ, ψ ::ₘ Δ⟩ :=
  h.elim fun d ↦ by
    simpa using inv_right_aux (P := φ.imp ψ) (fun _ hc ↦ by cases hc) (fun hc ↦ hc) {φ} {ψ}
      (fun _ _ _ _ hEq ↦ by cases hEq) (fun _ _ _ _ hEq ↦ by cases hEq)
      (fun _ _ _ _ hEq h1 ↦ by cases hEq; exact weaken_of_le (by simp) (by simp) h1)
      d.height d le_rfl rfl

/-! ### Admissibility of $\bot$-Elimination (`Lemma \ref{AdmissibleRules}` (ii)) -/

/-- Admissibility of $\bot$-elimination (`Lemma \ref{AdmissibleRules}` (ii)):
$G \vdash \Gamma \Rightarrow \bot, \Delta$ implies $G \vdash \Gamma \Rightarrow \Delta$. -/
theorem bot_elim {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, .bot ::ₘ Δ⟩) : SequentProves G ⟨Γ, Δ⟩ :=
  h.elim fun d ↦ by
    simpa using inv_right_aux (P := (.bot : Form α k)) (fun _ hc ↦ by cases hc) (fun hc ↦ hc) 0 0
      (fun _ _ _ _ hEq ↦ by cases hEq) (fun _ _ _ _ hEq ↦ by cases hEq)
      (fun _ _ _ _ hEq ↦ by cases hEq) d.height d le_rfl rfl

private lemma bot_elim_replicate {Γ Δ : Multiset (Form α k)} :
    ∀ n : ℕ, SequentProves G ⟨Γ, Multiset.replicate n .bot + Δ⟩ → SequentProves G ⟨Γ, Δ⟩
  | 0, h => by simpa using h
  | n + 1, h => by
    rw [Multiset.replicate_succ, Multiset.cons_add] at h
    exact bot_elim_replicate n (bot_elim h)

/-- Elimination of all occurrences of $\bot$ from the succedent. -/
theorem bot_elim_filter {Γ Δ : Multiset (Form α k)} [DecidablePred (· ≠ (.bot : Form α k))]
    (h : SequentProves G ⟨Γ, Δ⟩) : SequentProves G ⟨Γ, Δ.filter (· ≠ .bot)⟩ := by
  obtain ⟨n, hEq⟩ := multiset_eq_replicate_count_add_filter (.bot : Form α k) Δ
  exact bot_elim_replicate n (hEq ▸ h)

/-! ### Admissibility of Contraction (`Lemma \ref{AdmissibleRules}` (i)) -/

private lemma contract_cond_list_left {G : SequentSystem .conditional} {φ : Form α .conditional}
    (ihW : ∀ ψ : Form α .conditional, ψ.weight < φ.weight →
      ∀ {Γ Δ : Multiset (Form α .conditional)},
        SequentProves G ⟨ψ ::ₘ ψ ::ₘ Γ, Δ⟩ → SequentProves G ⟨ψ ::ₘ Γ, Δ⟩)
    {l : List (Form α .conditional × Form α .conditional)}
    {Γ Γp Δp : Multiset (Form α .conditional)}
    (hA : Multiset.ofList (l.map fun p ↦ p.1.cond p.2) = φ ::ₘ φ ::ₘ Γ)
    (hp : SequentProves G ⟨Γp + Multiset.ofList (l.map Prod.snd), Δp⟩) :
    ∃ l' : List (Form α .conditional × Form α .conditional),
      l' ≠ [] ∧ (∀ y ∈ l', y ∈ l) ∧ Multiset.ofList (l'.map fun p ↦ p.1.cond p.2) = φ ::ₘ Γ ∧
        SequentProves G ⟨Γp + Multiset.ofList (l'.map Prod.snd), Δp⟩ := by
  obtain ⟨x, _, rfl, l', hx', hne, hsub, hΓ', hl'⟩ := list_erase_of_map_eq_cons_cons
    (fun p : Form α .conditional × Form α .conditional ↦ p.1.cond p.2)
    (fun _ _ h ↦ Prod.ext (Form.cond.inj h).1 (Form.cond.inj h).2) hA
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem (Multiset.mem_coe.mpr (List.mem_map_of_mem hx'))
  have hs' : Multiset.map Prod.snd (Multiset.ofList l') = x.2 ::ₘ s := hs
  have hEq : Multiset.ofList (l.map Prod.snd) = x.2 ::ₘ x.2 ::ₘ s := by
    change Multiset.map Prod.snd (Multiset.ofList l) = _; rw [hl', Multiset.map_cons, hs']
  have hcon := ihW x.2 (Form.weight_lt_cond_right x.1 x.2)
    ((show Γp + Multiset.ofList (l.map Prod.snd) = x.2 ::ₘ x.2 ::ₘ (Γp + s) by
      rw [hEq, Multiset.add_cons, Multiset.add_cons]) ▸ hp)
  have hms2 : x.2 ::ₘ (Γp + s) = Γp + Multiset.ofList (l'.map Prod.snd) := by
    change x.2 ::ₘ (Γp + s) = Γp + Multiset.map Prod.snd (Multiset.ofList l')
    rw [hs', Multiset.add_cons]
  exact ⟨l', hne, hsub, hΓ', hms2 ▸ hcon⟩

private lemma contract_cond_list_right_head {G : SequentSystem .conditional}
    {φ₀ ψ₀ : Form α .conditional}
    (ihW : ∀ ψ : Form α .conditional, ψ.weight < (φ₀.cond ψ₀).weight →
      ∀ {Γ Δ : Multiset (Form α .conditional)},
        SequentProves G ⟨Γ, ψ ::ₘ ψ ::ₘ Δ⟩ → SequentProves G ⟨Γ, ψ ::ₘ Δ⟩)
    {lJ : List (Form α .conditional × Form α .conditional)} {Δ Γp : Multiset (Form α .conditional)}
    (hL : Multiset.ofList (lJ.map fun p ↦ p.1.cond p.2) = φ₀.cond ψ₀ ::ₘ Δ)
    (hp : SequentProves G ⟨Γp, ψ₀ ::ₘ Multiset.ofList (lJ.map Prod.snd)⟩) :
    ∃ lJ' : List (Form α .conditional × Form α .conditional), (∀ y ∈ lJ', y ∈ lJ) ∧
      Multiset.ofList (lJ'.map fun p ↦ p.1.cond p.2) = Δ ∧
      SequentProves G ⟨Γp, ψ₀ ::ₘ Multiset.ofList (lJ'.map Prod.snd)⟩ := by
  obtain ⟨x, _, hxEq, lJ', hsub, hΔ', hlJ'⟩ := list_erase_of_map_eq_cons
    (fun p : Form α .conditional × Form α .conditional ↦ p.1.cond p.2) hL
  have hEq : Multiset.ofList (lJ.map Prod.snd) = ψ₀ ::ₘ Multiset.ofList (lJ'.map Prod.snd) := by
    change Multiset.map Prod.snd (Multiset.ofList lJ) =
      ψ₀ ::ₘ Multiset.map Prod.snd (Multiset.ofList lJ')
    rw [hlJ', Multiset.map_cons, (Form.cond.inj hxEq).2]
  exact ⟨lJ', hsub, hΔ', ihW ψ₀ (Form.weight_lt_cond_right φ₀ ψ₀) (hEq ▸ hp)⟩

private lemma contract_cond_list_right_tail {G : SequentSystem .conditional}
    {φ ψ₀ : Form α .conditional}
    (ihW : ∀ ψ : Form α .conditional, ψ.weight < φ.weight →
      ∀ {Γ Δ : Multiset (Form α .conditional)},
        SequentProves G ⟨Γ, ψ ::ₘ ψ ::ₘ Δ⟩ → SequentProves G ⟨Γ, ψ ::ₘ Δ⟩)
    {lJ : List (Form α .conditional × Form α .conditional)} {Δ₀ Γp : Multiset (Form α .conditional)}
    (hL : Multiset.ofList (lJ.map fun p ↦ p.1.cond p.2) = φ ::ₘ φ ::ₘ Δ₀)
    (hp : SequentProves G ⟨Γp, ψ₀ ::ₘ Multiset.ofList (lJ.map Prod.snd)⟩) :
    ∃ lJ' : List (Form α .conditional × Form α .conditional), (∀ y ∈ lJ', y ∈ lJ) ∧
      Multiset.ofList (lJ'.map fun p ↦ p.1.cond p.2) = φ ::ₘ Δ₀ ∧
      SequentProves G ⟨Γp, ψ₀ ::ₘ Multiset.ofList (lJ'.map Prod.snd)⟩ := by
  obtain ⟨x, _, rfl, lJ', hx', _, hsub, hΔ₀, hlJ'⟩ := list_erase_of_map_eq_cons_cons
    (fun p : Form α .conditional × Form α .conditional ↦ p.1.cond p.2)
    (fun _ _ h ↦ Prod.ext (Form.cond.inj h).1 (Form.cond.inj h).2) hL
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem (Multiset.mem_coe.mpr (List.mem_map_of_mem hx'))
  have hs' : Multiset.map Prod.snd (Multiset.ofList lJ') = x.2 ::ₘ s := hs
  have hEq : ψ₀ ::ₘ Multiset.ofList (lJ.map Prod.snd) = x.2 ::ₘ x.2 ::ₘ (ψ₀ ::ₘ s) := by
    change ψ₀ ::ₘ Multiset.map Prod.snd (Multiset.ofList lJ) = _
    rw [hlJ', Multiset.map_cons, hs', swap_two ψ₀ x.2 s]
  have hcon := ihW x.2 (Form.weight_lt_cond_right x.1 x.2) (hEq ▸ hp)
  have hms2 : x.2 ::ₘ ψ₀ ::ₘ s = ψ₀ ::ₘ Multiset.ofList (lJ'.map Prod.snd) := by
    change _ = ψ₀ ::ₘ Multiset.map Prod.snd (Multiset.ofList lJ'); rw [hs', Multiset.cons_swap]
  exact ⟨lJ', hsub, hΔ₀, hms2 ▸ hcon⟩

private lemma contract_ckcem_right {G : SequentSystem .conditional}
    {φ φ₀ ψ₀ : Form α .conditional}
    (ihW : ∀ ψ : Form α .conditional, ψ.weight < φ.weight →
      ∀ {Γ Δ : Multiset (Form α .conditional)},
        SequentProves G ⟨Γ, ψ ::ₘ ψ ::ₘ Δ⟩ → SequentProves G ⟨Γ, ψ ::ₘ Δ⟩)
    {lI lJ : List (Form α .conditional × Form α .conditional)}
    {Δ Γp : Multiset (Form α .conditional)}
    (hΔ : φ₀.cond ψ₀ ::ₘ Multiset.ofList (lJ.map fun p ↦ p.1.cond p.2) = φ ::ₘ φ ::ₘ Δ)
    (hp : SequentProves G ⟨Γp, ψ₀ ::ₘ Multiset.ofList (lJ.map Prod.snd)⟩)
    (hmk : ∀ lJ' : List (Form α .conditional × Form α .conditional), (∀ y ∈ lJ', y ∈ lJ) →
      SequentProves G ⟨Γp, ψ₀ ::ₘ Multiset.ofList (lJ'.map Prod.snd)⟩ →
      SequentProves G ⟨Multiset.ofList (lI.map fun p ↦ p.1.cond p.2),
        φ₀.cond ψ₀ ::ₘ Multiset.ofList (lJ'.map fun p ↦ p.1.cond p.2)⟩) :
    SequentProves G ⟨Multiset.ofList (lI.map fun p ↦ p.1.cond p.2), φ ::ₘ Δ⟩ := by
  by_cases heq : φ₀.cond ψ₀ = φ
  · subst heq
    obtain ⟨lJ', hsub, hΔ', hcon⟩ := contract_cond_list_right_head ihW
      ((Multiset.cons_inj_right (φ₀.cond ψ₀)).mp hΔ) hp
    exact hΔ' ▸ hmk lJ' hsub hcon
  · obtain ⟨Δ₀, rfl, hL⟩ := exists_cons_of_cons_eq_cons_cons heq hΔ
    obtain ⟨lJ', hsub, hΔ₀, hcon⟩ := contract_cond_list_right_tail ihW hL hp
    exact Multiset.cons_swap φ (φ₀.cond ψ₀) Δ₀ ▸ (hΔ₀ ▸ hmk lJ' hsub hcon)

private lemma contract_nonprop_left {G : SequentSystem k} {φ : Form α k}
    (hNotAnd : ∀ A B : Form α k, φ ≠ A.and B) (hNotOr : ∀ A B : Form α k, φ ≠ A.or B)
    (hNotImp : ∀ A B : Form α k, φ ≠ A.imp B)
    (ihW : ∀ ψ : Form α k, ψ.weight < φ.weight → ∀ {Γ Δ : Multiset (Form α k)},
      SequentProves G ⟨ψ ::ₘ ψ ::ₘ Γ, Δ⟩ → SequentProves G ⟨ψ ::ₘ Γ, Δ⟩) :
    ∀ (n : ℕ) {S : Sequent α k} (d : SequentDeriv G S), d.height ≤ n →
      ∀ {Γ Δ : Multiset (Form α k)}, S = ⟨φ ::ₘ φ ::ₘ Γ, Δ⟩ → SequentProves G ⟨φ ::ₘ Γ, Δ⟩ := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S d hd Γ Δ hS
    cases d with
    | ax a Γ' Δ' =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      by_cases heq : Form.atom a = φ
      · subst heq; exact ax a Γ Δ'
      · obtain ⟨Γ₀, rfl, _⟩ := exists_cons_of_cons_eq_cons_cons heq hA
        exact Multiset.cons_swap φ (.atom a) Γ₀ ▸ ax a (φ ::ₘ Γ₀) Δ'
    | botL Γ' Δ' =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      by_cases heq : (Form.bot : Form α k) = φ
      · subst heq; exact botL Γ Δ'
      · obtain ⟨Γ₀, rfl, _⟩ := exists_cons_of_cons_eq_cons_cons heq hA
        exact Multiset.cons_swap φ .bot Γ₀ ▸ botL (φ ::ₘ Γ₀) Δ'
    | andL A B Γ' Δ' d₁ =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      obtain ⟨Γ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons_cons (hNotAnd A B).symm hA
      have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
        (Sequent.ext (swap3_two A B φ Γ₀) rfl)
      exact Multiset.cons_swap φ (A.and B) Γ₀ ▸ andL ((swap3 A B φ Γ₀).symm ▸ h1)
    | andR A B Γ' Δ' d₁ d₂ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      exact andR (ih _ hh.1 d₁ le_rfl rfl) (ih _ hh.2 d₂ le_rfl rfl)
    | orL A B Γ' Δ' d₁ d₂ =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      obtain ⟨Γ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons_cons (hNotOr A B).symm hA
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      exact Multiset.cons_swap φ (A.or B) Γ₀ ▸
        orL ((Multiset.cons_swap A φ Γ₀).symm ▸
          ih _ hh.1 d₁ le_rfl (Sequent.ext (swap_two A φ Γ₀) rfl))
          ((Multiset.cons_swap B φ Γ₀).symm ▸
          ih _ hh.2 d₂ le_rfl (Sequent.ext (swap_two B φ Γ₀) rfl))
    | orR A B Γ' Δ' d₁ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS
      exact orR (ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl rfl)
    | impL A B Γ' Δ' d₁ d₂ =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      obtain ⟨Γ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons_cons (hNotImp A B).symm hA
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      exact Multiset.cons_swap φ (A.imp B) Γ₀ ▸ impL (ih _ hh.1 d₁ le_rfl rfl)
        ((Multiset.cons_swap B φ Γ₀).symm ▸
          ih _ hh.2 d₂ le_rfl (Sequent.ext (swap_two B φ Γ₀) rfl))
    | impR A B Γ' Δ' d₁ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS
      exact impR ((Multiset.cons_swap A φ Γ).symm ▸
        ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
          (Sequent.ext (swap_two A φ Γ) rfl))
    | weakL hG A Γ' Δ' d₁ =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      by_cases heq : A = φ
      · obtain rfl : Γ' = φ ::ₘ Γ := (Multiset.cons_inj_right φ).mp (by simpa [heq] using hA)
        exact ⟨d₁⟩
      · obtain ⟨Γ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons_cons heq hA
        exact Multiset.cons_swap φ A Γ₀ ▸
          weakL hG A (ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl rfl)
    | weakR hG A Γ' Δ' d₁ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS
      exact weakR hG A (ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl rfl)
    | ruleE _ ψ _ _ _ | ruleM _ ψ _ _ | ruleCE _ _ ψ _ _ _ _ _ _ | ruleCM _ _ ψ _ _ _ _ _ =>
      obtain ⟨hA, _⟩ := Sequent.mk.inj hS; have hc := congrArg Multiset.card hA; simp at hc
    | ruleN _ _ _ | ruleCN _ _ _ _ =>
      obtain ⟨hA, _⟩ := Sequent.mk.inj hS; exact False.elim (Multiset.cons_ne_zero hA.symm)
    | ruleNW hNW ψ Γ₀ Δ₀ p =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS; exact ruleNW hNW (φ ::ₘ Γ) Δ₀ ⟨p⟩
    | ruleMC hMC l _ ψ p =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      obtain ⟨x, _, rfl, l', hx', hne, _, hΓ', hl'⟩ :=
        list_erase_of_map_eq_cons_cons Form.box (fun _ _ h ↦ Form.box.inj h) hA
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem (Multiset.mem_coe.mpr hx')
      have hcon := ihW x (Form.weight_lt_box x) (Γ := s) (Δ := {ψ})
        (by rw [← hs, ← hl']; exact ⟨p⟩)
      exact hΓ' ▸ ruleMC hMC l' hne (hs ▸ hcon)
    | ruleEC hEC l hl ψ Γ₀ Δ₀ p qs =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      by_cases hmem : φ ∈ Γ₀
      · obtain ⟨Γ₀', rfl⟩ := Multiset.exists_cons_of_mem hmem
        have hΓ : φ ::ₘ Γ = Γ₀' + Multiset.ofList (l.map Form.box) :=
          ((Multiset.cons_inj_right φ).mp (by simpa [Multiset.cons_add] using hA)).symm
        exact hΓ ▸ ruleEC hEC l hl Γ₀' Δ₀ ⟨p⟩ fun a ha ↦ ⟨qs a ha⟩
      · obtain ⟨s', hs', hΓ⟩ := multiset_add_eq_cons_cons_of_not_mem hmem hA
        obtain ⟨x, _, rfl, l', hx', hne, hsub, hL', hl'⟩ :=
          list_erase_of_map_eq_cons_cons Form.box (fun _ _ h ↦ Form.box.inj h) hs'
        obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem (Multiset.mem_coe.mpr hx')
        have hcon := ihW x (Form.weight_lt_box x) (Γ := s) (Δ := {ψ})
          (by rw [← hs, ← hl']; exact ⟨p⟩)
        have hr := ruleEC hEC l' hne Γ₀ Δ₀ (hs ▸ hcon) fun a ha ↦ ⟨qs a (hsub a ha)⟩
        rw [hL', Multiset.add_cons, ← hΓ] at hr; exact hr
    | ruleCMC hCMC l _ φ₀ ψ₀ ps₁ ps₂ p₃ =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      obtain ⟨l', hne, hsub, hΓ', hcon⟩ :=
        contract_cond_list_left ihW (Γp := 0) hA (by simpa using ⟨p₃⟩)
      exact hΓ' ▸ ruleCMC hCMC l' hne (fun q hq ↦ ⟨ps₁ q (hsub q hq)⟩)
        (fun q hq ↦ ⟨ps₂ q (hsub q hq)⟩) (by simpa using hcon)
    | ruleCKID hK l φ₀ ψ₀ ps₁ ps₂ p₃ =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      obtain ⟨l', _, hsub, hΓ', hcon⟩ := contract_cond_list_left ihW (Γp := {φ₀}) hA
        (by simpa [Multiset.singleton_add] using ⟨p₃⟩)
      exact hΓ' ▸ ruleCKID hK l' (fun q hq ↦ ⟨ps₁ q (hsub q hq)⟩)
        (fun q hq ↦ ⟨ps₂ q (hsub q hq)⟩) (by simpa [Multiset.singleton_add] using hcon)
    | ruleCKCEM hK lI lJ φ₀ ψ₀ ps₁ ps₂ ps₃ ps₄ p₅ =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      obtain ⟨lI', _, hsub, hΓ', hcon⟩ :=
        contract_cond_list_left ihW (Γp := 0) hA (by simpa using ⟨p₅⟩)
      exact hΓ' ▸ ruleCKCEM hK lI' lJ (fun q hq ↦ ⟨ps₁ q (hsub q hq)⟩)
        (fun q hq ↦ ⟨ps₂ q (hsub q hq)⟩) (fun q hq ↦ ⟨ps₃ q hq⟩) (fun q hq ↦ ⟨ps₄ q hq⟩)
        (by simpa using hcon)
    | ruleCKCEMID hK lI lJ φ₀ ψ₀ ps₁ ps₂ ps₃ ps₄ p₅ =>
      obtain ⟨hA, rfl⟩ := Sequent.mk.inj hS
      obtain ⟨lI', _, hsub, hΓ', hcon⟩ := contract_cond_list_left ihW (Γp := {φ₀}) hA
        (by simpa [Multiset.singleton_add] using ⟨p₅⟩)
      exact hΓ' ▸ ruleCKCEMID hK lI' lJ (fun q hq ↦ ⟨ps₁ q (hsub q hq)⟩)
        (fun q hq ↦ ⟨ps₂ q (hsub q hq)⟩) (fun q hq ↦ ⟨ps₃ q hq⟩) (fun q hq ↦ ⟨ps₄ q hq⟩)
        (by simpa [Multiset.singleton_add] using hcon)

private lemma contract_nonprop_right {G : SequentSystem k} {φ : Form α k}
    (hNotAnd : ∀ A B : Form α k, φ ≠ A.and B) (hNotOr : ∀ A B : Form α k, φ ≠ A.or B)
    (hNotImp : ∀ A B : Form α k, φ ≠ A.imp B)
    (ihW : ∀ ψ : Form α k, ψ.weight < φ.weight → ∀ {Γ Δ : Multiset (Form α k)},
      SequentProves G ⟨Γ, ψ ::ₘ ψ ::ₘ Δ⟩ → SequentProves G ⟨Γ, ψ ::ₘ Δ⟩) :
    ∀ (n : ℕ) {S : Sequent α k} (d : SequentDeriv G S), d.height ≤ n →
      ∀ {Γ Δ : Multiset (Form α k)}, S = ⟨Γ, φ ::ₘ φ ::ₘ Δ⟩ → SequentProves G ⟨Γ, φ ::ₘ Δ⟩ := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S d hd Γ Δ hS
    cases d with
    | ax a Γ' Δ' =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      by_cases heq : Form.atom a = φ
      · subst heq; exact ax a Γ' Δ
      · obtain ⟨Δ₀, rfl, _⟩ := exists_cons_of_cons_eq_cons_cons heq hΔ
        exact Multiset.cons_swap φ (.atom a) Δ₀ ▸ ax a Γ' (φ ::ₘ Δ₀)
    | botL Γ' Δ' => obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS; exact botL Γ' (φ ::ₘ Δ)
    | andL A B Γ' Δ' d₁ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS
      exact andL (ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl rfl)
    | andR A B Γ' Δ' d₁ d₂ =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      obtain ⟨Δ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons_cons (hNotAnd A B).symm hΔ
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      exact Multiset.cons_swap φ (A.and B) Δ₀ ▸
        andR ((Multiset.cons_swap A φ Δ₀).symm ▸
          ih _ hh.1 d₁ le_rfl (Sequent.ext rfl (swap_two A φ Δ₀)))
          ((Multiset.cons_swap B φ Δ₀).symm ▸
          ih _ hh.2 d₂ le_rfl (Sequent.ext rfl (swap_two B φ Δ₀)))
    | orL A B Γ' Δ' d₁ d₂ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      exact orL (ih _ hh.1 d₁ le_rfl rfl) (ih _ hh.2 d₂ le_rfl rfl)
    | orR A B Γ' Δ' d₁ =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      obtain ⟨Δ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons_cons (hNotOr A B).symm hΔ
      have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
        (Sequent.ext rfl (swap3_two A B φ Δ₀))
      exact Multiset.cons_swap φ (A.or B) Δ₀ ▸ orR ((swap3 A B φ Δ₀).symm ▸ h1)
    | impL A B Γ' Δ' d₁ d₂ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      exact impL ((Multiset.cons_swap A φ Δ).symm ▸
        ih _ hh.1 d₁ le_rfl (Sequent.ext rfl (swap_two A φ Δ))) (ih _ hh.2 d₂ le_rfl rfl)
    | impR A B Γ' Δ' d₁ =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      obtain ⟨Δ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons_cons (hNotImp A B).symm hΔ
      exact Multiset.cons_swap φ (A.imp B) Δ₀ ▸ impR ((Multiset.cons_swap B φ Δ₀).symm ▸
        ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
          (Sequent.ext rfl (swap_two B φ Δ₀)))
    | weakL hG A Γ' Δ' d₁ =>
      obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hS
      exact weakL hG A (ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl rfl)
    | weakR hG A Γ' Δ' d₁ =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      by_cases heq : A = φ
      · obtain rfl : Δ' = φ ::ₘ Δ := (Multiset.cons_inj_right φ).mp (by simpa [heq] using hΔ)
        exact ⟨d₁⟩
      · obtain ⟨Δ₀, rfl, rfl⟩ := exists_cons_of_cons_eq_cons_cons heq hΔ
        exact Multiset.cons_swap φ A Δ₀ ▸
          weakR hG A (ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl rfl)
    | ruleE _ _ ψ _ _ | ruleM _ _ ψ _ | ruleN _ ψ _ | ruleMC _ _ _ ψ _
    | ruleCE _ ψ _ _ _ _ _ _ _ | ruleCM _ ψ _ _ _ _ _ _
    | ruleCMC _ _ _ ψ _ _ _ _ | ruleCN _ ψ _ _ | ruleCKID _ _ ψ _ _ _ _ =>
      obtain ⟨_, hΔ⟩ := Sequent.mk.inj hS; have hc := congrArg Multiset.card hΔ; simp at hc
    | ruleNW hNW ψ Γ₀ Δ₀ p =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      by_cases heq : ψ.box = φ
      · subst heq; exact ruleNW hNW Γ₀ Δ ⟨p⟩
      · obtain ⟨Δ₀', rfl, _⟩ := exists_cons_of_cons_eq_cons_cons heq hΔ
        exact Multiset.cons_swap φ ψ.box Δ₀' ▸ ruleNW hNW Γ₀ (φ ::ₘ Δ₀') ⟨p⟩
    | ruleEC hEC l hl ψ Γ₀ Δ₀ p qs =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      by_cases heq : ψ.box = φ
      · subst heq; exact ruleEC hEC l hl Γ₀ Δ ⟨p⟩ fun a ha ↦ ⟨qs a ha⟩
      · obtain ⟨Δ₀', rfl, _⟩ := exists_cons_of_cons_eq_cons_cons heq hΔ
        exact Multiset.cons_swap φ ψ.box Δ₀' ▸
          ruleEC hEC l hl Γ₀ (φ ::ₘ Δ₀') ⟨p⟩ fun a ha ↦ ⟨qs a ha⟩
    | ruleCKCEM hK lI lJ φ₀ ψ₀ ps₁ ps₂ ps₃ ps₄ p₅ =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      exact contract_ckcem_right ihW hΔ ⟨p₅⟩ fun lJ' hsub hcon ↦
        ruleCKCEM hK lI lJ' (fun q hq ↦ ⟨ps₁ q hq⟩) (fun q hq ↦ ⟨ps₂ q hq⟩)
          (fun q hq ↦ ⟨ps₃ q (hsub q hq)⟩) (fun q hq ↦ ⟨ps₄ q (hsub q hq)⟩) hcon
    | ruleCKCEMID hK lI lJ φ₀ ψ₀ ps₁ ps₂ ps₃ ps₄ p₅ =>
      obtain ⟨rfl, hΔ⟩ := Sequent.mk.inj hS
      exact contract_ckcem_right ihW hΔ ⟨p₅⟩ fun lJ' hsub hcon ↦
        ruleCKCEMID hK lI lJ' (fun q hq ↦ ⟨ps₁ q hq⟩) (fun q hq ↦ ⟨ps₂ q hq⟩)
          (fun q hq ↦ ⟨ps₃ q (hsub q hq)⟩) (fun q hq ↦ ⟨ps₄ q (hsub q hq)⟩) hcon

private lemma contract_aux (G : SequentSystem k) :
    ∀ (w : ℕ) {φ : Form α k}, φ.weight ≤ w →
      (∀ {Γ Δ : Multiset (Form α k)},
        SequentProves G ⟨φ ::ₘ φ ::ₘ Γ, Δ⟩ → SequentProves G ⟨φ ::ₘ Γ, Δ⟩) ∧
      (∀ {Γ Δ : Multiset (Form α k)},
        SequentProves G ⟨Γ, φ ::ₘ φ ::ₘ Δ⟩ → SequentProves G ⟨Γ, φ ::ₘ Δ⟩) := by
  intro w; induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro φ hw
    have ihL : ∀ ψ : Form α k, ψ.weight < φ.weight → ∀ {Γ Δ : Multiset (Form α k)},
        SequentProves G ⟨ψ ::ₘ ψ ::ₘ Γ, Δ⟩ → SequentProves G ⟨ψ ::ₘ Γ, Δ⟩ :=
      fun ψ hψ ↦ (ih ψ.weight (lt_of_lt_of_le hψ hw) le_rfl).1
    have ihR : ∀ ψ : Form α k, ψ.weight < φ.weight → ∀ {Γ Δ : Multiset (Form α k)},
        SequentProves G ⟨Γ, ψ ::ₘ ψ ::ₘ Δ⟩ → SequentProves G ⟨Γ, ψ ::ₘ Δ⟩ :=
      fun ψ hψ ↦ (ih ψ.weight (lt_of_lt_of_le hψ hw) le_rfl).2
    cases φ with
    | and A B =>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 := inv_andL h; rw [swap3 A B (A.and B)] at h1
        have h2 := inv_andL h1; rw [Multiset.cons_swap B A] at h2
        exact andL (Multiset.cons_swap B A _ ▸ ihL B (Form.weight_lt_and_right A B)
          (swap_two A B _ ▸ ihL A (Form.weight_lt_and_left A B) h2))
      · have hA1 := inv_andR_left h; rw [Multiset.cons_swap A (A.and B)] at hA1
        have hB1 := inv_andR_right h; rw [Multiset.cons_swap B (A.and B)] at hB1
        exact andR (ihR A (Form.weight_lt_and_left A B) (inv_andR_left hA1))
          (ihR B (Form.weight_lt_and_right A B) (inv_andR_right hB1))
    | or A B =>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hA1 := inv_orL_left h; rw [Multiset.cons_swap A (A.or B)] at hA1
        have hB1 := inv_orL_right h; rw [Multiset.cons_swap B (A.or B)] at hB1
        exact orL (ihL A (Form.weight_lt_or_left A B) (inv_orL_left hA1))
          (ihL B (Form.weight_lt_or_right A B) (inv_orL_right hB1))
      · have h1 := inv_orR h; rw [swap3 A B (A.or B)] at h1
        have h2 := inv_orR h1; rw [Multiset.cons_swap B A] at h2
        exact orR (Multiset.cons_swap B A _ ▸ ihR B (Form.weight_lt_or_right A B)
          (swap_two A B _ ▸ ihR A (Form.weight_lt_or_left A B) h2))
    | imp A B =>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hB1 := inv_impL_right h; rw [Multiset.cons_swap B (A.imp B)] at hB1
        exact impL (ihR A (Form.weight_lt_imp_left A B) (inv_impL_left (inv_impL_left h)))
          (ihL B (Form.weight_lt_imp_right A B) (inv_impL_right hB1))
      · have h1 := inv_impR h; rw [Multiset.cons_swap B (A.imp B)] at h1
        exact impR (ihR B (Form.weight_lt_imp_right A B)
          (ihL A (Form.weight_lt_imp_left A B) (inv_impR h1)))
    | atom _ | bot | box _ | cond _ _ =>
      exact ⟨fun h ↦ h.elim fun d ↦ contract_nonprop_left (fun _ _ hc ↦ by cases hc)
          (fun _ _ hc ↦ by cases hc) (fun _ _ hc ↦ by cases hc) ihL d.height d le_rfl rfl,
        fun h ↦ h.elim fun d ↦ contract_nonprop_right (fun _ _ hc ↦ by cases hc)
          (fun _ _ hc ↦ by cases hc) (fun _ _ hc ↦ by cases hc) ihR d.height d le_rfl rfl⟩

/-- Admissibility of left contraction (`Lemma \ref{AdmissibleRules}` (i)):
$G \vdash \Gamma, \varphi, \varphi \Rightarrow \Delta$ implies
$G \vdash \Gamma, \varphi \Rightarrow \Delta$. -/
theorem contractL {φ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨φ ::ₘ φ ::ₘ Γ, Δ⟩) : SequentProves G ⟨φ ::ₘ Γ, Δ⟩ :=
  (contract_aux G φ.weight le_rfl).1 h

/-- Admissibility of right contraction (`Lemma \ref{AdmissibleRules}` (i)):
$G \vdash \Gamma \Rightarrow \varphi, \varphi, \Delta$ implies
$G \vdash \Gamma \Rightarrow \varphi, \Delta$. -/
theorem contractR {φ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, φ ::ₘ φ ::ₘ Δ⟩) : SequentProves G ⟨Γ, φ ::ₘ Δ⟩ :=
  (contract_aux G φ.weight le_rfl).2 h

/-- Generalized left contraction for an arbitrary multiset $\Gamma'$. -/
theorem contractL_add (Γ' : Multiset (Form α k)) {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ' + Γ' + Γ, Δ⟩) : SequentProves G ⟨Γ' + Γ, Δ⟩ := by
  induction Γ' using Multiset.induction generalizing Γ with
  | empty => simpa using h
  | cons φ s ih =>
    have h1 : SequentProves G ⟨φ ::ₘ φ ::ₘ (s + s + Γ), Δ⟩ := by
      simpa [Multiset.cons_add, Multiset.add_cons, add_assoc] using h
    have h2 : SequentProves G ⟨s + s + (φ ::ₘ Γ), Δ⟩ := by
      simpa [Multiset.add_cons, add_assoc] using contractL h1
    simpa [Multiset.cons_add, Multiset.add_cons, add_assoc] using ih (Γ := φ ::ₘ Γ) h2

/-- Generalized right contraction for an arbitrary multiset $\Delta'$. -/
theorem contractR_add (Δ' : Multiset (Form α k)) {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, Δ' + Δ' + Δ⟩) : SequentProves G ⟨Γ, Δ' + Δ⟩ := by
  induction Δ' using Multiset.induction generalizing Δ with
  | empty => simpa using h
  | cons φ s ih =>
    have h1 : SequentProves G ⟨Γ, φ ::ₘ φ ::ₘ (s + s + Δ)⟩ := by
      simpa [Multiset.cons_add, Multiset.add_cons, add_assoc] using h
    have h2 : SequentProves G ⟨Γ, s + s + (φ ::ₘ Δ)⟩ := by
      simpa [Multiset.add_cons, add_assoc] using contractR h1
    simpa [Multiset.cons_add, Multiset.add_cons, add_assoc] using ih (Δ := φ ::ₘ Δ) h2

private lemma contractL_replicate {φ : Form α k} {Γ Δ : Multiset (Form α k)} :
    ∀ n : ℕ, SequentProves G ⟨Multiset.replicate n φ + (φ ::ₘ Γ), Δ⟩ →
      SequentProves G ⟨φ ::ₘ Γ, Δ⟩
  | 0, h => by simpa using h
  | n + 1, h => by
    rw [Multiset.replicate_succ, Multiset.cons_add] at h
    exact contractL_replicate n
      (by simpa [Multiset.add_cons] using contractL (by simpa [Multiset.add_cons] using h))

private lemma contractR_replicate {φ : Form α k} {Γ Δ : Multiset (Form α k)} :
    ∀ n : ℕ, SequentProves G ⟨Γ, Multiset.replicate n φ + (φ ::ₘ Δ)⟩ →
      SequentProves G ⟨Γ, φ ::ₘ Δ⟩
  | 0, h => by simpa using h
  | n + 1, h => by
    rw [Multiset.replicate_succ, Multiset.cons_add] at h
    exact contractR_replicate n
      (by simpa [Multiset.add_cons] using contractR (by simpa [Multiset.add_cons] using h))

/-- Contraction of all duplicate occurrences of $\varphi$ in the antecedent. -/
theorem contractL_filter (φ : Form α k) {Γ Δ : Multiset (Form α k)}
    [DecidablePred (· ≠ φ)] (hmem : φ ∈ Γ) (h : SequentProves G ⟨Γ, Δ⟩) :
    SequentProves G ⟨φ ::ₘ Γ.filter (· ≠ φ), Δ⟩ := by
  obtain ⟨Γ₀, rfl⟩ := Multiset.exists_cons_of_mem hmem
  obtain ⟨n, hEq⟩ := multiset_eq_replicate_count_add_filter φ Γ₀
  rw [Multiset.filter_cons_of_neg Γ₀ (by simp)]
  exact contractL_replicate n (by rw [Multiset.add_cons, ← hEq]; exact h)

/-- Contraction of all duplicate occurrences of $\varphi$ in the succedent. -/
theorem contractR_filter (φ : Form α k) {Γ Δ : Multiset (Form α k)}
    [DecidablePred (· ≠ φ)] (hmem : φ ∈ Δ) (h : SequentProves G ⟨Γ, Δ⟩) :
    SequentProves G ⟨Γ, φ ::ₘ Δ.filter (· ≠ φ)⟩ := by
  obtain ⟨Δ₀, rfl⟩ := Multiset.exists_cons_of_mem hmem
  obtain ⟨n, hEq⟩ := multiset_eq_replicate_count_add_filter φ Δ₀
  rw [Multiset.filter_cons_of_neg Δ₀ (by simp)]
  exact contractR_replicate n (by rw [Multiset.add_cons, ← hEq]; exact h)

end InversionsAndContraction

end SequentProves

end Papers.arxiv_2208_05202
