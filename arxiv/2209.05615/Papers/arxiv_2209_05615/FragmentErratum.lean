module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Harrison-Trainor, Miles Kretschmer,
   "INFINITARY LOGIC HAS NO EXPRESSIVE EFFICIENCY OVER FINITARY LOGIC", arXiv:2209.05615,
   https://arxiv.org/abs/2209.05615, DOI: https://doi.org/10.1017/jsl.2023.19. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05615.WeakForcing

import PaperLib.ModelTheory.Saturation.ElementaryChain

/-!
# Erratum Counterexample for Two-Clause Literal Infinitary Fragments

This module provides the concrete counterexample witnessing why the two-clause definition of an
infinitary fragment in Section 2.1 of Harrison-Trainor–Kretschmer (`arXiv:2209.05615`, closed only
under negation and subformulas, formalized as `LiteralFragmentInf`) does not suffice for truth in
generic structures without closure under universal
dualization (`FragmentInf.all_dual_ex_mem'`).

On the countable relational language `errLang` with unary predicates `Pₙ` (`n : ℕ`) and the
standard model `ℕ` interpreting `Pₙ(k) ↔ k = n` (`errStruct`), the minimal literal two-clause
fragment `errLitFrag` containing `ψ = ∀ x, ⋁ₙ Pₙ(x)` (`errPsi`) makes `ℕ` literally
`errLitFrag`-generic and satisfies `ℕ ⊨ ψ`, yet `ℕ ⊩ ¬ψ` and `ℕ ⊩* ¬ψ`.

## Main declarations

- `ErrRel`, `errLang`, `errStruct`, `errDisj`, `errPsi`, `iterNot`, `errLitFrag`
- `literalFragment_generic_counterexample`

## Source correspondence

Source file: `main6-relative-version.tex` (`arXiv:2209.05615`),
Section 2.1 (lines 175–180) and Section 3.1.1,
(lines 300–309). See `README.md#formalization-notes`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

universe u v uι uα w

namespace Papers.arxiv_2209_05615

open FirstOrder FirstOrder.Language

section FragmentErratumCounterexample

/-- Relation symbols for the counterexample language: one unary predicate `p n` per `n : ℕ`. -/
inductive ErrRel : ℕ → Type
  | p (n : ℕ) : ErrRel 1

/-- Language with countably many unary predicates `Pₙ` (`n : ℕ`) and no function symbols. -/
abbrev errLang : Language.{0, 0} := ⟨fun _ ↦ Empty, ErrRel⟩

/-- Standard model `ℕ` interpreting `Pₙ(k)` as `k = n`. -/
@[instance_reducible] def errStruct : errLang.Structure ℕ where
  funMap f := f.elim
  RelMap | .p n, xs => xs 0 = n

/-- Disjunction `⋁_{n : ℕ} Pₙ(x₀)`. -/
@[expose] def errDisj : ForcingFormula errLang ℕ Empty 1 :=
  .iSup fun n ↦ .rel (.p n) ![.var (.inr 0)]

/-- Sentence `∀ x, ⋁_{n : ℕ} Pₙ(x)`. -/
@[expose] def errPsi : ForcingFormula errLang ℕ Empty 0 := .all errDisj

/-- `k`-fold negation on `ForcingFormula`. -/
@[expose] def iterNot {L : Language.{u, v}} {ι : Type uι} {α : Type uα} {m : ℕ} :
    ℕ → ForcingFormula L ι α m → ForcingFormula L ι α m
  | 0, φ => φ
  | k + 1, φ => (iterNot k φ).not

private theorem decides_iterNot {L : Language.{u, v}} {ι : Type uι} {α : Type uα}
    {M : Type w} [L.Structure M] {m : ℕ} {φ : ForcingFormula L ι α m}
    {v : α → M} {xs : Fin m → M} (h : Decides M φ v xs) (k : ℕ) :
    Decides M (iterNot k φ) v xs := by
  induction k with | zero => exact h | succ _ ih => exact ih.not

private def errLitSet : Set (Σ m : ℕ, ForcingFormula errLang ℕ Empty m) :=
  { p | (∃ k : ℕ, p = ⟨0, iterNot k errPsi⟩) ∨
        (∃ k : ℕ, p = ⟨1, iterNot k errDisj⟩) ∨
        (∃ k n : ℕ, p = ⟨1, iterNot k (.rel (.p n) ![.var (.inr 0)])⟩) }

private theorem errLitSet_not_head {m : ℕ} {φ : ForcingFormula errLang ℕ Empty m}
    (h : (⟨m, φ⟩ : Σ _, _) ∈ errLitSet)
    (h0 : ∀ (h' : 0 = m), h' ▸ errPsi ≠ φ)
    (h1 : ∀ (h' : 1 = m), h' ▸ errDisj ≠ φ)
    (h2 : ∀ n (h' : 1 = m), h' ▸ (.rel (.p n) ![.var (.inr 0)]) ≠ φ)
    (hnot : ∀ ψ : ForcingFormula errLang ℕ Empty m, φ ≠ ψ.not) : False := by
  rcases h with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, n, h⟩
  · rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hφ⟩
    cases k with | zero => exact h0 rfl (eq_of_heq hφ).symm | succ _ => exact hnot _ (eq_of_heq hφ)
  · rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hφ⟩
    cases k with | zero => exact h1 rfl (eq_of_heq hφ).symm | succ _ => exact hnot _ (eq_of_heq hφ)
  · rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hφ⟩
    cases k with
    | zero => exact h2 n rfl (eq_of_heq hφ).symm
    | succ _ => exact hnot _ (eq_of_heq hφ)

/-- Minimal literal two-clause fragment (closed under negation and subformulas, without universal
dualization) containing `errPsi`. -/
def errLitFrag : LiteralFragmentInf errLang ℕ where
  toSet := errLitSet
  not_mem' {m φ} h := by
    rcases h with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, n, h⟩ <;>
    · rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hφ⟩; cases eq_of_heq hφ
      first | exact Or.inl ⟨k + 1, rfl⟩ | exact Or.inr (Or.inl ⟨k + 1, rfl⟩)
            | exact Or.inr (Or.inr ⟨k + 1, n, rfl⟩)
  of_not_mem' {m φ} h := by
    rcases h with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, n, h⟩ <;>
    · rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hφ⟩
      cases k with
      | zero => exact nomatch (eq_of_heq hφ)
      | succ k =>
        cases ForcingFormula.not.inj (eq_of_heq hφ)
        first | exact Or.inl ⟨k, rfl⟩ | exact Or.inr (Or.inl ⟨k, rfl⟩)
              | exact Or.inr (Or.inr ⟨k, n, rfl⟩)
  and_left_mem' h := (errLitSet_not_head h (by rintro rfl; simp [errPsi])
    (by rintro rfl; simp [errDisj]) (by rintro _ rfl; simp) (by simp)).elim
  and_right_mem' h := (errLitSet_not_head h (by rintro rfl; simp [errPsi])
    (by rintro rfl; simp [errDisj]) (by rintro _ rfl; simp) (by simp)).elim
  or_left_mem' h := (errLitSet_not_head h (by rintro rfl; simp [errPsi])
    (by rintro rfl; simp [errDisj]) (by rintro _ rfl; simp) (by simp)).elim
  or_right_mem' h := (errLitSet_not_head h (by rintro rfl; simp [errPsi])
    (by rintro rfl; simp [errDisj]) (by rintro _ rfl; simp) (by simp)).elim
  iSup_mem' h i := by
    rcases h with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, _, h⟩
    · rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hφ⟩; cases k <;> exact nomatch (eq_of_heq hφ)
    · rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hφ⟩
      cases k with
      | zero => cases ForcingFormula.iSup.inj (eq_of_heq hφ); exact Or.inr (Or.inr ⟨0, i, rfl⟩)
      | succ _ => exact nomatch (eq_of_heq hφ)
    · rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hφ⟩; cases k <;> exact nomatch (eq_of_heq hφ)
  iInf_mem' h _ := (errLitSet_not_head h (by rintro rfl; simp [errPsi])
    (by rintro rfl; simp [errDisj]) (by rintro _ rfl; simp) (by simp)).elim
  ex_mem' h := (errLitSet_not_head h (by rintro rfl; simp [errPsi])
    (by rintro rfl; simp [errDisj]) (by rintro _ rfl; simp) (by simp)).elim
  all_mem' h := by
    rcases h with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, _, h⟩
    · rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hφ⟩
      cases k with
      | zero => cases ForcingFormula.all.inj (eq_of_heq hφ); exact Or.inr (Or.inl ⟨0, rfl⟩)
      | succ _ => exact nomatch (eq_of_heq hφ)
    · rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hφ⟩; cases k <;> exact nomatch (eq_of_heq hφ)
    · rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hφ⟩; cases k <;> exact nomatch (eq_of_heq hφ)

attribute [local instance] errStruct

private inductive NonstdFormula : errLang.Formula (Fin 0 ⊕ Unit) → Prop
  | top : NonstdFormula ⊤
  | neg_atom (n : ℕ) :
      NonstdFormula (BoundedFormula.rel (ErrRel.p n) ![Term.var (Sum.inl (Sum.inr ()))]).not
  | inf {φ ψ} : NonstdFormula φ → NonstdFormula ψ → NonstdFormula (φ ⊓ ψ)

private theorem exists_nonstandard_errStruct_extension (B : Type 0) [errLang.Structure B]
    (j : ℕ ↪ₑ[errLang] B) :
    ∃ (C : Type 0) (_ : errLang.Structure C) (_ : B ↪ₑ[errLang] C) (b : C),
      ∀ n : ℕ, ¬ Structure.RelMap (L := errLang) (ErrRel.p n) ![b] := by
  let p : Set (errLang.Formula (Fin 0 ⊕ Unit)) := { φ | NonstdFormula φ }
  have hcofin : ∀ φ ∈ p, ∃ N : ℕ, ∀ r ≥ N, φ.Realize (Sum.elim Fin.elim0 fun _ ↦ j r) := by
    intro φ hφ; induction hφ with
    | top => exact ⟨0, fun _ _ ↦ by simp⟩
    | neg_atom n =>
      refine ⟨n + 1, fun r hr ↦ ?_⟩
      simp only [Formula.Realize, BoundedFormula.realize_not]; intro hrel
      change Structure.RelMap (L := errLang) (ErrRel.p n) _ at hrel
      rw [show (fun i : Fin 1 ↦ Term.realize (L := errLang)
            (Sum.elim (Sum.elim Fin.elim0 fun _ ↦ j r) (default : Fin 0 → B))
            (![Term.var (Sum.inl (Sum.inr ()))] i)) = ⇑j ∘ ![r] from by
          ext ⟨i, hi⟩; obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; rfl] at hrel
      have hnat : r = n := (j.toEmbedding.map_rel (ErrRel.p n) ![r]).1 hrel; omega
    | inf _ _ ih₁ ih₂ =>
      obtain ⟨N₁, h₁⟩ := ih₁; obtain ⟨N₂, h₂⟩ := ih₂
      exact ⟨max N₁ N₂, fun r hr ↦ Formula.realize_inf.2
        ⟨h₁ r ((le_max_left _ _).trans hr), h₂ r ((le_max_right _ _).trans hr)⟩⟩
  have hp : errLang.IsDirectedOneType (M := B) Fin.elim0 p :=
    ⟨.top, fun _ h₁ _ h₂ ↦ .inf h₁ h₂, fun φ hφ ↦ by
      obtain ⟨N, hN⟩ := hcofin φ hφ; exact ⟨j N, hN N le_rfl⟩⟩
  obtain ⟨b, hb⟩ := errLang.exists_realize_oneStepExtension_fin B Fin.elim0 p hp
  refine ⟨errLang.OneStepExtension B, inferInstance, errLang.oneStepEmbedding B, b, fun n hrel ↦ ?_⟩
  have hreal := hb _ (NonstdFormula.neg_atom n)
  rw [Subsingleton.elim (⇑(errLang.oneStepEmbedding B) ∘ Fin.elim0) Fin.elim0] at hreal
  simp only [Formula.Realize, BoundedFormula.realize_not] at hreal
  change ¬ Structure.RelMap (L := errLang) (ErrRel.p n) _ at hreal
  rw [show (fun i : Fin 1 ↦ Term.realize (L := errLang)
        (Sum.elim (Sum.elim Fin.elim0 fun _ ↦ b) (default : Fin 0 → _))
        (![Term.var (Sum.inl (Sum.inr ()))] i)) = ![b] from by
      ext ⟨i, hi⟩; obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; rfl] at hreal
  exact hreal hrel

/-- Counterexample showing that under the two-clause literal fragment definition
(`LiteralFragmentInf`, closed only under negation and subformulas), the standard model `ℕ` with
unary singleton predicates $P_n(x) \iff x = n$ is `errLitFrag`-generic for the minimal literal
fragment containing $\psi = \forall x \bigvee_{n \in \mathbb{N}} P_n(x)$, satisfies $\psi$, yet
strongly (and weakly) forces $\neg\psi$; truth in generic structures therefore requires universal
dualization (`FragmentInf.all_dual_ex_mem'`). -/
theorem literalFragment_generic_counterexample :
    (⟨0, errPsi⟩ : Σ m, ForcingFormula errLang ℕ Empty m) ∈ errLitFrag ∧
    IsLiteralGeneric errLitFrag ℕ ∧
    errPsi.Realize (M := ℕ) Empty.elim Fin.elim0 ∧
    (StrongForcing ℕ errPsi.not Empty.elim Fin.elim0 ∧
      ¬ StrongForcing ℕ errPsi Empty.elim Fin.elim0) ∧
    (WeakForcing ℕ errPsi.not Empty.elim Fin.elim0 ∧
      ¬ errPsi.not.Realize (M := ℕ) Empty.elim Fin.elim0) := by
  have hmem : (⟨0, errPsi⟩ : Σ m, ForcingFormula errLang ℕ Empty m) ∈ errLitFrag := Or.inl ⟨0, rfl⟩
  have hreal : errPsi.Realize (M := ℕ) Empty.elim Fin.elim0 := fun y ↦ ⟨y, rfl⟩
  have hforceNot : StrongForcing ℕ errPsi.not Empty.elim Fin.elim0 := by
    rw [strongForcing_not]
    intro B _ j hB
    obtain ⟨C, _, k, b, hb⟩ := exists_nonstandard_errStruct_extension B j
    obtain ⟨D, _, m, hD⟩ := (strongForcing_all errDisj _ _).1 hB C k b
    obtain ⟨n, hn⟩ := (strongForcing_iSup _ _ _).1 hD
    rw [strongForcing_rel] at hn
    have harg : (fun i : Fin 1 ↦ Term.realize (L := errLang)
        (Sum.elim (⇑m ∘ ⇑k ∘ ⇑j ∘ Empty.elim) (Fin.snoc (⇑m ∘ ⇑k ∘ ⇑j ∘ Fin.elim0) (m b)))
        (![Term.var (Sum.inr 0)] i)) = ⇑m ∘ ![b] := by
      ext ⟨i, hi⟩; obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; rfl
    rw [harg] at hn
    exact hb n ((m.toEmbedding.map_rel (ErrRel.p n) ![b]).1 hn)
  have hnotForce : ¬ StrongForcing ℕ errPsi Empty.elim Fin.elim0 := fun h ↦
    not_strongForcing_and_not errPsi Empty.elim Fin.elim0 ⟨h, hforceNot⟩
  have hgen : IsLiteralGeneric errLitFrag ℕ := by
    intro m ψ hψ xs
    rcases hψ with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, n, h⟩
    · rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hφ⟩; cases eq_of_heq hφ
      rw [Subsingleton.elim xs Fin.elim0]
      exact decides_iterNot (Or.inr hforceNot) k
    · rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hφ⟩; cases eq_of_heq hφ
      have hat : StrongForcing ℕ
          (.rel (ErrRel.p (xs 0)) ![.var (.inr 0)] : ForcingFormula errLang ℕ Empty 1)
          Empty.elim xs :=
        (strongForcing_rel (L := errLang) (ErrRel.p (xs 0)) ![.var (.inr 0)] Empty.elim xs).2 rfl
      exact decides_iterNot (Or.inl ((strongForcing_iSup _ Empty.elim xs).2 ⟨xs 0, hat⟩)) k
    · rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hφ⟩; cases eq_of_heq hφ
      have hdec : Decides ℕ (.rel (ErrRel.p n) ![.var (.inr 0)] : ForcingFormula errLang ℕ Empty 1)
          Empty.elim xs := by
        rcases em ((.rel (ErrRel.p n) ![.var (.inr 0)] : ForcingFormula errLang ℕ Empty 1).Realize
            Empty.elim xs) with h | h
        · exact Or.inl ((finitary_forcing_iff_realize (by simp) Empty.elim xs).2 h)
        · exact Or.inr ((finitary_forcing_iff_realize (by simp) Empty.elim xs).2 h)
      exact decides_iterNot hdec k
  exact ⟨hmem, hgen, hreal, ⟨hforceNot, hnotForce⟩, ⟨hforceNot.toWeakForcing, not_not.2 hreal⟩⟩

end FragmentErratumCounterexample

end Papers.arxiv_2209_05615
