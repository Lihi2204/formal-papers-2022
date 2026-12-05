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

public import Mathlib.SetTheory.Cardinal.Regular
public import Papers.arxiv_2209_05615.FragmentErratum
public import Papers.arxiv_2209_05615.WeakForcing

import PaperLib.ModelTheory.Saturation.ElementaryChain
import Mathlib.ModelTheory.Skolem

/-!
# Bounded-Cardinality Forcing with Elementary Extensions

This module formalizes the `< κ`-bounded forcing apparatus from Section 3.3 of
Harrison-Trainor–Kretschmer (arXiv:2209.05615), restricting elementary extensions throughout strong
forcing, generic extensions, and weak forcing to structures of cardinality `< κ`.

## Main declarations

- `exists_elementary_amalgamation_of_tuple_equiv_card_lt`, `exists_elementary_amalgamation_card_lt`:
  `< κ`-bounded elementary amalgamation via Downward Löwenheim–Skolem.
- `BoundedStrongForcing`, `BoundedStrongForcing.of_elementaryEmbedding`,
  `finitary_boundedStrongForcing_iff_realize`, `BoundedDecides`,
  `exists_bounded_elementary_decides`, `boundedStrongForcing_of_decides`,
  `exists_bounded_elementary_strongForcing_card_le`, `exists_bounded_elementary_decides_card_le`:
  `< κ`-bounded strong forcing, persistence, finitary truth, decision extensions, no-choices
  determinism, and bounded witness-shrinking reflection.
- `IsBoundedGeneric`, `IsBoundedParamGeneric`, `card_inGeneratedFragment_lt`,
  `exists_paramFragmentInf_card_lt`, `exists_fragmentInf_ofFormula_card_lt`,
  `exists_boundedParamGeneric_elementaryExtension`, `exists_boundedGeneric_elementaryExtension`,
  `boundedParamGeneric_forcing_iff_realize`, `boundedGeneric_forcing_iff_realize`: `< κ`-bounded
  generic extensions via transfinite chains for arbitrary uncountable `κ` and truth in bounded
  generics.
- `BoundedWeakForcing`, `boundedWeakForcing_tfae`, `boundedWeakForcing_iff_of_elementaryEmbedding`,
  `boundedWeakForcing_or_not`, `quantifierFree_boundedWeakForcing_iff_realize`,
  `BoundedWeakForcing.of_theory_entails`, `BoundedWeakForcing.of_entails`,
  `isBoundedGeneric_iff_boundedWeakForcing_ex`,
  `boundedWeakForcing_iff_of_tupleElementaryEquivalent`: `< κ`-bounded weak forcing, four-way
  equivalence, transfer, completeness, recursive clauses, `< κ`-entailment monotonicity,
  existential genericity, and type invariance.
- `exists_countable_boundedGeneric_errStruct`, `exists_singular_boundedGeneric_errStruct`:
  intended-domain witnesses at `κ = ℵ₁` and singular `κ = ℵ_ ω`.

## Source correspondence & errata

Source: `main6-relative-version.tex` (arXiv:2209.05615), Section 3.3. Errata: none beyond
`FragmentInf.all_dual_ex_mem'`
documented in `Papers.arxiv_2209_05615.WeakForcing`.
-/

public section
universe u v uι uα w
namespace Papers.arxiv_2209_05615
open FirstOrder FirstOrder.Language Cardinal

/-! ### 1. Bounded-Cardinality Elementary Amalgamation -/
section BoundedAmalgamation
variable {L : Language.{u, v}}
private theorem bcomp_eq_of_emb_eq {A B C : Type*} [L.Structure A] [L.Structure C]
    {f₁ f₂ : A ↪ₑ[L] C} (h : f₁ = f₂) (g : B → A) : ⇑f₁ ∘ g = ⇑f₂ ∘ g :=
  funext fun x ↦ DFunLike.congr_fun h (g x)
private theorem bcomp_amalg {M B N P C : Type*} [L.Structure M] [L.Structure B]
    [L.Structure N] [L.Structure P] [L.Structure C] {f : M ↪ₑ[L] B} {j : M ↪ₑ[L] N}
    {k₁ : B ↪ₑ[L] P} {k₂ : N ↪ₑ[L] P} (m : P ↪ₑ[L] C) (h : k₁.comp f = k₂.comp j)
    {γ : Type*} (u : γ → M) : (⇑m ∘ ⇑k₂ ∘ ⇑j ∘ u) = ⇑(m.comp k₁) ∘ ⇑f ∘ u :=
  funext fun x ↦ congrArg m (DFunLike.congr_fun h.symm (u x))
private theorem exists_elementarySubstructure_card_le_same {P : Type (max u v w)} [L.Structure P]
    (s : Set P) (μ : Cardinal.{max u v w}) (h1 : ℵ₀ ≤ μ) (h2 : #s ≤ μ)
    (h3 : Cardinal.lift.{w} L.card ≤ μ) : ∃ S : L.ElementarySubstructure P, s ⊆ S ∧ #S ≤ μ := by
  rcases le_total #P μ with hle | hge
  · refine ⟨⊤, fun _ _ ↦ trivial, ?_⟩
    rwa [show #(⊤ : L.ElementarySubstructure P) = #P from mk_congr (Equiv.Set.univ P)]
  · have h3' : Cardinal.lift.{max u v w} L.card ≤ Cardinal.lift.{max u v} μ := by
      simpa [lift_lift] using Cardinal.lift_le.{max u v}.2 h3
    obtain ⟨S, hsS, hScard⟩ :=
      exists_elementarySubstructure_card_eq L s μ h1 (by simpa using h2) h3' (by simpa using hge)
    exact ⟨S, hsS, by simpa using hScard.le⟩

/-- **Bounded-cardinality elementary amalgamation for elementarily equivalent tuples**: if
`ℵ₀ < κ`, `L.card < κ`, `#M < κ`, `#N < κ`, and `(M, v₁) ≡ (N, v₂)`, then `M` and `N` amalgamate
into an `L`-structure `D` of cardinality `< κ` agreeing on `v₁` and `v₂`. -/
theorem exists_elementary_amalgamation_of_tuple_equiv_card_lt
    {κ : Cardinal.{max u v w}} (hκ_unc : ℵ₀ < κ) (hκ_lang : Cardinal.lift.{w} L.card < κ)
    {M N : Type (max u v w)} [L.Structure M] [L.Structure N]
    (hM : #M < κ) (hN : #N < κ) {α : Type uα} {v₁ : α → M} {v₂ : α → N}
    (heq : TupleElementaryEquivalent L v₁ v₂) :
    ∃ (D : Type (max u v w)) (_ : L.Structure D), #D < κ ∧
      ∃ (j₁ : M ↪ₑ[L] D) (j₂ : N ↪ₑ[L] D), j₁ ∘ v₁ = j₂ ∘ v₂ := by
  obtain ⟨P, _, f₁, f₂, hcomm⟩ := exists_elementary_amalgamation_of_tuple_equiv heq
  let μ : Cardinal.{max u v w} := max ℵ₀ (max (Cardinal.lift.{w} L.card) (#M + #N))
  have hs : #(Set.range f₁ ∪ Set.range f₂ : Set P) ≤ μ :=
    (Cardinal.mk_union_le _ _).trans ((add_le_add Cardinal.mk_range_le Cardinal.mk_range_le).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨S, hsub, hScard⟩ := exists_elementarySubstructure_card_le_same
    (Set.range f₁ ∪ Set.range f₂) μ (le_max_left _ _) hs
    ((le_max_left _ _).trans (le_max_right _ _))
  let j₁ : M ↪ₑ[L] S := ⟨fun x ↦ ⟨f₁ x, hsub (Or.inl ⟨x, rfl⟩)⟩,
    fun {_} φ xs ↦ (S.subtype.map_formula φ _).symm.trans (f₁.map_formula φ xs)⟩
  let j₂ : N ↪ₑ[L] S := ⟨fun y ↦ ⟨f₂ y, hsub (Or.inr ⟨y, rfl⟩)⟩,
    fun {_} φ xs ↦ (S.subtype.map_formula φ _).symm.trans (f₂.map_formula φ xs)⟩
  exact ⟨S, inferInstance, hScard.trans_lt (max_lt hκ_unc (max_lt hκ_lang
    (Cardinal.add_lt_of_lt hκ_unc.le hM hN))), j₁, j₂,
    funext fun a ↦ Subtype.ext (congrFun hcomm a)⟩

/-- **Bounded-cardinality elementary amalgamation**: if `ℵ₀ < κ`, `L.card < κ`, `#B < κ`,
`#C < κ`, and `f : A ↪ₑ[L] B`, `g : A ↪ₑ[L] C`, then there is an `L`-structure `D` of cardinality
`< κ` with elementary embeddings `f' : B ↪ₑ[L] D` and `g' : C ↪ₑ[L] D` satisfying
`f'.comp f = g'.comp g`. -/
theorem exists_elementary_amalgamation_card_lt
    {κ : Cardinal.{max u v w}} (hκ_unc : ℵ₀ < κ) (hκ_lang : Cardinal.lift.{w} L.card < κ)
    {A B C : Type (max u v w)} [L.Structure A] [L.Structure B] [L.Structure C]
    (hB : #B < κ) (hC : #C < κ) (f : A ↪ₑ[L] B) (g : A ↪ₑ[L] C) :
    ∃ (D : Type (max u v w)) (_ : L.Structure D), #D < κ ∧
      ∃ (f' : B ↪ₑ[L] D) (g' : C ↪ₑ[L] D), f'.comp f = g'.comp g := by
  obtain ⟨D, _, hD, f', g', hcomm⟩ := exists_elementary_amalgamation_of_tuple_equiv_card_lt
    hκ_unc hκ_lang hB hC fun φ ↦ (f.map_formula φ id).trans (g.map_formula φ id).symm
  exact ⟨D, inferInstance, hD, f', g', by ext a; exact congrFun hcomm a⟩

end BoundedAmalgamation

/-! ### 2. Bounded-Cardinality Strong Forcing -/
section BoundedStrongForcingSection
variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}
private def boundedStrongForcingAux (κ : Cardinal.{max u v w}) :
    ∀ {m : ℕ}, ForcingFormula L ι α m →
      ∀ (M : Type (max u v w)) [L.Structure M], (α → M) → (Fin m → M) → Prop
  | _, .falsum, _, _, _, _ => False
  | _, .equal t₁ t₂, _, _, v, xs => t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
  | _, .rel R ts, _, _, v, xs => Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs)
  | _, .not φ, M, _, v, xs =>
      ∀ (B : Type (max u v w)) [L.Structure B], #B < κ → ∀ (j : M ↪ₑ[L] B),
        ¬ boundedStrongForcingAux κ φ B (j ∘ v) (j ∘ xs)
  | _, .or φ ψ, M, _, v, xs =>
      boundedStrongForcingAux κ φ M v xs ∨ boundedStrongForcingAux κ ψ M v xs
  | _, .and φ ψ, M, _, v, xs =>
      ∀ (B : Type (max u v w)) [L.Structure B], #B < κ → ∀ (j : M ↪ₑ[L] B),
        (∃ (C : Type (max u v w)) (_ : L.Structure C), #C < κ ∧ ∃ (k : B ↪ₑ[L] C),
          boundedStrongForcingAux κ φ C (k ∘ j ∘ v) (k ∘ j ∘ xs)) ∧
        (∃ (C : Type (max u v w)) (_ : L.Structure C), #C < κ ∧ ∃ (k : B ↪ₑ[L] C),
          boundedStrongForcingAux κ ψ C (k ∘ j ∘ v) (k ∘ j ∘ xs))
  | _, .iSup φs, M, _, v, xs => ∃ i, boundedStrongForcingAux κ (φs i) M v xs
  | _, .iInf φs, M, _, v, xs =>
      ∀ (B : Type (max u v w)) [L.Structure B], #B < κ → ∀ (j : M ↪ₑ[L] B) (i : ι),
        ∃ (C : Type (max u v w)) (_ : L.Structure C), #C < κ ∧ ∃ (k : B ↪ₑ[L] C),
          boundedStrongForcingAux κ (φs i) C (k ∘ j ∘ v) (k ∘ j ∘ xs)
  | _, .ex φ, M, _, v, xs => ∃ b : M, boundedStrongForcingAux κ φ M v (Fin.snoc xs b)
  | _, .all φ, M, _, v, xs =>
      ∀ (B : Type (max u v w)) [L.Structure B], #B < κ → ∀ (j : M ↪ₑ[L] B) (b : B),
        ∃ (C : Type (max u v w)) (_ : L.Structure C), #C < κ ∧ ∃ (k : B ↪ₑ[L] C),
          boundedStrongForcingAux κ φ C (k ∘ j ∘ v) (Fin.snoc (k ∘ j ∘ xs) (k b))

/-- The **`< κ`-bounded strong forcing relation** `M ⊩_{<κ} φ(v, xs)`, defined by the recursive
strong forcing clauses restricting all quantifying elementary extensions to structures of
cardinality strictly less than `κ`. -/
def BoundedStrongForcing (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M]
    {m : ℕ} (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) : Prop :=
  boundedStrongForcingAux κ φ M v xs

section Clauses
variable {κ : Cardinal.{max u v w}} {M : Type (max u v w)} [L.Structure M] {m : ℕ}
@[simp] theorem boundedStrongForcing_falsum (v : α → M) (xs : Fin m → M) :
    BoundedStrongForcing κ M (.falsum : ForcingFormula L ι α m) v xs ↔ False := Iff.rfl
@[simp] theorem boundedStrongForcing_equal (t₁ t₂ : L.Term (α ⊕ Fin m)) (v : α → M)
    (xs : Fin m → M) : BoundedStrongForcing κ M (.equal t₁ t₂ : ForcingFormula L ι α m) v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := Iff.rfl
@[simp] theorem boundedStrongForcing_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin m)) (v : α → M) (xs : Fin m → M) :
    BoundedStrongForcing κ M (.rel R ts : ForcingFormula L ι α m) v xs ↔
      Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs) := Iff.rfl
theorem boundedStrongForcing_not (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    BoundedStrongForcing κ M φ.not v xs ↔
      ∀ (B : Type (max u v w)) [L.Structure B], #B < κ → ∀ (j : M ↪ₑ[L] B),
        ¬ BoundedStrongForcing κ B φ (j ∘ v) (j ∘ xs) := Iff.rfl
@[simp] theorem boundedStrongForcing_or (φ ψ : ForcingFormula L ι α m) (v : α → M)
    (xs : Fin m → M) : BoundedStrongForcing κ M (.or φ ψ) v xs ↔
      BoundedStrongForcing κ M φ v xs ∨ BoundedStrongForcing κ M ψ v xs := Iff.rfl
theorem boundedStrongForcing_and (φ ψ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    BoundedStrongForcing κ M (.and φ ψ) v xs ↔
      ∀ (B : Type (max u v w)) [L.Structure B], #B < κ → ∀ (j : M ↪ₑ[L] B),
        (∃ (C : Type (max u v w)) (_ : L.Structure C), #C < κ ∧ ∃ (k : B ↪ₑ[L] C),
          BoundedStrongForcing κ C φ (k ∘ j ∘ v) (k ∘ j ∘ xs)) ∧
        (∃ (C : Type (max u v w)) (_ : L.Structure C), #C < κ ∧ ∃ (k : B ↪ₑ[L] C),
          BoundedStrongForcing κ C ψ (k ∘ j ∘ v) (k ∘ j ∘ xs)) := Iff.rfl
@[simp] theorem boundedStrongForcing_iSup (φs : ι → ForcingFormula L ι α m) (v : α → M)
    (xs : Fin m → M) : BoundedStrongForcing κ M (.iSup φs) v xs ↔
      ∃ i, BoundedStrongForcing κ M (φs i) v xs := Iff.rfl
theorem boundedStrongForcing_iInf (φs : ι → ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    BoundedStrongForcing κ M (.iInf φs) v xs ↔
      ∀ (B : Type (max u v w)) [L.Structure B], #B < κ → ∀ (j : M ↪ₑ[L] B) (i : ι),
        ∃ (C : Type (max u v w)) (_ : L.Structure C), #C < κ ∧ ∃ (k : B ↪ₑ[L] C),
          BoundedStrongForcing κ C (φs i) (k ∘ j ∘ v) (k ∘ j ∘ xs) := Iff.rfl
@[simp] theorem boundedStrongForcing_ex (φ : ForcingFormula L ι α (m + 1)) (v : α → M)
    (xs : Fin m → M) : BoundedStrongForcing κ M φ.ex v xs ↔
      ∃ b : M, BoundedStrongForcing κ M φ v (Fin.snoc xs b) := Iff.rfl
theorem boundedStrongForcing_all (φ : ForcingFormula L ι α (m + 1)) (v : α → M) (xs : Fin m → M) :
    BoundedStrongForcing κ M φ.all v xs ↔
      ∀ (B : Type (max u v w)) [L.Structure B], #B < κ → ∀ (j : M ↪ₑ[L] B) (b : B),
        ∃ (C : Type (max u v w)) (_ : L.Structure C), #C < κ ∧ ∃ (k : B ↪ₑ[L] C),
          BoundedStrongForcing κ C φ (k ∘ j ∘ v) (Fin.snoc (k ∘ j ∘ xs) (k b)) := Iff.rfl
end Clauses

section BoundedStrongProps
variable {κ : Cardinal.{max u v w}}

/-- **Persistence for bounded strong forcing**: `BoundedStrongForcing κ` is preserved upwards along
any elementary embedding `j : M ↪ₑ[L] N`. -/
theorem BoundedStrongForcing.of_elementaryEmbedding
    {M N : Type (max u v w)} [L.Structure M] [L.Structure N] (j : M ↪ₑ[L] N) {m : ℕ}
    {φ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (hM : BoundedStrongForcing κ M φ v xs) : BoundedStrongForcing κ N φ (j ∘ v) (j ∘ xs) := by
  induction φ generalizing M N with
  | falsum => exact hM
  | equal t₁ t₂ =>
    rw [boundedStrongForcing_equal] at hM ⊢
    rw [← Sum.comp_elim, HomClass.realize_term, HomClass.realize_term]; exact congrArg j hM
  | rel R ts =>
    rw [boundedStrongForcing_rel] at hM ⊢
    have hterm : (fun i ↦ (ts i).realize (Sum.elim (j ∘ v) (j ∘ xs))) =
        j ∘ fun i ↦ (ts i).realize (Sum.elim v xs) :=
      funext fun i ↦ by rw [← Sum.comp_elim, HomClass.realize_term]; rfl
    rw [hterm]; exact (j.toEmbedding.map_rel R _).2 hM
  | not _ _ => intro B _ hB k; exact hM B hB (k.comp j)
  | or _ _ ihφ ihψ => exact hM.imp (ihφ j) (ihψ j)
  | and _ _ _ _ => intro B _ hB k; exact hM B hB (k.comp j)
  | iSup _ ih => obtain ⟨i, hi⟩ := hM; exact ⟨i, ih i j hi⟩
  | iInf _ _ => intro B _ hB k i; exact hM B hB (k.comp j) i
  | ex _ ih =>
    obtain ⟨b, hb⟩ := (boundedStrongForcing_ex _ _ _).1 hM
    exact (boundedStrongForcing_ex _ _ _).2 ⟨j b, by simpa only [Fin.comp_snoc] using ih j hb⟩
  | all _ _ => intro B _ hB k b; exact hM B hB (k.comp j) b

/-- Bounded strong forcing is invariant under `L`-isomorphism. -/
theorem boundedStrongForcing_iff_of_equiv {M N : Type (max u v w)} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) {m : ℕ} (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    BoundedStrongForcing κ M φ v xs ↔ BoundedStrongForcing κ N φ (e ∘ v) (e ∘ xs) := by
  refine ⟨fun h ↦ h.of_elementaryEmbedding e.toElementaryEmbedding, fun h ↦ ?_⟩
  have h' := h.of_elementaryEmbedding e.symm.toElementaryEmbedding
  rwa [show (⇑e.symm.toElementaryEmbedding ∘ ⇑e ∘ v) = v from funext fun _ ↦ e.symm_apply_apply _,
    show (⇑e.symm.toElementaryEmbedding ∘ ⇑e ∘ xs) = xs from funext fun _ ↦ e.symm_apply_apply _]
    at h'

/-- **Finitary bounded strong forcing is truth**: on any structure `M` with `#M < κ`, bounded strong
forcing agrees with Tarski satisfaction for every finitary formula. -/
theorem finitary_boundedStrongForcing_iff_realize {M : Type (max u v w)} [L.Structure M]
    (hM : #M < κ) {m : ℕ} {φ : ForcingFormula L ι α m} (hφ : φ.IsFinitary)
    (v : α → M) (xs : Fin m → M) : BoundedStrongForcing κ M φ v xs ↔ φ.Realize v xs := by
  induction φ generalizing M with
  | falsum | equal _ _ | rel _ _ => simp
  | not φ ih =>
    rw [boundedStrongForcing_not, ForcingFormula.realize_not]
    refine ⟨fun h hr ↦ h M hM (.refl L M) ((ih hM hφ v xs).2 hr), fun h B _ hB j hBfor ↦ ?_⟩
    exact h ((ForcingFormula.IsFinitary.realize_iff_of_elementaryEmbedding (φ := φ) j hφ v xs).1
      ((ih hB hφ (j ∘ v) (j ∘ xs)).1 hBfor))
  | and φ ψ ihφ ihψ =>
    rw [boundedStrongForcing_and, ForcingFormula.realize_and]
    refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ B _ hB j ↦
      ⟨⟨B, inferInstance, hB, .refl L B, (ihφ hB hφ.1 (j ∘ v) (j ∘ xs)).2
          ((hφ.1.realize_iff_of_elementaryEmbedding j v xs).2 h₁)⟩,
       ⟨B, inferInstance, hB, .refl L B, (ihψ hB hφ.2 (j ∘ v) (j ∘ xs)).2
          ((hφ.2.realize_iff_of_elementaryEmbedding j v xs).2 h₂)⟩⟩⟩
    obtain ⟨⟨C₁, _, hC₁, k₁, h₁⟩, ⟨C₂, _, hC₂, k₂, h₂⟩⟩ := h M hM (.refl L M)
    exact ⟨(hφ.1.realize_iff_of_elementaryEmbedding k₁ v xs).1 ((ihφ hC₁ hφ.1 _ _).1 h₁),
      (hφ.2.realize_iff_of_elementaryEmbedding k₂ v xs).1 ((ihψ hC₂ hφ.2 _ _).1 h₂)⟩
  | or _ _ ihφ ihψ => simp [ihφ hM hφ.1 v xs, ihψ hM hφ.2 v xs]
  | iSup _ | iInf _ => exact hφ.elim
  | ex _ ih =>
    simp only [boundedStrongForcing_ex, ForcingFormula.realize_ex]
    exact exists_congr fun b ↦ ih hM hφ v (Fin.snoc xs b)
  | all φ ih =>
    rw [boundedStrongForcing_all, ForcingFormula.realize_all]
    refine ⟨fun h b ↦ ?_, fun h B _ hB j b ↦ ⟨B, inferInstance, hB, .refl L B,
      (ih hB hφ (j ∘ v) (Fin.snoc (j ∘ xs) b)).2
        (((ForcingFormula.isFinitary_all φ).2 hφ |>.realize_iff_of_elementaryEmbedding j v xs).2 h
          b)⟩⟩
    obtain ⟨C, _, hC, k, hfor⟩ := h M hM (.refl L M) b
    have hrealC := (ih hC hφ _ _).1 hfor
    rw [show Fin.snoc (⇑k ∘ ⇑(ElementaryEmbedding.refl L M) ∘ xs) (k b) = ⇑k ∘ Fin.snoc xs b from
      by ext r; refine Fin.lastCases (by simp) (fun _ ↦ by simp) r] at hrealC
    exact (ForcingFormula.IsFinitary.realize_iff_of_elementaryEmbedding (φ := φ) k hφ v
      (Fin.snoc xs b)).1 hrealC

/-- Specialization of `finitary_boundedStrongForcing_iff_realize` to `L.BoundedFormula`. -/
theorem ofBoundedFormula_boundedStrongForcing_iff_realize {M : Type (max u v w)} [L.Structure M]
    (hM : #M < κ) {m : ℕ} (φ : L.BoundedFormula α m) (v : α → M) (xs : Fin m → M) :
    BoundedStrongForcing κ M (ForcingFormula.ofBoundedFormula (ι := ι) φ) v xs ↔ φ.Realize v xs :=
  (finitary_boundedStrongForcing_iff_realize hM (ForcingFormula.isFinitary_ofBoundedFormula φ)
    v xs).trans (ForcingFormula.realize_ofBoundedFormula φ v xs)
end BoundedStrongProps

/-- A structure `M` *`< κ`-decides* `φ(v, xs)` if `M` `< κ`-strongly forces either `φ(v, xs)` or
`¬φ(v, xs)`. -/
@[expose] def BoundedDecides (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M]
    {m : ℕ} (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) : Prop :=
  BoundedStrongForcing κ M φ v xs ∨ BoundedStrongForcing κ M φ.not v xs

section BoundedDecidesProps
variable {κ : Cardinal.{max u v w}}

theorem BoundedDecides.of_elementaryEmbedding {M N : Type (max u v w)} [L.Structure M]
    [L.Structure N] (j : M ↪ₑ[L] N) {m : ℕ} {φ : ForcingFormula L ι α m} {v : α → M}
    {xs : Fin m → M} (h : BoundedDecides κ M φ v xs) :
    BoundedDecides κ N φ (j ∘ v) (j ∘ xs) :=
  h.imp (·.of_elementaryEmbedding j) (·.of_elementaryEmbedding j)

/-- No structure of cardinality `< κ` can simultaneously `< κ`-strongly force both `φ` and `¬φ`. -/
theorem not_boundedStrongForcing_and_not {M : Type (max u v w)} [L.Structure M]
    (hM : #M < κ) {m : ℕ} (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    ¬ (BoundedStrongForcing κ M φ v xs ∧ BoundedStrongForcing κ M φ.not v xs) := fun ⟨h₁, h₂⟩ ↦
  h₂ M hM (.refl L M) h₁

theorem BoundedDecides.not {M : Type (max u v w)} [L.Structure M] {m : ℕ}
    {φ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (h : BoundedDecides κ M φ v xs) : BoundedDecides κ M φ.not v xs :=
  h.elim (fun h₁ ↦ Or.inr fun B _ hB j hBnot ↦ hBnot B hB (.refl L B) (h₁.of_elementaryEmbedding j))
    Or.inl

/-- **Bounded decision extension lemma**: every structure `M` with `#M < κ` admits an elementary
extension `B` with `#B < κ` that `< κ`-decides `φ(v, xs)`. -/
theorem exists_bounded_elementary_decides (M : Type (max u v w)) [L.Structure M] (hM : #M < κ)
    {m : ℕ} (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    ∃ (B : Type (max u v w)) (_ : L.Structure B), #B < κ ∧ ∃ (j : M ↪ₑ[L] B),
      BoundedDecides κ B φ (j ∘ v) (j ∘ xs) := by
  by_cases h : BoundedStrongForcing κ M φ.not v xs
  · exact ⟨M, inferInstance, hM, .refl L M, Or.inr h⟩
  · rw [boundedStrongForcing_not] at h; push Not at h
    obtain ⟨B, instB, hB, j, hfor⟩ := h; exact ⟨B, instB, hB, j, Or.inl hfor⟩

/-- **Bounded no-choices lemma**: if `ℵ₀ < κ`, `L.card < κ`, `#B < κ`, `#C < κ`, and `B ⪰ M`
`< κ`-strongly forces `φ(v, xs)`, then any `C ⪰ M` that `< κ`-decides `φ(v, xs)` must
`< κ`-strongly force `φ(v, xs)`. -/
theorem boundedStrongForcing_of_decides (hκ_unc : ℵ₀ < κ) (hκ_lang : Cardinal.lift.{w} L.card < κ)
    {M B C : Type (max u v w)} [L.Structure M] [L.Structure B] [L.Structure C]
    (hB_card : #B < κ) (hC_card : #C < κ) (j₁ : M ↪ₑ[L] B) (j₂ : M ↪ₑ[L] C) {m : ℕ}
    {φ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (hB : BoundedStrongForcing κ B φ (j₁ ∘ v) (j₁ ∘ xs))
    (hdec : BoundedDecides κ C φ (j₂ ∘ v) (j₂ ∘ xs)) :
    BoundedStrongForcing κ C φ (j₂ ∘ v) (j₂ ∘ xs) := by
  rcases hdec with hC | hCnot
  · exact hC
  · exfalso
    obtain ⟨D, _, hD_card, k₁, k₂, hcomm⟩ :=
      exists_elementary_amalgamation_card_lt hκ_unc hκ_lang hB_card hC_card j₁ j₂
    have hD₁ := hB.of_elementaryEmbedding k₁
    rw [show (⇑k₁ ∘ ⇑j₁ ∘ v) = ⇑k₂ ∘ ⇑j₂ ∘ v from bcomp_eq_of_emb_eq hcomm v,
        show (⇑k₁ ∘ ⇑j₁ ∘ xs) = ⇑k₂ ∘ ⇑j₂ ∘ xs from bcomp_eq_of_emb_eq hcomm xs] at hD₁
    exact not_boundedStrongForcing_and_not hD_card φ _ _ ⟨hD₁, hCnot.of_elementaryEmbedding k₂⟩
end BoundedDecidesProps

/-- **Bounded downward witness shrinking**: if `ℵ₀ ≤ μ`, `L.card ≤ μ < κ`, `#M ≤ μ`, `#N < κ`,
and `N ⪰ M` `< κ`-strongly forces `φ(j ∘ v, j ∘ xs)`, then there is an intermediate elementary
extension `E` of `M` inside `N` with `#E ≤ μ` that still `< κ`-strongly forces `φ`. -/
theorem exists_bounded_elementary_strongForcing_card_le
    (κ μ : Cardinal.{max u v w}) (hμ_inf : ℵ₀ ≤ μ)
    (hμ_lang : Cardinal.lift.{w} L.card ≤ μ) (hμ_lt : μ < κ)
    {m : ℕ} (φ : ForcingFormula L ι α m) :
    ∀ (M N : Type (max u v w)) [L.Structure M] [L.Structure N]
      (j : M ↪ₑ[L] N) (v : α → M) (xs : Fin m → M),
      #M ≤ μ → #N < κ → BoundedStrongForcing κ N φ (j ∘ v) (j ∘ xs) →
      ∃ (E : Type (max u v w)) (_ : L.Structure E) (i : E ↪ₑ[L] N) (j₀ : M ↪ₑ[L] E),
        i.comp j₀ = j ∧ #E ≤ μ ∧ BoundedStrongForcing κ E φ (j₀ ∘ v) (j₀ ∘ xs) := by
  have hκ_unc : ℵ₀ < κ := hμ_inf.trans_lt hμ_lt
  have hκ_lang : Cardinal.lift.{w} L.card < κ := hμ_lang.trans_lt hμ_lt
  induction φ with
  | falsum => exact fun M _ _ _ j _ _ hM _ hN ↦ ⟨M, inferInstance, j, .refl L M, rfl, hM, hN⟩
  | equal t₁ t₂ =>
    intro M N _ _ j v xs hM _ hN; refine ⟨M, inferInstance, j, .refl L M, rfl, hM, ?_⟩
    rw [boundedStrongForcing_equal] at hN ⊢
    rw [← Sum.comp_elim, HomClass.realize_term, HomClass.realize_term] at hN
    exact j.injective hN
  | rel R ts =>
    intro M N _ _ j v xs hM _ hN; refine ⟨M, inferInstance, j, .refl L M, rfl, hM, ?_⟩
    rw [boundedStrongForcing_rel] at hN ⊢
    have ht : (fun i ↦ (ts i).realize (Sum.elim (j ∘ v) (j ∘ xs))) =
        j ∘ fun i ↦ (ts i).realize (Sum.elim v xs) :=
      funext fun i ↦ by rw [← Sum.comp_elim, HomClass.realize_term]; rfl
    rw [ht] at hN; exact (j.toEmbedding.map_rel R _).1 hN
  | not φ _ =>
    intro M N _ _ j v xs hM hN_card hN; refine ⟨M, inferInstance, j, .refl L M, rfl, hM, ?_⟩
    intro B _ hB_card f hB; change BoundedStrongForcing κ B φ (⇑f ∘ v) (⇑f ∘ xs) at hB
    obtain ⟨P, _, hP_card, k₁, k₂, hcomm⟩ :=
      exists_elementary_amalgamation_card_lt hκ_unc hκ_lang hB_card hN_card f j
    have hP := hB.of_elementaryEmbedding k₁
    rw [show (⇑k₁ ∘ ⇑f ∘ v) = ⇑k₂ ∘ ⇑j ∘ v from bcomp_eq_of_emb_eq hcomm v,
        show (⇑k₁ ∘ ⇑f ∘ xs) = ⇑k₂ ∘ ⇑j ∘ xs from bcomp_eq_of_emb_eq hcomm xs] at hP
    exact hN P hP_card k₂ hP
  | or φ ψ ihφ ihψ =>
    intro M N _ _ j v xs hM hN_card hN
    rcases (boundedStrongForcing_or φ ψ _ _).1 hN with h₁ | h₂
    · obtain ⟨E, _, i, j₀, hc, hE, h⟩ := ihφ M N j v xs hM hN_card h₁
      exact ⟨E, inferInstance, i, j₀, hc, hE, Or.inl h⟩
    · obtain ⟨E, _, i, j₀, hc, hE, h⟩ := ihψ M N j v xs hM hN_card h₂
      exact ⟨E, inferInstance, i, j₀, hc, hE, Or.inr h⟩
  | and φ ψ _ _ =>
    intro M N _ _ j v xs hM hN_card hN; refine ⟨M, inferInstance, j, .refl L M, rfl, hM, ?_⟩
    intro B _ hB_card f
    obtain ⟨P, _, hP_card, k₁, k₂, hcomm⟩ :=
      exists_elementary_amalgamation_card_lt hκ_unc hκ_lang hB_card hN_card f j
    obtain ⟨⟨C₁, _, hC₁_card, m₁, hC₁⟩, ⟨C₂, _, hC₂_card, m₂, hC₂⟩⟩ :=
      (boundedStrongForcing_and φ ψ _ _).1 hN P hP_card k₂
    rw [bcomp_amalg m₁ hcomm v, bcomp_amalg m₁ hcomm xs] at hC₁
    rw [bcomp_amalg m₂ hcomm v, bcomp_amalg m₂ hcomm xs] at hC₂
    exact ⟨⟨C₁, inferInstance, hC₁_card, m₁.comp k₁, hC₁⟩,
      ⟨C₂, inferInstance, hC₂_card, m₂.comp k₁, hC₂⟩⟩
  | iSup φs ih =>
    intro M N _ _ j v xs hM hN_card hN
    obtain ⟨idx, hidx⟩ := (boundedStrongForcing_iSup φs _ _).1 hN
    obtain ⟨E, _, i, j₀, hc, hE, h⟩ := ih idx M N j v xs hM hN_card hidx
    exact ⟨E, inferInstance, i, j₀, hc, hE, ⟨idx, h⟩⟩
  | iInf φs _ =>
    intro M N _ _ j v xs hM hN_card hN; refine ⟨M, inferInstance, j, .refl L M, rfl, hM, ?_⟩
    intro B _ hB_card f idx
    obtain ⟨P, _, hP_card, k₁, k₂, hcomm⟩ :=
      exists_elementary_amalgamation_card_lt hκ_unc hκ_lang hB_card hN_card f j
    obtain ⟨C, _, hC_card, m, hC⟩ := (boundedStrongForcing_iInf φs _ _).1 hN P hP_card k₂ idx
    rw [bcomp_amalg m hcomm v, bcomp_amalg m hcomm xs] at hC
    exact ⟨C, inferInstance, hC_card, m.comp k₁, hC⟩
  | ex φ ih =>
    intro M N _ _ j v xs hM hN_card hN
    obtain ⟨b, hb⟩ := (boundedStrongForcing_ex φ _ _).1 hN
    have hs : #(Set.range j ∪ {b} : Set N) ≤ μ := (Cardinal.mk_union_le _ _).trans
      ((add_le_add (Cardinal.mk_range_le.trans hM)
        (by simpa using Cardinal.one_le_aleph0.trans hμ_inf)).trans_eq
          (Cardinal.add_eq_self hμ_inf))
    obtain ⟨S, hsub, hScard⟩ :=
      exists_elementarySubstructure_card_le_same (Set.range j ∪ {b}) μ hμ_inf hs hμ_lang
    let j₁Fun : M → S := fun x ↦ ⟨j x, hsub (Or.inl ⟨x, rfl⟩)⟩
    let j₁ : M ↪ₑ[L] S := ⟨j₁Fun, fun {_} ψ ys ↦
      (S.subtype.map_formula ψ (j₁Fun ∘ ys)).symm.trans (j.map_formula ψ ys)⟩
    let b₁ : S := ⟨b, hsub (Or.inr rfl)⟩
    have hsnoc : ⇑S.subtype ∘ Fin.snoc (⇑j₁ ∘ xs) b₁ = Fin.snoc (⇑j ∘ xs) b := by
      ext r; refine Fin.lastCases (by simp [b₁]) (fun _ ↦ by
        simp only [Function.comp_apply, Fin.snoc_castSucc]; rfl) r
    have hv₁ : ⇑S.subtype ∘ ⇑j₁ ∘ v = ⇑j ∘ v := rfl
    rw [← hv₁, ← hsnoc] at hb
    obtain ⟨E, _, i, j₂, hc₂, hEcard, hE⟩ :=
      ih S N S.subtype (j₁ ∘ v) (Fin.snoc (j₁ ∘ xs) b₁) hScard hN_card hb
    refine ⟨E, inferInstance, i, j₂.comp j₁, by ext x; exact DFunLike.congr_fun hc₂ (j₁ x),
      hEcard, ?_⟩
    rw [boundedStrongForcing_ex]; refine ⟨j₂ b₁, ?_⟩; rwa [Fin.comp_snoc] at hE
  | all φ _ =>
    intro M N _ _ j v xs hM hN_card hN; refine ⟨M, inferInstance, j, .refl L M, rfl, hM, ?_⟩
    intro B _ hB_card f b
    obtain ⟨P, _, hP_card, k₁, k₂, hcomm⟩ :=
      exists_elementary_amalgamation_card_lt hκ_unc hκ_lang hB_card hN_card f j
    obtain ⟨C, _, hC_card, m, hC⟩ := (boundedStrongForcing_all φ _ _).1 hN P hP_card k₂ (k₁ b)
    have hsnoc : Fin.snoc (⇑m ∘ ⇑k₂ ∘ ⇑j ∘ xs) (m (k₁ b)) =
        Fin.snoc (α := fun _ ↦ C) (⇑(m.comp k₁) ∘ ⇑f ∘ xs) ((m.comp k₁) b) := by
      ext r; refine Fin.lastCases (by simp) (fun r₀ ↦ ?_) r
      simp only [Fin.snoc_castSucc, Function.comp_apply, ElementaryEmbedding.comp_apply]
      exact congrArg m (DFunLike.congr_fun hcomm.symm (xs r₀))
    rw [bcomp_amalg m hcomm v, hsnoc] at hC
    exact ⟨C, inferInstance, hC_card, m.comp k₁, hC⟩

/-- **Bounded `≤ μ` decision extension lemma**: if `ℵ₀ ≤ μ`, `L.card ≤ μ < κ`, and `#M ≤ μ`,
then `M` admits an elementary extension `B` with `#B ≤ μ` that `< κ`-decides `φ(v, xs)`. -/
theorem exists_bounded_elementary_decides_card_le
    (κ μ : Cardinal.{max u v w}) (hμ_inf : ℵ₀ ≤ μ)
    (hμ_lang : Cardinal.lift.{w} L.card ≤ μ) (hμ_lt : μ < κ)
    (M : Type (max u v w)) [L.Structure M] (hM : #M ≤ μ)
    {m : ℕ} (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    ∃ (B : Type (max u v w)) (_ : L.Structure B), #B ≤ μ ∧ ∃ (j : M ↪ₑ[L] B),
      BoundedDecides κ B φ (j ∘ v) (j ∘ xs) := by
  by_cases h : BoundedStrongForcing κ M φ.not v xs
  · exact ⟨M, inferInstance, hM, .refl L M, Or.inr h⟩
  · rw [boundedStrongForcing_not] at h; push Not at h
    obtain ⟨B₁, _, hB₁_card, j₁, hB₁⟩ := h
    obtain ⟨E, _, _, j₀, _, hE_card, hE⟩ := exists_bounded_elementary_strongForcing_card_le κ μ
      hμ_inf hμ_lang hμ_lt φ M B₁ j₁ v xs hM hB₁_card hB₁
    exact ⟨E, inferInstance, hE_card, j₀, Or.inl hE⟩

end BoundedStrongForcingSection

/-! ### 3. Bounded-Cardinality Generic Structures -/
section BoundedGenerics
variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}
/-- A structure `M` is *`< κ`-bounded `A`-generic* for `A : FragmentInf L ι` if `M` `< κ`-decides
every formula in `A` on every tuple of elements of `M`. -/
@[expose] def IsBoundedGeneric (κ : Cardinal.{max u v w}) (A : FragmentInf L ι)
    (M : Type (max u v w)) [L.Structure M] : Prop :=
  ∀ {m : ℕ} {ψ : ForcingFormula L ι Empty m},
    (⟨m, ψ⟩ : Σ m, ForcingFormula L ι Empty m) ∈ A →
    ∀ xs : Fin m → M, BoundedDecides κ M ψ Empty.elim xs

/-- A structure `M` with free-variable assignment `v : α → M` is *`< κ`-bounded `(A, v)`-generic*
for `A : ParamFragmentInf L ι α` if `M` `< κ`-decides every `⟨m, ψ⟩ ∈ A` at `(v, xs)`. -/
@[expose] def IsBoundedParamGeneric (κ : Cardinal.{max u v w}) (A : ParamFragmentInf L ι α)
    (M : Type (max u v w)) [L.Structure M] (v : α → M) : Prop :=
  ∀ {m : ℕ} {ψ : ForcingFormula L ι α m},
    (⟨m, ψ⟩ : Σ m, ForcingFormula L ι α m) ∈ A →
    ∀ xs : Fin m → M, BoundedDecides κ M ψ v xs

private inductive BFragStep (ι : Type uι) : Type uι
  | not | ofNot | left | right | idx (i : ι) | body | dualEx

private def applyBFragStep :
    BFragStep ι → (Σ m : ℕ, ForcingFormula L ι α m) → Option (Σ m : ℕ, ForcingFormula L ι α m)
  | .not, ⟨m, φ⟩ => some ⟨m, φ.not⟩
  | .ofNot, ⟨m, .not φ⟩ => some ⟨m, φ⟩
  | .left, ⟨m, .and φ _⟩ | .left, ⟨m, .or φ _⟩ => some ⟨m, φ⟩
  | .right, ⟨m, .and _ ψ⟩ | .right, ⟨m, .or _ ψ⟩ => some ⟨m, ψ⟩
  | .idx i, ⟨m, .iSup φs⟩ | .idx i, ⟨m, .iInf φs⟩ => some ⟨m, φs i⟩
  | .body, ⟨m, .ex φ⟩ | .body, ⟨m, .all φ⟩ => some ⟨m + 1, φ⟩
  | .dualEx, ⟨m, .all φ⟩ => some ⟨m, φ.not.ex⟩
  | _, _ => none
private def applyBFragPath :
    List (BFragStep ι) → (Σ m : ℕ, ForcingFormula L ι α m) → Option (Σ m, ForcingFormula L ι α m)
  | [], p => some p
  | s :: l, p => (applyBFragPath l p).bind (applyBFragStep s)
private theorem exists_applyBFragPath_of_inGeneratedFragment
    {S : Set (Σ m : ℕ, ForcingFormula L ι α m)} {q : Σ m : ℕ, ForcingFormula L ι α m}
    (hq : InGeneratedFragment S q) :
    ∃ (p : ↥S) (l : List (BFragStep ι)), applyBFragPath l p.1 = some q := by
  have step : ∀ {q₁ q₂} (s : BFragStep ι),
      (∃ (p : ↥S) (l : List (BFragStep ι)), applyBFragPath l p.1 = some q₁) →
      applyBFragStep s q₁ = some q₂ →
      ∃ (p : ↥S) (l : List (BFragStep ι)), applyBFragPath l p.1 = some q₂ :=
    fun s ⟨p, l, hl⟩ hs ↦ ⟨p, s :: l, by simp [applyBFragPath, hl, hs]⟩
  induction hq with
  | of_mem hp => exact ⟨⟨_, hp⟩, [], rfl⟩
  | not _ ih => exact step .not ih rfl
  | of_not _ ih => exact step .ofNot ih rfl
  | and_left _ ih | or_left _ ih => exact step .left ih rfl
  | and_right _ ih | or_right _ ih => exact step .right ih rfl
  | iSup _ i ih | iInf _ i ih => exact step (.idx i) ih rfl
  | ex _ ih | all _ ih => exact step .body ih rfl
  | all_dual_ex _ ih => exact step .dualEx ih rfl
private theorem card_bFragStep_eq (ι : Type uι) : #(BFragStep ι) = (6 : Cardinal.{uι}) + #ι := by
  let toF : BFragStep ι → ULift.{uι} (Fin 6) ⊕ ι
    | .not => .inl ⟨0⟩ | .ofNot => .inl ⟨1⟩ | .left => .inl ⟨2⟩ | .right => .inl ⟨3⟩
    | .body => .inl ⟨4⟩ | .dualEx => .inl ⟨5⟩ | .idx i => .inr i
  let invF : ULift.{uι} (Fin 6) ⊕ ι → BFragStep ι
    | .inl ⟨⟨0, _⟩⟩ => .not | .inl ⟨⟨1, _⟩⟩ => .ofNot | .inl ⟨⟨2, _⟩⟩ => .left
    | .inl ⟨⟨3, _⟩⟩ => .right | .inl ⟨⟨4, _⟩⟩ => .body | .inl ⟨⟨5, _⟩⟩ => .dualEx
    | .inr i => .idx i
  let e : BFragStep ι ≃ ULift.{uι} (Fin 6) ⊕ ι :=
    ⟨toF, invF, fun s ↦ by cases s <;> rfl, fun
      | .inl ⟨⟨0, _⟩⟩ | .inl ⟨⟨1, _⟩⟩ | .inl ⟨⟨2, _⟩⟩ | .inl ⟨⟨3, _⟩⟩
      | .inl ⟨⟨4, _⟩⟩ | .inl ⟨⟨5, _⟩⟩ | .inr _ => rfl⟩
  rw [Cardinal.mk_congr e, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
    Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin]; simp

/-- Cardinality bound for generated fragments: if `ℵ₀ < κ`, `#ι < κ`, and `#S < κ`, then the
fragment closure `{ p | InGeneratedFragment S p }` has cardinality `< κ`. -/
theorem card_inGeneratedFragment_lt {κ : Cardinal.{max u v w}} (hκ_unc : ℵ₀ < κ)
    (hκ_idx : Cardinal.lift.{max u v w} #ι < Cardinal.lift.{uι} κ)
    (S : Set (Σ m : ℕ, ForcingFormula L ι α m))
    (hS : Cardinal.lift.{w} #S < Cardinal.lift.{max uα uι} κ) :
    Cardinal.lift.{w} #{ p | InGeneratedFragment S p } < Cardinal.lift.{max uα uι} κ := by
  classical
  let G := { p | InGeneratedFragment S p }
  have hsurj : ∀ x : ↥G, ∃ z : ↥S × List (BFragStep ι), applyBFragPath z.2 z.1.1 = some x.1 :=
    fun ⟨_, hq⟩ ↦ let ⟨p, l, hl⟩ := exists_applyBFragPath_of_inGeneratedFragment hq; ⟨⟨p, l⟩, hl⟩
  have hinj : Function.Injective (fun x : ↥G ↦ (hsurj x).choose) := fun x y hxy ↦ by
    have hx := (hsurj x).choose_spec; have hy := (hsurj y).choose_spec
    rw [show (hsurj x).choose = (hsurj y).choose from hxy] at hx
    exact Subtype.ext (Option.some.inj (hx.symm.trans hy))
  have hκ_unc' : ℵ₀ < Cardinal.lift.{uι} κ := by
    simpa using (Cardinal.lift_lt.{max u v w, uι}).2 hκ_unc
  have hstep_lt : Cardinal.lift.{max u v w} #(BFragStep ι) < Cardinal.lift.{uι} κ := by
    rw [card_bFragStep_eq, Cardinal.lift_add, Cardinal.lift_ofNat]
    exact Cardinal.add_lt_of_lt hκ_unc'.le (Cardinal.ofNat_lt_aleph0.trans hκ_unc') hκ_idx
  have hlist_lt : Cardinal.lift.{max u v w} #(List (BFragStep ι)) < Cardinal.lift.{uι} κ :=
    (Cardinal.lift_le.2 (Cardinal.mk_list_le_max (BFragStep ι))).trans_lt
      (by rw [Cardinal.lift_max, Cardinal.lift_aleph0]; exact max_lt hκ_unc' hstep_lt)
  have hlist_lt' : Cardinal.lift.{max u v uα w} #(List (BFragStep ι)) <
      Cardinal.lift.{max uα uι} κ := by
    simpa [Cardinal.lift_lift] using Cardinal.lift_lt.{max u v uι w, uα}.2 hlist_lt
  have hκ_unc'' : ℵ₀ ≤ Cardinal.lift.{max uα uι} κ := by
    rw [← Cardinal.lift_aleph0.{max uα uι, max u v w}]; exact Cardinal.lift_le.2 hκ_unc.le
  calc Cardinal.lift.{w} #G ≤ Cardinal.lift.{w} #(↥S × List (BFragStep ι)) :=
      Cardinal.lift_le.2 (Cardinal.mk_le_of_injective hinj)
    _ = Cardinal.lift.{w} #S * Cardinal.lift.{max u v uα w} #(List (BFragStep ι)) := by
      rw [Cardinal.mk_prod, Cardinal.lift_mul]; congr 1
      · rw [← Cardinal.mk_uLift, ← Cardinal.mk_uLift, ← Cardinal.mk_uLift]
        exact Cardinal.mk_congr (Equiv.ulift.trans (Equiv.ulift.trans Equiv.ulift.symm))
      · rw [Cardinal.lift_lift, ← Cardinal.mk_uLift, ← Cardinal.mk_uLift]
        exact Cardinal.mk_congr (Equiv.ulift.trans Equiv.ulift.symm)
    _ < Cardinal.lift.{max uα uι} κ := Cardinal.mul_lt_of_lt hκ_unc'' hS hlist_lt'

/-- Existence of a `< κ`-bounded `ParamFragmentInf` containing any `< κ`-bounded generator set `S`
when `ℵ₀ < κ` and `#ι < κ`. -/
theorem exists_paramFragmentInf_card_lt {κ : Cardinal.{max u v w}} (hκ_unc : ℵ₀ < κ)
    (hκ_idx : Cardinal.lift.{max u v w} #ι < Cardinal.lift.{uι} κ)
    (S : Set (Σ m : ℕ, ForcingFormula L ι α m))
    (hS : Cardinal.lift.{w} #S < Cardinal.lift.{max uα uι} κ) :
    ∃ A : ParamFragmentInf L ι α,
      S ⊆ A.toSet ∧ Cardinal.lift.{w} #A.toSet < Cardinal.lift.{max uα uι} κ :=
  ⟨⟨{ p | InGeneratedFragment S p }, .not, .of_not, .and_left, .and_right, .or_left, .or_right,
    .iSup, .iInf, .ex, .all, .all_dual_ex⟩, fun _ hp ↦ .of_mem hp,
    card_inGeneratedFragment_lt hκ_unc hκ_idx S hS⟩

/-- Existence of a `< κ`-bounded parameter-free `FragmentInf` containing `φ` when `ℵ₀ < κ` and
`#ι < κ`. -/
theorem exists_fragmentInf_ofFormula_card_lt {κ : Cardinal.{max u v w}} (hκ_unc : ℵ₀ < κ)
    (hκ_idx : Cardinal.lift.{max u v w} #ι < Cardinal.lift.{uι} κ)
    {m : ℕ} (φ : ForcingFormula L ι Empty m) : ∃ A : FragmentInf L ι,
      (⟨m, φ⟩ : Σ m, ForcingFormula L ι Empty m) ∈ A ∧
      Cardinal.lift.{w} #A.toSet < Cardinal.lift.{uι} κ := by
  have h1 : Cardinal.lift.{w} #({⟨m, φ⟩} : Set (Σ k : ℕ, ForcingFormula L ι Empty k)) <
      Cardinal.lift.{uι} κ := by
    rw [Cardinal.mk_singleton, Cardinal.lift_one]
    exact Cardinal.one_lt_aleph0.trans (by simpa using (Cardinal.lift_lt.{max u v w, uι}).2 hκ_unc)
  exact ⟨⟨⟨{ p | InGeneratedFragment {⟨m, φ⟩} p }, .not, .of_not, .and_left, .and_right, .or_left,
      .or_right, .iSup, .iInf, .ex, .all⟩, .all_dual_ex⟩,
    .of_mem rfl, card_inGeneratedFragment_lt hκ_unc hκ_idx {⟨m, φ⟩} h1⟩

private structure BChainStage (L : Language.{u, v}) (Ω : Type (max u v w)) where
  carrier : Set Ω
  str : L.Structure carrier
private def BChainStage.Le {Ω : Type (max u v w)} (s₁ s₂ : BChainStage L Ω) : Prop :=
  ∃ h : s₁.carrier ⊆ s₂.carrier, ∀ {n : ℕ} (φ : L.Formula (Fin n)) (x : Fin n → s₁.carrier),
    @Formula.Realize L s₂.carrier s₂.str _ φ (fun i ↦ ⟨(x i).1, h (x i).2⟩) ↔
      @Formula.Realize L s₁.carrier s₁.str _ φ x
private theorem BChainStage.Le.refl {Ω : Type (max u v w)} (s : BChainStage L Ω) : s.Le s :=
  ⟨Set.Subset.rfl, fun _ _ ↦ Iff.rfl⟩
private theorem BChainStage.Le.trans {Ω : Type (max u v w)} {s₁ s₂ s₃ : BChainStage L Ω}
    (h₁₂ : s₁.Le s₂) (h₂₃ : s₂.Le s₃) : s₁.Le s₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun φ x ↦ (h₂₃.2 φ (fun i ↦ ⟨(x i).1, h₁₂.1 (x i).2⟩)).trans (h₁₂.2 φ x)⟩
private def BChainStage.Le.toElementary {Ω : Type (max u v w)} {s₁ s₂ : BChainStage L Ω}
    (h : s₁.Le s₂) : @ElementaryEmbedding L s₁.carrier s₂.carrier s₁.str s₂.str :=
  let _ := s₁.str; let _ := s₂.str
  { toFun := fun x ↦ ⟨x.1, h.1 x.2⟩, map_formula' := fun _ φ x ↦ h.2 φ x }
private def withBotBStage {Ω J : Type (max u v w)} (base : BChainStage L Ω)
    (F : J → BChainStage L Ω) : WithBot J → BChainStage L Ω
  | ⊥ => base
  | (x : J) => F x
private theorem withBotBStage_mono {Ω J : Type (max u v w)} [LinearOrder J]
    {base : BChainStage L Ω} {F : J → BChainStage L Ω}
    (hbot : ∀ x, base.Le (F x)) (hmono : ∀ x y, x < y → (F x).Le (F y)) :
    ∀ p q : WithBot J, p ≤ q → (withBotBStage base F p).Le (withBotBStage base F q)
  | ⊥, ⊥, _ => .refl _
  | ⊥, (y : J), _ => hbot y
  | (x : J), ⊥, hpq => False.elim (not_le_of_gt (WithBot.bot_lt_coe x) hpq)
  | (x : J), (y : J), hpq =>
      (WithBot.coe_le_coe.1 hpq).eq_or_lt.elim (fun h ↦ h ▸ .refl _) (hmono x y)

private noncomputable def unionBChainStage {Ω J : Type (max u v w)} [Preorder J]
    [IsDirectedOrder J] [Nonempty J]
    (S : J → BChainStage L Ω) (hS : ∀ i j, i ≤ j → (S i).Le (S j)) :
    { U : BChainStage L Ω // U.carrier = ⋃ j, (S j).carrier ∧ ∀ j, (S j).Le U } := by
  let _ : ∀ j, L.Structure (S j).carrier := fun j ↦ (S j).str
  let f : ∀ i j, i ≤ j → (S i).carrier ↪ₑ[L] (S j).carrier := fun i j h ↦ (hS i j h).toElementary
  have : DirectedSystem (fun j ↦ (S j).carrier) (fun i j h ↦ (f i j h).toEmbedding) :=
    { map_self := fun {_} _ ↦ rfl, map_map := fun {_ _ _} _ _ _ ↦ rfl }
  let D := Language.DirectLimit (fun j ↦ (S j).carrier) (fun i j h ↦ (f i j h).toEmbedding)
  let Uset : Set Ω := ⋃ j, (S j).carrier
  let toU : D → ↥Uset := Quotient.lift
    (fun p : Σ j, (S j).carrier ↦ ⟨p.2.1, Set.mem_iUnion.2 ⟨p.1, p.2.2⟩⟩)
    (fun p q hrel ↦ by
      rcases hrel with ⟨_, _, _, hxy⟩
      exact Subtype.ext (show p.2.1 = q.2.1 from congrArg Subtype.val hxy))
  have hbij : Function.Bijective toU := ⟨fun a b hab ↦ Quotient.inductionOn₂ a b (fun p q h ↦ by
      obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) p.1 q.1
      exact Quotient.sound ⟨k, hik, hjk,
        Subtype.ext (show p.2.1 = q.2.1 from congrArg Subtype.val h)⟩) hab,
    fun ⟨u, hu⟩ ↦ let ⟨j, hj⟩ := Set.mem_iUnion.1 hu; ⟨Quotient.mk _ ⟨j, ⟨u, hj⟩⟩, rfl⟩⟩
  let e : D ≃ ↥Uset := Equiv.ofBijective toU hbij
  let strU : L.Structure Uset := e.inducedStructure
  let eIso : @Language.Equiv L D Uset _ strU := e.inducedStructureEquiv
  refine ⟨⟨Uset, strU⟩, rfl, fun j ↦ ⟨fun x hx ↦ Set.mem_iUnion.2 ⟨j, hx⟩, fun {n} φ x ↦ ?_⟩⟩
  let emb : @ElementaryEmbedding L (S j).carrier Uset (S j).str strU :=
    eIso.toElementaryEmbedding.comp (DirectLimit.ofElementary L J (fun i ↦ (S i).carrier) f j)
  have hemb : ∀ y : (S j).carrier, emb y = ⟨y.1, Set.mem_iUnion.2 ⟨j, y.2⟩⟩ := fun _ ↦ rfl
  simpa only [Function.comp_def, hemb] using emb.map_formula φ x

private noncomputable def placeBExtensionStage {I U : Type (max u v w)}
    (s : BChainStage L (Option I × U)) (a : I)
    (hdisj : Disjoint s.carrier (Set.range (Prod.mk (some a))))
    (B : Type (max u v w)) [L.Structure B] (j : @ElementaryEmbedding L s.carrier B s.str _)
    (hcard : #B ≤ #U) :
    { s' : BChainStage L (Option I × U) //
      s.Le s' ∧ s'.carrier ⊆ s.carrier ∪ Set.range (Prod.mk (some a)) ∧
      ∃ e : @Language.Equiv L B s'.carrier _ s'.str, ∀ x : s.carrier, (e (j x)).1 = x.1 } := by
  classical
  let _ : L.Structure s.carrier := s.str
  let g : B ↪ U := Classical.choice ((Cardinal.le_def B U).1 hcard)
  let embed : B → Option I × U := fun b ↦
    if hb : b ∈ Set.range j then (hb.choose).1 else (some a, g b)
  have hembed_j : ∀ x : s.carrier, embed (j x) = x.1 := fun x ↦ by
    have hmem : j x ∈ Set.range j := ⟨x, rfl⟩
    simp only [embed, hmem, ↓reduceDIte]; exact congrArg Subtype.val (j.injective hmem.choose_spec)
  have hinj : Function.Injective embed := fun b₁ b₂ h ↦ by
    dsimp only [embed] at h
    by_cases h₁ : b₁ ∈ Set.range j <;> by_cases h₂ : b₂ ∈ Set.range j <;>
      simp only [h₁, h₂, ↓reduceDIte] at h
    · rw [← h₁.choose_spec, ← h₂.choose_spec, Subtype.ext h]
    · exact False.elim (Set.disjoint_left.1 hdisj h₁.choose.2 ⟨g b₂, h.symm⟩)
    · exact False.elim (Set.disjoint_left.1 hdisj h₂.choose.2 ⟨g b₁, h⟩)
    · exact g.injective (Prod.mk.inj h).2
  let S' : Set (Option I × U) := Set.range embed
  let e : B ≃ ↥S' := Equiv.ofInjective embed hinj
  let str' : L.Structure S' := e.inducedStructure
  let eIso : @Language.Equiv L B S' _ str' := e.inducedStructureEquiv
  have hsub : s.carrier ⊆ S' := fun x hx ↦ ⟨j ⟨x, hx⟩, hembed_j ⟨x, hx⟩⟩
  have hLe : s.Le ⟨S', str'⟩ := ⟨hsub, fun {n} φ x ↦ by
    let emb : @ElementaryEmbedding L s.carrier S' s.str str' := eIso.toElementaryEmbedding.comp j
    have hemb : ∀ y : s.carrier, emb y = ⟨y.1, hsub y.2⟩ := fun y ↦ Subtype.ext (hembed_j y)
    simpa only [Function.comp_def, hemb] using emb.map_formula φ x⟩
  have hcov : S' ⊆ s.carrier ∪ Set.range (Prod.mk (some a)) := by
    rintro _ ⟨b, rfl⟩; dsimp only [embed]; split_ifs with hb
    exacts [Or.inl hb.choose.2, Or.inr ⟨g b, rfl⟩]
  exact ⟨⟨S', str'⟩, hLe, hcov, eIso, hembed_j⟩

private theorem card_fin_fun_le {μ : Cardinal.{w}} (hμ_inf : ℵ₀ ≤ μ)
    {C : Type w} (hC : #C ≤ μ) : ∀ m : ℕ, #(Fin m → C) ≤ μ
  | 0 => by rw [Cardinal.mk_eq_one]; exact Cardinal.one_le_aleph0.trans hμ_inf
  | m + 1 => by
    rw [Cardinal.mk_congr (Fin.consEquiv (fun _ : Fin (m + 1) ↦ C)).symm, Cardinal.mk_prod,
      Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' hC (card_fin_fun_le hμ_inf hC m)).trans_eq (Cardinal.mul_eq_self hμ_inf)
private theorem card_withBot_le {μ : Cardinal.{w}} (hμ_inf : ℵ₀ ≤ μ)
    {X : Type w} (hX : #X ≤ μ) : #(WithBot X) ≤ μ := by
  rw [show #(WithBot X) = #X + 1 from Cardinal.mk_option]
  exact (add_le_add hX (Cardinal.one_le_aleph0.trans hμ_inf)).trans_eq (Cardinal.add_eq_self hμ_inf)
private theorem small_and_shrink_lt_of_paramFragment {κ : Cardinal.{max u v w}}
    (A : ParamFragmentInf L ι α) (hA : Cardinal.lift.{w} #A.toSet < Cardinal.lift.{max uα uι} κ) :
    ∃ (T : Type (max u v w)) (_ : ↥A.toSet ≃ T), #T < κ := by
  have hliftA : Cardinal.lift.{max u v w} #A.toSet = Cardinal.lift.{w} #A.toSet := by
    rw [← mk_uLift, ← mk_uLift]; exact mk_congr (Equiv.ulift.trans Equiv.ulift.symm)
  have hliftκ : Cardinal.lift.{max u v uα uι} κ = Cardinal.lift.{max uα uι} κ := by
    rw [← mk_out κ, ← mk_uLift, ← mk_uLift]; exact mk_congr (Equiv.ulift.trans Equiv.ulift.symm)
  obtain ⟨fEmb⟩ := lift_mk_le'.1 (show Cardinal.lift.{max u v w} #A.toSet ≤
      Cardinal.lift.{max u v uα uι} #κ.out by rw [mk_out, hliftA, hliftκ]; exact hA.le)
  have : Small.{max u v w} ↥A.toSet := small_of_injective fEmb.injective
  refine ⟨Shrink.{max u v w} ↥A.toSet, equivShrink ↥A.toSet, ?_⟩
  have h1 : Cardinal.lift.{max u v uα uι} #(Shrink.{max u v w} ↥A.toSet) =
      Cardinal.lift.{max u v w} #A.toSet := lift_mk_eq'.2 ⟨(equivShrink _).symm⟩
  have h2 : Cardinal.lift.{max u v uα uι} #(Shrink.{max u v w} ↥A.toSet) =
      Cardinal.lift.{max uα uι} #(Shrink.{max u v w} ↥A.toSet) := by
    rw [← mk_uLift, ← mk_uLift]; exact mk_congr (Equiv.ulift.trans Equiv.ulift.symm)
  rw [← lift_lt.{max u v w, max uα uι}, ← h2, h1, hliftA]; exact hA

private theorem exists_bounded_oneStep_decides_paramFragment
    {κ μ : Cardinal.{max u v w}} (hμ_inf : ℵ₀ ≤ μ)
    (hμ_lang : Cardinal.lift.{w} L.card ≤ μ) (hμ_lt : μ < κ)
    (A : ParamFragmentInf L ι α) {T : Type (max u v w)} (eA : ↥A.toSet ≃ T) (hT : #T ≤ μ)
    (C : Type (max u v w)) [L.Structure C] (hC : #C ≤ μ) (v : α → C) :
    ∃ (D : Type (max u v w)) (_ : L.Structure D), #D ≤ μ ∧ ∃ (step : C ↪ₑ[L] D),
      ∀ {m : ℕ} {ψ : ForcingFormula L ι α m},
        (⟨m, ψ⟩ : Σ m, ForcingFormula L ι α m) ∈ A →
        ∀ xs : Fin m → C, BoundedDecides κ D ψ (step ∘ v) (step ∘ xs) := by
  classical
  let I : Type (max u v w) := Σ (p : T), (Fin (eA.symm p).1.1 → C)
  have hI_le : #I ≤ μ := by
    rw [Cardinal.mk_sigma]; exact (Cardinal.sum_le_mk_mul_iSup _).trans (Cardinal.mul_le_of_le
      hμ_inf hT (ciSup_le' fun p ↦ card_fin_fun_le hμ_inf hC _))
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  have hwf : WellFounded ((· < ·) : I → I → Prop) :=
    (inferInstance : IsWellOrder I WellOrderingRel).wf
  let U : Type (max u v w) := μ.out
  have hUcard : #U = μ := Cardinal.mk_out μ
  let Ω : Type (max u v w) := Option I × U
  obtain ⟨gC⟩ := (Cardinal.le_def C U).1 (hC.trans hUcard.symm.le)
  let baseEmbed : C → Ω := fun c ↦ (none, gC c)
  let eBase : C ≃ ↥(Set.range baseEmbed) :=
    Equiv.ofInjective baseEmbed fun _ _ h ↦ gC.injective (Prod.mk.inj h).2
  let baseStage : BChainStage L Ω := ⟨Set.range baseEmbed, eBase.inducedStructure⟩
  have hbase_card : #baseStage.carrier ≤ μ := by rwa [Cardinal.mk_congr eBase.symm]
  let _ : L.Structure baseStage.carrier := baseStage.str
  let baseIso : C ≃[L] baseStage.carrier := eBase.inducedStructureEquiv
  have hbase_fst : ∀ p ∈ baseStage.carrier, p.1 = none := by rintro _ ⟨_, rfl⟩; rfl
  let IsValidPrev (a : I) (prev : WithBot { x : I // x < a } → BChainStage L Ω) : Prop :=
    prev ⊥ = baseStage ∧ (∀ p q, p ≤ q → (prev p).Le (prev q)) ∧
    (∀ p, Disjoint (prev p).carrier (Set.range (Prod.mk (some a)))) ∧
    (∀ p, #(prev p).carrier ≤ μ)
  let extendStep (a : I) (prev : WithBot { x : I // x < a } → BChainStage L Ω)
      (h : IsValidPrev a prev) :
      { s : BChainStage L Ω // (∀ p, (prev p).Le s) ∧
        (s.carrier ⊆ (⋃ p, (prev p).carrier) ∪ Set.range (Prod.mk (some a))) ∧ #s.carrier ≤ μ ∧
        ∃ hBase : baseStage.Le s, let _ := s.str
          let toS : C ↪ₑ[L] s.carrier := hBase.toElementary.comp baseIso.toElementaryEmbedding
          BoundedDecides κ s.carrier (eA.symm a.1).1.2 (toS ∘ v) (toS ∘ a.2) } := by
    let u := unionBChainStage prev h.2.1
    have hBaseLa : baseStage.Le u.1 := by rw [← h.1]; exact u.2.2 ⊥
    have hL_a_disj : Disjoint u.1.carrier (Set.range (Prod.mk (some a))) := by
      rw [u.2.1]; exact Set.disjoint_iUnion_left.2 h.2.2.1
    have hu_card : #u.1.carrier ≤ μ := by
      rw [u.2.1]; exact (Cardinal.mk_iUnion_le _).trans (Cardinal.mul_le_of_le hμ_inf
        (card_withBot_le hμ_inf ((Cardinal.mk_subtype_le _).trans hI_le)) (ciSup_le' h.2.2.2))
    let _ := u.1.str
    let jBase : C ↪ₑ[L] u.1.carrier := hBaseLa.toElementary.comp baseIso.toElementaryEmbedding
    have hex := exists_bounded_elementary_decides_card_le κ μ hμ_inf hμ_lang hμ_lt
      u.1.carrier hu_card (eA.symm a.1).1.2 (jBase ∘ v) (jBase ∘ a.2)
    let _ := hex.choose_spec.choose
    let j : u.1.carrier ↪ₑ[L] hex.choose := hex.choose_spec.choose_spec.2.choose
    let placed := placeBExtensionStage u.1 a hL_a_disj hex.choose j
      (hex.choose_spec.choose_spec.1.trans hUcard.symm.le)
    have hBaseS : baseStage.Le placed.1 := hBaseLa.trans placed.2.1
    let _ := placed.1.str
    have hplaced_card : #placed.1.carrier ≤ μ := by
      obtain ⟨eIso, _⟩ := placed.2.2.2; rw [Cardinal.mk_congr eIso.toEquiv.symm]
      exact hex.choose_spec.choose_spec.1
    refine ⟨placed.1, fun p ↦ (u.2.2 p).trans placed.2.1,
      fun z hz ↦ (placed.2.2.1 hz).imp (fun hz' ↦ u.2.1 ▸ hz') id, hplaced_card, hBaseS, ?_⟩
    obtain ⟨eIso, heIso⟩ := placed.2.2.2
    have hdecS := hex.choose_spec.choose_spec.2.choose_spec.of_elementaryEmbedding
      eIso.toElementaryEmbedding
    let toS : C ↪ₑ[L] placed.1.carrier := hBaseS.toElementary.comp baseIso.toElementaryEmbedding
    rwa [show (⇑eIso.toElementaryEmbedding ∘ ⇑j ∘ ⇑jBase ∘ v) = ⇑toS ∘ v from
          funext fun x ↦ Subtype.ext (heIso (jBase (v x))),
        show (⇑eIso.toElementaryEmbedding ∘ ⇑j ∘ ⇑jBase ∘ a.2) = ⇑toS ∘ a.2 from
          funext fun x ↦ Subtype.ext (heIso (jBase (a.2 x)))] at hdecS
  let stageFun : I → BChainStage L Ω := hwf.fix fun a ih ↦
    let prev := withBotBStage baseStage (fun x : { x : I // x < a } ↦ ih x.1 x.2)
    if h : IsValidPrev a prev then (extendStep a prev h).1 else baseStage
  let P (a : I) : Prop :=
    (∀ p ∈ (stageFun a).carrier, p.1 = none ∨ ∃ y ≤ a, p.1 = some y) ∧
    baseStage.Le (stageFun a) ∧ (∀ x < a, (stageFun x).Le (stageFun a)) ∧
    #(stageFun a).carrier ≤ μ ∧
    ∃ hBase : baseStage.Le (stageFun a), let _ := (stageFun a).str
      let toS : C ↪ₑ[L] (stageFun a).carrier :=
        hBase.toElementary.comp baseIso.toElementaryEmbedding
      BoundedDecides κ (stageFun a).carrier (eA.symm a.1).1.2 (toS ∘ v) (toS ∘ a.2)
  have hinv : ∀ a : I, P a := fun a ↦
    hwf.induction (C := P) a fun a ih ↦ by
      let prev := withBotBStage baseStage (fun x : { x : I // x < a } ↦ stageFun x.1)
      have hvalid : IsValidPrev a prev := by
        refine ⟨rfl, withBotBStage_mono (fun y ↦ (ih y.1 y.2).2.1)
          (fun x y hxy ↦ (ih y.1 y.2).2.2.1 x.1 hxy), fun p ↦ ?_, fun p ↦ ?_⟩
        · cases p with
          | bot =>
            exact Set.disjoint_left.2 fun z hz ⟨_, hu⟩ ↦ by
              have h1' := hbase_fst z hz; rw [← hu] at h1'; simp at h1'
          | coe x =>
            exact Set.disjoint_left.2 fun z hz ⟨_, hu⟩ ↦ by
              rcases (ih x.1 x.2).1 z hz with hnone | ⟨y, hyx, hsome⟩
              · rw [← hu] at hnone; simp at hnone
              · rw [← hu] at hsome; exact (hyx.trans_lt x.2).ne (Option.some.inj hsome).symm
        · cases p with | bot => exact hbase_card | coe x => exact (ih x.1 x.2).2.2.2.1
      have hfix : stageFun a = (extendStep a prev hvalid).1 := by
        change hwf.fix _ a = _; rw [WellFounded.fix_eq]; dsimp only
        split_ifs with h
        · rfl
        · exact absurd hvalid h
      have hspec := (extendStep a prev hvalid).2; rw [← hfix] at hspec
      refine ⟨fun z hz ↦ ?_, hspec.1 ⊥, fun x hxa ↦ hspec.1 (WithBot.some ⟨x, hxa⟩),
        hspec.2.2.1, hspec.2.2.2⟩
      rcases hspec.2.1 hz with hU | ⟨_, rfl⟩
      · obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hU
        cases p with
        | bot => exact Or.inl (hbase_fst z hp)
        | coe x => exact ((ih x.1 x.2).1 z hp).imp id fun ⟨y, hyx, hs⟩ ↦ ⟨y, hyx.trans x.2.le, hs⟩
      · exact Or.inr ⟨a, le_rfl, rfl⟩
  let uFinal := unionBChainStage (withBotBStage baseStage stageFun)
    (withBotBStage_mono (fun y ↦ (hinv y).2.1) (fun x y hxy ↦ (hinv y).2.2.1 x hxy))
  have huFinal_card : #uFinal.1.carrier ≤ μ := by
    rw [uFinal.2.1]; exact (Cardinal.mk_iUnion_le _).trans (Cardinal.mul_le_of_le hμ_inf
      (card_withBot_le hμ_inf hI_le)
      (ciSup_le' fun | ⊥ => hbase_card | (x : I) => (hinv x).2.2.2.1))
  let _ := uFinal.1.str
  have hBaseD : baseStage.Le uFinal.1 := uFinal.2.2 ⊥
  let step : C ↪ₑ[L] uFinal.1.carrier := hBaseD.toElementary.comp baseIso.toElementaryEmbedding
  have hfor : ∀ (q : ↥A.toSet) (p : T), eA.symm p = q → ∀ ys : Fin q.1.1 → C,
      BoundedDecides κ uFinal.1.carrier q.1.2 (step ∘ v) (step ∘ ys) := by
    rintro q p rfl ys; let a : I := ⟨p, ys⟩; obtain ⟨_, hdecA⟩ := (hinv a).2.2.2.2
    have hAD : (stageFun a).Le uFinal.1 := uFinal.2.2 (WithBot.some a)
    let _ := (stageFun a).str; exact hdecA.of_elementaryEmbedding hAD.toElementary
  exact ⟨uFinal.1.carrier, inferInstance, huFinal_card, step, fun {m} {ψ} hψ xs ↦
    hfor ⟨⟨m, ψ⟩, hψ⟩ (eA ⟨⟨m, ψ⟩, hψ⟩) (eA.symm_apply_apply _) xs⟩

private noncomputable def boundedParamGenericSeq {κ μ : Cardinal.{max u v w}}
    (hμ_inf : ℵ₀ ≤ μ) (hμ_lang : Cardinal.lift.{w} L.card ≤ μ) (hμ_lt : μ < κ)
    (M : Type (max u v w)) [L.Structure M] (hM : #M ≤ μ) (A : ParamFragmentInf L ι α)
    {T : Type (max u v w)} (eA : ↥A.toSet ≃ T) (hT : #T ≤ μ) (v : α → M) :
    ℕ → Σ (C : Type (max u v w)), L.Structure C × PLift (#C ≤ μ) × (α → C)
  | 0 => ⟨M, inferInstance, ⟨hM⟩, v⟩
  | n + 1 =>
    let X := boundedParamGenericSeq hμ_inf hμ_lang hμ_lt M hM A eA hT v n
    let _ := X.2.1
    let hex := exists_bounded_oneStep_decides_paramFragment hμ_inf hμ_lang hμ_lt
      A eA hT X.1 X.2.2.1.down X.2.2.2
    ⟨hex.choose, hex.choose_spec.choose, ⟨hex.choose_spec.choose_spec.1⟩,
      hex.choose_spec.choose_spec.2.choose ∘ X.2.2.2⟩

/-- **Existence of `< κ`-bounded parameterized generic elementary extensions**: if `ℵ₀ < κ`,
`L.card < κ`, `#M < κ`, and `A : ParamFragmentInf L ι α` has `#A < κ`, then `M` admits an
elementary extension `G` with `#G < κ` that is `< κ`-bounded `(A, j ∘ v)`-generic. -/
theorem exists_boundedParamGeneric_elementaryExtension
    {κ : Cardinal.{max u v w}} (hκ_unc : ℵ₀ < κ) (hκ_lang : Cardinal.lift.{w} L.card < κ)
    (M : Type (max u v w)) [L.Structure M] (hM : #M < κ) (A : ParamFragmentInf L ι α)
    (hA : Cardinal.lift.{w} #A.toSet < Cardinal.lift.{max uα uι} κ) (v : α → M) :
    ∃ (G : Type (max u v w)) (_ : L.Structure G), #G < κ ∧ ∃ (j : M ↪ₑ[L] G),
      IsBoundedParamGeneric κ A G (j ∘ v) := by
  obtain ⟨T, eA, hT_lt⟩ := small_and_shrink_lt_of_paramFragment A hA
  obtain ⟨μ, hμ_inf, hμ_lang, hM_le, hT_le, hμ_lt⟩ : ∃ μ : Cardinal.{max u v w}, ℵ₀ ≤ μ ∧
      Cardinal.lift.{w} L.card ≤ μ ∧ #M ≤ μ ∧ #T ≤ μ ∧ μ < κ :=
    ⟨max ℵ₀ (max (Cardinal.lift.{w} L.card) (max #M #T)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      max_lt hκ_unc (max_lt hκ_lang (max_lt hM hT_lt))⟩
  let seq := boundedParamGenericSeq hμ_inf hμ_lang hμ_lt M hM_le A eA hT_le v
  let instSeq : ∀ n, L.Structure (seq n).1 := fun n ↦ (seq n).2.1
  let stepEmb : ∀ n,
      @ElementaryEmbedding L (seq n).1 (seq (n + 1)).1 (instSeq n) (instSeq (n + 1)) := fun n ↦
    let _ := (seq n).2.1
    (exists_bounded_oneStep_decides_paramFragment hμ_inf hμ_lang hμ_lt
      A eA hT_le (seq n).1 (seq n).2.2.1.down (seq n).2.2.2).choose_spec.choose_spec.2.choose
  have hstep_dec : ∀ n {m : ℕ} {ψ : ForcingFormula L ι α m},
      (⟨m, ψ⟩ : Σ m, ForcingFormula L ι α m) ∈ A → ∀ xs : Fin m → (seq n).1,
      @BoundedDecides L ι α κ (seq (n + 1)).1 (instSeq (n + 1)) m ψ
        (stepEmb n ∘ (seq n).2.2.2) (stepEmb n ∘ xs) := fun n {_ _} hψ xs ↦
    let _ := (seq n).2.1
    (exists_bounded_oneStep_decides_paramFragment hμ_inf hμ_lang hμ_lt
      A eA hT_le (seq n).1 (seq n).2.2.1.down (seq n).2.2.2).choose_spec.choose_spec.2.choose_spec
      hψ xs
  let _ := instSeq
  let G := Language.DirectLimit (fun n ↦ (seq n).1)
    (fun i j h ↦ (natElementaryChain stepEmb i j h).toEmbedding)
  let ofN : ∀ n, (seq n).1 ↪ₑ[L] G := fun n ↦
    DirectLimit.ofElementary L ℕ (fun k ↦ (seq k).1) (natElementaryChain stepEmb) n
  have hG_card : #G < κ := by
    have hsurj : Function.Surjective
        (fun p : Σ n : ULift.{max u v w} ℕ, (seq n.down).1 ↦ ofN p.1.down p.2) := fun g ↦ by
      obtain ⟨n, ys, hys⟩ := DirectLimit.exists_tuple_ofElementary (fun k ↦ (seq k).1)
        (natElementaryChain stepEmb) (![g] : Fin 1 → G)
      exact ⟨⟨ULift.up n, ys 0⟩, congrFun hys 0⟩
    refine (Cardinal.mk_le_of_surjective hsurj).trans_lt ?_
    rw [Cardinal.mk_sigma]
    have hN : #(ULift.{max u v w} ℕ) ≤ μ := by simpa using hμ_inf
    have hsup : (⨆ n : ULift.{max u v w} ℕ, #(seq n.down).1) ≤ μ :=
      ciSup_le' fun n ↦ (seq n.down).2.2.1.down
    exact ((Cardinal.sum_le_mk_mul_iSup _).trans (Cardinal.mul_le_of_le hμ_inf hN hsup)).trans_lt
      hμ_lt
  let j : M ↪ₑ[L] G := ofN 0
  have hof_step : ∀ n (x : (seq n).1), ofN (n + 1) (stepEmb n x) = ofN n x := fun n x ↦ by
    have hf := DirectLimit.ofElementary_f (fun k ↦ (seq k).1) (natElementaryChain stepEmb)
      (Nat.le_succ n) x
    rwa [natElementaryChain_succ stepEmb (le_refl n), natElementaryChain_self] at hf
  have hof_v : ∀ n, ⇑(ofN n) ∘ (seq n).2.2.2 = ⇑j ∘ v := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => funext a; rw [← ih]; exact hof_step n ((seq n).2.2.2 a)
  refine ⟨G, inferInstance, hG_card, j, fun {m} {ψ} hψ xs ↦ ?_⟩
  obtain ⟨n, ys, hys⟩ :=
    DirectLimit.exists_tuple_ofElementary (fun k ↦ (seq k).1) (natElementaryChain stepEmb) xs
  have hdec := (hstep_dec n hψ ys).of_elementaryEmbedding (ofN (n + 1))
  rwa [show (⇑(ofN (n + 1)) ∘ ⇑(stepEmb n) ∘ (seq n).2.2.2) = ⇑j ∘ v from by
        rw [← hof_v n]; funext a; exact hof_step n ((seq n).2.2.2 a),
      show (⇑(ofN (n + 1)) ∘ ⇑(stepEmb n) ∘ ys) = xs from by
        rw [← hys]; funext i; exact hof_step n (ys i)] at hdec

/-- **Existence of `< κ`-bounded generic elementary extensions**: if `ℵ₀ < κ`, `L.card < κ`,
`#M < κ`, and `A : FragmentInf L ι` has `#A < κ`, then `M` admits an elementary extension `G` of
cardinality `< κ` that is `< κ`-bounded `A`-generic. -/
theorem exists_boundedGeneric_elementaryExtension
    {κ : Cardinal.{max u v w}} (hκ_unc : ℵ₀ < κ) (hκ_lang : Cardinal.lift.{w} L.card < κ)
    (M : Type (max u v w)) [L.Structure M] (hM : #M < κ)
    (A : FragmentInf L ι) (hA : Cardinal.lift.{w} #A.toSet < Cardinal.lift.{uι} κ) :
    ∃ (G : Type (max u v w)) (_ : L.Structure G), #G < κ ∧ ∃ (_ : M ↪ₑ[L] G),
      IsBoundedGeneric κ A G := by
  obtain ⟨G, _, hG_card, j, hG⟩ :=
    exists_boundedParamGeneric_elementaryExtension hκ_unc hκ_lang M hM A.toParam hA Empty.elim
  refine ⟨G, inferInstance, hG_card, j, fun hψ xs ↦ ?_⟩
  have h := hG hψ xs; rwa [Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim] at h

/-- **Truth in `< κ`-bounded parameterized generic structures**: if `ℵ₀ < κ`, `L.card < κ`,
`#G < κ`, and `G` is `< κ`-bounded `(A, v)`-generic, then `< κ`-bounded strong forcing agrees with
Tarski satisfaction for every formula in `A`. -/
theorem boundedParamGeneric_forcing_iff_realize
    {κ : Cardinal.{max u v w}} (hκ_unc : ℵ₀ < κ) (hκ_lang : Cardinal.lift.{w} L.card < κ)
    {A : ParamFragmentInf L ι α} {G : Type (max u v w)} [L.Structure G]
    (hG_card : #G < κ) {v : α → G} (hG : IsBoundedParamGeneric κ A G v) {m : ℕ}
    {ψ : ForcingFormula L ι α m} (hψ : (⟨m, ψ⟩ : Σ m, ForcingFormula L ι α m) ∈ A)
    (xs : Fin m → G) : BoundedStrongForcing κ G ψ v xs ↔ ψ.Realize v xs := by
  induction ψ with
  | falsum | equal _ _ | rel _ _ => simp
  | not φ ih =>
    have hφ := A.of_not_mem' hψ; rw [ForcingFormula.realize_not, ← ih hφ xs]
    exact ⟨fun hnot hpos ↦ not_boundedStrongForcing_and_not hG_card φ v xs ⟨hpos, hnot⟩,
      fun hnpos ↦ (hG hφ xs).resolve_left hnpos⟩
  | and φ ψ' ihφ ihψ =>
    have hφ := A.and_left_mem' hψ; have hψ' := A.and_right_mem' hψ
    rw [ForcingFormula.realize_and, ← ihφ hφ xs, ← ihψ hψ' xs]
    refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ B _ hB j ↦
      ⟨⟨B, inferInstance, hB, .refl L B, h₁.of_elementaryEmbedding j⟩,
        ⟨B, inferInstance, hB, .refl L B, h₂.of_elementaryEmbedding j⟩⟩⟩
    obtain ⟨⟨_, _, hC₁, k₁, h₁⟩, ⟨_, _, hC₂, k₂, h₂⟩⟩ := h G hG_card (.refl L G)
    exact ⟨boundedStrongForcing_of_decides hκ_unc hκ_lang hC₁ hG_card k₁ (.refl L G) h₁ (hG hφ xs),
      boundedStrongForcing_of_decides hκ_unc hκ_lang hC₂ hG_card k₂ (.refl L G) h₂ (hG hψ' xs)⟩
  | or _ _ ihφ ihψ => simp [ihφ (A.or_left_mem' hψ) xs, ihψ (A.or_right_mem' hψ) xs]
  | iSup _ ih =>
    simp only [boundedStrongForcing_iSup, ForcingFormula.realize_iSup]
    exact exists_congr fun i ↦ ih i (A.iSup_mem' hψ i) xs
  | iInf φs ih =>
    rw [ForcingFormula.realize_iInf]
    refine ⟨fun h i ↦ ?_, fun h B _ hB j i ↦ ⟨B, inferInstance, hB, .refl L B,
      ((ih i (A.iInf_mem' hψ i) xs).2 (h i)).of_elementaryEmbedding j⟩⟩
    have hi := A.iInf_mem' hψ i; rw [← ih i hi xs]
    obtain ⟨_, _, hC, k, hfor⟩ := h G hG_card (.refl L G) i
    exact boundedStrongForcing_of_decides hκ_unc hκ_lang hC hG_card k (.refl L G) hfor (hG hi xs)
  | ex _ ih =>
    simp only [boundedStrongForcing_ex, ForcingFormula.realize_ex]
    exact exists_congr fun b ↦ ih (A.ex_mem' hψ) (Fin.snoc xs b)
  | all φ ih =>
    have hφ := A.all_mem' hψ; have hdual := A.all_dual_ex_mem' hψ; rw [ForcingFormula.realize_all]
    refine ⟨fun h b ↦ ?_, fun hall ↦ ?_⟩
    · rw [← ih hφ (Fin.snoc xs b)]
      obtain ⟨_, _, hC, k, hfor⟩ := h G hG_card (.refl L G) b
      rw [show Fin.snoc (⇑k ∘ ⇑(ElementaryEmbedding.refl L G) ∘ xs) (k b) = ⇑k ∘ Fin.snoc xs b from
        by ext r; refine Fin.lastCases (by simp) (fun _ ↦ by simp) r] at hfor
      exact boundedStrongForcing_of_decides hκ_unc hκ_lang hC hG_card k (.refl L G) hfor
        (hG hφ (Fin.snoc xs b))
    · by_contra hnot; rw [boundedStrongForcing_all] at hnot; push Not at hnot
      obtain ⟨B, _, hB_card, j, b, hB⟩ := hnot
      have hGex := boundedStrongForcing_of_decides hκ_unc hκ_lang hB_card hG_card j (.refl L G)
        ((boundedStrongForcing_ex φ.not (j ∘ v) (j ∘ xs)).2 ⟨b, fun C _ hC k hCfor ↦ by
          rw [Fin.comp_snoc] at hCfor; exact hB C _ hC k hCfor⟩) (hG hdual xs)
      obtain ⟨b₀, hb₀⟩ := (boundedStrongForcing_ex φ.not v xs).1 hGex
      exact not_boundedStrongForcing_and_not hG_card φ v (Fin.snoc xs b₀)
        ⟨(ih hφ (Fin.snoc xs b₀)).2 (hall b₀), hb₀⟩

/-- **Forcing is truth in `< κ`-bounded generics**: if `ℵ₀ < κ`, `L.card < κ`, `#G < κ`, and `G`
is `< κ`-bounded `A`-generic, then `G ⊩_{<κ} ψ(xs)` iff `G ⊨ ψ(xs)` for every `⟨m, ψ⟩ ∈ A`. -/
theorem boundedGeneric_forcing_iff_realize
    {κ : Cardinal.{max u v w}} (hκ_unc : ℵ₀ < κ) (hκ_lang : Cardinal.lift.{w} L.card < κ)
    {A : FragmentInf L ι} {G : Type (max u v w)} [L.Structure G] (hG_card : #G < κ)
    (hG : IsBoundedGeneric κ A G) {m : ℕ} {ψ : ForcingFormula L ι Empty m}
    (hψ : (⟨m, ψ⟩ : Σ m, ForcingFormula L ι Empty m) ∈ A) (xs : Fin m → G) :
    BoundedStrongForcing κ G ψ Empty.elim xs ↔ ψ.Realize Empty.elim xs :=
  boundedParamGeneric_forcing_iff_realize hκ_unc hκ_lang hG_card (A := A.toParam) hG hψ xs

end BoundedGenerics

/-! ### 4. Bounded-Cardinality Weak Forcing -/
section BoundedWeakForcingSection
variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}
/-- The **`< κ`-bounded weak forcing relation** `M ⊩*_{<κ} φ(v, xs)`, defined as
`BoundedStrongForcing κ M φ.not.not v xs`. -/
@[expose] def BoundedWeakForcing (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M]
    {m : ℕ} (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) : Prop :=
  BoundedStrongForcing κ M φ.not.not v xs
theorem boundedWeakForcing_def (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M]
    {m : ℕ} (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    BoundedWeakForcing κ M φ v xs ↔ BoundedStrongForcing κ M φ.not.not v xs := Iff.rfl
/-- Bounded strong forcing implies bounded weak forcing. -/
theorem BoundedStrongForcing.toBoundedWeakForcing
    {κ : Cardinal.{max u v w}} {M : Type (max u v w)} [L.Structure M] {m : ℕ}
    {φ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (h : BoundedStrongForcing κ M φ v xs) : BoundedWeakForcing κ M φ v xs :=
  fun B _ hB j hBnot ↦ hBnot B hB (.refl L B) (h.of_elementaryEmbedding j)
theorem boundedWeakForcing_iff_of_equiv
    {κ : Cardinal.{max u v w}} {M N : Type (max u v w)} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) {m : ℕ} (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    BoundedWeakForcing κ M φ v xs ↔ BoundedWeakForcing κ N φ (e ∘ v) (e ∘ xs) :=
  boundedStrongForcing_iff_of_equiv e φ.not.not v xs

section WeakForcingFinitary
variable {κ : Cardinal.{max u v w}} {M : Type (max u v w)} [L.Structure M] (hM : #M < κ) {m : ℕ}
include hM
theorem finitary_boundedWeakForcing_iff_realize {φ : ForcingFormula L ι α m} (hφ : φ.IsFinitary)
    (v : α → M) (xs : Fin m → M) : BoundedWeakForcing κ M φ v xs ↔ φ.Realize v xs := by
  rw [boundedWeakForcing_def, finitary_boundedStrongForcing_iff_realize hM (φ := φ.not.not) hφ]
  simp
theorem boundedWeakForcing_falsum (v : α → M) (xs : Fin m → M) :
    BoundedWeakForcing κ M (.falsum : ForcingFormula L ι α m) v xs ↔ False :=
  finitary_boundedWeakForcing_iff_realize hM (by simp) v xs
theorem boundedWeakForcing_equal (t₁ t₂ : L.Term (α ⊕ Fin m)) (v : α → M) (xs : Fin m → M) :
    BoundedWeakForcing κ M (.equal t₁ t₂ : ForcingFormula L ι α m) v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) :=
  finitary_boundedWeakForcing_iff_realize hM (by simp) v xs
theorem boundedWeakForcing_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin m))
    (v : α → M) (xs : Fin m → M) :
    BoundedWeakForcing κ M (.rel R ts : ForcingFormula L ι α m) v xs ↔
      Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs) :=
  finitary_boundedWeakForcing_iff_realize hM (by simp) v xs
end WeakForcingFinitary

section WeakForcingAmalgamation
variable {κ : Cardinal.{max u v w}} (hκ_unc : ℵ₀ < κ) (hκ_lang : Cardinal.lift.{w} L.card < κ)
include hκ_unc hκ_lang
theorem boundedWeakForcing_of_exists_boundedStrongForcing
    {M B : Type (max u v w)} [L.Structure M] [L.Structure B] (hB_card : #B < κ) (j : M ↪ₑ[L] B)
    {m : ℕ} {φ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (hB : BoundedStrongForcing κ B φ (j ∘ v) (j ∘ xs)) : BoundedWeakForcing κ M φ v xs :=
  fun _ _ hC_card k hCnot ↦ not_boundedStrongForcing_and_not hC_card φ _ _
    ⟨boundedStrongForcing_of_decides hκ_unc hκ_lang hB_card hC_card j k hB (Or.inr hCnot), hCnot⟩
theorem boundedWeakForcing_iff_exists_boundedStrongForcing
    {M : Type (max u v w)} [L.Structure M] (hM : #M < κ) {m : ℕ}
    (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    BoundedWeakForcing κ M φ v xs ↔
      ∃ (B : Type (max u v w)) (_ : L.Structure B), #B < κ ∧ ∃ (j : M ↪ₑ[L] B),
        BoundedStrongForcing κ B φ (j ∘ v) (j ∘ xs) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hB, j, hfor⟩ ↦
    boundedWeakForcing_of_exists_boundedStrongForcing hκ_unc hκ_lang hB j hfor⟩
  have hn : ¬ BoundedStrongForcing κ M φ.not v xs := fun hnot ↦
    not_boundedStrongForcing_and_not hM φ.not v xs ⟨hnot, h⟩
  rw [boundedStrongForcing_not] at hn; push Not at hn; exact hn
/-- **Transfer for bounded weak forcing**: `BoundedWeakForcing κ` is preserved and reflected along
any elementary embedding `j : M ↪ₑ[L] N` into a structure `N` of cardinality `< κ`. -/
theorem boundedWeakForcing_iff_of_elementaryEmbedding
    {M N : Type (max u v w)} [L.Structure M] [L.Structure N] (hN : #N < κ) (j : M ↪ₑ[L] N) {m : ℕ}
    (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    BoundedWeakForcing κ M φ v xs ↔ BoundedWeakForcing κ N φ (j ∘ v) (j ∘ xs) :=
  ⟨fun hM ↦ hM.of_elementaryEmbedding j, fun hNfor ↦ by
    obtain ⟨_, _, hC, k, hCfor⟩ :=
      (boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hN φ _ _).1 hNfor
    exact boundedWeakForcing_of_exists_boundedStrongForcing hκ_unc hκ_lang hC (k.comp j) hCfor⟩

/-- **Equivalent characterizations of `< κ`-bounded weak forcing**: four-way equivalence relating
`M ⊩*_{<κ} φ(xs)`, existence of a `< κ`-bounded elementary extension strongly forcing `φ`, forcing
in every `< κ`-bounded deciding elementary extension, and satisfaction in every `< κ`-bounded
generic elementary extension for any fragment of cardinality `< κ` containing `φ`. -/
theorem boundedWeakForcing_tfae
    (hκ_idx : Cardinal.lift.{max u v w} #ι < Cardinal.lift.{uι} κ)
    (M : Type (max u v w)) [L.Structure M] (hM : #M < κ) {m : ℕ}
    (φ : ForcingFormula L ι Empty m) (xs : Fin m → M) :
    List.TFAE [
      BoundedWeakForcing κ M φ Empty.elim xs,
      ∃ (B : Type (max u v w)) (_ : L.Structure B), #B < κ ∧ ∃ (j : M ↪ₑ[L] B),
        BoundedStrongForcing κ B φ Empty.elim (j ∘ xs),
      ∀ (B : Type (max u v w)) [L.Structure B], #B < κ → ∀ (j : M ↪ₑ[L] B),
        BoundedDecides κ B φ Empty.elim (j ∘ xs) →
          BoundedStrongForcing κ B φ Empty.elim (j ∘ xs),
      ∀ (A : FragmentInf L ι), Cardinal.lift.{w} #A.toSet < Cardinal.lift.{uι} κ →
        (⟨m, φ⟩ : Σ m, ForcingFormula L ι Empty m) ∈ A →
        ∀ (G : Type (max u v w)) [L.Structure G], #G < κ → ∀ (j : M ↪ₑ[L] G),
          IsBoundedGeneric κ A G → φ.Realize Empty.elim (j ∘ xs)
    ] := by
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨B, _, hB, j, hfor⟩ :=
      (boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hM φ Empty.elim xs).1 h
    rw [Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim] at hfor
    exact ⟨B, inferInstance, hB, j, hfor⟩
  tfae_have 2 → 3 := fun ⟨B, _, hB_card, j₁, hB⟩ C _ hC_card j₂ hdec ↦ by
    have hC := boundedStrongForcing_of_decides hκ_unc hκ_lang hB_card hC_card j₁ j₂
      (by rwa [Subsingleton.elim (⇑j₁ ∘ Empty.elim) Empty.elim] : BoundedStrongForcing κ B φ _ _)
      (by rwa [Subsingleton.elim (⇑j₂ ∘ Empty.elim) Empty.elim] : BoundedDecides κ C φ _ _)
    rwa [Subsingleton.elim (⇑j₂ ∘ Empty.elim) Empty.elim] at hC
  tfae_have 3 → 4 := fun h3 A _ hφ G _ hG_card j hG ↦
    (boundedGeneric_forcing_iff_realize hκ_unc hκ_lang hG_card hG hφ (j ∘ xs)).1
      (h3 G hG_card j (hG hφ (j ∘ xs)))
  tfae_have 4 → 1 := fun h4 ↦ by
    obtain ⟨A, hmem, hA⟩ := exists_fragmentInf_ofFormula_card_lt hκ_unc hκ_idx φ
    obtain ⟨G, _, hG_card, j, hG⟩ :=
      exists_boundedGeneric_elementaryExtension hκ_unc hκ_lang M hM A hA
    have hSG : BoundedStrongForcing κ G φ (⇑j ∘ Empty.elim) (j ∘ xs) := by
      rw [Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim]
      exact (boundedGeneric_forcing_iff_realize hκ_unc hκ_lang hG_card hG hmem (j ∘ xs)).2
        (h4 A hA hmem G hG_card j hG)
    exact boundedWeakForcing_of_exists_boundedStrongForcing hκ_unc hκ_lang hG_card j hSG
  tfae_finish

private theorem boundedStrongForcing_and_of_boundedWeakForcing
    {M : Type (max u v w)} [L.Structure M] {m : ℕ}
    {φ ψ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (h₁ : BoundedWeakForcing κ M φ v xs) (h₂ : BoundedWeakForcing κ M ψ v xs) :
    BoundedStrongForcing κ M (.and φ ψ) v xs :=
  (boundedStrongForcing_and φ ψ v xs).2 fun _ _ hB j ↦
    ⟨(boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hB φ _ _).1
        ((boundedWeakForcing_iff_of_elementaryEmbedding hκ_unc hκ_lang hB j φ v xs).1 h₁),
      (boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hB ψ _ _).1
        ((boundedWeakForcing_iff_of_elementaryEmbedding hκ_unc hκ_lang hB j ψ v xs).1 h₂)⟩
private theorem boundedStrongForcing_iInf_of_boundedWeakForcing
    {M : Type (max u v w)} [L.Structure M] {m : ℕ}
    {φs : ι → ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (h : ∀ i, BoundedWeakForcing κ M (φs i) v xs) :
    BoundedStrongForcing κ M (.iInf φs) v xs :=
  (boundedStrongForcing_iInf φs v xs).2 fun _ _ hB j i ↦
    (boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hB (φs i) _ _).1
      ((boundedWeakForcing_iff_of_elementaryEmbedding hκ_unc hκ_lang hB j (φs i) v xs).1 (h i))
private theorem boundedStrongForcing_all_of_boundedWeakForcing
    {M : Type (max u v w)} [L.Structure M] {m : ℕ}
    {φ : ForcingFormula L ι α (m + 1)} {v : α → M} {xs : Fin m → M}
    (h : ∀ (B : Type (max u v w)) [L.Structure B], #B < κ → ∀ (j : M ↪ₑ[L] B) (b : B),
      BoundedWeakForcing κ B φ (j ∘ v) (Fin.snoc (j ∘ xs) b)) :
    BoundedStrongForcing κ M φ.all v xs :=
  (boundedStrongForcing_all φ v xs).2 fun B _ hB j b ↦ by
    obtain ⟨C, _, hC, k, hfor⟩ :=
      (boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hB φ _ _).1 (h B hB j b)
    exact ⟨C, inferInstance, hC, k, by rwa [Fin.comp_snoc] at hfor⟩

theorem BoundedWeakForcing.ex_of_exists {M B : Type (max u v w)} [L.Structure M] [L.Structure B]
    (hB : #B < κ) (j : M ↪ₑ[L] B) {m : ℕ} {φ : ForcingFormula L ι α (m + 1)}
    {v : α → M} {xs : Fin m → M} (b : B)
    (hb : BoundedWeakForcing κ B φ (j ∘ v) (Fin.snoc (j ∘ xs) b)) :
    BoundedWeakForcing κ M φ.ex v xs := by
  obtain ⟨C, _, hC, k, hfor⟩ :=
    (boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hB φ _ _).1 hb
  exact boundedWeakForcing_of_exists_boundedStrongForcing hκ_unc hκ_lang hC (k.comp j)
    ((boundedStrongForcing_ex φ _ _).2 ⟨k b, by rw [Fin.comp_snoc] at hfor; exact hfor⟩)

section WeakForcingM
variable {M : Type (max u v w)} [L.Structure M] (hM : #M < κ) {m : ℕ}
include hM
private theorem boundedStrongForcing_not_of_not_boundedWeakForcing
    {φ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (hn : ¬ BoundedWeakForcing κ M φ v xs) : BoundedStrongForcing κ M φ.not v xs := by
  rw [boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hM] at hn
  push Not at hn; exact fun B _ hB j ↦ hn B _ hB j
/-- Simplified negation clause `(2')` for bounded weak forcing. -/
theorem boundedWeakForcing_not (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    BoundedWeakForcing κ M φ.not v xs ↔ ¬ BoundedWeakForcing κ M φ v xs := by
  refine ⟨fun hnot hpos ↦ ?_, fun hn ↦
    (boundedStrongForcing_not_of_not_boundedWeakForcing hκ_unc hκ_lang hM hn).toBoundedWeakForcing⟩
  obtain ⟨_, _, hB₁, j₁, h₁⟩ :=
    (boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hM φ.not v xs).1 hnot
  obtain ⟨_, _, hB₂, j₂, h₂⟩ :=
    (boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hM φ v xs).1 hpos
  exact not_boundedStrongForcing_and_not hB₁ φ _ _
    ⟨boundedStrongForcing_of_decides hκ_unc hκ_lang hB₂ hB₁ j₂ j₁ h₂ (Or.inr h₁), h₁⟩
/-- **Completeness of bounded weak forcing**: every `< κ`-structure weakly forces `φ` or `¬φ`. -/
theorem boundedWeakForcing_or_not (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    BoundedWeakForcing κ M φ v xs ∨ BoundedWeakForcing κ M φ.not v xs := by
  rw [boundedWeakForcing_not hκ_unc hκ_lang hM]; exact em _
/-- Simplified binary disjunction clause `(3')` for bounded weak forcing. -/
theorem boundedWeakForcing_or (φ ψ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    BoundedWeakForcing κ M (.or φ ψ) v xs ↔
      BoundedWeakForcing κ M φ v xs ∨ BoundedWeakForcing κ M ψ v xs := by
  simp only [boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hM,
    boundedStrongForcing_or]
  exact ⟨fun ⟨B, iB, hB, j, h⟩ ↦ h.imp (⟨B, iB, hB, j, ·⟩) (⟨B, iB, hB, j, ·⟩),
    fun h ↦ h.elim (fun ⟨B, iB, hB, j, h⟩ ↦ ⟨B, iB, hB, j, .inl h⟩)
      fun ⟨B, iB, hB, j, h⟩ ↦ ⟨B, iB, hB, j, .inr h⟩⟩
/-- Simplified infinitary disjunction clause `(3')` for bounded weak forcing. -/
theorem boundedWeakForcing_iSup (φs : ι → ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    BoundedWeakForcing κ M (.iSup φs) v xs ↔ ∃ i, BoundedWeakForcing κ M (φs i) v xs := by
  simp only [boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hM,
    boundedStrongForcing_iSup]
  exact ⟨fun ⟨B, iB, hB, j, i, h⟩ ↦ ⟨i, B, iB, hB, j, h⟩,
    fun ⟨i, B, iB, hB, j, h⟩ ↦ ⟨B, iB, hB, j, i, h⟩⟩
/-- Binary conjunction clause `(4)` for bounded weak forcing. -/
theorem boundedWeakForcing_and (φ ψ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    BoundedWeakForcing κ M (.and φ ψ) v xs ↔
      BoundedWeakForcing κ M φ v xs ∧ BoundedWeakForcing κ M ψ v xs := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦
    (boundedStrongForcing_and_of_boundedWeakForcing hκ_unc hκ_lang h₁ h₂).toBoundedWeakForcing⟩
  obtain ⟨B, _, hB, j, hfor⟩ :=
    (boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hM (.and φ ψ) v xs).1 h
  obtain ⟨⟨_, _, hC₁, k₁, h₁⟩, ⟨_, _, hC₂, k₂, h₂⟩⟩ := hfor B hB (.refl L B)
  exact ⟨boundedWeakForcing_of_exists_boundedStrongForcing hκ_unc hκ_lang hC₁ (k₁.comp j) h₁,
    boundedWeakForcing_of_exists_boundedStrongForcing hκ_unc hκ_lang hC₂ (k₂.comp j) h₂⟩
/-- Infinitary conjunction clause `(4)` for bounded weak forcing. -/
theorem boundedWeakForcing_iInf (φs : ι → ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    BoundedWeakForcing κ M (.iInf φs) v xs ↔ ∀ i, BoundedWeakForcing κ M (φs i) v xs := by
  refine ⟨fun h i ↦ ?_, fun h ↦
    (boundedStrongForcing_iInf_of_boundedWeakForcing hκ_unc hκ_lang h).toBoundedWeakForcing⟩
  obtain ⟨B, _, hB, j, hfor⟩ :=
    (boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hM (.iInf φs) v xs).1 h
  obtain ⟨_, _, hC, k, hforC⟩ := hfor B hB (.refl L B) i
  exact boundedWeakForcing_of_exists_boundedStrongForcing hκ_unc hκ_lang hC (k.comp j) hforC
/-- Simplified existential quantifier clause `(5')` for bounded weak forcing. -/
theorem boundedWeakForcing_ex (φ : ForcingFormula L ι α (m + 1)) (v : α → M) (xs : Fin m → M) :
    BoundedWeakForcing κ M φ.ex v xs ↔
      ∃ (B : Type (max u v w)) (_ : L.Structure B), #B < κ ∧ ∃ (j : M ↪ₑ[L] B) (b : B),
        BoundedWeakForcing κ B φ (j ∘ v) (Fin.snoc (j ∘ xs) b) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hB, j, b, hb⟩ ↦
    BoundedWeakForcing.ex_of_exists hκ_unc hκ_lang hB j b hb⟩
  obtain ⟨B, _, hB, j, hfor⟩ :=
    (boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hM φ.ex v xs).1 h
  obtain ⟨b, hb⟩ := (boundedStrongForcing_ex φ _ _).1 hfor
  exact ⟨B, inferInstance, hB, j, b, hb.toBoundedWeakForcing⟩
theorem BoundedWeakForcing.all_elim {B : Type (max u v w)} [L.Structure B] (hB : #B < κ)
    {φ : ForcingFormula L ι α (m + 1)} {v : α → M} {xs : Fin m → M}
    (hMfor : BoundedWeakForcing κ M φ.all v xs) (j : M ↪ₑ[L] B) (b : B) :
    BoundedWeakForcing κ B φ (j ∘ v) (Fin.snoc (j ∘ xs) b) := by
  obtain ⟨_, _, hB₁, j₁, hfor₁⟩ :=
    (boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hM φ.all v xs).1 hMfor
  obtain ⟨P, _, hP, k₁, k₂, hcomm⟩ :=
    exists_elementary_amalgamation_card_lt hκ_unc hκ_lang hB₁ hB j₁ j
  obtain ⟨_, _, hC, m₁, hCfor⟩ := hfor₁ P hP k₁ (k₂ b)
  rw [show (⇑m₁ ∘ ⇑k₁ ∘ ⇑j₁ ∘ v) = ⇑(m₁.comp k₂) ∘ ⇑j ∘ v from
        funext fun a ↦ congrArg m₁ (DFunLike.congr_fun hcomm (v a)),
      show Fin.snoc (⇑m₁ ∘ ⇑k₁ ∘ ⇑j₁ ∘ xs) (m₁ (k₂ b)) = ⇑(m₁.comp k₂) ∘ Fin.snoc (⇑j ∘ xs) b
        from by ext r; refine Fin.lastCases (by simp) (fun r₀ ↦ ?_) r
                simp only [Fin.snoc_castSucc, Function.comp_apply, ElementaryEmbedding.comp_apply]
                exact congrArg m₁ (DFunLike.congr_fun hcomm (xs r₀))] at hCfor
  exact boundedWeakForcing_of_exists_boundedStrongForcing hκ_unc hκ_lang hC (m₁.comp k₂) hCfor
/-- Universal quantifier clause `(6)` for bounded weak forcing. -/
theorem boundedWeakForcing_all (φ : ForcingFormula L ι α (m + 1)) (v : α → M) (xs : Fin m → M) :
    BoundedWeakForcing κ M φ.all v xs ↔
      ∀ (B : Type (max u v w)) [L.Structure B], #B < κ → ∀ (j : M ↪ₑ[L] B) (b : B),
        BoundedWeakForcing κ B φ (j ∘ v) (Fin.snoc (j ∘ xs) b) :=
  ⟨fun h _ _ hB j b ↦ h.all_elim hκ_unc hκ_lang hM hB j b,
   fun h ↦ (boundedStrongForcing_all_of_boundedWeakForcing hκ_unc hκ_lang h).toBoundedWeakForcing⟩
/-- **Quantifier-free bounded weak forcing is truth**: on any `< κ`-structure `M`, `< κ`-bounded
weak forcing coincides with Tarski satisfaction on quantifier-free infinitary formulas. -/
theorem quantifierFree_boundedWeakForcing_iff_realize {φ : ForcingFormula L ι α m} (hφ : φ.IsQF)
    (v : α → M) (xs : Fin m → M) : BoundedWeakForcing κ M φ v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => exact boundedWeakForcing_falsum hM v xs
  | equal t₁ t₂ => exact boundedWeakForcing_equal hM t₁ t₂ v xs
  | rel R ts => exact boundedWeakForcing_rel hM R ts v xs
  | not _ ih => rw [boundedWeakForcing_not hκ_unc hκ_lang hM, ForcingFormula.realize_not, ih hφ xs]
  | and _ _ ih₁ ih₂ =>
    rw [boundedWeakForcing_and hκ_unc hκ_lang hM, ForcingFormula.realize_and, ih₁ hφ.1, ih₂ hφ.2]
  | or _ _ ih₁ ih₂ =>
    rw [boundedWeakForcing_or hκ_unc hκ_lang hM, ForcingFormula.realize_or, ih₁ hφ.1, ih₂ hφ.2]
  | iSup _ ih =>
    rw [boundedWeakForcing_iSup hκ_unc hκ_lang hM, ForcingFormula.realize_iSup]
    exact exists_congr fun i ↦ ih i (hφ i) xs
  | iInf _ ih =>
    rw [boundedWeakForcing_iInf hκ_unc hκ_lang hM, ForcingFormula.realize_iInf]
    exact forall_congr' fun i ↦ ih i (hφ i) xs
  | ex _ | all _ => exact hφ.elim

/-- **Monotonicity of `< κ`-bounded weak forcing over `< κ`-models of a theory `T`**: if `M ⊨ T`,
`#M < κ`, and `ψ₁` entails `ψ₂` in every model `N` of `T` with `#N < κ`, then
`M ⊩*_{<κ} ψ₁ → M ⊩*_{<κ} ψ₂`. -/
theorem BoundedWeakForcing.of_theory_entails
    (hκ_idx : Cardinal.lift.{max u v w} #ι < Cardinal.lift.{uι} κ)
    {T : L.Theory} (hMT : M ⊨ T) {ψ₁ ψ₂ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (hent : ∀ (N : Type (max u v w)) [L.Structure N], #N < κ → N ⊨ T →
      ∀ (v' : α → N) (xs' : Fin m → N), ψ₁.Realize v' xs' → ψ₂.Realize v' xs')
    (h₁ : BoundedWeakForcing κ M ψ₁ v xs) : BoundedWeakForcing κ M ψ₂ v xs := by
  by_contra h₂
  have h₂not := (boundedWeakForcing_not hκ_unc hκ_lang hM ψ₂ v xs).2 h₂
  let S : Set (Σ k : ℕ, ForcingFormula L ι α k) := {⟨m, ψ₁⟩, ⟨m, ψ₂.not⟩}
  have hS_lt : Cardinal.lift.{w} #S < Cardinal.lift.{max uα uι} κ := by
    have hκ' : ℵ₀ < Cardinal.lift.{max uα uι} κ := by
      simpa using (Cardinal.lift_lt.{max u v w, max uα uι}).2 hκ_unc
    have hle : #S ≤ 2 := (Cardinal.mk_union_le ({⟨m, ψ₁⟩} : Set (Σ k, ForcingFormula L ι α k))
      {⟨m, ψ₂.not⟩}).trans_eq (by simp [one_add_one_eq_two])
    exact (Cardinal.lift_le.2 hle).trans_lt
      (by rw [Cardinal.lift_ofNat]; exact Cardinal.ofNat_lt_aleph0.trans hκ')
  obtain ⟨A, hSA, hA⟩ := exists_paramFragmentInf_card_lt hκ_unc hκ_idx S hS_lt
  obtain ⟨G, _, hG_card, j, hG⟩ :=
    exists_boundedParamGeneric_elementaryExtension hκ_unc hκ_lang M hM A hA v
  have hGT : G ⊨ T :=
    (Theory.model_iff T).2 fun σ hσ ↦ (j.map_sentence σ).1 ((Theory.model_iff T).1 hMT σ hσ)
  have toReal : ∀ {ψ : ForcingFormula L ι α m} (hmem : (⟨m, ψ⟩ : Σ _, _) ∈ A),
      BoundedWeakForcing κ M ψ v xs → ψ.Realize (j ∘ v) (j ∘ xs) := fun {ψ} hmem hwf ↦ by
    obtain ⟨_, _, hB, k, hfor⟩ :=
      (boundedWeakForcing_iff_exists_boundedStrongForcing hκ_unc hκ_lang hG_card ψ _ _).1
        ((boundedWeakForcing_iff_of_elementaryEmbedding hκ_unc hκ_lang hG_card j ψ v xs).1 hwf)
    exact (boundedParamGeneric_forcing_iff_realize hκ_unc hκ_lang hG_card hG hmem (j ∘ xs)).1
      (boundedStrongForcing_of_decides hκ_unc hκ_lang hB hG_card k (.refl L G) hfor
        (hG hmem (j ∘ xs)))
  exact toReal (hSA (Or.inr rfl)) h₂not (hent G hG_card hGT _ _ (toReal (hSA (Or.inl rfl)) h₁))

/-- **Monotonicity of `< κ`-bounded weak forcing over `< κ`-structures**: if `#M < κ` and `ψ₁`
entails `ψ₂` in every structure `N` of cardinality `< κ`, then `M ⊩*_{<κ} ψ₁ → M ⊩*_{<κ} ψ₂`. -/
theorem BoundedWeakForcing.of_entails
    (hκ_idx : Cardinal.lift.{max u v w} #ι < Cardinal.lift.{uι} κ)
    {ψ₁ ψ₂ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (hent : ∀ (N : Type (max u v w)) [L.Structure N], #N < κ →
      ∀ (v' : α → N) (xs' : Fin m → N), ψ₁.Realize v' xs' → ψ₂.Realize v' xs')
    (h₁ : BoundedWeakForcing κ M ψ₁ v xs) : BoundedWeakForcing κ M ψ₂ v xs :=
  BoundedWeakForcing.of_theory_entails hκ_unc hκ_lang hM hκ_idx (T := ∅)
    ((Theory.model_iff ∅).2 fun _ h ↦ h.elim) (fun N _ hN _ v' xs' h ↦ hent N hN v' xs' h) h₁
end WeakForcingM

/-- **Bounded genericity characterization via weak forcing of existentials**: a structure `G` of
cardinality `< κ` is `< κ`-bounded `A`-generic if and only if every existential formula
`∃ y, φ ∈ A` weakly forced by `G` is witnessed by some `b : G` with `G ⊩*_{<κ} φ(xs, b)`. -/
theorem isBoundedGeneric_iff_boundedWeakForcing_ex
    (A : FragmentInf L ι) (G : Type (max u v w)) [L.Structure G] (hG_card : #G < κ) :
    IsBoundedGeneric κ A G ↔
      ∀ {m : ℕ} (φ : ForcingFormula L ι Empty (m + 1)),
        (⟨m, φ.ex⟩ : Σ m, ForcingFormula L ι Empty m) ∈ A →
        ∀ xs : Fin m → G, BoundedWeakForcing κ G φ.ex Empty.elim xs →
          ∃ b : G, BoundedWeakForcing κ G φ Empty.elim (Fin.snoc xs b) := by
  refine ⟨fun hG _ φ hφ xs hw ↦ ?_, fun hex ↦ ?_⟩
  · obtain ⟨_, _, hB, j, hfor⟩ := (boundedWeakForcing_iff_exists_boundedStrongForcing
      hκ_unc hκ_lang hG_card φ.ex Empty.elim xs).1 hw
    obtain ⟨b, hb⟩ := (boundedStrongForcing_ex φ Empty.elim xs).1
      (boundedStrongForcing_of_decides hκ_unc hκ_lang hB hG_card j (.refl L G) hfor (hG hφ xs))
    exact ⟨b, hb.toBoundedWeakForcing⟩
  · let rec hmain {m : ℕ} : (ψ : ForcingFormula L ι Empty m) →
        (⟨m, ψ⟩ : Σ m, ForcingFormula L ι Empty m) ∈ A → ∀ xs : Fin m → G,
        BoundedWeakForcing κ G ψ Empty.elim xs → BoundedStrongForcing κ G ψ Empty.elim xs
      | .falsum, _, xs, hw => ((boundedWeakForcing_falsum hG_card _ xs).1 hw).elim
      | .equal t₁ t₂, _, xs, hw => (boundedStrongForcing_equal t₁ t₂ _ _).2
          ((boundedWeakForcing_equal hG_card t₁ t₂ _ xs).1 hw)
      | .rel R ts, _, xs, hw => (boundedStrongForcing_rel R ts _ _).2
          ((boundedWeakForcing_rel hG_card R ts _ xs).1 hw)
      | .not φ, _, xs, hw => boundedStrongForcing_not_of_not_boundedWeakForcing hκ_unc hκ_lang
          hG_card ((boundedWeakForcing_not hκ_unc hκ_lang hG_card φ _ _).1 hw)
      | .and φ ψ', _, xs, hw => let ⟨h₁, h₂⟩ :=
          (boundedWeakForcing_and hκ_unc hκ_lang hG_card φ ψ' _ xs).1 hw
          boundedStrongForcing_and_of_boundedWeakForcing hκ_unc hκ_lang h₁ h₂
      | .or φ ψ', hψ, xs, hw => (boundedStrongForcing_or φ ψ' _ _).2
          (((boundedWeakForcing_or hκ_unc hκ_lang hG_card φ ψ' _ xs).1 hw).imp
            (hmain φ (A.or_left_mem' hψ) xs) (hmain ψ' (A.or_right_mem' hψ) xs))
      | .iSup φs, hψ, xs, hw => let ⟨i, hi⟩ :=
          (boundedWeakForcing_iSup hκ_unc hκ_lang hG_card φs _ xs).1 hw
          (boundedStrongForcing_iSup φs _ xs).2 ⟨i, hmain (φs i) (A.iSup_mem' hψ i) xs hi⟩
      | .iInf φs, _, xs, hw => boundedStrongForcing_iInf_of_boundedWeakForcing hκ_unc hκ_lang
          ((boundedWeakForcing_iInf hκ_unc hκ_lang hG_card φs _ xs).1 hw)
      | .ex φ, hψ, xs, hw => let ⟨b, hb⟩ := hex φ hψ xs hw
          (boundedStrongForcing_ex φ _ xs).2 ⟨b, hmain φ (A.ex_mem' hψ) (Fin.snoc xs b) hb⟩
      | .all _, _, xs, hw => boundedStrongForcing_all_of_boundedWeakForcing hκ_unc hκ_lang
          fun _ _ hB j b ↦ hw.all_elim hκ_unc hκ_lang hG_card hB j b
    exact fun {_ ψ} hψ xs ↦ (boundedWeakForcing_or_not hκ_unc hκ_lang hG_card ψ Empty.elim xs).imp
      (hmain ψ hψ xs) (hmain ψ.not (A.not_mem' hψ) xs)

/-- **Invariance of `< κ`-bounded weak forcing under elementary equivalence of parameter tuples**:
if `ℵ₀ < κ`, `L.card < κ`, `#M < κ`, `#N < κ`, and `(M, Sum.elim v₁ xs₁) ≡ (N, Sum.elim v₂ xs₂)`,
then `M ⊩*_{<κ} φ(v₁, xs₁)` iff `N ⊩*_{<κ} φ(v₂, xs₂)`. -/
theorem boundedWeakForcing_iff_of_tupleElementaryEquivalent
    {M N : Type (max u v w)} [L.Structure M] [L.Structure N]
    (hM : #M < κ) (hN : #N < κ) {m : ℕ} (φ : ForcingFormula L ι α m)
    {v₁ : α → M} {xs₁ : Fin m → M} {v₂ : α → N} {xs₂ : Fin m → N}
    (heq : TupleElementaryEquivalent L (Sum.elim v₁ xs₁) (Sum.elim v₂ xs₂)) :
    BoundedWeakForcing κ M φ v₁ xs₁ ↔ BoundedWeakForcing κ N φ v₂ xs₂ := by
  obtain ⟨_, _, hP, j₁, j₂, hcomm⟩ :=
    exists_elementary_amalgamation_of_tuple_equiv_card_lt hκ_unc hκ_lang hM hN heq
  rw [boundedWeakForcing_iff_of_elementaryEmbedding hκ_unc hκ_lang hP j₁ φ v₁ xs₁,
    show ⇑j₁ ∘ v₁ = ⇑j₂ ∘ v₂ from funext fun a ↦ congrFun hcomm (Sum.inl a),
    show ⇑j₁ ∘ xs₁ = ⇑j₂ ∘ xs₂ from funext fun i ↦ congrFun hcomm (Sum.inr i),
    ← boundedWeakForcing_iff_of_elementaryEmbedding hκ_unc hκ_lang hP j₂ φ v₂ xs₂]

/-- Parameter-free specialization of `boundedWeakForcing_iff_of_tupleElementaryEquivalent`. -/
theorem boundedWeakForcing_iff_of_tupleElementaryEquivalent_empty
    {M N : Type (max u v w)} [L.Structure M] [L.Structure N] (hM : #M < κ) (hN : #N < κ) {m : ℕ}
    (φ : ForcingFormula L ι Empty m) {xs₁ : Fin m → M} {xs₂ : Fin m → N}
    (heq : TupleElementaryEquivalent L xs₁ xs₂) :
    BoundedWeakForcing κ M φ Empty.elim xs₁ ↔ BoundedWeakForcing κ N φ Empty.elim xs₂ := by
  refine boundedWeakForcing_iff_of_tupleElementaryEquivalent hκ_unc hκ_lang hM hN φ fun ψ ↦ ?_
  have heq' := heq (ψ.relabel (Sum.elim Empty.elim id))
  simp only [Formula.realize_relabel] at heq'
  rwa [show xs₁ ∘ Sum.elim Empty.elim id = Sum.elim Empty.elim xs₁ from funext fun
        | .inl e => e.elim | .inr _ => rfl,
      show xs₂ ∘ Sum.elim Empty.elim id = Sum.elim Empty.elim xs₂ from funext fun
        | .inl e => e.elim | .inr _ => rfl] at heq'
end WeakForcingAmalgamation
end BoundedWeakForcingSection

/-! ### 5. Intended-Domain Witnesses (`κ = ℵ₁` and Singular `κ = ℵ_ ω`) -/
section CountableWitness
attribute [local instance] errStruct
private theorem exists_boundedGeneric_errStruct {κ : Cardinal.{0}} (hκ_unc : ℵ₀ < κ) :
    Cardinal.lift.{0} errLang.card < κ ∧ #ℕ < κ ∧
    ∃ (A : FragmentInf errLang ℕ), (⟨0, errPsi⟩ : Σ m, ForcingFormula errLang ℕ Empty m) ∈ A ∧
      Cardinal.lift.{0} #A.toSet < Cardinal.lift.{0} κ ∧
      ∃ (G : Type 0) (_ : errLang.Structure G), #G < κ ∧
        ∃ (_ : ℕ ↪ₑ[errLang] G), IsBoundedGeneric κ A G ∧
          (BoundedStrongForcing κ G errPsi Empty.elim Fin.elim0 ↔
            errPsi.Realize (M := G) Empty.elim Fin.elim0) := by
  have hlang : Cardinal.lift.{0} errLang.card < κ := by
    rw [Cardinal.lift_id, Language.card_eq_card_functions_add_card_relations]
    simp only [Cardinal.lift_id, ← mk_sigma]
    let e : (Σ n : ℕ, ErrRel n) ≃ ℕ :=
      ⟨fun | ⟨_, .p n⟩ => n, fun n ↦ ⟨1, .p n⟩, fun | ⟨_, .p _⟩ => rfl, fun _ ↦ rfl⟩
    rwa [mk_eq_zero (Σ _ : ℕ, Empty), mk_congr e, mk_nat, zero_add]
  have hnat : #ℕ < κ := by simpa using hκ_unc
  obtain ⟨A, hmem, hA⟩ :=
    exists_fragmentInf_ofFormula_card_lt hκ_unc (by simpa using hκ_unc) errPsi
  obtain ⟨G, _, hG_card, j, hG⟩ :=
    exists_boundedGeneric_elementaryExtension hκ_unc hlang ℕ hnat A hA
  exact ⟨hlang, hnat, A, hmem, hA, G, inferInstance, hG_card, j, hG,
    boundedGeneric_forcing_iff_realize hκ_unc hlang hG_card hG hmem Fin.elim0⟩

/-- Concrete intended-domain witness at `κ = ℵ₁`: for the countable unary-predicate language
`errLang`, the standard model `ℕ`, and a countable fragment containing `errPsi`, all hypotheses of
the `< ℵ₁`-bounded forcing apparatus hold simultaneously and yield a countable `< ℵ₁`-generic
elementary extension `G ⪰ ℕ` where `< ℵ₁`-strong forcing agrees with satisfaction. -/
theorem exists_countable_boundedGeneric_errStruct :
    (ℵ₀ < (ℵ₁ : Cardinal.{0})) ∧
    Cardinal.lift.{0} errLang.card < (ℵ₁ : Cardinal.{0}) ∧ #ℕ < (ℵ₁ : Cardinal.{0}) ∧
    ∃ (A : FragmentInf errLang ℕ), (⟨0, errPsi⟩ : Σ m, ForcingFormula errLang ℕ Empty m) ∈ A ∧
      Cardinal.lift.{0} #A.toSet < Cardinal.lift.{0} (ℵ₁ : Cardinal.{0}) ∧
      ∃ (G : Type 0) (_ : errLang.Structure G), #G < (ℵ₁ : Cardinal.{0}) ∧
        ∃ (_ : ℕ ↪ₑ[errLang] G), IsBoundedGeneric (ℵ₁ : Cardinal.{0}) A G ∧
          (BoundedStrongForcing (ℵ₁ : Cardinal.{0}) G errPsi Empty.elim Fin.elim0 ↔
            errPsi.Realize (M := G) Empty.elim Fin.elim0) :=
  ⟨Cardinal.aleph0_lt_aleph_one, exists_boundedGeneric_errStruct Cardinal.aleph0_lt_aleph_one⟩

/-- Concrete singular-cardinal intended-domain witness at `κ = ℵ_ ω`: `ℵ_ ω` is uncountable and
singular, and the `< ℵ_ ω`-bounded forcing apparatus yields a `< ℵ_ ω`-generic elementary
extension `G ⪰ ℕ` where `< ℵ_ ω`-strong forcing agrees with satisfaction. -/
theorem exists_singular_boundedGeneric_errStruct :
    (ℵ₀ < (ℵ_ Ordinal.omega0 : Cardinal.{0})) ∧ (ℵ_ Ordinal.omega0 : Cardinal.{0}).IsSingular ∧
    Cardinal.lift.{0} errLang.card < (ℵ_ Ordinal.omega0 : Cardinal.{0}) ∧
    #ℕ < (ℵ_ Ordinal.omega0 : Cardinal.{0}) ∧
    ∃ (A : FragmentInf errLang ℕ), (⟨0, errPsi⟩ : Σ m, ForcingFormula errLang ℕ Empty m) ∈ A ∧
      Cardinal.lift.{0} #A.toSet < Cardinal.lift.{0} (ℵ_ Ordinal.omega0 : Cardinal.{0}) ∧
      ∃ (G : Type 0) (_ : errLang.Structure G), #G < (ℵ_ Ordinal.omega0 : Cardinal.{0}) ∧
        ∃ (_ : ℕ ↪ₑ[errLang] G), IsBoundedGeneric (ℵ_ Ordinal.omega0 : Cardinal.{0}) A G ∧
          (BoundedStrongForcing (ℵ_ Ordinal.omega0 : Cardinal.{0}) G errPsi Empty.elim Fin.elim0
            ↔ errPsi.Realize (M := G) Empty.elim Fin.elim0) :=
  ⟨Cardinal.aleph0_lt_aleph.2 Ordinal.omega0_pos, Cardinal.isSingular_aleph_omega0,
    exists_boundedGeneric_errStruct (Cardinal.aleph0_lt_aleph.2 Ordinal.omega0_pos)⟩
end CountableWitness

end Papers.arxiv_2209_05615
