module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Sets completely separated
   by functions in Bishop Set Theory", arXiv:2208.07826, https://arxiv.org/abs/2208.07826.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07826.FamiliesWithInequality
public import Papers.arxiv_2208_07826.FunctionInducedInequality

/-!
# The Embedding Lemma for Sets with an Inequality

This module formalizes Lemma 7.1 and Theorem 7.2 from
Section 7 of Iosif Petrakis, *Sets completely separated by functions in Bishop
Set Theory* (`arXiv:2208.07826`): the induced family of function sets
`\mathbf{M} = (\mu_0, \mu_1)` over `\mathbf{I}`, the evaluation map
`e^H : X → \prod_{i \in I} \lambda_0(i)` (`(i)`), and the embedding and strong
extensionality criteria (`(ii)`), together with a concrete instantiation on
`\mathbb{R}`.

## Main declarations

- `IneqFamily.homFamily`: the induced `\mathbf{I}`-family `\mathbf{M}` with fibers
  `\mathbb{F}(X, \lambda_0(i))` and transport `\mu_{ij}(\phi) = \lambda_{ij} ∘ \phi`.
- `evalMap`: the evaluation function `e^H : X → \prod_I \Lambda` (`(i)`).
- `evalMap_isEmbedding_of_isSeparating`: tightness of `\neq_{(X, \{e^H\})}` implies `e^H` is an
  embedding (`(ii)`).
- `evalMap_isStronglyExtensional`: componentwise strong extensionality of `H_i` implies strong
  extensionality of `e^H` (`(ii)`).

## Source correspondence

-  (`main.tex:2921-3002`): `IneqFamily.homFamily`.
-  (`main.tex:3010-3065`): `evalMap` (`(i)`),
  `evalMap_isEmbedding_of_isSeparating` (`(ii)` part 1), `evalMap_isStronglyExtensional`
  (`(ii)` part 2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_07826

open PaperLib.Topology

universe u v w

/-! ### 1. Lemma : the induced function-set family `\mathbf{M}` -/

namespace IneqFamily

section HomFamily

variable (X : BishopSet.{u}) {I : IneqSet.{v}} (Λ : IneqFamily.{v, w} I)

/-- Transport map `\mu_{ij}(\phi) := \lambda_{ij} ∘ \phi` between function sets
`\mathbb{F}(X, \lambda_0(i))` and `\mathbb{F}(X, \lambda_0(j))`. -/
def homMap {i j : I} (h : i ≈ j) :
    StrongExtFun (IneqSet.funSet X (Λ.fiber i)) (IneqSet.funSet X (Λ.fiber j)) where
  toBishopFun :=
    { toFun := fun φ ↦ (Λ.map h).toBishopFun.comp φ
      map_rel' := fun φ φ' hrel x ↦ (Λ.map h).map_rel (hrel x) }
  strongExt' φ φ' hne := by
    rcases hne with ⟨x, hx⟩
    exact ⟨x, (Λ.map h).strongExt hx⟩

@[simp]
lemma homMap_apply {i j : I} (h : i ≈ j) (φ : BishopFun X (Λ.fiber i).toBishopSet) (x : X) :
    homMap X Λ h φ x = Λ.map h (φ x) := rfl

/-- Lemma : for any `X` and `\mathbf{I}`-family `\Lambda`, `\mathbf{M}`
with fibers `\mathbb{F}(X, \lambda_0(i))` and postcomposition transport `\mu_{ij}` is an
`\mathbf{I}`-family of sets with an inequality. -/
abbrev homFamily : IneqFamily.{v, max u w} I where
  fiber i := IneqSet.funSet X (Λ.fiber i)
  map _ _ h := homMap X Λ h
  map_refl' i h φ x := Λ.map_refl i h (φ x)
  map_trans' _ _ _ hij hjk hik φ x := Λ.map_trans hij hjk hik (φ x)

lemma homFamily_fiber (i : I) :
    (homFamily X Λ).fiber i = IneqSet.funSet X (Λ.fiber i) := rfl

lemma homFamily_map_apply {i j : I} (h : i ≈ j)
    (φ : BishopFun X (Λ.fiber i).toBishopSet) (x : X) :
    (homFamily X Λ).map h φ x = Λ.map h (φ x) := rfl

end HomFamily

end IneqFamily

/-! ### 2. Theorem : Embedding Lemma for sets with an inequality -/

section EmbeddingLemma

variable {X : IneqSet.{u}} {I : IneqSet.{v}} {Λ : IneqFamily.{v, w} I}

/-- Theorem `(i)`: for `H ∈ \prod_{i \in I} \mu_0(i)`, the evaluation assignment
`[e^H(x)]_i := H_i(x)` is a well-defined function `X → \prod_I \Lambda`. -/
def evalMap (H : (IneqFamily.homFamily X.toBishopSet Λ).pi) :
    BishopFun X.toBishopSet Λ.pi.toBishopSet where
  toFun x := ⟨fun i ↦ H.1 i x, fun _ _ hij ↦ H.2 hij x⟩
  map_rel' _ _ hrel i := (H.1 i).map_rel hrel

@[simp]
lemma evalMap_apply (H : (IneqFamily.homFamily X.toBishopSet Λ).pi) (x : X) (i : I) :
    (evalMap H x).1 i = H.1 i x := rfl

/-- Theorem `(ii)` (first part): if `\neq_{(X, \{e^H\})}` is tight, then `e^H`
is an embedding `X → \prod_I \Lambda`. -/
theorem evalMap_isEmbedding_of_isSeparating
    (H : (IneqFamily.homFamily X.toBishopSet Λ).pi)
    (hsep : (ExtFunSet.singleton (evalMap H)).IsSeparating) :
    (evalMap H).IsEmbedding := by
  intro x x' hxx'
  apply hsep
  intro φ hφ
  have hrel : evalMap H ≈ φ := (ExtFunSet.mem_singleton).mp hφ
  exact Setoid.trans (Setoid.symm (hrel x)) (Setoid.trans hxx' (hrel x'))

/-- Theorem `(ii)` (second part): if every `H_i` is strongly extensional, then
`e^H` is strongly extensional. -/
theorem evalMap_isStronglyExtensional
    (H : (IneqFamily.homFamily X.toBishopSet Λ).pi)
    (hse : ∀ i : I, IsStronglyExtensional (X := X) (Y := Λ.fiber i) (H.1 i)) :
    IsStronglyExtensional (X := X) (Y := Λ.pi) (evalMap H) := by
  rintro x x' ⟨i, hi⟩
  exact hse i hi

/-- Strongly extensional `StrongExtFun` bundled form of `e^H` when every `H_i` is strongly
extensional. -/
def evalStrongExtFun (H : (IneqFamily.homFamily X.toBishopSet Λ).pi)
    (hse : ∀ i : I, IsStronglyExtensional (X := X) (Y := Λ.fiber i) (H.1 i)) :
    StrongExtFun X Λ.pi where
  toBishopFun := evalMap H
  strongExt' := evalMap_isStronglyExtensional H hse

@[simp]
lemma evalStrongExtFun_apply (H : (IneqFamily.homFamily X.toBishopSet Λ).pi)
    (hse : ∀ i : I, IsStronglyExtensional (X := X) (Y := Λ.fiber i) (H.1 i)) (x : X) :
    (evalStrongExtFun H hse x).1 = fun i ↦ H.1 i x := rfl

/-! ### 3. Concrete intended-domain witness on `ℝ` -/

/-- Intended-domain witness for : constant family `ℝ` over `ℕ` with
`H_n = \mathrm{id}_{\mathbb{R}}`, yielding a strongly extensional embedding `ℝ → ℝ^{\mathbb{N}}`. -/
def realSeqEvalMap :
    BishopFun IneqSet.real.toBishopSet (IneqFamily.const IneqSet.nat IneqSet.real).pi.toBishopSet :=
  evalMap (X := IneqSet.real) (I := IneqSet.nat) (Λ := IneqFamily.const IneqSet.nat IneqSet.real)
    ⟨fun _ ↦ BishopFun.id BishopSet.real, fun _ _ h _ ↦ by
      have h0 : _ = _ := h
      cases h0
      exact rfl⟩

/-- Witness of `(ii)` (embedding): `realSeqEvalMap` embeds `ℝ` into `ℝ^{\mathbb{N}}`.
-/
theorem realSeqEvalMap_isEmbedding : realSeqEvalMap.IsEmbedding :=
  evalMap_isEmbedding_of_isSeparating _ fun x x' heq ↦ by
    have h0 := heq _ (ExtFunSet.mem_singleton.mpr (Setoid.refl _)) (0 : ℕ)
    exact h0

/-- Witness of `(ii)` (strong extensionality): `realSeqEvalMap` is strongly
extensional. -/
theorem realSeqEvalMap_isStronglyExtensional :
    IsStronglyExtensional (X := IneqSet.real)
      (Y := (IneqFamily.const IneqSet.nat IneqSet.real).pi) realSeqEvalMap :=
  evalMap_isStronglyExtensional _ fun _ _ _ h ↦ h

end EmbeddingLemma

end Papers.arxiv_2208_07826
