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

public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
public import Papers.arxiv_2209_05615.AlternationCounterexample
public import Papers.arxiv_2209_05615.WeakForcing
public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.ModelTheory.RelationalConfiguration.ModelsOf

import PaperLib.ModelTheory.Saturation.ElementaryChain
import PaperLib.SetTheory.Descriptive.UniversalProjective
import Mathlib.Logic.Equiv.List
import Mathlib.ModelTheory.Satisfiability
import Papers.arxiv_2209_05615.AlternationPreservation

/-!
# Definability of Weak Forcing, Tree Encoding, and Complexity Lower Bounds

This module formalizes four closely connected components of Harrison-Trainor–Kretschmer
(arXiv:2209.05615):

1. **Strong forcing of the alternation sentence**: the block structure `AltBase` (and hence every
   elementary extension of `AltBase`) strongly forces the `ForcingFormula` counterpart
   `altForcingSentence` of `altSentence`, contrasting forcing persistence with satisfaction
   alternation.
2. **Elementary definability of weak forcing preserving $\forall_n / \exists_n$**: every infinitary
   formula $\psi \in \mathcal{L}_{\infty,\omega}$ admits a universe-independent elementary normal
   form `forceNF ψ` (a disjunction of conjunctions of finitary formulas) defining weak forcing
   `WeakForcingInf M ψ v xs` uniformly across all `L`-structures `M`, while preserving the
   cumulative $\forall_n / \exists_n$ quantifier alternation level of every finitary conjunct.
3. **Preservation of weak forcing under $n$-elementary extensions**: weak forcing of infinitary
   $\exists_{n+1}$ formulas is preserved upwards (and of $\forall_{n+1}$ formulas downwards) along
   any $n$-elementary embedding.
4. **Tree encoding and $\boldsymbol{\Sigma}^1_1$-hardness**: over the countable unary relational
   language `treeLang`, there is an $\mathcal{L}_{\omega_1,\omega}$ sentence `treeSentence` and a
   continuous, uniformly oracle-computable encoding `treeConfig` of trees
   $T \subseteq \mathbb{N}^{<\omega}$ into `TauCeti.RelationalConfiguration treeLang ℕ` such that
   `treeConfig T` weakly forces `treeSentence` if and only if $T$ has an infinite path.
   Consequently the set of countable models weakly forcing `treeSentence` is
   $\boldsymbol{\Sigma}^1_1$-hard, non-Borel (not measurable), and not definable by any
   $\mathcal{L}_{\omega_1,\omega}$ sentence.

## Main declarations

- `Papers.arxiv_2209_05615.altForcingSentence`,
  `Papers.arxiv_2209_05615.realize_altForcingSentence_iff`,
  `Papers.arxiv_2209_05615.strongForcing_altForcingSentence_altBase`,
  `Papers.arxiv_2209_05615.strongForcing_altForcingSentence_of_elementaryEmbedding`,
  `Papers.arxiv_2209_05615.example_strongForcing_altSentence`,
  `Papers.arxiv_2209_05615.weakForcingInf_altSentence_altBase`: strong and weak forcing of the
  block alternation sentence.
- `Papers.arxiv_2209_05615.ElementaryNF`,
  `Papers.arxiv_2209_05615.ElementaryNF.Realize`,
  `Papers.arxiv_2209_05615.ElementaryNF.AllAltSigned`,
  `Papers.arxiv_2209_05615.ElementaryNF.toBoundedFormulaInf`,
  `Papers.arxiv_2209_05615.forceNF`,
  `Papers.arxiv_2209_05615.weakForcingInf_iff_realize_forceNF`,
  `Papers.arxiv_2209_05615.forceNF_allAltSigned`,
  `Papers.arxiv_2209_05615.altSigned_forceNF_toBoundedFormulaInf`,
  `Papers.arxiv_2209_05615.exists_elementary_force_formula`: elementary definability of weak
  forcing preserving $\forall_n / \exists_n$.
- `Papers.arxiv_2209_05615.weakForcingInf_of_isNElementary`,
  `Papers.arxiv_2209_05615.weakForcingInf_of_isNElementary_forall`,
  `Papers.arxiv_2209_05615.weakForcingInf_iff_of_isNElementary_zero`: $n$-elementary transfer of
  weak forcing.
- `Papers.arxiv_2209_05615.TreeRel`, `Papers.arxiv_2209_05615.treeLang`,
  `Papers.arxiv_2209_05615.treeRel`, `Papers.arxiv_2209_05615.treeSentence`,
  `Papers.arxiv_2209_05615.IsNatTree`, `Papers.arxiv_2209_05615.HasPath`,
  `Papers.arxiv_2209_05615.treeStruct`, `Papers.arxiv_2209_05615.treeConfig`,
  `Papers.arxiv_2209_05615.continuous_treeConfig`,
  `Papers.arxiv_2209_05615.treeOracle`, `Papers.arxiv_2209_05615.treeOracle_apply`,
  `Papers.arxiv_2209_05615.exists_code_treeConfig_uniform`,
  `Papers.arxiv_2209_05615.weakForcingInf_treeConfig_iff_hasPath`,
  `Papers.arxiv_2209_05615.exists_countable_uniform_treeWeakForcing`,
  `Papers.arxiv_2209_05615.weakForcingInf_treeConfigSet_iff_hasPath`,
  `Papers.arxiv_2209_05615.treeWeakForcingSet`,
  `Papers.arxiv_2209_05615.isProjectiveSigma1Hard_treeWeakForcingSet`,
  `Papers.arxiv_2209_05615.not_measurableSet_treeWeakForcingSet`,
  `Papers.arxiv_2209_05615.not_exists_sentenceω_equiv_weakForcing_treeSentence`,
  `Papers.arxiv_2209_05615.not_exists_sentenceω_equiv_weakForcing_all_structures`: tree encoding,
  uniform oracle computability, and $\boldsymbol{\Sigma}^1_1$-hardness of weak forcing.

## Source correspondence

Source file: `main6-relative-version.tex` (arXiv:2209.05615).

- Section 3.1 (Example 3.4 following , lines 260–271):
  `altForcingSentence`, `realize_altForcingSentence_iff`,
  `strongForcing_altForcingSentence_altBase`,
  `strongForcing_altForcingSentence_of_elementaryEmbedding`,
  `example_strongForcing_altSentence`, `weakForcingInf_altSentence_altBase`.
- Section 3.2.1 (Lemma 3.18, Definability, lines 453–487):
  `ElementaryNF`, `forceNF`, `weakForcingInf_iff_realize_forceNF`, `forceNF_allAltSigned`,
  `altSigned_forceNF_toBoundedFormulaInf`, `exists_elementary_force_formula`.
- Section 3.2.1 (Lemma 3.19, Tree encoding, lines 491–499):
  `TreeRel`, `treeLang`, `treeRel`, `treeSentence`, `IsNatTree`, `HasPath`, `treeStruct`,
  `treeConfig`, `continuous_treeConfig`, `treeOracle`, `treeOracle_apply`,
  `exists_code_treeConfig_uniform`, `weakForcingInf_treeConfig_iff_hasPath`,
  `exists_countable_uniform_treeWeakForcing`, `weakForcingInf_treeConfigSet_iff_hasPath`.
- Section 3.2.1 (Corollary 3.20 / , lines 501–508):
  `treeWeakForcingSet`, `isProjectiveSigma1Hard_treeWeakForcingSet`,
  `not_measurableSet_treeWeakForcingSet`,
  `not_exists_sentenceω_equiv_weakForcing_treeSentence`,
  `not_exists_sentenceω_equiv_weakForcing_all_structures`.
- Section 4.1 (Lemma 4.1 / , lines 526–532):
  `weakForcingInf_of_isNElementary`, `weakForcingInf_of_isNElementary_forall`,
  `weakForcingInf_iff_of_isNElementary_zero`.

## Formalization Notes

None.
-/

public section

universe u v uα uι w w₁ w₂

namespace Papers.arxiv_2209_05615

open FirstOrder FirstOrder.Language

/-! ### 1. Strong Forcing of the Alternation Sentence -/

section AlternationForcingExample

/-- The `ForcingFormula` counterpart of `altSentence`:
$\forall x\,(\neg Q(x) \vee \exists y\,(R(x, y) \wedge \bigwedge_n \neg P_n(y)))$. -/
@[expose]
def altForcingSentence : ForcingFormula altLang ℕ Empty 0 :=
  .all (.or (.not (.rel .Q ![.var (.inr (0 : Fin 1))]))
    (.ex (.and (.rel .R ![.var (.inr (0 : Fin 2)), .var (.inr (1 : Fin 2))])
      (.iInf fun n : ℕ ↦ .not (.rel (.P n) ![.var (.inr (1 : Fin 2))])))))

/-- Definitional unfolding of `altForcingSentence`. -/
theorem altForcingSentence_def :
    altForcingSentence =
      .all (.or (.not (.rel .Q ![.var (.inr (0 : Fin 1))]))
        (.ex (.and (.rel .R ![.var (.inr (0 : Fin 2)), .var (.inr (1 : Fin 2))])
          (.iInf fun n : ℕ ↦ .not (.rel (.P n) ![.var (.inr (1 : Fin 2))]))))) :=
  rfl

private theorem vec1_eq_def {M : Type w} (v : Fin 1 → M) : v = ![v 0] := by
  funext i; rw [Subsingleton.elim i 0]; rfl

private theorem vec2_eq_def {M : Type w} (v : Fin 2 → M) : v = ![v 0, v 1] := by
  funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl

/-- Tarski satisfaction of `altForcingSentence` coincides with `altSentence` in every
`altLang`-structure. -/
theorem realize_altForcingSentence_iff {M : Type w} [altLang.Structure M] :
    altForcingSentence.Realize (M := M) Empty.elim Fin.elim0 ↔
      SentenceInf.Realize altSentence M := by
  rw [altForcingSentence_def, realize_altSentence_iff]
  simp only [ForcingFormula.realize_all, ForcingFormula.realize_or, ForcingFormula.realize_not,
    ForcingFormula.realize_rel, ForcingFormula.realize_ex, ForcingFormula.realize_and,
    ForcingFormula.realize_iInf]
  refine forall_congr' fun x ↦ ?_
  rw [imp_iff_not_or]
  refine or_congr (not_congr ?_) (exists_congr fun y ↦ and_congr ?_ (forall_congr' fun n ↦
    not_congr ?_))
  · rw [vec1_eq_def (fun i : Fin 1 ↦ _)]; rfl
  · rw [vec2_eq_def (fun i : Fin 2 ↦ _)]; rfl
  · rw [vec1_eq_def (fun i : Fin 1 ↦ _)]; rfl

/-- The base block structure `AltBase` strongly forces `altForcingSentence`. -/
theorem strongForcing_altForcingSentence_altBase :
    StrongForcing AltBase altForcingSentence Empty.elim Fin.elim0 := by
  rw [altForcingSentence_def, strongForcing_all]
  intro B _ j a
  by_cases ha : holdsQ a
  · obtain ⟨S, k, _, _, hr, hnp⟩ := addNonstandardToRoot_elementaryEmbedding j ha
    let _ : altLang.Structure (Option B) := S
    refine ⟨Option B, S, k, ?_⟩
    rw [strongForcing_or]
    refine Or.inr ?_
    rw [strongForcing_ex]
    refine ⟨(none : Option B), ?_⟩
    have hR : StrongForcing (Option B)
        (.rel .R ![.var (.inr (0 : Fin 2)), .var (.inr (1 : Fin 2))] :
          ForcingFormula altLang ℕ Empty 2)
        (k ∘ j ∘ Empty.elim) (Fin.snoc (Fin.snoc (k ∘ j ∘ Fin.elim0) (k a)) none) := by
      rw [strongForcing_rel]
      rw [vec2_eq_def (fun i : Fin 2 ↦ _)]
      exact hr
    have hP : ∀ n : ℕ, StrongForcing (Option B)
        (.not (.rel (.P n) ![.var (.inr (1 : Fin 2))]) : ForcingFormula altLang ℕ Empty 2)
        (k ∘ j ∘ Empty.elim) (Fin.snoc (Fin.snoc (k ∘ j ∘ Fin.elim0) (k a)) none) := by
      intro n
      rw [finitary_forcing_iff_realize (by simp), ForcingFormula.realize_not,
        ForcingFormula.realize_rel]
      rw [vec1_eq_def (fun i : Fin 1 ↦ _)]
      exact hnp n
    have hiInf : StrongForcing (Option B)
        (.iInf fun n : ℕ ↦ .not (.rel (AltRel.P n) ![.var (.inr (1 : Fin 2))]) :
          ForcingFormula altLang ℕ Empty 2)
        (k ∘ j ∘ Empty.elim) (Fin.snoc (Fin.snoc (k ∘ j ∘ Fin.elim0) (k a)) none) := by
      rw [strongForcing_iInf]
      intro D _ m n
      exact ⟨D, inferInstance, .refl altLang D, (hP n).of_elementaryEmbedding m⟩
    rw [strongForcing_and]
    intro D _ m
    exact ⟨⟨D, inferInstance, .refl altLang D, hR.of_elementaryEmbedding m⟩,
      ⟨D, inferInstance, .refl altLang D, hiInf.of_elementaryEmbedding m⟩⟩
  · refine ⟨B, inferInstance, .refl altLang B, ?_⟩
    rw [strongForcing_or]
    refine Or.inl ?_
    rw [finitary_forcing_iff_realize (by simp), ForcingFormula.realize_not,
      ForcingFormula.realize_rel]
    rw [vec1_eq_def (fun i : Fin 1 ↦ _)]
    exact ha

/-- Every elementary extension of `AltBase` in any universe strongly forces `altForcingSentence`. -/
theorem strongForcing_altForcingSentence_of_elementaryEmbedding {B : Type w}
    [altLang.Structure B] (e : AltBase ↪ₑ[altLang] B) :
    StrongForcing B altForcingSentence Empty.elim Fin.elim0 := by
  have h := strongForcing_altForcingSentence_altBase.of_elementaryEmbedding e
  rwa [Subsingleton.elim (⇑e ∘ Empty.elim) Empty.elim,
    Subsingleton.elim (⇑e ∘ Fin.elim0) Fin.elim0] at h

/-- Combined strong-forcing statement for the block alternation sentence: `AltBase` and every
elementary extension of `AltBase` strongly force `altForcingSentence`, even though `AltBase` itself
falsifies `altSentence`. -/
theorem example_strongForcing_altSentence :
    StrongForcing AltBase altForcingSentence Empty.elim Fin.elim0 ∧
      (∀ {B : Type w} [altLang.Structure B] (_ : AltBase ↪ₑ[altLang] B),
        StrongForcing B altForcingSentence Empty.elim Fin.elim0) ∧
      ¬ altForcingSentence.Realize (M := AltBase) Empty.elim Fin.elim0 :=
  ⟨strongForcing_altForcingSentence_altBase,
    fun e ↦ strongForcing_altForcingSentence_of_elementaryEmbedding e,
    fun h ↦ not_realize_altSentence_altBase (realize_altForcingSentence_iff.1 h)⟩

/-- `AltBase` also weakly forces the `BoundedFormulaInf` sentence `altSentence`. -/
theorem weakForcingInf_altSentence_altBase :
    WeakForcingInf AltBase altSentence Empty.elim Fin.elim0 := by
  refine WeakForcing.of_entails (ψ₁ := altForcingSentence) ?_
    strongForcing_altForcingSentence_altBase.toWeakForcing
  intro N _ v' xs' h
  rw [Subsingleton.elim v' Empty.elim, Subsingleton.elim xs' Fin.elim0] at h ⊢
  have hs := realize_altForcingSentence_iff.1 h
  rw [SentenceInf.realize_def, FormulaInf.realize_def,
    Subsingleton.elim (default : Fin 0 → N) Fin.elim0] at hs
  exact (ForcingFormula.realize_ofBoundedFormulaInf altSentence Empty.elim Fin.elim0).2 hs

end AlternationForcingExample

/-! ### 2. Elementary Normal Forms and Definability of Weak Forcing -/

section ElementaryDefinability

/-- A universe-preserving elementary normal form representing a disjunction over `i : I` of
conjunctions over `j : J i` of finitary bounded `L`-formulas `θ i j`. -/
structure ElementaryNF (L : Language.{u, v}) (α : Type uα) (m : ℕ) :
    Type (max u v uα (uι + 1)) where
  /-- Outer disjunctive index type. -/
  I : Type uι
  /-- Inner conjunctive index family. -/
  J : I → Type uι
  /-- Finitary conjunct formulas. -/
  θ : ∀ i : I, J i → L.BoundedFormula α m

namespace ElementaryNF

variable {L : Language.{u, v}} {α : Type uα} {m : ℕ}

/-- Satisfaction of an elementary normal form in an `L`-structure `M` in any universe `w`. -/
@[expose]
def Realize (nf : ElementaryNF.{u, v, uα, uι} L α m) (M : Type w) [L.Structure M]
    (v : α → M) (xs : Fin m → M) : Prop :=
  ∃ i : nf.I, ∀ j : nf.J i, (nf.θ i j).Realize v xs

/-- Definitional unfolding of `ElementaryNF.Realize`. -/
theorem realize_def (nf : ElementaryNF.{u, v, uα, uι} L α m) (M : Type w) [L.Structure M]
    (v : α → M) (xs : Fin m → M) :
    nf.Realize M v xs ↔ ∃ i : nf.I, ∀ j : nf.J i, (nf.θ i j).Realize v xs :=
  Iff.rfl

/-- Uniform alternation bound: every finitary conjunct `nf.θ i j` satisfies
`finitaryAltSigned s n`. -/
@[expose]
def AllAltSigned (s : Bool) (n : ℕ) (nf : ElementaryNF.{u, v, uα, uι} L α m) : Prop :=
  ∀ (i : nf.I) (j : nf.J i), finitaryAltSigned s n (nf.θ i j)

/-- Definitional unfolding of `ElementaryNF.AllAltSigned`. -/
theorem allAltSigned_def (s : Bool) (n : ℕ) (nf : ElementaryNF.{u, v, uα, uι} L α m) :
    nf.AllAltSigned s n ↔ ∀ (i : nf.I) (j : nf.J i), finitaryAltSigned s n (nf.θ i j) :=
  Iff.rfl

theorem AllAltSigned.not_succ {s : Bool} {n : ℕ} {nf : ElementaryNF.{u, v, uα, uι} L α m}
    (h : nf.AllAltSigned s n) : nf.AllAltSigned (!s) (n + 1) :=
  fun i j ↦ finitaryAltSigned_not_succ (h i j)

/-- Elementary embeddings preserve and reflect `ElementaryNF.Realize` across arbitrary carrier
universes. -/
theorem realize_iff_of_elementaryEmbedding (nf : ElementaryNF.{u, v, uα, uι} L α m)
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    (e : M ↪ₑ[L] N) (v : α → M) (xs : Fin m → M) :
    nf.Realize N (e ∘ v) (e ∘ xs) ↔ nf.Realize M v xs :=
  exists_congr fun i ↦ forall_congr' fun j ↦ e.map_boundedFormula (nf.θ i j) v xs

/-- Uniform square index type packaging `nf.I` and `Σ i, nf.J i` into a single `Type uι`. -/
abbrev SquareIdx (nf : ElementaryNF.{u, v, uα, uι} L α m) : Type uι :=
  nf.I ⊕ Σ i : nf.I, nf.J i

/-- Uniform square matrix of finitary formulas associated with `nf`, padding non-matching entries
with `⊤` and off-`I` rows with `⊥`. -/
noncomputable def squareFormula (nf : ElementaryNF.{u, v, uα, uι} L α m) :
    nf.SquareIdx → nf.SquareIdx → L.BoundedFormula α m
  | .inl i, .inl _ => ⊤
  | .inl i, .inr ⟨i', j⟩ => by
    classical exact if h : i' = i then nf.θ i (h ▸ j) else ⊤
  | .inr _, _ => ⊥

/-- Translation of an elementary normal form into an explicit `L.BoundedFormulaInf` of shape
`⋁_a ⋀_b θ_{a,b}`. -/
noncomputable def toBoundedFormulaInf (nf : ElementaryNF.{u, v, uα, uι} L α m) :
    L.BoundedFormulaInf nf.SquareIdx α m :=
  .iSup fun a ↦ .iInf fun b ↦ (nf.squareFormula a b).toInf

/-- Semantic equivalence between `nf.toBoundedFormulaInf` and `nf.Realize` across all structures
in every universe `w`. -/
theorem realize_toBoundedFormulaInf_iff (nf : ElementaryNF.{u, v, uα, uι} L α m)
    {M : Type w} [L.Structure M] (v : α → M) (xs : Fin m → M) :
    nf.toBoundedFormulaInf.Realize v xs ↔ nf.Realize M v xs := by
  simp only [toBoundedFormulaInf, BoundedFormulaInf.realize_iSup, BoundedFormulaInf.realize_iInf,
    BoundedFormula.realize_toInf, realize_def]
  constructor
  · rintro ⟨a, ha⟩
    cases a with
    | inl i =>
      refine ⟨i, fun j ↦ ?_⟩
      have h := ha (.inr ⟨i, j⟩)
      simpa [squareFormula] using h
    | inr p =>
      have h := ha (.inr p)
      simp [squareFormula] at h
  · rintro ⟨i, hi⟩
    refine ⟨.inl i, fun b ↦ ?_⟩
    cases b with
    | inl _ => simp [squareFormula]
    | inr p =>
      rcases p with ⟨i', j⟩
      dsimp only [squareFormula]
      classical
      split_ifs with h
      · subst h; exact hi j
      · simp

/-- `nf.toBoundedFormulaInf` is an elementary formula at every universe `w`. -/
theorem isElementaryFormula_toBoundedFormulaInf (nf : ElementaryNF.{u, v, uα, uι} L α m) :
    IsElementaryFormula.{u, v, uι, uα, w} nf.toBoundedFormulaInf :=
  ⟨nf.SquareIdx, nf.squareFormula, fun _ _ _ _ ↦ Iff.rfl⟩

/-- Squaring an elementary normal form preserves every uniform alternation bound `AllAltSigned`. -/
theorem AllAltSigned.squareFormula {s : Bool} {n : ℕ} {nf : ElementaryNF.{u, v, uα, uι} L α m}
    (h : nf.AllAltSigned s n) (a b : nf.SquareIdx) :
    finitaryAltSigned s n (nf.squareFormula a b) := by
  cases a with
  | inl i =>
    cases b with
    | inl _ => simp [ElementaryNF.squareFormula]
    | inr p =>
      rcases p with ⟨i', j⟩
      dsimp only [ElementaryNF.squareFormula]
      classical
      split_ifs with heq
      · exact h i (heq ▸ j)
      · simp
  | inr _ => simp [ElementaryNF.squareFormula]

/-- Single finitary formula viewed as an elementary normal form. -/
def ofFormula (φ : L.BoundedFormula α m) : ElementaryNF.{u, v, uα, uι} L α m where
  I := PUnit.{uι + 1}
  J _ := PUnit.{uι + 1}
  θ _ _ := φ

theorem realize_ofFormula (φ : L.BoundedFormula α m) (M : Type w) [L.Structure M]
    (v : α → M) (xs : Fin m → M) :
    (ofFormula.{u, v, uα, uι} φ).Realize M v xs ↔ φ.Realize v xs := by
  simp [Realize, ofFormula]

theorem allAltSigned_ofFormula {s : Bool} {n : ℕ} {φ : L.BoundedFormula α m}
    (h : finitaryAltSigned s n φ) : (ofFormula.{u, v, uα, uι} φ).AllAltSigned s n :=
  fun _ _ ↦ h

/-- Formal negation of an elementary normal form, distributing `⋀ ⋁` to `⋁ ⋀` via choice functions.
-/
def neg (nf : ElementaryNF.{u, v, uα, uι} L α m) : ElementaryNF.{u, v, uα, uι} L α m where
  I := ∀ i : nf.I, nf.J i
  J _ := nf.I
  θ f i := (nf.θ i (f i)).not

theorem realize_neg (nf : ElementaryNF.{u, v, uα, uι} L α m) (M : Type w) [L.Structure M]
    (v : α → M) (xs : Fin m → M) :
    nf.neg.Realize M v xs ↔ ¬ nf.Realize M v xs := by
  simp only [Realize, neg, BoundedFormula.realize_not]
  push Not
  exact ⟨fun ⟨f, hf⟩ i ↦ ⟨f i, hf i⟩, fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩⟩

theorem AllAltSigned.neg {s : Bool} {n : ℕ} {nf : ElementaryNF.{u, v, uα, uι} L α m}
    (h : nf.AllAltSigned (!s) n) : nf.neg.AllAltSigned s n :=
  fun f i ↦ (finitaryAltSigned_not s n (nf.θ i (f i))).2 (h i (f i))

/-- Binary disjunction of two elementary normal forms. -/
def or (nf₁ nf₂ : ElementaryNF.{u, v, uα, uι} L α m) : ElementaryNF.{u, v, uα, uι} L α m where
  I := nf₁.I ⊕ nf₂.I
  J := Sum.elim nf₁.J nf₂.J
  θ
    | .inl i, j => nf₁.θ i j
    | .inr i, j => nf₂.θ i j

theorem realize_or (nf₁ nf₂ : ElementaryNF.{u, v, uα, uι} L α m) (M : Type w) [L.Structure M]
    (v : α → M) (xs : Fin m → M) :
    (nf₁.or nf₂).Realize M v xs ↔ nf₁.Realize M v xs ∨ nf₂.Realize M v xs := by
  simp only [Realize, or]
  constructor
  · rintro ⟨i | i, hi⟩
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨.inl i, hi⟩
    · exact ⟨.inr i, hi⟩

theorem AllAltSigned.or {s : Bool} {n : ℕ} {nf₁ nf₂ : ElementaryNF.{u, v, uα, uι} L α m}
    (h₁ : nf₁.AllAltSigned s n) (h₂ : nf₂.AllAltSigned s n) :
    (nf₁.or nf₂).AllAltSigned s n := by
  rintro (i | i) j
  · exact h₁ i j
  · exact h₂ i j

/-- Infinitary disjunction of a `Type uι`-indexed family of elementary normal forms. -/
def iSup {ι : Type uι} (nfs : ι → ElementaryNF.{u, v, uα, uι} L α m) :
    ElementaryNF.{u, v, uα, uι} L α m where
  I := Σ a : ι, (nfs a).I
  J p := (nfs p.1).J p.2
  θ p j := (nfs p.1).θ p.2 j

theorem realize_iSup {ι : Type uι} (nfs : ι → ElementaryNF.{u, v, uα, uι} L α m)
    (M : Type w) [L.Structure M] (v : α → M) (xs : Fin m → M) :
    (ElementaryNF.iSup nfs).Realize M v xs ↔ ∃ a : ι, (nfs a).Realize M v xs := by
  simp only [Realize, iSup]
  exact ⟨fun ⟨⟨a, i⟩, h⟩ ↦ ⟨a, i, h⟩, fun ⟨a, i, h⟩ ↦ ⟨⟨a, i⟩, h⟩⟩

theorem allAltSigned_iSup {ι : Type uι} {s : Bool} {n : ℕ}
    {nfs : ι → ElementaryNF.{u, v, uα, uι} L α m} (h : ∀ a, (nfs a).AllAltSigned s n) :
    (ElementaryNF.iSup nfs).AllAltSigned s n :=
  fun p j ↦ h p.1 p.2 j

/-- Infinitary conjunction of a `Type uι`-indexed family of elementary normal forms, distributing
`⋀_a ⋁_i ⋀_j` to `⋁_f ⋀_{a, j}` via choice functions. -/
def iInf {ι : Type uι} (nfs : ι → ElementaryNF.{u, v, uα, uι} L α m) :
    ElementaryNF.{u, v, uα, uι} L α m where
  I := ∀ a : ι, (nfs a).I
  J f := Σ a : ι, (nfs a).J (f a)
  θ f p := (nfs p.1).θ (f p.1) p.2

theorem realize_iInf {ι : Type uι} (nfs : ι → ElementaryNF.{u, v, uα, uι} L α m)
    (M : Type w) [L.Structure M] (v : α → M) (xs : Fin m → M) :
    (ElementaryNF.iInf nfs).Realize M v xs ↔ ∀ a : ι, (nfs a).Realize M v xs := by
  simp only [Realize, iInf]
  constructor
  · rintro ⟨f, hf⟩ a
    exact ⟨f a, fun j ↦ hf ⟨a, j⟩⟩
  · intro hall
    obtain ⟨f, hf⟩ := Classical.skolem.1 hall
    exact ⟨f, fun ⟨a, j⟩ ↦ hf a j⟩

theorem allAltSigned_iInf {ι : Type uι} {s : Bool} {n : ℕ}
    {nfs : ι → ElementaryNF.{u, v, uα, uι} L α m} (h : ∀ a, (nfs a).AllAltSigned s n) :
    (ElementaryNF.iInf nfs).AllAltSigned s n :=
  fun f p ↦ h p.1 (f p.1) p.2

/-- Existential weak-forcing step on an elementary normal form: replaces `∃ y, ⋁_i ⋀_j θ_{i,j}` by
`⋁_i ⋀_{l : List (J i)} ∃ y, ⋀_{j ∈ l} θ_{i,j}`. -/
def ex (nf : ElementaryNF.{u, v, uα, uι} L α (m + 1)) : ElementaryNF.{u, v, uα, uι} L α m where
  I := nf.I
  J i := List (nf.J i)
  θ i l := ((l.map (nf.θ i)).foldr (· ⊓ ·) ⊤).ex

private theorem finitaryAltSigned_foldr_inf {s : Bool} {n : ℕ}
    (ls : List (L.BoundedFormula α m)) (h : ∀ φ ∈ ls, finitaryAltSigned s n φ) :
    finitaryAltSigned s n (ls.foldr (· ⊓ ·) ⊤) := by
  induction ls with
  | nil => simp
  | cons φ ls ih =>
    simp only [List.foldr_cons, finitaryAltSigned_inf]
    exact ⟨h φ (List.mem_cons_self ..), ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ)⟩

/-- `ElementaryNF.ex` preserves `AllAltSigned false (k + 1)` (i.e. finitary $\exists_{k+1}$). -/
theorem AllAltSigned.ex {k : ℕ} {nf : ElementaryNF.{u, v, uα, uι} L α (m + 1)}
    (h : nf.AllAltSigned false (k + 1)) : nf.ex.AllAltSigned false (k + 1) := by
  intro i l
  dsimp only [ElementaryNF.ex]
  rw [finitaryAltSigned_ex_succ]
  refine finitaryAltSigned_foldr_inf _ fun φ hφ ↦ ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hφ
  exact h i j

private theorem realize_ex_fiber_iff (nf : ElementaryNF.{u, v, uα, uι} L α (m + 1))
    (M : Type (max u v w)) [L.Structure M] (v : α → M) (xs : Fin m → M) (i : nf.I) :
    (∀ l : List (nf.J i), (((l.map (nf.θ i)).foldr (· ⊓ ·) ⊤).ex).Realize v xs) ↔
      ∃ (B : Type (max u v w)) (_ : L.Structure B) (j : M ↪ₑ[L] B) (b : B),
        ∀ k : nf.J i, (nf.θ i k).Realize (j ∘ v) (Fin.snoc (j ∘ xs) b) := by
  constructor
  · intro hfin
    classical
    let L1 := L[[M]]
    let L2 := L1[[Unit]]
    let sub : α ⊕ Fin (m + 1) → L2.Term Empty :=
      Sum.elim
        (fun a ↦ Constants.term (Sum.inl (L.con (v a))))
        (Fin.lastCases
          (Constants.term (L1.con ()))
          (fun r ↦ Constants.term (Sum.inl (L.con (xs r)))))
    let sent (k : nf.J i) : L2.Sentence :=
      ((L1.lhomWithConstants Unit).onFormula
        ((L.lhomWithConstants M).onFormula (nf.θ i k).toFormula)).subst sub
    let T : L2.Theory :=
      (L1.lhomWithConstants Unit).onTheory (L.elementaryDiagram M) ∪ Set.range sent
    have hsent_real : ∀ (N : Type (max u v w)) [L.Structure N] [L1.Structure N]
        [(L.lhomWithConstants M).IsExpansionOn N] [L2.Structure N]
        [(L1.lhomWithConstants Unit).IsExpansionOn N] (k : nf.J i),
        N ⊨ sent k ↔
          (nf.θ i k).Realize (fun a ↦ (L.con (v a) : N))
            (Fin.snoc (fun r ↦ (L.con (xs r) : N)) (L1.con () : N)) := by
      intro N _ _ _ _ _ k
      rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
        (L1.lhomWithConstants Unit).realize_onFormula, (L.lhomWithConstants M).realize_onFormula,
        BoundedFormula.realize_toFormula]
      have h1 : (fun a ↦ Term.realize (L := L2) (M := N) default (sub a)) ∘ Sum.inl =
          fun a ↦ (L.con (v a) : N) := by
        ext a
        simp only [Function.comp_apply, sub, Sum.elim_inl]
        let c : L2.Constants := Sum.inl (L.con (v a))
        exact (@Term.realize_constants L2 N _ Empty c default).trans
          (withConstants_funMap_sumInl L1 (M := N) (α := Unit) (f := L.con (v a)) (x := default))
      have h2 : (fun a ↦ Term.realize (L := L2) (M := N) default (sub a)) ∘ Sum.inr =
          Fin.snoc (fun r ↦ (L.con (xs r) : N)) (L1.con () : N) := by
        ext r
        refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
        · simp [sub]
        · simp only [Function.comp_apply, sub, Sum.elim_inr, Fin.lastCases_castSucc,
            Fin.snoc_castSucc]
          let c : L2.Constants := Sum.inl (L.con (xs r₀))
          exact (@Term.realize_constants L2 N _ Empty c default).trans
            (withConstants_funMap_sumInl L1 (M := N) (α := Unit)
              (f := L.con (xs r₀)) (x := default))
      rw [h1, h2]
    have hfsat : T.IsFinitelySatisfiable := by
      intro T₀ hT₀
      let U := T₀.subtype (fun σ ↦ σ ∈ Set.range sent)
      let S : Finset (nf.J i) := U.image (fun x ↦ Classical.choose x.2)
      obtain ⟨b, hb⟩ := BoundedFormula.realize_ex.1 (hfin S.toList)
      rw [BoundedFormula.realize_foldr_inf] at hb
      have _ : Nonempty M := ⟨b⟩
      let _ : (constantsOn Unit).Structure M := constantsOn.structure (fun _ ↦ b)
      have hmod : M ⊨ (T₀ : L2.Theory) := by
        rw [Theory.model_iff]
        intro σ hσ
        rcases hT₀ hσ with hdiag | hrange
        · have hMdiag : M ⊨ (L1.lhomWithConstants Unit).onTheory (L.elementaryDiagram M) :=
            (LHom.onTheory_model _ _).2 inferInstance
          exact hMdiag.realize_of_mem σ hdiag
        · let k : nf.J i := Classical.choose hrange
          have hk_eq : sent k = σ := Classical.choose_spec hrange
          have hk_mem : k ∈ S :=
            Finset.mem_image.2 ⟨⟨σ, hrange⟩, Finset.mem_subtype.2 hσ, rfl⟩
          rw [← hk_eq, hsent_real M k]
          exact hb (nf.θ i k) (List.mem_map.2 ⟨k, Finset.mem_toList.2 hk_mem, rfl⟩)
      exact Theory.Model.isSatisfiable M
    obtain ⟨N₀⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.2 hfsat
    let B : Type (max u v w) := N₀.Carrier
    let _ : L1.Structure B := (L1.lhomWithConstants Unit).reduct B
    let sB : L.Structure B := (L.lhomWithConstants M).reduct B
    have _ : (L1.lhomWithConstants Unit).IsExpansionOn B :=
      (L1.lhomWithConstants Unit).isExpansionOn_reduct B
    have _ : (L.lhomWithConstants M).IsExpansionOn B :=
      (L.lhomWithConstants M).isExpansionOn_reduct B
    have _ : B ⊨ L.elementaryDiagram M :=
      ((L1.lhomWithConstants Unit).onTheory_model (L.elementaryDiagram M)).1
        (N₀.is_model.mono Set.subset_union_left)
    let j : M ↪ₑ[L] B := ElementaryEmbedding.ofModelsElementaryDiagram L M B
    refine ⟨B, sB, j, (L1.con () : B), fun k ↦ ?_⟩
    have hsat : B ⊨ sent k := N₀.is_model.realize_of_mem _ (Or.inr ⟨k, rfl⟩)
    exact (hsent_real B k).1 hsat
  · rintro ⟨B, _, j, b, hb⟩ l
    have hB : (((l.map (nf.θ i)).foldr (· ⊓ ·) ⊤).ex).Realize (j ∘ v) (j ∘ xs) := by
      rw [BoundedFormula.realize_ex]
      refine ⟨b, ?_⟩
      rw [BoundedFormula.realize_foldr_inf]
      intro φ hφ
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hφ
      exact hb k
    exact (j.map_boundedFormula _ v xs).1 hB

/-- Semantic characterization of `ElementaryNF.ex` in terms of elementary extensions. -/
theorem realize_ex (nf : ElementaryNF.{u, v, uα, uι} L α (m + 1))
    (M : Type (max u v w)) [L.Structure M] (v : α → M) (xs : Fin m → M) :
    nf.ex.Realize M v xs ↔
      ∃ (B : Type (max u v w)) (_ : L.Structure B) (j : M ↪ₑ[L] B) (b : B),
        nf.Realize B (j ∘ v) (Fin.snoc (j ∘ xs) b) := by
  simp only [Realize, ex]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨B, sB, j, b, hb⟩ := (realize_ex_fiber_iff nf M v xs i).1 hi
    exact ⟨B, sB, j, b, i, hb⟩
  · rintro ⟨B, sB, j, b, i, hb⟩
    exact ⟨i, (realize_ex_fiber_iff nf M v xs i).2 ⟨B, sB, j, b, hb⟩⟩

end ElementaryNF

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}

/-- Recursive elementary normal form `forceNF ψ` defining weak forcing `WeakForcingInf M ψ v xs`
uniformly across all `L`-structures while preserving the cumulative $\forall_n / \exists_n$
alternation level. -/
def forceNF : ∀ {m : ℕ}, L.BoundedFormulaInf ι α m → ElementaryNF.{u, v, uα, uι} L α m
  | _, .falsum => .ofFormula .falsum
  | _, .equal t₁ t₂ => .ofFormula (.equal t₁ t₂)
  | _, .rel R ts => .ofFormula (.rel R ts)
  | _, .imp φ ψ => (forceNF φ).neg.or (forceNF ψ)
  | _, .all φ => ((forceNF φ).neg.ex).neg
  | _, .iSup φs => .iSup fun a ↦ forceNF (φs a)
  | _, .iInf φs => .iInf fun a ↦ forceNF (φs a)

private theorem weakForcingInf_iff_realize_forceNF_aux :
    ∀ {m : ℕ} (ψ : L.BoundedFormulaInf ι α m)
      (M : Type (max u v w)) [L.Structure M] (v : α → M) (xs : Fin m → M),
      WeakForcingInf M ψ v xs ↔ (forceNF ψ).Realize M v xs
  | _, .falsum, M, _, v, xs => by
    rw [weakForcingInf_falsum, forceNF, ElementaryNF.realize_ofFormula]; rfl
  | _, .equal t₁ t₂, M, _, v, xs => by
    rw [weakForcingInf_equal, forceNF, ElementaryNF.realize_ofFormula]; rfl
  | _, .rel R ts, M, _, v, xs => by
    rw [weakForcingInf_rel, forceNF, ElementaryNF.realize_ofFormula]; rfl
  | _, .imp φ ψ, M, _, v, xs => by
    rw [weakForcingInf_imp, forceNF, ElementaryNF.realize_or, ElementaryNF.realize_neg,
      ← weakForcingInf_iff_realize_forceNF_aux φ M v xs,
      ← weakForcingInf_iff_realize_forceNF_aux ψ M v xs, imp_iff_not_or]
  | _, .all φ, M, _, v, xs => by
    rw [weakForcingInf_all, forceNF, ElementaryNF.realize_neg, ElementaryNF.realize_ex]
    simp_rw [ElementaryNF.realize_neg]
    push Not
    exact forall_congr' fun B ↦ forall_congr' fun _ ↦ forall_congr' fun j ↦ forall_congr' fun b ↦
      weakForcingInf_iff_realize_forceNF_aux φ B (j ∘ v) (Fin.snoc (j ∘ xs) b)
  | _, .iSup φs, M, _, v, xs => by
    rw [weakForcingInf_iSup, forceNF, ElementaryNF.realize_iSup]
    exact exists_congr fun a ↦ weakForcingInf_iff_realize_forceNF_aux (φs a) M v xs
  | _, .iInf φs, M, _, v, xs => by
    rw [weakForcingInf_iInf, forceNF, ElementaryNF.realize_iInf]
    exact forall_congr' fun a ↦ weakForcingInf_iff_realize_forceNF_aux (φs a) M v xs

/-- **Elementary definability of weak forcing**: across every `L`-structure `M` in any universe `w`,
weak forcing `WeakForcingInf M ψ v xs` coincides with satisfaction of the elementary normal form
`forceNF ψ`. -/
theorem weakForcingInf_iff_realize_forceNF {m : ℕ} (ψ : L.BoundedFormulaInf ι α m)
    {M : Type w} [L.Structure M] (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M ψ v xs ↔ (forceNF ψ).Realize M v xs := by
  let _ := L.uliftStructure.{u, v, w, max u v} M
  let e : M ≃[L] ULift.{max u v} M := L.uliftStructureEquiv M
  rw [weakForcingInf_iff_of_elementaryEmbedding e.toElementaryEmbedding ψ v xs,
    weakForcingInf_iff_realize_forceNF_aux ψ (ULift.{max u v} M)
      (e.toElementaryEmbedding ∘ v) (e.toElementaryEmbedding ∘ xs),
    (forceNF ψ).realize_iff_of_elementaryEmbedding e.toElementaryEmbedding v xs]

/-- **Quantifier-alternation preservation of `forceNF`**: whenever `ψ` satisfies `altSigned s n`,
every finitary conjunct of `forceNF ψ` satisfies `finitaryAltSigned s n`. -/
theorem forceNF_allAltSigned {m : ℕ} (ψ : L.BoundedFormulaInf ι α m) :
    ∀ (s : Bool) (n : ℕ), altSigned s n ψ → (forceNF ψ).AllAltSigned s n := by
  induction ψ with
  | falsum => intro s n _; exact ElementaryNF.allAltSigned_ofFormula trivial
  | equal t₁ t₂ => intro s n _; exact ElementaryNF.allAltSigned_ofFormula trivial
  | rel R ts => intro s n _; exact ElementaryNF.allAltSigned_ofFormula trivial
  | imp φ ψ ihφ ihψ =>
    intro s n h
    exact (ihφ (!s) n h.1).neg.or (ihψ s n h.2)
  | all φ ih =>
    intro s n h
    cases n with
    | zero => exact ((altSigned_all_zero s φ).1 h).elim
    | succ n' =>
      cases s with
      | true =>
        have hφ : altSigned true (n' + 1) φ := (altSigned_succ_true_all n' φ).1 h
        have h1 : (forceNF φ).AllAltSigned true (n' + 1) := ih true (n' + 1) hφ
        have h2 : (forceNF φ).neg.AllAltSigned false (n' + 1) :=
          ElementaryNF.AllAltSigned.neg (s := false) h1
        have h3 : (forceNF φ).neg.ex.AllAltSigned false (n' + 1) := h2.ex
        exact ElementaryNF.AllAltSigned.neg (s := true) h3
      | false =>
        cases n' with
        | zero => exact ((altSigned_one_false_all φ).1 h).elim
        | succ k =>
          have hφ : altSigned true (k + 1) φ := (altSigned_add_two_false_all k φ).1 h
          have h1 : (forceNF φ).AllAltSigned true (k + 1) := ih true (k + 1) hφ
          have h2 : (forceNF φ).neg.AllAltSigned false (k + 1) :=
            ElementaryNF.AllAltSigned.neg (s := false) h1
          have h3 : (forceNF φ).neg.ex.AllAltSigned false (k + 1) := h2.ex
          exact (ElementaryNF.AllAltSigned.neg (s := true) h3).not_succ
  | iSup φs ih =>
    intro s n h
    exact ElementaryNF.allAltSigned_iSup fun a ↦ ih a s n (h a)
  | iInf φs ih =>
    intro s n h
    exact ElementaryNF.allAltSigned_iInf fun a ↦ ih a s n (h a)

/-- The infinitary elementary formula `(forceNF ψ).toBoundedFormulaInf` defining weak forcing of
`ψ` preserves the cumulative $\forall_n / \exists_n$ alternation level `altSigned s n`. -/
theorem altSigned_forceNF_toBoundedFormulaInf {m : ℕ} {ψ : L.BoundedFormulaInf ι α m}
    {s : Bool} {n : ℕ} (h : altSigned s n ψ) :
    altSigned s n (forceNF ψ).toBoundedFormulaInf :=
  fun a b ↦ (finitaryAltSigned_iff_altSigned_toInf s n _).1
    ((forceNF_allAltSigned ψ s n h).squareFormula a b)

/-- **Elementary definability of weak forcing in `BoundedFormulaInf` form**: for every
`ψ : L.BoundedFormulaInf ι α m`, there exist `κ : Type uι` and a family
`θ : κ → κ → L.BoundedFormula α m` whose elementary formula `⋁_i ⋀_j θ_{i,j}` defines
`WeakForcingInf` uniformly across all structures in `Type w` and preserves every
$\forall_n / \exists_n$ alternation bound satisfied by `ψ`. -/
theorem exists_elementary_force_formula {m : ℕ} (ψ : L.BoundedFormulaInf ι α m) :
    ∃ (κ : Type uι) (θ : κ → κ → L.BoundedFormula α m),
      (∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin m → M),
        WeakForcingInf M ψ v xs ↔
          (BoundedFormulaInf.iSup fun i : κ ↦
            BoundedFormulaInf.iInf fun j : κ ↦ (θ i j).toInf).Realize v xs) ∧
      (∀ (s : Bool) (n : ℕ), altSigned s n ψ → ∀ i j, finitaryAltSigned s n (θ i j)) :=
  ⟨(forceNF ψ).SquareIdx, (forceNF ψ).squareFormula,
    fun _ _ v xs ↦ (weakForcingInf_iff_realize_forceNF ψ v xs).trans
      ((forceNF ψ).realize_toBoundedFormulaInf_iff v xs).symm,
    fun s n h i j ↦ (forceNF_allAltSigned ψ s n h).squareFormula i j⟩

end ElementaryDefinability

/-! ### 3. Preservation of Weak Forcing Under n-Elementary Extensions -/

section NElementaryTransfer

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}

/-- Upward preservation of weak forcing for infinitary $\exists_{n+1}$ formulas along
`n`-elementary embeddings across arbitrary carrier universes. -/
theorem weakForcingInf_of_isNElementary {n m : ℕ} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] {f : A ↪[L] B} (hf : IsNElementary n f)
    {ψ : L.BoundedFormulaInf ι α m} (hψ : IsInfExists (n + 1) ψ)
    {v : α → A} {xs : Fin m → A} (hA : WeakForcingInf A ψ v xs) :
    WeakForcingInf B ψ (f ∘ v) (f ∘ xs) := by
  rw [weakForcingInf_iff_realize_forceNF] at hA ⊢
  obtain ⟨i, hi⟩ := hA
  have hall := forceNF_allAltSigned ψ false (n + 1) hψ
  exact ⟨i, fun j ↦ IsFinitaryExists.realize_of_isNElementary (hall i j) hf v xs (hi j)⟩

/-- Downward preservation of weak forcing for infinitary $\forall_{n+1}$ formulas along
`n`-elementary embeddings across arbitrary carrier universes. -/
theorem weakForcingInf_of_isNElementary_forall {n m : ℕ} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] {f : A ↪[L] B} (hf : IsNElementary n f)
    {ψ : L.BoundedFormulaInf ι α m} (hψ : IsInfForall (n + 1) ψ)
    {v : α → A} {xs : Fin m → A} (hB : WeakForcingInf B ψ (f ∘ v) (f ∘ xs)) :
    WeakForcingInf A ψ v xs := by
  by_contra hA
  have hnotA : WeakForcingInf A ψ.not v xs := (weakForcingInf_not ψ v xs).2 hA
  have hnotB := weakForcingInf_of_isNElementary hf (by simpa using hψ) hnotA
  exact (weakForcingInf_not ψ (f ∘ v) (f ∘ xs)).1 hnotB hB

/-- Quantifier-free infinitary formulas have their weak forcing preserved and reflected by every
`L`-embedding. -/
theorem weakForcingInf_iff_of_isNElementary_zero {m : ℕ} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (f : A ↪[L] B)
    {ψ : L.BoundedFormulaInf ι α m} (hψ : IsInfQF ψ) (v : α → A) (xs : Fin m → A) :
    WeakForcingInf A ψ v xs ↔ WeakForcingInf B ψ (f ∘ v) (f ∘ xs) := by
  rw [weakForcingInf_iff_realize_forceNF, weakForcingInf_iff_realize_forceNF]
  have hall := forceNF_allAltSigned ψ false 0 ((altSigned_zero_iff_isQF false ψ).2 hψ)
  refine exists_congr fun i ↦ forall_congr' fun j ↦ ?_
  have hqf : ((forceNF ψ).θ i j).IsQF := (finitaryAltSigned_zero_iff_isQF false _).1 (hall i j)
  exact (hqf.realize_embedding f (v := v) (xs := xs)).symm

end NElementaryTransfer

/-! ### 4. Tree Encoding and Boldface Σ¹₁-Hardness of Weak Forcing -/

section TreeEncodingAndHardness

open TauCeti TauCeti.RelationalConfiguration TopologicalSpace Filter

/-- Relation symbols of the tree-encoding language: unary predicates `R_{i, j}` indexed by
`ℕ × ℕ`, and no relation symbols of other arities. -/
@[expose]
def TreeRel : ℕ → Type
  | 1 => ℕ × ℕ
  | _ => Empty

instance instCountableTreeRel : ∀ n : ℕ, Countable (TreeRel n)
  | 1 => inferInstanceAs (Countable (ℕ × ℕ))
  | 0 => inferInstanceAs (Countable Empty)
  | _ + 2 => inferInstanceAs (Countable Empty)

/-- Countable purely relational language consisting of unary predicates `R_{i, j}` (`i, j : ℕ`). -/
abbrev treeLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := TreeRel

/-- Constructor for the unary relation symbol `R_{i, j} : treeLang.Relations 1`. -/
@[expose]
def treeRel (i j : ℕ) : treeLang.Relations 1 := (i, j)

/-- The $\mathcal{L}_{\omega_1,\omega}$ sentence
$\exists x \bigwedge_{i \in \mathbb{N}} \bigvee_{j \in \mathbb{N}} R_{i, j}(x)$. -/
@[expose]
def treeSentence : treeLang.Sentenceω :=
  (BoundedFormulaInf.iInf fun i : ℕ ↦
    BoundedFormulaInf.iSup fun j : ℕ ↦
      BoundedFormulaInf.rel (L := treeLang) (ι := ℕ) (α := Empty) (l := 1)
        (R := treeRel i j) ![Term.var (Sum.inr (0 : Fin 1))]).ex

/-- Definitional unfolding of `treeSentence`. -/
theorem treeSentence_def :
    treeSentence =
      (BoundedFormulaInf.iInf fun i : ℕ ↦
        BoundedFormulaInf.iSup fun j : ℕ ↦
          BoundedFormulaInf.rel (L := treeLang) (ι := ℕ) (α := Empty) (l := 1)
            (R := treeRel i j) ![Term.var (Sum.inr (0 : Fin 1))]).ex :=
  rfl

/-- A set `T` of finite sequences of natural numbers is a tree when it is downward-closed under
prefixes. -/
@[expose]
def IsNatTree (T : Set (List ℕ)) : Prop :=
  ∀ σ τ : List ℕ, σ <+: τ → τ ∈ T → σ ∈ T

/-- Definitional unfolding of `IsNatTree`. -/
theorem isNatTree_def (T : Set (List ℕ)) :
    IsNatTree T ↔ ∀ σ τ : List ℕ, σ <+: τ → τ ∈ T → σ ∈ T :=
  Iff.rfl

/-- A set `T` of finite sequences of natural numbers has an infinite path when some `f : ℕ → ℕ`
has every finite prefix `List.ofFn (fun i : Fin n ↦ f i)` in `T`. -/
@[expose]
def HasPath (T : Set (List ℕ)) : Prop :=
  ∃ f : ℕ → ℕ, ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ f i) ∈ T

/-- Definitional unfolding of `HasPath`. -/
theorem hasPath_def (T : Set (List ℕ)) :
    HasPath T ↔ ∃ f : ℕ → ℕ, ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ f i) ∈ T :=
  Iff.rfl

/-- Canonical bijection between `ℕ` and `List ℕ` used to enumerate tree nodes on the carrier `ℕ`. -/
def natEquivList : ℕ ≃ List ℕ :=
  (Denumerable.eqv (List ℕ)).symm

/-- Countable `treeLang`-structure on `ℕ` encoding a Boolean indicator `T : List ℕ → Bool`:
element `a : ℕ` represents `σ = natEquivList a` and satisfies `R_{i, j}(a)` iff `T σ = true` and
`σ[i] = j`. -/
@[instance_reducible]
def treeStruct (T : List ℕ → Bool) : treeLang.Structure ℕ where
  funMap f := f.elim
  RelMap {n} R x :=
    match n, R, x with
    | 1, R, x =>
      let p : ℕ × ℕ := R
      let σ := natEquivList (x 0)
      T σ = true ∧ ∃ h : p.1 < σ.length, σ[p.1]'h = p.2
    | 0, R, _ => R.elim
    | _ + 2, R, _ => R.elim

/-- Continuous encoding of a Boolean indicator `T : List ℕ → Bool` into a countable
`treeLang`-structure on `ℕ`: element `a : ℕ` represents `σ = natEquivList a` and satisfies
`R_{i, j}(a)` iff `T σ = true` and `σ[i] = j`. -/
noncomputable def treeConfig (T : List ℕ → Bool) : RelationalConfiguration treeLang ℕ :=
  @RelationalConfiguration.ofStructure treeLang ℕ (treeStruct T)

@[simp]
theorem treeConfig_eval (T : List ℕ → Bool) (i j : ℕ) (x : Fin 1 → ℕ) :
    (treeConfig T).eval (atom (L := treeLang) (n := 1) (treeRel i j) x) =
      (T (natEquivList (x 0)) &&
        decide (∃ h : i < (natEquivList (x 0)).length, (natEquivList (x 0))[i]'h = j)) := by
  let _ : treeLang.Structure ℕ := treeStruct T
  rw [treeConfig, eval_ofStructure]
  exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq, Bool.and_eq_true]; rfl)

/-- The tree-encoding map `treeConfig : (List ℕ → Bool) → RelationalConfiguration treeLang ℕ` is
continuous. -/
theorem continuous_treeConfig : Continuous treeConfig := by
  rw [RelationalConfiguration.continuous_iff]
  intro a
  induction a using Atom.induction_atom with
  | @h n R x =>
    match n, R, x with
    | 0, R, _ => exact R.elim
    | 1, R, x =>
      rcases (R : ℕ × ℕ) with ⟨i, j⟩
      have hfun : (fun T : List ℕ → Bool ↦
            (treeConfig T).eval (atom (L := treeLang) (n := 1) (treeRel i j) x)) =
          fun T : List ℕ → Bool ↦
            T (natEquivList (x 0)) &&
              decide (∃ h : i < (natEquivList (x 0)).length, (natEquivList (x 0))[i]'h = j) :=
        funext fun T ↦ treeConfig_eval T i j x
      change Continuous (fun T : List ℕ → Bool ↦
        (treeConfig T).eval (atom (L := treeLang) (n := 1) (treeRel i j) x))
      rw [hfun]
      let c : Bool :=
        decide (∃ h : i < (natEquivList (x 0)).length, (natEquivList (x 0))[i]'h = j)
      have hbool : Continuous fun b : Bool ↦ b && c := continuous_of_discreteTopology
      exact hbool.comp (continuous_apply (natEquivList (x 0)))
    | _ + 2, R, _ => exact R.elim

/-- Total oracle encoding a Boolean tree indicator `T : List ℕ → Bool` via `natEquivList`. -/
@[expose]
def treeOracle (T : List ℕ → Bool) : ℕ →. ℕ :=
  fun x ↦ Part.some (if T (natEquivList x) then 1 else 0)

/-- Evaluation equation for `treeOracle`. -/
@[simp, grind =]
theorem treeOracle_apply (T : List ℕ → Bool) (x : ℕ) :
    treeOracle T x = Part.some (if T (natEquivList x) then 1 else 0) :=
  rfl

private def treeIndexCheck (n : ℕ) : ℕ :=
  if (natEquivList n.unpair.2)[n.unpair.1.unpair.1]? = some n.unpair.1.unpair.2 then 1 else 0

private theorem primrec_treeIndexCheck : Primrec treeIndexCheck := by
  have hnat : Primrec (natEquivList : ℕ → List ℕ) :=
    (Primrec.ofNat (List ℕ)).of_eq fun _ ↦ rfl
  have hi : Primrec fun n : ℕ ↦ n.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hj : Primrec fun n : ℕ ↦ n.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hx : Primrec fun n : ℕ ↦ n.unpair.2 :=
    Primrec.snd.comp Primrec.unpair
  have hget : Primrec fun n : ℕ ↦ (natEquivList n.unpair.2)[n.unpair.1.unpair.1]? :=
    Primrec.list_getElem?.comp (hnat.comp hx) hi
  have hsome : Primrec fun n : ℕ ↦ some n.unpair.1.unpair.2 :=
    Primrec.option_some.comp hj
  have hpred : PrimrecPred fun n : ℕ ↦
      (natEquivList n.unpair.2)[n.unpair.1.unpair.1]? = some n.unpair.1.unpair.2 :=
    PrimrecRel.comp Primrec.eq hget hsome
  exact Primrec.ite hpred (Primrec.const 1) (Primrec.const 0)

/-- **Uniform oracle computability of `treeConfig`**: a single fixed single-oracle program
`c : TauCeti.Oracle.Single.Code` computes `(treeConfig T).eval (atom (treeRel i j) ![x])`
uniformly across all Boolean tree indicators `T : List ℕ → Bool` relative to `treeOracle T`. -/
theorem exists_code_treeConfig_uniform :
    ∃ c : TauCeti.Oracle.Single.Code, ∀ (T : List ℕ → Bool) (i j x : ℕ),
      c.eval (treeOracle T) (Nat.pair (Nat.pair i j) x) =
        Part.some (if (treeConfig T).eval
          (atom (L := treeLang) (n := 1) (treeRel i j) ![x]) then 1 else 0) := by
  have hidx_partrec : Nat.Partrec (fun n ↦ Part.some (treeIndexCheck n)) :=
    Nat.Partrec.of_primrec (Primrec.nat_iff.1 primrec_treeIndexCheck)
  obtain ⟨cIdx, hcIdx⟩ := TauCeti.Oracle.Single.Code.exists_forall_eval_eq_of_partrec hidx_partrec
  have hmul_prim : Primrec fun p : ℕ ↦ p.unpair.1 * p.unpair.2 :=
    Primrec.nat_mul.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  have hmul_partrec : Nat.Partrec (fun p : ℕ ↦ Part.some (p.unpair.1 * p.unpair.2)) :=
    Nat.Partrec.of_primrec (Primrec.nat_iff.1 hmul_prim)
  obtain ⟨cMul, hcMul⟩ := TauCeti.Oracle.Single.Code.exists_forall_eval_eq_of_partrec hmul_partrec
  refine ⟨.comp cMul (.pair (.comp .oracle .right) cIdx), fun T i j x ↦ ?_⟩
  have h1 : TauCeti.Oracle.Single.Code.eval (treeOracle T) (.comp .oracle .right)
      (Nat.pair (Nat.pair i j) x) =
      Part.some (if T (natEquivList x) then 1 else 0) := by
    rw [TauCeti.Oracle.Single.Code.eval_comp, TauCeti.Oracle.Single.Code.eval_right,
      Nat.unpair_pair, TauCeti.Oracle.Single.Code.eval_oracle]
    change (Part.some x).bind (fun y ↦ treeOracle T y) = _
    rw [Part.bind_some, treeOracle_apply]
  have h2 : TauCeti.Oracle.Single.Code.eval (treeOracle T) cIdx
      (Nat.pair (Nat.pair i j) x) =
      Part.some (if (natEquivList x)[i]? = some j then 1 else 0) := by
    have hx := congr_fun (hcIdx (treeOracle T)) (Nat.pair (Nat.pair i j) x)
    simpa [treeIndexCheck] using hx
  have h3 : TauCeti.Oracle.Single.Code.eval (treeOracle T)
      (.pair (.comp .oracle .right) cIdx) (Nat.pair (Nat.pair i j) x) =
      Part.some (Nat.pair (if T (natEquivList x) then 1 else 0)
        (if (natEquivList x)[i]? = some j then 1 else 0)) := by
    rw [TauCeti.Oracle.Single.Code.eval_pair, h1, h2]
    simp [Seq.seq]
  rw [TauCeti.Oracle.Single.Code.eval_comp, h3]
  change (Part.some _).bind (fun y ↦ TauCeti.Oracle.Single.Code.eval (treeOracle T) cMul y) = _
  rw [Part.bind_some]
  have h4 := congr_fun (hcMul (treeOracle T))
    (Nat.pair (if T (natEquivList x) then 1 else 0)
      (if (natEquivList x)[i]? = some j then 1 else 0))
  rw [h4, Nat.unpair_pair]
  dsimp only
  rw [treeConfig_eval]
  simp only [Matrix.cons_val_zero, ← List.getElem?_eq_some_iff]
  cases T (natEquivList x) <;> by_cases hmem : (natEquivList x)[i]? = some j <;> simp [hmem]

private inductive PathTypeFormula (f : ℕ → ℕ) : treeLang.Formula (Fin 0 ⊕ Unit) → Prop
  | top : PathTypeFormula f ⊤
  | atom (i : ℕ) :
      PathTypeFormula f
        (BoundedFormula.rel (L := treeLang) (l := 1) (R := treeRel i (f i))
          ![Term.var (Sum.inl (Sum.inr ()))])
  | inf {φ ψ} : PathTypeFormula f φ → PathTypeFormula f ψ → PathTypeFormula f (φ ⊓ ψ)

private theorem pathTypeFormula_bounded (f : ℕ → ℕ) {φ : treeLang.Formula (Fin 0 ⊕ Unit)}
    (hφ : PathTypeFormula f φ) :
    ∃ N : ℕ, ∀ (T : List ℕ → Bool) (σ : List ℕ),
      T σ = true → ∀ (hlen : N ≤ σ.length),
      (∀ i (hi : i < N), σ[i]'(hi.trans_le hlen) = f i) →
      @Formula.Realize treeLang ℕ (treeConfig T).toStructure _ φ
        (Sum.elim Fin.elim0 fun _ ↦ natEquivList.symm σ) := by
  induction hφ with
  | top =>
    exact ⟨0, fun _ _ _ _ _ ↦ by simp⟩
  | atom i =>
    refine ⟨i + 1, fun T σ hT hlen hpre ↦ ?_⟩
    let _ : treeLang.Structure ℕ := (treeConfig T).toStructure
    change Structure.RelMap (L := treeLang) (n := 1) (treeRel i (f i)) _
    rw [show (fun r : Fin 1 ↦ _) = ![natEquivList.symm σ] from by
      ext r; rw [Subsingleton.elim r 0]; rfl, toStructure_relMap, treeConfig_eval]
    simp only [Matrix.cons_val_zero, natEquivList.apply_symm_apply, hT, Bool.true_and,
      decide_eq_true_eq]
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hlen, hpre i (Nat.lt_succ_self i)⟩
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨N₁, h₁⟩ := ih₁
    obtain ⟨N₂, h₂⟩ := ih₂
    refine ⟨max N₁ N₂, fun T σ hT hlen hpre ↦ ?_⟩
    let _ : treeLang.Structure ℕ := (treeConfig T).toStructure
    rw [Formula.realize_inf]
    exact ⟨h₁ T σ hT (le_trans (le_max_left _ _) hlen)
        (fun i hi ↦ hpre i (lt_of_lt_of_le hi (le_max_left _ _))),
      h₂ T σ hT (le_trans (le_max_right _ _) hlen)
        (fun i hi ↦ hpre i (lt_of_lt_of_le hi (le_max_right _ _)))⟩

/-- **Tree encoding characterization of weak forcing**: for any Boolean tree indicator
`T : List ℕ → Bool`, the structure `(treeConfig T).toStructure` weakly forces `treeSentence` if and
only if the tree `{ σ | T σ = true }` has an infinite path. -/
theorem weakForcingInf_treeConfig_iff_hasPath {T : List ℕ → Bool}
    (hT : IsNatTree { σ : List ℕ | T σ = true }) :
    @WeakForcingInf treeLang ℕ Empty _ (treeConfig T).toStructure 0
        treeSentence Empty.elim Fin.elim0 ↔
      HasPath { σ : List ℕ | T σ = true } := by
  let _ : treeLang.Structure ℕ := (treeConfig T).toStructure
  constructor
  · intro hwf
    rw [treeSentence_def, weakForcingInf_ex] at hwf
    obtain ⟨B, _, j, b, hb⟩ := hwf
    rw [weakForcingInf_iInf] at hb
    have hrel : ∀ i : ℕ, ∃ k : ℕ,
        Structure.RelMap (L := treeLang) (n := 1) (treeRel i k) ![b] := by
      intro i
      obtain ⟨k, hk⟩ := (weakForcingInf_iSup _ _ _).1 (hb i)
      rw [weakForcingInf_rel] at hk
      refine ⟨k, ?_⟩
      rwa [vec1_eq_def (fun r : Fin 1 ↦ _)] at hk
    choose f hf using hrel
    refine ⟨f, fun n ↦ ?_⟩
    let φn : treeLang.Sentence :=
      (((List.finRange (n + 1)).map fun r : Fin (n + 1) ↦
          BoundedFormula.rel (L := treeLang) (l := 1) (R := treeRel r.val (f r.val))
            ![Term.var (Sum.inr (0 : Fin 1))]).foldr (· ⊓ ·) ⊤).ex
    have hBφ : B ⊨ φn := by
      rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
      refine ⟨b, ?_⟩
      rw [BoundedFormula.realize_foldr_inf]
      intro ψ hψ
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hψ
      change Structure.RelMap (L := treeLang) (n := 1) (treeRel r.val (f r.val)) _
      rw [vec1_eq_def (fun l : Fin 1 ↦ _)]
      exact hf r.val
    have hNφ : ℕ ⊨ φn := (j.map_sentence φn).2 hBφ
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex] at hNφ
    obtain ⟨a, ha⟩ := hNφ
    rw [BoundedFormula.realize_foldr_inf] at ha
    let σ : List ℕ := natEquivList a
    have hstep : ∀ r : Fin (n + 1),
        T σ = true ∧ ∃ h : r.val < σ.length, σ[r.val]'h = f r.val := by
      intro r
      have hr := ha _ (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩)
      change Structure.RelMap (L := treeLang) (n := 1) (treeRel r.val (f r.val)) _ at hr
      rw [show (fun l : Fin 1 ↦ _) = ![a] from by
        ext l; rw [Subsingleton.elim l 0]; simp [Fin.snoc],
        toStructure_relMap, treeConfig_eval] at hr
      simp only [Matrix.cons_val_zero, Bool.and_eq_true] at hr
      exact ⟨hr.1, of_decide_eq_true hr.2⟩
    have hσT : σ ∈ { τ : List ℕ | T τ = true } := (hstep ⟨0, Nat.zero_lt_succ n⟩).1
    have hlen : n ≤ σ.length := by
      obtain ⟨hlast, _⟩ := (hstep ⟨n, Nat.lt_succ_self n⟩).2
      exact Nat.le_of_lt hlast
    have hpre : List.ofFn (fun i : Fin n ↦ f i) = σ.take n := by
      refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
      have hi : i < n := by simpa using hi₁
      obtain ⟨hσi, hval⟩ := (hstep ⟨i, Nat.lt_succ_of_lt hi⟩).2
      simp [List.getElem_take, hval]
    exact hT _ σ (hpre ▸ List.take_prefix n σ) hσT
  · rintro ⟨f, hf⟩
    let p : Set (treeLang.Formula (Fin 0 ⊕ Unit)) := { φ | PathTypeFormula f φ }
    have hp : treeLang.IsDirectedOneType (M := ℕ) Fin.elim0 p := by
      refine ⟨.top, fun _ h₁ _ h₂ ↦ .inf h₁ h₂, fun φ hφ ↦ ?_⟩
      obtain ⟨N, hN⟩ := pathTypeFormula_bounded f hφ
      let σ : List ℕ := List.ofFn (fun i : Fin N ↦ f i)
      refine ⟨natEquivList.symm σ, hN T σ (hf N) (by simp [σ]) fun i hi ↦ by simp [σ]⟩
    obtain ⟨b, hb⟩ := treeLang.exists_realize_oneStepExtension_fin ℕ Fin.elim0 p hp
    rw [treeSentence_def]
    refine WeakForcingInf.ex_of_exists (treeLang.oneStepEmbedding ℕ) b ?_
    rw [weakForcingInf_iInf]
    intro i
    rw [weakForcingInf_iSup]
    refine ⟨f i, ?_⟩
    rw [weakForcingInf_rel]
    have hbi := hb _ (PathTypeFormula.atom i)
    rw [Subsingleton.elim (⇑(treeLang.oneStepEmbedding ℕ) ∘ Fin.elim0) Fin.elim0] at hbi
    change Structure.RelMap (L := treeLang) (n := 1) (treeRel i (f i)) _ at hbi ⊢
    rw [vec1_eq_def (fun r : Fin 1 ↦ _)] at hbi ⊢
    exact hbi

/-- **Countable uniformly computable tree encoding for weak forcing**: `treeLang` has a countable
signature, `treeConfig` is continuous and uniformly oracle-computable in `T` via `treeOracle T`,
and for every tree `T : List ℕ → Bool`, `(treeConfig T).toStructure` weakly forces `treeSentence`
if and only if `{ σ | T σ = true }` has an infinite path. -/
theorem exists_countable_uniform_treeWeakForcing :
    Countable treeLang.Symbols ∧
      (∃ c : TauCeti.Oracle.Single.Code, ∀ (T : List ℕ → Bool) (i j x : ℕ),
        c.eval (treeOracle T) (Nat.pair (Nat.pair i j) x) =
          Part.some (if (treeConfig T).eval
            (atom (L := treeLang) (n := 1) (treeRel i j) ![x]) then 1 else 0)) ∧
      Continuous treeConfig ∧
      ∀ T : List ℕ → Bool, IsNatTree { σ : List ℕ | T σ = true } →
        (@WeakForcingInf treeLang ℕ Empty _ (treeConfig T).toStructure 0
            treeSentence Empty.elim Fin.elim0 ↔
          HasPath { σ : List ℕ | T σ = true }) :=
  ⟨inferInstance, exists_code_treeConfig_uniform, continuous_treeConfig,
    fun _ hT ↦ weakForcingInf_treeConfig_iff_hasPath hT⟩

/-- Set-based tree encoding into `RelationalConfiguration treeLang ℕ`. -/
noncomputable def treeConfigSet (T : Set (List ℕ)) : RelationalConfiguration treeLang ℕ := by
  classical exact treeConfig (fun σ ↦ decide (σ ∈ T))

/-- Tree encoding characterization for an arbitrary set-theoretic tree `T : Set (List ℕ)`. -/
theorem weakForcingInf_treeConfigSet_iff_hasPath {T : Set (List ℕ)} (hT : IsNatTree T) :
    @WeakForcingInf treeLang ℕ Empty _ (treeConfigSet T).toStructure 0
        treeSentence Empty.elim Fin.elim0 ↔ HasPath T := by
  classical
  have hset : { σ : List ℕ | decide (σ ∈ T) = true } = T := by ext σ; simp
  have hT' : IsNatTree { σ : List ℕ | decide (σ ∈ T) = true } := by rwa [hset]
  have h := weakForcingInf_treeConfig_iff_hasPath (T := fun σ ↦ decide (σ ∈ T)) hT'
  rwa [hset] at h

/-- The set of countable `treeLang`-structures on `ℕ` weakly forcing `treeSentence`. -/
@[expose]
def treeWeakForcingSet : Set (RelationalConfiguration treeLang ℕ) :=
  { c | @WeakForcingInf treeLang ℕ Empty _ c.toStructure 0 treeSentence Empty.elim Fin.elim0 }

/-- Membership characterization for `treeWeakForcingSet`. -/
@[simp, grind =]
theorem mem_treeWeakForcingSet {c : RelationalConfiguration treeLang ℕ} :
    c ∈ treeWeakForcingSet ↔
      @WeakForcingInf treeLang ℕ Empty _ c.toStructure 0 treeSentence Empty.elim Fin.elim0 :=
  Iff.rfl

/-- **$\boldsymbol{\Sigma}^1_1$-hardness of weak forcing**: every $\boldsymbol{\Sigma}^1_1$ subset
of Baire space $\mathbb{N} \to \mathbb{N}$ continuously reduces to `treeWeakForcingSet`. -/
theorem isProjectiveSigma1Hard_treeWeakForcingSet :
    ∀ A : Set (ℕ → ℕ), Descriptive.IsProjectiveSigma 1 A →
      ∃ g : (ℕ → ℕ) → RelationalConfiguration treeLang ℕ,
        Continuous g ∧ ∀ x : ℕ → ℕ, x ∈ A ↔ g x ∈ treeWeakForcingSet := by
  classical
  intro A hA
  obtain ⟨F, hF, hAeq⟩ := Descriptive.isProjectiveSigma_one_iff_setOf_exists.1 hA
  let T : (ℕ → ℕ) → List ℕ → Bool := fun x σ ↦
    decide (∃ (y α : ℕ → ℕ), (∀ i : Fin σ.length, y i = x i ∧ α i = σ[i]) ∧ (y, α) ∈ F)
  have hT_cont : Continuous T := by
    refine continuous_pi fun σ ↦ ?_
    let H : (Fin σ.length → ℕ) → Bool := fun u ↦
      decide (∃ (y α : ℕ → ℕ), (∀ i : Fin σ.length, y i = u i ∧ α i = σ[i]) ∧ (y, α) ∈ F)
    have hH : Continuous H := continuous_of_discreteTopology
    have hpref : Continuous (fun x : ℕ → ℕ ↦ fun i : Fin σ.length ↦ x i.val) :=
      continuous_pi fun i ↦ continuous_apply i.val
    exact hH.comp hpref
  have hT_tree : ∀ x : ℕ → ℕ, IsNatTree { σ : List ℕ | T x σ = true } := by
    intro x σ τ hpre hτ
    simp only [T, Set.mem_ofPred_eq, decide_eq_true_eq] at hτ ⊢
    obtain ⟨y, α, hagree, hmem⟩ := hτ
    refine ⟨y, α, fun i ↦ ?_, hmem⟩
    have hi : i.val < τ.length := Nat.lt_of_lt_of_le i.2 hpre.length_le
    obtain ⟨hy, hα⟩ := hagree ⟨i.val, hi⟩
    exact ⟨hy, hα.trans (hpre.getElem i.2).symm⟩
  refine ⟨treeConfig ∘ T, continuous_treeConfig.comp hT_cont, fun x ↦ ?_⟩
  rw [Function.comp_apply, mem_treeWeakForcingSet,
    weakForcingInf_treeConfig_iff_hasPath (hT_tree x), hAeq]
  simp only [Set.mem_ofPred_eq, hasPath_def]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨α, fun n ↦ ?_⟩
    simp only [T, decide_eq_true_eq]
    refine ⟨x, α, fun i ↦ ⟨rfl, ?_⟩, hα⟩
    simp
  · rintro ⟨α, hα⟩
    have hfor : ∀ n : ℕ, ∃ y β : ℕ → ℕ,
        (∀ i : Fin n, y i = x i ∧ β i = α i) ∧ (y, β) ∈ F := fun n ↦ by
      have hn : T x (List.ofFn (fun i : Fin n ↦ α i)) = true := hα n
      simp only [T, decide_eq_true_eq] at hn
      obtain ⟨y, β, hag, hmem⟩ := hn
      refine ⟨y, β, fun i ↦ ?_, hmem⟩
      have hi : i.val < (List.ofFn (fun k : Fin n ↦ α k)).length := by simp
      obtain ⟨hy, hβ⟩ := hag ⟨i.val, hi⟩
      exact ⟨hy, by simpa using hβ⟩
    choose y β hag hFmem using hfor
    have htend : Tendsto (fun n ↦ (y n, β n)) atTop (nhds (x, α)) := by
      rw [nhds_prod_eq, tendsto_prod_iff']
      refine ⟨tendsto_pi_nhds.2 fun i ↦ ?_, tendsto_pi_nhds.2 fun i ↦ ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (i + 1)] with n hn
        exact (hag n ⟨i, hn⟩).1.symm
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (i + 1)] with n hn
        exact (hag n ⟨i, hn⟩).2.symm
    exact ⟨α, hF.mem_of_tendsto htend (Eventually.of_forall hFmem)⟩

/-- `treeWeakForcingSet` is not Borel (not measurable) in the Polish space
`RelationalConfiguration treeLang ℕ`. -/
theorem not_measurableSet_treeWeakForcingSet : ¬ MeasurableSet treeWeakForcingSet := by
  intro hmeas
  have hpi : Descriptive.IsProjectivePi 1 treeWeakForcingSet :=
    Descriptive.isProjectiveSigma_one_iff_analyticSet.2 hmeas.compl.analyticSet
  obtain ⟨g, hg_cont, hg_iff⟩ := isProjectiveSigma1Hard_treeWeakForcingSet
    (Descriptive.diagonalProjectivePi 1)ᶜ
    (Descriptive.isProjectiveSigma_compl_diagonalProjectivePi 1)
  have hpre : g ⁻¹' treeWeakForcingSet = (Descriptive.diagonalProjectivePi 1)ᶜ := by
    ext x; exact (hg_iff x).symm
  exact Descriptive.not_isProjectivePi_compl_diagonalProjectivePi 1
    (hpre ▸ hpi.preimage hg_cont)

/-- No $\mathcal{L}_{\omega_1,\omega}$ sentence defines weak forcing of `treeSentence` on countable
`treeLang`-structures. -/
theorem not_exists_sentenceω_equiv_weakForcing_treeSentence :
    ¬ ∃ θ : treeLang.Sentenceω, ∀ c : RelationalConfiguration treeLang ℕ,
      c ∈ treeWeakForcingSet ↔ @SentenceInf.Realize treeLang ℕ θ ℕ c.toStructure := by
  rintro ⟨θ, hθ⟩
  have heq : treeWeakForcingSet = modelsOf (V := ℕ) θ := by
    ext c; rw [mem_modelsOf]; exact hθ c
  exact not_measurableSet_treeWeakForcingSet (heq ▸ measurableSet_modelsOf (V := ℕ) θ)

/-- No $\mathcal{L}_{\omega_1,\omega}$ sentence is equivalent to weak forcing of `treeSentence`
across all `treeLang`-structures in `Type`. -/
theorem not_exists_sentenceω_equiv_weakForcing_all_structures :
    ¬ ∃ θ : treeLang.Sentenceω, ∀ (M : Type) [treeLang.Structure M],
      WeakForcingInf M treeSentence Empty.elim Fin.elim0 ↔ SentenceInf.Realize θ M := by
  rintro ⟨θ, hθ⟩
  exact not_exists_sentenceω_equiv_weakForcing_treeSentence
    ⟨θ, fun c ↦ @hθ ℕ c.toStructure⟩

end TreeEncodingAndHardness

end Papers.arxiv_2209_05615
