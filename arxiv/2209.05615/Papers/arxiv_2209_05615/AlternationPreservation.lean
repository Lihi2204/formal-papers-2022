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

public import Mathlib.ModelTheory.Equivalence
public import Papers.arxiv_2209_05615.AlternationHierarchy

import PaperLib.ModelTheory.MultiSorted.SandwichStep
import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Substructure
import PaperLib.ModelTheory.Semantics.Diagram.LosTarski
import Mathlib.ModelTheory.Satisfiability

/-!
# Keisler's ∃ₙ Preservation Theorem and n-Elementary Amalgamation Lemmas

This module proves Keisler's $\exists_n$-preservation theorem over a first-order theory $T$
(for every $n \ge 1$, a finitary formula is preserved upwards along $(n-1)$-elementary embeddings
between models of $T$ if and only if it is equivalent modulo $T$ to a finitary $\exists_n$ formula)
and the two $n$-elementary amalgamation lemmas used in the semantic analysis of weak forcing
(Lemmas  and ).

Both results are established via canonical Morleyization by the finitary $\exists_n$ / $\forall_n$
hierarchy: `n`-elementary embeddings between `L`-structures correspond literally to ordinary
embeddings between their Morleyized expansions, allowing us to apply the Łoś–Tarski theorem and the
multi-sorted elementary sandwich step directly.

## Main declarations

- `Papers.arxiv_2209_05615.finitaryAltFragment`: the set of finitary $\exists_n$ and $\forall_n$
  bounded formulas embedded into `L.BoundedFormulaω Empty m`.
- `Papers.arxiv_2209_05615.exists_morleyEmbedding_iff_isNElementary`: an embedding
  `f : M ↪[L] N` is `n`-elementary if and only if it lifts to an embedding of the Morleyized
  expansions by `finitaryAltFragment L n`.
- `Papers.arxiv_2209_05615.exists_isFinitaryExists_iff_preserved_of_isNElementary`: Keisler's
  $\exists_{n+1}$-preservation theorem over a first-order theory $T$ (and its dual
  `exists_isFinitaryForall_iff_preserved_of_isNElementary`).
- `Papers.arxiv_2209_05615.exists_amalgamation_one`: Lemma  —
  given `A ⪯ₙ B` and `A ⪯ A'`, there exists `B' ⪰ B` with `A' ⪯ₙ B'` commuting over `A`.
- `Papers.arxiv_2209_05615.exists_amalgamation_two`: Lemma  —
  given `A ⪯_{n+1} B`, there exists `C ⪰ₙ B` with `A ⪯ C` commuting over `A`.

## Source correspondence

Source file: `main6-relative-version.tex` (arXiv:2209.05615).

- Section 4.1 (opening preservation characterization before ):
  `exists_isFinitaryExists_iff_preserved_of_isNElementary`,
  `exists_isFinitaryForall_iff_preserved_of_isNElementary`.
- Section 4.1: `exists_amalgamation_one`.
- Section 4.1: `exists_amalgamation_two`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v uα w w' w₁ w₂ w₃

namespace Papers.arxiv_2209_05615

open FirstOrder FirstOrder.Language

/-! ### 1. Morleyization by Finitary ∃ₙ / ∀ₙ Formulas -/

section MorleyizationAlt

variable (L : Language.{u, v})

/-- The set of tagged infinitary images of finitary $\exists_n$ and $\forall_n$ bounded formulas
with empty free variable set, used to Morleyize `n`-elementarity into ordinary embeddings. -/
def finitaryAltFragment (n : ℕ) : Set (Σ m, L.BoundedFormulaω Empty m) :=
  {p | ∃ φ : L.BoundedFormula Empty p.1,
    (IsFinitaryExists n φ ∨ IsFinitaryForall n φ) ∧ φ.toInf = p.2}

/-- The Morleyized language `L_n` adding a relation symbol for every finitary $\exists_n$ and
$\forall_n$ formula of `L`. -/
abbrev altMorleyLang (n : ℕ) : Language.{u, max u v} :=
  Language.morleyize L (finitaryAltFragment L n)

/-- Canonical expansion of an `L`-structure `M` to `altMorleyLang L n`. -/
@[instance_reducible]
def altMorleyExpansion (n : ℕ) (M : Type w) [L.Structure M] : (altMorleyLang L n).Structure M :=
  Language.morleyExpansion (finitaryAltFragment L n) M

/-- The finitary defining theory of `altMorleyLang L n`: for every relation symbol `R_{φ.toInf}`
coming from a finitary $\exists_n$ or $\forall_n$ formula `φ`, the finitary sentence
`∀ xs, R_{φ.toInf}(xs) ↔ φ(xs)`. -/
def altDefiningTheory (n : ℕ) : (altMorleyLang L n).Theory :=
  Set.range fun p : {q : Σ m, L.BoundedFormula Empty m //
      IsFinitaryExists n q.2 ∨ IsFinitaryForall n q.2} =>
    ((BoundedFormula.rel
        (Language.morleyRel (Φ := finitaryAltFragment L n) p.1.2.toInf
          (show ⟨p.1.1, p.1.2.toInf⟩ ∈ finitaryAltFragment L n from ⟨p.1.2, p.2, rfl⟩))
        (fun i => Term.var (Sum.inr i))).iff
      ((Language.lhomMorleyize (finitaryAltFragment L n)).onBoundedFormula p.1.2)).alls

variable {L}

/-- `f : M ↪[L] N` is `n`-elementary if and only if it is an embedding of the canonical
`altMorleyLang L n`-expansions. -/
theorem exists_morleyEmbedding_iff_isNElementary {n : ℕ} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) :
    let _ := altMorleyExpansion L n M
    let _ := altMorleyExpansion L n N
    (∃ g : M ↪[altMorleyLang L n] N, ⇑g = ⇑f) ↔ IsNElementary n f := by
  let _ := altMorleyExpansion L n M
  let _ := altMorleyExpansion L n N
  constructor
  · rintro ⟨g, hg⟩ m φ hφ xs
    have hmem : ⟨m, (φ.toInf : L.BoundedFormulaω Empty m)⟩ ∈ finitaryAltFragment L n :=
      ⟨φ, hφ, rfl⟩
    have hrel := g.map_rel (Language.morleyRel φ.toInf hmem) xs
    rw [hg] at hrel
    simpa [altMorleyExpansion, Language.morleyExpansion_relMap_morleyRel,
      BoundedFormula.realize_toInf] using hrel.symm
  · intro hf
    refine ⟨{ toFun := f
              inj' := f.injective
              map_fun' := fun F xs => by
                rw [altMorleyExpansion, altMorleyExpansion,
                  Language.morleyExpansion_funMap (L := L) (M := M) F xs,
                  Language.morleyExpansion_funMap (L := L) (M := N) F (f ∘ xs)]
                exact f.map_fun F xs
              map_rel' := fun R xs => ?_ }, rfl⟩
    rcases R with R | ⟨ψ, hψ⟩
    · simpa only [altMorleyExpansion, Language.morleyExpansion_relMap_inl] using f.map_rel R xs
    · change (Language.morleyExpansion (finitaryAltFragment L n) N).RelMap
          (Language.morleyRel ψ hψ) (f ∘ xs) ↔
        (Language.morleyExpansion (finitaryAltFragment L n) M).RelMap
          (Language.morleyRel ψ hψ) xs
      rw [Language.morleyExpansion_relMap_morleyRel hψ,
        Language.morleyExpansion_relMap_morleyRel hψ]
      rcases hψ with ⟨φ, hφ, hψeq⟩
      dsimp only at hψeq
      rw [← hψeq, BoundedFormula.realize_toInf, BoundedFormula.realize_toInf]
      exact (hf φ hφ xs).symm

/-- Lift an `n`-elementary embedding `f : M ↪[L] N` to an `altMorleyLang L n`-embedding. -/
def IsNElementary.toMorleyEmbedding {n : ℕ} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {f : M ↪[L] N} (hf : IsNElementary n f) :
    let _ := altMorleyExpansion L n M
    let _ := altMorleyExpansion L n N
    M ↪[altMorleyLang L n] N :=
  let _ := altMorleyExpansion L n M
  let _ := altMorleyExpansion L n N
  { toFun := f
    inj' := f.injective
    map_fun' := fun F xs => by
      rw [altMorleyExpansion, altMorleyExpansion,
        Language.morleyExpansion_funMap (L := L) (M := M) F xs,
        Language.morleyExpansion_funMap (L := L) (M := N) F (f ∘ xs)]
      exact f.map_fun F xs
    map_rel' := fun R xs => by
      rcases R with R | ⟨ψ, hψ⟩
      · simpa only [altMorleyExpansion, Language.morleyExpansion_relMap_inl] using f.map_rel R xs
      · change (Language.morleyExpansion (finitaryAltFragment L n) N).RelMap
            (Language.morleyRel ψ hψ) (f ∘ xs) ↔
          (Language.morleyExpansion (finitaryAltFragment L n) M).RelMap
            (Language.morleyRel ψ hψ) xs
        rw [Language.morleyExpansion_relMap_morleyRel hψ,
          Language.morleyExpansion_relMap_morleyRel hψ]
        rcases hψ with ⟨φ, hφ, hψeq⟩
        dsimp only at hψeq
        rw [← hψeq, BoundedFormula.realize_toInf, BoundedFormula.realize_toInf]
        exact (hf φ hφ xs).symm }

/-- Restrict an `altMorleyLang L n`-embedding between canonical expansions to an `n`-elementary
embedding of `L`-structures. -/
def ofMorleyEmbedding {n : ℕ} {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    (g : let _ := altMorleyExpansion L n M; let _ := altMorleyExpansion L n N;
      M ↪[altMorleyLang L n] N) :
    M ↪[L] N :=
  let _ := altMorleyExpansion L n M
  let _ := altMorleyExpansion L n N
  { toFun := g
    inj' := g.injective
    map_fun' := fun F xs => by
      simpa only [altMorleyExpansion, Language.morleyExpansion_funMap] using
        g.map_fun (L := altMorleyLang L n) F xs
    map_rel' := fun R xs => by
      simpa only [altMorleyExpansion, Language.morleyExpansion_relMap_inl] using
        g.map_rel (L := altMorleyLang L n) (Sum.inl R) xs }

theorem isNElementary_ofMorleyEmbedding {n : ℕ} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N]
    (g : let _ := altMorleyExpansion L n M; let _ := altMorleyExpansion L n N;
      M ↪[altMorleyLang L n] N) :
    IsNElementary n (ofMorleyEmbedding g) :=
  (exists_morleyEmbedding_iff_isNElementary (ofMorleyEmbedding g)).1 ⟨g, rfl⟩

/-- The canonical expansion `altMorleyExpansion L n M` models `altDefiningTheory L n`. -/
theorem altDefiningTheory_model (n : ℕ) (M : Type w) [L.Structure M] :
    @Theory.Model (altMorleyLang L n) M (altMorleyExpansion L n M) (altDefiningTheory L n) := by
  let _ := altMorleyExpansion L n M
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with ⟨⟨⟨m, φ⟩, hφ⟩, rfl⟩
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  intro xs
  rw [BoundedFormula.realize_iff, LHom.realize_onBoundedFormula]
  have hmem : ⟨m, (φ.toInf : L.BoundedFormulaω Empty m)⟩ ∈ finitaryAltFragment L n := ⟨φ, hφ, rfl⟩
  change (Language.morleyExpansion (finitaryAltFragment L n) M).RelMap
      (Language.morleyRel φ.toInf hmem)
      (fun i => Term.realize (Sum.elim (default : Empty → M) xs) (Term.var (Sum.inr i))) ↔
    φ.Realize default xs
  rw [Language.morleyExpansion_relMap_morleyRel hmem, BoundedFormula.realize_toInf]
  have hxs : (fun i => Term.realize (L := altMorleyLang L n) (Sum.elim (default : Empty → M) xs)
      (Term.var (Sum.inr i))) = xs := funext fun _ => rfl
  rw [hxs, Subsingleton.elim (default : Empty → M) Empty.elim]

/-- Uniqueness of the canonical expansion among expansions modeling `altDefiningTheory L n`. -/
theorem eq_altMorleyExpansion_of_model_altDefiningTheory {n : ℕ} {M : Type w} [L.Structure M]
    (S : (altMorleyLang L n).Structure M)
    [hS : @LHom.IsExpansionOn L (altMorleyLang L n)
      (Language.lhomMorleyize (finitaryAltFragment L n)) M _ S]
    (h : @Theory.Model (altMorleyLang L n) M S (altDefiningTheory L n)) :
    S = altMorleyExpansion L n M := by
  refine Structure.ext (funext fun k => funext fun f => funext fun xs => ?_)
    (funext fun k => funext fun R => funext fun xs => ?_)
  · change S.funMap f xs = (Language.morleyExpansion (finitaryAltFragment L n) M).funMap f xs
    rw [Language.morleyExpansion_funMap (L := L) (M := M) f xs]
    simpa only [Language.lhomMorleyize_onFunction] using hS.map_onFunction f xs
  · rcases R with R | ⟨ψ, hψ⟩
    · simpa only [altMorleyExpansion, Language.morleyExpansion_relMap_inl,
        Language.lhomMorleyize_onRelation] using hS.map_onRelation R xs
    · change S.RelMap (Language.morleyRel ψ hψ) xs =
        (Language.morleyExpansion (finitaryAltFragment L n) M).RelMap
          (Language.morleyRel ψ hψ) xs
      rw [Language.morleyExpansion_relMap_morleyRel hψ]
      rcases hψ with ⟨φ, hφ, hψeq⟩
      have hax : @Sentence.Realize (altMorleyLang L n) M S _ :=
        h.realize_of_mem _ ⟨⟨⟨k, φ⟩, hφ⟩, rfl⟩
      rw [Sentence.Realize, BoundedFormula.realize_alls] at hax
      have hxs := hax xs
      rw [BoundedFormula.realize_iff, LHom.realize_onBoundedFormula] at hxs
      have hmem : ⟨k, (φ.toInf : L.BoundedFormulaω Empty k)⟩ ∈ finitaryAltFragment L n :=
        ⟨φ, hφ, rfl⟩
      have hrel : S.RelMap (Language.morleyRel φ.toInf hmem) xs ↔ φ.Realize Empty.elim xs := by
        have hrel' : S.RelMap (Language.morleyRel φ.toInf hmem)
            (fun i => Term.realize (Sum.elim (default : Empty → M) xs) (Term.var (Sum.inr i))) ↔
            φ.Realize default xs := hxs
        let _ := S
        have hxs_eq :
            (fun i => Term.realize (L := altMorleyLang L n)
              (Sum.elim (default : Empty → M) xs) (Term.var (Sum.inr i))) =
              xs := funext fun _ => rfl
        rwa [hxs_eq, Subsingleton.elim (default : Empty → M) Empty.elim] at hrel'
      dsimp only at hψeq
      have hsym : Language.morleyRel (Φ := finitaryAltFragment L n) ψ ⟨φ, hφ, hψeq⟩ =
          Language.morleyRel φ.toInf hmem :=
        congrArg Sum.inr (Subtype.ext hψeq.symm)
      rw [hsym, ← hψeq, BoundedFormula.realize_toInf]
      exact propext hrel

/-- Finitary substitution of terms into the bound positions of a finitary bounded formula. -/
def finLiftSubst {α : Type uα} {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k)) :
    Fin (m + 1) → L.Term (α ⊕ Fin (k + 1)) :=
  Fin.snoc (fun i => (σ i).relabel (Sum.map id Fin.castSucc)) (Term.var (Sum.inr (Fin.last k)))

/-- Substitute terms `σ : Fin m → L.Term (α ⊕ Fin k)` for the `m` bound positions of `φ`. -/
def finSubstBounds {α : Type uα} :
    ∀ {m k : ℕ}, (Fin m → L.Term (α ⊕ Fin k)) → L.BoundedFormula α m → L.BoundedFormula α k
  | _, _, _, .falsum => .falsum
  | _, _, σ, .equal t₁ t₂ =>
    .equal (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
      (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
  | _, _, σ, .rel R ts => .rel R fun i => (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ)
  | _, _, σ, .imp φ ψ => (finSubstBounds σ φ).imp (finSubstBounds σ ψ)
  | _, _, σ, .all φ => (finSubstBounds (finLiftSubst σ) φ).all

private theorem realize_finSubstBounds {α : Type uα} {M : Type w} [L.Structure M] :
    ∀ {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k)) (φ : L.BoundedFormula α m)
      (v : α → M) (xs : Fin k → M),
      (finSubstBounds σ φ).Realize v xs ↔
        φ.Realize v (fun i => (σ i).realize (Sum.elim v xs))
  | _, _, _, .falsum, _, _ => Iff.rfl
  | _, _, σ, .equal t₁ t₂, v, xs => by
    change Term.realize (Sum.elim v xs) (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) =
        Term.realize (Sum.elim v xs) (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) ↔
      Term.realize (Sum.elim v (fun i => (σ i).realize (Sum.elim v xs))) t₁ =
        Term.realize (Sum.elim v (fun i => (σ i).realize (Sum.elim v xs))) t₂
    rw [Term.realize_subst, Term.realize_subst]
    have h : (fun a => Term.realize (Sum.elim v xs) (Sum.elim (Term.var ∘ Sum.inl) σ a)) =
        Sum.elim v (fun i => (σ i).realize (Sum.elim v xs)) := by
      ext (a | i) <;> simp
    rw [h]
  | _, _, σ, .rel R ts, v, xs => by
    change Structure.RelMap R (fun i => Term.realize (Sum.elim v xs)
          ((ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ))) ↔
      Structure.RelMap R (fun i => Term.realize
          (Sum.elim v (fun j => (σ j).realize (Sum.elim v xs))) (ts i))
    have h : (fun a => Term.realize (Sum.elim v xs) (Sum.elim (Term.var ∘ Sum.inl) σ a)) =
        Sum.elim v (fun i => (σ i).realize (Sum.elim v xs)) := by
      ext (a | i) <;> simp
    simp_rw [Term.realize_subst, h]
  | _, _, σ, .imp φ ψ, v, xs => by
    simp only [finSubstBounds, BoundedFormula.realize_imp, realize_finSubstBounds]
  | _, _, σ, .all φ, v, xs => by
    simp only [finSubstBounds, BoundedFormula.realize_all]
    refine forall_congr' fun a => ?_
    rw [realize_finSubstBounds]
    have hsnoc : (fun i => (finLiftSubst σ i).realize (Sum.elim v (Fin.snoc xs a))) =
        Fin.snoc (fun i => (σ i).realize (Sum.elim v xs)) a := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [finLiftSubst]
      · simp only [finLiftSubst, Fin.snoc_castSucc, Term.realize_relabel]
        congr 1
        ext (b | l) <;> simp
    rw [hsnoc]

private theorem finitaryAltSigned_finSubstBounds {α : Type uα} (s : Bool) (n : ℕ) :
    ∀ {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k)) (φ : L.BoundedFormula α m),
      finitaryAltSigned s n (finSubstBounds σ φ) ↔ finitaryAltSigned s n φ
  | _, _, _, .falsum => Iff.rfl
  | _, _, _, .equal _ _ => Iff.rfl
  | _, _, _, .rel _ _ => Iff.rfl
  | _, _, σ, .imp φ ψ => by
    simp only [finSubstBounds, finitaryAltSigned_imp,
      finitaryAltSigned_finSubstBounds (!s) n σ φ, finitaryAltSigned_finSubstBounds s n σ ψ]
  | _, _, σ, .all φ => by
    cases n with
    | zero => cases s <;> simp [finSubstBounds, finitaryAltSigned]
    | succ n' =>
      change finitaryAltSigned s (n' + 1) (finSubstBounds (finLiftSubst σ) φ).all ↔ _
      rw [finitaryAltSigned_all_succ, finitaryAltSigned_all_succ]
      cases s with
      | false =>
        cases n' with
        | zero => simp
        | succ k =>
          simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, true_and]
          exact finitaryAltSigned_finSubstBounds true (k + 1) (finLiftSubst σ) φ
      | true =>
        exact finitaryAltSigned_finSubstBounds true (n' + 1) (finLiftSubst σ) φ

/-- Finitary back-translation of a bounded formula in `altMorleyLang L n` into a finitary bounded
formula of `L`. -/
noncomputable def finUnMorleyize {n : ℕ} {α : Type uα} :
    ∀ {m : ℕ}, (altMorleyLang L n).BoundedFormula α m → L.BoundedFormula α m
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁.unMorleyize t₂.unMorleyize
  | _, .rel (Sum.inl R) ts => .rel R fun i => (ts i).unMorleyize
  | _, .rel (Sum.inr φ) ts =>
    finSubstBounds (fun i => (ts i).unMorleyize) (φ.2.choose.subst Empty.elim)
  | _, .imp φ ψ => (finUnMorleyize φ).imp (finUnMorleyize ψ)
  | _, .all φ => (finUnMorleyize φ).all

private theorem finitaryAltSigned_mapTermRel {L₁ L₂ : Language} {α β : Type*} {m : ℕ}
    (ft : ∀ k, L₁.Term (α ⊕ Fin k) → L₂.Term (β ⊕ Fin k))
    (fr : ∀ k, L₁.Relations k → L₂.Relations k)
    (s : Bool) (n : ℕ) (φ : L₁.BoundedFormula α m) :
    finitaryAltSigned s n (φ.mapTermRel ft fr fun _ => id) ↔ finitaryAltSigned s n φ := by
  induction φ generalizing s n with
  | falsum | equal _ _ | rel _ _ =>
    exact iff_of_true trivial trivial
  | imp φ₁ φ₂ ih₁ ih₂ =>
    exact and_congr (ih₁ (!s) n) (ih₂ s n)
  | all φ ih =>
    cases n with
    | zero => cases s <;> exact iff_of_false id id
    | succ n' =>
      change finitaryAltSigned s (n' + 1) (φ.mapTermRel ft fr fun _ => id).all ↔ _
      rw [finitaryAltSigned_all_succ, finitaryAltSigned_all_succ]
      cases s with
      | false =>
        cases n' with
        | zero => simp
        | succ k =>
          simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, true_and]
          exact ih true (k + 1)
      | true => exact ih true (n' + 1)

private theorem finitaryAltSigned_subst {α β : Type*} (s : Bool) (n : ℕ) {m : ℕ}
    (φ : L.BoundedFormula α m) (f : α → L.Term β) :
    finitaryAltSigned s n (φ.subst f) ↔ finitaryAltSigned s n φ :=
  finitaryAltSigned_mapTermRel _ _ s n φ

/-- Back-translation preserves satisfaction in the canonical expansion. -/
theorem realize_finUnMorleyize {n : ℕ} {α : Type uα} {M : Type w} [L.Structure M] :
    ∀ {m : ℕ} (φ : (altMorleyLang L n).BoundedFormula α m) (v : α → M) (xs : Fin m → M),
      (finUnMorleyize φ).Realize v xs ↔
        (let _ := altMorleyExpansion L n M; φ.Realize v xs)
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    change t₁.unMorleyize.realize (Sum.elim v xs) = t₂.unMorleyize.realize (Sum.elim v xs) ↔
      (let _ := altMorleyExpansion L n M; t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs))
    rw [Term.realize_unMorleyize, Term.realize_unMorleyize]
  | _, .rel (Sum.inl R) ts, v, xs => by
    change Structure.RelMap R (fun i => (ts i).unMorleyize.realize (Sum.elim v xs)) ↔
      (altMorleyExpansion L n M).RelMap (Sum.inl R)
        (fun i => let _ := altMorleyExpansion L n M; (ts i).realize (Sum.elim v xs))
    rw [altMorleyExpansion, Language.morleyExpansion_relMap_inl]
    simp_rw [Term.realize_unMorleyize]
  | _, .rel (Sum.inr φ) ts, v, xs => by
    simp only [finUnMorleyize]
    rw [realize_finSubstBounds, BoundedFormula.realize_subst]
    change φ.2.choose.Realize (Term.realize v ∘ Empty.elim)
        (fun i => (ts i).unMorleyize.realize (Sum.elim v xs)) ↔
      (Language.morleyExpansion (finitaryAltFragment L n) M).RelMap (Sum.inr φ)
        (fun i => let _ := Language.morleyExpansion (finitaryAltFragment L n) M;
          (ts i).realize (Sum.elim v xs))
    rw [Language.morleyExpansion_relMap_morleyRel φ.2,
      Subsingleton.elim (Term.realize v ∘ Empty.elim) Empty.elim]
    have h1 : (φ.2.choose.toInf : L.BoundedFormulaω Empty _).Realize Empty.elim
        (fun i => (ts i).unMorleyize.realize (Sum.elim v xs)) ↔
        φ.1.Realize Empty.elim
        (fun i => let _ := Language.morleyExpansion (finitaryAltFragment L n) M;
          (ts i).realize (Sum.elim v xs)) := by
      simp_rw [Term.realize_unMorleyize]
      have heq : (φ.2.choose.toInf : L.BoundedFormulaω Empty _) = φ.1 := φ.2.choose_spec.2
      exact Eq.to_iff (congrArg (fun (f : L.BoundedFormulaω Empty _) =>
        f.Realize Empty.elim
          (fun i => let _ := Language.morleyExpansion (finitaryAltFragment L n) M;
            (ts i).realize (Sum.elim v xs))) heq)
    rw [BoundedFormula.realize_toInf] at h1
    exact h1
  | _, .imp φ ψ, v, xs => by
    simp only [finUnMorleyize, BoundedFormula.realize_imp, realize_finUnMorleyize]
  | _, .all φ, v, xs => by
    simp only [finUnMorleyize, BoundedFormula.realize_all, realize_finUnMorleyize]

/-- Every quantifier-free formula in `altMorleyLang L n` back-translates to a formula that is both
$\exists_{n+1}$ and $\forall_{n+1}$ in `L`. -/
theorem finitaryAltSigned_finUnMorleyize_of_isQF {n : ℕ} {α : Type uα} {m : ℕ}
    {φ : (altMorleyLang L n).BoundedFormula α m} (hqf : φ.IsQF) (s : Bool) :
    finitaryAltSigned s (n + 1) (finUnMorleyize φ) := by
  induction hqf generalizing s with
  | falsum => exact trivial
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact trivial
    | rel R ts =>
      rcases R with R | ⟨ψ, hψ⟩
      · exact trivial
      · change finitaryAltSigned s (n + 1)
          (finSubstBounds (fun i => (ts i).unMorleyize) (hψ.choose.subst Empty.elim))
        rw [finitaryAltSigned_finSubstBounds, finitaryAltSigned_subst]
        rcases hψ.choose_spec.1 with he | ha
        · cases s
          · exact finitaryAltSigned_succ he
          · exact finitaryAltSigned_not_succ he
        · cases s
          · exact finitaryAltSigned_not_succ ha
          · exact finitaryAltSigned_succ ha
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ (!s), ih₂ s⟩

/-- Every universal formula in `altMorleyLang L n` back-translates to a finitary $\forall_{n+1}$
formula of `L`. -/
theorem isFinitaryForall_finUnMorleyize_of_isUniversal {n : ℕ} {α : Type uα} {m : ℕ}
    {φ : (altMorleyLang L n).BoundedFormula α m} (hu : φ.IsUniversal) :
    IsFinitaryForall (n + 1) (finUnMorleyize φ) := by
  induction hu with
  | of_isQF hqf => exact finitaryAltSigned_finUnMorleyize_of_isQF hqf true
  | all _ ih => exact (finitaryAltSigned_all_succ true n _).2 ih

/-- Every existential formula in `altMorleyLang L n` back-translates to a finitary $\exists_{n+1}$
formula of `L`. -/
theorem isFinitaryExists_finUnMorleyize_of_isExistential {n : ℕ} {α : Type uα} {m : ℕ}
    {φ : (altMorleyLang L n).BoundedFormula α m} (he : φ.IsExistential) :
    IsFinitaryExists (n + 1) (finUnMorleyize φ) := by
  induction he with
  | of_isQF hqf => exact finitaryAltSigned_finUnMorleyize_of_isQF hqf false
  | ex _ ih => exact (finitaryAltSigned_ex_succ false n _).2 ih

/-- Every multi-sorted existential formula over `altMorleyLang L n` (closing under `⊓`, `⊔`, `∃`
over quantifier-free formulas) translates to a finitary $\exists_{n+1}$ formula of `L`. -/
private theorem isFinitaryExists_finUnMorleyize_of_msExistential {n : ℕ} {α : Type uα}
    {Γ : List Unit}
    {φ : (MSLanguage.ofSingleSorted (altMorleyLang L n)).MSBoundedFormula (fun _ : Unit => α) Γ}
    (hφ : φ.IsExistential) :
    ∀ (m : ℕ) (hΓ : Γ = List.replicate m ()),
      IsFinitaryExists (n + 1)
        (finUnMorleyize (MSLanguage.MSBoundedFormula.toSingleSorted (hΓ ▸ φ))) := by
  induction hφ with
  | of_isQF hqf =>
    intro m hΓ; subst hΓ
    have hqf' : (MSLanguage.MSBoundedFormula.toSingleSorted (n := m) _).IsQF :=
      (MSLanguage.MSBoundedFormula.isQF_equivSingleSorted_iff (n := m) _).2 hqf
    exact finitaryAltSigned_finUnMorleyize_of_isQF hqf' false
  | bot =>
    intro m hΓ; subst hΓ
    rw [MSLanguage.MSBoundedFormula.toSingleSorted_bot]
    exact trivial
  | top =>
    intro m hΓ; subst hΓ
    rw [MSLanguage.MSBoundedFormula.toSingleSorted_top]
    exact ⟨trivial, trivial⟩
  | inf _ _ ih₁ ih₂ =>
    intro m hΓ; subst hΓ
    rw [MSLanguage.MSBoundedFormula.toSingleSorted_inf]
    change IsFinitaryExists (n + 1) ((finUnMorleyize _).imp (finUnMorleyize _).not).not
    simp only [finitaryAltSigned_not, Bool.not_false, finitaryAltSigned_imp, Bool.not_true]
    exact ⟨ih₁ m rfl, ih₂ m rfl⟩
  | sup _ _ ih₁ ih₂ =>
    intro m hΓ; subst hΓ
    rw [MSLanguage.MSBoundedFormula.toSingleSorted_sup]
    change IsFinitaryExists (n + 1) ((finUnMorleyize _).not.imp (finUnMorleyize _))
    simp only [finitaryAltSigned_imp, Bool.not_false, finitaryAltSigned_not, Bool.not_true]
    exact ⟨ih₁ m rfl, ih₂ m rfl⟩
  | ex s _ ih =>
    intro m hΓ; subst hΓ; cases s
    rw [MSLanguage.MSBoundedFormula.toSingleSorted_ex]
    change IsFinitaryExists (n + 1) (finUnMorleyize _).ex
    exact (finitaryAltSigned_ex_succ false n _).2 (ih (m + 1) rfl)

end MorleyizationAlt

/-! ### 2. Keisler's ∃ₙ / ∀ₙ Preservation Theorems -/

section KeislerPreservation

variable {L : Language.{u, v}}

/-- Upward preservation of finitary $\exists_{n+1}$ formulas along `n`-elementary embeddings. -/
theorem IsFinitaryExists.realize_of_isNElementary {n : ℕ} {α : Type uα} {m : ℕ}
    {φ : L.BoundedFormula α m} (hφ : IsFinitaryExists (n + 1) φ)
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    {f : M ↪[L] N} (hf : IsNElementary n f) (v : α → M) (xs : Fin m → M)
    (hM : φ.Realize v xs) : φ.Realize (f ∘ v) (f ∘ xs) := by
  suffices H : ∀ (s : Bool) {k : ℕ} (ψ : L.BoundedFormula α k),
      finitaryAltSigned s (n + 1) ψ → ∀ (ys : Fin k → M),
        if s then ψ.Realize (f ∘ v) (f ∘ ys) → ψ.Realize v ys
        else ψ.Realize v ys → ψ.Realize (f ∘ v) (f ∘ ys) from
    H false φ hφ xs hM
  intro s k ψ hψ ys
  induction ψ generalizing s with
  | falsum => cases s <;> exact id
  | equal t₁ t₂ =>
    have hqf : (BoundedFormula.equal t₁ t₂).IsQF := (BoundedFormula.IsAtomic.equal t₁ t₂).isQF
    cases s
    · exact (hqf.realize_embedding f (v := v) (xs := ys)).2
    · exact (hqf.realize_embedding f (v := v) (xs := ys)).1
  | rel R ts =>
    have hqf : (BoundedFormula.rel R ts).IsQF := (BoundedFormula.IsAtomic.rel R ts).isQF
    cases s
    · exact (hqf.realize_embedding f (v := v) (xs := ys)).2
    · exact (hqf.realize_embedding f (v := v) (xs := ys)).1
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    have ⟨h₁, h₂⟩ := (finitaryAltSigned_imp s (n + 1) ψ₁ ψ₂).1 hψ
    cases s
    · intro hMimp hN₁
      exact ih₂ false h₂ ys (hMimp (ih₁ true h₁ ys hN₁))
    · intro hNimp hM₁
      exact ih₂ true h₂ ys (hNimp (ih₁ false h₁ ys hM₁))
  | all ψ ih =>
    have hall := (finitaryAltSigned_all_succ s n ψ).1 hψ
    cases s
    · obtain ⟨hn0, hψ_all⟩ := hall
      have hψ_for : IsFinitaryForall n ψ.all := by
        cases n with
        | zero => exact (hn0 rfl).elim
        | succ k' => exact (finitaryAltSigned_all_succ true k' ψ).2 hψ_all
      exact (hf.map_boundedFormula ψ.all (.inr hψ_for) v ys).1
    · intro hNall a
      have ha := hNall (f a)
      exact ih true hall (Fin.snoc ys a) (by simpa only [Fin.comp_snoc] using ha)

/-- Downward preservation of finitary $\forall_{n+1}$ formulas along `n`-elementary embeddings. -/
theorem IsFinitaryForall.realize_of_isNElementary {n : ℕ} {α : Type uα} {m : ℕ}
    {φ : L.BoundedFormula α m} (hφ : IsFinitaryForall (n + 1) φ)
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    {f : M ↪[L] N} (hf : IsNElementary n f) (v : α → M) (xs : Fin m → M)
    (hN : φ.Realize (f ∘ v) (f ∘ xs)) : φ.Realize v xs := by
  by_contra hM
  have hnot : φ.not.Realize v xs := by simpa [BoundedFormula.realize_not] using hM
  have hNnot := IsFinitaryExists.realize_of_isNElementary (by simpa using hφ) hf v xs hnot
  exact (BoundedFormula.realize_not.1 hNnot) hN

/-- **Keisler's $\forall_{n+1}$ preservation theorem for sentences**: a finitary sentence `φ` is
preserved downward along `n`-elementary embeddings between nonempty models of `T` in
`Type (max u v)` if and only if `φ` is equivalent modulo `T` to a finitary $\forall_{n+1}$
sentence. -/
theorem exists_isFinitaryForall_sentence_iff_preserved_of_isNElementary {n : ℕ}
    {T : L.Theory} {φ : L.Sentence} :
    (∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
      [M ⊨ T] [N ⊨ T] (f : M ↪[L] N), IsNElementary n f → N ⊨ φ → M ⊨ φ) ↔
      ∃ θ : L.Sentence, IsFinitaryForall (n + 1) θ ∧ (φ ⇔[T] θ) := by
  constructor
  · intro hpres
    let Lₙ := altMorleyLang L n
    let ι : L →ᴸ Lₙ := Language.lhomMorleyize (finitaryAltFragment L n)
    let Tₙ : Lₙ.Theory := ι.onTheory T ∪ altDefiningTheory L n
    let φₙ : Lₙ.Sentence := ι.onSentence φ
    have hpres_n : ∀ (M N : Type (max u v)) [Lₙ.Structure M] [Lₙ.Structure N]
        [Nonempty M] [Nonempty N] [M ⊨ Tₙ] [N ⊨ Tₙ], (M ↪[Lₙ] N) → N ⊨ φₙ → M ⊨ φₙ := by
      intro M N instM instN _ _ hMTₙ hNTₙ g hNφ
      let instM_L : L.Structure M := ι.reduct M
      let instN_L : L.Structure N := ι.reduct N
      have hExpM : @LHom.IsExpansionOn L Lₙ ι M instM_L instM := ι.isExpansionOn_reduct M
      have hExpN : @LHom.IsExpansionOn L Lₙ ι N instN_L instN := ι.isExpansionOn_reduct N
      have hMT : @Theory.Model L M instM_L T :=
        (@LHom.onTheory_model L Lₙ M instM_L instM ι hExpM T).1 (hMTₙ.mono Set.subset_union_left)
      have hNT : @Theory.Model L N instN_L T :=
        (@LHom.onTheory_model L Lₙ N instN_L instN ι hExpN T).1 (hNTₙ.mono Set.subset_union_left)
      have hMeq : instM = @altMorleyExpansion L n M instM_L :=
        @eq_altMorleyExpansion_of_model_altDefiningTheory L n M instM_L instM hExpM
          (hMTₙ.mono Set.subset_union_right)
      have hNeq : instN = @altMorleyExpansion L n N instN_L :=
        @eq_altMorleyExpansion_of_model_altDefiningTheory L n N instN_L instN hExpN
          (hNTₙ.mono Set.subset_union_right)
      let g' : let _ := @altMorleyExpansion L n M instM_L
               let _ := @altMorleyExpansion L n N instN_L
               M ↪[Lₙ] N := hNeq ▸ hMeq ▸ g
      have hNφ_L : @Sentence.Realize L N instN_L φ :=
        (@LHom.realize_onSentence L Lₙ N instN_L instN ι hExpN φ).1 hNφ
      have hMφ_L : @Sentence.Realize L M instM_L φ :=
        @hpres M N instM_L instN_L _ _ hMT hNT
          (@ofMorleyEmbedding L n M N instM_L instN_L g')
          (@isNElementary_ofMorleyEmbedding L n M N instM_L instN_L g') hNφ_L
      exact (@LHom.realize_onSentence L Lₙ M instM_L instM ι hExpM φ).2 hMφ_L
    obtain ⟨θₙ, hθₙU, hiffₙ⟩ :=
      (Theory.los_tarski_sentence_iff (L := Lₙ) (T := Tₙ) (φ := φₙ)).1 hpres_n
    refine ⟨finUnMorleyize θₙ, isFinitaryForall_finUnMorleyize_of_isUniversal hθₙU, ?_⟩
    rw [Theory.Iff, Theory.models_sentence_iff]
    intro M
    let _ := altMorleyExpansion L n M
    have hMdef : @Theory.Model Lₙ M (altMorleyExpansion L n M) (altDefiningTheory L n) :=
      altDefiningTheory_model n M
    have hMTₙ : @Theory.Model Lₙ M (altMorleyExpansion L n M) Tₙ :=
      ((LHom.onTheory_model ι T).2 M.is_model).union hMdef
    have hiffM := hiffₙ.models_sentence_iff (M := M)
    rw [Sentence.realize_iff]
    have hφM : M ⊨ φ ↔ @Sentence.Realize Lₙ M (altMorleyExpansion L n M) φₙ :=
      (@LHom.realize_onSentence L Lₙ M _ (altMorleyExpansion L n M) ι inferInstance φ).symm
    have hθM : M ⊨ finUnMorleyize θₙ ↔ @Sentence.Realize Lₙ M (altMorleyExpansion L n M) θₙ := by
      have h := realize_finUnMorleyize θₙ (M := M) Empty.elim default
      simpa only [Sentence.Realize, Formula.Realize,
        Subsingleton.elim (default : Empty → M) Empty.elim] using h
    exact hφM.trans (hiffM.trans hθM.symm)
  · rintro ⟨θ, hθ, hiff⟩ M N _ _ _ _ _ _ f hf hN
    have hNθ : N ⊨ θ := (hiff.models_sentence_iff (M := N)).1 hN
    have hMθ : M ⊨ θ := by
      have h := IsFinitaryForall.realize_of_isNElementary hθ hf Empty.elim default
      have hNθ' : BoundedFormula.Realize θ (f ∘ Empty.elim) (f ∘ default) := by
        rw [Subsingleton.elim (f ∘ Empty.elim) (default : Empty → N),
          Subsingleton.elim (f ∘ (default : Fin 0 → M)) default]
        exact hNθ
      simpa only [Sentence.Realize, Formula.Realize,
        Subsingleton.elim (default : Empty → M) Empty.elim] using h hNθ'
    exact (hiff.models_sentence_iff (M := M)).2 hMθ

/-- **Keisler's $\exists_{n+1}$ preservation theorem for formulas**: a finitary bounded formula `φ`
with `m` free positions is preserved upwards along `n`-elementary embeddings between nonempty models
of `T` in `Type (max u v)` if and only if `φ` is equivalent modulo `T` to a finitary $\exists_{n+1}$
formula. -/
theorem exists_isFinitaryExists_iff_preserved_of_isNElementary {n m : ℕ}
    {T : L.Theory} {φ : L.BoundedFormula Empty m} :
    (∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
      [M ⊨ T] [N ⊨ T] (f : M ↪[L] N), IsNElementary n f →
      ∀ xs : Fin m → M, φ.Realize Empty.elim xs → φ.Realize Empty.elim (f ∘ xs)) ↔
      ∃ θ : L.BoundedFormula Empty m, IsFinitaryExists (n + 1) θ ∧ (φ ⇔[T] θ) := by
  constructor
  · intro hpres
    let Lc := L[[Fin m]]
    let ιc : L →ᴸ Lc := L.lhomWithConstants (Fin m)
    let Tc : Lc.Theory := ιc.onTheory T
    let φc_f : L.Formula (Fin m) := φ.toFormula.relabel (Sum.elim Empty.elim id)
    let φc : Lc.Sentence := Formula.equivSentence φc_f
    have hreal_φc : ∀ (M : Type (max u v)) [L.Structure M] (xs : Fin m → M),
        (@Sentence.Realize Lc M (@withConstantsStructure L M _ (Fin m) (constantsOn.structure xs))
          φc) ↔ φ.Realize Empty.elim xs := by
      intro M _ xs
      let _ : (constantsOn (Fin m)).Structure M := constantsOn.structure xs
      rw [Formula.realize_equivSentence, Formula.realize_relabel, BoundedFormula.realize_toFormula]
      have hcon : (fun a : Fin m => (L.con a : M)) = xs := rfl
      have h1 : (fun a : Fin m => (L.con a : M)) ∘ Sum.elim Empty.elim id =
          Sum.elim Empty.elim xs := by
        ext (e | i)
        · exact e.elim
        · exact congrFun hcon i
      rw [h1, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hpres_c : ∀ (M N : Type (max u v)) [Lc.Structure M] [Lc.Structure N]
        [Nonempty M] [Nonempty N] [M ⊨ Tc] [N ⊨ Tc] (f : M ↪[Lc] N),
        IsNElementary n f → N ⊨ φc.not → M ⊨ φc.not := by
      intro M N instM instN _ _ hMTc hNTc f hf hNnot
      let _ : L.Structure M := ιc.reduct M
      let _ : L.Structure N := ιc.reduct N
      have _ : ιc.IsExpansionOn M := ιc.isExpansionOn_reduct M
      have _ : ιc.IsExpansionOn N := ιc.isExpansionOn_reduct N
      have hMT : M ⊨ T := (LHom.onTheory_model ιc T).1 hMTc
      have hNT : N ⊨ T := (LHom.onTheory_model ιc T).1 hNTc
      let xsM : Fin m → M := fun i => @Structure.funMap Lc M instM 0 (L.con i) default
      let xsN : Fin m → N := fun i => @Structure.funMap Lc N instN 0 (L.con i) default
      have hxs : f ∘ xsM = xsN := funext fun i => by
        have h := f.map_fun (L := Lc) (L.con i) default
        rw [Subsingleton.elim (f ∘ (default : Fin 0 → M)) default] at h
        exact h
      let fL : M ↪[L] N :=
        { toFun := f
          inj' := f.injective
          map_fun' := fun F xs => f.map_fun (L := Lc) (Sum.inl F) xs
          map_rel' := fun R xs => f.map_rel (L := Lc) (Sum.inl R) xs }
      have hfL : IsNElementary n fL := by
        intro k ψ hψ ys
        have hψc : IsFinitaryExists n (ιc.onBoundedFormula ψ) ∨
            IsFinitaryForall n (ιc.onBoundedFormula ψ) :=
          hψ.elim (fun h => .inl ((finitaryAltSigned_onBoundedFormula ιc false n ψ).2 h))
            (fun h => .inr ((finitaryAltSigned_onBoundedFormula ιc true n ψ).2 h))
        have h := hf (ιc.onBoundedFormula ψ) hψc ys
        change ψ.Realize Empty.elim ys ↔ ψ.Realize Empty.elim (f ∘ ys)
        simpa only [LHom.realize_onBoundedFormula] using h
      have hMeq : instM = @withConstantsStructure L M _ (Fin m) (constantsOn.structure xsM) := by
        refine Structure.ext (funext fun k => funext fun F => funext fun ys => ?_)
          (funext fun k => funext fun R => funext fun ys => ?_)
        · cases F with
          | inl F => rfl
          | inr c =>
            cases k with
            | zero =>
              rw [Subsingleton.elim ys default]
              rfl
            | succ _ => exact c.elim
        · cases R with
          | inl R => rfl
          | inr r => exact r.elim
      have hNeq : instN = @withConstantsStructure L N _ (Fin m) (constantsOn.structure xsN) := by
        refine Structure.ext (funext fun k => funext fun F => funext fun ys => ?_)
          (funext fun k => funext fun R => funext fun ys => ?_)
        · cases F with
          | inl F => rfl
          | inr c =>
            cases k with
            | zero =>
              rw [Subsingleton.elim ys default]
              rfl
            | succ _ => exact c.elim
        · cases R with
          | inl R => rfl
          | inr r => exact r.elim
      rw [Sentence.realize_not] at hNnot ⊢
      intro hMφc
      apply hNnot
      rw [hMeq] at hMφc
      rw [hNeq, hreal_φc N xsN, ← hxs]
      exact hpres M N fL hfL xsM ((hreal_φc M xsM).1 hMφc)
    obtain ⟨θc, hθcA, hiffc⟩ :=
      (exists_isFinitaryForall_sentence_iff_preserved_of_isNElementary
        (L := Lc) (n := n) (T := Tc) (φ := φc.not)).1 hpres_c
    let θ_f : L.Formula (Fin m) := Formula.equivSentence.symm θc.not
    let θ : L.BoundedFormula Empty m := BoundedFormula.relabel (β := Empty) Sum.inr θ_f
    have hθ_alt : IsFinitaryExists (n + 1) θ := by
      have hθf : IsFinitaryExists (n + 1) θ_f := by
        have h1 : finitaryAltSigned false (n + 1) θ_f ↔
            finitaryAltSigned false (n + 1)
              (BoundedFormula.constantsVarsEquiv (L := L) (γ := Fin m) (α := Empty) (n := 0)
                θc.not) :=
          finitaryAltSigned_mapTermRel _ _ false (n + 1) _
        have h2 : finitaryAltSigned false (n + 1)
              (BoundedFormula.constantsVarsEquiv (L := L) (γ := Fin m) (α := Empty) (n := 0)
                θc.not) ↔
            finitaryAltSigned false (n + 1) θc.not :=
          finitaryAltSigned_mapTermRel (L₁ := L[[Fin m]]) (L₂ := L)
            (fun _ => Term.constantsVarsEquivLeft)
            (fun k (R : L[[Fin m]].Relations k) => Equiv.sumEmpty (L.Relations k) Empty R)
            false (n + 1) θc.not
        exact h1.2 (h2.2 (by simpa using hθcA))
      exact (finitaryAltSigned_relabel false (n + 1) Sum.inr θ_f).2 hθf
    refine ⟨θ, hθ_alt, ?_⟩
    rw [Theory.Iff, Theory.ModelsBoundedFormula]
    intro M v xs
    rw [BoundedFormula.realize_iff, Subsingleton.elim v Empty.elim]
    let _ : (constantsOn (Fin m)).Structure M := constantsOn.structure xs
    have hMTc : (M : Type (max u v)) ⊨ Tc := (LHom.onTheory_model ιc T).2 M.is_model
    have hiffM := hiffc.models_sentence_iff (M := M)
    rw [Sentence.realize_not] at hiffM
    have hθ_real : θ.Realize Empty.elim xs ↔ ¬ (M : Type (max u v)) ⊨ θc := by
      simp only [θ, BoundedFormula.realize_relabel]
      have hv : (Sum.elim (Empty.elim : Empty → M) (xs ∘ Fin.castAdd 0) ∘ Sum.inr) = xs := by
        ext i; simp [Fin.castAdd]
      rw [hv, Subsingleton.elim (α := Fin 0 → M) (xs ∘ Fin.natAdd m) default]
      change θ_f.Realize xs ↔ ¬ (M : Type (max u v)) ⊨ θc
      rw [show θ_f = Formula.equivSentence.symm θc.not from rfl,
        Formula.realize_equivSentence_symm, Sentence.realize_not]
    rw [hθ_real, ← hiffM, not_not, ← hreal_φc (M : Type (max u v)) xs]
  · rintro ⟨θ, hθ, hiff⟩ M N _ _ _ _ _ _ f hf xs hM
    have hMθ : θ.Realize Empty.elim xs := (hiff.realize_bd_iff (M := M)).1 hM
    have hNθ := IsFinitaryExists.realize_of_isNElementary hθ hf Empty.elim xs hMθ
    rw [Subsingleton.elim (f ∘ Empty.elim) Empty.elim] at hNθ
    exact (hiff.realize_bd_iff (M := N)).2 hNθ

/-- Dual **Keisler's $\forall_{n+1}$ preservation theorem for formulas**: a finitary bounded formula
`φ` is preserved downward along `n`-elementary embeddings between nonempty models of `T` in
`Type (max u v)` if and only if `φ` is equivalent modulo `T` to a finitary $\forall_{n+1}$
formula. -/
theorem exists_isFinitaryForall_iff_preserved_of_isNElementary {n m : ℕ}
    {T : L.Theory} {φ : L.BoundedFormula Empty m} :
    (∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
      [M ⊨ T] [N ⊨ T] (f : M ↪[L] N), IsNElementary n f →
      ∀ xs : Fin m → M, φ.Realize Empty.elim (f ∘ xs) → φ.Realize Empty.elim xs) ↔
      ∃ θ : L.BoundedFormula Empty m, IsFinitaryForall (n + 1) θ ∧ (φ ⇔[T] θ) := by
  constructor
  · intro hpres
    have hnot : ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
        [M ⊨ T] [N ⊨ T] (f : M ↪[L] N), IsNElementary n f →
        ∀ xs : Fin m → M, φ.not.Realize Empty.elim xs → φ.not.Realize Empty.elim (f ∘ xs) := by
      intro M N _ _ _ _ _ _ f hf xs hM hN
      exact (BoundedFormula.realize_not.1 hM) (hpres M N f hf xs hN)
    obtain ⟨θ, hθ, hiff⟩ :=
      (exists_isFinitaryExists_iff_preserved_of_isNElementary (T := T) (φ := φ.not)).1 hnot
    refine ⟨θ.not, by simpa using hθ, ?_⟩
    exact (BoundedFormula.iff_not_not (T := T) φ).trans hiff.not
  · rintro ⟨θ, hθ, hiff⟩ M N _ _ _ _ _ _ f hf xs hN
    have hNθ : θ.Realize Empty.elim (f ∘ xs) := (hiff.realize_bd_iff (M := N)).1 hN
    have hMθ := IsFinitaryForall.realize_of_isNElementary hθ hf Empty.elim xs
      (by rwa [Subsingleton.elim (f ∘ Empty.elim) Empty.elim])
    exact (hiff.realize_bd_iff (M := M)).2 hMθ

end KeislerPreservation

/-! ### 3. The Two n-Elementary Amalgamation Lemmas -/

section NElementaryAmalgamation

variable {L : Language.{u, v}}

/-- Helper: lift a single-sorted structure to a target universe `w'` using `ULift`. -/
@[instance_reducible]
private def uliftStructure (M : Type w) [L.Structure M] : L.Structure (ULift.{w'} M) where
  funMap f xs := ULift.up (Structure.funMap f (fun i => (xs i).down))
  RelMap R xs := Structure.RelMap R (fun i => (xs i).down)

private def uliftEquiv (M : Type w) [L.Structure M] :
    let _ := uliftStructure.{u, v, w, w'} (L := L) M
    M ≃[L] ULift.{w'} M :=
  let _ := uliftStructure.{u, v, w, w'} (L := L) M
  { toFun := ULift.up
    invFun := ULift.down
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_fun' := fun _ _ => rfl
    map_rel' := fun _ _ => Iff.rfl }

/-- Helper: reduct of an `altMorleyLang L n`-elementary embedding to an `L`-elementary embedding. -/
private def reductElementaryEmbedding {n : ℕ} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N]
    (j : let _ := altMorleyExpansion L n M; let _ := altMorleyExpansion L n N;
      M ↪ₑ[altMorleyLang L n] N) :
    M ↪ₑ[L] N :=
  let _ := altMorleyExpansion L n M
  let _ := altMorleyExpansion L n N
  let ι : L →ᴸ altMorleyLang L n := Language.lhomMorleyize (finitaryAltFragment L n)
  { toFun := j
    map_formula' := fun {m} φ xs => by
      have h := j.map_formula (ι.onFormula φ) xs
      simpa only [LHom.onFormula, Formula.Realize, LHom.realize_onBoundedFormula] using h }

/-- Helper: `MSLanguage.BVar Δ ()` is finite for every context `Δ : List Unit`. -/
@[instance_reducible]
private def bvarUnitFintype : ∀ (Δ : List Unit), Fintype (MSLanguage.BVar Δ ())
  | [] =>
    { elems := ∅
      complete := fun u => nomatch u }
  | () :: Δ =>
    let _ := bvarUnitFintype Δ
    let e : Option (MSLanguage.BVar Δ ()) ≃ MSLanguage.BVar (() :: Δ) () :=
      { toFun := fun o => o.elim .zero .succ
        invFun := fun u => match u with | .zero => none | .succ u' => some u'
        left_inv := fun o => by cases o <;> rfl
        right_inv := fun u => by cases u <;> rfl }
    Fintype.ofEquiv (Option (MSLanguage.BVar Δ ())) e

/-- Helper: `MSBoundedFormula.relabelFree` preserves `IsExistential`. -/
private theorem msIsExistential_mapVars {L_ms : MSLanguage.{u, v, 0} Unit}
    {α₁ : Unit → Type w₁} {Γ : List Unit} {ξ : L_ms.MSBoundedFormula α₁ Γ}
    (hξ : ξ.IsExistential) {β₁ : Unit → Type w₂} {Δ : List Unit}
    (g : ∀ ⦃s⦄, α₁ s ⊕ MSLanguage.BVar Γ s → β₁ s ⊕ MSLanguage.BVar Δ s) :
    (ξ.mapVars g).IsExistential := by
  induction hξ generalizing Δ β₁ with
  | of_isQF hqf => exact .of_isQF ((MSLanguage.MSBoundedFormula.isQF_mapVars_iff g _).2 hqf)
  | bot => exact .bot
  | top => exact .top
  | inf _ _ ih₁ ih₂ => exact .inf (ih₁ g) (ih₂ g)
  | sup _ _ ih₁ ih₂ => exact .sup (ih₁ g) (ih₂ g)
  | ex s _ ih => exact .ex s (ih _)

/-- Helper: single-sorted specialization of the multi-sorted sandwich step in `altMorleyLang L n`:
given `L`-structures `M₁, M₂` and tuples `a₁ : α → M₁`, `a₂ : α → M₂` such that every finitary
$\exists_{n+1}$ formula of `L` holding of `a₂` in `M₂` holds of `a₁` in `M₁`, there exist an
`L`-structure `N₁`, an elementary embedding `j : M₁ ↪ₑ[L] N₁`, and an `n`-elementary embedding
`g : M₂ ↪[L] N₁` with `g ∘ a₂ = j ∘ a₁`. -/
private theorem exists_nElementary_into_elementary_extension_of_exists_le {n : ℕ}
    {M₁ : Type w₁} {M₂ : Type w₂} [L.Structure M₁] [L.Structure M₂]
    {α : Type uα} (a₁ : α → M₁) (a₂ : α → M₂)
    (h_ex : ∀ {m : ℕ} (θ : L.Formula (Fin m)), IsFinitaryExists (n + 1) θ →
      ∀ v : Fin m → α, θ.Realize (a₂ ∘ v) → θ.Realize (a₁ ∘ v)) :
    ∃ (N₁ : Type (max u v w₁ w₂ uα)) (_ : L.Structure N₁)
      (j : M₁ ↪ₑ[L] N₁) (g : M₂ ↪[L] N₁),
      IsNElementary n g ∧ g ∘ a₂ = j ∘ a₁ := by
  classical
  let Lₙ := altMorleyLang L n
  let ι : L →ᴸ Lₙ := Language.lhomMorleyize (finitaryAltFragment L n)
  let _ := altMorleyExpansion L n M₁
  let _ := altMorleyExpansion L n M₂
  -- Lift `M₁` and `M₂` to the common universe `W := max u v w₁ w₂ uα`.
  let M₁_u := ULift.{max u v w₂ uα} M₁
  let M₂_u := ULift.{max u v w₁ uα} M₂
  let instM₁_u : Lₙ.Structure M₁_u := uliftStructure (L := Lₙ) M₁
  let instM₂_u : Lₙ.Structure M₂_u := uliftStructure (L := Lₙ) M₂
  let e₁ : M₁ ≃[Lₙ] M₁_u := uliftEquiv (L := Lₙ) M₁
  let e₂ : M₂ ≃[Lₙ] M₂_u := uliftEquiv (L := Lₙ) M₂
  let L_ms := MSLanguage.ofSingleSorted Lₙ
  let M₁_ms : Unit → Type (max u v w₁ w₂ uα) := fun _ => M₁_u
  let M₂_ms : Unit → Type (max u v w₁ w₂ uα) := fun _ => M₂_u
  let _ : L_ms.MSStructure M₁_ms :=
    (MSLanguage.MSStructure.equivSingleSorted (L₀ := Lₙ)).symm instM₁_u
  let _ : L_ms.MSStructure M₂_ms :=
    (MSLanguage.MSStructure.equivSingleSorted (L₀ := Lₙ)).symm instM₂_u
  let α_u := ULift.{max w₁ w₂} α
  let a₁_ms : ∀ _ : Unit, α_u → M₁_ms () := fun _ c => e₁ (a₁ c.down)
  let a₂_ms : ∀ _ : Unit, α_u → M₂_ms () := fun _ c => e₂ (a₂ c.down)
  have hex_ms : ∀ {Δ : List Unit} (ψ : L_ms.MSFormula (MSLanguage.BVar Δ)),
      ψ.IsExistential → ∀ (v : ∀ s, MSLanguage.BVar Δ s → α_u),
        ψ.Realize (M := M₂_ms) (fun s u => a₂_ms s (v s u)) →
        ψ.Realize (M := M₁_ms) (fun s u => a₁_ms s (v s u)) := by
    intro Δ ψ hψ v hM₂
    let _ : Fintype (MSLanguage.BVar Δ ()) := bvarUnitFintype Δ
    let k := Fintype.card (MSLanguage.BVar Δ ())
    let eΔ : MSLanguage.BVar Δ () ≃ Fin k := Fintype.equivFin (MSLanguage.BVar Δ ())
    let ψ_s : Lₙ.Formula (MSLanguage.BVar Δ ()) :=
      MSLanguage.MSFormula.equivSingleSorted (L₀ := Lₙ)
        (ψ.relabelFree (fun ⦃s⦄ u => by cases s; exact u))
    let ψ_k : Lₙ.Formula (Fin k) := ψ_s.relabel eΔ
    let θ_k : L.Formula (Fin k) := finUnMorleyize ψ_k
    have hθ_ex : IsFinitaryExists (n + 1) θ_k := by
      have hψ_ex : IsFinitaryExists (n + 1) (finUnMorleyize ψ_s) :=
        isFinitaryExists_finUnMorleyize_of_msExistential (msIsExistential_mapVars hψ _) 0 rfl
      have hcomm : ∀ (s : Bool) (l : ℕ) {α₁ β₁ : Type} {r : ℕ} (g : α₁ → β₁)
          (ξ : Lₙ.BoundedFormula α₁ r),
          finitaryAltSigned s l
              (finUnMorleyize (ξ.relabel (n := 0) (Sum.inl ∘ g))) ↔
            finitaryAltSigned s l (finUnMorleyize ξ) := by
        intro s l α₁ β₁ r g ξ
        induction ξ generalizing s l with
        | falsum => exact iff_of_true trivial trivial
        | equal _ _ => exact iff_of_true trivial trivial
        | rel R ts =>
          rcases R with R | ⟨φ, hφ⟩
          · exact iff_of_true trivial trivial
          · change finitaryAltSigned s l (finSubstBounds _ (hφ.choose.subst Empty.elim)) ↔
              finitaryAltSigned s l (finSubstBounds _ (hφ.choose.subst Empty.elim))
            rw [finitaryAltSigned_finSubstBounds, finitaryAltSigned_finSubstBounds,
              finitaryAltSigned_subst, finitaryAltSigned_subst]
        | imp ξ₁ ξ₂ ih₁ ih₂ =>
          exact and_congr (ih₁ (!s) l) (ih₂ s l)
        | all ξ ih =>
          cases l with
          | zero => cases s <;> exact iff_of_false id id
          | succ l' =>
            rw [BoundedFormula.relabel_all]
            change finitaryAltSigned s (l' + 1) (finUnMorleyize _).all ↔
              finitaryAltSigned s (l' + 1) (finUnMorleyize ξ).all
            rw [finitaryAltSigned_all_succ, finitaryAltSigned_all_succ]
            cases s with
            | false =>
              cases l' with
              | zero => simp
              | succ t =>
                simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, true_and]
                exact ih true (t + 1)
            | true => exact ih true (l' + 1)
      have hψ_ex' : finitaryAltSigned false (n + 1) (finUnMorleyize ψ_s) := hψ_ex
      exact (hcomm false (n + 1) (r := 0) (⇑eΔ) ψ_s).2 hψ_ex'
    let w : Fin k → α := fun i => (v () (eΔ.symm i)).down
    have hM₂_θ : θ_k.Realize (a₂ ∘ w) := by
      have h1 : ψ_s.Realize (M := M₂_u) (fun u => e₂ (a₂ (v () u).down)) := by
        rw [MSLanguage.MSFormula.realize_equivSingleSorted]
        simp only [MSLanguage.MSFormula.realize_iff,
          MSLanguage.MSBoundedFormula.realize_relabelFree]
        refine Eq.mp (congrArg
          (fun fn => MSLanguage.MSBoundedFormula.Realize ψ fn MSLanguage.BVar.elimNil) ?_) hM₂
        funext s u; cases s; rfl
      have h2 : ψ_s.Realize (M := M₂) (fun u => a₂ (v () u).down) :=
        (StrongHomClass.realize_formula e₂ ψ_s (v := fun u => a₂ (v () u).down)).1 h1
      have h3 : ψ_k.Realize (M := M₂) (a₂ ∘ w) := by
        rw [Formula.realize_relabel]
        have heq : (a₂ ∘ w) ∘ eΔ = fun u => a₂ (v () u).down := by ext u; simp [w]
        rwa [heq]
      exact (realize_finUnMorleyize ψ_k (a₂ ∘ w) default).2 h3
    have hM₁_θ : θ_k.Realize (a₁ ∘ w) := h_ex θ_k hθ_ex w hM₂_θ
    have hM₁_ψk : ψ_k.Realize (M := M₁) (a₁ ∘ w) :=
      (realize_finUnMorleyize ψ_k (a₁ ∘ w) default).1 hM₁_θ
    have hM₁_ψs : ψ_s.Realize (M := M₁) (fun u => a₁ (v () u).down) := by
      rw [Formula.realize_relabel] at hM₁_ψk
      have heq : (a₁ ∘ w) ∘ eΔ = fun u => a₁ (v () u).down := by ext u; simp [w]
      rwa [heq] at hM₁_ψk
    have hM₁_u : ψ_s.Realize (M := M₁_u) (fun u => e₁ (a₁ (v () u).down)) :=
      (StrongHomClass.realize_formula e₁ ψ_s (v := fun u => a₁ (v () u).down)).2 hM₁_ψs
    rw [MSLanguage.MSFormula.realize_equivSingleSorted] at hM₁_u
    simp only [MSLanguage.MSFormula.realize_iff,
      MSLanguage.MSBoundedFormula.realize_relabelFree] at hM₁_u
    exact Eq.mp (congrArg
      (fun fn => MSLanguage.MSBoundedFormula.Realize ψ fn MSLanguage.BVar.elimNil)
      (funext fun s => funext fun u => by cases s; rfl)) hM₁_u
  -- Apply the multi-sorted sandwich step in `L_ms` with `β := fun _ => α_u : Type (max w₁ w₂ uα)`.
  obtain ⟨N₁_ms, instN₁_ms, j_ms, g_ms, hcomm_ms⟩ :=
    MSLanguage.exists_embedding_into_elementary_extension_of_existential_le.{u, max u v,
      0, max w₁ w₂ uα} M₁_ms M₂_ms a₁_ms a₂_ms hex_ms
  let instN₁_n : Lₙ.Structure (N₁_ms ()) :=
    (MSLanguage.MSStructure.equivSingleSorted (L₀ := Lₙ)).toFun instN₁_ms
  let j_n_u : M₁_u ↪ₑ[Lₙ] N₁_ms () :=
    MSLanguage.ElementaryEmbedding.equivSingleSorted (N := N₁_ms ()) j_ms
  let g_n_u : M₂_u ↪[Lₙ] N₁_ms () :=
    MSLanguage.Embedding.equivSingleSorted (N := N₁_ms ()) g_ms
  let j_n : M₁ ↪ₑ[Lₙ] N₁_ms () := j_n_u.comp e₁.toElementaryEmbedding
  let g_n : M₂ ↪[Lₙ] N₁_ms () := g_n_u.comp e₂.toEmbedding
  let instN₁_L : L.Structure (N₁_ms ()) := ι.reduct (N₁_ms ())
  have _ : @LHom.IsExpansionOn L Lₙ ι (N₁_ms ()) instN₁_L instN₁_n :=
    ι.isExpansionOn_reduct (N₁_ms ())
  have hN₁_def : @Theory.Model Lₙ (N₁_ms ()) instN₁_n (altDefiningTheory L n) := by
    refine ⟨fun σ hσ => ?_⟩
    have hM₁_σ : @Sentence.Realize Lₙ M₁ (altMorleyExpansion L n M₁) σ :=
      (altDefiningTheory_model n M₁).realize_of_mem σ hσ
    exact (j_n.map_sentence σ).1 hM₁_σ
  have hN₁_eq : instN₁_n = altMorleyExpansion L n (N₁_ms ()) :=
    eq_altMorleyExpansion_of_model_altDefiningTheory instN₁_n hN₁_def
  let j_n' : let _ := altMorleyExpansion L n M₁; let _ := altMorleyExpansion L n (N₁_ms ());
      M₁ ↪ₑ[Lₙ] N₁_ms () :=
    @Eq.rec (Lₙ.Structure (N₁_ms ())) instN₁_n
      (fun S _ => @ElementaryEmbedding Lₙ M₁ (N₁_ms ()) (altMorleyExpansion L n M₁) S)
      j_n (altMorleyExpansion L n (N₁_ms ())) hN₁_eq
  let g_n' : let _ := altMorleyExpansion L n M₂; let _ := altMorleyExpansion L n (N₁_ms ());
      M₂ ↪[Lₙ] N₁_ms () :=
    @Eq.rec (Lₙ.Structure (N₁_ms ())) instN₁_n
      (fun S _ => @Embedding Lₙ M₂ (N₁_ms ()) (altMorleyExpansion L n M₂) S)
      g_n (altMorleyExpansion L n (N₁_ms ())) hN₁_eq
  refine ⟨N₁_ms (), instN₁_L, reductElementaryEmbedding j_n', ofMorleyEmbedding g_n',
    isNElementary_ofMorleyEmbedding g_n', funext fun c => ?_⟩
  have hc := hcomm_ms () (ULift.up c)
  have hj_coe : ∀ x, (reductElementaryEmbedding j_n') x = j_n x := fun x => by
    have : ∀ (S : Lₙ.Structure (N₁_ms ())) (h : instN₁_n = S),
        (@Eq.rec (Lₙ.Structure (N₁_ms ())) instN₁_n
          (fun T _ => @ElementaryEmbedding Lₙ M₁ (N₁_ms ()) (altMorleyExpansion L n M₁) T)
          j_n S h) x = j_n x := by
      rintro S rfl; rfl
    exact this _ hN₁_eq
  have hg_coe : ∀ y, (ofMorleyEmbedding g_n') y = g_n y := fun y => by
    have : ∀ (S : Lₙ.Structure (N₁_ms ())) (h : instN₁_n = S),
        (@Eq.rec (Lₙ.Structure (N₁_ms ())) instN₁_n
          (fun T _ => @Embedding Lₙ M₂ (N₁_ms ()) (altMorleyExpansion L n M₂) T)
          g_n S h) y = g_n y := by
      rintro S rfl; rfl
    exact this _ hN₁_eq
  simp only [Function.comp_apply, hj_coe, hg_coe]
  exact hc

/-- First $n$-elementary amalgamation property: given an `n`-elementary embedding `f : A ↪[L] B`
and an elementary embedding `g : A ↪ₑ[L] A'`, there exist an `L`-structure `B'`, an elementary
embedding `j : B ↪ₑ[L] B'`, and an `n`-elementary embedding `h : A' ↪[L] B'` with
`h ∘ g = j ∘ f`. -/
theorem exists_amalgamation_one {n : ℕ} {A : Type w₁} {B : Type w₂} {A' : Type w₃}
    [L.Structure A] [L.Structure B] [L.Structure A']
    (f : A ↪[L] B) (hf : IsNElementary n f) (g : A ↪ₑ[L] A') :
    ∃ (B' : Type (max u v w₁ w₂ w₃)) (_ : L.Structure B')
      (j : B ↪ₑ[L] B') (h : A' ↪[L] B'),
      IsNElementary n h ∧ h.comp g.toEmbedding = j.toEmbedding.comp f := by
  have h_ex : ∀ {m : ℕ} (θ : L.Formula (Fin m)), IsFinitaryExists (n + 1) θ →
      ∀ v : Fin m → A, θ.Realize (⇑g ∘ v) → θ.Realize (⇑f ∘ v) := by
    intro m θ hθ v hA'
    have hA : θ.Realize v := (g.map_formula θ v).1 hA'
    have hB := IsFinitaryExists.realize_of_isNElementary hθ hf v default hA
    simpa [Formula.Realize, Subsingleton.elim (f ∘ (default : Fin 0 → A)) default] using hB
  obtain ⟨B', instB', j, h, hn, hcomm⟩ :=
    exists_nElementary_into_elementary_extension_of_exists_le (n := n) (⇑f) (⇑g) h_ex
  let instB'' : L.Structure (ULift.{max u v w₁ w₂ w₃} B') := uliftStructure B'
  let eB : B' ≃[L] ULift.{max u v w₁ w₂ w₃} B' := uliftEquiv B'
  refine ⟨ULift.{max u v w₁ w₂ w₃} B', instB'', eB.toElementaryEmbedding.comp j,
    eB.toEmbedding.comp h,
    IsNElementary.comp (IsNElementary.of_elementaryEmbedding eB.toElementaryEmbedding n) hn, ?_⟩
  ext a
  exact congrFun hcomm a

/-- Second $n$-elementary amalgamation property: given an `(n + 1)`-elementary embedding
`f : A ↪[L] B`, there exist an `L`-structure `C`, an elementary embedding `j : A ↪ₑ[L] C`, and an
`n`-elementary embedding `h : B ↪[L] C` with `h ∘ f = j`. -/
theorem exists_amalgamation_two {n : ℕ} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (f : A ↪[L] B) (hf : IsNElementary (n + 1) f) :
    ∃ (C : Type (max u v w₁ w₂)) (_ : L.Structure C)
      (j : A ↪ₑ[L] C) (h : B ↪[L] C),
      IsNElementary n h ∧ h.comp f = j.toEmbedding := by
  have h_ex : ∀ {m : ℕ} (θ : L.Formula (Fin m)), IsFinitaryExists (n + 1) θ →
      ∀ v : Fin m → A, θ.Realize (⇑f ∘ v) → θ.Realize (id ∘ v) := by
    intro m θ hθ v hB
    have h := hf.map_boundedFormula θ (.inl hθ) v default
    have hB' : BoundedFormula.Realize θ (f ∘ v) (f ∘ default) := by
      rw [Subsingleton.elim (f ∘ (default : Fin 0 → A)) default]
      exact hB
    exact h.2 hB'
  obtain ⟨C, instC, j, h, hn, hcomm⟩ :=
    exists_nElementary_into_elementary_extension_of_exists_le (n := n) (id : A → A) (⇑f) h_ex
  exact ⟨C, instC, j, h, hn, by ext a; exact congrFun hcomm a⟩

end NElementaryAmalgamation

end Papers.arxiv_2209_05615
