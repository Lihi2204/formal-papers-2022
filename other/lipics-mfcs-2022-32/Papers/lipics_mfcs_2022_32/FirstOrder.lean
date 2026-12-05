module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijia Chen, Jörg Flum, Mingjun Liu, and
   Zhiyang Xun, "On Algorithms Based on Finitely Many Homomorphism Counts", lipics-mfcs-2022-32,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.ModelTheory.Graph
public import Mathlib.ModelTheory.Complexity
public import Papers.lipics_mfcs_2022_32.Defs
public import Papers.lipics_mfcs_2022_32.MorphismEquiv
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.ModelTheory.Complexity

/-!
# First-Order Definable Classes with Query Algorithms (Section 4)

Formalization of Section 4 of Chen, Flum, Liu, and Xun (MFCS 2022):
- **Lemma 4.1**: every class definable by a finite set of forbidden induced subgraphs has an
  `s-emb` algorithm, hence a `hom` algorithm.
- **Lemma 4.2**: Boolean closure (complement, intersection, union) of classes with query
  algorithms.
- **Lemma 4.3**: a graph class is definable by a universal FO sentence if and only if it is
  definable by a finite set of forbidden induced subgraphs (proved for both the paper's
  `∧`/`∨`/`∀`-closed universal fragment `IsUniversalFO` and Mathlib's prenex
  `BoundedFormula.IsUniversal`).
- **Theorem 4.4**: every class definable by a Boolean combination of universal FO sentences has a
  query algorithm.
- **Remark 4.5**: the class `C(3)` of 3-regular graphs has a query algorithm and is FO-definable,
  yet is definable neither by an `∃*∀*` sentence nor by any Boolean combination of universal
  sentences.
-/

public section

namespace Papers.lipics_mfcs_2022_32

open SimpleGraph FirstOrder FirstOrder.Language

section ForbiddenAndBooleanClosure

/-- **Lemma 4.1 (s-emb form)**: every class `Forb(F)` definable by a finite set `F` of forbidden
induced subgraphs has an `s-emb` algorithm. -/
theorem lemma_4_1_sEmb (F : Finset FinGraph) : HasSEmbAlgorithm (forbClass F) := by
  classical
  rw [hasSEmbAlgorithm_iff]
  by_cases hF : F.Nonempty
  · let e := F.equivFin
    refine ⟨F.card, F.card_pos.mpr hF, fun i ↦ (e.symm i).1, {fun _ ↦ 0}, fun G ↦ ?_⟩
    simp only [forbClass_iff, Set.mem_singleton_iff, funext_iff]
    constructor
    · intro h i
      have hmem : (e.symm i).1 ∈ F := (e.symm i).2
      exact sEmbCount_eq_zero_iff.mpr (h (e.symm i).1 hmem)
    · intro h H hH
      have h1 := h (e ⟨H, hH⟩)
      rw [Equiv.symm_apply_apply] at h1
      exact sEmbCount_eq_zero_iff.mp h1
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    refine ⟨1, Nat.le_refl 1, fun _ ↦ FinGraph.complete 1 Nat.zero_lt_one, Set.univ, fun G ↦ ?_⟩
    simp [forbClass_iff]

/-- **Lemma 4.1**: every class `Forb(F)` definable by a finite set `F` of forbidden induced
subgraphs has a `hom` query algorithm. -/
theorem lemma_4_1 (F : Finset FinGraph) : HasHomAlgorithm (forbClass F) :=
  ((proposition_3_4 (forbClass F)).1.trans (proposition_3_4 (forbClass F)).2.1).mpr
    (lemma_4_1_sEmb F)

/-- **Lemma 4.2 (a)**: if `C` has a query algorithm, then so does `{G | ¬ C G}`. -/
theorem lemma_4_2_neg {C : FinGraph → Prop} (hC : HasHomAlgorithm C) :
    HasHomAlgorithm (negClass C) :=
  example_3_3_c hC

/-- **Lemma 4.2 (b), intersection**: if `C` and `C'` have query algorithms, then so does
`C ∩ C'`. -/
theorem lemma_4_2_inter {C C' : FinGraph → Prop}
    (hC : HasHomAlgorithm C) (hC' : HasHomAlgorithm C') :
    HasHomAlgorithm (fun G ↦ C G ∧ C' G) := by
  rw [hasHomAlgorithm_iff] at hC hC' ⊢
  obtain ⟨k₁, hk₁, F₁, X₁, h₁⟩ := hC
  obtain ⟨k₂, hk₂, F₂, X₂, h₂⟩ := hC'
  let F : Fin (k₁ + k₂) → FinGraph := Fin.append F₁ F₂
  let X : Set (Fin (k₁ + k₂) → ℕ) :=
    { v | (fun i ↦ v (Fin.castAdd k₂ i)) ∈ X₁ ∧ (fun j ↦ v (Fin.natAdd k₁ j)) ∈ X₂ }
  refine ⟨k₁ + k₂, Nat.le_add_right_of_le hk₁, F, X, fun G ↦ ?_⟩
  rw [h₁ G, h₂ G]
  have hL : (fun i : Fin k₁ ↦ homCount (F (Fin.castAdd k₂ i)).graph G.graph) =
      (fun i : Fin k₁ ↦ homCount (F₁ i).graph G.graph) := by
    funext i; dsimp only [F]; rw [Fin.append_left]
  have hR : (fun j : Fin k₂ ↦ homCount (F (Fin.natAdd k₁ j)).graph G.graph) =
      (fun j : Fin k₂ ↦ homCount (F₂ j).graph G.graph) := by
    funext j; dsimp only [F]; rw [Fin.append_right]
  simp only [X, Set.mem_ofPred_eq, hL, hR]

/-- **Lemma 4.2 (b), union**: if `C` and `C'` have query algorithms, then so does `C ∪ C'`. -/
theorem lemma_4_2_union {C C' : FinGraph → Prop}
    (hC : HasHomAlgorithm C) (hC' : HasHomAlgorithm C') :
    HasHomAlgorithm (fun G ↦ C G ∨ C' G) := by
  have h : (fun G ↦ C G ∨ C' G) = negClass (fun G ↦ negClass C G ∧ negClass C' G) := by
    funext G; apply propext
    rw [negClass_iff, negClass_iff, negClass_iff]
    tauto
  rw [h]
  exact lemma_4_2_neg (lemma_4_2_inter (lemma_4_2_neg hC) (lemma_4_2_neg hC'))

end ForbiddenAndBooleanClosure

section UniversalFragments

/-- Helper: variable term for bound variable `i : Fin n` in `Language.graph`. -/
@[expose]
def bVar {n : ℕ} (i : Fin n) : Language.graph.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Helper: atomic adjacency formula `E xᵢ xⱼ` in `Language.graph`. -/
@[expose]
def adjAtom {n : ℕ} (i j : Fin n) : Language.graph.BoundedFormula Empty n :=
  Language.adj.boundedFormula ![bVar i, bVar j]

/-- Helper: atomic equality formula `xᵢ = xⱼ` in `Language.graph`. -/
@[expose]
def eqAtom {n : ℕ} (i j : Fin n) : Language.graph.BoundedFormula Empty n :=
  (bVar i).bdEqual (bVar j)

private lemma models_iff_bdRealize {V : Type*} (G : SimpleGraph V)
    (φ : Language.graph.Sentence) :
    (let _ := G.structure; V ⊨ φ) ↔
      @BoundedFormula.Realize _ V G.structure Empty 0 φ Empty.elim Fin.elim0 := by
  let := G.structure
  change @BoundedFormula.Realize _ V G.structure Empty 0 φ default default ↔
    @BoundedFormula.Realize _ V G.structure Empty 0 φ Empty.elim Fin.elim0
  rw [Subsingleton.elim (default : Empty → V) Empty.elim,
    Subsingleton.elim (default : Fin 0 → V) Fin.elim0]

private lemma models_alls_iff {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (φ : Language.graph.BoundedFormula Empty n) :
    (let _ := G.structure; V ⊨ φ.alls) ↔
      ∀ xs : Fin n → V, @BoundedFormula.Realize _ V G.structure Empty n φ Empty.elim xs := by
  let := G.structure
  change φ.alls.Realize default ↔ _
  rw [BoundedFormula.realize_alls, Subsingleton.elim (default : Empty → V) Empty.elim]

private lemma models_exs_iff {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (φ : Language.graph.BoundedFormula Empty n) :
    (let _ := G.structure; V ⊨ φ.exs) ↔
      ∃ xs : Fin n → V, @BoundedFormula.Realize _ V G.structure Empty n φ Empty.elim xs := by
  let := G.structure
  change φ.exs.Realize default ↔ _
  rw [BoundedFormula.realize_exs, Subsingleton.elim (default : Empty → V) Empty.elim]

private lemma models_not_iff {V : Type*} (G : SimpleGraph V) (φ : Language.graph.Sentence) :
    (let _ := G.structure; V ⊨ φ.not) ↔ ¬ (let _ := G.structure; V ⊨ φ) := by
  let := G.structure
  exact BoundedFormula.realize_not

private lemma models_inf_iff {V : Type*} (G : SimpleGraph V) (φ ψ : Language.graph.Sentence) :
    (let _ := G.structure; V ⊨ (φ ⊓ ψ)) ↔
      (let _ := G.structure; V ⊨ φ) ∧ (let _ := G.structure; V ⊨ ψ) := by
  let := G.structure
  exact BoundedFormula.realize_inf

private lemma models_sup_iff {V : Type*} (G : SimpleGraph V) (φ ψ : Language.graph.Sentence) :
    (let _ := G.structure; V ⊨ (φ ⊔ ψ)) ↔
      (let _ := G.structure; V ⊨ φ) ∨ (let _ := G.structure; V ⊨ ψ) := by
  let := G.structure
  exact BoundedFormula.realize_sup

private lemma realize_adjAtom {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (i j : Fin n) (xs : Fin n → V) :
    @BoundedFormula.Realize _ V G.structure Empty n (adjAtom i j) Empty.elim xs ↔
      G.Adj (xs i) (xs j) := Iff.rfl

private lemma realize_eqAtom {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (i j : Fin n) (xs : Fin n → V) :
    @BoundedFormula.Realize _ V G.structure Empty n (eqAtom i j) Empty.elim xs ↔
      xs i = xs j := by
  let := G.structure
  simp [eqAtom, bVar]

/-- Paper's definition (Section 4) of a universal FO formula in `Language.graph`: built up from
atomic and negated atomic formulas using `∧` (`⊓`), `∨` (`⊔`), and `∀`. -/
inductive IsUniversalFO {α : Type*} : ∀ {n : ℕ}, Language.graph.BoundedFormula α n → Prop
  | atomic {n} {φ : Language.graph.BoundedFormula α n} : φ.IsAtomic → IsUniversalFO φ
  | not_atomic {n} {φ : Language.graph.BoundedFormula α n} : φ.IsAtomic → IsUniversalFO φ.not
  | inf {n} {φ ψ : Language.graph.BoundedFormula α n} :
      IsUniversalFO φ → IsUniversalFO ψ → IsUniversalFO (φ ⊓ ψ)
  | sup {n} {φ ψ : Language.graph.BoundedFormula α n} :
      IsUniversalFO φ → IsUniversalFO ψ → IsUniversalFO (φ ⊔ ψ)
  | all {n} {φ : Language.graph.BoundedFormula α (n + 1)} :
      IsUniversalFO φ → IsUniversalFO φ.all

/-- Boolean combinations of universal FO sentences (Theorem 4.4). -/
inductive IsBoolCombOfUniversal : Language.graph.Sentence → Prop
  | of_universal {φ : Language.graph.Sentence} : IsUniversalFO φ → IsBoolCombOfUniversal φ
  | not {φ : Language.graph.Sentence} : IsBoolCombOfUniversal φ → IsBoolCombOfUniversal φ.not
  | inf {φ ψ : Language.graph.Sentence} :
      IsBoolCombOfUniversal φ → IsBoolCombOfUniversal ψ → IsBoolCombOfUniversal (φ ⊓ ψ)
  | sup {φ ψ : Language.graph.Sentence} :
      IsBoolCombOfUniversal φ → IsBoolCombOfUniversal ψ → IsBoolCombOfUniversal (φ ⊔ ψ)

/-- An `∃*∀*` FO sentence (Remark 4.5): `∃ x₁ ... ∃ xₘ ∀ y₁ ... ∀ yₗ ψ` with `ψ`
quantifier-free. -/
def IsExistsForall (φ : Language.graph.Sentence) : Prop :=
  ∃ (m : ℕ) (ψ : Language.graph.BoundedFormula Empty m), ψ.IsUniversal ∧ φ = ψ.exs

/-- Every universal FO formula in `IsUniversalFO` is preserved downward along induced subgraph
embeddings. -/
theorem IsUniversalFO.realize_embedding {α V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {n : ℕ} {φ : Language.graph.BoundedFormula α n} (hφ : IsUniversalFO φ)
    (f : G ↪g H) {v : α → V} {xs : Fin n → V} :
    @BoundedFormula.Realize _ W H.structure α n φ (f ∘ v) (f ∘ xs) →
    @BoundedFormula.Realize _ V G.structure α n φ v xs := by
  let := G.structure
  let := H.structure
  induction hφ with
  | atomic hA =>
    intro h
    exact (hA.isQF.realize_embedding f.toLanguageEmbedding).mp (by
      simpa [SimpleGraph.Embedding.coe_toLanguageEmbedding] using h)
  | not_atomic hA =>
    intro h
    exact (hA.isQF.not.realize_embedding f.toLanguageEmbedding).mp (by
      simpa [SimpleGraph.Embedding.coe_toLanguageEmbedding] using h)
  | inf _ _ ih₁ ih₂ =>
    intro h
    rw [BoundedFormula.realize_inf] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sup _ _ ih₁ ih₂ =>
    intro h
    rw [BoundedFormula.realize_sup] at h ⊢
    rcases h with h₁ | h₂
    · exact Or.inl (ih₁ h₁)
    · exact Or.inr (ih₂ h₂)
  | all _ ih =>
    intro h
    rw [BoundedFormula.realize_all] at h ⊢
    intro a
    have ha := h (f a)
    rw [← Fin.comp_snoc] at ha
    exact ih ha

/-- Sentence specialization of downward preservation for `IsUniversalFO`. -/
theorem IsUniversalFO.realize_sentence_of_embedding {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {φ : Language.graph.Sentence}
    (hφ : IsUniversalFO φ) (f : G ↪g H)
    (hH : let _ := H.structure; W ⊨ φ) :
    let _ := G.structure; V ⊨ φ := by
  rw [models_iff_bdRealize] at hH ⊢
  have h1 : @BoundedFormula.Realize _ W H.structure Empty 0 φ
      (f ∘ Empty.elim) (f ∘ Fin.elim0) := by
    rwa [Subsingleton.elim (f ∘ Empty.elim) Empty.elim,
      Subsingleton.elim (f ∘ Fin.elim0) Fin.elim0]
  exact hφ.realize_embedding f h1

private lemma IsUniversalFO.alls {α : Type*} :
    ∀ {n : ℕ} {φ : Language.graph.BoundedFormula α n}, IsUniversalFO φ → IsUniversalFO φ.alls := by
  intro n
  induction n with
  | zero => intro φ h; exact h
  | succ n ih => intro φ h; exact ih (IsUniversalFO.all h)

private lemma exists_refutation_witness_of_isUniversalFO {n : ℕ}
    {φ : Language.graph.BoundedFormula Empty n} (hφ : IsUniversalFO φ) :
    ∃ B : ℕ, ∀ {V : Type} (G : SimpleGraph V) (xs : Fin n → V),
      ¬ @BoundedFormula.Realize _ V G.structure Empty n φ Empty.elim xs →
      ∃ S : Finset V, S.card ≤ B ∧
        ∀ (T : Finset V), S ⊆ T → ∀ (hxs : ∀ i, xs i ∈ T),
          ¬ @BoundedFormula.Realize _ (T : Set V) (G.induce (T : Set V)).structure Empty n φ
            Empty.elim (fun i ↦ ⟨xs i, Finset.mem_coe.mpr (hxs i)⟩) := by
  classical
  induction hφ with
  | atomic hA =>
    refine ⟨0, fun {V} G xs hnot ↦ ⟨∅, Nat.le_refl 0, fun T _ hxs hT ↦ hnot ?_⟩⟩
    let := G.structure
    let := (G.induce (T : Set V)).structure
    let emb : G.induce (T : Set V) ↪g G := SimpleGraph.Embedding.induce (G := G) (T : Set V)
    have h1 := (hA.isQF.realize_embedding emb.toLanguageEmbedding).mpr hT
    have hcomp : emb.toLanguageEmbedding ∘
        (fun i ↦ (⟨xs i, Finset.mem_coe.mpr (hxs i)⟩ : (T : Set V))) = xs := by
      funext i; exact congrFun emb.coe_toLanguageEmbedding _
    have hempty : emb.toLanguageEmbedding ∘ Empty.elim = Empty.elim := Subsingleton.elim _ _
    rw [hcomp, hempty] at h1
    exact h1
  | not_atomic hA =>
    refine ⟨0, fun {V} G xs hnot ↦ ⟨∅, Nat.le_refl 0, fun T _ hxs hT ↦ hnot ?_⟩⟩
    let := G.structure
    let := (G.induce (T : Set V)).structure
    let emb : G.induce (T : Set V) ↪g G := SimpleGraph.Embedding.induce (G := G) (T : Set V)
    have h1 := (hA.isQF.not.realize_embedding emb.toLanguageEmbedding).mpr hT
    have hcomp : emb.toLanguageEmbedding ∘
        (fun i ↦ (⟨xs i, Finset.mem_coe.mpr (hxs i)⟩ : (T : Set V))) = xs := by
      funext i; exact congrFun emb.coe_toLanguageEmbedding _
    have hempty : emb.toLanguageEmbedding ∘ Empty.elim = Empty.elim := Subsingleton.elim _ _
    rw [hcomp, hempty] at h1
    exact h1
  | @inf m φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨B₁, hB₁⟩ := ih₁
    obtain ⟨B₂, hB₂⟩ := ih₂
    refine ⟨max B₁ B₂, fun {V} G xs hnot ↦ ?_⟩
    have hdisj : ¬ @BoundedFormula.Realize _ V G.structure Empty m φ₁ Empty.elim xs ∨
        ¬ @BoundedFormula.Realize _ V G.structure Empty m φ₂ Empty.elim xs := by
      let := G.structure
      simp only [BoundedFormula.realize_inf, not_and_or] at hnot
      exact hnot
    rcases hdisj with hn₁ | hn₂
    · obtain ⟨S, hSc, hS⟩ := hB₁ G xs hn₁
      refine ⟨S, le_trans hSc (le_max_left _ _), fun T hST hxs hT ↦ ?_⟩
      let := (G.induce (T : Set V)).structure
      rw [BoundedFormula.realize_inf] at hT
      exact hS T hST hxs hT.1
    · obtain ⟨S, hSc, hS⟩ := hB₂ G xs hn₂
      refine ⟨S, le_trans hSc (le_max_right _ _), fun T hST hxs hT ↦ ?_⟩
      let := (G.induce (T : Set V)).structure
      rw [BoundedFormula.realize_inf] at hT
      exact hS T hST hxs hT.2
  | @sup m φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨B₁, hB₁⟩ := ih₁
    obtain ⟨B₂, hB₂⟩ := ih₂
    refine ⟨B₁ + B₂, fun {V} G xs hnot ↦ ?_⟩
    have hboth : (¬ @BoundedFormula.Realize _ V G.structure Empty m φ₁ Empty.elim xs) ∧
        (¬ @BoundedFormula.Realize _ V G.structure Empty m φ₂ Empty.elim xs) := by
      let := G.structure
      simp only [BoundedFormula.realize_sup, not_or] at hnot
      exact hnot
    obtain ⟨S₁, hS₁c, hS₁⟩ := hB₁ G xs hboth.1
    obtain ⟨S₂, hS₂c, hS₂⟩ := hB₂ G xs hboth.2
    refine ⟨S₁ ∪ S₂, le_trans (Finset.card_union_le S₁ S₂) (Nat.add_le_add hS₁c hS₂c),
      fun T hST hxs hT ↦ ?_⟩
    let := (G.induce (T : Set V)).structure
    rw [BoundedFormula.realize_sup] at hT
    rcases hT with hT₁ | hT₂
    · exact hS₁ T (Finset.union_subset_iff.mp hST).1 hxs hT₁
    · exact hS₂ T (Finset.union_subset_iff.mp hST).2 hxs hT₂
  | @all m φ₁ _ ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B + 1, fun {V} G xs hnot ↦ ?_⟩
    have hex : ∃ a : V,
        ¬ @BoundedFormula.Realize _ V G.structure Empty (m + 1) φ₁ Empty.elim (Fin.snoc xs a) := by
      let := G.structure
      simpa [BoundedFormula.realize_all] using hnot
    obtain ⟨a, ha⟩ := hex
    obtain ⟨S₀, hS₀c, hS₀⟩ := hB G (Fin.snoc xs a) ha
    refine ⟨insert a S₀, le_trans (Finset.card_insert_le a S₀) (Nat.add_le_add_right hS₀c 1),
      fun T hST hxs hT ↦ ?_⟩
    have haT : a ∈ T := hST (Finset.mem_insert_self a S₀)
    have hS₀T : S₀ ⊆ T := fun x hx ↦ hST (Finset.mem_insert_of_mem hx)
    have hsnoc : ∀ i : Fin (m + 1), Fin.snoc (α := fun _ ↦ V) xs a i ∈ T :=
      Fin.lastCases (by simpa using haT) (fun i ↦ by simpa using hxs i)
    have hTa : @BoundedFormula.Realize _ (T : Set V) (G.induce (T : Set V)).structure Empty (m + 1)
        φ₁ Empty.elim (Fin.snoc (fun i ↦ (⟨xs i, Finset.mem_coe.mpr (hxs i)⟩ : (T : Set V)))
          ⟨a, Finset.mem_coe.mpr haT⟩) := by
      let := (G.induce (T : Set V)).structure
      rw [BoundedFormula.realize_all] at hT
      exact hT ⟨a, Finset.mem_coe.mpr haT⟩
    have heq : Fin.snoc (α := fun _ ↦ (T : Set V))
        (fun i ↦ (⟨xs i, Finset.mem_coe.mpr (hxs i)⟩ : (T : Set V)))
        ⟨a, Finset.mem_coe.mpr haT⟩ =
        fun i : Fin (m + 1) ↦
          (⟨Fin.snoc (α := fun _ ↦ V) xs a i, Finset.mem_coe.mpr (hsnoc i)⟩ : (T : Set V)) := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    rw [heq] at hTa
    exact hS₀ T hS₀T hsnoc hTa

private lemma exists_refutation_witness_of_mathlib_isUniversal {n : ℕ}
    {φ : Language.graph.BoundedFormula Empty n} (hφ : φ.IsUniversal) :
    ∃ B : ℕ, ∀ {V : Type} (G : SimpleGraph V) (xs : Fin n → V),
      ¬ @BoundedFormula.Realize _ V G.structure Empty n φ Empty.elim xs →
      ∃ S : Finset V, S.card ≤ B ∧
        ∀ (T : Finset V), S ⊆ T → ∀ (hxs : ∀ i, xs i ∈ T),
          ¬ @BoundedFormula.Realize _ (T : Set V) (G.induce (T : Set V)).structure Empty n φ
            Empty.elim (fun i ↦ ⟨xs i, Finset.mem_coe.mpr (hxs i)⟩) := by
  classical
  induction hφ with
  | of_isQF hQF =>
    refine ⟨0, fun {V} G xs hnot ↦ ⟨∅, Nat.le_refl 0, fun T _ hxs hT ↦ hnot ?_⟩⟩
    let := G.structure
    let := (G.induce (T : Set V)).structure
    let emb : G.induce (T : Set V) ↪g G := SimpleGraph.Embedding.induce (G := G) (T : Set V)
    have h1 := (hQF.realize_embedding emb.toLanguageEmbedding).mpr hT
    have hcomp : emb.toLanguageEmbedding ∘
        (fun i ↦ (⟨xs i, Finset.mem_coe.mpr (hxs i)⟩ : (T : Set V))) = xs := by
      funext i; exact congrFun emb.coe_toLanguageEmbedding _
    have hempty : emb.toLanguageEmbedding ∘ Empty.elim = Empty.elim := Subsingleton.elim _ _
    rw [hcomp, hempty] at h1
    exact h1
  | @all m φ₁ _ ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B + 1, fun {V} G xs hnot ↦ ?_⟩
    have hex : ∃ a : V,
        ¬ @BoundedFormula.Realize _ V G.structure Empty (m + 1) φ₁ Empty.elim (Fin.snoc xs a) := by
      let := G.structure
      simpa [BoundedFormula.realize_all] using hnot
    obtain ⟨a, ha⟩ := hex
    obtain ⟨S₀, hS₀c, hS₀⟩ := hB G (Fin.snoc xs a) ha
    refine ⟨insert a S₀, le_trans (Finset.card_insert_le a S₀) (Nat.add_le_add_right hS₀c 1),
      fun T hST hxs hT ↦ ?_⟩
    have haT : a ∈ T := hST (Finset.mem_insert_self a S₀)
    have hS₀T : S₀ ⊆ T := fun x hx ↦ hST (Finset.mem_insert_of_mem hx)
    have hsnoc : ∀ i : Fin (m + 1), Fin.snoc (α := fun _ ↦ V) xs a i ∈ T :=
      Fin.lastCases (by simpa using haT) (fun i ↦ by simpa using hxs i)
    have hTa : @BoundedFormula.Realize _ (T : Set V) (G.induce (T : Set V)).structure Empty (m + 1)
        φ₁ Empty.elim (Fin.snoc (fun i ↦ (⟨xs i, Finset.mem_coe.mpr (hxs i)⟩ : (T : Set V)))
          ⟨a, Finset.mem_coe.mpr haT⟩) := by
      let := (G.induce (T : Set V)).structure
      rw [BoundedFormula.realize_all] at hT
      exact hT ⟨a, Finset.mem_coe.mpr haT⟩
    have heq : Fin.snoc (α := fun _ ↦ (T : Set V))
        (fun i ↦ (⟨xs i, Finset.mem_coe.mpr (hxs i)⟩ : (T : Set V)))
        ⟨a, Finset.mem_coe.mpr haT⟩ =
        fun i : Fin (m + 1) ↦
          (⟨Fin.snoc (α := fun _ ↦ V) xs a i, Finset.mem_coe.mpr (hsnoc i)⟩ : (T : Set V)) := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    rw [heq] at hTa
    exact hS₀ T hS₀T hsnoc hTa

private noncomputable def foldSupNonempty {n : ℕ}
    (init : Language.graph.BoundedFormula Empty n)
    (l : List (Language.graph.BoundedFormula Empty n)) : Language.graph.BoundedFormula Empty n :=
  l.foldr (· ⊔ ·) init

private lemma realize_foldSupNonempty {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (init : Language.graph.BoundedFormula Empty n)
    (l : List (Language.graph.BoundedFormula Empty n)) (xs : Fin n → V) :
    @BoundedFormula.Realize _ V G.structure Empty n (foldSupNonempty init l) Empty.elim xs ↔
      @BoundedFormula.Realize _ V G.structure Empty n init Empty.elim xs ∨
        ∃ ψ ∈ l, @BoundedFormula.Realize _ V G.structure Empty n ψ Empty.elim xs := by
  let := G.structure
  induction l with
  | nil => simp [foldSupNonempty]
  | cons a t ih =>
    change (a ⊔ foldSupNonempty init t).Realize Empty.elim xs ↔ _
    exact (BoundedFormula.realize_sup.trans (or_congr Iff.rfl ih)).trans
      (by simp only [List.mem_cons, exists_eq_or_imp]; tauto)

private lemma isUniversalFO_foldSupNonempty {n : ℕ}
    {init : Language.graph.BoundedFormula Empty n}
    {l : List (Language.graph.BoundedFormula Empty n)}
    (hinit : IsUniversalFO init) (hl : ∀ ψ ∈ l, IsUniversalFO ψ) :
    IsUniversalFO (foldSupNonempty init l) := by
  induction l with
  | nil => exact hinit
  | cons a t ih =>
    exact IsUniversalFO.sup (hl a (List.mem_cons_self ..))
      (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem a hψ))

private lemma isQF_foldSupNonempty {n : ℕ}
    {init : Language.graph.BoundedFormula Empty n}
    {l : List (Language.graph.BoundedFormula Empty n)}
    (hinit : init.IsQF) (hl : ∀ ψ ∈ l, ψ.IsQF) :
    (foldSupNonempty init l).IsQF := by
  induction l with
  | nil => exact hinit
  | cons a t ih =>
    exact (hl a (List.mem_cons_self ..)).sup (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem a hψ))

private noncomputable def foldInfNonempty {n : ℕ}
    (init : Language.graph.BoundedFormula Empty n)
    (l : List (Language.graph.BoundedFormula Empty n)) : Language.graph.BoundedFormula Empty n :=
  l.foldr (· ⊓ ·) init

private lemma realize_foldInfNonempty {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (init : Language.graph.BoundedFormula Empty n)
    (l : List (Language.graph.BoundedFormula Empty n)) (xs : Fin n → V) :
    @BoundedFormula.Realize _ V G.structure Empty n (foldInfNonempty init l) Empty.elim xs ↔
      @BoundedFormula.Realize _ V G.structure Empty n init Empty.elim xs ∧
        ∀ ψ ∈ l, @BoundedFormula.Realize _ V G.structure Empty n ψ Empty.elim xs := by
  let := G.structure
  induction l with
  | nil => simp [foldInfNonempty]
  | cons a t ih =>
    change (a ⊓ foldInfNonempty init t).Realize Empty.elim xs ↔ _
    exact (BoundedFormula.realize_inf.trans (and_congr Iff.rfl ih)).trans
      (by simp only [List.mem_cons, forall_eq_or_imp]; tauto)

private lemma isUniversalFO_foldInfNonempty {n : ℕ}
    {init : Language.graph.BoundedFormula Empty n}
    {l : List (Language.graph.BoundedFormula Empty n)}
    (hinit : IsUniversalFO init) (hl : ∀ ψ ∈ l, IsUniversalFO ψ) :
    IsUniversalFO (foldInfNonempty init l) := by
  induction l with
  | nil => exact hinit
  | cons a t ih =>
    exact IsUniversalFO.inf (hl a (List.mem_cons_self ..))
      (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem a hψ))

private lemma isQF_foldInfNonempty {n : ℕ}
    {init : Language.graph.BoundedFormula Empty n}
    {l : List (Language.graph.BoundedFormula Empty n)}
    (hinit : init.IsQF) (hl : ∀ ψ ∈ l, ψ.IsQF) :
    (foldInfNonempty init l).IsQF := by
  induction l with
  | nil => exact hinit
  | cons a t ih =>
    exact (hl a (List.mem_cons_self ..)).inf (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem a hψ))

/-- Quantifier-free formula over `m` bound variables (with `F.n ≤ m` and `0 < m`) asserting that
the first `F.n` variables do not induce an embedding of `F`. -/
private noncomputable def negDiagFormula (F : FinGraph) {m : ℕ} (hm : F.n ≤ m) :
    Language.graph.BoundedFormula Empty m :=
  let _ := Classical.decEq (Fin F.n)
  let _ := Classical.decRel F.graph.Adj
  let pairs : List (Fin F.n × Fin F.n) := (Finset.univ : Finset (Fin F.n × Fin F.n)).toList
  let clauses := pairs.map fun p ↦
    if p.1 = p.2 then (eqAtom (Fin.castLE hm p.1) (Fin.castLE hm p.1)).not
    else
      eqAtom (Fin.castLE hm p.1) (Fin.castLE hm p.2) ⊔
        if F.graph.Adj p.1 p.2 then (adjAtom (Fin.castLE hm p.1) (Fin.castLE hm p.2)).not
        else adjAtom (Fin.castLE hm p.1) (Fin.castLE hm p.2)
  let z : Fin m := ⟨0, lt_of_lt_of_le F.hn hm⟩
  foldSupNonempty (eqAtom z z).not clauses

private lemma isUniversalFO_negDiagFormula (F : FinGraph) {m : ℕ} (hm : F.n ≤ m) :
    IsUniversalFO (negDiagFormula F hm) := by
  classical
  unfold negDiagFormula
  refine isUniversalFO_foldSupNonempty
    (IsUniversalFO.not_atomic (BoundedFormula.IsAtomic.equal _ _)) ?_
  intro ψ hψ
  rw [List.mem_map] at hψ
  obtain ⟨p, _, rfl⟩ := hψ
  split_ifs
  · exact IsUniversalFO.not_atomic (BoundedFormula.IsAtomic.equal _ _)
  · exact IsUniversalFO.sup (IsUniversalFO.atomic (BoundedFormula.IsAtomic.equal _ _))
      (IsUniversalFO.not_atomic (BoundedFormula.IsAtomic.rel _ _))
  · exact IsUniversalFO.sup (IsUniversalFO.atomic (BoundedFormula.IsAtomic.equal _ _))
      (IsUniversalFO.atomic (BoundedFormula.IsAtomic.rel _ _))

private lemma isQF_negDiagFormula (F : FinGraph) {m : ℕ} (hm : F.n ≤ m) :
    (negDiagFormula F hm).IsQF := by
  classical
  unfold negDiagFormula
  refine isQF_foldSupNonempty (BoundedFormula.IsAtomic.equal _ _).isQF.not ?_
  intro ψ hψ
  rw [List.mem_map] at hψ
  obtain ⟨p, _, rfl⟩ := hψ
  split_ifs
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF.not
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF.sup
      (BoundedFormula.IsAtomic.rel _ _).isQF.not
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF.sup
      (BoundedFormula.IsAtomic.rel _ _).isQF

private lemma realize_negDiagFormula_iff {V : Type*} (G : SimpleGraph V)
    (F : FinGraph) {m : ℕ} (hm : F.n ≤ m) (xs : Fin m → V) :
    @BoundedFormula.Realize _ V G.structure Empty m (negDiagFormula F hm) Empty.elim xs ↔
      ¬ (Function.Injective (fun i : Fin F.n ↦ xs (Fin.castLE hm i)) ∧
        ∀ i j : Fin F.n,
          G.Adj (xs (Fin.castLE hm i)) (xs (Fin.castLE hm j)) ↔ F.graph.Adj i j) := by
  classical
  let := G.structure
  unfold negDiagFormula
  rw [realize_foldSupNonempty G]
  have hfalse : ¬ (eqAtom (⟨0, lt_of_lt_of_le F.hn hm⟩ : Fin m)
      ⟨0, lt_of_lt_of_le F.hn hm⟩).not.Realize Empty.elim xs := by
    simp [BoundedFormula.realize_not, realize_eqAtom G]
  simp only [hfalse, false_or, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    exists_exists_eq_and]
  constructor
  · rintro ⟨⟨i, j⟩, hclause⟩ ⟨hinj, hadj⟩
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, BoundedFormula.realize_not] at hclause
      exact hclause ((realize_eqAtom G _ _ xs).mpr rfl)
    · simp only [hij, ↓reduceIte, BoundedFormula.realize_sup] at hclause
      rcases hclause with heq | hrel
      · exact hij (hinj ((realize_eqAtom G _ _ xs).mp heq))
      · by_cases ha : F.graph.Adj i j
        · simp only [ha, ↓reduceIte, BoundedFormula.realize_not] at hrel
          exact hrel ((realize_adjAtom G _ _ xs).mpr ((hadj i j).mpr ha))
        · simp only [ha, ↓reduceIte] at hrel
          exact ha ((hadj i j).mp ((realize_adjAtom G _ _ xs).mp hrel))
  · intro hnot
    by_contra hall
    push Not at hall
    apply hnot
    refine ⟨?_, ?_⟩
    · intro i j hij
      by_contra hne
      have hc := hall (i, j)
      simp only [hne, ↓reduceIte, BoundedFormula.realize_sup, not_or] at hc
      exact hc.1 ((realize_eqAtom G _ _ xs).mpr hij)
    · intro i j
      by_cases hij : i = j
      · subst hij
        exact ⟨fun h ↦ False.elim (G.loopless.irrefl _ h),
          fun h ↦ False.elim (F.graph.loopless.irrefl _ h)⟩
      · have hc := hall (i, j)
        simp only [hij, ↓reduceIte, BoundedFormula.realize_sup, not_or] at hc
        have hr := hc.2
        by_cases ha : F.graph.Adj i j
        · simp only [ha, ↓reduceIte, BoundedFormula.realize_not, not_not] at hr
          exact ⟨fun _ ↦ ha, fun _ ↦ (realize_adjAtom G _ _ xs).mp hr⟩
        · simp only [ha, ↓reduceIte] at hr
          exact ⟨fun hg ↦ False.elim (hr ((realize_adjAtom G _ _ xs).mpr hg)),
            fun hf ↦ False.elim (ha hf)⟩

/-- A single universal sentence defining `forbClass F` that is simultaneously in `IsUniversalFO`
and Mathlib's prenex `BoundedFormula.IsUniversal`. -/
noncomputable def forbSentence (F : Finset FinGraph) : Language.graph.Sentence :=
  let m : ℕ := max 1 (F.sup FinGraph.n)
  let hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  let z : Fin m := ⟨0, hm⟩
  let body := foldInfNonempty (eqAtom z z)
    (F.attach.toList.map fun H ↦
      negDiagFormula H.1 (le_trans (Finset.le_sup (f := FinGraph.n) H.2) (le_max_right 1 _)))
  body.alls

/-- `forbSentence F` belongs to the paper's universal fragment `IsUniversalFO`. -/
theorem isUniversalFO_forbSentence (F : Finset FinGraph) : IsUniversalFO (forbSentence F) := by
  unfold forbSentence
  refine IsUniversalFO.alls (isUniversalFO_foldInfNonempty
    (IsUniversalFO.atomic (BoundedFormula.IsAtomic.equal _ _)) ?_)
  intro ψ hψ
  rw [List.mem_map] at hψ
  obtain ⟨H, _, rfl⟩ := hψ
  exact isUniversalFO_negDiagFormula H.1 _

/-- `forbSentence F` is also universal in Mathlib's prenex sense `BoundedFormula.IsUniversal`. -/
theorem isUniversal_forbSentence (F : Finset FinGraph) : (forbSentence F).IsUniversal := by
  unfold forbSentence
  refine BoundedFormula.IsUniversal.alls (BoundedFormula.IsUniversal.of_isQF
    (isQF_foldInfNonempty (BoundedFormula.IsAtomic.equal _ _).isQF ?_))
  intro ψ hψ
  rw [List.mem_map] at hψ
  obtain ⟨H, _, rfl⟩ := hψ
  exact isQF_negDiagFormula H.1 _

/-- `forbSentence F` defines `forbClass F` on finite nonempty graphs. -/
theorem foClass_forbSentence (F : Finset FinGraph) :
    foClass (forbSentence F) = forbClass F := by
  funext G
  apply propext
  rw [foClass_iff, forbClass_iff]
  unfold forbSentence
  rw [models_alls_iff G.graph]
  simp only [realize_foldInfNonempty G.graph, realize_eqAtom G.graph, true_and, List.mem_map,
    Finset.mem_toList, Finset.mem_attach, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro hall H hH
    refine ⟨fun emb ↦ ?_⟩
    let m := max 1 (F.sup FinGraph.n)
    have hHm : H.n ≤ m := le_trans (Finset.le_sup (f := FinGraph.n) hH) (le_max_right 1 _)
    let xs : Fin m → Fin G.n := fun i ↦
      if h : i.val < H.n then emb ⟨i.val, h⟩ else ⟨0, G.hn⟩
    have hclause := hall xs ⟨H, hH⟩
    rw [realize_negDiagFormula_iff G.graph H hHm xs] at hclause
    apply hclause
    have hfun : ∀ i : Fin H.n, xs (Fin.castLE hHm i) = emb i := fun i ↦ by simp [xs, i.isLt]
    simp only [hfun]
    exact ⟨emb.injective, fun i j ↦ emb.map_rel_iff⟩
  · intro hforb xs H
    have hHm : H.1.n ≤ max 1 (F.sup FinGraph.n) :=
      le_trans (Finset.le_sup (f := FinGraph.n) H.2) (le_max_right 1 _)
    rw [realize_negDiagFormula_iff G.graph H.1 hHm xs]
    rintro ⟨hinj, hadj⟩
    exact (hforb H.1 H.2).false
      { toFun := fun i ↦ xs (Fin.castLE hHm i)
        inj' := hinj
        map_rel_iff' := fun {a b} ↦ hadj a b }

private theorem exists_forb_of_universal_witness {φ : Language.graph.Sentence}
    (hdown : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W},
      (G ↪g H) → (let _ := H.structure; W ⊨ φ) → (let _ := G.structure; V ⊨ φ))
    (hwit : ∃ B : ℕ, ∀ {V : Type} (G : SimpleGraph V),
      ¬ (let _ := G.structure; V ⊨ φ) →
      ∃ S : Finset V, S.card ≤ B ∧
        ∀ (T : Finset V), S ⊆ T → ¬ (let _ := (G.induce (T : Set V)).structure; (T : Set V) ⊨ φ)) :
    ∃ F : Finset FinGraph, foClass φ = forbClass F := by
  classical
  obtain ⟨B, hB⟩ := hwit
  let m := max 1 B
  let F : Finset FinGraph := (allFinGraphsLe m).filter fun H ↦ ¬ foClass φ H
  refine ⟨F, ?_⟩
  funext G
  apply propext
  rw [foClass_iff, forbClass_iff]
  constructor
  · intro hG H hH
    have hnotH : ¬ foClass φ H := (Finset.mem_filter.mp hH).2
    rw [foClass_iff] at hnotH
    exact ⟨fun emb ↦ hnotH (hdown emb hG)⟩
  · intro hforb
    by_contra hnotG
    obtain ⟨S, hSc, hS⟩ := hB G.graph hnotG
    let T : Finset (Fin G.n) := if S.Nonempty then S else {⟨0, G.hn⟩}
    have hST : S ⊆ T := by
      dsimp only [T]
      split_ifs with hne
      · exact Finset.Subset.rfl
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        exact Finset.empty_subset _
    have hTne : T.Nonempty := by
      dsimp only [T]
      split_ifs with hne
      · exact hne
      · exact Finset.singleton_nonempty _
    have hTcard : T.card ≤ m := by
      dsimp only [T]
      split_ifs
      · exact le_trans hSc (le_max_right 1 B)
      · rw [Finset.card_singleton]; exact le_max_left 1 B
    have hTnot :
        ¬ (let _ := (G.graph.induce (T : Set (Fin G.n))).structure; (T : Set (Fin G.n)) ⊨ φ) :=
      hS T hST
    have : Nonempty (T : Set (Fin G.n)) := ⟨⟨hTne.choose, Finset.mem_coe.mpr hTne.choose_spec⟩⟩
    let H : FinGraph := FinGraph.ofSimpleGraph (G.graph.induce (T : Set (Fin G.n)))
    have hHiso : H.graph ≃g G.graph.induce (T : Set (Fin G.n)) := FinGraph.isoOfSimpleGraph _
    have hHn : H.n ≤ m := by
      rw [FinGraph.ofSimpleGraph_n]
      have hce : Fintype.card (T : Set (Fin G.n)) = T.card := by simp
      rw [hce]
      exact hTcard
    have hHnot : ¬ foClass φ H := by
      rw [foClass_iff]
      intro hH
      exact hTnot ((SimpleGraph.Iso.realize_sentence_iff hHiso φ).mp hH)
    have hHmem : H ∈ F := Finset.mem_filter.mpr ⟨mem_allFinGraphsLe.mpr hHn, hHnot⟩
    have hemb : H.graph ↪g G.graph :=
      (SimpleGraph.Embedding.induce (G := G.graph) (T : Set (Fin G.n))).comp hHiso.toEmbedding
    exact (hforb H hHmem).false hemb

/-- **Lemma 4.3 (paper's universal fragment)**: a graph class `C` is definable by a universal FO
sentence (`IsUniversalFO`) if and only if `C` is definable by a finite set of forbidden induced
subgraphs. -/
theorem lemma_4_3 (C : FinGraph → Prop) :
    (∃ φ : Language.graph.Sentence, IsUniversalFO φ ∧ C = foClass φ) ↔
      ∃ F : Finset FinGraph, C = forbClass F := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨B, hB⟩ := exists_refutation_witness_of_isUniversalFO hφ
    refine exists_forb_of_universal_witness
      (fun emb hH ↦ hφ.realize_sentence_of_embedding emb hH) ⟨B, fun {V} G hnot ↦ ?_⟩
    rw [models_iff_bdRealize] at hnot
    obtain ⟨S, hSc, hS⟩ := hB G Fin.elim0 hnot
    refine ⟨S, hSc, fun T hST hT ↦ ?_⟩
    rw [models_iff_bdRealize] at hT
    have hsub : (fun i : Fin 0 ↦ (⟨Fin.elim0 i, Finset.mem_coe.mpr (Fin.elim0 i)⟩ :
        (T : Set V))) = Fin.elim0 := Subsingleton.elim _ _
    exact hS T hST (fun i ↦ Fin.elim0 i) (by simpa [hsub] using hT)
  · rintro ⟨F, rfl⟩
    exact ⟨forbSentence F, isUniversalFO_forbSentence F, (foClass_forbSentence F).symm⟩

/-- **Lemma 4.3 (Mathlib prenex universal form)**: a graph class `C` is definable by a prenex
universal FO sentence (`BoundedFormula.IsUniversal`) if and only if `C` is definable by a finite
set of forbidden induced subgraphs. -/
theorem lemma_4_3_prenex (C : FinGraph → Prop) :
    (∃ φ : Language.graph.Sentence, φ.IsUniversal ∧ C = foClass φ) ↔
      ∃ F : Finset FinGraph, C = forbClass F := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨B, hB⟩ := exists_refutation_witness_of_mathlib_isUniversal hφ
    refine exists_forb_of_universal_witness
      (fun {V W} {G H} emb hH ↦ by
        let := G.structure; let := H.structure
        exact hφ.realize_sentence_of_embedding emb.toLanguageEmbedding hH)
      ⟨B, fun {V} G hnot ↦ ?_⟩
    rw [models_iff_bdRealize] at hnot
    obtain ⟨S, hSc, hS⟩ := hB G Fin.elim0 hnot
    refine ⟨S, hSc, fun T hST hT ↦ ?_⟩
    rw [models_iff_bdRealize] at hT
    have hsub : (fun i : Fin 0 ↦ (⟨Fin.elim0 i, Finset.mem_coe.mpr (Fin.elim0 i)⟩ :
        (T : Set V))) = Fin.elim0 := Subsingleton.elim _ _
    exact hS T hST (fun i ↦ Fin.elim0 i) (by simpa [hsub] using hT)
  · rintro ⟨F, rfl⟩
    exact ⟨forbSentence F, isUniversal_forbSentence F, (foClass_forbSentence F).symm⟩

/-- **Theorem 4.4**: if an FO sentence `φ` is a Boolean combination of universal sentences, then
`C(φ)` has a query algorithm. -/
theorem theorem_4_4 {φ : Language.graph.Sentence} (hφ : IsBoolCombOfUniversal φ) :
    HasHomAlgorithm (foClass φ) := by
  induction hφ with
  | @of_universal ψ hU =>
    obtain ⟨F, hF⟩ := (lemma_4_3 (foClass ψ)).mp ⟨ψ, hU, rfl⟩
    rw [hF]
    exact lemma_4_1 F
  | @not ψ _ ih =>
    have h : foClass ψ.not = negClass (foClass ψ) := by
      funext G; apply propext
      rw [foClass_iff, negClass_iff, foClass_iff]
      exact models_not_iff G.graph ψ
    rw [h]
    exact lemma_4_2_neg ih
  | @inf ψ₁ ψ₂ _ _ ih₁ ih₂ =>
    have h : foClass (ψ₁ ⊓ ψ₂) = fun G ↦ foClass ψ₁ G ∧ foClass ψ₂ G := by
      funext G; apply propext
      rw [foClass_iff, foClass_iff, foClass_iff]
      exact models_inf_iff G.graph ψ₁ ψ₂
    rw [h]
    exact lemma_4_2_inter ih₁ ih₂
  | @sup ψ₁ ψ₂ _ _ ih₁ ih₂ =>
    have h : foClass (ψ₁ ⊔ ψ₂) = fun G ↦ foClass ψ₁ G ∨ foClass ψ₂ G := by
      funext G; apply propext
      rw [foClass_iff, foClass_iff, foClass_iff]
      exact models_sup_iff G.graph ψ₁ ψ₂
    rw [h]
    exact lemma_4_2_union ih₁ ih₂

end UniversalFragments

section Remark45ThreeRegular

/-- Number of homomorphisms from `K₂` (= `P₂`) into `G` equals the sum of vertex degrees. -/
theorem homCount_complete_two_left {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    homCount (completeGraph (Fin 2)) G = ∑ v : V, G.degree v := by
  classical
  have e : (completeGraph (Fin 2) →g G) ≃ Σ v : V, G.neighborSet v :=
    { toFun := fun f ↦ ⟨f 0, ⟨f 1, f.map_rel (by decide : (0 : Fin 2) ≠ 1)⟩⟩
      invFun := fun ⟨v, ⟨w, hvw⟩⟩ ↦
        { toFun := fun i ↦ if i = 0 then v else w
          map_rel' := by
            intro a b hab
            fin_cases a <;> fin_cases b
            · exact (hab rfl).elim
            · exact hvw
            · exact hvw.symm
            · exact (hab rfl).elim }
      left_inv := fun f ↦ by
        ext i; fin_cases i <;> rfl
      right_inv := fun ⟨v, ⟨w, hvw⟩⟩ ↦ rfl }
  rw [homCount_eq_card_hom, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact G.card_neighborSet_eq_degree v

/-- Class `C(≤ 3)` of graphs with maximum degree at most 3. -/
def maxDegThreeClass : FinGraph → Prop :=
  fun G ↦ ∀ v : Fin G.n, Nat.card (G.graph.neighborSet v) ≤ 3

/-- Universal sentence defining `C(≤ 3)`: no vertex has 4 pairwise distinct neighbors. -/
noncomputable def maxDegThreeSentence : Language.graph.Sentence :=
  let eqClauses : List (Language.graph.BoundedFormula Empty 5) :=
    [eqAtom 1 2, eqAtom 1 3, eqAtom 1 4, eqAtom 2 3, eqAtom 2 4, eqAtom 3 4]
  let adjClauses : List (Language.graph.BoundedFormula Empty 5) :=
    [(adjAtom 0 1).not, (adjAtom 0 2).not, (adjAtom 0 3).not, (adjAtom 0 4).not]
  (foldSupNonempty (adjAtom 0 1).not (eqClauses ++ adjClauses)).alls

/-- `maxDegThreeSentence` belongs to `IsUniversalFO`. -/
theorem isUniversalFO_maxDegThreeSentence : IsUniversalFO maxDegThreeSentence := by
  unfold maxDegThreeSentence
  refine IsUniversalFO.alls (isUniversalFO_foldSupNonempty
    (IsUniversalFO.not_atomic (BoundedFormula.IsAtomic.rel _ _)) ?_)
  intro ψ hψ
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  all_goals first
    | exact IsUniversalFO.atomic (BoundedFormula.IsAtomic.equal _ _)
    | exact IsUniversalFO.not_atomic (BoundedFormula.IsAtomic.rel _ _)

private lemma card_neighborSet_le_three_iff {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    Nat.card (G.neighborSet v) ≤ 3 ↔
      ∀ y₁ y₂ y₃ y₄ : V,
        (y₁ = y₂ ∨ y₁ = y₃ ∨ y₁ = y₄ ∨ y₂ = y₃ ∨ y₂ = y₄ ∨ y₃ = y₄) ∨
        (¬ G.Adj v y₁ ∨ ¬ G.Adj v y₂ ∨ ¬ G.Adj v y₃ ∨ ¬ G.Adj v y₄) := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  constructor
  · intro hdeg y₁ y₂ y₃ y₄
    by_contra h
    push Not at h
    obtain ⟨⟨h12, h13, h14, h23, h24, h34⟩, ha1, ha2, ha3, ha4⟩ := h
    let S : Finset V := {y₁, y₂, y₃, y₄}
    have hsub : S ⊆ G.neighborFinset v := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard : S.card = 4 := by
      simp [S, Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
    have hle := Finset.card_le_card hsub
    rw [hcard, SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega
  · intro hall
    by_contra hgt
    have h4 : 4 ≤ (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h4
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hy₁]; omega : 0 < (S.erase y₁).card)
    obtain ⟨y₃, hy₃⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hy₂, Finset.card_erase_of_mem hy₁]; omega :
        0 < ((S.erase y₁).erase y₂).card)
    obtain ⟨y₄, hy₄⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hy₃, Finset.card_erase_of_mem hy₂,
          Finset.card_erase_of_mem hy₁]; omega :
        0 < (((S.erase y₁).erase y₂).erase y₃).card)
    have hne12 : y₁ ≠ y₂ := (Finset.mem_erase.mp hy₂).1.symm
    have hy₂S : y₂ ∈ S := (Finset.mem_erase.mp hy₂).2
    have hne23 : y₂ ≠ y₃ := (Finset.mem_erase.mp hy₃).1.symm
    have hy₃' := (Finset.mem_erase.mp hy₃).2
    have hne13 : y₁ ≠ y₃ := (Finset.mem_erase.mp hy₃').1.symm
    have hy₃S : y₃ ∈ S := (Finset.mem_erase.mp hy₃').2
    have hne34 : y₃ ≠ y₄ := (Finset.mem_erase.mp hy₄).1.symm
    have hy₄' := (Finset.mem_erase.mp hy₄).2
    have hne24 : y₂ ≠ y₄ := (Finset.mem_erase.mp hy₄').1.symm
    have hy₄'' := (Finset.mem_erase.mp hy₄').2
    have hne14 : y₁ ≠ y₄ := (Finset.mem_erase.mp hy₄'').1.symm
    have hy₄S : y₄ ∈ S := (Finset.mem_erase.mp hy₄'').2
    have ha1 : G.Adj v y₁ := (SimpleGraph.mem_neighborFinset G v y₁).mp (hSsub hy₁)
    have ha2 : G.Adj v y₂ := (SimpleGraph.mem_neighborFinset G v y₂).mp (hSsub hy₂S)
    have ha3 : G.Adj v y₃ := (SimpleGraph.mem_neighborFinset G v y₃).mp (hSsub hy₃S)
    have ha4 : G.Adj v y₄ := (SimpleGraph.mem_neighborFinset G v y₄).mp (hSsub hy₄S)
    have hc := hall y₁ y₂ y₃ y₄
    tauto

private lemma card_neighborSet_ge_three_iff {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    3 ≤ Nat.card (G.neighborSet v) ↔
      ∃ z₁ z₂ z₃ : V,
        (z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃) ∧ (G.Adj v z₁ ∧ G.Adj v z₂ ∧ G.Adj v z₃) := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  constructor
  · intro hdeg
    have h3 : 3 ≤ (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨z₂, hz₂⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hz₁]; omega : 0 < (S.erase z₁).card)
    obtain ⟨z₃, hz₃⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hz₂, Finset.card_erase_of_mem hz₁]; omega :
        0 < ((S.erase z₁).erase z₂).card)
    have h12 : z₁ ≠ z₂ := (Finset.mem_erase.mp hz₂).1.symm
    have hz₂S : z₂ ∈ S := (Finset.mem_erase.mp hz₂).2
    have h23 : z₂ ≠ z₃ := (Finset.mem_erase.mp hz₃).1.symm
    have hz₃' := (Finset.mem_erase.mp hz₃).2
    have h13 : z₁ ≠ z₃ := (Finset.mem_erase.mp hz₃').1.symm
    have hz₃S : z₃ ∈ S := (Finset.mem_erase.mp hz₃').2
    exact ⟨z₁, z₂, z₃, ⟨h12, h13, h23⟩,
      (SimpleGraph.mem_neighborFinset G v z₁).mp (hSsub hz₁),
      (SimpleGraph.mem_neighborFinset G v z₂).mp (hSsub hz₂S),
      (SimpleGraph.mem_neighborFinset G v z₃).mp (hSsub hz₃S)⟩
  · rintro ⟨z₁, z₂, z₃, ⟨h12, h13, h23⟩, ha1, ha2, ha3⟩
    let S : Finset V := {z₁, z₂, z₃}
    have hsub : S ⊆ G.neighborFinset v := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard : S.card = 3 := by simp [S, Finset.card_insert_of_notMem, h12, h13, h23]
    have hle := Finset.card_le_card hsub
    rw [hcard, SimpleGraph.card_neighborFinset_eq_degree] at hle
    exact hle

/-- `maxDegThreeSentence` defines `maxDegThreeClass`. -/
theorem foClass_maxDegThreeSentence : foClass maxDegThreeSentence = maxDegThreeClass := by
  funext G
  apply propext
  let := G.graph.structure
  rw [foClass_iff, maxDegThreeClass]
  unfold maxDegThreeSentence
  rw [models_alls_iff G.graph]
  simp only [realize_foldSupNonempty G.graph, BoundedFormula.realize_not, realize_adjAtom G.graph,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro hall v
    rw [card_neighborSet_le_three_iff]
    intro y₁ y₂ y₃ y₄
    have h := hall ![v, y₁, y₂, y₃, y₄]
    rcases h with h0 | ⟨ψ, hψ, hsat⟩
    · exact Or.inr (Or.inl h0)
    · rcases hψ with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl ((realize_eqAtom G.graph 1 2 _).mp hsat))
      · exact Or.inl (Or.inr (Or.inl ((realize_eqAtom G.graph 1 3 _).mp hsat)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ((realize_eqAtom G.graph 1 4 _).mp hsat))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ((realize_eqAtom G.graph 2 3 _).mp hsat)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ((realize_eqAtom G.graph 2 4 _).mp hsat))))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr ((realize_eqAtom G.graph 3 4 _).mp hsat))))))
      · exact Or.inr (Or.inl (by simpa [BoundedFormula.realize_not, realize_adjAtom G.graph]
          using hsat))
      · exact Or.inr (Or.inr (Or.inl (by
          simpa [BoundedFormula.realize_not, realize_adjAtom G.graph] using hsat)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by
          simpa [BoundedFormula.realize_not, realize_adjAtom G.graph] using hsat))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by
          simpa [BoundedFormula.realize_not, realize_adjAtom G.graph] using hsat))))
  · intro hdeg xs
    have h := (card_neighborSet_le_three_iff G.graph (xs 0)).mp (hdeg (xs 0))
      (xs 1) (xs 2) (xs 3) (xs 4)
    rcases h with (h12 | h13 | h14 | h23 | h24 | h34) | (ha1 | ha2 | ha3 | ha4)
    · exact Or.inr ⟨eqAtom 1 2, by simp, (realize_eqAtom G.graph 1 2 xs).mpr h12⟩
    · exact Or.inr ⟨eqAtom 1 3, by simp, (realize_eqAtom G.graph 1 3 xs).mpr h13⟩
    · exact Or.inr ⟨eqAtom 1 4, by simp, (realize_eqAtom G.graph 1 4 xs).mpr h14⟩
    · exact Or.inr ⟨eqAtom 2 3, by simp, (realize_eqAtom G.graph 2 3 xs).mpr h23⟩
    · exact Or.inr ⟨eqAtom 2 4, by simp, (realize_eqAtom G.graph 2 4 xs).mpr h24⟩
    · exact Or.inr ⟨eqAtom 3 4, by simp, (realize_eqAtom G.graph 3 4 xs).mpr h34⟩
    · exact Or.inl ha1
    · exact Or.inr ⟨(adjAtom 0 2).not, by simp,
        by simpa [BoundedFormula.realize_not, realize_adjAtom G.graph] using ha2⟩
    · exact Or.inr ⟨(adjAtom 0 3).not, by simp,
        by simpa [BoundedFormula.realize_not, realize_adjAtom G.graph] using ha3⟩
    · exact Or.inr ⟨(adjAtom 0 4).not, by simp,
        by simpa [BoundedFormula.realize_not, realize_adjAtom G.graph] using ha4⟩

/-- **Remark 4.5 (part 1)**: the class `C(3)` of 3-regular graphs has a `hom` query algorithm
(using the algorithm for `C(≤ 3)` together with `K₁` and `P₂ = K₂`). -/
theorem remark_4_5_hasHomAlgorithm : HasHomAlgorithm threeRegularClass := by
  classical
  have hle3 : HasHomAlgorithm maxDegThreeClass := by
    rw [← foClass_maxDegThreeSentence]
    exact theorem_4_4 (IsBoolCombOfUniversal.of_universal isUniversalFO_maxDegThreeSentence)
  rw [hasHomAlgorithm_iff] at hle3 ⊢
  obtain ⟨k, hk, F, Xle, hXle⟩ := hle3
  let F' : Fin (k + 2) → FinGraph :=
    Fin.snoc (Fin.snoc F (FinGraph.complete 1 Nat.zero_lt_one))
      (FinGraph.complete 2 (by omega))
  let X' : Set (Fin (k + 2) → ℕ) :=
    { v | (fun i : Fin k ↦ v i.castSucc.castSucc) ∈ Xle ∧
          v (Fin.last (k + 1)) = 3 * v (Fin.last k).castSucc }
  refine ⟨k + 2, by omega, F', X', fun G ↦ ?_⟩
  have hpref : (fun i : Fin k ↦ homCount (F' i.castSucc.castSucc).graph G.graph) =
      fun i : Fin k ↦ homCount (F i).graph G.graph := by
    funext i
    dsimp only [F']
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hK1 : homCount (F' (Fin.last k).castSucc).graph G.graph = G.n := by
    dsimp only [F']
    rw [Fin.snoc_castSucc, Fin.snoc_last]
    simpa [Nat.card_eq_fintype_card] using
      homCount_finGraph_complete_one_left G.graph Nat.zero_lt_one
  have hP2 : homCount (F' (Fin.last (k + 1))).graph G.graph = ∑ v : Fin G.n, G.graph.degree v := by
    dsimp only [F']
    rw [Fin.snoc_last]
    exact homCount_complete_two_left G.graph
  simp only [X', Set.mem_ofPred_eq, hpref, hK1, hP2, ← hXle G, maxDegThreeClass,
    threeRegularClass_iff]
  constructor
  · intro h3
    refine ⟨fun v ↦ by rw [h3 v], ?_⟩
    have hdeg : ∀ v : Fin G.n, G.graph.degree v = 3 := fun v ↦ by
      have hv := h3 v
      rwa [Nat.card_eq_fintype_card, G.graph.card_neighborSet_eq_degree] at hv
    simp [hdeg, mul_comm]
  · rintro ⟨hle, hsum⟩ v
    have hle' : ∀ u : Fin G.n, G.graph.degree u ≤ 3 := fun u ↦ by
      have hu := hle u
      rwa [Nat.card_eq_fintype_card, G.graph.card_neighborSet_eq_degree] at hu
    have hsum' : ∑ u : Fin G.n, G.graph.degree u = ∑ _u : Fin G.n, 3 := by
      simpa [mul_comm] using hsum
    have heq := (Finset.sum_eq_sum_iff_of_le (fun u _ ↦ hle' u)).mp hsum' v (Finset.mem_univ v)
    rw [Nat.card_eq_fintype_card, G.graph.card_neighborSet_eq_degree]
    exact heq

/-- Explicit `∀⁵ ∃³` first-order sentence defining 3-regular graphs (Remark 4.5). -/
noncomputable def threeRegularSentence : Language.graph.Sentence :=
  let maxPart : Language.graph.BoundedFormula Empty 8 :=
    ((eqAtom 1 2).not ⊓ (eqAtom 1 3).not ⊓ (eqAtom 1 4).not ⊓
      (eqAtom 2 3).not ⊓ (eqAtom 2 4).not ⊓ (eqAtom 3 4).not ⊓
      adjAtom 0 1 ⊓ adjAtom 0 2 ⊓ adjAtom 0 3 ⊓ adjAtom 0 4).not
  let minPart : Language.graph.BoundedFormula Empty 8 :=
    (eqAtom 5 6).not ⊓ (eqAtom 5 7).not ⊓ (eqAtom 6 7).not ⊓
      adjAtom 0 5 ⊓ adjAtom 0 6 ⊓ adjAtom 0 7
  ((maxPart ⊓ minPart).ex.ex.ex).alls

/-- **Remark 4.5 (part 2)**: the class `C(3)` of 3-regular graphs is FO-definable by
`threeRegularSentence`. -/
theorem remark_4_5_fo_definable : threeRegularClass = foClass threeRegularSentence := by
  funext G
  apply propext
  let := G.graph.structure
  rw [threeRegularClass_iff, foClass_iff]
  unfold threeRegularSentence
  rw [models_alls_iff G.graph]
  have hreal : ∀ (xs : Fin 5 → Fin G.n),
      ((((eqAtom 1 2).not ⊓ (eqAtom 1 3).not ⊓ (eqAtom 1 4).not ⊓
          (eqAtom 2 3).not ⊓ (eqAtom 2 4).not ⊓ (eqAtom 3 4).not ⊓
          adjAtom 0 1 ⊓ adjAtom 0 2 ⊓ adjAtom 0 3 ⊓ adjAtom 0 4).not ⊓
        ((eqAtom 5 6).not ⊓ (eqAtom 5 7).not ⊓ (eqAtom 6 7).not ⊓
          adjAtom 0 5 ⊓ adjAtom 0 6 ⊓ adjAtom 0 7)).ex.ex.ex).Realize Empty.elim xs ↔
      (¬ (xs 1 ≠ xs 2 ∧ xs 1 ≠ xs 3 ∧ xs 1 ≠ xs 4 ∧ xs 2 ≠ xs 3 ∧ xs 2 ≠ xs 4 ∧ xs 3 ≠ xs 4 ∧
          G.graph.Adj (xs 0) (xs 1) ∧ G.graph.Adj (xs 0) (xs 2) ∧
          G.graph.Adj (xs 0) (xs 3) ∧ G.graph.Adj (xs 0) (xs 4)) ∧
       ∃ z₁ z₂ z₃ : Fin G.n,
          (z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃) ∧
          (G.graph.Adj (xs 0) z₁ ∧ G.graph.Adj (xs 0) z₂ ∧ G.graph.Adj (xs 0) z₃)) := by
    intro xs
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      realize_eqAtom G.graph, realize_adjAtom G.graph]
    have hsnoc : ∀ (z₁ z₂ z₃ : Fin G.n),
        let ys : Fin 8 → Fin G.n :=
          Fin.snoc (α := fun _ ↦ Fin G.n)
            (Fin.snoc (α := fun _ ↦ Fin G.n) (Fin.snoc (α := fun _ ↦ Fin G.n) xs z₁) z₂) z₃
        ys 0 = xs 0 ∧ ys 1 = xs 1 ∧ ys 2 = xs 2 ∧ ys 3 = xs 3 ∧ ys 4 = xs 4 ∧
        ys 5 = z₁ ∧ ys 6 = z₂ ∧ ys 7 = z₃ := fun z₁ z₂ z₃ ↦
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    constructor
    · rintro ⟨z₁, z₂, z₃, hmax, hmin⟩
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hsnoc z₁ z₂ z₃
      rw [h0, h1, h2, h3, h4] at hmax
      rw [h0, h5, h6, h7] at hmin
      refine ⟨fun hc ↦ hmax ?_, ⟨z₁, z₂, z₃, ?_⟩⟩
      · tauto
      · tauto
    · rintro ⟨hmax, z₁, z₂, z₃, hmin⟩
      refine ⟨z₁, z₂, z₃, ?_, ?_⟩
      · obtain ⟨h0, h1, h2, h3, h4, _, _, _⟩ := hsnoc z₁ z₂ z₃
        rw [h0, h1, h2, h3, h4]
        intro hc; exact hmax (by tauto)
      · obtain ⟨h0, _, _, _, _, h5, h6, h7⟩ := hsnoc z₁ z₂ z₃
        rw [h0, h5, h6, h7]
        tauto
  simp only [hreal]
  constructor
  · intro h3 xs
    have hle := (card_neighborSet_le_three_iff G.graph (xs 0)).mp (by rw [h3 (xs 0)])
      (xs 1) (xs 2) (xs 3) (xs 4)
    have hge := (card_neighborSet_ge_three_iff G.graph (xs 0)).mp (by rw [h3 (xs 0)])
    exact ⟨by tauto, hge⟩
  · intro hall v
    have hle : Nat.card (G.graph.neighborSet v) ≤ 3 := by
      rw [card_neighborSet_le_three_iff]
      intro y₁ y₂ y₃ y₄
      have h := (hall ![v, y₁, y₂, y₃, y₄]).1
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      tauto
    have hge : 3 ≤ Nat.card (G.graph.neighborSet v) := by
      rw [card_neighborSet_ge_three_iff]
      exact (hall ![v, v, v, v, v]).2
    exact le_antisymm hle hge

/-- Helper: disjoint copies of `K₄` are 3-regular, while removing any single vertex destroys
3-regularity. -/
private lemma disjointCopy_K4_threeRegular (r : ℕ) (hr : 0 < r) :
    threeRegularClass ((FinGraph.complete 4 (by omega)).mulCopy r hr) := by
  classical
  let G := (FinGraph.complete 4 (by omega)).mulCopy r hr
  let e : G.graph ≃g disjointCopy r (completeGraph (Fin 4)) := FinGraph.isoMulCopy r hr _
  rw [threeRegularClass_iff]
  intro v
  have hcard : Nat.card (G.graph.neighborSet v) =
      Nat.card ((disjointCopy r (completeGraph (Fin 4))).neighborSet (e v)) := by
    refine Nat.card_congr
      { toFun := fun ⟨w, hw⟩ ↦ ⟨e w, e.map_rel_iff.mpr hw⟩
        invFun := fun ⟨w', hw'⟩ ↦ ⟨e.symm w', by
          have := e.symm.map_rel_iff.mpr hw'; simpa using this⟩
        left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.symm_apply_apply w)
        right_inv := fun ⟨w', _⟩ ↦ Subtype.ext (e.apply_symm_apply w') }
  rw [hcard, Nat.card_eq_fintype_card]
  rcases e v with ⟨i, x⟩
  have heq : (disjointCopy r (completeGraph (Fin 4))).neighborSet (i, x) ≃
      { y : Fin 4 // x ≠ y } :=
    { toFun := fun ⟨⟨j, y⟩, h⟩ ↦ ⟨y, h.2⟩
      invFun := fun ⟨y, hne⟩ ↦ ⟨⟨i, y⟩, ⟨rfl, hne⟩⟩
      left_inv := fun ⟨⟨j, y⟩, h⟩ ↦ Subtype.ext (Prod.ext h.1 rfl)
      right_inv := fun ⟨y, _⟩ ↦ rfl }
  rw [Fintype.card_congr heq]
  have hfin : Fintype.card { y : Fin 4 // x ≠ y } = (Finset.univ.erase x).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨y, hne⟩ ↦ ⟨y, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y⟩⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨y, (Finset.mem_erase.mp hy).1.symm⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hfin, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]

private lemma disjointCopy_K4_erase_not_threeRegular (r : ℕ) (hr : 0 < r)
    (w : Fin (((FinGraph.complete 4 (by omega)).mulCopy r hr).n)) :
    let G := (FinGraph.complete 4 (by omega)).mulCopy r hr
    let S : Set (Fin G.n) := { v | v ≠ w }
    ∀ [Nonempty S], ¬ threeRegularClass (FinGraph.ofSimpleGraph (G.graph.induce S)) := by
  classical
  intro G S hne h3
  rw [threeRegularClass_iff] at h3
  let e : G.graph ≃g disjointCopy r (completeGraph (Fin 4)) := FinGraph.isoMulCopy r hr _
  rcases h_ew : e w with ⟨iw, xw⟩
  let x' : Fin 4 := ⟨(xw.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
  have hx'ne : x' ≠ xw := by
    intro h
    have hv : (xw.val + 1) % 4 = xw.val := congrArg Fin.val h
    omega
  let u : Fin G.n := e.symm (iw, x')
  have huw : u ≠ w := by
    intro h
    have := congrArg e h
    rw [e.apply_symm_apply, h_ew] at this
    exact hx'ne (congrArg Prod.snd this)
  have huS : u ∈ S := huw
  let H := FinGraph.ofSimpleGraph (G.graph.induce S)
  let eH : H.graph ≃g G.graph.induce S := FinGraph.isoOfSimpleGraph _
  have hdeg3 := h3 (eH.symm ⟨u, huS⟩)
  have hcard : Nat.card (H.graph.neighborSet (eH.symm ⟨u, huS⟩)) =
      Nat.card ((G.graph.induce S).neighborSet ⟨u, huS⟩) := by
    refine Nat.card_congr
      { toFun := fun ⟨a, ha⟩ ↦ ⟨eH a, by simpa using eH.map_rel_iff.mpr ha⟩
        invFun := fun ⟨b, hb⟩ ↦ ⟨eH.symm b, eH.symm.map_rel_iff.mpr hb⟩
        left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (eH.symm_apply_apply a)
        right_inv := fun ⟨b, _⟩ ↦ Subtype.ext (eH.apply_symm_apply b) }
  rw [hcard, Nat.card_eq_fintype_card] at hdeg3
  have heq : (G.graph.induce S).neighborSet ⟨u, huS⟩ ≃ { y : Fin 4 // x' ≠ y ∧ y ≠ xw } :=
    { toFun := fun ⟨⟨v, hvS⟩, hadj⟩ ↦
        have hadj' : (disjointCopy r (completeGraph (Fin 4))).Adj (iw, x') (e v) := by
          have := e.map_rel_iff.mpr hadj
          simpa [u] using this
        ⟨(e v).2, hadj'.2, fun hy ↦ hvS (e.injective (by
          rw [h_ew]; exact Prod.ext hadj'.1.symm hy))⟩
      invFun := fun ⟨y, h1, h2⟩ ↦
        have hvS : e.symm (iw, y) ∈ S := fun hv ↦ h2 (by
          have := congrArg e hv; rw [e.apply_symm_apply, h_ew] at this
          exact congrArg Prod.snd this)
        ⟨⟨e.symm (iw, y), hvS⟩, by
          change G.graph.Adj (e.symm (iw, x')) (e.symm (iw, y))
          rw [← e.map_rel_iff, e.apply_symm_apply, e.apply_symm_apply]
          exact disjointCopy_adj.mpr ⟨rfl, h1⟩⟩
      left_inv := fun ⟨⟨v, hvS⟩, hadj⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        dsimp only
        have hadj' : (disjointCopy r (completeGraph (Fin 4))).Adj (iw, x') (e v) := by
          have := e.map_rel_iff.mpr hadj; simpa [u] using this
        have hpair : (iw, (e v).2) = e v := Prod.ext (disjointCopy_adj.mp hadj').1 rfl
        rw [hpair, e.symm_apply_apply]
      right_inv := fun ⟨y, _, _⟩ ↦ by
        apply Subtype.ext; simp [e.apply_symm_apply] }
  rw [Fintype.card_congr heq] at hdeg3
  have h2 : Fintype.card { y : Fin 4 // x' ≠ y ∧ y ≠ xw } = 2 := by
    have hfin : Fintype.card { y : Fin 4 // x' ≠ y ∧ y ≠ xw } =
        ((Finset.univ.erase x').erase xw).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨y, h1, h2⟩ ↦
            ⟨y, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1.symm, Finset.mem_univ y⟩⟩⟩
          invFun := fun ⟨y, hy⟩ ↦
            ⟨y, (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1.symm,
                (Finset.mem_erase.mp hy).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hfin, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx'ne.symm, Finset.mem_univ xw⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x'), Finset.card_univ, Fintype.card_fin]
  omega

/-- **Remark 4.5 (part 3, `∃*∀*` inexpressibility)**: `C(3)` is not definable by any `∃*∀*`
first-order sentence. -/
theorem remark_4_5_not_existsForall {φ : Language.graph.Sentence} (hφ : IsExistsForall φ) :
    threeRegularClass ≠ foClass φ := by
  classical
  obtain ⟨m, ψ, hψ, rfl⟩ := hφ
  intro hdef
  let r := m + 1
  have hr : 0 < r := Nat.succ_pos m
  let G := (FinGraph.complete 4 (by omega)).mulCopy r hr
  have hG3 : threeRegularClass G := disjointCopy_K4_threeRegular r hr
  have hGsat : foClass ψ.exs G := by rw [← hdef]; exact hG3
  rw [foClass_iff, models_exs_iff G.graph] at hGsat
  obtain ⟨u, hu⟩ := hGsat
  have hcardU : (Finset.univ.image u).card < G.n := by
    have h1 : (Finset.univ.image u).card ≤ m := by
      simpa using Finset.card_image_le (f := u) (s := Finset.univ)
    have hGn : G.n = (m + 1) * 4 := rfl
    omega
  have hne : (Finset.univ \ Finset.univ.image u).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin G.n)) ⊆ Finset.univ.image u :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨w, hw⟩ := hne
  have hw_not_mem : w ∉ Finset.univ.image u := (Finset.mem_sdiff.mp hw).2
  let S : Set (Fin G.n) := { v | v ≠ w }
  have hSnonempty : Nonempty S := by
    let w' : Fin G.n := ⟨(w.val + 1) % G.n, Nat.mod_lt _ G.hn⟩
    have hGn : 1 < G.n := by change 1 < (m + 1) * 4; omega
    refine ⟨⟨w', fun heq ↦ ?_⟩⟩
    have hv : (w.val + 1) % G.n = w.val := congrArg Fin.val heq
    have hlt := w.isLt
    by_cases h1 : w.val + 1 < G.n
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have h2 : w.val + 1 = G.n := by omega
      rw [h2, Nat.mod_self] at hv; omega
  let H := FinGraph.ofSimpleGraph (G.graph.induce S)
  let eH : H.graph ≃g G.graph.induce S := FinGraph.isoOfSimpleGraph _
  let emb : H.graph ↪g G.graph :=
    (SimpleGraph.Embedding.induce (G := G.graph) S).comp eH.toEmbedding
  have huS : ∀ i : Fin m, u i ∈ S := fun i hEq ↦
    hw_not_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hEq⟩)
  let uH : Fin m → Fin H.n := fun i ↦ eH.symm ⟨u i, huS i⟩
  have hcomp : emb.toLanguageEmbedding ∘ uH = u := by
    funext i
    rw [Function.comp_apply, SimpleGraph.Embedding.coe_toLanguageEmbedding]
    change (eH (eH.symm ⟨u i, huS i⟩)).1 = u i
    rw [eH.apply_symm_apply]
  have hHψ : @BoundedFormula.Realize _ (Fin H.n) H.graph.structure Empty m ψ Empty.elim uH := by
    let := H.graph.structure; let := G.graph.structure
    have hu' : ψ.Realize (emb.toLanguageEmbedding ∘ Empty.elim) (emb.toLanguageEmbedding ∘ uH) := by
      rw [hcomp, Subsingleton.elim (emb.toLanguageEmbedding ∘ Empty.elim) Empty.elim]
      exact hu
    exact hψ.realize_embedding emb.toLanguageEmbedding hu'
  have hHsat : foClass ψ.exs H := by
    rw [foClass_iff, models_exs_iff H.graph]
    exact ⟨uH, hHψ⟩
  have hH3 : threeRegularClass H := by rw [hdef]; exact hHsat
  exact disjointCopy_K4_erase_not_threeRegular r hr w hH3

/-- Every Boolean combination of universal sentences is preserved by deleting any vertex outside a
bounded witness set. -/
private lemma IsBoolCombOfUniversal.exists_invariant_witness
    {φ : Language.graph.Sentence} (hφ : IsBoolCombOfUniversal φ) :
    ∃ B : ℕ, ∀ {V : Type} (G : SimpleGraph V),
      ∃ S : Finset V, S.card ≤ B ∧
        ∀ (T : Finset V), S ⊆ T →
          ((let _ := (G.induce (T : Set V)).structure; (T : Set V) ⊨ φ) ↔
           (let _ := G.structure; V ⊨ φ)) := by
  classical
  induction hφ with
  | @of_universal ψ hU =>
    obtain ⟨B, hB⟩ := exists_refutation_witness_of_isUniversalFO hU
    refine ⟨B, fun {V} G ↦ ?_⟩
    by_cases hG : (let _ := G.structure; V ⊨ ψ)
    · refine ⟨∅, Nat.zero_le B, fun T _ ↦ ⟨fun _ ↦ hG, fun _ ↦ ?_⟩⟩
      exact hU.realize_sentence_of_embedding (SimpleGraph.Embedding.induce (G := G) (T : Set V)) hG
    · have hnot' : ¬ @BoundedFormula.Realize _ V G.structure Empty 0 ψ Empty.elim Fin.elim0 :=
        (models_iff_bdRealize G ψ).not.mp hG
      obtain ⟨S, hSc, hS⟩ := hB G Fin.elim0 hnot'
      refine ⟨S, hSc, fun T hST ↦ ⟨fun hT ↦ ?_, fun h ↦ False.elim (hG h)⟩⟩
      rw [models_iff_bdRealize] at hT
      have hsub : (fun i : Fin 0 ↦ (⟨Fin.elim0 i, Finset.mem_coe.mpr (Fin.elim0 i)⟩ :
          (T : Set V))) = Fin.elim0 := Subsingleton.elim _ _
      exact False.elim (hS T hST (fun i ↦ Fin.elim0 i) (by simpa [hsub] using hT))
  | @not ψ _ ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B, fun {V} G ↦ ?_⟩
    obtain ⟨S, hSc, hS⟩ := hB G
    refine ⟨S, hSc, fun T hST ↦ ?_⟩
    rw [models_not_iff (G.induce (T : Set V)) ψ, models_not_iff G ψ]
    exact not_congr (hS T hST)
  | @inf ψ₁ ψ₂ _ _ ih₁ ih₂ =>
    obtain ⟨B₁, hB₁⟩ := ih₁
    obtain ⟨B₂, hB₂⟩ := ih₂
    refine ⟨B₁ + B₂, fun {V} G ↦ ?_⟩
    obtain ⟨S₁, hS₁c, hS₁⟩ := hB₁ G
    obtain ⟨S₂, hS₂c, hS₂⟩ := hB₂ G
    refine ⟨S₁ ∪ S₂, le_trans (Finset.card_union_le S₁ S₂) (Nat.add_le_add hS₁c hS₂c),
      fun T hST ↦ ?_⟩
    rw [models_inf_iff (G.induce (T : Set V)) ψ₁ ψ₂, models_inf_iff G ψ₁ ψ₂]
    exact and_congr (hS₁ T (Finset.union_subset_iff.mp hST).1)
      (hS₂ T (Finset.union_subset_iff.mp hST).2)
  | @sup ψ₁ ψ₂ _ _ ih₁ ih₂ =>
    obtain ⟨B₁, hB₁⟩ := ih₁
    obtain ⟨B₂, hB₂⟩ := ih₂
    refine ⟨B₁ + B₂, fun {V} G ↦ ?_⟩
    obtain ⟨S₁, hS₁c, hS₁⟩ := hB₁ G
    obtain ⟨S₂, hS₂c, hS₂⟩ := hB₂ G
    refine ⟨S₁ ∪ S₂, le_trans (Finset.card_union_le S₁ S₂) (Nat.add_le_add hS₁c hS₂c),
      fun T hST ↦ ?_⟩
    rw [models_sup_iff (G.induce (T : Set V)) ψ₁ ψ₂, models_sup_iff G ψ₁ ψ₂]
    exact or_congr (hS₁ T (Finset.union_subset_iff.mp hST).1)
      (hS₂ T (Finset.union_subset_iff.mp hST).2)

/-- **Remark 4.5 (part 3, Boolean combination of universal sentences)**: `C(3)` is not definable by
any Boolean combination of universal FO sentences. -/
theorem remark_4_5_not_boolCombOfUniversal {φ : Language.graph.Sentence}
    (hφ : IsBoolCombOfUniversal φ) : threeRegularClass ≠ foClass φ := by
  classical
  obtain ⟨B, hB⟩ := hφ.exists_invariant_witness
  intro hdef
  let r := B + 1
  have hr : 0 < r := Nat.succ_pos B
  let G := (FinGraph.complete 4 (by omega)).mulCopy r hr
  have hG3 : threeRegularClass G := disjointCopy_K4_threeRegular r hr
  have hGsat : let _ := G.graph.structure; Fin G.n ⊨ φ := by
    have : foClass φ G := by rw [← hdef]; exact hG3
    exact foClass_iff.mp this
  obtain ⟨S, hSc, hS⟩ := hB G.graph
  have hne : (Finset.univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    have hGn : G.n = (B + 1) * 4 := rfl
    omega
  obtain ⟨w, hw⟩ := hne
  have hwS : w ∉ S := (Finset.mem_sdiff.mp hw).2
  let T : Finset (Fin G.n) := Finset.univ.erase w
  have hST : S ⊆ T := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hxw ↦ hwS (hxw ▸ hx), Finset.mem_univ x⟩
  have hTsat : let _ := (G.graph.induce (T : Set (Fin G.n))).structure; (T : Set (Fin G.n)) ⊨ φ :=
    (hS T hST).mpr hGsat
  have hTeq : ∀ v : Fin G.n, v ∈ (T : Set (Fin G.n)) ↔ v ≠ w := fun v ↦ by simp [T]
  have hneT : Nonempty (T : Set (Fin G.n)) := by
    have hcard : 0 < T.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
      change 0 < (B + 1) * 4 - 1; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
    exact ⟨⟨v, Finset.mem_coe.mpr hv⟩⟩
  have hneS : Nonempty ({ v : Fin G.n | v ≠ w } : Set (Fin G.n)) := by
    obtain ⟨⟨v, hv⟩⟩ := hneT
    exact ⟨⟨v, (hTeq v).mp hv⟩⟩
  let H := FinGraph.ofSimpleGraph (G.graph.induce { v : Fin G.n | v ≠ w })
  let eH : H.graph ≃g G.graph.induce { v : Fin G.n | v ≠ w } := FinGraph.isoOfSimpleGraph _
  let eTS : G.graph.induce (T : Set (Fin G.n)) ≃g G.graph.induce { v : Fin G.n | v ≠ w } :=
    { toEquiv := Equiv.subtypeEquivRight hTeq
      map_rel_iff' := Iff.rfl }
  have hHsat : foClass φ H := by
    rw [foClass_iff]
    exact (SimpleGraph.Iso.realize_sentence_iff (eH.trans eTS.symm) φ).mpr hTsat
  have hH3 : threeRegularClass H := by rw [hdef]; exact hHsat
  exact disjointCopy_K4_erase_not_threeRegular r hr w hH3

end Remark45ThreeRegular

end Papers.lipics_mfcs_2022_32
