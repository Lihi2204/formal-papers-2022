module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Amarilli, "Uniform Reliability for
   Unbounded Homomorphism-Closed Graph Queries", arXiv:2209.11177,
   https://arxiv.org/abs/2209.11177. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Finite.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Sort

/-!
# Relational Graph Instances, Homomorphism-Closed Queries, and Uniform Reliability

Formalizes Section 2 of Antoine Amarilli, *"Uniform Reliability for Unbounded Homomorphism-Closed
Graph Queries"* (`arXiv:2209.11177`):

* Binary relational signatures `σ`, facts `R(a, b)` (unary when `a = b`, binary when `a ≠ b`),
  finite `σ`-instances (`DBInstance σ := Finset (Fact σ)`), active domains (`dom`), subinstances,
  homomorphisms (`IsHom`, `HasHom`), and isomorphisms (`IsIso`) (`prelim.tex:5–30`).
* General arity-at-most-two signatures `(σ₁, σ₂)` combining explicit unary relations `U(a)` and
  binary relations `R(a, b)`, together with the query- and subinstance-preserving encoding into the
  all-binary signature `σ₁ ⊕ σ₂` (`prelim.tex:6–20`).
* Boolean queries, homomorphism closure (`Query.IsHomClosed`), monotonicity, subinstance-minimal
  models (`Query.IsSubinstanceMinimal`), equivalence to a union of conjunctive queries
  (`Query.IsEquivalentToUCQ`), unboundedness (`Query.IsUnbounded`, infinitely many isomorphism
  classes of subinstance-minimal models), and the equivalence between unboundedness, non-UCQ
  expressibility, and arbitrarily large subinstance-minimal models (`prelim.tex:31–65`).
* Uniform reliability `uniformReliability Q` (`UR(Q)`) and probabilistic query evaluation
  `pqe Q` (`PQE(Q)`), including `pqe Q I (fun _ ↦ 1/2) * 2 ^ |I| = uniformReliability Q I`
  (`prelim.tex:66–96`), and polynomial-time Turing-machine encodings `encFact`, `encDBInstance`,
  and `encArityTwoInstance`.
-/

public section

namespace Papers.arxiv_2209_11177

open Turing.MultiTapeTM

/-! ### Section 2: Facts, instances, domains, and homomorphisms -/

/-- A binary relational fact `R(a, b)` over signature `σ` with constants `a, b : ℕ`
(`prelim.tex:9–10`). -/
@[ext]
structure Fact (σ : Type) where
  /-- Relation symbol `R ∈ σ`. -/
  rel : σ
  /-- First constant `a`. -/
  fst : ℕ
  /-- Second constant `b`. -/
  snd : ℕ
  deriving DecidableEq, Repr

/-- A fact `R(a, b)` is unary if `a = b` (`prelim.tex:19`). -/
@[expose]
def Fact.IsUnary {σ : Type} (F : Fact σ) : Prop :=
  F.fst = F.snd

/-- A fact `R(a, b)` is binary if `a ≠ b` (`prelim.tex:19–20`). -/
@[expose]
def Fact.IsBinary {σ : Type} (F : Fact σ) : Prop :=
  F.fst ≠ F.snd

instance instDecidableFactIsUnary {σ : Type} (F : Fact σ) : Decidable F.IsUnary :=
  inferInstanceAs (Decidable (F.fst = F.snd))

instance instDecidableFactIsBinary {σ : Type} (F : Fact σ) : Decidable F.IsBinary :=
  inferInstanceAs (Decidable (F.fst ≠ F.snd))

/-- The finite set `{a, b}` of constants occurring in `F = R(a, b)`. -/
def Fact.elems {σ : Type} (F : Fact σ) : Finset ℕ :=
  {F.fst, F.snd}

/-- Predicate stating that constant `x` occurs in fact `F = R(a, b)`. -/
@[expose]
def Fact.Uses {σ : Type} (F : Fact σ) (x : ℕ) : Prop :=
  x = F.fst ∨ x = F.snd

instance instDecidableFactUses {σ : Type} (F : Fact σ) (x : ℕ) : Decidable (F.Uses x) :=
  inferInstanceAs (Decidable (x = F.fst ∨ x = F.snd))

/-- `F.Uses x` holds iff `x ∈ F.elems`. -/
@[simp]
theorem Fact.mem_elems {σ : Type} (F : Fact σ) (x : ℕ) : x ∈ F.elems ↔ F.Uses x := by
  simp [Fact.elems, Fact.Uses]

/-- Characterization of `Fact.Uses` in terms of `F.fst` and `F.snd`. -/
theorem Fact.uses_iff {σ : Type} {F : Fact σ} {x : ℕ} :
    F.Uses x ↔ x = F.fst ∨ x = F.snd :=
  Iff.rfl

/-- Characterization of `Fact.Uses` on an explicit constructor `⟨R, a, b⟩`. -/
theorem Fact.uses_mk {σ : Type} (R : σ) (a b x : ℕ) :
    (Fact.mk R a b).Uses x ↔ x = a ∨ x = b :=
  Iff.rfl

/-- Every fact uses its first constant. -/
@[simp]
theorem Fact.uses_fst {σ : Type} (F : Fact σ) : F.Uses F.fst :=
  Or.inl rfl

/-- Every fact uses its second constant. -/
@[simp]
theorem Fact.uses_snd {σ : Type} (F : Fact σ) : F.Uses F.snd :=
  Or.inr rfl

/-- Apply a renaming of constants `h : ℕ → ℕ` to a fact `R(a, b) ↦ R(h a, h b)`. -/
@[expose, simps]
def Fact.map {σ : Type} (h : ℕ → ℕ) (F : Fact σ) : Fact σ :=
  ⟨F.rel, h F.fst, h F.snd⟩

/-- Action of `Fact.map` on an explicit constructor `⟨R, a, b⟩`. -/
@[simp]
theorem Fact.map_mk {σ : Type} (h : ℕ → ℕ) (R : σ) (a b : ℕ) :
    (Fact.mk R a b).map h = ⟨R, h a, h b⟩ :=
  rfl

@[simp]
theorem Fact.map_id {σ : Type} (F : Fact σ) : F.map id = F := by
  cases F; rfl

@[simp]
theorem Fact.map_comp {σ : Type} (g h : ℕ → ℕ) (F : Fact σ) :
    (F.map h).map g = F.map (g ∘ h) := by
  cases F; rfl

theorem Fact.map_congr {σ : Type} {g h : ℕ → ℕ} {F : Fact σ}
    (h1 : g F.fst = h F.fst) (h2 : g F.snd = h F.snd) : F.map g = F.map h := by
  ext <;> simp [h1, h2]

/-- A finite `σ`-instance is a finite set of facts over `σ` (`prelim.tex:9–10`). -/
abbrev DBInstance (σ : Type) : Type :=
  Finset (Fact σ)

/-- The active domain `dom(I)` of an instance `I`: all constants occurring in facts of `I`
(`prelim.tex:22`). -/
def dom {σ : Type} (I : DBInstance σ) : Finset ℕ :=
  I.biUnion Fact.elems

/-- Characterization of membership in `dom I`. -/
theorem mem_dom {σ : Type} {I : DBInstance σ} {x : ℕ} :
    x ∈ dom I ↔ ∃ F ∈ I, F.Uses x := by
  simp [dom]

theorem fst_mem_dom {σ : Type} {I : DBInstance σ} {F : Fact σ} (hF : F ∈ I) :
    F.fst ∈ dom I :=
  mem_dom.mpr ⟨F, hF, Or.inl rfl⟩

theorem snd_mem_dom {σ : Type} {I : DBInstance σ} {F : Fact σ} (hF : F ∈ I) :
    F.snd ∈ dom I :=
  mem_dom.mpr ⟨F, hF, Or.inr rfl⟩

/-- If `I' ⊆ I`, then `dom I' ⊆ dom I` (`prelim.tex:28–29`). -/
@[gcongr]
theorem dom_mono {σ : Type} {I' I : DBInstance σ} (h : I' ⊆ I) : dom I' ⊆ dom I :=
  Finset.biUnion_subset_biUnion_of_subset_left Fact.elems h

/-- Domain cardinality is at most `2 * |I|`. -/
theorem card_dom_le_two_mul {σ : Type} (I : DBInstance σ) : (dom I).card ≤ 2 * I.card := by
  calc (dom I).card
      ≤ ∑ F ∈ I, F.elems.card := Finset.card_biUnion_le
    _ ≤ ∑ _F ∈ I, 2 := Finset.sum_le_sum fun F _ ↦ Finset.card_le_two
    _ = 2 * I.card := by simp [Nat.mul_comm]

/-- A fresh constant strictly greater than every constant in `dom I`. -/
def freshBase {σ : Type} (I : DBInstance σ) : ℕ :=
  (dom I).sup id + 1

/-- `freshBase I` is always strictly positive. -/
theorem freshBase_pos {σ : Type} (I : DBInstance σ) : 0 < freshBase I :=
  Nat.succ_pos _

/-- Every constant `x ∈ dom I` is strictly smaller than `freshBase I`. -/
theorem lt_freshBase_of_mem_dom {σ : Type} {I : DBInstance σ} {x : ℕ} (hx : x ∈ dom I) :
    x < freshBase I :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)

/-- `freshBase` is monotone with respect to instance inclusion. -/
@[gcongr]
theorem freshBase_mono {σ : Type} {J I : DBInstance σ} (h : J ⊆ I) :
    freshBase J ≤ freshBase I :=
  Nat.succ_le_succ (Finset.sup_mono (dom_mono h))

/-- Any `x ≥ freshBase I` lies outside `dom I`. -/
theorem notMem_dom_of_freshBase_le {σ : Type} {I : DBInstance σ} {x : ℕ}
    (hx : freshBase I ≤ x) : x ∉ dom I :=
  fun hmem ↦ (lt_freshBase_of_mem_dom hmem).not_ge hx

/-- No fact of `I` uses a constant `x ≥ freshBase I`. -/
theorem not_uses_of_freshBase_le {σ : Type} {I : DBInstance σ} {F : Fact σ} {x : ℕ}
    (hF : F ∈ I) (hx : freshBase I ≤ x) : ¬ F.Uses x :=
  fun hu ↦ notMem_dom_of_freshBase_le hx (mem_dom.mpr ⟨F, hF, hu⟩)

/-- `h : ℕ → ℕ` is a homomorphism from `I` to `I'`: every fact `R(a, b) ∈ I` maps to
`R(h a, h b) ∈ I'` (which automatically maps `dom I` into `dom I'`, `prelim.tex:22–25`). -/
@[expose]
def IsHom {σ : Type} (I I' : DBInstance σ) (h : ℕ → ℕ) : Prop :=
  ∀ ⦃F : Fact σ⦄, F ∈ I → F.map h ∈ I'

/-- Every homomorphism from `I` to `I'` maps `dom I` into `dom I'`. -/
theorem IsHom.maps_dom {σ : Type} {I I' : DBInstance σ} {h : ℕ → ℕ} (hh : IsHom I I' h)
    {x : ℕ} (hx : x ∈ dom I) : h x ∈ dom I' := by
  obtain ⟨F, hF, rfl | rfl⟩ := mem_dom.mp hx
  · exact fst_mem_dom (hh hF)
  · exact snd_mem_dom (hh hF)

/-- Existence of a homomorphism from `I` to `I'` (`prelim.tex:22–25`). -/
@[expose]
def HasHom {σ : Type} (I I' : DBInstance σ) : Prop :=
  ∃ h : ℕ → ℕ, IsHom I I' h

/-- Equivalence with the restricted domain-to-domain definition `h : dom(I) → dom(I')` of
`prelim.tex:23–25`. -/
theorem hasHom_iff_domFun {σ : Type} (I I' : DBInstance σ) :
    HasHom I I' ↔
      ∃ h : {x // x ∈ dom I} → {y // y ∈ dom I'},
        ∀ (F : Fact σ) (hF : F ∈ I),
          (⟨F.rel, (h ⟨F.fst, fst_mem_dom hF⟩).1, (h ⟨F.snd, snd_mem_dom hF⟩).1⟩ : Fact σ) ∈
            I' := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨fun x ↦ ⟨h x.1, hh.maps_dom x.2⟩, fun F hF ↦ hh hF⟩
  · rintro ⟨h, hh⟩
    refine ⟨fun x ↦ if hx : x ∈ dom I then (h ⟨x, hx⟩).1 else 0, fun F hF ↦ ?_⟩
    simp only [Fact.map, fst_mem_dom hF, snd_mem_dom hF, ↓reduceDIte]
    exact hh F hF

@[refl]
theorem HasHom.refl {σ : Type} (I : DBInstance σ) : HasHom I I :=
  ⟨id, fun _ hF ↦ hF⟩

theorem HasHom.of_subset {σ : Type} {I I' : DBInstance σ} (h : I ⊆ I') : HasHom I I' :=
  ⟨id, fun _ hF ↦ h hF⟩

theorem HasHom.trans {σ : Type} {I₁ I₂ I₃ : DBInstance σ}
    (h₁₂ : HasHom I₁ I₂) (h₂₃ : HasHom I₂ I₃) : HasHom I₁ I₃ := by
  obtain ⟨f, hf⟩ := h₁₂
  obtain ⟨g, hg⟩ := h₂₃
  exact ⟨g ∘ f, fun _ hF ↦ by simpa using hg (hf hF)⟩

theorem IsHom.image_subset {σ : Type} [DecidableEq σ] {I I' : DBInstance σ} {h : ℕ → ℕ}
    (hh : IsHom I I' h) : I.image (Fact.map h) ⊆ I' := by
  intro G hG
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG
  exact hh hF

theorem hasHom_image {σ : Type} [DecidableEq σ] (I : DBInstance σ) (h : ℕ → ℕ) :
    HasHom I (I.image (Fact.map h)) :=
  ⟨h, fun _ hF ↦ Finset.mem_image_of_mem _ hF⟩

/-- Two instances `I` and `I'` are isomorphic if there is a bijection `dom I → dom I'` mapping the
facts of `I` onto the facts of `I'`. -/
@[expose]
def IsIso {σ : Type} (I I' : DBInstance σ) : Prop :=
  ∃ (f g : ℕ → ℕ), IsHom I I' f ∧ IsHom I' I g ∧
    (∀ x ∈ dom I, g (f x) = x) ∧ (∀ y ∈ dom I', f (g y) = y)

@[refl]
theorem IsIso.refl {σ : Type} (I : DBInstance σ) : IsIso I I :=
  ⟨id, id, fun _ h ↦ h, fun _ h ↦ h, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

@[symm]
theorem IsIso.symm {σ : Type} {I I' : DBInstance σ} (h : IsIso I I') : IsIso I' I := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := h
  exact ⟨g, f, hg, hf, hfg, hgf⟩

@[trans]
theorem IsIso.trans {σ : Type} {I₁ I₂ I₃ : DBInstance σ}
    (h₁₂ : IsIso I₁ I₂) (h₂₃ : IsIso I₂ I₃) : IsIso I₁ I₃ := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hgf₁, hfg₁⟩ := h₁₂
  obtain ⟨f₂, g₂, hf₂, hg₂, hgf₂, hfg₂⟩ := h₂₃
  refine ⟨f₂ ∘ f₁, g₁ ∘ g₂, fun _ hF ↦ by simpa using hf₂ (hf₁ hF),
    fun _ hF ↦ by simpa using hg₁ (hg₂ hF),
    fun x hx ↦ by simp [hgf₂ _ (hf₁.maps_dom hx), hgf₁ _ hx],
    fun z hz ↦ by simp [hfg₁ _ (hg₂.maps_dom hz), hfg₂ _ hz]⟩

theorem IsIso.hasHom {σ : Type} {I I' : DBInstance σ} (h : IsIso I I') : HasHom I I' :=
  let ⟨f, _, hf, _, _, _⟩ := h
  ⟨f, hf⟩

theorem IsIso.card_eq {σ : Type} {I I' : DBInstance σ} (h : IsIso I I') : I.card = I'.card := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := h
  refine Finset.card_bij (fun F _ ↦ F.map f) (fun F hF ↦ hf hF)
    (fun F₁ h₁ F₂ h₂ (heq : F₁.map f = F₂.map f) ↦ ?_) (fun G hG ↦ ?_)
  · have hrel : F₁.rel = F₂.rel := congrArg (fun F ↦ F.rel) heq
    have hfst : F₁.fst = F₂.fst := by
      rw [← hgf F₁.fst (fst_mem_dom h₁), ← hgf F₂.fst (fst_mem_dom h₂)]
      exact congrArg (fun F ↦ g F.fst) heq
    have hsnd : F₁.snd = F₂.snd := by
      rw [← hgf F₁.snd (snd_mem_dom h₁), ← hgf F₂.snd (snd_mem_dom h₂)]
      exact congrArg (fun F ↦ g F.snd) heq
    exact Fact.ext hrel hfst hsnd
  · refine ⟨G.map g, hg hG, Fact.ext rfl (hfg G.fst (fst_mem_dom hG))
      (hfg G.snd (snd_mem_dom hG))⟩

/-- Setoid of `σ`-instances modulo constant-renaming isomorphism. -/
def instIsoSetoid (σ : Type) : Setoid (DBInstance σ) where
  r := IsIso
  iseqv := ⟨IsIso.refl, IsIso.symm, IsIso.trans⟩

/-! ### Queries, homomorphism closure, minimal models, UCQs, and unboundedness -/

/-- A Boolean query over a binary relational signature `σ` (`prelim.tex:32`). Queries need not be
computable or decidable (`prelim.tex:70–74`). -/
abbrev Query (σ : Type) : Type :=
  DBInstance σ → Prop

/-- A query `Q` is homomorphism-closed if `Q I` and a homomorphism `I → I'` imply `Q I'`
(`prelim.tex:33–35`). -/
@[expose]
def Query.IsHomClosed {σ : Type} (Q : Query σ) : Prop :=
  ∀ ⦃I I' : DBInstance σ⦄, Q I → HasHom I I' → Q I'

/-- Every homomorphism-closed query is monotone under subinstances (`prelim.tex:42–45`). -/
theorem Query.IsHomClosed.mono {σ : Type} {Q : Query σ} (hQ : Q.IsHomClosed)
    {I I' : DBInstance σ} (hI : Q I) (hsub : I ⊆ I') : Q I' :=
  hQ hI (HasHom.of_subset hsub)

/-- Every homomorphism-closed query is invariant under isomorphism. -/
theorem Query.IsHomClosed.iff_of_isIso {σ : Type} {Q : Query σ} (hQ : Q.IsHomClosed)
    {I I' : DBInstance σ} (hiso : IsIso I I') : Q I ↔ Q I' :=
  ⟨fun h ↦ hQ h hiso.hasHom, fun h ↦ hQ h hiso.symm.hasHom⟩

/-- `I` is a subinstance-minimal model of `Q` if `Q I` holds and no strict subinstance `J ⊂ I`
satisfies `Q` (`prelim.tex:51–52`). -/
@[expose]
def Query.IsSubinstanceMinimal {σ : Type} (Q : Query σ) (I : DBInstance σ) : Prop :=
  Q I ∧ ∀ ⦃J : DBInstance σ⦄, J ⊂ I → ¬ Q J

/-- Every model `I` of `Q` contains a subinstance-minimal model `J ⊆ I`. -/
theorem Query.exists_subinstanceMinimal {σ : Type} {Q : Query σ} {I : DBInstance σ}
    (hI : Q I) : ∃ J ⊆ I, Q.IsSubinstanceMinimal J := by
  classical
  have haux : ∀ (n : ℕ) (K : DBInstance σ), K.card = n → Q K →
      ∃ J ⊆ K, Q.IsSubinstanceMinimal J := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hcard hK
      by_cases hmin : ∀ J, J ⊂ K → ¬ Q J
      · exact ⟨K, Finset.Subset.rfl, hK, hmin⟩
      · push Not at hmin
        obtain ⟨K', hssub, hK'⟩ := hmin
        obtain ⟨J, hJK', hJmin⟩ := ih K'.card (hcard ▸ Finset.card_lt_card hssub) K' rfl hK'
        exact ⟨J, hJK'.trans hssub.subset, hJmin⟩
  exact haux I.card I rfl hI

/-- Subinstance-minimality is preserved under instance isomorphism for homomorphism-closed
queries. -/
theorem Query.IsHomClosed.isSubinstanceMinimal_of_isIso {σ : Type} {Q : Query σ}
    (hQ : Q.IsHomClosed) {I I' : DBInstance σ} (hmin : Q.IsSubinstanceMinimal I)
    (hiso : IsIso I I') : Q.IsSubinstanceMinimal I' := by
  classical
  have hcard := hiso.card_eq
  refine ⟨(hQ.iff_of_isIso hiso).mp hmin.1, fun J' hJ' hQJ' ↦ ?_⟩
  obtain ⟨_, g, _, hg, _, _⟩ := hiso
  have hsub : J'.image (Fact.map g) ⊆ I :=
    (Finset.image_subset_image hJ'.subset).trans hg.image_subset
  have hlt : (J'.image (Fact.map g)).card < I.card :=
    Finset.card_image_le.trans_lt (hcard.symm ▸ Finset.card_lt_card hJ')
  have hssub : J'.image (Fact.map g) ⊂ I :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hlt.ne (congrArg Finset.card heq)⟩
  exact hmin.2 hssub (hQ hQJ' (hasHom_image J' g))

/-- A query `Q` is equivalent to a union of conjunctive queries (UCQ) if there exists a finite set
of finite pattern instances `𝒮` such that `Q I` holds iff some `K ∈ 𝒮` maps homomorphically to `I`
(`intro.tex:81–82`, `prelim.tex:58–64`). -/
@[expose]
def Query.IsEquivalentToUCQ {σ : Type} (Q : Query σ) : Prop :=
  ∃ 𝒮 : Finset (DBInstance σ), ∀ I : DBInstance σ, Q I ↔ ∃ K ∈ 𝒮, HasHom K I

/-- A query `Q` is unbounded if it has infinitely many subinstance-minimal models up to constant
renaming (`prelim.tex:54–55`). -/
def Query.IsUnbounded {σ : Type} (Q : Query σ) : Prop :=
  {q : Quotient (instIsoSetoid σ) | ∃ I, Quotient.mk (instIsoSetoid σ) I = q ∧
    Q.IsSubinstanceMinimal I}.Infinite

private def boundedUniverse (σ : Type) [Fintype σ] [DecidableEq σ] (m : ℕ) : DBInstance σ :=
  (Finset.univ ×ˢ (Finset.range m ×ˢ Finset.range m)).image fun t ↦ ⟨t.1, t.2.1, t.2.2⟩

private lemma exists_isIso_subset_boundedUniverse {σ : Type} [Fintype σ] [DecidableEq σ]
    (I : DBInstance σ) : ∃ K ∈ (boundedUniverse σ (2 * I.card)).powerset, IsIso I K := by
  classical
  have hdom : (dom I).card ≤ 2 * I.card := card_dom_le_two_mul I
  let e : {x // x ∈ dom I} ≃ Fin (dom I).card :=
    (Fintype.equivFin {x // x ∈ dom I}).trans (Equiv.cast (by rw [Fintype.card_coe]))
  let f : ℕ → ℕ := fun x ↦ if hx : x ∈ dom I then (e ⟨x, hx⟩).val else 0
  let g : ℕ → ℕ := fun y ↦ if hy : y < (dom I).card then (e.symm ⟨y, hy⟩).1 else 0
  have hgf : ∀ x ∈ dom I, g (f x) = x := fun x hx ↦ by
    have hlt := (e ⟨x, hx⟩).isLt
    simp only [f, hx, ↓reduceDIte, g, hlt, Fin.eta, Equiv.symm_apply_apply]
  let K : DBInstance σ := I.image (Fact.map f)
  have hf : IsHom I K f := fun _ hF ↦ Finset.mem_image_of_mem _ hF
  have hg : IsHom K I g := by
    intro G hG
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG
    have hmap : (F.map f).map g = F :=
      Fact.ext rfl (hgf F.fst (fst_mem_dom hF)) (hgf F.snd (snd_mem_dom hF))
    rwa [hmap]
  have hfg : ∀ y ∈ dom K, f (g y) = y := by
    intro y hy
    obtain ⟨G, hG, huse⟩ := mem_dom.mp hy
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG
    rcases huse with rfl | rfl
    · simp only [Fact.map_fst, hgf F.fst (fst_mem_dom hF)]
    · simp only [Fact.map_snd, hgf F.snd (snd_mem_dom hF)]
  have hKsub : K ⊆ boundedUniverse σ (2 * I.card) := by
    intro G hG
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG
    have h1 : f F.fst < 2 * I.card := by
      simp only [f, fst_mem_dom hF, ↓reduceDIte]
      exact (e _).isLt.trans_le hdom
    have h2 : f F.snd < 2 * I.card := by
      simp only [f, snd_mem_dom hF, ↓reduceDIte]
      exact (e _).isLt.trans_le hdom
    refine Finset.mem_image.mpr ⟨(F.rel, (f F.fst, f F.snd)), ?_, rfl⟩
    simp [h1, h2]
  exact ⟨K, Finset.mem_powerset.mpr hKsub, f, g, hf, hg, hgf, hfg⟩

/-- Over a finite binary signature `σ`, a query `Q` is unbounded iff it has subinstance-minimal
models of arbitrarily large cardinality. -/
theorem Query.isUnbounded_iff_forall_exists_minimal_card_gt {σ : Type} [Finite σ]
    {Q : Query σ} :
    Q.IsUnbounded ↔ ∀ B : ℕ, ∃ I : DBInstance σ, Q.IsSubinstanceMinimal I ∧ B < I.card := by
  classical
  let _ := Fintype.ofFinite σ
  constructor
  · intro hinf B
    classical
    by_contra hle
    push Not at hle
    let S : Finset (Quotient (instIsoSetoid σ)) :=
      ((boundedUniverse σ (2 * B)).powerset).image (Quotient.mk (instIsoSetoid σ))
    refine hinf (S.finite_toSet.subset ?_)
    rintro _ ⟨I, rfl, hmin⟩
    have hcard : I.card ≤ B := hle I hmin
    obtain ⟨K, hKmem, hiso⟩ := exists_isIso_subset_boundedUniverse I
    have hKsub : K ⊆ boundedUniverse σ (2 * B) := by
      refine (Finset.mem_powerset.mp hKmem).trans fun G hG ↦ ?_
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hG
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at ht
      exact Finset.mem_image.mpr ⟨t, by simp; omega, rfl⟩
    exact Finset.mem_coe.mpr <| Finset.mem_image.mpr
      ⟨K, Finset.mem_powerset.mpr hKsub, Quotient.sound hiso.symm⟩
  · intro hB hfin
    classical
    let cardQ : Quotient (instIsoSetoid σ) → ℕ :=
      Quotient.lift Finset.card fun _ _ h ↦ IsIso.card_eq h
    let B : ℕ := hfin.toFinset.sup cardQ
    obtain ⟨I, hmin, hgt⟩ := hB B
    have hmem : Quotient.mk (instIsoSetoid σ) I ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr ⟨I, rfl, hmin⟩
    have hle : I.card ≤ B := Finset.le_sup (f := cardQ) hmem
    omega

/-- Over a finite binary signature `σ`, a homomorphism-closed query is unbounded iff it is not
equivalent to a union of conjunctive queries (`intro.tex:81–82`, `prelim.tex:63–64`). -/
theorem Query.isUnbounded_iff_not_isEquivalentToUCQ {σ : Type} [Finite σ]
    {Q : Query σ} (hQ : Q.IsHomClosed) :
    Q.IsUnbounded ↔ ¬ Q.IsEquivalentToUCQ := by
  classical
  let _ := Fintype.ofFinite σ
  rw [Query.isUnbounded_iff_forall_exists_minimal_card_gt]
  constructor
  · rintro hB ⟨𝒮, h𝒮⟩
    let B : ℕ := 𝒮.sup Finset.card
    obtain ⟨I, hmin, hgt⟩ := hB B
    obtain ⟨K, hKmem, h, hh⟩ := (h𝒮 I).mp hmin.1
    have hsub : K.image (Fact.map h) ⊆ I := hh.image_subset
    have hKcard : (K.image (Fact.map h)).card ≤ B :=
      Finset.card_image_le.trans (Finset.le_sup (f := Finset.card) hKmem)
    have hssub : K.image (Fact.map h) ⊂ I :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by rw [heq] at hKcard; omega⟩
    have hQK : Q K := (h𝒮 K).mpr ⟨K, hKmem, HasHom.refl K⟩
    exact hmin.2 hssub (hQ hQK (hasHom_image K h))
  · intro hnotUCQ
    by_contra hnotB
    push Not at hnotB
    obtain ⟨B, hB⟩ := hnotB
    classical
    let 𝒮 : Finset (DBInstance σ) :=
      (boundedUniverse σ (2 * B)).powerset.filter fun K ↦ Q.IsSubinstanceMinimal K
    refine hnotUCQ ⟨𝒮, fun I ↦ ?_⟩
    constructor
    · intro hQI
      obtain ⟨J, hJI, hJmin⟩ := Query.exists_subinstanceMinimal hQI
      have hJcard : J.card ≤ B := hB J hJmin
      obtain ⟨K, hKpow, hiso⟩ := exists_isIso_subset_boundedUniverse J
      have hKsub : K ∈ (boundedUniverse σ (2 * B)).powerset := by
        rw [Finset.mem_powerset] at hKpow ⊢
        refine hKpow.trans fun G hG ↦ ?_
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hG
        simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at ht
        exact Finset.mem_image.mpr ⟨t, by simp; omega, rfl⟩
      have hKmin : Q.IsSubinstanceMinimal K := hQ.isSubinstanceMinimal_of_isIso hJmin hiso
      exact ⟨K, Finset.mem_filter.mpr ⟨hKsub, hKmin⟩,
        hiso.symm.hasHom.trans (HasHom.of_subset hJI)⟩
    · rintro ⟨K, hK, hhom⟩
      exact hQ (Finset.mem_filter.mp hK).2.1 hhom

/-! ### Uniform reliability (UR), probabilistic query evaluation (PQE), and encodings -/

/-- **Uniform reliability** `UR(Q)`: given a `σ`-instance `I`, returns the exact number of
subinstances `I' ⊆ I` satisfying `Q`, i.e. `|{I' ⊆ I | I' ⊨ Q}|` (`prelim.tex:67–70`). -/
@[expose] noncomputable def uniformReliability {σ : Type} (Q : Query σ) (I : DBInstance σ) : ℕ := by
  classical
  exact (I.powerset.filter fun I' ↦ Q I').card

/-- `uniformReliability Q I` equals the cardinality of `I.powerset.filter Q`. -/
theorem uniformReliability_eq_card_filter {σ : Type} (Q : Query σ) (I : DBInstance σ)
    [DecidablePred Q] :
    uniformReliability Q I = (I.powerset.filter fun I' ↦ Q I').card := by
  unfold uniformReliability
  congr 1
  ext
  simp

/-- Indicator-sum expansion of `uniformReliability Q I` over `I.powerset`. -/
theorem uniformReliability_eq_sum_powerset {σ : Type} (Q : Query σ) (I : DBInstance σ) :
    uniformReliability Q I =
      by
        classical
        exact ∑ I' ∈ I.powerset, if Q I' then 1 else 0 := by
  rw [uniformReliability, Finset.card_filter]

/-- Exact upper bound: `uniformReliability Q I ≤ 2 ^ I.card`. -/
theorem uniformReliability_le_two_pow {σ : Type} (Q : Query σ) (I : DBInstance σ) :
    uniformReliability Q I ≤ 2 ^ I.card := by
  classical
  simpa [uniformReliability] using
    Finset.card_filter_le I.powerset (fun I' ↦ Q I')

/-- Binary bit-size bound: `(uniformReliability Q I).size ≤ I.card + 1`. -/
theorem size_uniformReliability_le {σ : Type} (Q : Query σ) (I : DBInstance σ) :
    (uniformReliability Q I).size ≤ I.card + 1 := by
  refine Nat.size_le.mpr ?_
  calc uniformReliability Q I ≤ 2 ^ I.card := uniformReliability_le_two_pow Q I
    _ < 2 ^ (I.card + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)

/-- **Probabilistic query evaluation** `PQE(Q)`: given an instance `I` and independent rational
tuple probabilities `π : Fact σ → ℚ`, returns
`∑_{I' ⊆ I, I' ⊨ Q} (∏_{F ∈ I'} π F) * (∏_{F ∈ I \ I'} (1 - π F))` (`prelim.tex:78–87`). -/
noncomputable def pqe {σ : Type} [DecidableEq σ] (Q : Query σ) (I : DBInstance σ)
    (π : Fact σ → ℚ) : ℚ := by
  classical
  exact ∑ I' ∈ I.powerset with Q I', (∏ F ∈ I', π F) * (∏ F ∈ I \ I', (1 - π F))

/-- `UR(Q)` is the special case of `PQE(Q)` with constant tuple probability `1 / 2`, multiplied by
`2 ^ |I|` (`prelim.tex:89–90`). -/
theorem pqe_half_mul_two_pow {σ : Type} [DecidableEq σ] (Q : Query σ) (I : DBInstance σ) :
    pqe Q I (fun _ ↦ (1 / 2 : ℚ)) * (2 : ℚ) ^ I.card = (uniformReliability Q I : ℚ) := by
  classical
  simp only [pqe, uniformReliability, Finset.prod_const, one_div]
  have hsub : ((1 : ℚ) - (2 : ℚ)⁻¹) = (2 : ℚ)⁻¹ := by norm_num
  rw [Finset.sum_mul]
  calc ∑ I' ∈ I.powerset.filter (fun I' ↦ Q I'),
        ((2 : ℚ)⁻¹ ^ I'.card * ((1 : ℚ) - (2 : ℚ)⁻¹) ^ (I \ I').card) * (2 : ℚ) ^ I.card
      = ∑ _ ∈ I.powerset.filter (fun I' ↦ Q I'), (1 : ℚ) := by
        refine Finset.sum_congr rfl fun I' hI' ↦ ?_
        have hsub' : I' ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hI').1
        rw [hsub, ← pow_add, add_comm I'.card, Finset.card_sdiff_add_card_eq_card hsub', inv_pow,
          inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
    _ = ((I.powerset.filter fun I' ↦ Q I').card : ℚ) := by simp

/-- Binary encoding of facts `Fact σ` as `(rel, (fst, snd))`. -/
@[expose] noncomputable def encFact (σ : Type) [Finite σ] : Fact σ ↪ List Bool where
  toFun F := encPair (encFinite σ) (encPair encNat encNat) (F.rel, (F.fst, F.snd))
  inj' F₁ F₂ h := by
    have hp := (encPair (encFinite σ) (encPair encNat encNat)).injective h
    exact Fact.ext (congrArg Prod.fst hp)
      (congrArg (Prod.fst ∘ Prod.snd) hp) (congrArg (Prod.snd ∘ Prod.snd) hp)

/-- Constructing a fact from polynomial-time components is polynomial-time. -/
theorem computableInPolyTime_factMk {σ α : Type} [Finite σ] {encA : α ↪ List Bool}
    {r : α → σ} {x y : α → ℕ}
    (hr : ComputableInPolyTime r encA (encFinite σ))
    (hx : ComputableInPolyTime x encA encNat)
    (hy : ComputableInPolyTime y encA encNat) :
    ComputableInPolyTime (fun a ↦ (⟨r a, x a, y a⟩ : Fact σ)) encA (encFact σ) :=
  (hr.prod (hx.prod hy)).of_enc_eq fun _ ↦ rfl

private noncomputable def factKey {σ : Type} [Finite σ] (F : Fact σ) : ℕ × (ℕ × ℕ) :=
  let _ := Fintype.ofFinite σ
  ((Fintype.equivFin σ F.rel).val, (F.fst, F.snd))

private lemma factKey_injective {σ : Type} [Finite σ] : Function.Injective (factKey (σ := σ)) := by
  let _ := Fintype.ofFinite σ
  intro F₁ F₂ h
  have hr : F₁.rel = F₂.rel :=
    (Fintype.equivFin σ).injective (Fin.ext (congrArg Prod.fst h))
  exact Fact.ext hr (congrArg (Prod.fst ∘ Prod.snd) h) (congrArg (Prod.snd ∘ Prod.snd) h)

private noncomputable def factLt {σ : Type} [Finite σ] (F G : Fact σ) : Bool :=
  let a := factKey F
  let b := factKey G
  if a.1 ≠ b.1 then decide (a.1 < b.1)
  else if a.2.1 ≠ b.2.1 then decide (a.2.1 < b.2.1)
  else decide (a.2.2 < b.2.2)

private noncomputable def factLe {σ : Type} [Finite σ] (F G : Fact σ) : Prop :=
  F = G ∨ factLt F G = true

private lemma factLt_irrefl {σ : Type} [Finite σ] (F : Fact σ) : factLt F F = false := by
  simp [factLt]

private lemma factLt_trans {σ : Type} [Finite σ] {F G H : Fact σ}
    (h₁ : factLt F G = true) (h₂ : factLt G H = true) : factLt F H = true := by
  unfold factLt at h₁ h₂ ⊢
  dsimp only at h₁ h₂ ⊢
  split_ifs at h₁ h₂ ⊢ <;> simp_all <;> omega

private lemma factLt_trichotomy {σ : Type} [Finite σ] (F G : Fact σ) :
    factLt F G = true ∨ F = G ∨ factLt G F = true := by
  by_cases h : F = G
  · exact Or.inr (Or.inl h)
  · have hkey : factKey F ≠ factKey G := fun hk ↦ h (factKey_injective hk)
    unfold factLt
    dsimp only
    rcases lt_trichotomy (factKey F).1 (factKey G).1 with h1 | h1 | h1
    · exact Or.inl (by simp [h1, h1.ne])
    · rcases lt_trichotomy (factKey F).2.1 (factKey G).2.1 with h2 | h2 | h2
      · exact Or.inl (by simp [h1, h2, h2.ne])
      · rcases lt_trichotomy (factKey F).2.2 (factKey G).2.2 with h3 | h3 | h3
        · exact Or.inl (by simp [h1, h2, h3])
        · exfalso; apply hkey; ext <;> assumption
        · exact Or.inr (Or.inr (by simp [h1, h2, h3]))
      · exact Or.inr (Or.inr (by simp [h1, h2, h2.ne]))
    · exact Or.inr (Or.inr (by simp [h1, h1.ne]))

private noncomputable local instance instFactLeDecidable {σ : Type} [Finite σ] [DecidableEq σ] :
    DecidableRel (factLe (σ := σ)) :=
  fun F G ↦ inferInstanceAs (Decidable (F = G ∨ factLt F G = true))

private local instance instFactLeTrans {σ : Type} [Finite σ] :
    IsTrans (Fact σ) factLe where
  trans _ _ _ h₁ h₂ := by
    rcases h₁ with rfl | h₁
    · exact h₂
    · rcases h₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr (factLt_trans h₁ h₂)

private local instance instFactLeAntisymm {σ : Type} [Finite σ] :
    Std.Antisymm (factLe (σ := σ)) where
  antisymm F G h₁ h₂ := by
    rcases h₁ with rfl | h₁
    · rfl
    · rcases h₂ with rfl | h₂
      · rfl
      · have := factLt_trans h₁ h₂
        rw [factLt_irrefl] at this
        cases this

private local instance instFactLeTotal {σ : Type} [Finite σ] :
    Std.Total (factLe (σ := σ)) where
  total F G := by
    rcases factLt_trichotomy F G with h | rfl | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr h)

/-- Canonical duplicate-free sorted binary encoding of finite `σ`-instances `DBInstance σ`. -/
noncomputable def encDBInstance (σ : Type) [Finite σ] [DecidableEq σ] :
    DBInstance σ ↪ List Bool where
  toFun I := encList (encFact σ) (I.sort factLe)
  inj' I₁ I₂ h := by
    have hsort : I₁.sort factLe = I₂.sort factLe := (encList (encFact σ)).injective h
    ext F
    rw [← Finset.mem_sort factLe, hsort, Finset.mem_sort factLe]

private noncomputable def insertFactSorted {σ : Type} [Finite σ]
    (acc : List (Fact σ)) (F : Fact σ) : List (Fact σ) :=
  (acc.filter fun G ↦ factLt G F) ++ [F] ++ (acc.filter fun G ↦ factLt F G)

private noncomputable def canonFactList {σ : Type} [Finite σ] (l : List (Fact σ)) :
    List (Fact σ) :=
  l.foldl insertFactSorted []

private lemma pairwise_insertFactSorted {σ : Type} [Finite σ] {acc : List (Fact σ)}
    (hacc : acc.Pairwise (fun a b ↦ factLt a b = true)) (F : Fact σ) :
    (insertFactSorted acc F).Pairwise (fun a b ↦ factLt a b = true) := by
  unfold insertFactSorted
  rw [List.append_assoc, List.pairwise_append]
  refine ⟨hacc.filter _, List.pairwise_cons.mpr ⟨fun b hb ↦ (List.mem_filter.mp hb).2,
    hacc.filter _⟩, fun a ha b hb ↦ ?_⟩
  have ha' : factLt a F = true := (List.mem_filter.mp ha).2
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact ha'
  · exact factLt_trans ha' (List.mem_filter.mp hb').2

private lemma nodup_of_pairwise_factLt {σ : Type} [Finite σ] {l : List (Fact σ)}
    (hl : l.Pairwise (fun a b ↦ factLt a b = true)) : l.Nodup :=
  hl.imp fun h heq ↦ by rw [heq, factLt_irrefl] at h; cases h

private lemma mem_insertFactSorted {σ : Type} [Finite σ] (acc : List (Fact σ)) (F G : Fact σ) :
    G ∈ insertFactSorted acc F ↔ G = F ∨ G ∈ acc := by
  simp only [insertFactSorted, List.mem_append, List.mem_filter, List.mem_singleton]
  constructor
  · rintro ((⟨hG, _⟩ | rfl) | ⟨hG, _⟩)
    · exact Or.inr hG
    · exact Or.inl rfl
    · exact Or.inr hG
  · rintro (rfl | hG)
    · exact Or.inl (Or.inr rfl)
    · rcases factLt_trichotomy G F with h | rfl | h
      · exact Or.inl (Or.inl ⟨hG, h⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hG, h⟩

private lemma canonFactList_eq_sort {σ : Type} [Finite σ] [DecidableEq σ] (l : List (Fact σ)) :
    canonFactList l = l.toFinset.sort factLe := by
  have hfold : ∀ (xs acc : List (Fact σ)),
      acc.Pairwise (fun a b ↦ factLt a b = true) →
      (xs.foldl insertFactSorted acc).Pairwise (fun a b ↦ factLt a b = true) ∧
        ∀ G, G ∈ xs.foldl insertFactSorted acc ↔ G ∈ acc ∨ G ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc hacc; exact ⟨hacc, fun G ↦ by simp⟩
    | cons x xs ih =>
      intro acc hacc
      obtain ⟨hpw, hmem⟩ := ih (insertFactSorted acc x) (pairwise_insertFactSorted hacc x)
      refine ⟨hpw, fun G ↦ ?_⟩
      rw [List.foldl_cons, hmem, mem_insertFactSorted, List.mem_cons]
      tauto
  obtain ⟨hpw, hmem⟩ := hfold l [] List.Pairwise.nil
  have hpw_le : (canonFactList l).Pairwise factLe := hpw.imp fun h ↦ Or.inr h
  have hnodup : (canonFactList l).Nodup := nodup_of_pairwise_factLt hpw
  have hperm : List.Perm (canonFactList l) (l.toFinset.sort factLe) :=
    (List.perm_ext_iff_of_nodup hnodup (l.toFinset.sort_nodup factLe)).mpr fun G ↦ by
      rw [Finset.mem_sort, List.mem_toFinset]
      simpa [canonFactList] using hmem G
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Std.Antisymm.antisymm _ _ h1 h2)
    hpw_le (l.toFinset.pairwise_sort factLe)

private lemma computableInPolyTime_factLt (σ : Type) [Finite σ] :
    ComputableInPolyTime (fun p : Fact σ × Fact σ ↦ factLt p.1 p.2)
      (encPair (encFact σ) (encFact σ)) encBool := by
  let _ := Fintype.ofFinite σ
  have hraw : ComputableInPolyTime (fun F : Fact σ ↦ (F.rel, (F.fst, F.snd)))
      (encFact σ) (encPair (encFinite σ) (encPair encNat encNat)) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hrel : ComputableInPolyTime (fun F : Fact σ ↦ (Fintype.equivFin σ F.rel).val)
      (encFact σ) encUnary :=
    (ComputableInPolyTime.of_finite (fun r : σ ↦ (Fintype.equivFin σ r).val)).comp
      ((ComputableInPolyTime.fst (encFinite σ) (encPair encNat encNat)).comp hraw)
  have hfst : ComputableInPolyTime Fact.fst (encFact σ) encNat :=
    ((ComputableInPolyTime.fst encNat encNat).comp
      (ComputableInPolyTime.snd (encFinite σ) (encPair encNat encNat))).comp hraw
  have hsnd : ComputableInPolyTime Fact.snd (encFact σ) encNat :=
    ((ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.snd (encFinite σ) (encPair encNat encNat))).comp hraw
  have p1 := ComputableInPolyTime.fst (encFact σ) (encFact σ)
  have p2 := ComputableInPolyTime.snd (encFact σ) (encFact σ)
  have r1 := hrel.comp p1; have r2 := hrel.comp p2
  have x1 := hfst.comp p1; have x2 := hfst.comp p2
  have y1 := hsnd.comp p1; have y2 := hsnd.comp p2
  have hreq := ComputableInPolyTime.unary_eq' r1 r2
  have hrlt := ComputableInPolyTime.unary_lt' r1 r2
  have hxeq := ComputableInPolyTime.decide_eq' x1 x2
  have hxlt := ComputableInPolyTime.binary_lt' x1 x2
  have hylt := ComputableInPolyTime.binary_lt' y1 y2
  refine (hreq.ite' (hxeq.ite' hylt hxlt) hrlt).of_enc_eq fun ⟨F, G⟩ ↦ ?_
  unfold factLt factKey
  by_cases hr : (Fintype.equivFin σ F.rel).val = (Fintype.equivFin σ G.rel).val
  · by_cases hx : F.fst = G.fst <;> simp [hr, hx]
  · simp [hr]

/-- Deduplicating and sorting any `List (Fact σ)` into its `DBInstance σ` is computable in
polynomial time. -/
theorem computableInPolyTime_toDBInstance {σ : Type} [Finite σ] [DecidableEq σ] :
    ComputableInPolyTime (fun l : List (Fact σ) ↦ (l.toFinset : DBInstance σ))
      (encList (encFact σ)) (encDBInstance σ) := by
  have hstep : ComputableInPolyTime
      (fun p : List (Fact σ) × Fact σ ↦ insertFactSorted p.1 p.2)
      (encPair (encList (encFact σ)) (encFact σ)) (encList (encFact σ)) := by
    unfold insertFactSorted
    have hacc := ComputableInPolyTime.fst (encList (encFact σ)) (encFact σ)
    have hF := ComputableInPolyTime.snd (encList (encFact σ)) (encFact σ)
    have ht1 : ComputableInPolyTime
        (fun q : (List (Fact σ) × Fact σ) × Fact σ ↦ factLt q.2 q.1.2)
        (encPair (encPair (encList (encFact σ)) (encFact σ)) (encFact σ)) encBool :=
      ((computableInPolyTime_factLt σ).comp
        ((ComputableInPolyTime.snd (encPair (encList (encFact σ)) (encFact σ)) (encFact σ)).prod
          (hF.comp (ComputableInPolyTime.fst _ _)))).of_enc_eq fun _ ↦ rfl
    have ht2 : ComputableInPolyTime
        (fun q : (List (Fact σ) × Fact σ) × Fact σ ↦ factLt q.1.2 q.2)
        (encPair (encPair (encList (encFact σ)) (encFact σ)) (encFact σ)) encBool :=
      ((computableInPolyTime_factLt σ).comp
        ((hF.comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd (encPair (encList (encFact σ)) (encFact σ))
            (encFact σ)))).of_enc_eq fun _ ↦ rfl
    have hlt1 := ComputableInPolyTime.filterWithInput (test := fun p G ↦ factLt G p.2) hacc ht1
    have hlt2 := ComputableInPolyTime.filterWithInput (test := fun p G ↦ factLt p.2 G) hacc ht2
    have hsing := (ComputableInPolyTime.cons (encFact σ)).comp
      (hF.prod (ComputableInPolyTime.const []))
    exact (ComputableInPolyTime.listAppend (encFact σ)).comp
      (((ComputableInPolyTime.listAppend (encFact σ)).comp (hlt1.prod hsing)).prod hlt2)
  have hcanon : ComputableInPolyTime (canonFactList (σ := σ))
      (encList (encFact σ)) (encList (encFact σ)) := by
    unfold canonFactList
    refine ComputableInPolyTime.foldl'
      (encA := encFact σ) (encL := encList (encFact σ)) (encB := encList (encFact σ))
      ComputableInPolyTime.id' (ComputableInPolyTime.const []) hstep
      (B := fun l ↦ (encList (encFact σ) l).length *
        (2 * (encList (encFact σ) l).length + 2))
      (by
        refine PolyBounded.of_forall_le 4 2 fun l ↦ ?_
        set N := (encList (encFact σ) l).length
        calc N * (2 * N + 2) ≤ 4 * N * N := by
              by_cases hN : N = 0
              · rw [hN]
              · have : 2 * N + 2 ≤ 4 * N := by omega
                calc N * (2 * N + 2) ≤ N * (4 * N) := Nat.mul_le_mul_left N this
                  _ = 4 * N * N := by ring
          _ ≤ 4 * (N + 1) ^ 2 := by
              rw [Nat.pow_two, Nat.mul_assoc]
              exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (by omega)))
      fun l i _ ↦ ?_
    set N := (encList (encFact σ) l).length
    set acc := (l.take i).foldl insertFactSorted []
    have hacc_eq : acc = (l.take i).toFinset.sort factLe := canonFactList_eq_sort (l.take i)
    have hlen : acc.length ≤ N := by
      rw [hacc_eq, Finset.length_sort]
      exact (List.toFinset_card_le (l.take i)).trans
        ((List.length_take_le' i l).trans (length_le_length_encList _ l))
    have hmem : ∀ F ∈ acc, (encFact σ F).length ≤ N := by
      intro F hF
      rw [hacc_eq, Finset.mem_sort, List.mem_toFinset] at hF
      exact length_le_encList_of_mem (encFact σ) (List.mem_of_mem_take hF)
    have hlist_bound : ∀ (xs : List (Fact σ)), (∀ F ∈ xs, (encFact σ F).length ≤ N) →
        (encList (encFact σ) xs).length ≤ xs.length * (2 * N + 2) := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons x xs ih =>
        intro h
        have hx := h x List.mem_cons_self
        have hxs := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
        simp only [encList_cons, List.length_append, length_frame, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul]
        omega
    exact (hlist_bound acc hmem).trans (Nat.mul_le_mul_right _ hlen)
  exact hcanon.of_enc_eq fun l ↦ congrArg (encList (encFact σ)) (canonFactList_eq_sort l).symm

/-- Canonical duplicate-free sorted list representation of a `DBInstance σ`. -/
noncomputable def instanceToList {σ : Type} [Finite σ] [DecidableEq σ]
    (I : DBInstance σ) : List (Fact σ) :=
  I.sort factLe

@[simp]
theorem mem_instanceToList {σ : Type} [Finite σ] [DecidableEq σ] (I : DBInstance σ) (F : Fact σ) :
    F ∈ instanceToList I ↔ F ∈ I :=
  Finset.mem_sort factLe

theorem nodup_instanceToList {σ : Type} [Finite σ] [DecidableEq σ] (I : DBInstance σ) :
    (instanceToList I).Nodup :=
  I.sort_nodup factLe

@[simp]
theorem length_instanceToList {σ : Type} [Finite σ] [DecidableEq σ] (I : DBInstance σ) :
    (instanceToList I).length = I.card :=
  I.length_sort factLe

/-- Recovering the underlying sorted list of facts from `encDBInstance σ` is polynomial-time. -/
theorem computableInPolyTime_instanceToList (σ : Type) [Finite σ] [DecidableEq σ] :
    ComputableInPolyTime (instanceToList (σ := σ))
      (encDBInstance σ) (encList (encFact σ)) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Cardinality of a `DBInstance σ` is computable in polynomial time in unary. -/
theorem computableInPolyTime_instanceCard {σ : Type} [Finite σ] [DecidableEq σ] :
    ComputableInPolyTime (fun I : DBInstance σ ↦ I.card) (encDBInstance σ) encUnary :=
  ((ComputableInPolyTime.length (encFact σ)).comp
    (computableInPolyTime_instanceToList σ)).of_enc_eq fun I ↦
    congrArg encUnary (length_instanceToList I).symm

/-! ### General arity-at-most-two signatures (unary + binary relations, `prelim.tex:6–20`) -/

/-- A fact over a general arity-at-most-two signature with unary relation symbols `σ₁` and binary
relation symbols `σ₂` (`prelim.tex:6–18`). -/
inductive ArityTwoFact (σ₁ σ₂ : Type) : Type
  /-- A unary fact `U(a)` for `U ∈ σ₁`. -/
  | unary (rel : σ₁) (arg : ℕ)
  /-- A binary fact `R(a, b)` for `R ∈ σ₂`. -/
  | binary (rel : σ₂) (fst snd : ℕ)
  deriving DecidableEq, Repr

/-- Apply a constant renaming `h : ℕ → ℕ` to an `ArityTwoFact`. -/
def ArityTwoFact.map {σ₁ σ₂ : Type} (h : ℕ → ℕ) : ArityTwoFact σ₁ σ₂ → ArityTwoFact σ₁ σ₂
  | .unary U a => .unary U (h a)
  | .binary R a b => .binary R (h a) (h b)

/-- A finite instance over a general arity-two signature `(σ₁, σ₂)`. -/
abbrev ArityTwoInstance (σ₁ σ₂ : Type) : Type :=
  Finset (ArityTwoFact σ₁ σ₂)

/-- Active domain of a general arity-two instance. -/
def arityTwoDom {σ₁ σ₂ : Type} (I : ArityTwoInstance σ₁ σ₂) : Finset ℕ :=
  I.biUnion fun
    | .unary _ a => {a}
    | .binary _ a b => {a, b}

/-- Homomorphism existence between general arity-two instances. -/
def ArityTwoHasHom {σ₁ σ₂ : Type} (I I' : ArityTwoInstance σ₁ σ₂) : Prop :=
  ∃ h : ℕ → ℕ, ∀ F ∈ I, F.map h ∈ I'

/-- Isomorphism between general arity-two instances. -/
def ArityTwoIsIso {σ₁ σ₂ : Type} (I I' : ArityTwoInstance σ₁ σ₂) : Prop :=
  ∃ f g : ℕ → ℕ, (∀ F ∈ I, F.map f ∈ I') ∧ (∀ G ∈ I', G.map g ∈ I) ∧
    (∀ x ∈ arityTwoDom I, g (f x) = x) ∧ (∀ y ∈ arityTwoDom I', f (g y) = y)

/-- Boolean query over a general arity-two signature `(σ₁, σ₂)`. -/
abbrev ArityTwoQuery (σ₁ σ₂ : Type) : Type :=
  ArityTwoInstance σ₁ σ₂ → Prop

/-- Homomorphism closure of a general arity-two query. -/
def ArityTwoQuery.IsHomClosed {σ₁ σ₂ : Type} (Q : ArityTwoQuery σ₁ σ₂) : Prop :=
  ∀ ⦃I I'⦄, Q I → ArityTwoHasHom I I' → Q I'

/-- Subinstance-minimal model of a general arity-two query. -/
def ArityTwoQuery.IsSubinstanceMinimal {σ₁ σ₂ : Type} (Q : ArityTwoQuery σ₁ σ₂)
    (I : ArityTwoInstance σ₁ σ₂) : Prop :=
  Q I ∧ ∀ ⦃J⦄, J ⊂ I → ¬ Q J

/-- UCQ equivalence of a general arity-two query. -/
def ArityTwoQuery.IsEquivalentToUCQ {σ₁ σ₂ : Type} (Q : ArityTwoQuery σ₁ σ₂) : Prop :=
  ∃ 𝒮 : Finset (ArityTwoInstance σ₁ σ₂),
    ∀ I : ArityTwoInstance σ₁ σ₂, Q I ↔ ∃ K ∈ 𝒮, ArityTwoHasHom K I

/-- Unboundedness of a general arity-two query (not equivalent to a UCQ, or equivalently having
subinstance-minimal models of arbitrarily large cardinality). -/
def ArityTwoQuery.IsUnbounded {σ₁ σ₂ : Type} (Q : ArityTwoQuery σ₁ σ₂) : Prop :=
  ¬ Q.IsEquivalentToUCQ

/-- Uniform reliability `UR(Q)` of a general arity-two query `Q`. -/
noncomputable def arityTwoUniformReliability {σ₁ σ₂ : Type} (Q : ArityTwoQuery σ₁ σ₂)
    (I : ArityTwoInstance σ₁ σ₂) : ℕ := by
  classical
  exact (I.powerset.filter fun I' ↦ Q I').card

theorem arityTwoUniformReliability_le_two_pow {σ₁ σ₂ : Type} (Q : ArityTwoQuery σ₁ σ₂)
    (I : ArityTwoInstance σ₁ σ₂) : arityTwoUniformReliability Q I ≤ 2 ^ I.card := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_powerset I)

/-- Encode a general arity-two fact into an all-binary fact over `σ₁ ⊕ σ₂`, mapping `U(a)` to
`(inl U)(a, a)` and `R(a, b)` to `(inr R)(a, b)` (`prelim.tex:13–18`). -/
@[expose]
def ArityTwoFact.toBinary {σ₁ σ₂ : Type} : ArityTwoFact σ₁ σ₂ → Fact (σ₁ ⊕ σ₂)
  | .unary U a => ⟨.inl U, a, a⟩
  | .binary R a b => ⟨.inr R, a, b⟩

/-- Partial inverse decoding `(inl U)(a, a) ↦ some (U(a))`, ignoring off-diagonal `(inl U)(a, b)`
with `a ≠ b`, and decoding `(inr R)(a, b) ↦ some (R(a, b))` (`prelim.tex:15–18`). -/
@[expose]
def ArityTwoFact.ofBinary? {σ₁ σ₂ : Type} (F : Fact (σ₁ ⊕ σ₂)) : Option (ArityTwoFact σ₁ σ₂) :=
  match F.rel with
  | .inl U => if F.fst = F.snd then some (.unary U F.fst) else none
  | .inr R => some (.binary R F.fst F.snd)

/-- Binary encoding of a unary `ArityTwoFact`. -/
@[simp]
theorem ArityTwoFact.toBinary_unary {σ₁ σ₂ : Type} (U : σ₁) (a : ℕ) :
    (ArityTwoFact.unary U a : ArityTwoFact σ₁ σ₂).toBinary = ⟨.inl U, a, a⟩ :=
  rfl

/-- Binary encoding of a binary `ArityTwoFact`. -/
@[simp]
theorem ArityTwoFact.toBinary_binary {σ₁ σ₂ : Type} (R : σ₂) (a b : ℕ) :
    (ArityTwoFact.binary R a b : ArityTwoFact σ₁ σ₂).toBinary = ⟨.inr R, a, b⟩ :=
  rfl

/-- Diagonal `inl U` facts decode to `some (.unary U a)`. -/
@[simp]
theorem ArityTwoFact.ofBinary?_inl_self {σ₁ σ₂ : Type} (U : σ₁) (a : ℕ) :
    ArityTwoFact.ofBinary? (σ₂ := σ₂) ⟨.inl U, a, a⟩ = some (.unary U a) := by
  simp [ofBinary?]

/-- Off-diagonal `inl U` facts decode to `none`. -/
theorem ArityTwoFact.ofBinary?_inl_of_ne {σ₁ σ₂ : Type} {U : σ₁} {a b : ℕ} (h : a ≠ b) :
    ArityTwoFact.ofBinary? (σ₂ := σ₂) ⟨.inl U, a, b⟩ = none := by
  simp [ofBinary?, h]

/-- `inr R` facts decode to `some (.binary R a b)`. -/
@[simp]
theorem ArityTwoFact.ofBinary?_inr {σ₁ σ₂ : Type} (R : σ₂) (a b : ℕ) :
    ArityTwoFact.ofBinary? (σ₁ := σ₁) ⟨.inr R, a, b⟩ = some (.binary R a b) :=
  rfl

@[simp]
theorem ArityTwoFact.ofBinary?_toBinary {σ₁ σ₂ : Type} (F : ArityTwoFact σ₁ σ₂) :
    ArityTwoFact.ofBinary? F.toBinary = some F := by
  cases F <;> simp

theorem ArityTwoFact.toBinary_injective {σ₁ σ₂ : Type} :
    Function.Injective (ArityTwoFact.toBinary (σ₁ := σ₁) (σ₂ := σ₂)) := fun F G h ↦ by
  have := congrArg ArityTwoFact.ofBinary? h
  simpa using this

/-- Encode an `ArityTwoInstance σ₁ σ₂` as a `DBInstance (σ₁ ⊕ σ₂)`. -/
@[expose]
def encodeArityTwoInstance {σ₁ σ₂ : Type} [DecidableEq σ₁] [DecidableEq σ₂]
    (I : ArityTwoInstance σ₁ σ₂) : DBInstance (σ₁ ⊕ σ₂) :=
  I.image ArityTwoFact.toBinary

/-- Membership in `encodeArityTwoInstance I`. -/
theorem mem_encodeArityTwoInstance {σ₁ σ₂ : Type} [DecidableEq σ₁] [DecidableEq σ₂]
    {I : ArityTwoInstance σ₁ σ₂} {G : Fact (σ₁ ⊕ σ₂)} :
    G ∈ encodeArityTwoInstance I ↔ ∃ f ∈ I, f.toBinary = G :=
  Finset.mem_image

/-- Decode a `DBInstance (σ₁ ⊕ σ₂)` to an `ArityTwoInstance σ₁ σ₂`, ignoring off-diagonal facts in
`inl U` (`prelim.tex:15–18`). -/
def decodeArityTwoInstance {σ₁ σ₂ : Type} [DecidableEq σ₁] [DecidableEq σ₂]
    (J : DBInstance (σ₁ ⊕ σ₂)) : ArityTwoInstance σ₁ σ₂ :=
  J.biUnion fun F ↦ match ArityTwoFact.ofBinary? F with
    | some f => {f}
    | none => ∅

theorem mem_decodeArityTwoInstance {σ₁ σ₂ : Type} [DecidableEq σ₁] [DecidableEq σ₂]
    {J : DBInstance (σ₁ ⊕ σ₂)} {f : ArityTwoFact σ₁ σ₂} :
    f ∈ decodeArityTwoInstance J ↔ ∃ G ∈ J, ArityTwoFact.ofBinary? G = some f := by
  simp only [decodeArityTwoInstance, Finset.mem_biUnion]
  constructor
  · rintro ⟨G, hG, hm⟩
    cases h : ArityTwoFact.ofBinary? G with
    | none => simp only [h, Finset.notMem_empty] at hm
    | some g =>
      simp only [h, Finset.mem_singleton] at hm
      exact ⟨G, hG, hm ▸ h⟩
  · rintro ⟨G, hG, h⟩
    exact ⟨G, hG, by simp [h]⟩

@[simp]
theorem decode_encodeArityTwoInstance {σ₁ σ₂ : Type} [DecidableEq σ₁] [DecidableEq σ₂]
    (I : ArityTwoInstance σ₁ σ₂) : decodeArityTwoInstance (encodeArityTwoInstance I) = I := by
  ext f
  simp [mem_decodeArityTwoInstance, encodeArityTwoInstance]

/-- Lift an `ArityTwoQuery σ₁ σ₂` to a binary `Query (σ₁ ⊕ σ₂)` (`prelim.tex:15–18`). -/
@[expose]
def ArityTwoQuery.toBinaryQuery {σ₁ σ₂ : Type} [DecidableEq σ₁] [DecidableEq σ₂]
    (Q : ArityTwoQuery σ₁ σ₂) : Query (σ₁ ⊕ σ₂) :=
  fun J ↦ Q (decodeArityTwoInstance J)

/-- `Q.toBinaryQuery J` holds iff `Q (decodeArityTwoInstance J)` holds. -/
theorem ArityTwoQuery.toBinaryQuery_iff {σ₁ σ₂ : Type} [DecidableEq σ₁] [DecidableEq σ₂]
    (Q : ArityTwoQuery σ₁ σ₂) (J : DBInstance (σ₁ ⊕ σ₂)) :
    Q.toBinaryQuery J ↔ Q (decodeArityTwoInstance J) :=
  Iff.rfl

/-- The binary translation of a homomorphism-closed arity-two query is homomorphism-closed. -/
theorem ArityTwoQuery.toBinaryQuery_isHomClosed {σ₁ σ₂ : Type} [DecidableEq σ₁] [DecidableEq σ₂]
    {Q : ArityTwoQuery σ₁ σ₂} (hQ : Q.IsHomClosed) : Q.toBinaryQuery.IsHomClosed := by
  intro J₁ J₂ hJ₁ ⟨h, hh⟩
  refine hQ hJ₁ ⟨h, fun F hF ↦ ?_⟩
  rw [mem_decodeArityTwoInstance] at hF ⊢
  obtain ⟨G, hG, hdec⟩ := hF
  refine ⟨G.map h, hh hG, ?_⟩
  cases G with
  | mk r x y =>
    cases r <;> simp only [ArityTwoFact.ofBinary?] at hdec
    · split_ifs at hdec with hxy
      subst hxy
      cases hdec
      simp [ArityTwoFact.ofBinary?, ArityTwoFact.map]
    · cases hdec
      simp [ArityTwoFact.ofBinary?, ArityTwoFact.map]

/-- The binary translation of an unbounded homomorphism-closed arity-two query is unbounded. -/
theorem ArityTwoQuery.toBinaryQuery_isUnbounded {σ₁ σ₂ : Type}
    [Finite σ₁] [Finite σ₂] [DecidableEq σ₁] [DecidableEq σ₂]
    {Q : ArityTwoQuery σ₁ σ₂} (hQ : Q.IsHomClosed) (hUnb : Q.IsUnbounded) :
    Q.toBinaryQuery.IsUnbounded := by
  rw [Query.isUnbounded_iff_not_isEquivalentToUCQ (Q.toBinaryQuery_isHomClosed hQ)]
  rintro ⟨𝒮, h𝒮⟩
  refine hUnb ⟨𝒮.image decodeArityTwoInstance, fun I ↦ ?_⟩
  have hiff := h𝒮 (encodeArityTwoInstance I)
  simp only [ArityTwoQuery.toBinaryQuery, decode_encodeArityTwoInstance] at hiff
  rw [hiff]
  constructor
  · rintro ⟨K, hK, h, hh⟩
    refine ⟨decodeArityTwoInstance K, Finset.mem_image_of_mem _ hK, h, fun F hF ↦ ?_⟩
    obtain ⟨G, hG, hdec⟩ := mem_decodeArityTwoInstance.mp hF
    obtain ⟨F', hF', heq⟩ := Finset.mem_image.mp (hh hG)
    have hopt := congrArg ArityTwoFact.ofBinary? heq
    rw [ArityTwoFact.ofBinary?_toBinary] at hopt
    cases G with
    | mk r x y =>
      cases r <;> simp only [ArityTwoFact.ofBinary?] at hdec
      · split_ifs at hdec with hxy
        subst hxy
        cases hdec
        simp only [Fact.map, ArityTwoFact.ofBinary?, ↓reduceIte] at hopt
        cases hopt
        simpa [ArityTwoFact.map] using hF'
      · cases hdec
        simp only [Fact.map, ArityTwoFact.ofBinary?] at hopt
        cases hopt
        simpa [ArityTwoFact.map] using hF'
  · rintro ⟨K', hK', h, hh⟩
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hK'
    have hKsat : Q.toBinaryQuery K := (h𝒮 K).mpr ⟨K, hK, HasHom.refl K⟩
    have hK'sat : Q.toBinaryQuery (encodeArityTwoInstance (decodeArityTwoInstance K)) := by
      simpa [ArityTwoQuery.toBinaryQuery] using hKsat
    obtain ⟨K₀, hK₀, hh₀⟩ := (h𝒮 (encodeArityTwoInstance (decodeArityTwoInstance K))).mp hK'sat
    refine ⟨K₀, hK₀, hh₀.trans ⟨h, fun G hG ↦ ?_⟩⟩
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG
    refine Finset.mem_image.mpr ⟨F.map h, hh F hF, ?_⟩
    cases F <;> rfl

/-- `encodeArityTwoInstance` preserves uniform reliability counts parsimoniously
(`prelim.tex:15–18`). -/
theorem uniformReliability_toBinaryQuery_encode {σ₁ σ₂ : Type} [DecidableEq σ₁] [DecidableEq σ₂]
    (Q : ArityTwoQuery σ₁ σ₂) (I : ArityTwoInstance σ₁ σ₂) :
    uniformReliability Q.toBinaryQuery (encodeArityTwoInstance I) =
      arityTwoUniformReliability Q I := by
  classical
  simp only [uniformReliability, arityTwoUniformReliability]
  refine (Finset.card_bij (fun I' _ ↦ encodeArityTwoInstance I')
    (fun I' hI' ↦ ?_) (fun I₁ _ I₂ _ heq ↦ ?_) (fun J hJ ↦ ?_)).symm
  · obtain ⟨hsub, hsat⟩ := Finset.mem_filter.mp hI'
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.image_subset_image (Finset.mem_powerset.mp hsub)), ?_⟩
    simpa [ArityTwoQuery.toBinaryQuery] using hsat
  · have := congrArg decodeArityTwoInstance heq
    simpa using this
  · obtain ⟨hsub, hsat⟩ := Finset.mem_filter.mp hJ
    have hsub' : J ⊆ encodeArityTwoInstance I := Finset.mem_powerset.mp hsub
    refine ⟨decodeArityTwoInstance J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hsat⟩, ?_⟩
    · intro F hF
      obtain ⟨G, hG, hdec⟩ := mem_decodeArityTwoInstance.mp hF
      obtain ⟨F', hF', rfl⟩ := Finset.mem_image.mp (hsub' hG)
      rw [ArityTwoFact.ofBinary?_toBinary, Option.some.injEq] at hdec
      rwa [← hdec]
    · ext G
      constructor
      · intro hG
        obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG
        obtain ⟨G', hG', hdec⟩ := mem_decodeArityTwoInstance.mp hF
        obtain ⟨F', _, rfl⟩ := Finset.mem_image.mp (hsub' hG')
        rw [ArityTwoFact.ofBinary?_toBinary, Option.some.injEq] at hdec
        rwa [← hdec]
      · intro hG
        obtain ⟨F', _, rfl⟩ := Finset.mem_image.mp (hsub' hG)
        exact Finset.mem_image.mpr ⟨F', mem_decodeArityTwoInstance.mpr
          ⟨F'.toBinary, hG, ArityTwoFact.ofBinary?_toBinary F'⟩, rfl⟩

/-- Canonical binary encoding of `ArityTwoInstance σ₁ σ₂` via its injective embedding into
`DBInstance (σ₁ ⊕ σ₂)`. -/
noncomputable def encArityTwoInstance (σ₁ σ₂ : Type)
    [Finite σ₁] [Finite σ₂] [DecidableEq σ₁] [DecidableEq σ₂] :
    ArityTwoInstance σ₁ σ₂ ↪ List Bool where
  toFun I := encDBInstance (σ₁ ⊕ σ₂) (encodeArityTwoInstance I)
  inj' I₁ I₂ h := by
    have heq := (encDBInstance (σ₁ ⊕ σ₂)).injective h
    have := congrArg decodeArityTwoInstance heq
    simpa using this

/-- `encodeArityTwoInstance` is computable in polynomial time (zero encoding overhead). -/
theorem computableInPolyTime_encodeArityTwoInstance (σ₁ σ₂ : Type)
    [Finite σ₁] [Finite σ₂] [DecidableEq σ₁] [DecidableEq σ₂] :
    ComputableInPolyTime (encodeArityTwoInstance (σ₁ := σ₁) (σ₂ := σ₂))
      (encArityTwoInstance σ₁ σ₂) (encDBInstance (σ₁ ⊕ σ₂)) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

theorem encDBInstance_apply {σ : Type} [Finite σ] [DecidableEq σ] (I : DBInstance σ) :
    encDBInstance σ I = encList (encFact σ) (instanceToList I) := by
  rfl

theorem encArityTwoInstance_apply {σ₁ σ₂ : Type}
    [Finite σ₁] [Finite σ₂] [DecidableEq σ₁] [DecidableEq σ₂]
    (I : ArityTwoInstance σ₁ σ₂) :
    encArityTwoInstance σ₁ σ₂ I = encDBInstance (σ₁ ⊕ σ₂) (encodeArityTwoInstance I) := by
  rfl

end Papers.arxiv_2209_11177
