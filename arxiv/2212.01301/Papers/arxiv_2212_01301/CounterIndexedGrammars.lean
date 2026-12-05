module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.CounterMachines
public import Papers.arxiv_2212_01301.IndexedIRLIN

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Section 6: Indexed Grammars with Monotonic Counters (`ILIN_c`, `IRLIN_c`, `UFIN_c`)

This module formalizes the definitions, Example (`main.tex:955`), erasure construction, and
homomorphism closure for Section 6 (`main.tex:907-1035`) of Oscar H. Ibarra and Ian McQuillan,
"Semilinearity of Families of Languages" (`arXiv:2212.01301`). The main characterizations and
decidability corollaries (`lem1`, `cor1`, `lem2`, `thm1`, `thm2`, `thm3`) are proved in
`CounterIndexedMain.lean`.

## Main definitions

- `CounterIndexedGrammar`: indexed grammar with `k` monotonic counters (`main.tex:907-924`).
- `CounterIndexedGrammar.underlying`, `CounterIndexedGrammar.Step`,
  `CounterIndexedGrammar.Derives`, `CounterIndexedGrammar.lang`.
- `CounterIndexedGrammar.IsLinear`, `CounterIndexedGrammar.IsRightLinear`,
  `CounterIndexedGrammar.IsUncontrolledIndex`, `CounterIndexedGrammar.IsUncontrolledFiniteIndex`.
- `ilinC_Family` (`ILIN_c`), `irlinC_Family` (`IRLIN_c`), `ufinC_Family` (`UFIN_c`).
- `exampleCounterIG`: the explicit 6-counter linear indexed grammar from Example (`main.tex:955`).
- `counterIGOfErasure`: counter indexed grammar simulating counter-symbol erasure.

## Main results

- `irlinC_le_ilinC_le_ufinC`: `IRLIN_c ≤ ILIN_c ≤ UFIN_c` (`main.tex:1208`).
- `exampleCounterIG_isLinear`, `exampleCounterIG_lang`, `witness_exampleCounterIG_mem`,
  `witness_exampleCounterIG_not_mem`: verification of Example (`main.tex:955`).
- `counterIGOfErasure_isLinear`, `counterIGOfErasure_isRightLinear`,
  `counterIGOfErasure_isUncontrolledIndex`, `counterIGOfErasure_lang`.
- `ilinC_Family_hom`, `ufinC_Family_hom`: closure of `ILIN_c` and `UFIN_c` under homomorphisms.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability Pointwise
open Cslib Cslib.Language Cslib.Automata

/-! ### Indexed Grammars with `k` Monotonic Counters (`main.tex:907-924`) -/

/-- An indexed grammar with `k` monotonic counters (`main.tex:907-924`): each copy, push, and pop
production carries a non-negative integer increment vector `c : Fin k → ℕ`. -/
@[ext]
structure CounterIndexedGrammar (V I α : Type) (k : ℕ) where
  /-- Start nonterminal `S ∈ V`. -/
  start : V
  /-- Copy productions `A → (rhs, c₁, ..., c_k)`. -/
  copyRules : Finset (V × List (V ⊕ α) × (Fin k → ℕ))
  /-- Push productions `A → (B f, c₁, ..., c_k)`. -/
  pushRules : Finset (V × V × I × (Fin k → ℕ))
  /-- Pop productions `A f → (rhs, c₁, ..., c_k)`. -/
  popRules : Finset (V × I × List (V ⊕ α) × (Fin k → ℕ))

/-- The underlying indexed grammar obtained by stripping counter increments (`main.tex:923`). -/
noncomputable def CounterIndexedGrammar.underlying {V I α : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) : IndexedGrammar V I α :=
  let _ := Classical.decEq V
  let _ := Classical.decEq I
  let _ := Classical.decEq α
  { start := G.start
    copyRules := G.copyRules.image fun r => (r.1, r.2.1)
    pushRules := G.pushRules.image fun r => (r.1, r.2.1, r.2.2.1)
    popRules := G.popRules.image fun r => (r.1, r.2.1, r.2.2.1) }

theorem CounterIndexedGrammar.underlying_start {V I α : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) : G.underlying.start = G.start := by rfl

theorem CounterIndexedGrammar.mem_underlying_copyRules {V I α : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) {A : V} {rhs : List (V ⊕ α)} :
    (A, rhs) ∈ G.underlying.copyRules ↔ ∃ c, (A, rhs, c) ∈ G.copyRules := by
  classical
  dsimp only [CounterIndexedGrammar.underlying]
  simp only [Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨A', rhs', c, h, hEq⟩
    injection hEq with hA hrhs; subst hA; subst hrhs; exact ⟨c, h⟩
  · rintro ⟨c, h⟩; exact ⟨A, rhs, c, h, rfl⟩

theorem CounterIndexedGrammar.mem_underlying_pushRules {V I α : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) {A B : V} {f : I} :
    (A, B, f) ∈ G.underlying.pushRules ↔ ∃ c, (A, B, f, c) ∈ G.pushRules := by
  classical
  dsimp only [CounterIndexedGrammar.underlying]
  simp only [Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨A', B', f', c, h, hEq⟩
    injection hEq with hA hp; injection hp with hB hf; subst hA; subst hB; subst hf
    exact ⟨c, h⟩
  · rintro ⟨c, h⟩; exact ⟨A, B, f, c, h, rfl⟩

theorem CounterIndexedGrammar.mem_underlying_popRules {V I α : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) {A : V} {f : I} {rhs : List (V ⊕ α)} :
    (A, f, rhs) ∈ G.underlying.popRules ↔ ∃ c, (A, f, rhs, c) ∈ G.popRules := by
  classical
  dsimp only [CounterIndexedGrammar.underlying]
  simp only [Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨A', f', rhs', c, h, hEq⟩
    injection hEq with hA hp; injection hp with hf hrhs; subst hA; subst hf; subst hrhs
    exact ⟨c, h⟩
  · rintro ⟨c, h⟩; exact ⟨A, f, rhs, c, h, rfl⟩

/-- One-step derivation on `(sentential form, counter vector)` pairs (`main.tex:916-918`). -/
inductive CounterIndexedGrammar.Step {V I α : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) :
    (IndexedForm V I α × (Fin k → ℕ)) → (IndexedForm V I α × (Fin k → ℕ)) → Prop
  | copy {pre post : IndexedForm V I α} {A : V} {σ : List I} {rhs : List (V ⊕ α)}
      {c n : Fin k → ℕ} (h : (A, rhs, c) ∈ G.copyRules) :
      G.Step (pre ++ Sum.inl (A, σ) :: post, n) (pre ++ attachIdx σ rhs ++ post, n + c)
  | push {pre post : IndexedForm V I α} {A B : V} {f : I} {σ : List I} {c n : Fin k → ℕ}
      (h : (A, B, f, c) ∈ G.pushRules) :
      G.Step (pre ++ Sum.inl (A, σ) :: post, n) (pre ++ Sum.inl (B, f :: σ) :: post, n + c)
  | pop {pre post : IndexedForm V I α} {A : V} {f : I} {σ : List I} {rhs : List (V ⊕ α)}
      {c n : Fin k → ℕ} (h : (A, f, rhs, c) ∈ G.popRules) :
      G.Step (pre ++ Sum.inl (A, f :: σ) :: post, n) (pre ++ attachIdx σ rhs ++ post, n + c)

/-- Reflexive-transitive closure of `CounterIndexedGrammar.Step`. -/
def CounterIndexedGrammar.Derives {V I α : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) :
    (IndexedForm V I α × (Fin k → ℕ)) → (IndexedForm V I α × (Fin k → ℕ)) → Prop :=
  Relation.ReflTransGen G.Step

lemma CounterIndexedGrammar.Derives.refl {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} (x : IndexedForm V I α × (Fin k → ℕ)) :
    G.Derives x x :=
  Relation.ReflTransGen.refl

lemma CounterIndexedGrammar.Derives.single {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} {x y : IndexedForm V I α × (Fin k → ℕ)}
    (h : G.Step x y) : G.Derives x y :=
  Relation.ReflTransGen.single h

lemma CounterIndexedGrammar.Derives.trans {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} {x y z : IndexedForm V I α × (Fin k → ℕ)}
    (h₁ : G.Derives x y) (h₂ : G.Derives y z) : G.Derives x z :=
  Relation.ReflTransGen.trans h₁ h₂

lemma CounterIndexedGrammar.Derives.tail_induction_on {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} {a : IndexedForm V I α × (Fin k → ℕ)}
    {P : IndexedForm V I α × (Fin k → ℕ) → Prop}
    {b : IndexedForm V I α × (Fin k → ℕ)} (h : G.Derives a b)
    (hrefl : P a) (htail : ∀ {y z}, G.Derives a y → G.Step y z → P y → P z) : P b :=
  Relation.ReflTransGen.rec hrefl (fun h1 h2 ih => htail h1 h2 ih) h

lemma CounterIndexedGrammar.Step.add_counters {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} {s₁ s₂ : IndexedForm V I α} {n₁ n₂ m : Fin k → ℕ}
    (h : G.Step (s₁, n₁) (s₂, n₂)) : G.Step (s₁, n₁ + m) (s₂, n₂ + m) := by
  cases h with
  | @copy _ _ _ _ _ c _ hr =>
    have heq : n₁ + c + m = n₁ + m + c := by abel
    rw [heq]; exact .copy hr
  | @push _ _ _ _ _ _ c _ hr =>
    have heq : n₁ + c + m = n₁ + m + c := by abel
    rw [heq]; exact .push hr
  | @pop _ _ _ _ _ _ c _ hr =>
    have heq : n₁ + c + m = n₁ + m + c := by abel
    rw [heq]; exact .pop hr

lemma CounterIndexedGrammar.Derives.add_counters {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} {s₁ s₂ : IndexedForm V I α} {n₁ n₂ m : Fin k → ℕ}
    (h : G.Derives (s₁, n₁) (s₂, n₂)) : G.Derives (s₁, n₁ + m) (s₂, n₂ + m) := by
  have hgen : ∀ {x y : IndexedForm V I α × (Fin k → ℕ)},
      G.Derives x y → G.Derives (x.1, x.2 + m) (y.1, y.2 + m) := fun {x y} hd => by
    refine hd.tail_induction_on
      (P := fun z => G.Derives (x.1, x.2 + m) (z.1, z.2 + m)) (.refl _) ?_
    intro _ _ _ hs ih
    exact ih.trans (.single hs.add_counters)
  exact hgen h

/-- Language generated by an indexed grammar with `k` monotonic counters (`main.tex:920-921`):
`L(G) = { u ∈ α* | (S, 0, ..., 0) ⇒* (u, n₁, ..., n_k), n₁ = ⋯ = n_k }`. -/
def CounterIndexedGrammar.lang {V I α : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) : Language α :=
  { u | ∃ n : Fin k → ℕ, (∀ i j : Fin k, n i = n j) ∧
      G.Derives ([Sum.inl (G.start, [])], 0) (u.map Sum.inr, n) }

theorem CounterIndexedGrammar.mem_lang {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} {u : List α} :
    u ∈ G.lang ↔ ∃ n : Fin k → ℕ, (∀ i j : Fin k, n i = n j) ∧
      G.Derives ([Sum.inl (G.start, [])], 0) (u.map Sum.inr, n) := Iff.rfl

/-- A counter indexed grammar is linear iff its underlying indexed grammar is linear
(`main.tex:950`). -/
def CounterIndexedGrammar.IsLinear {V I α : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) : Prop :=
  G.underlying.IsLinear

/-- A counter indexed grammar is right linear iff its underlying indexed grammar is right linear
(`main.tex:950`). -/
def CounterIndexedGrammar.IsRightLinear {V I α : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) : Prop :=
  G.underlying.IsRightLinear

/-- A counter indexed grammar is uncontrolled index-`r` iff its underlying grammar is
(`main.tex:1181`). -/
def CounterIndexedGrammar.IsUncontrolledIndex {V I α : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) (r : ℕ) : Prop :=
  G.underlying.IsUncontrolledIndex r

/-- A counter indexed grammar is uncontrolled finite-index iff its underlying grammar is
(`main.tex:1182`). -/
def CounterIndexedGrammar.IsUncontrolledFiniteIndex {V I α : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) : Prop :=
  G.underlying.IsUncontrolledFiniteIndex

theorem CounterIndexedGrammar.isLinear_iff {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} : G.IsLinear ↔ G.underlying.IsLinear := Iff.rfl

theorem CounterIndexedGrammar.isRightLinear_iff {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} : G.IsRightLinear ↔ G.underlying.IsRightLinear := Iff.rfl

theorem CounterIndexedGrammar.isUncontrolledIndex_iff {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} {r : ℕ} :
    G.IsUncontrolledIndex r ↔ G.underlying.IsUncontrolledIndex r := Iff.rfl

theorem CounterIndexedGrammar.isUncontrolledFiniteIndex_iff {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} :
    G.IsUncontrolledFiniteIndex ↔ G.underlying.IsUncontrolledFiniteIndex := Iff.rfl

/-- `ILIN_c`: languages generated by linear indexed grammars with `k ≥ 1` monotonic counters
(`main.tex:951`). -/
def ilinC_Family : LanguageFamily :=
  ⟨fun α _ => { L | ∃ (V I : Type) (_ : Finite V) (_ : Finite I) (k : ℕ) (_ : 1 ≤ k)
    (G : CounterIndexedGrammar V I α k), G.IsLinear ∧ G.lang = L }⟩

/-- `IRLIN_c`: languages generated by right-linear indexed grammars with `k ≥ 1` monotonic counters
(`main.tex:951`). -/
def irlinC_Family : LanguageFamily :=
  ⟨fun α _ => { L | ∃ (V I : Type) (_ : Finite V) (_ : Finite I) (k : ℕ) (_ : 1 ≤ k)
    (G : CounterIndexedGrammar V I α k), G.IsRightLinear ∧ G.lang = L }⟩

/-- `UFIN_c`: languages generated by uncontrolled finite-index indexed grammars with `k ≥ 1`
monotonic counters (`main.tex:1183`). -/
def ufinC_Family : LanguageFamily :=
  ⟨fun α _ => { L | ∃ (V I : Type) (_ : Finite V) (_ : Finite I) (k : ℕ) (_ : 1 ≤ k)
    (G : CounterIndexedGrammar V I α k), G.IsUncontrolledFiniteIndex ∧ G.lang = L }⟩

theorem mem_ilinC_Family_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ ilinC_Family.mem α ↔
      ∃ (V I : Type) (_ : Finite V) (_ : Finite I) (k : ℕ) (_ : 1 ≤ k)
        (G : CounterIndexedGrammar V I α k), G.IsLinear ∧ G.lang = L := Iff.rfl

theorem mem_irlinC_Family_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ irlinC_Family.mem α ↔
      ∃ (V I : Type) (_ : Finite V) (_ : Finite I) (k : ℕ) (_ : 1 ≤ k)
        (G : CounterIndexedGrammar V I α k), G.IsRightLinear ∧ G.lang = L := Iff.rfl

theorem mem_ufinC_Family_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ ufinC_Family.mem α ↔
      ∃ (V I : Type) (_ : Finite V) (_ : Finite I) (k : ℕ) (_ : 1 ≤ k)
        (G : CounterIndexedGrammar V I α k), G.IsUncontrolledFiniteIndex ∧ G.lang = L := Iff.rfl

/-- `IRLIN_c ≤ ILIN_c` (`main.tex:1208`). -/
theorem irlinC_Family_le_ilinC_Family : irlinC_Family ≤ ilinC_Family := by
  intro α _ L hL
  rcases mem_irlinC_Family_iff.mp hL with ⟨V, I, hV, hI, k, hk, G, hrl, rfl⟩
  exact mem_ilinC_Family_iff.mpr ⟨V, I, hV, hI, k, hk, G, hrl.isLinear, rfl⟩

/-- `ILIN_c ≤ UFIN_c` (`main.tex:1208`). -/
theorem ilinC_Family_le_ufinC_Family : ilinC_Family ≤ ufinC_Family := by
  intro α _ L hL
  rcases mem_ilinC_Family_iff.mp hL with ⟨V, I, hV, hI, k, hk, G, hlin, rfl⟩
  exact mem_ufinC_Family_iff.mpr
    ⟨V, I, hV, hI, k, hk, G,
      CounterIndexedGrammar.isUncontrolledFiniteIndex_iff.mpr
        (IndexedGrammar.isUncontrolledFiniteIndex_iff.mpr ⟨1, hlin.isUncontrolledIndex_one⟩), rfl⟩

/-- Chain `IRLIN_c ≤ ILIN_c ≤ UFIN_c` (`main.tex:1208`). -/
theorem irlinC_le_ilinC_le_ufinC :
    irlinC_Family ≤ ilinC_Family ∧ ilinC_Family ≤ ufinC_Family :=
  ⟨irlinC_Family_le_ilinC_Family, ilinC_Family_le_ufinC_Family⟩

/-! ### Example (`main.tex:955-968`): 6-Counter Linear Indexed Grammar -/

private def exVec (a0 a1 a2 a3 a4 a5 : ℕ) : Fin 6 → ℕ
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5

/-- Explicit 6-counter linear indexed grammar from Example (`main.tex:955-965`) over alphabet
`Fin 4` (`0 = a`, `1 = b`, `2 = c`, `3 = $`) and nonterminals `Fin 3` (`0 = S`, `1 = T`, `2 = R`).
-/
def exampleCounterIG : CounterIndexedGrammar (Fin 3) Unit (Fin 4) 6 where
  start := 0
  copyRules :=
    { (0, [Sum.inl 0], exVec 1 1 1 0 0 0),
      (0, [Sum.inl 0], exVec 0 0 0 1 1 1),
      (0, [Sum.inl 1], 0),
      (1, [Sum.inr 0, Sum.inl 1], exVec 1 0 0 0 0 0),
      (1, [Sum.inr 1, Sum.inl 1], exVec 0 1 0 0 0 0),
      (1, [Sum.inr 2, Sum.inl 1], exVec 0 0 1 0 0 0),
      (1, [Sum.inr 3, Sum.inl 2], 0),
      (2, [Sum.inr 0, Sum.inl 2], exVec 0 0 0 1 0 0),
      (2, [Sum.inr 1, Sum.inl 2], exVec 0 0 0 0 1 0),
      (2, [Sum.inr 2, Sum.inl 2], exVec 0 0 0 0 0 1),
      (2, [], 0) }
  pushRules := ∅
  popRules := ∅

/-- Example (`main.tex:955`): `exampleCounterIG` is a linear indexed grammar with 6 counters. -/
theorem exampleCounterIG_isLinear : exampleCounterIG.IsLinear := by
  classical
  rw [CounterIndexedGrammar.isLinear_iff, IndexedGrammar.isLinear_iff]
  constructor
  · intro r hr
    dsimp only [CounterIndexedGrammar.underlying, exampleCounterIG] at hr
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with ⟨_, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
      simp
  · intro r hr
    dsimp only [CounterIndexedGrammar.underlying, exampleCounterIG] at hr
    simp at hr

/-- Example (`main.tex:955-965`): `exampleCounterIG` generates exactly
`{ v $ w | v, w ∈ {a, b, c}*, |v|_a = |v|_b = |v|_c, |w|_a = |w|_b = |w|_c }`. -/
theorem exampleCounterIG_lang :
    exampleCounterIG.lang =
      { u : List (Fin 4) | ∃ v w : List (Fin 4),
          (∀ x ∈ v, x ≠ 3) ∧ (∀ x ∈ w, x ≠ 3) ∧
          parikh v 0 = parikh v 1 ∧ parikh v 1 = parikh v 2 ∧
          parikh w 0 = parikh w 1 ∧ parikh w 1 = parikh w 2 ∧
          u = v ++ [3] ++ w } := by
  let abcOnly : List (Fin 4) → Prop := fun l => ∀ x ∈ l, x ≠ 3
  let Inv : IndexedForm (Fin 3) Unit (Fin 4) × (Fin 6 → ℕ) → Prop
    | (s, n) =>
        (∃ p q : ℕ, s = [Sum.inl (0, [])] ∧ n = exVec p p p q q q) ∨
        (∃ (p q : ℕ) (v : List (Fin 4)), abcOnly v ∧
          s = v.map Sum.inr ++ [Sum.inl (1, [])] ∧
          n = exVec (p + parikh v 0) (p + parikh v 1) (p + parikh v 2) q q q) ∨
        (∃ (p q : ℕ) (v w : List (Fin 4)), abcOnly v ∧ abcOnly w ∧
          s = (v ++ [3] ++ w).map Sum.inr ++ [Sum.inl (2, [])] ∧
          n = exVec (p + parikh v 0) (p + parikh v 1) (p + parikh v 2)
            (q + parikh w 0) (q + parikh w 1) (q + parikh w 2)) ∨
        (∃ (p q : ℕ) (v w : List (Fin 4)), abcOnly v ∧ abcOnly w ∧
          s = (v ++ [3] ++ w).map Sum.inr ∧
          n = exVec (p + parikh v 0) (p + parikh v 1) (p + parikh v 2)
            (q + parikh w 0) (q + parikh w 1) (q + parikh w 2))
  have hInv : ∀ x, exampleCounterIG.Derives ([Sum.inl (0, [])], 0) x → Inv x := by
    intro x hd
    refine hd.tail_induction_on (P := Inv) (Or.inl ⟨0, 0, rfl, by ext i; fin_cases i <;> rfl⟩) ?_
    intro y z _ hst hy
    cases hst with
    | @push _ _ _ _ _ _ _ _ hr => simp [exampleCounterIG] at hr
    | @pop _ _ _ _ _ _ _ _ hr => simp [exampleCounterIG] at hr
    | @copy pre post A σ rhs c n hr =>
      -- Helper: split `u.map Sum.inr ++ [Sum.inl (X, [])] = pre ++ Sum.inl (A, σ) :: post`
      have hsplit_end : ∀ (u : List (Fin 4)) (X : Fin 3),
          u.map Sum.inr ++ [Sum.inl (X, [])] = pre ++ Sum.inl (A, σ) :: post →
          pre = u.map Sum.inr ∧ A = X ∧ σ = [] ∧ post = [] := by
        intro u X heq
        have hlen_pre : pre.length = u.length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hget := congrArg (fun l => l[pre.length]?) heq
            have hl : (u.map (Sum.inr : Fin 4 → (Fin 3 × List Unit) ⊕ Fin 4) ++
                [Sum.inl (X, [])])[pre.length]? = some (Sum.inr (u[pre.length]'hlt)) := by
              rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map,
                List.getElem?_eq_getElem hlt]; rfl
            have hr' : (pre ++ Sum.inl (A, σ) :: post)[pre.length]? = some (Sum.inl (A, σ)) := by
              rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
            rw [hl, hr'] at hget; simp at hget
          · have h1 := congrArg List.length heq
            simp only [List.length_append, List.length_map, List.length_cons,
              List.length_nil] at h1
            omega
        obtain ⟨h1, h2⟩ := List.append_inj heq (by simp [hlen_pre])
        injection h2 with hhd htl
        injection hhd with hpair; injection hpair with hAX hσ
        exact ⟨h1.symm, hAX.symm, hσ.symm, htl.symm⟩
      simp only [exampleCounterIG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hy with ⟨p, q, hsy, rfl⟩ | ⟨p, q, v, hv, hsy, rfl⟩ |
        ⟨p, q, v, w, hv, hw, hsy, rfl⟩ | ⟨p, q, v, w, hv, hw, hsy, rfl⟩
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hsplit_end [] 0 (by simpa using hsy.symm)
        rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> cases h
        · left; refine ⟨p + 1, q, rfl, ?_⟩; ext i; fin_cases i <;> simp [exVec]
        · left; refine ⟨p, q + 1, rfl, ?_⟩; ext i; fin_cases i <;> simp [exVec]
        · right; left; refine ⟨p, q, [], fun _ h0 => False.elim (List.not_mem_nil h0), rfl, ?_⟩
          ext i; fin_cases i <;> simp [exVec]
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hsplit_end v 1 hsy.symm
        rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> cases h
        · right; left
          refine ⟨p, q, v ++ [0], fun x hx => ?_, by simp [List.append_assoc], ?_⟩
          · rcases List.mem_append.mp hx with hx | hx
            · exact hv x hx
            · rw [List.mem_singleton] at hx; subst hx; decide
          · ext i; fin_cases i <;>
              simp [exVec, parikh_append, add_assoc]
        · right; left
          refine ⟨p, q, v ++ [1], fun x hx => ?_, by simp [List.append_assoc], ?_⟩
          · rcases List.mem_append.mp hx with hx | hx
            · exact hv x hx
            · rw [List.mem_singleton] at hx; subst hx; decide
          · ext i; fin_cases i <;>
              simp [exVec, parikh_append, add_assoc]
        · right; left
          refine ⟨p, q, v ++ [2], fun x hx => ?_, by simp [List.append_assoc], ?_⟩
          · rcases List.mem_append.mp hx with hx | hx
            · exact hv x hx
            · rw [List.mem_singleton] at hx; subst hx; decide
          · ext i; fin_cases i <;>
              simp [exVec, parikh_append, add_assoc]
        · right; right; left
          refine ⟨p, q, v, [], hv, fun _ h0 => False.elim (List.not_mem_nil h0),
            by simp [List.append_assoc], ?_⟩
          ext i; fin_cases i <;> simp [exVec]
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hsplit_end (v ++ [3] ++ w) 2 hsy.symm
        rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> cases h
        · right; right; left
          refine ⟨p, q, v, w ++ [0], hv, fun x hx => ?_, by simp [List.append_assoc], ?_⟩
          · rcases List.mem_append.mp hx with hx | hx
            · exact hw x hx
            · rw [List.mem_singleton] at hx; subst hx; decide
          · ext i; fin_cases i <;>
              simp [exVec, parikh_append, add_assoc]
        · right; right; left
          refine ⟨p, q, v, w ++ [1], hv, fun x hx => ?_, by simp [List.append_assoc], ?_⟩
          · rcases List.mem_append.mp hx with hx | hx
            · exact hw x hx
            · rw [List.mem_singleton] at hx; subst hx; decide
          · ext i; fin_cases i <;>
              simp [exVec, parikh_append, add_assoc]
        · right; right; left
          refine ⟨p, q, v, w ++ [2], hv, fun x hx => ?_, by simp [List.append_assoc], ?_⟩
          · rcases List.mem_append.mp hx with hx | hx
            · exact hw x hx
            · rw [List.mem_singleton] at hx; subst hx; decide
          · ext i; fin_cases i <;>
              simp [exVec, parikh_append, add_assoc]
        · right; right; right
          refine ⟨p, q, v, w, hv, hw, by simp, ?_⟩
          ext i; fin_cases i <;> simp [exVec]
      · exfalso
        have hmem : Sum.inl (A, σ) ∈ (v ++ [3] ++ w).map
            (Sum.inr : Fin 4 → (Fin 3 × List Unit) ⊕ Fin 4) := by rw [← hsy]; simp
        rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
  -- Completeness helpers:
  have hS_loop : ∀ p q : ℕ,
      exampleCounterIG.Derives ([Sum.inl (0, [])], 0) ([Sum.inl (0, [])], exVec p p p q q q) := by
    intro p q
    have hp : ∀ p : ℕ, exampleCounterIG.Derives ([Sum.inl (0, [])], 0)
        ([Sum.inl (0, [])], exVec p p p 0 0 0) := by
      intro p; induction p with
      | zero =>
        have h0 : exVec 0 0 0 0 0 0 = 0 := by ext i; fin_cases i <;> rfl
        rw [h0]; exact .refl _
      | succ p ih =>
        have hst := CounterIndexedGrammar.Step.copy (G := exampleCounterIG) (pre := []) (post := [])
          (σ := []) (n := exVec p p p 0 0 0) (by simp [exampleCounterIG] :
            (0, [Sum.inl 0], exVec 1 1 1 0 0 0) ∈ exampleCounterIG.copyRules)
        have hadd : exVec p p p 0 0 0 + exVec 1 1 1 0 0 0 = exVec (p + 1) (p + 1) (p + 1) 0 0 0 :=
          by ext i; fin_cases i <;> simp [exVec]
        rw [hadd] at hst
        exact ih.trans (.single (by simpa using hst))
    have hq : ∀ q : ℕ, exampleCounterIG.Derives ([Sum.inl (0, [])], 0)
        ([Sum.inl (0, [])], exVec 0 0 0 q q q) := by
      intro q; induction q with
      | zero =>
        have h0 : exVec 0 0 0 0 0 0 = 0 := by ext i; fin_cases i <;> rfl
        rw [h0]; exact .refl _
      | succ q ih =>
        have hst := CounterIndexedGrammar.Step.copy (G := exampleCounterIG) (pre := []) (post := [])
          (σ := []) (n := exVec 0 0 0 q q q) (by simp [exampleCounterIG] :
            (0, [Sum.inl 0], exVec 0 0 0 1 1 1) ∈ exampleCounterIG.copyRules)
        have hadd : exVec 0 0 0 q q q + exVec 0 0 0 1 1 1 = exVec 0 0 0 (q + 1) (q + 1) (q + 1) :=
          by ext i; fin_cases i <;> simp [exVec]
        rw [hadd] at hst
        exact ih.trans (.single (by simpa using hst))
    have hsum : exVec 0 0 0 q q q + exVec p p p 0 0 0 = exVec p p p q q q := by
      ext i; fin_cases i <;> simp [exVec]
    have h2 := (hq q).add_counters (m := exVec p p p 0 0 0)
    rw [zero_add, hsum] at h2
    exact (hp p).trans h2
  have hT_emit : ∀ (v : List (Fin 4)), abcOnly v →
      exampleCounterIG.Derives ([Sum.inl (1, [])], 0)
        (v.map Sum.inr ++ [Sum.inl (1, [])],
          exVec (parikh v 0) (parikh v 1) (parikh v 2) 0 0 0) := by
    intro v
    refine List.reverseRecOn v ?_ ?_
    · intro _
      have h0 : exVec (parikh ([] : List (Fin 4)) 0) (parikh ([] : List (Fin 4)) 1)
          (parikh ([] : List (Fin 4)) 2) 0 0 0 = 0 := by ext i; fin_cases i <;> simp [exVec]
      rw [h0]; exact .refl _
    · intro v a ih hv
      have hv' : abcOnly v := fun x hx => hv x (List.mem_append_left _ hx)
      have ha3 : a ≠ 3 := hv a (List.mem_append_right _ List.mem_cons_self)
      have hd1 := ih hv'
      have hstep_a : ∃ c, (1, [Sum.inr a, Sum.inl 1], c) ∈ exampleCounterIG.copyRules ∧
          c = exVec (parikh [a] 0) (parikh [a] 1) (parikh [a] 2) 0 0 0 := by
        fin_cases a
        · exact ⟨exVec 1 0 0 0 0 0, by simp [exampleCounterIG],
            by ext i; fin_cases i <;> simp [exVec, parikh_singleton_apply]⟩
        · exact ⟨exVec 0 1 0 0 0 0, by simp [exampleCounterIG],
            by ext i; fin_cases i <;> simp [exVec, parikh_singleton_apply]⟩
        · exact ⟨exVec 0 0 1 0 0 0, by simp [exampleCounterIG],
            by ext i; fin_cases i <;> simp [exVec, parikh_singleton_apply]⟩
        · exact False.elim (ha3 rfl)
      obtain ⟨c, hr, rfl⟩ := hstep_a
      have hst := CounterIndexedGrammar.Step.copy (G := exampleCounterIG) (pre := v.map Sum.inr)
        (post := []) (σ := []) (n := exVec (parikh v 0) (parikh v 1) (parikh v 2) 0 0 0) hr
      have hadd : exVec (parikh v 0) (parikh v 1) (parikh v 2) 0 0 0 +
          exVec (parikh [a] 0) (parikh [a] 1) (parikh [a] 2) 0 0 0 =
          exVec (parikh (v ++ [a]) 0) (parikh (v ++ [a]) 1) (parikh (v ++ [a]) 2) 0 0 0 := by
        ext i; fin_cases i <;> simp [exVec, parikh_append]
      rw [hadd] at hst
      exact hd1.trans (.single (by simpa [List.append_assoc] using hst))
  have hR_emit : ∀ (pre : List (Fin 4)) (w : List (Fin 4)), abcOnly w →
      exampleCounterIG.Derives (pre.map Sum.inr ++ [Sum.inl (2, [])], 0)
        ((pre ++ w).map Sum.inr ++ [Sum.inl (2, [])],
          exVec 0 0 0 (parikh w 0) (parikh w 1) (parikh w 2)) := by
    intro pre w
    refine List.reverseRecOn w ?_ ?_
    · intro _
      have h0 : exVec 0 0 0 (parikh ([] : List (Fin 4)) 0) (parikh ([] : List (Fin 4)) 1)
          (parikh ([] : List (Fin 4)) 2) = 0 := by ext i; fin_cases i <;> simp [exVec]
      rw [h0, List.append_nil]; exact .refl _
    · intro w a ih hw
      have hw' : abcOnly w := fun x hx => hw x (List.mem_append_left _ hx)
      have ha3 : a ≠ 3 := hw a (List.mem_append_right _ List.mem_cons_self)
      have hd1 := ih hw'
      have hstep_a : ∃ c, (2, [Sum.inr a, Sum.inl 2], c) ∈ exampleCounterIG.copyRules ∧
          c = exVec 0 0 0 (parikh [a] 0) (parikh [a] 1) (parikh [a] 2) := by
        fin_cases a
        · exact ⟨exVec 0 0 0 1 0 0, by simp [exampleCounterIG],
            by ext i; fin_cases i <;> simp [exVec, parikh_singleton_apply]⟩
        · exact ⟨exVec 0 0 0 0 1 0, by simp [exampleCounterIG],
            by ext i; fin_cases i <;> simp [exVec, parikh_singleton_apply]⟩
        · exact ⟨exVec 0 0 0 0 0 1, by simp [exampleCounterIG],
            by ext i; fin_cases i <;> simp [exVec, parikh_singleton_apply]⟩
        · exact False.elim (ha3 rfl)
      obtain ⟨c, hr, rfl⟩ := hstep_a
      have hst := CounterIndexedGrammar.Step.copy (G := exampleCounterIG)
        (pre := (pre ++ w).map Sum.inr) (post := []) (σ := [])
        (n := exVec 0 0 0 (parikh w 0) (parikh w 1) (parikh w 2)) hr
      have hadd : exVec 0 0 0 (parikh w 0) (parikh w 1) (parikh w 2) +
          exVec 0 0 0 (parikh [a] 0) (parikh [a] 1) (parikh [a] 2) =
          exVec 0 0 0 (parikh (w ++ [a]) 0) (parikh (w ++ [a]) 1) (parikh (w ++ [a]) 2) := by
        ext i; fin_cases i <;> simp [exVec, parikh_append]
      rw [hadd] at hst
      exact hd1.trans (.single (by simpa [List.append_assoc] using hst))
  ext u
  rw [CounterIndexedGrammar.mem_lang]
  change (∃ n, (∀ i j : Fin 6, n i = n j) ∧
      exampleCounterIG.Derives ([Sum.inl (0, [])], 0) (u.map Sum.inr, n)) ↔ _
  constructor
  · rintro ⟨n, heq, hd⟩
    rcases hInv _ hd with ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, h1, _⟩ |
      ⟨p, q, v, w, hv, hw, h1, rfl⟩
    · exfalso
      have hmem : Sum.inl ((0 : Fin 3), ([] : List Unit)) ∈ u.map
          (Sum.inr : Fin 4 → (Fin 3 × List Unit) ⊕ Fin 4) := by rw [h1]; simp
      rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
    · exfalso
      have hmem : Sum.inl ((1 : Fin 3), ([] : List Unit)) ∈ u.map
          (Sum.inr : Fin 4 → (Fin 3 × List Unit) ⊕ Fin 4) := by rw [h1]; simp
      rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
    · exfalso
      have hmem : Sum.inl ((2 : Fin 3), ([] : List Unit)) ∈ u.map
          (Sum.inr : Fin 4 → (Fin 3 × List Unit) ⊕ Fin 4) := by rw [h1]; simp
      rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
    · have hu : u = v ++ [3] ++ w := List.map_injective_iff.mpr Sum.inr_injective h1
      have h01 : p + parikh v 0 = p + parikh v 1 := heq 0 1
      have h12 : p + parikh v 1 = p + parikh v 2 := heq 1 2
      have h34 : q + parikh w 0 = q + parikh w 1 := heq 3 4
      have h45 : q + parikh w 1 = q + parikh w 2 := heq 4 5
      exact ⟨v, w, hv, hw, by omega, by omega, by omega, by omega, hu⟩
  · rintro ⟨v, w, hv, hw, hv01, hv12, hw01, hw12, rfl⟩
    let p := parikh w 0
    let q := parikh v 0
    let kVal := parikh v 0 + parikh w 0
    refine ⟨fun _ => kVal, fun _ _ => rfl, ?_⟩
    have hd1 := hS_loop p q
    have hST := CounterIndexedGrammar.Step.copy (G := exampleCounterIG) (pre := []) (post := [])
      (σ := []) (n := exVec p p p q q q) (by simp [exampleCounterIG] :
        (0, [Sum.inl 1], 0) ∈ exampleCounterIG.copyRules)
    have hd2 := (hT_emit v hv).add_counters (m := exVec p p p q q q)
    rw [zero_add] at hd2
    have hTR := CounterIndexedGrammar.Step.copy (G := exampleCounterIG) (pre := v.map Sum.inr)
      (post := []) (σ := [])
      (n := exVec (parikh v 0) (parikh v 1) (parikh v 2) 0 0 0 + exVec p p p q q q)
      (by simp [exampleCounterIG] : (1, [Sum.inr 3, Sum.inl 2], 0) ∈ exampleCounterIG.copyRules)
    have hd3 := (hR_emit (v ++ [3]) w hw).add_counters
      (m := exVec (parikh v 0) (parikh v 1) (parikh v 2) 0 0 0 + exVec p p p q q q)
    rw [zero_add] at hd3
    have hRend := CounterIndexedGrammar.Step.copy (G := exampleCounterIG)
      (pre := (v ++ [3] ++ w).map Sum.inr) (post := []) (σ := [])
      (n := exVec 0 0 0 (parikh w 0) (parikh w 1) (parikh w 2) +
        (exVec (parikh v 0) (parikh v 1) (parikh v 2) 0 0 0 + exVec p p p q q q))
      (by simp [exampleCounterIG] : (2, [], 0) ∈ exampleCounterIG.copyRules)
    have hfin_eq : exVec 0 0 0 (parikh w 0) (parikh w 1) (parikh w 2) +
        (exVec (parikh v 0) (parikh v 1) (parikh v 2) 0 0 0 + exVec p p p q q q) + 0 =
        fun _ => kVal := by
      ext i; fin_cases i <;> simp [exVec, p, q, kVal] <;> omega
    rw [hfin_eq] at hRend
    exact (((hd1.trans (.single (by simpa using hST))).trans hd2).trans
      (.single (by simpa [List.append_assoc] using hTR))).trans
      (hd3.trans (.single (by simpa [List.append_assoc] using hRend)))

/-- Unconditional non-vacuity witness for `exampleCounterIG`: `abc$bac ∈ L(exampleCounterIG)`. -/
theorem witness_exampleCounterIG_mem : [0, 1, 2, 3, 1, 0, 2] ∈ exampleCounterIG.lang := by
  rw [exampleCounterIG_lang]
  refine ⟨[0, 1, 2], [1, 0, 2], ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · simp [parikh_count]
  · simp [parikh_count]
  · simp [parikh_count]
  · simp [parikh_count]

/-- Non-membership witness for `exampleCounterIG`: `a$ ∉ L(exampleCounterIG)`. -/
theorem witness_exampleCounterIG_not_mem : [0, 3] ∉ exampleCounterIG.lang := by
  rw [exampleCounterIG_lang]
  rintro ⟨v, w, hv, hw, hv01, _, _, _, heq⟩
  have hv_eq : v = [0] := by
    cases v with
    | nil => simp at heq
    | cons x v' =>
      injection heq with hx hrest
      subst hx
      cases v' with
      | nil => rfl
      | cons y v'' =>
        injection hrest with hy _
        exact False.elim (hv 3 (List.mem_cons_of_mem _ (hy ▸ List.mem_cons_self)) rfl)
  subst hv_eq
  simp [parikh_count] at hv01

/-! ### Construction A: Counter Indexed Grammar from Erased Indexed Grammar -/

private def mapRhsLocal {V α β : Type} (h : Language.Hom α β) (rhs : List (V ⊕ α)) :
    List (V ⊕ β) :=
  rhs.flatMap fun | Sum.inl A => [Sum.inl A] | Sum.inr a => (h [a]).map Sum.inr

private def mapFormLocal {V I α β : Type} (h : Language.Hom α β) (s : IndexedForm V I α) :
    IndexedForm V I β :=
  s.flatMap fun | Sum.inl x => [Sum.inl x] | Sum.inr a => (h [a]).map Sum.inr

private lemma mapRhsLocal_nil {V α β : Type} (h : Language.Hom α β) :
    mapRhsLocal (V := V) h [] = [] := rfl

private lemma mapRhsLocal_cons_inl {V α β : Type} (h : Language.Hom α β) (A : V)
    (rhs : List (V ⊕ α)) :
    mapRhsLocal h (Sum.inl A :: rhs) = Sum.inl A :: mapRhsLocal h rhs := rfl

private lemma mapRhsLocal_cons_inr {V α β : Type} (h : Language.Hom α β) (a : α)
    (rhs : List (V ⊕ α)) :
    mapRhsLocal h (Sum.inr a :: rhs) = (h [a]).map Sum.inr ++ mapRhsLocal h rhs := rfl

private lemma mapFormLocal_nil {V I α β : Type} (h : Language.Hom α β) :
    mapFormLocal (V := V) (I := I) h [] = [] := rfl

private lemma mapFormLocal_cons_inl {V I α β : Type} (h : Language.Hom α β) (x : V × List I)
    (s : IndexedForm V I α) :
    mapFormLocal h (Sum.inl x :: s) = Sum.inl x :: mapFormLocal h s := rfl

private lemma mapFormLocal_cons_inr {V I α β : Type} (h : Language.Hom α β) (a : α)
    (s : IndexedForm V I α) :
    mapFormLocal h (Sum.inr a :: s) = (h [a]).map Sum.inr ++ mapFormLocal h s := rfl

private lemma mapFormLocal_append {V I α β : Type} (h : Language.Hom α β)
    (s₁ s₂ : IndexedForm V I α) :
    mapFormLocal h (s₁ ++ s₂) = mapFormLocal h s₁ ++ mapFormLocal h s₂ :=
  List.flatMap_append

private lemma formVars_mapFormLocal {V I α β : Type} (h : Language.Hom α β)
    (s : IndexedForm V I α) :
    formVars (mapFormLocal h s) = formVars s := by
  induction s with
  | nil => simp [mapFormLocal_nil]
  | cons x s ih =>
    cases x with
    | inl p =>
      rw [mapFormLocal_cons_inl, formVars_cons_inl, formVars_cons_inl, ih]
    | inr a =>
      rw [mapFormLocal_cons_inr, formVars_append, formVars_map_inr, Nat.zero_add,
        formVars_cons_inr, ih]

private lemma mapFormLocal_attachIdx {V I α β : Type} (h : Language.Hom α β) (σ : List I)
    (rhs : List (V ⊕ α)) :
    mapFormLocal h (attachIdx σ rhs) = attachIdx σ (mapRhsLocal h rhs) := by
  induction rhs with
  | nil => rfl
  | cons x rhs ih =>
    cases x with
    | inl A =>
      rw [attachIdx_cons_inl, mapFormLocal_cons_inl, mapRhsLocal_cons_inl, attachIdx_cons_inl, ih]
    | inr a =>
      rw [attachIdx_cons_inr, mapFormLocal_cons_inr, mapRhsLocal_cons_inr, attachIdx_append,
        attachIdx_map_inr, ih]

private lemma mapFormLocal_map_inr {V I α β : Type} (h : Language.Hom α β) (w : List α) :
    mapFormLocal (V := V) (I := I) h (w.map Sum.inr) = (h w).map Sum.inr := by
  induction w with
  | nil => simp [mapFormLocal]
  | cons a w ih =>
    rw [List.map_cons, mapFormLocal_cons_inr, ih]
    conv_rhs => rw [Language.Hom.map_cons, List.map_append]

private lemma rhsVars_mapRhsLocal {V α β : Type} (h : Language.Hom α β) (rhs : List (V ⊕ α)) :
    rhsVars (mapRhsLocal h rhs) = rhsVars rhs := by
  induction rhs with
  | nil => rfl
  | cons x rhs ih =>
    cases x with
    | inl A =>
      rw [mapRhsLocal_cons_inl, rhsVars_cons_inl, rhsVars_cons_inl, ih]
    | inr a =>
      have h0 : ∀ l : List β, rhsVars (l.map (Sum.inr : β → V ⊕ β)) = [] := by
        intro l; induction l with
        | nil => rfl
        | cons b l ihl => rw [List.map_cons, rhsVars_cons_inr, ihl]
      rw [mapRhsLocal_cons_inr, rhsVars_append, h0, List.nil_append, rhsVars_cons_inr, ih]

private lemma isRightLinearRHS_mapRhsLocal {V α β : Type} (h : Language.Hom α β)
    {rhs : List (V ⊕ α)} (hrl : IsRightLinearRHS rhs) :
    IsRightLinearRHS (mapRhsLocal h rhs) := by
  have hmap_inr : ∀ u : List α, mapRhsLocal (V := V) h (u.map Sum.inr) = (h u).map Sum.inr := by
    intro u; induction u with
    | nil => simp [mapRhsLocal]
    | cons a u ih =>
      rw [List.map_cons, mapRhsLocal_cons_inr, ih]
      conv_rhs => rw [Language.Hom.map_cons, List.map_append]
  rw [isRightLinearRHS_iff] at hrl ⊢
  rcases hrl with ⟨u, rfl⟩ | ⟨u, B, rfl⟩
  · left; exact ⟨h u, hmap_inr u⟩
  · right; refine ⟨h u, B, ?_⟩
    rw [mapRhsLocal, List.flatMap_append]
    change mapRhsLocal h (u.map Sum.inr) ++ [Sum.inl B] = _
    rw [hmap_inr u]

private lemma mapFormLocal_split_inl {V I α β : Type} (h : Language.Hom α β) :
    ∀ {s : IndexedForm V I α} {pre' post' : IndexedForm V I β} {x : V × List I},
      mapFormLocal h s = pre' ++ Sum.inl x :: post' →
      ∃ pre post : IndexedForm V I α,
        s = pre ++ Sum.inl x :: post ∧ pre' = mapFormLocal h pre ∧ post' = mapFormLocal h post
  | [], pre', _, x, heq => by simp [mapFormLocal] at heq
  | Sum.inl y :: s, pre', post', x, heq => by
      simp only [mapFormLocal, List.flatMap_cons, List.singleton_append] at heq
      cases pre' with
      | nil =>
        injection heq with hxy hrest
        injection hxy with hxy; subst hxy
        exact ⟨[], s, rfl, rfl, hrest.symm⟩
      | cons z pre'' =>
        injection heq with hzy hrest; subst hzy
        obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapFormLocal_split_inl h hrest
        exact ⟨Sum.inl y :: pre, post, rfl, by simp [mapFormLocal], rfl⟩
  | Sum.inr a :: s, pre', post', x, heq => by
      simp only [mapFormLocal, List.flatMap_cons] at heq
      have hlen : ((h [a]).map (Sum.inr : β → (V × List I) ⊕ β)).length ≤ pre'.length := by
        by_contra hlt
        have hlt' : pre'.length < (h [a]).length := by simpa using hlt
        have hget := congrArg (fun l => l[pre'.length]?) heq
        have hl : ((h [a]).map (Sum.inr : β → (V × List I) ⊕ β) ++
            s.flatMap fun | Sum.inl y => [Sum.inl y] | Sum.inr c => (h [c]).map Sum.inr)[
              pre'.length]? = some (Sum.inr ((h [a])[pre'.length]'hlt')) := by
          rw [List.getElem?_append_left (by simpa using hlt'), List.getElem?_map,
            List.getElem?_eq_getElem hlt']; rfl
        have hr : (pre' ++ Sum.inl x :: post')[pre'.length]? = some (Sum.inl x) := by
          rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        rw [hl, hr] at hget; simp at hget
      let pre'' := pre'.drop (h [a]).length
      have htake : pre'.take (h [a]).length = (h [a]).map Sum.inr := by
        have h1 := congrArg (List.take (h [a]).length) heq
        have hle_m : (h [a]).length ≤ ((h [a]).map (Sum.inr : β → (V × List I) ⊕ β)).length := by
          simp
        have hge_m : ((h [a]).map (Sum.inr : β → (V × List I) ⊕ β)).length ≤ (h [a]).length := by
          simp
        rw [List.take_append_of_le_length hle_m, List.take_of_length_le hge_m,
          List.take_append_of_le_length (by simpa using hlen)] at h1
        exact h1.symm
      have hpre'_eq : pre' = (h [a]).map Sum.inr ++ pre'' := by
        conv_lhs => rw [← List.take_append_drop (h [a]).length pre']
        rw [htake]
      rw [hpre'_eq, List.append_assoc] at heq
      have htail : mapFormLocal h s = pre'' ++ Sum.inl x :: post' :=
        List.append_cancel_left heq
      obtain ⟨pre, post, rfl, hpre_eq, rfl⟩ := mapFormLocal_split_inl h htail
      exact ⟨Sum.inr a :: pre, post, rfl, by simp [mapFormLocal, hpre'_eq, hpre_eq], rfl⟩

/-- Count of counter symbols `Sum.inr i` in an indexed-grammar RHS over `α ⊕ Fin k`. -/
def rhsCounterCount {V α : Type} {k : ℕ} (rhs : List (V ⊕ (α ⊕ Fin k))) : Fin k → ℕ :=
  fun i => (rhs.filterMap fun | Sum.inr (Sum.inr j) => some j | _ => none).count i

theorem rhsCounterCount_apply {V α : Type} {k : ℕ} (rhs : List (V ⊕ (α ⊕ Fin k))) (i : Fin k) :
    rhsCounterCount rhs i =
      (rhs.filterMap fun | Sum.inr (Sum.inr j) => some j | _ => none).count i := by rfl

/-- Count of counter symbols `Sum.inr i` in a sentential form over `α ⊕ Fin k`. -/
def formCounterCount {V I α : Type} {k : ℕ} (s : IndexedForm V I (α ⊕ Fin k)) : Fin k → ℕ :=
  fun i => (s.filterMap fun | Sum.inr (Sum.inr j) => some j | _ => none).count i

theorem formCounterCount_cons_inl {V I α : Type} {k : ℕ} (p : V × List I)
    (s : IndexedForm V I (α ⊕ Fin k)) :
    formCounterCount (Sum.inl p :: s) = formCounterCount s := by
  ext i; rfl

theorem formCounterCount_singleton_inl {V I α : Type} {k : ℕ} (p : V × List I) :
    formCounterCount (α := α) (k := k) [Sum.inl p] = 0 := by
  ext i; rfl

theorem formCounterCount_append {V I α : Type} {k : ℕ}
    (s₁ s₂ : IndexedForm V I (α ⊕ Fin k)) :
    formCounterCount (s₁ ++ s₂) = formCounterCount s₁ + formCounterCount s₂ := by
  ext i; simp [formCounterCount, List.filterMap_append, List.count_append]

theorem formCounterCount_attachIdx {V I α : Type} {k : ℕ} (σ : List I)
    (rhs : List (V ⊕ (α ⊕ Fin k))) :
    formCounterCount (attachIdx σ rhs) = rhsCounterCount rhs := by
  ext i
  induction rhs with
  | nil => rfl
  | cons x rhs ih =>
    cases x with
    | inl A =>
      rw [attachIdx_cons_inl]
      change formCounterCount (attachIdx σ rhs) i = rhsCounterCount rhs i
      exact ih
    | inr y =>
      cases y with
      | inl a =>
        rw [attachIdx_cons_inr]
        change formCounterCount (attachIdx σ rhs) i = rhsCounterCount rhs i
        exact ih
      | inr j =>
        rw [attachIdx_cons_inr]
        simp only [formCounterCount, rhsCounterCount, List.filterMap_cons, List.count_cons] at ih ⊢
        rw [ih]

theorem formCounterCount_map_inr {V I α : Type} {k : ℕ} (w : List (α ⊕ Fin k)) :
    formCounterCount (V := V) (I := I) (w.map Sum.inr) = fun i => parikh w (Sum.inr i) := by
  classical
  ext i
  induction w with
  | nil => simp [formCounterCount]
  | cons x w ih =>
    rw [parikh_cons, Pi.add_apply, parikh_singleton_apply]
    cases x with
    | inl a =>
      simp only [List.map_cons, formCounterCount, List.filterMap_cons, reduceCtorEq, ↓reduceIte,
        zero_add] at ih ⊢
      exact ih
    | inr j =>
      simp only [List.map_cons, formCounterCount, List.filterMap_cons, List.count_cons,
        Sum.inr.injEq, beq_iff_eq] at ih ⊢
      by_cases hji : j = i
      · subst hji; rw [ih]; simp only [↓reduceIte, add_comm]
      · have hne : ¬ (i = j) := Ne.symm hji
        rw [ih]; simp only [hji, hne, ↓reduceIte, add_zero, zero_add]

/-- Convert an indexed grammar `G` over `α ⊕ Fin k` into a `k`-counter indexed grammar over `α`
whose productions erase counter letters `Sum.inr i` while adding their multiplicity to counter `i`
(`main.tex:1020-1025, 1120-1124`). -/
noncomputable def counterIGOfErasure {V I α : Type} {k : ℕ}
    (G : IndexedGrammar V I (α ⊕ Fin k)) : CounterIndexedGrammar V I α k :=
  let _ := Classical.decEq V
  let _ := Classical.decEq I
  let _ := Classical.decEq α
  let h := eraseRightHom α (Fin k)
  { start := G.start
    copyRules := G.copyRules.image fun r => (r.1, mapRhsLocal h r.2, rhsCounterCount r.2)
    pushRules := G.pushRules.image fun r => (r.1, r.2.1, r.2.2, 0)
    popRules := G.popRules.image fun r => (r.1, r.2.1, mapRhsLocal h r.2.2, rhsCounterCount r.2.2) }

theorem counterIGOfErasure_isLinear {V I α : Type} {k : ℕ}
    {G : IndexedGrammar V I (α ⊕ Fin k)} (hlin : G.IsLinear) :
    (counterIGOfErasure G).IsLinear := by
  classical
  rw [CounterIndexedGrammar.isLinear_iff, IndexedGrammar.isLinear_iff]
  rw [IndexedGrammar.isLinear_iff] at hlin
  constructor
  · intro r hr
    dsimp only [CounterIndexedGrammar.underlying, counterIGOfErasure] at hr
    rcases Finset.mem_image.mp hr with ⟨_, hr', rfl⟩
    rcases Finset.mem_image.mp hr' with ⟨r₀, hr₀, rfl⟩
    simpa [rhsVars_mapRhsLocal] using hlin.1 r₀ hr₀
  · intro r hr
    dsimp only [CounterIndexedGrammar.underlying, counterIGOfErasure] at hr
    rcases Finset.mem_image.mp hr with ⟨_, hr', rfl⟩
    rcases Finset.mem_image.mp hr' with ⟨r₀, hr₀, rfl⟩
    simpa [rhsVars_mapRhsLocal] using hlin.2 r₀ hr₀

theorem counterIGOfErasure_isRightLinear {V I α : Type} {k : ℕ}
    {G : IndexedGrammar V I (α ⊕ Fin k)} (hrl : G.IsRightLinear) :
    (counterIGOfErasure G).IsRightLinear := by
  classical
  rw [CounterIndexedGrammar.isRightLinear_iff, IndexedGrammar.isRightLinear_iff]
  rw [IndexedGrammar.isRightLinear_iff] at hrl
  constructor
  · intro r hr
    dsimp only [CounterIndexedGrammar.underlying, counterIGOfErasure] at hr
    rcases Finset.mem_image.mp hr with ⟨_, hr', rfl⟩
    rcases Finset.mem_image.mp hr' with ⟨r₀, hr₀, rfl⟩
    exact isRightLinearRHS_mapRhsLocal _ (hrl.1 r₀ hr₀)
  · intro r hr
    dsimp only [CounterIndexedGrammar.underlying, counterIGOfErasure] at hr
    rcases Finset.mem_image.mp hr with ⟨_, hr', rfl⟩
    rcases Finset.mem_image.mp hr' with ⟨r₀, hr₀, rfl⟩
    exact isRightLinearRHS_mapRhsLocal _ (hrl.2 r₀ hr₀)

private lemma counterIGOfErasure_step_bwd {V I α : Type} {k : ℕ}
    {G : IndexedGrammar V I (α ⊕ Fin k)} {s₁ : IndexedForm V I (α ⊕ Fin k)}
    {s₂' : IndexedForm V I α} {n₂ : Fin k → ℕ}
    (hs : (counterIGOfErasure G).Step (mapFormLocal (eraseRightHom α (Fin k)) s₁,
      formCounterCount s₁) (s₂', n₂)) :
    ∃ s₂ : IndexedForm V I (α ⊕ Fin k),
      s₂' = mapFormLocal (eraseRightHom α (Fin k)) s₂ ∧
      n₂ = formCounterCount s₂ ∧ G.Step s₁ s₂ := by
  classical
  let h := eraseRightHom α (Fin k)
  generalize hx : (mapFormLocal h s₁, formCounterCount s₁) = x at hs
  cases hs with
  | @copy pre' post' A σ rhs' c n htr' =>
    injection hx with hs1 hn1; subst hn1
    obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapFormLocal_split_inl h hs1
    dsimp only [counterIGOfErasure] at htr'
    rcases Finset.mem_image.mp htr' with ⟨⟨A₀, rhs⟩, htr, hEq⟩
    injection hEq with hA hpair; injection hpair with hrhs hc; subst hA; subst hrhs; subst hc
    refine ⟨pre ++ attachIdx σ rhs ++ post,
      by dsimp only [h]; simp only [mapFormLocal_append, mapFormLocal_attachIdx, List.append_assoc],
      ?_, IndexedGrammar.Step.copy htr⟩
    rw [formCounterCount_append, formCounterCount_append, formCounterCount_append,
      formCounterCount_cons_inl, formCounterCount_attachIdx]
    abel
  | @push pre' post' A B f σ c n htr' =>
    injection hx with hs1 hn1; subst hn1
    obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapFormLocal_split_inl h hs1
    dsimp only [counterIGOfErasure] at htr'
    rcases Finset.mem_image.mp htr' with ⟨⟨A₀, B₀, f₀⟩, htr, hEq⟩
    injection hEq with hA hpair; injection hpair with hB hpair2; injection hpair2 with hf hc
    subst hA; subst hB; subst hf; subst hc
    refine ⟨pre ++ Sum.inl (B₀, f₀ :: σ) :: post,
      by rw [mapFormLocal_append, mapFormLocal_cons_inl], ?_,
      IndexedGrammar.Step.push htr⟩
    rw [add_zero, formCounterCount_append, formCounterCount_append, formCounterCount_cons_inl,
      formCounterCount_cons_inl]
  | @pop pre' post' A f σ rhs' c n htr' =>
    injection hx with hs1 hn1; subst hn1
    obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapFormLocal_split_inl h hs1
    dsimp only [counterIGOfErasure] at htr'
    rcases Finset.mem_image.mp htr' with ⟨⟨A₀, f₀, rhs⟩, htr, hEq⟩
    injection hEq with hA hpair; injection hpair with hf hpair2; injection hpair2 with hrhs hc
    subst hA; subst hf; subst hrhs; subst hc
    refine ⟨pre ++ attachIdx σ rhs ++ post,
      by dsimp only [h]; simp only [mapFormLocal_append, mapFormLocal_attachIdx, List.append_assoc],
      ?_, IndexedGrammar.Step.pop htr⟩
    rw [formCounterCount_append, formCounterCount_append, formCounterCount_append,
      formCounterCount_cons_inl, formCounterCount_attachIdx]
    abel

theorem counterIGOfErasure_isUncontrolledIndex {V I α : Type} {k : ℕ}
    {G : IndexedGrammar V I (α ⊕ Fin k)} {r : ℕ} (hu : G.IsUncontrolledIndex r) :
    (counterIGOfErasure G).IsUncontrolledIndex r := by
  classical
  let h := eraseRightHom α (Fin k)
  let G' := (counterIGOfErasure G).underlying
  have hstep_bwd : ∀ {s₁ : IndexedForm V I (α ⊕ Fin k)} {s₂' : IndexedForm V I α},
      G'.Step (mapFormLocal h s₁) s₂' →
      ∃ s₂ : IndexedForm V I (α ⊕ Fin k), s₂' = mapFormLocal h s₂ ∧ G.Step s₁ s₂ := by
    intro s₁ s₂' hs
    generalize hs1 : mapFormLocal h s₁ = s₁' at hs
    cases hs with
    | @copy pre' post' A σ rhs' htr' =>
      obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapFormLocal_split_inl h hs1
      dsimp only [G', CounterIndexedGrammar.underlying, counterIGOfErasure] at htr'
      rcases Finset.mem_image.mp htr' with ⟨_, hr1, hEq1⟩
      rcases Finset.mem_image.mp hr1 with ⟨⟨A₀, rhs⟩, htr, rfl⟩
      injection hEq1 with hA hrhs; subst hA; subst hrhs
      exact ⟨pre ++ attachIdx σ rhs ++ post,
        by dsimp only [h]
           simp only [mapFormLocal_append, mapFormLocal_attachIdx, List.append_assoc],
        IndexedGrammar.Step.copy htr⟩
    | @push pre' post' A B f σ htr' =>
      obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapFormLocal_split_inl h hs1
      dsimp only [G', CounterIndexedGrammar.underlying, counterIGOfErasure] at htr'
      rcases Finset.mem_image.mp htr' with ⟨_, hr1, hEq1⟩
      rcases Finset.mem_image.mp hr1 with ⟨⟨A₀, B₀, f₀⟩, htr, rfl⟩
      injection hEq1 with hA hpair; injection hpair with hB hf; subst hA; subst hB; subst hf
      exact ⟨pre ++ Sum.inl (B₀, f₀ :: σ) :: post,
        by rw [mapFormLocal_append, mapFormLocal_cons_inl],
        IndexedGrammar.Step.push htr⟩
    | @pop pre' post' A f σ rhs' htr' =>
      obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapFormLocal_split_inl h hs1
      dsimp only [G', CounterIndexedGrammar.underlying, counterIGOfErasure] at htr'
      rcases Finset.mem_image.mp htr' with ⟨_, hr1, hEq1⟩
      rcases Finset.mem_image.mp hr1 with ⟨⟨A₀, f₀, rhs⟩, htr, rfl⟩
      injection hEq1 with hA hpair; injection hpair with hf hrhs; subst hA; subst hf; subst hrhs
      exact ⟨pre ++ attachIdx σ rhs ++ post,
        by dsimp only [h]
           simp only [mapFormLocal_append, mapFormLocal_attachIdx, List.append_assoc],
        IndexedGrammar.Step.pop htr⟩
  have hder_bwd : ∀ {s₁ : IndexedForm V I (α ⊕ Fin k)} {s₂' : IndexedForm V I α},
      G'.Derives (mapFormLocal h s₁) s₂' →
      ∃ s₂ : IndexedForm V I (α ⊕ Fin k), s₂' = mapFormLocal h s₂ ∧ G.Derives s₁ s₂ := by
    intro s₁ s₂' hd
    refine hd.tail_induction_on
      (P := fun s' => ∃ s, s' = mapFormLocal h s ∧ G.Derives s₁ s) ⟨s₁, rfl, .refl _⟩ ?_
    intro _ _ _ hs ⟨sb, hbeq, hdb⟩
    subst hbeq
    obtain ⟨sc, rfl, hsc⟩ := hstep_bwd hs
    exact ⟨sc, rfl, hdb.trans (.single hsc)⟩
  have heq_map_inr : ∀ {s : IndexedForm V I (α ⊕ Fin k)}, formVars s = 0 →
      ∃ w : List (α ⊕ Fin k), s = w.map Sum.inr := by
    intro s; induction s with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x s ih =>
      cases x with
      | inl _ => intro h0; simp at h0
      | inr a => intro h0; simp only [formVars_cons_inr] at h0
                 obtain ⟨w, rfl⟩ := ih h0; exact ⟨a :: w, rfl⟩
  rw [IndexedGrammar.isUncontrolledIndex_iff] at hu
  rw [CounterIndexedGrammar.isUncontrolledIndex_iff, IndexedGrammar.isUncontrolledIndex_iff]
  intro s' w' h1 h2
  have h0 : mapFormLocal (V := V) (I := I) h [Sum.inl (G.start, [])] = [Sum.inl (G.start, [])] :=
    rfl
  obtain ⟨s, rfl, hd1⟩ := hder_bwd (h0.symm ▸ h1)
  obtain ⟨s_end, hend_eq, hd2⟩ := hder_bwd h2
  have hfv0 : formVars s_end = 0 := by
    have := formVars_mapFormLocal h s_end
    rw [← hend_eq, formVars_map_inr] at this
    exact this.symm
  obtain ⟨w, rfl⟩ := heq_map_inr hfv0
  rw [formVars_mapFormLocal]
  exact hu s w hd1 hd2

theorem counterIGOfErasure_lang {V I α : Type} {k : ℕ}
    (G : IndexedGrammar V I (α ⊕ Fin k)) :
    (counterIGOfErasure G).lang =
      ({ w ∈ G.lang | ∀ i j : Fin k, parikh w (Sum.inr i) = parikh w (Sum.inr j) }).image
        (eraseRightHom α (Fin k)) := by
  classical
  let h := eraseRightHom α (Fin k)
  let Gc := counterIGOfErasure G
  have hfwd : ∀ {s₁ s₂ : IndexedForm V I (α ⊕ Fin k)}, G.Derives s₁ s₂ →
      Gc.Derives (mapFormLocal h s₁, formCounterCount s₁)
        (mapFormLocal h s₂, formCounterCount s₂) := by
    intro s₁ s₂ hd
    refine hd.tail_induction_on
      (P := fun s => Gc.Derives (mapFormLocal h s₁, formCounterCount s₁)
        (mapFormLocal h s, formCounterCount s))
      (.refl _) ?_
    intro _ _ _ hs ih
    refine ih.trans (.single ?_)
    cases hs with
    | @copy pre post A σ rhs htr =>
      have htr' : (A, mapRhsLocal h rhs, rhsCounterCount rhs) ∈ Gc.copyRules :=
        Finset.mem_image.mpr ⟨(A, rhs), htr, rfl⟩
      have hst := CounterIndexedGrammar.Step.copy (G := Gc) (pre := mapFormLocal h pre)
        (post := mapFormLocal h post) (σ := σ) (n :=
          formCounterCount (pre ++ Sum.inl (A, σ) :: post))
        htr'
      have hcnt : formCounterCount (pre ++ Sum.inl (A, σ) :: post) + rhsCounterCount rhs =
          formCounterCount (pre ++ attachIdx σ rhs ++ post) := by
        rw [formCounterCount_append, formCounterCount_append, formCounterCount_append,
          formCounterCount_cons_inl, formCounterCount_attachIdx]
        abel
      rw [hcnt] at hst
      rw [mapFormLocal_append, mapFormLocal_cons_inl, mapFormLocal_append, mapFormLocal_append,
        mapFormLocal_attachIdx]
      exact hst
    | @push pre post A B f σ htr =>
      have htr' : (A, B, f, 0) ∈ Gc.pushRules :=
        Finset.mem_image.mpr ⟨(A, B, f), htr, rfl⟩
      have hst := CounterIndexedGrammar.Step.push (G := Gc) (pre := mapFormLocal h pre)
        (post := mapFormLocal h post) (σ := σ) (n :=
          formCounterCount (pre ++ Sum.inl (A, σ) :: post))
        htr'
      have hcnt : formCounterCount (pre ++ Sum.inl (A, σ) :: post) + 0 =
          formCounterCount (pre ++ Sum.inl (B, f :: σ) :: post) := by
        rw [add_zero, formCounterCount_append, formCounterCount_append, formCounterCount_cons_inl,
          formCounterCount_cons_inl]
      rw [hcnt] at hst
      rw [mapFormLocal_append, mapFormLocal_cons_inl, mapFormLocal_append, mapFormLocal_cons_inl]
      exact hst
    | @pop pre post A f σ rhs htr =>
      have htr' : (A, f, mapRhsLocal h rhs, rhsCounterCount rhs) ∈ Gc.popRules :=
        Finset.mem_image.mpr ⟨(A, f, rhs), htr, rfl⟩
      have hst := CounterIndexedGrammar.Step.pop (G := Gc) (pre := mapFormLocal h pre)
        (post := mapFormLocal h post) (σ := σ)
        (n := formCounterCount (pre ++ Sum.inl (A, f :: σ) :: post)) htr'
      have hcnt : formCounterCount (pre ++ Sum.inl (A, f :: σ) :: post) + rhsCounterCount rhs =
          formCounterCount (pre ++ attachIdx σ rhs ++ post) := by
        rw [formCounterCount_append, formCounterCount_append, formCounterCount_append,
          formCounterCount_cons_inl, formCounterCount_attachIdx]
        abel
      rw [hcnt] at hst
      rw [mapFormLocal_append, mapFormLocal_cons_inl, mapFormLocal_append, mapFormLocal_append,
        mapFormLocal_attachIdx]
      exact hst
  have hbwd : ∀ {s₁ : IndexedForm V I (α ⊕ Fin k)} {x : IndexedForm V I α × (Fin k → ℕ)},
      Gc.Derives (mapFormLocal h s₁, formCounterCount s₁) x →
      ∃ s₂ : IndexedForm V I (α ⊕ Fin k),
        x.1 = mapFormLocal h s₂ ∧ x.2 = formCounterCount s₂ ∧ G.Derives s₁ s₂ := by
    intro s₁ x hd
    refine hd.tail_induction_on
      (P := fun y => ∃ s, y.1 = mapFormLocal h s ∧ y.2 = formCounterCount s ∧ G.Derives s₁ s)
      ⟨s₁, rfl, rfl, .refl _⟩ ?_
    intro y z _ hs ⟨sb, hy1, hy2, hdb⟩
    have hyeq : y = (mapFormLocal h sb, formCounterCount sb) := Prod.ext hy1 hy2
    rw [hyeq] at hs
    obtain ⟨sc, hz1, hz2, hsc⟩ := counterIGOfErasure_step_bwd (s₂' := z.1) (n₂ := z.2) hs
    exact ⟨sc, hz1, hz2, hdb.trans (.single hsc)⟩
  have heq_map_inr : ∀ {s : IndexedForm V I (α ⊕ Fin k)}, formVars s = 0 →
      ∃ w : List (α ⊕ Fin k), s = w.map Sum.inr := by
    intro s; induction s with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x s ih =>
      cases x with
      | inl _ => intro h0; simp at h0
      | inr a => intro h0; simp only [formVars_cons_inr] at h0
                 obtain ⟨w, rfl⟩ := ih h0; exact ⟨a :: w, rfl⟩
  ext u
  rw [CounterIndexedGrammar.mem_lang]
  change (∃ n, (∀ i j : Fin k, n i = n j) ∧
      (counterIGOfErasure G).Derives ([Sum.inl ((counterIGOfErasure G).start, [])], 0)
        (u.map Sum.inr, n)) ↔
    u ∈ Set.image (eraseRightHom α (Fin k))
      { w | w ∈ G.lang ∧ ∀ i j : Fin k, parikh w (Sum.inr i) = parikh w (Sum.inr j) }
  rw [Set.mem_image]
  constructor
  · rintro ⟨n, hbal, hd⟩
    have h0 : (mapFormLocal (V := V) (I := I) h [Sum.inl (G.start, [])],
        formCounterCount (V := V) (I := I) (α := α) (k := k) [Sum.inl (G.start, [])]) =
        ([Sum.inl (Gc.start, [])], 0) :=
      Prod.ext rfl (formCounterCount_singleton_inl (α := α) (G.start, ([] : List I)))
    obtain ⟨s, hs_eq, hn_eq, hder⟩ := hbwd (h0.symm ▸ hd)
    have hfv0 : formVars s = 0 := by
      have := formVars_mapFormLocal h s
      rw [← hs_eq, formVars_map_inr] at this
      exact this.symm
    obtain ⟨w, rfl⟩ := heq_map_inr hfv0
    rw [mapFormLocal_map_inr] at hs_eq
    have hu_eq : h w = u := (List.map_injective_iff.mpr Sum.inr_injective hs_eq).symm
    rw [formCounterCount_map_inr] at hn_eq
    refine ⟨w, ⟨IndexedGrammar.mem_lang.mpr hder, fun i j => ?_⟩, hu_eq⟩
    dsimp only at hn_eq
    have := hbal i j; rw [hn_eq] at this; exact this
  · rintro ⟨w, ⟨hwG, hbal⟩, rfl⟩
    have hder := hfwd (IndexedGrammar.mem_lang.mp hwG)
    rw [mapFormLocal_map_inr, formCounterCount_map_inr] at hder
    have h0 : (mapFormLocal (V := V) (I := I) h [Sum.inl (G.start, [])],
        formCounterCount (V := V) (I := I) (α := α) (k := k) [Sum.inl (G.start, [])]) =
        ([Sum.inl (Gc.start, [])], 0) :=
      Prod.ext rfl (formCounterCount_singleton_inl (α := α) (G.start, ([] : List I)))
    rw [h0] at hder
    exact ⟨fun i => parikh w (Sum.inr i), hbal, hder⟩


/-! ### Construction C: Homomorphism Closure of Counter Indexed Grammars (`main.tex:1029`) -/

private noncomputable def homCounterIG {V I α β : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) (h : Language.Hom α β) :
    CounterIndexedGrammar V I β k :=
  let _ := Classical.decEq V
  let _ := Classical.decEq I
  let _ := Classical.decEq β
  { start := G.start
    copyRules := G.copyRules.image fun r => (r.1, mapRhsLocal h r.2.1, r.2.2)
    pushRules := G.pushRules
    popRules := G.popRules.image fun r => (r.1, r.2.1, mapRhsLocal h r.2.2.1, r.2.2.2) }

private lemma homCounterIG_isLinear {V I α β : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} (hlin : G.IsLinear) (h : Language.Hom α β) :
    (homCounterIG G h).IsLinear := by
  classical
  rw [CounterIndexedGrammar.isLinear_iff, IndexedGrammar.isLinear_iff] at hlin ⊢
  constructor
  · intro r hr
    dsimp only [CounterIndexedGrammar.underlying, homCounterIG] at hr
    rcases Finset.mem_image.mp hr with ⟨_, hr1, rfl⟩
    rcases Finset.mem_image.mp hr1 with ⟨r₀, hr₀, rfl⟩
    have hu : (r₀.1, r₀.2.1) ∈ G.underlying.copyRules := Finset.mem_image.mpr ⟨r₀, hr₀, rfl⟩
    simpa [rhsVars_mapRhsLocal] using hlin.1 _ hu
  · intro r hr
    dsimp only [CounterIndexedGrammar.underlying, homCounterIG] at hr
    rcases Finset.mem_image.mp hr with ⟨_, hr1, rfl⟩
    rcases Finset.mem_image.mp hr1 with ⟨r₀, hr₀, rfl⟩
    have hu : (r₀.1, r₀.2.1, r₀.2.2.1) ∈ G.underlying.popRules :=
      Finset.mem_image.mpr ⟨r₀, hr₀, rfl⟩
    simpa [rhsVars_mapRhsLocal] using hlin.2 _ hu

private lemma homCounterIG_isUncontrolledIndex {V I α β : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} {r : ℕ} (hu : G.IsUncontrolledIndex r)
    (h : Language.Hom α β) :
    (homCounterIG G h).IsUncontrolledIndex r := by
  classical
  let G' := (homCounterIG G h).underlying
  have hstep_bwd : ∀ {s₁ : IndexedForm V I α} {s₂' : IndexedForm V I β},
      G'.Step (mapFormLocal h s₁) s₂' →
      ∃ s₂ : IndexedForm V I α, s₂' = mapFormLocal h s₂ ∧ G.underlying.Step s₁ s₂ := by
    intro s₁ s₂' hs
    generalize hs1 : mapFormLocal h s₁ = s₁' at hs
    cases hs with
    | @copy pre' post' A σ rhs' htr' =>
      obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapFormLocal_split_inl h hs1
      dsimp only [G', CounterIndexedGrammar.underlying, homCounterIG] at htr'
      rcases Finset.mem_image.mp htr' with ⟨_, hr1, hEq⟩
      rcases Finset.mem_image.mp hr1 with ⟨r₀, hr₀, rfl⟩
      injection hEq with hA hrhs; subst hA; subst hrhs
      have huR : (r₀.1, r₀.2.1) ∈ G.underlying.copyRules := Finset.mem_image.mpr ⟨r₀, hr₀, rfl⟩
      exact ⟨pre ++ attachIdx σ r₀.2.1 ++ post,
        by simp only [mapFormLocal_append, mapFormLocal_attachIdx, List.append_assoc],
        IndexedGrammar.Step.copy huR⟩
    | @push pre' post' A B f σ htr' =>
      obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapFormLocal_split_inl h hs1
      dsimp only [G', CounterIndexedGrammar.underlying, homCounterIG] at htr'
      exact ⟨pre ++ Sum.inl (B, f :: σ) :: post,
        by rw [mapFormLocal_append, mapFormLocal_cons_inl],
        IndexedGrammar.Step.push htr'⟩
    | @pop pre' post' A f σ rhs' htr' =>
      obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapFormLocal_split_inl h hs1
      dsimp only [G', CounterIndexedGrammar.underlying, homCounterIG] at htr'
      rcases Finset.mem_image.mp htr' with ⟨_, hr1, hEq⟩
      rcases Finset.mem_image.mp hr1 with ⟨r₀, hr₀, rfl⟩
      injection hEq with hA hpair; injection hpair with hf hrhs; subst hA; subst hf; subst hrhs
      have huR : (r₀.1, r₀.2.1, r₀.2.2.1) ∈ G.underlying.popRules :=
        Finset.mem_image.mpr ⟨r₀, hr₀, rfl⟩
      exact ⟨pre ++ attachIdx σ r₀.2.2.1 ++ post,
        by simp only [mapFormLocal_append, mapFormLocal_attachIdx, List.append_assoc],
        IndexedGrammar.Step.pop huR⟩
  have hder_bwd : ∀ {s₁ : IndexedForm V I α} {s₂' : IndexedForm V I β},
      G'.Derives (mapFormLocal h s₁) s₂' →
      ∃ s₂ : IndexedForm V I α, s₂' = mapFormLocal h s₂ ∧ G.underlying.Derives s₁ s₂ := by
    intro s₁ s₂' hd
    refine hd.tail_induction_on
      (P := fun s' => ∃ s, s' = mapFormLocal h s ∧ G.underlying.Derives s₁ s)
      ⟨s₁, rfl, .refl _⟩ ?_
    intro _ _ _ hs ⟨sb, hbeq, hdb⟩
    subst hbeq
    obtain ⟨sc, rfl, hsc⟩ := hstep_bwd hs
    exact ⟨sc, rfl, hdb.trans (.single hsc)⟩
  have heq_map_inr : ∀ {s : IndexedForm V I α}, formVars s = 0 →
      ∃ w : List α, s = w.map Sum.inr := by
    intro s; induction s with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x s ih =>
      cases x with
      | inl _ => intro h0; simp at h0
      | inr a => intro h0; simp only [formVars_cons_inr] at h0
                 obtain ⟨w, rfl⟩ := ih h0; exact ⟨a :: w, rfl⟩
  rw [CounterIndexedGrammar.isUncontrolledIndex_iff, IndexedGrammar.isUncontrolledIndex_iff] at hu ⊢
  intro s' w' h1 h2
  have h0 : mapFormLocal (V := V) (I := I) h [Sum.inl (G.start, [])] = [Sum.inl (G.start, [])] :=
    rfl
  obtain ⟨s, rfl, hd1⟩ := hder_bwd (h0.symm ▸ h1)
  obtain ⟨s_end, hend_eq, hd2⟩ := hder_bwd h2
  have hfv0 : formVars s_end = 0 := by
    have := formVars_mapFormLocal h s_end
    rw [← hend_eq, formVars_map_inr] at this
    exact this.symm
  obtain ⟨w, rfl⟩ := heq_map_inr hfv0
  rw [formVars_mapFormLocal]
  exact hu s w hd1 hd2

private lemma homCounterIG_lang {V I α β : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) (h : Language.Hom α β) :
    (homCounterIG G h).lang = G.lang.image h := by
  classical
  let Gh := homCounterIG G h
  have hfwd : ∀ {x y : IndexedForm V I α × (Fin k → ℕ)}, G.Derives x y →
      Gh.Derives (mapFormLocal h x.1, x.2) (mapFormLocal h y.1, y.2) := by
    intro x y hd
    refine hd.tail_induction_on
      (P := fun z => Gh.Derives (mapFormLocal h x.1, x.2) (mapFormLocal h z.1, z.2))
      (.refl _) ?_
    intro _ _ _ hs ih
    refine ih.trans (.single ?_)
    cases hs with
    | @copy pre post A σ rhs c n htr =>
      have htr' : (A, mapRhsLocal h rhs, c) ∈ Gh.copyRules :=
        Finset.mem_image.mpr ⟨(A, rhs, c), htr, rfl⟩
      rw [mapFormLocal_append, mapFormLocal_cons_inl, mapFormLocal_append, mapFormLocal_append,
        mapFormLocal_attachIdx]
      exact CounterIndexedGrammar.Step.copy (G := Gh) (pre := mapFormLocal h pre)
        (post := mapFormLocal h post) (σ := σ) (n := n) htr'
    | @push pre post A B f σ c n htr =>
      rw [mapFormLocal_append, mapFormLocal_cons_inl, mapFormLocal_append, mapFormLocal_cons_inl]
      exact CounterIndexedGrammar.Step.push (G := Gh) (pre := mapFormLocal h pre)
        (post := mapFormLocal h post) (σ := σ) (n := n) htr
    | @pop pre post A f σ rhs c n htr =>
      have htr' : (A, f, mapRhsLocal h rhs, c) ∈ Gh.popRules :=
        Finset.mem_image.mpr ⟨(A, f, rhs, c), htr, rfl⟩
      rw [mapFormLocal_append, mapFormLocal_cons_inl, mapFormLocal_append, mapFormLocal_append,
        mapFormLocal_attachIdx]
      exact CounterIndexedGrammar.Step.pop (G := Gh) (pre := mapFormLocal h pre)
        (post := mapFormLocal h post) (σ := σ) (n := n) htr'
  have hstep_bwd : ∀ {s₁ : IndexedForm V I α} {n₁ : Fin k → ℕ} {s₂' : IndexedForm V I β}
      {n₂ : Fin k → ℕ}, Gh.Step (mapFormLocal h s₁, n₁) (s₂', n₂) →
      ∃ s₂ : IndexedForm V I α, s₂' = mapFormLocal h s₂ ∧ G.Step (s₁, n₁) (s₂, n₂) := by
    intro s₁ n₁ s₂' n₂ hs
    generalize hx : (mapFormLocal h s₁, n₁) = x at hs
    cases hs with
    | @copy pre' post' A σ rhs' c n htr' =>
      injection hx with hs1 hn1; subst hn1
      obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapFormLocal_split_inl h hs1
      dsimp only [Gh, homCounterIG] at htr'
      rcases Finset.mem_image.mp htr' with ⟨⟨A₀, rhs, c₀⟩, htr, hEq⟩
      injection hEq with hA hpair; injection hpair with hrhs hc; subst hA; subst hrhs; subst hc
      exact ⟨pre ++ attachIdx σ rhs ++ post,
        by simp only [mapFormLocal_append, mapFormLocal_attachIdx, List.append_assoc],
        CounterIndexedGrammar.Step.copy htr⟩
    | @push pre' post' A B f σ c n htr' =>
      injection hx with hs1 hn1; subst hn1
      obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapFormLocal_split_inl h hs1
      exact ⟨pre ++ Sum.inl (B, f :: σ) :: post,
        by rw [mapFormLocal_append, mapFormLocal_cons_inl],
        CounterIndexedGrammar.Step.push htr'⟩
    | @pop pre' post' A f σ rhs' c n htr' =>
      injection hx with hs1 hn1; subst hn1
      obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapFormLocal_split_inl h hs1
      dsimp only [Gh, homCounterIG] at htr'
      rcases Finset.mem_image.mp htr' with ⟨⟨A₀, f₀, rhs, c₀⟩, htr, hEq⟩
      injection hEq with hA hpair; injection hpair with hf hpair2; injection hpair2 with hrhs hc
      subst hA; subst hf; subst hrhs; subst hc
      exact ⟨pre ++ attachIdx σ rhs ++ post,
        by simp only [mapFormLocal_append, mapFormLocal_attachIdx, List.append_assoc],
        CounterIndexedGrammar.Step.pop htr⟩
  have hbwd : ∀ {s₁ : IndexedForm V I α} {n₁ : Fin k → ℕ} {y : IndexedForm V I β × (Fin k → ℕ)},
      Gh.Derives (mapFormLocal h s₁, n₁) y →
      ∃ s₂ : IndexedForm V I α, y.1 = mapFormLocal h s₂ ∧ G.Derives (s₁, n₁) (s₂, y.2) := by
    intro s₁ n₁ y hd
    refine hd.tail_induction_on
      (P := fun z => ∃ s, z.1 = mapFormLocal h s ∧ G.Derives (s₁, n₁) (s, z.2))
      ⟨s₁, rfl, .refl _⟩ ?_
    intro y₁ y₂ _ hs ⟨sb, hy1, hdb⟩
    have hy : y₁ = (mapFormLocal h sb, y₁.2) := Prod.ext hy1 rfl
    rw [hy] at hs
    obtain ⟨sc, hz1, hsc⟩ := hstep_bwd (s₂' := y₂.1) (n₂ := y₂.2) hs
    exact ⟨sc, hz1, hdb.trans (.single hsc)⟩
  have heq_map_inr : ∀ {s : IndexedForm V I α}, formVars s = 0 →
      ∃ w : List α, s = w.map Sum.inr := by
    intro s; induction s with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x s ih =>
      cases x with
      | inl _ => intro h0; simp at h0
      | inr a => intro h0; simp only [formVars_cons_inr] at h0
                 obtain ⟨w, rfl⟩ := ih h0; exact ⟨a :: w, rfl⟩
  ext u
  rw [CounterIndexedGrammar.mem_lang, Language.mem_image]
  constructor
  · rintro ⟨n, hbal, hd⟩
    obtain ⟨s, hs_eq, hder⟩ := hbwd (s₁ := [Sum.inl (G.start, [])]) (n₁ := 0) hd
    have hfv0 : formVars s = 0 := by
      have := formVars_mapFormLocal h s
      rw [← hs_eq, formVars_map_inr] at this
      exact this.symm
    obtain ⟨w, rfl⟩ := heq_map_inr hfv0
    rw [mapFormLocal_map_inr] at hs_eq
    have hu : h w = u := (List.map_injective_iff.mpr Sum.inr_injective hs_eq).symm
    exact ⟨w, ⟨n, hbal, hder⟩, hu⟩
  · rintro ⟨w, ⟨n, hbal, hd⟩, rfl⟩
    have hder := hfwd hd
    rw [mapFormLocal_map_inr] at hder
    exact ⟨n, hbal, hder⟩

/-- `ilinC_Family` is closed under homomorphisms (`main.tex:1029`). -/
theorem ilinC_Family_hom {α β : Type} [Finite α] [Finite β] {L : Language α}
    (hL : L ∈ ilinC_Family.mem α) (h : Language.Hom α β) : L.image h ∈ ilinC_Family.mem β := by
  rcases mem_ilinC_Family_iff.mp hL with ⟨V, I, hV, hI, k, hk, G, hlin, rfl⟩
  exact mem_ilinC_Family_iff.mpr
    ⟨V, I, hV, hI, k, hk, homCounterIG G h, homCounterIG_isLinear hlin h, homCounterIG_lang G h⟩

/-- `ufinC_Family` is closed under homomorphisms. -/
theorem ufinC_Family_hom {α β : Type} [Finite α] [Finite β] {L : Language α}
    (hL : L ∈ ufinC_Family.mem α) (h : Language.Hom α β) : L.image h ∈ ufinC_Family.mem β := by
  rcases mem_ufinC_Family_iff.mp hL with ⟨V, I, hV, hI, k, hk, G, huf, rfl⟩
  rcases IndexedGrammar.isUncontrolledFiniteIndex_iff.mp
      (CounterIndexedGrammar.isUncontrolledFiniteIndex_iff.mp huf) with ⟨r, hu⟩
  exact mem_ufinC_Family_iff.mpr
    ⟨V, I, hV, hI, k, hk, homCounterIG G h,
      CounterIndexedGrammar.isUncontrolledFiniteIndex_iff.mpr
        (IndexedGrammar.isUncontrolledFiniteIndex_iff.mpr
          ⟨r, CounterIndexedGrammar.isUncontrolledIndex_iff.mp
            (homCounterIG_isUncontrolledIndex
              (CounterIndexedGrammar.isUncontrolledIndex_iff.mpr hu) h)⟩),
      homCounterIG_lang G h⟩


end Papers.arxiv_2212_01301
