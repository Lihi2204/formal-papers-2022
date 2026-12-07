module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tillmann Miltzow, Miloš Stojaković,
   "Avoider-Enforcer Game is NP-hard", arXiv:2208.06687 (v2), https://arxiv.org/abs/2208.06687.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PositionalGame.AvoiderEnforcer
public import PaperLib.Combinatorics.PositionalGame.AvoiderEnforcerMonotonicity
public import PaperLib.Computability.Complexity.SetCover

/-!
# 3-SAT to Avoider–Enforcer Reduction Construction and Precedence Restriction

Formalizes the polynomial-time reduction construction and intra-box precedence restriction from
3-SAT (`Computability.ThreeSATInstance`) to strict Avoider–Enforcer positional games
(`Combinatorics.AvoiderWins`, `Combinatorics.StrictAvoiderLoses`):

- **Variable-box decomposition on `Fin (4 * n)`**: partitions the $4n$ vertices into $n$
  disjoint 4-vertex variable boxes `{a_i, x_i, \overline{x_i}, s_i}` (`boxOf`, `boxVertex`,
  `litVertex`, `boxFinset`, `boxTriple`) together with membership, injectivity, cardinality,
  disjointness, and partition lemmas.
- **Clause losing sets and reduction hypergraphs**: constructs the 6-element clause losing sets
  `clauseLosingSet`, the Enforcer-first hypergraph `threeSATToAvoiderEnforcer` (all losing sets
  of cardinality at most $6$), and the Avoider-first hypergraph
  `threeSATToAvoiderEnforcerAvoiderFirst` via dummy vertex `Fin.last (4 * Φ.numVars)`,
  proving win-equivalence (`avoiderWins_threeSATToAvoiderEnforcerAvoiderFirst_iff`).
- **Subset Avoider–Enforcer family and intra-box precedence**: replaces the four triples of each box
  by `(boxFinset i, 3)` (`constructionSubsetFamily`), proves losing-condition equivalence
  (`subsetAvoiderLoses_constructionSubsetFamily_iff`), defines the irreflexive transitive
  precedence order `boxPrec` via `boxRank` (`a_i < {x_i, \overline{x_i}} < s_i`), verifies
  one-step vertex dominance (`subsetVertexDominates_of_boxPrec`), and deduces strategy-restriction
  equivalence (`restrictedAvoiderWins_iff_avoiderWins_construction`).

## Main declarations

- **Box indexing & decomposition**: `boxOf`, `boxVertex`, `litVertex`, `boxFinset`, `boxTriple`,
  `boxOf_boxVertex`, `boxOf_litVertex`, `boxVertex_injective`, `boxVertex_eq_iff`,
  `mem_boxFinset_iff`, `card_boxFinset`, `card_boxTriple`, `pairwise_disjoint_boxFinset`,
  `biUnion_boxFinset`.
- **Clause losing sets & reduction instances**: `clauseLosingSet`, `card_clauseLosingSet_le_six`,
  `boxVertex_zero_notMem_clauseLosingSet`, `litVertex_mem_clauseLosingSet_imp_three`,
  `threeSATToAvoiderEnforcer`, `threeSATToAvoiderEnforcerAvoiderFirst`,
  `mem_range_threeSATToAvoiderEnforcer_sets_iff`, `card_sets_threeSATToAvoiderEnforcer_le_six`,
  `card_sets_threeSATToAvoiderEnforcerAvoiderFirst_le_six`,
  `avoiderWins_threeSATToAvoiderEnforcerAvoiderFirst_iff`.
- **Subset family & precedence restriction**: `constructionSubsetFamily`,
  `mem_constructionSubsetFamily_iff`, `subsetAvoiderLoses_constructionSubsetFamily_iff`,
  `boxRank`, `boxPrec`, `instDecidableRelBoxPrec`, `instIrreflBoxPrec`,
  `instIsTransBoxPrec`, `subsetVertexDominates_of_boxPrec`,
  `restrictedAvoiderWins_iff_avoiderWins_construction`,
  `restrictedAvoiderWins_strict_iff_avoiderWins_construction`.

## Source correspondence

- `main.tex` (`arXiv:2208.06687v2`), Section `\label{sec:NP}`
  (Construction and Lemma `\label{lem:validStrategies}`, lines 218–287).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_06687

/-! ### Section 1: Box Indexing and Decomposition on `Fin (4 * n)` -/

section BoxDecomposition

/-- Variable box index `v / 4` of a vertex `v : Fin (4 * n)`. -/
def boxOf {n : ℕ} (v : Fin (4 * n)) : Fin n :=
  ⟨v.1 / 4, Nat.div_lt_of_lt_mul (by omega)⟩

/-- Coordinate value of `boxOf v`. -/
lemma boxOf_val {n : ℕ} (v : Fin (4 * n)) : (boxOf v).1 = v.1 / 4 := rfl

/-- The `r`-th vertex (`r = 0` for $a_i$, `1` for $x_i$, `2` for $\overline{x_i}$, `3` for $s_i$)
in variable box `i : Fin n`. -/
def boxVertex {n : ℕ} (i : Fin n) (r : Fin 4) : Fin (4 * n) :=
  ⟨4 * i.1 + r.1, by have hi := i.2; have hr := r.2; omega⟩

/-- Coordinate value of `boxVertex i r`. -/
lemma boxVertex_val {n : ℕ} (i : Fin n) (r : Fin 4) :
    (boxVertex i r).1 = 4 * i.1 + r.1 := rfl

/-- Vertex representing literal `(i, pol)` in box `i` (`boxVertex i 1` for positive polarity
`true`, `boxVertex i 2` for negative polarity `false`). -/
def litVertex {n : ℕ} (i : Fin n) (pol : Bool) : Fin (4 * n) :=
  if pol then boxVertex i 1 else boxVertex i 2

/-- Definitional unfolding of `litVertex`. -/
lemma litVertex_def {n : ℕ} (i : Fin n) (pol : Bool) :
    litVertex i pol = if pol then boxVertex i 1 else boxVertex i 2 := rfl

/-- Positive literal vertex `litVertex i true` equals `boxVertex i 1`. -/
@[simp, grind =]
lemma litVertex_true {n : ℕ} (i : Fin n) : litVertex i true = boxVertex i 1 := rfl

/-- Negative literal vertex `litVertex i false` equals `boxVertex i 2`. -/
@[simp, grind =]
lemma litVertex_false {n : ℕ} (i : Fin n) : litVertex i false = boxVertex i 2 := rfl

/-- Four-element vertex set `{a_i, x_i, \overline{x_i}, s_i}` of variable box `i`. -/
def boxFinset {n : ℕ} (i : Fin n) : Finset (Fin (4 * n)) :=
  {boxVertex i 0, boxVertex i 1, boxVertex i 2, boxVertex i 3}

/-- Definitional unfolding of `boxFinset`. -/
lemma boxFinset_def {n : ℕ} (i : Fin n) :
    boxFinset i = {boxVertex i 0, boxVertex i 1, boxVertex i 2, boxVertex i 3} := rfl

/-- Three-element losing subset `(boxFinset i).erase (boxVertex i r)` of box `i` obtained by
omitting `boxVertex i r`. -/
def boxTriple {n : ℕ} (i : Fin n) (r : Fin 4) : Finset (Fin (4 * n)) :=
  (boxFinset i).erase (boxVertex i r)

/-- Definitional unfolding of `boxTriple`. -/
lemma boxTriple_def {n : ℕ} (i : Fin n) (r : Fin 4) :
    boxTriple i r = (boxFinset i).erase (boxVertex i r) := rfl

/-- Extracting the box index from `boxVertex i r` recovers `i`. -/
@[simp, grind =]
theorem boxOf_boxVertex {n : ℕ} (i : Fin n) (r : Fin 4) : boxOf (boxVertex i r) = i := by
  apply Fin.ext
  have hr : r.1 < 4 := r.2
  rw [boxOf_val, boxVertex_val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

/-- Extracting the box index from `litVertex i pol` recovers `i`. -/
@[simp, grind =]
theorem boxOf_litVertex {n : ℕ} (i : Fin n) (pol : Bool) : boxOf (litVertex i pol) = i := by
  cases pol <;> simp

/-- The map `(i, r) ↦ boxVertex i r` from `Fin n × Fin 4` to `Fin (4 * n)` is injective. -/
theorem boxVertex_injective {n : ℕ} :
    Function.Injective (fun p : Fin n × Fin 4 ↦ boxVertex p.1 p.2) := by
  intro p₁ p₂ h
  rcases p₁ with ⟨i₁, r₁⟩
  rcases p₂ with ⟨i₂, r₂⟩
  change boxVertex i₁ r₁ = boxVertex i₂ r₂ at h
  have hi : i₁ = i₂ := by simpa using congrArg boxOf h
  subst hi
  have hv : 4 * i₁.1 + r₁.1 = 4 * i₁.1 + r₂.1 := congrArg Fin.val h
  have hr : r₁.1 = r₂.1 := by omega
  exact Prod.ext rfl (Fin.ext hr)

/-- Equality characterization for `boxVertex`. -/
theorem boxVertex_eq_iff {n : ℕ} {i₁ i₂ : Fin n} {r₁ r₂ : Fin 4} :
    boxVertex i₁ r₁ = boxVertex i₂ r₂ ↔ i₁ = i₂ ∧ r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hr⟩ ↦ hi ▸ hr ▸ rfl⟩
  have hp := @boxVertex_injective n (i₁, r₁) (i₂, r₂) h
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private lemma boxVertex_ne_of_ne {n : ℕ} (i : Fin n) {r₁ r₂ : Fin 4} (hne : r₁ ≠ r₂) :
    boxVertex i r₁ ≠ boxVertex i r₂ :=
  fun h ↦ hne (boxVertex_eq_iff.mp h).2

/-- A vertex `v : Fin (4 * n)` belongs to `boxFinset i` iff `boxOf v = i`. -/
@[simp, grind =]
theorem mem_boxFinset_iff {n : ℕ} (i : Fin n) (v : Fin (4 * n)) :
    v ∈ boxFinset i ↔ boxOf v = i := by
  rw [boxFinset_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> exact boxOf_boxVertex i _
  · intro h
    have hv : v.1 = 4 * i.1 + v.1 % 4 := by
      have hdiv : v.1 / 4 = i.1 := congrArg Fin.val h
      have hmod := Nat.div_add_mod v.1 4
      omega
    have hlt : v.1 % 4 < 4 := Nat.mod_lt v.1 (by omega)
    rcases (by omega : v.1 % 4 = 0 ∨ v.1 % 4 = 1 ∨ v.1 % 4 = 2 ∨ v.1 % 4 = 3) with
      h0 | h1 | h2 | h3
    · left; exact Fin.ext (by rw [boxVertex_val]; omega)
    · right; left; exact Fin.ext (by rw [boxVertex_val]; omega)
    · right; right; left; exact Fin.ext (by rw [boxVertex_val]; omega)
    · right; right; right; exact Fin.ext (by rw [boxVertex_val]; omega)

/-- Every variable box `boxFinset i` has cardinality `4`. -/
@[simp, grind =]
theorem card_boxFinset {n : ℕ} (i : Fin n) : (boxFinset i).card = 4 := by
  rw [boxFinset_def]
  have h01 : boxVertex i 0 ∉ ({boxVertex i 1, boxVertex i 2, boxVertex i 3} :
      Finset (Fin (4 * n))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨boxVertex_ne_of_ne i (by decide), boxVertex_ne_of_ne i (by decide),
      boxVertex_ne_of_ne i (by decide)⟩
  have h12 : boxVertex i 1 ∉ ({boxVertex i 2, boxVertex i 3} : Finset (Fin (4 * n))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨boxVertex_ne_of_ne i (by decide), boxVertex_ne_of_ne i (by decide)⟩
  have h23 : boxVertex i 2 ∉ ({boxVertex i 3} : Finset (Fin (4 * n))) := by
    simp only [Finset.mem_singleton]
    exact boxVertex_ne_of_ne i (by decide)
  rw [Finset.card_insert_of_notMem h01, Finset.card_insert_of_notMem h12,
    Finset.card_insert_of_notMem h23, Finset.card_singleton]

/-- Every box triple `boxTriple i r` has cardinality `3`. -/
@[simp, grind =]
theorem card_boxTriple {n : ℕ} (i : Fin n) (r : Fin 4) : (boxTriple i r).card = 3 := by
  have hmem : boxVertex i r ∈ boxFinset i := (mem_boxFinset_iff i _).mpr (boxOf_boxVertex i r)
  rw [boxTriple_def, Finset.card_erase_of_mem hmem, card_boxFinset]

/-- Distinct variable boxes `boxFinset i` and `boxFinset j` are pairwise disjoint. -/
theorem pairwise_disjoint_boxFinset {n : ℕ} :
    Pairwise fun i j : Fin n ↦ Disjoint (boxFinset i) (boxFinset j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro v hvi hvj
  rw [mem_boxFinset_iff] at hvi hvj
  exact hij (hvi.symm.trans hvj)

/-- The variable boxes `boxFinset i` partition the full board `Fin (4 * n)`. -/
@[simp, grind =]
theorem biUnion_boxFinset (n : ℕ) :
    (Finset.univ : Finset (Fin n)).biUnion boxFinset = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_boxFinset_iff, exists_eq']

end BoxDecomposition

/-! ### Section 2: Clause Losing Sets and Reduction Construction -/

section ReductionConstruction

/-- Six-element losing set $L_C = \{s_i, s_j, s_k, \overline{\ell_i}, \overline{\ell_j},
\overline{\ell_k}\}$ associated to a 3-SAT clause $C = \ell_i \lor \ell_j \lor \ell_k$. -/
def clauseLosingSet (n : ℕ) (c : Computability.ThreeSATClause n) : Finset (Fin (4 * n)) :=
  {boxVertex c.1.1 3, boxVertex c.2.1.1 3, boxVertex c.2.2.1 3,
    litVertex c.1.1 (!c.1.2), litVertex c.2.1.1 (!c.2.1.2), litVertex c.2.2.1 (!c.2.2.2)}

/-- Definitional unfolding of `clauseLosingSet`. -/
lemma clauseLosingSet_def (n : ℕ) (c : Computability.ThreeSATClause n) :
    clauseLosingSet n c =
      {boxVertex c.1.1 3, boxVertex c.2.1.1 3, boxVertex c.2.2.1 3,
        litVertex c.1.1 (!c.1.2), litVertex c.2.1.1 (!c.2.1.2),
        litVertex c.2.2.1 (!c.2.2.2)} := rfl

/-- Every clause losing set has cardinality at most `6`. -/
theorem card_clauseLosingSet_le_six (n : ℕ) (c : Computability.ThreeSATClause n) :
    (clauseLosingSet n c).card ≤ 6 := by
  rw [clauseLosingSet_def]
  have h1 := Finset.card_insert_le (boxVertex c.1.1 3)
    {boxVertex c.2.1.1 3, boxVertex c.2.2.1 3, litVertex c.1.1 (!c.1.2),
      litVertex c.2.1.1 (!c.2.1.2), litVertex c.2.2.1 (!c.2.2.2)}
  have h2 := Finset.card_insert_le (boxVertex c.2.1.1 3)
    {boxVertex c.2.2.1 3, litVertex c.1.1 (!c.1.2),
      litVertex c.2.1.1 (!c.2.1.2), litVertex c.2.2.1 (!c.2.2.2)}
  have h3 := Finset.card_insert_le (boxVertex c.2.2.1 3)
    {litVertex c.1.1 (!c.1.2), litVertex c.2.1.1 (!c.2.1.2), litVertex c.2.2.1 (!c.2.2.2)}
  have h4 := Finset.card_insert_le (litVertex c.1.1 (!c.1.2))
    {litVertex c.2.1.1 (!c.2.1.2), litVertex c.2.2.1 (!c.2.2.2)}
  have h5 := Finset.card_insert_le (litVertex c.2.1.1 (!c.2.1.2))
    ({litVertex c.2.2.1 (!c.2.2.2)} : Finset (Fin (4 * n)))
  rw [Finset.card_singleton] at h5
  omega

private lemma boxVertex_zero_ne_three {n : ℕ} (i j : Fin n) :
    boxVertex i 0 ≠ boxVertex j 3 :=
  fun h ↦ by have h03 := (boxVertex_eq_iff.mp h).2; exact absurd h03 (by decide)

private lemma boxVertex_zero_ne_litVertex {n : ℕ} (i j : Fin n) (pol : Bool) :
    boxVertex i 0 ≠ litVertex j pol := by
  cases pol <;> intro h <;> have h0 := (boxVertex_eq_iff.mp h).2 <;> exact absurd h0 (by decide)

/-- The auxiliary box vertex `boxVertex i 0` ($a_i$) never belongs to `clauseLosingSet n c`. -/
theorem boxVertex_zero_notMem_clauseLosingSet (n : ℕ) (c : Computability.ThreeSATClause n)
    (i : Fin n) : boxVertex i 0 ∉ clauseLosingSet n c := by
  rw [clauseLosingSet_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨boxVertex_zero_ne_three i c.1.1, boxVertex_zero_ne_three i c.2.1.1,
    boxVertex_zero_ne_three i c.2.2.1, boxVertex_zero_ne_litVertex i c.1.1 (!c.1.2),
    boxVertex_zero_ne_litVertex i c.2.1.1 (!c.2.1.2),
    boxVertex_zero_ne_litVertex i c.2.2.1 (!c.2.2.2)⟩

/-- If a literal vertex `litVertex i pol` belongs to `clauseLosingSet n c`, then the companion
selector vertex `boxVertex i 3` ($s_i$) also belongs to `clauseLosingSet n c`. -/
theorem litVertex_mem_clauseLosingSet_imp_three (n : ℕ) (c : Computability.ThreeSATClause n)
    (i : Fin n) (pol : Bool) (h : litVertex i pol ∈ clauseLosingSet n c) :
    boxVertex i 3 ∈ clauseLosingSet n c := by
  have hne3 : ∀ j : Fin n, litVertex i pol ≠ boxVertex j 3 := fun j ↦ by
    cases pol <;> intro hEq <;> have hr := (boxVertex_eq_iff.mp hEq).2 <;>
      exact absurd hr (by decide)
  rw [clauseLosingSet_def] at h ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with h1 | h2 | h3 | h4 | h5 | h6
  · exact absurd h1 (hne3 c.1.1)
  · exact absurd h2 (hne3 c.2.1.1)
  · exact absurd h3 (hne3 c.2.2.1)
  · have hi : i = c.1.1 := by simpa using congrArg boxOf h4
    exact Or.inl (hi ▸ rfl)
  · have hi : i = c.2.1.1 := by simpa using congrArg boxOf h5
    exact Or.inr (Or.inl (hi ▸ rfl))
  · have hi : i = c.2.2.1 := by simpa using congrArg boxOf h6
    exact Or.inr (Or.inr (Or.inl (hi ▸ rfl)))

/-- Reduction hypergraph (encoded as a `Computability.SetCoverInstance`) for the Enforcer-first
Avoider–Enforcer game associated to a 3-SAT instance `Φ`. -/
@[reducible]
def threeSATToAvoiderEnforcer (Φ : Computability.ThreeSATInstance) :
    Computability.SetCoverInstance where
  numElems := 4 * Φ.numVars
  numSets := 4 * Φ.numVars + Φ.clauses.length
  sets j :=
    if h : j.1 < 4 * Φ.numVars then
      boxTriple ⟨j.1 / 4, Nat.div_lt_of_lt_mul h⟩ ⟨j.1 % 4, Nat.mod_lt j.1 (by omega)⟩
    else
      clauseLosingSet Φ.numVars
        (Φ.clauses[j.1 - 4 * Φ.numVars]'(by have hj := j.2; omega))

/-- Definitional unfolding of `threeSATToAvoiderEnforcer`. -/
lemma threeSATToAvoiderEnforcer_def (Φ : Computability.ThreeSATInstance) :
    threeSATToAvoiderEnforcer Φ =
      { numElems := 4 * Φ.numVars
        numSets := 4 * Φ.numVars + Φ.clauses.length
        sets := fun j ↦
          if h : j.1 < 4 * Φ.numVars then
            boxTriple ⟨j.1 / 4, Nat.div_lt_of_lt_mul h⟩ ⟨j.1 % 4, Nat.mod_lt j.1 (by omega)⟩
          else
            clauseLosingSet Φ.numVars
              (Φ.clauses[j.1 - 4 * Φ.numVars]'(by have := j.2; omega)) } := rfl

/-- Reduction hypergraph (encoded as a `Computability.SetCoverInstance`) for the Avoider-first
Avoider–Enforcer game associated to `Φ`, obtained by embedding `Fin (4 * Φ.numVars)` into
`Fin (4 * Φ.numVars + 1)` via `Fin.castSuccEmb` and leaving `Fin.last (4 * Φ.numVars)` free. -/
@[reducible]
def threeSATToAvoiderEnforcerAvoiderFirst (Φ : Computability.ThreeSATInstance) :
    Computability.SetCoverInstance where
  numElems := 4 * Φ.numVars + 1
  numSets := 4 * Φ.numVars + Φ.clauses.length
  sets j := ((threeSATToAvoiderEnforcer Φ).sets j).map Fin.castSuccEmb

/-- Definitional unfolding of `threeSATToAvoiderEnforcerAvoiderFirst`. -/
lemma threeSATToAvoiderEnforcerAvoiderFirst_def (Φ : Computability.ThreeSATInstance) :
    threeSATToAvoiderEnforcerAvoiderFirst Φ =
      { numElems := 4 * Φ.numVars + 1
        numSets := 4 * Φ.numVars + Φ.clauses.length
        sets := fun j ↦ ((threeSATToAvoiderEnforcer Φ).sets j).map Fin.castSuccEmb } := rfl

/-- Characterization of the losing sets in `Set.range (threeSATToAvoiderEnforcer Φ).sets`. -/
theorem mem_range_threeSATToAvoiderEnforcer_sets_iff (Φ : Computability.ThreeSATInstance)
    (S : Finset (Fin (4 * Φ.numVars))) :
    S ∈ Set.range (threeSATToAvoiderEnforcer Φ).sets ↔
      (∃ (i : Fin Φ.numVars) (r : Fin 4), S = boxTriple i r) ∨
        (∃ c ∈ Φ.clauses, S = clauseLosingSet Φ.numVars c) := by
  constructor
  · rintro ⟨j, rfl⟩
    dsimp only [threeSATToAvoiderEnforcer]
    split_ifs with hj
    · exact Or.inl ⟨⟨j.1 / 4, Nat.div_lt_of_lt_mul hj⟩, ⟨j.1 % 4, Nat.mod_lt j.1 (by omega)⟩, rfl⟩
    · exact Or.inr ⟨Φ.clauses[j.1 - 4 * Φ.numVars]'(by have hj2 := j.2; omega),
        List.getElem_mem _, rfl⟩
  · rintro (⟨i, r, rfl⟩ | ⟨c, hc, rfl⟩)
    · have hi := i.2
      have hr := r.2
      refine ⟨⟨4 * i.1 + r.1, show 4 * i.1 + r.1 < 4 * Φ.numVars + Φ.clauses.length by omega⟩,
        ?_⟩
      dsimp only [threeSATToAvoiderEnforcer]
      split_ifs with hlt
      · congr 1
        · exact Fin.ext (show (4 * i.1 + r.1) / 4 = i.1 by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero])
        · exact Fin.ext (show (4 * i.1 + r.1) % 4 = r.1 by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr])
      · omega
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨⟨4 * Φ.numVars + k,
        show 4 * Φ.numVars + k < 4 * Φ.numVars + Φ.clauses.length by omega⟩, ?_⟩
      dsimp only [threeSATToAvoiderEnforcer]
      split_ifs with hlt
      · omega
      · simp

/-- Every losing set in `threeSATToAvoiderEnforcer Φ` has cardinality at most `6`. -/
theorem card_sets_threeSATToAvoiderEnforcer_le_six (Φ : Computability.ThreeSATInstance)
    (j : Fin (threeSATToAvoiderEnforcer Φ).numSets) :
    ((threeSATToAvoiderEnforcer Φ).sets j).card ≤ 6 := by
  dsimp only [threeSATToAvoiderEnforcer]
  split_ifs with hj
  · rw [card_boxTriple]
    omega
  · exact card_clauseLosingSet_le_six Φ.numVars _

/-- Every losing set in `threeSATToAvoiderEnforcerAvoiderFirst Φ` has cardinality at most `6`. -/
theorem card_sets_threeSATToAvoiderEnforcerAvoiderFirst_le_six
    (Φ : Computability.ThreeSATInstance)
    (j : Fin (threeSATToAvoiderEnforcerAvoiderFirst Φ).numSets) :
    ((threeSATToAvoiderEnforcerAvoiderFirst Φ).sets j).card ≤ 6 := by
  dsimp only [threeSATToAvoiderEnforcerAvoiderFirst]
  rw [Finset.card_map]
  exact card_sets_threeSATToAvoiderEnforcer_le_six Φ j

private lemma map_sdiff_union_emb {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X ↪ Y) (B A E : Finset X) :
    B.map f \ (A.map f ∪ E.map f) = (B \ (A ∪ E)).map f := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro ⟨⟨x, hxB, rfl⟩, hNot⟩
    exact ⟨x, ⟨hxB, fun h ↦ hNot (h.elim (fun hA ↦ Or.inl ⟨x, hA, rfl⟩)
      (fun hE ↦ Or.inr ⟨x, hE, rfl⟩))⟩, rfl⟩
  · rintro ⟨x, ⟨hxB, hNot⟩, rfl⟩
    refine ⟨⟨x, hxB, rfl⟩, ?_⟩
    rintro (⟨z, hz, hEq⟩ | ⟨z, hz, hEq⟩)
    · exact hNot (Or.inl (f.injective hEq ▸ hz))
    · exact hNot (Or.inr (f.injective hEq ▸ hz))

private lemma card_sdiff_insert_left_lt_emb {X : Type*} [DecidableEq X] {B A E : Finset X}
    {m : X} (hm : m ∈ B \ (A ∪ E)) :
    (B \ (insert m A ∪ E)).card < (B \ (A ∪ E)).card := by
  have hEq : B \ (insert m A ∪ E) = (B \ (A ∪ E)).erase m := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [hEq]
  exact Finset.card_erase_lt_of_mem hm

private lemma card_sdiff_insert_right_lt_emb {X : Type*} [DecidableEq X] {B A E : Finset X}
    {e : X} (he : e ∈ B \ (A ∪ E)) :
    (B \ (A ∪ insert e E)).card < (B \ (A ∪ E)).card := by
  rw [Finset.union_comm A (insert e E), Finset.union_comm A E]
  exact card_sdiff_insert_left_lt_emb (by rwa [Finset.union_comm])

private lemma avoiderWinsFrom_map_emb_aux {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X ↪ Y) {B : Finset X} {Loses : Finset X → Prop} {Loses' : Finset Y → Prop}
    (hLoses : ∀ S : Finset X, Loses' (S.map f) ↔ Loses S) :
    ∀ (k : ℕ) (turn : Bool) (A E : Finset X), (B \ (A ∪ E)).card = k →
      (Combinatorics.AvoiderWinsFrom (B.map f) Loses' turn (A.map f) (E.map f) ↔
        Combinatorics.AvoiderWinsFrom B Loses turn A E) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro turn A E hk
    by_cases hEmpty : B \ (A ∪ E) = ∅
    · have hEmpty' : B.map f \ (A.map f ∪ E.map f) = ∅ := by
        rw [map_sdiff_union_emb, hEmpty, Finset.map_empty]
      rw [Combinatorics.avoiderWinsFrom_terminal_iff hEmpty',
        Combinatorics.avoiderWinsFrom_terminal_iff hEmpty, hLoses]
    · have hne : (B \ (A ∪ E)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hne' : (B.map f \ (A.map f ∪ E.map f)).Nonempty := by
        rw [map_sdiff_union_emb]; exact hne.map
      have hIns : ∀ (x : X) (S : Finset X), insert (f x) (S.map f) = (insert x S).map f :=
        fun x S ↦ by ext z; simp
      cases turn
      · rw [Combinatorics.avoiderWinsFrom_false_iff hne',
          Combinatorics.avoiderWinsFrom_false_iff hne, map_sdiff_union_emb]
        simp only [Finset.mem_map]
        refine ⟨fun h e he ↦ ?_, fun h y ⟨e, he, hEq⟩ ↦ ?_⟩
        · have h1 := h (f e) ⟨e, he, rfl⟩
          rw [hIns] at h1
          exact (ih _ (hk ▸ card_sdiff_insert_right_lt_emb he) true A (insert e E) rfl).mp h1
        · subst hEq
          rw [hIns]
          exact (ih _ (hk ▸ card_sdiff_insert_right_lt_emb he) true A (insert e E) rfl).mpr
            (h e he)
      · rw [Combinatorics.avoiderWinsFrom_true_iff hne',
          Combinatorics.avoiderWinsFrom_true_iff hne, map_sdiff_union_emb]
        simp only [Finset.mem_map]
        constructor
        · rintro ⟨y, ⟨m, hm, rfl⟩, hmNext⟩
          rw [hIns] at hmNext
          exact ⟨m, hm, (ih _ (hk ▸ card_sdiff_insert_left_lt_emb hm)
            false (insert m A) E rfl).mp hmNext⟩
        · rintro ⟨m, hm, hmNext⟩
          refine ⟨f m, ⟨m, hm, rfl⟩, ?_⟩
          rw [hIns]
          exact (ih _ (hk ▸ card_sdiff_insert_left_lt_emb hm) false (insert m A) E rfl).mpr hmNext

/-- Avoider wins the Avoider-first reduction game `threeSATToAvoiderEnforcerAvoiderFirst Φ` iff
Avoider wins the Enforcer-first reduction game `threeSATToAvoiderEnforcer Φ`. -/
theorem avoiderWins_threeSATToAvoiderEnforcerAvoiderFirst_iff
    (Φ : Computability.ThreeSATInstance) :
    Combinatorics.AvoiderWins Finset.univ
        (Combinatorics.StrictAvoiderLoses
          (Set.range (threeSATToAvoiderEnforcerAvoiderFirst Φ).sets)) true ↔
      Combinatorics.AvoiderWins Finset.univ
        (Combinatorics.StrictAvoiderLoses
          (Set.range (threeSATToAvoiderEnforcer Φ).sets)) false := by
  let d : Fin (4 * Φ.numVars + 1) := Fin.last (4 * Φ.numVars)
  let B₀ : Finset (Fin (4 * Φ.numVars + 1)) :=
    (Finset.univ : Finset (Fin (4 * Φ.numVars))).map Fin.castSuccEmb
  have hdB₀ : d ∉ B₀ := by
    intro hdMem
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hdMem
    have hxval : x.1 = 4 * Φ.numVars := congrArg Fin.val hx
    exact absurd hxval (ne_of_lt x.2)
  have hUniv : insert d B₀ = (Finset.univ : Finset (Fin (4 * Φ.numVars + 1))) := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, iff_true, B₀, d]
    by_cases hy : y.1 = 4 * Φ.numVars
    · exact Or.inl (Fin.ext hy)
    · have hyLt : y.1 < 4 * Φ.numVars := by have hy2 := y.2; omega
      exact Or.inr ⟨⟨y.1, hyLt⟩, rfl⟩
  have hdℱ' : ∀ f ∈ Set.range (threeSATToAvoiderEnforcerAvoiderFirst Φ).sets, d ∉ f := by
    rintro _ ⟨j, rfl⟩ hdMem
    dsimp only [threeSATToAvoiderEnforcerAvoiderFirst] at hdMem
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hdMem
    have hxval : x.1 = 4 * Φ.numVars := congrArg Fin.val hx
    exact absurd hxval (ne_of_lt x.2)
  rw [← hUniv, Combinatorics.avoiderWins_insert_dummy_iff hdB₀ hdℱ',
    Combinatorics.avoiderWins_def, Combinatorics.avoiderWins_def]
  have hMap := avoiderWinsFrom_map_emb_aux Fin.castSuccEmb
    (B := (Finset.univ : Finset (Fin (4 * Φ.numVars))))
    (Loses := Combinatorics.StrictAvoiderLoses (Set.range (threeSATToAvoiderEnforcer Φ).sets))
    (Loses' := Combinatorics.StrictAvoiderLoses
      (Set.range (threeSATToAvoiderEnforcerAvoiderFirst Φ).sets))
    (fun S ↦ ?_) _ false ∅ ∅ rfl
  · simpa only [Finset.map_empty] using hMap
  · simp only [Combinatorics.strictAvoiderLoses_iff, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hSub⟩
      exact ⟨(threeSATToAvoiderEnforcer Φ).sets j, ⟨j, rfl⟩, Finset.map_subset_map.mp hSub⟩
    · rintro ⟨_, ⟨j, rfl⟩, hSub⟩
      exact ⟨((threeSATToAvoiderEnforcer Φ).sets j).map Fin.castSuccEmb, ⟨j, rfl⟩,
        Finset.map_subset_map.mpr hSub⟩

end ReductionConstruction

/-! ### Section 3: Subset Avoider–Enforcer Family and Precedence Restriction -/

section PrecedenceRestriction

/-- Subset Avoider–Enforcer family associated to `Φ`, replacing the four box triples in each
variable box `i` by `(boxFinset i, 3)` and pairing each clause losing set `c` with `(c, c.card)`. -/
def constructionSubsetFamily (Φ : Computability.ThreeSATInstance) :
    Finset (Finset (Fin (4 * Φ.numVars)) × ℕ) :=
  ((Finset.univ : Finset (Fin Φ.numVars)).image fun i ↦ (boxFinset i, 3)) ∪
    (Finset.univ : Finset (Fin Φ.clauses.length)).image fun k ↦
      let c := clauseLosingSet Φ.numVars Φ.clauses[k]
      (c, c.card)

/-- Membership characterization for `constructionSubsetFamily Φ`. -/
@[simp, grind =]
theorem mem_constructionSubsetFamily_iff (Φ : Computability.ThreeSATInstance)
    (p : Finset (Fin (4 * Φ.numVars)) × ℕ) :
    p ∈ constructionSubsetFamily Φ ↔
      (∃ i : Fin Φ.numVars, p = (boxFinset i, 3)) ∨
        (∃ c ∈ Φ.clauses,
          p = (clauseLosingSet Φ.numVars c, (clauseLosingSet Φ.numVars c).card)) := by
  rw [constructionSubsetFamily, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ i, rfl⟩
  · constructor
    · rintro ⟨k, _, rfl⟩
      exact ⟨Φ.clauses[k], List.getElem_mem k.2, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩

private lemma three_le_card_inter_boxFinset_iff {n : ℕ} (A : Finset (Fin (4 * n)))
    (i : Fin n) :
    3 ≤ (A ∩ boxFinset i).card ↔ ∃ r : Fin 4, boxTriple i r ⊆ A := by
  constructor
  · intro hCard
    by_cases hAll : ∀ r : Fin 4, boxVertex i r ∈ A
    · refine ⟨0, fun x hx ↦ ?_⟩
      have hxBox : x ∈ boxFinset i := Finset.mem_of_mem_erase hx
      rw [boxFinset_def] at hxBox
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxBox
      rcases hxBox with rfl | rfl | rfl | rfl <;> exact hAll _
    · push Not at hAll
      obtain ⟨r, hrA⟩ := hAll
      have hSub : A ∩ boxFinset i ⊆ boxTriple i r := by
        intro x hx
        obtain ⟨hxA, hxBox⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_erase.mpr ⟨fun hEq ↦ hrA (hEq ▸ hxA), hxBox⟩
      have hEq : A ∩ boxFinset i = boxTriple i r :=
        Finset.eq_of_subset_of_card_le hSub (by rw [card_boxTriple]; exact hCard)
      exact ⟨r, hEq ▸ Finset.inter_subset_left⟩
  · rintro ⟨r, hSub⟩
    have hSubInter : boxTriple i r ⊆ A ∩ boxFinset i :=
      Finset.subset_inter hSub (Finset.erase_subset _ _)
    calc 3 = (boxTriple i r).card := (card_boxTriple i r).symm
      _ ≤ (A ∩ boxFinset i).card := Finset.card_le_card hSubInter

/-- Avoider loses on stone set `A` in the Subset Avoider–Enforcer game `constructionSubsetFamily Φ`
iff `A` contains a losing set of `threeSATToAvoiderEnforcer Φ`. -/
theorem subsetAvoiderLoses_constructionSubsetFamily_iff (Φ : Computability.ThreeSATInstance)
    (A : Finset (Fin (4 * Φ.numVars))) :
    Combinatorics.SubsetAvoiderLoses (constructionSubsetFamily Φ) A ↔
      Combinatorics.StrictAvoiderLoses (Set.range (threeSATToAvoiderEnforcer Φ).sets) A := by
  change Combinatorics.SubsetAvoiderLoses (constructionSubsetFamily Φ) A ↔
    Combinatorics.StrictAvoiderLoses
      (Set.range (threeSATToAvoiderEnforcer Φ).sets : Set (Finset (Fin (4 * Φ.numVars)))) A
  rw [Combinatorics.subsetAvoiderLoses_iff, Combinatorics.strictAvoiderLoses_iff]
  constructor
  · rintro ⟨p, hp, hCard⟩
    rw [mem_constructionSubsetFamily_iff] at hp
    rcases hp with ⟨i, rfl⟩ | ⟨c, hc, rfl⟩
    · obtain ⟨r, hrSub⟩ := (three_le_card_inter_boxFinset_iff A i).mp hCard
      exact ⟨boxTriple i r, (mem_range_threeSATToAvoiderEnforcer_sets_iff Φ _).mpr
        (Or.inl ⟨i, r, rfl⟩), hrSub⟩
    · dsimp only at hCard
      have hSub : clauseLosingSet Φ.numVars c ⊆ A :=
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right hCard) ▸
          Finset.inter_subset_left
      exact ⟨clauseLosingSet Φ.numVars c,
        (mem_range_threeSATToAvoiderEnforcer_sets_iff Φ _).mpr (Or.inr ⟨c, hc, rfl⟩), hSub⟩
  · rintro ⟨S, hS, hSub⟩
    rw [mem_range_threeSATToAvoiderEnforcer_sets_iff] at hS
    rcases hS with ⟨i, r, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ⟨(boxFinset i, 3), (mem_constructionSubsetFamily_iff Φ _).mpr (Or.inl ⟨i, rfl⟩),
        (three_le_card_inter_boxFinset_iff A i).mpr ⟨r, hSub⟩⟩
    · refine ⟨(clauseLosingSet Φ.numVars c, (clauseLosingSet Φ.numVars c).card),
        (mem_constructionSubsetFamily_iff Φ _).mpr (Or.inr ⟨c, hc, rfl⟩), ?_⟩
      dsimp only
      rw [Finset.inter_eq_right.mpr hSub]

/-- Intra-box precedence rank of `v : Fin (4 * n)`: `0` for $a_i$ (`r = 0`), `1` for literal
vertices $x_i, \overline{x_i}$ (`r = 1, 2`), and `2` for $s_i$ (`r = 3`). -/
def boxRank {n : ℕ} (v : Fin (4 * n)) : ℕ :=
  if v.1 % 4 = 0 then 0 else if v.1 % 4 = 3 then 2 else 1

/-- Definitional unfolding of `boxRank`. -/
lemma boxRank_def {n : ℕ} (v : Fin (4 * n)) :
    boxRank v = if v.1 % 4 = 0 then 0 else if v.1 % 4 = 3 then 2 else 1 := rfl

private lemma boxRank_boxVertex {n : ℕ} (i : Fin n) (r : Fin 4) :
    boxRank (boxVertex i r) = if r.1 = 0 then 0 else if r.1 = 3 then 2 else 1 := by
  have hr : r.1 < 4 := r.2
  rw [boxRank_def, boxVertex_val, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Intra-box precedence relation on `Fin (4 * n)`: `u` precedes `v` iff `u` and `v` lie in the
same variable box (`boxOf u = boxOf v`) and `boxRank u < boxRank v`. -/
def boxPrec (n : ℕ) (u v : Fin (4 * n)) : Prop :=
  boxOf u = boxOf v ∧ boxRank u < boxRank v

/-- Definitional unfolding of `boxPrec`. -/
lemma boxPrec_def (n : ℕ) (u v : Fin (4 * n)) :
    boxPrec n u v ↔ boxOf u = boxOf v ∧ boxRank u < boxRank v := Iff.rfl

/-- Decidability of `boxPrec n`. -/
instance instDecidableRelBoxPrec (n : ℕ) : DecidableRel (boxPrec n) :=
  fun u v ↦ inferInstanceAs (Decidable (boxOf u = boxOf v ∧ boxRank u < boxRank v))

/-- `boxPrec n` is irreflexive. -/
instance instIrreflBoxPrec (n : ℕ) : Std.Irrefl (boxPrec n) where
  irrefl u h := Nat.lt_irrefl (boxRank u) h.2

/-- `boxPrec n` is transitive. -/
instance instIsTransBoxPrec (n : ℕ) : IsTrans (Fin (4 * n)) (boxPrec n) where
  trans _ _ _ huv hvw := ⟨huv.1.trans hvw.1, huv.2.trans hvw.2⟩

private lemma eq_boxVertex_mod {n : ℕ} (w : Fin (4 * n)) :
    w = boxVertex (boxOf w) ⟨w.1 % 4, Nat.mod_lt w.1 (by omega)⟩ :=
  Fin.ext (by rw [boxVertex_val, boxOf_val, Nat.div_add_mod])

private lemma boxRank_boxVertex_lt_of_ne_zero {n : ℕ} {i : Fin n} {ru rv : Fin 4}
    (hru0 : ru ≠ 0) (h : boxRank (boxVertex i ru) < boxRank (boxVertex i rv)) :
    (ru = 1 ∨ ru = 2) ∧ rv = 3 := by
  rw [boxRank_boxVertex, boxRank_boxVertex] at h
  have hru : ru.1 < 4 := ru.2
  have hrv : rv.1 < 4 := rv.2
  have hru1 : ru.1 ≠ 0 := fun h0 ↦ hru0 (Fin.ext h0)
  split_ifs at h <;> omega

private lemma mem_of_mem_vertexLosingPairs_of_boxPrec (Φ : Computability.ThreeSATInstance)
    {u v : Fin (4 * Φ.numVars)} (h : boxPrec Φ.numVars u v)
    {p : Finset (Fin (4 * Φ.numVars)) × ℕ}
    (hp : p ∈ Combinatorics.vertexLosingPairs (constructionSubsetFamily Φ) u) :
    v ∈ p.1 := by
  rw [Combinatorics.mem_vertexLosingPairs_iff, mem_constructionSubsetFamily_iff] at hp
  rcases hp with ⟨⟨j, rfl⟩ | ⟨c, _, rfl⟩, hu⟩
  · rw [mem_boxFinset_iff] at hu ⊢
    exact h.1.symm.trans hu
  · obtain ⟨hBox, hRank⟩ := h
    let i : Fin Φ.numVars := boxOf u
    have hvi : boxOf v = i := hBox.symm
    let ru : Fin 4 := ⟨u.1 % 4, Nat.mod_lt u.1 (by omega)⟩
    let rv : Fin 4 := ⟨v.1 % 4, Nat.mod_lt v.1 (by omega)⟩
    have huEq : u = boxVertex i ru := eq_boxVertex_mod u
    have hvEq : v = boxVertex i rv := by
      have h0 := eq_boxVertex_mod v
      rwa [hvi] at h0
    rw [huEq] at hu hRank
    rw [hvEq] at hRank ⊢
    by_cases hru0 : ru = 0
    · rw [hru0] at hu
      exact absurd hu (boxVertex_zero_notMem_clauseLosingSet Φ.numVars c i)
    · obtain ⟨hru12, hrv3⟩ := boxRank_boxVertex_lt_of_ne_zero hru0 hRank
      rw [hrv3]
      rcases hru12 with hru1 | hru2
      · rw [hru1] at hu
        exact litVertex_mem_clauseLosingSet_imp_three Φ.numVars c i true hu
      · rw [hru2] at hu
        exact litVertex_mem_clauseLosingSet_imp_three Φ.numVars c i false hu

/-- Every intra-box precedence edge `boxPrec Φ.numVars u v` induces one-step vertex dominance
`SubsetVertexDominates (constructionSubsetFamily Φ) u v`. -/
theorem subsetVertexDominates_of_boxPrec (Φ : Computability.ThreeSATInstance)
    {u v : Fin (4 * Φ.numVars)} (h : boxPrec Φ.numVars u v) :
    Combinatorics.SubsetVertexDominates (constructionSubsetFamily Φ) u v := by
  intro p hp
  have hv : v ∈ p.1 := mem_of_mem_vertexLosingPairs_of_boxPrec Φ h hp
  exact ⟨p, (Combinatorics.mem_vertexLosingPairs_iff _ v p).mpr
    ⟨((Combinatorics.mem_vertexLosingPairs_iff _ u p).mp hp).1, hv⟩,
    Finset.Subset.rfl, le_rfl⟩

/-- **Precedence-Restriction Equivalence**: Avoider wins the `boxPrec`-restricted Subset
Avoider–Enforcer game on `constructionSubsetFamily Φ` iff Avoider wins the unrestricted strict
Avoider–Enforcer game on `threeSATToAvoiderEnforcer Φ`. -/
theorem restrictedAvoiderWins_iff_avoiderWins_construction (Φ : Computability.ThreeSATInstance)
    (avoiderFirst : Bool) :
    Combinatorics.RestrictedAvoiderWins Finset.univ (boxPrec Φ.numVars)
        (Combinatorics.SubsetAvoiderLoses (constructionSubsetFamily Φ)) avoiderFirst ↔
      Combinatorics.AvoiderWins Finset.univ
        (Combinatorics.StrictAvoiderLoses (Set.range (threeSATToAvoiderEnforcer Φ).sets))
        avoiderFirst := by
  rw [Combinatorics.restrictedAvoiderWins_iff_avoiderWins Finset.univ (boxPrec Φ.numVars)
    (instIrreflBoxPrec Φ.numVars) (instIsTransBoxPrec Φ.numVars)
    (fun _ _ h ↦ subsetVertexDominates_of_boxPrec Φ h) avoiderFirst]
  exact ⟨Combinatorics.AvoiderWins.anti_loses
      (fun A ↦ (subsetAvoiderLoses_constructionSubsetFamily_iff Φ A).mpr),
    Combinatorics.AvoiderWins.anti_loses
      (fun A ↦ (subsetAvoiderLoses_constructionSubsetFamily_iff Φ A).mp)⟩

/-- **Precedence-Restriction Equivalence (Strict Game)**: Avoider
wins the `boxPrec`-restricted strict Avoider–Enforcer game on `threeSATToAvoiderEnforcer Φ` iff
Avoider wins the unrestricted strict Avoider–Enforcer game on `threeSATToAvoiderEnforcer Φ`. -/
theorem restrictedAvoiderWins_strict_iff_avoiderWins_construction
    (Φ : Computability.ThreeSATInstance) (avoiderFirst : Bool) :
    Combinatorics.RestrictedAvoiderWins Finset.univ (boxPrec Φ.numVars)
        (Combinatorics.StrictAvoiderLoses (Set.range (threeSATToAvoiderEnforcer Φ).sets))
        avoiderFirst ↔
      Combinatorics.AvoiderWins Finset.univ
        (Combinatorics.StrictAvoiderLoses (Set.range (threeSATToAvoiderEnforcer Φ).sets))
        avoiderFirst := by
  have hEq :
      Combinatorics.SubsetAvoiderLoses (constructionSubsetFamily Φ) =
        Combinatorics.StrictAvoiderLoses (Set.range (threeSATToAvoiderEnforcer Φ).sets) :=
    funext fun A ↦ propext (subsetAvoiderLoses_constructionSubsetFamily_iff Φ A)
  have h := restrictedAvoiderWins_iff_avoiderWins_construction Φ avoiderFirst
  rwa [hEq] at h

end PrecedenceRestriction

end Papers.arxiv_2208_06687
