module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, John Haslegrave, Ross J.
   Kang, "When removing an independent set is optimal for reducing the chromatic number",
   arXiv:2203.13833, https://arxiv.org/abs/2203.13833, DOI:
   https://doi.org/10.1016/j.ejc.2023.103781. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.Literal
public import PaperLib.Combinatorics.SimpleGraph.VertexStability.Defs
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Combinatorics.Hall.Finite

/-!
# Multiset-Clause $p$-LIT $q$-SAT, Independence Graphs, and Clique-Transversal Deletion

General SAT-graph infrastructure from the second half of Section 4 (lines 401–442, 488–490, and
527–533) of Stijn Cambie, John Haslegrave, and Ross J. Kang, *When removing an independent set is
optimal for reducing the chromatic number* (*European J. Combin.* **115** (2024), 103781,
`arXiv:2203.13833v2`, source `ivs5.tex`), proved under standard Lean axioms:

1. Multiset-clause CNF evaluation, satisfiability, literal occurrence counts, and the class
   `Papers.arxiv_2203_13833.IsPLitQSat` of $p$-LIT $q$-SAT instances.
2. Tovey's theorem (`Papers.arxiv_2203_13833.isSatisfiableCNF_of_isPLitQSat_two_mul`, via Hall's
   marriage theorem) and its $m = 0$ sharpness
   (`Papers.arxiv_2203_13833.exists_unsat_isPLitQSat_zero`).
3. The SAT independence graph `Papers.arxiv_2203_13833.satIndepGraph` ($G(\mathcal{I})$), the
   augmented independence graph `Papers.arxiv_2203_13833.augSatIndepGraph`
   ($\widetilde{G}(\mathcal{I})$), and Karp's equivalence
   (`Papers.arxiv_2203_13833.isSatisfiableCNF_iff_exists_isNIndepSet_satIndepGraph`).
4. The clique-partition transversal deletion lemma (Lemma 14,
   `Papers.arxiv_2203_13833.exists_transversal_colorable_sub_one_of_clique_partition`).
5. General degree, clique number, chromatic number, and vertex stability formulas on
   $\widetilde{G}(\mathcal{I})$ for arbitrary unsatisfiable $m$-LIT $(2m - 1)$-SAT instances with
   $\chi(G(\mathcal{I})) = 2m$ (Proposition 15).

## Main declarations

- **CNF & $p$-LIT $q$-SAT**: `Papers.arxiv_2203_13833.satClauseEval`,
  `Papers.arxiv_2203_13833.satFormulaEval`, `Papers.arxiv_2203_13833.IsSatisfiableCNF`,
  `Papers.arxiv_2203_13833.literalOccurrences`,
  `Papers.arxiv_2203_13833.sum_univ_clause_counts_eq_literalOccurrences`,
  `Papers.arxiv_2203_13833.IsPLitQSat`,
  `Papers.arxiv_2203_13833.isSatisfiableCNF_of_isPLitQSat_two_mul`,
  `Papers.arxiv_2203_13833.exists_unsat_isPLitQSat_zero`.
- **SAT independence graphs & Karp equivalence**: `Papers.arxiv_2203_13833.SatClauseLit`,
  `Papers.arxiv_2203_13833.satIndepGraph`, `Papers.arxiv_2203_13833.augSatIndepGraph`,
  `Papers.arxiv_2203_13833.satClauseFiber`,
  `Papers.arxiv_2203_13833.isSatisfiableCNF_iff_exists_isNIndepSet_satIndepGraph`.
- **Clique-partition transversal deletion (Lemma 14)**:
  `Papers.arxiv_2203_13833.exists_transversal_colorable_sub_one_of_indexed_clique_partition`,
  `Papers.arxiv_2203_13833.exists_transversal_colorable_sub_one_of_clique_partition`.
- **General $\widetilde{G}(\mathcal{I})$ invariants (Proposition 15)**:
  `Papers.arxiv_2203_13833.degree_satIndepGraph_le`,
  `Papers.arxiv_2203_13833.degree_augSatIndepGraph_inl`,
  `Papers.arxiv_2203_13833.degree_augSatIndepGraph_inr`,
  `Papers.arxiv_2203_13833.augSatIndepGraph_cliqueNum_and_chromaticNumber`,
  `Papers.arxiv_2203_13833.augSatIndepGraph_vertexStability_eq`,
  `Papers.arxiv_2203_13833.augSatIndepGraph_cliqueVertexStability_lt_indep`.

## Source correspondence

Corresponds to `ivs5.tex` (`arXiv:2203.13833v2`), Section 4:
- Lines 401–438 ($p$-LIT $q$-SAT, $G(\mathcal{I})$, $\widetilde{G}(\mathcal{I})$, Karp, Figure 4):
  `Papers.arxiv_2203_13833.IsPLitQSat`, `Papers.arxiv_2203_13833.satIndepGraph`,
  `Papers.arxiv_2203_13833.augSatIndepGraph`,
  `Papers.arxiv_2203_13833.isSatisfiableCNF_iff_exists_isNIndepSet_satIndepGraph`.
- Line 442 (Tovey's theorem):
  `Papers.arxiv_2203_13833.isSatisfiableCNF_of_isPLitQSat_two_mul`,
  `Papers.arxiv_2203_13833.exists_unsat_isPLitQSat_zero`.
- Lines 489–490 (Lemma 14):
  `Papers.arxiv_2203_13833.exists_transversal_colorable_sub_one_of_clique_partition`,
  `Papers.arxiv_2203_13833.exists_transversal_colorable_sub_one_of_indexed_clique_partition`.
- Lines 527–533 (general $\widetilde{G}(\mathcal{I})$ reductions in Proposition 15):
  `Papers.arxiv_2203_13833.augSatIndepGraph_cliqueNum_and_chromaticNumber`,
  `Papers.arxiv_2203_13833.augSatIndepGraph_vertexStability_eq`,
  `Papers.arxiv_2203_13833.augSatIndepGraph_cliqueVertexStability_lt_indep`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_13833

open BooleanFunction SimpleGraph
open scoped Finset

/-! ### 1. Multiset-Clause CNF Formulas and $p$-LIT $q$-SAT -/

section CNF

variable {n : ℕ}

/-- Evaluates a disjunctive clause `c` (allowing repeated literals) under `σ : Fin n → Bool`. -/
def satClauseEval (σ : Fin n → Bool) (c : List (Literal n)) : Bool :=
  c.any (fun l ↦ l.eval σ)

/-- Definitional unfolding of `satClauseEval`. -/
lemma satClauseEval_def (σ : Fin n → Bool) (c : List (Literal n)) :
    satClauseEval σ c = c.any (fun l ↦ l.eval σ) := by rfl

@[simp, grind =]
lemma satClauseEval_eq_true_iff (σ : Fin n → Bool) (c : List (Literal n)) :
    satClauseEval σ c = true ↔ ∃ l ∈ c, l.eval σ = true := List.any_eq_true

@[simp, grind =]
lemma satClauseEval_nil (σ : Fin n → Bool) :
    satClauseEval σ ([] : List (Literal n)) = false := by rfl

@[simp, grind =]
lemma satClauseEval_append (σ : Fin n → Bool) (c₁ c₂ : List (Literal n)) :
    satClauseEval σ (c₁ ++ c₂) = (satClauseEval σ c₁ || satClauseEval σ c₂) := List.any_append

/-- Evaluates a multiset-clause CNF formula `I` under a Boolean assignment `σ : Fin n → Bool`. -/
def satFormulaEval (σ : Fin n → Bool) (I : List (List (Literal n))) : Bool :=
  I.all (satClauseEval σ)

/-- Definitional unfolding of `satFormulaEval`. -/
lemma satFormulaEval_def (σ : Fin n → Bool) (I : List (List (Literal n))) :
    satFormulaEval σ I = I.all (satClauseEval σ) := by rfl

@[simp, grind =]
lemma satFormulaEval_eq_true_iff (σ : Fin n → Bool) (I : List (List (Literal n))) :
    satFormulaEval σ I = true ↔ ∀ c ∈ I, satClauseEval σ c = true := List.all_eq_true

/-- Satisfiability of a multiset-clause CNF formula `I` on `n` Boolean variables. -/
def IsSatisfiableCNF (I : List (List (Literal n))) : Prop :=
  ∃ σ : Fin n → Bool, satFormulaEval σ I = true

/-- Definitional unfolding of `IsSatisfiableCNF`. -/
lemma isSatisfiableCNF_def (I : List (List (Literal n))) :
    IsSatisfiableCNF I = (∃ σ : Fin n → Bool, satFormulaEval σ I = true) := by rfl

@[simp, grind =]
lemma isSatisfiableCNF_iff (I : List (List (Literal n))) :
    IsSatisfiableCNF I ↔ ∃ σ : Fin n → Bool, satFormulaEval σ I = true := Iff.rfl

/-- Total number of occurrences of literal `l` across all clauses of `I` (counting multiplicity). -/
def literalOccurrences (l : Literal n) (I : List (List (Literal n))) : ℕ :=
  (I.map (fun c ↦ c.count l)).sum

/-- Definitional unfolding of `literalOccurrences`. -/
lemma literalOccurrences_def (l : Literal n) (I : List (List (Literal n))) :
    literalOccurrences l I = (I.map (fun c ↦ c.count l)).sum := by rfl

@[simp, grind =]
lemma literalOccurrences_nil (l : Literal n) :
    literalOccurrences l ([] : List (List (Literal n))) = 0 := by rfl

@[simp, grind =]
lemma literalOccurrences_cons (l : Literal n) (c : List (Literal n)) (I : List (List (Literal n))) :
    literalOccurrences l (c :: I) = c.count l + literalOccurrences l I := by
  simp [literalOccurrences]

lemma literalOccurrences_append (l : Literal n) (I₁ I₂ : List (List (Literal n))) :
    literalOccurrences l (I₁ ++ I₂) = literalOccurrences l I₁ + literalOccurrences l I₂ := by
  simp [literalOccurrences, List.map_append, List.sum_append]

/-- Expresses `literalOccurrences` as a `Fin`-indexed sum over the clauses of `I`. -/
lemma sum_univ_clause_counts_eq_literalOccurrences (I : List (List (Literal n))) (l : Literal n) :
    (∑ i : Fin I.length, I[i.1].count l) = literalOccurrences l I := by
  induction I with
  | nil => simp
  | cons c cs ih =>
    rw [literalOccurrences_cons, ← ih]
    exact Fin.sum_univ_succ fun i : Fin (c :: cs).length ↦ (c :: cs)[i.1].count l

/-- The class of $p$-LIT $q$-SAT instances on `n` variables: every clause has exact length `q`
(counting repeated literals), and every literal occurs at most `p` times in total across `I`. -/
def IsPLitQSat (p q : ℕ) (I : List (List (Literal n))) : Prop :=
  (∀ c ∈ I, c.length = q) ∧ ∀ l : Literal n, literalOccurrences l I ≤ p

/-- Definitional unfolding of `IsPLitQSat`. -/
lemma isPLitQSat_def (p q : ℕ) (I : List (List (Literal n))) :
    IsPLitQSat p q I =
      ((∀ c ∈ I, c.length = q) ∧ ∀ l : Literal n, literalOccurrences l I ≤ p) := by rfl

@[simp, grind =]
lemma isPLitQSat_iff (p q : ℕ) (I : List (List (Literal n))) :
    IsPLitQSat p q I ↔ (∀ c ∈ I, c.length = q) ∧ ∀ l : Literal n, literalOccurrences l I ≤ p :=
  Iff.rfl

end CNF

/-! ### 2. Tovey's Theorem for $m$-LIT $2m$-SAT -/

section Tovey

private lemma length_eq_sum_var_counts {n : ℕ} (c : List (Literal n)) (A : Finset (Fin n))
    (hA : ∀ l ∈ c, l.var ∈ A) :
    c.length = ∑ x ∈ A, (c.count ⟨x, true⟩ + c.count ⟨x, false⟩) := by
  induction c with
  | nil => simp
  | cons l cs ih =>
    have hlA : l.var ∈ A := hA l List.mem_cons_self
    rw [List.length_cons, ih (fun l' hl' ↦ hA l' (List.mem_cons_of_mem l hl')),
      ← Finset.add_sum_erase _ _ hlA]
    symm
    rw [← Finset.add_sum_erase _ _ hlA]
    have hrest : ∑ x ∈ A.erase l.var,
        ((l :: cs).count ⟨x, true⟩ + (l :: cs).count ⟨x, false⟩) =
        ∑ x ∈ A.erase l.var, (cs.count ⟨x, true⟩ + cs.count ⟨x, false⟩) :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hxv : l.var ≠ x := (Finset.ne_of_mem_erase hx).symm
        rw [List.count_cons_of_ne (fun h ↦ hxv (congrArg Literal.var h)),
          List.count_cons_of_ne (fun h ↦ hxv (congrArg Literal.var h))]
    rw [hrest]
    rcases l with ⟨v, _ | _⟩ <;> { simp; omega }

private lemma sum_subset_clause_counts_le_literalOccurrences {n : ℕ}
    (I : List (List (Literal n))) (S : Finset (Fin I.length)) (l : Literal n) :
    (∑ i ∈ S, I[i.1].count l) ≤ literalOccurrences l I :=
  (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_eq
    (sum_univ_clause_counts_eq_literalOccurrences I l)

/-- **Tovey's theorem**: for every $m \ge 1$, every instance of $m$-LIT $2m$-SAT is satisfiable. -/
theorem isSatisfiableCNF_of_isPLitQSat_two_mul {n m : ℕ} (hm : 1 ≤ m)
    {I : List (List (Literal n))} (hI : IsPLitQSat m (2 * m) I) : IsSatisfiableCNF I := by
  let t : Fin I.length → Finset (Fin n) := fun i ↦ (I[i.1].map Literal.var).toFinset
  have hHall : ∀ S : Finset (Fin I.length), #S ≤ #(S.biUnion t) := fun S ↦ by
    have hmul : #S * (2 * m) ≤ #(S.biUnion t) * (2 * m) := by
      calc #S * (2 * m)
          = ∑ _i ∈ S, (2 * m) := by simp
        _ = ∑ i ∈ S, I[i.1].length :=
            Finset.sum_congr rfl fun i _ ↦ (hI.1 I[i.1] (List.getElem_mem _)).symm
        _ = ∑ i ∈ S, ∑ x ∈ S.biUnion t, (I[i.1].count ⟨x, true⟩ + I[i.1].count ⟨x, false⟩) := by
            refine Finset.sum_congr rfl fun i hi ↦ length_eq_sum_var_counts I[i.1] (S.biUnion t) ?_
            intro l hl
            exact Finset.mem_biUnion.mpr
              ⟨i, hi, List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩
        _ = ∑ x ∈ S.biUnion t, ((∑ i ∈ S, I[i.1].count ⟨x, true⟩) +
              (∑ i ∈ S, I[i.1].count ⟨x, false⟩)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_add_distrib
        _ ≤ ∑ _x ∈ S.biUnion t, (2 * m) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have hpos := (sum_subset_clause_counts_le_literalOccurrences I S ⟨x, true⟩).trans
              (hI.2 ⟨x, true⟩)
            have hneg := (sum_subset_clause_counts_le_literalOccurrences I S ⟨x, false⟩).trans
              (hI.2 ⟨x, false⟩)
            omega
        _ = #(S.biUnion t) * (2 * m) := by simp
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  have hex : ∀ i : Fin I.length, ∃ l ∈ I[i.1], l.var = f i := fun i ↦ by simpa [t] using hft i
  choose lit hlit_mem hlit_var using hex
  classical
  let σ : Fin n → Bool := fun x ↦
    if hx : ∃ i : Fin I.length, f i = x then (lit hx.choose).polarity else false
  refine ⟨σ, (satFormulaEval_eq_true_iff σ I).mpr fun c hc ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  let i : Fin I.length := ⟨k, hk⟩
  rw [satClauseEval_eq_true_iff]
  refine ⟨lit i, hlit_mem i, ?_⟩
  rw [Literal.eval_eq_true_iff, hlit_var i]
  have hex_i : ∃ j : Fin I.length, f j = f i := ⟨i, rfl⟩
  have hchoose : hex_i.choose = i := hfinj hex_i.choose_spec
  simp only [σ, hex_i, ↓reduceDIte, hchoose]

/-- Sharpness of `1 ≤ m` in Tovey's theorem: the formula `[[]]` containing a single empty clause
is an unsatisfiable instance of `0`-LIT `0`-SAT. -/
theorem exists_unsat_isPLitQSat_zero (n : ℕ) :
    ∃ I : List (List (Literal n)), IsPLitQSat 0 (2 * 0) I ∧ ¬ IsSatisfiableCNF I :=
  ⟨[[]], ⟨by simp, fun l ↦ by simp [literalOccurrences]⟩, by simp [IsSatisfiableCNF]⟩

end Tovey

/-! ### 3. Independence Graphs $G(\mathcal{I})$ and $\widetilde{G}(\mathcal{I})$ -/

section SatGraphs

variable {n : ℕ}

/-- Vertex type of the SAT independence graph $G(\mathcal{I})$: one vertex `(i, j)` for each
literal position `j` in each clause `i` of `I`. -/
abbrev SatClauseLit (I : List (List (Literal n))) : Type :=
  Σ i : Fin I.length, Fin I[i.1].length

/-- The **SAT independence graph** $G(\mathcal{I})$ of a multiset-clause CNF formula `I`: two
distinct literal occurrences `(i, j)` and `(i', j')` are adjacent if and only if they belong to the
same clause (`i = i'`) or carry complementary literals (`I[i][j] = (I[i'][j']).negate`). -/
def satIndepGraph (I : List (List (Literal n))) : SimpleGraph (SatClauseLit I) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ I[u.1.1][u.2.1] = (I[v.1.1][v.2.1]).negate)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm fun h' ↦ by
    rw [h', Literal.negate_negate]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `satIndepGraph`. -/
lemma satIndepGraph_def (I : List (List (Literal n))) :
    satIndepGraph I =
      { Adj := fun u v ↦ u ≠ v ∧ (u.1 = v.1 ∨ I[u.1.1][u.2.1] = (I[v.1.1][v.2.1]).negate)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm fun h' ↦ by
          rw [h', Literal.negate_negate]⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =]
lemma satIndepGraph_adj {I : List (List (Literal n))} {u v : SatClauseLit I} :
    (satIndepGraph I).Adj u v ↔
      u ≠ v ∧ (u.1 = v.1 ∨ I[u.1.1][u.2.1] = (I[v.1.1][v.2.1]).negate) := Iff.rfl

/-- Decidable adjacency on `satIndepGraph`. -/
scoped instance instDecidableRelSatIndepGraph (I : List (List (Literal n))) :
    DecidableRel (satIndepGraph I).Adj := fun _ _ ↦
  decidable_of_iff' _ satIndepGraph_adj

/-- The **augmented SAT independence graph** $\widetilde{G}(\mathcal{I})$, obtained from
`satIndepGraph I` by adjoining two non-adjacent extra vertices `Sum.inr (i, 0)` and
`Sum.inr (i, 1)` for each clause `i`, each adjacent exclusively to the literal occurrences of
clause `i`. -/
def augSatIndepGraph (I : List (List (Literal n))) :
    SimpleGraph (SatClauseLit I ⊕ (Fin I.length × Fin 2)) where
  Adj x y := match x, y with
    | .inl u, .inl v => (satIndepGraph I).Adj u v
    | .inl u, .inr (i, _) => u.1 = i
    | .inr (i, _), .inl u => u.1 = i
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [Adj.symm]⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp at h⟩

/-- Definitional unfolding of `augSatIndepGraph`. -/
lemma augSatIndepGraph_def (I : List (List (Literal n))) :
    augSatIndepGraph I =
      { Adj := fun x y ↦ match x, y with
          | .inl u, .inl v => (satIndepGraph I).Adj u v
          | .inl u, .inr (i, _) => u.1 = i
          | .inr (i, _), .inl u => u.1 = i
          | .inr _, .inr _ => False
        symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [Adj.symm]⟩
        loopless := ⟨fun x h ↦ by cases x <;> simp at h⟩ } := by rfl

@[simp, grind =]
lemma augSatIndepGraph_adj_inl_inl {I : List (List (Literal n))} {u v : SatClauseLit I} :
    (augSatIndepGraph I).Adj (.inl u) (.inl v) ↔ (satIndepGraph I).Adj u v := Iff.rfl

@[simp, grind =]
lemma augSatIndepGraph_adj_inl_inr {I : List (List (Literal n))} {u : SatClauseLit I}
    {p : Fin I.length × Fin 2} :
    (augSatIndepGraph I).Adj (.inl u) (.inr p) ↔ u.1 = p.1 := Iff.rfl

@[simp, grind =]
lemma augSatIndepGraph_adj_inr_inl {I : List (List (Literal n))} {p : Fin I.length × Fin 2}
    {u : SatClauseLit I} :
    (augSatIndepGraph I).Adj (.inr p) (.inl u) ↔ u.1 = p.1 := Iff.rfl

@[simp]
lemma not_augSatIndepGraph_adj_inr_inr {I : List (List (Literal n))}
    {p q : Fin I.length × Fin 2} :
    ¬ (augSatIndepGraph I).Adj (.inr p) (.inr q) := not_false

/-- Full adjacency characterization for `augSatIndepGraph`. -/
lemma augSatIndepGraph_adj {I : List (List (Literal n))}
    {x y : SatClauseLit I ⊕ (Fin I.length × Fin 2)} :
    (augSatIndepGraph I).Adj x y ↔ match x, y with
      | .inl u, .inl v => (satIndepGraph I).Adj u v
      | .inl u, .inr (i, _) => u.1 = i
      | .inr (i, _), .inl u => u.1 = i
      | .inr _, .inr _ => False := Iff.rfl

/-- Decidable adjacency on `augSatIndepGraph`. -/
scoped instance instDecidableRelAugSatIndepGraph (I : List (List (Literal n))) :
    DecidableRel (augSatIndepGraph I).Adj
  | .inl _, .inl _ => decidable_of_iff' _ augSatIndepGraph_adj_inl_inl
  | .inl _, .inr _ => decidable_of_iff' _ augSatIndepGraph_adj_inl_inr
  | .inr _, .inl _ => decidable_of_iff' _ augSatIndepGraph_adj_inr_inl
  | .inr _, .inr _ => isFalse not_augSatIndepGraph_adj_inr_inr

/-- Clause fiber in `satIndepGraph I` consisting of all literal occurrences of clause `i`. -/
def satClauseFiber (I : List (List (Literal n))) (i : Fin I.length) : Finset (SatClauseLit I) :=
  Finset.univ.map (Function.Embedding.sigmaMk i)

/-- Definitional unfolding of `satClauseFiber`. -/
lemma satClauseFiber_def (I : List (List (Literal n))) (i : Fin I.length) :
    satClauseFiber I i = Finset.univ.map (Function.Embedding.sigmaMk i) := by rfl

@[simp, grind =]
lemma mem_satClauseFiber {I : List (List (Literal n))} {i : Fin I.length} {u : SatClauseLit I} :
    u ∈ satClauseFiber I i ↔ u.1 = i :=
  ⟨fun hu ↦ by obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hu; rfl,
    fun h ↦ h ▸ Finset.mem_map.mpr ⟨u.2, Finset.mem_univ _, rfl⟩⟩

@[simp, grind =]
lemma card_satClauseFiber (I : List (List (Literal n))) (i : Fin I.length) :
    #(satClauseFiber I i) = I[i.1].length := by simp [satClauseFiber]

lemma isClique_satClauseFiber (I : List (List (Literal n))) (i : Fin I.length) :
    (satIndepGraph I).IsClique (satClauseFiber I i : Set (SatClauseLit I)) :=
  fun _ hu _ hv huv ↦
    ⟨huv, Or.inl ((mem_satClauseFiber.mp hu).trans (mem_satClauseFiber.mp hv).symm)⟩

/-- **Karp's SAT–Independent Set equivalence**: a multiset-clause CNF formula `I` is satisfiable
if and only if its independence graph `satIndepGraph I` contains an independent set of cardinality
`I.length`. -/
theorem isSatisfiableCNF_iff_exists_isNIndepSet_satIndepGraph (I : List (List (Literal n))) :
    IsSatisfiableCNF I ↔
      ∃ S : Finset (SatClauseLit I), (satIndepGraph I).IsNIndepSet I.length S := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [satFormulaEval_eq_true_iff] at hσ
    have hex : ∀ i : Fin I.length, ∃ j : Fin I[i.1].length, I[i.1][j.1].eval σ = true := fun i ↦ by
      obtain ⟨l, hl, hleval⟩ := (satClauseEval_eq_true_iff σ I[i.1]).mp (hσ _ (List.getElem_mem _))
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      exact ⟨⟨j, hj⟩, hleval⟩
    choose idx hidx using hex
    let emb : Fin I.length ↪ SatClauseLit I :=
      ⟨fun i ↦ ⟨i, idx i⟩, fun _ _ h ↦ (Sigma.mk.inj_iff.mp h).1⟩
    refine ⟨Finset.univ.map emb, ⟨fun u hu v hv huv hadj ↦ ?_, by simp⟩⟩
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
    rcases hadj.2 with heq | hneg
    · exact huv (congrArg emb heq)
    · have h1 := hidx i₁; have h2 := hidx i₂
      have hneg' : I[i₁.1][(idx i₁).1] = (I[i₂.1][(idx i₂).1]).negate := hneg
      rw [hneg', Literal.eval_negate, h2] at h1; exact Bool.noConfusion h1
  · rintro ⟨S, hIndep, hcard⟩
    have hle_one : ∀ i : Fin I.length, #(S ∩ satClauseFiber I i) ≤ 1 := fun i ↦
      Finset.card_le_one.mpr fun u hu v hv ↦ by
        by_contra huv
        exact hIndep (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 huv
          (isClique_satClauseFiber I i (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp hv).2 huv)
    have hpart : S = Finset.univ.biUnion (fun i : Fin I.length ↦ S ∩ satClauseFiber I i) := by
      ext u; simp
    have hdisj : Pairwise fun i j : Fin I.length ↦
        Disjoint (S ∩ satClauseFiber I i) (S ∩ satClauseFiber I j) := fun i j hij ↦
      Finset.disjoint_left.mpr fun u hui huj ↦
        hij ((mem_satClauseFiber.mp (Finset.mem_inter.mp hui).2).symm.trans
          (mem_satClauseFiber.mp (Finset.mem_inter.mp huj).2))
    have hsum : ∑ i : Fin I.length, #(S ∩ satClauseFiber I i) = I.length := by
      rw [← Finset.card_biUnion (fun _ _ _ _ hij ↦ hdisj hij), ← hpart, hcard]
    have heq_one : ∀ i : Fin I.length, #(S ∩ satClauseFiber I i) = 1 := fun i ↦ by
      by_contra hne
      have hlt_sum : ∑ j : Fin I.length, #(S ∩ satClauseFiber I j) < ∑ _j : Fin I.length, 1 :=
        Finset.sum_lt_sum (fun j _ ↦ hle_one j)
          ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle_one i) hne⟩
      simp [hsum] at hlt_sum
    let σ : Fin n → Bool := fun x ↦ decide (∃ u ∈ S, I[u.1.1][u.2.1] = ⟨x, true⟩)
    refine ⟨σ, (satFormulaEval_eq_true_iff σ I).mpr fun c hc ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (heq_one ⟨k, hk⟩)
    obtain ⟨huS, huF⟩ := Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)
    have hui_val : u.1.1 = k := congrArg Fin.val (mem_satClauseFiber.mp huF)
    rw [satClauseEval_eq_true_iff]
    refine ⟨I[u.1.1][u.2.1], by simp only [← hui_val]; exact List.getElem_mem _, ?_⟩
    rw [Literal.eval_eq_true_iff]
    rcases hlit : I[u.1.1][u.2.1] with ⟨x, _ | _⟩
    · simp only [σ, decide_eq_false_iff_not]
      rintro ⟨v, hvS, hvlit⟩
      have huv : u ≠ v := fun heq ↦ Bool.noConfusion <| congrArg Literal.polarity <|
        (hlit.symm.trans (congrArg (fun w : SatClauseLit I ↦ I[w.1.1][w.2.1]) heq)).trans hvlit
      exact hIndep huS hvS huv ⟨huv, Or.inr (by rw [hlit, hvlit]; rfl)⟩
    · exact decide_eq_true_eq.mpr ⟨u, huS, hlit⟩

end SatGraphs

/-! ### 4. Clique-Partition Transversal Deletion Lemma -/

section CliquePartitionRemoval

/-- Given a finite $k$-chromatic graph $G$ whose vertex set is partitioned into nonempty
pairwise-disjoint cliques `P i`, there exists a transversal `S` meeting each `P i` in a single
vertex such that `G - S` is `(k - 1)`-colorable. -/
theorem exists_transversal_colorable_sub_one_of_indexed_clique_partition
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {G : SimpleGraph V} {k : ℕ}
    (hchi : G.chromaticNumber = (k : ℕ)) (P : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (hne : ∀ i, (P i).Nonempty)
    (hcov : Finset.univ.biUnion P = Finset.univ) (hcl : ∀ i, G.IsClique (P i : Set V)) :
    ∃ S : Finset V, (∀ i, #(S ∩ P i) = 1) ∧ (G.induce (S : Set V)ᶜ).Colorable (k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨C⟩ := (chromaticNumber_le_iff_colorable (G := G) (n := 0)).mp hchi.le
    refine ⟨∅, fun i ↦ ?_, ⟨Coloring.mk (fun v ↦ Fin.elim0 (C v.1)) (fun {u} ↦ Fin.elim0 (C u.1))⟩⟩
    obtain ⟨v, _⟩ := hne i; exact Fin.elim0 (C v)
  · obtain ⟨C⟩ := (chromaticNumber_le_iff_colorable (G := G) (n := k)).mp hchi.le
    choose pick hpick_mem hpick_max using
      fun i ↦ Finset.exists_max_image (P i) (fun v ↦ (C v).1) (hne i)
    let S : Finset V := Finset.univ.image pick
    refine ⟨S, fun i ↦ ?_, ?_⟩
    · have hinter : S ∩ P i = {pick i} := by
        ext v; simp only [S, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        refine ⟨fun ⟨⟨j, hj⟩, hvP⟩ ↦ ?_, fun hv ↦ ⟨⟨i, hv.symm⟩, hv ▸ hpick_mem i⟩⟩
        rw [← hj] at hvP ⊢; congr 1; by_contra hji
        exact Finset.disjoint_left.mp (hdisj hji) (hpick_mem j) hvP
      rw [hinter, Finset.card_singleton]
    · have hlt_last : ∀ v : ((S : Set V)ᶜ : Set V), (C v.1).1 < k - 1 := fun ⟨v, hvS⟩ ↦ by
        obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp (hcov.symm ▸ Finset.mem_univ v)
        have hv_ne : v ≠ pick i := fun heq ↦ hvS <|
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩)
        have hcol_ne : C v ≠ C (pick i) := C.valid (hcl i hvi (hpick_mem i) hv_ne)
        have hlt : (C v).1 < (C (pick i)).1 :=
          lt_of_le_of_ne (hpick_max i v hvi) fun hval ↦ hcol_ne (Fin.ext hval)
        exact Nat.lt_of_lt_of_le hlt (Nat.le_sub_one_of_lt (C (pick i)).2)
      refine ⟨Coloring.mk (fun v ↦ ⟨(C v.1).1, hlt_last v⟩) fun hadj heq ↦ ?_⟩
      exact C.valid hadj (Fin.ext (congrArg (fun x : Fin (k - 1) ↦ x.1) heq))

/-- Let $G$ be a finite $k$-chromatic graph and `P` a `Finpartition` of `Finset.univ` whose parts
each induce a clique in $G$. Then there exists a vertex subset `S` meeting each part of `P` in a
single vertex such that `G - S` is `(k - 1)`-colorable. -/
theorem exists_transversal_colorable_sub_one_of_clique_partition
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hchi : G.chromaticNumber = (k : ℕ)) (P : Finpartition (Finset.univ : Finset V))
    (hcl : ∀ B ∈ P.parts, G.IsClique (B : Set V)) :
    ∃ S : Finset V, (∀ B ∈ P.parts, #(S ∩ B) = 1) ∧ (G.induce (S : Set V)ᶜ).Colorable (k - 1) := by
  let fam : P.parts → Finset V := fun B ↦ B.1
  have hcov : Finset.univ.biUnion fam = Finset.univ := by
    ext v; simp only [fam, Finset.mem_biUnion, Finset.mem_univ, true_and, Subtype.exists, iff_true]
    obtain ⟨B, hB, hvB⟩ := P.exists_mem (Finset.mem_univ v); exact ⟨B, hB, hvB⟩
  obtain ⟨S, htrans, hcol⟩ := exists_transversal_colorable_sub_one_of_indexed_clique_partition
    hchi fam (fun i j hij ↦ P.disjoint i.2 j.2 (Subtype.coe_ne_coe.mpr hij))
    (fun i ↦ P.nonempty_of_mem_parts i.2) hcov (fun i ↦ hcl i.1 i.2)
  exact ⟨S, fun B hB ↦ htrans ⟨B, hB⟩, hcol⟩

end CliquePartitionRemoval

/-! ### 5. General Degree, Chromatic, and Stability Reductions on $\widetilde{G}(\mathcal{I})$ -/

section AugSatReductions

private lemma card_filter_getElem_eq_count {α : Type*} [DecidableEq α] (c : List α) (a : α) :
    #(Finset.univ.filter fun j : Fin c.length ↦ c[j.1] = a) = c.count a := by
  rw [Finset.card_filter]
  induction c with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, add_comm]
    refine (Fin.sum_univ_succ fun j : Fin (x :: xs).length ↦
      if (x :: xs)[j.1] = a then 1 else 0).trans ?_
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
    by_cases h : x = a <;> simp [h]

private lemma card_filter_lit_eq_literalOccurrences {n : ℕ}
    (I : List (List (Literal n))) (l : Literal n) :
    #(Finset.univ.filter fun u : SatClauseLit I ↦ I[u.1.1][u.2.1] = l) =
      literalOccurrences l I := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun u : SatClauseLit I ↦ u.1) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), ← sum_univ_clause_counts_eq_literalOccurrences]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfib : (Finset.univ.filter fun u : SatClauseLit I ↦ I[u.1.1][u.2.1] = l).filter
      (fun u ↦ u.1 = i) =
        (Finset.univ.filter fun j : Fin I[i.1].length ↦ I[i.1][j.1] = l).map
          (Function.Embedding.sigmaMk i) := by
    ext ⟨i', j'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.sigmaMk_apply]
    refine ⟨fun ⟨hl, rfl⟩ ↦ ⟨j', hl, rfl⟩, fun ⟨j, hl, h⟩ ↦ ?_⟩
    rcases Sigma.mk.inj h with ⟨rfl, hj⟩; cases eq_of_heq hj; exact ⟨hl, rfl⟩
  rw [hfib, Finset.card_map, card_filter_getElem_eq_count]

/-- In any $p$-LIT $q$-SAT instance `I`, every vertex of `satIndepGraph I` has degree at most
`(q - 1) + p` (`q - 1` clause neighbors plus at most `p` complementary-literal neighbors). -/
theorem degree_satIndepGraph_le {n p q : ℕ} {I : List (List (Literal n))}
    (hI : IsPLitQSat p q I) (u : SatClauseLit I) :
    (satIndepGraph I).degree u ≤ (q - 1) + p := by
  rw [← card_neighborFinset_eq_degree]
  let A := (satClauseFiber I u.1).erase u
  let B := Finset.univ.filter fun v : SatClauseLit I ↦ I[v.1.1][v.2.1] = (I[u.1.1][u.2.1]).negate
  have hsub : (satIndepGraph I).neighborFinset u ⊆ A ∪ B := fun v hv ↦
    ((mem_neighborFinset _ _ _).mp hv).2.elim
      (fun hs ↦ Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨((mem_neighborFinset _ _ _).mp hv).1.symm,
          mem_satClauseFiber.mpr hs.symm⟩))
      (fun hn ↦ Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by rw [hn, Literal.negate_negate]⟩))
  have hcardA : #A = q - 1 := by
    rw [Finset.card_erase_of_mem (mem_satClauseFiber.mpr rfl), card_satClauseFiber,
      hI.1 I[u.1.1] (List.getElem_mem _)]
  have hcardB : #B ≤ p := (card_filter_lit_eq_literalOccurrences I _).trans_le (hI.2 _)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A B).trans (by omega))

/-- Adjoining two extra vertices per clause increases each `Sum.inl u` degree by `2`. -/
theorem degree_augSatIndepGraph_inl {n : ℕ} (I : List (List (Literal n))) (u : SatClauseLit I) :
    (augSatIndepGraph I).degree (.inl u) = (satIndepGraph I).degree u + 2 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let inlEmb : SatClauseLit I ↪ SatClauseLit I ⊕ (Fin I.length × Fin 2) :=
    ⟨Sum.inl, Sum.inl_injective⟩
  let E : Finset (SatClauseLit I ⊕ (Fin I.length × Fin 2)) := {.inr (u.1, 0), .inr (u.1, 1)}
  have hEq : (augSatIndepGraph I).neighborFinset (.inl u) =
      ((satIndepGraph I).neighborFinset u).map inlEmb ∪ E := by
    ext (v | ⟨i, b⟩)
    · simp [mem_neighborFinset, inlEmb, E]
    · simp only [mem_neighborFinset, augSatIndepGraph_adj_inl_inr, Finset.mem_union,
        Finset.mem_map, inlEmb, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, false_or, E, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
        Prod.mk.injEq]
      refine ⟨fun hi ↦ ?_, fun h ↦ by rcases h with ⟨hi, _⟩ | ⟨hi, _⟩ <;> exact hi.symm⟩
      rcases b with ⟨_ | _ | b, hb⟩
      · exact Or.inl ⟨hi.symm, rfl⟩
      · exact Or.inr ⟨hi.symm, rfl⟩
      · omega
  have hdisj : Disjoint (((satIndepGraph I).neighborFinset u).map inlEmb) E :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₁; simp [E, inlEmb] at hx₂
  rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_pair (by simp)]

/-- Each extra vertex `Sum.inr p` in `augSatIndepGraph I` has degree equal to its clause length. -/
theorem degree_augSatIndepGraph_inr {n : ℕ} (I : List (List (Literal n)))
    (p : Fin I.length × Fin 2) :
    (augSatIndepGraph I).degree (.inr p) = I[p.1.1].length := by
  rw [← card_neighborFinset_eq_degree]
  have hEq : (augSatIndepGraph I).neighborFinset (.inr p) =
      (satClauseFiber I p.1).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (u | q) <;> simp [mem_neighborFinset]
  rw [hEq, Finset.card_map, card_satClauseFiber]

private def augClauseClique {n : ℕ} (I : List (List (Literal n))) (i : Fin I.length)
    (b : Fin 2) : Finset (SatClauseLit I ⊕ (Fin I.length × Fin 2)) :=
  Finset.cons (.inr (i, b)) ((satClauseFiber I i).map ⟨Sum.inl, Sum.inl_injective⟩) (by simp)

private lemma mem_augClauseClique {n : ℕ} {I : List (List (Literal n))} {i : Fin I.length}
    {b : Fin 2} {x : SatClauseLit I ⊕ (Fin I.length × Fin 2)} :
    x ∈ augClauseClique I i b ↔
      x = .inr (i, b) ∨ ∃ u : SatClauseLit I, u.1 = i ∧ .inl u = x := by
  simp [augClauseClique, mem_satClauseFiber]

private lemma isNClique_augClauseClique {n q : ℕ} {I : List (List (Literal n))}
    {i : Fin I.length} (hq : I[i.1].length = q) (b : Fin 2) :
    (augSatIndepGraph I).IsNClique (q + 1) (augClauseClique I i b) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
  · rcases mem_augClauseClique.mp (Finset.mem_coe.mp hx) with rfl | ⟨u, hui, rfl⟩ <;>
      rcases mem_augClauseClique.mp (Finset.mem_coe.mp hy) with rfl | ⟨v, hvi, rfl⟩
    · exact (hxy rfl).elim
    · exact hvi
    · exact hui
    · exact ⟨fun h ↦ hxy (congrArg Sum.inl h), Or.inl (hui.trans hvi.symm)⟩
  · rw [augClauseClique, Finset.card_cons, Finset.card_map, card_satClauseFiber, hq]

private lemma colorable_induce_compl_augSatIndepGraph {n k : ℕ} {I : List (List (Literal n))}
    {S₀ : Finset (SatClauseLit I)}
    (hcol : ((satIndepGraph I).induce (S₀ : Set (SatClauseLit I))ᶜ).Colorable k)
    (hcard : ∀ i : Fin I.length, #(satClauseFiber I i \ S₀) < k) :
    ((augSatIndepGraph I).induce
      (((S₀.map ⟨Sum.inl, Sum.inl_injective⟩ :
        Finset (SatClauseLit I ⊕ (Fin I.length × Fin 2))) :
          Set (SatClauseLit I ⊕ (Fin I.length × Fin 2)))ᶜ)).Colorable k := by
  classical
  obtain ⟨C₀⟩ := hcol
  set S : Finset (SatClauseLit I ⊕ (Fin I.length × Fin 2)) := S₀.map ⟨Sum.inl, Sum.inl_injective⟩
  have hinl_mem : ∀ u : SatClauseLit I,
      (Sum.inl u : SatClauseLit I ⊕ (Fin I.length × Fin 2)) ∈
        (S : Set (SatClauseLit I ⊕ (Fin I.length × Fin 2)))ᶜ ↔
          u ∈ (S₀ : Set (SatClauseLit I))ᶜ := fun u ↦ by simp [S]
  let remFiber : Fin I.length → Finset ((S₀ : Set (SatClauseLit I))ᶜ : Set _) := fun i ↦
    Finset.univ.filter fun w ↦ w.1 ∈ satClauseFiber I i
  have hex_col : ∀ i : Fin I.length, ∃ c : Fin k, c ∉ (remFiber i).image C₀ := fun i ↦ by
    have hcard_rf : #(remFiber i) ≤ #(satClauseFiber I i \ S₀) :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun w hw ↦ Finset.mem_coe.mpr <| Finset.mem_sdiff.mpr
          ⟨(Finset.mem_filter.mp hw).2, fun hS₀ ↦ w.2 (Finset.mem_coe.mpr hS₀)⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
    exact Finset.exists_mem_notMem_of_card_lt_card
      (Finset.card_image_le.trans hcard_rf |>.trans_lt (hcard i) |>.trans_eq
        (Fintype.card_fin k).symm) |>.imp fun _ h ↦ h.2
  choose extraCol hextraCol using hex_col
  let f : ((S : Set (SatClauseLit I ⊕ (Fin I.length × Fin 2)))ᶜ : Set _) → Fin k := fun x ↦
    match x with
    | ⟨Sum.inl u, hx⟩ => C₀ ⟨u, (hinl_mem u).mp hx⟩
    | ⟨Sum.inr (i, _), _⟩ => extraCol i
  refine ⟨Coloring.mk f fun {x y} hadj ↦ ?_⟩
  rcases x with ⟨u | ⟨i, b⟩, hx⟩ <;> rcases y with ⟨v | ⟨j, b'⟩, hy⟩
  · exact C₀.valid hadj
  · intro heq; dsimp only [f] at heq
    exact hextraCol j <| heq ▸ Finset.mem_image.mpr
      ⟨⟨u, (hinl_mem u).mp hx⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, mem_satClauseFiber.mpr hadj⟩, rfl⟩
  · intro heq; dsimp only [f] at heq
    exact hextraCol i <| heq.symm ▸ Finset.mem_image.mpr
      ⟨⟨v, (hinl_mem v).mp hy⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, mem_satClauseFiber.mpr hadj⟩, rfl⟩
  · exact hadj.elim

/-- For any non-empty $m$-LIT $(2m - 1)$-SAT instance `I` (`m ≥ 2`) with
`(satIndepGraph I).chromaticNumber = 2 * m`, the augmented graph `augSatIndepGraph I` satisfies
`cliqueNum = 2 * m` and `chromaticNumber = 2 * m`. -/
theorem augSatIndepGraph_cliqueNum_and_chromaticNumber {n m : ℕ} {I : List (List (Literal n))}
    (hm : 2 ≤ m) (hIne : I ≠ []) (hplit : IsPLitQSat m (2 * m - 1) I)
    (hchi : (satIndepGraph I).chromaticNumber = (2 * m : ℕ)) :
    (augSatIndepGraph I).cliqueNum = 2 * m ∧
      (augSatIndepGraph I).chromaticNumber = (2 * m : ℕ) := by
  have hcol₀ : ((satIndepGraph I).induce
      (((∅ : Finset (SatClauseLit I)) : Set (SatClauseLit I))ᶜ)).Colorable (2 * m) := by
    obtain ⟨C⟩ := (chromaticNumber_le_iff_colorable (n := 2 * m)).mp hchi.le
    exact ⟨Coloring.mk (fun u ↦ C u.1) (fun hadj ↦ C.valid hadj)⟩
  obtain ⟨C'⟩ := colorable_induce_compl_augSatIndepGraph (S₀ := ∅) (k := 2 * m) hcol₀ fun i ↦ by
    rw [Finset.sdiff_empty, card_satClauseFiber, hplit.1 I[i.1] (List.getElem_mem _)]; omega
  have hcolG : (augSatIndepGraph I).Colorable (2 * m) :=
    ⟨Coloring.mk (fun x ↦ C' ⟨x, by simp⟩) (fun hadj ↦ C'.valid hadj)⟩
  have hchi_le : (augSatIndepGraph I).chromaticNumber ≤ (2 * m : ℕ) :=
    chromaticNumber_le_iff_colorable.mpr hcolG
  have hcl_le : (augSatIndepGraph I).cliqueNum ≤ 2 * m :=
    Nat.cast_le.mp ((augSatIndepGraph I).cliqueNum_le_chromaticNumber.trans hchi_le)
  let i₀ : Fin I.length := ⟨0, List.length_pos_iff.mpr hIne⟩
  have hcl := isNClique_augClauseClique (i := i₀) (hplit.1 I[i₀.1] (List.getElem_mem _)) 0
  have hcl_ge : 2 * m ≤ (augSatIndepGraph I).cliqueNum := by
    have hc := hcl.isClique.card_le_cliqueNum; rw [hcl.card_eq] at hc; omega
  have hcl_eq : (augSatIndepGraph I).cliqueNum = 2 * m := by omega
  exact ⟨hcl_eq, le_antisymm hchi_le (hcl_eq ▸ (augSatIndepGraph I).cliqueNum_le_chromaticNumber)⟩

/-- For any non-empty $m$-LIT $(2m - 1)$-SAT instance `I` (`m ≥ 2`) with
`(satIndepGraph I).chromaticNumber = 2 * m`, both `cliqueVertexStability` and
`chromaticVertexStability` of `augSatIndepGraph I` equal `(I.length : ℕ)`. -/
theorem augSatIndepGraph_vertexStability_eq {n m : ℕ} {I : List (List (Literal n))}
    (hm : 2 ≤ m) (hIne : I ≠ []) (hplit : IsPLitQSat m (2 * m - 1) I)
    (hchi : (satIndepGraph I).chromaticNumber = (2 * m : ℕ)) :
    (augSatIndepGraph I).cliqueVertexStability = (I.length : ℕ) ∧
      (augSatIndepGraph I).chromaticVertexStability = (I.length : ℕ) := by
  obtain ⟨hclNum, hchiAug⟩ := augSatIndepGraph_cliqueNum_and_chromaticNumber hm hIne hplit hchi
  have hbridge : ((augSatIndepGraph I).cliqueNum : ℕ∞) = (augSatIndepGraph I).chromaticNumber := by
    rw [hclNum, hchiAug]
  have hdisjF : Pairwise fun i j : Fin I.length ↦
      Disjoint (satClauseFiber I i) (satClauseFiber I j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun u hui huj ↦
      hij ((mem_satClauseFiber.mp hui).symm.trans (mem_satClauseFiber.mp huj))
  have hneF : ∀ i : Fin I.length, (satClauseFiber I i).Nonempty := fun i ↦
    Finset.card_pos.mp (by rw [card_satClauseFiber, hplit.1 I[i.1] (List.getElem_mem _)]; omega)
  obtain ⟨S₀, htrans, hcol₀⟩ := exists_transversal_colorable_sub_one_of_indexed_clique_partition
    hchi (satClauseFiber I) hdisjF hneF (by ext u; simp) (isClique_satClauseFiber I)
  have hcol_aug := colorable_induce_compl_augSatIndepGraph (k := 2 * m - 1) hcol₀ fun i ↦ by
    rw [Finset.card_sdiff, htrans i, card_satClauseFiber,
      hplit.1 I[i.1] (List.getElem_mem _)]; omega
  let S : Finset (SatClauseLit I ⊕ (Fin I.length × Fin 2)) := S₀.map ⟨Sum.inl, Sum.inl_injective⟩
  have hcardS₀ : #S₀ = I.length := by
    have hpart : S₀ = Finset.univ.biUnion (fun i ↦ S₀ ∩ satClauseFiber I i) := by ext u; simp
    rw [hpart, Finset.card_biUnion (fun _ _ _ _ hij ↦
      (hdisjF hij).mono Finset.inter_subset_right Finset.inter_subset_right)]; simp [htrans]
  have hlt := (chromaticNumber_induce_compl_lt_iff_colorable hchiAug (by omega)
    (S := (S : Set (SatClauseLit I ⊕ (Fin I.length × Fin 2))))).mpr hcol_aug
  have hcardS : (#S : ℕ∞) = (I.length : ℕ) := by rw [Finset.card_map, hcardS₀]
  have hvs_chi_le : (augSatIndepGraph I).chromaticVertexStability ≤ (I.length : ℕ) :=
    ((augSatIndepGraph I).chromaticVertexStability_le_card_of_lt hlt).trans_eq hcardS
  have hcl_fam : ∀ i : Fin I.length,
      (augSatIndepGraph I).IsNClique (augSatIndepGraph I).cliqueNum (augClauseClique I i 0) := by
    intro i; rw [hclNum, show 2 * m = (2 * m - 1) + 1 by omega]
    exact isNClique_augClauseClique (hplit.1 I[i.1] (List.getElem_mem _)) 0
  have hdisj_cl : Pairwise fun i j : Fin I.length ↦
      Disjoint (augClauseClique I i 0) (augClauseClique I j 0) := fun i j hij ↦
    Finset.disjoint_left.mpr fun x hxi hxj ↦ by
      rcases mem_augClauseClique.mp hxi with rfl | ⟨u, hui, rfl⟩ <;>
        rcases mem_augClauseClique.mp hxj with h | ⟨v, hvi, h⟩
      · exact hij (Prod.mk.inj (Sum.inr.inj h)).1
      · nomatch h
      · nomatch h
      · cases Sum.inl.inj h; exact hij (hui.symm.trans hvi)
  have hvs_cl_ge : (I.length : ℕ∞) ≤ (augSatIndepGraph I).cliqueVertexStability := by
    have hge := card_le_cliqueVertexStability_of_pairwise_disjoint_isNClique hcl_fam hdisj_cl
    rwa [Fintype.card_fin] at hge
  have hle := cliqueVertexStability_le_chromaticVertexStability_of_cliqueNum_eq hbridge
  exact ⟨le_antisymm (hle.trans hvs_chi_le) hvs_cl_ge,
    le_antisymm hvs_chi_le (hvs_cl_ge.trans hle)⟩

/-- If in addition `I` is unsatisfiable, then
`(augSatIndepGraph I).cliqueVertexStability < (augSatIndepGraph I).indepCliqueVertexStability`. -/
theorem augSatIndepGraph_cliqueVertexStability_lt_indep {n m : ℕ} {I : List (List (Literal n))}
    (hm : 2 ≤ m) (hIne : I ≠ []) (hplit : IsPLitQSat m (2 * m - 1) I)
    (hunsat : ¬ IsSatisfiableCNF I)
    (hchi : (satIndepGraph I).chromaticNumber = (2 * m : ℕ)) :
    (augSatIndepGraph I).cliqueVertexStability <
      (augSatIndepGraph I).indepCliqueVertexStability := by
  have hclNum := (augSatIndepGraph_cliqueNum_and_chromaticNumber hm hIne hplit hchi).1
  rw [(augSatIndepGraph_vertexStability_eq hm hIne hplit hchi).1]
  refine (Nat.cast_lt.mpr (Nat.lt_succ_self I.length)).trans_le
    (natCast_le_indepCliqueVertexStability_iff.mpr fun T hIndep hlt ↦ ?_)
  by_contra! hTcard
  have hhit_all := cliqueNum_induce_compl_lt_iff.mp hlt
  have hhit : ∀ (i : Fin I.length) (b : Fin 2), (T ∩ augClauseClique I i b).Nonempty := fun i b ↦ by
    refine hhit_all _ ?_; rw [hclNum, show 2 * m = (2 * m - 1) + 1 by omega]
    exact isNClique_augClauseClique (hplit.1 I[i.1] (List.getElem_mem _)) b
  let U : Fin I.length → Finset (SatClauseLit I ⊕ (Fin I.length × Fin 2)) := fun i ↦
    Finset.cons (.inr (i, 1)) (augClauseClique I i 0) (by
      rw [mem_augClauseClique]
      rintro (h | ⟨_, _, h⟩)
      · exact absurd (Prod.mk.inj (Sum.inr.inj h)).2 (by decide)
      · nomatch h)
  have hsub0 : ∀ i, augClauseClique I i 0 ⊆ U i := fun i ↦ Finset.subset_cons _
  have hsub1 : ∀ i, augClauseClique I i 1 ⊆ U i := fun i x hx ↦ by
    rcases mem_augClauseClique.mp hx with rfl | ⟨u, hui, rfl⟩
    · exact Finset.mem_cons_self _ _
    · exact Finset.mem_cons_of_mem (mem_augClauseClique.mpr (Or.inr ⟨u, hui, rfl⟩))
  have hmemU : ∀ (x : SatClauseLit I ⊕ (Fin I.length × Fin 2)) (i : Fin I.length),
      x ∈ U i ↔ (match x with | .inl u => u.1 = i | .inr (j, _) => j = i) := by
    rintro (u | ⟨j, ⟨_ | _ | b, hb⟩⟩) i
    · simp [U, mem_augClauseClique]
    · simp only [U, Finset.mem_cons, mem_augClauseClique, Sum.inr.injEq, Prod.mk.injEq,
        reduceCtorEq, and_false, exists_false, or_false]
      exact ⟨fun h ↦ h.elim (fun h' ↦ by have hc := congrArg Fin.val h'.2; dsimp at hc; omega)
          (·.1),
        fun h ↦ Or.inr ⟨h, rfl⟩⟩
    · simp only [U, Finset.mem_cons, mem_augClauseClique, Sum.inr.injEq, Prod.mk.injEq,
        reduceCtorEq, and_false, exists_false, or_false]
      exact ⟨fun h ↦ h.elim (·.1)
          (fun h' ↦ by have hc := congrArg Fin.val h'.2; dsimp at hc; omega),
        fun h ↦ Or.inl ⟨h, rfl⟩⟩
    · omega
  have hpartT : T = Finset.univ.biUnion (fun i ↦ T ∩ U i) := by ext (u | ⟨i, b⟩) <;> simp [hmemU]
  have hdisjU : Pairwise fun i j : Fin I.length ↦ Disjoint (T ∩ U i) (T ∩ U j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun x hxi hxj ↦ by
      have hi := (hmemU x i).mp (Finset.mem_inter.mp hxi).2
      have hj := (hmemU x j).mp (Finset.mem_inter.mp hxj).2
      rcases x with u | ⟨k, b⟩ <;> exact hij (hi.symm.trans hj)
  have hsumT : ∑ i : Fin I.length, #(T ∩ U i) = #T :=
    (Finset.card_biUnion fun _ _ _ _ hij ↦ hdisjU hij).symm.trans (congrArg Finset.card hpartT).symm
  have hge1 : ∀ i : Fin I.length, 1 ≤ #(T ∩ U i) := fun i ↦
    Finset.card_pos.mpr ((hhit i 0).mono (Finset.inter_subset_inter_left (hsub0 i)))
  have hT_eq_len : #T = I.length := by
    have : I.length ≤ #T := (by simp : I.length = ∑ _i : Fin I.length, 1).trans_le
      ((Finset.sum_le_sum fun i _ ↦ hge1 i).trans_eq hsumT)
    omega
  have heq1 : ∀ i : Fin I.length, #(T ∩ U i) = 1 := fun i ↦ by
    by_contra hne
    have hlt_sum : ∑ _j : Fin I.length, 1 < ∑ j : Fin I.length, #(T ∩ U j) :=
      Finset.sum_lt_sum (fun j _ ↦ hge1 j)
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hge1 i) (Ne.symm hne)⟩
    rw [hsumT, hT_eq_len, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hlt_sum
    exact lt_irrefl _ hlt_sum
  have hall_inl : ∀ x ∈ T, ∃ u : SatClauseLit I, x = .inl u := by
    rintro (u | ⟨i, b⟩) hxT
    · exact ⟨u, rfl⟩
    · exfalso
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (heq1 i)
      have hwx : (.inr (i, b) : SatClauseLit I ⊕ (Fin I.length × Fin 2)) = w :=
        Finset.mem_singleton.mp (hw ▸ Finset.mem_inter.mpr ⟨hxT, (hmemU (.inr (i, b)) i).mpr rfl⟩)
      obtain ⟨y₀, hy₀⟩ := hhit i 0; obtain ⟨y₁, hy₁⟩ := hhit i 1
      have hy₀_eq : y₀ = w := Finset.mem_singleton.mp <| hw ▸ Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hy₀).1, hsub0 i (Finset.mem_inter.mp hy₀).2⟩
      have hy₁_eq : y₁ = w := Finset.mem_singleton.mp <| hw ▸ Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hy₁).1, hsub1 i (Finset.mem_inter.mp hy₁).2⟩
      have h0 := mem_augClauseClique.mp (hwx.trans hy₀_eq.symm ▸ (Finset.mem_inter.mp hy₀).2)
      have h1 := mem_augClauseClique.mp (hwx.trans hy₁_eq.symm ▸ (Finset.mem_inter.mp hy₁).2)
      rcases h0 with h0 | ⟨_, _, h0⟩
      · rcases h1 with h1 | ⟨_, _, h1⟩
        · exact absurd ((Prod.mk.inj (Sum.inr.inj h0)).2.symm.trans
            (Prod.mk.inj (Sum.inr.inj h1)).2) (by decide)
        · nomatch h1
      · nomatch h0
  let T₀ : Finset (SatClauseLit I) :=
    Finset.univ.filter fun u ↦ (.inl u : SatClauseLit I ⊕ (Fin I.length × Fin 2)) ∈ T
  have hmap_T₀ : T₀.map ⟨Sum.inl, Sum.inl_injective⟩ = T := by
    ext x; simp only [T₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, hu, heq⟩ ↦ heq ▸ hu, fun hx ↦ by
      obtain ⟨u, rfl⟩ := hall_inl x hx; exact ⟨u, hx, rfl⟩⟩
  have hcard_T₀ : #T₀ = I.length := by
    rw [← Finset.card_map ⟨Sum.inl, Sum.inl_injective⟩, hmap_T₀, hT_eq_len]
  have hind_T₀ : (satIndepGraph I).IsIndepSet (T₀ : Set (SatClauseLit I)) := fun _ hu _ hv huv h ↦
    hIndep (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2)
      (Sum.inl_injective.ne huv) h
  exact hunsat ((isSatisfiableCNF_iff_exists_isNIndepSet_satIndepGraph I).mpr
    ⟨T₀, ⟨hind_T₀, hcard_T₀⟩⟩)

end AugSatReductions

end Papers.arxiv_2203_13833
