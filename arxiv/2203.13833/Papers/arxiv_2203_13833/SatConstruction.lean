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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2203_13833.SatIndepGraph

/-!
# Explicit Unsatisfiable $m$-LIT $(2m-1)$-SAT Instances and $\omega = \chi$ Separation

Formalization of Propositions 13 and 15 and Figure 6 (lines 440–487 and 491–533) of Stijn Cambie,
John Haslegrave, and Ross J. Kang, *When removing an independent set is optimal for reducing the
chromatic number* (*European J. Combin.* **115** (2024), 103781, `arXiv:2203.13833v2`, source
`ivs5.tex`), building on `Papers.arxiv_2203_13833.SatIndepGraph` and proved under standard Lean
axioms:

1. **Recursive unsatisfiable $m$-LIT $(2m - 1)$-SAT construction (Proposition 13, lines 440–452)**:
   `Papers.arxiv_2203_13833.unsatPLitInstance` constructs for every $m \ge 2$
   (`r = Nat.clog 2 m`) an explicit unsatisfiable instance $\mathcal{I}_r$ of $m$-LIT $(2m - 1)$-SAT
   on $2^{r+1} - 1$ variables with $2^{r+1}$ clauses whose independence graph satisfies
   $\chi(G(\mathcal{I}_r)) = \omega(G(\mathcal{I}_r)) = 2m$
   (`Papers.arxiv_2203_13833.exists_unsat_isPLitQSat_chromaticNumber_eq`).
2. **Augmented SAT graph separation (Proposition 15, lines 527–533) & Figure 6 ($m = 2$)**:
   for $G = \widetilde{G}(\mathcal{I}_r)$, $\Delta(G) = 3m$, $\chi(G) = \omega(G) = 2m$, and
   $\mathrm{vs}_\chi(G) = \mathrm{vs}_\omega(G) = 2^{r+1} < \mathrm{ivs}_\omega(G) \le
   \mathrm{ivs}_\chi(G) < \infty$
   (`Papers.arxiv_2203_13833.exists_augSatIndepGraph_unsatPLitInstance`,
   `Papers.arxiv_2203_13833.exists_fin_graph_sat_construction`, and
   `Papers.arxiv_2203_13833.figureFour_augSatIndepGraph_spec`).

## Main declarations

- **Recursive SAT splitting**: `Papers.arxiv_2203_13833.litCastAdd`,
  `Papers.arxiv_2203_13833.satSplitClausePos`, `Papers.arxiv_2203_13833.satSplitClauseNeg`,
  `Papers.arxiv_2203_13833.satSplitStep`, `Papers.arxiv_2203_13833.unsatPLitSeq`,
  `Papers.arxiv_2203_13833.unsatPLitVarCount`, `Papers.arxiv_2203_13833.unsatPLitInstance`.
- **Unsatisfiable $m$-LIT $(2m - 1)$-SAT properties (Proposition 13)**:
  `Papers.arxiv_2203_13833.isPLitQSat_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.not_isSatisfiableCNF_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.cliqueNum_satIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.chromaticNumber_satIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.exists_unsat_isPLitQSat_chromaticNumber_eq`.
- **Augmented SAT graph separation (Proposition 15 & Figure 6)**:
  `Papers.arxiv_2203_13833.maxDegree_augSatIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.cliqueNum_augSatIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.chromaticNumber_augSatIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.cliqueVertexStability_augSatIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.chromaticVertexStability_augSatIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.cliqueVertexStability_lt_indepCliqueVertexStability_augSatIndepGraph`,
  `Papers.arxiv_2203_13833.exists_augSatIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.exists_fin_graph_sat_construction`,
  `Papers.arxiv_2203_13833.figureFour_augSatIndepGraph_spec`.

## Source correspondence

Corresponds to `ivs5.tex` (`arXiv:2203.13833v2`), Section 4:
- Proposition 13 (lines 440–452; $m = 4$ example and Figure 5, lines 453–487):
  `Papers.arxiv_2203_13833.unsatPLitInstance`,
  `Papers.arxiv_2203_13833.isPLitQSat_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.not_isSatisfiableCNF_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.chromaticNumber_satIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.cliqueNum_satIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.exists_unsat_isPLitQSat_chromaticNumber_eq`.
- Figure 6 (lines 492–526; named `figureFour_augSatIndepGraph_spec` from the v1 figure counter):
  `Papers.arxiv_2203_13833.figureFour_augSatIndepGraph_spec`.
- Proposition 15 (lines 527–533):
  `Papers.arxiv_2203_13833.maxDegree_augSatIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.chromaticNumber_augSatIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.cliqueNum_augSatIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.chromaticVertexStability_augSatIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.cliqueVertexStability_augSatIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.cliqueVertexStability_lt_indepCliqueVertexStability_augSatIndepGraph`,
  `Papers.arxiv_2203_13833.exists_augSatIndepGraph_unsatPLitInstance`,
  `Papers.arxiv_2203_13833.exists_fin_graph_sat_construction`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_13833

open BooleanFunction SimpleGraph
open scoped Finset

/-! ### 1. Inductive Clause-Splitting Step -/

section UnsatConstruction

/-- Embeds a Boolean literal on `n` variables into `Literal (n + k)` via `Fin.castAdd k`. -/
def litCastAdd {n : ℕ} (k : ℕ) (l : Literal n) : Literal (n + k) :=
  ⟨Fin.castAdd k l.var, l.polarity⟩

/-- Definitional unfolding of `litCastAdd`. -/
lemma litCastAdd_def {n : ℕ} (k : ℕ) (l : Literal n) :
    litCastAdd k l = ⟨Fin.castAdd k l.var, l.polarity⟩ := by rfl

private lemma castAdd_injective {n k : ℕ} : Function.Injective (litCastAdd (n := n) k) := by
  rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h
  exact Literal.ext
    (Fin.ext (by simpa [litCastAdd] using congrArg (fun x : Literal (n + k) ↦ x.var.1) h))
    (by simpa [litCastAdd] using congrArg Literal.polarity h)

private lemma castAdd_negate {n k : ℕ} (l : Literal n) :
    (litCastAdd k l).negate = litCastAdd k l.negate := rfl

/-- Positive split clause $x^+$ in the inductive clause-splitting step: $m$ copies of the fresh
positive literal on `Fin.natAdd n idx` followed by the first `d` literals of `J[idx]`. -/
def satSplitClausePos {n : ℕ} (m d : ℕ) (J : List (List (Literal n))) (idx : Fin J.length) :
    List (Literal (n + J.length)) :=
  List.replicate m ⟨Fin.natAdd n idx, true⟩ ++ (J[idx.1].take d).map (litCastAdd J.length)

/-- Definitional unfolding of `satSplitClausePos`. -/
lemma satSplitClausePos_def {n : ℕ} (m d : ℕ) (J : List (List (Literal n))) (idx : Fin J.length) :
    satSplitClausePos m d J idx =
      List.replicate m ⟨Fin.natAdd n idx, true⟩ ++ (J[idx.1].take d).map (litCastAdd J.length) := by
  rfl

/-- Negative split clause $x^-$ in the inductive clause-splitting step: $m$ copies of the fresh
negated literal on `Fin.natAdd n idx` followed by `J[idx].drop d`. -/
def satSplitClauseNeg {n : ℕ} (m d : ℕ) (J : List (List (Literal n))) (idx : Fin J.length) :
    List (Literal (n + J.length)) :=
  List.replicate m ⟨Fin.natAdd n idx, false⟩ ++ (J[idx.1].drop d).map (litCastAdd J.length)

/-- Definitional unfolding of `satSplitClauseNeg`. -/
lemma satSplitClauseNeg_def {n : ℕ} (m d : ℕ) (J : List (List (Literal n))) (idx : Fin J.length) :
    satSplitClauseNeg m d J idx =
      List.replicate m ⟨Fin.natAdd n idx, false⟩ ++
        (J[idx.1].drop d).map (litCastAdd J.length) := by
  rfl

/-- Single inductive clause-splitting step from $\mathcal{I}_{i-1}$ to $\mathcal{I}_i$, splitting
each clause `J[idx]` into `satSplitClausePos` and `satSplitClauseNeg` on `Fin.natAdd n idx`. -/
def satSplitStep {n : ℕ} (m d : ℕ) (J : List (List (Literal n))) :
    List (List (Literal (n + J.length))) :=
  List.ofFn fun k : Fin (2 * J.length) ↦
    if k.1 % 2 = 0 then satSplitClausePos m d J ⟨k.1 / 2, by omega⟩
    else satSplitClauseNeg m d J ⟨k.1 / 2, by omega⟩

/-- Definitional unfolding of `satSplitStep`. -/
lemma satSplitStep_def {n : ℕ} (m d : ℕ) (J : List (List (Literal n))) :
    satSplitStep m d J = List.ofFn fun k : Fin (2 * J.length) ↦
      if k.1 % 2 = 0 then satSplitClausePos m d J ⟨k.1 / 2, by omega⟩
      else satSplitClauseNeg m d J ⟨k.1 / 2, by omega⟩ := by rfl

@[simp]
lemma length_satSplitStep {n : ℕ} (m d : ℕ) (J : List (List (Literal n))) :
    (satSplitStep m d J).length = 2 * J.length := List.length_ofFn

private lemma forall_length_satSplitStep {n m d : ℕ} {J : List (List (Literal n))}
    (hJlen : ∀ c ∈ J, c.length = 2 * d) :
    ∀ c ∈ satSplitStep m d J, c.length = m + d := by
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  have hk' : k < 2 * J.length := hk.trans_eq (length_satSplitStep m d J)
  have hc' := hJlen J[k / 2] (List.getElem_mem (by omega))
  simp only [satSplitStep, List.getElem_ofFn]
  split_ifs <;> { simp [satSplitClausePos, satSplitClauseNeg, hc']; omega }

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (L : ℕ) (f : Fin (2 * L) → M) :
    (∑ k : Fin (2 * L), f k) =
      ∑ idx : Fin L, (f ⟨2 * idx.1, by omega⟩ + f ⟨2 * idx.1 + 1, by omega⟩) := by
  induction L with
  | zero => simp
  | succ L ih =>
    let g : Fin ((2 * L + 1) + 1) → M := fun x ↦ f ⟨x.1, by omega⟩
    have hfg : (∑ k : Fin (2 * (L + 1)), f k) = ∑ x : Fin ((2 * L + 1) + 1), g x :=
      Fintype.sum_equiv (finCongr (by omega)) f g (fun _ ↦ rfl)
    rw [hfg, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hprev : (∑ x : Fin (2 * L), g x.castSucc.castSucc) =
        ∑ idx : Fin L, (f ⟨2 * idx.1, by omega⟩ + f ⟨2 * idx.1 + 1, by omega⟩) :=
      ih (fun k ↦ f ⟨k.1, by omega⟩)
    rw [hprev, add_assoc]
    rfl

private lemma count_map_castAdd_natAdd {n k : ℕ} (xs : List (Literal n)) (idx : Fin k)
    (b : Bool) : (xs.map (litCastAdd k)).count ⟨Fin.natAdd n idx, b⟩ = 0 :=
  List.count_eq_zero.mpr fun hmem ↦ by
    obtain ⟨l, _, hl⟩ := List.mem_map.mp hmem
    have hv : l.var.1 = n + idx.1 := by
      simpa [litCastAdd] using congrArg (fun x : Literal (n + k) ↦ x.var.1) hl
    omega

private lemma count_map_castAdd {n k : ℕ} (xs : List (Literal n)) (l : Literal n) :
    (xs.map (litCastAdd k)).count (litCastAdd k l) = xs.count l := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    by_cases hy : y = l
    · subst hy; simp [ih]
    · rw [List.map_cons, List.count_cons_of_ne (fun h ↦ hy (castAdd_injective h)),
        List.count_cons_of_ne hy, ih]

private lemma literalOccurrences_satSplitStep_le {n m d : ℕ} {J : List (List (Literal n))}
    (hocc : ∀ l : Literal n, literalOccurrences l J ≤ m) :
    ∀ l : Literal (n + J.length), literalOccurrences l (satSplitStep m d J) ≤ m := by
  intro ⟨x, p⟩
  rw [← sum_univ_clause_counts_eq_literalOccurrences]
  let f : Fin (2 * J.length) → ℕ := fun k ↦ (satSplitStep m d J)[k.1].count ⟨x, p⟩
  have hsum_eq : (∑ k : Fin (satSplitStep m d J).length,
      (satSplitStep m d J)[k.1].count ⟨x, p⟩) = ∑ k : Fin (2 * J.length), f k :=
    Fintype.sum_equiv (finCongr (length_satSplitStep m d J)) _ f (fun _ ↦ rfl)
  rw [hsum_eq, sum_fin_two_mul]
  have hpair : ∀ idx : Fin J.length, f ⟨2 * idx.1, by omega⟩ + f ⟨2 * idx.1 + 1, by omega⟩ =
      (satSplitClausePos m d J idx).count ⟨x, p⟩ +
        (satSplitClauseNeg m d J idx).count ⟨x, p⟩ := fun idx ↦ by
    have hf0 : f ⟨2 * idx.1, by omega⟩ = (satSplitClausePos m d J idx).count ⟨x, p⟩ := by
      simp only [f, satSplitStep, List.getElem_ofFn, show (2 * idx.1) % 2 = 0 by omega, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    have hf1 : f ⟨2 * idx.1 + 1, by omega⟩ = (satSplitClauseNeg m d J idx).count ⟨x, p⟩ := by
      simp only [f, satSplitStep, List.getElem_ofFn, show (2 * idx.1 + 1) % 2 ≠ 0 by omega,
        ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    rw [hf0, hf1]
  simp_rw [hpair]
  by_cases hlt : x.1 < n
  · let v : Fin n := ⟨x.1, hlt⟩
    rw [show (⟨x, p⟩ : Literal (n + J.length)) = litCastAdd J.length (⟨v, p⟩ : Literal n) from
      Literal.ext (Fin.ext rfl) rfl]
    have hold : ∀ idx : Fin J.length,
        (satSplitClausePos m d J idx).count (litCastAdd J.length (⟨v, p⟩ : Literal n)) +
          (satSplitClauseNeg m d J idx).count (litCastAdd J.length (⟨v, p⟩ : Literal n)) =
            J[idx.1].count ⟨v, p⟩ := fun idx ↦ by
      have hrc : ∀ b, (List.replicate m (⟨Fin.natAdd n idx, b⟩ : Literal _)).count
          (litCastAdd J.length (⟨v, p⟩ : Literal n)) = 0 := fun b ↦
        List.count_eq_zero.mpr fun hm' ↦ by
          have hv := congrArg (fun z : Literal _ ↦ z.var.1) (List.eq_of_mem_replicate hm')
          simp [litCastAdd] at hv; omega
      rw [satSplitClausePos, satSplitClauseNeg, List.count_append, List.count_append, hrc true,
        hrc false, zero_add, zero_add, ← List.count_append, ← List.map_append,
        List.take_append_drop, count_map_castAdd]
    simp_rw [hold, sum_univ_clause_counts_eq_literalOccurrences]
    exact hocc ⟨v, p⟩
  · push Not at hlt
    let idx₀ : Fin J.length := ⟨x.1 - n, by omega⟩
    rw [show x = Fin.natAdd n idx₀ from Fin.ext (by simp [idx₀]; omega)]
    have hfresh : ∀ idx : Fin J.length,
        (satSplitClausePos m d J idx).count ⟨Fin.natAdd n idx₀, p⟩ +
          (satSplitClauseNeg m d J idx).count ⟨Fin.natAdd n idx₀, p⟩ =
            if idx = idx₀ then m else 0 := fun idx ↦ by
      rw [satSplitClausePos, satSplitClauseNeg, List.count_append, List.count_append,
        count_map_castAdd_natAdd, count_map_castAdd_natAdd, add_zero, add_zero]
      by_cases hidx : idx = idx₀
      · subst hidx; cases p <;> simp [List.count_replicate]
      · have hrc : ∀ b, (List.replicate m (⟨Fin.natAdd n idx, b⟩ : Literal _)).count
            ⟨Fin.natAdd n idx₀, p⟩ = 0 := fun b ↦
          List.count_eq_zero.mpr fun hm' ↦ hidx <| Fin.natAdd_injective J.length n <|
            (congrArg Literal.var (List.eq_of_mem_replicate hm')).symm
        simp [hidx, hrc true, hrc false]
    simp_rw [hfresh]; simp

private lemma not_isSatisfiableCNF_satSplitStep {n m d : ℕ} {J : List (List (Literal n))}
    (hunsat : ¬ IsSatisfiableCNF J) : ¬ IsSatisfiableCNF (satSplitStep m d J) := by
  rw [isSatisfiableCNF_iff] at hunsat ⊢
  rintro ⟨σ, hσ⟩
  rw [satFormulaEval_eq_true_iff] at hσ
  refine hunsat ⟨fun v ↦ σ (Fin.castAdd J.length v),
    (satFormulaEval_eq_true_iff _ J).mpr fun c hc ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  let idx : Fin J.length := ⟨k, hk⟩
  have hpos_mem : satSplitClausePos m d J idx ∈ satSplitStep m d J := by
    have heq : (satSplitStep m d J)[2 * k]'(by simp; omega) = satSplitClausePos m d J idx := by
      simp only [satSplitStep, List.getElem_ofFn, show (2 * k) % 2 = 0 by omega, ↓reduceIte]
      congr 1; exact Fin.ext (by dsimp [idx]; omega)
    exact heq ▸ List.getElem_mem (by simp; omega)
  have hneg_mem : satSplitClauseNeg m d J idx ∈ satSplitStep m d J := by
    have heq : (satSplitStep m d J)[2 * k + 1]'(by simp; omega) = satSplitClauseNeg m d J idx := by
      simp only [satSplitStep, List.getElem_ofFn, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte]
      congr 1; exact Fin.ext (by dsimp [idx]; omega)
    exact heq ▸ List.getElem_mem (by simp; omega)
  have hpos := hσ _ hpos_mem
  have hneg := hσ _ hneg_mem
  simp only [satSplitClausePos, satSplitClauseNeg, satClauseEval_append, Bool.or_eq_true]
    at hpos hneg
  cases hval : σ (Fin.natAdd n idx)
  · rcases hpos with hrep | htake
    · obtain ⟨l, hl, hleval⟩ := (satClauseEval_eq_true_iff _ _).mp hrep
      rw [List.eq_of_mem_replicate hl] at hleval; simp [hval] at hleval
    · obtain ⟨l', hl', hleval⟩ := (satClauseEval_eq_true_iff _ _).mp htake
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      exact (satClauseEval_eq_true_iff _ _).mpr ⟨l, List.mem_of_mem_take hl, hleval⟩
  · rcases hneg with hrep | hdrop
    · obtain ⟨l, hl, hleval⟩ := (satClauseEval_eq_true_iff _ _).mp hrep
      rw [List.eq_of_mem_replicate hl] at hleval; simp [hval] at hleval
    · obtain ⟨l', hl', hleval⟩ := (satClauseEval_eq_true_iff _ _).mp hdrop
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      exact (satClauseEval_eq_true_iff _ _).mpr ⟨l, List.mem_of_mem_drop hl, hleval⟩

end UnsatConstruction

/-! ### 2. Coloring Extension and $(2m)$-Clique Preservation on $G(\mathcal{I}_t)$ -/

section UnsatGraphProperties

private lemma lit_satSplitStep_fresh {n m d : ℕ} {J : List (List (Literal n))}
    (u : SatClauseLit (satSplitStep m d J)) (hu : u.2.1 < m) :
    (satSplitStep m d J)[u.1.1][u.2.1] =
      ⟨Fin.natAdd n ⟨u.1.1 / 2, by have h := u.1.2.trans_eq (length_satSplitStep m d J); omega⟩,
        u.1.1 % 2 == 0⟩ := by
  by_cases hmod : u.1.1 % 2 = 0
  · simp only [satSplitStep, List.getElem_ofFn, hmod, ↓reduceIte, beq_self_eq_true,
      satSplitClausePos]
    rw [List.getElem_append_left (by simpa using hu), List.getElem_replicate]
  · have hmod1 : (u.1.1 % 2 == 0) = false := beq_eq_false_iff_ne.mpr hmod
    simp only [satSplitStep, List.getElem_ofFn, hmod, ↓reduceIte, hmod1, satSplitClauseNeg]
    rw [List.getElem_append_left (by simpa using hu), List.getElem_replicate]

private def toOldClauseLit {n m d : ℕ} {J : List (List (Literal n))}
    (hJlen : ∀ c ∈ J, c.length = 2 * d) (u : SatClauseLit (satSplitStep m d J))
    (hu : m ≤ u.2.1) : SatClauseLit J :=
  let hk : u.1.1 / 2 < J.length := by
    have h := u.1.2.trans_eq (length_satSplitStep m d J); omega
  ⟨⟨u.1.1 / 2, hk⟩,
    ⟨if u.1.1 % 2 = 0 then u.2.1 - m else d + (u.2.1 - m), by
      have hj : u.2.1 < m + d :=
        u.2.2.trans_eq (forall_length_satSplitStep hJlen _ (List.getElem_mem u.1.2))
      have hJ : J[u.1.1 / 2].length = 2 * d := hJlen J[u.1.1 / 2] (List.getElem_mem hk)
      change (if u.1.1 % 2 = 0 then u.2.1 - m else d + (u.2.1 - m)) < J[u.1.1 / 2].length
      split_ifs <;> omega⟩⟩

private lemma lit_satSplitStep_old {n m d : ℕ} {J : List (List (Literal n))}
    (hJlen : ∀ c ∈ J, c.length = 2 * d)
    (u : SatClauseLit (satSplitStep m d J)) (hu : m ≤ u.2.1) :
    (satSplitStep m d J)[u.1.1][u.2.1] =
      litCastAdd J.length
        (J[(toOldClauseLit hJlen u hu).1.1][(toOldClauseLit hJlen u hu).2.1]) := by
  have hk : u.1.1 / 2 < J.length := (toOldClauseLit hJlen u hu).1.2
  have hj : u.2.1 < m + d :=
    u.2.2.trans_eq (forall_length_satSplitStep hJlen _ (List.getElem_mem u.1.2))
  have hJ := hJlen J[u.1.1 / 2] (List.getElem_mem hk)
  by_cases hmod : u.1.1 % 2 = 0
  · simp only [satSplitStep, List.getElem_ofFn, hmod, ↓reduceIte, satSplitClausePos, toOldClauseLit]
    rw [List.getElem_append_right (by simpa using hu)]
    simp [List.length_replicate, List.getElem_map, List.getElem_take]
  · simp only [satSplitStep, List.getElem_ofFn, hmod, ↓reduceIte, satSplitClauseNeg, toOldClauseLit]
    rw [List.getElem_append_right (by simpa using hu)]
    simp [List.length_replicate, List.getElem_map, List.getElem_drop]

private lemma exists_freshColor_ext {m d : ℕ} (hd : d ≤ m)
    (c₁ c₂ : Fin d ↪ Fin (2 * m)) (hdisj : ∀ t₁ t₂, c₁ t₁ ≠ c₂ t₂) :
    ∃ fc : Bool → Fin m → Fin (2 * m),
      Function.Injective (fun p : Bool × Fin m ↦ fc p.1 p.2) ∧
        (∀ j t, fc true j ≠ c₁ t) ∧ (∀ j t, fc false j ≠ c₂ t) := by
  classical
  let used : Finset (Fin (2 * m)) := Finset.univ.map c₁ ∪ Finset.univ.map c₂
  have hdisj_u : Disjoint (Finset.univ.map c₁) (Finset.univ.map c₂) := by
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨t₂, _, heq⟩ := Finset.mem_map.mp hx₂
    exact hdisj t₁ t₂ heq.symm
  have hcard_rem : #(Finset.univ \ used) = 2 * (m - d) := by
    have hcu : #used = 2 * d := by
      rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fin]; omega
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcu]; omega
  let remIso : Fin (2 * (m - d)) ≃ ↥(Finset.univ \ used) :=
    (finCongr hcard_rem.symm).trans (Finset.equivFin _).symm
  let rem : Fin (2 * (m - d)) → Fin (2 * m) := fun s ↦ (remIso s).1
  have hrem_not : ∀ s, rem s ∉ used := fun s ↦ (Finset.mem_sdiff.mp (remIso s).2).2
  have hrem_inj : Function.Injective rem := fun _ _ h ↦ remIso.injective (Subtype.ext h)
  have hc₁_mem : ∀ t, c₁ t ∈ used := fun t ↦
    Finset.mem_union_left _ (Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩)
  have hc₂_mem : ∀ t, c₂ t ∈ used := fun t ↦
    Finset.mem_union_right _ (Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩)
  let fc : Bool → Fin m → Fin (2 * m) := fun isEven j ↦
    match isEven with
    | true => if h : j.1 < d then c₂ ⟨j.1, h⟩ else rem ⟨j.1 - d, by omega⟩
    | false => if h : j.1 < d then c₁ ⟨j.1, h⟩ else rem ⟨(m - d) + (j.1 - d), by omega⟩
  refine ⟨fc, ?_, fun j t ↦ ?_, fun j t ↦ ?_⟩
  · rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ heq
    have hj₁ := j₁.2; have hj₂ := j₂.2
    cases b₁ <;> cases b₂ <;> dsimp only [fc] at heq <;> split_ifs at heq with hd₁ hd₂ hd₂
    · have hv := congrArg (fun x : Fin d ↦ x.1) (c₁.injective heq); dsimp at hv
      exact Prod.ext rfl (Fin.ext hv)
    · exact (hrem_not _ (heq.symm ▸ hc₁_mem _)).elim
    · exact (hrem_not _ (heq ▸ hc₁_mem _)).elim
    · have hs := congrArg (fun x : Fin (2 * (m - d)) ↦ x.1) (hrem_inj heq); dsimp at hs
      exact Prod.ext rfl (Fin.ext (by dsimp; omega))
    · exact (hdisj _ _ heq).elim
    · exact (hrem_not _ (heq.symm ▸ hc₁_mem _)).elim
    · exact (hrem_not _ (heq ▸ hc₂_mem _)).elim
    · have hs := congrArg (fun x : Fin (2 * (m - d)) ↦ x.1) (hrem_inj heq); dsimp at hs; omega
    · exact (hdisj _ _ heq.symm).elim
    · exact (hrem_not _ (heq.symm ▸ hc₂_mem _)).elim
    · exact (hrem_not _ (heq ▸ hc₁_mem _)).elim
    · have hs := congrArg (fun x : Fin (2 * (m - d)) ↦ x.1) (hrem_inj heq); dsimp at hs; omega
    · have hv := congrArg (fun x : Fin d ↦ x.1) (c₂.injective heq); dsimp at hv
      exact Prod.ext rfl (Fin.ext hv)
    · exact (hrem_not _ (heq.symm ▸ hc₂_mem _)).elim
    · exact (hrem_not _ (heq ▸ hc₂_mem _)).elim
    · have hs := congrArg (fun x : Fin (2 * (m - d)) ↦ x.1) (hrem_inj heq); dsimp at hs
      exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  · dsimp only [fc]; split_ifs with h
    · exact (hdisj t ⟨j.1, h⟩).symm
    · exact fun heq ↦ hrem_not _ (heq ▸ hc₁_mem t)
  · dsimp only [fc]; split_ifs with h
    · exact hdisj ⟨j.1, h⟩ t
    · exact fun heq ↦ hrem_not _ (heq ▸ hc₂_mem t)

private lemma colorable_satIndepGraph_satSplitStep {n m d : ℕ} {J : List (List (Literal n))}
    (hd : d ≤ m) (hJlen : ∀ c ∈ J, c.length = 2 * d)
    (hcol : (satIndepGraph J).Colorable (2 * m)) :
    (satIndepGraph (satSplitStep m d J)).Colorable (2 * m) := by
  classical
  obtain ⟨C₀⟩ := hcol
  let v₁ : (idx : Fin J.length) → Fin d → SatClauseLit J := fun idx t ↦
    ⟨idx, ⟨t.1, by have := hJlen J[idx.1] (List.getElem_mem _); omega⟩⟩
  let v₂ : (idx : Fin J.length) → Fin d → SatClauseLit J := fun idx t ↦
    ⟨idx, ⟨d + t.1, by have := hJlen J[idx.1] (List.getElem_mem _); omega⟩⟩
  let c₁ : (idx : Fin J.length) → Fin d ↪ Fin (2 * m) := fun idx ↦
    ⟨fun t ↦ C₀ (v₁ idx t), fun t₁ t₂ heq ↦ by
      by_contra hne
      have hv_ne : v₁ idx t₁ ≠ v₁ idx t₂ := fun h ↦
        hne (Fin.ext (congrArg (fun w : SatClauseLit J ↦ w.2.1) h))
      exact C₀.valid (v := v₁ idx t₁) (w := v₁ idx t₂)
        (satIndepGraph_adj.mpr ⟨hv_ne, Or.inl rfl⟩) heq⟩
  let c₂ : (idx : Fin J.length) → Fin d ↪ Fin (2 * m) := fun idx ↦
    ⟨fun t ↦ C₀ (v₂ idx t), fun t₁ t₂ heq ↦ by
      by_contra hne
      have hv_ne : v₂ idx t₁ ≠ v₂ idx t₂ := fun h ↦ by
        have hval := congrArg (fun w : SatClauseLit J ↦ w.2.1) h
        dsimp [v₂] at hval; exact hne (Fin.ext (by omega))
      exact C₀.valid (v := v₂ idx t₁) (w := v₂ idx t₂)
        (satIndepGraph_adj.mpr ⟨hv_ne, Or.inl rfl⟩) heq⟩
  have hc₁_ne_c₂ : ∀ idx t₁ t₂, c₁ idx t₁ ≠ c₂ idx t₂ := fun idx t₁ t₂ heq ↦ by
    have hv_ne : v₁ idx t₁ ≠ v₂ idx t₂ := fun h ↦ by
      have hval := congrArg (fun w : SatClauseLit J ↦ w.2.1) h
      dsimp [v₁, v₂] at hval; omega
    exact C₀.valid (v := v₁ idx t₁) (w := v₂ idx t₂)
      (satIndepGraph_adj.mpr ⟨hv_ne, Or.inl rfl⟩) heq
  choose freshColor hfresh_inj hfresh_ne_c₁ hfresh_ne_c₂ using
    fun idx ↦ exists_freshColor_ext hd (c₁ idx) (c₂ idx) (hc₁_ne_c₂ idx)
  let idxOf : SatClauseLit (satSplitStep m d J) → Fin J.length := fun u ↦
    ⟨u.1.1 / 2, by have h := u.1.2.trans_eq (length_satSplitStep m d J); omega⟩
  have hu_len : ∀ u : SatClauseLit (satSplitStep m d J), u.2.1 < m + d := fun u ↦
    u.2.2.trans_eq (forall_length_satSplitStep hJlen _ (List.getElem_mem u.1.2))
  let colorFun : SatClauseLit (satSplitStep m d J) → Fin (2 * m) := fun u ↦
    if hm_le : m ≤ u.2.1 then C₀ (toOldClauseLit hJlen u hm_le)
    else freshColor (idxOf u) (u.1.1 % 2 == 0) ⟨u.2.1, not_le.mp hm_le⟩
  have hcol_old_even : ∀ (u : SatClauseLit (satSplitStep m d J)) (hu : m ≤ u.2.1),
      u.1.1 % 2 = 0 → C₀ (toOldClauseLit hJlen u hu) =
        c₁ (idxOf u) ⟨u.2.1 - m, by have := hu_len u; omega⟩ := fun u hu hmod ↦ by
    change C₀ (toOldClauseLit hJlen u hu) = C₀ (v₁ (idxOf u) _)
    exact congrArg C₀ (Sigma.ext rfl (heq_of_eq (Fin.ext (by
      dsimp only [toOldClauseLit, v₁]; simp only [hmod, ↓reduceIte]))))
  have hcol_old_odd : ∀ (u : SatClauseLit (satSplitStep m d J)) (hu : m ≤ u.2.1),
      u.1.1 % 2 ≠ 0 → C₀ (toOldClauseLit hJlen u hu) =
        c₂ (idxOf u) ⟨u.2.1 - m, by have := hu_len u; omega⟩ := fun u hu hmod ↦ by
    change C₀ (toOldClauseLit hJlen u hu) = C₀ (v₂ (idxOf u) _)
    exact congrArg C₀ (Sigma.ext rfl (heq_of_eq (Fin.ext (by
      dsimp only [toOldClauseLit, v₂]; simp only [hmod, ↓reduceIte]))))
  have hfresh_old_neq : ∀ {u v : SatClauseLit (satSplitStep m d J)},
      ¬ m ≤ u.2.1 → m ≤ v.2.1 →
      (satIndepGraph (satSplitStep m d J)).Adj u v → colorFun u ≠ colorFun v := by
    intro u v hu hv hadj
    rw [satIndepGraph_adj] at hadj
    rcases hadj.2 with hsame | hneg
    · have hu1 : u.1.1 = v.1.1 := congrArg Fin.val hsame
      have hidx : idxOf u = idxOf v := Fin.ext (by simp [idxOf, hu1])
      by_cases hmod : v.1.1 % 2 = 0
      · simp only [colorFun, hu, hv, ↓reduceDIte, hidx, beq_iff_eq.mpr (hu1 ▸ hmod),
          hcol_old_even v hv hmod]
        exact hfresh_ne_c₁ (idxOf v) _ _
      · simp only [colorFun, hu, hv, ↓reduceDIte, hidx, beq_eq_false_iff_ne.mpr (hu1 ▸ hmod),
          hcol_old_odd v hv hmod]
        exact hfresh_ne_c₂ (idxOf v) _ _
    · exfalso
      rw [lit_satSplitStep_fresh u (not_le.mp hu), lit_satSplitStep_old hJlen v hv,
        castAdd_negate] at hneg
      have hvar := congrArg (fun x : Literal (n + J.length) ↦ x.var.1) hneg
      simp [litCastAdd] at hvar; omega
  refine ⟨Coloring.mk colorFun fun {u v} hadj ↦ ?_⟩
  by_cases hu : m ≤ u.2.1
  · by_cases hv : m ≤ v.2.1
    · simp only [colorFun, hu, hv, ↓reduceDIte]
      have hne_old : toOldClauseLit hJlen u hu ≠ toOldClauseLit hJlen v hv := fun heq ↦ by
        have hdiv : u.1.1 / 2 = v.1.1 / 2 := congrArg (fun z : SatClauseLit J ↦ z.1.1) heq
        have h2 := congrArg (fun z : SatClauseLit J ↦ z.2.1) heq
        dsimp only [toOldClauseLit] at h2
        have hju := hu_len u; have hjv := hu_len v
        have uk_eq : u.1.1 = v.1.1 ∧ u.2.1 = v.2.1 := by
          by_cases hmu : u.1.1 % 2 = 0 <;> by_cases hmv : v.1.1 % 2 = 0 <;>
            simp only [hmu, hmv, ↓reduceIte] at h2 <;> omega
        rcases u with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases v with ⟨⟨_, _⟩, ⟨_, _⟩⟩
        dsimp at uk_eq; rcases uk_eq with ⟨rfl, rfl⟩; exact (satIndepGraph_adj.mp hadj).1 rfl
      refine C₀.valid <| satIndepGraph_adj.mpr ⟨hne_old, (satIndepGraph_adj.mp hadj).2.imp
        (fun hsame ↦ Fin.ext (by simp [toOldClauseLit, congrArg Fin.val hsame])) fun hneg ↦ ?_⟩
      rw [lit_satSplitStep_old hJlen u hu, lit_satSplitStep_old hJlen v hv,
        castAdd_negate] at hneg
      exact castAdd_injective hneg
    · exact fun heq ↦ hfresh_old_neq hv hu hadj.symm heq.symm
  · by_cases hv : m ≤ v.2.1
    · exact hfresh_old_neq hu hv hadj
    · have hdiv_eq : u.1.1 / 2 = v.1.1 / 2 := by
        rcases (satIndepGraph_adj.mp hadj).2 with hsame | hneg
        · exact congrArg (fun x : Fin _ ↦ x.1 / 2) hsame
        · rw [lit_satSplitStep_fresh u (not_le.mp hu), lit_satSplitStep_fresh v (not_le.mp hv)]
            at hneg
          exact congrArg Fin.val (Fin.natAdd_injective J.length n (congrArg Literal.var hneg))
      intro heq
      simp only [colorFun, hu, hv, ↓reduceDIte, show idxOf u = idxOf v from Fin.ext hdiv_eq] at heq
      have hp : (u.1.1 % 2 == 0, (⟨u.2.1, not_le.mp hu⟩ : Fin m)) =
          (v.1.1 % 2 == 0, (⟨v.2.1, not_le.mp hv⟩ : Fin m)) := hfresh_inj (idxOf v) heq
      have hbe := congrArg Prod.fst hp
      have uj_eq : u.2.1 = v.2.1 := congrArg (fun p : Bool × Fin m ↦ p.2.1) hp
      have uk_eq : u.1.1 = v.1.1 := by
        by_cases hmu : u.1.1 % 2 = 0 <;> by_cases hmv : v.1.1 % 2 = 0 <;>
          simp [hmu, hmv] at hbe <;> omega
      rcases u with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases v with ⟨⟨_, _⟩, ⟨_, _⟩⟩
      dsimp at uk_eq uj_eq; subst uk_eq uj_eq; exact (satIndepGraph_adj.mp hadj).1 rfl

private lemma exists_two_mul_clique_and_deg_satSplitStep {n m d : ℕ}
    {J : List (List (Literal n))} (hm : 1 ≤ m) (hJpos : 0 < J.length)
    (hJlen : ∀ c ∈ J, c.length = 2 * d) :
    (∃ K : Finset (SatClauseLit (satSplitStep m d J)),
      (satIndepGraph (satSplitStep m d J)).IsNClique (2 * m) K) ∧
      ∃ u₀ : SatClauseLit (satSplitStep m d J),
        2 * m + d - 1 ≤ (satIndepGraph (satSplitStep m d J)).degree u₀ := by
  let J' := satSplitStep m d J
  let k₀ : Fin J'.length := ⟨0, by simp [J']; omega⟩
  let k₁ : Fin J'.length := ⟨1, by simp [J']; omega⟩
  have hlen0 := forall_length_satSplitStep hJlen _ (List.getElem_mem k₀.2)
  have hlen1 := forall_length_satSplitStep hJlen _ (List.getElem_mem k₁.2)
  let emb₀ : Fin m ↪ SatClauseLit J' :=
    ⟨fun s ↦ ⟨k₀, ⟨s.1, by omega⟩⟩, fun _ _ h ↦ Fin.ext (congrArg (fun w ↦ w.2.1) h)⟩
  let emb₁ : Fin m ↪ SatClauseLit J' :=
    ⟨fun s ↦ ⟨k₁, ⟨s.1, by omega⟩⟩, fun _ _ h ↦ Fin.ext (congrArg (fun w ↦ w.2.1) h)⟩
  let K : Finset (SatClauseLit J') := Finset.univ.map emb₀ ∪ Finset.univ.map emb₁
  have hdisjK : Disjoint (Finset.univ.map emb₀) (Finset.univ.map emb₁) :=
    Finset.disjoint_left.mpr fun u hu₀ hu₁ ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hu₀
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hu₁
      have hk_eq : (1 : ℕ) = 0 := congrArg (fun w : SatClauseLit J' ↦ w.1.1) heq
      omega
  have hKcard : #K = 2 * m := by
    rw [Finset.card_union_of_disjoint hdisjK, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]; omega
  have hKcl : (satIndepGraph J').IsClique (K : Set (SatClauseLit J')) :=
    fun u hu v hv huv ↦ satIndepGraph_adj.mpr <| by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with hu₀ | hu₁ <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hv₀ | hv₁
      · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hu₀; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hv₀
        exact ⟨huv, Or.inl rfl⟩
      · obtain ⟨s₀, _, rfl⟩ := Finset.mem_map.mp hu₀; obtain ⟨s₁, _, rfl⟩ := Finset.mem_map.mp hv₁
        refine ⟨huv, Or.inr ?_⟩
        rw [lit_satSplitStep_fresh (emb₀ s₀) s₀.2, lit_satSplitStep_fresh (emb₁ s₁) s₁.2]
        have he0 : (emb₀ s₀).1.1 = 0 := rfl; have he1 : (emb₁ s₁).1.1 = 1 := rfl
        exact Literal.ext (Fin.ext (by simp [he0, he1])) (by simp [he0, he1])
      · obtain ⟨s₀, _, rfl⟩ := Finset.mem_map.mp hu₁; obtain ⟨s₁, _, rfl⟩ := Finset.mem_map.mp hv₀
        refine ⟨huv, Or.inr ?_⟩
        rw [lit_satSplitStep_fresh (emb₁ s₀) s₀.2, lit_satSplitStep_fresh (emb₀ s₁) s₁.2]
        have he0 : (emb₀ s₁).1.1 = 0 := rfl; have he1 : (emb₁ s₀).1.1 = 1 := rfl
        exact Literal.ext (Fin.ext (by simp [he0, he1])) (by simp [he0, he1])
      · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hu₁; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hv₁
        exact ⟨huv, Or.inl rfl⟩
  let u₀ : SatClauseLit J' := emb₀ ⟨0, hm⟩
  let N₀ := (satClauseFiber J' k₀).erase u₀
  let N₁ := Finset.univ.map emb₁
  have hdisjN : Disjoint N₀ N₁ := Finset.disjoint_left.mpr fun w hw₀ hw₁ ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hw₁
    exact absurd (congrArg Fin.val (mem_satClauseFiber.mp (Finset.mem_of_mem_erase hw₀)))
      (by simp [emb₁, k₀, k₁])
  have hsubN : N₀ ∪ N₁ ⊆ (satIndepGraph J').neighborFinset u₀ := fun w hw ↦
    (mem_neighborFinset _ _ _).mpr <| (Finset.mem_union.mp hw).elim
      (fun hw₀ ↦ satIndepGraph_adj.mpr ⟨(Finset.ne_of_mem_erase hw₀).symm,
        Or.inl (mem_satClauseFiber.mp (Finset.mem_of_mem_erase hw₀)).symm⟩)
      (fun hw₁ ↦ hKcl
        (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩))
        (Finset.mem_union_right _ hw₁) fun heq ↦ Finset.disjoint_left.mp hdisjK
          (Finset.mem_map.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩) (heq ▸ hw₁))
  refine ⟨⟨K, ⟨hKcl, hKcard⟩⟩, u₀, ?_⟩
  rw [← card_neighborFinset_eq_degree]
  have hu₀_mem : u₀ ∈ satClauseFiber J' k₀ := mem_satClauseFiber.mpr rfl
  refine (le_of_eq ?_).trans (Finset.card_le_card hsubN)
  rw [Finset.card_union_of_disjoint hdisjN, Finset.card_erase_of_mem hu₀_mem,
    card_satClauseFiber, hlen0, Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega

end UnsatGraphProperties

/-! ### 3. Explicit Recursive Sequence $\mathcal{I}_0, \dots, \mathcal{I}_r$ -/

/-- Recursive sequence $\mathcal{I}_0, \dots, \mathcal{I}_t$ of unsatisfiable CNF formulas,
returning at step `t` both the variable count and the multiset-clause formula on that many
variables. -/
def unsatPLitSeq (m r : ℕ) : ℕ → Σ n : ℕ, List (List (Literal n))
  | 0 =>
      ⟨1, [List.replicate (2 * m - 2 ^ r) ⟨0, true⟩,
           List.replicate (2 * m - 2 ^ r) ⟨0, false⟩]⟩
  | t + 1 =>
      let prev := unsatPLitSeq m r t
      ⟨prev.1 + prev.2.length, satSplitStep m (m - 2 ^ (r - (t + 1))) prev.2⟩

/-- Number of Boolean variables `2 ^ (Nat.clog 2 m + 1) - 1` used by `unsatPLitInstance m`. -/
def unsatPLitVarCount (m : ℕ) : ℕ := (unsatPLitSeq m (Nat.clog 2 m) (Nat.clog 2 m)).1

/-- Definitional unfolding of `unsatPLitVarCount`. -/
lemma unsatPLitVarCount_def (m : ℕ) :
    unsatPLitVarCount m = (unsatPLitSeq m (Nat.clog 2 m) (Nat.clog 2 m)).1 := by rfl

/-- Explicit unsatisfiable $m$-LIT $(2m-1)$-SAT instance $\mathcal{I}_r$ (`r = Nat.clog 2 m`) on
`unsatPLitVarCount m` variables for $m \ge 2$. -/
def unsatPLitInstance (m : ℕ) : List (List (Literal (unsatPLitVarCount m))) :=
  (unsatPLitSeq m (Nat.clog 2 m) (Nat.clog 2 m)).2

/-- Definitional unfolding of `unsatPLitInstance`. -/
lemma unsatPLitInstance_def (m : ℕ) :
    unsatPLitInstance m =
      (unsatPLitVarCount_def m).symm ▸ (unsatPLitSeq m (Nat.clog 2 m) (Nat.clog 2 m)).2 := by rfl

private lemma length_unsatPLitSeq (m r t : ℕ) : (unsatPLitSeq m r t).2.length = 2 ^ (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [unsatPLitSeq, ih, Nat.pow_succ, Nat.mul_comm]

private lemma fst_unsatPLitSeq (m r t : ℕ) : (unsatPLitSeq m r t).1 = 2 ^ (t + 1) - 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [unsatPLitSeq, ih, length_unsatPLitSeq]
    have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
    have : 2 ^ (t + 2) = 2 ^ (t + 1) + 2 ^ (t + 1) := by rw [Nat.pow_succ]; omega
    omega

@[simp]
lemma unsatPLitVarCount_eq (m : ℕ) :
    unsatPLitVarCount m = 2 ^ (Nat.clog 2 m + 1) - 1 :=
  fst_unsatPLitSeq m (Nat.clog 2 m) (Nat.clog 2 m)

@[simp]
lemma length_unsatPLitInstance (m : ℕ) :
    (unsatPLitInstance m).length = 2 ^ (Nat.clog 2 m + 1) :=
  length_unsatPLitSeq m (Nat.clog 2 m) (Nat.clog 2 m)

lemma unsatPLitInstance_ne_nil (m : ℕ) : unsatPLitInstance m ≠ [] := fun h ↦ by
  have hlen := congrArg List.length h
  rw [length_unsatPLitInstance] at hlen
  exact absurd hlen (Nat.pos_of_ne_zero (by positivity)).ne'

/-! ### 4. Unsatisfiable $m$-LIT $(2m - 1)$-SAT Instances and Augmented Graph Invariants -/

section MainSatResults

private lemma clog_two_bounds {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ Nat.clog 2 m ∧ m ≤ 2 ^ Nat.clog 2 m ∧ 2 ^ (Nat.clog 2 m - 1) < m :=
  ⟨Nat.clog_pos (by decide) (by omega), Nat.le_pow_clog (by decide) m,
    by simpa using Nat.pow_pred_clog_lt_self (b := 2) (x := m) (by omega)⟩

private lemma invariants_unsatPLitSeq {m : ℕ} (hm : 2 ≤ m) :
    ∀ t ≤ Nat.clog 2 m,
      let step := unsatPLitSeq m (Nat.clog 2 m) t
      IsPLitQSat m (2 * m - 2 ^ (Nat.clog 2 m - t)) step.2 ∧
        ¬ IsSatisfiableCNF step.2 ∧ (satIndepGraph step.2).Colorable (2 * m) := by
  obtain ⟨hr_pos, hm_le_pow, hpow_lt_m⟩ := clog_two_bounds hm
  set r := Nat.clog 2 m
  intro t ht
  induction t with
  | zero =>
    dsimp [unsatPLitSeq]; set q₀ := 2 * m - 2 ^ r
    have hpow_r : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hq₀_pos : 2 ≤ q₀ := by omega
    have hq₀_le : q₀ ≤ m := by omega
    rw [isPLitQSat_iff, isSatisfiableCNF_iff]
    refine ⟨⟨fun c hc ↦ ?_, fun ⟨v, b⟩ ↦ ?_⟩, fun ⟨σ, hσ⟩ ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [q₀]
    · obtain rfl : v = 0 := Fin.eq_zero v
      cases b
      · have hc0 : (List.replicate q₀ (⟨0, true⟩ : Literal 1)).count ⟨0, false⟩ = 0 :=
          List.count_eq_zero.mpr fun h ↦ by cases List.eq_of_mem_replicate h
        simp only [literalOccurrences_cons, literalOccurrences_nil, hc0,
          List.count_replicate_self, zero_add, add_zero]; exact hq₀_le
      · have hc0 : (List.replicate q₀ (⟨0, false⟩ : Literal 1)).count ⟨0, true⟩ = 0 :=
          List.count_eq_zero.mpr fun h ↦ by cases List.eq_of_mem_replicate h
        simp only [literalOccurrences_cons, literalOccurrences_nil, hc0,
          List.count_replicate_self, add_zero]; exact hq₀_le
    · rw [satFormulaEval_eq_true_iff] at hσ
      obtain ⟨l₁, hl₁, hev₁⟩ := (satClauseEval_eq_true_iff _ _).mp
        (hσ (List.replicate q₀ ⟨0, true⟩) (by simp))
      obtain ⟨l₂, hl₂, hev₂⟩ := (satClauseEval_eq_true_iff _ _).mp
        (hσ (List.replicate q₀ ⟨0, false⟩) (by simp))
      rw [List.eq_of_mem_replicate hl₁] at hev₁; rw [List.eq_of_mem_replicate hl₂] at hev₂
      simp_all
    · set I₀ : List (List (Literal 1)) :=
        [List.replicate q₀ ⟨0, true⟩, List.replicate q₀ ⟨0, false⟩]
      refine (satIndepGraph I₀).colorable_of_fintype.mono ?_
      rw [Fintype.card_sigma, show (∑ i : Fin I₀.length, Fintype.card (Fin I₀[i.1].length)) =
        q₀ + q₀ by simp [I₀, Fin.sum_univ_two]]; omega
  | succ t ih =>
    obtain ⟨hplit, hunsat, hcol⟩ := ih (by omega)
    dsimp only
    rw [isPLitQSat_iff] at hplit ⊢
    set J := (unsatPLitSeq m r t).2; set d := m - 2 ^ (r - (t + 1))
    have hpow_le : 2 ^ (r - (t + 1)) ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_step : 2 ^ (r - t) = 2 * 2 ^ (r - (t + 1)) := by
      rw [show r - t = (r - (t + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hJlen : ∀ c ∈ J, c.length = 2 * d := fun c hc ↦ (hplit.1 c hc).trans (by omega)
    refine ⟨⟨fun c hc ↦ (forall_length_satSplitStep hJlen c hc).trans (by omega),
      literalOccurrences_satSplitStep_le hplit.2⟩,
      not_isSatisfiableCNF_satSplitStep hunsat,
      colorable_satIndepGraph_satSplitStep (Nat.sub_le _ _) hJlen hcol⟩

/-- For every $m \ge 2$, `unsatPLitInstance m` is an instance of $m$-LIT $(2m - 1)$-SAT. -/
theorem isPLitQSat_unsatPLitInstance {m : ℕ} (hm : 2 ≤ m) :
    IsPLitQSat m (2 * m - 1) (unsatPLitInstance m) := by
  have h := (invariants_unsatPLitSeq hm (Nat.clog 2 m) le_rfl).1
  rwa [Nat.sub_self, pow_zero] at h

/-- For every $m \ge 2$, `unsatPLitInstance m` is unsatisfiable. -/
theorem not_isSatisfiableCNF_unsatPLitInstance {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsSatisfiableCNF (unsatPLitInstance m) :=
  (invariants_unsatPLitSeq hm (Nat.clog 2 m) le_rfl).2.1

private lemma clique_and_deg_unsatPLitSeq_at_clog {m : ℕ} (hm : 2 ≤ m) :
    ∀ t, t = Nat.clog 2 m →
      (∃ K : Finset (SatClauseLit (unsatPLitSeq m (Nat.clog 2 m) t).2),
        (satIndepGraph (unsatPLitSeq m (Nat.clog 2 m) t).2).IsNClique (2 * m) K) ∧
        ∃ u₀ : SatClauseLit (unsatPLitSeq m (Nat.clog 2 m) t).2,
          3 * m - 2 ≤ (satIndepGraph (unsatPLitSeq m (Nat.clog 2 m) t).2).degree u₀ := by
  obtain ⟨hr_pos, _, _⟩ := clog_two_bounds hm
  rintro (_ | t) ht
  · omega
  · set r := Nat.clog 2 m; let prev := unsatPLitSeq m r t
    have hprev_plit := (isPLitQSat_iff _ _ _).mp (invariants_unsatPLitSeq hm t (by omega)).1
    set d := m - 2 ^ (r - (t + 1))
    have hd_eq : d = m - 1 := by simp [d, show r - (t + 1) = 0 by omega]
    have hprev_len : ∀ c ∈ prev.2, c.length = 2 * d := fun c hc ↦ by
      have hc' := hprev_plit.1 c hc; rw [show r - t = 1 by omega, pow_one] at hc'; omega
    have hprev_pos : 0 < prev.2.length := by rw [length_unsatPLitSeq]; positivity
    have hstep := exists_two_mul_clique_and_deg_satSplitStep (n := prev.1) (m := m) (d := d)
      (J := prev.2) (by omega) hprev_pos hprev_len
    rwa [show 2 * m + d - 1 = 3 * m - 2 by omega] at hstep

private lemma clique_and_deg_unsatPLitInstance {m : ℕ} (hm : 2 ≤ m) :
    (∃ K : Finset (SatClauseLit (unsatPLitInstance m)),
      (satIndepGraph (unsatPLitInstance m)).IsNClique (2 * m) K) ∧
      ∃ u₀ : SatClauseLit (unsatPLitInstance m),
        3 * m - 2 ≤ (satIndepGraph (unsatPLitInstance m)).degree u₀ :=
  clique_and_deg_unsatPLitSeq_at_clog hm (Nat.clog 2 m) rfl

/-- For every $m \ge 2$, `satIndepGraph (unsatPLitInstance m)` has clique number $2m$. -/
theorem cliqueNum_satIndepGraph_unsatPLitInstance {m : ℕ} (hm : 2 ≤ m) :
    (satIndepGraph (unsatPLitInstance m)).cliqueNum = 2 * m := by
  have hcol := (invariants_unsatPLitSeq hm (Nat.clog 2 m) le_rfl).2.2
  have hle : (satIndepGraph (unsatPLitInstance m)).cliqueNum ≤ 2 * m := Nat.cast_le.mp <|
    (satIndepGraph (unsatPLitInstance m)).cliqueNum_le_chromaticNumber.trans
      (chromaticNumber_le_iff_colorable.mpr hcol)
  obtain ⟨⟨K, hK⟩, _⟩ := clique_and_deg_unsatPLitInstance hm
  have hge : 2 * m ≤ (satIndepGraph (unsatPLitInstance m)).cliqueNum :=
    hK.card_eq ▸ hK.isClique.card_le_cliqueNum
  omega

/-- For every $m \ge 2$, `satIndepGraph (unsatPLitInstance m)` has chromatic number $2m$. -/
theorem chromaticNumber_satIndepGraph_unsatPLitInstance {m : ℕ} (hm : 2 ≤ m) :
    (satIndepGraph (unsatPLitInstance m)).chromaticNumber = (2 * m : ℕ) := by
  refine le_antisymm (chromaticNumber_le_iff_colorable.mpr
    (invariants_unsatPLitSeq hm (Nat.clog 2 m) le_rfl).2.2) ?_
  rw [← cliqueNum_satIndepGraph_unsatPLitInstance hm]
  exact (satIndepGraph (unsatPLitInstance m)).cliqueNum_le_chromaticNumber

/-- For every $m \ge 2$, there exists a non-empty unsatisfiable instance `I` of $m$-LIT
$(2m - 1)$-SAT whose independence graph `satIndepGraph I` satisfies `chromaticNumber = 2 * m` and
`cliqueNum = 2 * m`. -/
theorem exists_unsat_isPLitQSat_chromaticNumber_eq {m : ℕ} (hm : 2 ≤ m) :
    ∃ (n : ℕ) (I : List (List (Literal n))),
      I ≠ [] ∧ IsPLitQSat m (2 * m - 1) I ∧ ¬ IsSatisfiableCNF I ∧
        (satIndepGraph I).chromaticNumber = (2 * m : ℕ) ∧
        (satIndepGraph I).cliqueNum = 2 * m :=
  ⟨unsatPLitVarCount m, unsatPLitInstance m, unsatPLitInstance_ne_nil m,
    isPLitQSat_unsatPLitInstance hm, not_isSatisfiableCNF_unsatPLitInstance hm,
    chromaticNumber_satIndepGraph_unsatPLitInstance hm,
    cliqueNum_satIndepGraph_unsatPLitInstance hm⟩

/-- For every $m \ge 2$, `augSatIndepGraph (unsatPLitInstance m)` has maximum degree $3m$. -/
theorem maxDegree_augSatIndepGraph_unsatPLitInstance {m : ℕ} (hm : 2 ≤ m) :
    (augSatIndepGraph (unsatPLitInstance m)).maxDegree = 3 * m := by
  have hplit := isPLitQSat_unsatPLitInstance hm
  refine le_antisymm
    ((augSatIndepGraph (unsatPLitInstance m)).maxDegree_le_of_forall_degree_le (3 * m) ?_) ?_
  · rintro (u | p)
    · have := degree_satIndepGraph_le hplit u; rw [degree_augSatIndepGraph_inl]; omega
    · rw [degree_augSatIndepGraph_inr, ((isPLitQSat_iff _ _ _).mp hplit).1 _ (List.getElem_mem _)]
      omega
  · obtain ⟨_, u₀, hu₀⟩ := clique_and_deg_unsatPLitInstance hm
    exact (by rw [degree_augSatIndepGraph_inl]; omega :
      3 * m ≤ (augSatIndepGraph (unsatPLitInstance m)).degree (.inl u₀)).trans
      ((augSatIndepGraph (unsatPLitInstance m)).degree_le_maxDegree (.inl u₀))

/-- For every $m \ge 2$, `augSatIndepGraph (unsatPLitInstance m)` has clique number $2m$. -/
theorem cliqueNum_augSatIndepGraph_unsatPLitInstance {m : ℕ} (hm : 2 ≤ m) :
    (augSatIndepGraph (unsatPLitInstance m)).cliqueNum = 2 * m :=
  (augSatIndepGraph_cliqueNum_and_chromaticNumber hm (unsatPLitInstance_ne_nil m)
    (isPLitQSat_unsatPLitInstance hm) (chromaticNumber_satIndepGraph_unsatPLitInstance hm)).1

/-- For every $m \ge 2$, `augSatIndepGraph (unsatPLitInstance m)` has chromatic number $2m$. -/
theorem chromaticNumber_augSatIndepGraph_unsatPLitInstance {m : ℕ} (hm : 2 ≤ m) :
    (augSatIndepGraph (unsatPLitInstance m)).chromaticNumber = (2 * m : ℕ) :=
  (augSatIndepGraph_cliqueNum_and_chromaticNumber hm (unsatPLitInstance_ne_nil m)
    (isPLitQSat_unsatPLitInstance hm) (chromaticNumber_satIndepGraph_unsatPLitInstance hm)).2

/-- For every $m \ge 2$, `augSatIndepGraph (unsatPLitInstance m)` has clique vertex stability equal
to the number of clauses `(unsatPLitInstance m).length`. -/
theorem cliqueVertexStability_augSatIndepGraph_unsatPLitInstance {m : ℕ} (hm : 2 ≤ m) :
    (augSatIndepGraph (unsatPLitInstance m)).cliqueVertexStability =
      ((unsatPLitInstance m).length : ℕ) :=
  (augSatIndepGraph_vertexStability_eq hm (unsatPLitInstance_ne_nil m)
    (isPLitQSat_unsatPLitInstance hm) (chromaticNumber_satIndepGraph_unsatPLitInstance hm)).1

/-- For every $m \ge 2$, `augSatIndepGraph (unsatPLitInstance m)` has chromatic vertex stability
equal to the number of clauses `(unsatPLitInstance m).length`. -/
theorem chromaticVertexStability_augSatIndepGraph_unsatPLitInstance {m : ℕ} (hm : 2 ≤ m) :
    (augSatIndepGraph (unsatPLitInstance m)).chromaticVertexStability =
      ((unsatPLitInstance m).length : ℕ) :=
  (augSatIndepGraph_vertexStability_eq hm (unsatPLitInstance_ne_nil m)
    (isPLitQSat_unsatPLitInstance hm) (chromaticNumber_satIndepGraph_unsatPLitInstance hm)).2

/-- For every $m \ge 2$, `augSatIndepGraph (unsatPLitInstance m)` satisfies
$\mathrm{vs}_\omega(G) < \mathrm{ivs}_\omega(G)$. -/
theorem cliqueVertexStability_lt_indepCliqueVertexStability_augSatIndepGraph
    {m : ℕ} (hm : 2 ≤ m) :
    (augSatIndepGraph (unsatPLitInstance m)).cliqueVertexStability <
      (augSatIndepGraph (unsatPLitInstance m)).indepCliqueVertexStability :=
  augSatIndepGraph_cliqueVertexStability_lt_indep hm (unsatPLitInstance_ne_nil m)
    (isPLitQSat_unsatPLitInstance hm) (not_isSatisfiableCNF_unsatPLitInstance hm)
    (chromaticNumber_satIndepGraph_unsatPLitInstance hm)

/-- For every $m \ge 2$, the augmented SAT independence graph $G = \widetilde{G}(\mathcal{I}_r)$
(`augSatIndepGraph (unsatPLitInstance m)`) satisfies $\Delta(G) = 3m$, $\chi(G) = \omega(G) = 2m$,
and $\mathrm{vs}_\chi(G) = \mathrm{vs}_\omega(G) < \mathrm{ivs}_\omega(G) \le \mathrm{ivs}_\chi(G) <
\infty$. -/
theorem exists_augSatIndepGraph_unsatPLitInstance {m : ℕ} (hm : 2 ≤ m) :
    let G := augSatIndepGraph (unsatPLitInstance m)
    G.maxDegree = 3 * m ∧
      G.chromaticNumber = (2 * m : ℕ) ∧
      G.cliqueNum = 2 * m ∧
      G.chromaticVertexStability = G.cliqueVertexStability ∧
      G.cliqueVertexStability < G.indepCliqueVertexStability ∧
      G.indepCliqueVertexStability ≤ G.indepChromaticVertexStability ∧
      G.indepChromaticVertexStability ≠ ⊤ := by
  intro G
  have hbridge : (G.cliqueNum : ℕ∞) = G.chromaticNumber := by
    rw [cliqueNum_augSatIndepGraph_unsatPLitInstance hm,
      chromaticNumber_augSatIndepGraph_unsatPLitInstance hm]
  have hne : Nonempty (SatClauseLit (unsatPLitInstance m) ⊕
      (Fin (unsatPLitInstance m).length × Fin 2)) :=
    ⟨.inr (⟨0, List.length_pos_iff.mpr (unsatPLitInstance_ne_nil m)⟩, 0)⟩
  refine ⟨maxDegree_augSatIndepGraph_unsatPLitInstance hm,
    chromaticNumber_augSatIndepGraph_unsatPLitInstance hm,
    cliqueNum_augSatIndepGraph_unsatPLitInstance hm, ?_,
    cliqueVertexStability_lt_indepCliqueVertexStability_augSatIndepGraph hm,
    indepCliqueVertexStability_le_indepChromaticVertexStability_of_cliqueNum_eq hbridge,
    G.indepChromaticVertexStability_ne_top⟩
  rw [chromaticVertexStability_augSatIndepGraph_unsatPLitInstance hm,
    cliqueVertexStability_augSatIndepGraph_unsatPLitInstance hm]

/-- For every $m \ge 2$, there exists a finite simple graph $G$ on `Fin N` with decidable adjacency
satisfying $\Delta(G) = 3m$, $\chi(G) = \omega(G) = 2m$, and $\mathrm{vs}_\chi(G) =
\mathrm{vs}_\omega(G) < \mathrm{ivs}_\omega(G) \le \mathrm{ivs}_\chi(G) < \infty$. -/
theorem exists_fin_graph_sat_construction {m : ℕ} (hm : 2 ≤ m) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      G.maxDegree = 3 * m ∧
        G.chromaticNumber = (2 * m : ℕ) ∧
        G.cliqueNum = 2 * m ∧
        G.chromaticVertexStability = G.cliqueVertexStability ∧
        G.cliqueVertexStability < G.indepCliqueVertexStability ∧
        G.indepCliqueVertexStability ≤ G.indepChromaticVertexStability ∧
        G.indepChromaticVertexStability ≠ ⊤ := by
  let H := augSatIndepGraph (unsatPLitInstance m)
  let N := Fintype.card (SatClauseLit (unsatPLitInstance m) ⊕
    (Fin (unsatPLitInstance m).length × Fin 2))
  let e := Fintype.equivFin (SatClauseLit (unsatPLitInstance m) ⊕
    (Fin (unsatPLitInstance m).length × Fin 2))
  let G : SimpleGraph (Fin N) :=
    { Adj := fun u v ↦ H.Adj (e.symm u) (e.symm v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ H.loopless.irrefl _ h⟩ }
  let instDec : DecidableRel G.Adj := fun u v ↦
    inferInstanceAs (Decidable (H.Adj (e.symm u) (e.symm v)))
  let iso : H ≃g G := { toEquiv := e, map_rel_iff' := fun {_ _} ↦ by simp [G] }
  obtain ⟨hdeg, hchi, hcl, hvs, hlt, hivs, htop⟩ := exists_augSatIndepGraph_unsatPLitInstance hm
  refine ⟨N, G, instDec, iso.symm.maxDegree_eq.trans hdeg,
    (chromaticNumber_congr iso.symm).trans hchi, (cliqueNum_congr iso.symm).trans hcl, ?_, ?_, ?_,
    iso.symm.indepChromaticVertexStability_eq ▸ htop⟩
  · rw [iso.symm.chromaticVertexStability_eq, iso.symm.cliqueVertexStability_eq, hvs]
  · rwa [iso.symm.cliqueVertexStability_eq, iso.symm.indepCliqueVertexStability_eq]
  · rwa [iso.symm.indepCliqueVertexStability_eq, iso.symm.indepChromaticVertexStability_eq]

/-- Explicit evaluation of the $m = 2$ base instance: `unsatPLitInstance 2` uses $3$ variables
(`a = 0`, `b = 1`, `c = 2`), $4$ clauses of width $3$, and its `20`-vertex augmented independence
graph satisfies $\Delta = 6$, $\chi = \omega = 4$, and
$\mathrm{vs}_\chi = \mathrm{vs}_\omega = 4 < \mathrm{ivs}_\omega \le \mathrm{ivs}_\chi < \infty$. -/
theorem figureFour_augSatIndepGraph_spec :
    unsatPLitVarCount 2 = 3 ∧
      (unsatPLitInstance 2).length = 4 ∧
      (augSatIndepGraph (unsatPLitInstance 2)).maxDegree = 6 ∧
      (augSatIndepGraph (unsatPLitInstance 2)).chromaticNumber = (4 : ℕ) ∧
      (augSatIndepGraph (unsatPLitInstance 2)).cliqueNum = 4 ∧
      (augSatIndepGraph (unsatPLitInstance 2)).chromaticVertexStability = (4 : ℕ) ∧
      (augSatIndepGraph (unsatPLitInstance 2)).cliqueVertexStability = (4 : ℕ) ∧
      (4 : ℕ∞) < (augSatIndepGraph (unsatPLitInstance 2)).indepCliqueVertexStability := by
  have hclog : Nat.clog 2 2 = 1 := Nat.clog_eq_one (by decide) (by decide)
  have hvar : unsatPLitVarCount 2 = 3 := by rw [unsatPLitVarCount_eq, hclog]; rfl
  have hlen : (unsatPLitInstance 2).length = 4 := by rw [length_unsatPLitInstance, hclog]; rfl
  have hm : 2 ≤ 2 := le_rfl
  have heq4 : (((unsatPLitInstance 2).length : ℕ) : ℕ∞) = (4 : ℕ) := congrArg Nat.cast hlen
  refine ⟨hvar, hlen, maxDegree_augSatIndepGraph_unsatPLitInstance hm, ?_,
    cliqueNum_augSatIndepGraph_unsatPLitInstance hm,
    (chromaticVertexStability_augSatIndepGraph_unsatPLitInstance hm).trans heq4,
    (cliqueVertexStability_augSatIndepGraph_unsatPLitInstance hm).trans heq4, ?_⟩
  · exact (chromaticNumber_augSatIndepGraph_unsatPLitInstance hm).trans rfl
  · have hlt := cliqueVertexStability_lt_indepCliqueVertexStability_augSatIndepGraph hm
    have hvs := (cliqueVertexStability_augSatIndepGraph_unsatPLitInstance hm).trans heq4
    have h4 : (4 : ℕ∞) = (augSatIndepGraph (unsatPLitInstance 2)).cliqueVertexStability := hvs.symm
    exact h4.trans_lt hlt

end MainSatResults

end Papers.arxiv_2203_13833
