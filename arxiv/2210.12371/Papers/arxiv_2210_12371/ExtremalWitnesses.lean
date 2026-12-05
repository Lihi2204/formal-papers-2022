module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Burnham, "Structure of singular and
   nonsingular tournament matrices", arXiv:2210.12371 (v1), https://arxiv.org/abs/2210.12371.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12371.NonsingularMinimizers
public import Papers.arxiv_2210_12371.SingularMaximizers

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.Tactic.FinCases

/-!
# Extremal Witnesses, Order-7 Singular Maximizers, and Total Unimodularity of Transitive Matrices

This module formalizes the concrete extremal witnesses and source counterexamples from Matt
Burnham, *Structure of singular and nonsingular tournament matrices* (`arXiv:2210.12371v1`),
covering the three pairwise non-isomorphic nontrivial singular maximizers of `C₃` at order `7`
(`main.tex`, lines 209–233), the order-`7` trivial singular maximizer showing why "nontrivial" is
essential (`main.tex`, line 209), the nonsingularity of the first printed order-`7` matrix `M₁`,
and the total unimodularity of transitive tournament matrices (`main.tex`, line 397).

## Main declarations

- `isStronglyConnected_alt7Mat1`, `isStronglyConnected_paper7Mat2`,
  `isStronglyConnected_paper7Mat3`, `order7_three_nontrivial_singular_maximizers`: the three
  pairwise non-isomorphic nontrivial singular maximizers of `C₃` of order `7` (`alt7Mat1`,
  `paper7Mat2`, `paper7Mat3`).
- `paper7Mat1_not_singular_counterexample`: proof that the printed order-`7` matrix `M₁`
  (`paper7Mat1`) has determinant `1` and hence is not a singular maximizer (`main.tex`,
  lines 211–218).
- `trivialOrder7Tournament`, `trivialOrder7Tournament_def`, `trivialOrder7Tournament_adj`,
  `trivialOrder7Tournament_spec`: the order-`7` trivial singular maximizer obtained by adding a sink
  vertex to an almost regular tournament of order `6`, non-isomorphic to all three nontrivial
  maximizers.
- `transitiveTournamentMat`, `transitiveTournamentMat_def`, `transitiveTournamentMat_apply`,
  `isTournamentMatrix_transitiveTournamentMat`, `det_transitiveTournamentMat_eq_zero`,
  `threeCycleCount_transitiveTournamentMat`, `isTotallyUnimodular_transitiveTournamentMat`,
  `line397_singular_minimizer_isTotallyUnimodular`: proof that every transitive tournament matrix
  is totally unimodular over `ℤ`, providing for every `n ≥ 1` an explicit singular minimizer of
  `C₃` that is totally unimodular (`main.tex`, line 397).

## Source correspondence

- `main.tex`:
  - Section 2 (lines 209–233): `order7_three_nontrivial_singular_maximizers`,
    `paper7Mat1_not_singular_counterexample`, `trivialOrder7Tournament`,
    `trivialOrder7Tournament_spec`.
  - Section 3 (line 397): `transitiveTournamentMat`,
    `isTotallyUnimodular_transitiveTournamentMat`,
    `line397_singular_minimizer_isTotallyUnimodular`.

## Formalization notes

- Section 2 (`main.tex`, lines 209–218) lists `paper7Mat1` (`M₁`) as one of the three singular
  order-`7` maximizers of `C₃`, whereas `paper7Mat1.det = 1`; `alt7Mat1` realizes the third
  singular isomorphism class, verified in `paper7Mat1_not_singular_counterexample` and
  `order7_three_nontrivial_singular_maximizers`.
- Section 3 (`main.tex`, line 397) states "Singular minimizers of `C₃` are not totally unimodular"
  where the preceding corollary treats nonsingular minimizers; for every `n ≥ 1`,
  `transitiveTournamentMat n` is a singular minimizer (`C₃ = 0`, `det = 0`) that is totally
  unimodular (`line397_singular_minimizer_isTotallyUnimodular`), whereas `threeCycleChain9Mat` is
  a non-totally-unimodular nonsingular minimizer (`NonsingularMinimizers.lean`).
-/

public section

namespace Papers.arxiv_2210_12371

open Matrix

/-! ### 1. Order-7 Singular Maximizers and Counterexample Witnesses (`main.tex:209-233`) -/

private lemma isStronglyConnected_matrixToDigraph_of_sevenCycle {M : Matrix (Fin 7) (Fin 7) ℤ}
    (c : Fin 7 → Fin 7) (hstep : ∀ k : Fin 7, M (c k) (c (k + 1)) = 1)
    (hsurj : ∀ v : Fin 7, ∃ k : Fin 7, c k = v) :
    (matrixToDigraph M).IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  have hwalk : ∀ (d : ℕ) (k : Fin 7),
      Relation.ReflTransGen (matrixToDigraph M).Adj (c k)
        (c ⟨(k.1 + d) % 7, Nat.mod_lt _ (by decide)⟩) := by
    intro d k
    induction d with
    | zero =>
      have h0 : (⟨(k.1 + 0) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = k :=
        Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt k.2])
      rw [h0]
    | succ d ih =>
      let p : Fin 7 := ⟨(k.1 + d) % 7, Nat.mod_lt _ (by decide)⟩
      have hsucc : p + 1 = ⟨(k.1 + (d + 1)) % 7, Nat.mod_lt _ (by decide)⟩ := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one]
        change ((k.1 + d) % 7 + 1) % 7 = (k.1 + (d + 1)) % 7
        rw [Nat.mod_add_mod, Nat.add_assoc]
      exact ih.tail ((toDigraph_adj M _ _).mpr (by rw [← hsucc]; exact hstep p))
  intro u v
  obtain ⟨i, rfl⟩ := hsurj u
  obtain ⟨j, rfl⟩ := hsurj v
  let d : ℕ := if i.1 ≤ j.1 then j.1 - i.1 else j.1 + 7 - i.1
  have hd : (⟨(i.1 + d) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = j := by
    apply Fin.ext
    dsimp [d]
    split_ifs with h
    · have : i.1 + (j.1 - i.1) = j.1 := by omega
      rw [this, Nat.mod_eq_of_lt j.2]
    · have : i.1 + (j.1 + 7 - i.1) = j.1 + 7 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  simpa [hd] using hwalk d i

private lemma isStronglyConnected_of_iso {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (hD : D.IsStronglyConnected) : E.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen] at hD ⊢
  intro u v
  have h : Relation.ReflTransGen D.Adj (φ.symm u) (φ.symm v) := hD (φ.symm u) (φ.symm v)
  have hmap : ∀ {a b : V}, Relation.ReflTransGen D.Adj a b →
      Relation.ReflTransGen E.Adj (φ a) (φ b) := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (φ.map_rel_iff.mpr hbc)
  simpa using hmap h

/-- `matrixToDigraph alt7Mat1` is strongly connected, witnessed by the Hamiltonian cycle
`0 → 1 → 2 → 4 → 5 → 6 → 3 → 0`. -/
theorem isStronglyConnected_alt7Mat1 : (matrixToDigraph alt7Mat1).IsStronglyConnected :=
  isStronglyConnected_matrixToDigraph_of_sevenCycle ![0, 1, 2, 4, 5, 6, 3]
    (fun k ↦ by fin_cases k <;> simp [alt7Mat1_apply])
    (fun v ↦ by fin_cases v <;> decide)

/-- `matrixToDigraph paper7Mat2` is strongly connected, witnessed by the Hamiltonian cycle
`0 → 2 → 3 → 4 → 5 → 6 → 1 → 0`. -/
theorem isStronglyConnected_paper7Mat2 : (matrixToDigraph paper7Mat2).IsStronglyConnected :=
  isStronglyConnected_matrixToDigraph_of_sevenCycle ![0, 2, 3, 4, 5, 6, 1]
    (fun k ↦ by fin_cases k <;> simp [paper7Mat2_apply])
    (fun v ↦ by fin_cases v <;> decide)

/-- `matrixToDigraph paper7Mat3` is strongly connected, witnessed by the Hamiltonian cycle
`0 → 2 → 5 → 3 → 4 → 6 → 1 → 0`. -/
theorem isStronglyConnected_paper7Mat3 : (matrixToDigraph paper7Mat3).IsStronglyConnected :=
  isStronglyConnected_matrixToDigraph_of_sevenCycle ![0, 2, 5, 3, 4, 6, 1]
    (fun k ↦ by fin_cases k <;> simp [paper7Mat3_apply])
    (fun v ↦ by fin_cases v <;> decide)

/-- The three tournaments associated to `alt7Mat1`, `paper7Mat2`, and `paper7Mat3` are pairwise
non-isomorphic nontrivial singular maximizers of `C₃` of order `7` (`main.tex`, lines 209–233).
-/
theorem order7_three_nontrivial_singular_maximizers :
    (IsSingularMaximizer (matrixToDigraph alt7Mat1) ∧
      ¬ IsTrivialSingularMaximizer (matrixToDigraph alt7Mat1)) ∧
    (IsSingularMaximizer (matrixToDigraph paper7Mat2) ∧
      ¬ IsTrivialSingularMaximizer (matrixToDigraph paper7Mat2)) ∧
    (IsSingularMaximizer (matrixToDigraph paper7Mat3) ∧
      ¬ IsTrivialSingularMaximizer (matrixToDigraph paper7Mat3)) ∧
    Pairwise (fun i j : Fin 3 ↦
      IsEmpty ((matrixToDigraph (![alt7Mat1, paper7Mat2, paper7Mat3] i)).Iso
        (matrixToDigraph (![alt7Mat1, paper7Mat2, paper7Mat3] j)))) := by
  have hmax1 : IsSingularMaximizer (matrixToDigraph alt7Mat1) := by
    rw [isSingularMaximizer_iff, isTournamentMatrix_alt7Mat1.adjMatrix_toDigraph,
      Fintype.card_fin, maxSingularThreeCycleCount_seven]
    exact ⟨isTournamentMatrix_alt7Mat1.isTournament_toDigraph (by norm_num),
      det_alt7Mat1, threeCycleCount_matrixToDigraph_order7.2.2.2⟩
  have hmax2 : IsSingularMaximizer (matrixToDigraph paper7Mat2) := by
    rw [isSingularMaximizer_iff, isTournamentMatrix_paper7Mat2.adjMatrix_toDigraph,
      Fintype.card_fin, maxSingularThreeCycleCount_seven]
    exact ⟨isTournamentMatrix_paper7Mat2.isTournament_toDigraph (by norm_num),
      det_paper7Mat2, threeCycleCount_matrixToDigraph_order7.2.1⟩
  have hmax3 : IsSingularMaximizer (matrixToDigraph paper7Mat3) := by
    rw [isSingularMaximizer_iff, isTournamentMatrix_paper7Mat3.adjMatrix_toDigraph,
      Fintype.card_fin, maxSingularThreeCycleCount_seven]
    exact ⟨isTournamentMatrix_paper7Mat3.isTournament_toDigraph (by norm_num),
      det_paper7Mat3, threeCycleCount_matrixToDigraph_order7.2.2.1⟩
  have hcard : 7 ≤ Fintype.card (Fin 7) := by simp
  refine ⟨⟨hmax1, (not_isTrivialSingularMaximizer_iff_isStronglyConnected hcard hmax1).mpr
      isStronglyConnected_alt7Mat1⟩,
    ⟨hmax2, (not_isTrivialSingularMaximizer_iff_isStronglyConnected hcard hmax2).mpr
      isStronglyConnected_paper7Mat2⟩,
    ⟨hmax3, (not_isTrivialSingularMaximizer_iff_isStronglyConnected hcard hmax3).mpr
      isStronglyConnected_paper7Mat3⟩,
    pairwise_isEmpty_iso_matrixToDigraph_order7_singular⟩

/-- `paper7Mat1` (`M₁` in `main.tex`, lines 211–218) has score vector `(1, 2, 2, 3, 4, 4, 5)` and
`C₃ = 8 = maxSingularThreeCycleCount 7`, yet `det = 1`, refuting its classification as singular.
-/
theorem paper7Mat1_not_singular_counterexample :
    IsTournamentMatrix paper7Mat1 ∧
      (∀ i : Fin 7, ∑ j : Fin 7, paper7Mat1 i j = (order7ScoreVec i : ℤ)) ∧
      threeCycleCount (matrixToDigraph paper7Mat1) = maxSingularThreeCycleCount 7 ∧
      paper7Mat1.det = 1 ∧
      ¬ IsSingularMaximizer (matrixToDigraph paper7Mat1) := by
  refine ⟨isTournamentMatrix_paper7Mat1, paper7Mat1_tournament_and_scores.2.2,
    threeCycleCount_matrixToDigraph_order7.1.trans maxSingularThreeCycleCount_seven.symm,
    det_paper7Mat1, ?_⟩
  intro hmax
  have h0 := (isSingularMaximizer_iff.mp hmax).2.1
  rw [isTournamentMatrix_paper7Mat1.adjMatrix_toDigraph, det_paper7Mat1] at h0
  norm_num at h0

/-- The trivial order-`7` singular maximizer obtained by adding a sink vertex `none` to the
order-`6` almost regular tournament `(circulantTournament 3).induce {w : Fin 7 | w ≠ 0}`. -/
def trivialOrder7Tournament : Digraph (Option {w : Fin 7 | w ≠ 0}) :=
  addSinkVertex ((circulantTournament 3).induce {w : Fin 7 | w ≠ 0})

/-- Definitional unfolding of `trivialOrder7Tournament`. -/
theorem trivialOrder7Tournament_def :
    trivialOrder7Tournament =
      addSinkVertex ((circulantTournament 3).induce {w : Fin 7 | w ≠ 0}) := by rfl

/-- Adjacency characterization of `trivialOrder7Tournament`. -/
@[simp]
theorem trivialOrder7Tournament_adj (x y : Option {w : Fin 7 | w ≠ 0}) :
    trivialOrder7Tournament.Adj x y ↔ match x, y with
      | some a, some b =>
        1 ≤ (b.1.1 + 7 - a.1.1) % 7 ∧ (b.1.1 + 7 - a.1.1) % 7 ≤ 3
      | some _, none => True
      | none, _ => False := by
  rw [trivialOrder7Tournament_def, addSinkVertex_adj]
  cases x with
  | none => cases y <;> simp
  | some a => cases y with
    | none => simp
    | some b =>
      simp only [Digraph.induce_adj, Digraph.rotationalTournament_adj]
      have ha := a.1.2
      have hb := b.1.2
      exact and_congr_left fun _ ↦ by constructor <;> intro h <;> omega

/-- `trivialOrder7Tournament` is an order-`7` trivial singular maximizer of `C₃` that is not
strongly connected and not isomorphic to any of `alt7Mat1`, `paper7Mat2`, or `paper7Mat3`. -/
theorem trivialOrder7Tournament_spec :
    Fintype.card (Option {w : Fin 7 | w ≠ 0}) = 7 ∧
      IsTrivialSingularMaximizer trivialOrder7Tournament ∧
      IsSingularMaximizer trivialOrder7Tournament ∧
      (trivialOrder7Tournament.adjMatrix ℤ).det = 0 ∧
      threeCycleCount trivialOrder7Tournament = 8 ∧
      threeCycleCount trivialOrder7Tournament = maxSingularThreeCycleCount 7 ∧
      ¬ trivialOrder7Tournament.IsStronglyConnected ∧
      ∀ i : Fin 3, IsEmpty (trivialOrder7Tournament.Iso
        (matrixToDigraph (![alt7Mat1, paper7Mat2, paper7Mat3] i))) := by
  classical
  let R7 := (circulantTournament 3).induce {w : Fin 7 | w ≠ 0}
  have hR7 : IsAlmostRegularTournament R7 :=
    (isRegularTournament_circulantTournament 3).induce_ne_isAlmostRegularTournament
      (by rw [Fintype.card_fin]; omega) 0
  have hT_R7 : R7.IsTournament := hR7.isTournament
  have hcard_R7 : Fintype.card {w : Fin 7 | w ≠ 0} = 6 := by
    have h1 := Fintype.card_subtype_compl (fun w : Fin 7 ↦ w = 0)
    have h2 : Fintype.card {w : Fin 7 // w = 0} = 1 := Fintype.card_unique
    change Fintype.card {w : Fin 7 // ¬ w = 0} = 6
    rw [h1, h2, Fintype.card_fin]
  have hcard : Fintype.card (Option {w : Fin 7 | w ≠ 0}) = 7 := by
    rw [Fintype.card_option, hcard_R7]
  have hC3_R7 : threeCycleCount R7 = 8 := by
    have _ : Nonempty {w : Fin 7 | w ≠ 0} := Fintype.card_pos_iff.mp (by omega)
    have heq := (threeCycleCount_eq_iff_isAlmostRegularTournament hT_R7 ⟨3, hcard_R7⟩).mpr hR7
    rw [hcard_R7] at heq
    have hval : 2 * (6 / 2 + 1).choose 3 = 8 := by decide
    omega
  have hC3 : threeCycleCount trivialOrder7Tournament = 8 := by
    rw [trivialOrder7Tournament_def, threeCycleCount_addSinkVertex, hC3_R7]
  have hdet : (trivialOrder7Tournament.adjMatrix ℤ).det = 0 := by
    rw [trivialOrder7Tournament_def, det_adjMatrix_addSinkVertex]
  have hmax : IsSingularMaximizer trivialOrder7Tournament := by
    rw [isSingularMaximizer_iff]
    refine ⟨?_, hdet, ?_⟩
    · rw [trivialOrder7Tournament_def]; exact isTournament_addSinkVertex hT_R7
    · rw [hcard, hC3, maxSingularThreeCycleCount_seven]
  have htriv : IsTrivialSingularMaximizer trivialOrder7Tournament := by
    rw [isTrivialSingularMaximizer_iff]
    refine ⟨hmax, none, .inr ?_⟩
    let φ : R7.Iso (trivialOrder7Tournament.induce {w : Option {w : Fin 7 | w ≠ 0} | w ≠ none}) :=
      { toFun := fun x ↦ ⟨some x, Option.some_ne_none x⟩
        invFun := fun y ↦ match y with
          | ⟨some a, _⟩ => a
          | ⟨none, h⟩ => absurd rfl h
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ by cases x with | none => exact absurd rfl hx | some _ => rfl
        map_rel_iff' := by intro a b; simp [trivialOrder7Tournament_def, R7] }
    exact (iso_isAlmostRegularTournament_iff φ).mp hR7
  have hns : ¬ trivialOrder7Tournament.IsStronglyConnected := fun hstr ↦
    ((not_isTrivialSingularMaximizer_iff_isStronglyConnected (by omega) hmax).mpr hstr) htriv
  refine ⟨hcard, htriv, hmax, hdet, hC3, hC3.trans maxSingularThreeCycleCount_seven.symm, hns, ?_⟩
  intro i
  refine ⟨fun φ ↦ hns (isStronglyConnected_of_iso φ.symm ?_)⟩
  fin_cases i
  exacts [isStronglyConnected_alt7Mat1, isStronglyConnected_paper7Mat2,
    isStronglyConnected_paper7Mat3]

/-! ### 2. Total Unimodularity of Transitive Tournament Matrices (`main.tex:397`) -/

/-- The standard `n × n` transitive tournament matrix over `ℤ`, with entry `1` iff `i < j` and `0`
otherwise. -/
noncomputable def transitiveTournamentMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))).adjMatrix ℤ

/-- Definitional unfolding of `transitiveTournamentMat`. -/
theorem transitiveTournamentMat_def (n : ℕ) :
    transitiveTournamentMat n =
      (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))).adjMatrix ℤ := by rfl

/-- Entrywise evaluation of `transitiveTournamentMat`. -/
@[simp, grind =]
theorem transitiveTournamentMat_apply (n : ℕ) (i j : Fin n) :
    transitiveTournamentMat n i j = if i < j then 1 else 0 := by
  classical
  rw [transitiveTournamentMat_def, Digraph.adjMatrix_apply]
  simp [Digraph.ofLinearOrder_adj]

/-- For every `n : ℕ`, `transitiveTournamentMat n` is a tournament matrix. -/
theorem isTournamentMatrix_transitiveTournamentMat (n : ℕ) :
    IsTournamentMatrix (transitiveTournamentMat n) := by
  rw [transitiveTournamentMat_def]
  exact isTournamentMatrix_adjMatrix (Digraph.isTournament_ofLinearOrder _)

/-- For every `n ≥ 1`, `transitiveTournamentMat n` is singular over `ℤ`. -/
theorem det_transitiveTournamentMat_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    (transitiveTournamentMat n).det = 0 := by
  rw [transitiveTournamentMat_def]
  exact det_adjMatrix_eq_zero_of_isTrans (Digraph.isTournament_ofLinearOrder _)
    (Digraph.isTrans_ofLinearOrder _) (by simpa using hn)

/-- Every transitive tournament matrix has `0` directed `3`-cycles. -/
theorem threeCycleCount_transitiveTournamentMat (n : ℕ) :
    threeCycleCount (matrixToDigraph (transitiveTournamentMat n)) = 0 := by
  rw [transitiveTournamentMat_def, matrixToDigraph_adjMatrix]
  change (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))).cyclicTriangleCount = 0
  rw [Digraph.cyclicTriangleCount_eq_ncard]
  have hemp : {C : Set (Fin n) |
      (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))).IsCyclicTriangle C} = ∅ := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hC
    rw [Digraph.isCyclicTriangle_iff] at hC
    obtain ⟨u, v, w, _, _, _, _, huv, hvw, hwu⟩ := hC
    rw [Digraph.ofLinearOrder_adj] at huv hvw hwu
    exact absurd (lt_trans (lt_trans huv hvw) hwu) (lt_irrefl u)
  rw [hemp, Set.ncard_empty]

private lemma det_submatrix_monotone_mem_range_signType {n : ℕ} :
    ∀ (k : ℕ) (f g : Fin k → Fin n), Monotone f → Monotone g →
      ((transitiveTournamentMat n).submatrix f g).det ∈ Set.range (SignType.cast : SignType → ℤ)
  | 0, _, _, _, _ => ⟨1, by rw [Matrix.det_isEmpty]; simp⟩
  | k + 1, f, g, hf, hg => by
    by_cases hfg : g 0 ≤ f 0
    · refine ⟨0, ?_⟩
      simp only [SignType.coe_zero]
      symm
      refine Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ ?_
      rw [Matrix.submatrix_apply, transitiveTournamentMat_apply, ite_eq_right_iff]
      intro hlt
      exact absurd hlt (not_lt.mpr (hfg.trans (hf (Fin.zero_le i))))
    · have hfg_lt : f 0 < g 0 := lt_of_not_ge hfg
      cases k with
      | zero =>
        refine ⟨1, ?_⟩
        rw [Matrix.det_fin_one, Matrix.submatrix_apply, transitiveTournamentMat_apply]
        simp [hfg_lt]
      | succ m =>
        by_cases h1 : f 1 < g 0
        · refine ⟨0, ?_⟩
          simp only [SignType.coe_zero]
          have h01 : (0 : Fin (m + 2)) ≠ 1 := by
            intro h
            have hv := congrArg Fin.val h
            rw [Fin.val_zero, Fin.val_one] at hv
            exact absurd hv (by omega)
          symm
          refine Matrix.det_zero_of_row_eq h01 ?_
          ext j
          have h0j : f 0 < g j := lt_of_lt_of_le hfg_lt (hg (Fin.zero_le j))
          have h1j : f 1 < g j := lt_of_lt_of_le h1 (hg (Fin.zero_le j))
          simp [Matrix.submatrix_apply, h0j, h1j]
        · have h1le : g 0 ≤ f 1 := le_of_not_gt h1
          have hcol0 : ∀ i : Fin (m + 2),
              ((transitiveTournamentMat n).submatrix f g) i 0 = if i = 0 then 1 else 0 := by
            intro i
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp [Matrix.submatrix_apply, hfg_lt]
            · have hle1 : (1 : Fin (m + 2)) ≤ j.succ := by
                change (1 : Fin (m + 2)).1 ≤ j.succ.1
                rw [Fin.val_one, Fin.val_succ]
                omega
              have hle_g : g 0 ≤ f j.succ := h1le.trans (hf hle1)
              simp [Matrix.submatrix_apply, not_lt.mpr hle_g]
          have hlap : ((transitiveTournamentMat n).submatrix f g).det =
              ((transitiveTournamentMat n).submatrix (f ∘ Fin.succ) (g ∘ Fin.succ)).det := by
            rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
            have hrest : ∑ i : Fin (m + 1),
                (-1 : ℤ) ^ (i.succ : ℕ) *
                  ((transitiveTournamentMat n).submatrix f g) i.succ 0 *
                  (((transitiveTournamentMat n).submatrix f g).submatrix
                    i.succ.succAbove Fin.succ).det = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              rw [hcol0 i.succ]
              simp
            rw [hrest, add_zero, hcol0 0]
            simp [Fin.succAbove_zero]
          rw [hlap]
          exact det_submatrix_monotone_mem_range_signType (m + 1) (f ∘ Fin.succ) (g ∘ Fin.succ)
            (fun a b hab ↦ hf (Fin.succ_le_succ_iff.mpr hab))
            (fun a b hab ↦ hg (Fin.succ_le_succ_iff.mpr hab))

/-- For every `n : ℕ`, the transitive tournament matrix `transitiveTournamentMat n` is totally
unimodular over `ℤ`. -/
theorem isTotallyUnimodular_transitiveTournamentMat (n : ℕ) :
    (transitiveTournamentMat n).IsTotallyUnimodular := by
  rw [Matrix.isTotallyUnimodular_iff]
  intro k f g
  let σf := Tuple.sort f
  let σg := Tuple.sort g
  have hsub : (transitiveTournamentMat n).submatrix (f ∘ σf) (g ∘ σg) =
      (((transitiveTournamentMat n).submatrix f g).submatrix σf id).submatrix id σg := by
    ext i j; rfl
  obtain ⟨s, hs⟩ := det_submatrix_monotone_mem_range_signType k (f ∘ σf) (g ∘ σg)
    (Tuple.monotone_sort f) (Tuple.monotone_sort g)
  have hprod : ((Equiv.Perm.sign σf : ℤ) * (Equiv.Perm.sign σg : ℤ)) *
      ((transitiveTournamentMat n).submatrix (f ∘ σf) (g ∘ σg)).det =
      ((transitiveTournamentMat n).submatrix f g).det := by
    rw [hsub, Matrix.det_permute' σg, Matrix.det_permute σf]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σf) with hf | hf <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign σg) with hg | hg <;>
      simp [hf, hg]
  rw [← hprod, ← hs]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σf) with hf | hf <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign σg) with hg | hg
  · exact ⟨s, by simp [hf, hg]⟩
  · exact ⟨-s, by simp [hf, hg]⟩
  · exact ⟨-s, by simp [hf, hg]⟩
  · exact ⟨s, by simp [hf, hg]⟩

/-- Explicit refutation of the literal prose "Singular minimizers of `C₃` are not totally
unimodular" (`main.tex`, line 397): for every `n ≥ 1`, `transitiveTournamentMat n` is a singular
tournament matrix minimizing `C₃` over `S_n` (`C₃ = 0`), yet it is totally unimodular. -/
theorem line397_singular_minimizer_isTotallyUnimodular {n : ℕ} (hn : 1 ≤ n) :
    IsTournamentMatrix (transitiveTournamentMat n) ∧
      (transitiveTournamentMat n).det = 0 ∧
      threeCycleCount (matrixToDigraph (transitiveTournamentMat n)) = 0 ∧
      (∀ D : Digraph (Fin n), D.IsTournament → (D.adjMatrix ℤ).det = 0 →
        threeCycleCount (matrixToDigraph (transitiveTournamentMat n)) ≤ threeCycleCount D) ∧
      (transitiveTournamentMat n).IsTotallyUnimodular :=
  ⟨isTournamentMatrix_transitiveTournamentMat n,
    det_transitiveTournamentMat_eq_zero hn,
    threeCycleCount_transitiveTournamentMat n,
    fun _ _ _ ↦ by rw [threeCycleCount_transitiveTournamentMat]; exact Nat.zero_le _,
    isTotallyUnimodular_transitiveTournamentMat n⟩

end Papers.arxiv_2210_12371
