module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Nagami Coregliano, Fernando Granha
   Jeronimo, Chris Jones, "Exact Completeness of LP Hierarchies for Linear Codes",
   arXiv:2211.01248 (v1), https://arxiv.org/abs/2211.01248. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01248.Integrality
public import Papers.arxiv_2211_01248.MassTransfer
public import Papers.arxiv_2211_01248.Pseudoprobability

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Exact Completeness of the Partial Krawtchouk LP Hierarchy

This module formalizes the pseudoprobability formulations, partial Fourier character-sum
identities, and exact completeness at hierarchy level $\ell \ge n$ of the partial Krawtchouk
linear programming hierarchy from Leonardo Nagami Coregliano, Fernando Granha Jeronimo, and
Chris Jones, *Exact Completeness of LP Hierarchies for Linear Codes* (`arXiv:2211.01248v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_01248.IsPartialKrawtchoukLPFeasible.to_fullKrawtchoukLPFeasible`,
  `Papers.arxiv_2211_01248.isFullKrawtchoukLPFeasible_iff`,
  `Papers.arxiv_2211_01248.tupleSpan_firstCoordWord_le_iff`,
  `Papers.arxiv_2211_01248.partialKrawtchoukLPObj_upperSubspaceSum`: hierarchy inclusions and
  first-coordinate objective identity $\sum_{x_1 \in F^n} \sum_{T \ge \mathrm{span}(x_1, 0, \dots)}
  p(T) = \sum_{S \le F^n} |S|\,p(S)$.
- `Papers.arxiv_2211_01248.fullKrawtchoukPseudoprobDim_of_fullKrawtchoukLP`,
  `Papers.arxiv_2211_01248.fullKrawtchoukLP_of_fullKrawtchoukPseudoprobDim`,
  `exists_fullKrawtchoukPseudoprobDimFeasible_not_fullKrawtchoukLPFeasible`:
  forward relaxation from $\mathrm{FullKrawtchoukLP}$ to the dimension-weakened pseudoprobability
  program, repaired converse under the subspace distance constraint, and counterexample to the
  unrepaired converse on $F = \mathbb{F}_2$, $n = 3$, $d = 2$, $\ell = 3$.
- `Papers.arxiv_2211_01248.sum_partialFourierBasis_subspace`,
  `Papers.arxiv_2211_01248.sum_partialFourierBasis_subspace_iff_Icc`,
  `Papers.arxiv_2211_01248.partialKrawtchoukPseudoprobOrig_of_partialKrawtchoukLP`,
  `Papers.arxiv_2211_01248.partialKrawtchoukLP_of_partialKrawtchoukPseudoprobOrig`: partial
  Fourier character-indicator sum over $S^\ell$ and exact equivalence between
  $\mathrm{PartialKrawtchoukLP}$ and the distance-constrained partial-Fourier pseudoprobability
  program for $\ell \ge n$.
- `Papers.arxiv_2211_01248.maxLinearCodeSize_eq_fullKrawtchoukLPVal`,
  `Papers.arxiv_2211_01248.maxLinearCodeSize_eq_partialKrawtchoukLPVal`,
  `Papers.arxiv_2211_01248.isIntegralTupleSolution_of_partialKrawtchoukLPOptimal`,
  `Papers.arxiv_2211_01248.isIntegralTupleSolution_of_fullKrawtchoukLPOptimal`,
  `Papers.arxiv_2211_01248.isIntegralTupleSolution_of_partialKrawtchoukLPFeasible`: exact
  completeness $A_q^{\mathrm{Lin}}(n, d) = \mathsf{val}(\mathrm{PartialKrawtchoukLP})$ and
  integrality of optimal and feasible solutions at level $\ell \ge n$.
- `Papers.arxiv_2211_01248.partialKrawtchoukLPVal_zmod2_three_two_three`,
  `Papers.arxiv_2211_01248.isPartialKrawtchoukLPOptimal_parityCheckCode`: concrete
  intended-domain optimality and integrality witness on the $[3, 2, 2]_2$ parity-check code.

## Source correspondence

- `intro.tex` Theorem `\ref{thm:completeness_partial}` and `partial_completeness.tex` Section 4.2
  (`arXiv:2211.01248v1`, lines 277–293): exact completeness and optimality-implies-integrality for
  $\mathrm{PartialKrawtchoukLP}^{\mathbb{F}_q}_{\mathrm{Lin}}(n, d, \ell)$ when $\ell \ge n$.
- `partial_completeness.tex` lines 58–61, 133–159, Lemma `\ref{lemma:pseudoprob_partial_kraw}`:
  hierarchy comparison with $\mathrm{FullKrawtchoukLP}$, first-coordinate objective rewriting, and
  dimension-weakened pseudoprobability formulation.
- `partial_completeness.tex` lines 194–271, Lemma `\ref{lem:pseudoprob_full}` and Claim
  `\ref{clm:partial_fourier_sum}`: partial Fourier sum over $S^\ell$ and equivalence between
  $\mathrm{PartialKrawtchoukLP}$ and the partial-Fourier pseudoprobability LP.
- `integrality_prop.tex` lines 88–109, Proposition `\ref{prop:integ_ll_hier}`: tuple-level
  consequence `isIntegralTupleSolution_of_partialKrawtchoukLPFeasible` showing that every feasible
  solution of $\mathrm{PartialKrawtchoukLP}$ at level $\ell \ge n$ is integral.

## Formalization Notes

In Lemma `\ref{lemma:pseudoprob_partial_kraw}` (`partial_completeness.tex` lines 140–145 of
`arXiv:2211.01248v1`), the converse direction states that lifting any feasible solution of the
dimension-weakened pseudoprobability program of
Figure `\ref{program:pseudoprobabilities_partial_kt}` via
$a_x \coloneqq \sum_{T \ge \mathrm{span}(x)} \widetilde{\mathbb{P}}[T]$ yields a feasible
solution of the distance-constrained program $\mathrm{FullKrawtchoukLP}$ of Figure
`\ref{program:full_kt}`, omitting the subspace distance constraint $\widetilde{\mathbb{P}}[S] = 0$
whenever $S$ contains a word of Hamming weight in $\{1, \dots, d - 1\}$. Because a subspace of
dimension at most $k_0$ can still contain nonzero words of weight strictly less than $d$, the
unrepaired converse fails on $F = \mathbb{F}_2$, $n = 3$, $d = 2$, $\ell = 3$ ($k_0 = 2$), as
witnessed by `exists_fullKrawtchoukPseudoprobDimFeasible_not_fullKrawtchoukLPFeasible` using the
point mass on $\mathrm{span}\{(1, 0, 0)\}$. Adding the subspace distance hypothesis restores the
converse in `fullKrawtchoukLP_of_fullKrawtchoukPseudoprobDim`; exact completeness in Section 4.2
uses only the forward direction and is unaffected.
-/

public section

namespace Papers.arxiv_2211_01248

open TauCeti

/-! ### 1. Hierarchy Inclusions and First-Coordinate Objective Identity -/

section HierarchyRelationsAndObjective

private theorem tupleSpan_neg {F : Type*} [Field F] {n ℓ : ℕ} (x : Fin ℓ → Fin n → F) :
    tupleSpan (-x) = tupleSpan x :=
  le_antisymm
    (tupleSpan_le_iff.mpr fun j ↦ by
      simpa using Submodule.neg_mem _ (tupleSpan_le_iff.mp (le_refl (tupleSpan x)) j))
    (tupleSpan_le_iff.mpr fun j ↦ by
      simpa using Submodule.neg_mem _ (tupleSpan_le_iff.mp (le_refl (tupleSpan (-x))) j))

private theorem sum_subspacesGe_eq_ite {F : Type*} [Field F] [Fintype F] {n : ℕ} {M : Type*}
    [AddCommMonoid M] (S : LinearCode F (Fin n)) (g : LinearCode F (Fin n) → M) :
    ∑ T ∈ subspacesGe S, g T =
      ∑ T : LinearCode F (Fin n), by classical exact if S ≤ T then g T else 0 := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (subspacesGe S))]
  · exact Finset.sum_congr rfl fun T hT ↦ by simp [mem_subspacesGe.mp hT]
  · intro T _ hT; simp [mem_subspacesGe.not.mp hT]

private theorem sum_ite_mem_subspace {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S : LinearCode F (Fin n)) (c : ℝ) :
    (∑ v : Fin n → F, by classical exact if v ∈ S then c else 0) = (Nat.card S : ℝ) * c := by
  classical
  rw [← Finset.sum_filter,
    Finset.sum_subtype (p := (· ∈ S)) _ (fun _ ↦ Finset.mem_filter_univ _), Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- Every feasible solution of $\mathrm{PartialKrawtchoukLP}$ is $\mathrm{GL}_\ell(F)$-invariant. -/
theorem IsPartialKrawtchoukLPFeasible.isGLInvariant {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n ℓ d : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ}
    (ha : IsPartialKrawtchoukLPFeasible d a) :
    IsGLInvariant a := by
  rw [isPartialKrawtchoukLPFeasible_def] at ha
  exact isGLInvariant_iff_tupleSpan.mpr ha.2.2.2.1

/-- Every feasible solution of $\mathrm{FullKrawtchoukLP}$ is $\mathrm{GL}_\ell(F)$-invariant. -/
theorem IsFullKrawtchoukLPFeasible.isGLInvariant {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n ℓ d : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ}
    (ha : IsFullKrawtchoukLPFeasible d a) :
    IsGLInvariant a := by
  rw [isFullKrawtchoukLPFeasible_def] at ha
  exact isGLInvariant_iff_tupleSpan.mpr ha.2.2.2.1

/-- Every feasible solution of $\mathrm{PartialKrawtchoukLP}$ is feasible for the full-Fourier
relaxation $\mathrm{FullKrawtchoukLP}$. -/
theorem IsPartialKrawtchoukLPFeasible.to_fullKrawtchoukLPFeasible {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {n ℓ d : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ}
    (ha : IsPartialKrawtchoukLPFeasible d a) :
    IsFullKrawtchoukLPFeasible d a := by
  rw [isPartialKrawtchoukLPFeasible_def] at ha
  rw [isFullKrawtchoukLPFeasible_def]
  rcases ha with ⟨ha0, hdist, hpart, hspan, hnonneg⟩
  refine ⟨ha0, hdist, fun α ↦ ?_, hspan, hnonneg⟩
  have hbasis : ∀ x : Fin ℓ → Fin n → F,
      partialFourierBasis Finset.univ α x = tupleFourierChar α x :=
    fun x ↦ by simp [partialFourierBasis_def, tupleFourierChar_def]
  simpa [hbasis] using hpart Finset.univ α

/-- Feasibility for $\mathrm{FullKrawtchoukLP}$ is equivalent to feasibility for the unsymmetrized
$\mathrm{KrawtchoukLP}$ together with $\mathrm{GL}_\ell(F)$-invariance. -/
theorem isFullKrawtchoukLPFeasible_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n ℓ d : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} :
    IsFullKrawtchoukLPFeasible d a ↔ IsKrawtchoukLPFeasible d a ∧ IsGLInvariant a := by
  rw [isFullKrawtchoukLPFeasible_def, isKrawtchoukLPFeasible_def, isGLInvariant_iff_tupleSpan]
  refine ⟨fun ⟨ha0, hdist, hfour, hspan, hnonneg⟩ ↦
      ⟨⟨ha0, hdist, hfour, fun x ↦ hspan x (-x) (tupleSpan_neg x).symm, hnonneg⟩, hspan⟩,
    fun ⟨⟨ha0, hdist, hfour, _, hnonneg⟩, hspan⟩ ↦ ⟨ha0, hdist, hfour, hspan, hnonneg⟩⟩

/-- Whenever $\ell \ge 1$ or $n = 0$, the span of the first-coordinate tuple
$(x_1, 0, \dots, 0) \in (F^n)^\ell$ is contained in $T$ if and only if $x_1 \in T$. -/
theorem tupleSpan_firstCoordWord_le_iff {F : Type*} [Field F] {n ℓ : ℕ}
    (h : 1 ≤ ℓ ∨ n = 0) (x₁ : Fin n → F) (T : LinearCode F (Fin n)) :
    tupleSpan (firstCoordWord ℓ x₁) ≤ T ↔ x₁ ∈ T := by
  rw [tupleSpan_le_iff]
  refine ⟨fun hall ↦ ?_, fun hx₁ j ↦ ?_⟩
  · rcases h with hℓ | rfl
    · simpa using hall ⟨0, hℓ⟩
    · rw [Subsingleton.elim x₁ 0]
      exact T.zero_mem
  · rw [firstCoordWord_apply]
    split_ifs
    · exact hx₁
    · exact T.zero_mem

private theorem partialKrawtchoukLPObj_upperSubspaceSum_aux {F : Type*} [Field F] [Fintype F]
    {n ℓ : ℕ} (h : 1 ≤ ℓ ∨ n = 0) (p : LinearCode F (Fin n) → ℝ) :
    partialKrawtchoukLPObj (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) =
      partialKrawtchoukPseudoprobObj p := by
  classical
  rw [partialKrawtchoukLPObj_def, partialKrawtchoukPseudoprobObj_def]
  simp_rw [upperSubspaceSum_apply, sum_subspacesGe_eq_ite, tupleSpan_firstCoordWord_le_iff h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ ↦ sum_ite_mem_subspace S (p S)

/-- For $\ell \ge 1$, the first-coordinate LP objective of an upper-set subspace sum
$x \mapsto \sum_{T \ge \mathrm{span}(x)} p(T)$ equals $\sum_{S \le F^n} |S|\,p(S)$. -/
theorem partialKrawtchoukLPObj_upperSubspaceSum_of_pos {F : Type*} [Field F] [Fintype F]
    {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : LinearCode F (Fin n) → ℝ) :
    partialKrawtchoukLPObj (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) =
      partialKrawtchoukPseudoprobObj p :=
  partialKrawtchoukLPObj_upperSubspaceSum_aux (Or.inl hℓ) p

/-- For $\ell \ge n$, the first-coordinate LP objective of an upper-set subspace sum
$x \mapsto \sum_{T \ge \mathrm{span}(x)} p(T)$ equals $\sum_{S \le F^n} |S|\,p(S)$. -/
theorem partialKrawtchoukLPObj_upperSubspaceSum {F : Type*} [Field F] [Fintype F]
    {n ℓ : ℕ} (hℓ : n ≤ ℓ) (p : LinearCode F (Fin n) → ℝ) :
    partialKrawtchoukLPObj (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) =
      partialKrawtchoukPseudoprobObj p :=
  partialKrawtchoukLPObj_upperSubspaceSum_aux (by omega) p

/-- For $\ell \ge n$, the first-coordinate LP objective of the true tuple solution $a^{\mathcal{C}}$
equals $|\mathcal{C}|$. -/
theorem partialKrawtchoukLPObj_trueSolution_of_le {F : Type*} [Field F] [Fintype F]
    {n ℓ : ℕ} {C : LinearCode F (Fin n)} (hℓ : n ≤ ℓ) :
    partialKrawtchoukLPObj (trueSolution C ℓ) = Nat.card C := by
  have htrue : trueSolution C ℓ =
      fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum (subspacePointMass C) (tupleSpan x) := by
    ext x
    rw [upperSubspaceSum_eq_sum_subspaceTrueSolution,
      Finset.sum_eq_single C (fun _ _ hne ↦ by simp [hne])
        (fun hnot ↦ absurd (Finset.mem_univ C) hnot),
      subspacePointMass_self, one_mul, subspaceTrueSolution_tupleSpan]
  rw [htrue, partialKrawtchoukLPObj_upperSubspaceSum hℓ, partialKrawtchoukPseudoprobObj_pointMass]

end HierarchyRelationsAndObjective

/-! ### 2. Dimension-Weakened Pseudoprobability Reformulation of $\mathrm{FullKrawtchoukLP}$ -/

section FullKrawtchoukPseudoprob

/-- For $\ell \ge n$, every feasible solution $a$ of $\mathrm{FullKrawtchoukLP}$ induces via
subspace Möbius inversion a feasible solution of the distance-constrained Krawtchouk
pseudoprobability LP with identical first-coordinate objective value. -/
theorem krawtchoukPseudoprobOrig_of_fullKrawtchoukLP {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (hℓ : n ≤ ℓ)
    (ha : IsFullKrawtchoukLPFeasible d a) :
    IsKrawtchoukPseudoprobOrigFeasible d ℓ
      (moebiusSubspaceTransform (subspaceValOfTuple hℓ a)) ∧
    partialKrawtchoukPseudoprobObj
      (moebiusSubspaceTransform (subspaceValOfTuple hℓ a)) = partialKrawtchoukLPObj a ∧
    ∀ x : Fin ℓ → Fin n → F,
      a x = upperSubspaceSum (moebiusSubspaceTransform (subspaceValOfTuple hℓ a))
        (tupleSpan x) := by
  obtain ⟨hkraw, hinv⟩ := isFullKrawtchoukLPFeasible_iff.mp ha
  obtain ⟨horig, -, hax⟩ := krawtchoukPseudoprobOrig_of_krawtchoukLP hℓ hkraw hinv
  refine ⟨horig, ?_, hax⟩
  rw [← partialKrawtchoukLPObj_upperSubspaceSum hℓ]
  exact congrArg partialKrawtchoukLPObj (funext fun x ↦ (hax x).symm)

/-- For $\ell \ge n$, every feasible solution $a$ of $\mathrm{FullKrawtchoukLP}$ induces via
subspace Möbius inversion a feasible solution of the dimension-weakened full-Fourier
pseudoprobability program with the same objective value. -/
theorem fullKrawtchoukPseudoprobDim_of_fullKrawtchoukLP {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (hℓ : n ≤ ℓ)
    (ha : IsFullKrawtchoukLPFeasible d a) :
    IsFullKrawtchoukPseudoprobDimFeasible d ℓ
      (moebiusSubspaceTransform (subspaceValOfTuple hℓ a)) ∧
    partialKrawtchoukPseudoprobObj
      (moebiusSubspaceTransform (subspaceValOfTuple hℓ a)) = partialKrawtchoukLPObj a ∧
    ∀ x : Fin ℓ → Fin n → F,
      a x = upperSubspaceSum (moebiusSubspaceTransform (subspaceValOfTuple hℓ a))
        (tupleSpan x) := by
  obtain ⟨horig, hobj, hax⟩ := krawtchoukPseudoprobOrig_of_fullKrawtchoukLP hℓ ha
  rw [isFullKrawtchoukPseudoprobDimFeasible_def]
  exact ⟨horig.to_dimFeasible, hobj, hax⟩

private theorem isFullKrawtchoukLPFeasible_of_dimFeasible_of_dist {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsFullKrawtchoukPseudoprobDimFeasible d ℓ p)
    (hdist : ∀ S : LinearCode F (Fin n),
      (∃ w ∈ S, 1 ≤ hammingNorm w ∧ hammingNorm w < d) → p S = 0) :
    IsFullKrawtchoukLPFeasible d
      (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) := by
  rw [isFullKrawtchoukPseudoprobDimFeasible_def, isKrawtchoukPseudoprobDimFeasible_def] at hp
  have horig : IsKrawtchoukPseudoprobOrigFeasible d ℓ p := by
    rw [isKrawtchoukPseudoprobOrigFeasible_def]
    exact ⟨hp.1, hdist, hp.2.2.1, hp.2.2.2⟩
  obtain ⟨hkraw, hinv, -⟩ := krawtchoukLP_of_krawtchoukPseudoprobOrig (ℓ := ℓ) horig
  exact isFullKrawtchoukLPFeasible_iff.mpr ⟨hkraw, hinv⟩

/-- For $\ell \ge 1$, any feasible solution $p$ of the dimension-weakened full-Fourier
pseudoprobability program satisfying the subspace distance constraint lifts via upper-set summation
to a feasible solution of $\mathrm{FullKrawtchoukLP}$ with the same objective value. -/
theorem fullKrawtchoukLP_of_fullKrawtchoukPseudoprobDim_of_pos {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ} (hℓ : 1 ≤ ℓ)
    (hp : IsFullKrawtchoukPseudoprobDimFeasible d ℓ p)
    (hdist : ∀ S : LinearCode F (Fin n),
      (∃ w ∈ S, 1 ≤ hammingNorm w ∧ hammingNorm w < d) → p S = 0) :
    IsFullKrawtchoukLPFeasible d
      (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) ∧
    partialKrawtchoukLPObj
      (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) =
      partialKrawtchoukPseudoprobObj p :=
  ⟨isFullKrawtchoukLPFeasible_of_dimFeasible_of_dist hp hdist,
    partialKrawtchoukLPObj_upperSubspaceSum_of_pos hℓ p⟩

/-- Repaired converse of the dimension-weakened pseudoprobability reformulation: for $\ell \ge n$,
any feasible solution $p$ of `IsFullKrawtchoukPseudoprobDimFeasible` satisfying the subspace
distance constraint lifts via upper-set summation to a feasible solution of
$\mathrm{FullKrawtchoukLP}$ with identical objective value. -/
theorem fullKrawtchoukLP_of_fullKrawtchoukPseudoprobDim {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ} (hℓ : n ≤ ℓ)
    (hp : IsFullKrawtchoukPseudoprobDimFeasible d ℓ p)
    (hdist : ∀ S : LinearCode F (Fin n),
      (∃ w ∈ S, 1 ≤ hammingNorm w ∧ hammingNorm w < d) → p S = 0) :
    IsFullKrawtchoukLPFeasible d
      (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) ∧
    partialKrawtchoukLPObj
      (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) =
      partialKrawtchoukPseudoprobObj p :=
  ⟨isFullKrawtchoukLPFeasible_of_dimFeasible_of_dist hp hdist,
    partialKrawtchoukLPObj_upperSubspaceSum hℓ p⟩

/-- Genuine-carrier counterexample on $F = \mathbb{F}_2$, $n = 3$, $d = 2$, $\ell = 3$ ($k_0 = 2$):
the point mass on the $1$-dimensional weight-$1$ line
$\mathrm{span}\{(1, 0, 0)\} \le \mathbb{F}_2^3$ is feasible for
`IsFullKrawtchoukPseudoprobDimFeasible 2 3`, whereas its upper-set lift violates the distance
constraint of `IsFullKrawtchoukLPFeasible 2`. -/
theorem exists_fullKrawtchoukPseudoprobDimFeasible_not_fullKrawtchoukLPFeasible :
    ∃ p : LinearCode (ZMod 2) (Fin 3) → ℝ,
      IsFullKrawtchoukPseudoprobDimFeasible 2 3 p ∧
      ¬ IsFullKrawtchoukLPFeasible 2
        (fun x : Fin 3 → Fin 3 → ZMod 2 ↦ upperSubspaceSum p (tupleSpan x)) := by
  let e₀ : Fin 3 → ZMod 2 := fun i ↦ if (i : ℕ) = 0 then 1 else 0
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have : (1 : ZMod 2) = 0 := congrFun h0 0
    exact one_ne_zero this
  let S₁ : LinearCode (ZMod 2) (Fin 3) := Submodule.span (ZMod 2) {e₀}
  have hdim_le : Module.finrank (ZMod 2) S₁ ≤ maxLinearCodeDim (ZMod 2) 3 2 := by
    rw [finrank_span_singleton he₀_ne, maxLinearCodeDim_zmod2_three_two]
    decide
  refine ⟨subspacePointMass S₁, ?_, fun hfull ↦ ?_⟩
  · rw [isFullKrawtchoukPseudoprobDimFeasible_def]
    exact isKrawtchoukPseudoprobDimFeasible_pointMass hdim_le
  · rw [isFullKrawtchoukLPFeasible_def] at hfull
    let x : Fin 3 → Fin 3 → ZMod 2 := firstCoordWord 3 e₀
    have he₀_span : e₀ ∈ tupleSpan x := by
      have hx0 : x 0 = e₀ := by simp [x]
      rw [← hx0]
      exact tupleSpan_le_iff.mp (le_refl (tupleSpan x)) 0
    have hwt : hammingNorm e₀ = 1 := by decide
    have hzero : upperSubspaceSum (subspacePointMass S₁) (tupleSpan x) = 0 :=
      hfull.2.1 x ⟨e₀, he₀_span, by omega, by omega⟩
    have hspan_le : tupleSpan x ≤ S₁ :=
      (tupleSpan_firstCoordWord_le_iff (Or.inl (by decide)) e₀ S₁).mpr
        (Submodule.mem_span_singleton_self e₀)
    have hone : upperSubspaceSum (subspacePointMass S₁) (tupleSpan x) = 1 := by
      rw [upperSubspaceSum_apply]
      exact (Finset.sum_eq_single S₁ (fun _ _ hne ↦ subspacePointMass_of_ne hne)
        (fun hnot ↦ absurd (mem_subspacesGe.mpr hspan_le) hnot)).trans (subspacePointMass_self S₁)
    linarith

end FullKrawtchoukPseudoprob

/-! ### 3. Partial Fourier Subspace Sums and Exact Pseudoprobability Equivalence -/

section PartialFourierAndEquivalence

/-- Summing the partial Fourier tensor basis function $\theta_{\mathcal{I}, \alpha}$ over all
$\ell$-tuples $x \in S^\ell$ gives $|S|^{|\mathcal{I}|} \prod_{j \notin \mathcal{I}}
\mathbf{1}[\alpha_j \in S]$ when $S \le \mathrm{span}(\alpha_i : i \in \mathcal{I})^\perp$ and
$0$ otherwise. -/
theorem sum_partialFourierBasis_subspace {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n ℓ : ℕ} (I : Finset (Fin ℓ)) (α : Fin ℓ → Fin n → F) (S : LinearCode F (Fin n)) :
    ∑ x ∈ (by classical exact Finset.univ.filter (fun x : Fin ℓ → Fin n → F ↦ tupleSpan x ≤ S)),
      partialFourierBasis I α x =
      by classical
        exact if S ≤ (subsetTupleSpan I α).euclideanDual
          then (Nat.card S : ℂ) ^ I.card *
            ∏ j ∈ Finset.univ \ I, (if α j ∈ S then (1 : ℂ) else 0)
          else 0 := by
  classical
  let e : (Fin ℓ → S) ≃ {x : Fin ℓ → Fin n → F // tupleSpan x ≤ S} :=
    { toFun := fun y ↦ ⟨fun j ↦ (y j : Fin n → F), tupleSpan_le_iff.mpr fun j ↦ (y j).2⟩
      invFun := fun x j ↦ ⟨x.1 j, tupleSpan_le_iff.mp x.2 j⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Finset.sum_subtype (p := fun x ↦ tupleSpan x ≤ S) _ (fun _ ↦ Finset.mem_filter_univ _),
    ← e.sum_comp]
  simp only [e, Equiv.coe_fn_mk, partialFourierBasis_def]
  rw [← Fintype.prod_sum (fun i (c : S) ↦ partialFourierFactor I α i (c : Fin n → F)),
    ← Finset.prod_sdiff (Finset.subset_univ I), mul_comm]
  have hchar : ∀ i ∈ I, ∑ c : S, partialFourierFactor I α i (c : Fin n → F) =
      if α i ∈ S.euclideanDual then (Nat.card S : ℂ) else 0 := by
    intro i hi
    simp_rw [partialFourierFactor_of_mem hi, fourierChar_def, dotProduct_comm (α i)]
    rw [Submodule.sum_addChar_dotProduct
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F) (α i), Nat.card_eq_fintype_card]
  have hind : ∀ j ∈ Finset.univ \ I, ∑ c : S, partialFourierFactor I α j (c : Fin n → F) =
      if α j ∈ S then (1 : ℂ) else 0 := by
    intro j hj
    have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
    simp_rw [partialFourierFactor_of_notMem hjI, wordIndicator_def]
    by_cases hα : α j ∈ S
    · rw [Finset.sum_eq_single ⟨α j, hα⟩]
      · simp [hα]
      · intro c _ hc
        have hval : (c : Fin n → F) ≠ α j := fun h ↦ hc (Subtype.ext h)
        simp [hval]
      · simp
    · rw [Finset.sum_eq_zero fun c _ ↦ by
        have hval : (c : Fin n → F) ≠ α j := fun h ↦ hα (h ▸ c.2)
        simp [hval]]
      simp [hα]
  rw [Finset.prod_congr rfl hchar, Finset.prod_congr rfl hind]
  have hdual : S ≤ (subsetTupleSpan I α).euclideanDual ↔ ∀ i ∈ I, α i ∈ S.euclideanDual := by
    rw [Submodule.le_euclideanDual_comm, subsetTupleSpan_le_iff]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h' ↦ absurd (hdual.mp h i hi) h',
      Finset.prod_const]
  · rw [hdual] at h
    push Not at h
    obtain ⟨i, hi, hni⟩ := h
    rw [Finset.prod_eq_zero hi (ite_eq_right_iff.mpr fun h' ↦ absurd h' hni), zero_mul]

/-- Interval-indicator form of `sum_partialFourierBasis_subspace`: the sum over $x \in S^\ell$ of
$\theta_{\mathcal{I}, \alpha}(x)$ equals $|S|^{|\mathcal{I}|}$ when
$\mathrm{span}(\alpha_j : j \notin \mathcal{I}) \le S \le
\mathrm{span}(\alpha_i : i \in \mathcal{I})^\perp$ and $0$ otherwise. -/
theorem sum_partialFourierBasis_subspace_iff_Icc {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n ℓ : ℕ} (I : Finset (Fin ℓ)) (α : Fin ℓ → Fin n → F)
    (S : LinearCode F (Fin n)) :
    ∑ x ∈ (by classical exact Finset.univ.filter (fun x : Fin ℓ → Fin n → F ↦ tupleSpan x ≤ S)),
      partialFourierBasis I α x =
      by classical
        exact if subsetTupleSpan (Finset.univ \ I) α ≤ S ∧ S ≤ (subsetTupleSpan I α).euclideanDual
          then (Nat.card S : ℂ) ^ I.card
          else 0 := by
  classical
  rw [sum_partialFourierBasis_subspace]
  by_cases hU : S ≤ (subsetTupleSpan I α).euclideanDual
  · by_cases hT : subsetTupleSpan (Finset.univ \ I) α ≤ S
    · have hall := subsetTupleSpan_le_iff.mp hT
      rw [Finset.prod_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h' ↦ absurd (hall j hj) h']
      simp [hT, hU]
    · simp only [hU, hT, false_and, ↓reduceIte]
      rw [subsetTupleSpan_le_iff] at hT
      push Not at hT
      obtain ⟨j, hj, hnj⟩ := hT
      rw [Finset.prod_eq_zero hj (ite_eq_right_iff.mpr fun h' ↦ absurd h' hnj), mul_zero]
  · simp [hU]

private theorem partialFourierSum_upperSubspaceSum {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n ℓ : ℕ} (p : LinearCode F (Fin n) → ℝ) (I : Finset (Fin ℓ))
    (α : Fin ℓ → Fin n → F) :
    ∑ x : Fin ℓ → Fin n → F,
      (upperSubspaceSum p (tupleSpan x) : ℂ) * partialFourierBasis I α x =
      ((∑ S ∈ subspacesIcc (subsetTupleSpan (Finset.univ \ I) α)
          (subsetTupleSpan I α).euclideanDual,
        (Nat.card S : ℝ) ^ I.card * p S : ℝ) : ℂ) := by
  classical
  simp_rw [upperSubspaceSum_apply, Complex.ofReal_sum, Finset.sum_mul, sum_subspacesGe_eq_ite]
  rw [Finset.sum_comm]
  have hinner : ∀ S : LinearCode F (Fin n),
      (∑ x : Fin ℓ → Fin n → F,
        if tupleSpan x ≤ S then (p S : ℂ) * partialFourierBasis I α x else 0) =
      if subsetTupleSpan (Finset.univ \ I) α ≤ S ∧ S ≤ (subsetTupleSpan I α).euclideanDual
      then (((Nat.card S : ℝ) ^ I.card * p S : ℝ) : ℂ) else 0 := by
    intro S
    rw [← Finset.sum_filter, ← Finset.mul_sum, sum_partialFourierBasis_subspace_iff_Icc]
    split_ifs <;> simp [mul_comm]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext S; simp) fun _ _ ↦ rfl

private theorem finrank_subsetTupleSpan_le_card {F : Type*} [Field F] {n ℓ : ℕ}
    (I : Finset (Fin ℓ)) (α : Fin ℓ → Fin n → F) :
    Module.finrank F (subsetTupleSpan I α) ≤ I.card := by
  classical
  have hspan : subsetTupleSpan I α =
      Submodule.span F ((I.image α : Finset (Fin n → F)) : Set (Fin n → F)) := by
    rw [subsetTupleSpan_def, Finset.coe_image]
  rw [hspan]
  exact (finrank_span_le_card _).trans (by simp [Finset.card_image_le])

private theorem exists_subsetTupleSpan_eq {F : Type*} [Field F] {n ℓ : ℕ}
    (T U : LinearCode F (Fin n)) (r : ℕ)
    (hnU : n - Module.finrank F U ≤ r) (hrℓ : r ≤ ℓ) (hT : Module.finrank F T ≤ ℓ - r) :
    ∃ (I : Finset (Fin ℓ)) (α : Fin ℓ → Fin n → F),
      I.card = r ∧
      (subsetTupleSpan I α).euclideanDual = U ∧
      subsetTupleSpan (Finset.univ \ I) α = T := by
  let I : Finset (Fin ℓ) := Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℕ) < r)
  have hI_card : I.card = r := by
    let emb : Fin r ↪ Fin ℓ := ⟨fun i ↦ ⟨i.1, i.2.trans_le hrℓ⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hmap : I = Finset.univ.map emb := by
      ext j
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hU_dual_dim : Module.finrank F U.euclideanDual ≤ r := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual U
    rw [Fintype.card_fin] at hsum
    omega
  let bU := Module.finBasis F U.euclideanDual
  let bT := Module.finBasis F T
  let α : Fin ℓ → Fin n → F := fun j ↦
    if (j : ℕ) < r then
      if hjU : (j : ℕ) < Module.finrank F U.euclideanDual then (bU ⟨j, hjU⟩ : Fin n → F) else 0
    else
      if hjT : (j : ℕ) - r < Module.finrank F T then (bT ⟨(j : ℕ) - r, hjT⟩ : Fin n → F) else 0
  have hspanI : subsetTupleSpan I α = U.euclideanDual := by
    refine le_antisymm (subsetTupleSpan_le_iff.mpr fun j hj ↦ ?_) fun v hv ↦ ?_
    · have hjr : (j : ℕ) < r := (Finset.mem_filter.mp hj).2
      dsimp only [α]
      simp only [hjr, ↓reduceIte]
      split_ifs with hjU
      · exact (bU ⟨j, hjU⟩).2
      · exact U.euclideanDual.zero_mem
    · have hval := congrArg U.euclideanDual.subtype (bU.sum_repr ⟨v, hv⟩).symm
      rw [map_sum] at hval
      rw [show v = U.euclideanDual.subtype ⟨v, hv⟩ from rfl, hval]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      let j : Fin ℓ := ⟨i.1, (i.2.trans_le hU_dual_dim).trans_le hrℓ⟩
      have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2.trans_le hU_dual_dim⟩
      have hαj : α j = (bU i : Fin n → F) := by
        dsimp only [α, j]
        simp [i.2.trans_le hU_dual_dim, i.2]
      rw [Submodule.coe_subtype, ← hαj]
      exact subsetTupleSpan_le_iff.mp (le_refl (subsetTupleSpan I α)) j hjI
  have hspanCompl : subsetTupleSpan (Finset.univ \ I) α = T := by
    refine le_antisymm (subsetTupleSpan_le_iff.mpr fun j hj ↦ ?_) fun v hv ↦ ?_
    · have hjr : ¬ (j : ℕ) < r := by
        simpa [I] using (Finset.mem_sdiff.mp hj).2
      dsimp only [α]
      simp only [hjr, ↓reduceIte]
      split_ifs with hjT
      · exact (bT ⟨(j : ℕ) - r, hjT⟩).2
      · exact T.zero_mem
    · have hval := congrArg T.subtype (bT.sum_repr ⟨v, hv⟩).symm
      rw [map_sum] at hval
      rw [show v = T.subtype ⟨v, hv⟩ from rfl, hval]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      let j : Fin ℓ := ⟨r + i.1, by have := i.2; omega⟩
      have hjr : ¬ (j : ℕ) < r := by dsimp [j]; omega
      have hjCompl : j ∈ Finset.univ \ I := by
        simp [I, hjr]
      have hαj : α j = (bT i : Fin n → F) := by
        dsimp only [α, j]
        simp [i.2]
      rw [Submodule.coe_subtype, ← hαj]
      exact subsetTupleSpan_le_iff.mp (le_refl (subsetTupleSpan (Finset.univ \ I) α)) j hjCompl
  refine ⟨I, α, hI_card, ?_, hspanCompl⟩
  rw [hspanI, Submodule.euclideanDual_euclideanDual]

/-- For $\ell \ge n$, every feasible solution $a$ of $\mathrm{PartialKrawtchoukLP}$ induces via
subspace Möbius inversion a feasible solution of the distance-constrained partial-Fourier
pseudoprobability program with identical objective value. -/
theorem partialKrawtchoukPseudoprobOrig_of_partialKrawtchoukLP {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (hℓ : n ≤ ℓ)
    (ha : IsPartialKrawtchoukLPFeasible d a) :
    IsPartialKrawtchoukPseudoprobOrigFeasible d ℓ
      (moebiusSubspaceTransform (subspaceValOfTuple hℓ a)) ∧
    partialKrawtchoukPseudoprobObj
      (moebiusSubspaceTransform (subspaceValOfTuple hℓ a)) = partialKrawtchoukLPObj a ∧
    ∀ x : Fin ℓ → Fin n → F,
      a x = upperSubspaceSum (moebiusSubspaceTransform (subspaceValOfTuple hℓ a))
        (tupleSpan x) := by
  let p := moebiusSubspaceTransform (subspaceValOfTuple hℓ a)
  obtain ⟨horig, hobj, hax⟩ :=
    krawtchoukPseudoprobOrig_of_fullKrawtchoukLP hℓ ha.to_fullKrawtchoukLPFeasible
  rw [isKrawtchoukPseudoprobOrigFeasible_def] at horig
  rw [isPartialKrawtchoukLPFeasible_def] at ha
  refine ⟨?_, hobj, hax⟩
  rw [isPartialKrawtchoukPseudoprobOrigFeasible_def]
  refine ⟨horig.1, horig.2.1, fun T U r _ hnU hrℓ hT ↦ ?_, horig.2.2.2⟩
  obtain ⟨I, α, hI_card, hU_eq, hT_eq⟩ := exists_subsetTupleSpan_eq T U r hnU hrℓ hT
  have hre := congrArg Complex.re (partialFourierSum_upperSubspaceSum p I α)
  rw [Complex.ofReal_re, hT_eq, hU_eq, hI_card] at hre
  have hax' : ∀ x : Fin ℓ → Fin n → F, upperSubspaceSum p (tupleSpan x) = a x :=
    fun x ↦ (hax x).symm
  simp_rw [hax'] at hre
  exact hre ▸ ha.2.2.1 I α

/-- Every feasible solution $p$ of the distance-constrained partial-Fourier pseudoprobability
program lifts via upper-set summation to a feasible solution of $\mathrm{PartialKrawtchoukLP}$. -/
theorem isPartialKrawtchoukLPFeasible_of_partialKrawtchoukPseudoprobOrig {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsPartialKrawtchoukPseudoprobOrigFeasible d ℓ p) :
    IsPartialKrawtchoukLPFeasible d
      (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) := by
  rw [isPartialKrawtchoukPseudoprobOrigFeasible_def] at hp
  rcases hp with ⟨hsum1, hdist, hpart, hnonneg⟩
  rw [isPartialKrawtchoukLPFeasible_def]
  refine ⟨?_, ?_, ?_, fun x y hxy ↦ by rw [hxy],
      fun x ↦ by rw [upperSubspaceSum_apply]; exact hnonneg (tupleSpan x)⟩
  · have hbot : subspacesGe (⊥ : LinearCode F (Fin n)) = Finset.univ := by ext S; simp
    rw [tupleSpan_zero, upperSubspaceSum_apply, hbot, hsum1]
  · intro x ⟨w, hw, hw1, hwd⟩
    rw [upperSubspaceSum_apply]
    exact Finset.sum_eq_zero fun T hT ↦ hdist T ⟨w, mem_subspacesGe.mp hT hw, hw1, hwd⟩
  · intro I α
    have hre := congrArg Complex.re (partialFourierSum_upperSubspaceSum p I α)
    rw [Complex.ofReal_re] at hre
    rw [hre]
    let T := subsetTupleSpan (Finset.univ \ I) α
    let U := (subsetTupleSpan I α).euclideanDual
    by_cases hTU : T ≤ U
    · have hrℓ : I.card ≤ ℓ := (Finset.card_le_univ I).trans_eq (Fintype.card_fin ℓ)
      have hnU : n - Module.finrank F U ≤ I.card := by
        have hsum := Submodule.finrank_add_finrank_euclideanDual (subsetTupleSpan I α)
        rw [Fintype.card_fin] at hsum
        change Module.finrank F (subsetTupleSpan I α) + Module.finrank F U = n at hsum
        have hle := finrank_subsetTupleSpan_le_card I α
        omega
      have hT_dim : Module.finrank F T ≤ ℓ - I.card :=
        (finrank_subsetTupleSpan_le_card (Finset.univ \ I) α).trans_eq <| by
          simp [Finset.card_sdiff]
      exact hpart T U I.card hTU hnU hrℓ hT_dim
    · have hemp : subspacesIcc T U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        rcases mem_subspacesIcc.mp hS with ⟨hTS, hSU⟩
        exact hTU (hTS.trans hSU)
      rw [hemp, Finset.sum_empty]

/-- For $\ell \ge 1$, every feasible solution $p$ of the distance-constrained partial-Fourier
pseudoprobability program lifts via upper-set summation to a feasible solution of
$\mathrm{PartialKrawtchoukLP}$ with identical objective value. -/
theorem partialKrawtchoukLP_of_partialKrawtchoukPseudoprobOrig_of_pos {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ} (hℓ : 1 ≤ ℓ)
    (hp : IsPartialKrawtchoukPseudoprobOrigFeasible d ℓ p) :
    IsPartialKrawtchoukLPFeasible d
      (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) ∧
    partialKrawtchoukLPObj
      (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) =
      partialKrawtchoukPseudoprobObj p :=
  ⟨isPartialKrawtchoukLPFeasible_of_partialKrawtchoukPseudoprobOrig hp,
    partialKrawtchoukLPObj_upperSubspaceSum_of_pos hℓ p⟩

/-- For $\ell \ge n$, every feasible solution $p$ of the distance-constrained partial-Fourier
pseudoprobability program lifts via upper-set summation to a feasible solution of
$\mathrm{PartialKrawtchoukLP}$ with identical objective value. -/
theorem partialKrawtchoukLP_of_partialKrawtchoukPseudoprobOrig {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ} (hℓ : n ≤ ℓ)
    (hp : IsPartialKrawtchoukPseudoprobOrigFeasible d ℓ p) :
    IsPartialKrawtchoukLPFeasible d
      (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) ∧
    partialKrawtchoukLPObj
      (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) =
      partialKrawtchoukPseudoprobObj p :=
  ⟨isPartialKrawtchoukLPFeasible_of_partialKrawtchoukPseudoprobOrig hp,
    partialKrawtchoukLPObj_upperSubspaceSum hℓ p⟩

end PartialFourierAndEquivalence

/-! ### 4. Exact Completeness and Integrality at Level $\ell \ge n$ -/

section ExactCompleteness

/-- For $\ell \ge 1$, the optimal value of $\mathrm{PartialKrawtchoukLP}$ is at least
$A_q^{\mathrm{Lin}}(n, d)$. -/
theorem maxLinearCodeSize_le_partialKrawtchoukLPVal_of_pos {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (maxLinearCodeSize F n d : ℝ) ≤ partialKrawtchoukLPVal F n d ℓ := by
  obtain ⟨C, hC_dist, hC_dim⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
  have hcard : Nat.card C = maxLinearCodeSize F n d := by
    rw [natCard_linearCode, hC_dim, maxLinearCodeSize_eq_pow_maxLinearCodeDim]
  rw [partialKrawtchoukLPVal_def]
  refine le_csSup (bddAbove_partialKrawtchoukLP F n d ℓ)
    ⟨trueSolution C ℓ, hC_dist.isPartialKrawtchoukLPFeasible_trueSolution, ?_⟩
  rw [partialKrawtchoukLPObj_trueSolution hℓ, hcard]

/-- For $\ell \ge n$, the optimal value of $\mathrm{PartialKrawtchoukLP}$ is at least
$A_q^{\mathrm{Lin}}(n, d)$. -/
theorem maxLinearCodeSize_le_partialKrawtchoukLPVal {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} (hℓ : n ≤ ℓ) :
    (maxLinearCodeSize F n d : ℝ) ≤ partialKrawtchoukLPVal F n d ℓ := by
  obtain ⟨C, hC_dist, hC_dim⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
  have hcard : Nat.card C = maxLinearCodeSize F n d := by
    rw [natCard_linearCode, hC_dim, maxLinearCodeSize_eq_pow_maxLinearCodeDim]
  rw [partialKrawtchoukLPVal_def]
  refine le_csSup (bddAbove_partialKrawtchoukLP F n d ℓ)
    ⟨trueSolution C ℓ, hC_dist.isPartialKrawtchoukLPFeasible_trueSolution, ?_⟩
  rw [partialKrawtchoukLPObj_trueSolution_of_le hℓ, hcard]

/-- Because $\mathrm{FullKrawtchoukLP}$ drops the non-full partial Fourier constraints, its optimal
value is at least that of $\mathrm{PartialKrawtchoukLP}$. -/
theorem partialKrawtchoukLPVal_le_fullKrawtchoukLPVal {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} :
    partialKrawtchoukLPVal F n d ℓ ≤ fullKrawtchoukLPVal F n d ℓ := by
  rw [partialKrawtchoukLPVal_def, fullKrawtchoukLPVal_def]
  have hne : {v : ℝ | ∃ a : (Fin ℓ → Fin n → F) → ℝ,
      IsPartialKrawtchoukLPFeasible d a ∧ partialKrawtchoukLPObj a = v}.Nonempty :=
    ⟨partialKrawtchoukLPObj (trueSolution (⊥ : LinearCode F (Fin n)) ℓ),
      trueSolution ⊥ ℓ, (hasMinDistAtLeast_bot d).isPartialKrawtchoukLPFeasible_trueSolution, rfl⟩
  exact csSup_le_csSup (bddAbove_fullKrawtchoukLP F n d ℓ) hne
    fun _ ⟨a, ha, hv⟩ ↦ ⟨a, ha.to_fullKrawtchoukLPFeasible, hv⟩

private theorem partialKrawtchoukLPObj_le_maxLinearCodeSize_of_fullFeasible {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {n d ℓ : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (hℓ : n ≤ ℓ)
    (ha : IsFullKrawtchoukLPFeasible d a) :
    partialKrawtchoukLPObj a ≤ maxLinearCodeSize F n d := by
  obtain ⟨hp, hobj, -⟩ := fullKrawtchoukPseudoprobDim_of_fullKrawtchoukLP hℓ ha
  rw [isFullKrawtchoukPseudoprobDimFeasible_def] at hp
  rw [← hobj]
  exact partialKrawtchoukPseudoprobObj_le_of_dimFeasible hℓ hp

/-- Exact completeness of the full-Fourier weakening $\mathrm{FullKrawtchoukLP}$: for $\ell \ge n$,
$A_q^{\mathrm{Lin}}(n, d) =
\mathsf{val}(\mathrm{FullKrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell))$. -/
theorem maxLinearCodeSize_eq_fullKrawtchoukLPVal {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} (hℓ : n ≤ ℓ) :
    (maxLinearCodeSize F n d : ℝ) = fullKrawtchoukLPVal F n d ℓ := by
  refine le_antisymm
    ((maxLinearCodeSize_le_partialKrawtchoukLPVal hℓ).trans
      partialKrawtchoukLPVal_le_fullKrawtchoukLPVal) ?_
  rw [fullKrawtchoukLPVal_def]
  have hne : {v : ℝ | ∃ a : (Fin ℓ → Fin n → F) → ℝ,
      IsFullKrawtchoukLPFeasible d a ∧ partialKrawtchoukLPObj a = v}.Nonempty :=
    ⟨partialKrawtchoukLPObj (trueSolution (⊥ : LinearCode F (Fin n)) ℓ),
      trueSolution ⊥ ℓ, (hasMinDistAtLeast_bot d).isFullKrawtchoukLPFeasible_trueSolution, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨a, ha, rfl⟩
  exact partialKrawtchoukLPObj_le_maxLinearCodeSize_of_fullFeasible hℓ ha

/-- Exact completeness of the partial Krawtchouk LP hierarchy: for $\ell \ge n$,
$A_q^{\mathrm{Lin}}(n, d) =
\mathsf{val}(\mathrm{PartialKrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell))$. -/
theorem maxLinearCodeSize_eq_partialKrawtchoukLPVal {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} (hℓ : n ≤ ℓ) :
    (maxLinearCodeSize F n d : ℝ) = partialKrawtchoukLPVal F n d ℓ :=
  le_antisymm (maxLinearCodeSize_le_partialKrawtchoukLPVal hℓ)
    (partialKrawtchoukLPVal_le_fullKrawtchoukLPVal.trans
      (maxLinearCodeSize_eq_fullKrawtchoukLPVal hℓ).symm.le)

/-- For $\ell \ge n$, every optimal solution of $\mathrm{FullKrawtchoukLP}$ is an integral tuple
solution supported on linear codes of minimum distance at least $d$. -/
theorem isIntegralTupleSolution_of_fullKrawtchoukLPOptimal {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (hℓ : n ≤ ℓ)
    (ha : IsFullKrawtchoukLPFeasible d a)
    (hopt : ∀ b : (Fin ℓ → Fin n → F) → ℝ,
      IsFullKrawtchoukLPFeasible d b → partialKrawtchoukLPObj b ≤ partialKrawtchoukLPObj a) :
    IsIntegralTupleSolution d a := by
  let p := moebiusSubspaceTransform (subspaceValOfTuple hℓ a)
  obtain ⟨horig, hobj, hax⟩ := krawtchoukPseudoprobOrig_of_fullKrawtchoukLP hℓ ha
  have hp_dim : IsFullKrawtchoukPseudoprobDimFeasible d ℓ p := by
    rw [isFullKrawtchoukPseudoprobDimFeasible_def]
    exact horig.to_dimFeasible
  obtain ⟨C, hC_dist, hC_dim⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
  have hge : (maxLinearCodeSize F n d : ℝ) ≤ partialKrawtchoukPseudoprobObj p := by
    have hcard : Nat.card C = maxLinearCodeSize F n d := by
      rw [natCard_linearCode, hC_dim, maxLinearCodeSize_eq_pow_maxLinearCodeDim]
    have htrue := hopt (trueSolution C ℓ) hC_dist.isFullKrawtchoukLPFeasible_trueSolution
    rw [partialKrawtchoukLPObj_trueSolution_of_le hℓ, hcard, ← hobj] at htrue
    exact htrue
  have hp_opt : IsFullKrawtchoukPseudoprobDimOptimal d ℓ p := by
    rw [isFullKrawtchoukPseudoprobDimOptimal_def]
    refine ⟨hp_dim, fun q hq ↦ ?_⟩
    rw [isFullKrawtchoukPseudoprobDimFeasible_def] at hq
    exact (partialKrawtchoukPseudoprobObj_le_of_dimFeasible hℓ hq).trans hge
  obtain ⟨hprob, -⟩ := isSubspaceProbDist_of_fullKrawtchoukPseudoprobDimOptimal hℓ hp_opt
  rw [isKrawtchoukPseudoprobOrigFeasible_def] at horig
  exact isIntegralTupleSolution_of_isSubspaceProbDist hprob horig.2.1 hax

/-- Exact completeness with solution integrality: for $\ell \ge n$, every optimal solution of
$\mathrm{PartialKrawtchoukLP}$ is an integral tuple solution supported on linear codes of minimum
distance at least $d$. -/
theorem isIntegralTupleSolution_of_partialKrawtchoukLPOptimal {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (hℓ : n ≤ ℓ)
    (ha : IsPartialKrawtchoukLPOptimal d a) :
    IsIntegralTupleSolution d a := by
  rw [isPartialKrawtchoukLPOptimal_def] at ha
  rcases ha with ⟨ha_feas, ha_opt⟩
  refine isIntegralTupleSolution_of_fullKrawtchoukLPOptimal hℓ
    ha_feas.to_fullKrawtchoukLPFeasible fun b hb ↦ ?_
  obtain ⟨C, hC_dist, hC_dim⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
  have hcard : Nat.card C = maxLinearCodeSize F n d := by
    rw [natCard_linearCode, hC_dim, maxLinearCodeSize_eq_pow_maxLinearCodeDim]
  have hge := ha_opt (trueSolution C ℓ) hC_dist.isPartialKrawtchoukLPFeasible_trueSolution
  rw [partialKrawtchoukLPObj_trueSolution_of_le hℓ, hcard] at hge
  exact (partialKrawtchoukLPObj_le_maxLinearCodeSize_of_fullFeasible hℓ hb).trans hge

/-- Polytope integrality at the tuple level: for $\ell \ge n$, every feasible solution of
$\mathrm{PartialKrawtchoukLP}$ (not merely optimal ones) is an integral tuple solution supported on
linear codes of minimum distance at least $d$. -/
theorem isIntegralTupleSolution_of_partialKrawtchoukLPFeasible {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (hℓ : n ≤ ℓ)
    (ha : IsPartialKrawtchoukLPFeasible d a) :
    IsIntegralTupleSolution d a := by
  obtain ⟨hp, -, hax⟩ := partialKrawtchoukPseudoprobOrig_of_partialKrawtchoukLP hℓ ha
  have hint := isIntegralTupleSolution_of_partialKrawtchoukPseudoprobOrigFeasible hℓ hp
  have ha_eq : a = fun x : Fin ℓ → Fin n → F ↦
      ∑ T ∈ subspacesGe (tupleSpan x),
        moebiusSubspaceTransform (subspaceValOfTuple hℓ a) T :=
    funext fun x ↦ (hax x).trans (upperSubspaceSum_apply _ _)
  rwa [← ha_eq] at hint

end ExactCompleteness

/-! ### 5. Concrete Binary Witness ($F = \mathbb{F}_2$, $n = 3$, $d = 2$, $\ell = 3$) -/

section ConcreteWitness

/-- At blocklength $n = 3$, minimum distance $d = 2$, and hierarchy level $\ell = 3$ over
$\mathbb{F}_2$, the optimal value of $\mathrm{PartialKrawtchoukLP}$ equals $4$. -/
theorem partialKrawtchoukLPVal_zmod2_three_two_three :
    partialKrawtchoukLPVal (ZMod 2) 3 2 3 = 4 := by
  rw [← maxLinearCodeSize_eq_partialKrawtchoukLPVal (le_refl 3),
    maxLinearCodeSize_zmod2_three_two]
  norm_num

/-- Concrete intended-domain witness: the true tuple solution of the $[3, 2, 2]_2$ binary
parity-check code at level $\ell = 3$ is both optimal for $\mathrm{PartialKrawtchoukLP}$ and an
integral tuple solution. -/
theorem isPartialKrawtchoukLPOptimal_parityCheckCode :
    IsPartialKrawtchoukLPOptimal 2 (trueSolution parityCheckCode 3) ∧
      IsIntegralTupleSolution 2 (trueSolution parityCheckCode 3) := by
  have hfeas : IsPartialKrawtchoukLPFeasible 2 (trueSolution parityCheckCode 3) :=
    hasMinDistAtLeast_parityCheckCode.isPartialKrawtchoukLPFeasible_trueSolution
  have hopt : IsPartialKrawtchoukLPOptimal 2 (trueSolution parityCheckCode 3) := by
    rw [isPartialKrawtchoukLPOptimal_def]
    refine ⟨hfeas, fun b hb ↦ ?_⟩
    have hb_le : partialKrawtchoukLPObj b ≤ 4 := by
      rw [← partialKrawtchoukLPVal_zmod2_three_two_three, partialKrawtchoukLPVal_def]
      exact le_csSup (bddAbove_partialKrawtchoukLP (ZMod 2) 3 2 3) ⟨b, hb, rfl⟩
    have hcard : Nat.card parityCheckCode = 4 := by
      rw [natCard_linearCode, finrank_parityCheckCode, ZMod.card]
      rfl
    rw [partialKrawtchoukLPObj_trueSolution (by decide), hcard]
    exact_mod_cast hb_le
  exact ⟨hopt, isIntegralTupleSolution_of_partialKrawtchoukLPOptimal (le_refl 3) hopt⟩

end ConcreteWitness

end Papers.arxiv_2211_01248
