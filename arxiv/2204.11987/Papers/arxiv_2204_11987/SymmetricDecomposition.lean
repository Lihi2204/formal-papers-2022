module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Saari, "Inherent Symmetries of
   graphs, paths, and Traveling Salesperson Problems", arXiv:2204.11987 (v1),
   https://arxiv.org/abs/2204.11987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Papers.arxiv_2204_11987.SymmetricPotentials

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Sym.Card

/-!
# Symmetric Cyclic Subspace, Four-Cycle Bases, and $\mathbb{G}_S^n$ Decomposition

This module formalizes the symmetric cyclic subspace $\mathbb{C}_S^n = (\mathbb{CPI}_S^n)^\perp
\cap \mathbb{G}_S^n$, its $n(n-3)/2$-dimensional 4-cycle basis $\mathcal{A}^n_{1,2} \cup
\mathcal{B}^n_{1,2}$, the orthogonal direct-sum decomposition $\mathbb{G}_S^n = \mathbb{CPI}_S^n
\oplus \mathbb{C}_S^n$, and the closed-form vertex-sum formulas for $T(\mathcal{G}_S^n)$,
$\omega_j$, $\mathcal{G}^n_{S, \mathrm{cpi}}$, and $\mathcal{G}^n_{S, \mathrm{cyclic}}$, from
Sections 3.0–3.2 of Donald Saari, *Inherent Symmetries of graphs, paths, and Traveling Salesperson
Problems* (`arXiv:2204.11987v1`, under standard Lean axioms).

## Main declarations

- **Symmetric cyclic subspace and 4-cycle basis**: `fourCycleFunS`, `cyclicSubmoduleS`,
  `fourCycleVecS`, `edgeInnerE_fourCycleVecS`, `finrank_cyclicSubmoduleS`, `FourCycleBasisIdx`,
  `card_fourCycleBasisIdx`, `fourCycleBasisVecS`, `linearIndependent_fourCycleBasisVecS`,
  `fourCycleBasisS`, `span_fourCycleVecS_eq_cyclicSubmoduleS`.
- **Orthogonal structure of $\mathbb{G}_S^n$**: `cpiPartS`, `cyclicPartS`,
  `cpiSubmoduleS_inf_cyclicSubmoduleS`, `cpiSubmoduleS_sup_cyclicSubmoduleS`,
  `cpiPartS_add_cyclicPartS_of_mem_symEdge`, `eq_cpiPartS_and_cyclicPartS_of_add`.
- **Explicit formulas and Hamiltonian tour splitting**: `vertexSumS`, `avgHamiltonianS`,
  `cpiVertexWeight`, `avgHamiltonianS_eq_two_mul_sum_cpiVertexWeight`,
  `vertexSumS_cyclicPartS_eq_zero`, `cpiPartS_apply`, `cpiPartS_apply_of_ne`, `cyclicPartS_eq_sub`,
  `cyclicPartS_apply`, `walkLength_hamiltonian_eq_avgHamiltonianS_add_cyclicPartS`,
  `mem_cyclicSubmoduleS_of_vertexSumS_eq_zero`, `mem_cyclicSubmoduleS_iff_vertexSumS_eq_zero`.

## Source correspondence

Corresponding results in `main.tex` (`arXiv:2204.11987v1`):
-  and  (L1171–1189): `fourCycleFunS`,
  `cyclicSubmoduleS`, `fourCycleVecS`, `finrank_cyclicSubmoduleS`, `FourCycleBasisIdx`,
  `card_fourCycleBasisIdx`, `linearIndependent_fourCycleBasisVecS`, `fourCycleBasisS`,
  `span_fourCycleVecS_eq_cyclicSubmoduleS`.
-  (L1197–1200): `cpiPartS`, `cyclicPartS`,
  `cpiSubmoduleS_inf_cyclicSubmoduleS`, `cpiSubmoduleS_sup_cyclicSubmoduleS`,
  `cpiPartS_add_cyclicPartS_of_mem_symEdge`, `eq_cpiPartS_and_cyclicPartS_of_add`.
-  (L1330–1331),  (L1339), and
  (L1351–1352): `vertexSumS`, `avgHamiltonianS`, `cpiVertexWeight`,
  `avgHamiltonianS_eq_two_mul_sum_cpiVertexWeight`.
-  (L1360–1364): `cpiPartS_apply`, `cyclicPartS_apply`,
  `walkLength_hamiltonian_eq_avgHamiltonianS_add_cyclicPartS`.
-  (L1370): `vertexSumS_cyclicPartS_eq_zero`,
  `mem_cyclicSubmoduleS_of_vertexSumS_eq_zero`, `mem_cyclicSubmoduleS_iff_vertexSumS_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_11987

open WeightedGraph
open scoped InnerProductSpace

/-! ### Private Helpers -/

private lemma nodup_four_iff {α : Type*} (a b c d : α) :
    [a, b, c, d].Nodup ↔ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp [List.nodup_cons, or_comm, and_assoc]

private lemma coe_sum_apply {ι V : Type*} [Fintype ι] (c : ι → ℝ)
    (f : ι → EuclideanSpace ℝ (V × V)) (a b : V) :
    (∑ s : ι, c s • f s) (a, b) = ∑ s : ι, c s * f s (a, b) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | @insert _ _ hx ih => simp [Finset.sum_insert hx, ih]

/-! ### The Cyclic Subspace $\mathbb{C}_S^n$ and Four-Cycle Basis -/

section CyclicSubmoduleS
variable {V : Type*}

private lemma mem_orthogonal_cpiSubmoduleS_of_edgeInnerE [Fintype V]
    {p : EuclideanSpace ℝ (V × V)}
    (h : ∀ t : V, edgeInnerE p (starBasisVecS t : EuclideanSpace ℝ (V × V)) = 0) :
    p ∈ (cpiSubmoduleS V)ᗮ := by
  rw [mem_orthogonal_iff_edgeInnerE]; intro q hq
  have hmem : ∀ x : cpiSubmoduleS V, x ∈ Submodule.span ℝ (Set.range (starBasisVecS (V := V))) →
      edgeInnerE p (x : EuclideanSpace ℝ (V × V)) = 0 := by
    intro x hx; induction hx using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨t, rfl⟩; exact h t
    | zero => simp [edgeInnerE_def]
    | add _ _ _ _ hx hy =>
      simp only [Submodule.coe_add, edgeInnerE_def, inner_add_right] at hx hy ⊢; linarith
    | smul _ _ _ hx =>
      simp only [Submodule.coe_smul_of_tower, edgeInnerE_def, real_inner_smul_right] at hx ⊢
      rw [mul_left_comm, hx, mul_zero]
  exact hmem ⟨q, hq⟩ (by rw [span_starBasisVecS_eq_top]; trivial)

/-- Alternating symmetric 4-cycle edge function $\mathbf{b}^n_{i,j,k,s}$ assigning $+1$ on
unordered edges $\{i, j\}$ and $\{k, s\}$, $-1$ on $\{j, k\}$ and $\{s, i\}$, and $0$ elsewhere. -/
@[expose] noncomputable def fourCycleFunS (i j k s a b : V) : ℝ := by
  classical exact if a = b then 0 else
    (if s(a, b) = s(i, j) then 1 else 0) - (if s(a, b) = s(j, k) then 1 else 0) +
      (if s(a, b) = s(k, s) then 1 else 0) - (if s(a, b) = s(s, i) then 1 else 0)

lemma fourCycleFunS_def (i j k s a b : V) : fourCycleFunS i j k s a b = by
    classical exact if a = b then 0 else
      (if s(a, b) = s(i, j) then 1 else 0) - (if s(a, b) = s(j, k) then 1 else 0) +
        (if s(a, b) = s(k, s) then 1 else 0) - (if s(a, b) = s(s, i) then 1 else 0) := rfl

lemma fourCycleFunS_eq_ite [DecidableEq V] (i j k s a b : V) : fourCycleFunS i j k s a b =
    if a = b then 0 else
      (if s(a, b) = s(i, j) then 1 else 0) - (if s(a, b) = s(j, k) then 1 else 0) +
        (if s(a, b) = s(k, s) then 1 else 0) - (if s(a, b) = s(s, i) then 1 else 0) := by
  classical
  rw [fourCycleFunS_def]; convert rfl

lemma fourCycleFunS_symm (i j k s a b : V) :
    fourCycleFunS i j k s a b = fourCycleFunS i j k s b a := by
  classical
  by_cases hab : a = b; · subst hab; simp [fourCycleFunS_eq_ite]
  · simp only [fourCycleFunS_eq_ite, hab, Ne.symm hab, ↓reduceIte]; rw [Sym2.eq_swap]

@[simp] lemma fourCycleFunS_diag (i j k s a : V) : fourCycleFunS i j k s a a = 0 := by
  classical
  simp [fourCycleFunS_eq_ite]

lemma isSymEdgeField_fourCycleFunS (i j k s : V) : IsSymEdgeField (fourCycleFunS i j k s) :=
  ⟨fourCycleFunS_symm i j k s, fourCycleFunS_diag i j k s⟩

private lemma fourCycleFunS_eval {i j k s : V} (hp : [i, j, k, s].Nodup) :
    fourCycleFunS i j k s i j = 1 ∧ fourCycleFunS i j k s j k = -1 ∧
      fourCycleFunS i j k s k s = 1 ∧ fourCycleFunS i j k s s i = -1 := by
  classical
  obtain ⟨hij, hik, his, hjk, hjs, hks⟩ := (nodup_four_iff i j k s).mp hp
  have hne : ∀ a b c d : V, (a ≠ c ∨ b ≠ d) → (a ≠ d ∨ b ≠ c) → s(a, b) ≠ s(c, d) :=
    fun a b c d h1 h2 he ↦ by rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [fourCycleFunS_eq_ite, hij, hne i j j k (.inl hij) (.inl hik),
      hne i j k s (.inl hik) (.inl his), hne i j s i (.inl his) (.inr hjs)]
  · simp [fourCycleFunS_eq_ite, hjk, hne j k i j (.inl hij.symm) (.inr hik.symm),
      hne j k k s (.inl hjk) (.inl hjs), hne j k s i (.inl hjs) (.inl hij.symm)]
  · simp [fourCycleFunS_eq_ite, hks, hne k s i j (.inl hik.symm) (.inl hjk.symm),
      hne k s j k (.inl hjk.symm) (.inr hjs.symm), hne k s s i (.inl hks) (.inl hik.symm)]
  · simp [fourCycleFunS_eq_ite, his.symm, hne s i i j (.inl his.symm) (.inl hjs.symm),
      hne s i j k (.inl hjs.symm) (.inl hks.symm), hne s i k s (.inl hks.symm) (.inr hik)]

lemma fourCycleFunS_fst {i j k s : V} (hp : [i, j, k, s].Nodup) :
    fourCycleFunS i j k s i j = 1 := (fourCycleFunS_eval hp).1

lemma fourCycleFunS_snd {i j k s : V} (hp : [i, j, k, s].Nodup) :
    fourCycleFunS i j k s j k = -1 := (fourCycleFunS_eval hp).2.1

lemma fourCycleFunS_thd {i j k s : V} (hp : [i, j, k, s].Nodup) :
    fourCycleFunS i j k s k s = 1 := (fourCycleFunS_eval hp).2.2.1

lemma fourCycleFunS_fth {i j k s : V} (hp : [i, j, k, s].Nodup) :
    fourCycleFunS i j k s s i = -1 := (fourCycleFunS_eval hp).2.2.2

lemma fourCycleFunS_eq_zero_of_ne (i j k s : V) {a b : V}
    (h1 : s(a, b) ≠ s(i, j)) (h2 : s(a, b) ≠ s(j, k))
    (h3 : s(a, b) ≠ s(k, s)) (h4 : s(a, b) ≠ s(s, i)) : fourCycleFunS i j k s a b = 0 := by
  classical
  simp only [fourCycleFunS_eq_ite, h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> norm_num

/-- The symmetric cyclic subspace
$\mathbb{C}_S^n = (\mathbb{CPI}_S^n)^\perp \cap \mathbb{G}_S^n$. -/
@[expose] noncomputable def cyclicSubmoduleS (V : Type*) [Fintype V] :
    Submodule ℝ (EuclideanSpace ℝ (V × V)) := (cpiSubmoduleS V)ᗮ ⊓ symEdgeSubmodule V

lemma cyclicSubmoduleS_def (V : Type*) [Fintype V] :
    cyclicSubmoduleS V = (cpiSubmoduleS V)ᗮ ⊓ symEdgeSubmodule V := rfl

@[simp, grind =] lemma mem_cyclicSubmoduleS_iff [Fintype V] {p : EuclideanSpace ℝ (V × V)} :
    p ∈ cyclicSubmoduleS V ↔ p ∈ (cpiSubmoduleS V)ᗮ ∧ p ∈ symEdgeSubmodule V := Iff.rfl

lemma cyclicSubmoduleS_le_symEdgeSubmodule [Fintype V] :
    cyclicSubmoduleS V ≤ symEdgeSubmodule V := inf_le_right

private lemma edgeInnerE_fourCycleFunS_symEdge [Fintype V] (i j k s : V)
    (hpair : [i, j, k, s].Nodup) (p : symEdgeSubmodule V) :
    edgeInnerE (edgeVec (fourCycleFunS i j k s)) (p : EuclideanSpace ℝ (V × V)) =
      (p : EuclideanSpace ℝ (V × V)) (i, j) - (p : EuclideanSpace ℝ (V × V)) (j, k) +
      (p : EuclideanSpace ℝ (V × V)) (k, s) - (p : EuclideanSpace ℝ (V × V)) (s, i) := by
  classical
  obtain ⟨hij, _, his, hjk, _, hks⟩ := (nodup_four_iff i j k s).mp hpair
  have hd : ∀ u v : V, u ≠ v → ¬(s(u, v) : Sym2 V).IsDiag :=
    fun u v huv ↦ by simpa [Sym2.mk_isDiag_iff] using huv
  have hvec : edgeVec (fourCycleFunS i j k s) =
      (symPairVec ⟨s(i, j), hd i j hij⟩ : EuclideanSpace ℝ (V × V)) -
        (symPairVec ⟨s(j, k), hd j k hjk⟩ : EuclideanSpace ℝ (V × V)) +
        (symPairVec ⟨s(k, s), hd k s hks⟩ : EuclideanSpace ℝ (V × V)) -
        (symPairVec ⟨s(s, i), hd s i his.symm⟩ : EuclideanSpace ℝ (V × V)) := by
    ext ⟨a, b⟩
    simp only [PiLp.sub_apply, PiLp.add_apply, edgeVec_apply, symPairVec_apply, symPairFun_eq_ite,
      fourCycleFunS_eq_ite]
    by_cases hab : a = b
    · subst hab; have h0 : ∀ u v, u ≠ v → s(a, a) ≠ s(u, v) :=
        fun u v huv h ↦ huv (Sym2.mk_isDiag_iff.mp (h ▸ Sym2.diag_isDiag a))
      simp [h0 i j hij, h0 j k hjk, h0 k s hks, h0 s i his.symm]
    · simp [hab]
  have hp : ∀ {u v : V} (huv : u ≠ v), (1 / 2 : ℝ) * ⟪(symPairVec ⟨s(u, v), hd u v huv⟩ :
      EuclideanSpace ℝ (V × V)), (p : EuclideanSpace ℝ (V × V))⟫_ℝ =
      (p : EuclideanSpace ℝ (V × V)) (u, v) := fun {u v} huv ↦ by
    rw [real_inner_comm, ← edgeInnerE_def]; exact edgeInnerE_symPairVec_apply p huv _
  rw [hvec, edgeInnerE_def, inner_sub_left, inner_add_left, inner_sub_left, mul_sub, mul_add,
    mul_sub, hp hij, hp hjk, hp hks, hp his.symm]

/-- Alternating symmetric 4-cycle vector $\mathbf{b}^n_{i,j,k,s}$ inside `cyclicSubmoduleS V`. -/
noncomputable def fourCycleVecS [Fintype V] (i j k s : V) (hpair : [i, j, k, s].Nodup) :
    cyclicSubmoduleS V := by
  refine ⟨edgeVec (fourCycleFunS i j k s), mem_orthogonal_cpiSubmoduleS_of_edgeInnerE fun t ↦ ?_,
    edgeVec_mem_symEdgeSubmodule (isSymEdgeField_fourCycleFunS i j k s)⟩
  let pt : symEdgeSubmodule V := ⟨(starBasisVecS t : EuclideanSpace ℝ (V × V)),
    cpiSubmoduleS_le_symEdgeSubmodule (starBasisVecS t).2⟩
  change edgeInnerE (edgeVec (fourCycleFunS i j k s)) (pt : EuclideanSpace ℝ (V × V)) = 0
  rw [edgeInnerE_fourCycleFunS_symEdge i j k s hpair pt]
  obtain ⟨hij, _, his, hjk, _, hks⟩ := (nodup_four_iff i j k s).mp hpair
  simp only [pt, starBasisVecS_apply]; rw [starBasisFunS_eq_add t hij, starBasisFunS_eq_add t hjk,
    starBasisFunS_eq_add t hks, starBasisFunS_eq_add t his.symm]; ring

lemma fourCycleVecS_def [Fintype V] (i j k s : V) (hpair : [i, j, k, s].Nodup) :
    (fourCycleVecS i j k s hpair : EuclideanSpace ℝ (V × V)) =
      edgeVec (fourCycleFunS i j k s) := by rw [fourCycleVecS]

@[simp, grind =] lemma fourCycleVecS_apply [Fintype V] (i j k s : V)
    (hpair : [i, j, k, s].Nodup) (a b : V) :
    (fourCycleVecS i j k s hpair : EuclideanSpace ℝ (V × V)) (a, b) =
      fourCycleFunS i j k s a b := by rw [fourCycleVecS_def, edgeVec_apply]

/-- Edge inner product of $\mathbf{b}^n_{i,j,k,s}$ against a symmetric edge field evaluates the
alternating 4-cycle sum $p(i, j) - p(j, k) + p(k, s) - p(s, i)$. -/
theorem edgeInnerE_fourCycleVecS [Fintype V] (i j k s : V) (hpair : [i, j, k, s].Nodup)
    (p : symEdgeSubmodule V) :
    edgeInnerE (fourCycleVecS i j k s hpair : EuclideanSpace ℝ (V × V))
      (p : EuclideanSpace ℝ (V × V)) =
      (p : EuclideanSpace ℝ (V × V)) (i, j) - (p : EuclideanSpace ℝ (V × V)) (j, k) +
      (p : EuclideanSpace ℝ (V × V)) (k, s) - (p : EuclideanSpace ℝ (V × V)) (s, i) := by
  rw [fourCycleVecS_def]; exact edgeInnerE_fourCycleFunS_symEdge i j k s hpair p

/-- Dimension formula $\dim(\mathbb{C}_S^n) = |V|(|V| - 3) / 2$ for $3 \le |V|$. -/
theorem finrank_cyclicSubmoduleS [Fintype V] (hn : 3 ≤ Fintype.card V) :
    Module.finrank ℝ (cyclicSubmoduleS V) = Fintype.card V * (Fintype.card V - 3) / 2 := by
  have hsum := Submodule.finrank_add_inf_finrank_orthogonal
    (cpiSubmoduleS_le_symEdgeSubmodule (V := V))
  rw [finrank_cpiSubmoduleS hn, finrank_symEdgeSubmodule, Nat.choose_two_right,
    ← cyclicSubmoduleS_def] at hsum
  have h2a : 2 ∣ Fintype.card V * (Fintype.card V - 1) := by
    rcases Nat.even_or_odd (Fintype.card V) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (Fintype.card V - 1), by rw [hk]; ring⟩
    · exact ⟨Fintype.card V * k, by rw [hk, Nat.add_sub_cancel]; ring⟩
  have h2b : 2 ∣ Fintype.card V * (Fintype.card V - 3) := by
    rcases Nat.even_or_odd (Fintype.card V) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (Fintype.card V - 3), by rw [hk]; ring⟩
    · exact ⟨Fintype.card V * (k - 1), by
        rw [show Fintype.card V - 3 = 2 * (k - 1) by omega]; ring⟩
  have hmul : 2 * Fintype.card V + 2 * (Fintype.card V * (Fintype.card V - 3) / 2) =
      2 * (Fintype.card V * (Fintype.card V - 1) / 2) := by
    rw [Nat.mul_div_cancel' h2b, Nat.mul_div_cancel' h2a]
    zify [show 1 ≤ Fintype.card V by omega, hn]; ring
  omega

/-- Index type for the 4-cycle basis $\mathcal{A}^n_{1,2} \cup \mathcal{B}^n_{1,2}$ of
`cyclicSubmoduleS (Fin n)`, parameterized in 0-indexed `Fin n` by pairs `(j, k)` with
`2 ≤ j < k` (`Sum.inl`) together with indices `s` with `3 ≤ s` (`Sum.inr`). -/
@[expose] def FourCycleBasisIdx (n : ℕ) : Type :=
  {p : Fin n × Fin n // 2 ≤ p.1.1 ∧ p.1 < p.2} ⊕ {s : Fin n // 3 ≤ s.1}

/-- Finite-type instance on `FourCycleBasisIdx n`. -/
instance instFintypeFourCycleBasisIdx (n : ℕ) : Fintype (FourCycleBasisIdx n) := inferInstanceAs
  (Fintype ({p : Fin n × Fin n // 2 ≤ p.1.1 ∧ p.1 < p.2} ⊕ {s : Fin n // 3 ≤ s.1}))

/-- Decidable equality on `FourCycleBasisIdx n`. -/
instance instDecidableEqFourCycleBasisIdx (n : ℕ) : DecidableEq (FourCycleBasisIdx n) :=
  inferInstanceAs
    (DecidableEq ({p : Fin n × Fin n // 2 ≤ p.1.1 ∧ p.1 < p.2} ⊕ {s : Fin n // 3 ≤ s.1}))

/-- Cardinality of `FourCycleBasisIdx n` equals `n * (n - 3) / 2` for `3 ≤ n`. -/
theorem card_fourCycleBasisIdx {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (FourCycleBasisIdx n) = n * (n - 3) / 2 := by
  let eB : {s : Fin n // 3 ≤ s.1} ≃ Fin (n - 3) :=
    { toFun s := ⟨s.1.1 - 3, by have := s.1.2; have := s.2; omega⟩
      invFun t := ⟨⟨t.1 + 3, by omega⟩, by simp⟩
      left_inv s := by ext; dsimp; have := s.2; omega
      right_inv t := by ext; dsimp; omega }
  let eA : {p : Fin n × Fin n // 2 ≤ p.1.1 ∧ p.1 < p.2} ≃
      {e : Sym2 (Fin (n - 2)) // ¬e.IsDiag} :=
    { toFun p := ⟨s(⟨p.1.1.1 - 2, by have := p.1.1.2; have := p.2.1; omega⟩,
          ⟨p.1.2.1 - 2, by have := p.1.2.2; have := p.2.2; omega⟩), by
        have := p.2.1; have hlt : p.1.1.1 < p.1.2.1 := p.2.2
        simp [Sym2.mk_isDiag_iff, Fin.ext_iff]; omega⟩
      invFun e := ⟨Sym2.lift ⟨fun a b ↦ (⟨min a.1 b.1 + 2, by have := a.2; have := b.2; omega⟩,
           ⟨max a.1 b.1 + 2, by have := a.2; have := b.2; omega⟩),
          fun a b ↦ by simp [min_comm, max_comm]⟩ e.1, by
        obtain ⟨e', he'⟩ := e; induction e' using Sym2.ind with | _ a b =>
        have hne : a.1 ≠ b.1 := fun h ↦ he' (Fin.ext h ▸ Sym2.diag_isDiag b)
        simp only [Sym2.lift_mk]
        exact ⟨by omega, show min a.1 b.1 + 2 < max a.1 b.1 + 2 by omega⟩⟩
      left_inv p := by
        have h1 := p.2.1; have h2 : p.1.1.1 < p.1.2.1 := p.2.2
        ext <;> dsimp [Sym2.lift] <;> omega
      right_inv e := by
        obtain ⟨e', he'⟩ := e; induction e' using Sym2.ind with | _ a b =>
        apply Subtype.ext; dsimp only; simp only [Sym2.lift_mk]
        rcases le_total a.1 b.1 with h | h
        · simp [min_eq_left h, max_eq_right h]
        · simp [min_eq_right h, max_eq_left h, Sym2.eq_swap] }
  let e0 : FourCycleBasisIdx n ≃
      ({p : Fin n × Fin n // 2 ≤ p.1.1 ∧ p.1 < p.2} ⊕ {s : Fin n // 3 ≤ s.1}) := Equiv.refl _
  rw [Fintype.card_congr e0, Fintype.card_sum, Fintype.card_congr eA,
    Sym2.card_subtype_not_diag, Fintype.card_congr eB, Fintype.card_fin, Fintype.card_fin,
    Nat.choose_two_right, show n - 2 - 1 = n - 3 by omega]
  rcases Nat.even_or_odd (n - 3) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h3 : (n - 2) * k + 2 * k = n * k := by zify [show 2 ≤ n by omega]; ring
    rw [show (n - 2) * (n - 3) = 2 * ((n - 2) * k) by rw [hk]; ring,
      show n * (n - 3) = 2 * (n * k) by rw [hk]; ring,
      Nat.mul_div_right _ (by norm_num), Nat.mul_div_right _ (by norm_num), hk]; linarith
  · have h1 : (n - 2) * (n - 3) = 2 * ((k + 1) * (n - 3)) := by
      rw [show n - 2 = 2 * (k + 1) by omega]; ring
    have h2 : n * (n - 3) = 2 * ((k + 2) * (n - 3)) := by
      rw [show n = 2 * (k + 2) by omega]; ring
    rw [h1, h2, Nat.mul_div_right _ (by norm_num), Nat.mul_div_right _ (by norm_num)]; ring

private lemma nodup_four_fin_inl {n : ℕ} {j k : Fin n} (hj : 2 ≤ j.1) (hjk : j < k) :
    [⟨0, by have := k.2; omega⟩, ⟨1, by have := k.2; omega⟩, j, k].Nodup := by
  have : j.1 < k.1 := hjk
  refine (nodup_four_iff _ _ _ _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega

private lemma nodup_four_fin_inr {n : ℕ} {s : Fin n} (hs : 3 ≤ s.1) :
    [⟨0, by have := s.2; omega⟩, ⟨1, by have := s.2; omega⟩, s,
      ⟨2, by have := s.2; omega⟩].Nodup := by
  refine (nodup_four_iff _ _ _ _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega

/-- The 4-cycle basis vector in `cyclicSubmoduleS (Fin n)` indexed by `idx : FourCycleBasisIdx n`:
$\mathbf{b}^n_{0, 1, j, k}$ on `Sum.inl` and $\mathbf{b}^n_{0, 1, s, 2}$ on `Sum.inr`. -/
noncomputable def fourCycleBasisVecS {n : ℕ} (idx : FourCycleBasisIdx n) :
    cyclicSubmoduleS (Fin n) := match idx with
  | .inl ⟨⟨j, k⟩, hj, hjk⟩ => fourCycleVecS ⟨0, by have := k.2; omega⟩
      ⟨1, by have := k.2; omega⟩ j k (nodup_four_fin_inl hj hjk)
  | .inr ⟨s, hs⟩ => fourCycleVecS ⟨0, by have := s.2; omega⟩ ⟨1, by have := s.2; omega⟩ s
      ⟨2, by have := s.2; omega⟩ (nodup_four_fin_inr hs)

lemma fourCycleBasisVecS_inl_apply {n : ℕ} {j k : Fin n} (hj : 2 ≤ j.1) (hjk : j < k)
    (a b : Fin n) : (fourCycleBasisVecS (.inl ⟨(j, k), hj, hjk⟩) :
      EuclideanSpace ℝ (Fin n × Fin n)) (a, b) =
      fourCycleFunS ⟨0, by have := k.2; omega⟩ ⟨1, by have := k.2; omega⟩ j k a b :=
  fourCycleVecS_apply _ _ _ _ (nodup_four_fin_inl hj hjk) a b

lemma fourCycleBasisVecS_inr_apply {n : ℕ} {s : Fin n} (hs : 3 ≤ s.1) (a b : Fin n) :
    (fourCycleBasisVecS (.inr ⟨s, hs⟩) : EuclideanSpace ℝ (Fin n × Fin n)) (a, b) =
      fourCycleFunS ⟨0, by have := s.2; omega⟩ ⟨1, by have := s.2; omega⟩ s
        ⟨2, by have := s.2; omega⟩ a b := fourCycleVecS_apply _ _ _ _ (nodup_four_fin_inr hs) a b

private lemma sym2_fin_ne {n : ℕ} {a b c d : Fin n}
    (h : ¬((a.1 = c.1 ∧ b.1 = d.1) ∨ (a.1 = d.1 ∧ b.1 = c.1))) :
    s(a, b) ≠ s(c, d) := fun heq ↦ by
  rw [Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff] at heq; exact h heq

private lemma coeff_eq_zero_at {n : ℕ} {c : FourCycleBasisIdx n → ℝ}
    (heval : ∀ a b : Fin n, ∑ idx : FourCycleBasisIdx n,
      c idx * (fourCycleBasisVecS idx : EuclideanSpace ℝ (Fin n × Fin n)) (a, b) = 0)
    (x₀ : FourCycleBasisIdx n) (a b : Fin n) {val : ℝ} (hval : val ≠ 0)
    (h1 : (fourCycleBasisVecS x₀ : EuclideanSpace ℝ (Fin n × Fin n)) (a, b) = val)
    (hoff : ∀ idx, idx ≠ x₀ →
      c idx * (fourCycleBasisVecS idx : EuclideanSpace ℝ (Fin n × Fin n)) (a, b) = 0) :
    c x₀ = 0 := by
  have hsum := heval a b
  rw [Finset.sum_eq_single x₀ (fun idx _ hne ↦ hoff idx hne)
    (fun h ↦ (h (Finset.mem_univ _)).elim), h1] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right hval

private lemma inl_apply_eq_zero_of_ge2 {n : ℕ} {j' k' j k : Fin n}
    (hj' : 2 ≤ j'.1) (hjk' : j' < k') (hj : 2 ≤ j.1) (hjk : j < k)
    (hne : ¬(j' = j ∧ k' = k)) :
    (fourCycleBasisVecS (.inl ⟨(j', k'), hj', hjk'⟩) :
      EuclideanSpace ℝ (Fin n × Fin n)) (j, k) = 0 := by
  have : j'.1 < k'.1 := hjk'; have : j.1 < k.1 := hjk
  rw [fourCycleBasisVecS_inl_apply hj' hjk', fourCycleFunS_eq_zero_of_ne]
  · exact sym2_fin_ne (by simp; omega)
  · exact sym2_fin_ne (by simp; omega)
  · exact sym2_fin_ne (fun h ↦ by
      simp only [Fin.ext_iff] at hne; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne ⟨h1.symm, h2.symm⟩
      · omega)
  · exact sym2_fin_ne (by simp; omega)

/-- Linear independence of `fourCycleBasisVecS` via three-stage unique-edge elimination. -/
theorem linearIndependent_fourCycleBasisVecS {n : ℕ} :
    LinearIndependent ℝ (fourCycleBasisVecS (n := n)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc
  have heval : ∀ a b : Fin n, ∑ idx : FourCycleBasisIdx n,
      c idx * (fourCycleBasisVecS idx : EuclideanSpace ℝ (Fin n × Fin n)) (a, b) = 0 := by
    intro a b
    have hpt := congrArg (fun x : cyclicSubmoduleS (Fin n) ↦
      (x : EuclideanSpace ℝ (Fin n × Fin n)) (a, b)) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero,
      PiLp.zero_apply] at hpt
    rwa [← coe_sum_apply c (fun idx ↦ (fourCycleBasisVecS idx :
      EuclideanSpace ℝ (Fin n × Fin n))) a b]
  have hc_ge3 : ∀ (j k : Fin n) (hj : 2 ≤ j.1) (hjk : j < k), 3 ≤ j.1 →
      c (.inl ⟨(j, k), hj, hjk⟩) = 0 := fun j k hj hjk hj3 ↦ by
    have : j.1 < k.1 := hjk
    refine coeff_eq_zero_at heval (.inl ⟨(j, k), hj, hjk⟩) j k one_ne_zero
      (by rw [fourCycleBasisVecS_inl_apply hj hjk]
          exact fourCycleFunS_thd (nodup_four_fin_inl hj hjk)) fun idx hne ↦ ?_
    rcases idx with ⟨⟨j', k'⟩, hj', hjk'⟩ | ⟨s', hs'⟩
    · rw [inl_apply_eq_zero_of_ge2 hj' hjk' hj hjk (by rintro ⟨rfl, rfl⟩; exact hne rfl)]; ring
    · rw [fourCycleBasisVecS_inr_apply hs', fourCycleFunS_eq_zero_of_ne]; · ring
      all_goals exact sym2_fin_ne (by simp; omega)
  have hc_inr : ∀ (m : Fin n) (hm : 3 ≤ m.1), c (.inr ⟨m, hm⟩) = 0 := fun m hm ↦ by
    refine coeff_eq_zero_at heval (.inr ⟨m, hm⟩) ⟨1, by have := m.2; omega⟩ m
      (val := -1) (by norm_num)
      (by rw [fourCycleBasisVecS_inr_apply hm]; exact fourCycleFunS_snd (nodup_four_fin_inr hm))
      fun idx hne ↦ ?_
    rcases idx with ⟨⟨j', k'⟩, hj', hjk'⟩ | ⟨s', hs'⟩
    · dsimp only at hj' hjk'
      by_cases hj3 : 3 ≤ j'.1; · rw [hc_ge3 j' k' hj' hjk' hj3, zero_mul]
      · have : j'.1 < k'.1 := hjk'
        rw [fourCycleBasisVecS_inl_apply hj' hjk', fourCycleFunS_eq_zero_of_ne]; · ring
        all_goals exact sym2_fin_ne (by simp; omega)
    · rw [fourCycleBasisVecS_inr_apply hs', fourCycleFunS_eq_zero_of_ne]; · ring
      · exact sym2_fin_ne (by simp; omega)
      · exact sym2_fin_ne (fun h ↦ by
          simp only at h; rcases h with ⟨_, h1⟩ | ⟨_, _⟩
          · exact hne (congrArg _ (Subtype.ext (Fin.ext h1.symm)))
          · omega)
      · exact sym2_fin_ne (by simp; omega)
      · exact sym2_fin_ne (by simp)
  rintro (⟨⟨j, k⟩, hj, hjk⟩ | ⟨s, hs⟩)
  · dsimp only at hj hjk
    by_cases hj3 : 3 ≤ j.1; · exact hc_ge3 j k hj hjk hj3
    · have : j.1 < k.1 := hjk
      refine coeff_eq_zero_at heval (.inl ⟨(j, k), hj, hjk⟩) j k one_ne_zero
        (by rw [fourCycleBasisVecS_inl_apply hj hjk]
            exact fourCycleFunS_thd (nodup_four_fin_inl hj hjk)) fun idx hne ↦ ?_
      rcases idx with ⟨⟨j', k'⟩, hj', hjk'⟩ | ⟨s', hs'⟩
      · dsimp only at hj' hjk'
        by_cases hj3' : 3 ≤ j'.1; · rw [hc_ge3 j' k' hj' hjk' hj3', zero_mul]
        · rw [inl_apply_eq_zero_of_ge2 hj' hjk' hj hjk
            (by rintro ⟨rfl, rfl⟩; exact hne rfl)]; ring
      · rw [hc_inr s' hs', zero_mul]
  · exact hc_inr s hs

/-- Explicit 4-cycle basis $\mathcal{A}^n_{1,2} \cup \mathcal{B}^n_{1,2}$ of
`cyclicSubmoduleS (Fin n)` for $4 \le n$. -/
noncomputable def fourCycleBasisS {n : ℕ} (hn : 4 ≤ n) :
    Module.Basis (FourCycleBasisIdx n) ℝ (cyclicSubmoduleS (Fin n)) :=
  basisOfLinearIndependentOfCardEqFinrank' fourCycleBasisVecS
    linearIndependent_fourCycleBasisVecS
    (by rw [card_fourCycleBasisIdx (by omega), finrank_cyclicSubmoduleS (by simp; omega),
      Fintype.card_fin])

@[simp] lemma fourCycleBasisS_apply {n : ℕ} (hn : 4 ≤ n) (idx : FourCycleBasisIdx n) :
    fourCycleBasisS hn idx = fourCycleBasisVecS idx := by
  rw [fourCycleBasisS, coe_basisOfLinearIndependentOfCardEqFinrank']

/-- The span of all alternating 4-cycle vectors equals `cyclicSubmoduleS V` whenever $3 \le |V|$. -/
theorem span_fourCycleVecS_eq_cyclicSubmoduleS [Fintype V] (hn : 3 ≤ Fintype.card V) :
    Submodule.span ℝ {x : EuclideanSpace ℝ (V × V) |
      ∃ (i j k s : V) (hpair : [i, j, k, s].Nodup),
        x = (fourCycleVecS i j k s hpair : EuclideanSpace ℝ (V × V))} = cyclicSubmoduleS V := by
  let S := Submodule.span ℝ {x : EuclideanSpace ℝ (V × V) |
    ∃ (i j k s : V) (hpair : [i, j, k, s].Nodup),
      x = (fourCycleVecS i j k s hpair : EuclideanSpace ℝ (V × V))}
  have hS_le : S ≤ cyclicSubmoduleS V := Submodule.span_le.mpr (by
    rintro _ ⟨i, j, k, s, hpair, rfl⟩; exact (fourCycleVecS i j k s hpair).2)
  by_cases h4 : 4 ≤ Fintype.card V
  · have h_orth : Sᗮ ⊓ cyclicSubmoduleS V = ⊥ := by
      rw [eq_bot_iff]; intro p ⟨hp_orth, hp_cyc⟩
      have hp_four : ∀ a b c d : V, [a, b, c, d].Nodup →
          p (a, b) + p (c, d) = p (a, c) + p (b, d) := fun a b c d hpair ↦ by
        obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := (nodup_four_iff a b c d).mp hpair
        have hpair' : [a, b, d, c].Nodup :=
          (nodup_four_iff a b d c).mpr ⟨hab, had, hac, hbd, hbc, hcd.symm⟩
        have hedge := edgeInnerE_fourCycleVecS a b d c hpair' ⟨p, hp_cyc.2⟩
        rw [edgeInnerE_def, hp_orth _ (Submodule.subset_span ⟨a, b, d, c, hpair', rfl⟩),
          mul_zero] at hedge
        dsimp only at hedge; linarith [hp_cyc.2.1 d c, hp_cyc.2.1 c a]
      have hbot : p ∈ cpiSubmoduleS V ⊓ (cpiSubmoduleS V)ᗮ :=
        ⟨(mem_cpiSubmoduleS_iff_isClosedPathIndependentS h4 hp_cyc.2).mpr
          ((isClosedPathIndependentS_iff_fourTuple h4 (isSymEdgeField_curry_of_mem hp_cyc.2)).mpr
            hp_four), hp_cyc.1⟩
      rwa [(cpiSubmoduleS V).inf_orthogonal_eq_bot] at hbot
    have hsup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hS_le
    rwa [h_orth, sup_bot_eq] at hsup
  · have hbot : cyclicSubmoduleS V = ⊥ := Submodule.finrank_eq_zero.mp (by
      rw [finrank_cyclicSubmoduleS hn, show Fintype.card V = 3 by omega])
    exact le_antisymm hS_le fun x hx ↦ by
      rw [hbot] at hx; rw [(Submodule.mem_bot ℝ).mp hx]; exact S.zero_mem

end CyclicSubmoduleS

/-! ### Orthogonal Structure of $\mathbb{G}_S^n$ -/

section GSStructure

/-- Orthogonal projection onto `cpiSubmoduleS V` ($\mathcal{G}^n_{S, \mathrm{cpi}}$). -/
noncomputable def cpiPartS (V : Type*) [Fintype V] :
    EuclideanSpace ℝ (V × V) →L[ℝ] cpiSubmoduleS V :=
  (cpiSubmoduleS V).starProjection.codRestrict _ (Submodule.starProjection_apply_mem _)

/-- Orthogonal projection onto `cyclicSubmoduleS V` ($\mathcal{G}^n_{S, \mathrm{cyclic}}$). -/
noncomputable def cyclicPartS (V : Type*) [Fintype V] :
    EuclideanSpace ℝ (V × V) →L[ℝ] cyclicSubmoduleS V :=
  (cyclicSubmoduleS V).starProjection.codRestrict _ (Submodule.starProjection_apply_mem _)

variable {V : Type*} [Fintype V]

/-- Direct-sum intersection: $\mathbb{CPI}_S^n \cap \mathbb{C}_S^n = \{0\}$. -/
theorem cpiSubmoduleS_inf_cyclicSubmoduleS : cpiSubmoduleS V ⊓ cyclicSubmoduleS V = ⊥ := by
  rw [eq_bot_iff]; intro p ⟨hp1, hp2⟩
  have hp : p ∈ cpiSubmoduleS V ⊓ (cpiSubmoduleS V)ᗮ := ⟨hp1, hp2.1⟩
  rwa [(cpiSubmoduleS V).inf_orthogonal_eq_bot] at hp

/-- Direct-sum span: $\mathbb{CPI}_S^n + \mathbb{C}_S^n = \mathbb{G}_S^n$. -/
theorem cpiSubmoduleS_sup_cyclicSubmoduleS :
    cpiSubmoduleS V ⊔ cyclicSubmoduleS V = symEdgeSubmodule V := by
  rw [cyclicSubmoduleS_def]; exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (cpiSubmoduleS_le_symEdgeSubmodule (V := V))

lemma coe_cpiPartS_eq_starProjection (p : EuclideanSpace ℝ (V × V)) :
    (cpiPartS V p : EuclideanSpace ℝ (V × V)) = (cpiSubmoduleS V).starProjection p := by
  dsimp [cpiPartS]

lemma coe_cyclicPartS_eq_starProjection (p : EuclideanSpace ℝ (V × V)) :
    (cyclicPartS V p : EuclideanSpace ℝ (V × V)) = (cyclicSubmoduleS V).starProjection p := by
  dsimp [cyclicPartS]

/-- Orthogonal decomposition `cpiPartS V p + cyclicPartS V p = p` for any symmetric edge field
$p \in \mathbb{G}_S^n$. -/
theorem cpiPartS_add_cyclicPartS_of_mem_symEdge {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ symEdgeSubmodule V) :
    (cpiPartS V p : EuclideanSpace ℝ (V × V)) +
      (cyclicPartS V p : EuclideanSpace ℝ (V × V)) = p := by
  have hw_mem : p - (cpiPartS V p : EuclideanSpace ℝ (V × V)) ∈ cyclicSubmoduleS V :=
    ⟨by simp [coe_cpiPartS_eq_starProjection],
      Submodule.sub_mem _ hp (cpiSubmoduleS_le_symEdgeSubmodule (cpiPartS V p).2)⟩
  have hproj_w : (cyclicPartS V p : EuclideanSpace ℝ (V × V)) =
      p - (cpiPartS V p : EuclideanSpace ℝ (V × V)) := by
    rw [coe_cyclicPartS_eq_starProjection]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw_mem fun z hz ↦ ?_
    rw [sub_sub_cancel]; exact hz.1 _ (cpiPartS V p).2
  rw [hproj_w, add_sub_cancel]

/-- Uniqueness of the decomposition $p = p_1 + p_2$ with $p_1 \in \mathbb{CPI}_S^n$ and
$p_2 \in \mathbb{C}_S^n$. -/
theorem eq_cpiPartS_and_cyclicPartS_of_add {p p₁ p₂ : EuclideanSpace ℝ (V × V)}
    (hp₁ : p₁ ∈ cpiSubmoduleS V) (hp₂ : p₂ ∈ cyclicSubmoduleS V) (hsum : p = p₁ + p₂) :
    (cpiPartS V p : EuclideanSpace ℝ (V × V)) = p₁ ∧
      (cyclicPartS V p : EuclideanSpace ℝ (V × V)) = p₂ :=
  ⟨(coe_cpiPartS_eq_starProjection p).trans
      (Submodule.eq_starProjection_of_mem_orthogonal' hp₁ hp₂.1 hsum),
   (coe_cyclicPartS_eq_starProjection p).trans
      (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp₂ fun z hz ↦ by
        rw [show p - p₂ = p₁ by rw [hsum, add_sub_cancel_right]]; exact hz.1 p₁ hp₁)⟩

end GSStructure

/-! ### Formulas for $\mathcal{G}^n_{S, \mathrm{cpi}}$ and $\mathcal{G}^n_{S, \mathrm{cyclic}}$ -/

section ComputeGS
variable {V : Type*} [Fintype V]

/-- Vertex edge-sum $S_S(V_j) = \sum_{k \ne j} w(j, k)$ over all non-self neighbors of $j$. -/
@[expose] noncomputable def vertexSumS (w : V → V → ℝ) (j : V) : ℝ := by
  classical exact ∑ k ∈ Finset.univ.erase j, w j k

lemma vertexSumS_def (w : V → V → ℝ) (j : V) :
    vertexSumS w j = by classical exact ∑ k ∈ Finset.univ.erase j, w j k := rfl

lemma vertexSumS_eq_sum_erase [DecidableEq V] (w : V → V → ℝ) (j : V) :
    vertexSumS w j = ∑ k ∈ Finset.univ.erase j, w j k := by
  classical
  rw [vertexSumS_def]; convert rfl

lemma vertexSumS_eq_sum {w : V → V → ℝ} {j : V} (hw : w j j = 0) :
    vertexSumS w j = ∑ k : V, w j k := by
  classical
  rw [vertexSumS_eq_sum_erase,
    ← Finset.add_sum_erase Finset.univ (w j) (Finset.mem_univ j), hw, zero_add]

private lemma edgeInnerE_starBasisVecS {q : EuclideanSpace ℝ (V × V)}
    (hq : q ∈ symEdgeSubmodule V) (t : V) :
    edgeInnerE q (starBasisVecS t : EuclideanSpace ℝ (V × V)) =
      vertexSumS (fun a b ↦ q (a, b)) t := by
  classical
  rw [edgeInnerE_eq_edgeInner, edgeInner_def]
  have hterm : ∀ a b : V, q (a, b) * (starBasisVecS t : EuclideanSpace ℝ (V × V)) (a, b) =
      (if a = t then q (a, b) else 0) + (if b = t then q (a, b) else 0) := fun a b ↦ by
    rw [starBasisVecS_apply]
    by_cases hab : a = b; · subst hab; simp [hq.2 a]
    · rw [starBasisFunS_eq_add t hab]; split_ifs <;> ring
  have hsum : ∑ a : V, ∑ b : V, q (a, b) * (starBasisVecS t : EuclideanSpace ℝ (V × V)) (a, b) =
      (∑ b : V, q (t, b)) + ∑ a : V, q (a, t) := by
    simp_rw [hterm, Finset.sum_add_distrib]; congr 1; · rw [Finset.sum_comm]; simp
    · simp
  rw [hsum, show ∑ a : V, q (a, t) = ∑ b : V, q (t, b) from
    Finset.sum_congr rfl fun a _ ↦ hq.1 a t,
    ← vertexSumS_eq_sum (w := fun a b ↦ q (a, b)) (hq.2 t)]; ring

/-- Average Hamiltonian tour length $T(\mathcal{G}_S^n) = \frac{1}{|V| - 1} \sum_j S_S(V_j)$. -/
@[expose] noncomputable def avgHamiltonianS (w : V → V → ℝ) : ℝ :=
  (1 / ((Fintype.card V : ℝ) - 1)) * ∑ j : V, vertexSumS w j

lemma avgHamiltonianS_def (w : V → V → ℝ) :
    avgHamiltonianS w = (1 / ((Fintype.card V : ℝ) - 1)) * ∑ j : V, vertexSumS w j := rfl

/-- Closed-form vertex potential $\omega_j = \frac{1}{|V| - 2}(S_S(V_j) - \frac{1}{2}
T(\mathcal{G}_S^n))$. -/
@[expose] noncomputable def cpiVertexWeight (w : V → V → ℝ) (j : V) : ℝ :=
  (1 / ((Fintype.card V : ℝ) - 2)) * (vertexSumS w j - (1 / 2 : ℝ) * avgHamiltonianS w)

lemma cpiVertexWeight_def (w : V → V → ℝ) (j : V) : cpiVertexWeight w j =
    (1 / ((Fintype.card V : ℝ) - 2)) * (vertexSumS w j - (1 / 2 : ℝ) * avgHamiltonianS w) := rfl

/-- Identity $T(\mathcal{G}_S^n) = 2 \sum_{j \in V} \omega_j$ whenever $3 \le |V|$. -/
theorem avgHamiltonianS_eq_two_mul_sum_cpiVertexWeight (hn : 3 ≤ Fintype.card V)
    (w : V → V → ℝ) : avgHamiltonianS w = 2 * ∑ j : V, cpiVertexWeight w j := by
  have hn1 : ((Fintype.card V : ℝ) - 1) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card V ≠ 1))
  have hn2 : ((Fintype.card V : ℝ) - 2) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card V ≠ 2))
  have hsum : ∑ j : V, vertexSumS w j = ((Fintype.card V : ℝ) - 1) * avgHamiltonianS w := by
    rw [avgHamiltonianS_def, ← mul_assoc, mul_one_div_cancel hn1, one_mul]
  simp_rw [cpiVertexWeight_def]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]; field_simp [hn2]; ring

/-- Every vertex sum of the symmetric cyclic projection `cyclicPartS V p` vanishes. -/
theorem vertexSumS_cyclicPartS_eq_zero (p : EuclideanSpace ℝ (V × V)) (j : V) :
    vertexSumS (fun a b ↦ (cyclicPartS V p : EuclideanSpace ℝ (V × V)) (a, b)) j = 0 := by
  have hcyc := (cyclicPartS V p).2; rw [← edgeInnerE_starBasisVecS hcyc.2 j]
  exact (mem_orthogonal_iff_edgeInnerE (cpiSubmoduleS V) _).mp hcyc.1 _ (starBasisVecS j).2

/-- The total vertex sum of `cyclicPartS V p` vanishes. -/
theorem sum_vertexSumS_cyclicPartS_eq_zero (p : EuclideanSpace ℝ (V × V)) :
    ∑ j : V, vertexSumS (fun a b ↦ (cyclicPartS V p : EuclideanSpace ℝ (V × V)) (a, b)) j = 0 :=
  Finset.sum_eq_zero fun j _ ↦ vertexSumS_cyclicPartS_eq_zero p j

/-- Closed-form entry formula for the symmetric cpi projection `cpiPartS V p` when $3 \le |V|$. -/
theorem cpiPartS_apply (hn : 3 ≤ Fintype.card V) {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ symEdgeSubmodule V) (i j : V) [DecidableEq V] :
    (cpiPartS V p : EuclideanSpace ℝ (V × V)) (i, j) = if i = j then 0 else
        cpiVertexWeight (fun a b ↦ p (a, b)) i + cpiVertexWeight (fun a b ↦ p (a, b)) j := by
  classical
  let w : V → V → ℝ := fun a b ↦ p (a, b); let ω : V → ℝ := cpiVertexWeight w
  let v : EuclideanSpace ℝ (V × V) :=
    ((∑ s : V, ω s • starBasisVecS s : cpiSubmoduleS V) : EuclideanSpace ℝ (V × V))
  have hv_mem : v ∈ cpiSubmoduleS V := SetLike.coe_mem _
  have hv_apply : ∀ a b : V, v (a, b) = if a = b then 0 else ω a + ω b := fun a b ↦ by
    dsimp only [v]; rw [Submodule.coe_sum]
    change (∑ s : V, ω s • (starBasisVecS s : EuclideanSpace ℝ (V × V))) (a, b) = _
    rw [coe_sum_apply]; simp_rw [starBasisVecS_apply]
    split_ifs with hab; · subst hab; simp [starBasisFunS_eq_ite]
    · exact sum_smul_starBasisFunS ω hab
  have hproj : (cpiPartS V p : EuclideanSpace ℝ (V × V)) = v := by
    rw [coe_cpiPartS_eq_starProjection]
    refine eq_starProjection_of_mem_of_edgeInnerE_eq_zero (cpiSubmoduleS V) hv_mem
      ((mem_orthogonal_iff_edgeInnerE (cpiSubmoduleS V) (p - v)).mp
        (mem_orthogonal_cpiSubmoduleS_of_edgeInnerE fun t ↦ ?_))
    have hsub : p - v ∈ symEdgeSubmodule V :=
      Submodule.sub_mem _ hp (cpiSubmoduleS_le_symEdgeSubmodule hv_mem)
    rw [edgeInnerE_starBasisVecS hsub t, vertexSumS_eq_sum (hsub.2 t)]
    have hvsum : ∑ k : V, v (t, k) = ∑ k ∈ Finset.univ.erase t, (ω t + ω k) := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ v (t, k)) (Finset.mem_univ t), hv_apply t t]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp [hv_apply t k, (Finset.ne_of_mem_erase hk).symm]
    have hsum_er : ∑ k ∈ Finset.univ.erase t, (ω t + ω k) =
        ((Fintype.card V : ℝ) - 2) * ω t + ∑ k : V, ω k := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t),
        Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
      linarith [Finset.add_sum_erase Finset.univ ω (Finset.mem_univ t)]
    have hω_sum : ∑ k : V, ω k = (1 / 2 : ℝ) * avgHamiltonianS w := by
      linarith [avgHamiltonianS_eq_two_mul_sum_cpiVertexWeight hn w]
    have hn2 : ((Fintype.card V : ℝ) - 2) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card V ≠ 2))
    have hωt : ((Fintype.card V : ℝ) - 2) * ω t =
        vertexSumS w t - (1 / 2 : ℝ) * avgHamiltonianS w := by
      dsimp only [ω, cpiVertexWeight]; field_simp [hn2]
    have hdiff : ∑ k : V, (p - v) (t, k) = (∑ k : V, w t k) - ∑ k : V, v (t, k) := by
      simp [PiLp.sub_apply, Finset.sum_sub_distrib, w]
    rw [hdiff, hvsum, hsum_er, hω_sum, hωt, ← vertexSumS_eq_sum (hp.2 t)]; ring
  rw [hproj, hv_apply i j]

/-- Off-diagonal entry formula `(cpiPartS V p) (i, j) = ω_i + ω_j` for $i \ne j$ and
$3 \le |V|$. -/
theorem cpiPartS_apply_of_ne (hn : 3 ≤ Fintype.card V) {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ symEdgeSubmodule V) {i j : V} (hij : i ≠ j) :
    (cpiPartS V p : EuclideanSpace ℝ (V × V)) (i, j) =
      cpiVertexWeight (fun a b ↦ p (a, b)) i + cpiVertexWeight (fun a b ↦ p (a, b)) j := by
  classical
  simp [cpiPartS_apply hn hp i j, hij]

/-- Residual identity `cyclicPartS V p = p - cpiPartS V p` on $\mathbb{G}_S^n$. -/
theorem cyclicPartS_eq_sub {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ symEdgeSubmodule V) :
    (cyclicPartS V p : EuclideanSpace ℝ (V × V)) =
      p - (cpiPartS V p : EuclideanSpace ℝ (V × V)) :=
  eq_sub_of_add_eq' (cpiPartS_add_cyclicPartS_of_mem_symEdge hp)

/-- Closed-form entry formula for the symmetric cyclic residual `cyclicPartS V p` when
$3 \le |V|$. -/
theorem cyclicPartS_apply (hn : 3 ≤ Fintype.card V) {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ symEdgeSubmodule V) (i j : V) [DecidableEq V] :
    (cyclicPartS V p : EuclideanSpace ℝ (V × V)) (i, j) = p (i, j) - if i = j then 0 else
        cpiVertexWeight (fun a b ↦ p (a, b)) i + cpiVertexWeight (fun a b ↦ p (a, b)) j := by
  rw [cyclicPartS_eq_sub hp, PiLp.sub_apply, cpiPartS_apply hn hp]

/-- For $3 \le |V|$ and $p \in \mathbb{G}_S^n$, the weighted length of any Hamiltonian cycle $c$
equals $T(\mathcal{G}_S^n)$ plus the weighted length of $c$ in `cyclicPartS V p`. -/
theorem walkLength_hamiltonian_eq_avgHamiltonianS_add_cyclicPartS (hn : 3 ≤ Fintype.card V)
    [DecidableEq V] {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ symEdgeSubmodule V) {u : V}
    (c : (⊤ : SimpleGraph V).Walk u u) (hc : c.IsHamiltonianCycle) :
    walkLength (fun a b ↦ p (a, b)) c = avgHamiltonianS (fun a b ↦ p (a, b)) +
        walkLength (fun a b ↦ (cyclicPartS V p : EuclideanSpace ℝ (V × V)) (a, b)) c := by
  have hsplit : (fun a b ↦ p (a, b)) =
      (fun a b ↦ (cpiPartS V p : EuclideanSpace ℝ (V × V)) (a, b)) +
        (fun a b ↦ (cyclicPartS V p : EuclideanSpace ℝ (V × V)) (a, b)) := by
    ext a b; simpa [Pi.add_apply, PiLp.add_apply] using congrArg
      (fun x : EuclideanSpace ℝ (V × V) ↦ x (a, b))
      (cpiPartS_add_cyclicPartS_of_mem_symEdge hp).symm
  have hcpi_w : ∀ i j : V, i ≠ j → (cpiPartS V p : EuclideanSpace ℝ (V × V)) (i, j) =
      cpiVertexWeight (fun a b ↦ p (a, b)) i + cpiVertexWeight (fun a b ↦ p (a, b)) j :=
    fun _ _ hij ↦ cpiPartS_apply_of_ne hn hp hij
  have hcpi_len := walkLength_isHamiltonianCycle_add_weights hcpi_w c hc
  rw [← avgHamiltonianS_eq_two_mul_sum_cpiVertexWeight hn] at hcpi_len
  conv_lhs => rw [hsplit, walkLength_add, hcpi_len]

/-- A symmetric edge field whose vertex sums all vanish lies in $\mathbb{C}_S^n$. -/
theorem mem_cyclicSubmoduleS_of_vertexSumS_eq_zero {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ symEdgeSubmodule V) (hsum : ∀ j : V, vertexSumS (fun a b ↦ p (a, b)) j = 0) :
    p ∈ cyclicSubmoduleS V := ⟨mem_orthogonal_cpiSubmoduleS_of_edgeInnerE fun t ↦ by
    rw [edgeInnerE_starBasisVecS hp t, hsum t], hp⟩

/-- Characterization of $\mathbb{C}_S^n$ inside $\mathbb{G}_S^n$ by vanishing vertex sums
$S_S(V_j) = 0$ for all $j \in V$. -/
theorem mem_cyclicSubmoduleS_iff_vertexSumS_eq_zero {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ symEdgeSubmodule V) :
    (∀ j : V, vertexSumS (fun a b ↦ p (a, b)) j = 0) ↔ p ∈ cyclicSubmoduleS V := by
  refine ⟨mem_cyclicSubmoduleS_of_vertexSumS_eq_zero hp, fun hcyc j ↦ ?_⟩
  rw [← edgeInnerE_starBasisVecS hp j]
  exact (mem_orthogonal_iff_edgeInnerE (cpiSubmoduleS V) p).mp hcyc.1 _ (starBasisVecS j).2

end ComputeGS

end Papers.arxiv_2204_11987
