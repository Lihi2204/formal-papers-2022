module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-Jing Ma, Feng Wang, Xian-Yuan Wu,
   Kai-Yuan Cai, "Minimal Joint Entropy and Order-Preserving Couplings", arXiv:2206.03676 (v1),
   https://arxiv.org/abs/2206.03676. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03676.LocalOptimization
public import Papers.arxiv_2206_03676.StrassenAndMeet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Order-Preserving Reduction and Minimum-Entropy Couplings

Formalization of the main theorem (Section 1, Theorem 1.4), the variational reduction to
order-preserving couplings (Eq. `(1.9)`), and the inductive optimization proof (Section 3,
Theorem 3.2) from Ya-Jing Ma, Feng Wang, Xian-Yuan Wu, and Kai-Yuan Cai,
*Minimal Joint Entropy and Order-Preserving Couplings* (`arXiv:2206.03676v1`).

## Main declarations

- `orderPreserving_entropy_le_of_mem_isoentropyCouplingSet`:
  every isoentropy coupling $P \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})$ admits an
  order-preserving coupling $P' \in \mathcal{O}(\mathbf{p}, \mathbf{q})$ with $H(P') \le H(P)$.
- `orderPreserving_entropy_lt_of_not_matrixPermEquiv`:
  if $P \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})$ is not permutation-equivalent to any
  $Q \in \mathcal{O}(\mathbf{p}, \mathbf{q})$, then some $P' \in \mathcal{O}(\mathbf{p},
  \mathbf{q})$ satisfies $H(P') < H(P)$.
- `exists_orderPreserving_matrixPermEquiv_of_isMinOn`,
  `exists_isMinOn_orderPreservingCouplingSet`:
  every minimum-entropy coupling in $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$ is
  permutation-equivalent to an order-preserving minimizer, and an order-preserving minimizer
  always exists.
- `sInf_entropy_isoentropyCouplingSet_eq_orderPreserving`,
  `sInf_entropy_couplingSet_eq_orderPreserving`,
  `entropy_meetDist_le_sInf_orderPreserving`:
  variational equivalence of minimum joint Shannon entropy over
  $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$, $\mathcal{C}(\mathbf{p}, \mathbf{q})$, and
  $\mathcal{O}(\mathbf{p}, \mathbf{q})$, together with the meet-distribution lower bound.
- `exists_orderPreserving_matrixPermEquiv_of_isMinOn_couplingSet`,
  `exists_orderPreserving_matrixPermEquiv_of_isMinOn_couplingSet_rep`:
  any minimum-entropy coupling $\tilde{P} \in \mathcal{C}(\mathbf{p}, \mathbf{q})$ is
  permutation-equivalent to an order-preserving coupling in $\mathcal{O}(\bar{\mathbf{p}},
  \bar{\mathbf{q}})$.

## Source correspondence

In `main.tex` (`arXiv:2206.03676v1`):
- Section 3, Theorem 3.2: `orderPreserving_entropy_le_of_mem_isoentropyCouplingSet`,
  `orderPreserving_entropy_lt_of_not_matrixPermEquiv`.
- Section 1, Theorem 1.4 (Part 1, repaired up to row/column permutation equivalence):
  `exists_orderPreserving_matrixPermEquiv_of_isMinOn`,
  `exists_isMinOn_orderPreservingCouplingSet`.
- Section 1, Eq. `(1.9)` and combined Eqs. `(1.6')`, `(1.7)`:
  `sInf_entropy_isoentropyCouplingSet_eq_orderPreserving`,
  `sInf_entropy_couplingSet_eq_orderPreserving`,
  `entropy_meetDist_le_sInf_orderPreserving`.
- Section 1, Theorem 1.4 (Part 2):
  `exists_orderPreserving_matrixPermEquiv_of_isMinOn_couplingSet`,
  `exists_orderPreserving_matrixPermEquiv_of_isMinOn_couplingSet_rep`.

## Formalization Notes

In the first sentence of Theorem 1.4, the literal claim that every minimizer
$\hat{P} \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})$ is itself order-preserving does not hold
because $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$ and $H$ are invariant under row and column
permutations (`mem_isoentropyCouplingSet_of_matrixPermEquiv`, `entropy_eq_of_matrixPermEquiv`);
the sharp statement (`exists_orderPreserving_matrixPermEquiv_of_isMinOn`) is that every
minimizer in $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$ is permutation-equivalent to an element of
$\mathcal{O}(\mathbf{p}, \mathbf{q})$, and that an order-preserving minimizer exists.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2206_03676

section InductiveReduction

private lemma swapMatrix_conj_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (a b c d i j : Fin n) :
    ((swapMatrix a b * M) * swapMatrix c d) i j =
      M (Equiv.swap a b i) (Equiv.swap c d j) := by
  simp

private lemma swapMatrix_conj_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (a b c d : Fin n) :
    ∀ i j, 0 ≤ ((swapMatrix a b * M) * swapMatrix c d) i j := fun i j ↦ by
  simp [hM]

private lemma swapMatrix_conj_col_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (a b c d : Fin n) :
    ∑ i, ((swapMatrix a b * M) * swapMatrix c d) i c = ∑ i, M i d := by
  simp only [swapMatrix_conj_apply, Equiv.swap_apply_left]
  exact Fintype.sum_equiv (Equiv.swap a b) (fun i ↦ M (Equiv.swap a b i) d)
    (fun i ↦ M i d) fun _ ↦ rfl

private lemma swapMatrix_conj_row_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (a b c d : Fin n) :
    ∑ j, ((swapMatrix a b * M) * swapMatrix c d) a j = ∑ j, M b j := by
  simp only [swapMatrix_conj_apply, Equiv.swap_apply_left]
  exact Fintype.sum_equiv (Equiv.swap c d) (fun j ↦ M b (Equiv.swap c d j))
    (fun j ↦ M b j) fun _ ↦ rfl

private lemma fin_exists_succ_of_ne_zero {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0) :
    ∃ a : Fin n, a.succ = i := by
  have hpos : 0 < i.val := Fin.pos_iff_ne_zero.2 hi
  exact ⟨⟨i.val - 1, by omega⟩, Fin.ext (by simp [Nat.sub_add_cancel hpos])⟩

private lemma fin_exists_castSucc_of_ne_last {n : ℕ} {j : Fin (n + 1)}
    (hj : j ≠ Fin.last n) :
    ∃ b : Fin n, b.castSucc = j := by
  have hval : j.val < n := lt_of_le_of_ne (Fin.is_le j) (Fin.val_ne_of_ne hj)
  exact ⟨⟨j.val, hval⟩, rfl⟩

private def optTraceReduceStep (m : ℕ) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) :
    (Σ M₃ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ,
      OptTrace M M₃ ×'
        ((∀ i j, 0 ≤ M₃ i j) ∧ ∀ i : Fin (m + 2), 0 < i.val → M₃ i 0 = 0)) ⊕
    (Σ M₃ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ,
      OptTrace M M₃ ×'
        ((∀ i j, 0 ≤ M₃ i j) ∧ ∀ j : Fin (m + 2), j.val < m + 1 →
          M₃ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ j = 0)) := by
  classical
  let hex := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).exists_max_image
    (fun z ↦ M z.1 z.2) ⟨(0, 0), Finset.mem_univ _⟩
  let i₀ : Fin (m + 2) := (Classical.choose hex).1
  let j₀ : Fin (m + 2) := (Classical.choose hex).2
  have hmax₀ : ∀ a b : Fin (m + 2), M a b ≤ M i₀ j₀ :=
    fun a b ↦ (Classical.choose_spec hex).2 (a, b) (Finset.mem_univ _)
  by_cases hsum : ∑ i, M i j₀ ≤ ∑ j, M i₀ j
  · refine Sum.inl ?_
    let M₂ := (swapMatrix 0 i₀ * M) * swapMatrix 0 j₀
    have hM₂ : ∀ i j, 0 ≤ M₂ i j := swapMatrix_conj_nonneg hM 0 i₀ 0 j₀
    have hM₂_00 : M₂ 0 0 = M i₀ j₀ := by simp [M₂]
    have hmax₂ : ∀ i j, M₂ i j ≤ M₂ 0 0 := fun i j ↦ by
      rw [hM₂_00]
      simpa [M₂] using hmax₀ _ _
    have hsum₂ : ∑ i, M₂ i 0 ≤ ∑ j, M₂ 0 j := by
      rw [swapMatrix_conj_col_sum, swapMatrix_conj_row_sum]
      exact hsum
    obtain ⟨M₃, t₃, _, hM₃, _, _, ⟨_, hclr⟩, _⟩ :=
      lemma4Primary (by omega : 2 ≤ m + 2) M₂ hM₂ hmax₂ hsum₂
    exact ⟨M₃, .swapRow 0 i₀ (.swapCol 0 j₀ t₃), hM₃, hclr⟩
  · refine Sum.inr ?_
    let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    let M₂ := (swapMatrix last i₀ * M) * swapMatrix last j₀
    have hM₂ : ∀ i j, 0 ≤ M₂ i j := swapMatrix_conj_nonneg hM last i₀ last j₀
    have hM₂_last : M₂ last last = M i₀ j₀ := by simp [M₂]
    have hmax₂ : ∀ i j, M₂ i j ≤ M₂ last last := fun i j ↦ by
      rw [hM₂_last]
      simpa [M₂] using hmax₀ _ _
    have hsum₂ : ∑ j, M₂ last j ≤ ∑ i, M₂ i last := by
      rw [swapMatrix_conj_row_sum, swapMatrix_conj_col_sum]
      exact le_of_not_ge hsum
    obtain ⟨M₃, t₃, _, hM₃, _, _, ⟨_, hclr⟩, _⟩ :=
      lemma4Resp (by omega : 2 ≤ m + 2) M₂ hM₂ hmax₂ hsum₂
    exact ⟨M₃, .swapRow last i₀ (.swapCol last j₀ t₃), hM₃, hclr⟩

private def optTraceToUpperTriangular :
    (m : ℕ) → (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) →
    (∀ i j, 0 ≤ M i j) →
    Σ M' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ,
      OptTrace M M' ×' (∀ i j : Fin (m + 2), j < i → M' i j = 0)
  | 0, M, hM =>
    match optTraceReduceStep 0 M hM with
    | Sum.inl ⟨M₃, t₃, _, hclr⟩ =>
      ⟨M₃, t₃, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    | Sum.inr ⟨M₃, t₃, _, hclr⟩ =>
      ⟨M₃, t₃, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  | k + 1, M, hM =>
    match optTraceReduceStep (k + 1) M hM with
    | Sum.inl ⟨M₃, t₃, hM₃, hclr⟩ =>
      let ⟨N', tN, hN'⟩ := optTraceToUpperTriangular k
        (M₃.submatrix Fin.succ Fin.succ) (fun a b ↦ hM₃ a.succ b.succ)
      let ⟨M', t₄, hsub, _, hkeep, _⟩ := OptTrace.embedSucc M₃ tN
      have hcol0 : ∀ a : Fin (k + 2), M' a.succ 0 = 0 :=
        hkeep fun a ↦ hclr a.succ (Fin.succ_pos a)
      ⟨M', t₃.trans t₄, fun i j hij ↦ by
        induction j using Fin.cases with
        | zero =>
          obtain ⟨a, rfl⟩ := fin_exists_succ_of_ne_zero hij.ne'
          exact hcol0 a
        | succ b =>
          obtain ⟨a, rfl⟩ :=
            fin_exists_succ_of_ne_zero (lt_of_le_of_lt (Fin.zero_le b.succ) hij).ne'
          have hab : b < a := Fin.succ_lt_succ_iff.1 hij
          have hval := hN' a b hab
          rwa [← hsub, Matrix.submatrix_apply] at hval⟩
    | Sum.inr ⟨M₃, t₃, hM₃, hclr⟩ =>
      let ⟨N', tN, hN'⟩ := optTraceToUpperTriangular k
        (M₃.submatrix Fin.castSucc Fin.castSucc) (fun a b ↦ hM₃ a.castSucc b.castSucc)
      let ⟨M', t₄, hsub, _, hkeep, _⟩ := OptTrace.embedCastSucc M₃ tN
      have hrowL : ∀ b : Fin (k + 2), M' (Fin.last (k + 2)) b.castSucc = 0 :=
        hkeep fun b ↦ hclr b.castSucc b.isLt
      ⟨M', t₃.trans t₄, fun i j hij ↦ by
        induction i using Fin.lastCases with
        | last =>
          obtain ⟨b, rfl⟩ := fin_exists_castSucc_of_ne_last hij.ne
          exact hrowL b
        | cast a =>
          obtain ⟨b, rfl⟩ :=
            fin_exists_castSucc_of_ne_last (lt_of_lt_of_le hij (Fin.le_last a.castSucc)).ne
          have hab : b < a := Fin.castSucc_lt_castSucc_iff.1 hij
          have hval := hN' a b hab
          rwa [← hsub, Matrix.submatrix_apply] at hval⟩

private lemma pmf_of_optTrace {n : ℕ} {p q : PMF (Fin n)} {P : PMF (Fin n × Fin n)}
    (hP : P ∈ IsoentropyCouplingSet p q) {M' : Matrix (Fin n) (Fin n) ℝ}
    (t : OptTrace (toRealMatrix P) M') (hut : ∀ i j : Fin n, j < i → M' i j = 0) :
    ∃ P' ∈ OrderPreservingCouplingSet p q,
      InformationTheory.pmfShannonEntropyReal P' ≤ InformationTheory.pmfShannonEntropyReal P ∧
      (InformationTheory.pmfShannonEntropyReal P' = InformationTheory.pmfShannonEntropyReal P →
        MatrixPermEquiv P P') := by
  have hM : ∀ i j, 0 ≤ toRealMatrix P i j := toRealMatrix_nonneg P
  have hM' : ∀ i j, 0 ≤ M' i j := t.nonneg hM
  obtain ⟨σ, τ, hrow, hcol⟩ := t.exists_perm_marginals
  have hsumM' : ∑ i : Fin n, ∑ j : Fin n, M' i j = 1 := by
    calc ∑ i : Fin n, ∑ j : Fin n, M' i j
        = ∑ i : Fin n, ∑ j : Fin n, toRealMatrix P (σ i) j :=
          Finset.sum_congr rfl fun i _ ↦ hrow i
      _ = ∑ i : Fin n, ∑ j : Fin n, toRealMatrix P i j :=
          Fintype.sum_equiv σ (fun i ↦ ∑ j : Fin n, toRealMatrix P (σ i) j)
            (fun i ↦ ∑ j : Fin n, toRealMatrix P i j) fun _ ↦ rfl
      _ = 1 := toRealMatrix_sum P
  let P' : PMF (Fin n × Fin n) :=
    PMF.ofFintype (fun z : Fin n × Fin n ↦ ENNReal.ofReal (M' z.1 z.2))
      (by
        rw [Fintype.sum_prod_type]
        simp_rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hM' _ j]
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM' i j,
          hsumM', ENNReal.ofReal_one])
  have htoReal : toRealMatrix P' = M' :=
    Matrix.ext fun i j ↦ ENNReal.toReal_ofReal (hM' i j)
  obtain ⟨σ₀, τ₀, hfst, hsnd⟩ := (mem_isoentropyCouplingSet_iff p q P).1 hP
  have hP'fst : P'.map Prod.fst = permDist (σ₀ * σ) p := by
    rw [P'.map_fst_eq_iff_fintype (permDist (σ₀ * σ) p)]
    intro i
    refine (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.sum_ne_top.mpr fun j _ ↦ P'.apply_ne_top (i, j))
      ((permDist (σ₀ * σ) p).apply_ne_top i)).1 ?_
    rw [ENNReal.toReal_sum fun j _ ↦ P'.apply_ne_top (i, j)]
    simp_rw [← toRealMatrix_apply, htoReal]
    rw [hrow i]
    simp_rw [toRealMatrix_apply]
    rw [← ENNReal.toReal_sum fun j _ ↦ P.apply_ne_top (σ i, j),
      ← PMF.map_fst_apply_fintype P (σ i), hfst, permDist_apply, permDist_apply]
    rfl
  have hP'snd : P'.map Prod.snd = permDist (τ₀ * τ) q := by
    rw [P'.map_snd_eq_iff_fintype (permDist (τ₀ * τ) q)]
    intro j
    refine (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.sum_ne_top.mpr fun i _ ↦ P'.apply_ne_top (i, j))
      ((permDist (τ₀ * τ) q).apply_ne_top j)).1 ?_
    rw [ENNReal.toReal_sum fun i _ ↦ P'.apply_ne_top (i, j)]
    simp_rw [← toRealMatrix_apply, htoReal]
    rw [hcol j]
    simp_rw [toRealMatrix_apply]
    rw [← ENNReal.toReal_sum fun i _ ↦ P.apply_ne_top (i, τ j),
      ← PMF.map_snd_apply_fintype P (τ j), hsnd, permDist_apply, permDist_apply]
    rfl
  have hP'_iso : P' ∈ IsoentropyCouplingSet p q :=
    (mem_isoentropyCouplingSet_iff p q P').2 ⟨σ₀ * σ, τ₀ * τ, hP'fst, hP'snd⟩
  have hP'_ord : IsOrderPreserving P' := (isOrderPreserving_iff P').2 fun i j hij ↦ by
    change ENNReal.ofReal (M' i j) = 0
    rw [hut i j hij, ENNReal.ofReal_zero]
  have hP'_mem : P' ∈ OrderPreservingCouplingSet p q :=
    (mem_orderPreservingCouplingSet_iff p q P').2 ⟨hP'_iso, hP'_ord⟩
  have hent_le : InformationTheory.pmfShannonEntropyReal P' ≤
      InformationTheory.pmfShannonEntropyReal P := by
    rw [← matrixEntropy_toRealMatrix P', ← matrixEntropy_toRealMatrix P, htoReal]
    exact t.entropy_le hM
  refine ⟨P', hP'_mem, hent_le, fun hent_eq ↦ ?_⟩
  rw [← matrixEntropy_toRealMatrix P', ← matrixEntropy_toRealMatrix P, htoReal] at hent_eq
  have hnstrict : ¬ t.hasStrictStep := (t.entropy_eq_iff_not_hasStrictStep hM).1 hent_eq
  obtain ⟨σ₁, τ₁, hperm⟩ := t.permEquiv_of_not_hasStrictStep hnstrict
  refine (matrixPermEquiv_iff_exists_perm P P').2 ⟨σ₁.symm, τ₁.symm, fun i j ↦ ?_⟩
  refine (ENNReal.toReal_eq_toReal_iff'
    (P.apply_ne_top (i, j)) (P'.apply_ne_top (σ₁.symm i, τ₁.symm j))).1 ?_
  have h1 := hperm (σ₁.symm i) (τ₁.symm j)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← htoReal, toRealMatrix_apply,
    toRealMatrix_apply] at h1
  exact h1.symm

end InductiveReduction

section MainTheorems

/-- Every isoentropy coupling $P \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})$ on $\mathrm{Fin}\,n$
($n \ge 2$) can be transformed into an order-preserving coupling $P' \in \mathcal{O}(\mathbf{p},
\mathbf{q})$ with joint Shannon entropy at most $H(P)$. -/
theorem orderPreserving_entropy_le_of_mem_isoentropyCouplingSet {n : ℕ} (hn : 2 ≤ n)
    (p q : PMF (Fin n)) {P : PMF (Fin n × Fin n)} (hP : P ∈ IsoentropyCouplingSet p q) :
    ∃ P' ∈ OrderPreservingCouplingSet p q,
      InformationTheory.pmfShannonEntropyReal P' ≤ InformationTheory.pmfShannonEntropyReal P := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  subst hm
  obtain ⟨M', t, hut⟩ := optTraceToUpperTriangular m (toRealMatrix P) (toRealMatrix_nonneg P)
  obtain ⟨P', hP'_mem, hent_le, _⟩ := pmf_of_optTrace hP t hut
  exact ⟨P', hP'_mem, hent_le⟩

/-- If an isoentropy coupling $P \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})$ ($n \ge 2$) is not
row/column permutation-equivalent to any order-preserving coupling in $\mathcal{O}(\mathbf{p},
\mathbf{q})$, then there exists $P' \in \mathcal{O}(\mathbf{p}, \mathbf{q})$ with strictly
smaller joint Shannon entropy $H(P') < H(P)$. -/
theorem orderPreserving_entropy_lt_of_not_matrixPermEquiv {n : ℕ} (hn : 2 ≤ n)
    (p q : PMF (Fin n)) {P : PMF (Fin n × Fin n)} (hP : P ∈ IsoentropyCouplingSet p q)
    (hne : ¬ ∃ Q ∈ OrderPreservingCouplingSet p q, MatrixPermEquiv P Q) :
    ∃ P' ∈ OrderPreservingCouplingSet p q,
      InformationTheory.pmfShannonEntropyReal P' < InformationTheory.pmfShannonEntropyReal P := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  subst hm
  obtain ⟨M', t, hut⟩ := optTraceToUpperTriangular m (toRealMatrix P) (toRealMatrix_nonneg P)
  obtain ⟨P', hP'_mem, hent_le, hperm_of_eq⟩ := pmf_of_optTrace hP t hut
  exact ⟨P', hP'_mem, lt_of_le_of_ne hent_le fun hent_eq ↦
    hne ⟨P', hP'_mem, hperm_of_eq hent_eq⟩⟩

/-- Any coupling $\hat{P} \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})$ ($n \ge 2$) minimizing
joint Shannon entropy over $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$ is row/column
permutation-equivalent to an order-preserving coupling $Q \in \mathcal{O}(\mathbf{p},
\mathbf{q})$. -/
theorem exists_orderPreserving_matrixPermEquiv_of_isMinOn {n : ℕ} (hn : 2 ≤ n)
    (p q : PMF (Fin n)) {Phat : PMF (Fin n × Fin n)}
    (hPhat : Phat ∈ IsoentropyCouplingSet p q)
    (hmin : ∀ P ∈ IsoentropyCouplingSet p q,
      InformationTheory.pmfShannonEntropyReal Phat ≤
        InformationTheory.pmfShannonEntropyReal P) :
    ∃ Q ∈ OrderPreservingCouplingSet p q, MatrixPermEquiv Phat Q := by
  by_contra hne
  obtain ⟨P', hP', hlt⟩ := orderPreserving_entropy_lt_of_not_matrixPermEquiv hn p q hPhat hne
  exact absurd (hmin P' (orderPreservingCouplingSet_subset_isoentropyCouplingSet p q hP'))
    (not_le_of_gt hlt)

/-- For any $n \ge 2$ and distributions $\mathbf{p}, \mathbf{q}$ on $\mathrm{Fin}\,n$, there
exists an order-preserving coupling $\hat{P} \in \mathcal{O}(\mathbf{p}, \mathbf{q})$ attaining
the minimum joint Shannon entropy over $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$. -/
theorem exists_isMinOn_orderPreservingCouplingSet {n : ℕ} (hn : 2 ≤ n)
    (p q : PMF (Fin n)) :
    ∃ Phat ∈ OrderPreservingCouplingSet p q,
      ∀ P ∈ IsoentropyCouplingSet p q,
        InformationTheory.pmfShannonEntropyReal Phat ≤
          InformationTheory.pmfShannonEntropyReal P := by
  obtain ⟨P₀, hP₀, hmin₀⟩ := exists_isMinOn_isoentropyCouplingSet p q
  obtain ⟨Phat, hPhat, hle⟩ := orderPreserving_entropy_le_of_mem_isoentropyCouplingSet hn p q hP₀
  exact ⟨Phat, hPhat, fun P hP ↦ hle.trans (hmin₀ P hP)⟩

/-- Variational reduction of the minimum joint Shannon entropy over $\mathcal{C}_e(\mathbf{p},
\mathbf{q})$ to the order-preserving coupling set $\mathcal{O}(\mathbf{p}, \mathbf{q})$ for
$n \ge 2$. -/
theorem sInf_entropy_isoentropyCouplingSet_eq_orderPreserving {n : ℕ} (hn : 2 ≤ n)
    (p q : PMF (Fin n)) :
    sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p q) =
      sInf (InformationTheory.pmfShannonEntropyReal '' OrderPreservingCouplingSet p q) := by
  obtain ⟨Phat, hPhat, hmin⟩ := exists_isMinOn_orderPreservingCouplingSet hn p q
  have hmem_iso : Phat ∈ IsoentropyCouplingSet p q :=
    orderPreservingCouplingSet_subset_isoentropyCouplingSet p q hPhat
  have h1 : InformationTheory.pmfShannonEntropyReal Phat =
      sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p q) :=
    (isMinOn_isoentropyCouplingSet_iff_eq_sInf hmem_iso).1 hmin
  have hbdd : BddBelow
      (InformationTheory.pmfShannonEntropyReal '' OrderPreservingCouplingSet p q) :=
    ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ InformationTheory.pmfShannonEntropyReal_nonneg _⟩
  have h2 : InformationTheory.pmfShannonEntropyReal Phat =
      sInf (InformationTheory.pmfShannonEntropyReal '' OrderPreservingCouplingSet p q) := by
    refine le_antisymm ?_ (csInf_le hbdd ⟨Phat, hPhat, rfl⟩)
    refine le_csInf ⟨_, ⟨Phat, hPhat, rfl⟩⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    exact hmin P (orderPreservingCouplingSet_subset_isoentropyCouplingSet p q hP)
  exact h1.symm.trans h2

/-- Minimum joint Shannon entropy over fixed-marginal couplings $\mathcal{C}(\mathbf{p},
\mathbf{q})$ equals the minimum joint Shannon entropy over order-preserving couplings
$\mathcal{O}(\bar{\mathbf{p}}, \bar{\mathbf{q}})$ whenever $\mathbf{p} \sim \bar{\mathbf{p}}$
and $\mathbf{q} \sim \bar{\mathbf{q}}$ ($n \ge 2$). -/
theorem sInf_entropy_couplingSet_eq_orderPreserving {n : ℕ} (hn : 2 ≤ n)
    {p q pbar qbar : PMF (Fin n)} (hp : DistEquiv p pbar) (hq : DistEquiv q qbar) :
    sInf (InformationTheory.pmfShannonEntropyReal '' CouplingSet p q) =
      sInf (InformationTheory.pmfShannonEntropyReal '' OrderPreservingCouplingSet pbar qbar) := by
  rw [sInf_entropy_couplingSet_eq_isoentropyCouplingSet hp hq,
    sInf_entropy_isoentropyCouplingSet_eq_orderPreserving hn pbar qbar]

/-- For isoentropy distributions $\mathbf{p}, \mathbf{q} \in \bar{\mathcal{P}}_n$ ($n \ge 2$),
the Shannon entropy of the meet distribution $\mathbf{p} \wedge \mathbf{q}$ bounds from below
the infimum of joint Shannon entropy over $\mathcal{O}(\mathbf{p}, \mathbf{q})$. -/
theorem entropy_meetDist_le_sInf_orderPreserving {n : ℕ} (hn : 2 ≤ n)
    {p q : PMF (Fin n)} (hp : IsIsoentropy p) (hq : IsIsoentropy q) :
    InformationTheory.pmfShannonEntropyReal (meetDist p q hp hq) ≤
      sInf (InformationTheory.pmfShannonEntropyReal '' OrderPreservingCouplingSet p q) := by
  rw [← sInf_entropy_isoentropyCouplingSet_eq_orderPreserving hn p q]
  exact entropy_meetDist_le_sInf hp hq

/-- If $\tilde{P} \in \mathcal{C}(\mathbf{p}, \mathbf{q})$ minimizes joint Shannon entropy over
$\mathcal{C}(\mathbf{p}, \mathbf{q})$ ($n \ge 2$) and $\bar{\mathbf{p}}, \bar{\mathbf{q}} \in
\bar{\mathcal{P}}_n$ satisfy $\mathbf{p} \sim \bar{\mathbf{p}}$ and $\mathbf{q} \sim
\bar{\mathbf{q}}$, then there exists an order-preserving coupling $\hat{P} \in
\mathcal{O}(\bar{\mathbf{p}}, \bar{\mathbf{q}})$ such that $\tilde{P} \sim \hat{P}$. -/
theorem exists_orderPreserving_matrixPermEquiv_of_isMinOn_couplingSet {n : ℕ} (hn : 2 ≤ n)
    {p q : PMF (Fin n)} (pbar qbar : {r : PMF (Fin n) // IsIsoentropy r})
    (hpbar : DistEquiv p pbar.1) (hqbar : DistEquiv q qbar.1)
    {Ptilde : PMF (Fin n × Fin n)} (hPtilde : Ptilde ∈ CouplingSet p q)
    (hmin : ∀ P ∈ CouplingSet p q,
      InformationTheory.pmfShannonEntropyReal Ptilde ≤
        InformationTheory.pmfShannonEntropyReal P) :
    ∃ Phat ∈ OrderPreservingCouplingSet pbar.1 qbar.1, MatrixPermEquiv Ptilde Phat := by
  have hPtilde_iso : Ptilde ∈ IsoentropyCouplingSet pbar.1 qbar.1 := by
    rw [← isoentropyCouplingSet_eq_of_distEquiv hpbar hqbar]
    exact couplingSet_subset_isoentropyCouplingSet p q hPtilde
  refine exists_orderPreserving_matrixPermEquiv_of_isMinOn hn pbar.1 qbar.1 hPtilde_iso ?_
  intro P hP
  rw [← isoentropyCouplingSet_eq_of_distEquiv hpbar hqbar] at hP
  obtain ⟨⟨R, hR⟩, hQuot⟩ :=
    couplingToIsoentropyQuotient_surjective p q (Quotient.mk _ ⟨P, hP⟩)
  rw [couplingToIsoentropyQuotient_apply] at hQuot
  exact (hmin R hR).trans_eq (entropy_eq_of_matrixPermEquiv (Quotient.exact hQuot))

/-- Canonical isoentropy representative form of the fixed-marginal optimality theorem: any
minimum-entropy coupling $\tilde{P} \in \mathcal{C}(\mathbf{p}, \mathbf{q})$ ($n \ge 2$) is
permutation-equivalent to an order-preserving coupling in
$\mathcal{O}(\bar{\mathbf{p}}, \bar{\mathbf{q}})$. -/
theorem exists_orderPreserving_matrixPermEquiv_of_isMinOn_couplingSet_rep {n : ℕ}
    (hn : 2 ≤ n) {p q : PMF (Fin n)} {Ptilde : PMF (Fin n × Fin n)}
    (hPtilde : Ptilde ∈ CouplingSet p q)
    (hmin : ∀ P ∈ CouplingSet p q,
      InformationTheory.pmfShannonEntropyReal Ptilde ≤
        InformationTheory.pmfShannonEntropyReal P) :
    ∃ Phat ∈ OrderPreservingCouplingSet (isoentropyRep p) (isoentropyRep q),
      MatrixPermEquiv Ptilde Phat :=
  exists_orderPreserving_matrixPermEquiv_of_isMinOn_couplingSet hn
    ⟨isoentropyRep p, isIsoentropy_isoentropyRep p⟩
    ⟨isoentropyRep q, isIsoentropy_isoentropyRep q⟩
    (distEquiv_isoentropyRep p) (distEquiv_isoentropyRep q) hPtilde hmin

end MainTheorems

end Papers.arxiv_2206_03676

end
