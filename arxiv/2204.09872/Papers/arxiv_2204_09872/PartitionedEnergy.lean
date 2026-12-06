module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakshith B. R., B. J. Manjunatha,
   "Reciprocal distance energy of complete multipartite graphs", arXiv:2204.09872 (v1),
   https://arxiv.org/abs/2204.09872v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.WeightedSpectrum.Equitable
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_2204_09872.GraphMatrices
public import Papers.arxiv_2204_09872.PartitionedMatrix

/-!
# Partitioned Matrix Energy Case (iii) and Complete Multipartite Graph Corollaries

Formalization under standard Lean axioms of the third case of the partitioned matrix energy
theorem and the complete multipartite graph energy corollaries from Rakshith B. R. and
B. J. Manjunatha, *Reciprocal distance energy of complete multipartite graphs*,
`arXiv:2204.09872v1`.

## Main declarations

- **Partitioned matrix energy Case (iii)**: `traceNorm_partitionedMatrix_eq_sum_sub_two_mul_min`.
- **Complete multipartite graph energy corollaries and benchmark**:
  `distanceEnergy_completeMultipartiteGraphFin`,
  `reciprocalDistanceEnergy_completeMultipartiteGraphFin`,
  `reciprocalDistanceEnergy_eq_two_mul_max_of_iso_completeMultipartite`,
  `seidelEnergy_completeMultipartiteGraphFin`, `energy_completeMultipartiteGraphFin`,
  `complementaryDistanceEnergy_completeMultipartiteGraphFin`,
  `reciprocalComplementaryDistanceEnergy_completeMultipartiteGraphFin`,
  `benchmark_completeBipartite_two_two`,
  `partitionedMatrix_caseIII_max_bound_counterexample`.

## Source correspondence

- Theorem 2.3(iii) (line 121): `traceNorm_partitionedMatrix_eq_sum_sub_two_mul_min`.
- Corollary 2.5 (lines 257–259) and Section 2 corollaries:
  `distanceEnergy_completeMultipartiteGraphFin`,
  `reciprocalDistanceEnergy_completeMultipartiteGraphFin`,
  `reciprocalDistanceEnergy_eq_two_mul_max_of_iso_completeMultipartite`,
  `seidelEnergy_completeMultipartiteGraphFin`, `energy_completeMultipartiteGraphFin`,
  `complementaryDistanceEnergy_completeMultipartiteGraphFin`,
  `reciprocalComplementaryDistanceEnergy_completeMultipartiteGraphFin`.

## Formalization Notes

In the proof of Case III of the partitioned matrix energy theorem (`arXiv:2204.09872v1`, p. 6,
lines 241–249), the proof text replaces $\frac{r_k}{n_k} = \min_j \frac{r_j}{n_j}$ by
$\frac{r_1}{n_1} = \max_j \frac{r_j}{n_j}$ when bounding $\lambda_k(a J_k - a I_k + D)$. The
compiled theorem statement itself (Theorem 2.3(iii), line 121) with $\frac{r_k}{n_k}$ holds
verbatim and is proved directly via the Rayleigh quotient of $M'' - \Lambda I_k$ on the vector
$x_i = 1 / \sqrt{n_i}$ combined with the trace-zero condition $\mathrm{trace}(M_i) = 0$;
`partitionedMatrix_caseIII_max_bound_counterexample` exhibits an explicit $k = 2$ partitioned
matrix satisfying all stated Case (iii) hypotheses for which the proof's $\max_j (r_j / p_j)$
lower bound fails.
-/

public section

open scoped Matrix Polynomial InnerProductSpace ComplexOrder

namespace Papers.arxiv_2204_09872

section PartitionedMatrix

/-- **Partitioned Matrix Energy Theorem, Case (iii)**: for any partitioned matrix
$M = M[M_1, \dots, M_k, a]$ ($k \ge 1$) whose real symmetric trace-zero blocks $M_i$ ($1 \le p_i$)
have constant row sums $r_i \ge 0$, if $a < 0$ and
$a (k - 1) + \min_j (r_j / p_j) \le \lambda_{\min}(M_i) \le 0$ for all $i$, then
$$\mathcal{E}(M) = \sum_{i=1}^k \mathcal{E}(M_i) - 2 \lambda_{\min}(M).$$ -/
theorem traceNorm_partitionedMatrix_eq_sum_sub_two_mul_min {k : ℕ} (hk : 1 ≤ k)
    (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i)
    {M_diag : ∀ i : Fin k, Matrix (Fin (p i)) (Fin (p i)) ℝ} {r : Fin k → ℝ}
    (hSymm : ∀ i, (M_diag i).IsSymm) (hrow : ∀ i, (M_diag i).HasConstRowSum (r i))
    (hr_nonneg : ∀ i, 0 ≤ r i) (htr : ∀ i, (M_diag i).trace = 0)
    {a : ℝ} (ha_neg : a < 0)
    (hmin_bound : ∀ i : Fin k,
      a * ((k : ℝ) - 1) +
          Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
            (fun j : Fin k ↦ r j / (p j : ℝ)) ≤ (hSymm i).minEigenvalue ∧
        (hSymm i).minEigenvalue ≤ 0) :
    (partitionedMatrix p M_diag a).traceNorm =
      (∑ i : Fin k, (M_diag i).traceNorm) -
        2 * (isSymm_partitionedMatrix p hSymm a).minEigenvalue := by
  classical
  let M := partitionedMatrix p M_diag a
  let hM_symm := isSymm_partitionedMatrix p hSymm a
  let hM := Matrix.isHermitian_iff_isSymm.mpr hM_symm
  let Q := partitionedSymmQuotient p r a
  let hQ := isHermitian_partitionedSymmQuotient p r a
  let q_last : Fin (Fintype.card (Fin k)) := ⟨k - 1, by rw [Fintype.card_fin]; omega⟩
  let AJ : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ if i = j then 0 else a
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i ↦ r i / (p i : ℝ)
  let Mtilde : Matrix (Fin k) (Fin k) ℝ := AJ + D
  have hAJ_herm : AJ.IsHermitian := by
    ext i j; simp [AJ, eq_comm]
  have hD_herm : D.IsHermitian := by
    ext i j; simp [D, Matrix.diagonal_apply]; split_ifs with hij <;> simp_all
  have hMtilde_herm : Mtilde.IsHermitian := hAJ_herm.add hD_herm
  have hAJ_ge_neg_a : ∀ l : Fin (Fintype.card (Fin k)), l.val + 1 < k →
      -a ≤ hAJ_herm.eigenvalues₀ l := by
    intro l hl
    let P_neg : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun _ _ ↦ -a
    have hP_pos : P_neg.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [P_neg]) fun x ↦ ?_
      rw [star_trivial]
      have hquad : dotProduct x (P_neg *ᵥ x) = (-a) * (∑ i : Fin k, x i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, P_neg, Matrix.of_apply, sq]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hquad]
      exact mul_nonneg (neg_nonneg.mpr ha_neg.le) (sq_nonneg _)
    have hP_rank : P_neg.rank ≤ 1 := by
      have hP_eq : P_neg = Matrix.vecMulVec (fun _ ↦ -a) (fun _ ↦ 1) := by
        ext i j; simp [P_neg, Matrix.vecMulVec_apply]
      rw [hP_eq]
      exact Matrix.rank_vecMulVec_le _ _
    let idx_rev : Fin (Fintype.card (Fin k)) := ⟨k - 1 - l.val, by
      have hk_card := Fintype.card_fin k; omega⟩
    have hP_zero : hP_pos.isHermitian.eigenvalues₀ idx_rev = 0 :=
      hP_pos.eigenvalues₀_eq_zero_of_rank_le hP_rank idx_rev (by
        have _hl := l.isLt
        have hk_card := Fintype.card_fin k
        dsimp [idx_rev]; omega)
    have hnegP_herm : (-P_neg).IsHermitian := hP_pos.isHermitian.neg
    have hnegP_zero : hnegP_herm.eigenvalues₀ l = 0 := by
      have hrank_neg : (-P_neg).rank ≤ 1 := by
        have hneg_eq : (-P_neg).rank = P_neg.rank := by
          have : -P_neg = (-1 : ℝ) • P_neg := by ext i j; simp
          rw [this]
          exact Matrix.rank_smul_of_mem_nonZeroDivisors P_neg
            (mem_nonZeroDivisors_of_ne_zero (by norm_num))
        rw [hneg_eq]
        exact hP_rank
      have hneg_nonpos : ∀ j, hnegP_herm.eigenvalues₀ j ≤ 0 := fun j ↦ by
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
        let u : Fin k := e j
        have heq_u : hnegP_herm.eigenvalues₀ j = hnegP_herm.eigenvalues u := by
          simp [Matrix.IsHermitian.eigenvalues, u, e]
        have hx := Matrix.PosSemidef.dotProduct_mulVec_nonneg hP_pos
          (hnegP_herm.eigenvectorBasis u)
        have heig := hnegP_herm.mulVec_eigenvectorBasis u
        have hdot : dotProduct (star (hnegP_herm.eigenvectorBasis u))
            (P_neg *ᵥ (hnegP_herm.eigenvectorBasis u)) =
            -(hnegP_herm.eigenvalues u) *
              dotProduct (star (hnegP_herm.eigenvectorBasis u))
                (hnegP_herm.eigenvectorBasis u) := by
          have hneg_mul : P_neg *ᵥ (hnegP_herm.eigenvectorBasis u) =
              -((-P_neg) *ᵥ (hnegP_herm.eigenvectorBasis u)) := by
            rw [Matrix.neg_mulVec, neg_neg]
          rw [hneg_mul, heig, dotProduct_neg, dotProduct_smul, smul_eq_mul, neg_mul]
        have hnorm : dotProduct (star (hnegP_herm.eigenvectorBasis u))
            (hnegP_herm.eigenvectorBasis u) = 1 := by
          have ho : ‖hnegP_herm.eigenvectorBasis u‖ = 1 :=
            hnegP_herm.eigenvectorBasis.orthonormal.1 u
          have hsq : dotProduct (star (hnegP_herm.eigenvectorBasis u))
              (hnegP_herm.eigenvectorBasis u) = ‖hnegP_herm.eigenvectorBasis u‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [dotProduct, sq]
          rw [hsq, ho, one_pow]
        rw [hdot, hnorm, mul_one] at hx
        linarith
      have hcard_zero : (Fintype.card { j : Fin (Fintype.card (Fin k)) //
          hnegP_herm.eigenvalues₀ j ≠ 0 }) ≤ 1 := by
        rw [← hnegP_herm.rank_eq_card_non_zero_eigenvalues₀]
        exact hrank_neg
      by_contra hne0
      have hlt0 : hnegP_herm.eigenvalues₀ l < 0 := lt_of_le_of_ne (hneg_nonpos l) hne0
      have hk_card := Fintype.card_fin k
      have hge_idx : ∀ j : Fin (Fintype.card (Fin k)), l.val ≤ j.val →
          hnegP_herm.eigenvalues₀ j ≠ 0 := fun j hj ↦ by
        have := hnegP_herm.eigenvalues₀_antitone (Fin.le_def.mpr hj)
        linarith
      have hle_card : 2 ≤ Fintype.card { j : Fin (Fintype.card (Fin k)) //
          hnegP_herm.eigenvalues₀ j ≠ 0 } := by
        let l1 : Fin (Fintype.card (Fin k)) := ⟨l.val + 1, by omega⟩
        have hl1_ne : hnegP_herm.eigenvalues₀ l1 ≠ 0 := hge_idx l1 (by simp [l1])
        have hmem_l : (⟨l, hne0⟩ : { j // hnegP_herm.eigenvalues₀ j ≠ 0 }) ≠
            ⟨l1, hl1_ne⟩ := by
          intro h; have := congrArg Subtype.val h; exact absurd (congrArg Fin.val this) (by
            dsimp [l1]; omega)
        have hsub_le : ({⟨l, hne0⟩, ⟨l1, hl1_ne⟩} :
            Finset { j // hnegP_herm.eigenvalues₀ j ≠ 0 }).card ≤
            Fintype.card { j // hnegP_herm.eigenvalues₀ j ≠ 0 } := Finset.card_le_univ _
        rw [Finset.card_pair hmem_l] at hsub_le
        exact hsub_le
      omega
    let S_id : Matrix (Fin k) (Fin k) ℝ := (-a) • (1 : Matrix (Fin k) (Fin k) ℝ)
    have hS_herm : S_id.IsHermitian := by
      ext i j; simp [S_id, Matrix.one_apply]; split_ifs with hij hji <;> simp_all
    have hS_last : hS_herm.eigenvalues₀ q_last = -a := by
      have hmem := eigenvalues₀_mem_charpoly_roots hS_herm q_last
      have hS_char : S_id.charpoly = (Polynomial.X - Polynomial.C (-a)) ^ k := by
        have hdiag : S_id = Matrix.diagonal (fun _ : Fin k ↦ -a) := by
          ext i j; simp [S_id, Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
        rw [hdiag, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_fin]
      rw [hS_char, Polynomial.mem_roots (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, pow_eq_zero_iff (by omega)] at hmem
      exact sub_eq_zero.mp hmem
    have hAJ_eq : AJ = S_id + (-P_neg) := by
      ext i j
      simp only [AJ, S_id, P_neg, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      split_ifs with hij
      · subst hij; ring
      · ring
    have hcongr : hAJ_herm.eigenvalues₀ l = (hS_herm.add hnegP_herm).eigenvalues₀ l := by
      revert hAJ_herm
      rw [hAJ_eq]
      intro hAJ_herm
      rfl
    have hweyl := hS_herm.le_eigenvalues₀_add hnegP_herm (i := q_last) (j := l) (k := l) (by
      dsimp [q_last]; simp only [Fintype.card_fin] at *; omega)
    rw [hcongr]
    linarith
  have hD_min_ge : ∃ j₀ : Fin k, r j₀ / (p j₀ : ℝ) ≤ hD_herm.eigenvalues₀ q_last := by
    have hmem := eigenvalues₀_mem_charpoly_roots hD_herm q_last
    have hD_char : D.charpoly = ∏ i : Fin k, (Polynomial.X - Polynomial.C (r i / (p i : ℝ))) :=
      Matrix.charpoly_diagonal _
    rw [hD_char, Polynomial.mem_roots (by rw [← hD_char]; exact (Matrix.charpoly_monic D).ne_zero),
      Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hmem
    obtain ⟨j₀, _, hj₀⟩ := hmem
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj₀
    exact ⟨j₀, hj₀.ge⟩
  have hQ_eig_ge_zero :
      ∀ l : Fin (Fintype.card (Fin k)), l.val + 1 < k → 0 ≤ hQ.eigenvalues₀ l := by
    intro l hl
    obtain ⟨j₀, hj₀⟩ := hD_min_ge
    have hj₀_nonneg : 0 ≤ r j₀ / (p j₀ : ℝ) :=
      div_nonneg (hr_nonneg j₀) (Nat.cast_nonneg _)
    have hMtilde_pos : 0 < hMtilde_herm.eigenvalues₀ l := by
      have hweyl := hAJ_herm.le_eigenvalues₀_add hD_herm (i := l) (j := q_last) (k := l) (by
        dsimp [q_last]; simp only [Fintype.card_fin] at *; omega)
      have hAJ_l := hAJ_ge_neg_a l hl
      linarith
    let d : Fin k → ℝ := fun i ↦ Real.sqrt (p i : ℝ)
    let d_inv : Fin k → ℝ := fun i ↦ (Real.sqrt (p i : ℝ))⁻¹
    have hd_pos : ∀ i, 0 < d i := fun i ↦
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hp i)))
    let C : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal d
    have hC_unit : IsUnit C := ⟨{
      val := C
      inv := Matrix.diagonal d_inv
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; funext i; exact mul_inv_cancel₀ (hd_pos i).ne'
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; funext i; exact inv_mul_cancel₀ (hd_pos i).ne' }, rfl⟩
    have hQ_cong : Cᵀ * Mtilde * C = Q := by
      ext i j
      rw [Matrix.diagonal_transpose]
      have hmul : (Matrix.diagonal d * Mtilde * Matrix.diagonal d) i j =
          d i * Mtilde i j * d j := by
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [hmul]
      simp only [Mtilde, AJ, D, Q, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply,
        partitionedSymmQuotient_apply]
      split_ifs with hij
      · subst hij
        dsimp [d]
        rw [zero_add]
        have hsq : Real.sqrt (p i : ℝ) * (r i / (p i : ℝ)) * Real.sqrt (p i : ℝ) =
            (Real.sqrt (p i : ℝ) * Real.sqrt (p i : ℝ)) * (r i / (p i : ℝ)) := by ring
        rw [hsq, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_div_cancel₀ _
            (by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hp i)).ne')]
      · dsimp [d]; rw [add_zero]; ring
    obtain ⟨θ, hlo_θ, _, heq_θ⟩ := exists_ostrowski_theta_real hk hMtilde_herm hC_unit l
    have hCTC_pos : 0 < (isHermitian_transpose_mul_self_real C).eigenvalues₀
        ⟨k - 1, by have hc := Fintype.card_fin k; omega⟩ := by
      have hCTC : Cᵀ * C = Matrix.diagonal (fun i ↦ (p i : ℝ)) := by
        rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
        congr 1; funext i; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
      let llast : Fin (Fintype.card (Fin k)) := ⟨k - 1, by have hc := Fintype.card_fin k; omega⟩
      have hmem := eigenvalues₀_mem_charpoly_roots (isHermitian_transpose_mul_self_real C) llast
      have hchar_CTC : (Cᵀ * C).charpoly =
          ∏ i : Fin k, (Polynomial.X - Polynomial.C (p i : ℝ)) := by
        rw [hCTC, Matrix.charpoly_diagonal]
      rw [hchar_CTC, Polynomial.mem_roots (by
          rw [← hchar_CTC]; exact (Matrix.charpoly_monic _).ne_zero),
        Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hmem
      obtain ⟨i₀, _, hi₀⟩ := hmem
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi₀
      have hpos_i0 : (0 : ℝ) < (p i₀ : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hp i₀))
      simpa [llast, ← hi₀] using hpos_i0
    have hQ_eq_l : hQ.eigenvalues₀ l = θ * hMtilde_herm.eigenvalues₀ l := by
      let hC_herm := Matrix.isHermitian_mul_mul_conjTranspose Cᵀ hMtilde_herm
      have h1 : hC_herm.eigenvalues₀ l = θ * hMtilde_herm.eigenvalues₀ l := heq_θ
      have h2 : hC_herm.eigenvalues₀ l = hQ.eigenvalues₀ l := by
        have hcongr : ∀ {A B : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian),
            A = B → hA.eigenvalues₀ l = hB.eigenvalues₀ l := by
          intro A B hA hB h; subst h; rfl
        exact hcongr hC_herm hQ (by simpa [Matrix.conjTranspose_transpose] using hQ_cong)
      exact h2.symm.trans h1
    rw [hQ_eq_l]
    exact mul_nonneg (hCTC_pos.le.trans hlo_θ) hMtilde_pos.le
  have hQ_last_le : ∀ i : Fin k, hQ.eigenvalues₀ q_last ≤ (hSymm i).minEigenvalue := by
    intro i
    have hk_ne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let x : Fin k → ℝ := fun j ↦ (Real.sqrt (p j : ℝ))⁻¹
    have hp_pos : ∀ j : Fin k, (0 : ℝ) < (p j : ℝ) := fun j ↦
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hp j))
    have hx_norm_pos : 0 < dotProduct x x := by
      have hterm : 0 < x ⟨0, hk⟩ * x ⟨0, hk⟩ :=
        mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hp_pos ⟨0, hk⟩)))
          (inv_pos.mpr (Real.sqrt_pos.mpr (hp_pos ⟨0, hk⟩)))
      calc 0 < x ⟨0, hk⟩ * x ⟨0, hk⟩ := hterm
        _ ≤ ∑ j : Fin k, x j * x j :=
            Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j))
              (Finset.mem_univ (⟨0, hk⟩ : Fin k))
    have hQ_quad : dotProduct x (Q *ᵥ x) =
        ∑ j : Fin k, r j / (p j : ℝ) + a * ((k : ℝ) * ((k : ℝ) - 1)) := by
      rw [quadForm_partitionedSymmQuotient]
      have h1 : ∑ j : Fin k, (r j - a * (p j : ℝ)) * x j ^ 2 =
          (∑ j : Fin k, r j / (p j : ℝ)) - a * (k : ℝ) := by
        have hterm : ∀ j : Fin k, (r j - a * (p j : ℝ)) * x j ^ 2 =
            r j / (p j : ℝ) - a := fun j ↦ by
          dsimp [x]
          rw [inv_pow, Real.sq_sqrt (hp_pos j).le]
          have hne : (p j : ℝ) ≠ 0 := (hp_pos j).ne'
          field_simp [hne]
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
      have h2 : ∑ j : Fin k, Real.sqrt (p j : ℝ) * x j = (k : ℝ) := by
        have hterm : ∀ j : Fin k, Real.sqrt (p j : ℝ) * x j = 1 := fun j ↦ by
          dsimp [x]
          exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hp_pos j)).ne'
        simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      rw [h1, h2]
      ring
    obtain ⟨j₀, _, _⟩ := Finset.exists_min_image Finset.univ (fun j : Fin k ↦ r j / (p j : ℝ))
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have h_lmin_weighted : ∀ j : Fin k,
        r j / (p j : ℝ) ≤ -((hSymm j).minEigenvalue) * (1 - 1 / (p j : ℝ)) := by
      intro j
      rcases eq_or_lt_of_le (hp j) with hp1 | hp2
      · have h0 : M_diag j = 0 := by
          ext u v
          have hu : u = ⟨0, hp j⟩ := Fin.ext (by omega)
          have hv : v = ⟨0, hp j⟩ := Fin.ext (by omega)
          subst hu; subst hv
          have htr1 : M_diag j ⟨0, hp j⟩ ⟨0, hp j⟩ = (M_diag j).trace := by
            rw [Matrix.trace]
            have : (Finset.univ : Finset (Fin (p j))) = {⟨0, hp j⟩} := by
              ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
              exact Fin.ext (by omega)
            rw [this, Finset.sum_singleton]; rfl
          rw [htr1, htr j, Matrix.zero_apply]
        have hr0 : r j = 0 := by
          have := hrow j ⟨0, hp j⟩
          simp only [h0, Matrix.zero_apply, Finset.sum_const_zero] at this
          exact this.symm
        have h_one_sub : (1 : ℝ) - 1 / (p j : ℝ) = 0 := by
          rw [← hp1, Nat.cast_one, div_one, sub_self]
        rw [hr0, zero_div, h_one_sub, mul_zero]
      · let hHj := Matrix.isHermitian_iff_isSymm.mpr (hSymm j)
        have hne_one : (fun _ : Fin (p j) ↦ (1 : ℝ)) ≠ 0 :=
          fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hp j⟩)
        have hmem_roots : r j ∈ (M_diag j).charpoly.roots :=
          mem_charpoly_roots_of_mulVec_eq hne_one (by simpa [one_smul] using (hrow j).mulVec_one)
        have hroots₀ : (M_diag j).charpoly.roots =
            Multiset.map hHj.eigenvalues₀ Finset.univ.val := by
          simpa using hHj.roots_charpoly_eq_eigenvalues₀
        rw [hroots₀] at hmem_roots
        obtain ⟨l_r, _, _⟩ := Multiset.mem_map.mp hmem_roots
        have hsum_all : ∑ l : Fin (Fintype.card (Fin (p j))), hHj.eigenvalues₀ l = 0 := by
          let ej := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (p j))))
          have heq : ∑ u : Fin (p j), hHj.eigenvalues u = (M_diag j).trace := by
            simpa using hHj.trace_eq_sum_eigenvalues.symm
          have hcongr : ∑ x : Fin (Fintype.card (Fin (p j))), hHj.eigenvalues (ej x) =
              ∑ u : Fin (p j), hHj.eigenvalues u := ej.sum_comp hHj.eigenvalues
          rw [← hcongr] at heq
          simpa [Matrix.IsHermitian.eigenvalues₀, htr j, ej] using heq
        have hsum_rest : ∑ l ∈ Finset.univ.erase l_r, hHj.eigenvalues₀ l = -r j := by
          rw [← Finset.add_sum_erase Finset.univ hHj.eigenvalues₀ (Finset.mem_univ l_r)] at hsum_all
          linarith
        have hcard_rest : (Finset.univ.erase l_r : Finset (Fin (Fintype.card (Fin (p j))))).card =
            p j - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ l_r), Finset.card_fin, Fintype.card_fin]
        have hmin_eq : (hSymm j).minEigenvalue =
            hHj.eigenvalues₀ ⟨p j - 1, by rw [Fintype.card_fin]; omega⟩ :=
          minEigenvalue_eq_eigenvalues₀_last (hp j) (hSymm j)
        have hrest_ge : ((p j : ℝ) - 1) * (hSymm j).minEigenvalue ≤ -r j := by
          rw [← hsum_rest, hmin_eq]
          have hcast : ((p j - 1 : ℕ) : ℝ) = (p j : ℝ) - 1 := by
            rw [Nat.cast_sub (hp j), Nat.cast_one]
          rw [← hcast]
          calc ((p j - 1 : ℕ) : ℝ) * hHj.eigenvalues₀
                ⟨p j - 1, by rw [Fintype.card_fin]; omega⟩
              = ∑ _l ∈ Finset.univ.erase l_r,
                  hHj.eigenvalues₀ ⟨p j - 1, by rw [Fintype.card_fin]; omega⟩ := by
                rw [Finset.sum_const, hcard_rest, nsmul_eq_mul]
            _ ≤ ∑ l ∈ Finset.univ.erase l_r, hHj.eigenvalues₀ l := by
                refine Finset.sum_le_sum fun l _ ↦ hHj.eigenvalues₀_antitone (Fin.le_def.mpr ?_)
                have _hl := l.isLt; have hc := Fintype.card_fin (p j); simp only; omega
        have hp_pos_j : (0 : ℝ) < (p j : ℝ) := hp_pos j
        rw [div_le_iff₀ hp_pos_j]
        have h1 : (1 - 1 / (p j : ℝ)) * (p j : ℝ) = (p j : ℝ) - 1 := by
          have hne : (p j : ℝ) ≠ 0 := hp_pos_j.ne'
          field_simp [hne]
        calc r j ≤ -(((p j : ℝ) - 1) * (hSymm j).minEigenvalue) := by linarith
          _ = -(hSymm j).minEigenvalue * ((p j : ℝ) - 1) := by ring
          _ = -(hSymm j).minEigenvalue * ((1 - 1 / (p j : ℝ)) * (p j : ℝ)) := by rw [h1]
          _ = -(hSymm j).minEigenvalue * (1 - 1 / (p j : ℝ)) * (p j : ℝ) := by ring
    obtain ⟨m₀, _, hm₀_min⟩ := Finset.exists_min_image Finset.univ
      (fun m : Fin k ↦ (hSymm m).minEigenvalue) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    let lamStar : ℝ := (hSymm m₀).minEigenvalue
    have hlam_le : ∀ j : Fin k, lamStar ≤ (hSymm j).minEigenvalue := fun j ↦
      hm₀_min j (Finset.mem_univ j)
    have hsum_rp : ∑ j : Fin k, r j / (p j : ℝ) ≤
        -(k : ℝ) * lamStar + lamStar * dotProduct x x := by
      have hterm : ∀ j : Fin k, r j / (p j : ℝ) ≤ -lamStar * (1 - 1 / (p j : ℝ)) := fun j ↦ by
        have h1_sub : 0 ≤ 1 - 1 / (p j : ℝ) := by
          have : (1 : ℝ) ≤ (p j : ℝ) := by exact_mod_cast hp j
          have : 1 / (p j : ℝ) ≤ 1 := div_le_one_of_le₀ this (hp_pos j).le
          linarith
        exact (h_lmin_weighted j).trans
          (mul_le_mul_of_nonneg_right (neg_le_neg (hlam_le j)) h1_sub)
      have hdot : dotProduct x x = ∑ j : Fin k, 1 / (p j : ℝ) := by
        simp only [dotProduct, x]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_inv, Real.mul_self_sqrt (hp_pos j).le, one_div]
      calc ∑ j : Fin k, r j / (p j : ℝ)
          ≤ ∑ j : Fin k, (-lamStar * (1 - 1 / (p j : ℝ))) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = -lamStar * ∑ j : Fin k, (1 - 1 / (p j : ℝ)) := (Finset.mul_sum ..).symm
        _ = -lamStar * ((k : ℝ) - ∑ j : Fin k, 1 / (p j : ℝ)) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              mul_one]
        _ = -(k : ℝ) * lamStar + lamStar * dotProduct x x := by rw [hdot]; ring
    have ha_k : a * ((k : ℝ) * ((k : ℝ) - 1)) ≤ (k : ℝ) * lamStar := by
      have hinf_le : Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun j : Fin k ↦ r j / (p j : ℝ)) ≤ r j₀ / (p j₀ : ℝ) :=
        Finset.inf'_le (fun j : Fin k ↦ r j / (p j : ℝ)) (Finset.mem_univ j₀)
      have hb := (hmin_bound m₀).1
      have hrj_nn : 0 ≤ r j₀ / (p j₀ : ℝ) := div_nonneg (hr_nonneg j₀) (Nat.cast_nonneg _)
      have hinf_nn : 0 ≤ Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun j : Fin k ↦ r j / (p j : ℝ)) :=
        (Finset.le_inf'_iff _ _).mpr fun j _ ↦ div_nonneg (hr_nonneg j) (Nat.cast_nonneg _)
      have ha1 : a * ((k : ℝ) - 1) ≤ lamStar := by linarith
      calc a * ((k : ℝ) * ((k : ℝ) - 1)) = (k : ℝ) * (a * ((k : ℝ) - 1)) := by ring
        _ ≤ (k : ℝ) * lamStar := mul_le_mul_of_nonneg_left ha1 (Nat.cast_nonneg _)
    have hquad_le : dotProduct x (Q *ᵥ x) ≤ lamStar * dotProduct x x := by
      rw [hQ_quad]
      linarith
    have hQ_min_le_lamStar : hQ.isSymm.minEigenvalue ≤ lamStar := by
      have hray := hQ.isSymm.minEigenvalue_mul_dotProduct_le x
      have hmul : hQ.isSymm.minEigenvalue * dotProduct x x ≤ lamStar * dotProduct x x :=
        hray.trans hquad_le
      exact le_of_mul_le_mul_right hmul hx_norm_pos
    have hQ_eig_eq_min : hQ.eigenvalues₀ q_last = hQ.isSymm.minEigenvalue :=
      (minEigenvalue_eq_eigenvalues₀_last hk hQ.isSymm).symm
    rw [hQ_eig_eq_min]
    exact hQ_min_le_lamStar.trans (hlam_le i)
  have hQ_negSum : negEigenvalueSum hQ = hQ.eigenvalues₀ q_last := by
    rw [negEigenvalueSum_def]
    rw [← Finset.add_sum_erase Finset.univ (fun l ↦ min (hQ.eigenvalues₀ l) 0)
      (Finset.mem_univ q_last)]
    have hlast_nonpos : hQ.eigenvalues₀ q_last ≤ 0 :=
      (hQ_last_le ⟨0, hk⟩).trans (hmin_bound ⟨0, hk⟩).2
    have hrest_zero :
        ∑ l ∈ Finset.univ.erase q_last, min (hQ.eigenvalues₀ l) 0 = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ min_eq_right ?_
      have hl_ne : l ≠ q_last := (Finset.mem_erase.mp hl).1
      exact hQ_eig_ge_zero l (by
        have _ := l.isLt
        have hc := Fintype.card_fin k
        by_contra h
        exact hl_ne (Fin.ext (by dsimp [q_last]; omega)))
    rw [hrest_zero, add_zero, min_eq_left hlast_nonpos]
  have hM_min_eq : hM_symm.minEigenvalue = hQ.eigenvalues₀ q_last := by
    have hroots := roots_charpoly_partitionedMatrix p hp hSymm hrow a
    have hQ_roots : Q.charpoly.roots = Multiset.map hQ.eigenvalues₀ Finset.univ.val := by
      simpa using hQ.roots_charpoly_eq_eigenvalues₀
    have hM_roots₀ : M.charpoly.roots = Multiset.map hM.eigenvalues₀ Finset.univ.val := by
      simpa using hM.roots_charpoly_eq_eigenvalues₀
    have hneV : Nonempty (Σ i : Fin k, Fin (p i)) := ⟨⟨⟨0, hk⟩, ⟨0, hp ⟨0, hk⟩⟩⟩⟩
    let m_last : Fin (Fintype.card (Σ i : Fin k, Fin (p i))) :=
      ⟨Fintype.card (Σ i : Fin k, Fin (p i)) - 1,
        Nat.sub_lt Fintype.card_pos zero_lt_one⟩
    have hmin_eq_last : hM_symm.minEigenvalue = hM.eigenvalues₀ m_last := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Σ i : Fin k, Fin (p i))))
      have hmem : hM.eigenvalues₀ m_last ∈ Set.range hM.eigenvalues :=
        ⟨e m_last, by simp [Matrix.IsHermitian.eigenvalues, e]⟩
      rw [Matrix.IsSymm.minEigenvalue_def]
      apply le_antisymm
      · exact csInf_le (Set.finite_range _).bddBelow hmem
      · refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨u, rfl⟩
        exact hM.eigenvalues₀_antitone (Fin.le_def.mpr (by
          have _ := (e.symm u).isLt; dsimp [m_last]; omega))
    rw [hmin_eq_last]
    have hsub : Finset.univ.val.map r ≤
        (Finset.univ.val.map fun j : Fin k ↦ (M_diag j).charpoly.roots).sum := by
      have haux : ∀ s : Finset (Fin k),
          s.val.map r ≤ (s.val.map fun j : Fin k ↦ (M_diag j).charpoly.roots).sum := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.insert_val_of_notMem hj, Multiset.map_cons, Multiset.map_cons,
            Multiset.sum_cons]
          have hne_one : (fun _ : Fin (p j) ↦ (1 : ℝ)) ≠ 0 :=
            fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hp j⟩)
          have hr_j_mem : r j ∈ (M_diag j).charpoly.roots :=
            mem_charpoly_roots_of_mulVec_eq hne_one (by simpa [one_smul] using (hrow j).mulVec_one)
          obtain ⟨R_j, hR_j⟩ := Multiset.exists_cons_of_mem hr_j_mem
          rw [hR_j, Multiset.cons_add]
          exact Multiset.cons_le_cons (r j) (ih.trans (Multiset.le_add_left _ _))
      exact haux Finset.univ
    obtain ⟨D_ms, hD_ms⟩ := Multiset.le_iff_exists_add.mp hsub
    have hroots' := hroots
    rw [hD_ms, ← add_assoc, add_comm Q.charpoly.roots _, add_assoc] at hroots'
    rw [add_comm (partitionedMatrix p M_diag a).charpoly.roots (Finset.univ.val.map r)] at hroots'
    have hM_eq := add_left_cancel hroots'
    have hq_in_M : hQ.eigenvalues₀ q_last ∈ M.charpoly.roots := by
      rw [hM_eq]
      exact Multiset.mem_add.mpr (Or.inl (eigenvalues₀_mem_charpoly_roots hQ q_last))
    have hm_le_q : hM.eigenvalues₀ m_last ≤ hQ.eigenvalues₀ q_last := by
      rw [hM_roots₀] at hq_in_M
      obtain ⟨m, _, hm_eq⟩ := Multiset.mem_map.mp hq_in_M
      rw [← hm_eq]
      exact hM.eigenvalues₀_antitone (Fin.le_def.mpr (by
        have _ := m.isLt; dsimp [m_last]; omega))
    have hq_le_m : hQ.eigenvalues₀ q_last ≤ hM.eigenvalues₀ m_last := by
      have hm_mem : hM.eigenvalues₀ m_last ∈ M.charpoly.roots + Finset.univ.val.map r :=
        Multiset.mem_add.mpr (Or.inl (eigenvalues₀_mem_charpoly_roots hM m_last))
      rw [hroots] at hm_mem
      rcases Multiset.mem_add.mp hm_mem with hm_Q | hm_blocks
      · rw [hQ_roots] at hm_Q
        obtain ⟨l, _, hl_eq⟩ := Multiset.mem_map.mp hm_Q
        rw [← hl_eq]
        exact hQ.eigenvalues₀_antitone (Fin.le_def.mpr (by
          have _ := l.isLt; have hc := Fintype.card_fin k; dsimp [q_last]; omega))
      · have hsum_eq :
            (Finset.univ.val.map fun i : Fin k ↦ (M_diag i).charpoly.roots).sum =
              ∑ i : Fin k, (M_diag i).charpoly.roots := by
          rw [← Finset.sum_eq_multiset_sum]
        rw [hsum_eq, Multiset.mem_sum] at hm_blocks
        obtain ⟨i, _, hm_ms⟩ := hm_blocks
        let hHi := Matrix.isHermitian_iff_isSymm.mpr (hSymm i)
        have hi_roots : (M_diag i).charpoly.roots =
            Multiset.map hHi.eigenvalues₀ Finset.univ.val := by
          simpa using hHi.roots_charpoly_eq_eigenvalues₀
        rw [hi_roots] at hm_ms
        obtain ⟨l, _, hl_eq⟩ := Multiset.mem_map.mp hm_ms
        have hl_ge_min : (hSymm i).minEigenvalue ≤ hM.eigenvalues₀ m_last := by
          have hlt : p i - 1 < Fintype.card (Fin (p i)) := by
            have := hp i; rw [Fintype.card_fin]; omega
          have hlast_eq : (hSymm i).minEigenvalue = hHi.eigenvalues₀ ⟨p i - 1, hlt⟩ :=
            minEigenvalue_eq_eigenvalues₀_last (hp i) (hSymm i)
          rw [hlast_eq, ← hl_eq]
          exact hHi.eigenvalues₀_antitone (Fin.le_def.mpr (by
            have _ := l.isLt; have hc := Fintype.card_fin (p i); dsimp; omega))
        exact (hQ_last_le i).trans hl_ge_min
    exact le_antisymm hm_le_q hq_le_m
  rw [traceNorm_partitionedMatrix_eq_sum_sub_two_mul_negSum p hp hSymm hrow hr_nonneg htr a,
    hQ_negSum, hM_min_eq]

end PartitionedMatrix

/-! ### 5. Section 2 Corollaries on Complete Multipartite Graphs and Benchmarks -/

section CompleteMultipartiteCorollaries

/-- Helper: if two real symmetric matrices on `ι` are equal, their `maxEigenvalue`s agree. -/
private lemma maxEigenvalue_congr {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : A = B) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

/-- Helper: if two real symmetric matrices on `ι` are equal, their `eigenvalues₀` agree. -/
private lemma eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : A = B) :
    (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ =
      (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues₀ := by
  subst h; rfl

/-- For `2 ≤ k` and `∀ i, 1 ≤ p i`, `completeMultipartiteGraphFin p` is connected. -/
theorem connected_completeMultipartiteGraphFin {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) :
    (SimpleGraph.completeMultipartiteGraphFin p).Connected := by
  let G := SimpleGraph.completeMultipartiteGraphFin p
  have hne : Nonempty (Σ i : Fin k, Fin (p i)) := ⟨⟨⟨0, by omega⟩, ⟨0, hp ⟨0, by omega⟩⟩⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · by_cases hfst : u.1 = v.1
    · obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ u.1 := by
        rcases eq_or_ne u.1 ⟨0, by omega⟩ with h0 | h0
        · exact ⟨⟨1, by omega⟩, by simp [h0]⟩
        · exact ⟨⟨0, by omega⟩, h0.symm⟩
      let w : Σ i : Fin k, Fin (p i) := ⟨j, ⟨0, hp j⟩⟩
      have hw1 : G.Adj u w := by simp [G, w, hj.symm]
      have hw2 : G.Adj w v := by simp [G, w, ← hfst, hj]
      exact hw1.reachable.trans hw2.reachable
    · have hadj : G.Adj u v := by simp [G, hfst]
      exact hadj.reachable

/-- Helper: in `SimpleGraph.completeMultipartiteGraphFin p` with `∀ i, 1 ≤ p i` and `2 ≤ k`,
two distinct vertices have graph distance `1` if they are in different parts (`u.1 ≠ v.1`) and
graph distance `2` if they are in the same part (`u.1 = v.1`). -/
theorem dist_completeMultipartiteGraphFin {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) {u v : Σ i : Fin k, Fin (p i)} (hne : u ≠ v) :
    (SimpleGraph.completeMultipartiteGraphFin p).dist u v =
      if u.1 = v.1 then 2 else 1 := by
  let G := SimpleGraph.completeMultipartiteGraphFin p
  have hconn := connected_completeMultipartiteGraphFin hk p hp
  split_ifs with huv
  · have hnadj : ¬G.Adj u v := by simp [G, huv]
    have hpos : 0 < G.dist u v := SimpleGraph.Reachable.pos_dist_of_ne (hconn u v) hne
    have hne1 : G.dist u v ≠ 1 := fun h1 ↦ hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
    obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ u.1 := by
      rcases eq_or_ne u.1 ⟨0, by omega⟩ with h0 | h0
      · exact ⟨⟨1, by omega⟩, by simp [h0]⟩
      · exact ⟨⟨0, by omega⟩, h0.symm⟩
    let w : Σ i : Fin k, Fin (p i) := ⟨j, ⟨0, hp j⟩⟩
    have hw1 : G.Adj u w := by simp [G, w, hj.symm]
    have hw2 : G.Adj w v := by simp [G, w, ← huv, hj]
    have hle : G.dist u v ≤ 2 :=
      SimpleGraph.dist_le (SimpleGraph.Walk.cons hw1 (SimpleGraph.Walk.cons hw2 .nil))
    change G.dist u v = 2
    omega
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [huv])

/-- Helper: for any `m : ℕ` and scalar `c : ℝ`, the block `c • (Jₘ - Iₘ)` is symmetric, trace-zero,
and has constant row sum `c * (m - 1)`. -/
private lemma scaledAllOnesOffDiag_props (m : ℕ) (c : ℝ) :
    let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun u v ↦ if u = v then 0 else c
    B.IsSymm ∧ B.HasConstRowSum (c * ((m : ℝ) - 1)) ∧ B.trace = 0 := by
  intro B
  refine ⟨by ext u v; simp [B, eq_comm], ?_, by simp [Matrix.trace, B]⟩
  intro u
  simp only [B, Matrix.of_apply]
  have hsum : ∑ v : Fin m, (if u = v then (0 : ℝ) else c) =
      ∑ v ∈ Finset.univ.erase u, c := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp [Ne.symm (Finset.mem_erase.mp hv).1]
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin,
    nsmul_eq_mul]
  rcases m with _ | m'
  · exact Fin.elim0 u
  · simp only [Nat.succ_sub_one, Nat.cast_succ]; ring

private lemma charpoly_scaledAllOnesOffDiag {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    (Matrix.of (fun u v : Fin m ↦ if u = v then (0 : ℝ) else c)).charpoly =
      (Polynomial.X - Polynomial.C (c * ((m : ℝ) - 1))) *
        (Polynomial.X + Polynomial.C c) ^ (m - 1) := by
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun u v ↦ if u = v then 0 else c
  let p₁ : Unit → ℕ := fun _ ↦ m
  let M_eq := Matrix.blockEquitableMatrix p₁ (fun _ ↦ c) (0 : Matrix Unit Unit ℝ)
  let e : (Σ _ : Unit, Fin m) ≃ Fin m :=
    { toFun := fun ⟨_, u⟩ ↦ u
      invFun := fun u ↦ ⟨(), u⟩
      left_inv := fun ⟨(), _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hM_eq : Matrix.reindex e e M_eq = B := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, M_eq,
      Matrix.blockEquitableMatrix_apply, B, e, Equiv.coe_fn_symm_mk]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : (⟨(), u⟩ : Σ _ : Unit, Fin m) ≠ ⟨(), v⟩ := fun h ↦
        huv (eq_of_heq (Sigma.mk.inj h).2)
      simp only [hne, ↓reduceIte, huv, Matrix.of_apply]
  change B.charpoly = _
  rw [← hM_eq, Matrix.charpoly_reindex,
    Matrix.charpoly_blockEquitableMatrix p₁ (fun _ ↦ hm) (fun _ ↦ c) 0]
  simp only [Fintype.prod_unique, p₁]
  congr 1
  have hQ : Matrix.blockEquitableQuotient p₁ (fun _ ↦ c) 0 =
      Matrix.diagonal fun _ : Unit ↦ c * ((m : ℝ) - 1) := by
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.blockEquitableQuotient_apply, Matrix.diagonal_apply, ↓reduceIte, p₁]
    rw [Nat.cast_pred hm]; ring
  rw [hQ, Matrix.charpoly_diagonal, Fintype.prod_unique]

private lemma roots_charpoly_scaledAllOnesOffDiag {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    (Matrix.of (fun u v : Fin m ↦ if u = v then (0 : ℝ) else c)).charpoly.roots =
      (c * ((m : ℝ) - 1)) ::ₘ Multiset.replicate (m - 1) (-c) := by
  rw [charpoly_scaledAllOnesOffDiag hm c]
  have h1 : Polynomial.X - Polynomial.C (c * ((m : ℝ) - 1)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : (Polynomial.X + Polynomial.C c) ^ (m - 1) ≠ 0 :=
    pow_ne_zero _ (by
      rw [show Polynomial.X + Polynomial.C c = Polynomial.X - Polynomial.C (-c) from by simp]
      exact Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, show Polynomial.X + Polynomial.C c = Polynomial.X - Polynomial.C (-c)
      from by simp [sub_neg_eq_add], Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    Multiset.singleton_add]

/-- Helper: for `0 ≤ c` and `1 ≤ m`, `B = Matrix.of (fun u v ↦ if u = v then 0 else c)` has
`B.traceNorm = 2 * c * ((m : ℝ) - 1)`. -/
private lemma traceNorm_scaledAllOnesOffDiag {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.of (fun u v : Fin m ↦ if u = v then (0 : ℝ) else c)).traceNorm =
      2 * c * ((m : ℝ) - 1) := by
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun u v ↦ if u = v then 0 else c
  have hSymm : B.IsSymm := by ext u v; simp [B, eq_comm]
  let hH := Matrix.isHermitian_iff_isSymm.mpr hSymm
  rw [hH.traceNorm_eq_sum_abs_eigenvalues]
  have hmap : ((Finset.univ.val.map hH.eigenvalues).map abs).sum =
      (B.charpoly.roots.map abs).sum := by
    have hroots_eq := hH.roots_charpoly_eq_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hroots_eq
    rw [hroots_eq]
  calc ∑ i : Fin m, |hH.eigenvalues i|
      = ((Finset.univ.val.map hH.eigenvalues).map abs).sum := by
        rw [Multiset.map_map, ← Finset.sum_eq_multiset_sum]; rfl
    _ = (B.charpoly.roots.map abs).sum := hmap
    _ = ((c * ((m : ℝ) - 1) ::ₘ Multiset.replicate (m - 1) (-c)).map abs).sum := by
        rw [roots_charpoly_scaledAllOnesOffDiag hm c]
    _ = |c * ((m : ℝ) - 1)| + ((m - 1 : ℕ) : ℝ) * |-c| := by simp
    _ = c * ((m : ℝ) - 1) + ((m : ℝ) - 1) * c := by
        have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        rw [abs_of_nonneg (mul_nonneg hc hm1), abs_neg, abs_of_nonneg hc, Nat.cast_sub hm,
          Nat.cast_one]
    _ = 2 * c * ((m : ℝ) - 1) := by ring

/-- Helper: `c • (Jₘ - Iₘ)` (`0 ≤ c`, `1 ≤ m`) has at most one positive eigenvalue (`c * (m - 1)`),
and all sorted eigenvalues at index `1 ≤ l` are `≤ 0`. -/
private lemma eigenvalues₀_scaledAllOnesOffDiag_nonpos {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) :
    let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun u v ↦ if u = v then 0 else c
    have hSymm : B.IsSymm := by ext u v; simp [B, eq_comm]
    (∀ l : Fin (Fintype.card (Fin m)), 1 ≤ l.val →
      (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues₀ l ≤ 0) ∧
    (0 < (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hm⟩ →
      (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hm⟩ = c * ((m : ℝ) - 1)) := by
  intro B hSymm
  have hprops := scaledAllOnesOffDiag_props m c
  have hnonneg : 0 ≤ c * ((m : ℝ) - 1) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact mul_nonneg hc (by linarith)
  exact (at_most_one_pos_eigenvalue_iff_traceNorm_eq_two_mul hm hSymm hprops.2.1
    hnonneg hprops.2.2).mpr ((traceNorm_scaledAllOnesOffDiag hm hc).trans (by ring))

private lemma reciprocalDistanceMatrix_completeMultipartiteGraphFin {k : ℕ} (hk : 2 ≤ k)
    (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i) :
    reciprocalDistanceMatrix (SimpleGraph.completeMultipartiteGraphFin p) =
      partitionedMatrix p (fun _ ↦ Matrix.of fun u v ↦ if u = v then 0 else (1 / 2 : ℝ)) 1 := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [reciprocalDistanceMatrix_apply, partitionedMatrix_apply]
  by_cases hij : i = j
  · subst hij
    by_cases huv : u = v
    · subst huv; simp
    · have hne : (⟨i, u⟩ : Σ l, Fin (p l)) ≠ ⟨i, v⟩ := fun h ↦
        huv (eq_of_heq (Sigma.mk.inj h).2)
      have hd := dist_completeMultipartiteGraphFin hk p hp hne
      simp only [↓reduceIte] at hd
      simp only [hne, ↓reduceIte, ↓reduceDIte, Matrix.of_apply]
      rw [hd]; simp [huv]
  · have hne : (⟨i, u⟩ : Σ l, Fin (p l)) ≠ ⟨j, v⟩ := fun h ↦ hij (congrArg Sigma.fst h)
    have hd := dist_completeMultipartiteGraphFin hk p hp hne
    simp only [hij, ↓reduceIte] at hd
    simp only [hne, ↓reduceIte, hij, ↓reduceDIte]
    rw [hd]; norm_num

/-- **Distance energy of complete multipartite graphs**: for `2 ≤ k` and part sizes
`p : Fin k → ℕ` with `∀ i, 2 ≤ p i`,
$$\mathcal{E}_D(K_{p_0, \dots, p_{k-1}}) = 4 \left(\left(\sum_i p_i\right) - k\right).$$ -/
theorem distanceEnergy_completeMultipartiteGraphFin {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℕ)
    (hp : ∀ i, 2 ≤ p i) :
    distanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) =
      4 * (((∑ i : Fin k, p i : ℕ) : ℝ) - (k : ℝ)) := by
  let G := SimpleGraph.completeMultipartiteGraphFin p
  have hp1 : ∀ i, 1 ≤ p i := fun i ↦ le_trans (by omega) (hp i)
  let M_diag : ∀ i : Fin k, Matrix (Fin (p i)) (Fin (p i)) ℝ :=
    fun i ↦ Matrix.of fun u v ↦ if u = v then 0 else 2
  have hD_eq : G.distanceMatrix ℝ = partitionedMatrix p M_diag 1 := by
    ext ⟨i, u⟩ ⟨j, v⟩
    simp only [SimpleGraph.distanceMatrix_apply, partitionedMatrix_apply, M_diag]
    by_cases hij : i = j
    · subst hij
      by_cases huv : u = v
      · subst huv; simp
      · have hne : (⟨i, u⟩ : Σ l, Fin (p l)) ≠ ⟨i, v⟩ := fun h ↦
          huv (eq_of_heq (Sigma.mk.inj h).2)
        have hd := dist_completeMultipartiteGraphFin hk p hp1 hne
        simp only [↓reduceIte] at hd
        rw [hd]; simp [huv]
    · have hne : (⟨i, u⟩ : Σ l, Fin (p l)) ≠ ⟨j, v⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      have hd := dist_completeMultipartiteGraphFin hk p hp1 hne
      simp only [hij, ↓reduceIte] at hd
      rw [hd]; simp [hij]
  let r : Fin k → ℝ := fun i ↦ 2 * ((p i : ℝ) - 1)
  have hSymm : ∀ i, (M_diag i).IsSymm := fun i ↦ (scaledAllOnesOffDiag_props (p i) 2).1
  have hrow : ∀ i, (M_diag i).HasConstRowSum (r i) := fun i ↦
    (scaledAllOnesOffDiag_props (p i) 2).2.1
  have htr : ∀ i, (M_diag i).trace = 0 := fun i ↦ (scaledAllOnesOffDiag_props (p i) 2).2.2
  have hr_nn : ∀ i, 0 ≤ r i := fun i ↦ by
    have : (1 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast hp1 i
    dsimp [r]; linarith
  have ha_le : ∀ i : Fin k, 0 ≤ -1 + r i / (p i : ℝ) := fun i ↦ by
    have hp2 : (2 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast hp i
    have hp_pos : (0 : ℝ) < (p i : ℝ) := by linarith
    dsimp [r]
    rw [add_comm, ← sub_eq_add_neg, sub_nonneg, one_le_div hp_pos]
    linarith
  rw [distanceEnergy_def, hD_eq,
    traceNorm_partitionedMatrix_eq_sum p hp1 hSymm hrow hr_nn htr (by norm_num) ha_le]
  have hblocks : ∀ i : Fin k, (M_diag i).traceNorm = 4 * ((p i : ℝ) - 1) := fun i ↦ by
    simpa [M_diag] using (traceNorm_scaledAllOnesOffDiag (hp1 i) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (by ring)
  simp_rw [hblocks, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_sum]

/-- **Reciprocal distance energy of complete multipartite graphs**: for any `2 ≤ k` and positive
part sizes `p : Fin k → ℕ` (`∀ i, 1 ≤ p i`),
$$\mathcal{E}_{RD}(K_{p_0, \dots, p_{k-1}}) = 2 \lambda_1(RD(K_{p_0, \dots, p_{k-1}})).$$ -/
theorem reciprocalDistanceEnergy_completeMultipartiteGraphFin {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) :
    reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) =
      2 * reciprocalDistanceSpectralRadius (SimpleGraph.completeMultipartiteGraphFin p) := by
  let G := SimpleGraph.completeMultipartiteGraphFin p
  let M_diag : ∀ i : Fin k, Matrix (Fin (p i)) (Fin (p i)) ℝ :=
    fun i ↦ Matrix.of fun u v ↦ if u = v then 0 else (1 / 2 : ℝ)
  have hRD_eq : reciprocalDistanceMatrix G = partitionedMatrix p M_diag 1 :=
    reciprocalDistanceMatrix_completeMultipartiteGraphFin hk p hp
  let r : Fin k → ℝ := fun i ↦ (1 / 2 : ℝ) * ((p i : ℝ) - 1)
  have hSymm : ∀ i, (M_diag i).IsSymm := fun i ↦ (scaledAllOnesOffDiag_props (p i) (1 / 2)).1
  have hrow : ∀ i, (M_diag i).HasConstRowSum (r i) := fun i ↦
    (scaledAllOnesOffDiag_props (p i) (1 / 2)).2.1
  have htr : ∀ i, (M_diag i).trace = 0 := fun i ↦ (scaledAllOnesOffDiag_props (p i) (1 / 2)).2.2
  have hr_nn : ∀ i, 0 ≤ r i := fun i ↦ by
    have : (1 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast hp i
    dsimp [r]; linarith
  have hone : ∀ i (l : Fin (Fintype.card (Fin (p i)))), 1 ≤ l.val →
      (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)).eigenvalues₀ l ≤ 0 := fun i ↦
    (eigenvalues₀_scaledAllOnesOffDiag_nonpos (hp i) (by norm_num : (0 : ℝ) ≤ 1 / 2)).1
  have hnamely : ∀ i,
      0 < (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp i⟩ →
        (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp i⟩ = r i := fun i ↦
    (eigenvalues₀_scaledAllOnesOffDiag_nonpos (hp i) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2
  have ha_ge : ∀ i : Fin k, -1 + r i / (p i : ℝ) ≤ 0 := fun i ↦ by
    have hp_pos : (0 : ℝ) < (p i : ℝ) := by exact_mod_cast hp i
    dsimp [r]
    rw [neg_add_le_iff_le_add, add_zero, div_le_one hp_pos]
    linarith
  have hmain :=
    traceNorm_partitionedMatrix_eq_two_mul_max p hp hSymm hrow hr_nn htr hone hnamely ha_ge
  have hmax_eq : (isSymm_reciprocalDistanceMatrix G).maxEigenvalue =
      (isSymm_partitionedMatrix p hSymm 1).maxEigenvalue :=
    maxEigenvalue_congr _ _ hRD_eq
  rw [reciprocalDistanceEnergy_def, reciprocalDistanceSpectralRadius_def, hmax_eq, hRD_eq]
  exact hmain

/-- General isomorphism form: for any graph `G` isomorphic to a complete `k`-partite graph (`2 ≤ k`,
`∀ i, 1 ≤ p i`), `reciprocalDistanceEnergy G = 2 * reciprocalDistanceSpectralRadius G`. -/
theorem reciprocalDistanceEnergy_eq_two_mul_max_of_iso_completeMultipartite
    {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) (e : G ≃g SimpleGraph.completeMultipartiteGraphFin p) :
    reciprocalDistanceEnergy G = 2 * reciprocalDistanceSpectralRadius G := by
  rw [Iso.reciprocalDistanceEnergy_eq e, Iso.reciprocalDistanceSpectralRadius_eq e]
  exact reciprocalDistanceEnergy_completeMultipartiteGraphFin hk p hp

private lemma offDiagOnes_props {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i) :
    let M_diag : ∀ i : Fin k, Matrix (Fin (p i)) (Fin (p i)) ℝ :=
      fun _ ↦ Matrix.of fun u v ↦ if u = v then 0 else 1
    let r : Fin k → ℝ := fun i ↦ 1 * ((p i : ℝ) - 1)
    (∀ i, (M_diag i).IsSymm) ∧ (∀ i, (M_diag i).HasConstRowSum (r i)) ∧
      (∀ i, (M_diag i).trace = 0) ∧ (∀ i, 0 ≤ r i) := by
  intro M_diag r
  refine ⟨fun i ↦ (scaledAllOnesOffDiag_props (p i) 1).1,
    fun i ↦ (scaledAllOnesOffDiag_props (p i) 1).2.1,
    fun i ↦ (scaledAllOnesOffDiag_props (p i) 1).2.2, fun i ↦ ?_⟩
  have : (1 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast hp i
  dsimp [r]; linarith

private lemma minEigenvalue_offDiagOnes (m : ℕ) (hm : 1 ≤ m) :
    let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun u v ↦ if u = v then 0 else 1
    have hSymm : B.IsSymm := by ext u v; simp [B, eq_comm]
    hSymm.minEigenvalue = if m = 1 then 0 else -1 := by
  intro B hSymm
  have hr_nn : 0 ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rcases eq_or_lt_of_le hm with hm1 | hm2
  · simp only [hm1.symm, ↓reduceIte]
    have h0 : B = 0 := by
      ext u v
      have hu : u = ⟨0, hm⟩ := Fin.ext (by omega)
      have hv : v = ⟨0, hm⟩ := Fin.ext (by omega)
      subst hu; subst hv; simp [B]
    have hmin_eq := minEigenvalue_eq_eigenvalues₀_last hm hSymm
    have hmem := eigenvalues₀_mem_charpoly_roots (Matrix.isHermitian_iff_isSymm.mpr hSymm)
      ⟨m - 1, by rw [Fintype.card_fin]; omega⟩
    have hchar : B.charpoly = Polynomial.X := by
      rw [h0, Matrix.charpoly_zero, ← hm1, Fintype.card_fin, pow_one]
    rw [hchar, Polynomial.mem_roots (Polynomial.X_ne_zero), Polynomial.IsRoot,
      Polynomial.eval_X] at hmem
    exact hmin_eq.trans hmem
  · have hne1 : m ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    let hH := Matrix.isHermitian_iff_isSymm.mpr hSymm
    let r : ℝ := (m : ℝ) - 1
    have hroots : B.charpoly.roots = r ::ₘ Multiset.replicate (m - 1) (-1) := by
      simpa [B, r] using roots_charpoly_scaledAllOnesOffDiag hm 1
    have hmin_eq := minEigenvalue_eq_eigenvalues₀_last hm hSymm
    have hroot_min := eigenvalues₀_mem_charpoly_roots hH
      ⟨m - 1, by rw [Fintype.card_fin]; omega⟩
    rw [← hmin_eq] at hroot_min
    rw [hroots, Multiset.mem_cons] at hroot_min
    have hneg1_mem : (-1 : ℝ) ∈ B.charpoly.roots := by
      rw [hroots, Multiset.mem_cons]
      right
      exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
    have hneg1_spec : (-1 : ℝ) ∈ Set.range hH.eigenvalues := by
      have h1 := hneg1_mem
      rw [hH.roots_charpoly_eq_eigenvalues] at h1
      simpa using h1
    have hle_neg1 : hSymm.minEigenvalue ≤ -1 := by
      rw [Matrix.IsSymm.minEigenvalue_def]
      exact csInf_le (Set.finite_range _).bddBelow hneg1_spec
    rcases hroot_min with hr_eq | hrep
    · linarith
    · exact le_antisymm hle_neg1 (Multiset.mem_replicate.mp hrep).2.ge

/-- **Seidel energy of complete multipartite graphs**: for `3 ≤ k` and positive part sizes
`p : Fin k → ℕ` (`∀ i, 1 ≤ p i`),
$$\mathcal{E}_S(K_{p_0, \dots, p_{k-1}}) =
  2 \left(\left(\sum_i p_i\right) - k\right) - 2 \lambda_{\min}(S(K_{p_0, \dots, p_{k-1}})).$$ -/
theorem seidelEnergy_completeMultipartiteGraphFin {k : ℕ} (hk : 3 ≤ k) (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) :
    seidelEnergy (SimpleGraph.completeMultipartiteGraphFin p) =
      2 * (((∑ i : Fin k, p i : ℕ) : ℝ) - (k : ℝ)) -
        2 * (SimpleGraph.isSymm_seidelMatrix
          (SimpleGraph.completeMultipartiteGraphFin p) ℝ).minEigenvalue := by
  let G := SimpleGraph.completeMultipartiteGraphFin p
  let M_diag : ∀ i : Fin k, Matrix (Fin (p i)) (Fin (p i)) ℝ :=
    fun i ↦ Matrix.of fun u v ↦ if u = v then 0 else 1
  have hS_eq : G.seidelMatrix ℝ = partitionedMatrix p M_diag (-1) := by
    ext ⟨i, u⟩ ⟨j, v⟩
    simp only [SimpleGraph.seidelMatrix_apply, partitionedMatrix_apply, M_diag, G]
    by_cases hij : i = j
    · subst hij
      by_cases huv : u = v
      · subst huv; simp
      · have hne : (⟨i, u⟩ : Σ l, Fin (p l)) ≠ ⟨i, v⟩ := fun h ↦
          huv (eq_of_heq (Sigma.mk.inj h).2)
        simp [hne, huv]
    · have hne : (⟨i, u⟩ : Σ l, Fin (p l)) ≠ ⟨j, v⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      simp [hne, hij]
  let r : Fin k → ℝ := fun i ↦ 1 * ((p i : ℝ) - 1)
  obtain ⟨hSymm, hrow, htr, hr_nn⟩ := offDiagOnes_props p hp
  have hmin_each : ∀ i : Fin k, (hSymm i).minEigenvalue = if p i = 1 then 0 else -1 := fun i ↦
    minEigenvalue_offDiagOnes (p i) (hp i)
  have hmin_bound : ∀ i : Fin k,
      (-1 : ℝ) * ((k : ℝ) - 1) +
          Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun j : Fin k ↦ r j / (p j : ℝ)) ≤ (hSymm i).minEigenvalue ∧
        (hSymm i).minEigenvalue ≤ 0 := by
    intro i
    obtain ⟨j, _, hj_min⟩ := Finset.exists_min_image Finset.univ
      (fun j : Fin k ↦ r j / (p j : ℝ)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpj : (1 : ℝ) ≤ (p j : ℝ) := by exact_mod_cast hp j
    have hinf_le : Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j : Fin k ↦ r j / (p j : ℝ)) ≤ r j / (p j : ℝ) :=
      Finset.inf'_le (fun j : Fin k ↦ r j / (p j : ℝ)) (Finset.mem_univ j)
    have hdiv : r j / (p j : ℝ) ≤ 1 := by
      dsimp [r]
      rw [one_mul, div_le_one (by linarith)]
      linarith
    have hmi : -1 ≤ (hSymm i).minEigenvalue ∧ (hSymm i).minEigenvalue ≤ 0 := by
      rw [hmin_each i]
      split_ifs <;> norm_num
    exact ⟨by linarith, hmi.2⟩
  have hmain := traceNorm_partitionedMatrix_eq_sum_sub_two_mul_min (by omega) p hp hSymm hrow
    hr_nn htr (by norm_num) hmin_bound
  have hblocks : ∀ i : Fin k,
      (Matrix.of fun u v : Fin (p i) ↦ if u = v then (0 : ℝ) else 1).traceNorm =
        2 * ((p i : ℝ) - 1) := fun i ↦
    (traceNorm_scaledAllOnesOffDiag (hp i) (by norm_num : (0 : ℝ) ≤ 1)).trans (by ring)
  simp only [hblocks] at hmain
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one, ← Nat.cast_sum] at hmain
  have hmin_eq : (SimpleGraph.isSymm_seidelMatrix G ℝ).minEigenvalue =
      (isSymm_partitionedMatrix p hSymm (-1)).minEigenvalue := by
    have hcongr : ∀ {A B : Matrix (Σ i : Fin k, Fin (p i)) (Σ i : Fin k, Fin (p i)) ℝ}
        (hA : A.IsSymm) (hB : B.IsSymm), A = B → hA.minEigenvalue = hB.minEigenvalue := by
      intro A B hA hB h; subst h; rfl
    exact hcongr _ _ hS_eq
  rw [seidelEnergy_def, hmin_eq, hS_eq]
  exact hmain

/-- **Adjacency energy of complete multipartite graphs**: for `2 ≤ k` and positive part sizes
`p : Fin k → ℕ` (`∀ i, 1 ≤ p i`),
$$\mathcal{E}(K_{p_0, \dots, p_{k-1}}) = 2 \lambda_1(A(K_{p_0, \dots, p_{k-1}})).$$ -/
theorem energy_completeMultipartiteGraphFin {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) :
    (SimpleGraph.completeMultipartiteGraphFin p).energy =
      2 * (SimpleGraph.completeMultipartiteGraphFin p).spectralRadius := by
  let G := SimpleGraph.completeMultipartiteGraphFin p
  let M_diag : ∀ i : Fin k, Matrix (Fin (p i)) (Fin (p i)) ℝ := fun _ ↦ 0
  have hA_eq : G.adjMatrix ℝ = partitionedMatrix p M_diag 1 := by
    ext ⟨i, u⟩ ⟨j, v⟩
    simp only [SimpleGraph.adjMatrix_apply, partitionedMatrix_apply, M_diag, G]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  let r : Fin k → ℝ := fun _ ↦ 0
  have hSymm : ∀ i, (M_diag i).IsSymm := fun i ↦ by simp [M_diag]
  have hrow : ∀ i, (M_diag i).HasConstRowSum (r i) := fun i ↦ by simp [M_diag, r]
  have htr : ∀ i, (M_diag i).trace = 0 := fun i ↦ by simp [M_diag]
  have hr_nn : ∀ i, 0 ≤ r i := fun _ ↦ le_rfl
  have hM_diag_eq : ∀ i,
      M_diag i = Matrix.of fun u v : Fin (p i) ↦ if u = v then 0 else (0 : ℝ) :=
    fun i ↦ by ext u v; simp [M_diag]
  have hone : ∀ i (l : Fin (Fintype.card (Fin (p i)))), 1 ≤ l.val →
      (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)).eigenvalues₀ l ≤ 0 := fun i l hl ↦ by
    have h0 := (eigenvalues₀_scaledAllOnesOffDiag_nonpos (hp i) le_rfl).1 l hl
    have hSymm0 : (Matrix.of fun u v : Fin (p i) ↦ if u = v then (0 : ℝ) else 0).IsSymm := by
      ext u v; simp
    rw [eigenvalues₀_congr (hSymm i) hSymm0 (hM_diag_eq i)]
    exact h0
  have hnamely : ∀ i,
      0 < (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp i⟩ →
        (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp i⟩ = r i := fun i hlt ↦ by
    have hSymm0 : (Matrix.of fun u v : Fin (p i) ↦ if u = v then (0 : ℝ) else 0).IsSymm := by
      ext u v; simp
    have heq := congrFun (eigenvalues₀_congr (hSymm i) hSymm0 (hM_diag_eq i))
      ⟨0, by rw [Fintype.card_fin]; exact hp i⟩
    rw [heq] at hlt ⊢
    simpa [r] using (eigenvalues₀_scaledAllOnesOffDiag_nonpos (hp i) le_rfl).2 hlt
  have ha_ge : ∀ i : Fin k, -1 + r i / (p i : ℝ) ≤ 0 := fun i ↦ by simp [r]
  have hmain :=
    traceNorm_partitionedMatrix_eq_two_mul_max p hp hSymm hrow hr_nn htr hone hnamely ha_ge
  have hsr : G.spectralRadius = (isSymm_partitionedMatrix p hSymm 1).maxEigenvalue := by
    have hne : Nonempty (Σ i : Fin k, Fin (p i)) := ⟨⟨⟨0, by omega⟩, ⟨0, hp ⟨0, by omega⟩⟩⟩⟩
    rw [SimpleGraph.spectralRadius_eq_adjEigenvalues_zero, SimpleGraph.adjEigenvalues_def,
      Matrix.IsSymm.maxEigenvalue_eq_eigenvalues₀_zero]
    have hcongr : ∀ {A B : Matrix (Σ i : Fin k, Fin (p i)) (Σ i : Fin k, Fin (p i)) ℝ}
        (hA : A.IsHermitian) (hB : B.IsHermitian), A = B →
        hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      intro A B hA hB h; subst h; rfl
    exact hcongr G.isHermitian_adjMatrix_real
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_partitionedMatrix p hSymm 1)) hA_eq
  have henergy_eq : G.energy = (partitionedMatrix p M_diag 1).traceNorm := by
    rw [SimpleGraph.energy_def]
    simp_rw [SimpleGraph.adjEigenvalues_def]
    have hsum : ∑ i : Fin (Fintype.card (Σ i : Fin k, Fin (p i))),
        |G.isHermitian_adjMatrix_real.eigenvalues₀ i| =
        (G.adjMatrix ℝ).traceNorm := by
      rw [G.isHermitian_adjMatrix_real.traceNorm_eq_sum_abs_eigenvalues]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Σ i : Fin k, Fin (p i))))
      calc ∑ i : Fin (Fintype.card (Σ i : Fin k, Fin (p i))),
              |G.isHermitian_adjMatrix_real.eigenvalues₀ i|
          = ∑ i : Fin (Fintype.card (Σ i : Fin k, Fin (p i))),
              |G.isHermitian_adjMatrix_real.eigenvalues (e i)| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.IsHermitian.eigenvalues, e]
        _ = ∑ x : Σ i : Fin k, Fin (p i), |G.isHermitian_adjMatrix_real.eigenvalues x| :=
            e.sum_comp (fun x ↦ |G.isHermitian_adjMatrix_real.eigenvalues x|)
    rw [hsum, hA_eq]
  change G.energy = 2 * G.spectralRadius
  rw [henergy_eq, hsr]
  exact hmain

/-- **Complementary distance energy of complete multipartite graphs**: for `2 ≤ k` and part sizes
`p : Fin k → ℕ`, $\mathcal{E}_{CD}(K_{p_0, \dots, p_{k-1}}) = 2 \lambda_1(CD(G))$. -/
theorem complementaryDistanceEnergy_completeMultipartiteGraphFin {k : ℕ} (hk : 2 ≤ k)
    (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i) :
    complementaryDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) =
      2 * (isSymm_complementaryDistanceMatrix
        (SimpleGraph.completeMultipartiteGraphFin p)).maxEigenvalue := by
  let G := SimpleGraph.completeMultipartiteGraphFin p
  by_cases h2 : ∃ i : Fin k, 2 ≤ p i
  · have hdiam : G.diam = 2 := by
      have hconn := connected_completeMultipartiteGraphFin hk p hp
      have hedd_le : G.ediam ≤ 2 := by
        refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
        by_cases huv : u = v
        · subst huv; simp
        · rw [← (hconn u v).coe_dist_eq_edist, dist_completeMultipartiteGraphFin hk p hp huv]
          split_ifs <;> norm_num
      obtain ⟨i₀, hi₀⟩ := h2
      let u₀ : Σ i : Fin k, Fin (p i) := ⟨i₀, ⟨0, hp i₀⟩⟩
      let v₀ : Σ i : Fin k, Fin (p i) := ⟨i₀, ⟨1, hi₀⟩⟩
      have huv₀ : u₀ ≠ v₀ := fun h ↦ by
        have := eq_of_heq (Sigma.mk.inj h).2
        simp at this
      have hd_uv : G.dist u₀ v₀ = 2 := by
        simpa [u₀, v₀] using dist_completeMultipartiteGraphFin hk p hp huv₀
      have hed_ge : (2 : ℕ∞) ≤ G.ediam := by
        calc (2 : ℕ∞) = (G.dist u₀ v₀ : ℕ∞) := by rw [hd_uv]; rfl
          _ = G.edist u₀ v₀ := (hconn u₀ v₀).coe_dist_eq_edist
          _ ≤ G.ediam := SimpleGraph.edist_le_ediam
      have hed_eq : G.ediam = 2 := le_antisymm hedd_le hed_ge
      rw [SimpleGraph.diam, hed_eq]; rfl
    let M_diag : ∀ i : Fin k, Matrix (Fin (p i)) (Fin (p i)) ℝ :=
      fun i ↦ Matrix.of fun u v ↦ if u = v then 0 else 1
    have hCD_eq : complementaryDistanceMatrix G = partitionedMatrix p M_diag 2 := by
      ext ⟨i, u⟩ ⟨j, v⟩
      simp only [complementaryDistanceMatrix_apply, partitionedMatrix_apply, M_diag, G, hdiam]
      by_cases hij : i = j
      · subst hij
        by_cases huv : u = v
        · subst huv; simp
        · have hne : (⟨i, u⟩ : Σ l, Fin (p l)) ≠ ⟨i, v⟩ := fun h ↦
            huv (eq_of_heq (Sigma.mk.inj h).2)
          have hd := dist_completeMultipartiteGraphFin hk p hp hne
          simp only [↓reduceIte] at hd
          simp only [hne, ↓reduceIte, ↓reduceDIte]
          rw [hd]; simp [huv]
      · have hne : (⟨i, u⟩ : Σ l, Fin (p l)) ≠ ⟨j, v⟩ := fun h ↦ hij (congrArg Sigma.fst h)
        have hd := dist_completeMultipartiteGraphFin hk p hp hne
        simp only [hij, ↓reduceIte] at hd
        simp only [hne, ↓reduceIte, hij, ↓reduceDIte]
        rw [hd]; norm_num
    let r : Fin k → ℝ := fun i ↦ 1 * ((p i : ℝ) - 1)
    obtain ⟨hSymm, hrow, htr, hr_nn⟩ := offDiagOnes_props p hp
    have hone : ∀ i (l : Fin (Fintype.card (Fin (p i)))), 1 ≤ l.val →
        (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)).eigenvalues₀ l ≤ 0 := fun i ↦
      (eigenvalues₀_scaledAllOnesOffDiag_nonpos (hp i) (by norm_num : (0 : ℝ) ≤ 1)).1
    have hnamely : ∀ i,
        0 < (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; exact hp i⟩ →
          (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; exact hp i⟩ = r i := fun i ↦
      (eigenvalues₀_scaledAllOnesOffDiag_nonpos (hp i) (by norm_num : (0 : ℝ) ≤ 1)).2
    have ha_ge : ∀ i : Fin k, -2 + r i / (p i : ℝ) ≤ 0 := fun i ↦ by
      have hp_pos : (0 : ℝ) < (p i : ℝ) := by exact_mod_cast hp i
      dsimp [r]
      rw [one_mul, neg_add_le_iff_le_add, add_zero, div_le_iff₀ hp_pos]
      linarith
    have hmain :=
      traceNorm_partitionedMatrix_eq_two_mul_max p hp hSymm hrow hr_nn htr hone hnamely ha_ge
    have hmax_eq : (isSymm_complementaryDistanceMatrix G).maxEigenvalue =
        (isSymm_partitionedMatrix p hSymm 2).maxEigenvalue :=
      maxEigenvalue_congr _ _ hCD_eq
    rw [complementaryDistanceEnergy_def, hmax_eq, hCD_eq]
    exact hmain
  · push Not at h2
    have hp1 : ∀ i, p i = 1 := fun i ↦ le_antisymm (Nat.lt_succ_iff.mp (h2 i)) (hp i)
    have hdiam : G.diam = 1 := by
      have hconn := connected_completeMultipartiteGraphFin hk p hp
      have hedd_le : G.ediam ≤ 1 := by
        refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
        by_cases huv : u = v
        · subst huv; simp
        · have hne1 : u.1 ≠ v.1 := fun h ↦ by
            apply huv
            rcases u with ⟨i, ui⟩; rcases v with ⟨j, vj⟩
            dsimp at h; subst h
            have hpi : p i = 1 := hp1 i
            have hui : ui.val < p i := ui.isLt
            have hvj : vj.val < p i := vj.isLt
            have heq : ui = vj := Fin.ext (by omega)
            subst heq; rfl
          have hd_eq : G.dist u v = 1 := by
            rw [dist_completeMultipartiteGraphFin hk p hp huv]
            simp only [hne1, ↓reduceIte]
          calc G.edist u v = (G.dist u v : ℕ∞) := (hconn u v).coe_dist_eq_edist.symm
            _ = 1 := by rw [hd_eq]; rfl
            _ ≤ 1 := le_rfl
      let u₀ : Σ i : Fin k, Fin (p i) := ⟨⟨0, by omega⟩, ⟨0, hp _⟩⟩
      let v₀ : Σ i : Fin k, Fin (p i) := ⟨⟨1, by omega⟩, ⟨0, hp _⟩⟩
      have huv₀ : u₀ ≠ v₀ := fun h ↦ by
        have := congrArg Sigma.fst h; simp [u₀, v₀] at this
      have hne_fst : u₀.1 ≠ v₀.1 := by simp [u₀, v₀]
      have hd_uv : G.dist u₀ v₀ = 1 := by
        rw [dist_completeMultipartiteGraphFin hk p hp huv₀]
        simp only [hne_fst, ↓reduceIte]
      have hed_ge : (1 : ℕ∞) ≤ G.ediam := by
        calc (1 : ℕ∞) = (G.dist u₀ v₀ : ℕ∞) := by rw [hd_uv]; rfl
          _ = G.edist u₀ v₀ := (hconn u₀ v₀).coe_dist_eq_edist
          _ ≤ G.ediam := SimpleGraph.edist_le_ediam
      rw [SimpleGraph.diam, le_antisymm hedd_le hed_ge]; rfl
    let M_diag : ∀ i : Fin k, Matrix (Fin (p i)) (Fin (p i)) ℝ := fun _ ↦ 0
    have hCD_eq : complementaryDistanceMatrix G = partitionedMatrix p M_diag 1 := by
      ext ⟨i, u⟩ ⟨j, v⟩
      simp only [complementaryDistanceMatrix_apply, partitionedMatrix_apply, M_diag, G, hdiam]
      by_cases hij : i = j
      · subst hij
        have huv : u = v := Fin.ext (by have := hp1 i; omega)
        subst huv; simp
      · have hne : (⟨i, u⟩ : Σ l, Fin (p l)) ≠ ⟨j, v⟩ := fun h ↦ hij (congrArg Sigma.fst h)
        have hd := dist_completeMultipartiteGraphFin hk p hp hne
        simp only [hij, ↓reduceIte] at hd
        simp only [hne, ↓reduceIte, hij, ↓reduceDIte]
        rw [hd]; norm_num
    let r : Fin k → ℝ := fun _ ↦ 0
    have hSymm : ∀ i, (M_diag i).IsSymm := fun i ↦ by simp [M_diag]
    have hrow : ∀ i, (M_diag i).HasConstRowSum (r i) := fun i ↦ by simp [M_diag, r]
    have htr : ∀ i, (M_diag i).trace = 0 := fun i ↦ by simp [M_diag]
    have hr_nn : ∀ i, 0 ≤ r i := fun _ ↦ le_rfl
    have hM_diag_eq : ∀ i,
        M_diag i = Matrix.of fun u v : Fin (p i) ↦ if u = v then 0 else (0 : ℝ) :=
      fun i ↦ by ext u v; simp [M_diag]
    have hone : ∀ i (l : Fin (Fintype.card (Fin (p i)))), 1 ≤ l.val →
        (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)).eigenvalues₀ l ≤ 0 := fun i l hl ↦ by
      have hSymm0 : (Matrix.of fun u v : Fin (p i) ↦ if u = v then (0 : ℝ) else 0).IsSymm := by
        ext u v; simp
      rw [eigenvalues₀_congr (hSymm i) hSymm0 (hM_diag_eq i)]
      exact (eigenvalues₀_scaledAllOnesOffDiag_nonpos (hp i) le_rfl).1 l hl
    have hnamely : ∀ i,
        0 < (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; exact hp i⟩ →
          (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; exact hp i⟩ = r i := fun i hlt ↦ by
      have hSymm0 : (Matrix.of fun u v : Fin (p i) ↦ if u = v then (0 : ℝ) else 0).IsSymm := by
        ext u v; simp
      have heq := congrFun (eigenvalues₀_congr (hSymm i) hSymm0 (hM_diag_eq i))
        ⟨0, by rw [Fintype.card_fin]; exact hp i⟩
      rw [heq] at hlt ⊢
      simpa [r] using (eigenvalues₀_scaledAllOnesOffDiag_nonpos (hp i) le_rfl).2 hlt
    have ha_ge : ∀ i : Fin k, -1 + r i / (p i : ℝ) ≤ 0 := fun _ ↦ by simp [r]
    have hmain :=
      traceNorm_partitionedMatrix_eq_two_mul_max p hp hSymm hrow hr_nn htr hone hnamely ha_ge
    have hmax_eq : (isSymm_complementaryDistanceMatrix G).maxEigenvalue =
        (isSymm_partitionedMatrix p hSymm 1).maxEigenvalue :=
      maxEigenvalue_congr _ _ hCD_eq
    rw [complementaryDistanceEnergy_def, hmax_eq, hCD_eq]
    exact hmain

/-- **Reciprocal complementary distance energy of complete multipartite graphs**: for `2 ≤ k` and
part sizes `p : Fin k → ℕ` with `∀ i, 2 ≤ p i`,
$$\mathcal{E}_{RCD}(K_{p_0, \dots, p_{k-1}}) = 2 \left(\left(\sum_i p_i\right) - k\right).$$ -/
theorem reciprocalComplementaryDistanceEnergy_completeMultipartiteGraphFin {k : ℕ} (hk : 2 ≤ k)
    (p : Fin k → ℕ) (hp : ∀ i, 2 ≤ p i) :
    reciprocalComplementaryDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin p) =
      2 * (((∑ i : Fin k, p i : ℕ) : ℝ) - (k : ℝ)) := by
  let G := SimpleGraph.completeMultipartiteGraphFin p
  have hp1 : ∀ i, 1 ≤ p i := fun i ↦ le_trans (by omega) (hp i)
  have hdiam : G.diam = 2 := by
    have hconn := connected_completeMultipartiteGraphFin hk p hp1
    have hedd_le : G.ediam ≤ 2 := by
      refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
      by_cases huv : u = v
      · subst huv; simp
      · rw [← (hconn u v).coe_dist_eq_edist, dist_completeMultipartiteGraphFin hk p hp1 huv]
        split_ifs <;> norm_num
    let u₀ : Σ i : Fin k, Fin (p i) := ⟨⟨0, by omega⟩, ⟨0, hp1 _⟩⟩
    let v₀ : Σ i : Fin k, Fin (p i) := ⟨⟨0, by omega⟩, ⟨1, hp ⟨0, by omega⟩⟩⟩
    have huv₀ : u₀ ≠ v₀ := fun h ↦ by
      have := eq_of_heq (Sigma.mk.inj h).2; simp at this
    have hed_ge : (2 : ℕ∞) ≤ G.ediam := by
      have hd2 : G.dist u₀ v₀ = 2 := by
        rw [dist_completeMultipartiteGraphFin hk p hp1 huv₀]
        simp only [u₀, v₀, ↓reduceIte]
      calc (2 : ℕ∞) = (G.dist u₀ v₀ : ℕ∞) := by rw [hd2]; rfl
        _ = G.edist u₀ v₀ := (hconn u₀ v₀).coe_dist_eq_edist
        _ ≤ G.ediam := SimpleGraph.edist_le_ediam
    rw [SimpleGraph.diam, le_antisymm hedd_le hed_ge]; rfl
  let M_diag : ∀ i : Fin k, Matrix (Fin (p i)) (Fin (p i)) ℝ :=
    fun i ↦ Matrix.of fun u v ↦ if u = v then 0 else 1
  have hRCD_eq : reciprocalComplementaryDistanceMatrix G = partitionedMatrix p M_diag (1 / 2) := by
    ext ⟨i, u⟩ ⟨j, v⟩
    simp only [reciprocalComplementaryDistanceMatrix_apply, partitionedMatrix_apply, M_diag, G,
      hdiam]
    by_cases hij : i = j
    · subst hij
      by_cases huv : u = v
      · subst huv; simp
      · have hne : (⟨i, u⟩ : Σ l, Fin (p l)) ≠ ⟨i, v⟩ := fun h ↦
          huv (eq_of_heq (Sigma.mk.inj h).2)
        have hd := dist_completeMultipartiteGraphFin hk p hp1 hne
        simp only [↓reduceIte] at hd
        simp only [hne, ↓reduceIte, ↓reduceDIte]
        rw [hd]; simp [huv]
    · have hne : (⟨i, u⟩ : Σ l, Fin (p l)) ≠ ⟨j, v⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      have hd := dist_completeMultipartiteGraphFin hk p hp1 hne
      simp only [hij, ↓reduceIte] at hd
      simp only [hne, ↓reduceIte, hij, ↓reduceDIte]
      rw [hd]; norm_num
  let r : Fin k → ℝ := fun i ↦ 1 * ((p i : ℝ) - 1)
  obtain ⟨hSymm, hrow, htr, hr_nn⟩ := offDiagOnes_props p hp1
  have ha_le : ∀ i : Fin k, 0 ≤ -(1 / 2 : ℝ) + r i / (p i : ℝ) := fun i ↦ by
    have hp2 : (2 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast hp i
    have hp_pos : (0 : ℝ) < (p i : ℝ) := by linarith
    dsimp [r]
    rw [one_mul, ← sub_eq_neg_add, sub_nonneg, div_le_div_iff₀ (by norm_num) hp_pos]
    linarith
  rw [reciprocalComplementaryDistanceEnergy_def, hRCD_eq,
    traceNorm_partitionedMatrix_eq_sum p hp1 hSymm hrow hr_nn htr (by norm_num) ha_le]
  have hblocks : ∀ i : Fin k,
      (Matrix.of fun u v : Fin (p i) ↦ if u = v then (0 : ℝ) else 1).traceNorm =
        2 * ((p i : ℝ) - 1) := fun i ↦
    (traceNorm_scaledAllOnesOffDiag (hp1 i) (by norm_num : (0 : ℝ) ≤ 1)).trans (by ring)
  simp_rw [hblocks, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_sum]

/-- Concrete benchmark on $K_{2, 2}$ (`Fin 2`, `p = ![2, 2]`): its reciprocal distance energy is
$5$ (verifying the benchmark $\mathcal{E}_{RD}(K_{q,q}) = 3q - 1$ at $q = 2$ directly from the
quotient spectrum $\frac{5}{2}$ and $-\frac{3}{2}$, together with two eigenvalues $-\frac{1}{2}$).
-/
theorem benchmark_completeBipartite_two_two :
    reciprocalDistanceEnergy (SimpleGraph.completeMultipartiteGraphFin ![2, 2]) = 5 := by
  let p : Fin 2 → ℕ := ![2, 2]
  let G := SimpleGraph.completeMultipartiteGraphFin p
  have hk : 2 ≤ 2 := le_rfl
  have hp : ∀ i : Fin 2, 1 ≤ p i := fun i ↦ by fin_cases i <;> decide
  let M_diag : ∀ i : Fin 2, Matrix (Fin (p i)) (Fin (p i)) ℝ :=
    fun i ↦ Matrix.of fun u v ↦ if u = v then 0 else (1 / 2 : ℝ)
  have hRD_eq : reciprocalDistanceMatrix G = partitionedMatrix p M_diag 1 :=
    reciprocalDistanceMatrix_completeMultipartiteGraphFin hk p hp
  let r : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hSymm : ∀ i, (M_diag i).IsSymm := fun i ↦ (scaledAllOnesOffDiag_props (p i) (1 / 2)).1
  have hrow : ∀ i, (M_diag i).HasConstRowSum (r i) := fun i ↦ by
    have hp2 : ((p i : ℝ) - 1) = 1 := by fin_cases i <;> norm_num [p]
    have hr_val : (1 / 2 : ℝ) * ((p i : ℝ) - 1) = r i := by rw [hp2, mul_one]
    rw [← hr_val]
    exact (scaledAllOnesOffDiag_props (p i) (1 / 2)).2.1
  have hpoly := charpoly_partitionedMatrix p hp hSymm hrow 1
  have hQ_char : (partitionedQuotientMatrix p r 1).charpoly =
      (Polynomial.X - Polynomial.C (5 / 2 : ℝ)) * (Polynomial.X + Polynomial.C (3 / 2 : ℝ)) := by
    let Q := partitionedQuotientMatrix p r 1
    have hQ00 : Q 0 0 = 1 / 2 := by simp [Q, r]
    have hQ01 : Q 0 1 = 2 := by simp [Q, p]
    have hQ10 : Q 1 0 = 2 := by simp [Q, p]
    have hQ11 : Q 1 1 = 1 / 2 := by simp [Q, r]
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
    change (Polynomial.X - Polynomial.C (Q 0 0)) * (Polynomial.X - Polynomial.C (Q 1 1)) -
      (-Polynomial.C (Q 0 1)) * (-Polynomial.C (Q 1 0)) = _
    rw [hQ00, hQ01, hQ10, hQ11]
    have h52 : Polynomial.C (5 / 2 : ℝ) = Polynomial.C ((1 / 2 : ℝ) + 2) := by norm_num
    have h32 : Polynomial.C (3 / 2 : ℝ) = Polynomial.C ((2 : ℝ) - 1 / 2) := by norm_num
    rw [h52, h32]
    simp only [map_add, map_sub]
    ring
  have hblocks_char : ∏ i : Fin 2, (M_diag i).charpoly =
      (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 2 *
        (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2 := by
    have heach : ∀ i : Fin 2, (M_diag i).charpoly =
        (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) := by
      intro i
      fin_cases i <;>
        · change (Matrix.of fun u v : Fin 2 ↦ if u = v then (0 : ℝ) else 1 / 2).charpoly = _
          rw [charpoly_scaledAllOnesOffDiag (by decide : 1 ≤ 2) (1 / 2)]
          norm_num
    rw [Fin.prod_univ_two, heach 0, heach 1]
    ring
  have hr_char : ∏ i : Fin 2, (Polynomial.X - Polynomial.C (r i)) =
      (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 2 := by
    rw [Fin.prod_univ_two]; simp [r, sq]
  rw [hQ_char, hblocks_char, hr_char] at hpoly
  have hne_r : (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)
  have hRD_char : (reciprocalDistanceMatrix G).charpoly =
      (Polynomial.X - Polynomial.C (5 / 2 : ℝ)) *
        (Polynomial.X + Polynomial.C (3 / 2 : ℝ)) *
        (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2 := by
    rw [hRD_eq]
    apply mul_right_cancel₀ hne_r
    rw [hpoly]
    ring
  let hH := isHermitian_reciprocalDistanceMatrix G
  have hroots : (reciprocalDistanceMatrix G).charpoly.roots =
      {(5 / 2 : ℝ), -(3 / 2 : ℝ), -(1 / 2 : ℝ), -(1 / 2 : ℝ)} := by
    rw [hRD_char]
    have h1 : Polynomial.X - Polynomial.C (5 / 2 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h2 : Polynomial.X + Polynomial.C (3 / 2 : ℝ) ≠ 0 := by
      rw [show Polynomial.X + Polynomial.C (3 / 2 : ℝ) =
        Polynomial.X - Polynomial.C (-(3 / 2 : ℝ)) from by simp]
      exact Polynomial.X_sub_C_ne_zero _
    have h3 : (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2 ≠ 0 := by
      rw [show Polynomial.X + Polynomial.C (1 / 2 : ℝ) =
        Polynomial.X - Polynomial.C (-(1 / 2 : ℝ)) from by simp]
      exact pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
      Polynomial.roots_mul (mul_ne_zero h1 h2),
      Polynomial.roots_X_sub_C,
      show Polynomial.X + Polynomial.C (3 / 2 : ℝ) = Polynomial.X - Polynomial.C (-(3 / 2 : ℝ))
        from by simp,
      Polynomial.roots_X_sub_C,
      Polynomial.roots_pow,
      show Polynomial.X + Polynomial.C (1 / 2 : ℝ) = Polynomial.X - Polynomial.C (-(1 / 2 : ℝ))
        from by simp,
      Polynomial.roots_X_sub_C]
    simp only [Multiset.singleton_add, Multiset.nsmul_singleton, Multiset.replicate_succ,
      Multiset.replicate_zero, Multiset.cons_add]
    rfl
  rw [reciprocalDistanceEnergy_def, hH.traceNorm_eq_sum_abs_eigenvalues]
  have hmap : ((Finset.univ.val.map hH.eigenvalues).map abs).sum =
      ((reciprocalDistanceMatrix G).charpoly.roots.map abs).sum := by
    have hroots_eq := hH.roots_charpoly_eq_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hroots_eq
    rw [hroots_eq]
  calc ∑ i : Σ j : Fin 2, Fin (p j), |hH.eigenvalues i|
      = ((Finset.univ.val.map hH.eigenvalues).map abs).sum := by
        rw [Multiset.map_map, ← Finset.sum_eq_multiset_sum]; rfl
    _ = ((reciprocalDistanceMatrix G).charpoly.roots.map abs).sum := hmap
    _ = (({(5 / 2 : ℝ), -(3 / 2 : ℝ), -(1 / 2 : ℝ), -(1 / 2 : ℝ)} : Multiset ℝ).map abs).sum := by
        rw [hroots]
    _ = 5 := by norm_num

/-- Counterexample showing that replacing the minimum block-row-sum average
$\min_j (r_j / p_j)$ by the maximum $\max_j (r_j / p_j)$ in the Case (iii) lower bound
does not follow from the Case (iii) hypotheses: taking $k = 2$, block sizes `![2, 1]`,
$M_0 = J_2 - I_2$ ($r_0 = 1$, $\lambda_{\min}(M_0) = -1$), $M_1 = 0$ ($r_1 = 0$,
$\lambda_{\min}(M_1) = 0$), and $a = -1$, all standing assumptions and the Case (iii) energy
identity hold, whereas $a (k - 1) + \max_j (r_j / p_j) = -1 + 1 / 2 = -1 / 2 > -1 =
\lambda_{\min}(M_0)$. -/
theorem partitionedMatrix_caseIII_max_bound_counterexample :
    let p : Fin 2 → ℕ := ![2, 1]
    let M_diag : ∀ i : Fin 2, Matrix (Fin (p i)) (Fin (p i)) ℝ :=
      fun _ ↦ Matrix.of fun u v ↦ if u = v then 0 else 1
    let r : Fin 2 → ℝ := fun i ↦ 1 * ((p i : ℝ) - 1)
    let a : ℝ := -1
    have hSymm : ∀ i, (M_diag i).IsSymm := fun _ ↦ by ext u v; simp [M_diag, eq_comm]
    (∀ i, 1 ≤ p i) ∧ (∀ i, (M_diag i).HasConstRowSum (r i)) ∧
      (∀ i, 0 ≤ r i) ∧ (∀ i, (M_diag i).trace = 0) ∧ a < 0 ∧
      (∀ i : Fin 2, a * ((2 : ℝ) - 1) +
        Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun j : Fin 2 ↦ r j / (p j : ℝ)) ≤
          (hSymm i).minEigenvalue ∧ (hSymm i).minEigenvalue ≤ 0) ∧
      (partitionedMatrix p M_diag a).traceNorm =
        (∑ i : Fin 2, (M_diag i).traceNorm) -
          2 * (isSymm_partitionedMatrix p hSymm a).minEigenvalue ∧
      ¬ ∀ i : Fin 2, a * ((2 : ℝ) - 1) +
        Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun j : Fin 2 ↦ r j / (p j : ℝ)) ≤
          (hSymm i).minEigenvalue := by
  intro p M_diag r a hSymm
  have hp : ∀ i, 1 ≤ p i := fun i ↦ by fin_cases i <;> decide
  obtain ⟨_, hrow, htr, hr_nn⟩ := offDiagOnes_props p hp
  have hmin0 : (hSymm 0).minEigenvalue = -1 := by
    simpa [p, M_diag] using minEigenvalue_offDiagOnes (p 0) (hp 0)
  have hmin1 : (hSymm 1).minEigenvalue = 0 := by
    simpa [p, M_diag] using minEigenvalue_offDiagOnes (p 1) (hp 1)
  have hmin_bound : ∀ i : Fin 2, a * ((2 : ℝ) - 1) +
      Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun j : Fin 2 ↦ r j / (p j : ℝ)) ≤
        (hSymm i).minEigenvalue ∧ (hSymm i).minEigenvalue ≤ 0 := by
    intro i
    have hinf_le : Finset.univ.inf' ⟨0, Finset.mem_univ _⟩
        (fun j : Fin 2 ↦ r j / (p j : ℝ)) ≤ r 1 / (p 1 : ℝ) :=
      Finset.inf'_le (fun j : Fin 2 ↦ r j / (p j : ℝ)) (Finset.mem_univ 1)
    have hr1 : r 1 / (p 1 : ℝ) = 0 := by simp [r, p]
    fin_cases i
    · rw [hmin0]; exact ⟨by dsimp [a]; linarith, by norm_num⟩
    · rw [hmin1]; exact ⟨by dsimp [a]; linarith, le_rfl⟩
  have hconc := traceNorm_partitionedMatrix_eq_sum_sub_two_mul_min (by omega : 1 ≤ 2)
    p hp hSymm hrow hr_nn htr (by norm_num : a < 0) hmin_bound
  refine ⟨hp, hrow, hr_nn, htr, by norm_num, hmin_bound, hconc, fun hbad ↦ ?_⟩
  have hsup_ge : r 0 / (p 0 : ℝ) ≤ Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
      (fun j : Fin 2 ↦ r j / (p j : ℝ)) :=
    Finset.le_sup' (fun j : Fin 2 ↦ r j / (p j : ℝ)) (Finset.mem_univ 0)
  have hr0 : r 0 / (p 0 : ℝ) = 1 / 2 := by norm_num [r, p]
  have h0 := hbad 0
  rw [hmin0] at h0
  dsimp [a] at h0
  linarith

end CompleteMultipartiteCorollaries

end Papers.arxiv_2204_09872
