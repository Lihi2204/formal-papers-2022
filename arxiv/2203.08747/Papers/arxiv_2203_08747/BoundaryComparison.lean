module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
   relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747,
   https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747 (v1),
https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 Yuanyang Hu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2203_08747.VariationalExistence

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Boundary Lower Bound and Interior Comparison Estimates for the Constrained Energy

This module formalizes Lemmas 4.6 (Eq. (4.50)) and 4.7 of Hu (`arXiv:2203.08747v1`):
1. **Boundary lower bound on $\partial\mathscr{A}$ (Lemma 4.6, Eq. (4.50))**: for any
   $\mathbf{w} \in \mathscr{A} \setminus \mathscr{A}^\circ$,
   $$J(\mathbf{w}) \ge \frac{|V|\lambda}{2} \min_{1 \le i \le n}\left\{\frac{R_i}{P_i}\right\}
   - C\bigl(1 + |\ln \lambda| + \sqrt{\lambda}\bigr),$$
   with a constant $C \ge 0$ independent of $\lambda > 0$.
2. **Interior comparison estimate (Lemma 4.7)**: for sufficiently large $\lambda$, the zero-mean
   reference configuration $\mathbf{w}^* = -\mathbf{u}^0$ belongs to $\mathscr{A}^\circ$ and
   satisfies $J(\mathbf{w}^*) + 1 < J(\mathbf{w}')$ for every
   $\mathbf{w}' \in \mathscr{A} \setminus \mathscr{A}^\circ$.

## Main declarations

- `minRatioRDivP`, `minRatioRDivP_def`, `minRatioRDivP_pos`, `minRatioRDivP_le`.
- `boundary_momentA1_mul_rootT_le`, `boundary_lower_bound_energyAlongRoot`,
  `boundary_lower_bound_constrainedEnergyJ`, `sInf_boundary_constrainedEnergyJ_ge`,
  `boundary_log_counterexample`, `empty_boundary_single_vertex_sInf_counterexample`.
- `interiorRefW`, `interiorRefW_mem_zeroMean`, `momentA1_interiorRefW`, `momentA2_interiorRefW`,
  `interiorRefW_mem_admissibleInteriorA`, `interiorRefW_rootT_ge`,
  `interiorRefW_constrainedEnergyJ_le`.
- `exists_interior_strict_below_boundary`.

## Source correspondence

Formalizes the boundary and interior barrier estimates of Section 4 of `arXiv:2203.08747v1`:
- Lemma 4.6 (Eq. (4.50), `main.tex:649-683`);
- Lemma 4.7 (`main.tex:685-765`).

## Formalization Notes

- **Absolute value $|\ln \lambda|$ in Lemma 4.6 (`main.tex:649-655`)**: Lemma 4.6 writes
  $-C(1 + \ln \lambda + \sqrt{\lambda})$ without restricting to $\lambda \ge 1$. For small
  $0 < \lambda < 1$, $1 + \ln \lambda + \sqrt{\lambda} < 0$, so
  $-C(1 + \ln \lambda + \sqrt{\lambda}) > 0$ fails on boundary configurations of negative energy
  (witnessed by `boundary_log_counterexample`). Replacing $\ln \lambda$ by $|\ln \lambda|$ agrees
  with the paper for $\lambda \ge 1$ and holds for all $\lambda > 0$.
- **Nonempty-boundary guard in `sInf_boundary_constrainedEnergyJ_ge`**: In Lean's `Real.sInf`,
  taking `sInf` of an empty set evaluates to `0`. On a single-vertex graph ($|V| = 1$) with
  $\lambda > \lambda_0$, $H^0(V) = \{0\}$ lies strictly inside $\mathscr{A}^\circ$, so
  $\partial\mathscr{A} = \mathscr{A} \setminus \mathscr{A}^\circ = \emptyset$ and the unguarded
  `sInf` lower bound fails for large $\lambda$ (witnessed by
  `empty_boundary_single_vertex_sInf_counterexample`).
-/

public section

namespace Papers.arxiv_2203_08747

open Matrix Filter Topology Set
open scoped Matrix

/-! ### Boundary Lower Bound on $\partial\mathscr{A}$ (Lemma 4.6, Eq. (4.50)) -/

section BoundaryLowerBound

variable {V : Type*} [Fintype V] {n : ℕ}

/-- Minimum ratio $\min_{1 \le i \le n} (R_i / P_i)$ for `0 < n`. -/
@[expose] noncomputable def minRatioRDivP (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    (P : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i : Fin n ↦
    rowSumInvKT K i / P i

theorem minRatioRDivP_def (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ) :
    minRatioRDivP hn K P =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i : Fin n ↦
        rowSumInvKT K i / P i :=
  rfl

theorem minRatioRDivP_pos (hn : 0 < n) {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    (hK : IsCartanDecomposition K P S) :
    0 < minRatioRDivP hn K P :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ div_pos (rowSumInvKT_pos hn hK i) (hK.P_pos i)

theorem minRatioRDivP_le (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ) (i : Fin n) :
    minRatioRDivP hn K P ≤ rowSumInvKT K i / P i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- **Boundary moment bound Eq. (4.53)**: if $\mathbf{w} \in \mathscr{A}$ saturates
Eq. (4.12) at index $i_0$, then any positive fixed point $\mathbf{t} = \mathbf{f}(1, \mathbf{t})$
satisfies
$$a_{i_0}(w_{i_0}) t_{i_0} \le
(Q^{-1})_{i_0 i_0} \frac{4 P_{i_0} R_{i_0} b_{i_0} \alpha_{i_0 i_0}}{\lambda}
+ \frac{2 P_{i_0} \sum_{j \ne i_0} \frac{R_j}{P_j} (Q^{-1})_{i_0 j}}{\sqrt{\lambda}}
\sqrt{b_{i_0} |V| \alpha_{i_0 i_0}}.$$ -/
theorem boundary_momentA1_mul_rootT_le {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
    {t : Fin n → ℝ} (ht_pos : ∀ j : Fin n, 0 < t j)
    (ht_fix : ∀ j : Fin n, t j = constraintMapF G μ w K S P N p lam w_ 1 t j)
    (i₀ : Fin n)
    (hsat : momentA1 G μ w N p i₀ (w_ i₀) ^ 2 / momentA2 G μ w N p i₀ i₀ (w_ i₀) (w_ i₀) =
      4 * sAlpha S i₀ i₀ * P i₀ ^ 2 * sourceVecB P S N i₀ / lam) :
    momentA1 G μ w N p i₀ (w_ i₀) * t i₀ ≤
      (matrixQ K S)⁻¹ i₀ i₀ *
          (4 * P i₀ * rowSumInvKT K i₀ * sourceVecB P S N i₀ * sAlpha S i₀ i₀ / lam) +
        (2 * P i₀ *
            ∑ j ∈ Finset.univ.erase i₀, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j) /
          Real.sqrt lam *
          Real.sqrt (sourceVecB P S N i₀ * graphVolume μ * sAlpha S i₀ i₀) := by
  have hne : Nonempty V := hG.nonempty
  have hn : 0 < n := Fin.pos i₀
  have hvol : 0 < graphVolume μ := graphVolume_pos hμ
  have hP0 := hK.P_pos i₀
  have hA0 := hK.sAlpha_diag_pos i₀
  have hR0 := rowSumInvKT_pos hn hK i₀
  have ha1_0 := momentA1_pos hμ G w N p i₀ (w_ i₀)
  have ha2_0 := momentA2_pos hμ G w N p i₀ i₀ (w_ i₀) (w_ i₀)
  have hb0_pos : 0 < sourceVecB P S N i₀ := by
    by_contra hle
    have hb0 : sourceVecB P S N i₀ = 0 :=
      le_antisymm (not_lt.mp hle) (sourceVecB_nonneg hK N i₀)
    rw [hb0, mul_zero, zero_div] at hsat
    exact (div_pos (sq_pos_of_pos ha1_0) ha2_0).ne' hsat
  let aMat : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun j k ↦ momentA2 G μ w N p j k (w_ j) (w_ k)
  let d : Fin n → ℝ := fun j ↦ Real.sqrt (momentA2 G μ w N p j j (w_ j) (w_ j))
  have hd_pos : ∀ j : Fin n, 0 < d j := fun j ↦
    Real.sqrt_pos.mpr (momentA2_pos hμ G w N p j j (w_ j) (w_ j))
  have hQt_le : ∀ j : Fin n,
      (∑ k : Fin n, tildeQMat K S aMat j k * t k) ≤
        rowSumInvKT K j * momentA1 G μ w N p j (w_ j) / P j := by
    intro j
    have hquad := quad_eq_of_fix_constraintMapF hμ hK hlam hw_ ht_pos ht_fix j
    have htj_ne := (ht_pos j).ne'
    have hdiv : (∑ k : Fin n, tildeQMat K S aMat j k * t k) -
        (rowSumInvKT K j * momentA1 G μ w N p j (w_ j) / P j) +
        sourceVecB P S N j / (lam * t j) = 0 := by
      have hmul : t j * ((∑ k : Fin n, tildeQMat K S aMat j k * t k) -
          (rowSumInvKT K j * momentA1 G μ w N p j (w_ j) / P j) +
          sourceVecB P S N j / (lam * t j)) = 0 := by
        have h1 : t j * (sourceVecB P S N j / (lam * t j)) = sourceVecB P S N j / lam := by
          field_simp [htj_ne, hlam.ne']
        calc t j * ((∑ k : Fin n, tildeQMat K S aMat j k * t k) -
              (rowSumInvKT K j * momentA1 G μ w N p j (w_ j) / P j) +
              sourceVecB P S N j / (lam * t j))
            = (∑ k : Fin n, tildeQMat K S aMat j k * t j * t k) -
                (rowSumInvKT K j * momentA1 G μ w N p j (w_ j) / P j) * t j +
                t j * (sourceVecB P S N j / (lam * t j)) := by
              rw [mul_add, mul_sub, Finset.mul_sum, mul_comm (t j)]
              congr 2
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = 0 := by rw [h1]; exact hquad
      exact (mul_eq_zero.mp hmul).resolve_left htj_ne
    have hb_nonneg : 0 ≤ sourceVecB P S N j / (lam * t j) :=
      div_nonneg (sourceVecB_nonneg hK N j) (mul_pos hlam (ht_pos j)).le
    linarith
  have hDQD_le : ∀ j : Fin n,
      (∑ k : Fin n, d j * matrixQ K S j k * d k * t k) ≤
        rowSumInvKT K j * momentA1 G μ w N p j (w_ j) / P j := by
    intro j
    refine le_trans ?_ (hQt_le j)
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      rw [tildeQMat_apply_diag, matrixQ_apply, sAlpha_diag]
      have hsq : d j * d j = momentA2 G μ w N p j j (w_ j) (w_ j) :=
        Real.mul_self_sqrt (momentA2_pos hμ G w N p j j (w_ j) (w_ j)).le
      have hcalc : d j * (rowSumInvKT K j * S j j * rowSumInvKT K j) * d j * t j =
          rowSumInvKT K j ^ 2 * S j j * (d j * d j) * t j := by ring
      rw [hcalc, hsq]; dsimp [aMat]; exact le_rfl
    · rw [tildeQMat_apply_of_ne K S aMat hjk, matrixQ_apply, sAlpha_of_ne S hjk]
      have hajk_le : momentA2 G μ w N p j k (w_ j) (w_ k) ≤ d j * d k := by
        calc momentA2 G μ w N p j k (w_ j) (w_ k)
            = Real.sqrt (momentA2 G μ w N p j k (w_ j) (w_ k) ^ 2) :=
              (Real.sqrt_sq (momentA2_pos hμ G w N p j k (w_ j) (w_ k)).le).symm
          _ ≤ Real.sqrt (momentA2 G μ w N p j j (w_ j) (w_ j) *
                momentA2 G μ w N p k k (w_ k) (w_ k)) :=
              Real.sqrt_le_sqrt (momentA2_sq_le hμ G w N p j k (w_ j) (w_ k))
          _ = d j * d k :=
              Real.sqrt_mul (momentA2_pos hμ G w N p j j (w_ j) (w_ j)).le _
      have hfac : 0 ≤ rowSumInvKT K j * rowSumInvKT K k * (-S j k) * t k :=
        mul_nonneg (mul_nonneg (mul_nonneg (rowSumInvKT_pos hn hK j).le
          (rowSumInvKT_pos hn hK k).le)
          (by simpa [sAlpha_of_ne S hjk] using hK.sAlpha_nonneg j k)) (ht_pos k).le
      have h1 : d j * (rowSumInvKT K j * S j k * rowSumInvKT K k) * d k * t k =
          -(rowSumInvKT K j * rowSumInvKT K k * (-S j k) * t k * (d j * d k)) := by ring
      have h2 : -(rowSumInvKT K j * rowSumInvKT K k * (-S j k) * aMat j k) * t k =
          -(rowSumInvKT K j * rowSumInvKT K k * (-S j k) * t k *
            momentA2 G μ w N p j k (w_ j) (w_ k)) := by dsimp [aMat]; ring
      rw [h1, h2]
      nlinarith
  have hsum_inv : t i₀ = ∑ j : Fin n, (d i₀)⁻¹ * (matrixQ K S)⁻¹ i₀ j * (d j)⁻¹ *
      (∑ k : Fin n, d j * matrixQ K S j k * d k * t k) := by
    have hQinv : (matrixQ K S)⁻¹ * matrixQ K S = 1 :=
      Matrix.nonsing_inv_mul (matrixQ K S) hK.isUnit_det_matrixQ
    calc t i₀ = ∑ k : Fin n, ((d i₀)⁻¹ * (if i₀ = k then (1 : ℝ) else 0) * d k) * t k := by
          have hterm : ∀ k : Fin n,
              ((d i₀)⁻¹ * (if i₀ = k then (1 : ℝ) else 0) * d k) * t k =
                if i₀ = k then t i₀ else 0 := fun k ↦ by
            split_ifs with hik
            · subst hik; field_simp [(hd_pos i₀).ne']
            · simp
          simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ k : Fin n,
            ((d i₀)⁻¹ * (∑ j : Fin n, (matrixQ K S)⁻¹ i₀ j * matrixQ K S j k) * d k) * t k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have h1 := congrFun (congrFun hQinv i₀) k
          simp only [Matrix.mul_apply, Matrix.one_apply] at h1
          rw [h1]
      _ = ∑ j : Fin n, (d i₀)⁻¹ * (matrixQ K S)⁻¹ i₀ j * (d j)⁻¹ *
            (∑ k : Fin n, d j * matrixQ K S j k * d k * t k) := by
          have hexp : ∀ j k : Fin n,
              ((d i₀)⁻¹ * ((matrixQ K S)⁻¹ i₀ j * matrixQ K S j k) * d k) * t k =
                (d i₀)⁻¹ * (matrixQ K S)⁻¹ i₀ j * (d j)⁻¹ *
                  (d j * matrixQ K S j k * d k * t k) := fun j k ↦ by
            field_simp [(hd_pos i₀).ne', (hd_pos j).ne']
          simp only [Finset.sum_mul, Finset.mul_sum, hexp]
          rw [Finset.sum_comm]
  have hat_le : momentA1 G μ w N p i₀ (w_ i₀) * t i₀ ≤
      ∑ j : Fin n, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j *
        (momentA1 G μ w N p i₀ (w_ i₀) / d i₀) * (momentA1 G μ w N p j (w_ j) / d j) := by
    calc momentA1 G μ w N p i₀ (w_ i₀) * t i₀
        = ∑ j : Fin n, momentA1 G μ w N p i₀ (w_ i₀) *
            ((d i₀)⁻¹ * (matrixQ K S)⁻¹ i₀ j * (d j)⁻¹ *
              (∑ k : Fin n, d j * matrixQ K S j k * d k * t k)) := by
          rw [hsum_inv, Finset.mul_sum]
      _ ≤ ∑ j : Fin n, momentA1 G μ w N p i₀ (w_ i₀) *
            ((d i₀)⁻¹ * (matrixQ K S)⁻¹ i₀ j * (d j)⁻¹ *
              (rowSumInvKT K j * momentA1 G μ w N p j (w_ j) / P j)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hinner := mul_le_mul_of_nonneg_left (hDQD_le j)
            (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hd_pos i₀).le)
              (inv_matrixQ_apply_pos hK i₀ j).le) (inv_nonneg.mpr (hd_pos j).le))
          exact mul_le_mul_of_nonneg_left hinner ha1_0.le
      _ = ∑ j : Fin n, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j *
            (momentA1 G μ w N p i₀ (w_ i₀) / d i₀) * (momentA1 G μ w N p j (w_ j) / d j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [d]
          ring
  have ha1_div_d0 : momentA1 G μ w N p i₀ (w_ i₀) / d i₀ =
      2 * P i₀ * Real.sqrt (sourceVecB P S N i₀ * sAlpha S i₀ i₀) / Real.sqrt lam := by
    have hnonneg : 0 ≤ momentA1 G μ w N p i₀ (w_ i₀) / d i₀ :=
      div_nonneg ha1_0.le (hd_pos i₀).le
    have hsq_eq : (momentA1 G μ w N p i₀ (w_ i₀) / d i₀) ^ 2 =
        (2 * P i₀ * Real.sqrt (sourceVecB P S N i₀ * sAlpha S i₀ i₀) / Real.sqrt lam) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (momentA2_pos hμ G w N p i₀ i₀ (w_ i₀) (w_ i₀)).le, hsat,
        mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hb0_pos.le hA0.le), Real.sq_sqrt hlam.le]
      ring
    calc momentA1 G μ w N p i₀ (w_ i₀) / d i₀
        = Real.sqrt ((momentA1 G μ w N p i₀ (w_ i₀) / d i₀) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ = Real.sqrt ((2 * P i₀ * Real.sqrt (sourceVecB P S N i₀ * sAlpha S i₀ i₀) /
            Real.sqrt lam) ^ 2) := by rw [hsq_eq]
      _ = 2 * P i₀ * Real.sqrt (sourceVecB P S N i₀ * sAlpha S i₀ i₀) / Real.sqrt lam :=
          Real.sqrt_sq (div_nonneg (mul_nonneg (mul_nonneg zero_lt_two.le hP0.le)
            (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have ha1_div_dj : ∀ j : Fin n,
      momentA1 G μ w N p j (w_ j) / d j ≤ Real.sqrt (graphVolume μ) := by
    intro j
    rw [div_le_iff₀ (hd_pos j)]
    calc momentA1 G μ w N p j (w_ j)
        = Real.sqrt (momentA1 G μ w N p j (w_ j) ^ 2) :=
          (Real.sqrt_sq (momentA1_pos hμ G w N p j (w_ j)).le).symm
      _ ≤ Real.sqrt (graphVolume μ * momentA2 G μ w N p j j (w_ j) (w_ j)) :=
          Real.sqrt_le_sqrt (momentA1_sq_le hμ G w N p j (w_ j))
      _ = Real.sqrt (graphVolume μ) * d j := Real.sqrt_mul hvol.le _
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hat_le
  refine hat_le.trans (add_le_add ?_ ?_)
  · have hsq_eq : (momentA1 G μ w N p i₀ (w_ i₀) / d i₀) *
        (momentA1 G μ w N p i₀ (w_ i₀) / d i₀) =
        4 * sAlpha S i₀ i₀ * P i₀ ^ 2 * sourceVecB P S N i₀ / lam := by
      rw [← sq, div_pow, Real.sq_sqrt (momentA2_pos hμ G w N p i₀ i₀ (w_ i₀) (w_ i₀)).le, hsat]
    calc (rowSumInvKT K i₀ / P i₀) * (matrixQ K S)⁻¹ i₀ i₀ *
          (momentA1 G μ w N p i₀ (w_ i₀) / d i₀) * (momentA1 G μ w N p i₀ (w_ i₀) / d i₀)
        = (rowSumInvKT K i₀ / P i₀) * (matrixQ K S)⁻¹ i₀ i₀ *
            ((momentA1 G μ w N p i₀ (w_ i₀) / d i₀) *
              (momentA1 G μ w N p i₀ (w_ i₀) / d i₀)) := by ring
      _ = (rowSumInvKT K i₀ / P i₀) * (matrixQ K S)⁻¹ i₀ i₀ *
            (4 * sAlpha S i₀ i₀ * P i₀ ^ 2 * sourceVecB P S N i₀ / lam) := by rw [hsq_eq]
      _ = (matrixQ K S)⁻¹ i₀ i₀ *
            (4 * P i₀ * rowSumInvKT K i₀ * sourceVecB P S N i₀ * sAlpha S i₀ i₀ / lam) := by
          field_simp [hP0.ne', hlam.ne']
      _ ≤ (matrixQ K S)⁻¹ i₀ i₀ *
            (4 * P i₀ * rowSumInvKT K i₀ * sourceVecB P S N i₀ * sAlpha S i₀ i₀ / lam) :=
          le_rfl
  · calc (∑ j ∈ Finset.univ.erase i₀, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j *
          (momentA1 G μ w N p i₀ (w_ i₀) / d i₀) * (momentA1 G μ w N p j (w_ j) / d j))
        ≤ ∑ j ∈ Finset.univ.erase i₀, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j *
            (momentA1 G μ w N p i₀ (w_ i₀) / d i₀) * Real.sqrt (graphVolume μ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hpos : 0 ≤ (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j *
              (momentA1 G μ w N p i₀ (w_ i₀) / d i₀) :=
            mul_nonneg (mul_nonneg (div_nonneg (rowSumInvKT_pos hn hK j).le (hK.P_pos j).le)
              (inv_matrixQ_apply_pos hK i₀ j).le)
              (div_nonneg ha1_0.le (hd_pos i₀).le)
          exact mul_le_mul_of_nonneg_left (ha1_div_dj j) hpos
      _ = (2 * P i₀ *
            ∑ j ∈ Finset.univ.erase i₀, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j) /
            Real.sqrt lam *
            Real.sqrt (sourceVecB P S N i₀ * graphVolume μ * sAlpha S i₀ i₀) := by
          rw [ha1_div_d0, ← Finset.sum_mul, ← Finset.sum_mul]
          have hsqrt :
              Real.sqrt (sourceVecB P S N i₀ * sAlpha S i₀ i₀) * Real.sqrt (graphVolume μ) =
              Real.sqrt (sourceVecB P S N i₀ * graphVolume μ * sAlpha S i₀ i₀) := by
            rw [← Real.sqrt_mul (mul_nonneg hb0_pos.le hA0.le)]
            congr 1; ring
          calc (∑ j ∈ Finset.univ.erase i₀, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j) *
                (2 * P i₀ * Real.sqrt (sourceVecB P S N i₀ * sAlpha S i₀ i₀) / Real.sqrt lam) *
                Real.sqrt (graphVolume μ)
              = (2 * P i₀ *
                  ∑ j ∈ Finset.univ.erase i₀, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j) /
                  Real.sqrt lam *
                  (Real.sqrt (sourceVecB P S N i₀ * sAlpha S i₀ i₀) *
                    Real.sqrt (graphVolume μ)) := by
                ring
            _ = _ := by rw [hsqrt]

/-- **Boundary lower bound along any constraint root (Lemma 4.6, Eq. (4.50))**: there exists
a constant $C \ge 0$ independent of $\lambda > 0$ such that for every $\lambda > 0$, every
$\mathbf{w} \in \mathscr{A} \setminus \mathscr{A}^\circ$, and every positive fixed point
$\mathbf{t} = \mathbf{f}(1, \mathbf{t})$,
$$I(\mathbf{w} + \ln \mathbf{t}) \ge \frac{|V| \lambda}{2}
\min_{1 \le i \le n}\left\{\frac{R_i}{P_i}\right\}
- C\bigl(1 + |\ln \lambda| + \sqrt{\lambda}\bigr).$$ -/
theorem boundary_lower_bound_energyAlongRoot {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (hn : 0 < n) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {lam : ℝ} (_hlam : 0 < lam) {w_ : Fin n → V → ℝ}
        (_hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
        (_hbd : w_ ∉ admissibleInteriorA G μ w S P N p lam)
        {t : Fin n → ℝ} (_ht_pos : ∀ j : Fin n, 0 < t j)
        (_ht_fix : ∀ j : Fin n, t j = constraintMapF G μ w K S P N p lam w_ 1 t j),
        (graphVolume μ * lam / 2) * minRatioRDivP hn K P -
          C * (1 + |Real.log lam| + Real.sqrt lam) ≤
          energyAlongRoot G μ w K S P N p lam w_ t := by
  have hne : Nonempty V := hG.nonempty
  have hvol : 0 < graphVolume μ := graphVolume_pos hμ
  obtain ⟨C1, C2, hC1, hC2, hcoerc⟩ :=
    coercivity_energyAlongRoot_with_potential hG hμ hw hK hn N p
  let A_bd : Fin n → ℝ := fun i ↦
    2 * (matrixQ K S)⁻¹ i i * rowSumInvKT K i ^ 2 * sourceVecB P S N i * sAlpha S i i
  let B_bd : Fin n → ℝ := fun i ↦
    rowSumInvKT K i * (∑ j ∈ Finset.univ.erase i, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i j) *
      Real.sqrt (sourceVecB P S N i * graphVolume μ * sAlpha S i i)
  have hA_nonneg : ∀ i : Fin n, 0 ≤ A_bd i := fun i ↦ by
    dsimp [A_bd]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_lt_two.le
      (inv_matrixQ_apply_pos hK i i).le) (sq_nonneg _))
      (sourceVecB_nonneg hK N i)) (hK.sAlpha_diag_pos i).le
  have hB_nonneg : ∀ i : Fin n, 0 ≤ B_bd i := fun i ↦ by
    dsimp [B_bd]
    refine mul_nonneg (mul_nonneg (rowSumInvKT_pos hn hK i).le (Finset.sum_nonneg fun j _ ↦ ?_))
      (Real.sqrt_nonneg _)
    exact mul_nonneg (div_nonneg (rowSumInvKT_pos hn hK j).le (hK.P_pos j).le)
      (inv_matrixQ_apply_pos hK i j).le
  let Amax : ℝ := ∑ i : Fin n, A_bd i
  let Bmax : ℝ := ∑ i : Fin n, B_bd i
  let C : ℝ := max (C2 + Amax) (max C1 Bmax)
  have hC_nonneg : 0 ≤ C := by
    have h1 : 0 ≤ C2 + Amax := add_nonneg hC2 (Finset.sum_nonneg fun i _ ↦ hA_nonneg i)
    exact h1.trans (le_max_left _ _)
  refine ⟨C, hC_nonneg, fun {lam} hlam {w_} hw_ hbd {t} ht_pos ht_fix ↦ ?_⟩
  obtain ⟨i₀, hsat⟩ := exists_eq_of_mem_admissibleSetA_diff_interior hw_ hbd
  obtain ⟨_, hat_le, _⟩ := constraint_apriori_bounds hG hμ hK hlam hw_ zero_le_one le_rfl
    (fun j ↦ (ht_pos j).le) ht_fix
  have hkeep_pot := hcoerc hlam hw_ ht_pos ht_fix
  have hgrad_nonneg : 0 ≤ (minEigenvalueA hn hK / 4) *
      (∑ i : Fin n, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) :=
    mul_nonneg (div_nonneg (minEigenvalueA_pos hn hK).le (by norm_num))
      (Finset.sum_nonneg fun i _ ↦
        muIntegral_nonneg hμ (carreDuChamp_self_nonneg G hμ hw (w_ i)))
  have hterm_nonneg : ∀ i : Fin n, 0 ≤ (rowSumInvKT K i / P i) *
      muIntegral μ (fun x ↦ 1 - t i * Real.exp (bgU0 G μ w N p i x + w_ i x)) := by
    intro i
    refine mul_nonneg (div_nonneg (rowSumInvKT_pos hn hK i).le (hK.P_pos i).le) ?_
    have hint_eq : muIntegral μ (fun x ↦ 1 - t i * Real.exp (bgU0 G μ w N p i x + w_ i x)) =
        graphVolume μ - momentA1 G μ w N p i (w_ i) * t i := by
      rw [muIntegral_fun_sub, muIntegral_const, one_mul, muIntegral_const_mul, momentA1_def]
      ring
    rw [hint_eq]; linarith [hat_le i]
  have hpot_ge : (graphVolume μ * lam / 2) * minRatioRDivP hn K P - A_bd i₀ -
      B_bd i₀ * Real.sqrt lam ≤
      (lam / 2) * ∑ i : Fin n, (rowSumInvKT K i / P i) *
        muIntegral μ (fun x ↦ 1 - t i * Real.exp (bgU0 G μ w N p i x + w_ i x)) := by
    have hsingle := Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ i₀)
    have hmul_single := mul_le_mul_of_nonneg_left hsingle (half_pos hlam).le
    have hint_i0 : muIntegral μ (fun x ↦ 1 - t i₀ * Real.exp (bgU0 G μ w N p i₀ x + w_ i₀ x)) =
        graphVolume μ - momentA1 G μ w N p i₀ (w_ i₀) * t i₀ := by
      rw [muIntegral_fun_sub, muIntegral_const, one_mul, muIntegral_const_mul, momentA1_def]
      ring
    have hbnd := boundary_momentA1_mul_rootT_le hG hμ hK hlam hw_ ht_pos ht_fix i₀ hsat
    rw [hint_i0] at hmul_single
    have hR_ge : (graphVolume μ * lam / 2) * minRatioRDivP hn K P ≤
        (lam / 2) * ((rowSumInvKT K i₀ / P i₀) * graphVolume μ) := by
      have h1 := mul_le_mul_of_nonneg_left (minRatioRDivP_le hn K P i₀)
        (mul_nonneg hvol.le (half_pos hlam).le)
      linarith [show graphVolume μ * (lam / 2) * (rowSumInvKT K i₀ / P i₀) =
        (lam / 2) * ((rowSumInvKT K i₀ / P i₀) * graphVolume μ) by ring,
        show graphVolume μ * (lam / 2) * minRatioRDivP hn K P =
        (graphVolume μ * lam / 2) * minRatioRDivP hn K P by ring]
    have hlam_ne := hlam.ne'
    have hsqrt_ne := (Real.sqrt_pos.mpr hlam).ne'
    have hsq_lam : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
    have hexpand : (lam / 2) * ((rowSumInvKT K i₀ / P i₀) *
        (graphVolume μ -
          ((matrixQ K S)⁻¹ i₀ i₀ *
              (4 * P i₀ * rowSumInvKT K i₀ * sourceVecB P S N i₀ * sAlpha S i₀ i₀ / lam) +
            (2 * P i₀ *
                ∑ j ∈ Finset.univ.erase i₀, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j) /
              Real.sqrt lam *
              Real.sqrt (sourceVecB P S N i₀ * graphVolume μ * sAlpha S i₀ i₀)))) =
        (lam / 2) * ((rowSumInvKT K i₀ / P i₀) * graphVolume μ) - A_bd i₀ -
          B_bd i₀ * Real.sqrt lam := by
      dsimp only [A_bd, B_bd]
      have hP_ne := (hK.P_pos i₀).ne'
      have ht1 : (lam / 2) * ((rowSumInvKT K i₀ / P i₀) * ((matrixQ K S)⁻¹ i₀ i₀ *
          (4 * P i₀ * rowSumInvKT K i₀ * sourceVecB P S N i₀ * sAlpha S i₀ i₀ / lam))) =
          2 * (matrixQ K S)⁻¹ i₀ i₀ * rowSumInvKT K i₀ ^ 2 *
            sourceVecB P S N i₀ * sAlpha S i₀ i₀ := by
        field_simp [hlam_ne, hP_ne]
        ring
      have ht2 : (lam / 2) * ((rowSumInvKT K i₀ / P i₀) * ((2 * P i₀ *
          ∑ j ∈ Finset.univ.erase i₀, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j) /
            Real.sqrt lam *
            Real.sqrt (sourceVecB P S N i₀ * graphVolume μ * sAlpha S i₀ i₀))) =
          rowSumInvKT K i₀ *
            (∑ j ∈ Finset.univ.erase i₀, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j) *
            Real.sqrt (sourceVecB P S N i₀ * graphVolume μ * sAlpha S i₀ i₀) *
            Real.sqrt lam := by
        calc (lam / 2) * ((rowSumInvKT K i₀ / P i₀) * ((2 * P i₀ *
              ∑ j ∈ Finset.univ.erase i₀, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j) /
                Real.sqrt lam *
                Real.sqrt (sourceVecB P S N i₀ * graphVolume μ * sAlpha S i₀ i₀)))
            = (Real.sqrt lam * Real.sqrt lam / 2) * ((rowSumInvKT K i₀ / P i₀) * ((2 * P i₀ *
                ∑ j ∈ Finset.univ.erase i₀, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j) /
                  Real.sqrt lam *
                  Real.sqrt (sourceVecB P S N i₀ * graphVolume μ * sAlpha S i₀ i₀))) := by
              rw [hsq_lam]
          _ = rowSumInvKT K i₀ *
                (∑ j ∈ Finset.univ.erase i₀, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j) *
                Real.sqrt (sourceVecB P S N i₀ * graphVolume μ * sAlpha S i₀ i₀) *
                Real.sqrt lam := by
              field_simp [hsqrt_ne, hP_ne]
      calc (lam / 2) * ((rowSumInvKT K i₀ / P i₀) *
            (graphVolume μ -
              ((matrixQ K S)⁻¹ i₀ i₀ *
                  (4 * P i₀ * rowSumInvKT K i₀ * sourceVecB P S N i₀ * sAlpha S i₀ i₀ / lam) +
                (2 * P i₀ *
                    ∑ j ∈ Finset.univ.erase i₀, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j) /
                  Real.sqrt lam *
                  Real.sqrt (sourceVecB P S N i₀ * graphVolume μ * sAlpha S i₀ i₀))))
          = (lam / 2) * ((rowSumInvKT K i₀ / P i₀) * graphVolume μ) -
              (lam / 2) * ((rowSumInvKT K i₀ / P i₀) * ((matrixQ K S)⁻¹ i₀ i₀ *
                (4 * P i₀ * rowSumInvKT K i₀ * sourceVecB P S N i₀ * sAlpha S i₀ i₀ / lam))) -
              (lam / 2) * ((rowSumInvKT K i₀ / P i₀) * ((2 * P i₀ *
                ∑ j ∈ Finset.univ.erase i₀, (rowSumInvKT K j / P j) * (matrixQ K S)⁻¹ i₀ j) /
                  Real.sqrt lam *
                  Real.sqrt (sourceVecB P S N i₀ * graphVolume μ * sAlpha S i₀ i₀))) := by ring
        _ = (lam / 2) * ((rowSumInvKT K i₀ / P i₀) * graphVolume μ) - A_bd i₀ -
              B_bd i₀ * Real.sqrt lam := by rw [ht1, ht2]
    have hmon := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hbnd (graphVolume μ))
        (div_nonneg (rowSumInvKT_pos hn hK i₀).le (hK.P_pos i₀).le))
      (half_pos hlam).le
    linarith
  have hAi0_le : A_bd i₀ ≤ Amax :=
    Finset.single_le_sum (fun i _ ↦ hA_nonneg i) (Finset.mem_univ i₀)
  have hBi0_le : B_bd i₀ ≤ Bmax :=
    Finset.single_le_sum (fun i _ ↦ hB_nonneg i) (Finset.mem_univ i₀)
  have hC2A : C2 + Amax ≤ C := le_max_left _ _
  have hC1 : C1 ≤ C := (le_max_left C1 Bmax).trans (le_max_right _ _)
  have hB : Bmax ≤ C := (le_max_right C1 Bmax).trans (le_max_right _ _)
  have hlog_le : C1 * |Real.log lam| ≤ C * |Real.log lam| :=
    mul_le_mul_of_nonneg_right hC1 (abs_nonneg _)
  have hsqrt_le : B_bd i₀ * Real.sqrt lam ≤ C * Real.sqrt lam :=
    mul_le_mul_of_nonneg_right (hBi0_le.trans hB) (Real.sqrt_nonneg _)
  have hexpandC : C * (1 + |Real.log lam| + Real.sqrt lam) =
      C + C * |Real.log lam| + C * Real.sqrt lam := by ring
  rw [hexpandC]
  linarith

/-- **Boundary lower bound for `constrainedEnergyJ` (Lemma 4.6, Eq. (4.50))**: there exists
$C \ge 0$ independent of $\lambda > 0$ such that for all $\lambda > 0$ and all
$\mathbf{w} \in \mathscr{A} \setminus \mathscr{A}^\circ$,
$$J(\mathbf{w}) \ge \frac{|V| \lambda}{2} \min_{1 \le i \le n}\left\{\frac{R_i}{P_i}\right\}
- C\bigl(1 + |\ln \lambda| + \sqrt{\lambda}\bigr).$$ -/
theorem boundary_lower_bound_constrainedEnergyJ {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (hn : 0 < n) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {lam : ℝ} (_hlam : 0 < lam) {w_ : Fin n → V → ℝ}
        (_hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
        (_hbd : w_ ∉ admissibleInteriorA G μ w S P N p lam),
        (graphVolume μ * lam / 2) * minRatioRDivP hn K P -
          C * (1 + |Real.log lam| + Real.sqrt lam) ≤
          constrainedEnergyJ G μ w K S P N p lam w_ := by
  obtain ⟨C, hC, hbnd⟩ := boundary_lower_bound_energyAlongRoot hG hμ hw hK hn N p
  refine ⟨C, hC, fun {lam} hlam {w_} hw_ hbd ↦ ?_⟩
  obtain ⟨hpos, hfix⟩ := constraintRootT_spec hG hμ hK hlam hw_
  exact hbnd hlam hw_ hbd hpos hfix

/-- Infimum form of Eq. (4.50) on the nonempty boundary
$\partial\mathscr{A} = \mathscr{A} \setminus \mathscr{A}^\circ$. -/
theorem sInf_boundary_constrainedEnergyJ_ge {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (hn : 0 < n) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {lam : ℝ} (_hlam : 0 < lam),
        (admissibleSetA G μ w S P N p lam \ admissibleInteriorA G μ w S P N p lam).Nonempty →
        (graphVolume μ * lam / 2) * minRatioRDivP hn K P -
          C * (1 + |Real.log lam| + Real.sqrt lam) ≤
          sInf (constrainedEnergyJ G μ w K S P N p lam ''
            (admissibleSetA G μ w S P N p lam \ admissibleInteriorA G μ w S P N p lam)) := by
  obtain ⟨C, hC, hbnd⟩ := boundary_lower_bound_constrainedEnergyJ hG hμ hw hK hn N p
  refine ⟨C, hC, fun {lam} hlam hne ↦ ?_⟩
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨w_, ⟨hw_, hbd⟩, rfl⟩
  exact hbnd hlam hw_ hbd

/-- **Counterexample to Lemma 4.6 (`main.tex:652`) without `|Real.log lam|` for `0 < lam < 1`**:
on the connected 2-vertex graph `K₂` with `μ ≡ 1000`, `N = (2)`, and `lam = 16π / 1000 < 1`,
`0 ∈ admissibleSetA \ admissibleInteriorA`, yet for every `C ≥ 0`, the unguarded boundary
lower bound `(graphVolume μ * lam / 2) * minRatioRDivP - C * (1 + Real.log lam + Real.sqrt lam) ≤
J(0)` fails. -/
theorem boundary_log_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let μ : Fin 2 → ℝ := fun _ ↦ 1000
    let w : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let P : Fin 1 → ℝ := fun _ ↦ 1
    let N : Fin 1 → ℕ := fun _ ↦ 2
    let p : ∀ i : Fin 1, Fin (N i) → Fin 2 := fun _ j ↦ ⟨j.1, j.2⟩
    let lam : ℝ := 16 * Real.pi / 1000
    let w_ : Fin 1 → Fin 2 → ℝ := 0
    G.Connected ∧ IsPosVertexMeasure μ ∧ G.IsPosEdgeWeight w ∧ 0 < lam ∧ lam < 1 ∧
      w_ ∈ admissibleSetA G μ w cartanA1 P N p lam ∧
      w_ ∉ admissibleInteriorA G μ w cartanA1 P N p lam ∧
      ∀ C : ℝ, 0 ≤ C →
        constrainedEnergyJ G μ w cartanA1 cartanA1 P N p lam w_ <
          (graphVolume μ * lam / 2) * minRatioRDivP (by norm_num : 0 < 1) cartanA1 P -
            C * (1 + Real.log lam + Real.sqrt lam) := by
  dsimp only
  obtain ⟨hG, hμ, hw, hlam, hvol, hw_mem, hw_not_int, _, hJ_neg, hlog_lam, hsqrt_lam⟩ :=
    large_volume_boundary_zero_profile_eval
  have hlam_lt1 : 16 * Real.pi / 1000 < 1 := by linarith [Real.pi_lt_four]
  refine ⟨hG, hμ, hw, hlam, hlam_lt1, hw_mem, hw_not_int, fun C hC ↦ ?_⟩
  have hmin_pos : 0 < minRatioRDivP (by norm_num : 0 < 1) cartanA1 (fun _ : Fin 1 ↦ (1 : ℝ)) :=
    minRatioRDivP_pos (by norm_num) isCartanDecomposition_cartanA1
  have hterm1 : 0 ≤ (graphVolume (fun _ : Fin 2 ↦ (1000 : ℝ)) * (16 * Real.pi / 1000) / 2) *
      minRatioRDivP (by norm_num : 0 < 1) cartanA1 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    rw [hvol]
    exact mul_nonneg (by positivity) hmin_pos.le
  have hterm2 : C * (1 + Real.log (16 * Real.pi / 1000) +
      Real.sqrt (16 * Real.pi / 1000)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hC (by linarith)
  linarith

/-- **Counterexample showing the nonempty-boundary guard is required in
`sInf_boundary_constrainedEnergyJ_ge`**: on the connected single-vertex graph `Fin 1` with
`μ ≡ 1`, `N = (1)`, and `K = (2)`, for every `C : ℝ` there exists `lam > 0` with empty boundary
`∂A = ∅` (so `sInf (J '' ∂A) = 0`), while the lower-bound expression exceeds `0`. -/
theorem empty_boundary_single_vertex_sInf_counterexample :
    let G : SimpleGraph (Fin 1) := ⊥
    let μ : Fin 1 → ℝ := fun _ ↦ 1
    let w : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let P : Fin 1 → ℝ := fun _ ↦ 1
    let N : Fin 1 → ℕ := fun _ ↦ 1
    let p : ∀ i : Fin 1, Fin (N i) → Fin 1 := fun _ _ ↦ 0
    G.Connected ∧ IsPosVertexMeasure μ ∧ G.IsPosEdgeWeight w ∧
      ∀ C : ℝ, ∃ lam : ℝ, 0 < lam ∧
        admissibleSetA G μ w cartanA1 P N p lam \
          admissibleInteriorA G μ w cartanA1 P N p lam = ∅ ∧
        sInf (constrainedEnergyJ G μ w cartanA1 cartanA1 P N p lam ''
          (admissibleSetA G μ w cartanA1 P N p lam \
            admissibleInteriorA G μ w cartanA1 P N p lam)) <
          (graphVolume μ * lam / 2) * minRatioRDivP (by norm_num : 0 < 1) cartanA1 P -
            C * (1 + |Real.log lam| + Real.sqrt lam) := by
  dsimp only
  have hG : (⊥ : SimpleGraph (Fin 1)).Connected :=
    ⟨fun x y ↦ by rw [Subsingleton.elim x y]⟩
  have hμ : IsPosVertexMeasure (fun _ : Fin 1 ↦ (1 : ℝ)) := fun _ ↦ one_pos
  have hw : (⊥ : SimpleGraph (Fin 1)).IsPosEdgeWeight (fun _ _ : Fin 1 ↦ (1 : ℝ)) :=
    ⟨fun _ _ _ ↦ one_pos, fun _ _ ↦ rfl⟩
  refine ⟨hG, hμ, hw, fun C ↦ ?_⟩
  let M_c : ℝ := max C 0
  let lam : ℝ := max (32 * Real.pi) ((12 * M_c + 1) ^ 2)
  have hlam_ge1 : 1 ≤ lam :=
    le_trans (by nlinarith [show 0 ≤ M_c from le_max_right C 0]) (le_max_right _ _)
  have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam_ge1
  have hlam_gt : 16 * Real.pi < lam :=
    lt_of_lt_of_le (by linarith [Real.pi_pos]) (le_max_left _ _)
  have hvol : graphVolume (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by simp [graphVolume_def]
  have hinv : cartanA1⁻¹ = Matrix.of fun _ _ ↦ (2⁻¹ : ℝ) := by
    apply inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; norm_num [cartanA1_def, Matrix.mul_apply]
  have hR0 : rowSumInvKT cartanA1 0 = 1 / 2 := by
    have hT : cartanA1ᵀ = cartanA1 := by ext i j; simp [cartanA1_def]
    simp [rowSumInvKT_def, hT, hinv]
  have hmin : minRatioRDivP (by norm_num : 0 < 1) cartanA1 (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 / 2 := by
    rw [minRatioRDivP_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.inf'_singleton, hR0, div_one]
  have hempty : admissibleSetA (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ 1) (fun _ _ ↦ 1)
      cartanA1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 0) lam \
      admissibleInteriorA (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ 1) (fun _ _ ↦ 1)
        cartanA1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 0) lam = ∅ := by
    ext w_
    simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro hw_mem
    refine ⟨hw_mem.1, fun i ↦ ?_⟩
    rcases Subsingleton.elim i 0 with rfl
    have hw0 : w_ 0 = 0 := by
      ext x
      rcases Subsingleton.elim x 0 with rfl
      have hz := hw_mem.1 0
      simpa [mem_zeroMeanSubspace_iff, muIntegral_def] using hz
    have hbg0 : bgU0 (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ 1) (fun _ _ ↦ 1)
        (fun _ : Fin 1 ↦ 1) (fun (_ : Fin 1) _ ↦ (0 : Fin 1)) 0 = 0 := by
      have hu0 : (0 : Fin 1 → ℝ) = bgU0 (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ 1) (fun _ _ ↦ 1)
          (fun _ : Fin 1 ↦ 1) (fun (_ : Fin 1) _ ↦ (0 : Fin 1)) 0 := by
        refine poissonZeroMean_unique (⊥ : SimpleGraph (Fin 1)) hG hw hμ (fun x ↦ ?_)
          (muIntegral_zero _)
        rcases Subsingleton.elim x 0 with rfl
        rw [muLaplacian_zero, hvol]
        simp [abelianSource_def, muDirac_self]
      exact hu0.symm
    have ha1 : momentA1 (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ 1) (fun _ _ ↦ 1)
        (fun _ : Fin 1 ↦ 1) (fun (_ : Fin 1) _ ↦ (0 : Fin 1)) 0 (w_ 0) = 1 := by
      simp [momentA1_def, hw0, hbg0, muIntegral_def]
    have ha2 : momentA2 (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ 1) (fun _ _ ↦ 1)
        (fun _ : Fin 1 ↦ 1) (fun (_ : Fin 1) _ ↦ (0 : Fin 1)) 0 0 (w_ 0) (w_ 0) = 1 := by
      simp [momentA2_def, hw0, hbg0, muIntegral_def]
    have hb0 : sourceVecB (fun _ : Fin 1 ↦ (1 : ℝ)) cartanA1 (fun _ ↦ 1) 0 = 2 * Real.pi := by
      simp [sourceVecB_apply, matrixA_apply, hinv]; ring
    rw [ha1, ha2, hb0]
    simp only [sAlpha_diag, cartanA1_def, of_apply, one_pow, div_one, mul_one]
    rw [div_lt_one hlam_pos]
    linarith
  refine ⟨lam, hlam_pos, hempty, ?_⟩
  rw [hempty, Set.image_empty, Real.sInf_empty, hvol, hmin]
  have hsqrt_ge : 12 * M_c + 1 ≤ Real.sqrt lam :=
    Real.le_sqrt_of_sq_le (le_max_right _ _)
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hlog_le : |Real.log lam| ≤ 2 * Real.sqrt lam - 2 := by
    rw [abs_of_nonneg (Real.log_nonneg hlam_ge1)]
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam_pos.le
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log lam = 2 * Real.log (Real.sqrt lam) := by
      calc Real.log lam = Real.log (Real.sqrt lam ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt lam) := by rw [Real.log_pow]; norm_num
    linarith
  have hbound : 1 + |Real.log lam| + Real.sqrt lam ≤ 3 * Real.sqrt lam := by linarith
  have hC_le : C * (1 + |Real.log lam| + Real.sqrt lam) ≤ M_c * (3 * Real.sqrt lam) := by
    have hnn : 0 ≤ 1 + |Real.log lam| + Real.sqrt lam := by positivity
    calc C * (1 + |Real.log lam| + Real.sqrt lam)
        ≤ M_c * (1 + |Real.log lam| + Real.sqrt lam) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hnn
      _ ≤ M_c * (3 * Real.sqrt lam) :=
          mul_le_mul_of_nonneg_left hbound (le_max_right C 0)
  have hlam_eq : 1 * lam / 2 * (1 / 2) = Real.sqrt lam * (Real.sqrt lam / 4) := by
    calc 1 * lam / 2 * (1 / 2) = lam / 4 := by ring
      _ = Real.sqrt lam ^ 2 / 4 := by rw [Real.sq_sqrt hlam_pos.le]
      _ = Real.sqrt lam * (Real.sqrt lam / 4) := by ring
  rw [hlam_eq]
  have hpos : 0 < Real.sqrt lam * (Real.sqrt lam / 4 - 3 * M_c) :=
    mul_pos hsqrt_pos (by linarith)
  linarith

end BoundaryLowerBound

/-! ### Interior Comparison Estimate -/

section InteriorComparison

variable {V : Type*} [Fintype V] {n : ℕ}

/-- Zero-mean interior reference profile $w^*_i = -u_i^0 \in H^0(V)$. -/
@[expose] noncomputable def interiorRefW (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (i : Fin n) (x : V) : ℝ :=
  -(bgU0 G μ w N p i x)

theorem interiorRefW_mem_zeroMean (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (i : Fin n) :
    interiorRefW G μ w N p i ∈ zeroMeanSubspace μ := by
  change muIntegral μ (-bgU0 G μ w N p i) = 0
  rw [muIntegral_neg, muIntegral_bgU0_eq_zero, neg_zero]

@[simp]
theorem momentA1_interiorRefW (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (i : Fin n) :
    momentA1 G μ w N p i (interiorRefW G μ w N p i) = graphVolume μ := by
  rw [momentA1_def]
  simp [interiorRefW, muIntegral_const]

@[simp]
theorem momentA2_interiorRefW (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (i j : Fin n) :
    momentA2 G μ w N p i j (interiorRefW G μ w N p i) (interiorRefW G μ w N p j) =
      graphVolume μ := by
  have hfn : (fun x : V ↦ Real.exp (bgU0 G μ w N p i x + bgU0 G μ w N p j x +
      interiorRefW G μ w N p i x + interiorRefW G μ w N p j x)) = fun _ ↦ 1 := by
    ext x
    dsimp [interiorRefW]
    have h0 : bgU0 G μ w N p i x + bgU0 G μ w N p j x +
        -bgU0 G μ w N p i x + -bgU0 G μ w N p j x = 0 := by ring
    rw [h0, Real.exp_zero]
  rw [momentA2_def]
  simp [hfn, muIntegral_const]

/-- For every $\lambda > \max_i \frac{4\alpha_{ii} P_i^2 b_i}{|V|}$, the reference vector
$\mathbf{w}^* = -\mathbf{u}^0$ lies in the strict interior $\mathscr{A}^\circ$. -/
theorem interiorRefW_mem_admissibleInteriorA [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    (hlam_gt : ∀ i : Fin n,
      4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i / graphVolume μ < lam) :
    interiorRefW G μ w N p ∈ admissibleInteriorA G μ w S P N p lam := by
  have hvol := graphVolume_pos hμ
  refine ⟨fun i ↦ interiorRefW_mem_zeroMean G μ w N p i, fun i ↦ ?_⟩
  rw [momentA1_interiorRefW, momentA2_interiorRefW, sq (graphVolume μ),
    mul_div_cancel_right₀ _ hvol.ne', div_lt_iff₀ hlam]
  have h1 := (div_lt_iff₀ hvol).mp (hlam_gt i)
  linarith

/-- Lower bound on $t_k(\mathbf{w}^*)$ at $\mathbf{w}^* = -\mathbf{u}^0$:
$$t_k(\mathbf{w}^*) \ge 1 - \frac{2}{\lambda |V|}
\sum_{i=1}^n (Q^{-1})_{ki} \alpha_{ii} P_i R_i b_i.$$ -/
theorem interiorRefW_rootT_ge {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    (hw_ : interiorRefW G μ w N p ∈ admissibleSetA G μ w S P N p lam) (k : Fin n) :
    1 - (2 / (lam * graphVolume μ)) *
        ∑ i : Fin n, (matrixQ K S)⁻¹ k i * sAlpha S i i * P i *
          rowSumInvKT K i * sourceVecB P S N i ≤
      constraintRootT G μ w K S P N p lam (interiorRefW G μ w N p) k := by
  have hn : 0 < n := Fin.pos k
  have hne : Nonempty V := hG.nonempty
  have hvol := graphVolume_pos hμ
  let t := constraintRootT G μ w K S P N p lam (interiorRefW G μ w N p)
  obtain ⟨ht_pos, ht_fix⟩ := constraintRootT_spec hG hμ hK hlam hw_
  have hQt_ge : ∀ i : Fin n,
      rowSumInvKT K i / P i -
        2 * sAlpha S i i * P i * rowSumInvKT K i * sourceVecB P S N i / (lam * graphVolume μ) ≤
        ∑ j : Fin n, matrixQ K S i j * t j := by
    intro i
    have hP_pos := hK.P_pos i
    have hA_pos := hK.sAlpha_diag_pos i
    have hR_pos := rowSumInvKT_pos hn hK i
    have hquad := quad_eq_of_fix_constraintMapF hμ hK hlam hw_ ht_pos ht_fix i
    have hti_pos := ht_pos i
    have hBi_ge : rowSumInvKT K i * graphVolume μ / P i ≤
        constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i := by
      rw [constraintLinearTerm_def, momentA1_interiorRefW]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ ?_)
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ht_pos j).le hR_pos.le)
        (rowSumInvKT_pos hn hK j).le) (hK.sAlpha_nonneg i j))
        (momentA2_pos hμ G w N p i j _ _).le
    have hBi_pos : 0 < constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i :=
      lt_of_lt_of_le (div_pos (mul_pos hR_pos hvol) hP_pos) hBi_ge
    have hden_pos : 0 < 2 * rowSumInvKT K i ^ 2 * sAlpha S i i * graphVolume μ :=
      mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hR_pos)) hA_pos) hvol
    have hdisc := constraintDiscriminant_nonneg hn hμ hK hlam hw_ zero_le_one le_rfl
      (fun j ↦ (ht_pos j).le) i
    rw [constraintDiscriminant_def, momentA2_interiorRefW] at hdisc
    let x := 4 * 1 * sourceVecB P S N i * rowSumInvKT K i ^ 2 * sAlpha S i i * graphVolume μ /
      (lam * constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i ^ 2)
    have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) zero_le_one) (sourceVecB_nonneg hK N i)) (sq_nonneg _))
      hA_pos.le) hvol.le) (mul_pos hlam (sq_pos_of_pos hBi_pos)).le
    have hx1 : x ≤ 1 := by
      dsimp [x]
      rw [div_le_one (mul_pos hlam (sq_pos_of_pos hBi_pos))]
      linarith [(div_le_iff₀ hlam).mp (sub_nonneg.mp hdisc)]
    have hsqrt_ge : 1 - x ≤ Real.sqrt (1 - x) := by
      have h1 : (1 - x) ^ 2 ≤ 1 - x := by nlinarith
      calc 1 - x = Real.sqrt ((1 - x) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt h1
    have hdisc_eq : constraintDiscriminant G μ w K S P N p lam (interiorRefW G μ w N p) 1 t i =
        constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i ^ 2 * (1 - x) := by
      rw [constraintDiscriminant_def]
      dsimp [x]
      rw [momentA2_interiorRefW]
      have hB_ne := hBi_pos.ne'
      have hlam_ne := hlam.ne'
      field_simp [hB_ne, hlam_ne]
    have hti_ge : constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i /
        (rowSumInvKT K i ^ 2 * sAlpha S i i * graphVolume μ) -
        2 * sourceVecB P S N i /
          (lam * constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i) ≤ t i := by
      have hti_def : t i = constraintMapF G μ w K S P N p lam (interiorRefW G μ w N p) 1 t i :=
        ht_fix i
      rw [constraintMapF_def, momentA2_interiorRefW] at hti_def
      have hdisc' :
          0 ≤ constraintDiscriminant G μ w K S P N p lam (interiorRefW G μ w N p) 1 t i := by
        rw [constraintDiscriminant_def, momentA2_interiorRefW]
        exact hdisc
      rw [hti_def, max_eq_left hdisc', hdisc_eq, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hBi_pos.le]
      have hmul_ge : constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i * (2 - x) ≤
          constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i +
            constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i *
              Real.sqrt (1 - x) := by
        nlinarith [hBi_pos]
      have hdiv_ge := div_le_div_of_nonneg_right hmul_ge hden_pos.le
      refine le_trans ?_ hdiv_ge
      dsimp [x]
      have hB_ne := hBi_pos.ne'
      have hlam_ne := hlam.ne'
      have hR_ne := hR_pos.ne'
      have hA_ne := hA_pos.ne'
      have hvol_ne := hvol.ne'
      field_simp [hB_ne, hlam_ne, hR_ne, hA_ne, hvol_ne]
      exact le_of_eq (by ring)
    have hterm2_le : 2 * sourceVecB P S N i /
        (lam * constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i) ≤
        2 * P i * sourceVecB P S N i / (lam * rowSumInvKT K i * graphVolume μ) := by
      have h1 : 2 * P i * sourceVecB P S N i / (lam * rowSumInvKT K i * graphVolume μ) =
          2 * sourceVecB P S N i / (lam * (rowSumInvKT K i * graphVolume μ / P i)) := by
        field_simp [hP_pos.ne', hlam.ne', hR_pos.ne', hvol.ne']
      rw [h1]
      exact div_le_div_of_nonneg_left (mul_nonneg zero_lt_two.le (sourceVecB_nonneg hK N i))
        (mul_pos hlam (div_pos (mul_pos hR_pos hvol) hP_pos))
        (mul_le_mul_of_nonneg_left hBi_ge hlam.le)
    have hQt_eq : (∑ j : Fin n, matrixQ K S i j * t j) =
        (rowSumInvKT K i ^ 2 * sAlpha S i i * graphVolume μ * t i -
          (constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i -
            rowSumInvKT K i * graphVolume μ / P i)) / graphVolume μ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        matrixQ_apply, ← sAlpha_diag S i]
      have hoff : (∑ j ∈ Finset.univ.erase i, matrixQ K S i j * t j) =
          -(∑ j ∈ Finset.univ.erase i,
            t j * (rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j * graphVolume μ)) /
            graphVolume μ := by
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        have hSij : S i j = -sAlpha S i j := by rw [sAlpha_of_ne S hij]; ring
        rw [matrixQ_apply, hSij]
        field_simp [hvol.ne']
      rw [hoff, constraintLinearTerm_def, momentA1_interiorRefW]
      simp only [momentA2_interiorRefW]
      have hsum_eq : (∑ j ∈ Finset.univ.erase i,
          t j * rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j * graphVolume μ) =
          ∑ j ∈ Finset.univ.erase i,
            t j * (rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j * graphVolume μ) := by
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hdiag : rowSumInvKT K i * sAlpha S i i * rowSumInvKT K i * t i =
          (rowSumInvKT K i ^ 2 * sAlpha S i i * graphVolume μ * t i) / graphVolume μ := by
        field_simp [hvol.ne']
      rw [hsum_eq, add_sub_cancel_left, hdiag, neg_div, ← sub_eq_add_neg, sub_div]
    rw [hQt_eq]
    have hmul_scale := mul_le_mul_of_nonneg_left hti_ge
      (mul_nonneg (mul_nonneg (sq_nonneg (rowSumInvKT K i)) hA_pos.le) hvol.le)
    have hR_ne := hR_pos.ne'
    have hA_ne := hA_pos.ne'
    have hP_ne := hP_pos.ne'
    have hvol_ne := hvol.ne'
    have hlam_ne := hlam.ne'
    have hcalc1 : (rowSumInvKT K i ^ 2 * sAlpha S i i * graphVolume μ) *
        (constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i /
          (rowSumInvKT K i ^ 2 * sAlpha S i i * graphVolume μ) -
          2 * sourceVecB P S N i /
            (lam * constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i)) =
        constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i -
          (rowSumInvKT K i ^ 2 * sAlpha S i i * graphVolume μ) *
            (2 * sourceVecB P S N i /
              (lam * constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i)) := by
      field_simp [hR_ne, hA_ne, hvol_ne]
    have hcalc2 : (rowSumInvKT K i ^ 2 * sAlpha S i i * graphVolume μ) *
        (2 * P i * sourceVecB P S N i / (lam * rowSumInvKT K i * graphVolume μ)) / graphVolume μ =
        2 * sAlpha S i i * P i * rowSumInvKT K i * sourceVecB P S N i / (lam * graphVolume μ) := by
      field_simp [hR_ne, hvol_ne, hlam_ne]
    have hterm2_scaled := mul_le_mul_of_nonneg_left hterm2_le
      (mul_nonneg (mul_nonneg (sq_nonneg (rowSumInvKT K i)) hA_pos.le) hvol.le)
    rw [hcalc1] at hmul_scale
    have hnum_le : constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i -
        (rowSumInvKT K i ^ 2 * sAlpha S i i * graphVolume μ) *
          (2 * P i * sourceVecB P S N i / (lam * rowSumInvKT K i * graphVolume μ)) ≤
        (rowSumInvKT K i ^ 2 * sAlpha S i i * graphVolume μ) * t i := by
      linarith
    have hdiv_vol := div_le_div_of_nonneg_right hnum_le hvol.le
    have hdiv_sub : (constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i -
        (rowSumInvKT K i ^ 2 * sAlpha S i i * graphVolume μ) *
          (2 * P i * sourceVecB P S N i / (lam * rowSumInvKT K i * graphVolume μ))) /
        graphVolume μ =
        (constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i -
          rowSumInvKT K i * graphVolume μ / P i) / graphVolume μ +
        (rowSumInvKT K i * graphVolume μ / P i) / graphVolume μ -
        (rowSumInvKT K i ^ 2 * sAlpha S i i * graphVolume μ) *
          (2 * P i * sourceVecB P S N i / (lam * rowSumInvKT K i * graphVolume μ)) /
        graphVolume μ := by
      ring
    rw [hdiv_sub, hcalc2] at hdiv_vol
    have hRP : (rowSumInvKT K i * graphVolume μ / P i) / graphVolume μ = rowSumInvKT K i / P i := by
      field_simp [hP_ne, hvol_ne]
    have hgoal_split : (rowSumInvKT K i ^ 2 * sAlpha S i i * graphVolume μ * t i -
        (constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i -
          rowSumInvKT K i * graphVolume μ / P i)) / graphVolume μ =
        rowSumInvKT K i ^ 2 * sAlpha S i i * graphVolume μ * t i / graphVolume μ -
        (constraintLinearTerm G μ w K S P N p (interiorRefW G μ w N p) t i -
          rowSumInvKT K i * graphVolume μ / P i) / graphVolume μ := by
      ring
    rw [hgoal_split]
    linarith
  have hQinv_id :
      t k = ∑ i : Fin n, (matrixQ K S)⁻¹ k i * (∑ j : Fin n, matrixQ K S i j * t j) := by
    have hQinv : (matrixQ K S)⁻¹ * matrixQ K S = 1 :=
      Matrix.nonsing_inv_mul (matrixQ K S) hK.isUnit_det_matrixQ
    calc t k = ∑ j : Fin n, (if k = j then (1 : ℝ) else 0) * t j := by simp
      _ = ∑ j : Fin n, (∑ i : Fin n, (matrixQ K S)⁻¹ k i * matrixQ K S i j) * t j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 := congrFun (congrFun hQinv k) j
          simp only [Matrix.mul_apply, Matrix.one_apply] at h1
          rw [h1]
      _ = ∑ i : Fin n, (matrixQ K S)⁻¹ k i * (∑ j : Fin n, matrixQ K S i j * t j) := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
  have hstep : ∑ i : Fin n, (matrixQ K S)⁻¹ k i * (rowSumInvKT K i / P i -
      2 * sAlpha S i i * P i * rowSumInvKT K i * sourceVecB P S N i / (lam * graphVolume μ)) ≤
      t k := by
    rw [hQinv_id]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hQt_ge i) (inv_matrixQ_apply_pos hK k i).le
  have hQ1 : (∑ i : Fin n, (matrixQ K S)⁻¹ k i * (rowSumInvKT K i / P i)) = 1 := by
    simpa [mulVec, dotProduct] using congrFun (inv_matrixQ_mulVec_div hK) k
  have hrew : (∑ i : Fin n, (matrixQ K S)⁻¹ k i * (rowSumInvKT K i / P i -
      2 * sAlpha S i i * P i * rowSumInvKT K i * sourceVecB P S N i / (lam * graphVolume μ))) =
      1 - (2 / (lam * graphVolume μ)) *
        ∑ i : Fin n, (matrixQ K S)⁻¹ k i * sAlpha S i i * P i *
          rowSumInvKT K i * sourceVecB P S N i := by
    simp only [mul_sub, Finset.sum_sub_distrib, hQ1, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Uniform-in-$\lambda$ upper bound on $J(\mathbf{w}^*)$ at $\mathbf{w}^* = -\mathbf{u}^0$:
$$J(\mathbf{w}^*) \le \frac{1}{2}\sum_{j,k=1}^n A_{kj}\int_V \Gamma(u_k^0, u_j^0)\,d\mu
+ \sum_{k=1}^n \frac{R_k}{P_k} \sum_{i=1}^n (Q^{-1})_{ki} \alpha_{ii} P_i R_i b_i.$$ -/
theorem interiorRefW_constrainedEnergyJ_le {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    (hw_ : interiorRefW G μ w N p ∈ admissibleSetA G μ w S P N p lam) :
    constrainedEnergyJ G μ w K S P N p lam (interiorRefW G μ w N p) ≤
      (1 / 2 : ℝ) * (∑ j : Fin n, ∑ k : Fin n,
        matrixA P S k j * muIntegral μ (carreDuChamp G μ w
          (interiorRefW G μ w N p k) (interiorRefW G μ w N p j))) +
      ∑ k : Fin n, (rowSumInvKT K k / P k) *
        ∑ i : Fin n, (matrixQ K S)⁻¹ k i * sAlpha S i i * P i *
          rowSumInvKT K i * sourceVecB P S N i := by
  have hne : Nonempty V := hG.nonempty
  have hvol := graphVolume_pos hμ
  obtain ⟨ht_pos, ht_fix⟩ := constraintRootT_spec hG hμ hK hlam hw_
  rw [constrainedEnergyJ_eq_energyAlongRoot,
    energyAlongRoot_eq_reduced hμ hK hlam hw_ ht_pos ht_fix]
  have hlog_nonpos : (∑ i : Fin n, sourceVecB P S N i *
      Real.log (constraintRootT G μ w K S P N p lam (interiorRefW G μ w N p) i)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    exact mul_nonpos_of_nonneg_of_nonpos (sourceVecB_nonneg hK N i)
      (constraintConstC_nonpos hG hμ hK hlam hw_ i)
  have hb_nonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, sourceVecB P S N i :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sourceVecB_nonneg hK N i)
  have hpot_le : (lam / 2) * ∑ k : Fin n, (rowSumInvKT K k / P k) *
      muIntegral μ (fun x ↦ 1 -
        constraintRootT G μ w K S P N p lam (interiorRefW G μ w N p) k *
          Real.exp (bgU0 G μ w N p k x + interiorRefW G μ w N p k x)) ≤
      ∑ k : Fin n, (rowSumInvKT K k / P k) *
        ∑ i : Fin n, (matrixQ K S)⁻¹ k i * sAlpha S i i * P i *
          rowSumInvKT K i * sourceVecB P S N i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hint_eq : muIntegral μ (fun x ↦ 1 -
        constraintRootT G μ w K S P N p lam (interiorRefW G μ w N p) k *
          Real.exp (bgU0 G μ w N p k x + interiorRefW G μ w N p k x)) =
        graphVolume μ * (1 - constraintRootT G μ w K S P N p lam (interiorRefW G μ w N p) k) := by
      rw [muIntegral_fun_sub, muIntegral_const, one_mul, muIntegral_const_mul, ← momentA1_def,
        momentA1_interiorRefW]
      ring
    rw [hint_eq]
    have ht_ge := interiorRefW_rootT_ge hG hμ hK hlam hw_ k
    have hdiff_le : graphVolume μ *
        (1 - constraintRootT G μ w K S P N p lam (interiorRefW G μ w N p) k) ≤
        (2 / lam) * ∑ i : Fin n, (matrixQ K S)⁻¹ k i * sAlpha S i i * P i *
          rowSumInvKT K i * sourceVecB P S N i := by
      have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_left ht_ge 1) hvol.le
      refine h1.trans_eq ?_
      have hvol_ne := hvol.ne'
      have hlam_ne := hlam.ne'
      field_simp [hvol_ne, hlam_ne]
      ring
    have hfac : 0 ≤ (lam / 2) * (rowSumInvKT K k / P k) :=
      mul_nonneg (half_pos hlam).le
        (div_nonneg (rowSumInvKT_pos (Fin.pos k) hK k).le (hK.P_pos k).le)
    have h2 := mul_le_mul_of_nonneg_left hdiff_le hfac
    calc (lam / 2) * ((rowSumInvKT K k / P k) * (graphVolume μ *
          (1 - constraintRootT G μ w K S P N p lam (interiorRefW G μ w N p) k)))
        = (lam / 2) * (rowSumInvKT K k / P k) * (graphVolume μ *
            (1 - constraintRootT G μ w K S P N p lam (interiorRefW G μ w N p) k)) := by ring
      _ ≤ (lam / 2) * (rowSumInvKT K k / P k) * ((2 / lam) *
            ∑ i : Fin n, (matrixQ K S)⁻¹ k i * sAlpha S i i * P i *
              rowSumInvKT K i * sourceVecB P S N i) := h2
      _ = (rowSumInvKT K k / P k) *
            ∑ i : Fin n, (matrixQ K S)⁻¹ k i * sAlpha S i i * P i *
              rowSumInvKT K i * sourceVecB P S N i := by
          have hlam_ne := hlam.ne'
          field_simp [hlam_ne]
  linarith

/-- **Interior strict comparison estimate**: for `0 < n`, there exists a threshold
$\lambda_* > \lambda_0$ such that for all $\lambda > \lambda_*$, the reference profile
$\mathbf{w}^* = -\mathbf{u}^0 \in \mathscr{A}^\circ$ satisfies
$$J(\mathbf{w}^*) + 1 < J(\mathbf{w}') \qquad
\forall\,\mathbf{w}' \in \mathscr{A} \setminus \mathscr{A}^\circ.$$ -/
theorem exists_interior_strict_below_boundary {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (hn : 0 < n) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) :
    ∃ lamStar : ℝ, criticalLambda0 μ K P N < lamStar ∧
      ∀ {lam : ℝ}, lamStar < lam →
        interiorRefW G μ w N p ∈ admissibleInteriorA G μ w S P N p lam ∧
        ∀ {w' : Fin n → V → ℝ},
          w' ∈ admissibleSetA G μ w S P N p lam →
          w' ∉ admissibleInteriorA G μ w S P N p lam →
          constrainedEnergyJ G μ w K S P N p lam (interiorRefW G μ w N p) + 1 <
            constrainedEnergyJ G μ w K S P N p lam w' := by
  have hne : Nonempty V := hG.nonempty
  have hvol := graphVolume_pos hμ
  obtain ⟨Cbd, hCbd, hbnd⟩ := boundary_lower_bound_constrainedEnergyJ hG hμ hw hK hn N p
  let alpha_min : ℝ := (graphVolume μ / 2) * minRatioRDivP hn K P
  have halpha_pos : 0 < alpha_min :=
    mul_pos (half_pos hvol) (minRatioRDivP_pos hn hK)
  let Cint : ℝ := (1 / 2 : ℝ) * (∑ j : Fin n, ∑ k : Fin n,
        matrixA P S k j * muIntegral μ (carreDuChamp G μ w
          (interiorRefW G μ w N p k) (interiorRefW G μ w N p j))) +
      ∑ k : Fin n, (rowSumInvKT K k / P k) *
        ∑ i : Fin n, (matrixQ K S)⁻¹ k i * sAlpha S i i * P i *
          rowSumInvKT K i * sourceVecB P S N i
  let admCut : ℝ := ∑ i : Fin n,
    4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i / graphVolume μ
  have hadmCut_nonneg : 0 ≤ admCut := by
    refine Finset.sum_nonneg fun i _ ↦ div_nonneg ?_ hvol.le
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hK.sAlpha_diag_pos i).le)
      (sq_nonneg _)) (sourceVecB_nonneg hK N i)
  let K_dom : ℝ := max (3 * Cbd / alpha_min) 1
  let lam_dom : ℝ := max (K_dom ^ 2) ((Cbd + max Cint 0 + 2) / (alpha_min / 3))
  let lamStar : ℝ :=
      max (max (criticalLambda0 μ K P N + 1) (admCut + 1)) (max 17 lam_dom)
  refine ⟨lamStar, lt_of_lt_of_le
    (lt_of_lt_of_le (lt_add_one (criticalLambda0 μ K P N))
      (le_max_left (criticalLambda0 μ K P N + 1) (admCut + 1)))
    (le_max_left (max (criticalLambda0 μ K P N + 1) (admCut + 1)) (max 17 lam_dom)),
    fun {lam} hlam ↦ ?_⟩
  have hlam_gt17 : 17 < lam :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlam
  have hlam_gt1 : 1 < lam := by linarith
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
  have hlam_adm : admCut + 1 < lam :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hlam
  have hint_mem : interiorRefW G μ w N p ∈ admissibleInteriorA G μ w S P N p lam := by
    refine interiorRefW_mem_admissibleInteriorA hμ hlam_pos fun i ↦ ?_
    have hi_le :
        4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i / graphVolume μ ≤ admCut :=
      Finset.single_le_sum (fun j _ ↦ div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (hK.sAlpha_diag_pos j).le) (sq_nonneg _)) (sourceVecB_nonneg hK N j)) hvol.le)
        (Finset.mem_univ i)
    linarith
  refine ⟨hint_mem, fun {w'} hw' hbd' ↦ ?_⟩
  have hJ_int : constrainedEnergyJ G μ w K S P N p lam (interiorRefW G μ w N p) ≤ Cint :=
    interiorRefW_constrainedEnergyJ_le hG hμ hK hlam_pos (admissibleInteriorA_subset hint_mem)
  have hJ_bd := hbnd hlam_pos hw' hbd'
  have hlog_lt_sqrt : |Real.log lam| < Real.sqrt lam := by
    rw [abs_of_pos (Real.log_pos hlam_gt1)]
    let u := Real.sqrt (Real.sqrt lam)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hlam_pos)
    have hu_sq : u ^ 2 = Real.sqrt lam := Real.sq_sqrt (Real.sqrt_nonneg lam)
    have hu_four : u ^ 4 = lam := by
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = Real.sqrt lam ^ 2 := by rw [hu_sq]
        _ = lam := Real.sq_sqrt hlam_pos.le
    have hu_gt2 : 2 < u := by
      by_contra! hu_le2
      have hu2_le4 : u ^ 2 ≤ 4 := by nlinarith [hu_pos.le]
      have hu4_le16 : u ^ 4 ≤ 16 := by
        calc u ^ 4 = u ^ 2 * u ^ 2 := by ring
          _ ≤ 4 * 4 := by nlinarith [sq_nonneg u]
          _ = 16 := by norm_num
      linarith
    have hlog_le := Real.log_le_sub_one_of_pos hu_pos
    have hlog_four : Real.log lam = 4 * Real.log u := by
      rw [← hu_four, Real.log_pow]; ring
    nlinarith
  have hlam_dom : lam_dom < lam :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlam
  have hK_le_sqrt : K_dom ≤ Real.sqrt lam := by
    have hK_nonneg : 0 ≤ K_dom := zero_le_one.trans (le_max_right _ _)
    calc K_dom = Real.sqrt (K_dom ^ 2) := (Real.sqrt_sq hK_nonneg).symm
      _ ≤ Real.sqrt lam := Real.sqrt_le_sqrt ((le_max_left _ _).trans hlam_dom.le)
  have hsqrt_dom : Cbd * Real.sqrt lam ≤ (alpha_min / 3) * lam := by
    have h1 : 3 * Cbd / alpha_min ≤ Real.sqrt lam := (le_max_left _ _).trans hK_le_sqrt
    have h2 : 3 * Cbd ≤ alpha_min * Real.sqrt lam := by
      linarith [(div_le_iff₀ halpha_pos).mp h1]
    have h3 : Cbd * Real.sqrt lam ≤ (alpha_min / 3) * (Real.sqrt lam * Real.sqrt lam) := by
      nlinarith [Real.sqrt_nonneg lam]
    rwa [Real.mul_self_sqrt hlam_pos.le] at h3
  have hlog_dom : Cbd * |Real.log lam| ≤ (alpha_min / 3) * lam :=
    (mul_le_mul_of_nonneg_left hlog_lt_sqrt.le hCbd).trans hsqrt_dom
  have hconst_dom : Cbd + Cint + 1 < (alpha_min / 3) * lam := by
    have h1 : (Cbd + max Cint 0 + 2) / (alpha_min / 3) < lam :=
      lt_of_le_of_lt (le_max_right _ _) hlam_dom
    have h2 := (div_lt_iff₀ (div_pos halpha_pos (by norm_num))).mp h1
    have hCint_le : Cint ≤ max Cint 0 := le_max_left _ _
    linarith
  have halpha_eq : (graphVolume μ * lam / 2) * minRatioRDivP hn K P = alpha_min * lam := by
    dsimp [alpha_min]; ring
  have hexpand : Cbd * (1 + |Real.log lam| + Real.sqrt lam) =
      Cbd + Cbd * |Real.log lam| + Cbd * Real.sqrt lam := by ring
  have hsplit : alpha_min * lam =
      (alpha_min / 3) * lam + (alpha_min / 3) * lam + (alpha_min / 3) * lam := by ring
  linarith

end InteriorComparison

end arxiv_2203_08747

end Papers
