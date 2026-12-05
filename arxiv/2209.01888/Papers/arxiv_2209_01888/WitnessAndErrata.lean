module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerald Gebhardt, Hamideh Saadabadi, Herbert
   Werner, "Event-Triggered l2-Optimal Formation Control with State-Estimation for Agents
   Modeled as LPV Systems", arXiv:2209.01888 (v1), https://arxiv.org/abs/2209.01888. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01888.FullStateStability
public import Mathlib.Order.Filter.Tendsto

/-!
# Intended-Domain Joint Satisfiability Witness and Source Discrepancy Counterexamples

This module constructs an explicit, non-degenerate three-agent complete-graph ($K_3$, $N = 3$)
two-vertex ($s = 2$) polytopic LPV formation-control witness jointly satisfying all hypotheses of
Theorem 1 (`l2_gain_bound_of_synthesisLMI`, `disagreement_exp_stability_of_synthesisLMI`, and
`full_state_exp_stability_of_synthesisLMI`), and formalizes genuine-carrier counterexamples for
the compiled-source mathematical discrepancies documented in `README.md#formalization-notes`:

1. **Intended-domain $K_3$ joint witness**:
   - `completeThree_algebraicConnectivity_eq_three` and
     `completeThree_maxLapEigenvalue_eq_three`: on
     $K_3 = \top : \mathrm{SimpleGraph}\;(\mathrm{Fin}\;3)$, $\lambda_2(\mathcal{L}) =
     \lambda_3(\mathcal{L}) = 3$.
   - `completeThreePlant` and `completeThreeSynthesisCert`: two-vertex ($s = 2$) polytopic LPV
     agent with distinct vertex state matrices $A^0 = 1/10$ and $A^1 = 1/5$, disturbance input
     matrix $B_w^l = 1/10$, common control input matrix $B_u^l = 1$, output matrix $C_y^l = 1/3$,
     filter parameters $\alpha_z = 1/10$, $\beta_z = 3/100$, trigger parameter $\sigma = 1/100 > 0$,
     performance bound $\gamma = 10 > 0$, and non-diagonal symmetric slack
     $G_1^l = \begin{bmatrix} 15 & 20 \\ 20 & 100 \end{bmatrix}$.
   - `completeThree_joint_witness`: instantiates `ClosedLoopTrajectory.ofZOH` on $K_3$ with
     non-constant time-varying scheduling and simultaneously verifies the induced $\ell_2$-gain
     bound, event-triggered disagreement exponential stability, and full-state exponential
     stability.
2. **Genuine-carrier source discrepancy counterexamples**:
   - `cle_literal_thirdRow_ne_trueOutput` (Section III-C.3, eq. 17, `e:CLE`): on $K_3$ with
     `completeThreePlant`, the literal third block row
     $\mathcal{L}_{(n_y)} \check{C}_y \hat{x}_k$ in `cleLiteralMatrixStep`
     fails to equal the true output $y_k = \check{C}_y x_k$ even when $\hat{x}_k = x_k$ is exact.
   - `agreement_integrator_not_tendsto_zero_of_synthesisLMI` (Section IV, Theorem 1): on $K_3$ with
     `completeThreePlant` and `completeThreeSynthesisCert`, a closed-loop ZOH trajectory satisfying
     all hypotheses of Theorem 1 with $r \equiv 0$, $w \equiv 0$, and uniform nonzero initial
     integrator $\zeta_0 = (1, 1, 1)$ satisfies $\zeta_k = (1, 1, 1)$ for all $k \ge 0$.
   - `agreement_plant_unstable_of_synthesisLMI` (Section IV, Theorem 1): on $K_3$ with
     `agreementUnstablePlant` ($A = 0, B_u = 1, F_x = -3/2$), the synthesis LMI holds strictly at
     $\lambda = 3$ and $\zeta_0 = 0$, yet the uniform state trajectory $x_0 = (1, 1, 1)$ satisfies
     $x_k = (-3/2)^k (1, 1, 1)$ and diverges exponentially to $+\infty$.
   - `vertexDependentBu_midpoint_unstable` (Section IV, Theorem 1, eq. 21, `e:M4i2`): on $K_3$
     with `vertexDependentBuPlant` ($A^0 = A^1 = 3/2$, $B_u^0 = 1$, $B_u^1 = -1$), the synthesis
     LMI holds strictly at both vertices, yet at the midpoint $\alpha = (1/2, 1/2)$ the
     pure-disagreement trajectory $x_0 = (1, -1, 0)$ diverges as $2 (9/4)^k$.
   - `k0_heterogeneous_disagreement_unstable` (Section IV, Assumption 1 $k \ge 1$ vs Appendix
     $k \ge 0$): on $K_3$ with `completeThreePlant`, even when homogeneous scheduling holds for all
     $k \ge 1$, heterogeneous scheduling at $k = 0$ drives a zero-disagreement initial state
     $x_0 = (1, 1, 1)$ to nonzero disagreement at $k = 1$, refuting `disagreement_dissipation_step`
     at $k = 0$ and `disagreement_exp_stability_of_synthesisLMI`.

## Main declarations

- `completeThree_algebraicConnectivity_eq_three`, `completeThree_maxLapEigenvalue_eq_three`.
- `completeThreePlant`, `completeThreeK1`, `completeThreeSynthesisCert`,
  `completeThree_joint_witness`.
- `cle_literal_thirdRow_ne_trueOutput`,
  `agreement_integrator_not_tendsto_zero_of_synthesisLMI`,
  `agreementUnstablePlant`, `agreementUnstableK1`, `agreementUnstableCert`,
  `agreement_plant_unstable_of_synthesisLMI`,
  `vertexDependentBuPlant`, `vertexDependentBuK1`, `vertexDependentBu_vertex_lmi_posDef`,
  `vertexDependentBu_midpoint_unstable`,
  `k0HetK1`, `k0HetCert`, `k0_heterogeneous_disagreement_unstable`.

## Source correspondence

Corresponds to `sample.tex` (`arXiv:2209.01888v1`), Section III-C.3
(eq. 17, `e:CLE`), Section IV (Assumption 1, Theorem 1, eqs. 19–23, `e:M4i1`–`e:M4i3`), and
Appendix.

## Formalization Notes

Provides compiling genuine-carrier counterexamples for all four items in
`README.md#formalization-notes`.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2209_01888

/-! ### 1. Laplacian Spectrum of $K_3$ and Intended-Domain Synthesis LMI Witness -/

section WitnessAndErrata

private lemma k3_disagree_eigenvalues_eq_three
    (i : Fin (SimpleGraph.laplacianDisagreeDim (Fin 3))) :
    (⊤ : SimpleGraph (Fin 3)).laplacianDisagreeEigenvalues i = 3 := by
  let b : EuclideanSpace ℝ (Fin 3) := ((⊤ : SimpleGraph (Fin 3)).laplacianDisagreeBasis i :
    EuclideanSpace ℝ (Fin 3))
  have hmul := (⊤ : SimpleGraph (Fin 3)).lapMatrix_mulVec_laplacianDisagreeBasis i
  have hsum0 := (⊤ : SimpleGraph (Fin 3)).sum_laplacianDisagreeBasis_eq_zero i
  have hlap := SimpleGraph.lapMatrix_completeGraph_eq (V := Fin 3)
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  have h3b : (⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ *ᵥ b.ofLp = (3 : ℝ) • b.ofLp := by
    ext v
    rw [hlap, hcard, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply,
      one_mul]
    have hs : ∑ x : Fin 3, b.ofLp x = 0 := hsum0
    rw [hs, sub_zero]
  have hnorm1 : ‖(⊤ : SimpleGraph (Fin 3)).laplacianDisagreeBasis i‖ = 1 :=
    (⊤ : SimpleGraph (Fin 3)).laplacianDisagreeBasis.orthonormal.1 i
  have hb_ne : b.ofLp ≠ 0 := by
    intro h0
    have hcoe : (⊤ : SimpleGraph (Fin 3)).laplacianDisagreeBasis i = 0 := by
      ext v
      exact congr_fun h0 v
    rw [hcoe, norm_zero] at hnorm1
    norm_num at hnorm1
  obtain ⟨v, hv⟩ : ∃ v : Fin 3, b.ofLp v ≠ 0 := Function.ne_iff.mp hb_ne
  have hv_eq := congr_fun (hmul.symm.trans h3b) v
  simp only [Pi.smul_apply, smul_eq_mul] at hv_eq
  exact mul_right_cancel₀ hv hv_eq

/-- Algebraic connectivity of the 3-vertex complete graph $K_3$ equals $3$. -/
theorem completeThree_algebraicConnectivity_eq_three :
    (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity = 3 := by
  have hi0 : Fin (SimpleGraph.laplacianDisagreeDim (Fin 3)) :=
    ⟨0, SimpleGraph.pos_laplacianDisagreeDim (Fin 3)⟩
  have hle : (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity ≤ 3 := by
    have h := (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity_le_laplacianDisagreeEigenvalues hi0
    rwa [k3_disagree_eigenvalues_eq_three hi0] at h
  have hge : 3 ≤ (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity := by
    obtain ⟨u, hu_sq, hu_sum, h_eq⟩ :=
      (SimpleGraph.isLeast_algebraicConnectivity (⊤ : SimpleGraph (Fin 3))).1
    rw [Fin.sum_univ_three] at hu_sq hu_sum
    have hray : 1 / 2 * ∑ x : Fin 3, ∑ y : Fin 3,
        (if (⊤ : SimpleGraph (Fin 3)).Adj x y then (u x - u y) ^ 2 else 0) = 3 := by
      simp only [Fin.sum_univ_three, SimpleGraph.top_adj, ne_eq, not_true_eq_false, ↓reduceIte,
        Fin.isValue, Fin.reduceEq, not_false_eq_true, zero_ne_one, one_ne_zero]
      linear_combination 3 * hu_sq - (u 0 + u 1 + u 2) * hu_sum
    exact (h_eq.trans hray).ge
  exact le_antisymm hle hge

/-- Maximum Laplacian eigenvalue of the 3-vertex complete graph $K_3$ equals $3$. -/
theorem completeThree_maxLapEigenvalue_eq_three :
    (⊤ : SimpleGraph (Fin 3)).maxLapEigenvalue = 3 := by
  rw [← (⊤ : SimpleGraph (Fin 3)).laplacianDisagreeEigenvalues_zero_eq_maxLapEigenvalue]
  exact k3_disagree_eigenvalues_eq_three ⟨0, SimpleGraph.pos_laplacianDisagreeDim (Fin 3)⟩

/-- Intended-domain 2-vertex ($s = 2$) polytopic LPV agent with distinct vertex matrices
$A^0 = \frac{1}{10}$ and $A^1 = \frac{1}{5}$, disturbance matrix $B_w^l = \frac{1}{10}$, common
control input matrix $B_u^l = 1$, and output matrix $C_y^l = \frac{1}{3}$. -/
noncomputable def completeThreePlant : PolytopicLPVAgent 1 1 1 1 1 2 where
  vertices := fun l _ ↦ if l = 0 then 0 else 1
  A := fun l ↦ Matrix.of fun _ _ ↦ if l = 0 then (1 / 10 : ℝ) else (1 / 5 : ℝ)
  Bw := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 10 : ℝ)
  Bu := fun _ ↦ Matrix.of fun _ _ ↦ 1
  Cy := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 3 : ℝ)

/-- Vertex lifted feedback gains $K_1^0 = [\frac{7}{2}, 23]$ and $K_1^1 = [2, 21]$ for
`completeThreePlant` with inner slack `scalarG12 15 20 100`. -/
noncomputable def completeThreeK1 : Fin 2 → Matrix (Fin 1) (AgentInnerIdx 1 1) ℝ :=
  fun l ↦ Matrix.of fun _ c ↦ match c with
    | Sum.inl _ => if l = 0 then (7 / 2 : ℝ) else 2
    | Sum.inr _ => if l = 0 then 23 else 21

private lemma sos_upperTri_six_pos {x zeta ztilde e r w : ℝ}
    (d1 d2 d3 d4 d5 d6 a12 a13 a14 a15 a16 a23 a24 a25 a26 a34 a35 a36 a45 a46 a56 : ℝ)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hd4 : 0 < d4) (hd5 : 0 < d5) (hd6 : 0 < d6)
    (hne : x ≠ 0 ∨ zeta ≠ 0 ∨ ztilde ≠ 0 ∨ e ≠ 0 ∨ r ≠ 0 ∨ w ≠ 0) :
    0 < d1 * (x + a12 * zeta + a13 * ztilde + a14 * e + a15 * r + a16 * w) ^ 2 +
      d2 * (zeta + a23 * ztilde + a24 * e + a25 * r + a26 * w) ^ 2 +
      d3 * (ztilde + a34 * e + a35 * r + a36 * w) ^ 2 +
      d4 * (e + a45 * r + a46 * w) ^ 2 +
      d5 * (r + a56 * w) ^ 2 +
      d6 * w ^ 2 := by
  let q1 := x + a12 * zeta + a13 * ztilde + a14 * e + a15 * r + a16 * w
  let q2 := zeta + a23 * ztilde + a24 * e + a25 * r + a26 * w
  let q3 := ztilde + a34 * e + a35 * r + a36 * w
  let q4 := e + a45 * r + a46 * w
  let q5 := r + a56 * w
  let q6 := w
  have hq : q1 ≠ 0 ∨ q2 ≠ 0 ∨ q3 ≠ 0 ∨ q4 ≠ 0 ∨ q5 ≠ 0 ∨ q6 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only [q1, q2, q3, q4, q5, q6] at h1 h2 h3 h4 h5 h6
    have hw0 : w = 0 := h6
    simp only [hw0, mul_zero, add_zero] at h5
    simp only [hw0, h5, mul_zero, add_zero] at h4
    simp only [hw0, h5, h4, mul_zero, add_zero] at h3
    simp only [hw0, h5, h4, h3, mul_zero, add_zero] at h2
    simp only [hw0, h5, h4, h3, h2, mul_zero, add_zero] at h1
    rcases hne with h | h | h | h | h | h <;> first
      | exact h h1 | exact h h2 | exact h h3 | exact h h4 | exact h h5 | exact h hw0
  have t1 : 0 ≤ d1 * q1 ^ 2 := mul_nonneg hd1.le (sq_nonneg _)
  have t2 : 0 ≤ d2 * q2 ^ 2 := mul_nonneg hd2.le (sq_nonneg _)
  have t3 : 0 ≤ d3 * q3 ^ 2 := mul_nonneg hd3.le (sq_nonneg _)
  have t4 : 0 ≤ d4 * q4 ^ 2 := mul_nonneg hd4.le (sq_nonneg _)
  have t5 : 0 ≤ d5 * q5 ^ 2 := mul_nonneg hd5.le (sq_nonneg _)
  have t6 : 0 ≤ d6 * q6 ^ 2 := mul_nonneg hd6.le (sq_nonneg _)
  change 0 < d1 * q1 ^ 2 + d2 * q2 ^ 2 + d3 * q3 ^ 2 +
    d4 * q4 ^ 2 + d5 * q5 ^ 2 + d6 * q6 ^ 2
  rcases hq with h | h | h | h | h | h
  · have := mul_pos hd1 (sq_pos_of_ne_zero h); linarith
  · have := mul_pos hd2 (sq_pos_of_ne_zero h); linarith
  · have := mul_pos hd3 (sq_pos_of_ne_zero h); linarith
  · have := mul_pos hd4 (sq_pos_of_ne_zero h); linarith
  · have := mul_pos hd5 (sq_pos_of_ne_zero h); linarith
  · have := mul_pos hd6 (sq_pos_of_ne_zero h); linarith

private lemma completeThree_sos_pos {x zeta ztilde e r w : ℝ}
    (hne : x ≠ 0 ∨ zeta ≠ 0 ∨ ztilde ≠ 0 ∨ e ≠ 0 ∨ r ≠ 0 ∨ w ≠ 0) :
    let p0 := 5 * x + 25 * zeta + (1 / 10 : ℝ) * w
    let p1 := (20 * x + 100 * zeta) + 3 * r - 3 * (1 / 3 : ℝ) * (15 * x + 20 * zeta) - 3 * e
    let p2 := -(1 / 20 : ℝ) * (1 / 10 : ℝ) * ztilde + (3 / 100 : ℝ) * r -
      (3 / 100 : ℝ) * (1 / 3 : ℝ) * (15 * x + 20 * zeta)
    (15 * 100 - (20 : ℝ) ^ 2)⁻¹ * (100 * p0 ^ 2 - 2 * 20 * p0 * p1 + 15 * p1 ^ 2) +
      (1 / 20 : ℝ)⁻¹ * p2 ^ 2 +
      (1 / 100 : ℝ) * (3 * r - 3 * (1 / 3 : ℝ) * (15 * x + 20 * zeta) - 3 * e) ^ 2 +
      (3 * (1 / 20 : ℝ) * ztilde) ^ 2 <
      15 * x ^ 2 + 2 * 20 * x * zeta + 100 * zeta ^ 2 + (1 / 20 : ℝ) * ztilde ^ 2 +
        e ^ 2 + (10 : ℝ) ^ 2 * (r ^ 2 + w ^ 2) := by
  dsimp only
  have hpos := sos_upperTri_six_pos (x := x) (zeta := zeta) (ztilde := ztilde) (e := e)
    (r := r) (w := w) (2331 / 220) (37235 / 2331) (1461 / 54160) (69277 / 121750)
    (34369799 / 346385) (515540804609 / 5155469850)
    (2008 / 2331) (-(11 / 7770)) (-(38 / 777)) (223 / 3885) (-(8 / 2331))
    (-(3 / 6770)) (372 / 3385) (-(363 / 3385)) (-(107 / 33850))
    (4 / 2435) (56 / 487) (-(4 / 1461)) (52440 / 69277) (-(205 / 69277)) (5906 / 171848995)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hne
  have hid : (15 * x ^ 2 + 2 * 20 * x * zeta + 100 * zeta ^ 2 + (1 / 20 : ℝ) * ztilde ^ 2 +
        e ^ 2 + (10 : ℝ) ^ 2 * (r ^ 2 + w ^ 2)) -
      ((15 * 100 - (20 : ℝ) ^ 2)⁻¹ *
          (100 * (5 * x + 25 * zeta + (1 / 10 : ℝ) * w) ^ 2 -
            2 * 20 * (5 * x + 25 * zeta + (1 / 10 : ℝ) * w) *
              ((20 * x + 100 * zeta) + 3 * r - 3 * (1 / 3 : ℝ) * (15 * x + 20 * zeta) - 3 * e) +
            15 * ((20 * x + 100 * zeta) + 3 * r -
              3 * (1 / 3 : ℝ) * (15 * x + 20 * zeta) - 3 * e) ^ 2) +
        (1 / 20 : ℝ)⁻¹ * (-(1 / 20 : ℝ) * (1 / 10 : ℝ) * ztilde + (3 / 100 : ℝ) * r -
          (3 / 100 : ℝ) * (1 / 3 : ℝ) * (15 * x + 20 * zeta)) ^ 2 +
        (1 / 100 : ℝ) * (3 * r - 3 * (1 / 3 : ℝ) * (15 * x + 20 * zeta) - 3 * e) ^ 2 +
        (3 * (1 / 20 : ℝ) * ztilde) ^ 2) =
      (2331 / 220 : ℝ) * (x + (2008 / 2331 : ℝ) * zeta + -(11 / 7770 : ℝ) * ztilde +
          -(38 / 777 : ℝ) * e + (223 / 3885 : ℝ) * r + -(8 / 2331 : ℝ) * w) ^ 2 +
        (37235 / 2331 : ℝ) * (zeta + -(3 / 6770 : ℝ) * ztilde + (372 / 3385 : ℝ) * e +
          -(363 / 3385 : ℝ) * r + -(107 / 33850 : ℝ) * w) ^ 2 +
        (1461 / 54160 : ℝ) * (ztilde + (4 / 2435 : ℝ) * e + (56 / 487 : ℝ) * r +
          -(4 / 1461 : ℝ) * w) ^ 2 +
        (69277 / 121750 : ℝ) * (e + (52440 / 69277 : ℝ) * r + -(205 / 69277 : ℝ) * w) ^ 2 +
        (34369799 / 346385 : ℝ) * (r + (5906 / 171848995 : ℝ) * w) ^ 2 +
        (515540804609 / 5155469850 : ℝ) * w ^ 2 := by
    ring
  linarith

private lemma completeThree_lmi_at_three (l : Fin 2) :
    let S := slackG (scalarG12 15 20 100) ((1 / 20 : ℝ) • 1)
    (synthesisLMIMatrix completeThreePlant (Pi.single l 1) (1 / 10) (3 / 100) 3
        S S (liftGainK (completeThreeK1 l)) (10 ^ 2) (1 / 100 : ℝ)⁻¹).PosDef ∧
      S.PosDef := by
  refine synthesisLMIMatrix_scalar_posDef completeThreePlant (Pi.single l 1) (1 / 10) (3 / 100) 3
    (completeThreeK1 l) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro x zeta ztilde e r w hne
  have hevA : completeThreePlant.evalA (Pi.single l 1) 0 0 =
      if l = 0 then (1 / 10 : ℝ) else (1 / 5 : ℝ) := by
    rw [PolytopicLPVAgent.evalA_single]; rfl
  have hevBw : completeThreePlant.evalBw (Pi.single l 1) 0 0 = (1 / 10 : ℝ) := by
    rw [PolytopicLPVAgent.evalBw_single]; rfl
  have hevBu : completeThreePlant.evalBu (Pi.single l 1) 0 0 = 1 := by
    rw [PolytopicLPVAgent.evalBu_single]; rfl
  have hevCy : completeThreePlant.evalCy (Pi.single l 1) 0 0 = (1 / 3 : ℝ) := by
    rw [PolytopicLPVAgent.evalCy_single]; rfl
  have hkx : completeThreeK1 l 0 (Sum.inl 0) = if l = 0 then (7 / 2 : ℝ) else 2 := rfl
  have hkz : completeThreeK1 l 0 (Sum.inr 0) = if l = 0 then 23 else 21 := rfl
  dsimp only
  rw [hevA, hevBw, hevBu, hevCy, hkx, hkz]
  have hp0_eq : (if l = 0 then (1 / 10 : ℝ) else (1 / 5 : ℝ)) * (15 * x + 20 * zeta) +
      1 * ((if l = 0 then (7 / 2 : ℝ) else 2) * x + (if l = 0 then 23 else 21) * zeta) +
      (1 / 10 : ℝ) * w = 5 * x + 25 * zeta + (1 / 10 : ℝ) * w := by
    fin_cases l <;> simp <;> ring
  rw [hp0_eq]
  exact completeThree_sos_pos hne

/-- Concrete intended-domain `SynthesisLMICertificate` for `completeThreePlant` on the 3-agent
complete graph $K_3$ ($\lambda_2(\mathcal{L}) = \lambda_3(\mathcal{L}) = 3$, $\sigma = 1/100$,
$\gamma = 10$). -/
noncomputable def completeThreeSynthesisCert :
    SynthesisLMICertificate completeThreePlant (1 / 10) (3 / 100) (1 / 100) 10
      (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity
      (⊤ : SimpleGraph (Fin 3)).maxLapEigenvalue where
  Bu0 := Matrix.of fun _ _ ↦ 1
  Bu_const := fun _ ↦ rfl
  S := slackG (scalarG12 15 20 100) ((1 / 20 : ℝ) • 1)
  S_posDef := (completeThree_lmi_at_three 0).2
  G1 := fun _ ↦ scalarG12 15 20 100
  G2 := fun _ ↦ (1 / 20 : ℝ) • 1
  K1 := completeThreeK1
  lmi_min := fun l ↦ by
    rw [completeThree_algebraicConnectivity_eq_three]
    exact (completeThree_lmi_at_three l).1
  lmi_max := fun l ↦ by
    rw [completeThree_maxLapEigenvalue_eq_three]
    exact (completeThree_lmi_at_three l).1

private lemma completeThree_agreement_stein (l : Fin 2) :
    let A0 := completeThreePlant.A l +
      completeThreeSynthesisCert.Bu0 * completeThreeSynthesisCert.controller.Fx l
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) - A0ᵀ * 1 * A0).PosDef := by
  intro A0
  have hG1 : completeThreeSynthesisCert.G1 l = scalarG12 15 20 100 := rfl
  have hK1 : completeThreeSynthesisCert.K1 = completeThreeK1 := rfl
  have hFx : completeThreeSynthesisCert.controller.Fx l 0 0 =
      if l = 0 then -(1 / 10 : ℝ) else -(1 / 5 : ℝ) := by
    rw [SynthesisLMICertificate.controller_def, hK1,
      controllerOfLMI_scalarG12_fx hG1 (by norm_num)]
    have hkx : completeThreeK1 l 0 (Sum.inl 0) = if l = 0 then (7 / 2 : ℝ) else 2 := rfl
    have hkz : completeThreeK1 l 0 (Sum.inr 0) = if l = 0 then 23 else 21 := rfl
    rw [hkx, hkz]
    fin_cases l <;> norm_num
  have hA0 : A0 = 0 := by
    ext i j
    fin_cases i; fin_cases j
    change completeThreePlant.A l 0 0 +
      (completeThreeSynthesisCert.Bu0 * completeThreeSynthesisCert.controller.Fx l) 0 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, hFx]
    dsimp only [completeThreePlant, completeThreeSynthesisCert]
    fin_cases l <;> simp
  rw [hA0, Matrix.transpose_zero, zero_mul, zero_mul, sub_zero]
  exact Matrix.PosDef.one

/-- **Joint intended-domain satisfiability witness**: on the connected 3-agent graph $K_3$ with
2-vertex polytopic LPV agent `completeThreePlant`, distinct vertex matrices $A^0 \neq A^1$,
non-constant homogeneous time-varying scheduling $\alpha_k$, and ZOH event-triggered estimation
(`ClosedLoopTrajectory.ofZOH`), all hypotheses of `l2_gain_bound_of_synthesisLMI`,
`disagreement_exp_stability_of_synthesisLMI`, and `full_state_exp_stability_of_synthesisLMI` hold
simultaneously. -/
theorem completeThree_joint_witness :
    let G := (⊤ : SimpleGraph (Fin 3))
    let cert := completeThreeSynthesisCert
    let alpha : ℕ → Fin 3 → Fin 2 → ℝ := fun k _ l ↦
      if k % 2 = 0 then (if l = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ))
      else (if l = 0 then (2 / 3 : ℝ) else (1 / 3 : ℝ))
    have halpha : ∀ k v, IsSimplexCoord (alpha k v) := fun k _ ↦ by
      refine ⟨fun l ↦ ?_, ?_⟩
      · fin_cases l <;> by_cases hk : k % 2 = 0 <;> simp [alpha, hk] <;> norm_num
      · by_cases hk : k % 2 = 0 <;> simp [alpha, Fin.sum_univ_two, hk] <;> norm_num
    let rL2 : ℕ → Fin 3 → Fin 1 → ℝ := fun k v _ ↦ if k = 0 ∧ v = 0 then 1 else 0
    let wL2 : ℕ → Fin 3 → Fin 1 → ℝ := fun _ _ _ ↦ 0
    let trajL2 := ClosedLoopTrajectory.ofZOH G (1 / 100) completeThreePlant cert.controller
      (1 / 10) (3 / 100) alpha halpha 0 0 0 ⟨0⟩ rL2 wL2
    let xInit : Fin 3 → Fin 1 → ℝ := fun v _ ↦ if v = 0 then 1 else if v = 1 then -1 else 0
    let trajStab := ClosedLoopTrajectory.ofZOH G (1 / 100) completeThreePlant cert.controller
      (1 / 10) (3 / 100) alpha halpha xInit 0 0 ⟨0⟩ 0 0
    G.Connected ∧
      (completeThreePlant.A 0 ≠ completeThreePlant.A 1) ∧
      (alpha 0 0 ≠ alpha 1 0) ∧
      (IsL2Signal (fun k ↦ Function.uncurry (trajL2.z k)) ∧
        signalL2Norm (fun k ↦ Function.uncurry (trajL2.z k)) ≤
          10 * signalL2Norm (fun k ↦ packExog (trajL2.r k) (trajL2.w k))) ∧
      (∃ C ρ : ℝ, 0 < C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k : ℕ,
        agentVecNormSq (trajStab.x k) + agentVecNormSq (trajStab.zeta k) +
            agentVecNormSq (trajStab.ztilde k) ≤
          C * ρ ^ k *
            (agentVecNormSq (trajStab.x 0) + agentVecNormSq (trajStab.zeta 0) +
              agentVecNormSq (trajStab.ztilde 0))) := by
  intro G cert alpha halpha rL2 wL2 trajL2 xInit trajStab
  have hG : G.Connected := SimpleGraph.connected_top
  have hhom : IsHomogeneousScheduling alpha := (isHomogeneousScheduling_def _).mpr fun _ _ _ ↦ rfl
  have hA_ne : completeThreePlant.A 0 ≠ completeThreePlant.A 1 := by
    intro h
    have h00 := congr_fun₂ h 0 0
    simp [completeThreePlant] at h00
  have hα_ne : alpha 0 0 ≠ alpha 1 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [alpha] at h0
    norm_num at h0
  have hf_l2 : IsL2Signal (fun k ↦ packExog (trajL2.r k) (trajL2.w k)) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Finset.notMem_singleton.mp hk
    have hr_eq : trajL2.r = rL2 :=
      ClosedLoopTrajectory.ofZOH_r G (1 / 100) completeThreePlant cert.controller (1 / 10)
        (3 / 100) alpha halpha 0 0 0 ⟨0⟩ rL2 wL2
    have hw_eq : trajL2.w = wL2 :=
      ClosedLoopTrajectory.ofZOH_w G (1 / 100) completeThreePlant cert.controller (1 / 10)
        (3 / 100) alpha halpha 0 0 0 ⟨0⟩ rL2 wL2
    have hp0 : packExog (trajL2.r k) (trajL2.w k) = 0 := by
      rw [packExog_def, hr_eq, hw_eq]
      ext idx
      rcases idx with ⟨v, c⟩ | ⟨v, c⟩ <;> simp [rL2, wL2, hk0]
    change vecNormSq (packExog (trajL2.r k) (trajL2.w k)) = 0
    rw [hp0, (vecNormSq_eq_zero_iff _).mpr rfl]
  have hl2 := l2_gain_bound_of_synthesisLMI (by norm_num) (by norm_num) cert trajL2 hhom
    (fun k ↦ ((ClosedLoopTrajectory.eventTriggerStep_def _ _ _).mp
      (ClosedLoopTrajectory.ofZOH_satisfiesEventTrigger G (by norm_num)
        completeThreePlant cert.controller (1 / 10) (3 / 100) alpha halpha 0 0 0 ⟨0⟩ rL2 wL2 k)).1)
    rfl rfl rfl hf_l2
  have hzeta0_agree : SimpleGraph.agreeModalCoord (trajStab.zeta 0) = 0 := by
    have hz0 : trajStab.zeta 0 = 0 :=
      ClosedLoopTrajectory.ofZOH_zeta_zero G (1 / 100) completeThreePlant cert.controller (1 / 10)
        (3 / 100) alpha halpha xInit 0 0 ⟨0⟩ 0 0
    rw [hz0]
    ext j
    simp [SimpleGraph.agreeModalCoord_apply]
  have hstab := full_state_exp_stability_of_synthesisLMI (by norm_num) cert
    Matrix.PosDef.one completeThree_agreement_stein trajStab (fun _ _ _ _ ↦ rfl)
    (fun k ↦ ((ClosedLoopTrajectory.eventTriggerStep_def _ _ _).mp
      (ClosedLoopTrajectory.ofZOH_satisfiesEventTrigger G (by norm_num)
        completeThreePlant cert.controller (1 / 10) (3 / 100)
        alpha halpha xInit 0 0 ⟨0⟩ 0 0 k)).1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hzeta0_agree
  exact ⟨hG, hA_ne, hα_ne, hl2, hstab⟩

/-! ### 2. Genuine-Carrier Source Discrepancy Counterexamples -/

private lemma isHomogeneous_of_eq_const {V : Type*} {s : ℕ}
    {alpha : ℕ → V → Fin s → ℝ} {alpha' : ℕ → V → Fin s → ℝ}
    (heq : alpha' = alpha) (hconst : ∀ k u v, alpha k u = alpha k v) :
    IsHomogeneousScheduling alpha' := by
  rw [isHomogeneousScheduling_def, heq]
  exact hconst

private lemma ofZOH_satisfiesEventTrigger_all {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (ctrl : GainScheduledController nx nu ny s)
    (αz βz : ℝ) (alpha : ℕ → V → Fin s → ℝ) (alpha_simplex : ∀ k v, IsSimplexCoord (alpha k v))
    (x0 : V → Fin nx → ℝ) (zeta0 ztilde0 : V → Fin ny → ℝ) (s₀ : ZOHState V ny)
    (r : ℕ → V → Fin ny → ℝ) (w : ℕ → V → Fin nw → ℝ) :
    let traj := ClosedLoopTrajectory.ofZOH G σ plant ctrl αz βz alpha alpha_simplex
      x0 zeta0 ztilde0 s₀ r w
    ∀ k, SatisfiesEventTrigger G σ (traj.r k) (traj.y k) (traj.yhat k) :=
  fun k ↦ ((ClosedLoopTrajectory.eventTriggerStep_def _ _ _).mp
    (ClosedLoopTrajectory.ofZOH_satisfiesEventTrigger G hσ plant ctrl αz βz
      alpha alpha_simplex x0 zeta0 ztilde0 s₀ r w k)).1

/-- **Erratum 1 Counterexample (Section III-C.3, eq. 17, `e:CLE`)**: on $K_3$ with
`completeThreePlant` and exact state estimate $\hat{x}_k = x_k = (3, 3, 3)$, the literal third block
row $\mathcal{L}_{(n_y)} \check{C}_y(\hat{\theta}_k) \hat{x}_k$ of eq. (17)
(`cleLiteralMatrixStep`) evaluates to $(0, 0, 0)$, which differs from the true agent output
$y_k = \check{C}_y x_k = (1, 1, 1)$ (recovered by `clePredictorStep`). -/
theorem cle_literal_thirdRow_ne_trueOutput :
    let G := (⊤ : SimpleGraph (Fin 3))
    let αhat : Fin 3 → Fin 2 → ℝ := fun _ ↦ Pi.single 0 1
    let x : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 3
    let yTrue : Fin 3 → Fin 1 → ℝ := fun v ↦ completeThreePlant.evalCy (αhat v) *ᵥ x v
    (∀ v, IsSimplexCoord (αhat v)) ∧
      (clePredictorStep G completeThreePlant completeThreeSynthesisCert.controller
        αhat x 0 0).2.2 = yTrue ∧
      (cleLiteralMatrixStep G completeThreePlant completeThreeSynthesisCert.controller
        αhat x 0 0).2.2 ≠ yTrue := by
  intro G αhat x yTrue
  have hα : ∀ v, IsSimplexCoord (αhat v) := fun _ ↦
    ⟨fun l ↦ by fin_cases l <;> simp [αhat], by simp [αhat]⟩
  have hyTrue0 : yTrue 0 0 = 1 := by
    simp [yTrue, αhat, PolytopicLPVAgent.evalCy_single, completeThreePlant, Matrix.mulVec,
      dotProduct, x]
  have hrep : (clePredictorStep G completeThreePlant completeThreeSynthesisCert.controller
      αhat x 0 0).2.2 = yTrue := by
    ext v c
    exact congr_fun (clePredictorStep_yhat_apply G completeThreePlant
      completeThreeSynthesisCert.controller αhat x 0 0 v) c
  have hlit0 : (cleLiteralMatrixStep G completeThreePlant completeThreeSynthesisCert.controller
      αhat x 0 0).2.2 0 0 = 0 := by
    have hrow := (cleLiteralMatrixStep_secondRow_eq G completeThreePlant
      completeThreeSynthesisCert.controller αhat x 0 0).2
    have hval := congr_fun (congr_fun hrow 0) 0
    rw [hval, Function.curry_apply, ← Matrix.mulVec_mulVec]
    have hstacked : stackedCy completeThreePlant αhat *ᵥ Function.uncurry x =
        Function.uncurry (fun u ↦ completeThreePlant.evalCy (αhat u) *ᵥ x u) := by
      ext ⟨u, j⟩
      rw [Function.uncurry_apply_pair, stackedCy_def, blockDiagAgent_mulVec_uncurry]
    rw [hstacked, kronEye_mulVec_uncurry]
    have hlap := SimpleGraph.lapMatrix_completeGraph_eq (V := Fin 3)
    have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
    rw [hlap, hcard]
    have hy : ∀ u : Fin 3, (completeThreePlant.evalCy (αhat u) *ᵥ x u) 0 = 1 := fun u ↦ by
      simp [αhat, completeThreePlant, Matrix.mulVec, dotProduct, x]
    simp [Fin.sum_univ_three, hy]
  refine ⟨hα, hrep, fun h_eq ↦ ?_⟩
  have h1 := congr_fun (congr_fun h_eq 0) 0
  linarith [hlit0, hyTrue0]

/-- **Erratum 2 Counterexample (Section IV, Theorem 1 — Agreement Integrator Conservation)**: on
$K_3$ with `completeThreePlant` and `completeThreeSynthesisCert`, consider the ZOH closed-loop
trajectory with homogeneous scheduling, $r \equiv 0$, $w \equiv 0$, $x_0 = 0$, $\tilde{z}_0 = 0$,
and uniform nonzero integrator initialization $\zeta_0 = (1, 1, 1)$. All hypotheses of Theorem 1
hold (including `SatisfiesEventTrigger` at every step), yet `agentVecNormSq (traj.zeta k) = 3` for
every $k \ge 0$, so the full state norm squared does not converge to $0$. -/
theorem agreement_integrator_not_tendsto_zero_of_synthesisLMI :
    let G := (⊤ : SimpleGraph (Fin 3))
    let cert := completeThreeSynthesisCert
    let alpha : ℕ → Fin 3 → Fin 2 → ℝ := fun _ _ ↦ Pi.single 0 1
    have halpha : ∀ k v, IsSimplexCoord (alpha k v) := fun _ _ ↦
      ⟨fun l ↦ by fin_cases l <;> simp [alpha], by simp [alpha]⟩
    let zetaInit : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
    let traj := ClosedLoopTrajectory.ofZOH G (1 / 100) completeThreePlant cert.controller
      (1 / 10) (3 / 100) alpha halpha 0 zetaInit 0 ⟨0⟩ 0 0
    G.Connected ∧
      IsHomogeneousScheduling traj.alpha ∧
      (∀ k, SatisfiesEventTrigger G (1 / 100) (traj.r k) (traj.y k) (traj.yhat k)) ∧
      (∀ k, traj.r k = 0 ∧ traj.w k = 0) ∧
      (∀ k, 3 ≤ agentVecNormSq (traj.x k) + agentVecNormSq (traj.zeta k) +
        agentVecNormSq (traj.ztilde k)) ∧
      ¬ Filter.Tendsto
        (fun k ↦ agentVecNormSq (traj.x k) + agentVecNormSq (traj.zeta k) +
          agentVecNormSq (traj.ztilde k))
        Filter.atTop (nhds 0) := by
  intro G cert alpha halpha zetaInit traj
  have hG : G.Connected := SimpleGraph.connected_top
  have halpha_eq : traj.alpha = alpha :=
    ClosedLoopTrajectory.ofZOH_alpha G (1 / 100) completeThreePlant cert.controller (1 / 10)
      (3 / 100) alpha halpha 0 zetaInit 0 ⟨0⟩ 0 0
  have hhom : IsHomogeneousScheduling traj.alpha :=
    isHomogeneous_of_eq_const halpha_eq fun _ _ _ ↦ rfl
  have het : ∀ k, SatisfiesEventTrigger G (1 / 100) (traj.r k) (traj.y k) (traj.yhat k) :=
    ofZOH_satisfiesEventTrigger_all G (by norm_num) completeThreePlant cert.controller
      (1 / 10) (3 / 100) alpha halpha 0 zetaInit 0 ⟨0⟩ 0 0
  have hzeta_agree0 : vecNormSq (SimpleGraph.agreeModalCoord (traj.zeta 0)) = 3 := by
    have h0 : traj.zeta 0 = zetaInit :=
      ClosedLoopTrajectory.ofZOH_zeta_zero G (1 / 100) completeThreePlant cert.controller (1 / 10)
        (3 / 100) alpha halpha 0 zetaInit 0 ⟨0⟩ 0 0
    rw [h0, vecNormSq_eq_sum_sq, Fin.sum_univ_one]
    simp only [SimpleGraph.agreeModalCoord_apply, zetaInit, Fin.sum_univ_three,
      Fintype.card_fin]
    norm_num
  have hlow : ∀ k : ℕ, 3 ≤ agentVecNormSq (traj.x k) + agentVecNormSq (traj.zeta k) +
      agentVecNormSq (traj.ztilde k) := by
    intro k
    have hparse := G.sum_sq_eq_agree_add_sum_disagree (traj.zeta k)
    have hdis_nn : 0 ≤ ∑ i : Fin (SimpleGraph.laplacianDisagreeDim (Fin 3)),
        ∑ j : Fin 1, G.disagreeModalCoord i (traj.zeta k) j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hzeta_k : 3 ≤ agentVecNormSq (traj.zeta k) := by
      rw [agentVecNormSq_eq_sum_sq, hparse, agreeModalCoord_zeta_eq_init traj k,
        ← vecNormSq_eq_sum_sq, hzeta_agree0]
      linarith
    linarith [agentVecNormSq_nonneg (traj.x k), agentVecNormSq_nonneg (traj.ztilde k)]
  refine ⟨hG, hhom, het, fun _ ↦ ⟨rfl, rfl⟩, hlow, fun htend ↦ ?_⟩
  have hle0 : (3 : ℝ) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hlow)
  norm_num at hle0

/-- Two-vertex ($s = 2$) polytopic LPV agent with unstable open-loop state matrix $A^0 = A^1 = 3/2$
and **vertex-dependent** control input matrices $B_u^0 = 1$, $B_u^1 = -1$. -/
noncomputable def vertexDependentBuPlant : PolytopicLPVAgent 1 1 1 1 1 2 where
  vertices := fun l _ ↦ if l = 0 then 0 else 1
  A := fun _ ↦ Matrix.of fun _ _ ↦ (3 / 2 : ℝ)
  Bw := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 10 : ℝ)
  Bu := fun l ↦ Matrix.of fun _ _ ↦ if l = 0 then 1 else -1
  Cy := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 3 : ℝ)

/-- Vertex lifted controller gains $K_1^0 = [-\frac{35}{2}, -5]$ and $K_1^1 = [\frac{35}{2}, 5]$
for `vertexDependentBuPlant`. -/
noncomputable def vertexDependentBuK1 : Fin 2 → Matrix (Fin 1) (AgentInnerIdx 1 1) ℝ :=
  fun l ↦ Matrix.of fun _ c ↦ match c with
    | Sum.inl _ => if l = 0 then -(35 / 2 : ℝ) else (35 / 2 : ℝ)
    | Sum.inr _ => if l = 0 then -5 else 5

/-- For `vertexDependentBuPlant`, the synthesis LMI (eq. 19, `e:M4i1`) holds strictly at **both**
polytope vertices $l \in \{0, 1\}$ and both extreme nonzero Laplacian eigenvalues
$\lambda_2(\mathcal{L}) = \lambda_3(\mathcal{L}) = 3$ of $K_3$ with common $S > 0$ and slack
$G^l = S$. -/
theorem vertexDependentBu_vertex_lmi_posDef (l : Fin 2) :
    let S := slackG (scalarG12 15 20 100) ((1 / 20 : ℝ) • 1)
    S.PosDef ∧
      (synthesisLMIMatrix vertexDependentBuPlant (Pi.single l 1) (1 / 10) (3 / 100)
        (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity
        S S (liftGainK (vertexDependentBuK1 l)) (10 ^ 2) (1 / 100 : ℝ)⁻¹).PosDef ∧
      (synthesisLMIMatrix vertexDependentBuPlant (Pi.single l 1) (1 / 10) (3 / 100)
        (⊤ : SimpleGraph (Fin 3)).maxLapEigenvalue
        S S (liftGainK (vertexDependentBuK1 l)) (10 ^ 2) (1 / 100 : ℝ)⁻¹).PosDef := by
  have hlmi : let S := slackG (scalarG12 15 20 100) ((1 / 20 : ℝ) • 1)
      (synthesisLMIMatrix vertexDependentBuPlant (Pi.single l 1) (1 / 10) (3 / 100) 3
          S S (liftGainK (vertexDependentBuK1 l)) (10 ^ 2) (1 / 100 : ℝ)⁻¹).PosDef ∧
        S.PosDef := by
    refine synthesisLMIMatrix_scalar_posDef vertexDependentBuPlant (Pi.single l 1) (1 / 10)
      (3 / 100) 3 (vertexDependentBuK1 l) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_
    intro x zeta ztilde e r w hne
    have hevA : vertexDependentBuPlant.evalA (Pi.single l 1) 0 0 = (3 / 2 : ℝ) := by
      rw [PolytopicLPVAgent.evalA_single]; rfl
    have hevBw : vertexDependentBuPlant.evalBw (Pi.single l 1) 0 0 = (1 / 10 : ℝ) := by
      rw [PolytopicLPVAgent.evalBw_single]; rfl
    have hevBu : vertexDependentBuPlant.evalBu (Pi.single l 1) 0 0 =
        if l = 0 then 1 else -1 := by
      rw [PolytopicLPVAgent.evalBu_single]; rfl
    have hevCy : vertexDependentBuPlant.evalCy (Pi.single l 1) 0 0 = (1 / 3 : ℝ) := by
      rw [PolytopicLPVAgent.evalCy_single]; rfl
    have hkx : vertexDependentBuK1 l 0 (Sum.inl 0) =
        if l = 0 then -(35 / 2 : ℝ) else (35 / 2 : ℝ) := rfl
    have hkz : vertexDependentBuK1 l 0 (Sum.inr 0) = if l = 0 then -5 else 5 := rfl
    dsimp only
    rw [hevA, hevBw, hevBu, hevCy, hkx, hkz]
    have hp0_eq : (3 / 2 : ℝ) * (15 * x + 20 * zeta) +
        (if l = 0 then (1 : ℝ) else -1) *
          ((if l = 0 then -(35 / 2 : ℝ) else (35 / 2 : ℝ)) * x +
            (if l = 0 then -5 else 5) * zeta) +
        (1 / 10 : ℝ) * w = 5 * x + 25 * zeta + (1 / 10 : ℝ) * w := by
      fin_cases l <;> simp <;> ring
    rw [hp0_eq]
    exact completeThree_sos_pos hne
  rw [completeThree_algebraicConnectivity_eq_three, completeThree_maxLapEigenvalue_eq_three]
  exact ⟨hlmi.2, hlmi.1, hlmi.1⟩

/-- **Erratum 3 Counterexample (Section IV, Theorem 1 — Vertex-Dependent $B_u^l$ Cross-Term
Instability)**: although `vertexDependentBuPlant` satisfies the vertex synthesis LMI (eq. 19,
`e:M4i1`) at all polytope vertices and extreme Laplacian eigenvalues on $K_3$ with common $S > 0$
and slack $G^l = S$ (`vertexDependentBu_vertex_lmi_posDef`), at the interior scheduling midpoint
$\alpha_k \equiv (1/2, 1/2)$ we have $B_u(\alpha_k) = 0$, so the pure-disagreement trajectory from
$x_0 = (1, -1, 0)$ (with $\bar{x}_0 = 0$, $r \equiv 0$, $w \equiv 0$, and event-trigger threshold
$\sigma = 1/100 > 0$ satisfied at every step) obeys
`agentVecNormSq (SimpleGraph.disagreePart (traj.x k)) = 2 * (9 / 4) ^ k` and diverges to $+\infty$.
-/
theorem vertexDependentBu_midpoint_unstable :
    let G := (⊤ : SimpleGraph (Fin 3))
    let ctrl := controllerOfLMI (fun _ ↦ scalarG12 15 20 100) vertexDependentBuK1
    let alphaMid : ℕ → Fin 3 → Fin 2 → ℝ := fun _ _ _ ↦ (1 / 2 : ℝ)
    have halphaMid : ∀ k v, IsSimplexCoord (alphaMid k v) := fun _ _ ↦
      ⟨fun _ ↦ by norm_num, by simp [alphaMid]⟩
    let xInit : Fin 3 → Fin 1 → ℝ := fun v _ ↦ if v = 0 then 1 else if v = 1 then -1 else 0
    let traj := ClosedLoopTrajectory.ofZOH G (1 / 100) vertexDependentBuPlant ctrl
      (1 / 10) (3 / 100) alphaMid halphaMid xInit 0 0 ⟨0⟩ 0 0
    IsHomogeneousScheduling traj.alpha ∧
      (∀ k, SatisfiesEventTrigger G (1 / 100) (traj.r k) (traj.y k) (traj.yhat k)) ∧
      (∀ k, agentVecNormSq (SimpleGraph.disagreePart (traj.x k)) = 2 * (9 / 4 : ℝ) ^ k) ∧
      Filter.Tendsto (fun k ↦ agentVecNormSq (SimpleGraph.disagreePart (traj.x k)))
        Filter.atTop Filter.atTop := by
  intro G ctrl alphaMid halphaMid xInit traj
  have halpha_eq : traj.alpha = alphaMid :=
    ClosedLoopTrajectory.ofZOH_alpha G (1 / 100) vertexDependentBuPlant ctrl (1 / 10) (3 / 100)
      alphaMid halphaMid xInit 0 0 ⟨0⟩ 0 0
  have hhom : IsHomogeneousScheduling traj.alpha :=
    isHomogeneous_of_eq_const halpha_eq fun _ _ _ ↦ rfl
  have het : ∀ k, SatisfiesEventTrigger G (1 / 100) (traj.r k) (traj.y k) (traj.yhat k) :=
    ofZOH_satisfiesEventTrigger_all G (by norm_num) vertexDependentBuPlant ctrl
      (1 / 10) (3 / 100) alphaMid halphaMid xInit 0 0 ⟨0⟩ 0 0
  have hBu_mid : vertexDependentBuPlant.evalBu (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [PolytopicLPVAgent.evalBu_apply, vertexDependentBuPlant]
  have hA_mid : vertexDependentBuPlant.evalA (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) =
      Matrix.of fun _ _ ↦ (3 / 2 : ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp only [PolytopicLPVAgent.evalA_apply, vertexDependentBuPlant, Matrix.of_apply,
      Fin.sum_univ_two]
    norm_num
  have hx_formula : ∀ k v, traj.x k v 0 = (3 / 2 : ℝ) ^ k * xInit v 0 := by
    intro k
    induction k with
    | zero =>
      intro v
      have hx0 : traj.x 0 = xInit :=
        ClosedLoopTrajectory.ofZOH_x_zero G (1 / 100) vertexDependentBuPlant ctrl
          (1 / 10) (3 / 100) alphaMid halphaMid xInit 0 0 ⟨0⟩ 0 0
      simp [hx0]
    | succ k ih =>
      intro v
      have hst := congr_fun (traj.x_step k v) 0
      have halpha_kv : traj.alpha k v = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
        rw [halpha_eq]
      have hw_eq : traj.w k v = 0 := by
        have hw0 := ClosedLoopTrajectory.ofZOH_w G (1 / 100) vertexDependentBuPlant ctrl
          (1 / 10) (3 / 100) alphaMid halphaMid xInit 0 0 ⟨0⟩ 0 0
        rw [hw0]; rfl
      rw [halpha_kv, hBu_mid, hA_mid, hw_eq, Matrix.zero_mulVec, Matrix.mulVec_zero,
        add_zero, add_zero] at hst
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, ih v] at hst
      rw [hst, pow_succ', mul_assoc]
  have hx0 : xInit 0 0 = 1 := rfl
  have hx1 : xInit 1 0 = -1 := by simp [xInit]
  have hx2 : xInit 2 0 = 0 := by simp [xInit]
  have hx_agree0 : ∀ k, SimpleGraph.agreeAvg (traj.x k) 0 = 0 := by
    intro k
    simp only [SimpleGraph.agreeAvg_apply, Fin.sum_univ_three, hx_formula k, hx0, hx1, hx2]
    ring
  have hnorm_dis : ∀ k,
      agentVecNormSq (SimpleGraph.disagreePart (traj.x k)) = 2 * (9 / 4 : ℝ) ^ k := by
    intro k
    rw [agentVecNormSq_eq_sum_sq, Fin.sum_univ_three]
    simp only [Fin.sum_univ_one, SimpleGraph.disagreePart_apply, hx_agree0 k, sub_zero,
      hx_formula k, hx0, hx1, hx2]
    calc ((3 / 2 : ℝ) ^ k * 1) ^ 2 + ((3 / 2 : ℝ) ^ k * -1) ^ 2 + ((3 / 2 : ℝ) ^ k * 0) ^ 2
        = 2 * ((3 / 2 : ℝ) ^ 2) ^ k := by rw [← pow_mul]; ring
      _ = 2 * (9 / 4 : ℝ) ^ k := by norm_num
  have htend : Filter.Tendsto (fun k ↦ agentVecNormSq (SimpleGraph.disagreePart (traj.x k)))
      Filter.atTop Filter.atTop := by
    simp_rw [hnorm_dis]
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 9 / 4))
  exact ⟨hhom, het, hnorm_dis, htend⟩

/-- Open-loop marginally stable single-vertex ($s = 1$) polytopic LPV agent ($A = 0$, $B_w = 0$,
$B_u = 1$, $C_y = 1/3$) demonstrating that `SynthesisLMICertificate` over $[\lambda_2, \lambda_N]$
leaves the agreement plant mode unconstrained. -/
noncomputable def agreementUnstablePlant : PolytopicLPVAgent 1 1 1 1 1 1 where
  vertices := fun _ _ ↦ 0
  A := fun _ ↦ 0
  Bw := fun _ ↦ 0
  Bu := fun _ ↦ Matrix.of fun _ _ ↦ 1
  Cy := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 3 : ℝ)

/-- Inner feedback gain $K_1 = [-27/2, 27/2]$ for `agreementUnstablePlant` with inner slack
`scalarG12 48 39 48`, yielding $F_x = -3/2$ and $F_\zeta = 3/2$. -/
noncomputable def agreementUnstableK1 : Fin 1 → Matrix (Fin 1) (AgentInnerIdx 1 1) ℝ :=
  fun _ ↦ Matrix.of fun _ c ↦ match c with
    | Sum.inl _ => -(27 / 2 : ℝ)
    | Sum.inr _ => (27 / 2 : ℝ)

private lemma agreementUnstable_sos_pos {x zeta ztilde e r w : ℝ}
    (hne : x ≠ 0 ∨ zeta ≠ 0 ∨ ztilde ≠ 0 ∨ e ≠ 0 ∨ r ≠ 0 ∨ w ≠ 0) :
    let p0 := -(27 / 2 : ℝ) * x + (27 / 2 : ℝ) * zeta
    let p1 := (39 * x + 48 * zeta) + 3 * r - 3 * (1 / 3 : ℝ) * (48 * x + 39 * zeta) - 3 * e
    (48 * 48 - (39 : ℝ) ^ 2)⁻¹ * (48 * p0 ^ 2 - 2 * 39 * p0 * p1 + 48 * p1 ^ 2) +
      (1 / 20 : ℝ)⁻¹ * 0 ^ 2 +
      (1 / 100 : ℝ) * (3 * r - 3 * (1 / 3 : ℝ) * (48 * x + 39 * zeta) - 3 * e) ^ 2 +
      (3 * (1 / 20 : ℝ) * ztilde) ^ 2 <
      48 * x ^ 2 + 2 * 39 * x * zeta + 48 * zeta ^ 2 + (1 / 20 : ℝ) * ztilde ^ 2 +
        e ^ 2 + (10 : ℝ) ^ 2 * (r ^ 2 + w ^ 2) := by
  dsimp only
  have hpos := sos_upperTri_six_pos (x := x) (zeta := zeta) (ztilde := ztilde) (e := e)
    (r := r) (w := w) (15171 / 725) (783 / 1556) (11 / 400) (23 / 156) (2167 / 23) 100
    (452 / 389) 0 (-(521 / 10114)) (521 / 10114) 0 0 (-(5 / 9)) (5 / 9) 0 0 0 0
    (133 / 23) 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hne
  have hid : (48 * x ^ 2 + 2 * 39 * x * zeta + 48 * zeta ^ 2 + (1 / 20 : ℝ) * ztilde ^ 2 +
        e ^ 2 + (10 : ℝ) ^ 2 * (r ^ 2 + w ^ 2)) -
      ((48 * 48 - (39 : ℝ) ^ 2)⁻¹ *
          (48 * (-(27 / 2 : ℝ) * x + (27 / 2 : ℝ) * zeta) ^ 2 -
            2 * 39 * (-(27 / 2 : ℝ) * x + (27 / 2 : ℝ) * zeta) *
              ((39 * x + 48 * zeta) + 3 * r - 3 * (1 / 3 : ℝ) * (48 * x + 39 * zeta) - 3 * e) +
            48 * ((39 * x + 48 * zeta) + 3 * r -
              3 * (1 / 3 : ℝ) * (48 * x + 39 * zeta) - 3 * e) ^ 2) +
        (1 / 20 : ℝ)⁻¹ * 0 ^ 2 +
        (1 / 100 : ℝ) * (3 * r - 3 * (1 / 3 : ℝ) * (48 * x + 39 * zeta) - 3 * e) ^ 2 +
        (3 * (1 / 20 : ℝ) * ztilde) ^ 2) =
      (15171 / 725 : ℝ) * (x + (452 / 389 : ℝ) * zeta + 0 * ztilde +
          -(521 / 10114 : ℝ) * e + (521 / 10114 : ℝ) * r + 0 * w) ^ 2 +
        (783 / 1556 : ℝ) * (zeta + 0 * ztilde + -(5 / 9 : ℝ) * e + (5 / 9 : ℝ) * r + 0 * w) ^ 2 +
        (11 / 400 : ℝ) * (ztilde + 0 * e + 0 * r + 0 * w) ^ 2 +
        (23 / 156 : ℝ) * (e + (133 / 23 : ℝ) * r + 0 * w) ^ 2 +
        (2167 / 23 : ℝ) * (r + 0 * w) ^ 2 + 100 * w ^ 2 := by
    ring
  linarith

private lemma agreementUnstable_lmi_at_three :
    let S := slackG (scalarG12 48 39 48) ((1 / 20 : ℝ) • 1)
    (synthesisLMIMatrix agreementUnstablePlant (Pi.single 0 1) 0 0 3
        S S (liftGainK (agreementUnstableK1 0)) (10 ^ 2) (1 / 100 : ℝ)⁻¹).PosDef ∧
      S.PosDef := by
  refine synthesisLMIMatrix_scalar_posDef agreementUnstablePlant (Pi.single 0 1) 0 0 3
    (agreementUnstableK1 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro x zeta ztilde e r w hne
  have hevA : agreementUnstablePlant.evalA (Pi.single 0 1) 0 0 = 0 := by
    rw [PolytopicLPVAgent.evalA_single]; rfl
  have hevBw : agreementUnstablePlant.evalBw (Pi.single 0 1) 0 0 = 0 := by
    rw [PolytopicLPVAgent.evalBw_single]; rfl
  have hevBu : agreementUnstablePlant.evalBu (Pi.single 0 1) 0 0 = 1 := by
    rw [PolytopicLPVAgent.evalBu_single]; rfl
  have hevCy : agreementUnstablePlant.evalCy (Pi.single 0 1) 0 0 = (1 / 3 : ℝ) := by
    rw [PolytopicLPVAgent.evalCy_single]; rfl
  have hkx : agreementUnstableK1 0 0 (Sum.inl 0) = -(27 / 2 : ℝ) := rfl
  have hkz : agreementUnstableK1 0 0 (Sum.inr 0) = (27 / 2 : ℝ) := rfl
  dsimp only
  rw [hevA, hevBw, hevBu, hevCy, hkx, hkz]
  have hp0_eq : 0 * (48 * x + 39 * zeta) +
      1 * (-(27 / 2 : ℝ) * x + (27 / 2 : ℝ) * zeta) + 0 * w =
      -(27 / 2 : ℝ) * x + (27 / 2 : ℝ) * zeta := by ring
  have hp2_eq : -(1 / 20 : ℝ) * 0 * ztilde + 0 * r - 0 * (1 / 3 : ℝ) * (48 * x + 39 * zeta) = 0 :=
    by ring
  rw [hp0_eq, hp2_eq]
  exact agreementUnstable_sos_pos hne

/-- Concrete `SynthesisLMICertificate` for `agreementUnstablePlant` on $K_3$ ($\sigma = 1/100$,
$\gamma = 10$, $|\alpha_z| = 0 < 1$, $\sigma \lambda_{\max}^2 = 9/100 < 1$, common $B_u$). -/
noncomputable def agreementUnstableCert :
    SynthesisLMICertificate agreementUnstablePlant 0 0 (1 / 100) 10
      (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity
      (⊤ : SimpleGraph (Fin 3)).maxLapEigenvalue where
  Bu0 := Matrix.of fun _ _ ↦ 1
  Bu_const := fun _ ↦ rfl
  S := slackG (scalarG12 48 39 48) ((1 / 20 : ℝ) • 1)
  S_posDef := agreementUnstable_lmi_at_three.2
  G1 := fun _ ↦ scalarG12 48 39 48
  G2 := fun _ ↦ (1 / 20 : ℝ) • 1
  K1 := agreementUnstableK1
  lmi_min := fun l ↦ by
    fin_cases l
    rw [completeThree_algebraicConnectivity_eq_three]
    exact agreementUnstable_lmi_at_three.1
  lmi_max := fun l ↦ by
    fin_cases l
    rw [completeThree_maxLapEigenvalue_eq_three]
    exact agreementUnstable_lmi_at_three.1

/-- **Erratum 2 Counterexample (Section IV, Theorem 1 — Unconstrained Agreement Plant Mode)**: on
$K_3$ with `agreementUnstablePlant` ($A = 0, B_u = 1$) and `agreementUnstableCert` ($F_x = -3/2$,
$F_\zeta = 3/2$), every non-Stein hypothesis of `full_state_exp_stability_of_synthesisLMI` holds
($G.\mathrm{Connected}$, `SynthesisLMICertificate` with common $B_u$, homogeneous scheduling,
`SatisfiesEventTrigger`, $r \equiv 0$, $w \equiv 0$, and zero-mean integrator initialization
$\zeta_0 = 0$), yet the agreement trajectory $x_0 = (1, 1, 1)$ satisfies $\zeta_k = 0$ and
$x_k = (-3/2)^k (1, 1, 1)$, so full-state exponential stability fails (`(Px, hPx, hStein_x)`
cannot be omitted). -/
theorem agreement_plant_unstable_of_synthesisLMI :
    let G := (⊤ : SimpleGraph (Fin 3))
    let cert := agreementUnstableCert
    let alpha : ℕ → Fin 3 → Fin 1 → ℝ := fun _ _ _ ↦ 1
    have halpha : ∀ k v, IsSimplexCoord (alpha k v) := fun _ _ ↦
      ⟨fun _ ↦ by norm_num, by simp [alpha]⟩
    let xInit : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
    let traj := ClosedLoopTrajectory.ofZOH G (1 / 100) agreementUnstablePlant cert.controller
      0 0 alpha halpha xInit 0 0 ⟨0⟩ 0 0
    G.Connected ∧
      IsHomogeneousScheduling traj.alpha ∧
      (∀ k, SatisfiesEventTrigger G (1 / 100) (traj.r k) (traj.y k) (traj.yhat k)) ∧
      (∀ k, traj.r k = 0 ∧ traj.w k = 0) ∧
      SimpleGraph.agreeModalCoord (traj.zeta 0) = 0 ∧
      (∀ k, traj.zeta k = 0 ∧ (∀ v, traj.x k v 0 = (-3 / 2 : ℝ) ^ k)) ∧
      (∀ k, 3 * (9 / 4 : ℝ) ^ k ≤
        agentVecNormSq (traj.x k) + agentVecNormSq (traj.zeta k) +
          agentVecNormSq (traj.ztilde k)) ∧
      Filter.Tendsto
        (fun k ↦ agentVecNormSq (traj.x k) + agentVecNormSq (traj.zeta k) +
          agentVecNormSq (traj.ztilde k))
        Filter.atTop Filter.atTop ∧
      (¬ ∃ C ρ : ℝ, 0 < C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k : ℕ,
        agentVecNormSq (traj.x k) + agentVecNormSq (traj.zeta k) +
            agentVecNormSq (traj.ztilde k) ≤
          C * ρ ^ k *
            (agentVecNormSq (traj.x 0) + agentVecNormSq (traj.zeta 0) +
              agentVecNormSq (traj.ztilde 0))) := by
  intro G cert alpha halpha xInit traj
  have hG : G.Connected := SimpleGraph.connected_top
  have halpha_eq : traj.alpha = alpha :=
    ClosedLoopTrajectory.ofZOH_alpha G (1 / 100) agreementUnstablePlant cert.controller 0 0
      alpha halpha xInit 0 0 ⟨0⟩ 0 0
  have hhom : IsHomogeneousScheduling traj.alpha :=
    isHomogeneous_of_eq_const halpha_eq fun _ _ _ ↦ rfl
  have het : ∀ k, SatisfiesEventTrigger G (1 / 100) (traj.r k) (traj.y k) (traj.yhat k) :=
    ofZOH_satisfiesEventTrigger_all G (by norm_num) agreementUnstablePlant cert.controller
      0 0 alpha halpha xInit 0 0 ⟨0⟩ 0 0
  have hr_eq : traj.r = 0 :=
    ClosedLoopTrajectory.ofZOH_r G (1 / 100) agreementUnstablePlant cert.controller 0 0
      alpha halpha xInit 0 0 ⟨0⟩ 0 0
  have hw_eq : traj.w = 0 :=
    ClosedLoopTrajectory.ofZOH_w G (1 / 100) agreementUnstablePlant cert.controller 0 0
      alpha halpha xInit 0 0 ⟨0⟩ 0 0
  have hzeta0_eq : traj.zeta 0 = 0 :=
    ClosedLoopTrajectory.ofZOH_zeta_zero G (1 / 100) agreementUnstablePlant cert.controller 0 0
      alpha halpha xInit 0 0 ⟨0⟩ 0 0
  have hzeta0_agree : SimpleGraph.agreeModalCoord (traj.zeta 0) = 0 := by
    rw [hzeta0_eq]
    ext j
    simp [SimpleGraph.agreeModalCoord_apply]
  have hFx : cert.controller.Fx 0 0 0 = -(3 / 2 : ℝ) := by
    have hG1 : cert.G1 0 = scalarG12 48 39 48 := rfl
    have hK1 : cert.K1 = agreementUnstableK1 := rfl
    rw [SynthesisLMICertificate.controller_def, hK1,
      controllerOfLMI_scalarG12_fx hG1 (by norm_num)]
    have hkx : agreementUnstableK1 0 0 (Sum.inl 0) = -(27 / 2 : ℝ) := rfl
    have hkz : agreementUnstableK1 0 0 (Sum.inr 0) = (27 / 2 : ℝ) := rfl
    rw [hkx, hkz]
    norm_num
  have hstate : ∀ k, traj.zeta k = 0 ∧ (∀ v, traj.x k v 0 = (-3 / 2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hzeta0_eq, fun v ↦ ?_⟩
      have hx0 : traj.x 0 = xInit :=
        ClosedLoopTrajectory.ofZOH_x_zero G (1 / 100) agreementUnstablePlant cert.controller 0 0
          alpha halpha xInit 0 0 ⟨0⟩ 0 0
      simp [hx0, xInit]
    | succ k ih =>
      rcases ih with ⟨hzk, hxk⟩
      have hy_dis : ∀ i : Fin (SimpleGraph.laplacianDisagreeDim (Fin 3)),
          G.disagreeModalCoord i (traj.y k) = 0 := by
        intro i
        ext c
        have hy_val : ∀ v : Fin 3, traj.y k v 0 = (1 / 3 : ℝ) * (-3 / 2 : ℝ) ^ k := fun v ↦ by
          rw [ClosedLoopTrajectory.y_def, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
          have hcy : agreementUnstablePlant.evalCy (traj.alpha k v) 0 0 = (1 / 3 : ℝ) := by
            have hα := traj.alpha_simplex k v
            rw [PolytopicLPVAgent.evalCy_apply, Fin.sum_univ_one]
            simpa [agreementUnstablePlant] using hα.2
          rw [hcy, hxk v]
        rw [Fin.eq_zero c, SimpleGraph.disagreeModalCoord_apply, Pi.zero_apply]
        conv_lhs => arg 2; ext v; rw [hy_val v]
        rw [← Finset.sum_mul, G.sum_laplacianDisagreeBasis_eq_zero i, zero_mul]
      have heta_lap : traj.etaHat k = fun v ↦ ∑ u : Fin 3, G.lapMatrix ℝ v u •
          ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (((-1 : ℝ) • (traj.y k + traj.err k)) u)) := by
        ext v c
        have h := congr_fun (estFormationError_eq_kronEye_mulVec G (traj.r k)
          (traj.yhat k)) (v, c)
        rw [Function.uncurry_apply_pair, kronEye_mulVec_uncurry] at h
        rw [ClosedLoopTrajectory.etaHat_def, h]
        have hrk : traj.r k = 0 := by rw [hr_eq]; rfl
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_mulVec,
          Pi.add_apply, Pi.neg_apply, ClosedLoopTrajectory.err_def, estError_apply,
          hrk, zero_sub]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      have hdis_eta : ∀ i : Fin (SimpleGraph.laplacianDisagreeDim (Fin 3)),
          G.disagreeModalCoord i (traj.etaHat k) =
            (-3 : ℝ) • G.disagreeModalCoord i (traj.err k) := by
        intro i
        rw [heta_lap, G.disagreeModalCoord_lapMulVec, Matrix.one_mulVec,
          G.disagreeModalCoord_smul, G.disagreeModalCoord_add, hy_dis i, zero_add,
          smul_smul, k3_disagree_eigenvalues_eq_three i]
        ext c
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have hnorm_eq : agentVecNormSq (traj.etaHat k) =
          9 * ∑ i : Fin (SimpleGraph.laplacianDisagreeDim (Fin 3)),
            G.disagreeModalCoord i (traj.err k) ⬝ᵥ G.disagreeModalCoord i (traj.err k) := by
        rw [← sum_disagree_dotProduct_eq_agentVecNormSq_of_agree_zero G
            (agreeModalCoord_etaHat_eq_zero traj k), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hdis_eta i, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      have he_le : (∑ i : Fin (SimpleGraph.laplacianDisagreeDim (Fin 3)),
          G.disagreeModalCoord i (traj.err k) ⬝ᵥ G.disagreeModalCoord i (traj.err k)) ≤
          agentVecNormSq (traj.err k) :=
        sum_disagree_dotProduct_le_agentVecNormSq G (traj.err k)
      have het_k : agentVecNormSq (traj.err k) ≤ (1 / 100 : ℝ) * agentVecNormSq (traj.etaHat k) :=
        agentVecNormSq_estError_le G (het k)
      have hnorm_nn : 0 ≤ agentVecNormSq (traj.etaHat k) := agentVecNormSq_nonneg _
      have hnorm0 : agentVecNormSq (traj.etaHat k) = 0 := by linarith
      have heta0 : traj.etaHat k = 0 := by
        ext v c
        have hle : traj.etaHat k v c ^ 2 ≤ agentVecNormSq (traj.etaHat k) := by
          rw [agentVecNormSq_eq_sum_sq]
          exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ c)).trans
            (Finset.single_le_sum (fun u _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ v))
        have hsq0 : traj.etaHat k v c ^ 2 = 0 := by
          nlinarith [sq_nonneg (traj.etaHat k v c), hnorm0, hle]
        exact sq_eq_zero_iff.mp hsq0
      have hz_next : traj.zeta (k + 1) = 0 := by
        ext v c
        rw [traj.zeta_step k v]
        have h_eta : estFormationError G (traj.r k) (traj.yhat k) = traj.etaHat k :=
          (ClosedLoopTrajectory.etaHat_def traj k).symm
        rw [h_eta, hzk, heta0]
        simp
      refine ⟨hz_next, fun v ↦ ?_⟩
      have hst := congr_fun (traj.x_step k v) 0
      have hαv : traj.alpha k v = fun _ ↦ 1 := by rw [halpha_eq]
      have hwv : traj.w k v = 0 := by rw [hw_eq]; rfl
      have hzv : traj.zeta k v = 0 := by rw [hzk]; rfl
      have hevA : agreementUnstablePlant.evalA (traj.alpha k v) = 0 := by
        rw [PolytopicLPVAgent.evalA_def]; simp [agreementUnstablePlant]
      have hevBw : agreementUnstablePlant.evalBw (traj.alpha k v) = 0 := by
        rw [PolytopicLPVAgent.evalBw_def]; simp [agreementUnstablePlant]
      have hevBu : agreementUnstablePlant.evalBu (traj.alpha k v) 0 0 = 1 := by
        have hα := traj.alpha_simplex k v
        rw [PolytopicLPVAgent.evalBu_apply, Fin.sum_univ_one]
        simpa [agreementUnstablePlant] using hα.2
      have hFx_ev : cert.controller.evalFx (traj.alpha k v) 0 0 = -(3 / 2 : ℝ) := by
        rw [GainScheduledController.evalFx_apply, Fin.sum_univ_one, hαv, hFx]
        simp
      rw [hevA, hevBw, hwv, hzv, Matrix.zero_mulVec, Matrix.zero_mulVec, zero_add, zero_add,
        agentControlInput_def, Matrix.mulVec_zero, zero_add] at hst
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hevBu, hFx_ev, hxk v] at hst
      rw [hst, pow_succ']
      ring
  have hlow : ∀ k : ℕ, 3 * (9 / 4 : ℝ) ^ k ≤
      agentVecNormSq (traj.x k) + agentVecNormSq (traj.zeta k) +
        agentVecNormSq (traj.ztilde k) := by
    intro k
    have hx_norm : agentVecNormSq (traj.x k) = 3 * (9 / 4 : ℝ) ^ k := by
      rw [agentVecNormSq_eq_sum_sq, Fin.sum_univ_three]
      simp only [Fin.sum_univ_one, (hstate k).2]
      calc ((-3 / 2 : ℝ) ^ k) ^ 2 + ((-3 / 2 : ℝ) ^ k) ^ 2 + ((-3 / 2 : ℝ) ^ k) ^ 2
          = 3 * (((-3 / 2 : ℝ) ^ 2) ^ k) := by rw [← pow_mul, mul_comm k 2, pow_mul]; ring
        _ = 3 * (9 / 4 : ℝ) ^ k := by norm_num
    linarith [hx_norm, agentVecNormSq_nonneg (traj.zeta k), agentVecNormSq_nonneg (traj.ztilde k)]
  have htend : Filter.Tendsto
      (fun k ↦ agentVecNormSq (traj.x k) + agentVecNormSq (traj.zeta k) +
        agentVecNormSq (traj.ztilde k))
      Filter.atTop Filter.atTop := by
    have hpow : Filter.Tendsto (fun k ↦ 3 * (9 / 4 : ℝ) ^ k) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 9 / 4))
    exact Filter.tendsto_atTop_mono hlow hpow
  refine ⟨hG, hhom, het, fun _ ↦ ⟨by rw [hr_eq]; rfl, by rw [hw_eq]; rfl⟩,
    hzeta0_agree, hstate, hlow, htend, ?_⟩
  rintro ⟨C, ρ, hC, hρ0, hρ1, hdec⟩
  let M0 := agentVecNormSq (traj.x 0) + agentVecNormSq (traj.zeta 0) +
    agentVecNormSq (traj.ztilde 0)
  have hupper : Filter.Tendsto (fun k ↦ C * ρ ^ k * M0) Filter.atTop (nhds 0) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C).mul_const M0
    simpa using h0
  have hle1 : ∀ᶠ k in Filter.atTop,
      agentVecNormSq (traj.x k) + agentVecNormSq (traj.zeta k) +
        agentVecNormSq (traj.ztilde k) ≤ 1 := by
    filter_upwards [hupper.eventually (gt_mem_nhds zero_lt_one)] with k hk
    exact (hdec k).trans hk.le
  have hge2 : ∀ᶠ k in Filter.atTop,
      2 ≤ agentVecNormSq (traj.x k) + agentVecNormSq (traj.zeta k) +
        agentVecNormSq (traj.ztilde k) :=
    htend.eventually_ge_atTop 2
  obtain ⟨k, hk1, hk2⟩ := (hle1.and hge2).exists
  linarith

/-- Constant vertex feedback gain $K_1^l \equiv K_1^0 = [7/2, 23]$ for `completeThreePlant`,
yielding common gains $F_x = -1/10$, $F_\zeta = 1/4$ with inner slack `scalarG12 15 20 100`. -/
noncomputable def k0HetK1 : Fin 2 → Matrix (Fin 1) (AgentInnerIdx 1 1) ℝ :=
  fun _ ↦ completeThreeK1 0

private lemma k0Het_l1_sos_pos {x zeta ztilde e r w : ℝ}
    (hne : x ≠ 0 ∨ zeta ≠ 0 ∨ ztilde ≠ 0 ∨ e ≠ 0 ∨ r ≠ 0 ∨ w ≠ 0) :
    let p0 := (13 / 2 : ℝ) * x + 27 * zeta + (1 / 10 : ℝ) * w
    let p1 := (20 * x + 100 * zeta) + 3 * r - 3 * (1 / 3 : ℝ) * (15 * x + 20 * zeta) - 3 * e
    let p2 := -(1 / 20 : ℝ) * (1 / 10 : ℝ) * ztilde + (3 / 100 : ℝ) * r -
      (3 / 100 : ℝ) * (1 / 3 : ℝ) * (15 * x + 20 * zeta)
    (15 * 100 - (20 : ℝ) ^ 2)⁻¹ * (100 * p0 ^ 2 - 2 * 20 * p0 * p1 + 15 * p1 ^ 2) +
      (1 / 20 : ℝ)⁻¹ * p2 ^ 2 +
      (1 / 100 : ℝ) * (3 * r - 3 * (1 / 3 : ℝ) * (15 * x + 20 * zeta) - 3 * e) ^ 2 +
      (3 * (1 / 20 : ℝ) * ztilde) ^ 2 <
      15 * x ^ 2 + 2 * 20 * x * zeta + 100 * zeta ^ 2 + (1 / 20 : ℝ) * ztilde ^ 2 +
        e ^ 2 + (10 : ℝ) ^ 2 * (r ^ 2 + w ^ 2) := by
  dsimp only
  have hpos := sos_upperTri_six_pos (x := x) (zeta := zeta) (ztilde := ztilde) (e := e)
    (r := r) (w := w) (93 / 10) (935 / 62) (917 / 34000) (313 / 550)
    (1423959667 / 14351050) (427181719709 / 4271879001)
    (23 / 31) (-(1 / 620)) (-(2 / 31)) (23 / 310) (-(1 / 186))
    (-(1 / 1700)) (6 / 55) (-(987 / 9350)) (-(39 / 9350))
    0 (108 / 917) (-(4 / 917)) (237 / 313) (-(1 / 313)) (56179 / 1423959667)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hne
  have hid : (15 * x ^ 2 + 2 * 20 * x * zeta + 100 * zeta ^ 2 + (1 / 20 : ℝ) * ztilde ^ 2 +
        e ^ 2 + (10 : ℝ) ^ 2 * (r ^ 2 + w ^ 2)) -
      ((15 * 100 - (20 : ℝ) ^ 2)⁻¹ *
          (100 * ((13 / 2 : ℝ) * x + 27 * zeta + (1 / 10 : ℝ) * w) ^ 2 -
            2 * 20 * ((13 / 2 : ℝ) * x + 27 * zeta + (1 / 10 : ℝ) * w) *
              ((20 * x + 100 * zeta) + 3 * r - 3 * (1 / 3 : ℝ) * (15 * x + 20 * zeta) - 3 * e) +
            15 * ((20 * x + 100 * zeta) + 3 * r -
              3 * (1 / 3 : ℝ) * (15 * x + 20 * zeta) - 3 * e) ^ 2) +
        (1 / 20 : ℝ)⁻¹ * (-(1 / 20 : ℝ) * (1 / 10 : ℝ) * ztilde + (3 / 100 : ℝ) * r -
          (3 / 100 : ℝ) * (1 / 3 : ℝ) * (15 * x + 20 * zeta)) ^ 2 +
        (1 / 100 : ℝ) * (3 * r - 3 * (1 / 3 : ℝ) * (15 * x + 20 * zeta) - 3 * e) ^ 2 +
        (3 * (1 / 20 : ℝ) * ztilde) ^ 2) =
      (93 / 10 : ℝ) * (x + (23 / 31 : ℝ) * zeta + -(1 / 620 : ℝ) * ztilde +
          -(2 / 31 : ℝ) * e + (23 / 310 : ℝ) * r + -(1 / 186 : ℝ) * w) ^ 2 +
        (935 / 62 : ℝ) * (zeta + -(1 / 1700 : ℝ) * ztilde + (6 / 55 : ℝ) * e +
          -(987 / 9350 : ℝ) * r + -(39 / 9350 : ℝ) * w) ^ 2 +
        (917 / 34000 : ℝ) * (ztilde + 0 * e + (108 / 917 : ℝ) * r + -(4 / 917 : ℝ) * w) ^ 2 +
        (313 / 550 : ℝ) * (e + (237 / 313 : ℝ) * r + -(1 / 313 : ℝ) * w) ^ 2 +
        (1423959667 / 14351050 : ℝ) * (r + (56179 / 1423959667 : ℝ) * w) ^ 2 +
        (427181719709 / 4271879001 : ℝ) * w ^ 2 := by
    ring
  linarith

private lemma k0Het_lmi_at_three (l : Fin 2) :
    let S := slackG (scalarG12 15 20 100) ((1 / 20 : ℝ) • 1)
    (synthesisLMIMatrix completeThreePlant (Pi.single l 1) (1 / 10) (3 / 100) 3
        S S (liftGainK (k0HetK1 l)) (10 ^ 2) (1 / 100 : ℝ)⁻¹).PosDef ∧
      S.PosDef := by
  fin_cases l
  · exact completeThree_lmi_at_three 0
  · refine synthesisLMIMatrix_scalar_posDef completeThreePlant (Pi.single 1 1) (1 / 10) (3 / 100) 3
      (k0HetK1 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    intro x zeta ztilde e r w hne
    have hevA : completeThreePlant.evalA (Pi.single 1 1) 0 0 = (1 / 5 : ℝ) := by
      rw [PolytopicLPVAgent.evalA_single]; rfl
    have hevBw : completeThreePlant.evalBw (Pi.single 1 1) 0 0 = (1 / 10 : ℝ) := by
      rw [PolytopicLPVAgent.evalBw_single]; rfl
    have hevBu : completeThreePlant.evalBu (Pi.single 1 1) 0 0 = 1 := by
      rw [PolytopicLPVAgent.evalBu_single]; rfl
    have hevCy : completeThreePlant.evalCy (Pi.single 1 1) 0 0 = (1 / 3 : ℝ) := by
      rw [PolytopicLPVAgent.evalCy_single]; rfl
    have hkx : k0HetK1 1 0 (Sum.inl 0) = (7 / 2 : ℝ) := rfl
    have hkz : k0HetK1 1 0 (Sum.inr 0) = 23 := rfl
    dsimp only
    rw [hevA, hevBw, hevBu, hevCy, hkx, hkz]
    have hp0_eq : (1 / 5 : ℝ) * (15 * x + 20 * zeta) + 1 * ((7 / 2 : ℝ) * x + 23 * zeta) +
        (1 / 10 : ℝ) * w = (13 / 2 : ℝ) * x + 27 * zeta + (1 / 10 : ℝ) * w := by ring
    rw [hp0_eq]
    exact k0Het_l1_sos_pos hne

/-- Concrete `SynthesisLMICertificate` for `completeThreePlant` on $K_3$ with constant gain
`k0HetK1` ($F_x = -1/10$, $F_\zeta = 1/4$ at both vertices). -/
noncomputable def k0HetCert :
    SynthesisLMICertificate completeThreePlant (1 / 10) (3 / 100) (1 / 100) 10
      (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity
      (⊤ : SimpleGraph (Fin 3)).maxLapEigenvalue where
  Bu0 := Matrix.of fun _ _ ↦ 1
  Bu_const := fun _ ↦ rfl
  S := slackG (scalarG12 15 20 100) ((1 / 20 : ℝ) • 1)
  S_posDef := (k0Het_lmi_at_three 0).2
  G1 := fun _ ↦ scalarG12 15 20 100
  G2 := fun _ ↦ (1 / 20 : ℝ) • 1
  K1 := k0HetK1
  lmi_min := fun l ↦ by
    rw [completeThree_algebraicConnectivity_eq_three]
    exact (k0Het_lmi_at_three l).1
  lmi_max := fun l ↦ by
    rw [completeThree_maxLapEigenvalue_eq_three]
    exact (k0Het_lmi_at_three l).1

/-- **Erratum 4 Counterexample (Section IV, Assumption 1 $k \ge 1$ vs Appendix $k \ge 0$)**: on
$K_3$ with `completeThreePlant` ($A^0 = 1/10, A^1 = 1/5$) and `k0HetCert` ($F_x = -1/10$), consider
the ZOH closed-loop trajectory initialized at uniform consensus $x_0 = (1, 1, 1)$, $\zeta_0 = 0$,
$\tilde{z}_0 = 0$, $r \equiv 0$, $w \equiv 0$ whose scheduling is homogeneous for all $k \ge 1$
($\alpha_k \equiv e_1$) while heterogeneous only at $k = 0$ ($\alpha_0^0 = e_0$,
$\alpha_0^1 = \alpha_0^2 = e_1$). Then $x_1 = (0, 1/10, 1/10)$ has nonzero disagreement
$\|\mathrm{disagreePart}(x_1)\|_2^2 = 1/150 > 0$ despite zero initial disagreement, refuting both
`disagreement_dissipation_step` at $k = 0$ and `disagreement_exp_stability_of_synthesisLMI`
under `1 ≤ k` homogeneous scheduling alone. -/
theorem k0_heterogeneous_disagreement_unstable :
    let G := (⊤ : SimpleGraph (Fin 3))
    let cert := k0HetCert
    let alpha : ℕ → Fin 3 → Fin 2 → ℝ := fun k v ↦
      if k = 0 ∧ v = 0 then Pi.single 0 1 else Pi.single 1 1
    have halpha : ∀ k v, IsSimplexCoord (alpha k v) := fun k v ↦ by
      refine ⟨fun l ↦ ?_, ?_⟩
      · by_cases h : k = 0 ∧ v = 0 <;> fin_cases l <;> simp [alpha, h]
      · by_cases h : k = 0 ∧ v = 0 <;> simp [alpha, h]
    let xInit : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
    let traj := ClosedLoopTrajectory.ofZOH G (1 / 100) completeThreePlant cert.controller
      (1 / 10) (3 / 100) alpha halpha xInit 0 0 ⟨0⟩ 0 0
    G.Connected ∧
      (∀ k : ℕ, 1 ≤ k → ∀ u v : Fin 3, traj.alpha k u = traj.alpha k v) ∧
      (∀ k, SatisfiesEventTrigger G (1 / 100) (traj.r k) (traj.y k) (traj.yhat k)) ∧
      (∀ k, traj.r k = 0 ∧ traj.w k = 0) ∧
      disagreeLyapunov G cert.lyapunovP (traj.x 0) (traj.zeta 0) (traj.ztilde 0) = 0 ∧
      0 < disagreeLyapunov G cert.lyapunovP (traj.x 1) (traj.zeta 1) (traj.ztilde 1) ∧
      (agentVecNormSq (SimpleGraph.disagreePart (traj.x 0)) +
          agentVecNormSq (SimpleGraph.disagreePart (traj.zeta 0)) +
          agentVecNormSq (SimpleGraph.disagreePart (traj.ztilde 0)) = 0) ∧
      agentVecNormSq (SimpleGraph.disagreePart (traj.x 1)) = 1 / 150 ∧
      (¬ ∃ C ρ : ℝ, 0 < C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k : ℕ,
        agentVecNormSq (SimpleGraph.disagreePart (traj.x k)) +
            agentVecNormSq (SimpleGraph.disagreePart (traj.zeta k)) +
            agentVecNormSq (SimpleGraph.disagreePart (traj.ztilde k)) ≤
          C * ρ ^ k *
            (agentVecNormSq (SimpleGraph.disagreePart (traj.x 0)) +
              agentVecNormSq (SimpleGraph.disagreePart (traj.zeta 0)) +
              agentVecNormSq (SimpleGraph.disagreePart (traj.ztilde 0)))) := by
  intro G cert alpha halpha xInit traj
  have hG : G.Connected := SimpleGraph.connected_top
  have halpha_eq : traj.alpha = alpha :=
    ClosedLoopTrajectory.ofZOH_alpha G (1 / 100) completeThreePlant cert.controller (1 / 10)
      (3 / 100) alpha halpha xInit 0 0 ⟨0⟩ 0 0
  have hhom1 : ∀ k : ℕ, 1 ≤ k → ∀ u v : Fin 3, traj.alpha k u = traj.alpha k v := by
    intro k hk u v
    have hk0 : k ≠ 0 := Nat.ne_of_gt hk
    rw [halpha_eq]
    simp [alpha, hk0]
  have het : ∀ k, SatisfiesEventTrigger G (1 / 100) (traj.r k) (traj.y k) (traj.yhat k) :=
    ofZOH_satisfiesEventTrigger_all G (by norm_num) completeThreePlant cert.controller
      (1 / 10) (3 / 100) alpha halpha xInit 0 0 ⟨0⟩ 0 0
  have hr_eq : traj.r = 0 :=
    ClosedLoopTrajectory.ofZOH_r G (1 / 100) completeThreePlant cert.controller (1 / 10) (3 / 100)
      alpha halpha xInit 0 0 ⟨0⟩ 0 0
  have hw_eq : traj.w = 0 :=
    ClosedLoopTrajectory.ofZOH_w G (1 / 100) completeThreePlant cert.controller (1 / 10) (3 / 100)
      alpha halpha xInit 0 0 ⟨0⟩ 0 0
  have hx0_eq : traj.x 0 = xInit :=
    ClosedLoopTrajectory.ofZOH_x_zero G (1 / 100) completeThreePlant cert.controller (1 / 10)
      (3 / 100) alpha halpha xInit 0 0 ⟨0⟩ 0 0
  have hzeta0_eq : traj.zeta 0 = 0 :=
    ClosedLoopTrajectory.ofZOH_zeta_zero G (1 / 100) completeThreePlant cert.controller (1 / 10)
      (3 / 100) alpha halpha xInit 0 0 ⟨0⟩ 0 0
  have hzt0_eq : traj.ztilde 0 = 0 := rfl
  have hFx : ∀ l : Fin 2, cert.controller.Fx l 0 0 = -(1 / 10 : ℝ) := by
    intro l
    have hG1 : cert.G1 l = scalarG12 15 20 100 := rfl
    have hK1 : cert.K1 = k0HetK1 := rfl
    rw [SynthesisLMICertificate.controller_def, hK1,
      controllerOfLMI_scalarG12_fx hG1 (by norm_num)]
    have hkx : k0HetK1 l 0 (Sum.inl 0) = (7 / 2 : ℝ) := rfl
    have hkz : k0HetK1 l 0 (Sum.inr 0) = 23 := rfl
    rw [hkx, hkz]
    norm_num
  have hx1_val : ∀ v : Fin 3, traj.x 1 v 0 = if v = 0 then 0 else (1 / 10 : ℝ) := by
    intro v
    have hst := congr_fun (traj.x_step 0 v) 0
    have hw0v : traj.w 0 v = 0 := by rw [hw_eq]; rfl
    have hz0v : traj.zeta 0 v = 0 := by rw [hzeta0_eq]; rfl
    have hx0v : traj.x 0 v 0 = 1 := by rw [hx0_eq]
    have hBu : completeThreePlant.evalBu (traj.alpha 0 v) 0 0 = 1 := by
      have hα := traj.alpha_simplex 0 v
      rw [PolytopicLPVAgent.evalBu_apply, Fin.sum_univ_two]
      simpa [completeThreePlant] using hα.2
    have hFx_ev : cert.controller.evalFx (traj.alpha 0 v) 0 0 = -(1 / 10 : ℝ) := by
      have hsum : traj.alpha 0 v 0 + traj.alpha 0 v 1 = 1 := by
        simpa [Fin.sum_univ_two] using (traj.alpha_simplex 0 v).2
      rw [GainScheduledController.evalFx_apply, Fin.sum_univ_two, hFx 0, hFx 1]
      linarith
    have hA_ev : completeThreePlant.evalA (traj.alpha 0 v) 0 0 =
        if v = 0 then (1 / 10 : ℝ) else (1 / 5 : ℝ) := by
      by_cases hv : v = 0
      · have hα0 : traj.alpha 0 v = Pi.single 0 1 := by rw [halpha_eq]; simp [alpha, hv]
        rw [hα0, PolytopicLPVAgent.evalA_single]
        simp [completeThreePlant, hv]
      · have hα1 : traj.alpha 0 v = Pi.single 1 1 := by rw [halpha_eq]; simp [alpha, hv]
        rw [hα1, PolytopicLPVAgent.evalA_single]
        simp [completeThreePlant, hv]
    rw [hw0v, hz0v, Matrix.mulVec_zero, add_zero, agentControlInput_def,
      Matrix.mulVec_zero, zero_add] at hst
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.add_apply, Pi.zero_apply,
      hBu, hFx_ev, hA_ev, hx0v] at hst
    by_cases hv : v = 0
    · simp only [hv, ↓reduceIte] at hst ⊢; linarith
    · simp only [hv, ↓reduceIte] at hst ⊢; linarith
  have havg1 : SimpleGraph.agreeAvg (traj.x 1) 0 = (1 / 15 : ℝ) := by
    simp only [SimpleGraph.agreeAvg_apply, Fin.sum_univ_three, hx1_val]
    norm_num
  have hdis1_norm : agentVecNormSq (SimpleGraph.disagreePart (traj.x 1)) = 1 / 150 := by
    rw [agentVecNormSq_eq_sum_sq, Fin.sum_univ_three]
    simp only [Fin.sum_univ_one, SimpleGraph.disagreePart_apply, havg1, hx1_val]
    norm_num
  have hx0_dis : ∀ i : Fin (SimpleGraph.laplacianDisagreeDim (Fin 3)),
      G.disagreeModalCoord i (traj.x 0) = 0 := by
    intro i
    ext c
    rw [SimpleGraph.disagreeModalCoord_apply, hx0_eq]
    simp_rw [show ∀ v : Fin 3, xInit v c = 1 from fun _ ↦ rfl, mul_one,
      G.sum_laplacianDisagreeBasis_eq_zero i]
    rfl
  have hV0 : disagreeLyapunov G cert.lyapunovP (traj.x 0) (traj.zeta 0) (traj.ztilde 0) = 0 := by
    rw [disagreeLyapunov_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hψ0 : disagreeStateModal G i (traj.x 0) (traj.zeta 0) (traj.ztilde 0) = 0 := by
      have hz : G.disagreeModalCoord i (traj.zeta 0) = 0 := by
        ext c; simp [SimpleGraph.disagreeModalCoord_apply, hzeta0_eq]
      have hzt : G.disagreeModalCoord i (traj.ztilde 0) = 0 := by
        ext c; simp [SimpleGraph.disagreeModalCoord_apply, hzt0_eq]
      rw [disagreeStateModal_def]
      ext idx
      rcases idx with c | (c | c)
      · exact congr_fun (hx0_dis i) c
      · exact congr_fun hz c
      · exact congr_fun hzt c
    simp [hψ0]
  have hV1_pos :
      0 < disagreeLyapunov G cert.lyapunovP (traj.x 1) (traj.zeta 1) (traj.ztilde 1) := by
    have hparse := G.sum_sq_disagreePart_eq (traj.x 1)
    have hsum_pos : 0 < ∑ i : Fin (SimpleGraph.laplacianDisagreeDim (Fin 3)),
        ∑ c : Fin 1, G.disagreeModalCoord i (traj.x 1) c ^ 2 := by
      rw [← hparse, ← agentVecNormSq_eq_sum_sq, hdis1_norm]
      norm_num
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (SimpleGraph.laplacianDisagreeDim (Fin 3)),
        G.disagreeModalCoord i (traj.x 1) ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : ∑ i : Fin (SimpleGraph.laplacianDisagreeDim (Fin 3)),
          ∑ c : Fin 1, G.disagreeModalCoord i (traj.x 1) c ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun c _ ↦ by rw [h i]; simp
      linarith
    have hψ_ne : disagreeStateModal G i₀ (traj.x 1) (traj.zeta 1) (traj.ztilde 1) ≠ 0 := by
      intro h0
      apply hi₀
      rw [disagreeStateModal_def] at h0
      ext c
      exact congr_fun h0 (Sum.inl c)
    have hi_pos : 0 < disagreeStateModal G i₀ (traj.x 1) (traj.zeta 1) (traj.ztilde 1) ⬝ᵥ
        (cert.lyapunovP *ᵥ disagreeStateModal G i₀ (traj.x 1) (traj.zeta 1) (traj.ztilde 1)) := by
      simpa [star_trivial] using cert.lyapunovP_posDef.dotProduct_mulVec_pos hψ_ne
    have hle : disagreeStateModal G i₀ (traj.x 1) (traj.zeta 1) (traj.ztilde 1) ⬝ᵥ
          (cert.lyapunovP *ᵥ disagreeStateModal G i₀ (traj.x 1) (traj.zeta 1) (traj.ztilde 1)) ≤
        disagreeLyapunov G cert.lyapunovP (traj.x 1) (traj.zeta 1) (traj.ztilde 1) := by
      rw [disagreeLyapunov_def]
      exact Finset.single_le_sum
        (fun i _ ↦ by
          simpa [star_trivial] using cert.lyapunovP_posDef.posSemidef.dotProduct_mulVec_nonneg
            (disagreeStateModal G i (traj.x 1) (traj.zeta 1) (traj.ztilde 1)))
        (Finset.mem_univ i₀)
    exact hi_pos.trans_le hle
  have hdis0 : agentVecNormSq (SimpleGraph.disagreePart (traj.x 0)) +
      agentVecNormSq (SimpleGraph.disagreePart (traj.zeta 0)) +
      agentVecNormSq (SimpleGraph.disagreePart (traj.ztilde 0)) = 0 := by
    have hx_dis0 : agentVecNormSq (SimpleGraph.disagreePart (traj.x 0)) = 0 := by
      rw [agentVecNormSq_eq_sum_sq, Fin.sum_univ_three]
      simp only [Fin.sum_univ_one, SimpleGraph.disagreePart_apply, SimpleGraph.agreeAvg_apply,
        Fin.sum_univ_three, hx0_eq, xInit]
      norm_num
    have hz_dis0 : agentVecNormSq (SimpleGraph.disagreePart (traj.zeta 0)) = 0 := by
      rw [agentVecNormSq_eq_sum_sq, hzeta0_eq]
      simp [SimpleGraph.disagreePart_apply, SimpleGraph.agreeAvg_apply]
    have hzt_dis0 : agentVecNormSq (SimpleGraph.disagreePart (traj.ztilde 0)) = 0 := by
      rw [agentVecNormSq_eq_sum_sq, hzt0_eq]
      simp [SimpleGraph.disagreePart_apply, SimpleGraph.agreeAvg_apply]
    linarith
  refine ⟨hG, hhom1, het, fun _ ↦ ⟨by rw [hr_eq]; rfl, by rw [hw_eq]; rfl⟩,
    hV0, hV1_pos, hdis0, hdis1_norm, ?_⟩
  rintro ⟨C, ρ, _, _, _, hdec⟩
  have h1 := hdec 1
  rw [hdis0, mul_zero, hdis1_norm] at h1
  linarith [agentVecNormSq_nonneg (SimpleGraph.disagreePart (traj.zeta 1)),
    agentVecNormSq_nonneg (SimpleGraph.disagreePart (traj.ztilde 1))]

end WitnessAndErrata

end Papers.arxiv_2209_01888
