module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01443.ParallelStep4

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pointwise Step 5 Trajectory Bound for Parallel DNNs

Target outer-weight construction (`step5AStar`), finite-step covering surrogates
(`step5WStep`, `step5GDiv`, `step5SupTerm`), and the deterministic pointwise good-event excess-risk
bound (`parallel_step5_pt_good_le`) under standard Lean axioms for Kohler and Krzyżak
(`arXiv:2210.01443`, `main.tex`).

## Main declarations

* `step5AStar`, `step5AStar_outer`, `step5AStar_sq`, `step5AStar_abs`
* `step5WStep`, `step5GDiv`, `step5SupTerm`
* `parallel_step5_pt_good_le`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`), `\label{se4sub2}` Step 5
  (lines 1687–1956).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal NNReal

section ParallelStep5Pointwise

/-- Target outer-weight embedding along an injective subnetwork assignment `ι`. -/
def step5AStar {K_n K_tilde d r L : ℕ} (ι : Fin K_tilde ↪ Fin K_n)
    (w_tgt : ParallelDNNWeights K_tilde d r L) : ParallelDNNWeights K_n d r L :=
  (EuclideanSpace.equiv (ParallelDNNIdx K_n d r L) ℝ).symm fun
    | .outer k => ∑ u ∈ Finset.univ.filter (fun u : Fin K_tilde ↦ ι u = k), w_tgt (.outer u)
    | _ => 0

/-- Outer-coordinate evaluation of `step5AStar`. -/
theorem step5AStar_outer {K_n K_tilde d r L : ℕ} (ι : Fin K_tilde ↪ Fin K_n)
    (w_tgt : ParallelDNNWeights K_tilde d r L) (k : Fin K_n) :
    step5AStar ι w_tgt (.outer k) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin K_tilde ↦ ι u = k), w_tgt (.outer u) := rfl

/-- Exact preservation of the outer squared norm under `step5AStar`. -/
theorem step5AStar_sq {K_n K_tilde d r L : ℕ} (ι : Fin K_tilde ↪ Fin K_n)
    (w_tgt : ParallelDNNWeights K_tilde d r L) :
    ∑ k : Fin K_n, (step5AStar ι w_tgt (.outer k)) ^ 2 =
      ∑ u : Fin K_tilde, (w_tgt (.outer u)) ^ 2 := by
  simp_rw [step5AStar_outer]; exact sum_filter_embedding_sq ι (fun u ↦ w_tgt (.outer u))

/-- Coordinatewise magnitude bound on outer weights of `step5AStar`. -/
theorem step5AStar_abs {K_n K_tilde d r L n : ℕ} (ι : Fin K_tilde ↪ Fin K_n)
    (w_tgt : ParallelDNNWeights K_tilde d r L) {c1 : ℝ}
    (hBn_nn : 0 ≤ (c1 + 1) * Real.log n ^ 2)
    (hw_out : ∀ k : Fin K_tilde, |w_tgt (.outer k)| ≤ c1 * Real.log n ^ 2)
    (k : Fin K_n) :
    |step5AStar ι w_tgt (.outer k)| ≤ (c1 + 1) * Real.log n ^ 2 := by
  rw [step5AStar_outer]
  refine abs_sum_filter_embedding_le ι (fun u ↦ w_tgt (.outer u)) hBn_nn (fun u ↦ ?_) k
  exact (hw_out u).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- Step-`s` gradient descent iterate on clamped normalized sample inputs `u_div`. -/
def step5WStep {K_n d r L n : ℕ} (c3 α_X β L_n : ℝ)
    (w0 : ParallelDNNWeights K_n d r L) {t_n : ℕ} (s : Fin t_n)
    (u_div : Fin n → XBox d α_X × ℝ) : ParallelDNNWeights K_n d r L :=
  gdIter (regEmpRisk Real.sigmoid c3 (fun i ↦ (u_div i).1.1) (fun i ↦ β * (u_div i).2))
    (1 / L_n) w0 s.1

/-- Definitional expansion of `step5WStep`. -/
theorem step5WStep_def {K_n d r L n : ℕ} (c3 α_X β L_n : ℝ)
    (w0 : ParallelDNNWeights K_n d r L) {t_n : ℕ} (s : Fin t_n)
    (u_div : Fin n → XBox d α_X × ℝ) :
    step5WStep c3 α_X β L_n w0 s u_div =
      gdIter (regEmpRisk Real.sigmoid c3 (fun i ↦ (u_div i).1.1) (fun i ↦ β * (u_div i).2))
        (1 / L_n) w0 s.1 := rfl

/-- Truncated network with step-`s` inner weights and target outer weights `aStar`. -/
def step5GDiv {K_n d r L n : ℕ} (c3 α_X β L_n : ℝ)
    (w0 : ParallelDNNWeights K_n d r L) (aStar : ParallelDNNWeights K_n d r L)
    (t_n : ℕ) (s : Fin t_n) (u_div : Fin n → XBox d α_X × ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  truncBetaFun β
    (parallelDNN Real.sigmoid (replaceOuter parallelOuterMask (step5WStep c3 α_X β L_n w0 s u_div)
      aStar))

/-- Definitional expansion of `step5GDiv`. -/
theorem step5GDiv_def {K_n d r L n : ℕ} (c3 α_X β L_n : ℝ)
    (w0 : ParallelDNNWeights K_n d r L) (aStar : ParallelDNNWeights K_n d r L)
    (t_n : ℕ) (s : Fin t_n) (u_div : Fin n → XBox d α_X × ℝ) :
    step5GDiv c3 α_X β L_n w0 aStar t_n s u_div =
      truncBetaFun β
        (parallelDNN Real.sigmoid (replaceOuter parallelOuterMask
          (step5WStep c3 α_X β L_n w0 s u_div) aStar)) := rfl

/-- Uniform positive-part empirical-minus-twice-population excess-risk supremum over `s < t_n`. -/
def step5SupTerm {K_n d r L n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (c3 α_X β L_n : ℝ) (hα0 : 0 ≤ α_X) (w0 aStar : ParallelDNNWeights K_n d r L)
    (t_n : ℕ) (ht : 1 ≤ t_n) (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  let gmap : EuclideanSpace ℝ (Fin d) × ℝ → XBox d α_X × ℝ :=
    fun w ↦ (toXBox hα0 w.1, truncBeta β w.2 / β)
  let P_div : Measure (XBox d α_X × ℝ) := P.map gmap
  let m_div : XBox d α_X → ℝ := fun u ↦ truncRegFn P β u.1 / β
  (Finset.univ : Finset (Fin t_n)).sup' ⟨⟨0, ht⟩, Finset.mem_univ _⟩ fun s ↦
    max 0 (offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div
        (fun u ↦ step5GDiv c3 α_X β L_n w0 aStar t_n s
          (fun i ↦ gmap (z i)) u.1 / β) -
      2 * offsetPopExcessRisk P_div m_div
        (fun u ↦ step5GDiv c3 α_X β L_n w0 aStar t_n s
          (fun i ↦ gmap (z i)) u.1 / β))

/-- Definitional expansion of `step5SupTerm`. -/
theorem step5SupTerm_def {K_n d r L n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (c3 α_X β L_n : ℝ) (hα0 : 0 ≤ α_X) (w0 aStar : ParallelDNNWeights K_n d r L)
    (t_n : ℕ) (ht : 1 ≤ t_n) (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    step5SupTerm P c3 α_X β L_n hα0 w0 aStar t_n ht z =
      let gmap : EuclideanSpace ℝ (Fin d) × ℝ → XBox d α_X × ℝ :=
        fun w ↦ (toXBox hα0 w.1, truncBeta β w.2 / β)
      let P_div : Measure (XBox d α_X × ℝ) := P.map gmap
      let m_div : XBox d α_X → ℝ := fun u ↦ truncRegFn P β u.1 / β
      (Finset.univ : Finset (Fin t_n)).sup' ⟨⟨0, ht⟩, Finset.mem_univ _⟩ fun s ↦
        max 0 (offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div
            (fun u ↦ step5GDiv c3 α_X β L_n w0 aStar t_n s
              (fun i ↦ gmap (z i)) u.1 / β) -
          2 * offsetPopExcessRisk P_div m_div
            (fun u ↦ step5GDiv c3 α_X β L_n w0 aStar t_n s
              (fun i ↦ gmap (z i)) u.1 / β)) := rfl

/-- Deterministic pointwise Step 5 empirical excess-risk bound on `goodSampleZ` via the
Polyak–Łojasiewicz outer-weight geometric recursion. -/
theorem parallel_step5_pt_good_le {d r L K_n K_tilde n : ℕ} (hn : 1 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {c3 c4 α_X : ℝ} (hc3 : 0 < c3)
    (hα0 : 0 ≤ α_X) (hsupp : ∀ᵐ z ∂P, ∀ j : Fin d, |z.1 j| ≤ α_X)
    (hsupp_box : ∀ x ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support,
      ∀ j : Fin d, |x j| ≤ α_X)
    (hlog_ge1 : 1 ≤ c4 * Real.log n)
    {L_n : ℝ} {t_n : ℕ} (hL_pos : 0 < L_n) (hc3L : 2 * c3 ≤ L_n) (ht : 1 ≤ t_n)
    (hpl_pow : (1 - 2 * c3 / L_n) ^ t_n ≤ 1 / (n : ℝ))
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    (hm_clamped_bdd : ∀ x, |clampedRegFn P m x| ≤ c4 * Real.log n)
    {w_tgt : ParallelDNNWeights K_tilde d r L}
    (hw_pert_bdd : ∀ wBar : ParallelDNNWeights K_tilde d r L,
      (∀ (k : Fin K_tilde) (i : Fin r) (j : Fin (d + 1)),
        |wBar (.input k i j) - w_tgt (.input k i j)| ≤ Real.log n) →
      (∀ (l : Fin (L - 1)) (k : Fin K_tilde) (i : Fin r) (j : Fin (r + 1)),
        |wBar (.hidden l k i j) - w_tgt (.hidden l k i j)| ≤ Real.log n) →
      ∀ x ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support,
        |∑ k : Fin K_tilde, w_tgt (.outer k) * parallelSubNet Real.sigmoid wBar k x| ≤
          c4 * Real.log n)
    (approxSup : ℝ)
    (happrox_sup_ge : ∀ wBar : ParallelDNNWeights K_tilde d r L,
      (∀ (k : Fin K_tilde) (i : Fin r) (j : Fin (d + 1)),
        |wBar (.input k i j) - w_tgt (.input k i j)| ≤ Real.log n) →
      (∀ (l : Fin (L - 1)) (k : Fin K_tilde) (i : Fin r) (j : Fin (r + 1)),
        |wBar (.hidden l k i j) - w_tgt (.hidden l k i j)| ≤ Real.log n) →
      ∫ x : EuclideanSpace ℝ (Fin d),
        ((∑ k : Fin K_tilde, w_tgt (.outer k) * parallelSubNet Real.sigmoid wBar k x) - m x) ^ 2
        ∂(P.map Prod.fst) ≤ approxSup)
    {w0 : ParallelDNNWeights K_n d r L} {ι : Fin K_tilde ↪ Fin K_n}
    (hι : ∀ s : Fin K_tilde,
      (∀ (i : Fin r) (j : Fin (d + 1)),
        |subNetSlice (ι s) w0 (.input 0 i j) - w_tgt (.input s i j)| ≤ (1 / 4 : ℝ) * Real.log n) ∧
      (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
        |subNetSlice (ι s) w0 (.hidden l 0 i j) - w_tgt (.hidden l s i j)| ≤
          (1 / 4 : ℝ) * Real.log n))
    (hw0_out : ∀ k : Fin K_n, w0 (.outer k) = 0)
    (htraj : ∀ (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ),
      (∀ i j, |X i j| ≤ α_X) → (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i) ^ 2 ≤ c4 * Real.log n →
      let F := regEmpRisk Real.sigmoid c3 X Y
      let w : ℕ → ParallelDNNWeights K_n d r L := gdIter F (1 / L_n) w0
      (∀ k ≤ t_n, ‖w k - w0‖ ≤ 0.72 * Real.log n) ∧
      (∀ s < t_n, F (w (s + 1)) ≤ F (w s) - (1 / (2 * L_n)) * ‖gradient F (w s)‖ ^ 2))
    {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ}
    (hz : z ∈ goodSampleZ P (c4 * Real.log n) n) :
    let β := c4 * Real.log n
    let aStar := step5AStar ι w_tgt
    let E_pop := ∫ z : EuclideanSpace ℝ (Fin d) × ℝ,
      |clampedRegFn P m z.1 - truncRegFn P β z.1| ∂P
    let E_emp := (n : ℝ)⁻¹ * ∑ i : Fin n, |clampedRegFn P m (z i).1 - truncRegFn P β (z i).1|
    let W_sup_z := (goodSampleZ P β n).indicator
      (step5SupTerm P c3 α_X β L_n hα0 w0 aStar t_n ht) z
    offsetEmpExcessRisk z (clampedRegFn P m)
        (dnnEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
          (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0) ≤
      β / (n : ℝ) + c3 * ∑ k : Fin K_tilde, (w_tgt (.outer k)) ^ 2 +
        4 * β * E_emp + β ^ 2 * W_sup_z + 8 * β * E_pop + 2 * approxSup := by
  intro β aStar E_pop E_emp W_sup_z
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hlog_ge1
  let gmap : EuclideanSpace ℝ (Fin d) × ℝ → XBox d α_X × ℝ :=
    fun w ↦ (toXBox hα0 w.1, truncBeta β w.2 / β)
  let P_div : Measure (XBox d α_X × ℝ) := P.map gmap
  let m_div : XBox d α_X → ℝ := fun u ↦ truncRegFn P β u.1 / β
  let X : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ (z i).1
  let Y : Fin n → ℝ := fun i ↦ (z i).2
  let F : ParallelDNNWeights K_n d r L → ℝ := regEmpRisk Real.sigmoid c3 X Y
  let w : ℕ → ParallelDNNWeights K_n d r L := gdIter F (1 / L_n) w0
  have hX_box : ∀ i j, |X i j| ≤ α_X := fun i j ↦ hsupp_box _ (hz.2.2 i) j
  obtain ⟨hdrift, hdesc⟩ := htraj X Y hX_box hz.1
  let wStar (k : ℕ) : ParallelDNNWeights K_n d r L := replaceOuter parallelOuterMask (w k) aStar
  have hpl := gdIter_outer_pl_recursion (isOuter := parallelOuterMask) ht hL_pos hc3 hc3L hdesc
    fun s _ ↦ regEmpRisk_outer_polyak_lojasiewicz (contDiff_sigmoid_top.differentiable (by simp))
      hc3 X Y (w s) aStar
  obtain ⟨hrec, hgeom, _, _⟩ := hpl
  have hFw0 : F w0 ≤ β := by
    have hn0 : n ≠ 0 := by omega
    simpa only [F, regEmpRisk_zero_outer Real.sigmoid c3 X Y hw0_out, hn0, ↓reduceIte] using hz.1
  have hq_nn : 0 ≤ 1 - 2 * c3 / L_n := sub_nonneg.mpr ((div_le_one hL_pos).mpr hc3L)
  have hrec_first : (1 - 2 * c3 / L_n) ^ t_n * F w0 ≤ β / (n : ℝ) := by
    calc (1 - 2 * c3 / L_n) ^ t_n * F w0
        ≤ (1 / (n : ℝ)) * β := mul_le_mul hpl_pow hFw0 (regEmpRisk_nonneg _ hc3.le X Y w0)
          (by positivity)
      _ = β / (n : ℝ) := by ring
  let M_emp : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (clampedRegFn P m (X i) - Y i) ^ 2
  have hM_emp_nn : 0 ≤ M_emp :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hest_le_F : offsetEmpExcessRisk z (clampedRegFn P m)
      (dnnEstimator Real.sigmoid c3 c4 t_n (1 / L_n) X Y w0) ≤ F (w t_n) - M_emp := by
    have hn0 : n ≠ 0 := by omega
    dsimp only [F]
    rw [offsetEmpExcessRisk_of_ne_zero hn0, regEmpRisk_of_ne_zero _ hn0]
    have hpen_nn : 0 ≤ c3 * ∑ k : Fin K_n, (w t_n (.outer k)) ^ 2 :=
      mul_nonneg hc3.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum_le : ∑ i : Fin n, (dnnEstimator Real.sigmoid c3 c4 t_n (1 / L_n) X Y w0 (X i) -
          Y i) ^ 2 ≤
        ∑ i : Fin n, (parallelDNN Real.sigmoid (w t_n) (X i) - Y i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ sq_truncBeta_sub_le_sq_sub _ (hz.2.1 i)
    have hterm_le : (n : ℝ)⁻¹ * ∑ i : Fin n,
          (dnnEstimator Real.sigmoid c3 c4 t_n (1 / L_n) X Y w0 (X i) - Y i) ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - parallelDNN Real.sigmoid (w t_n) (X i)) ^ 2 := by
      refine mul_le_mul_of_nonneg_left (hsum_le.trans_eq ?_) (inv_nonneg.mpr (Nat.cast_nonneg n))
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have heq_m : (n : ℝ)⁻¹ * ∑ i : Fin n, (offsetExcessLoss (clampedRegFn P m)
        (dnnEstimator Real.sigmoid c3 c4 t_n (1 / L_n) X Y w0) (z i)) =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (dnnEstimator Real.sigmoid c3 c4 t_n (1 / L_n) X Y w0 (X i) - Y i) ^ 2 - M_emp := by
      simp_rw [offsetExcessLoss_apply, Finset.sum_sub_distrib, mul_sub]; rfl
    rw [heq_m]; linarith
  let α_k (k : ℕ) : ℝ := (2 * c3 / L_n) * (1 - 2 * c3 / L_n) ^ k
  have hα_nn (k : ℕ) : 0 ≤ α_k k := mul_nonneg (by positivity) (pow_nonneg hq_nn k)
  have hsum_α_le1 : ∑ k ∈ Finset.range t_n, α_k k ≤ 1 := by
    rw [hgeom]; linarith [pow_nonneg hq_nn t_n]
  have h_sub_tel : (∑ k ∈ Finset.range t_n, α_k k * F (wStar (t_n - 1 - k))) - M_emp ≤
      ∑ k ∈ Finset.range t_n, α_k k * (F (wStar (t_n - 1 - k)) - M_emp) := by
    have hid : (∑ k ∈ Finset.range t_n, α_k k * F (wStar (t_n - 1 - k))) - M_emp =
        (∑ k ∈ Finset.range t_n, α_k k * (F (wStar (t_n - 1 - k)) - M_emp)) -
          (1 - ∑ k ∈ Finset.range t_n, α_k k) * M_emp := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    rw [hid]
    have hrem_nn : 0 ≤ (1 - ∑ k ∈ Finset.range t_n, α_k k) * M_emp :=
      mul_nonneg (sub_nonneg.mpr hsum_α_le1) hM_emp_nn
    linarith
  have hstep_uni (s : Fin t_n) : F (wStar s.1) - M_emp ≤
      c3 * ∑ k : Fin K_tilde, (w_tgt (.outer k)) ^ 2 +
        4 * β * E_emp + β ^ 2 * W_sup_z + 8 * β * E_pop + 2 * approxSup := by
    have hn0 : n ≠ 0 := by omega
    have hpen_eq : c3 * ∑ k : Fin K_n, (wStar s.1 (.outer k)) ^ 2 =
        c3 * ∑ k : Fin K_tilde, (w_tgt (.outer k)) ^ 2 := by
      congr 1
      calc ∑ k : Fin K_n, (wStar s.1 (.outer k)) ^ 2
          = ∑ k : Fin K_n, (aStar (.outer k)) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [wStar, replaceOuter_apply]
        _ = ∑ u : Fin K_tilde, (w_tgt (.outer u)) ^ 2 := step5AStar_sq ι w_tgt
    have hF_split : F (wStar s.1) - M_emp =
        offsetEmpExcessRisk z (clampedRegFn P m) (parallelDNN Real.sigmoid (wStar s.1)) +
          c3 * ∑ k : Fin K_tilde, (w_tgt (.outer k)) ^ 2 := by
      dsimp only [F]
      rw [← hpen_eq, regEmpRisk_of_ne_zero _ hn0, offsetEmpExcessRisk_of_ne_zero hn0]
      simp_rw [offsetExcessLoss_apply, Finset.sum_sub_distrib, mul_sub]
      have hsq : ∑ i : Fin n, (Y i - parallelDNN Real.sigmoid (wStar s.1) (X i)) ^ 2 =
          ∑ i : Fin n, (parallelDNN Real.sigmoid (wStar s.1) (X i) - Y i) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsq]; dsimp [M_emp]; ring
    let wBar_s : ParallelDNNWeights K_tilde d r L :=
      (EuclideanSpace.equiv (ParallelDNNIdx K_tilde d r L) ℝ).symm fun
        | .input u i j => w s.1 (.input (ι u) i j)
        | .hidden l u i j => w s.1 (.hidden l (ι u) i j)
        | .outer _ => 0
    have hwBar_in : ∀ (u : Fin K_tilde) (i : Fin r) (j : Fin (d + 1)),
        |wBar_s (.input u i j) - w_tgt (.input u i j)| ≤ Real.log n := fun u i j ↦ by
      have h1 : |w s.1 (.input (ι u) i j) - w0 (.input (ι u) i j)| ≤ 0.72 * Real.log n := by
        have hn1 := hdrift s.1 s.2.le
        have hc := PiLp.norm_apply_le (w s.1 - w0) (.input (ι u) i j)
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using hc.trans hn1
      have h2 := (hι u).1 i j
      have h2' : |subNetSlice (ι u) w0 (.input 0 i j) - w_tgt (.input u i j)| =
          |w0 (.input (ι u) i j) - w_tgt (.input u i j)| := rfl
      rw [h2'] at h2
      calc |w s.1 (.input (ι u) i j) - w_tgt (.input u i j)|
          = |(w s.1 (.input (ι u) i j) - w0 (.input (ι u) i j)) +
              (w0 (.input (ι u) i j) - w_tgt (.input u i j))| := by ring_nf
        _ ≤ |w s.1 (.input (ι u) i j) - w0 (.input (ι u) i j)| +
              |w0 (.input (ι u) i j) - w_tgt (.input u i j)| := abs_add_le _ _
        _ ≤ 0.72 * Real.log n + (1 / 4 : ℝ) * Real.log n := add_le_add h1 h2
        _ ≤ Real.log n := by linarith [hlog_nn]
    have hwBar_hid : ∀ (l : Fin (L - 1)) (u : Fin K_tilde) (i : Fin r) (j : Fin (r + 1)),
        |wBar_s (.hidden l u i j) - w_tgt (.hidden l u i j)| ≤ Real.log n := fun l u i j ↦ by
      have h1 : |w s.1 (.hidden l (ι u) i j) - w0 (.hidden l (ι u) i j)| ≤ 0.72 * Real.log n := by
        have hn1 := hdrift s.1 s.2.le
        have hc := PiLp.norm_apply_le (w s.1 - w0) (.hidden l (ι u) i j)
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using hc.trans hn1
      have h2 := (hι u).2 l i j
      have h2' : |subNetSlice (ι u) w0 (.hidden l 0 i j) - w_tgt (.hidden l u i j)| =
          |w0 (.hidden l (ι u) i j) - w_tgt (.hidden l u i j)| := rfl
      rw [h2'] at h2
      calc |w s.1 (.hidden l (ι u) i j) - w_tgt (.hidden l u i j)|
          = |(w s.1 (.hidden l (ι u) i j) - w0 (.hidden l (ι u) i j)) +
              (w0 (.hidden l (ι u) i j) - w_tgt (.hidden l u i j))| := by ring_nf
        _ ≤ |w s.1 (.hidden l (ι u) i j) - w0 (.hidden l (ι u) i j)| +
              |w0 (.hidden l (ι u) i j) - w_tgt (.hidden l u i j)| := abs_add_le _ _
        _ ≤ 0.72 * Real.log n + (1 / 4 : ℝ) * Real.log n := add_le_add h1 h2
        _ ≤ Real.log n := by linarith [hlog_nn]
    have hnet_eq (x : EuclideanSpace ℝ (Fin d)) :
        parallelDNN Real.sigmoid (wStar s.1) x =
          ∑ u : Fin K_tilde, w_tgt (.outer u) * parallelSubNet Real.sigmoid wBar_s u x := by
      rw [parallelDNN_def]
      have hsub_eq (k : Fin K_n) :
          wStar s.1 (.outer k) * parallelSubNet Real.sigmoid (wStar s.1) k x =
            (∑ u ∈ Finset.univ.filter (fun u : Fin K_tilde ↦ ι u = k), w_tgt (.outer u)) *
              parallelSubNet Real.sigmoid (w s.1) k x := by
        have hw_out_k : wStar s.1 (.outer k) =
            ∑ u ∈ Finset.univ.filter (fun u : Fin K_tilde ↦ ι u = k), w_tgt (.outer u) := by
          simp only [wStar, aStar, replaceOuter_apply, parallelOuterMask_outer, ↓reduceIte,
            step5AStar_outer]
        have hsub_c : parallelSubNet Real.sigmoid (wStar s.1) k x =
            parallelSubNet Real.sigmoid (w s.1) k x :=
          parallelSubNet_congr Real.sigmoid (fun _ _ ↦ by simp [wStar, replaceOuter_apply])
            (fun _ _ _ ↦ by simp [wStar, replaceOuter_apply]) x
        rw [hw_out_k, hsub_c]
      simp_rw [hsub_eq, sum_filter_embedding_mul ι (fun u ↦ w_tgt (.outer u))
        (fun k ↦ parallelSubNet Real.sigmoid (w s.1) k x)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      rw [← parallelSubNet_subNetSlice Real.sigmoid (w s.1) (ι u) x,
        ← parallelSubNet_subNetSlice Real.sigmoid wBar_s u x]
      exact parallelSubNet_congr (w := subNetSlice (ι u) (w s.1))
        (w' := subNetSlice u wBar_s) Real.sigmoid (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) x
    have hnet_bdd : ∀ x ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support,
        |parallelDNN Real.sigmoid (wStar s.1) x| ≤ β := fun x hx ↦ by
      rw [hnet_eq x]; exact hw_pert_bdd wBar_s hwBar_in hwBar_hid x hx
    let gStar_s : EuclideanSpace ℝ (Fin d) → ℝ :=
      truncBetaFun β (parallelDNN Real.sigmoid (wStar s.1))
    have hX_gmap : (fun i : Fin n ↦ (gmap (z i)).1.1) = X := by
      ext i j; exact congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u j)
        (coe_toXBox_of_mem hα0 (hsupp_box _ (hz.2.2 i)))
    have hY_gmap : (fun i : Fin n ↦ β * (gmap (z i)).2) = Y := by
      ext i; dsimp [gmap]; rw [mul_div_cancel₀ _ hβ_pos.ne', truncBeta_eq_self (hz.2.1 i)]
    have hg_div_s_eq : step5GDiv c3 α_X β L_n w0 aStar t_n s
        (fun i ↦ gmap (z i)) = gStar_s := by
      dsimp [step5GDiv, step5WStep, gStar_s, wStar, w, F]
      rw [hX_gmap, hY_gmap]
    have hemp_eq : offsetEmpExcessRisk z (clampedRegFn P m)
          (parallelDNN Real.sigmoid (wStar s.1)) =
        offsetEmpExcessRisk z (clampedRegFn P m) gStar_s := by
      rw [offsetEmpExcessRisk_of_ne_zero hn0, offsetEmpExcessRisk_of_ne_zero hn0]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [offsetExcessLoss_apply, gStar_s, truncBetaFun_apply,
        truncBeta_eq_self (hnet_bdd _ (hz.2.2 i))]
    have hstep5_2 : offsetEmpExcessRisk z (clampedRegFn P m) gStar_s -
        β ^ 2 * offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div (fun u ↦ gStar_s u.1 / β) ≤
        4 * β * E_emp := by
      have hdiv_eq := offsetEmpExcessRisk_div_eq P hα0 hβ_pos z hX_box gStar_s
      dsimp only [] at hdiv_eq
      rw [hdiv_eq]
      have hdiff := abs_emp_trunc_diff_le P hβ_pos.le z hz.2.1 hm_clamped_bdd gStar_s
      simp only [hn0, ↓reduceIte] at hdiff
      rw [abs_sub_comm] at hdiff
      exact (le_abs_self _).trans hdiff
    have hstep5_cov : β ^ 2 * offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div
          (fun u ↦ gStar_s u.1 / β) -
        2 * β ^ 2 * offsetPopExcessRisk P_div m_div (fun u ↦ gStar_s u.1 / β) ≤
        β ^ 2 * W_sup_z := by
      have hterm_le_sup : offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div
            (fun u ↦ gStar_s u.1 / β) -
          2 * offsetPopExcessRisk P_div m_div (fun u ↦ gStar_s u.1 / β) ≤ W_sup_z := by
        dsimp only [W_sup_z]; rw [Set.indicator_of_mem hz, step5SupTerm_def]
        refine (le_max_right (0 : ℝ) _).trans ?_
        rw [← hg_div_s_eq]
        exact Finset.le_sup' (f := fun s' ↦ max 0 (offsetEmpExcessRisk (fun i ↦ gmap (z i))
          m_div (fun u ↦ step5GDiv c3 α_X β L_n w0 aStar t_n s'
            (fun i ↦ gmap (z i)) u.1 / β) -
          2 * offsetPopExcessRisk P_div m_div
            (fun u ↦ step5GDiv c3 α_X β L_n w0 aStar t_n s'
              (fun i ↦ gmap (z i)) u.1 / β))) (Finset.mem_univ s)
      have hmul := mul_le_mul_of_nonneg_left hterm_le_sup (sq_nonneg β)
      linarith
    have hstep5_1 : 2 * β ^ 2 * offsetPopExcessRisk P_div m_div (fun u ↦ gStar_s u.1 / β) -
        2 * ∫ x : EuclideanSpace ℝ (Fin d), (gStar_s x - clampedRegFn P m x) ^ 2
          ∂(P.map Prod.fst) ≤ 8 * β * E_pop := by
      have hg_meas : Measurable gStar_s :=
        (continuous_truncBeta β).measurable.comp
          (contDiff_parallelDNN_x contDiff_sigmoid_top _).continuous.measurable
      have hg_bdd : ∀ x, |gStar_s x| ≤ β := fun x ↦ abs_truncBeta_le hβ_pos.le _
      have hs1 := step1_pop_trunc_error_le P hα0 hβ_pos hsupp
        (measurable_clampedRegFn P hm_meas) hm_clamped_bdd hg_meas hg_bdd
      dsimp only [] at hs1
      rw [abs_sub_comm] at hs1
      have hs1' : β ^ 2 * offsetPopExcessRisk P_div m_div (fun u ↦ gStar_s u.1 / β) -
          ∫ x : EuclideanSpace ℝ (Fin d), (gStar_s x - clampedRegFn P m x) ^ 2
            ∂(P.map Prod.fst) ≤ 4 * β * E_pop := (le_abs_self _).trans hs1
      linarith
    have hstep5_approx : ∫ x : EuclideanSpace ℝ (Fin d),
          (gStar_s x - clampedRegFn P m x) ^ 2 ∂(P.map Prod.fst) ≤ approxSup := by
      have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦ (gStar_s x - clampedRegFn P m x) ^ 2) =ᵐ[
          P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)]
          fun x ↦ ((∑ k : Fin K_tilde,
            w_tgt (.outer k) * parallelSubNet Real.sigmoid wBar_s k x) - m x) ^ 2 := by
        filter_upwards [Measure.support_mem_ae (μ := P.map
          (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _))] with x hx
        rw [clampedRegFn_def, Set.indicator_of_mem hx m]
        dsimp only [gStar_s]
        rw [truncBetaFun_apply, truncBeta_eq_self (hnet_bdd x hx), hnet_eq x]
      rw [integral_congr_ae hae]
      exact happrox_sup_ge wBar_s hwBar_in hwBar_hid
    rw [hF_split, hemp_eq]
    linarith
  have hU_nn : 0 ≤ c3 * ∑ k : Fin K_tilde, (w_tgt (.outer k)) ^ 2 +
      4 * β * E_emp + β ^ 2 * W_sup_z + 8 * β * E_pop + 2 * approxSup := by
    have h1 : 0 ≤ c3 * ∑ k : Fin K_tilde, (w_tgt (.outer k)) ^ 2 :=
      mul_nonneg hc3.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 : 0 ≤ 4 * β * E_emp :=
      mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have h3 : 0 ≤ β ^ 2 * W_sup_z := by
      refine mul_nonneg (sq_nonneg _) ?_
      dsimp only [W_sup_z]; rw [Set.indicator_of_mem hz, step5SupTerm_def]; dsimp only
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (⟨0, ht⟩ : Fin t_n)))
      exact le_max_left _ _
    have h4 : 0 ≤ 8 * β * E_pop :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)
    have h5 : 0 ≤ approxSup := by
      have hae_nn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin d),
          ((∑ k : Fin K_tilde, w_tgt (.outer k) * parallelSubNet Real.sigmoid w_tgt k x) -
            m x) ^ 2 ∂(P.map Prod.fst) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      exact hae_nn.trans (happrox_sup_ge w_tgt (fun _ _ _ ↦ by simp [hlog_nn])
        (fun _ _ _ _ ↦ by simp [hlog_nn]))
    linarith
  have hsum_terms : ∑ k ∈ Finset.range t_n, α_k k * (F (wStar (t_n - 1 - k)) - M_emp) ≤
      c3 * ∑ k : Fin K_tilde, (w_tgt (.outer k)) ^ 2 +
        4 * β * E_emp + β ^ 2 * W_sup_z + 8 * β * E_pop + 2 * approxSup := by
    calc ∑ k ∈ Finset.range t_n, α_k k * (F (wStar (t_n - 1 - k)) - M_emp)
        ≤ ∑ k ∈ Finset.range t_n, α_k k * (c3 * ∑ u : Fin K_tilde, (w_tgt (.outer u)) ^ 2 +
            4 * β * E_emp + β ^ 2 * W_sup_z + 8 * β * E_pop + 2 * approxSup) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hα_nn k)
          have hidx_lt : t_n - 1 - k < t_n := by have := Finset.mem_range.mp hk; omega
          exact hstep_uni ⟨t_n - 1 - k, hidx_lt⟩
      _ = (∑ k ∈ Finset.range t_n, α_k k) * (c3 * ∑ u : Fin K_tilde, (w_tgt (.outer u)) ^ 2 +
            4 * β * E_emp + β ^ 2 * W_sup_z + 8 * β * E_pop + 2 * approxSup) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * (c3 * ∑ u : Fin K_tilde, (w_tgt (.outer u)) ^ 2 +
            4 * β * E_emp + β ^ 2 * W_sup_z + 8 * β * E_pop + 2 * approxSup) :=
          mul_le_mul_of_nonneg_right hsum_α_le1 hU_nn
      _ = _ := one_mul _
  linarith [hest_le_F, hrec, hrec_first, h_sub_tel, hsum_terms]

end ParallelStep5Pointwise

end Papers.arxiv_2210_01443

end
