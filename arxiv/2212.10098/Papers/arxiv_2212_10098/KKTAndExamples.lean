module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shitong Wu, Wenhao Ye, Hao Wu, Huihui Wu,
   Wenyi Zhang, Bo Bai, "A Communication Optimal Transport Approach to the Computation of Rate
   Distortion Functions", arXiv:2212.10098 (v1), https://arxiv.org/abs/2212.10098. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10098.AlternatingSinkhorn

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# KKT Residual Verification, Global Optimality, and Bifurcation Benchmark

Formalizes Section IV-B (`Convergence Behaviour and Algorithm Verification`) and Section IV-C
(`Bifurcation Problems and Linear Segment Support`) of Wu, Ye, Wu, Wu, Zhang, and Bai
(`arXiv:2212.10098v1`):

- The four Karush–Kuhn–Tucker (KKT) absolute residual functionals $r_\psi, r_\phi, r_\lambda,
  r_\eta$ (Section IV-B, unnumbered display at line 640).
- Exact zero-residual characterizations (`kktResidualPsi_eq_zero_iff`, `kktResidualPhi_eq_zero_iff`,
  `kktResidualLambda_eq_zero_iff`, `kktResidualEta_eq_zero_iff`), primal CommOT feasibility of
  zero-residual Sinkhorn iterates (`isCommOTMatrixFeasible_of_kktResiduals_zero`), and global
  CommOT optimality (`commOTMatrixObj_le_of_kkt`).
- The $2 \times 3$ bifurcation benchmark source $p_X = (0.4, 0.6)$ and distortion matrix
  $d = \begin{pmatrix} 1 & 0 & 0.3 \\ 0 & 1 & 0.3 \end{pmatrix}$ (Section IV-C, line 705),
  proving vanishing of `commOTRateDistortion` and `rateDistortion` for $D \ge 0.3$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2212_10098

section KKTResiduals

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Dual column-marginal KKT residual
$r_\psi = \sum_{j=1}^N |\psi_j \sum_{i=1}^M K_{ij} \phi_i p_i - 1|$ (Section IV-B, line 640). -/
def kktResidualPsi (p : PMF X) (K : X → Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) : ℝ :=
  ∑ y : Y, |ψ y * ∑ x : X, K x y * φ x * (p x).toReal - 1|

@[simp]
lemma kktResidualPsi_apply (p : PMF X) (K : X → Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) :
    kktResidualPsi p K φ ψ =
      ∑ y : Y, |ψ y * ∑ x : X, K x y * φ x * (p x).toReal - 1| := by
  unfold kktResidualPsi; rfl

/-- Dual row-marginal KKT residual
$r_\phi = \sum_{i=1}^M |\phi_i \sum_{j=1}^N K_{ij} \psi_j r_j - 1|$ (Section IV-B, line 640). -/
def kktResidualPhi (K : X → Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) (r : Y → ℝ) : ℝ :=
  ∑ x : X, |φ x * ∑ y : Y, K x y * ψ y * r y - 1|

@[simp]
lemma kktResidualPhi_apply (K : X → Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) (r : Y → ℝ) :
    kktResidualPhi K φ ψ r =
      ∑ x : X, |φ x * ∑ y : Y, K x y * ψ y * r y - 1| := by
  unfold kktResidualPhi; rfl

/-- Complementary-slackness KKT residual
$r_\lambda = |\lambda (\sum_{i=1}^M \sum_{j=1}^N \phi_i \psi_j p_i r_j d_{ij} K_{ij} - D)|$
(Section IV-B, line 641). -/
def kktResidualLambda (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    (K : X → Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) (r : Y → ℝ) (lam : ℝ) : ℝ :=
  |lam * (∑ x : X, ∑ y : Y, φ x * ψ y * (p x).toReal * r y * d x y * K x y - D)|

@[simp]
lemma kktResidualLambda_apply (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    (K : X → Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) (r : Y → ℝ) (lam : ℝ) :
    kktResidualLambda p d D K φ ψ r lam =
      |lam * (∑ x : X, ∑ y : Y, φ x * ψ y * (p x).toReal * r y * d x y * K x y - D)| := by
  unfold kktResidualLambda; rfl

/-- Simplex-normalization KKT residual $r_\eta = |\sum_{j=1}^N r_j - 1|$
(Section IV-B, line 641). -/
def kktResidualEta (r : Y → ℝ) : ℝ :=
  |∑ y : Y, r y - 1|

@[simp]
lemma kktResidualEta_apply (r : Y → ℝ) :
    kktResidualEta r = |∑ y : Y, r y - 1| := by
  unfold kktResidualEta; rfl

theorem kktResidualPsi_nonneg (p : PMF X) (K : X → Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) :
    0 ≤ kktResidualPsi p K φ ψ :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem kktResidualPhi_nonneg (K : X → Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) (r : Y → ℝ) :
    0 ≤ kktResidualPhi K φ ψ r :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem kktResidualLambda_nonneg (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    (K : X → Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) (r : Y → ℝ) (lam : ℝ) :
    0 ≤ kktResidualLambda p d D K φ ψ r lam :=
  abs_nonneg _

theorem kktResidualEta_nonneg (r : Y → ℝ) : 0 ≤ kktResidualEta r :=
  abs_nonneg _

/-- Vanishing of $r_\psi$ characterizes exact column Sinkhorn scaling. -/
theorem kktResidualPsi_eq_zero_iff (p : PMF X) (K : X → Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) :
    kktResidualPsi p K φ ψ = 0 ↔
      ∀ y : Y, ψ y * ∑ x : X, K x y * φ x * (p x).toReal = 1 := by
  rw [kktResidualPsi_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [sub_eq_zero]

/-- Vanishing of $r_\phi$ characterizes exact row Sinkhorn scaling. -/
theorem kktResidualPhi_eq_zero_iff (K : X → Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) (r : Y → ℝ) :
    kktResidualPhi K φ ψ r = 0 ↔
      ∀ x : X, φ x * ∑ y : Y, K x y * ψ y * r y = 1 := by
  rw [kktResidualPhi_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [sub_eq_zero]

/-- Vanishing of $r_\lambda$ characterizes complementary slackness for the distortion constraint. -/
theorem kktResidualLambda_eq_zero_iff (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    (K : X → Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) (r : Y → ℝ) (lam : ℝ) :
    kktResidualLambda p d D K φ ψ r lam = 0 ↔
      lam = 0 ∨ ∑ x : X, ∑ y : Y, φ x * ψ y * (p x).toReal * r y * d x y * K x y = D := by
  rw [kktResidualLambda_apply, abs_eq_zero, mul_eq_zero, sub_eq_zero]

/-- Vanishing of $r_\eta$ characterizes simplex normalization $\sum_j r_j = 1$. -/
theorem kktResidualEta_eq_zero_iff (r : Y → ℝ) :
    kktResidualEta r = 0 ↔ ∑ y : Y, r y = 1 := by
  rw [kktResidualEta_apply, abs_eq_zero, sub_eq_zero]

/-- **Primal CommOT Feasibility from Vanishing KKT Residuals (Section IV-B)**:
If positive factors $(\phi, \psi, r)$ with kernel $K$ satisfy $r_\psi = r_\phi = r_\eta = 0$ and
distortion feasibility $\sum_{i,j} w_{ij} p_i d_{ij} \le D$, then
$w_{ij} = \phi_i K_{ij} \psi_j r_j$ and $r$ are primal-feasible for the CommOT problem (eq. (3)). -/
theorem isCommOTMatrixFeasible_of_kktResiduals_zero
    (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    {K : X → Y → ℝ} {φ : X → ℝ} {ψ : Y → ℝ} {r : Y → ℝ}
    (hK : ∀ x y, 0 ≤ K x y) (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ y, 0 ≤ ψ y) (hr : ∀ y, 0 ≤ r y)
    (hres_psi : kktResidualPsi p K φ ψ = 0)
    (hres_phi : kktResidualPhi K φ ψ r = 0)
    (hres_eta : kktResidualEta r = 0)
    (hdist : ∑ x : X, ∑ y : Y, (φ x * K x y * ψ y * r y) * (p x).toReal * d x y ≤ D) :
    IsCommOTMatrixFeasible p d D (fun x y ↦ φ x * K x y * ψ y * r y) r := by
  rw [kktResidualPsi_eq_zero_iff] at hres_psi
  rw [kktResidualPhi_eq_zero_iff] at hres_phi
  rw [kktResidualEta_eq_zero_iff] at hres_eta
  rw [isCommOTMatrixFeasible_iff]
  refine ⟨?_, hr, ?_, ?_, hdist, hres_eta⟩
  · intro x y
    exact mul_nonneg (mul_nonneg (mul_nonneg (hφ x) (hK x y)) (hψ y)) (hr y)
  · intro x
    exact (sinkhorn_row_equation_iff x).mpr (hres_phi x)
  · intro y
    by_cases hry : r y = 0
    · simp [hry]
    · exact (sinkhorn_col_equation_iff p hry).mpr (hres_psi y)

/-- **KKT Global Optimality Theorem for CommOT**:
Suppose $(w^*, r^*)$ is generated from dual variables $(\alpha, \beta, \lambda, \eta)$ via
$w^*_{ij} = \phi_i \mathrm{e}^{-\lambda d_{ij}} \psi_j r^*_j$ with $\lambda \ge 0$, $p_i > 0$,
$r^*_j > 0$, dual $r$-stationarity $\beta_j = \eta - 1$, vanishing KKT residuals
$r_\psi = r_\phi = r_\lambda = r_\eta = 0$, and distortion feasibility $D(p, w^*, d) \le D$.
Then $(w^*, r^*)$ achieves the global minimum of `commOTMatrixObj` over all CommOT-feasible
pairs `(w, r)`. -/
theorem commOTMatrixObj_le_of_kkt
    (p : PMF X) (d : X → Y → ℝ) (D : ℝ)
    {α : X → ℝ} {β : Y → ℝ} {lam eta : ℝ} {rStar : Y → ℝ}
    (hp : ∀ x : X, 0 < (p x).toReal)
    (hrStar : ∀ y : Y, 0 < rStar y)
    (hlam : 0 ≤ lam)
    (hbeta : ∀ y : Y, β y = eta - 1)
    (hres_psi : kktResidualPsi p (gibbsKernel d lam) (sinkhornPhi p α) (sinkhornPsi β) = 0)
    (hres_phi : kktResidualPhi (gibbsKernel d lam) (sinkhornPhi p α) (sinkhornPsi β) rStar = 0)
    (hres_lam :
      kktResidualLambda p d D (gibbsKernel d lam) (sinkhornPhi p α) (sinkhornPsi β) rStar lam = 0)
    (hres_eta : kktResidualEta rStar = 0)
    {w r} (hwr : IsCommOTMatrixFeasible p d D w r) :
    commOTMatrixObj p
        (fun x y ↦ sinkhornPhi p α x * gibbsKernel d lam x y * sinkhornPsi β y * rStar y)
        rStar ≤
      commOTMatrixObj p w r := by
  set φ := sinkhornPhi p α
  set ψ := sinkhornPsi β
  set K := gibbsKernel d lam
  set wStar : X → Y → ℝ := fun x y ↦ φ x * K x y * ψ y * rStar y
  rw [kktResidualPsi_eq_zero_iff] at hres_psi
  rw [kktResidualPhi_eq_zero_iff] at hres_phi
  rw [kktResidualLambda_eq_zero_iff] at hres_lam
  rw [kktResidualEta_eq_zero_iff] at hres_eta
  rw [isCommOTMatrixFeasible_iff] at hwr
  rcases hwr with ⟨hw_nonneg, _, hw_sum, hr_eq, hw_dist, hr_sum⟩
  have hlog_star : ∀ x y,
      Real.log (wStar x y) - Real.log (rStar y) =
        -α x / (p x).toReal - β y - lam * d x y - 1 := by
    intro x y
    have hprod_pos : 0 < φ x * K x y * ψ y :=
      mul_pos (mul_pos (sinkhornPhi_pos p α x) (gibbsKernel_pos d lam x y)) (sinkhornPsi_pos β y)
    have hlog : Real.log (wStar x y) - Real.log (rStar y) = Real.log (φ x * K x y * ψ y) := by
      change Real.log (φ x * K x y * ψ y * rStar y) - Real.log (rStar y) = _
      rw [Real.log_mul hprod_pos.ne' (hrStar y).ne', add_sub_cancel_right]
    rw [hlog]
    have hexp : φ x * K x y * ψ y = Real.exp (-α x / (p x).toReal - β y - lam * d x y - 1) := by
      dsimp only [φ, K, ψ]
      rw [sinkhornPhi_apply, gibbsKernel_apply, sinkhornPsi_apply,
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [neg_div]
      ring
    rw [hexp, Real.log_exp]
  have hpointwise : ∀ x y,
      (w x y * (p x).toReal) * (Real.log (w x y) - Real.log (r y)) -
        (w x y * (p x).toReal) * (Real.log (wStar x y) - Real.log (rStar y)) ≥
      w x y * (p x).toReal - (φ x * K x y * ψ y) * r y * (p x).toReal := by
    intro x y
    have hφKψ_pos : 0 < φ x * K x y * ψ y :=
      mul_pos (mul_pos (sinkhornPhi_pos p α x) (gibbsKernel_pos d lam x y)) (sinkhornPsi_pos β y)
    by_cases hw0 : w x y = 0
    · simp only [hw0, zero_mul, zero_sub]
      have hry_nonneg : 0 ≤ r y := by
        rw [← hr_eq y]
        exact Finset.sum_nonneg fun x' _ ↦ mul_nonneg (hw_nonneg x' y) ENNReal.toReal_nonneg
      linarith [mul_nonneg (mul_nonneg hφKψ_pos.le hry_nonneg) (hp x).le]
    · have hw_pos : 0 < w x y := lt_of_le_of_ne (hw_nonneg x y) (Ne.symm hw0)
      have hwp_pos : 0 < w x y * (p x).toReal := mul_pos hw_pos (hp x)
      have hr_pos : 0 < r y := by
        rw [← hr_eq y]
        exact lt_of_lt_of_le hwp_pos
          (Finset.single_le_sum (f := fun x' ↦ w x' y * (p x').toReal)
            (fun x' _ ↦ mul_nonneg (hw_nonneg x' y) ENNReal.toReal_nonneg) (Finset.mem_univ x))
      set u := (φ x * K x y * ψ y * r y) / w x y
      have hu_pos : 0 < u := div_pos (mul_pos hφKψ_pos hr_pos) hw_pos
      have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
      have hlog_expand :
          Real.log u =
            (Real.log (wStar x y) - Real.log (rStar y)) -
              (Real.log (w x y) - Real.log (r y)) := by
        have h1 : Real.log u =
            Real.log (φ x * K x y * ψ y) + Real.log (r y) - Real.log (w x y) := by
          dsimp only [u]
          rw [Real.log_div (mul_pos hφKψ_pos hr_pos).ne' hw_pos.ne',
            Real.log_mul hφKψ_pos.ne' hr_pos.ne']
        have h2 : Real.log (wStar x y) - Real.log (rStar y) = Real.log (φ x * K x y * ψ y) := by
          change Real.log (φ x * K x y * ψ y * rStar y) - Real.log (rStar y) = _
          rw [Real.log_mul hφKψ_pos.ne' (hrStar y).ne', add_sub_cancel_right]
        linarith
      rw [hlog_expand] at hlog_u
      have hmul := mul_le_mul_of_nonneg_left hlog_u hwp_pos.le
      have hu_mul : w x y * (p x).toReal * (u - 1) =
          (φ x * K x y * ψ y) * r y * (p x).toReal - w x y * (p x).toReal := by
        dsimp only [u]
        field_simp [hw_pos.ne']
      linarith
  have hsum_kl :
      0 ≤ commOTMatrixObj p w r -
        ∑ x : X, ∑ y : Y, (w x y * (p x).toReal) * (Real.log (wStar x y) - Real.log (rStar y)) := by
    rw [commOTMatrixObj_apply, ← Finset.sum_sub_distrib]
    have hge :
        ∑ x : X, ∑ y : Y,
          (w x y * (p x).toReal - (φ x * K x y * ψ y) * r y * (p x).toReal) ≤
        ∑ x : X, (∑ y : Y, (w x y * (p x).toReal) * (Real.log (w x y) - Real.log (r y)) -
          ∑ y : Y, (w x y * (p x).toReal) * (Real.log (wStar x y) - Real.log (rStar y))) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun y _ ↦ hpointwise x y
    have hzero :
        ∑ x : X, ∑ y : Y,
          (w x y * (p x).toReal - (φ x * K x y * ψ y) * r y * (p x).toReal) = 0 := by
      simp_rw [Finset.sum_sub_distrib]
      have hleft : ∑ x : X, ∑ y : Y, w x y * (p x).toReal = 1 := by
        rw [Finset.sum_comm]
        simp_rw [hr_eq]
        exact hr_sum
      have hright : ∑ x : X, ∑ y : Y, (φ x * K x y * ψ y) * r y * (p x).toReal = 1 := by
        rw [Finset.sum_comm]
        have hy : ∀ y : Y,
            ∑ x : X, (φ x * K x y * ψ y) * r y * (p x).toReal = r y := by
          intro y
          calc ∑ x : X, (φ x * K x y * ψ y) * r y * (p x).toReal
              = r y * (ψ y * ∑ x : X, K x y * φ x * (p x).toReal) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ ↦ by ring
            _ = r y * 1 := by rw [hres_psi y]
            _ = r y := mul_one _
        simp_rw [hy]
        exact hr_sum
      linarith
    linarith
  have heval_lin : ∀ (w' : X → Y → ℝ) (r' : Y → ℝ),
      (∀ x, ∑ y : Y, w' x y = 1) →
      (∀ y, ∑ x : X, w' x y * (p x).toReal = r' y) →
      (∑ y : Y, r' y = 1) →
      ∑ x : X, ∑ y : Y, (w' x y * (p x).toReal) * (Real.log (wStar x y) - Real.log (rStar y)) =
        -∑ x : X, α x - (eta - 1) -
          lam * (∑ x : X, ∑ y : Y, w' x y * (p x).toReal * d x y) - 1 := by
    intro w' r' hw'_row hr'_col hr'_sum
    have hterm : ∀ x y,
        (w' x y * (p x).toReal) * (Real.log (wStar x y) - Real.log (rStar y)) =
          -(α x * w' x y) - (eta - 1) * (w' x y * (p x).toReal) -
            lam * (w' x y * (p x).toReal * d x y) - w' x y * (p x).toReal := by
      intro x y
      rw [hlog_star x y, hbeta y]
      have hp_ne : (p x).toReal ≠ 0 := (hp x).ne'
      field_simp [hp_ne]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have s1 : ∑ x : X, ∑ y : Y, α x * w' x y = ∑ x : X, α x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.mul_sum, hw'_row x, mul_one]
    have s2 : ∑ x : X, ∑ y : Y, (eta - 1) * (w' x y * (p x).toReal) = eta - 1 := by
      rw [Finset.sum_comm]
      have hy : ∀ y : Y, ∑ x : X, (eta - 1) * (w' x y * (p x).toReal) = (eta - 1) * r' y := by
        intro y
        rw [← Finset.mul_sum, hr'_col y]
      simp_rw [hy, ← Finset.mul_sum, hr'_sum, mul_one]
    have s3 : ∑ x : X, ∑ y : Y, lam * (w' x y * (p x).toReal * d x y) =
        lam * ∑ x : X, ∑ y : Y, w' x y * (p x).toReal * d x y := by
      simp_rw [← Finset.mul_sum]
    have s4 : ∑ x : X, ∑ y : Y, w' x y * (p x).toReal = 1 := by
      rw [Finset.sum_comm]
      simp_rw [hr'_col]
      exact hr'_sum
    simp_rw [Finset.sum_neg_distrib]
    rw [s1, s2, s3, s4]
  have hwStar_row : ∀ x, ∑ y : Y, wStar x y = 1 :=
    fun x ↦ (sinkhorn_row_equation_iff x).mpr (hres_phi x)
  have hwStar_col : ∀ y, ∑ x : X, wStar x y * (p x).toReal = rStar y :=
    fun y ↦ (sinkhorn_col_equation_iff p (hrStar y).ne').mpr (hres_psi y)
  have h1 := heval_lin w r hw_sum hr_eq hr_sum
  have h2 := heval_lin wStar rStar hwStar_row hwStar_col hres_eta
  have hlam_ineq :
      lam * (∑ x : X, ∑ y : Y, w x y * (p x).toReal * d x y) ≤
        lam * (∑ x : X, ∑ y : Y, wStar x y * (p x).toReal * d x y) := by
    rcases hres_lam with rfl | hdist_eq
    · simp
    · have hstar_D : ∑ x : X, ∑ y : Y, wStar x y * (p x).toReal * d x y = D := by
        rw [← hdist_eq]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only [wStar]
        ring
      rw [hstar_D]
      exact mul_le_mul_of_nonneg_left hw_dist hlam
  change commOTMatrixObj p wStar rStar ≤ commOTMatrixObj p w r
  simp only [commOTMatrixObj_apply] at *
  linarith

end KKTResiduals

section BifurcationBenchmark

/-- Source probability mass function $p_X = (0.4, 0.6)$ for the $2 \times 3$ bifurcation
benchmark (Section IV-C, line 708). -/
def bifurcationSourcePMF : PMF (Fin 2) :=
  PMF.ofFintype
    (fun i : Fin 2 ↦ if i = 0 then ENNReal.ofReal (2 / 5) else ENNReal.ofReal (3 / 5))
    (by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)

@[simp]
theorem toReal_bifurcationSourcePMF_zero :
    (bifurcationSourcePMF 0).toReal = 2 / 5 := by
  simp only [bifurcationSourcePMF, PMF.ofFintype_apply, ↓reduceIte]
  rw [ENNReal.toReal_ofReal (by norm_num)]

@[simp]
theorem toReal_bifurcationSourcePMF_one :
    (bifurcationSourcePMF 1).toReal = 3 / 5 := by
  simp only [bifurcationSourcePMF, PMF.ofFintype_apply, one_ne_zero, ↓reduceIte]
  rw [ENNReal.toReal_ofReal (by norm_num)]

/-- Distortion matrix $d(x, \hat{x}) = \begin{pmatrix} 1 & 0 & 0.3 \\ 0 & 1 & 0.3 \end{pmatrix}$
for the $2 \times 3$ bifurcation benchmark (Section IV-C, line 705). -/
def bifurcationDistortion : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, 2 => 3 / 10
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 3 / 10

@[simp]
lemma bifurcationDistortion_zero_two : bifurcationDistortion 0 2 = 3 / 10 := by
  unfold bifurcationDistortion; rfl

@[simp]
lemma bifurcationDistortion_one_two : bifurcationDistortion 1 2 = 3 / 10 := by
  unfold bifurcationDistortion; rfl

/-- In the $2 \times 3$ bifurcation problem (Section IV-C, line 705), for any distortion
threshold $D \ge 0.3$, routing all source symbols to reproduction symbol $2$ achieves expected
distortion $0.3 \le D$ with zero mutual information, so both `rateDistortion` and
`commOTRateDistortion` vanish identically on $[0.3, +\infty)$. -/
theorem commOTRateDistortion_bifurcation_eq_zero_of_le {D : ℝ} (hD : 3 / 10 ≤ D) :
    commOTRateDistortion bifurcationSourcePMF bifurcationDistortion D = 0 := by
  rw [commOTRateDistortion_eq_rateDistortion]
  let W₀ : DiscreteChannel (Fin 2) (Fin 3) := fun _ ↦ PMF.pure 2
  have hdist : expectedDistortion bifurcationSourcePMF W₀ bifurcationDistortion = 3 / 10 := by
    rw [expectedDistortion_def, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [W₀, PMF.pure_apply]
    norm_num
  have hfeas : W₀ ∈ rdFeasibleChannels bifurcationSourcePMF bifurcationDistortion D := by
    rw [mem_rdFeasibleChannels_iff, hdist]
    exact hD
  have hsum1 : bifurcationSourcePMF 0 + bifurcationSourcePMF 1 = 1 := by
    simpa [Fin.sum_univ_two] using bifurcationSourcePMF.tsum_coe
  have hle : rateDistortion bifurcationSourcePMF bifurcationDistortion D ≤ 0 := by
    calc rateDistortion bifurcationSourcePMF bifurcationDistortion D
        ≤ channelMutualInfoNat bifurcationSourcePMF W₀ :=
          rateDistortion_le_of_mem_rdFeasibleChannels hfeas
      _ = 0 := by
          rw [channelMutualInfoNat_def, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
          simp [W₀, channelOutputPMF_apply_fintype, PMF.pure_apply, hsum1]
  exact le_antisymm hle (rateDistortion_nonneg ⟨W₀, hfeas⟩)

end BifurcationBenchmark

end Papers.arxiv_2212_10098
