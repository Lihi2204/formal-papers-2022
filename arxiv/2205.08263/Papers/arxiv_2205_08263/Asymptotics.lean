module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Kariminezhad, Soheil Gherekhloo,
Aydin Sezgin, "Contact-less Material Probing with Distributed Sensors: Joint Sensing and
Communication Optimization", arXiv:2205.08263 (v1), https://arxiv.org/abs/2205.08263.
Original paper copyright (c) 2022 Ali Kariminezhad, Soheil Gherekhloo, Aydin Sezgin,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2205_08263.Receivers

/-!
# Contact-less Material Probing: Asymptotic Analysis (Lemmas 2 and 3)

Formalization of Section VI (`\label{Sec:AsymAnalysis}`, Eq. (42), Lemma 2 `\label{Lemma_2}`, and
Lemma 3 `\label{Lemma_3}`) and Appendices B and C (`\label{App_2}`, Eqs.
(50)–(54)) of Ali Kariminezhad, Soheil Gherekhloo, and Aydin Sezgin, *Contact-less Material
Probing with Distributed Sensors: Joint Sensing and Communication Optimization*
(`arXiv:2205.08263v1`) in `namespace Papers.arxiv_2205_08263`.

## Main declarations

- **Mutual Coherence and Deterministic Lemma 2 (Section VI & Appendix B, Eqs. (42), (50)–(53))**:
  - `pairwiseCoherence`, `matrixCoherence` (Eq. (50)), `matrixCoherence_eq_zero_iff`,
    `avgChannelPower`, `empiricalChannelCorr`, `pairwiseCoherence_eq_empirical_sum` (Eq. (51)),
    `matrixCoherence_vmaciChannelVec_fin_one` ($K = 1, \mu = 1$), `tendsto_pairwiseCoherence_zero`,
    `tendsto_matrixCoherence_zero`.
- **Strong Law of Large Numbers Proof of Lemma 2 (`\label{Lemma_2}`, Appendix B `\label{App_2}`)**:
  - `sensorPowerTerm`, `sensorCrossTerm`, `avgChannelPower_vmaciChannelVec_eq_range_sum`,
    `empiricalChannelCorr_vmaciChannelVec_eq_range_sum`,
    `ae_tendsto_matrixCoherence_zero_of_iid`,
    `ae_tendsto_matrixCoherence_zero_of_sensorTuple_iid`.
- **Zero-Coherence Global Optimality of MRC and Colored-Noise Analysis (Lemma 3, Section VI &
  Appendix C, Eq. (54))**:
  - `isZeroForcingCombiner_self_of_matrixCoherence_eq_zero`,
    `interferenceVar_self_eq_zero_of_matrixCoherence_eq_zero`,
    `mrcInterferencePower_eq_zero_of_matrixCoherence_eq_zero` (Eq. (54)),
    `objectSinr_le_mrcCombiner_of_matrixCoherence_eq_zero`,
    `objectSinr_mrcCombiner_eq_mmseCombiner_of_matrixCoherence_eq_zero`,
    `objectSinr_le_whitenedMrcCombiner_of_whitened_orth`,
    `exists_zeroCoherence_mmse_sinr_gt_mrcCombiner`.

## Source correspondence

- Section VI & Appendix B, Lemma 2, Eqs. (42), (50)–(53):
  `pairwiseCoherence`, `matrixCoherence`, `avgChannelPower`, `empiricalChannelCorr`,
  `pairwiseCoherence_eq_empirical_sum`, `matrixCoherence_vmaciChannelVec_fin_one`,
  `tendsto_matrixCoherence_zero`, `sensorPowerTerm`, `sensorCrossTerm`,
  `avgChannelPower_vmaciChannelVec_eq_range_sum`,
  `empiricalChannelCorr_vmaciChannelVec_eq_range_sum`, `ae_tendsto_matrixCoherence_zero_of_iid`,
  `ae_tendsto_matrixCoherence_zero_of_sensorTuple_iid`.
- Section VI & Appendix C, Lemma 3, Eq. (54):
  `mrcInterferencePower_eq_zero_of_matrixCoherence_eq_zero`,
  `objectSinr_le_mrcCombiner_of_matrixCoherence_eq_zero`,
  `objectSinr_mrcCombiner_eq_mmseCombiner_of_matrixCoherence_eq_zero`,
  `objectSinr_le_whitenedMrcCombiner_of_whitened_orth`,
  `exists_zeroCoherence_mmse_sinr_gt_mrcCombiner`.

## Formalization notes

In Section VI (Lemma 3) and Appendix C (`\label{App_3}`, Eq. (54)), the paper
claims that unwhitened Maximum-Ratio Combining (`mrcCombiner`, $\mathbf{v}_j^{(\mathrm{MR})} =
\mathbf{w}_j$) is globally SINR-optimal whenever the VMACI channel matrix has zero mutual
coherence ($\mu(\mathbf{W}) = 0$). While $\mu(\mathbf{W}) = 0$ eliminates multi-object
interference for `mrcCombiner` (`mrcInterferencePower_eq_zero_of_matrixCoherence_eq_zero`), the
effective noise covariance $\boldsymbol{\Sigma}_n = \mathbf{A}_n + \sigma_{\mathrm{fc}}^2
\mathbf{I}_{KR}$ is colored across time slots with block eigenvalues
$\alpha_k \sigma_{n_k}^2 \|\mathbf{f}_k\|_2^2 + \sigma_{\mathrm{fc}}^2$. Under uniform active-slot
sensor noise eigenvalues, unwhitened `mrcCombiner` is indeed globally SINR-optimal and coincides
with `mmseCombiner` (`objectSinr_le_mrcCombiner_of_matrixCoherence_eq_zero`,
`objectSinr_mrcCombiner_eq_mmseCombiner_of_matrixCoherence_eq_zero`). Under heterogeneous
sensor-to-fusion-center channel norms, however, `exists_zeroCoherence_mmse_sinr_gt_mrcCombiner`
exhibits a strictly-nonzero $K = 2, R = 1, N = 2$ system with $\mu(\mathbf{W}) = 0$ in which
`mrcCombiner` achieves SINR $16/3$ while `mmseCombiner` achieves strictly higher SINR
($\ge 3600/649 > 16/3$). The sharp general colored-noise optimality result is
`objectSinr_le_whitenedMrcCombiner_of_whitened_orth`: whenever the channel vectors are
$\boldsymbol{\Sigma}_n^{-1}$-orthogonal, `whitenedMrcCombiner` ($\boldsymbol{\Sigma}_n^{-1}
\mathbf{w}_j$) is globally SINR-optimal over all linear combiners.
-/

@[expose] public section

namespace Papers.arxiv_2205_08263

open Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped ComplexOrder Topology InnerProductSpace ProbabilityTheory

/-! ### Section VI & Appendix B: Mutual Coherence and Asymptotic Orthogonality (Lemma 2) -/

/-- Pairwise normalized column correlation
$\frac{|\langle \mathbf{w}_i, \mathbf{w}_j\rangle|}{\|\mathbf{w}_i\|_2 \|\mathbf{w}_j\|_2}$
between columns $i$ and $j$ of the VMACI channel matrix $\mathbf{W} = [\mathbf{w}_1, \dots,
\mathbf{w}_N]$ (Eq. (50) in Appendix B of `arXiv:2205.08263v1`). -/
noncomputable def pairwiseCoherence {ι : Type*} [Fintype ι] {N : ℕ}
    (w : Fin N → EuclideanSpace ℂ ι) (i j : Fin N) : ℝ :=
  ‖⟪w i, w j⟫_ℂ‖ / (‖w i‖ * ‖w j‖)

/-- Definitional expansion of `pairwiseCoherence`. -/
theorem pairwiseCoherence_def {ι : Type*} [Fintype ι] {N : ℕ}
    (w : Fin N → EuclideanSpace ℂ ι) (i j : Fin N) :
    pairwiseCoherence w i j = ‖⟪w i, w j⟫_ℂ‖ / (‖w i‖ * ‖w j‖) := rfl

/-- Mutual coherence $\mu(\mathbf{W}) = \max_{i \neq j}
\frac{|\langle \mathbf{w}_i, \mathbf{w}_j\rangle|}{\|\mathbf{w}_i\|_2 \|\mathbf{w}_j\|_2}$
of the $N$-column channel matrix $\mathbf{W} = [\mathbf{w}_1, \dots, \mathbf{w}_N]$ (Eq. (50) in
Appendix B of `arXiv:2205.08263v1`), defined totally with baseline $0$ when $N \le 1$. -/
noncomputable def matrixCoherence {ι : Type*} [Fintype ι] {N : ℕ}
    (w : Fin N → EuclideanSpace ℂ ι) : ℝ :=
  (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)).fold max 0
    (fun p ↦ pairwiseCoherence w p.1 p.2)

/-- Definitional expansion of `matrixCoherence`. -/
theorem matrixCoherence_def {ι : Type*} [Fintype ι] {N : ℕ}
    (w : Fin N → EuclideanSpace ℂ ι) :
    matrixCoherence w =
      (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)).fold max 0
        (fun p ↦ pairwiseCoherence w p.1 p.2) := rfl

/-- Symmetry of `pairwiseCoherence`: exchanging indices $i$ and $j$ preserves the normalized column
correlation. -/
theorem pairwiseCoherence_comm {ι : Type*} [Fintype ι] {N : ℕ}
    (w : Fin N → EuclideanSpace ℂ ι) (i j : Fin N) :
    pairwiseCoherence w i j = pairwiseCoherence w j i := by
  rw [pairwiseCoherence, pairwiseCoherence, norm_inner_symm, mul_comm]

/-- Nonnegativity of `pairwiseCoherence`. -/
theorem pairwiseCoherence_nonneg {ι : Type*} [Fintype ι] {N : ℕ}
    (w : Fin N → EuclideanSpace ℂ ι) (i j : Fin N) :
    0 ≤ pairwiseCoherence w i j := by
  rw [pairwiseCoherence]; positivity

/-- Cauchy–Schwarz upper bound `pairwiseCoherence w i j ≤ 1`. -/
theorem pairwiseCoherence_le_one {ι : Type*} [Fintype ι] {N : ℕ}
    (w : Fin N → EuclideanSpace ℂ ι) (i j : Fin N) :
    pairwiseCoherence w i j ≤ 1 := by
  rw [pairwiseCoherence]
  by_cases h : ‖w i‖ * ‖w j‖ = 0
  · rw [h, div_zero]; exact zero_le_one
  · have hpos : 0 < ‖w i‖ * ‖w j‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm h)
    exact (div_le_one hpos).mpr (norm_inner_le_norm (w i) (w j))

/-- Self-correlation of any nonzero column vector $\mathbf{w}_i \neq 0$ equals $1$. -/
theorem pairwiseCoherence_self {ι : Type*} [Fintype ι] {N : ℕ}
    {w : Fin N → EuclideanSpace ℂ ι} {i : Fin N} (hw : w i ≠ 0) :
    pairwiseCoherence w i i = 1 := by
  rw [pairwiseCoherence, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq]
  have hnorm : ‖w i‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  exact div_self (mul_ne_zero hnorm hnorm)

/-- For nonzero columns $\mathbf{w}_i, \mathbf{w}_j \neq 0$, `pairwiseCoherence w i j = 0` if and
only if $\langle \mathbf{w}_i, \mathbf{w}_j\rangle = 0$. -/
theorem pairwiseCoherence_eq_zero_iff {ι : Type*} [Fintype ι] {N : ℕ}
    {w : Fin N → EuclideanSpace ℂ ι} {i j : Fin N} (hi : w i ≠ 0) (hj : w j ≠ 0) :
    pairwiseCoherence w i j = 0 ↔ ⟪w i, w j⟫_ℂ = 0 := by
  rw [pairwiseCoherence, div_eq_zero_iff, norm_eq_zero]
  have hmul : ‖w i‖ * ‖w j‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr hi) (norm_ne_zero_iff.mpr hj)
  tauto

/-- Upper-bound characterization of `matrixCoherence`: $\mu(\mathbf{W}) \le c$ if and only if
$0 \le c$ and every off-diagonal pair $i \neq j$ satisfies `pairwiseCoherence w i j ≤ c`. -/
theorem matrixCoherence_le_iff {ι : Type*} [Fintype ι] {N : ℕ}
    (w : Fin N → EuclideanSpace ℂ ι) {c : ℝ} :
    matrixCoherence w ≤ c ↔ 0 ≤ c ∧ ∀ i j : Fin N, i ≠ j → pairwiseCoherence w i j ≤ c := by
  rw [matrixCoherence, Finset.fold_max_le]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall]

/-- Nonnegativity of `matrixCoherence`. -/
theorem matrixCoherence_nonneg {ι : Type*} [Fintype ι] {N : ℕ}
    (w : Fin N → EuclideanSpace ℂ ι) : 0 ≤ matrixCoherence w :=
  ((matrixCoherence_le_iff w).mp le_rfl).1

/-- For every off-diagonal pair $i \neq j$, `pairwiseCoherence w i j ≤ matrixCoherence w`. -/
theorem pairwiseCoherence_le_matrixCoherence {ι : Type*} [Fintype ι] {N : ℕ}
    (w : Fin N → EuclideanSpace ℂ ι) {i j : Fin N} (hij : i ≠ j) :
    pairwiseCoherence w i j ≤ matrixCoherence w :=
  ((matrixCoherence_le_iff w).mp le_rfl).2 i j hij

/-- The mutual coherence satisfies $\mu(\mathbf{W}) \le 1$. -/
theorem matrixCoherence_le_one {ι : Type*} [Fintype ι] {N : ℕ}
    (w : Fin N → EuclideanSpace ℂ ι) : matrixCoherence w ≤ 1 :=
  (matrixCoherence_le_iff w).mpr ⟨zero_le_one, fun i j _ ↦ pairwiseCoherence_le_one w i j⟩

/-- When $N \le 1$, there are no off-diagonal column pairs and `matrixCoherence` is zero. -/
theorem matrixCoherence_of_subsingleton {ι : Type*} [Fintype ι] {N : ℕ}
    [Subsingleton (Fin N)] (w : Fin N → EuclideanSpace ℂ ι) : matrixCoherence w = 0 := by
  refine le_antisymm ?_ (matrixCoherence_nonneg w)
  exact (matrixCoherence_le_iff w).mpr ⟨le_rfl, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩

/-- For a channel matrix with nonzero columns ($\mathbf{w}_i \neq 0$ for all $i$), the mutual
coherence vanishes ($\mu(\mathbf{W}) = 0$) if and only if the columns are pairwise orthogonal
($\langle \mathbf{w}_i, \mathbf{w}_j\rangle = 0$ for all $i \neq j$, Appendix B line 550 and
Appendix C line 569). -/
theorem matrixCoherence_eq_zero_iff {ι : Type*} [Fintype ι] {N : ℕ}
    {w : Fin N → EuclideanSpace ℂ ι} (hw : ∀ i, w i ≠ 0) :
    matrixCoherence w = 0 ↔ ∀ i j : Fin N, i ≠ j → ⟪w i, w j⟫_ℂ = 0 := by
  rw [le_antisymm_iff, and_iff_left (matrixCoherence_nonneg w), matrixCoherence_le_iff]
  simp only [le_refl, true_and]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · exact (pairwiseCoherence_eq_zero_iff (hw i) (hw j)).mp
      (le_antisymm (h i j hij) (pairwiseCoherence_nonneg w i j))
  · rw [(pairwiseCoherence_eq_zero_iff (hw i) (hw j)).mpr (h i j hij)]

/-- Empirical average channel power $\gamma_i = \frac{\mathbf{w}_i^H \mathbf{w}_i}{K R} =
\frac{\|\mathbf{w}_i\|_2^2}{K R}$ per space-time observation dimension (Appendix B, line 556 of
`arXiv:2205.08263v1`). -/
noncomputable def avgChannelPower {K R : ℕ} (w_i : EuclideanSpace ℂ (Fin K × Fin R)) : ℝ :=
  ‖w_i‖ ^ 2 / (K * R : ℝ)

/-- Definitional expansion of `avgChannelPower`. -/
theorem avgChannelPower_def {K R : ℕ} (w_i : EuclideanSpace ℂ (Fin K × Fin R)) :
    avgChannelPower w_i = ‖w_i‖ ^ 2 / (K * R : ℝ) := rfl

/-- Nonnegativity of `avgChannelPower`. -/
theorem avgChannelPower_nonneg {K R : ℕ} (w_i : EuclideanSpace ℂ (Fin K × Fin R)) :
    0 ≤ avgChannelPower w_i := by
  rw [avgChannelPower]; positivity

/-- For $K > 0, R > 0$, and $\mathbf{w}_i \neq 0$, the empirical average channel power satisfies
$\gamma_i > 0$ (Appendix B, line 556). -/
theorem avgChannelPower_pos {K R : ℕ} (hK : 0 < K) (hR : 0 < R)
    {w_i : EuclideanSpace ℂ (Fin K × Fin R)} (hw : w_i ≠ 0) : 0 < avgChannelPower w_i := by
  rw [avgChannelPower]; have : 0 < ‖w_i‖ := norm_pos_iff.mpr hw; positivity

/-- Recovering the column Euclidean norm $\|\mathbf{w}_i\|_2 = \sqrt{K R}\,\sqrt{\gamma_i}$ from
`avgChannelPower` when $K > 0$ and $R > 0$. -/
theorem norm_eq_sqrt_mul_sqrt_avgChannelPower {K R : ℕ} (hK : 0 < K) (hR : 0 < R)
    (w_i : EuclideanSpace ℂ (Fin K × Fin R)) :
    ‖w_i‖ = Real.sqrt (K * R : ℝ) * Real.sqrt (avgChannelPower w_i) := by
  have hKR : (0 : ℝ) < (K * R : ℝ) := by positivity
  rw [avgChannelPower, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr hKR).ne']

/-- Empirical cross-correlation $\frac{1}{K R} \sum_{l=1}^{K R} w_{i l}^* w_{j l}$ between two
VMACI channel vectors $\mathbf{w}_i, \mathbf{w}_j \in \mathbb{C}^{K \times R}$ (Appendix B,
Eqs. (51)–(52) of `arXiv:2205.08263v1`). -/
noncomputable def empiricalChannelCorr {K R : ℕ}
    (w_i w_j : EuclideanSpace ℂ (Fin K × Fin R)) : ℂ :=
  (∑ kr : Fin K × Fin R, star (w_i kr) * w_j kr) / (K * R : ℂ)

/-- Definitional expansion of `empiricalChannelCorr`. -/
theorem empiricalChannelCorr_def {K R : ℕ} (w_i w_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    empiricalChannelCorr w_i w_j =
      (∑ kr : Fin K × Fin R, star (w_i kr) * w_j kr) / (K * R : ℂ) := rfl

/-- The inner product $\langle \mathbf{w}_i, \mathbf{w}_j\rangle$ equals the componentwise sum
$\sum_{l=1}^{K R} w_{i l}^* w_{j l}$. -/
theorem inner_eq_sum_star_mul {K R : ℕ} (w_i w_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    ⟪w_i, w_j⟫_ℂ = ∑ kr : Fin K × Fin R, star (w_i kr) * w_j kr := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun kr _ ↦ by
    simp only [RCLike.inner_apply, ← Complex.star_def, mul_comm]

/-- Self empirical correlation equals `avgChannelPower`:
$\frac{1}{K R} \sum_{l=1}^{K R} w_{i l}^* w_{i l} = \gamma_i$. -/
theorem empiricalChannelCorr_self {K R : ℕ} (w_i : EuclideanSpace ℂ (Fin K × Fin R)) :
    empiricalChannelCorr w_i w_i = (avgChannelPower w_i : ℂ) := by
  rw [empiricalChannelCorr, ← inner_eq_sum_star_mul, inner_self_eq_norm_sq_to_K, avgChannelPower]
  push_cast; rfl

/-- Appendix B normalized empirical sum identity (Eq. (51) of `arXiv:2205.08263v1`): for $K > 0$
and $R > 0$,
$\frac{|\langle \mathbf{w}_i, \mathbf{w}_j\rangle|}{\|\mathbf{w}_i\|_2 \|\mathbf{w}_j\|_2} =
\frac{1}{K R \sqrt{\gamma_i \gamma_j}} \left|\sum_{l=1}^{K R} w_{i l}^* w_{j l}\right|$. -/
theorem pairwiseCoherence_eq_empirical_sum {K R N : ℕ} (hK : 0 < K) (hR : 0 < R)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)) (i j : Fin N) :
    pairwiseCoherence w i j =
      ‖∑ kr : Fin K × Fin R, star (w i kr) * w j kr‖ /
        ((K * R : ℝ) * Real.sqrt (avgChannelPower (w i) * avgChannelPower (w j))) := by
  have hKR : (0 : ℝ) ≤ (K * R : ℝ) := by positivity
  rw [pairwiseCoherence, inner_eq_sum_star_mul,
    norm_eq_sqrt_mul_sqrt_avgChannelPower hK hR (w i),
    norm_eq_sqrt_mul_sqrt_avgChannelPower hK hR (w j)]
  have hden :
      Real.sqrt (K * R : ℝ) * Real.sqrt (avgChannelPower (w i)) *
          (Real.sqrt (K * R : ℝ) * Real.sqrt (avgChannelPower (w j))) =
        (K * R : ℝ) * Real.sqrt (avgChannelPower (w i) * avgChannelPower (w j)) := by
    calc
      Real.sqrt (K * R : ℝ) * Real.sqrt (avgChannelPower (w i)) *
          (Real.sqrt (K * R : ℝ) * Real.sqrt (avgChannelPower (w j)))
        = (Real.sqrt (K * R : ℝ) * Real.sqrt (K * R : ℝ)) *
            (Real.sqrt (avgChannelPower (w i)) * Real.sqrt (avgChannelPower (w j))) := by ring
      _ = (K * R : ℝ) * Real.sqrt (avgChannelPower (w i) * avgChannelPower (w j)) := by
        rw [Real.mul_self_sqrt hKR, ← Real.sqrt_mul (avgChannelPower_nonneg (w i))]
  rw [hden]

/-- Normalized cross-correlation representation of `pairwiseCoherence` (Eqs. (51)–(52) in
Appendix B of `arXiv:2205.08263v1`): for $K > 0$ and $R > 0$,
$\frac{|\langle \mathbf{w}_i, \mathbf{w}_j\rangle|}{\|\mathbf{w}_i\|_2 \|\mathbf{w}_j\|_2} =
\frac{|\mathrm{empiricalChannelCorr}(\mathbf{w}_i, \mathbf{w}_j)|}{\sqrt{\gamma_i \gamma_j}}$. -/
theorem pairwiseCoherence_eq_norm_empiricalChannelCorr_div {K R N : ℕ}
    (hK : 0 < K) (hR : 0 < R)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)) (i j : Fin N) :
    pairwiseCoherence w i j =
      ‖empiricalChannelCorr (w i) (w j)‖ /
        Real.sqrt (avgChannelPower (w i) * avgChannelPower (w j)) := by
  have hKR : (0 : ℝ) ≤ (K * R : ℝ) := by positivity
  rw [pairwiseCoherence_eq_empirical_sum hK hR, empiricalChannelCorr, norm_div]
  have hnorm_KR : ‖(K * R : ℂ)‖ = (K * R : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_of_nonneg hKR]
  rw [hnorm_KR, div_div]

/-- For a single sensor ($K = 1$) and arbitrary fusion-center antenna count $R$, every VMACI
channel vector $\mathbf{w}_i$ is a scalar multiple $(\sqrt{\alpha_0} g_{i, 0}) \mathbf{f}_0$ of the
single sensor-to-fusion-center channel vector $\mathbf{f}_0$ (Appendix B, line 561). -/
theorem vmaciChannelVec_fin_one_eq_smul {R : ℕ}
    (α : Fin 1 → ℝ) (g_i : Fin 1 → ℂ) (f : Fin 1 → EuclideanSpace ℂ (Fin R)) :
    vmaciChannelVec α g_i f = ((Real.sqrt (α 0) : ℂ) * g_i 0) • stackSpaceTime f := by
  ext ⟨k, r⟩; fin_cases k
  simp [vmaciChannelVec_apply, stackSpaceTime_apply, mul_assoc]

/-- **Single-Sensor Full Correlation ($K = 1$)** (Appendix B, line 561 of `arXiv:2205.08263v1`):
when $K = 1$, for any number of fusion-center antennas $R \ge 1$, if $\alpha_0 > 0$,
$g_{i, 0} \neq 0$, $g_{j, 0} \neq 0$, and $\mathbf{f}_0 \neq 0$, the channel vectors $\mathbf{w}_i$
and $\mathbf{w}_j$ are collinear and have unit pairwise correlation
`pairwiseCoherence w i j = 1`. -/
theorem pairwiseCoherence_vmaciChannelVec_fin_one {R N : ℕ}
    {α : Fin 1 → ℝ} (hα : 0 < α 0)
    {g : Fin N → Fin 1 → ℂ} {f : Fin 1 → EuclideanSpace ℂ (Fin R)} (hf : f 0 ≠ 0)
    {i j : Fin N} (hgi : g i 0 ≠ 0) (hgj : g j 0 ≠ 0) :
    pairwiseCoherence (fun m ↦ vmaciChannelVec α (g m) f) i j = 1 := by
  rw [pairwiseCoherence, vmaciChannelVec_fin_one_eq_smul α (g i) f,
    vmaciChannelVec_fin_one_eq_smul α (g j) f, inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_mul, norm_mul, RCLike.norm_conj, norm_pow,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), norm_smul, norm_smul]
  have hf_stack : stackSpaceTime f ≠ 0 := fun h0 ↦
    hf (by ext r; exact congrFun (congrArg WithLp.ofLp h0) (0, r))
  have hnorm_f : ‖stackSpaceTime f‖ ≠ 0 := norm_ne_zero_iff.mpr hf_stack
  have hci : ‖(Real.sqrt (α 0) : ℂ) * g i 0‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hα).ne') hgi)
  have hcj : ‖(Real.sqrt (α 0) : ℂ) * g j 0‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hα).ne') hgj)
  have hnum :
      ‖(Real.sqrt (α 0) : ℂ) * g i 0‖ *
          (‖(Real.sqrt (α 0) : ℂ) * g j 0‖ * ‖stackSpaceTime f‖ ^ 2) =
        ‖(Real.sqrt (α 0) : ℂ) * g i 0‖ * ‖stackSpaceTime f‖ *
          (‖(Real.sqrt (α 0) : ℂ) * g j 0‖ * ‖stackSpaceTime f‖) := by ring
  rw [hnum]
  exact div_self (mul_ne_zero (mul_ne_zero hci hnorm_f) (mul_ne_zero hcj hnorm_f))

/-- **Single-Sensor Unit Matrix Coherence ($K = 1, N \ge 2$)** (Appendix B, line 561 of
`arXiv:2205.08263v1`): with a single sensor $K = 1$ and $N \ge 2$ active objects, the mutual
coherence of $\mathbf{W}$ is identically $1$ regardless of how large the fusion-center antenna array
size $R$ is. -/
theorem matrixCoherence_vmaciChannelVec_fin_one {R N : ℕ} (hN : 1 < N)
    {α : Fin 1 → ℝ} (hα : 0 < α 0)
    {g : Fin N → Fin 1 → ℂ} (hg : ∀ i, g i 0 ≠ 0)
    {f : Fin 1 → EuclideanSpace ℂ (Fin R)} (hf : f 0 ≠ 0) :
    matrixCoherence (fun m ↦ vmaciChannelVec α (g m) f) = 1 := by
  apply le_antisymm (matrixCoherence_le_one _)
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  calc
    (1 : ℝ) = pairwiseCoherence (fun m ↦ vmaciChannelVec α (g m) f) i₀ i₁ :=
      (pairwiseCoherence_vmaciChannelVec_fin_one hα hf (hg i₀) (hg i₁)).symm
    _ ≤ matrixCoherence (fun m ↦ vmaciChannelVec α (g m) f) :=
      pairwiseCoherence_le_matrixCoherence _ hne

/-- **Lemma 2 (Pairwise Form)**: As the number of sensors grows ($n \to \infty$), if the empirical
average channel powers $\gamma_{n, i}$ and $\gamma_{n, j}$ converge to positive limits
$\bar{\gamma}_i, \bar{\gamma}_j > 0$ and the empirical cross-correlation
$\frac{1}{K_n R_n} \sum_{l=1}^{K_n R_n} w_{n, i l}^* w_{n, j l}$ converges to $0$ (Eqs. (52)–(53)
of `arXiv:2205.08263v1`), the pairwise column correlation `pairwiseCoherence (w n) i j` converges
to $0$. -/
theorem tendsto_pairwiseCoherence_zero {N : ℕ}
    (K R : ℕ → ℕ) (hK : ∀ n, 0 < K n) (hR : ∀ n, 0 < R n)
    (w : (n : ℕ) → Fin N → EuclideanSpace ℂ (Fin (K n) × Fin (R n)))
    {γ_bar : Fin N → ℝ} (i j : Fin N)
    (hγ_pos_i : 0 < γ_bar i) (hγ_pos_j : 0 < γ_bar j)
    (hγ_i : Tendsto (fun n ↦ avgChannelPower (w n i)) atTop (nhds (γ_bar i)))
    (hγ_j : Tendsto (fun n ↦ avgChannelPower (w n j)) atTop (nhds (γ_bar j)))
    (hcorr : Tendsto (fun n ↦ empiricalChannelCorr (w n i) (w n j)) atTop (nhds 0)) :
    Tendsto (fun n ↦ pairwiseCoherence (w n) i j) atTop (nhds 0) := by
  have hfun :
      (fun n ↦ pairwiseCoherence (w n) i j) =
        fun n ↦ ‖empiricalChannelCorr (w n i) (w n j)‖ /
          Real.sqrt (avgChannelPower (w n i) * avgChannelPower (w n j)) := by
    ext n; exact pairwiseCoherence_eq_norm_empiricalChannelCorr_div (hK n) (hR n) (w n) i j
  rw [hfun]
  have hlim_den :
      Tendsto (fun n ↦ Real.sqrt (avgChannelPower (w n i) * avgChannelPower (w n j)))
        atTop (nhds (Real.sqrt (γ_bar i * γ_bar j))) :=
    (Real.continuous_sqrt.tendsto _).comp (hγ_i.mul hγ_j)
  have hden_ne : Real.sqrt (γ_bar i * γ_bar j) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hγ_pos_i hγ_pos_j)).ne'
  have hlim_num : Tendsto (fun n ↦ ‖empiricalChannelCorr (w n i) (w n j)‖) atTop (nhds 0) := by
    simpa only [norm_zero] using hcorr.norm
  have hdiv := hlim_num.div hlim_den hden_ne
  rwa [zero_div] at hdiv

/-- **Lemma 2 (`\label{Lemma_2}`, Section VI and Appendix B `\label{App_2}`)**: For a fixed number
of objects $N$, as the number of sensors goes to infinity ($n \to \infty$), if each column's
empirical average channel power $\gamma_{n, i}$ converges to a positive limit $\bar{\gamma}_i > 0$
and every off-diagonal empirical cross-correlation converges to $0$ (Eqs. (52)–(53)), then the
mutual coherence $\mu(\mathbf{W}_n)$ of the VMACI channel matrix converges to $0$. -/
theorem tendsto_matrixCoherence_zero {N : ℕ}
    (K R : ℕ → ℕ) (hK : ∀ n, 0 < K n) (hR : ∀ n, 0 < R n)
    (w : (n : ℕ) → Fin N → EuclideanSpace ℂ (Fin (K n) × Fin (R n)))
    {γ_bar : Fin N → ℝ} (hγ_pos : ∀ i, 0 < γ_bar i)
    (hγ : ∀ i, Tendsto (fun n ↦ avgChannelPower (w n i)) atTop (nhds (γ_bar i)))
    (hcorr : ∀ i j, i ≠ j →
      Tendsto (fun n ↦ empiricalChannelCorr (w n i) (w n j)) atTop (nhds 0)) :
    Tendsto (fun n ↦ matrixCoherence (w n)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpair :
      ∀ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
        ∀ᶠ n in atTop, pairwiseCoherence (w n) p.1 p.2 ≤ ε / 2 := by
    intro ⟨i, j⟩ hp
    rw [Finset.mem_filter] at hp
    have ht := tendsto_pairwiseCoherence_zero K R hK hR w i j
      (hγ_pos i) (hγ_pos j) (hγ i) (hγ j) (hcorr i j hp.2)
    exact (ht.eventually (Iio_mem_nhds (half_pos hε))).mono fun _ hn ↦ hn.le
  rw [← Filter.eventually_all_finset] at hpair
  rcases Filter.eventually_atTop.mp hpair with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (matrixCoherence_nonneg (w n))]
  have hle : matrixCoherence (w n) ≤ ε / 2 :=
    (matrixCoherence_le_iff _).mpr ⟨(half_pos hε).le, fun i j hij ↦
      hN₀ n hn (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)⟩
  linarith

/-! ### Strong Law of Large Numbers Proof of Lemma 2 (Appendix B, Eqs. (51)–(53)) -/

/-- Per-sensor squared channel power contribution $\alpha_k |g_{i k}|^2 \|\mathbf{f}_k\|_2^2$
for object $i$ and sensor $k$ in the random VMACI channel model (Appendix B of
`arXiv:2205.08263v1`). -/
noncomputable def sensorPowerTerm {Ω : Type*} {R N : ℕ}
    (α : ℕ → Ω → ℝ) (g : Fin N → ℕ → Ω → ℂ)
    (f : ℕ → Ω → EuclideanSpace ℂ (Fin R)) (i : Fin N) (k : ℕ) (ω : Ω) : ℝ :=
  α k ω * ‖g i k ω‖ ^ 2 * ‖f k ω‖ ^ 2

/-- Definitional expansion of `sensorPowerTerm`. -/
theorem sensorPowerTerm_def {Ω : Type*} {R N : ℕ}
    (α : ℕ → Ω → ℝ) (g : Fin N → ℕ → Ω → ℂ)
    (f : ℕ → Ω → EuclideanSpace ℂ (Fin R)) (i : Fin N) (k : ℕ) (ω : Ω) :
    sensorPowerTerm α g f i k ω = α k ω * ‖g i k ω‖ ^ 2 * ‖f k ω‖ ^ 2 := rfl

/-- Per-sensor cross-correlation contribution $\alpha_k g_{i k}^* g_{j k} \|\mathbf{f}_k\|_2^2$
between objects $i$ and $j$ at sensor $k$ (Appendix B, Eqs. (51)–(53) of `arXiv:2205.08263v1`). -/
noncomputable def sensorCrossTerm {Ω : Type*} {R N : ℕ}
    (α : ℕ → Ω → ℝ) (g : Fin N → ℕ → Ω → ℂ)
    (f : ℕ → Ω → EuclideanSpace ℂ (Fin R)) (i j : Fin N) (k : ℕ) (ω : Ω) : ℂ :=
  (α k ω : ℂ) * star (g i k ω) * g j k ω * (‖f k ω‖ ^ 2 : ℂ)

/-- Definitional expansion of `sensorCrossTerm`. -/
theorem sensorCrossTerm_def {Ω : Type*} {R N : ℕ}
    (α : ℕ → Ω → ℝ) (g : Fin N → ℕ → Ω → ℂ)
    (f : ℕ → Ω → EuclideanSpace ℂ (Fin R)) (i j : Fin N) (k : ℕ) (ω : Ω) :
    sensorCrossTerm α g f i j k ω =
      (α k ω : ℂ) * star (g i k ω) * g j k ω * (‖f k ω‖ ^ 2 : ℂ) := rfl

/-- Exact finite-sum identity relating `avgChannelPower` of the $(n + 1)$-sensor random VMACI
channel vector to the sample mean of `sensorPowerTerm` over `Finset.range (n + 1)`. -/
theorem avgChannelPower_vmaciChannelVec_eq_range_sum {Ω : Type*} {R N : ℕ}
    (α : ℕ → Ω → ℝ) (g : Fin N → ℕ → Ω → ℂ)
    (f : ℕ → Ω → EuclideanSpace ℂ (Fin R)) (i : Fin N) (n : ℕ) (ω : Ω)
    (hα : ∀ k, 0 ≤ α k ω) :
    avgChannelPower
        (vmaciChannelVec (fun k : Fin (n + 1) ↦ α k ω)
          (fun k ↦ g i k ω) (fun k ↦ f k ω)) =
      (1 / (R : ℝ)) *
        ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), sensorPowerTerm α g f i k ω) := by
  rw [avgChannelPower_def, norm_sq_vmaciChannelVec (fun k ↦ hα k.1)]
  have hsum :
      (∑ k : Fin (n + 1), α k ω * ‖g i k ω‖ ^ 2 * ‖f k ω‖ ^ 2) =
        ∑ k ∈ Finset.range (n + 1), sensorPowerTerm α g f i k ω :=
    Fin.sum_univ_eq_sum_range (fun k ↦ sensorPowerTerm α g f i k ω) (n + 1)
  rw [hsum, div_eq_mul_inv, mul_inv]
  push_cast
  ring

/-- Exact finite-sum identity relating `empiricalChannelCorr` of $(n + 1)$-sensor random VMACI
channel vectors to the sample mean of `sensorCrossTerm` over `Finset.range (n + 1)`. -/
theorem empiricalChannelCorr_vmaciChannelVec_eq_range_sum {Ω : Type*} {R N : ℕ}
    (α : ℕ → Ω → ℝ) (g : Fin N → ℕ → Ω → ℂ)
    (f : ℕ → Ω → EuclideanSpace ℂ (Fin R)) (i j : Fin N) (n : ℕ) (ω : Ω)
    (hα : ∀ k, 0 ≤ α k ω) :
    empiricalChannelCorr
        (vmaciChannelVec (fun k : Fin (n + 1) ↦ α k ω)
          (fun k ↦ g i k ω) (fun k ↦ f k ω))
        (vmaciChannelVec (fun k : Fin (n + 1) ↦ α k ω)
          (fun k ↦ g j k ω) (fun k ↦ f k ω)) =
      (1 / (R : ℂ)) *
        (((n + 1 : ℝ)⁻¹ : ℝ) • ∑ k ∈ Finset.range (n + 1), sensorCrossTerm α g f i j k ω) := by
  rw [empiricalChannelCorr_def, ← inner_eq_sum_star_mul,
    inner_vmaciChannelVec (fun k ↦ hα k.1)]
  have hsum :
      (∑ k : Fin (n + 1),
          (α k ω : ℂ) * star (g i k ω) * g j k ω * (‖f k ω‖ ^ 2 : ℂ)) =
        ∑ k ∈ Finset.range (n + 1), sensorCrossTerm α g f i j k ω :=
    Fin.sum_univ_eq_sum_range (fun k ↦ sensorCrossTerm α g f i j k ω) (n + 1)
  rw [hsum, Complex.real_smul, div_eq_mul_inv, mul_inv]
  push_cast
  ring

/-- **Lemma 2 (Probabilistic Strong Law of Large Numbers Form, Appendix B
`\label{App_2}`, Eqs. (51)–(53))**: On any probability space $(\Omega, P)$ with fixed object count
$N$ and fusion-center antenna count $R > 0$, if the per-sensor power terms `sensorPowerTerm` are
pairwise independent, identically distributed, integrable, and have strictly positive expectation,
while the off-diagonal per-sensor cross terms `sensorCrossTerm` ($i \neq j$) are pairwise
independent, identically distributed, integrable, and have zero expectation (Eq. (53)), then the
mutual coherence $\mu(\mathbf{W}_{n + 1})$ of the random VMACI channel matrix converges to $0$
almost surely as $n \to \infty$ (via `ProbabilityTheory.strong_law_ae`). -/
theorem ae_tendsto_matrixCoherence_zero_of_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R N : ℕ} (hR : 0 < R)
    (α : ℕ → Ω → ℝ) (hα : ∀ k ω, 0 ≤ α k ω)
    (g : Fin N → ℕ → Ω → ℂ) (f : ℕ → Ω → EuclideanSpace ℂ (Fin R))
    (hint_pow : ∀ i : Fin N, Integrable (sensorPowerTerm α g f i 0) P)
    (hindep_pow : ∀ i : Fin N, Pairwise ((· ⟂ᵢ[P] ·) on sensorPowerTerm α g f i))
    (hident_pow : ∀ i : Fin N, ∀ k : ℕ,
      IdentDistrib (sensorPowerTerm α g f i k) (sensorPowerTerm α g f i 0) P P)
    (hmean_pow : ∀ i : Fin N, 0 < ∫ ω, sensorPowerTerm α g f i 0 ω ∂P)
    (hint_cross : ∀ i j : Fin N, i ≠ j → Integrable (sensorCrossTerm α g f i j 0) P)
    (hindep_cross : ∀ i j : Fin N, i ≠ j →
      Pairwise ((· ⟂ᵢ[P] ·) on sensorCrossTerm α g f i j))
    (hident_cross : ∀ i j : Fin N, i ≠ j → ∀ k : ℕ,
      IdentDistrib (sensorCrossTerm α g f i j k) (sensorCrossTerm α g f i j 0) P P)
    (hmean_cross : ∀ i j : Fin N, i ≠ j → ∫ ω, sensorCrossTerm α g f i j 0 ω ∂P = 0) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦
          matrixCoherence
            (fun i ↦
              vmaciChannelVec (fun k : Fin (n + 1) ↦ α k ω)
                (fun k ↦ g i k ω) (fun k ↦ f k ω)))
        atTop (nhds 0) := by
  have hpow_ae :
      ∀ᵐ ω ∂P, ∀ i : Fin N,
        Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, sensorPowerTerm α g f i k ω)
          atTop (nhds (∫ ω', sensorPowerTerm α g f i 0 ω' ∂P)) :=
    ae_all_iff.mpr fun i ↦
      strong_law_ae (sensorPowerTerm α g f i) (hint_pow i) (hindep_pow i) (hident_pow i)
  have hcross_ae :
      ∀ᵐ ω ∂P, ∀ i j : Fin N, i ≠ j →
        Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, sensorCrossTerm α g f i j k ω)
          atTop (nhds (∫ ω', sensorCrossTerm α g f i j 0 ω' ∂P)) := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
    · exact (strong_law_ae (sensorCrossTerm α g f i j) (hint_cross i j hij)
        (hindep_cross i j hij) (hident_cross i j hij)).mono fun _ h _ ↦ h
  filter_upwards [hpow_ae, hcross_ae] with ω hpow hcross
  refine tendsto_matrixCoherence_zero (fun n ↦ n + 1) (fun _ ↦ R)
    (fun n ↦ Nat.succ_pos n) (fun _ ↦ hR)
    (fun n i ↦
      vmaciChannelVec (fun k : Fin (n + 1) ↦ α k ω) (fun k ↦ g i k ω) (fun k ↦ f k ω))
    (γ_bar := fun i ↦ (1 / (R : ℝ)) * ∫ ω', sensorPowerTerm α g f i 0 ω' ∂P)
    ?_ ?_ ?_
  · intro i
    have hpos := hmean_pow i
    positivity
  · intro i
    have hfun :
        (fun n : ℕ ↦
            avgChannelPower
              (vmaciChannelVec (fun k : Fin (n + 1) ↦ α k ω)
                (fun k ↦ g i k ω) (fun k ↦ f k ω))) =
          fun n : ℕ ↦
            (1 / (R : ℝ)) *
              (((n + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (n + 1), sensorPowerTerm α g f i k ω) := by
      ext n
      rw [avgChannelPower_vmaciChannelVec_eq_range_sum α g f i n ω (fun k ↦ hα k ω), smul_eq_mul]
      push_cast; rfl
    rw [hfun]
    exact ((hpow i).comp (tendsto_add_atTop_nat 1)).const_mul (1 / (R : ℝ))
  · intro i j hij
    have hfun :
        (fun n : ℕ ↦
            empiricalChannelCorr
              (vmaciChannelVec (fun k : Fin (n + 1) ↦ α k ω)
                (fun k ↦ g i k ω) (fun k ↦ f k ω))
              (vmaciChannelVec (fun k : Fin (n + 1) ↦ α k ω)
                (fun k ↦ g j k ω) (fun k ↦ f k ω))) =
          fun n : ℕ ↦
            (1 / (R : ℂ)) *
              (((n + 1 : ℕ) : ℝ)⁻¹ •
                ∑ k ∈ Finset.range (n + 1), sensorCrossTerm α g f i j k ω) := by
      ext n
      rw [empiricalChannelCorr_vmaciChannelVec_eq_range_sum α g f i j n ω (fun k ↦ hα k ω)]
      push_cast; rfl
    rw [hfun]
    have hlim := ((hcross i j hij).comp (tendsto_add_atTop_nat 1)).const_mul (1 / (R : ℂ))
    rwa [hmean_cross i j hij, mul_zero] at hlim

/-- **Lemma 2 (i.i.d. Sensor-Tuple Corollary)**: When the per-sensor parameter tuples
$Z_k = (\alpha_k, (g_{i k})_{i=1}^N, \mathbf{f}_k) \in \mathbb{R} \times \mathbb{C}^N \times
\mathbb{C}^R$ form a single pairwise-independent, identically distributed sequence with
$\alpha_k \ge 0$, integrable positive-mean per-sensor power terms, and zero-mean off-diagonal
cross terms (Eq. (53)), the mutual coherence $\mu(\mathbf{W}_{n + 1})$ converges to $0$ almost
surely as $n \to \infty$. Pairwise independence, identical distribution, and integrability of the
off-diagonal cross terms are all derived automatically from $Z_k$ via continuous-map composition and
the AM–GM bound. -/
theorem ae_tendsto_matrixCoherence_zero_of_sensorTuple_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R N : ℕ} (hR : 0 < R)
    (Z : ℕ → Ω → ℝ × (Fin N → ℂ) × EuclideanSpace ℂ (Fin R))
    (hα : ∀ k ω, 0 ≤ (Z k ω).1)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on Z))
    (hident : ∀ k : ℕ, IdentDistrib (Z k) (Z 0) P P)
    (hint_pow : ∀ i : Fin N,
      Integrable
        (sensorPowerTerm (fun k ω ↦ (Z k ω).1) (fun i k ω ↦ (Z k ω).2.1 i)
          (fun k ω ↦ (Z k ω).2.2) i 0) P)
    (hmean_pow : ∀ i : Fin N,
      0 < ∫ ω, sensorPowerTerm (fun k ω ↦ (Z k ω).1) (fun i k ω ↦ (Z k ω).2.1 i)
        (fun k ω ↦ (Z k ω).2.2) i 0 ω ∂P)
    (hmean_cross : ∀ i j : Fin N, i ≠ j →
      ∫ ω, sensorCrossTerm (fun k ω ↦ (Z k ω).1) (fun i k ω ↦ (Z k ω).2.1 i)
        (fun k ω ↦ (Z k ω).2.2) i j 0 ω ∂P = 0) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦
          matrixCoherence
            (fun i ↦
              vmaciChannelVec (fun k : Fin (n + 1) ↦ (Z k ω).1)
                (fun k ↦ (Z k ω).2.1 i) (fun k ↦ (Z k ω).2.2)))
        atTop (nhds 0) := by
  let α : ℕ → Ω → ℝ := fun k ω ↦ (Z k ω).1
  let g : Fin N → ℕ → Ω → ℂ := fun i k ω ↦ (Z k ω).2.1 i
  let f : ℕ → Ω → EuclideanSpace ℂ (Fin R) := fun k ω ↦ (Z k ω).2.2
  let Φ_pow (i : Fin N) : ℝ × (Fin N → ℂ) × EuclideanSpace ℂ (Fin R) → ℝ :=
    fun z ↦ z.1 * ‖z.2.1 i‖ ^ 2 * ‖z.2.2‖ ^ 2
  let Φ_cross (i j : Fin N) : ℝ × (Fin N → ℂ) × EuclideanSpace ℂ (Fin R) → ℂ :=
    fun z ↦ (z.1 : ℂ) * star (z.2.1 i) * z.2.1 j * (‖z.2.2‖ ^ 2 : ℂ)
  have hΦ_pow_meas (i : Fin N) : Measurable (Φ_pow i) := by
    refine Continuous.measurable ?_
    have h1 : Continuous fun z : ℝ × (Fin N → ℂ) × EuclideanSpace ℂ (Fin R) ↦ z.1 :=
      continuous_fst
    have h2 : Continuous fun z : ℝ × (Fin N → ℂ) × EuclideanSpace ℂ (Fin R) ↦ ‖z.2.1 i‖ ^ 2 :=
      (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).norm).pow 2
    have h3 : Continuous fun z : ℝ × (Fin N → ℂ) × EuclideanSpace ℂ (Fin R) ↦ ‖z.2.2‖ ^ 2 :=
      ((continuous_snd.comp continuous_snd).norm).pow 2
    exact (h1.mul h2).mul h3
  have hΦ_cross_meas (i j : Fin N) : Measurable (Φ_cross i j) := by
    refine Continuous.measurable ?_
    have h1 : Continuous fun z : ℝ × (Fin N → ℂ) × EuclideanSpace ℂ (Fin R) ↦ (z.1 : ℂ) :=
      Complex.continuous_ofReal.comp continuous_fst
    have h2 : Continuous fun z : ℝ × (Fin N → ℂ) × EuclideanSpace ℂ (Fin R) ↦ star (z.2.1 i) :=
      continuous_star.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    have h3 : Continuous fun z : ℝ × (Fin N → ℂ) × EuclideanSpace ℂ (Fin R) ↦ z.2.1 j :=
      (continuous_apply j).comp (continuous_fst.comp continuous_snd)
    have h4 : Continuous fun z : ℝ × (Fin N → ℂ) × EuclideanSpace ℂ (Fin R) ↦
        (‖z.2.2‖ ^ 2 : ℂ) :=
      (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd).norm).pow 2
    exact ((h1.mul h2).mul h3).mul h4
  have hpow_comp (i : Fin N) (k : ℕ) : sensorPowerTerm α g f i k = Φ_pow i ∘ Z k := rfl
  have hcross_comp (i j : Fin N) (k : ℕ) : sensorCrossTerm α g f i j k = Φ_cross i j ∘ Z k := rfl
  refine ae_tendsto_matrixCoherence_zero_of_iid hR α hα g f hint_pow ?_ ?_ hmean_pow ?_ ?_ ?_
    hmean_cross
  · intro i k l hkl
    change sensorPowerTerm α g f i k ⟂ᵢ[P] sensorPowerTerm α g f i l
    rw [hpow_comp i k, hpow_comp i l]
    exact (hindep hkl).comp (hΦ_pow_meas i) (hΦ_pow_meas i)
  · intro i k
    rw [hpow_comp i k, hpow_comp i 0]
    exact (hident k).comp (hΦ_pow_meas i)
  · intro i j _
    have hdom :
        Integrable
          (fun ω ↦ (sensorPowerTerm α g f i 0 ω + sensorPowerTerm α g f j 0 ω) / 2) P :=
      ((hint_pow i).add (hint_pow j)).div_const 2
    have hmeas : AEStronglyMeasurable (sensorCrossTerm α g f i j 0) P := by
      rw [hcross_comp i j 0]
      exact ((hΦ_cross_meas i j).comp_aemeasurable (hident 0).aemeasurable_fst).aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hα0 : 0 ≤ α 0 ω := hα 0 ω
    have hnorm :
        ‖sensorCrossTerm α g f i j 0 ω‖ =
          α 0 ω * ‖g i 0 ω‖ * ‖g j 0 ω‖ * ‖f 0 ω‖ ^ 2 := by
      rw [sensorCrossTerm_def, norm_mul, norm_mul, norm_mul, norm_star, norm_pow,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hα0,
        Real.norm_of_nonneg (norm_nonneg _)]
    rw [hnorm, sensorPowerTerm_def, sensorPowerTerm_def]
    have hsq : 0 ≤ (‖g i 0 ω‖ - ‖g j 0 ω‖) ^ 2 := sq_nonneg _
    have hc : 0 ≤ α 0 ω * ‖f 0 ω‖ ^ 2 := mul_nonneg hα0 (sq_nonneg _)
    nlinarith
  · intro i j _ k l hkl
    change sensorCrossTerm α g f i j k ⟂ᵢ[P] sensorCrossTerm α g f i j l
    rw [hcross_comp i j k, hcross_comp i j l]
    exact (hindep hkl).comp (hΦ_cross_meas i j) (hΦ_cross_meas i j)
  · intro i j _ k
    rw [hcross_comp i j k, hcross_comp i j 0]
    exact (hident k).comp (hΦ_cross_meas i j)

/-! ### Section VI & Appendix C: Zero-Coherence Optimality of MRC (Lemma 3, Eq. (54)) -/

/-- When the VMACI channel matrix has zero mutual coherence ($\mu(\mathbf{W}) = 0$) and nonzero
columns, every column $\mathbf{w}_j$ is a zero-forcing combiner for target $j$ (Appendix C,
line 569 of `arXiv:2205.08263v1`). -/
theorem isZeroForcingCombiner_self_of_matrixCoherence_eq_zero {ι : Type*} [Fintype ι] {N : ℕ}
    {w : Fin N → EuclideanSpace ℂ ι} (hw : ∀ i, w i ≠ 0)
    (hcoh : matrixCoherence w = 0) (j : Fin N) :
    IsZeroForcingCombiner w j (w j) := by
  rw [isZeroForcingCombiner_def]
  exact fun i hij ↦ (matrixCoherence_eq_zero_iff hw).mp hcoh j i (Ne.symm hij)

/-- When $\mu(\mathbf{W}) = 0$ and all channel vectors are nonzero, the MRC combiner
$\mathbf{v}_j^{(\mathrm{MR})} = \mathbf{w}_j$ satisfies the zero-forcing condition
`IsZeroForcingCombiner`. -/
theorem isZeroForcingCombiner_mrcCombiner_of_matrixCoherence_eq_zero {K R N : ℕ}
    (α : Fin K → ℝ) (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (hw : ∀ i, vmaciChannelVec α (g i) f ≠ 0)
    (hcoh : matrixCoherence (fun i ↦ vmaciChannelVec α (g i) f) = 0) (j : Fin N) :
    IsZeroForcingCombiner (fun i ↦ vmaciChannelVec α (g i) f) j (mrcCombiner α (g j) f) := by
  rw [mrcCombiner_def]
  exact isZeroForcingCombiner_self_of_matrixCoherence_eq_zero hw hcoh j

/-- Appendix C interference cancellation identity (Eq. (54) of `arXiv:2205.08263v1`): when
$\mu(\mathbf{W}) = 0$ and all columns are nonzero, choosing $\mathbf{v}_j = \mathbf{w}_j$ completely
eliminates multi-object and clutter interference:
$\mathbf{v}_j^H \sum_{i \neq j} \delta_i Q_i \mathbf{w}_i \mathbf{w}_i^H \mathbf{v}_j = 0$. -/
theorem interferenceVar_self_eq_zero_of_matrixCoherence_eq_zero {ι : Type*} [Fintype ι] {N : ℕ}
    (δ Q : Fin N → ℝ) {w : Fin N → EuclideanSpace ℂ ι} (hw : ∀ i, w i ≠ 0)
    (hcoh : matrixCoherence w = 0) (j : Fin N) :
    interferenceVar δ Q w j (w j) = 0 :=
  interferenceVar_eq_zero_of_isZeroForcingCombiner δ Q
    (isZeroForcingCombiner_self_of_matrixCoherence_eq_zero hw hcoh j)

/-- When $\mu(\mathbf{W}) = 0$ and all columns are nonzero, the general interference variance at
`mrcCombiner` vanishes (Eq. (54) in Appendix C). -/
theorem interferenceVar_mrcCombiner_eq_zero_of_matrixCoherence_eq_zero {K R N : ℕ}
    (δ Q : Fin N → ℝ) (α : Fin K → ℝ) (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    (hw : ∀ i, vmaciChannelVec α (g i) f ≠ 0)
    (hcoh : matrixCoherence (fun i ↦ vmaciChannelVec α (g i) f) = 0) (j : Fin N) :
    interferenceVar δ Q (fun i ↦ vmaciChannelVec α (g i) f) j (mrcCombiner α (g j) f) = 0 :=
  interferenceVar_eq_zero_of_isZeroForcingCombiner δ Q
    (isZeroForcingCombiner_mrcCombiner_of_matrixCoherence_eq_zero α g f hw hcoh j)

/-- Under $\alpha_k \ge 0$, zero mutual coherence $\mu(\mathbf{W}) = 0$ implies that the closed-form
Section V-A MRC interference power `mrcInterferencePower` vanishes (Eq. (54)). -/
theorem mrcInterferencePower_eq_zero_of_matrixCoherence_eq_zero {K R N : ℕ}
    (δ Q : Fin N → ℝ) {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (hw : ∀ i, vmaciChannelVec α (g i) f ≠ 0)
    (hcoh : matrixCoherence (fun i ↦ vmaciChannelVec α (g i) f) = 0) (j : Fin N) :
    mrcInterferencePower δ Q α g f j = 0 := by
  rw [← interferenceVar_mrcCombiner_eq δ Q hα g f j]
  exact interferenceVar_mrcCombiner_eq_zero_of_matrixCoherence_eq_zero δ Q α g f hw hcoh j

/-- When $\mu(\mathbf{W}) = 0$ and all columns are nonzero, the SINR of `mrcCombiner` equals its
interference-free SNR (Appendix C, lines 570–574). -/
theorem objectSinr_mrcCombiner_eq_objectSnr_of_matrixCoherence_eq_zero {K R N : ℕ}
    (δ Q : Fin N → ℝ) (α σ_sq_s : Fin K → ℝ)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (hw : ∀ i, vmaciChannelVec α (g i) f ≠ 0)
    (hcoh : matrixCoherence (fun i ↦ vmaciChannelVec α (g i) f) = 0) (j : Fin N) :
    objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j
        (mrcCombiner α (g j) f) =
      objectSnr (δ j) (Q j) (vmaciChannelVec α (g j) f) α σ_sq_s f σ_fc_sq
        (mrcCombiner α (g j) f) :=
  objectSinr_eq_objectSnr_of_isZeroForcingCombiner δ Q α σ_sq_s f σ_fc_sq
    (isZeroForcingCombiner_mrcCombiner_of_matrixCoherence_eq_zero α g f hw hcoh j)

/-- **Lemma 3 (`\label{Lemma_3}`, Section VI and Appendix C `\label{App_3}`)**: If the mutual
coherence of the VMACI channel matrix is zero ($\mu(\mathbf{W}) = 0$, with nonzero columns) and the
active time-slot sensor noise eigenvalues $\alpha_k \sigma_{n_k}^2 \|\mathbf{f}_k\|_2^2$ are uniform
across active slots, then Maximum-Ratio Combining (`mrcCombiner`) is globally SINR-optimal over all
linear post-processing vectors $\mathbf{v} \in \mathbb{C}^{K \times R}$. -/
theorem objectSinr_le_mrcCombiner_of_matrixCoherence_eq_zero {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq)
    (hw : ∀ i, vmaciChannelVec α (g i) f ≠ 0)
    (hcoh : matrixCoherence (fun i ↦ vmaciChannelVec α (g i) f) = 0)
    (j : Fin N)
    (hunif : ∃ c : ℝ, ∀ k : Fin K,
      g j k ≠ 0 → f k ≠ 0 → α k ≠ 0 → α k * σ_sq_s k * ‖f k‖ ^ 2 = c)
    (v : EuclideanSpace ℂ (Fin K × Fin R)) :
    objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j v ≤
      objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j
        (mrcCombiner α (g j) f) := by
  calc
    objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j v
      ≤ objectSnr (δ j) (Q j) (vmaciChannelVec α (g j) f) α σ_sq_s f σ_fc_sq v :=
        objectSinr_le_objectSnr hδ hQ _ hα hσ f hfc j v
    _ ≤ objectSnr (δ j) (Q j) (vmaciChannelVec α (g j) f) α σ_sq_s f σ_fc_sq
          (mrcCombiner α (g j) f) :=
        objectSnr_le_mrcCombiner_of_uniform_sensor_noise (hδ j) (hQ j) hα hσ (g j) f hfc hunif v
    _ = objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j
          (mrcCombiner α (g j) f) :=
        (objectSinr_mrcCombiner_eq_objectSnr_of_matrixCoherence_eq_zero
          δ Q α σ_sq_s g f σ_fc_sq hw hcoh j).symm

/-- **Lemma 3 (MRC–MMSE Coincidence at Zero Coherence)**: Under the hypotheses of Lemma 3,
`mrcCombiner` achieves the exact same maximum SINR as the MMSE receiver `mmseCombiner`. -/
theorem objectSinr_mrcCombiner_eq_mmseCombiner_of_matrixCoherence_eq_zero {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq)
    (hw : ∀ i, vmaciChannelVec α (g i) f ≠ 0)
    (hcoh : matrixCoherence (fun i ↦ vmaciChannelVec α (g i) f) = 0)
    (j : Fin N)
    (hunif : ∃ c : ℝ, ∀ k : Fin K,
      g j k ≠ 0 → f k ≠ 0 → α k ≠ 0 → α k * σ_sq_s k * ‖f k‖ ^ 2 = c) :
    objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j
        (mrcCombiner α (g j) f) =
      objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j
        (mmseCombiner δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j) :=
  le_antisymm
    (objectSinr_mrcCombiner_le_mmseCombiner hδ hQ _ hα hσ (g j) f hfc j)
    (objectSinr_le_mrcCombiner_of_matrixCoherence_eq_zero hδ hQ hα hσ g f hfc hw hcoh j hunif _)

/-- **Lemma 3 (General Colored-Noise Repair via Whitened MRC)**: When the channel vectors are
$\boldsymbol{\Sigma}_n^{-1}$-orthogonal to target $j$, i.e.,
$\langle \boldsymbol{\Sigma}_n^{-1} \mathbf{w}_j, \mathbf{w}_i\rangle = 0$ for all $i \neq j$, the
whitened maximum-ratio combiner `whitenedMrcCombiner` ($\boldsymbol{\Sigma}_n^{-1} \mathbf{w}_j$)
is globally SINR-optimal over **all** linear post-processing vectors
$\mathbf{v} \in \mathbb{C}^{K \times R}$, even under arbitrary heterogeneous colored sensor
noise. -/
theorem objectSinr_le_whitenedMrcCombiner_of_whitened_orth {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (j : Fin N)
    (horth : ∀ i : Fin N, i ≠ j →
      ⟪whitenedMrcCombiner α σ_sq_s (g j) f σ_fc_sq, vmaciChannelVec α (g i) f⟫_ℂ = 0)
    (v : EuclideanSpace ℂ (Fin K × Fin R)) :
    objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j v ≤
      objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j
        (whitenedMrcCombiner α σ_sq_s (g j) f σ_fc_sq) := by
  calc
    objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j v
      ≤ objectSnr (δ j) (Q j) (vmaciChannelVec α (g j) f) α σ_sq_s f σ_fc_sq v :=
        objectSinr_le_objectSnr hδ hQ _ hα hσ f hfc j v
    _ ≤ objectSnr (δ j) (Q j) (vmaciChannelVec α (g j) f) α σ_sq_s f σ_fc_sq
          (whitenedMrcCombiner α σ_sq_s (g j) f σ_fc_sq) :=
        objectSnr_le_whitenedMrcCombiner (hδ j) (hQ j) hα hσ (g j) f hfc v
    _ = objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j
          (whitenedMrcCombiner α σ_sq_s (g j) f σ_fc_sq) :=
        (objectSinr_eq_objectSnr_of_isZeroForcingCombiner δ Q α σ_sq_s f σ_fc_sq horth).symm

/-- **Colored-Noise Counterexample to Lemma 3 (`\label{Lemma_3}`, Appendix C `\label{App_3}`)**:
for a strictly-nonzero $K = 2, R = 1, N = 2$ system with $\delta = (1, 1)$, $Q = (1, 1)$,
$\alpha = (2, 2)$, $\sigma_{n_k}^2 = \sigma_{\mathrm{fc}}^2 = 1/2$, $g_0 = (1, 2)$,
$g_1 = (1, -2)$, and heterogeneous sensor-to-fusion-center channels $f = ((2), (1))$, all channel
columns are nonzero and the mutual coherence vanishes ($\mu(\mathbf{W}) = 0$), yet unwhitened
`mrcCombiner` achieves SINR $16/3$ while `mmseCombiner` achieves strictly higher SINR
($\ge 3600/649 > 16/3$, witnessed by the combiner $\mathbf{v} = (7, 8)^T$). -/
theorem exists_zeroCoherence_mmse_sinr_gt_mrcCombiner :
    let δ : Fin 2 → ℝ := ![1, 1]
    let Q : Fin 2 → ℝ := ![1, 1]
    let α : Fin 2 → ℝ := ![2, 2]
    let σ_sq_s : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let σ_fc_sq : ℝ := 1 / 2
    let g : Fin 2 → Fin 2 → ℂ := ![![1, 2], ![1, -2]]
    let f : Fin 2 → EuclideanSpace ℂ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ ↦ (2 : ℂ)), WithLp.toLp 2 (fun _ ↦ (1 : ℂ))]
    let w : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 1) := fun i ↦ vmaciChannelVec α (g i) f
    (∀ i, w i ≠ 0) ∧
      matrixCoherence w = 0 ∧
      objectSinr δ Q w α σ_sq_s f σ_fc_sq 0 (mrcCombiner α (g 0) f) = 16 / 3 ∧
      objectSinr δ Q w α σ_sq_s f σ_fc_sq 0 (mrcCombiner α (g 0) f) <
        objectSinr δ Q w α σ_sq_s f σ_fc_sq 0 (mmseCombiner δ Q w α σ_sq_s f σ_fc_sq 0) := by
  intro δ Q α σ_sq_s σ_fc_sq g f w
  have hδ : ∀ i : Fin 2, 0 ≤ δ i := fun i ↦ by fin_cases i <;> norm_num [δ]
  have hQ : ∀ i : Fin 2, 0 ≤ Q i := fun i ↦ by fin_cases i <;> norm_num [Q]
  have hα : ∀ k : Fin 2, 0 ≤ α k := fun k ↦ by fin_cases k <;> norm_num [α]
  have hσ : ∀ k : Fin 2, 0 ≤ σ_sq_s k := fun k ↦ by fin_cases k <;> norm_num [σ_sq_s]
  have hfc : 0 < σ_fc_sq := by norm_num [σ_fc_sq]
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hf0 : ‖f 0‖ ^ 2 = 4 := by rw [EuclideanSpace.norm_sq_eq]; simp [f]; norm_num
  have hf1 : ‖f 1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [f]
  have hf0_4 : ‖f 0‖ ^ 4 = 16 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hf0]; norm_num
  have hf1_4 : ‖f 1‖ ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hf1]; norm_num
  have hw : ∀ i, w i ≠ 0 := by
    intro i h0
    have h00 : w i (0, 0) = 0 := congrFun (congrArg WithLp.ofLp h0) (0, 0)
    fin_cases i
    · change (Real.sqrt 2 : ℂ) * 1 * 2 = 0 at h00
      rw [mul_one] at h00
      exact mul_ne_zero hsqrt2_ne (by norm_num : (2 : ℂ) ≠ 0) h00
    · change (Real.sqrt 2 : ℂ) * 1 * 2 = 0 at h00
      rw [mul_one] at h00
      exact mul_ne_zero hsqrt2_ne (by norm_num : (2 : ℂ) ≠ 0) h00
  have hcoh : matrixCoherence w = 0 := by
    rw [matrixCoherence_eq_zero_iff hw]
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · change ⟪vmaciChannelVec α (g 0) f, vmaciChannelVec α (g 1) f⟫_ℂ = 0
      rw [inner_vmaciChannelVec hα, Fin.sum_univ_two, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        hf0, hf1]
      simp only [α, g, Matrix.cons_val_zero, Matrix.cons_val_one, star_one,
        Complex.star_def, map_ofNat]
      norm_num
    · change ⟪vmaciChannelVec α (g 1) f, vmaciChannelVec α (g 0) f⟫_ℂ = 0
      rw [inner_vmaciChannelVec hα, Fin.sum_univ_two, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        hf0, hf1]
      simp only [α, g, Matrix.cons_val_zero, Matrix.cons_val_one, star_one,
        Complex.star_def, map_neg, map_ofNat]
      norm_num
  have hmrc : objectSinr δ Q w α σ_sq_s f σ_fc_sq 0 (mrcCombiner α (g 0) f) = 16 / 3 := by
    rw [objectSinr_mrcCombiner_eq_objectSnr_of_matrixCoherence_eq_zero
        δ Q α σ_sq_s g f σ_fc_sq hw hcoh 0,
      objectSnr_def, desiredSignalVar_mrcCombiner_eq _ _ hα, sensorNoiseVar_mrcCombiner_eq hα,
      fcNoiseVar_mrcCombiner_eq _ hα, mrcDesiredPower_def, mrcSensorNoisePower_def,
      mrcFcNoisePower_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [δ, Q, α, σ_sq_s, σ_fc_sq, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_one, one_pow, Complex.norm_ofNat, hf0, hf1, hf0_4, hf1_4]
    norm_num
  let v : EuclideanSpace ℂ (Fin 2 × Fin 1) :=
    WithLp.toLp 2 fun kr ↦ if kr.1 = 0 then (7 : ℂ) else (8 : ℂ)
  have hinner0 : ⟪v, w 0⟫_ℂ = (30 : ℂ) * (Real.sqrt 2 : ℂ) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, RCLike.inner_apply, v, w, vmaciChannelVec_apply, α, g, f,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero, map_ofNat]
    ring
  have hinner1 : ⟪v, w 1⟫_ℂ = (-2 : ℂ) * (Real.sqrt 2 : ℂ) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, RCLike.inner_apply, v, w, vmaciChannelVec_apply, α, g, f,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero, map_ofNat]
    ring
  have hdes_v : desiredSignalVar (δ 0) (Q 0) (w 0) v = 1800 := by
    rw [desiredSignalVar_def, hinner0, norm_mul, mul_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [δ, Q, Matrix.cons_val_zero]; norm_num
  have hint_v : interferenceVar δ Q w 0 v = 8 := by
    rw [interferenceVar_def]
    have herase : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    rw [herase, Finset.sum_singleton, hinner1, norm_mul, mul_pow, norm_neg, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [δ, Q, Matrix.cons_val_one]; norm_num
  have hsens_v : sensorNoiseVar α σ_sq_s f v = 260 := by
    rw [sensorNoiseVar_eq_sum, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, α, σ_sq_s, f, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, one_ne_zero, Complex.star_def, map_ofNat, map_one, one_mul]
    norm_num
  have hfc_v : fcNoiseVar σ_fc_sq v = 113 / 2 := by
    rw [fcNoiseVar_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, σ_fc_sq, v, ↓reduceIte, one_ne_zero, Complex.norm_ofNat]
    norm_num
  have hv_sinr : objectSinr δ Q w α σ_sq_s f σ_fc_sq 0 v = 3600 / 649 := by
    rw [objectSinr_def, hdes_v, hint_v, hsens_v, hfc_v]; norm_num
  have hle_mmse := objectSinr_le_mmseCombiner hδ hQ w hα hσ f hfc 0 v
  refine ⟨hw, hcoh, hmrc, ?_⟩
  linarith

end Papers.arxiv_2205_08263
