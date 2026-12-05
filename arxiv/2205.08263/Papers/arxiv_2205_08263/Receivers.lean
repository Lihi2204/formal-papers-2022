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

public import Papers.arxiv_2205_08263.PostProcessing

/-!
# Contact-less Material Probing with Distributed Sensors: Zero-Forcing and MMSE Receivers

Formalization of Subsections IV-B (Zero-Forcing, Eqs. (20)–(21)) and IV-C (Minimum Mean-Squared
Error, Eqs. (22)–(23)) of Ali Kariminezhad, Soheil Gherekhloo, and Aydin Sezgin, *Contact-less
Material Probing with Distributed Sensors: Joint Sensing and Communication Optimization*
(`arXiv:2205.08263v1`) in `namespace Papers.arxiv_2205_08263`.

## Main declarations

- **Zero-Forcing Combining (Subsection IV-B, Eqs. (20)–(21))**:
  - `IsZeroForcingCombiner` (`\eqref{Zf1}`), `vmaciChannelMatrix`, `zfCombinerMatrix`
    ($\mathbf{W}(\mathbf{W}^H \mathbf{W})^{-1}$, Eq. (21)), and `zfCombinerVec`.
  - `isUnit_conjTranspose_mul_self_iff_mulVec_injective`, exact interference cancellation
    (`isZeroForcingCombiner_zfCombinerVec`, `interferenceVar_zfCombinerVec`), unit desired gain
    (`inner_zfCombinerVec_self`), and minimum-norm / maximum-SINR optimality among all
    zero-forcing combiners (`norm_zfCombinerVec_le`,
    `objectSinr_le_zfCombinerVec_of_zero_sensor_noise`,
    `objectSinr_le_zfCombinerVec_of_uniform_sensor_noise`).
  - **Whitened Zero-Forcing Combining and Colored-Noise Analysis**: `whitenedZfCombinerMatrix`
    ($\boldsymbol{\Sigma}_n^{-1} \mathbf{W} (\mathbf{W}^H \boldsymbol{\Sigma}_n^{-1}
    \mathbf{W})^{-1}$), `whitenedZfCombinerVec`, invertibility of the whitened Gram matrix
    (`isUnit_conjTranspose_mul_inv_mul_self`), exact interference cancellation and unit desired
    gain (`isZeroForcingCombiner_whitenedZfCombinerVec`, `inner_whitenedZfCombinerVec_self`),
    unconditional SINR optimality among all zero-forcing combiners under general colored noise
    (`objectSinr_le_whitenedZfCombinerVec`), and a concrete $K = 3, R = 1, N = 2$ colored-noise
    counterexample to unwhitened ZF Eq. (21) (`exists_heterogeneous_zf_sinr_gt_zfCombinerVec`).
- **Minimum Mean-Squared Error Combining (Subsection IV-C, Eqs. (22)–(23))**:
  - `intPlusNoiseCov`, `rxTotalCov`, `mmseCombiner` (`\eqref{Mmse1}`), `wienerMmseCombiner`, and
    `mseFunctional` (Eq. (22)).
  - Unique global Wiener MSE optimality of `wienerMmseCombiner`
    (`mseFunctional_wienerMmseCombiner_le`, `mseFunctional_eq_wienerMmseCombiner_iff`), concrete
    discrepancy witness between `mmseCombiner` and `wienerMmseCombiner` for the unscaled MSE
    objective (`exists_mmseCombiner_mse_gt_wienerMmseCombiner`), and global SINR optimality of
    `mmseCombiner` over all linear combiners (`objectSinr_le_mmseCombiner`,
    `objectSinr_mrcCombiner_le_mmseCombiner`, `objectSinr_zfCombinerVec_le_mmseCombiner`).

## Source correspondence

- Subsection IV-B, Eqs. (20)–(21) (`\eqref{Zf1}`): `IsZeroForcingCombiner`, `vmaciChannelMatrix`,
  `zfCombinerMatrix`, `zfCombinerVec`, `isZeroForcingCombiner_zfCombinerVec`,
  `norm_zfCombinerVec_le`, `objectSinr_le_zfCombinerVec_of_zero_sensor_noise`,
  `objectSinr_le_zfCombinerVec_of_uniform_sensor_noise`.
- Colored-noise ZF repair and counterexample to Eq. (21): `whitenedZfCombinerMatrix`,
  `whitenedZfCombinerVec`, `isUnit_conjTranspose_mul_inv_mul_self`,
  `isZeroForcingCombiner_whitenedZfCombinerVec`, `inner_whitenedZfCombinerVec_self`,
  `objectSinr_le_whitenedZfCombinerVec`, `exists_heterogeneous_zf_sinr_gt_zfCombinerVec`.
- Subsection IV-C, Eqs. (22)–(23) (`\eqref{Mmse1}`): `intPlusNoiseCov`, `rxTotalCov`,
  `mmseCombiner`, `wienerMmseCombiner`, `mseFunctional`, `mseFunctional_wienerMmseCombiner_le`,
  `mseFunctional_eq_wienerMmseCombiner_iff`, `exists_mmseCombiner_mse_gt_wienerMmseCombiner`,
  `objectSinr_mmseCombiner_eq`, `objectSinr_le_mmseCombiner`,
  `objectSinr_mrcCombiner_le_mmseCombiner`, `objectSinr_zfCombinerVec_le_mmseCombiner`.

## Formalization notes

1. **Unwhitened Zero-Forcing Combiner under Colored Sensor Noise (Subsection IV-B, Eq. (21))**:
   Eq. (21) gives $\mathbf{V}^{(\mathrm{ZF})\star} = \mathbf{W}(\mathbf{W}^H \mathbf{W})^{-1}$ as
   the SINR-maximizing zero-forcing post-processing matrix under the colored noise covariance
   $\boldsymbol{\Sigma}_n = \mathbf{A}_n + \sigma_{\mathrm{fc}}^2 \mathbf{I}_{KR}$. This is
   SINR-optimal whenever active-slot sensor noise eigenvalues
   $\alpha_k \sigma_{n_k}^2 \|\mathbf{f}_k\|_2^2$ are uniform across active slots
   (`objectSinr_le_zfCombinerVec_of_uniform_sensor_noise`, generalizing
   `objectSinr_le_zfCombinerVec_of_zero_sensor_noise`), but fails under heterogeneous colored
   noise: `exists_heterogeneous_zf_sinr_gt_zfCombinerVec` exhibits a full-column-rank
   $K = 3, R = 1, N = 2$ system where `zfCombinerVec` achieves SINR $100/39$ while
   `whitenedZfCombinerVec` achieves strictly larger SINR ($\ge 28/9$). The sharp repair is the
   whitened zero-forcing combiner $\boldsymbol{\Sigma}_n^{-1} \mathbf{W} (\mathbf{W}^H
   \boldsymbol{\Sigma}_n^{-1} \mathbf{W})^{-1}$ (`whitenedZfCombinerMatrix`,
   `whitenedZfCombinerVec`), which maximizes SINR over all zero-forcing combiners under general
   colored noise (`objectSinr_le_whitenedZfCombinerVec`).
2. **Missing Wiener Scale Factor in MMSE Filter (Subsection IV-C, Eqs. (22)–(23))**:
   In Subsection IV-C, Eq. (22) defines the MMSE filter as
   $\arg\min_{\mathbf{v}_j} \mathbb{E}\{\|l_j - z_j(\mathbf{v}_j)\|_2^2\}$ where
   $z_j(\mathbf{v}_j) = \mathbf{v}_j^H (\sum_{i=1}^N \sqrt{\delta_i} l_i \mathbf{w}_i +
   \mathbf{n}')$ and $\mathbb{E}\{|l_i|^2\} = Q_i$, while Eq. (23) (`\eqref{Mmse1}`) writes
   $\mathbf{v}_j^{(\mathrm{MMSE})} = (\sum_{i=1}^N \delta_i Q_i \mathbf{w}_i \mathbf{w}_i^H +
   \boldsymbol{\Sigma}_n)^{-1} \mathbf{w}_j$, omitting the cross-covariance scalar factor
   $\mathbb{E}\{z_j l_j^*\} = \sqrt{\delta_j} Q_j \mathbf{v}_j^H \mathbf{w}_j$. Because the SINR
   $\rho_j(\mathbf{v}_j)$ in Eq. (15) (`\eqref{Sinr}`) is invariant under any nonzero scalar
   multiple of $\mathbf{v}_j$ (`objectSinr_smul`), the unscaled filter Eq. (23) (`mmseCombiner`)
   still achieves the global maximum SINR
   $\delta_j Q_j \mathbf{w}_j^H \mathbf{R}_{\mathrm{int}+n, j}^{-1} \mathbf{w}_j$ across all
   linear combiners (`objectSinr_le_mmseCombiner`), whereas the exact Wiener MSE minimizer of
   Eq. (22) is $\sqrt{\delta_j} Q_j \mathbf{v}_j^{(\mathrm{MMSE})}$ (`wienerMmseCombiner`, proved
   uniquely MSE-optimal in `mseFunctional_wienerMmseCombiner_le` and
   `mseFunctional_eq_wienerMmseCombiner_iff`, with a concrete $1 \times 1$ witness where
   $\sqrt{\delta_j} Q_j = 2 \neq 1$ in `exists_mmseCombiner_mse_gt_wienerMmseCombiner`).
-/

@[expose] public section

namespace Papers.arxiv_2205_08263

open Matrix
open scoped ComplexOrder InnerProductSpace

private theorem star_mul_self_complex (z : ℂ) : star z * z = (‖z‖ : ℂ) ^ 2 := by
  rw [mul_comm, ← Complex.mul_conj']
  rfl

private theorem ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) := by
  rw [RCLike.nonneg_iff]
  exact ⟨hr, rfl⟩

/-! ### Subsection IV-B: Zero-Forcing Combining (Eqs. (20)–(21)) -/

/-- A combining vector $\mathbf{v} \in \mathbb{C}^\iota$ is a zero-forcing (ZF) combiner for object
$j$ if it lies in the orthogonal complement (null space) of all interfering channel vectors
$\{\mathbf{w}_i\}_{i \neq j}$ (Eq. (20), `\eqref{Zf1}` of `arXiv:2205.08263v1`). -/
def IsZeroForcingCombiner {ι : Type*} [Fintype ι] {N : ℕ}
    (w : Fin N → EuclideanSpace ℂ ι) (j : Fin N) (v : EuclideanSpace ℂ ι) : Prop :=
  ∀ i : Fin N, i ≠ j → ⟪v, w i⟫_ℂ = 0

/-- Definitional expansion of `IsZeroForcingCombiner`. -/
theorem isZeroForcingCombiner_def {ι : Type*} [Fintype ι] {N : ℕ}
    (w : Fin N → EuclideanSpace ℂ ι) (j : Fin N) (v : EuclideanSpace ℂ ι) :
    IsZeroForcingCombiner w j v = (∀ i : Fin N, i ≠ j → ⟪v, w i⟫_ℂ = 0) := rfl

/-- Any zero-forcing combiner completely eliminates multi-object and clutter interference:
$\Sigma_{j_{\mathrm{int}}} = 0$. -/
theorem interferenceVar_eq_zero_of_isZeroForcingCombiner {ι : Type*} [Fintype ι] {N : ℕ}
    (δ Q : Fin N → ℝ) {w : Fin N → EuclideanSpace ℂ ι} {j : Fin N}
    {v : EuclideanSpace ℂ ι} (hv : IsZeroForcingCombiner w j v) :
    interferenceVar δ Q w j v = 0 := by
  rw [interferenceVar_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [hv i (Finset.ne_of_mem_erase hi), norm_zero, sq, mul_zero, mul_zero]

/-- For any zero-forcing combiner, the SINR reduces identically to the interference-free SNR. -/
theorem objectSinr_eq_objectSnr_of_isZeroForcingCombiner {K R N : ℕ}
    (δ Q : Fin N → ℝ) {w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)}
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) {j : Fin N} {v : EuclideanSpace ℂ (Fin K × Fin R)}
    (hv : IsZeroForcingCombiner w j v) :
    objectSinr δ Q w α σ_sq_s f σ_fc_sq j v =
      objectSnr (δ j) (Q j) (w j) α σ_sq_s f σ_fc_sq v := by
  rw [objectSinr_def, objectSnr_def,
    interferenceVar_eq_zero_of_isZeroForcingCombiner δ Q hv, zero_add]

/-- Stacked channel matrix $\mathbf{W} = [\mathbf{w}_1, \dots, \mathbf{w}_N] \in
\mathbb{C}^{(K \times R) \times N}$ whose $i$th column is the VMACI channel vector $\mathbf{w}_i$
(Subsection IV-B, line 282 of `arXiv:2205.08263v1`). -/
def vmaciChannelMatrix {K R N : ℕ}
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)) :
    Matrix (Fin K × Fin R) (Fin N) ℂ :=
  Matrix.of fun kr i ↦ w i kr

/-- Entrywise evaluation of `vmaciChannelMatrix`. -/
@[simp, grind =]
theorem vmaciChannelMatrix_apply {K R N : ℕ}
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (kr : Fin K × Fin R) (i : Fin N) :
    vmaciChannelMatrix w kr i = w i kr := rfl

/-- Optimal zero-forcing post-processing matrix
$\mathbf{V}^{(\mathrm{ZF})\star} = \mathbf{W}(\mathbf{W}^H \mathbf{W})^{-1}$ (Moore–Penrose left
pseudoinverse transpose, Eq. (21) of `arXiv:2205.08263v1`). -/
noncomputable def zfCombinerMatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℂ) : Matrix m n ℂ :=
  W * (Wᴴ * W)⁻¹

/-- Definitional expansion of `zfCombinerMatrix`. -/
theorem zfCombinerMatrix_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℂ) : zfCombinerMatrix W = W * (Wᴴ * W)⁻¹ := rfl

/-- Optimal zero-forcing combining vector $\mathbf{v}_j^{(\mathrm{ZF})\star} \in
\mathbb{C}^{K \times R}$ for object $j$, defined as the $j$th column of
$\mathbf{V}^{(\mathrm{ZF})\star} = \mathbf{W}(\mathbf{W}^H \mathbf{W})^{-1}$ (Subsection IV-B,
lines 277–281 of `arXiv:2205.08263v1`). -/
noncomputable def zfCombinerVec {K R N : ℕ}
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)) (j : Fin N) :
    EuclideanSpace ℂ (Fin K × Fin R) :=
  WithLp.toLp 2 fun kr ↦ zfCombinerMatrix (vmaciChannelMatrix w) kr j

/-- Component evaluation of `zfCombinerVec` at $(k, r)$. -/
@[simp, grind =]
theorem zfCombinerVec_apply {K R N : ℕ}
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)) (j : Fin N)
    (kr : Fin K × Fin R) :
    zfCombinerVec w j kr = zfCombinerMatrix (vmaciChannelMatrix w) kr j := rfl

/-- Expansion of `zfCombinerVec w j` as a linear combination of the channel vectors $\mathbf{w}_i$
with coefficients from $(\mathbf{W}^H \mathbf{W})^{-1}$. -/
theorem zfCombinerVec_eq_sum {K R N : ℕ}
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)) (j : Fin N) :
    zfCombinerVec w j =
      ∑ i : Fin N,
        (((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w)⁻¹ i j) • w i := by
  ext kr
  simp [zfCombinerVec_apply, zfCombinerMatrix, Matrix.mul_apply, mul_comm]

/-- The Gram matrix $\mathbf{W}^H \mathbf{W}$ is invertible if and only if $\mathbf{W}$ has
linearly independent columns (injective `W.mulVec`). -/
theorem isUnit_conjTranspose_mul_self_iff_mulVec_injective {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (W : Matrix m n ℂ) :
    IsUnit (Wᴴ * W) ↔ Function.Injective W.mulVec := by
  rw [← (posSemidef_conjTranspose_mul_self W).posDef_iff_isUnit]
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ PosDef.conjTranspose_mul_self W h⟩
  apply h.mulVec_injective
  simp only [← Matrix.mulVec_mulVec, hxy]

/-- When $\mathbf{W}^H \mathbf{W}$ is invertible, $\mathbf{W}^H \mathbf{V}^{(\mathrm{ZF})\star} =
\mathbf{I}_N$. -/
theorem conjTranspose_mul_zfCombinerMatrix {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {W : Matrix m n ℂ}
    (hW : IsUnit (Wᴴ * W)) :
    Wᴴ * zfCombinerMatrix W = 1 := by
  rw [zfCombinerMatrix, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW)]

/-- Biorthogonality of `zfCombinerVec`: when $\mathbf{W}^H \mathbf{W}$ is invertible,
$\langle \mathbf{v}_j^{(\mathrm{ZF})\star}, \mathbf{w}_i\rangle = \delta_{i, j}$. -/
theorem inner_zfCombinerVec_right {K R N : ℕ}
    {w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)}
    (hW : IsUnit ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w))
    (j i : Fin N) :
    ⟪zfCombinerVec w j, w i⟫_ℂ = if i = j then 1 else 0 := by
  have hentry :
      star (((vmaciChannelMatrix w)ᴴ * zfCombinerMatrix (vmaciChannelMatrix w)) i j) =
        ⟪zfCombinerVec w j, w i⟫_ℂ := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vmaciChannelMatrix_apply,
      PiLp.inner_apply, zfCombinerVec_apply, RCLike.inner_apply, ← Complex.star_def, star_sum,
      star_mul, star_star]
    refine Finset.sum_congr rfl fun kr _ ↦ mul_comm _ _
  rw [← hentry, conjTranspose_mul_zfCombinerMatrix hW, Matrix.one_apply]
  split_ifs <;> simp

/-- When $\mathbf{W}^H \mathbf{W}$ is invertible, `zfCombinerVec w j` is a valid zero-forcing
combiner in the null space of $\{\mathbf{w}_i\}_{i \neq j}$ (Eq. (20), `\eqref{Zf1}`). -/
theorem isZeroForcingCombiner_zfCombinerVec {K R N : ℕ}
    {w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)}
    (hW : IsUnit ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w)) (j : Fin N) :
    IsZeroForcingCombiner w j (zfCombinerVec w j) := by
  intro i hij
  simp [inner_zfCombinerVec_right hW j i, hij]

/-- When $\mathbf{W}^H \mathbf{W}$ is invertible, `zfCombinerVec w j` has unit distortionless
projection onto the desired channel vector $\mathbf{w}_j$:
$\langle \mathbf{v}_j^{(\mathrm{ZF})\star}, \mathbf{w}_j\rangle = 1$. -/
theorem inner_zfCombinerVec_self {K R N : ℕ}
    {w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)}
    (hW : IsUnit ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w)) (j : Fin N) :
    ⟪zfCombinerVec w j, w j⟫_ℂ = 1 := by
  simp [inner_zfCombinerVec_right hW j j]

/-- When $\mathbf{W}^H \mathbf{W}$ is invertible, `zfCombinerVec w j` achieves zero interference
variance $\Sigma_{j_{\mathrm{int}}} = 0$. -/
theorem interferenceVar_zfCombinerVec {K R N : ℕ}
    (δ Q : Fin N → ℝ) {w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)}
    (hW : IsUnit ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w)) (j : Fin N) :
    interferenceVar δ Q w j (zfCombinerVec w j) = 0 :=
  interferenceVar_eq_zero_of_isZeroForcingCombiner δ Q (isZeroForcingCombiner_zfCombinerVec hW j)

/-- **Minimum-Norm Optimality of `zfCombinerVec`** (Subsection IV-B, lines 277–281): among all
zero-forcing combiners $\mathbf{v} \in \mathrm{null}\{\mathbf{w}_i : i \neq j\}$ normalized to
have the same unit desired signal projection $\langle \mathbf{v}, \mathbf{w}_j\rangle = 1$, the
$j$th column `zfCombinerVec w j` of $\mathbf{W}(\mathbf{W}^H \mathbf{W})^{-1}$ has minimal
Euclidean norm $\|\mathbf{v}_j^{(\mathrm{ZF})\star}\|_2 \le \|\mathbf{v}\|_2$. -/
theorem norm_zfCombinerVec_le {K R N : ℕ}
    {w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)}
    (hW : IsUnit ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w))
    {j : Fin N} {v : EuclideanSpace ℂ (Fin K × Fin R)}
    (hzf : IsZeroForcingCombiner w j v) (hunit : ⟪v, w j⟫_ℂ = 1) :
    ‖zfCombinerVec w j‖ ≤ ‖v‖ := by
  have horth_w (i : Fin N) : ⟪v - zfCombinerVec w j, w i⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_zfCombinerVec_right hW j i]
    by_cases hij : i = j
    · subst hij; simp [hunit]
    · simp [hzf i hij, hij]
  have horth : ⟪v - zfCombinerVec w j, zfCombinerVec w j⟫_ℂ = 0 := by
    conv_lhs => rhs; rw [zfCombinerVec_eq_sum w j]
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_right, horth_w i, mul_zero]
  have hpyth :
      ‖v‖ ^ 2 = ‖v - zfCombinerVec w j‖ ^ 2 + ‖zfCombinerVec w j‖ ^ 2 := by
    have hsplit : v = (v - zfCombinerVec w j) + zfCombinerVec w j := (sub_add_cancel v _).symm
    conv_lhs => rw [hsplit]
    rw [sq, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v - zfCombinerVec w j)
        (zfCombinerVec w j) horth]
  have hsq : ‖zfCombinerVec w j‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    linarith [sq_nonneg ‖v - zfCombinerVec w j‖]
  rwa [← Real.sqrt_sq (norm_nonneg (zfCombinerVec w j)), ← Real.sqrt_sq (norm_nonneg v),
    Real.sqrt_le_sqrt_iff (sq_nonneg _)]

/-- When sensor noise is zero ($\sigma_{n_k}^2 = 0$, or under isotropic fusion-center noise),
`zfCombinerVec w j` maximizes `objectSinr` among all distortionless zero-forcing combiners
$\mathbf{v}$ satisfying `IsZeroForcingCombiner w j v` and $\langle \mathbf{v},
\mathbf{w}_j\rangle = 1$. -/
theorem objectSinr_le_zfCombinerVec_of_zero_sensor_noise {K R N : ℕ}
    {δ Q : Fin N → ℝ} {j : Fin N} (hδ : 0 ≤ δ j) (hQ : 0 ≤ Q j)
    {w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)}
    (hW : IsUnit ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w))
    (α : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq)
    {v : EuclideanSpace ℂ (Fin K × Fin R)}
    (hzf : IsZeroForcingCombiner w j v) (hunit : ⟪v, w j⟫_ℂ = 1) :
    objectSinr δ Q w α 0 f σ_fc_sq j v ≤
      objectSinr δ Q w α 0 f σ_fc_sq j (zfCombinerVec w j) := by
  rw [objectSinr_eq_objectSnr_of_isZeroForcingCombiner δ Q α 0 f σ_fc_sq hzf,
    objectSinr_eq_objectSnr_of_isZeroForcingCombiner δ Q α 0 f σ_fc_sq
      (isZeroForcingCombiner_zfCombinerVec hW j),
    objectSnr_def, objectSnr_def, sensorNoiseVar_zero_right, sensorNoiseVar_zero_right, zero_add,
    zero_add, desiredSignalVar_def, desiredSignalVar_def, hunit, inner_zfCombinerVec_self hW j,
    norm_one, one_pow, mul_one, fcNoiseVar_def, fcNoiseVar_def]
  have hzf_ne : zfCombinerVec w j ≠ 0 := by
    intro h0
    have h1 := inner_zfCombinerVec_self hW j
    rw [h0, inner_zero_left] at h1
    exact zero_ne_one h1
  have hpos : 0 < σ_fc_sq * ‖zfCombinerVec w j‖ ^ 2 := by
    have : 0 < ‖zfCombinerVec w j‖ := norm_pos_iff.mpr hzf_ne
    positivity
  have hle : σ_fc_sq * ‖zfCombinerVec w j‖ ^ 2 ≤ σ_fc_sq * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_zfCombinerVec_le hW hzf hunit) 2) hfc.le
  exact div_le_div_of_nonneg_left (mul_nonneg hδ hQ) hpos hle

/-! ### Subsection IV-C: Minimum Mean-Squared Error (MMSE) Combining (Eqs. (22)–(23)) -/

/-- Interference-plus-noise covariance matrix
$\mathbf{R}_{\mathrm{int}+n, j} = \sum_{i \neq j} \delta_i Q_i \mathbf{w}_i \mathbf{w}_i^H +
\boldsymbol{\Sigma}_n$ when decoding target $j$ (Subsection IV-C of `arXiv:2205.08263v1`). -/
noncomputable def intPlusNoiseCov {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) :
    Matrix (Fin K × Fin R) (Fin K × Fin R) ℂ :=
  (∑ i ∈ Finset.univ.erase j, ((δ i * Q i : ℝ) : ℂ) • vecOuter (w i)) +
    totalNoiseCov α σ_sq_s f σ_fc_sq

/-- Definitional expansion of `intPlusNoiseCov`. -/
theorem intPlusNoiseCov_def {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) :
    intPlusNoiseCov δ Q w α σ_sq_s f σ_fc_sq j =
      (∑ i ∈ Finset.univ.erase j, ((δ i * Q i : ℝ) : ℂ) • vecOuter (w i)) +
        totalNoiseCov α σ_sq_s f σ_fc_sq := rfl

/-- Total received signal covariance matrix
$\mathbf{R}_y = \sum_{i=1}^N \delta_i Q_i \mathbf{w}_i \mathbf{w}_i^H + \boldsymbol{\Sigma}_n$
inverted in the MMSE filter (Eq. (23), `\eqref{Mmse1}` of `arXiv:2205.08263v1`). -/
noncomputable def rxTotalCov {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) :
    Matrix (Fin K × Fin R) (Fin K × Fin R) ℂ :=
  (∑ i : Fin N, ((δ i * Q i : ℝ) : ℂ) • vecOuter (w i)) +
    totalNoiseCov α σ_sq_s f σ_fc_sq

/-- Definitional expansion of `rxTotalCov`. -/
theorem rxTotalCov_def {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) :
    rxTotalCov δ Q w α σ_sq_s f σ_fc_sq =
      (∑ i : Fin N, ((δ i * Q i : ℝ) : ℂ) • vecOuter (w i)) +
        totalNoiseCov α σ_sq_s f σ_fc_sq := rfl

/-- Rank-one decomposition $\mathbf{R}_y = \mathbf{R}_{\mathrm{int}+n, j} +
\delta_j Q_j \mathbf{w}_j \mathbf{w}_j^H$ separating the target $j$ outer product from the
interference-plus-noise covariance. -/
theorem rxTotalCov_eq_intPlusNoiseCov_add {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) :
    rxTotalCov δ Q w α σ_sq_s f σ_fc_sq =
      intPlusNoiseCov δ Q w α σ_sq_s f σ_fc_sq j +
        ((δ j * Q j : ℝ) : ℂ) • vecOuter (w j) := by
  rw [rxTotalCov, intPlusNoiseCov, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; abel

/-- The real quadratic form of `intPlusNoiseCov` equals the total interference-plus-noise variance
$\Sigma_{j_{\mathrm{int}}} + \Sigma_{j_{n_{\mathrm{s}}}} + \Sigma_{j_{n_{\mathrm{fc}}}}$ (the
denominator of `objectSinr` in Eq. (15), `\eqref{Sinr}`). -/
theorem re_dotProduct_star_intPlusNoiseCov_mulVec {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) (v : EuclideanSpace ℂ (Fin K × Fin R)) :
    (star v.ofLp ⬝ᵥ (intPlusNoiseCov δ Q w α σ_sq_s f σ_fc_sq j).mulVec v.ofLp).re =
      interferenceVar δ Q w j v + sensorNoiseVar α σ_sq_s f v + fcNoiseVar σ_fc_sq v := by
  rw [intPlusNoiseCov, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
    ← interferenceVar_eq_re_quadForm, re_dotProduct_star_totalNoiseCov_mulVec, add_assoc]

/-- The real quadratic form of `rxTotalCov` equals the sum of the desired signal variance and the
interference-plus-noise variance:
$\mathrm{Re}(\mathbf{v}^H \mathbf{R}_y \mathbf{v}) = \Sigma_{j_{\mathrm{des}}} +
\Sigma_{j_{\mathrm{int}}} + \Sigma_{j_{n_{\mathrm{s}}}} + \Sigma_{j_{n_{\mathrm{fc}}}}$. -/
theorem re_dotProduct_star_rxTotalCov_mulVec {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) (v : EuclideanSpace ℂ (Fin K × Fin R)) :
    (star v.ofLp ⬝ᵥ (rxTotalCov δ Q w α σ_sq_s f σ_fc_sq).mulVec v.ofLp).re =
      desiredSignalVar (δ j) (Q j) (w j) v +
        (interferenceVar δ Q w j v + sensorNoiseVar α σ_sq_s f v + fcNoiseVar σ_fc_sq v) := by
  rw [rxTotalCov_eq_intPlusNoiseCov_add _ _ _ _ _ _ _ j, Matrix.add_mulVec, dotProduct_add,
    Complex.add_re, re_dotProduct_star_intPlusNoiseCov_mulVec, ← desiredSignalVar_eq_re_quadForm,
    add_comm]

private theorem sum_smul_vecOuter_posSemidef {ι : Type*} [Finite ι] {N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ ι) (s : Finset (Fin N)) :
    (∑ i ∈ s, ((δ i * Q i : ℝ) : ℂ) • vecOuter (w i)).PosSemidef := by
  refine posSemidef_sum s fun i _ ↦ ?_
  exact (vecOuter_posSemidef (w i)).smul (ofReal_nonneg_complex (mul_nonneg (hδ i) (hQ i)))

/-- When $\delta_i, Q_i, \alpha_k, \sigma_{n_k}^2 \ge 0$ and $\sigma_{\mathrm{fc}}^2 > 0$, the
interference-plus-noise covariance matrix $\mathbf{R}_{\mathrm{int}+n, j}$ is strictly positive
definite. -/
theorem intPlusNoiseCov_posDef {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (j : Fin N) :
    (intPlusNoiseCov δ Q w α σ_sq_s f σ_fc_sq j).PosDef :=
  PosDef.posSemidef_add (sum_smul_vecOuter_posSemidef hδ hQ w (Finset.univ.erase j))
    (totalNoiseCov_posDef hα hσ hfc f)

/-- When $\delta_i, Q_i, \alpha_k, \sigma_{n_k}^2 \ge 0$ and $\sigma_{\mathrm{fc}}^2 > 0$, the
interference-plus-noise covariance matrix $\mathbf{R}_{\mathrm{int}+n, j}$ is invertible. -/
theorem intPlusNoiseCov_isUnit {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (j : Fin N) :
    IsUnit (intPlusNoiseCov δ Q w α σ_sq_s f σ_fc_sq j) :=
  (intPlusNoiseCov_posDef hδ hQ w hα hσ f hfc j).isUnit

/-- When $\delta_i, Q_i, \alpha_k, \sigma_{n_k}^2 \ge 0$ and $\sigma_{\mathrm{fc}}^2 > 0$, the
total received covariance matrix $\mathbf{R}_y$ is strictly positive definite. -/
theorem rxTotalCov_posDef {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) :
    (rxTotalCov δ Q w α σ_sq_s f σ_fc_sq).PosDef :=
  PosDef.posSemidef_add (sum_smul_vecOuter_posSemidef hδ hQ w Finset.univ)
    (totalNoiseCov_posDef hα hσ hfc f)

/-- When $\delta_i, Q_i, \alpha_k, \sigma_{n_k}^2 \ge 0$ and $\sigma_{\mathrm{fc}}^2 > 0$, the
total received covariance matrix $\mathbf{R}_y$ is invertible. -/
theorem rxTotalCov_isUnit {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) :
    IsUnit (rxTotalCov δ Q w α σ_sq_s f σ_fc_sq) :=
  (rxTotalCov_posDef hδ hQ w hα hσ f hfc).isUnit

/-- MMSE post-processing vector
$\mathbf{v}_j^{(\mathrm{MMSE})} = \left(\sum_{i=1}^N \delta_i Q_i \mathbf{w}_i \mathbf{w}_i^H +
\boldsymbol{\Sigma}_n\right)^{-1} \mathbf{w}_j$ as written in Eq. (23) (`\eqref{Mmse1}`) of
`arXiv:2205.08263v1`. -/
noncomputable def mmseCombiner {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) :
    EuclideanSpace ℂ (Fin K × Fin R) :=
  WithLp.toLp 2 ((rxTotalCov δ Q w α σ_sq_s f σ_fc_sq)⁻¹.mulVec (w j).ofLp)

/-- Definitional expansion of `mmseCombiner`. -/
theorem mmseCombiner_def {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) :
    mmseCombiner δ Q w α σ_sq_s f σ_fc_sq j =
      WithLp.toLp 2 ((rxTotalCov δ Q w α σ_sq_s f σ_fc_sq)⁻¹.mulVec (w j).ofLp) := rfl

/-- Exact Wiener MMSE post-processing vector
$\mathbf{v}_j^{(\mathrm{Wiener})} = \sqrt{\delta_j} Q_j \left(\sum_{i=1}^N \delta_i Q_i
\mathbf{w}_i \mathbf{w}_i^H + \boldsymbol{\Sigma}_n\right)^{-1} \mathbf{w}_j$ minimizing the
unscaled mean-squared error $\mathbb{E}\{|l_j - z_j(\mathbf{v}_j)|^2\}$ in Eq. (22) of
`arXiv:2205.08263v1`. -/
noncomputable def wienerMmseCombiner {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) :
    EuclideanSpace ℂ (Fin K × Fin R) :=
  ((Real.sqrt (δ j) * Q j : ℝ) : ℂ) • mmseCombiner δ Q w α σ_sq_s f σ_fc_sq j

/-- Definitional expansion of `wienerMmseCombiner`. -/
theorem wienerMmseCombiner_def {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) :
    wienerMmseCombiner δ Q w α σ_sq_s f σ_fc_sq j =
      ((Real.sqrt (δ j) * Q j : ℝ) : ℂ) • mmseCombiner δ Q w α σ_sq_s f σ_fc_sq j := rfl

/-- Mean-squared error objective functional
$\mathrm{MSE}_j(\mathbf{v}_j) = \mathbb{E}\{|l_j - z_j(\mathbf{v}_j)|^2\} =
Q_j - 2 \sqrt{\delta_j} Q_j \mathrm{Re}(\langle \mathbf{v}_j, \mathbf{w}_j\rangle) +
\mathrm{Re}(\mathbf{v}_j^H \mathbf{R}_y \mathbf{v}_j)$ of Eq. (22) in `arXiv:2205.08263v1`. -/
noncomputable def mseFunctional {K R : ℕ}
    (Q_j δ_j : ℝ) (w_j : EuclideanSpace ℂ (Fin K × Fin R))
    (R_y : Matrix (Fin K × Fin R) (Fin K × Fin R) ℂ)
    (v : EuclideanSpace ℂ (Fin K × Fin R)) : ℝ :=
  Q_j - 2 * Real.sqrt δ_j * Q_j * (⟪v, w_j⟫_ℂ).re + (star v.ofLp ⬝ᵥ R_y.mulVec v.ofLp).re

/-- Definitional expansion of `mseFunctional`. -/
theorem mseFunctional_def {K R : ℕ}
    (Q_j δ_j : ℝ) (w_j : EuclideanSpace ℂ (Fin K × Fin R))
    (R_y : Matrix (Fin K × Fin R) (Fin K × Fin R) ℂ)
    (v : EuclideanSpace ℂ (Fin K × Fin R)) :
    mseFunctional Q_j δ_j w_j R_y v =
      Q_j - 2 * Real.sqrt δ_j * Q_j * (⟪v, w_j⟫_ℂ).re +
        (star v.ofLp ⬝ᵥ R_y.mulVec v.ofLp).re := rfl

private theorem dotProduct_star_eq_inner {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℂ ι) :
    star x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫_ℂ := by
  simp only [dotProduct, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def]
  refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem isHermitian_im_dotProduct_mulVec_eq_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    (star x ⬝ᵥ A.mulVec x).im = 0 := by
  have h := hA.star_dotProduct_mulVec_comm x x
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private theorem isHermitian_dotProduct_mulVec_eq_ofReal_re {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    star x ⬝ᵥ A.mulVec x = ((star x ⬝ᵥ A.mulVec x).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [isHermitian_im_dotProduct_mulVec_eq_zero hA x]

private theorem posSemidef_re_dotProduct_mulVec_nonneg {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (x : ι → ℂ) :
    0 ≤ (star x ⬝ᵥ A.mulVec x).re :=
  (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).1

private theorem posDef_re_dotProduct_mulVec_pos {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {x : ι → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ A.mulVec x).re :=
  (RCLike.pos_iff.mp (hA.dotProduct_mulVec_pos hx)).1

private theorem posDef_mulVec_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) (x : ι → ℂ) :
    A.mulVec (A⁻¹.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit),
    Matrix.one_mulVec]

private theorem posDef_inv_mulVec_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) (x : ι → ℂ) :
    A⁻¹.mulVec (A.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA.isUnit),
    Matrix.one_mulVec]

/-- Completing-the-square identity for `mseFunctional`: for every combiner $\mathbf{v}$,
$\mathrm{MSE}_j(\mathbf{v}) - \mathrm{MSE}_j(\mathbf{v}_j^{(\mathrm{Wiener})}) =
\mathrm{Re}\!\left((\mathbf{v} - \mathbf{v}_j^{(\mathrm{Wiener})})^H \mathbf{R}_y
(\mathbf{v} - \mathbf{v}_j^{(\mathrm{Wiener})})\right)$. -/
theorem mseFunctional_sub_wienerMmseCombiner {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (j : Fin N)
    (v : EuclideanSpace ℂ (Fin K × Fin R)) :
    let R_y := rxTotalCov δ Q w α σ_sq_s f σ_fc_sq
    let v_w := wienerMmseCombiner δ Q w α σ_sq_s f σ_fc_sq j
    mseFunctional (Q j) (δ j) (w j) R_y v - mseFunctional (Q j) (δ j) (w j) R_y v_w =
      (star (v - v_w).ofLp ⬝ᵥ R_y.mulVec (v - v_w).ofLp).re := by
  intro R_y v_w
  have hRy : R_y.PosDef := rxTotalCov_posDef hδ hQ w hα hσ f hfc
  have hR_vw : R_y.mulVec v_w.ofLp = ((Real.sqrt (δ j) * Q j : ℝ) : ℂ) • (w j).ofLp := by
    change R_y.mulVec (((Real.sqrt (δ j) * Q j : ℝ) : ℂ) • (R_y⁻¹.mulVec (w j).ofLp)) = _
    rw [Matrix.mulVec_smul, posDef_mulVec_inv_mulVec hRy]
  have hquad_diff :
      star (v - v_w).ofLp ⬝ᵥ R_y.mulVec (v - v_w).ofLp =
        star v.ofLp ⬝ᵥ R_y.mulVec v.ofLp -
          star v.ofLp ⬝ᵥ R_y.mulVec v_w.ofLp -
          star (star v.ofLp ⬝ᵥ R_y.mulVec v_w.ofLp) +
          star v_w.ofLp ⬝ᵥ R_y.mulVec v_w.ofLp := by
    change star (v.ofLp - v_w.ofLp) ⬝ᵥ R_y.mulVec (v.ofLp - v_w.ofLp) = _
    rw [Matrix.mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hRy.isHermitian.star_dotProduct_mulVec_comm v.ofLp v_w.ofLp]; ring
  have hre_v :
      (star v.ofLp ⬝ᵥ R_y.mulVec v_w.ofLp).re =
        Real.sqrt (δ j) * Q j * (⟪v, w j⟫_ℂ).re := by
    rw [hR_vw, dotProduct_smul, smul_eq_mul, dotProduct_star_eq_inner, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre_vw :
      (star v_w.ofLp ⬝ᵥ R_y.mulVec v_w.ofLp).re =
        Real.sqrt (δ j) * Q j * (⟪v_w, w j⟫_ℂ).re := by
    rw [hR_vw, dotProduct_smul, smul_eq_mul, dotProduct_star_eq_inner, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre_diff := congrArg Complex.re hquad_diff
  simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re] at hre_diff
  rw [hre_diff, hre_v, mseFunctional, mseFunctional, hre_vw]; ring

/-- **Global Wiener MSE Optimality** (Eq. (22) of `arXiv:2205.08263v1`): `wienerMmseCombiner`
globally minimizes `mseFunctional` over all combining vectors $\mathbf{v} \in
\mathbb{C}^{K \times R}$. -/
theorem mseFunctional_wienerMmseCombiner_le {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (j : Fin N)
    (v : EuclideanSpace ℂ (Fin K × Fin R)) :
    let R_y := rxTotalCov δ Q w α σ_sq_s f σ_fc_sq
    mseFunctional (Q j) (δ j) (w j) R_y (wienerMmseCombiner δ Q w α σ_sq_s f σ_fc_sq j) ≤
      mseFunctional (Q j) (δ j) (w j) R_y v := by
  intro R_y
  rw [← sub_nonneg, mseFunctional_sub_wienerMmseCombiner hδ hQ w hα hσ f hfc j v]
  exact posSemidef_re_dotProduct_mulVec_nonneg
    (rxTotalCov_posDef hδ hQ w hα hσ f hfc).posSemidef _

/-- **Uniqueness of the Global Wiener MSE Minimizer**: a combiner $\mathbf{v}$ achieves the
minimum mean-squared error in Eq. (22) if and only if $\mathbf{v} =
\mathbf{v}_j^{(\mathrm{Wiener})}$. -/
theorem mseFunctional_eq_wienerMmseCombiner_iff {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (j : Fin N)
    (v : EuclideanSpace ℂ (Fin K × Fin R)) :
    let R_y := rxTotalCov δ Q w α σ_sq_s f σ_fc_sq
    let v_w := wienerMmseCombiner δ Q w α σ_sq_s f σ_fc_sq j
    mseFunctional (Q j) (δ j) (w j) R_y v = mseFunctional (Q j) (δ j) (w j) R_y v_w ↔
      v = v_w := by
  intro R_y v_w
  have hRy : R_y.PosDef := rxTotalCov_posDef hδ hQ w hα hσ f hfc
  rw [← sub_eq_zero, mseFunctional_sub_wienerMmseCombiner hδ hQ w hα hσ f hfc j v]
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, sub_self]; simp⟩
  by_contra hne
  have hne_lp : (v - v_w).ofLp ≠ 0 := fun h ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h))
  exact (posDef_re_dotProduct_mulVec_pos hRy hne_lp).ne' h0

/-- Concrete witness for the missing Wiener scale factor $\sqrt{\delta_j} Q_j$ between Eq. (22)
and Eq. (23) (`\eqref{Mmse1}`): for $K = R = N = 1$, $\delta_0 = 4$, $Q_0 = 1$, $\alpha_0 = 1$,
$g_{0, 0} = 1$, $f_{0, 0} = 1$, $\sigma_{n_0}^2 = 0$, and $\sigma_{\mathrm{fc}}^2 = 1$, the
received covariance is $R_y = 5$, `wienerMmseCombiner` ($v = 2/5$) achieves the minimum
$\mathrm{MSE} = 1/5$, whereas `mmseCombiner` ($v = 1/5$, Eq. (23)) has strictly larger
$\mathrm{MSE} = 2/5 > 1/5$. -/
theorem exists_mmseCombiner_mse_gt_wienerMmseCombiner :
    let δ : Fin 1 → ℝ := fun _ ↦ 4
    let Q : Fin 1 → ℝ := fun _ ↦ 1
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let σ_sq_s : Fin 1 → ℝ := fun _ ↦ 0
    let f : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let w : Fin 1 → EuclideanSpace ℂ (Fin 1 × Fin 1) :=
      fun _ ↦ vmaciChannelVec α (fun _ ↦ 1) f
    let R_y := rxTotalCov δ Q w α σ_sq_s f 1
    mseFunctional (Q 0) (δ 0) (w 0) R_y (wienerMmseCombiner δ Q w α σ_sq_s f 1 0) <
      mseFunctional (Q 0) (δ 0) (w 0) R_y (mmseCombiner δ Q w α σ_sq_s f 1 0) := by
  intro δ Q α σ_sq_s f w R_y
  have hδ : ∀ i, 0 ≤ δ i := fun _ ↦ by norm_num [δ]
  have hQ : ∀ i, 0 ≤ Q i := fun _ ↦ by norm_num [Q]
  have hα : ∀ k, 0 ≤ α k := fun _ ↦ by norm_num [α]
  have hσ : ∀ k, 0 ≤ σ_sq_s k := fun _ ↦ by norm_num [σ_sq_s]
  have hfc : (0 : ℝ) < 1 := zero_lt_one
  have hle := mseFunctional_wienerMmseCombiner_le hδ hQ w hα hσ f hfc 0
    (mmseCombiner δ Q w α σ_sq_s f 1 0)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h_eq_vec :=
    (mseFunctional_eq_wienerMmseCombiner_iff hδ hQ w hα hσ f hfc 0
      (mmseCombiner δ Q w α σ_sq_s f 1 0)).mp heq.symm
  have hsqrt4 : Real.sqrt (δ 0) * Q 0 = 2 := by
    change Real.sqrt 4 * 1 = 2
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have h_two :
      wienerMmseCombiner δ Q w α σ_sq_s f 1 0 =
        (2 : ℂ) • mmseCombiner δ Q w α σ_sq_s f 1 0 := by
    rw [wienerMmseCombiner_def, hsqrt4]; norm_cast
  have h_mmse_zero : mmseCombiner δ Q w α σ_sq_s f 1 0 = 0 := by
    have hsub :
        (2 : ℂ) • mmseCombiner δ Q w α σ_sq_s f 1 0 -
          (1 : ℂ) • mmseCombiner δ Q w α σ_sq_s f 1 0 = 0 := by
      rw [one_smul, ← h_two, ← h_eq_vec, sub_self]
    rwa [← sub_smul, show (2 : ℂ) - 1 = 1 by norm_num, one_smul] at hsub
  have hRy : R_y.PosDef := rxTotalCov_posDef hδ hQ w hα hσ f hfc
  have hw0_zero : (w 0).ofLp = 0 := by
    have hmul : R_y.mulVec (mmseCombiner δ Q w α σ_sq_s f 1 0).ofLp = (w 0).ofLp :=
      posDef_mulVec_inv_mulVec hRy (w 0).ofLp
    rw [h_mmse_zero] at hmul
    simpa using hmul.symm
  have hw0_apply : w 0 (0, 0) = 1 := by
    change vmaciChannelVec α (fun _ ↦ 1) f (0, 0) = 1
    rw [vmaciChannelVec_apply]
    change (Real.sqrt 1 : ℂ) * 1 * 1 = 1; simp
  have hw0_apply_zero : w 0 (0, 0) = 0 := congrFun hw0_zero (0, 0)
  rw [hw0_apply] at hw0_apply_zero
  exact one_ne_zero hw0_apply_zero

/-- Action of $\mathbf{R}_y = \mathbf{R}_{\mathrm{int}+n, j} + \delta_j Q_j \mathbf{w}_j
\mathbf{w}_j^H$ on $\mathbf{R}_{\mathrm{int}+n, j}^{-1} \mathbf{w}_j$:
$\mathbf{R}_y (\mathbf{R}_{\mathrm{int}+n, j}^{-1} \mathbf{w}_j) =
(1 + \delta_j Q_j \mathbf{w}_j^H \mathbf{R}_{\mathrm{int}+n, j}^{-1} \mathbf{w}_j)
\mathbf{w}_j$. -/
theorem rxTotalCov_mulVec_intPlusNoiseCov_inv_mulVec {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (j : Fin N) :
    let R_in := intPlusNoiseCov δ Q w α σ_sq_s f σ_fc_sq j
    let q : ℝ := (star (w j).ofLp ⬝ᵥ R_in⁻¹.mulVec (w j).ofLp).re
    (rxTotalCov δ Q w α σ_sq_s f σ_fc_sq).mulVec (R_in⁻¹.mulVec (w j).ofLp) =
      ((1 + δ j * Q j * q : ℝ) : ℂ) • (w j).ofLp := by
  intro R_in q
  have hRin : R_in.PosDef := intPlusNoiseCov_posDef hδ hQ w hα hσ f hfc j
  rw [rxTotalCov_eq_intPlusNoiseCov_add _ _ _ _ _ _ _ j]
  change (R_in + ((δ j * Q j : ℝ) : ℂ) • vecOuter (w j)).mulVec (R_in⁻¹.mulVec (w j).ofLp) = _
  rw [Matrix.add_mulVec, posDef_mulVec_inv_mulVec hRin, Matrix.smul_mulVec,
    vecOuter_mulVec (w j) (WithLp.toLp 2 (R_in⁻¹.mulVec (w j).ofLp))]
  have hinner :
      ⟪w j, WithLp.toLp 2 (R_in⁻¹.mulVec (w j).ofLp)⟫_ℂ = (q : ℂ) := by
    rw [← dotProduct_star_eq_inner]
    exact isHermitian_dotProduct_mulVec_eq_ofReal_re hRin.inv.isHermitian (w j).ofLp
  rw [hinner]
  ext kr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- Rank-one Sherman–Morrison collinearity between `mmseCombiner`
($\mathbf{R}_y^{-1} \mathbf{w}_j$) and $\mathbf{R}_{\mathrm{int}+n, j}^{-1} \mathbf{w}_j$:
$\mathbf{R}_{\mathrm{int}+n, j}^{-1} \mathbf{w}_j =
(1 + \delta_j Q_j \mathbf{w}_j^H \mathbf{R}_{\mathrm{int}+n, j}^{-1} \mathbf{w}_j)
\mathbf{v}_j^{(\mathrm{MMSE})}$. -/
theorem intPlusNoiseCov_inv_mulVec_eq_smul_mmseCombiner {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (j : Fin N) :
    let R_in := intPlusNoiseCov δ Q w α σ_sq_s f σ_fc_sq j
    let q : ℝ := (star (w j).ofLp ⬝ᵥ R_in⁻¹.mulVec (w j).ofLp).re
    WithLp.toLp 2 (R_in⁻¹.mulVec (w j).ofLp) =
      ((1 + δ j * Q j * q : ℝ) : ℂ) • mmseCombiner δ Q w α σ_sq_s f σ_fc_sq j := by
  intro R_in q
  have hRy : (rxTotalCov δ Q w α σ_sq_s f σ_fc_sq).PosDef :=
    rxTotalCov_posDef hδ hQ w hα hσ f hfc
  have hmul :=
    congrArg (rxTotalCov δ Q w α σ_sq_s f σ_fc_sq)⁻¹.mulVec
      (rxTotalCov_mulVec_intPlusNoiseCov_inv_mulVec hδ hQ w hα hσ f hfc j)
  dsimp only at hmul
  rw [posDef_inv_mulVec_mulVec hRy, Matrix.mulVec_smul] at hmul
  exact congrArg (WithLp.toLp 2) hmul

/-- Explicit rank-one Sherman–Morrison representation of `mmseCombiner`:
$\mathbf{v}_j^{(\mathrm{MMSE})} =
(1 + \delta_j Q_j \mathbf{w}_j^H \mathbf{R}_{\mathrm{int}+n, j}^{-1} \mathbf{w}_j)^{-1}
\mathbf{R}_{\mathrm{int}+n, j}^{-1} \mathbf{w}_j$. -/
theorem mmseCombiner_eq_inv_smul_intPlusNoiseCov_inv {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (j : Fin N) :
    let R_in := intPlusNoiseCov δ Q w α σ_sq_s f σ_fc_sq j
    let q : ℝ := (star (w j).ofLp ⬝ᵥ R_in⁻¹.mulVec (w j).ofLp).re
    mmseCombiner δ Q w α σ_sq_s f σ_fc_sq j =
      (((1 + δ j * Q j * q)⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (R_in⁻¹.mulVec (w j).ofLp) := by
  intro R_in q
  have hRin : R_in.PosDef := intPlusNoiseCov_posDef hδ hQ w hα hσ f hfc j
  have hq : 0 ≤ q := posSemidef_re_dotProduct_mulVec_nonneg hRin.inv.posSemidef (w j).ofLp
  have hden : 0 < 1 + δ j * Q j * q := by
    have := hδ j; have := hQ j; positivity
  rw [intPlusNoiseCov_inv_mulVec_eq_smul_mmseCombiner hδ hQ w hα hσ f hfc j, smul_smul]
  have hcancel : (((1 + δ j * Q j * q)⁻¹ : ℝ) : ℂ) * ((1 + δ j * Q j * q : ℝ) : ℂ) = 1 := by
    norm_cast; exact inv_mul_cancel₀ hden.ne'
  rw [hcancel, one_smul]

/-- Closed-form SINR of `mmseCombiner` (Eq. (23), `\eqref{Mmse1}`):
$\rho_j(\mathbf{v}_j^{(\mathrm{MMSE})}) =
\delta_j Q_j \mathrm{Re}(\mathbf{w}_j^H \mathbf{R}_{\mathrm{int}+n, j}^{-1} \mathbf{w}_j)$. -/
theorem objectSinr_mmseCombiner_eq {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (j : Fin N) :
    let R_in := intPlusNoiseCov δ Q w α σ_sq_s f σ_fc_sq j
    objectSinr δ Q w α σ_sq_s f σ_fc_sq j (mmseCombiner δ Q w α σ_sq_s f σ_fc_sq j) =
      δ j * Q j * (star (w j).ofLp ⬝ᵥ R_in⁻¹.mulVec (w j).ofLp).re := by
  intro R_in
  have hRin : R_in.PosDef := intPlusNoiseCov_posDef hδ hQ w hα hσ f hfc j
  set q : ℝ := (star (w j).ofLp ⬝ᵥ R_in⁻¹.mulVec (w j).ofLp).re
  have hq_nonneg : 0 ≤ q := posSemidef_re_dotProduct_mulVec_nonneg hRin.inv.posSemidef (w j).ofLp
  have hden_pos : 0 < 1 + δ j * Q j * q := by
    have := hδ j; have := hQ j; positivity
  have hc_ne : ((1 + δ j * Q j * q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  set u : EuclideanSpace ℂ (Fin K × Fin R) := WithLp.toLp 2 (R_in⁻¹.mulVec (w j).ofLp)
  have hu_eq : u = ((1 + δ j * Q j * q : ℝ) : ℂ) • mmseCombiner δ Q w α σ_sq_s f σ_fc_sq j :=
    intPlusNoiseCov_inv_mulVec_eq_smul_mmseCombiner hδ hQ w hα hσ f hfc j
  rw [← objectSinr_smul δ Q w α σ_sq_s f σ_fc_sq j _ hc_ne, ← hu_eq, objectSinr_def,
    ← re_dotProduct_star_intPlusNoiseCov_mulVec, desiredSignalVar_def]
  have hR_u : R_in.mulVec u.ofLp = (w j).ofLp := posDef_mulVec_inv_mulVec hRin (w j).ofLp
  have h_inner_u : ⟪u, w j⟫_ℂ = (q : ℂ) := by
    rw [← dotProduct_star_eq_inner]
    have hcomm := hRin.inv.isHermitian.star_dotProduct_mulVec_comm (w j).ofLp (w j).ofLp
    have hsymm : star u.ofLp ⬝ᵥ (w j).ofLp = star (w j).ofLp ⬝ᵥ R_in⁻¹.mulVec (w j).ofLp := by
      calc
        star u.ofLp ⬝ᵥ (w j).ofLp
          = star (star (w j).ofLp ⬝ᵥ u.ofLp) := by
            simp [dotProduct, star_sum, star_mul, mul_comm]
        _ = star (w j).ofLp ⬝ᵥ R_in⁻¹.mulVec (w j).ofLp := hcomm
    rw [hsymm]
    exact isHermitian_dotProduct_mulVec_eq_ofReal_re hRin.inv.isHermitian (w j).ofLp
  have h_den_u : (star u.ofLp ⬝ᵥ R_in.mulVec u.ofLp).re = q := by
    rw [hR_u, dotProduct_star_eq_inner, h_inner_u, Complex.ofReal_re]
  change δ j * Q j * ‖⟪u, w j⟫_ℂ‖ ^ 2 / (star u.ofLp ⬝ᵥ R_in.mulVec u.ofLp).re = _
  rw [h_inner_u, h_den_u, Complex.norm_real, Real.norm_of_nonneg hq_nonneg, sq, mul_div_assoc]
  by_cases hq0 : q = 0
  · simp [hq0]
  · rw [mul_div_cancel_right₀ q hq0]

/-- **Global SINR Optimality of the MMSE Receiver** (Section IV, line 255 and Subsection IV-C,
Eq. (23), `\eqref{Mmse1}` of `arXiv:2205.08263v1`): `mmseCombiner` maximizes `objectSinr` over all
linear post-processing vectors $\mathbf{v} \in \mathbb{C}^{K \times R}$. -/
theorem objectSinr_le_mmseCombiner {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (j : Fin N)
    (v : EuclideanSpace ℂ (Fin K × Fin R)) :
    objectSinr δ Q w α σ_sq_s f σ_fc_sq j v ≤
      objectSinr δ Q w α σ_sq_s f σ_fc_sq j (mmseCombiner δ Q w α σ_sq_s f σ_fc_sq j) := by
  set R_in := intPlusNoiseCov δ Q w α σ_sq_s f σ_fc_sq j
  have hRin : R_in.PosDef := intPlusNoiseCov_posDef hδ hQ w hα hσ f hfc j
  rw [objectSinr_mmseCombiner_eq hδ hQ w hα hσ f hfc j]
  by_cases hv : v = 0
  · rw [hv, objectSinr_zero]
    have hq_nonneg : 0 ≤ (star (w j).ofLp ⬝ᵥ R_in⁻¹.mulVec (w j).ofLp).re :=
      posSemidef_re_dotProduct_mulVec_nonneg hRin.inv.posSemidef (w j).ofLp
    have := hδ j; have := hQ j; positivity
  · rw [objectSinr_def, ← re_dotProduct_star_intPlusNoiseCov_mulVec, desiredSignalVar_def]
    have hv_lp : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 h)
    have hden_pos : 0 < (star v.ofLp ⬝ᵥ R_in.mulVec v.ofLp).re :=
      posDef_re_dotProduct_mulVec_pos hRin hv_lp
    change δ j * Q j * ‖⟪v, w j⟫_ℂ‖ ^ 2 / (star v.ofLp ⬝ᵥ R_in.mulVec v.ofLp).re ≤ _
    rw [div_le_iff₀ hden_pos]
    set u : (Fin K × Fin R) → ℂ := R_in⁻¹.mulVec (w j).ofLp
    have hR_u : R_in.mulVec u = (w j).ofLp := posDef_mulVec_inv_mulVec hRin (w j).ofLp
    have hu_quad : star u ⬝ᵥ (w j).ofLp = star (w j).ofLp ⬝ᵥ R_in⁻¹.mulVec (w j).ofLp := by
      have hcomm := hRin.inv.isHermitian.star_dotProduct_mulVec_comm (w j).ofLp (w j).ofLp
      calc
        star u ⬝ᵥ (w j).ofLp
          = star (star (w j).ofLp ⬝ᵥ u) := by
            simp [dotProduct, star_sum, star_mul, mul_comm]
        _ = star (w j).ofLp ⬝ᵥ R_in⁻¹.mulVec (w j).ofLp := hcomm
    have hcs_complex := hRin.star_dotProduct_mulVec_mul_le v.ofLp u
    dsimp only at hcs_complex
    rw [hR_u, hu_quad, dotProduct_star_eq_inner] at hcs_complex
    have h_lhs :
        star ⟪v, w j⟫_ℂ * ⟪v, w j⟫_ℂ = ((‖⟪v, w j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_mul_self_complex, ← Complex.ofReal_pow]
    have h_rhs :
        (star v.ofLp ⬝ᵥ R_in.mulVec v.ofLp) * (star (w j).ofLp ⬝ᵥ R_in⁻¹.mulVec (w j).ofLp) =
          (((star v.ofLp ⬝ᵥ R_in.mulVec v.ofLp).re *
            (star (w j).ofLp ⬝ᵥ R_in⁻¹.mulVec (w j).ofLp).re : ℝ) : ℂ) := by
      conv_lhs =>
         rw [isHermitian_dotProduct_mulVec_eq_ofReal_re hRin.isHermitian v.ofLp,
          isHermitian_dotProduct_mulVec_eq_ofReal_re hRin.inv.isHermitian (w j).ofLp]
      exact (Complex.ofReal_mul _ _).symm
    rw [h_lhs, h_rhs, ← sub_nonneg, ← Complex.ofReal_sub, RCLike.nonneg_iff] at hcs_complex
    have hsub_nonneg :
        0 ≤ (star v.ofLp ⬝ᵥ R_in.mulVec v.ofLp).re *
          (star (w j).ofLp ⬝ᵥ R_in⁻¹.mulVec (w j).ofLp).re - ‖⟪v, w j⟫_ℂ‖ ^ 2 :=
      hcs_complex.1
    have hcs_real :
        ‖⟪v, w j⟫_ℂ‖ ^ 2 ≤
          (star v.ofLp ⬝ᵥ R_in.mulVec v.ofLp).re *
            (star (w j).ofLp ⬝ᵥ R_in⁻¹.mulVec (w j).ofLp).re := by
      linarith
    have hmul_cs :=
      mul_le_mul_of_nonneg_left hcs_real (mul_nonneg (hδ j) (hQ j))
    linarith

/-- The MMSE combiner achieves at least as large an SINR as the Maximum-Ratio Combining (MRC)
combiner (`mrcCombiner`). -/
theorem objectSinr_mrcCombiner_le_mmseCombiner {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (j : Fin N) :
    objectSinr δ Q w α σ_sq_s f σ_fc_sq j (mrcCombiner α g_j f) ≤
      objectSinr δ Q w α σ_sq_s f σ_fc_sq j (mmseCombiner δ Q w α σ_sq_s f σ_fc_sq j) :=
  objectSinr_le_mmseCombiner hδ hQ w hα hσ f hfc j (mrcCombiner α g_j f)

/-- The MMSE combiner achieves at least as large an SINR as the Zero-Forcing (ZF) combiner
(`zfCombinerVec`). -/
theorem objectSinr_zfCombinerVec_le_mmseCombiner {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (j : Fin N) :
    objectSinr δ Q w α σ_sq_s f σ_fc_sq j (zfCombinerVec w j) ≤
      objectSinr δ Q w α σ_sq_s f σ_fc_sq j (mmseCombiner δ Q w α σ_sq_s f σ_fc_sq j) :=
  objectSinr_le_mmseCombiner hδ hQ w hα hσ f hfc j (zfCombinerVec w j)

/-! ### Uniform-Sensor-Noise ZF Optimality, Whitened ZF, and Colored-Noise Counterexample -/

/-- **Generalized Uniform-Sensor-Noise ZF Optimality** (strengthening
`objectSinr_le_zfCombinerVec_of_zero_sensor_noise`): whenever the active time-slot sensor noise
eigenvalues $\alpha_k \sigma_{n_k}^2 \|\mathbf{f}_k\|_2^2$ take a common value $c$ across all
slots with $\mathbf{f}_k \neq 0$ and $\alpha_k \neq 0$, the unwhitened zero-forcing combiner
`zfCombinerVec w j` maximizes `objectSinr` among **all** zero-forcing combiners $\mathbf{v}$
satisfying `IsZeroForcingCombiner w j v` (without requiring $\langle \mathbf{v},
\mathbf{w}_j\rangle = 1$). -/
theorem objectSinr_le_zfCombinerVec_of_uniform_sensor_noise {K R N : ℕ}
    {δ Q : Fin N → ℝ} {j : Fin N} (hδ : 0 ≤ δ j) (hQ : 0 ≤ Q j)
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq)
    (hW : IsUnit ((vmaciChannelMatrix (fun i ↦ vmaciChannelVec α (g i) f))ᴴ *
      vmaciChannelMatrix (fun i ↦ vmaciChannelVec α (g i) f)))
    (hunif : ∃ c : ℝ, ∀ k : Fin K, f k ≠ 0 → α k ≠ 0 → α k * σ_sq_s k * ‖f k‖ ^ 2 = c)
    {v : EuclideanSpace ℂ (Fin K × Fin R)}
    (hzf : IsZeroForcingCombiner (fun i ↦ vmaciChannelVec α (g i) f) j v) :
    objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j v ≤
      objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j
        (zfCombinerVec (fun i ↦ vmaciChannelVec α (g i) f) j) := by
  set w : Fin N → EuclideanSpace ℂ (Fin K × Fin R) := fun i ↦ vmaciChannelVec α (g i) f
  rcases hunif with ⟨c, hc⟩
  by_cases hinner : ⟪v, w j⟫_ℂ = 0
  · rw [objectSinr_eq_objectSnr_of_isZeroForcingCombiner δ Q α σ_sq_s f σ_fc_sq hzf,
      objectSinr_eq_objectSnr_of_isZeroForcingCombiner δ Q α σ_sq_s f σ_fc_sq
        (isZeroForcingCombiner_zfCombinerVec hW j),
      objectSnr_def, desiredSignalVar_def, hinner, norm_zero, zero_pow two_ne_zero, mul_zero,
      zero_div]
    exact objectSnr_nonneg hδ hQ (w j) hα hσ f hfc.le _
  · have hwj_ne : w j ≠ 0 := fun h0 ↦ hinner (by simp [h0])
    obtain ⟨⟨k₀, r₀⟩, hkr₀⟩ : ∃ kr : Fin K × Fin R, w j kr ≠ 0 := by
      by_contra! h; exact hwj_ne (by ext kr; exact h kr)
    have hα₀ : α k₀ ≠ 0 := fun h0 ↦ hkr₀ (by simp [w, vmaciChannelVec_apply, h0])
    have hf₀ : f k₀ ≠ 0 := fun h0 ↦ hkr₀ (by simp [w, vmaciChannelVec_apply, h0])
    have hlam_pos : 0 < c + σ_fc_sq := by
      have hc0 : 0 ≤ c := by
        rw [← hc k₀ hf₀ hα₀]; have := hα k₀; have := hσ k₀; positivity
      linarith
    let s : ℂ := (star ⟪v, w j⟫_ℂ)⁻¹
    have hs_ne : s ≠ 0 := inv_ne_zero (star_ne_zero.mpr hinner)
    let v' : EuclideanSpace ℂ (Fin K × Fin R) := s • v
    have hv'_unit : ⟪v', w j⟫_ℂ = 1 := by
      simp only [v', s, inner_smul_left, ← Complex.star_def, star_inv₀, star_star]
      exact inv_mul_cancel₀ hinner
    have hv'_zf : IsZeroForcingCombiner w j v' := fun i hij ↦ by
      simp only [v', inner_smul_left, hzf i hij, mul_zero]
    let S : Fin K → ℂ := fun k ↦ ∑ r' : Fin R, star (f k r') * v' (k, r')
    let v_par : EuclideanSpace ℂ (Fin K × Fin R) :=
      WithLp.toLp 2 fun kr ↦
        if f kr.1 = 0 ∨ α kr.1 = 0 then 0
        else (S kr.1 / ((‖f kr.1‖ ^ 2 : ℝ) : ℂ)) * f kr.1 kr.2
    have hfk_sum (k : Fin K) :
        (∑ r : Fin R, star (f k r) * f k r) = ((‖f k‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]; push_cast
      refine Finset.sum_congr rfl fun r _ ↦ star_mul_self_complex _
    have hS_par (k : Fin K) (hf_ne : f k ≠ 0) (hα_ne : α k ≠ 0) :
        (∑ r : Fin R, star (f k r) * v_par (k, r)) = S k := by
      have hcond : ¬ (f k = 0 ∨ α k = 0) := by tauto
      have hnorm_ne : ((‖f k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hf_ne)
      calc
        (∑ r : Fin R, star (f k r) * v_par (k, r))
          = ∑ r : Fin R, (S k / ((‖f k‖ ^ 2 : ℝ) : ℂ)) * (star (f k r) * f k r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            change star (f k r) * (if f k = 0 ∨ α k = 0 then 0
              else (S k / ((‖f k‖ ^ 2 : ℝ) : ℂ)) * f k r) = _
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]; ring
        _ = (S k / ((‖f k‖ ^ 2 : ℝ) : ℂ)) * (∑ r : Fin R, star (f k r) * f k r) :=
            (Finset.mul_sum _ _ _).symm
        _ = S k := by rw [hfk_sum k, div_mul_cancel₀ _ hnorm_ne]
    have hinner_par (i : Fin N) : ⟪v_par, w i⟫_ℂ = ⟪v', w i⟫_ℂ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hslot (u : EuclideanSpace ℂ (Fin K × Fin R)) :
          (∑ r : Fin R, ⟪u (k, r), w i (k, r)⟫_ℂ) =
            (Real.sqrt (α k) : ℂ) * g i k * star (∑ r : Fin R, star (f k r) * u (k, r)) := by
        simp only [w, vmaciChannelVec_apply, RCLike.inner_apply, ← Complex.star_def, star_sum,
          star_mul, star_star, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hslot v_par, hslot v']
      by_cases hαk : α k = 0
      · simp [hαk]
      · by_cases hfk : f k = 0
        · simp [hfk]
        · rw [hS_par k hfk hαk]
    have hvpar_zf : IsZeroForcingCombiner w j v_par := fun i hij ↦ by
      rw [hinner_par i]; exact hv'_zf i hij
    have hvpar_unit : ⟪v_par, w j⟫_ℂ = 1 := by rw [hinner_par j]; exact hv'_unit
    have hsensor_par : sensorNoiseVar α σ_sq_s f v_par = sensorNoiseVar α σ_sq_s f v' := by
      rw [sensorNoiseVar_eq_sum, sensorNoiseVar_eq_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hαk : α k = 0
      · simp [hαk]
      · by_cases hfk : f k = 0
        · simp [hfk]
        · rw [hS_par k hfk hαk]
    have hslot_norm_par (k : Fin K) :
        (∑ r : Fin R, ‖v_par (k, r)‖ ^ 2) =
          if f k = 0 ∨ α k = 0 then 0 else ‖S k‖ ^ 2 / ‖f k‖ ^ 2 := by
      split_ifs with hcond
      · refine Finset.sum_eq_zero fun r _ ↦ ?_
        change ‖if f k = 0 ∨ α k = 0 then (0 : ℂ)
          else (S k / ((‖f k‖ ^ 2 : ℝ) : ℂ)) * f k r‖ ^ 2 = 0
        simp [hcond]
      · push Not at hcond
        have hfn_pos : 0 < ‖f k‖ ^ 2 := pow_pos (norm_pos_iff.mpr hcond.1) 2
        have hnorm_sum :
            (∑ r : Fin R, ‖v_par (k, r)‖ ^ 2) =
              (‖S k‖ ^ 2 / (‖f k‖ ^ 2) ^ 2) * ∑ r : Fin R, ‖f k r‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          change ‖if f k = 0 ∨ α k = 0 then (0 : ℂ)
            else (S k / ((‖f k‖ ^ 2 : ℝ) : ℂ)) * f k r‖ ^ 2 = _
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr hcond), norm_mul, norm_div,
            Complex.norm_real, Real.norm_of_nonneg hfn_pos.le, mul_pow, div_pow]
        rw [hnorm_sum, ← EuclideanSpace.norm_sq_eq (f k)]
        field_simp [hfn_pos.ne']
    have hnorm_par_le : ‖v_par‖ ^ 2 ≤ ‖v'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hslot_norm_par k]
      split_ifs with hcond
      · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · push Not at hcond
        have hfn_pos : 0 < ‖f k‖ ^ 2 := pow_pos (norm_pos_iff.mpr hcond.1) 2
        rw [div_le_iff₀ hfn_pos]
        let vk : EuclideanSpace ℂ (Fin R) := WithLp.toLp 2 fun r ↦ v' (k, r)
        have hvk_norm : ‖vk‖ ^ 2 = ∑ r : Fin R, ‖v' (k, r)‖ ^ 2 := EuclideanSpace.norm_sq_eq vk
        have hvk_inner : ⟪f k, vk⟫_ℂ = S k := by
          simp only [vk, S, PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def]
          refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
        rw [← hvk_norm, ← hvk_inner, mul_comm, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (f k) vk) 2
    have hpar_noise_eq :
        sensorNoiseVar α σ_sq_s f v_par + fcNoiseVar σ_fc_sq v_par =
          (c + σ_fc_sq) * ‖v_par‖ ^ 2 := by
      rw [sensorNoiseVar_eq_sum, fcNoiseVar_def, add_mul]
      congr 1
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hslot_norm_par k]
      split_ifs with hcond
      · rw [mul_zero]; rcases hcond with h | h <;> simp [h]
      · push Not at hcond
        have hfn_ne : ‖f k‖ ≠ 0 := norm_ne_zero_iff.mpr hcond.1
        rw [hS_par k hcond.1 hcond.2, ← hc k hcond.1 hcond.2]
        field_simp [hfn_ne]
    have hzf_noise_eq :
        sensorNoiseVar α σ_sq_s f (zfCombinerVec w j) +
            fcNoiseVar σ_fc_sq (zfCombinerVec w j) =
          (c + σ_fc_sq) * ‖zfCombinerVec w j‖ ^ 2 := by
      rw [← re_dotProduct_star_totalNoiseCov_mulVec]
      have hcov_w (i : Fin N) :
          (totalNoiseCov α σ_sq_s f σ_fc_sq).mulVec (w i).ofLp =
            ((c + σ_fc_sq : ℝ) : ℂ) • (w i).ofLp := by
        ext kr
        rw [totalNoiseCov_mulVec_vmaciChannelVec, Pi.smul_apply, smul_eq_mul]
        by_cases hcond : f kr.1 = 0 ∨ α kr.1 = 0
        · have hw0 : w i kr = 0 := by rcases hcond with h | h <;> simp [w, vmaciChannelVec_apply, h]
          change _ * w i kr = _ * w i kr; simp [hw0]
        · push Not at hcond; rw [hc kr.1 hcond.1 hcond.2]
      have hcov_zf :
          (totalNoiseCov α σ_sq_s f σ_fc_sq).mulVec (zfCombinerVec w j).ofLp =
            ((c + σ_fc_sq : ℝ) : ℂ) • (zfCombinerVec w j).ofLp := by
        have hzf_lp :
            (zfCombinerVec w j).ofLp =
              ∑ i : Fin N,
                (((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w)⁻¹ i j) • (w i).ofLp := by
          rw [zfCombinerVec_eq_sum w j]; ext kr; simp [Finset.sum_apply]
        rw [hzf_lp, Matrix.mulVec_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_smul, hcov_w i, smul_comm]
      rw [hcov_zf, dotProduct_smul, smul_eq_mul, dotProduct_star_eq_inner,
        inner_self_eq_norm_sq_to_K]
      simp [Complex.mul_re, sq]
    have hnorm_zf_le : ‖zfCombinerVec w j‖ ^ 2 ≤ ‖v_par‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_zfCombinerVec_le hW hvpar_zf hvpar_unit) 2
    have hzf_ne : zfCombinerVec w j ≠ 0 := fun h0 ↦ by
      have h1 := inner_zfCombinerVec_self hW j; rw [h0, inner_zero_left] at h1; exact zero_ne_one h1
    have hden_zf_pos :
        0 < sensorNoiseVar α σ_sq_s f (zfCombinerVec w j) +
          fcNoiseVar σ_fc_sq (zfCombinerVec w j) := by
      rw [hzf_noise_eq]; have : 0 < ‖zfCombinerVec w j‖ := norm_pos_iff.mpr hzf_ne; positivity
    have hden_le :
        sensorNoiseVar α σ_sq_s f (zfCombinerVec w j) +
            fcNoiseVar σ_fc_sq (zfCombinerVec w j) ≤
          sensorNoiseVar α σ_sq_s f v' + fcNoiseVar σ_fc_sq v' := by
      calc
        sensorNoiseVar α σ_sq_s f (zfCombinerVec w j) +
            fcNoiseVar σ_fc_sq (zfCombinerVec w j)
          = (c + σ_fc_sq) * ‖zfCombinerVec w j‖ ^ 2 := hzf_noise_eq
        _ ≤ (c + σ_fc_sq) * ‖v_par‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_zf_le hlam_pos.le
        _ = sensorNoiseVar α σ_sq_s f v_par + fcNoiseVar σ_fc_sq v_par := hpar_noise_eq.symm
        _ ≤ sensorNoiseVar α σ_sq_s f v' + fcNoiseVar σ_fc_sq v' := by
          rw [hsensor_par, fcNoiseVar_def, fcNoiseVar_def]
          linarith [mul_le_mul_of_nonneg_left hnorm_par_le hfc.le]
    rw [← objectSinr_smul δ Q w α σ_sq_s f σ_fc_sq j v hs_ne]
    change objectSinr δ Q w α σ_sq_s f σ_fc_sq j v' ≤ _
    rw [objectSinr_eq_objectSnr_of_isZeroForcingCombiner δ Q α σ_sq_s f σ_fc_sq hv'_zf,
      objectSinr_eq_objectSnr_of_isZeroForcingCombiner δ Q α σ_sq_s f σ_fc_sq
        (isZeroForcingCombiner_zfCombinerVec hW j),
      objectSnr_def, objectSnr_def, desiredSignalVar_def, desiredSignalVar_def, hv'_unit,
      inner_zfCombinerVec_self hW j, norm_one, one_pow, mul_one]
    exact div_le_div_of_nonneg_left (mul_nonneg hδ hQ) hden_zf_pos hden_le

/-- Whitened zero-forcing post-processing matrix
$\mathbf{V}^{(\mathrm{WZF})\star} = \boldsymbol{\Sigma}_n^{-1} \mathbf{W} (\mathbf{W}^H
\boldsymbol{\Sigma}_n^{-1} \mathbf{W})^{-1}$ that maximizes SINR among all zero-forcing combiners
under general colored noise covariance $\boldsymbol{\Sigma}_n$. -/
noncomputable def whitenedZfCombinerMatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (R_n : Matrix m m ℂ) (W : Matrix m n ℂ) : Matrix m n ℂ :=
  R_n⁻¹ * W * (Wᴴ * R_n⁻¹ * W)⁻¹

/-- Definitional expansion of `whitenedZfCombinerMatrix`. -/
theorem whitenedZfCombinerMatrix_def {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (R_n : Matrix m m ℂ) (W : Matrix m n ℂ) :
    whitenedZfCombinerMatrix R_n W = R_n⁻¹ * W * (Wᴴ * R_n⁻¹ * W)⁻¹ := rfl

/-- Whitened zero-forcing combining vector $\mathbf{v}_j^{(\mathrm{WZF})\star} \in
\mathbb{C}^{K \times R}$ for object $j$, defined as the $j$th column of
`whitenedZfCombinerMatrix (totalNoiseCov α σ_sq_s f σ_fc_sq) (vmaciChannelMatrix w)`. -/
noncomputable def whitenedZfCombinerVec {K R N : ℕ} (α σ_sq_s : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (σ_fc_sq : ℝ)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)) (j : Fin N) :
    EuclideanSpace ℂ (Fin K × Fin R) :=
  WithLp.toLp 2 fun kr ↦
    whitenedZfCombinerMatrix (totalNoiseCov α σ_sq_s f σ_fc_sq) (vmaciChannelMatrix w) kr j

/-- Component evaluation of `whitenedZfCombinerVec` at $(k, r)$. -/
@[simp, grind =]
theorem whitenedZfCombinerVec_apply {K R N : ℕ} (α σ_sq_s : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (σ_fc_sq : ℝ)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)) (j : Fin N) (kr : Fin K × Fin R) :
    whitenedZfCombinerVec α σ_sq_s f σ_fc_sq w j kr =
      whitenedZfCombinerMatrix (totalNoiseCov α σ_sq_s f σ_fc_sq) (vmaciChannelMatrix w) kr j :=
  rfl

/-- When $\mathbf{R}_n$ is positive definite and $\mathbf{W}^H \mathbf{W}$ is invertible (full
column rank), the whitened Gram matrix $\mathbf{W}^H \mathbf{R}_n^{-1} \mathbf{W}$ is invertible. -/
theorem isUnit_conjTranspose_mul_inv_mul_self {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {R_n : Matrix m m ℂ} (hRn : R_n.PosDef) {W : Matrix m n ℂ}
    (hW : IsUnit (Wᴴ * W)) :
    IsUnit (Wᴴ * R_n⁻¹ * W) := by
  have hWinj : Function.Injective W.mulVec :=
    (isUnit_conjTranspose_mul_self_iff_mulVec_injective W).mp hW
  have hHerm : (Wᴴ * R_n⁻¹ * W).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hRn.inv.isHermitian.eq, Matrix.mul_assoc]
  have hPos : (Wᴴ * R_n⁻¹ * W).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hWx : W.mulVec x ≠ 0 := fun h0 ↦ hx (hWinj (by rw [h0, Matrix.mulVec_zero]))
    have hquad :
        star x ⬝ᵥ (Wᴴ * R_n⁻¹ * W).mulVec x =
          star (W.mulVec x) ⬝ᵥ R_n⁻¹.mulVec (W.mulVec x) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_conjTranspose, star_star]
    rw [hquad]
    exact hRn.inv.dotProduct_mulVec_pos hWx
  exact hPos.isUnit

/-- When $\mathbf{R}_n$ is positive definite and $\mathbf{W}^H \mathbf{W}$ is invertible,
$\mathbf{W}^H \mathbf{V}^{(\mathrm{WZF})\star} = \mathbf{I}_N$. -/
theorem conjTranspose_mul_whitenedZfCombinerMatrix {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {R_n : Matrix m m ℂ} (hRn : R_n.PosDef) {W : Matrix m n ℂ}
    (hW : IsUnit (Wᴴ * W)) :
    Wᴴ * whitenedZfCombinerMatrix R_n W = 1 := by
  rw [whitenedZfCombinerMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_inv_mul_self hRn hW))]

/-- Biorthogonality of `whitenedZfCombinerVec`: when $\alpha_k, \sigma_{n_k}^2 \ge 0$,
$\sigma_{\mathrm{fc}}^2 > 0$, and $\mathbf{W}^H \mathbf{W}$ is invertible,
$\langle \mathbf{v}_j^{(\mathrm{WZF})\star}, \mathbf{w}_i\rangle = \delta_{i, j}$. -/
theorem inner_whitenedZfCombinerVec_right {K R N : ℕ}
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq)
    {w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)}
    (hW : IsUnit ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w))
    (j i : Fin N) :
    ⟪whitenedZfCombinerVec α σ_sq_s f σ_fc_sq w j, w i⟫_ℂ = if i = j then 1 else 0 := by
  have hRn := totalNoiseCov_posDef hα hσ hfc f
  have hentry :
      star (((vmaciChannelMatrix w)ᴴ *
          whitenedZfCombinerMatrix (totalNoiseCov α σ_sq_s f σ_fc_sq)
            (vmaciChannelMatrix w)) i j) =
        ⟪whitenedZfCombinerVec α σ_sq_s f σ_fc_sq w j, w i⟫_ℂ := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vmaciChannelMatrix_apply,
      PiLp.inner_apply, whitenedZfCombinerVec_apply, RCLike.inner_apply, ← Complex.star_def,
      star_sum, star_mul, star_star]
    refine Finset.sum_congr rfl fun kr _ ↦ mul_comm _ _
  rw [← hentry, conjTranspose_mul_whitenedZfCombinerMatrix hRn hW, Matrix.one_apply]
  split_ifs <;> simp

/-- When $\alpha_k, \sigma_{n_k}^2 \ge 0$, $\sigma_{\mathrm{fc}}^2 > 0$, and
$\mathbf{W}^H \mathbf{W}$ is invertible, `whitenedZfCombinerVec` is a valid zero-forcing combiner
satisfying Eq. (20) (`\eqref{Zf1}`). -/
theorem isZeroForcingCombiner_whitenedZfCombinerVec {K R N : ℕ}
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq)
    {w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)}
    (hW : IsUnit ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w)) (j : Fin N) :
    IsZeroForcingCombiner w j (whitenedZfCombinerVec α σ_sq_s f σ_fc_sq w j) := fun i hij ↦ by
  simp [inner_whitenedZfCombinerVec_right hα hσ f hfc hW j i, hij]

/-- When $\alpha_k, \sigma_{n_k}^2 \ge 0$, $\sigma_{\mathrm{fc}}^2 > 0$, and
$\mathbf{W}^H \mathbf{W}$ is invertible, `whitenedZfCombinerVec` has unit distortionless desired
gain $\langle \mathbf{v}_j^{(\mathrm{WZF})\star}, \mathbf{w}_j\rangle = 1$. -/
theorem inner_whitenedZfCombinerVec_self {K R N : ℕ}
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq)
    {w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)}
    (hW : IsUnit ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w)) (j : Fin N) :
    ⟪whitenedZfCombinerVec α σ_sq_s f σ_fc_sq w j, w j⟫_ℂ = 1 := by
  simp [inner_whitenedZfCombinerVec_right hα hσ f hfc hW j j]

/-- **SINR Optimality of Whitened Zero-Forcing under General Colored Noise**: when
$\delta_j, Q_j, \alpha_k, \sigma_{n_k}^2 \ge 0$, $\sigma_{\mathrm{fc}}^2 > 0$, and
$\mathbf{W}^H \mathbf{W}$ is invertible, `whitenedZfCombinerVec` maximizes `objectSinr` over
**all** zero-forcing combiners $\mathbf{v}$ satisfying `IsZeroForcingCombiner w j v`. -/
theorem objectSinr_le_whitenedZfCombinerVec {K R N : ℕ}
    {δ Q : Fin N → ℝ} {j : Fin N} (hδ : 0 ≤ δ j) (hQ : 0 ≤ Q j)
    {w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)}
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq)
    (hW : IsUnit ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w))
    {v : EuclideanSpace ℂ (Fin K × Fin R)}
    (hzf : IsZeroForcingCombiner w j v) :
    objectSinr δ Q w α σ_sq_s f σ_fc_sq j v ≤
      objectSinr δ Q w α σ_sq_s f σ_fc_sq j (whitenedZfCombinerVec α σ_sq_s f σ_fc_sq w j) := by
  set R_n := totalNoiseCov α σ_sq_s f σ_fc_sq
  have hRn : R_n.PosDef := totalNoiseCov_posDef hα hσ hfc f
  set v_wzf := whitenedZfCombinerVec α σ_sq_s f σ_fc_sq w j
  have hv_wzf_zf : IsZeroForcingCombiner w j v_wzf :=
    isZeroForcingCombiner_whitenedZfCombinerVec hα hσ f hfc hW j
  by_cases hinner : ⟪v, w j⟫_ℂ = 0
  · rw [objectSinr_eq_objectSnr_of_isZeroForcingCombiner δ Q α σ_sq_s f σ_fc_sq hzf,
      objectSinr_eq_objectSnr_of_isZeroForcingCombiner δ Q α σ_sq_s f σ_fc_sq hv_wzf_zf,
      objectSnr_def, desiredSignalVar_def, hinner, norm_zero, zero_pow two_ne_zero, mul_zero,
      zero_div]
    exact objectSnr_nonneg hδ hQ (w j) hα hσ f hfc.le _
  · let s : ℂ := (star ⟪v, w j⟫_ℂ)⁻¹
    have hs_ne : s ≠ 0 := inv_ne_zero (star_ne_zero.mpr hinner)
    let v' : EuclideanSpace ℂ (Fin K × Fin R) := s • v
    have hv'_unit : ⟪v', w j⟫_ℂ = 1 := by
      simp only [v', s, inner_smul_left, ← Complex.star_def, star_inv₀, star_star]
      exact inv_mul_cancel₀ hinner
    have hv'_zf : IsZeroForcingCombiner w j v' := fun i hij ↦ by
      simp only [v', inner_smul_left, hzf i hij, mul_zero]
    let W := vmaciChannelMatrix w
    have hRn_wzf :
        R_n.mulVec v_wzf.ofLp =
          (∑ i : Fin N, ((Wᴴ * R_n⁻¹ * W)⁻¹ i j) • w i).ofLp := by
      have hmat :
          R_n * whitenedZfCombinerMatrix R_n W = W * (Wᴴ * R_n⁻¹ * W)⁻¹ := by
        rw [whitenedZfCombinerMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hRn.isUnit), Matrix.one_mul]
      ext kr
      have hlhs :
          (R_n.mulVec v_wzf.ofLp) kr = (R_n * whitenedZfCombinerMatrix R_n W) kr j := rfl
      rw [hlhs, hmat]; simp [Matrix.mul_apply, W, mul_comm]
    have horth_w (i : Fin N) : ⟪v' - v_wzf, w i⟫_ℂ = 0 := by
      rw [inner_sub_left, inner_whitenedZfCombinerVec_right hα hσ f hfc hW j i]
      by_cases hij : i = j
      · subst hij; simp [hv'_unit]
      · simp [hv'_zf i hij, hij]
    have horth : star (v' - v_wzf).ofLp ⬝ᵥ R_n.mulVec v_wzf.ofLp = 0 := by
      rw [hRn_wzf, dotProduct_star_eq_inner, inner_sum]
      refine Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_right, horth_w i, mul_zero]
    have hquad_split :
        star v'.ofLp ⬝ᵥ R_n.mulVec v'.ofLp =
          star (v' - v_wzf).ofLp ⬝ᵥ R_n.mulVec (v' - v_wzf).ofLp +
            star v_wzf.ofLp ⬝ᵥ R_n.mulVec v_wzf.ofLp := by
      have hv'_split : v'.ofLp = (v' - v_wzf).ofLp + v_wzf.ofLp := by ext kr; simp
      have hcross : star v_wzf.ofLp ⬝ᵥ R_n.mulVec (v' - v_wzf).ofLp = 0 := by
        rw [← hRn.isHermitian.star_dotProduct_mulVec_comm (v' - v_wzf).ofLp v_wzf.ofLp, horth,
          star_zero]
      conv_lhs => rw [hv'_split]
      rw [Matrix.mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add, horth,
        hcross, add_zero, zero_add]
    have hden_le :
        (star v_wzf.ofLp ⬝ᵥ R_n.mulVec v_wzf.ofLp).re ≤
          (star v'.ofLp ⬝ᵥ R_n.mulVec v'.ofLp).re := by
      rw [hquad_split, Complex.add_re]
      linarith [posSemidef_re_dotProduct_mulVec_nonneg hRn.posSemidef (v' - v_wzf).ofLp]
    have hv_wzf_ne : v_wzf ≠ 0 := fun h0 ↦ by
      have h1 : ⟪v_wzf, w j⟫_ℂ = 1 := inner_whitenedZfCombinerVec_self hα hσ f hfc hW j
      rw [h0, inner_zero_left] at h1; exact zero_ne_one h1
    have hden_pos : 0 < (star v_wzf.ofLp ⬝ᵥ R_n.mulVec v_wzf.ofLp).re :=
      posDef_re_dotProduct_mulVec_pos hRn (fun h ↦ hv_wzf_ne (WithLp.ofLp_injective 2 h))
    rw [← objectSinr_smul δ Q w α σ_sq_s f σ_fc_sq j v hs_ne]
    change objectSinr δ Q w α σ_sq_s f σ_fc_sq j v' ≤ _
    rw [objectSinr_eq_objectSnr_of_isZeroForcingCombiner δ Q α σ_sq_s f σ_fc_sq hv'_zf,
      objectSinr_eq_objectSnr_of_isZeroForcingCombiner δ Q α σ_sq_s f σ_fc_sq hv_wzf_zf,
      objectSnr_def, objectSnr_def, ← re_dotProduct_star_totalNoiseCov_mulVec,
      ← re_dotProduct_star_totalNoiseCov_mulVec, desiredSignalVar_def, desiredSignalVar_def,
      hv'_unit, inner_whitenedZfCombinerVec_self hα hσ f hfc hW j, norm_one, one_pow, mul_one]
    exact div_le_div_of_nonneg_left (mul_nonneg hδ hQ) hden_pos hden_le

/-- **Colored-Noise Counterexample to Unwhitened ZF Eq. (21)**: for a genuine full-column-rank
$K = 3, R = 1, N = 2$ system with $\delta = (1, 1)$, $Q = (1, 1)$, $\alpha = (2, 2, 2)$,
$\sigma_{n_k}^2 = \sigma_{\mathrm{fc}}^2 = 1/2$, $g_0 = (1, 1, 0)$, $g_1 = (0, 0, 1)$, and
heterogeneous sensor-to-FC channels $f = ((2), (1), (1))$, the channel Gram matrix
$\mathbf{W}^H \mathbf{W}$ is invertible, `whitenedZfCombinerVec` is zero-forcing, and
`zfCombinerVec` achieves SINR $100/39$, strictly less than the SINR ($\ge 28/9$) achieved by
`whitenedZfCombinerVec`. -/
theorem exists_heterogeneous_zf_sinr_gt_zfCombinerVec :
    let δ : Fin 2 → ℝ := ![1, 1]
    let Q : Fin 2 → ℝ := ![1, 1]
    let α : Fin 3 → ℝ := ![2, 2, 2]
    let σ_sq_s : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    let σ_fc_sq : ℝ := 1 / 2
    let g : Fin 2 → Fin 3 → ℂ := ![![1, 1, 0], ![0, 0, 1]]
    let f : Fin 3 → EuclideanSpace ℂ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ ↦ (2 : ℂ)), WithLp.toLp 2 (fun _ ↦ (1 : ℂ)),
        WithLp.toLp 2 (fun _ ↦ (1 : ℂ))]
    let w : Fin 2 → EuclideanSpace ℂ (Fin 3 × Fin 1) := fun i ↦ vmaciChannelVec α (g i) f
    IsUnit ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w) ∧
      IsZeroForcingCombiner w 0 (whitenedZfCombinerVec α σ_sq_s f σ_fc_sq w 0) ∧
      objectSinr δ Q w α σ_sq_s f σ_fc_sq 0 (zfCombinerVec w 0) <
        objectSinr δ Q w α σ_sq_s f σ_fc_sq 0 (whitenedZfCombinerVec α σ_sq_s f σ_fc_sq w 0) := by
  intro δ Q α σ_sq_s σ_fc_sq g f w
  have hα : ∀ k : Fin 3, 0 ≤ α k := fun k ↦ by fin_cases k <;> norm_num [α]
  have hσ : ∀ k : Fin 3, 0 ≤ σ_sq_s k := fun k ↦ by fin_cases k <;> norm_num [σ_sq_s]
  have hfc : 0 < σ_fc_sq := by norm_num [σ_fc_sq]
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hW : IsUnit ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w) := by
    rw [isUnit_conjTranspose_mul_self_iff_mulVec_injective]
    intro x y hxy
    have h0 := congrFun hxy (0, 0)
    have h2 := congrFun hxy (2, 0)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vmaciChannelMatrix_apply, w,
      vmaciChannelVec_apply, α, g, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, zero_mul, mul_zero, add_zero] at h0 h2
    have hx0 : x 0 = y 0 := mul_left_cancel₀ (mul_ne_zero hsqrt2_ne (by norm_num : (2 : ℂ) ≠ 0))
      (by simpa [mul_assoc, mul_one] using h0)
    have hx1 : x 1 = y 1 := mul_left_cancel₀ hsqrt2_ne (by simpa [mul_one] using h2)
    ext i; fin_cases i <;> assumption
  refine ⟨hW, isZeroForcingCombiner_whitenedZfCombinerVec hα hσ f hfc hW 0, ?_⟩
  have hf0 : ‖f 0‖ ^ 2 = 4 := by rw [EuclideanSpace.norm_sq_eq]; simp [f]; norm_num
  have hf1 : ‖f 1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [f]
  have hf2 : ‖f 2‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [f]
  have hf0_4 : ‖f 0‖ ^ 4 = 16 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hf0]; norm_num
  have hf1_4 : ‖f 1‖ ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hf1]; norm_num
  have hf2_4 : ‖f 2‖ ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hf2]; norm_num
  have hgram_pos : ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w).PosDef :=
    (posSemidef_conjTranspose_mul_self _).posDef_iff_isUnit.mpr hW
  have hgram_mul :
      ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w).mulVec (Pi.single 0 ((10 : ℂ)⁻¹)) =
        Pi.single 0 1 := by
    ext i
    have hmul_entry (a b : Fin 2) :
        ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w) a b = ⟪w a, w b⟫_ℂ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vmaciChannelMatrix_apply,
        PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def]
      refine Finset.sum_congr rfl fun kr _ ↦ mul_comm _ _
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, Fin.isValue,
      ↓reduceIte, hmul_entry]
    fin_cases i
    · have hw0_inner : ⟪w 0, w 0⟫_ℂ = (10 : ℂ) := by
        change ⟪vmaciChannelVec α (g 0) f, vmaciChannelVec α (g 0) f⟫_ℂ = 10
        rw [inner_self_eq_norm_sq_to_K]
        have hnorm0 : ‖vmaciChannelVec α (g 0) f‖ ^ 2 = 10 := by
          rw [norm_sq_vmaciChannelVec hα, Fin.sum_univ_three]
          simp only [α, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            norm_one, one_pow, hf0, hf1, hf2]
          norm_num
        rw [← RCLike.ofReal_pow, hnorm0]; norm_num
      simp only [Fin.zero_eta, Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, add_zero]
      rw [hw0_inner]; norm_num
    · have hw10 : ⟪w 1, w 0⟫_ℂ = 0 := by
        change ⟪vmaciChannelVec α (g 1) f, vmaciChannelVec α (g 0) f⟫_ℂ = 0
        rw [inner_vmaciChannelVec hα, Fin.sum_univ_three]; simp [g]
      simp [hw10]
  have hcol0 :
      (fun i : Fin 2 ↦ (((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w)⁻¹ i 0)) =
        Pi.single 0 ((10 : ℂ)⁻¹) := by
    apply hgram_pos.mulVec_injective
    have hlhs :
        ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w).mulVec
            (fun i : Fin 2 ↦ (((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w)⁻¹ i 0)) =
          Pi.single 0 1 := by
      ext i
      have h1 :=
        congrFun (congrFun (Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW)) i) 0
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.one_apply, Pi.single_apply,
        eq_comm] using h1
    rw [hlhs, hgram_mul]
  have hzf_eq_smul : zfCombinerVec w 0 = ((10 : ℂ)⁻¹) • mrcCombiner α (g 0) f := by
    rw [zfCombinerVec_eq_sum w 0, Fin.sum_univ_two]
    have h0 := congrFun hcol0 0; have h1 := congrFun hcol0 1
    simp only [Pi.single_apply, ↓reduceIte, one_ne_zero] at h0 h1
    rw [h0, h1, zero_smul, add_zero, mrcCombiner_def]
  have hmrc_zf : IsZeroForcingCombiner w 0 (mrcCombiner α (g 0) f) := fun i hi ↦ by
    have hi1 : i = 1 := by fin_cases i <;> tauto
    subst hi1; rw [mrcCombiner_def, inner_vmaciChannelVec hα, Fin.sum_univ_three]; simp [g]
  have hzf_val :
      objectSinr δ Q w α σ_sq_s f σ_fc_sq 0 (zfCombinerVec w 0) = 100 / 39 := by
    rw [hzf_eq_smul, objectSinr_smul _ _ _ _ _ _ _ _ _ (by norm_num : ((10 : ℂ)⁻¹) ≠ 0),
      objectSinr_eq_objectSnr_of_isZeroForcingCombiner δ Q α σ_sq_s f σ_fc_sq hmrc_zf,
      objectSnr_def, desiredSignalVar_mrcCombiner_eq _ _ hα, sensorNoiseVar_mrcCombiner_eq hα,
      fcNoiseVar_mrcCombiner_eq _ hα, mrcDesiredPower_def, mrcSensorNoisePower_def,
      mrcFcNoisePower_def, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [δ, Q, α, σ_sq_s, σ_fc_sq, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, norm_one, one_pow, hf0, hf1, hf2, hf0_4, hf1_4, hf2_4]
    norm_num
  let v_better : EuclideanSpace ℂ (Fin 3 × Fin 1) :=
    whitenedMrcCombiner α σ_sq_s (g 0) f σ_fc_sq
  have hv_better_zf : IsZeroForcingCombiner w 0 v_better := fun i hi ↦ by
    have hi1 : i = 1 := by fin_cases i <;> tauto
    subst hi1
    have h2 : v_better (2, 0) = 0 := by
      rw [show v_better (2, 0) = whitenedMrcCombiner α σ_sq_s (g 0) f σ_fc_sq (2, 0) from rfl,
        whitenedMrcCombiner_apply hα hσ (g 0) f hfc, vmaciChannelVec_apply]
      simp [g]
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fin.sum_univ_one, RCLike.inner_apply, ← Complex.star_def, h2, star_zero, mul_zero,
      w, vmaciChannelVec_apply, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    simp
  have hv_better_val :
      objectSinr δ Q w α σ_sq_s f σ_fc_sq 0 v_better = 28 / 9 := by
    rw [objectSinr_eq_objectSnr_of_isZeroForcingCombiner δ Q α σ_sq_s f σ_fc_sq hv_better_zf]
    change objectSnr (δ 0) (Q 0) (vmaciChannelVec α (g 0) f) α σ_sq_s f σ_fc_sq
      (whitenedMrcCombiner α σ_sq_s (g 0) f σ_fc_sq) = 28 / 9
    rw [objectSnr_whitenedMrcCombiner_eq_sum (δ 0) (Q 0) hα hσ (g 0) f hfc, Fin.sum_univ_three]
    simp only [δ, Q, α, σ_sq_s, σ_fc_sq, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, norm_one, one_pow, hf0, hf1, hf2]
    norm_num
  have hle_wzf := objectSinr_le_whitenedZfCombinerVec (δ := δ) (Q := Q)
    (by norm_num [δ]) (by norm_num [Q]) hα hσ f hfc hW hv_better_zf
  linarith

end Papers.arxiv_2205_08263
