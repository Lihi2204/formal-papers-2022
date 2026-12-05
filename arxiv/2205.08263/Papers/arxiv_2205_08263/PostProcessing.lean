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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2205_08263.SystemModel

/-!
# Contact-less Material Probing with Distributed Sensors: Post-Processing and MRC

Formalization of Section IV (`\label{Sec:PostProc}`, Eqs. (13)–(18) and Subsection IV-A on
Maximum-Ratio Combining, Eq. (19)) and the MRC variance expansions in Section V-A (Eqs. (25)–(29),
`\eqref{des}`–`\eqref{nfc}`) of Ali Kariminezhad, Soheil Gherekhloo, and Aydin Sezgin,
*Contact-less Material Probing with Distributed Sensors: Joint Sensing and Communication
Optimization* (`arXiv:2205.08263v1`) in `namespace Papers.arxiv_2205_08263`.

## Main declarations

- **Post-Processed Signal Decomposition and Gaussian Mutual Information (Section IV,
  Eqs. (13)–(14))**:
  - `vmaciPostProcessed_eq_desired_add_interference_add_noise` (Eq. (13), `\eqref{fusionCenter2}`).
  - `gaussianMutualInfo` ($I(z_j; l_j) = \log_2(1 + \rho_j)$, Eq. (14)), with nonnegativity,
    positivity, and strict monotonicity on $(-1, \infty)$ and $[0, \infty)$.
- **Hermitian Noise Covariances, Variance Components, SINR, and SNR (Section IV, Eqs. (15)–(18))**:
  - `vecOuter`, `sensorNoiseCov` ($\mathbf{A}_n$), `totalNoiseCov`
    ($\boldsymbol{\Sigma}_n = \mathbf{A}_n + \sigma_{\mathrm{fc}}^2 \mathbf{I}_{KR}$), with
    Hermitian, positive-semidefinite, positive-definite, invertibility, and block-eigenvector
    properties (`totalNoiseCov_mulVec_vmaciChannelVec`).
  - `desiredSignalVar`, `interferenceVar` (Eq. (16)), `sensorNoiseVar` (Eq. (17)),
    `fcNoiseVar` (Eq. (18)), `objectSinr` (Eq. (15), `\eqref{Sinr}`), and `objectSnr`, with
    nonnegativity, SINR $\le$ SNR comparison, and scale invariance under nonzero scalar multiples of
    the combiner $\mathbf{v}_j$.
- **Maximum-Ratio Combining (Subsection IV-A, Eq. (19) and Section V-A, Eqs. (25)–(29))**:
  - `mrcCombiner` ($\mathbf{v}_j^{(\mathrm{MR})} = \mathbf{w}_j$, `\eqref{MRC0}`).
  - `mrcDesiredPower` (`\eqref{des}`), `mrcInterferencePower` (`\eqref{int}`),
    `mrcSensorNoisePower` (`\eqref{ns}`), `mrcFcNoisePower` (`\eqref{nfc}`), their exact algebraic
    equivalence with the general quadratic-form variances evaluated at `mrcCombiner`, and SNR
    optimality of `mrcCombiner` under uniform effective sensor noise
    (`objectSnr_le_mrcCombiner_of_uniform_sensor_noise`).
- **Whitened Maximum-Ratio Combining and Colored-Noise Analysis**:
  - `whitenedMrcCombiner` ($\mathbf{v}_j^{(\mathrm{WMR})} = \boldsymbol{\Sigma}_n^{-1}
    \mathbf{w}_j$), its closed-form slot-wise formula (`whitenedMrcCombiner_apply`), exact SNR
    identities (`objectSnr_whitenedMrcCombiner_eq`, `objectSnr_whitenedMrcCombiner_eq_sum`), and
    unconditional global SNR optimality over all linear combiners under colored sensor noise
    (`objectSnr_le_whitenedMrcCombiner`).
  - Concrete $K = 2, R = 1$ colored-noise counterexample to the SNR optimality of unwhitened MRC
    Eq. (19) (`exists_heterogeneous_snr_gt_mrcCombiner`).

## Source correspondence

- Section IV, Eqs. (13)–(18) (`\eqref{fusionCenter2}`, `\eqref{Sinr}`):
  `vmaciPostProcessed_eq_desired_add_interference_add_noise`, `gaussianMutualInfo`,
  `sensorNoiseCov`, `totalNoiseCov`, `desiredSignalVar`, `interferenceVar`, `sensorNoiseVar`,
  `fcNoiseVar`, `objectSinr`, `objectSnr`.
- Subsection IV-A and Section V-A, Eqs. (19), (25)–(29) (`\eqref{MRC0}`, `\eqref{des}`,
  `\eqref{int}`, `\eqref{ns}`, `\eqref{nfc}`): `mrcCombiner`, `mrcDesiredPower`,
  `mrcInterferencePower`, `mrcSensorNoisePower`, `mrcFcNoisePower`,
  `desiredSignalVar_mrcCombiner_eq`, `interferenceVar_mrcCombiner_eq`,
  `sensorNoiseVar_mrcCombiner_eq`, `fcNoiseVar_mrcCombiner_eq`, `objectSinr_mrcCombiner_eq`,
  `objectSnr_le_mrcCombiner_of_uniform_sensor_noise`.
- Colored-noise SNR repair and counterexample to Eq. (19) (`\eqref{MRC0}`): `whitenedMrcCombiner`,
  `whitenedMrcCombiner_apply`, `objectSnr_whitenedMrcCombiner_eq`,
  `objectSnr_whitenedMrcCombiner_eq_sum`, `objectSnr_le_whitenedMrcCombiner`,
  `exists_heterogeneous_snr_gt_mrcCombiner`.

## Formalization notes

In Subsection IV-A (Eq. (19), `\eqref{MRC0}`), the paper states that the unwhitened matched filter
$\mathbf{v}_j^{(\mathrm{MR})} = \mathbf{w}_j$ maximizes the post-processing SNR (ignoring
interference) under the colored effective noise covariance
$\boldsymbol{\Sigma}_n = \mathbf{A}_n + \sigma_{\mathrm{fc}}^2 \mathbf{I}_{KR}$. This holds
whenever the active-slot sensor noise eigenvalues $\alpha_k \sigma_{n_k}^2 \|\mathbf{f}_k\|_2^2$
are uniform (`objectSnr_le_mrcCombiner_of_uniform_sensor_noise`), but fails in general when those
eigenvalues vary across slots: `exists_heterogeneous_snr_gt_mrcCombiner` exhibits a concrete
$K = 2, R = 1$ system with strictly positive parameters where `mrcCombiner` achieves SNR $100/39$
whereas `whitenedMrcCombiner` ($\boldsymbol{\Sigma}_n^{-1} \mathbf{w}_j$) achieves $28/9 > 100/39$.
The sharp repair is `whitenedMrcCombiner`, which globally maximizes `objectSnr` for all colored
noise covariances (`objectSnr_le_whitenedMrcCombiner`).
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

/-! ### Section IV: Post-Processed Signal Decomposition and Mutual Information (Eqs. (13)–(14)) -/

/-- Decomposition of the fusion-center post-processed output $z_j$ (Eq. (6)) into the desired
target component $\mathbf{v}_j^H (\sqrt{\delta_j} l_j \mathbf{w}_j)$, the multi-object
interference component $\mathbf{v}_j^H \sum_{i \neq j} \sqrt{\delta_i} l_i \mathbf{w}_i$, and the
effective noise component $\mathbf{v}_j^H \mathbf{n}'$ (Eq. (13), `\eqref{fusionCenter2}` of
`arXiv:2205.08263v1`). -/
theorem vmaciPostProcessed_eq_desired_add_interference_add_noise {K R N_t N_c : ℕ}
    (V : Fin N_t → EuclideanSpace ℂ (Fin K × Fin R))
    (δ : Fin (N_t + N_c) → ℝ) (l : Fin (N_t + N_c) → ℂ)
    (w : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin K × Fin R))
    (n' : EuclideanSpace ℂ (Fin K × Fin R)) (j : Fin N_t) :
    vmaciPostProcessed V δ l w n' j =
      ⟪V j, ((Real.sqrt (δ (Fin.castAdd N_c j)) : ℂ) * l (Fin.castAdd N_c j)) •
          w (Fin.castAdd N_c j)⟫_ℂ +
        ⟪V j, ∑ i ∈ Finset.univ.erase (Fin.castAdd N_c j),
          ((Real.sqrt (δ i) : ℂ) * l i) • w i⟫_ℂ +
        ⟪V j, n'⟫_ℂ := by
  rw [vmaciPostProcessed_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.castAdd N_c j)),
    inner_add_right, inner_add_right]

/-- Gaussian mutual information $I(z_j; l_j) = \log_2(1 + \rho_j)$ as a function of the object
SINR $\rho_j$ (Eq. (14) of `arXiv:2205.08263v1`). -/
noncomputable def gaussianMutualInfo (ρ : ℝ) : ℝ := Real.logb 2 (1 + ρ)

/-- Definitional expansion of `gaussianMutualInfo`. -/
theorem gaussianMutualInfo_def (ρ : ℝ) : gaussianMutualInfo ρ = Real.logb 2 (1 + ρ) := rfl

/-- At zero SINR ($\rho = 0$), the mutual information vanishes. -/
@[simp, grind =]
theorem gaussianMutualInfo_zero : gaussianMutualInfo 0 = 0 := by simp [gaussianMutualInfo]

/-- For any nonnegative SINR $\rho \ge 0$, the mutual information $\log_2(1 + \rho)$ is
nonnegative. -/
theorem gaussianMutualInfo_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ gaussianMutualInfo ρ :=
  Real.logb_nonneg (by norm_num) (by linarith)

/-- For any strictly positive SINR $\rho > 0$, the mutual information $\log_2(1 + \rho)$ is
strictly positive. -/
theorem gaussianMutualInfo_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < gaussianMutualInfo ρ :=
  Real.logb_pos (by norm_num) (by linarith)

/-- Mutual information $\rho \mapsto \log_2(1 + \rho)$ is strictly increasing on $(-1, \infty)$
(Section IV, line 236 of `arXiv:2205.08263v1`). -/
theorem gaussianMutualInfo_strictMonoOn :
    StrictMonoOn gaussianMutualInfo (Set.Ioi (-1 : ℝ)) := by
  intro ρ₁ h₁ ρ₂ h₂ hlt
  rw [Set.mem_Ioi] at h₁ h₂
  rw [gaussianMutualInfo_def, gaussianMutualInfo_def, Real.logb, Real.logb]
  exact div_lt_div_of_pos_right (Real.log_lt_log (by linarith) (by linarith))
    (Real.log_pos (by norm_num))

/-- Mutual information $\rho \mapsto \log_2(1 + \rho)$ is strictly increasing on the physical SINR
domain $[0, \infty)$. -/
theorem gaussianMutualInfo_strictMonoOn_nonneg :
    StrictMonoOn gaussianMutualInfo (Set.Ici (0 : ℝ)) :=
  gaussianMutualInfo_strictMonoOn.mono fun _ hx ↦
    Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx])

/-- Monotonicity equivalence for `gaussianMutualInfo` on $(-1, \infty)$:
$\log_2(1 + \rho_1) \le \log_2(1 + \rho_2) \iff \rho_1 \le \rho_2$. -/
theorem gaussianMutualInfo_le_iff {ρ₁ ρ₂ : ℝ} (h₁ : -1 < ρ₁) (h₂ : -1 < ρ₂) :
    gaussianMutualInfo ρ₁ ≤ gaussianMutualInfo ρ₂ ↔ ρ₁ ≤ ρ₂ :=
  gaussianMutualInfo_strictMonoOn.le_iff_le (Set.mem_Ioi.mpr h₁) (Set.mem_Ioi.mpr h₂)

/-! ### Section IV: Hermitian Covariance Matrices, Variances, and SINR/SNR (Eqs. (15)–(18)) -/

/-- Rank-one Hermitian outer product $\mathbf{u} \mathbf{u}^H \in \mathbb{C}^{\iota \times \iota}$
of a vector $\mathbf{u} \in \mathbb{C}^\iota$. -/
def vecOuter {ι : Type*} (u : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun p q ↦ u p * star (u q)

/-- Entrywise evaluation of `vecOuter`. -/
@[simp, grind =]
theorem vecOuter_apply {ι : Type*} (u : EuclideanSpace ℂ ι) (p q : ι) :
    vecOuter u p q = u p * star (u q) := rfl

/-- Representation of `vecOuter` as `Matrix.vecMulVec u.ofLp (star u.ofLp)`. -/
theorem vecOuter_eq_vecMulVec {ι : Type*} (u : EuclideanSpace ℂ ι) :
    vecOuter u = Matrix.vecMulVec u.ofLp (star u.ofLp) := rfl

/-- The rank-one outer product $\mathbf{u} \mathbf{u}^H$ is Hermitian. -/
theorem vecOuter_isHermitian {ι : Type*} (u : EuclideanSpace ℂ ι) :
    (vecOuter u).IsHermitian := by
  ext p q; simp [Matrix.conjTranspose_apply, mul_comm]

/-- The rank-one outer product $\mathbf{u} \mathbf{u}^H$ is positive semidefinite. -/
theorem vecOuter_posSemidef {ι : Type*} [Finite ι] (u : EuclideanSpace ℂ ι) :
    (vecOuter u).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star u.ofLp

/-- Matrix-vector product $(\mathbf{u} \mathbf{u}^H) \mathbf{v} = \langle \mathbf{u},
\mathbf{v}\rangle \mathbf{u}$. -/
theorem vecOuter_mulVec {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    (vecOuter u).mulVec v.ofLp = ⟪u, v⟫_ℂ • u.ofLp := by
  ext p
  simp only [Matrix.mulVec, dotProduct, vecOuter_apply, Pi.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply]
  change (∑ q : ι, u p * star (u q) * v q) = (∑ q : ι, v q * star (u q)) * u p
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

/-- Complex quadratic form identity $\mathbf{v}^H (\mathbf{u} \mathbf{u}^H) \mathbf{v} =
|\langle \mathbf{v}, \mathbf{u}\rangle|^2$. -/
theorem dotProduct_star_vecOuter_mulVec {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℂ ι) :
    star v.ofLp ⬝ᵥ (vecOuter u).mulVec v.ofLp = (‖⟪v, u⟫_ℂ‖ ^ 2 : ℂ) := by
  rw [vecOuter_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot : star v.ofLp ⬝ᵥ u.ofLp = ⟪v, u⟫_ℂ := by
    simp only [dotProduct, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def]
    refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hconj : ⟪u, v⟫_ℂ = star ⟪v, u⟫_ℂ := (inner_conj_symm u v).symm
  rw [hdot, hconj, star_mul_self_complex]

/-- Real quadratic form identity $\mathrm{Re}(\mathbf{v}^H (\mathbf{u} \mathbf{u}^H) \mathbf{v}) =
|\langle \mathbf{v}, \mathbf{u}\rangle|^2$. -/
@[simp, grind =]
theorem re_dotProduct_star_vecOuter_mulVec {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℂ ι) :
    (star v.ofLp ⬝ᵥ (vecOuter u).mulVec v.ofLp).re = ‖⟪v, u⟫_ℂ‖ ^ 2 := by
  rw [dotProduct_star_vecOuter_mulVec]; norm_cast

/-- Equivalent sensor noise covariance matrix $\mathbf{A}_n \in \mathbb{C}^{(K \times R) \times
(K \times R)}$, block-diagonal across the $K$ TDMA slots with $k$th diagonal block
$\alpha_k \sigma_{n_k}^2 \mathbf{f}_k \mathbf{f}_k^H$ (Section IV, line 250 of
`arXiv:2205.08263v1`). -/
noncomputable def sensorNoiseCov {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    Matrix (Fin K × Fin R) (Fin K × Fin R) ℂ :=
  Matrix.of fun kr₁ kr₂ ↦
    if kr₁.1 = kr₂.1 then
      ((α kr₁.1 * σ_sq_s kr₁.1 : ℝ) : ℂ) * f kr₁.1 kr₁.2 * star (f kr₁.1 kr₂.2)
    else 0

/-- Entrywise evaluation of `sensorNoiseCov`. -/
@[simp, grind =]
theorem sensorNoiseCov_apply {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (kr₁ kr₂ : Fin K × Fin R) :
    sensorNoiseCov α σ_sq_s f kr₁ kr₂ =
      if kr₁.1 = kr₂.1 then
        ((α kr₁.1 * σ_sq_s kr₁.1 : ℝ) : ℂ) * f kr₁.1 kr₁.2 * star (f kr₁.1 kr₂.2)
      else 0 := rfl

/-- The sensor noise covariance matrix $\mathbf{A}_n$ is Hermitian. -/
theorem sensorNoiseCov_isHermitian {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    (sensorNoiseCov α σ_sq_s f).IsHermitian := by
  ext ⟨k₁, r₁⟩ ⟨k₂, r₂⟩
  simp only [Matrix.conjTranspose_apply, sensorNoiseCov_apply]
  by_cases h : k₁ = k₂
  · subst h
    have hstar : star ((α k₁ * σ_sq_s k₁ : ℝ) : ℂ) = ((α k₁ * σ_sq_s k₁ : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    simp only [↓reduceIte, star_mul, hstar, star_star]; ring
  · have h' : k₂ ≠ k₁ := Ne.symm h
    simp [h, h']

/-- Matrix-vector product of `sensorNoiseCov` at slot-antenna index $(k, r)$. -/
theorem sensorNoiseCov_mulVec {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (v : (Fin K × Fin R) → ℂ)
    (kr : Fin K × Fin R) :
    ((sensorNoiseCov α σ_sq_s f).mulVec v) kr =
      ((α kr.1 * σ_sq_s kr.1 : ℝ) : ℂ) *
        (∑ r₂ : Fin R, star (f kr.1 r₂) * v (kr.1, r₂)) * f kr.1 kr.2 := by
  rcases kr with ⟨k, r⟩
  simp only [Matrix.mulVec, dotProduct, sensorNoiseCov_apply]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₂ _ ↦ by ring

/-- Complex quadratic form $\mathbf{v}^H \mathbf{A}_n \mathbf{v} = \sum_{k=1}^K \alpha_k
\sigma_{n_k}^2 |\sum_{r=1}^R \overline{f_{k, r}} v_{k, r}|^2$ of `sensorNoiseCov`. -/
theorem dotProduct_star_sensorNoiseCov_mulVec {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (v : (Fin K × Fin R) → ℂ) :
    star v ⬝ᵥ (sensorNoiseCov α σ_sq_s f).mulVec v =
      ∑ k : Fin K, ((α k * σ_sq_s k : ℝ) : ℂ) *
        (‖∑ r : Fin R, star (f k r) * v (k, r)‖ ^ 2 : ℂ) := by
  simp only [dotProduct, Pi.star_apply, sensorNoiseCov_mulVec]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set S : ℂ := ∑ r₂ : Fin R, star (f k r₂) * v (k, r₂)
  have hS : star S = ∑ r : Fin R, star (v (k, r)) * f k r := by
    simp only [S, star_sum, star_mul, star_star, mul_comm]
  rw [← star_mul_self_complex S, hS, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp [S]; ring

/-- The sensor noise covariance matrix $\mathbf{A}_n$ is positive semidefinite whenever
$\alpha_k \ge 0$ and $\sigma_{n_k}^2 \ge 0$ for all $k$. -/
theorem sensorNoiseCov_posSemidef {K R : ℕ} {α σ_sq_s : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    (sensorNoiseCov α σ_sq_s f).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (sensorNoiseCov_isHermitian α σ_sq_s f) fun v ↦ ?_
  rw [dotProduct_star_sensorNoiseCov_mulVec]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hnonneg : 0 ≤ α k * σ_sq_s k * ‖∑ r : Fin R, star (f k r) * v (k, r)‖ ^ 2 := by
    have := hα k; have := hσ k; positivity
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact ofReal_nonneg_complex hnonneg

/-- Action of `sensorNoiseCov` on a VMACI channel vector $\mathbf{w}_j$: on each time-slot block
$k$, $\mathbf{A}_n$ scales $\mathbf{w}_j$ by the block eigenvalue
$\alpha_k \sigma_{n_k}^2 \|\mathbf{f}_k\|_2^2$. -/
theorem sensorNoiseCov_mulVec_vmaciChannelVec {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (kr : Fin K × Fin R) :
    ((sensorNoiseCov α σ_sq_s f).mulVec (vmaciChannelVec α g_j f).ofLp) kr =
      ((α kr.1 * σ_sq_s kr.1 * ‖f kr.1‖ ^ 2 : ℝ) : ℂ) * vmaciChannelVec α g_j f kr := by
  rcases kr with ⟨k, r⟩
  rw [sensorNoiseCov_mulVec]
  have hsum :
      (∑ r₂ : Fin R, star (f k r₂) * (vmaciChannelVec α g_j f).ofLp (k, r₂)) =
        (Real.sqrt (α k) : ℂ) * g_j k * (‖f k‖ ^ 2 : ℂ) := by
    have hfk : (‖f k‖ : ℂ) ^ 2 = ∑ r₂ : Fin R, star (f k r₂) * f k r₂ := by
      rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
      push_cast
      refine Finset.sum_congr rfl fun r₂ _ ↦ (star_mul_self_complex _).symm
    rw [hfk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    change star (f k r₂) * vmaciChannelVec α g_j f (k, r₂) = _
    rw [vmaciChannelVec_apply]; ring
  rw [hsum]
  change ((α k * σ_sq_s k : ℝ) : ℂ) * ((Real.sqrt (α k) : ℂ) * g_j k * (‖f k‖ ^ 2 : ℂ)) * f k r =
    ((α k * σ_sq_s k * ‖f k‖ ^ 2 : ℝ) : ℂ) * vmaciChannelVec α g_j f (k, r)
  rw [vmaciChannelVec_apply]; push_cast; ring

/-- Total effective noise covariance matrix $\boldsymbol{\Sigma}_n = \mathbb{E}\{\mathbf{n}'
(\mathbf{n}')^H\} = \mathbf{A}_n + \sigma_{\mathrm{fc}}^2 \mathbf{I}_{KR}$ at the fusion center
(Section IV, lines 247–250 and 293 of `arXiv:2205.08263v1`). -/
noncomputable def totalNoiseCov {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (σ_fc_sq : ℝ) :
    Matrix (Fin K × Fin R) (Fin K × Fin R) ℂ :=
  sensorNoiseCov α σ_sq_s f + (σ_fc_sq : ℂ) • (1 : Matrix (Fin K × Fin R) (Fin K × Fin R) ℂ)

/-- Definitional expansion of `totalNoiseCov`. -/
theorem totalNoiseCov_def {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (σ_fc_sq : ℝ) :
    totalNoiseCov α σ_sq_s f σ_fc_sq =
      sensorNoiseCov α σ_sq_s f +
        (σ_fc_sq : ℂ) • (1 : Matrix (Fin K × Fin R) (Fin K × Fin R) ℂ) := rfl

/-- The total noise covariance matrix $\boldsymbol{\Sigma}_n$ is Hermitian. -/
theorem totalNoiseCov_isHermitian {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (σ_fc_sq : ℝ) :
    (totalNoiseCov α σ_sq_s f σ_fc_sq).IsHermitian := by
  refine (sensorNoiseCov_isHermitian α σ_sq_s f).add ?_
  ext p q
  by_cases h : p = q
  · subst h; simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]
  · have h' : q ≠ p := Ne.symm h
    simp [Matrix.conjTranspose_apply, h, h']

/-- When $\alpha_k \ge 0$, $\sigma_{n_k}^2 \ge 0$, and $\sigma_{\mathrm{fc}}^2 > 0$, the total
noise covariance matrix $\boldsymbol{\Sigma}_n$ is strictly positive definite. -/
theorem totalNoiseCov_posDef {K R : ℕ} {α σ_sq_s : Fin K → ℝ} {σ_fc_sq : ℝ}
    (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k) (hfc : 0 < σ_fc_sq)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    (totalNoiseCov α σ_sq_s f σ_fc_sq).PosDef := by
  have hpos : (0 : ℂ) < (σ_fc_sq : ℂ) := by
    rw [RCLike.pos_iff]; exact ⟨hfc, rfl⟩
  exact PosDef.posSemidef_add (sensorNoiseCov_posSemidef hα hσ f)
    ((PosDef.one (n := Fin K × Fin R) (R := ℂ)).smul hpos)

/-- When $\alpha_k \ge 0$, $\sigma_{n_k}^2 \ge 0$, and $\sigma_{\mathrm{fc}}^2 > 0$, the total
noise covariance matrix $\boldsymbol{\Sigma}_n$ is invertible. -/
theorem totalNoiseCov_isUnit {K R : ℕ} {α σ_sq_s : Fin K → ℝ} {σ_fc_sq : ℝ}
    (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k) (hfc : 0 < σ_fc_sq)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    IsUnit (totalNoiseCov α σ_sq_s f σ_fc_sq) :=
  (totalNoiseCov_posDef hα hσ hfc f).isUnit

/-- Action of `totalNoiseCov` on a VMACI channel vector $\mathbf{w}_j$: on each time-slot block
$k$, $\boldsymbol{\Sigma}_n$ scales $\mathbf{w}_j$ by
$\alpha_k \sigma_{n_k}^2 \|\mathbf{f}_k\|_2^2 + \sigma_{\mathrm{fc}}^2$. -/
theorem totalNoiseCov_mulVec_vmaciChannelVec {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (σ_fc_sq : ℝ)
    (kr : Fin K × Fin R) :
    ((totalNoiseCov α σ_sq_s f σ_fc_sq).mulVec (vmaciChannelVec α g_j f).ofLp) kr =
      ((α kr.1 * σ_sq_s kr.1 * ‖f kr.1‖ ^ 2 + σ_fc_sq : ℝ) : ℂ) *
        vmaciChannelVec α g_j f kr := by
  rw [totalNoiseCov, Matrix.add_mulVec, Pi.add_apply, sensorNoiseCov_mulVec_vmaciChannelVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  change ((α kr.1 * σ_sq_s kr.1 * ‖f kr.1‖ ^ 2 : ℝ) : ℂ) * vmaciChannelVec α g_j f kr +
      (σ_fc_sq : ℂ) * vmaciChannelVec α g_j f kr = _
  push_cast; ring

/-- Desired signal variance $\Sigma_{j_{\mathrm{des}}} = \delta_j Q_j
\mathbf{v}_j^H \mathbf{w}_j \mathbf{w}_j^H \mathbf{v}_j = \delta_j Q_j |\langle \mathbf{v}_j,
\mathbf{w}_j\rangle|^2$ for target $j$ (numerator of Eq. (15), `\eqref{Sinr}` of
`arXiv:2205.08263v1`). -/
noncomputable def desiredSignalVar {ι : Type*} [Fintype ι]
    (δ_j Q_j : ℝ) (w_j v_j : EuclideanSpace ℂ ι) : ℝ :=
  δ_j * Q_j * ‖⟪v_j, w_j⟫_ℂ‖ ^ 2

/-- Definitional expansion of `desiredSignalVar`. -/
theorem desiredSignalVar_def {ι : Type*} [Fintype ι]
    (δ_j Q_j : ℝ) (w_j v_j : EuclideanSpace ℂ ι) :
    desiredSignalVar δ_j Q_j w_j v_j = δ_j * Q_j * ‖⟪v_j, w_j⟫_ℂ‖ ^ 2 := rfl

/-- Matrix quadratic-form representation of `desiredSignalVar`:
$\delta_j Q_j \mathrm{Re}(\mathbf{v}_j^H (\mathbf{w}_j \mathbf{w}_j^H) \mathbf{v}_j)$. -/
theorem desiredSignalVar_eq_re_quadForm {ι : Type*} [Fintype ι]
    (δ_j Q_j : ℝ) (w_j v_j : EuclideanSpace ℂ ι) :
    desiredSignalVar δ_j Q_j w_j v_j =
      (star v_j.ofLp ⬝ᵥ (((δ_j * Q_j : ℝ) : ℂ) • vecOuter w_j).mulVec v_j.ofLp).re := by
  rw [desiredSignalVar, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_star_vecOuter_mulVec]; norm_cast

/-- Nonnegativity of `desiredSignalVar` when $\delta_j \ge 0$ and $Q_j \ge 0$. -/
theorem desiredSignalVar_nonneg {ι : Type*} [Fintype ι]
    {δ_j Q_j : ℝ} (hδ : 0 ≤ δ_j) (hQ : 0 ≤ Q_j) (w_j v_j : EuclideanSpace ℂ ι) :
    0 ≤ desiredSignalVar δ_j Q_j w_j v_j := by
  rw [desiredSignalVar]; positivity

/-- Homogeneous scaling of `desiredSignalVar` under $c \cdot \mathbf{v}_j$. -/
theorem desiredSignalVar_smul {ι : Type*} [Fintype ι]
    (δ_j Q_j : ℝ) (w_j v_j : EuclideanSpace ℂ ι) (c : ℂ) :
    desiredSignalVar δ_j Q_j w_j (c • v_j) =
      ‖c‖ ^ 2 * desiredSignalVar δ_j Q_j w_j v_j := by
  rw [desiredSignalVar, desiredSignalVar, inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow]
  ring

/-- Multi-object and clutter interference variance
$\Sigma_{j_{\mathrm{int}}} = \mathbf{v}_j^H \left(\sum_{i \neq j} \delta_i Q_i
\mathbf{w}_i \mathbf{w}_i^H\right) \mathbf{v}_j = \sum_{i \neq j} \delta_i Q_i
|\langle \mathbf{v}_j, \mathbf{w}_i\rangle|^2$ when decoding target $j$ (Eq. (16) of
`arXiv:2205.08263v1`). -/
noncomputable def interferenceVar {ι : Type*} [Fintype ι] {N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ ι) (j : Fin N)
    (v_j : EuclideanSpace ℂ ι) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, δ i * Q i * ‖⟪v_j, w i⟫_ℂ‖ ^ 2

/-- Definitional expansion of `interferenceVar`. -/
theorem interferenceVar_def {ι : Type*} [Fintype ι] {N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ ι) (j : Fin N)
    (v_j : EuclideanSpace ℂ ι) :
    interferenceVar δ Q w j v_j =
      ∑ i ∈ Finset.univ.erase j, δ i * Q i * ‖⟪v_j, w i⟫_ℂ‖ ^ 2 := rfl

/-- Equivalence between `interferenceVar` and the matrix quadratic form
$\mathrm{Re}\!\left(\mathbf{v}_j^H \left(\sum_{i \neq j} \delta_i Q_i \mathbf{w}_i
\mathbf{w}_i^H\right) \mathbf{v}_j\right)$ of Eq. (16). -/
theorem interferenceVar_eq_re_quadForm {ι : Type*} [Fintype ι] {N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ ι) (j : Fin N)
    (v_j : EuclideanSpace ℂ ι) :
    interferenceVar δ Q w j v_j =
      (star v_j.ofLp ⬝ᵥ
        (∑ i ∈ Finset.univ.erase j, ((δ i * Q i : ℝ) : ℂ) • vecOuter (w i)).mulVec
          v_j.ofLp).re := by
  have hlin :
      (∑ i ∈ Finset.univ.erase j, ((δ i * Q i : ℝ) : ℂ) • vecOuter (w i)).mulVec v_j.ofLp =
        ∑ i ∈ Finset.univ.erase j, (((δ i * Q i : ℝ) : ℂ) • vecOuter (w i)).mulVec v_j.ofLp := by
    ext p
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hlin, dotProduct_sum, Complex.re_sum, interferenceVar]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_star_vecOuter_mulVec]
  norm_cast

/-- Nonnegativity of `interferenceVar` when $\delta_i \ge 0$ and $Q_i \ge 0$ for all $i$. -/
theorem interferenceVar_nonneg {ι : Type*} [Fintype ι] {N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ ι) (j : Fin N) (v_j : EuclideanSpace ℂ ι) :
    0 ≤ interferenceVar δ Q w j v_j := by
  rw [interferenceVar]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have := hδ i; have := hQ i; positivity

/-- Homogeneous scaling of `interferenceVar` under $c \cdot \mathbf{v}_j$. -/
theorem interferenceVar_smul {ι : Type*} [Fintype ι] {N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ ι) (j : Fin N)
    (v_j : EuclideanSpace ℂ ι) (c : ℂ) :
    interferenceVar δ Q w j (c • v_j) =
      ‖c‖ ^ 2 * interferenceVar δ Q w j v_j := by
  rw [interferenceVar, interferenceVar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow]; ring

/-- Post-processed amplified sensor noise variance $\Sigma_{j_{n_{\mathrm{s}}}} =
\mathrm{Re}(\mathbf{v}_j^H \mathbf{A}_n \mathbf{v}_j)$ (Eq. (17) of `arXiv:2205.08263v1`). -/
noncomputable def sensorNoiseVar {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    (v_j : EuclideanSpace ℂ (Fin K × Fin R)) : ℝ :=
  (star v_j.ofLp ⬝ᵥ (sensorNoiseCov α σ_sq_s f).mulVec v_j.ofLp).re

/-- Definitional expansion of `sensorNoiseVar`. -/
theorem sensorNoiseVar_def {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    sensorNoiseVar α σ_sq_s f v_j =
      (star v_j.ofLp ⬝ᵥ (sensorNoiseCov α σ_sq_s f).mulVec v_j.ofLp).re := rfl

/-- Explicit slot-sum formula $\Sigma_{j_{n_{\mathrm{s}}}} = \sum_{k=1}^K \alpha_k \sigma_{n_k}^2
|\sum_{r=1}^R \overline{f_{k, r}} v_{j, (k, r)}|^2$ for `sensorNoiseVar`. -/
theorem sensorNoiseVar_eq_sum {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    sensorNoiseVar α σ_sq_s f v_j =
      ∑ k : Fin K, α k * σ_sq_s k * ‖∑ r : Fin R, star (f k r) * v_j (k, r)‖ ^ 2 := by
  rw [sensorNoiseVar, dotProduct_star_sensorNoiseCov_mulVec, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by norm_cast

/-- Nonnegativity of `sensorNoiseVar` when $\alpha_k \ge 0$ and $\sigma_{n_k}^2 \ge 0$. -/
theorem sensorNoiseVar_nonneg {K R : ℕ} {α σ_sq_s : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    0 ≤ sensorNoiseVar α σ_sq_s f v_j := by
  rw [sensorNoiseVar_eq_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have := hα k; have := hσ k; positivity

/-- When all sensor noise variances vanish ($\sigma_{n_k}^2 = 0$), `sensorNoiseVar` is zero. -/
@[simp, grind =]
theorem sensorNoiseVar_zero_right {K R : ℕ} (α : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    sensorNoiseVar α 0 f v_j = 0 := by simp [sensorNoiseVar_eq_sum]

/-- Homogeneous scaling of `sensorNoiseVar` under $c \cdot \mathbf{v}_j$. -/
theorem sensorNoiseVar_smul {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    (v_j : EuclideanSpace ℂ (Fin K × Fin R)) (c : ℂ) :
    sensorNoiseVar α σ_sq_s f (c • v_j) =
      ‖c‖ ^ 2 * sensorNoiseVar α σ_sq_s f v_j := by
  rw [sensorNoiseVar_eq_sum, sensorNoiseVar_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum :
      (∑ r : Fin R, star (f k r) * (c • v_j) (k, r)) =
        c * ∑ r : Fin R, star (f k r) * v_j (k, r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsum, norm_mul, mul_pow]; ring

/-- Post-processed fusion-center thermal noise variance $\Sigma_{j_{n_{\mathrm{fc}}}} =
\sigma_{\mathrm{fc}}^2 \|\mathbf{v}_j\|_2^2$ (Eq. (18) of `arXiv:2205.08263v1`). -/
noncomputable def fcNoiseVar {ι : Type*} [Fintype ι]
    (σ_fc_sq : ℝ) (v_j : EuclideanSpace ℂ ι) : ℝ :=
  σ_fc_sq * ‖v_j‖ ^ 2

/-- Definitional expansion of `fcNoiseVar`. -/
theorem fcNoiseVar_def {ι : Type*} [Fintype ι]
    (σ_fc_sq : ℝ) (v_j : EuclideanSpace ℂ ι) :
    fcNoiseVar σ_fc_sq v_j = σ_fc_sq * ‖v_j‖ ^ 2 := rfl

/-- Nonnegativity of `fcNoiseVar` when $\sigma_{\mathrm{fc}}^2 \ge 0$. -/
theorem fcNoiseVar_nonneg {ι : Type*} [Fintype ι]
    {σ_fc_sq : ℝ} (hfc : 0 ≤ σ_fc_sq) (v_j : EuclideanSpace ℂ ι) :
    0 ≤ fcNoiseVar σ_fc_sq v_j := by
  rw [fcNoiseVar]; positivity

/-- Strict positivity of `fcNoiseVar` for any nonzero combiner $\mathbf{v}_j \neq 0$ when
$\sigma_{\mathrm{fc}}^2 > 0$. -/
theorem fcNoiseVar_pos {ι : Type*} [Fintype ι]
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) {v_j : EuclideanSpace ℂ ι} (hv : v_j ≠ 0) :
    0 < fcNoiseVar σ_fc_sq v_j := by
  rw [fcNoiseVar]
  have hnorm : 0 < ‖v_j‖ := norm_pos_iff.mpr hv
  positivity

/-- Homogeneous scaling of `fcNoiseVar` under $c \cdot \mathbf{v}_j$. -/
theorem fcNoiseVar_smul {ι : Type*} [Fintype ι]
    (σ_fc_sq : ℝ) (v_j : EuclideanSpace ℂ ι) (c : ℂ) :
    fcNoiseVar σ_fc_sq (c • v_j) = ‖c‖ ^ 2 * fcNoiseVar σ_fc_sq v_j := by
  rw [fcNoiseVar, fcNoiseVar, norm_smul, mul_pow]; ring

/-- The quadratic form of `totalNoiseCov` equals the sum of the sensor noise variance and the
fusion-center noise variance:
$\mathrm{Re}(\mathbf{v}_j^H \boldsymbol{\Sigma}_n \mathbf{v}_j) =
\Sigma_{j_{n_{\mathrm{s}}}} + \Sigma_{j_{n_{\mathrm{fc}}}}$. -/
theorem re_dotProduct_star_totalNoiseCov_mulVec {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (σ_fc_sq : ℝ)
    (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    (star v_j.ofLp ⬝ᵥ (totalNoiseCov α σ_sq_s f σ_fc_sq).mulVec v_j.ofLp).re =
      sensorNoiseVar α σ_sq_s f v_j + fcNoiseVar σ_fc_sq v_j := by
  rw [totalNoiseCov, Matrix.add_mulVec, dotProduct_add, Complex.add_re, ← sensorNoiseVar_def,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hdot : star v_j.ofLp ⬝ᵥ v_j.ofLp = (‖v_j‖ ^ 2 : ℂ) := by
    rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun kr _ ↦ star_mul_self_complex _
  rw [hdot, fcNoiseVar]; norm_cast

/-- Signal-to-interference-plus-noise ratio (SINR)
$\rho_j = \frac{\delta_j Q_j \mathbf{v}_j^H \mathbf{w}_j \mathbf{w}_j^H \mathbf{v}_j}
{\Sigma_{j_{\mathrm{int}}} + \Sigma_{j_{n_{\mathrm{s}}}} + \Sigma_{j_{n_{\mathrm{fc}}}}}$
for object $j$ under fusion-center combiner $\mathbf{v}_j$ (Eq. (15), `\eqref{Sinr}` of
`arXiv:2205.08263v1`). -/
noncomputable def objectSinr {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) (v_j : EuclideanSpace ℂ (Fin K × Fin R)) : ℝ :=
  desiredSignalVar (δ j) (Q j) (w j) v_j /
    (interferenceVar δ Q w j v_j + sensorNoiseVar α σ_sq_s f v_j + fcNoiseVar σ_fc_sq v_j)

/-- Definitional expansion of `objectSinr`. -/
theorem objectSinr_def {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    objectSinr δ Q w α σ_sq_s f σ_fc_sq j v_j =
      desiredSignalVar (δ j) (Q j) (w j) v_j /
        (interferenceVar δ Q w j v_j + sensorNoiseVar α σ_sq_s f v_j +
          fcNoiseVar σ_fc_sq v_j) := rfl

/-- Signal-to-noise ratio (SNR)
$\frac{\delta_j Q_j \mathbf{v}_j^H \mathbf{w}_j \mathbf{w}_j^H \mathbf{v}_j}
{\Sigma_{j_{n_{\mathrm{s}}}} + \Sigma_{j_{n_{\mathrm{fc}}}}}$ for object $j$ in the absence of
inter-object interference (Section IV, line 253 and Subsection IV-A of `arXiv:2205.08263v1`). -/
noncomputable def objectSnr {K R : ℕ}
    (δ_j Q_j : ℝ) (w_j : EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (v_j : EuclideanSpace ℂ (Fin K × Fin R)) : ℝ :=
  desiredSignalVar δ_j Q_j w_j v_j /
    (sensorNoiseVar α σ_sq_s f v_j + fcNoiseVar σ_fc_sq v_j)

/-- Definitional expansion of `objectSnr`. -/
theorem objectSnr_def {K R : ℕ}
    (δ_j Q_j : ℝ) (w_j : EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    objectSnr δ_j Q_j w_j α σ_sq_s f σ_fc_sq v_j =
      desiredSignalVar δ_j Q_j w_j v_j /
        (sensorNoiseVar α σ_sq_s f v_j + fcNoiseVar σ_fc_sq v_j) := rfl

/-- At the zero combiner $\mathbf{v}_j = 0$, `objectSinr` is zero. -/
@[simp, grind =]
theorem objectSinr_zero {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) :
    objectSinr δ Q w α σ_sq_s f σ_fc_sq j 0 = 0 := by simp [objectSinr, desiredSignalVar]

/-- At the zero combiner $\mathbf{v}_j = 0$, `objectSnr` is zero. -/
@[simp, grind =]
theorem objectSnr_zero {K R : ℕ}
    (δ_j Q_j : ℝ) (w_j : EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) :
    objectSnr δ_j Q_j w_j α σ_sq_s f σ_fc_sq 0 = 0 := by simp [objectSnr, desiredSignalVar]

/-- Nonnegativity of `objectSinr` when all power, variance, and amplification parameters are
nonnegative. -/
theorem objectSinr_nonneg {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 ≤ σ_fc_sq) (j : Fin N)
    (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    0 ≤ objectSinr δ Q w α σ_sq_s f σ_fc_sq j v_j := by
  refine div_nonneg (desiredSignalVar_nonneg (hδ j) (hQ j) (w j) v_j) ?_
  exact add_nonneg
    (add_nonneg (interferenceVar_nonneg hδ hQ w j v_j) (sensorNoiseVar_nonneg hα hσ f v_j))
    (fcNoiseVar_nonneg hfc v_j)

/-- Nonnegativity of `objectSnr` when $\delta_j, Q_j, \alpha_k, \sigma_{n_k}^2,
\sigma_{\mathrm{fc}}^2 \ge 0$. -/
theorem objectSnr_nonneg {K R : ℕ}
    {δ_j Q_j : ℝ} (hδ : 0 ≤ δ_j) (hQ : 0 ≤ Q_j)
    (w_j : EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 ≤ σ_fc_sq)
    (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    0 ≤ objectSnr δ_j Q_j w_j α σ_sq_s f σ_fc_sq v_j := by
  refine div_nonneg (desiredSignalVar_nonneg hδ hQ w_j v_j) ?_
  exact add_nonneg (sensorNoiseVar_nonneg hα hσ f v_j) (fcNoiseVar_nonneg hfc v_j)

/-- The SINR is bounded above by the SNR whenever $\delta_i, Q_i, \alpha_k, \sigma_{n_k}^2 \ge 0$
and $\sigma_{\mathrm{fc}}^2 > 0$. -/
theorem objectSinr_le_objectSnr {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (j : Fin N)
    (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    objectSinr δ Q w α σ_sq_s f σ_fc_sq j v_j ≤
      objectSnr (δ j) (Q j) (w j) α σ_sq_s f σ_fc_sq v_j := by
  by_cases hv : v_j = 0
  · simp [hv]
  · rw [objectSinr, objectSnr]
    have hnoise : 0 < sensorNoiseVar α σ_sq_s f v_j + fcNoiseVar σ_fc_sq v_j :=
      add_pos_of_nonneg_of_pos (sensorNoiseVar_nonneg hα hσ f v_j) (fcNoiseVar_pos hfc hv)
    have hint : 0 ≤ interferenceVar δ Q w j v_j := interferenceVar_nonneg hδ hQ w j v_j
    exact div_le_div_of_nonneg_left
      (desiredSignalVar_nonneg (hδ j) (hQ j) (w j) v_j) hnoise (by linarith)

/-- Scale invariance of `objectSinr`: multiplying the combiner $\mathbf{v}_j$ by any nonzero
complex scalar $c \neq 0$ leaves the SINR unchanged. -/
theorem objectSinr_smul {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) (v_j : EuclideanSpace ℂ (Fin K × Fin R))
    {c : ℂ} (hc : c ≠ 0) :
    objectSinr δ Q w α σ_sq_s f σ_fc_sq j (c • v_j) =
      objectSinr δ Q w α σ_sq_s f σ_fc_sq j v_j := by
  rw [objectSinr, objectSinr, desiredSignalVar_smul, interferenceVar_smul, sensorNoiseVar_smul,
    fcNoiseVar_smul]
  have hden :
      ‖c‖ ^ 2 * interferenceVar δ Q w j v_j + ‖c‖ ^ 2 * sensorNoiseVar α σ_sq_s f v_j +
          ‖c‖ ^ 2 * fcNoiseVar σ_fc_sq v_j =
        ‖c‖ ^ 2 *
          (interferenceVar δ Q w j v_j + sensorNoiseVar α σ_sq_s f v_j +
            fcNoiseVar σ_fc_sq v_j) := by ring
  rw [hden, mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]

/-- Scale invariance of `objectSnr`: multiplying the combiner $\mathbf{v}_j$ by any nonzero
complex scalar $c \neq 0$ leaves the SNR unchanged. -/
theorem objectSnr_smul {K R : ℕ}
    (δ_j Q_j : ℝ) (w_j : EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (v_j : EuclideanSpace ℂ (Fin K × Fin R))
    {c : ℂ} (hc : c ≠ 0) :
    objectSnr δ_j Q_j w_j α σ_sq_s f σ_fc_sq (c • v_j) =
      objectSnr δ_j Q_j w_j α σ_sq_s f σ_fc_sq v_j := by
  rw [objectSnr, objectSnr, desiredSignalVar_smul, sensorNoiseVar_smul, fcNoiseVar_smul,
    ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]

/-! ### Subsection IV-A & Section V-A: Maximum-Ratio Combining (Eqs. (19), (25)–(29)) -/

/-- Maximum-ratio combining (MRC) post-processing vector $\mathbf{v}_j^{(\mathrm{MR})} =
\mathbf{w}_j$ for target $j$ (Eq. (19), `\eqref{MRC0}` of `arXiv:2205.08263v1`). -/
noncomputable def mrcCombiner {K R : ℕ} (α : Fin K → ℝ) (g_j : Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) : EuclideanSpace ℂ (Fin K × Fin R) :=
  vmaciChannelVec α g_j f

/-- Definitional expansion of `mrcCombiner`. -/
theorem mrcCombiner_def {K R : ℕ} (α : Fin K → ℝ) (g_j : Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    mrcCombiner α g_j f = vmaciChannelVec α g_j f := rfl

/-- Closed-form MRC desired signal power
$\Sigma_{j_{\mathrm{des}}} = \delta_j Q_j \left(\sum_{k=1}^K \alpha_k |g_{j k}|^2
\|\mathbf{f}_k\|_2^2\right)^2$ (Eq. (26), `\eqref{des}` of `arXiv:2205.08263v1`). -/
noncomputable def mrcDesiredPower {K R : ℕ} (δ_j Q_j : ℝ) (α : Fin K → ℝ)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) : ℝ :=
  δ_j * Q_j * (∑ k : Fin K, α k * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 2) ^ 2

/-- Definitional expansion of `mrcDesiredPower`. -/
theorem mrcDesiredPower_def {K R : ℕ} (δ_j Q_j : ℝ) (α : Fin K → ℝ)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    mrcDesiredPower δ_j Q_j α g_j f =
      δ_j * Q_j * (∑ k : Fin K, α k * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 2) ^ 2 := rfl

/-- Closed-form MRC interference power
$\Sigma_{j_{\mathrm{int}}} = \sum_{i \neq j} \delta_i Q_i
\left|\sum_{k=1}^K \alpha_k g_{j k} \overline{g_{i k}} \|\mathbf{f}_k\|_2^2\right|^2$
(Eq. (27), `\eqref{int}` of `arXiv:2205.08263v1`). -/
noncomputable def mrcInterferencePower {K R N : ℕ} (δ Q : Fin N → ℝ) (α : Fin K → ℝ)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N) : ℝ :=
  ∑ i ∈ Finset.univ.erase j,
    δ i * Q i *
      ‖∑ k : Fin K, (α k : ℂ) * g j k * star (g i k) * (‖f k‖ ^ 2 : ℂ)‖ ^ 2

/-- Definitional expansion of `mrcInterferencePower`. -/
theorem mrcInterferencePower_def {K R N : ℕ} (δ Q : Fin N → ℝ) (α : Fin K → ℝ)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N) :
    mrcInterferencePower δ Q α g f j =
      ∑ i ∈ Finset.univ.erase j,
        δ i * Q i *
          ‖∑ k : Fin K, (α k : ℂ) * g j k * star (g i k) * (‖f k‖ ^ 2 : ℂ)‖ ^ 2 := rfl

/-- Closed-form MRC amplified sensor noise power
$\Sigma_{j_{n_{\mathrm{s}}}} = \sum_{k=1}^K \sigma_{n_k}^2 \alpha_k^2 |g_{j k}|^2
\|\mathbf{f}_k\|_2^4$ (Eq. (28), `\eqref{ns}` of `arXiv:2205.08263v1`). -/
noncomputable def mrcSensorNoisePower {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) : ℝ :=
  ∑ k : Fin K, σ_sq_s k * α k ^ 2 * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 4

/-- Definitional expansion of `mrcSensorNoisePower`. -/
theorem mrcSensorNoisePower_def {K R : ℕ} (α σ_sq_s : Fin K → ℝ)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    mrcSensorNoisePower α σ_sq_s g_j f =
      ∑ k : Fin K, σ_sq_s k * α k ^ 2 * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 4 := rfl

/-- Closed-form MRC fusion-center thermal noise power
$\Sigma_{j_{n_{\mathrm{fc}}}} = \sigma_{\mathrm{fc}}^2 \sum_{k=1}^K \alpha_k |g_{j k}|^2
\|\mathbf{f}_k\|_2^2$ (Eq. (29), `\eqref{nfc}` of `arXiv:2205.08263v1`). -/
noncomputable def mrcFcNoisePower {K R : ℕ} (σ_fc_sq : ℝ) (α : Fin K → ℝ)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) : ℝ :=
  σ_fc_sq * ∑ k : Fin K, α k * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 2

/-- Definitional expansion of `mrcFcNoisePower`. -/
theorem mrcFcNoisePower_def {K R : ℕ} (σ_fc_sq : ℝ) (α : Fin K → ℝ)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    mrcFcNoisePower σ_fc_sq α g_j f =
      σ_fc_sq * ∑ k : Fin K, α k * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 2 := rfl

/-- Under $\alpha_k \ge 0$, the general desired signal variance evaluated at `mrcCombiner` equals
the closed-form expression `mrcDesiredPower` (Eq. (26), `\eqref{des}`). -/
theorem desiredSignalVar_mrcCombiner_eq {K R : ℕ} (δ_j Q_j : ℝ)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (g_j : Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    desiredSignalVar δ_j Q_j (vmaciChannelVec α g_j f) (mrcCombiner α g_j f) =
      mrcDesiredPower δ_j Q_j α g_j f := by
  rw [desiredSignalVar, mrcCombiner, mrcDesiredPower, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), norm_sq_vmaciChannelVec hα]

/-- Under $\alpha_k \ge 0$, the general interference variance evaluated at `mrcCombiner` equals the
closed-form expression `mrcInterferencePower` (Eq. (27), `\eqref{int}`). -/
theorem interferenceVar_mrcCombiner_eq {K R N : ℕ} (δ Q : Fin N → ℝ)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N) :
    interferenceVar δ Q (fun i ↦ vmaciChannelVec α (g i) f) j (mrcCombiner α (g j) f) =
      mrcInterferencePower δ Q α g f j := by
  rw [interferenceVar, mrcCombiner, mrcInterferencePower]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [← RCLike.norm_conj, inner_conj_symm, inner_vmaciChannelVec hα]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Under $\alpha_k \ge 0$, the general sensor noise variance evaluated at `mrcCombiner` equals the
closed-form expression `mrcSensorNoisePower` (Eq. (28), `\eqref{ns}`). -/
theorem sensorNoiseVar_mrcCombiner_eq {K R : ℕ}
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (σ_sq_s : Fin K → ℝ)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    sensorNoiseVar α σ_sq_s f (mrcCombiner α g_j f) =
      mrcSensorNoisePower α σ_sq_s g_j f := by
  rw [sensorNoiseVar, mrcCombiner, mrcSensorNoisePower]
  have hdot :
      star (vmaciChannelVec α g_j f).ofLp ⬝ᵥ
          (sensorNoiseCov α σ_sq_s f).mulVec (vmaciChannelVec α g_j f).ofLp =
        ∑ k : Fin K, ((σ_sq_s k * α k ^ 2 * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 4 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, sensorNoiseCov_mulVec_vmaciChannelVec]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfk : (‖f k‖ : ℂ) ^ 2 = ∑ r : Fin R, star (f k r) * f k r := by
      rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
      push_cast
      refine Finset.sum_congr rfl fun r _ ↦ (star_mul_self_complex _).symm
    have hgk : (‖g_j k‖ : ℂ) ^ 2 = star (g_j k) * g_j k := (star_mul_self_complex _).symm
    have hsqrt : (Real.sqrt (α k) : ℂ) * (Real.sqrt (α k) : ℂ) = (α k : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt (hα k)
    have hstar_sqrt : star (Real.sqrt (α k) : ℂ) = (Real.sqrt (α k) : ℂ) :=
      Complex.conj_ofReal _
    have hcast :
        ((σ_sq_s k * α k ^ 2 * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 4 : ℝ) : ℂ) =
          (σ_sq_s k : ℂ) * (α k : ℂ) * ((Real.sqrt (α k) : ℂ) * (Real.sqrt (α k) : ℂ)) *
            (star (g_j k) * g_j k) * (‖f k‖ : ℂ) ^ 2 * (‖f k‖ : ℂ) ^ 2 := by
      push_cast; rw [hsqrt, ← hgk]; ring
    rw [hcast, hfk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change star (vmaciChannelVec α g_j f (k, r)) *
        (((α k * σ_sq_s k * ‖f k‖ ^ 2 : ℝ) : ℂ) * vmaciChannelVec α g_j f (k, r)) = _
    rw [vmaciChannelVec_apply, star_mul, star_mul, hstar_sqrt, ← hfk]
    push_cast; ring
  rw [hdot, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by norm_cast

/-- Under $\alpha_k \ge 0$, the general fusion-center thermal noise variance evaluated at
`mrcCombiner` equals `mrcFcNoisePower` (Eq. (29), `\eqref{nfc}`). -/
theorem fcNoiseVar_mrcCombiner_eq {K R : ℕ} (σ_fc_sq : ℝ)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (g_j : Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    fcNoiseVar σ_fc_sq (mrcCombiner α g_j f) = mrcFcNoisePower σ_fc_sq α g_j f := by
  rw [fcNoiseVar, mrcCombiner, mrcFcNoisePower, norm_sq_vmaciChannelVec hα]

/-- Under $\alpha_k \ge 0$, the SINR evaluated at `mrcCombiner` equals the Section V-A ratio
$\frac{\Sigma_{j_{\mathrm{des}}}}{\Sigma_{j_{\mathrm{int}}} + \Sigma_{j_{n_{\mathrm{s}}}} +
\Sigma_{j_{n_{\mathrm{fc}}}}}$ (Eq. (25) of `arXiv:2205.08263v1`). -/
theorem objectSinr_mrcCombiner_eq {K R N : ℕ} (δ Q : Fin N → ℝ)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (σ_sq_s : Fin K → ℝ)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) :
    objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j
        (mrcCombiner α (g j) f) =
      mrcDesiredPower (δ j) (Q j) α (g j) f /
        (mrcInterferencePower δ Q α g f j + mrcSensorNoisePower α σ_sq_s (g j) f +
          mrcFcNoisePower σ_fc_sq α (g j) f) := by
  rw [objectSinr, desiredSignalVar_mrcCombiner_eq _ _ hα,
    interferenceVar_mrcCombiner_eq _ _ hα, sensorNoiseVar_mrcCombiner_eq hα,
    fcNoiseVar_mrcCombiner_eq _ hα]

/-- **SNR Optimality of Maximum-Ratio Combining** (Section IV, lines 253 and 266–269): whenever
the active time-slot sensor noise eigenvalues $\alpha_k \sigma_{n_k}^2 \|\mathbf{f}_k\|_2^2$ are
uniform across active slots (which holds in particular for negligible sensor noise
$\sigma_{n_k}^2 = 0$ or balanced sensor links $\alpha_k \sigma_{n_k}^2 \|\mathbf{f}_k\|_2^2 = c$),
`mrcCombiner` maximizes `objectSnr` over all combining vectors
$\mathbf{v} \in \mathbb{C}^{K \times R}$. -/
theorem objectSnr_le_mrcCombiner_of_uniform_sensor_noise {K R : ℕ}
    {δ_j Q_j : ℝ} (hδ : 0 ≤ δ_j) (hQ : 0 ≤ Q_j)
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq)
    (hunif : ∃ c : ℝ, ∀ k : Fin K,
      g_j k ≠ 0 → f k ≠ 0 → α k ≠ 0 → α k * σ_sq_s k * ‖f k‖ ^ 2 = c)
    (v : EuclideanSpace ℂ (Fin K × Fin R)) :
    objectSnr δ_j Q_j (vmaciChannelVec α g_j f) α σ_sq_s f σ_fc_sq v ≤
      objectSnr δ_j Q_j (vmaciChannelVec α g_j f) α σ_sq_s f σ_fc_sq
        (mrcCombiner α g_j f) := by
  rcases hunif with ⟨c, hc⟩
  by_cases hw : vmaciChannelVec α g_j f = 0
  · have hdes : desiredSignalVar δ_j Q_j (vmaciChannelVec α g_j f) v = 0 := by
      simp [desiredSignalVar, hw]
    rw [objectSnr, hdes, zero_div]
    exact objectSnr_nonneg hδ hQ _ hα hσ f hfc.le _
  · by_cases hv : v = 0
    · rw [hv, objectSnr_zero]
      exact objectSnr_nonneg hδ hQ _ hα hσ f hfc.le _
    · obtain ⟨⟨k₀, r₀⟩, hkr₀⟩ : ∃ kr : Fin K × Fin R, vmaciChannelVec α g_j f kr ≠ 0 := by
        by_contra! h
        exact hw (by ext kr; exact h kr)
      rw [vmaciChannelVec_apply] at hkr₀
      have hα₀ : α k₀ ≠ 0 := fun h0 ↦ hkr₀ (by simp [h0])
      have hg₀ : g_j k₀ ≠ 0 := fun h0 ↦ hkr₀ (by simp [h0])
      have hf₀ : f k₀ ≠ 0 := fun h0 ↦ hkr₀ (by simp [h0])
      have hc_nonneg : 0 ≤ c := by
        rw [← hc k₀ hg₀ hf₀ hα₀]
        have := hα k₀; have := hσ k₀; positivity
      have hlam_pos : 0 < c + σ_fc_sq := by linarith
      set w_j := vmaciChannelVec α g_j f
      have h_slot (k : Fin K) :
          Real.sqrt (c + σ_fc_sq) *
              ‖∑ r : Fin R, star (v (k, r)) * w_j (k, r)‖ ≤
            Real.sqrt (α k * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 2) *
              Real.sqrt (α k * σ_sq_s k * ‖∑ r : Fin R, star (f k r) * v (k, r)‖ ^ 2 +
                σ_fc_sq * ∑ r : Fin R, ‖v (k, r)‖ ^ 2) := by
        have h_inner_eq :
            (∑ r : Fin R, star (v (k, r)) * w_j (k, r)) =
              (Real.sqrt (α k) : ℂ) * g_j k *
                star (∑ r : Fin R, star (f k r) * v (k, r)) := by
          simp only [w_j, vmaciChannelVec_apply, star_sum, star_mul, star_star, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        have h_norm_eq :
            ‖∑ r : Fin R, star (v (k, r)) * w_j (k, r)‖ ^ 2 =
              α k * ‖g_j k‖ ^ 2 * ‖∑ r : Fin R, star (f k r) * v (k, r)‖ ^ 2 := by
          rw [h_inner_eq, norm_mul, norm_mul, norm_star, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, Real.sq_sqrt (hα k)]
        rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
          ← Real.sqrt_mul (by have := hα k; positivity)]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, Real.sq_sqrt hlam_pos.le, h_norm_eq]
        have hsum_v_nonneg : 0 ≤ ∑ r : Fin R, ‖v (k, r)‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        by_cases hgk : g_j k = 0
        · simp [hgk]
        · by_cases hfk : f k = 0
          · simp only [hfk, PiLp.zero_apply, star_zero, zero_mul, Finset.sum_const_zero,
              norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
            have := hα k; positivity
          · by_cases hαk : α k = 0
            · simp [hαk]
            · rw [← hc k hgk hfk hαk]
              have hcs :
                  ‖∑ r : Fin R, star (f k r) * v (k, r)‖ ^ 2 ≤
                    ‖f k‖ ^ 2 * ∑ r : Fin R, ‖v (k, r)‖ ^ 2 := by
                let vk : EuclideanSpace ℂ (Fin R) := WithLp.toLp 2 fun r ↦ v (k, r)
                have hvk_norm : ‖vk‖ ^ 2 = ∑ r : Fin R, ‖v (k, r)‖ ^ 2 :=
                  EuclideanSpace.norm_sq_eq vk
                have hvk_inner : ⟪f k, vk⟫_ℂ = ∑ r : Fin R, star (f k r) * v (k, r) := by
                  simp only [vk, PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def]
                  refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
                rw [← hvk_norm, ← hvk_inner, ← mul_pow]
                exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (f k) vk) 2
              have hmul_cs := mul_le_mul_of_nonneg_left hcs
                (by have := hα k; positivity : 0 ≤ α k * ‖g_j k‖ ^ 2 * σ_fc_sq)
              linarith
      have h_sum_bound :
          (c + σ_fc_sq) * ‖⟪v, w_j⟫_ℂ‖ ^ 2 ≤
            ‖w_j‖ ^ 2 * (sensorNoiseVar α σ_sq_s f v + fcNoiseVar σ_fc_sq v) := by
        have h_tri :
            ‖⟪v, w_j⟫_ℂ‖ ≤ ∑ k : Fin K, ‖∑ r : Fin R, star (v (k, r)) * w_j (k, r)‖ := by
          have h_inner :
              ⟪v, w_j⟫_ℂ = ∑ k : Fin K, ∑ r : Fin R, star (v (k, r)) * w_j (k, r) := by
            rw [PiLp.inner_apply, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr rfl fun r _ ↦ by
                simp only [RCLike.inner_apply, ← Complex.star_def, mul_comm]
          rw [h_inner]
          exact norm_sum_le _ _
        have h_mul_tri :
            Real.sqrt (c + σ_fc_sq) * ‖⟪v, w_j⟫_ℂ‖ ≤
              ∑ k : Fin K,
                Real.sqrt (α k * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 2) *
                  Real.sqrt (α k * σ_sq_s k * ‖∑ r : Fin R, star (f k r) * v (k, r)‖ ^ 2 +
                    σ_fc_sq * ∑ r : Fin R, ‖v (k, r)‖ ^ 2) := by
          calc
            Real.sqrt (c + σ_fc_sq) * ‖⟪v, w_j⟫_ℂ‖
              ≤ Real.sqrt (c + σ_fc_sq) *
                  ∑ k : Fin K, ‖∑ r : Fin R, star (v (k, r)) * w_j (k, r)‖ :=
                mul_le_mul_of_nonneg_left h_tri (Real.sqrt_nonneg _)
            _ = ∑ k : Fin K,
                  Real.sqrt (c + σ_fc_sq) * ‖∑ r : Fin R, star (v (k, r)) * w_j (k, r)‖ :=
                Finset.mul_sum _ _ _
            _ ≤ _ := Finset.sum_le_sum fun k _ ↦ h_slot k
        have h_sq :=
          (pow_le_pow_left₀ (by positivity) h_mul_tri 2).trans
            (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (fun k ↦ Real.sqrt (α k * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 2))
              (fun k ↦ Real.sqrt (α k * σ_sq_s k * ‖∑ r : Fin R, star (f k r) * v (k, r)‖ ^ 2 +
                σ_fc_sq * ∑ r : Fin R, ‖v (k, r)‖ ^ 2)))
        rw [mul_pow, Real.sq_sqrt hlam_pos.le] at h_sq
        have h_lhs_sum :
            (∑ k : Fin K, Real.sqrt (α k * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 2) ^ 2) = ‖w_j‖ ^ 2 := by
          rw [norm_sq_vmaciChannelVec hα]
          refine Finset.sum_congr rfl fun k _ ↦
            Real.sq_sqrt (by have := hα k; positivity)
        have h_rhs_sum :
            (∑ k : Fin K,
              Real.sqrt (α k * σ_sq_s k * ‖∑ r : Fin R, star (f k r) * v (k, r)‖ ^ 2 +
                σ_fc_sq * ∑ r : Fin R, ‖v (k, r)‖ ^ 2) ^ 2) =
              sensorNoiseVar α σ_sq_s f v + fcNoiseVar σ_fc_sq v := by
          rw [sensorNoiseVar_eq_sum, fcNoiseVar, EuclideanSpace.norm_sq_eq,
            Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsum_v : 0 ≤ ∑ r : Fin R, ‖v (k, r)‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          exact Real.sq_sqrt (by have := hα k; have := hσ k; positivity)
        rwa [h_lhs_sum, h_rhs_sum] at h_sq
      have h_mrc_noise :
          sensorNoiseVar α σ_sq_s f (mrcCombiner α g_j f) +
              fcNoiseVar σ_fc_sq (mrcCombiner α g_j f) =
            (c + σ_fc_sq) * ‖w_j‖ ^ 2 := by
        rw [sensorNoiseVar_mrcCombiner_eq hα, fcNoiseVar_mrcCombiner_eq _ hα,
          mrcSensorNoisePower, mrcFcNoisePower, norm_sq_vmaciChannelVec hα, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hgk : g_j k = 0
        · simp [hgk]
        · by_cases hfk : f k = 0
          · simp [hfk]
          · by_cases hαk : α k = 0
            · simp [hαk]
            · rw [← hc k hgk hfk hαk]; ring
      have h_mrc_des :
          desiredSignalVar δ_j Q_j w_j (mrcCombiner α g_j f) =
            δ_j * Q_j * (‖w_j‖ ^ 2) ^ 2 := by
        rw [desiredSignalVar_mrcCombiner_eq _ _ hα, mrcDesiredPower,
          norm_sq_vmaciChannelVec hα]
      have hnoise_v : 0 < sensorNoiseVar α σ_sq_s f v + fcNoiseVar σ_fc_sq v :=
        add_pos_of_nonneg_of_pos (sensorNoiseVar_nonneg hα hσ f v) (fcNoiseVar_pos hfc hv)
      have hnoise_w :
          0 < sensorNoiseVar α σ_sq_s f (mrcCombiner α g_j f) +
            fcNoiseVar σ_fc_sq (mrcCombiner α g_j f) := by
        rw [h_mrc_noise]
        have : 0 < ‖w_j‖ := norm_pos_iff.mpr hw
        positivity
      rw [objectSnr, objectSnr, div_le_div_iff₀ hnoise_v hnoise_w, h_mrc_noise, h_mrc_des,
        desiredSignalVar]
      have hmul_bound :=
        mul_le_mul_of_nonneg_left h_sum_bound (by positivity : 0 ≤ δ_j * Q_j * ‖w_j‖ ^ 2)
      linarith

/-! ### Whitened Maximum-Ratio Combining and Colored-Noise Counterexample -/

private theorem dotProduct_star_eq_inner' {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℂ ι) :
    star x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫_ℂ := by
  simp only [dotProduct, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def]
  refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem isHermitian_dotProduct_mulVec_eq_ofReal_re' {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    star x ⬝ᵥ A.mulVec x = ((star x ⬝ᵥ A.mulVec x).re : ℂ) := by
  apply Complex.ext
  · simp
  · have h := hA.star_dotProduct_mulVec_comm x x
    have him := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

private theorem posSemidef_re_dotProduct_mulVec_nonneg' {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (x : ι → ℂ) :
    0 ≤ (star x ⬝ᵥ A.mulVec x).re :=
  (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).1

private theorem posDef_re_dotProduct_mulVec_pos' {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {x : ι → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ A.mulVec x).re :=
  (RCLike.pos_iff.mp (hA.dotProduct_mulVec_pos hx)).1

private theorem posDef_mulVec_inv_mulVec' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) (x : ι → ℂ) :
    A.mulVec (A⁻¹.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit),
    Matrix.one_mulVec]

/-- Whitened maximum-ratio combining (MRC) post-processing vector
$\mathbf{v}_j^{(\mathrm{WMR})} = \boldsymbol{\Sigma}_n^{-1} \mathbf{w}_j$, which globally
maximizes the post-processing SNR under the colored noise covariance
$\boldsymbol{\Sigma}_n = \mathbf{A}_n + \sigma_{\mathrm{fc}}^2 \mathbf{I}_{KR}$. -/
noncomputable def whitenedMrcCombiner {K R : ℕ} (α σ_sq_s : Fin K → ℝ) (g_j : Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (σ_fc_sq : ℝ) :
    EuclideanSpace ℂ (Fin K × Fin R) :=
  WithLp.toLp 2 ((totalNoiseCov α σ_sq_s f σ_fc_sq)⁻¹.mulVec (vmaciChannelVec α g_j f).ofLp)

/-- Definitional expansion of `whitenedMrcCombiner`. -/
theorem whitenedMrcCombiner_def {K R : ℕ} (α σ_sq_s : Fin K → ℝ) (g_j : Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (σ_fc_sq : ℝ) :
    whitenedMrcCombiner α σ_sq_s g_j f σ_fc_sq =
      WithLp.toLp 2 ((totalNoiseCov α σ_sq_s f σ_fc_sq)⁻¹.mulVec (vmaciChannelVec α g_j f).ofLp) :=
  rfl

/-- Closed-form slot-wise evaluation of `whitenedMrcCombiner`: when $\alpha_k, \sigma_{n_k}^2 \ge 0$
and $\sigma_{\mathrm{fc}}^2 > 0$, each time-slot block $k$ of $\mathbf{w}_j$ is weighted by the
inverse effective noise eigenvalue $(\alpha_k \sigma_{n_k}^2 \|\mathbf{f}_k\|_2^2 +
\sigma_{\mathrm{fc}}^2)^{-1}$. -/
theorem whitenedMrcCombiner_apply {K R : ℕ} {α σ_sq_s : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (kr : Fin K × Fin R) :
    whitenedMrcCombiner α σ_sq_s g_j f σ_fc_sq kr =
      (((α kr.1 * σ_sq_s kr.1 * ‖f kr.1‖ ^ 2 + σ_fc_sq)⁻¹ : ℝ) : ℂ) *
        vmaciChannelVec α g_j f kr := by
  set R_n := totalNoiseCov α σ_sq_s f σ_fc_sq
  have hRn : R_n.PosDef := totalNoiseCov_posDef hα hσ hfc f
  let c : Fin K → ℂ := fun k ↦ (((α k * σ_sq_s k * ‖f k‖ ^ 2 + σ_fc_sq)⁻¹ : ℝ) : ℂ)
  let u : EuclideanSpace ℂ (Fin K × Fin R) := vmaciChannelVec α (fun k ↦ c k * g_j k) f
  have hu_apply (p : Fin K × Fin R) : u p = c p.1 * vmaciChannelVec α g_j f p := by
    simp only [u, vmaciChannelVec_apply]; ring
  have hRnu : R_n.mulVec u.ofLp = (vmaciChannelVec α g_j f).ofLp := by
    ext p
    rw [totalNoiseCov_mulVec_vmaciChannelVec, hu_apply]
    have hpos : 0 < α p.1 * σ_sq_s p.1 * ‖f p.1‖ ^ 2 + σ_fc_sq := by
      have := hα p.1; have := hσ p.1; positivity
    have hmul :
        ((α p.1 * σ_sq_s p.1 * ‖f p.1‖ ^ 2 + σ_fc_sq : ℝ) : ℂ) * c p.1 = 1 := by
      dsimp only [c]; norm_cast; exact mul_inv_cancel₀ hpos.ne'
    calc
      ((α p.1 * σ_sq_s p.1 * ‖f p.1‖ ^ 2 + σ_fc_sq : ℝ) : ℂ) *
          (c p.1 * vmaciChannelVec α g_j f p)
        = (((α p.1 * σ_sq_s p.1 * ‖f p.1‖ ^ 2 + σ_fc_sq : ℝ) : ℂ) * c p.1) *
            vmaciChannelVec α g_j f p := by ring
      _ = vmaciChannelVec α g_j f p := by rw [hmul, one_mul]
  have heq : R_n⁻¹.mulVec (vmaciChannelVec α g_j f).ofLp = u.ofLp := by
    apply hRn.mulVec_injective
    rw [posDef_mulVec_inv_mulVec' hRn, hRnu]
  change (R_n⁻¹.mulVec (vmaciChannelVec α g_j f).ofLp) kr = _
  rw [heq]
  exact hu_apply kr

/-- Closed-form SNR of `whitenedMrcCombiner`:
$\mathrm{SNR}_j(\mathbf{v}_j^{(\mathrm{WMR})}) = \delta_j Q_j
\mathrm{Re}(\mathbf{w}_j^H \boldsymbol{\Sigma}_n^{-1} \mathbf{w}_j)$. -/
theorem objectSnr_whitenedMrcCombiner_eq {K R : ℕ}
    (δ_j Q_j : ℝ)
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) :
    objectSnr δ_j Q_j (vmaciChannelVec α g_j f) α σ_sq_s f σ_fc_sq
        (whitenedMrcCombiner α σ_sq_s g_j f σ_fc_sq) =
      δ_j * Q_j *
        (star (vmaciChannelVec α g_j f).ofLp ⬝ᵥ
          (totalNoiseCov α σ_sq_s f σ_fc_sq)⁻¹.mulVec (vmaciChannelVec α g_j f).ofLp).re := by
  set R_n := totalNoiseCov α σ_sq_s f σ_fc_sq
  have hRn : R_n.PosDef := totalNoiseCov_posDef hα hσ hfc f
  set w_j := vmaciChannelVec α g_j f
  set u := whitenedMrcCombiner α σ_sq_s g_j f σ_fc_sq
  set q : ℝ := (star w_j.ofLp ⬝ᵥ R_n⁻¹.mulVec w_j.ofLp).re
  have hq_nonneg : 0 ≤ q := posSemidef_re_dotProduct_mulVec_nonneg' hRn.inv.posSemidef w_j.ofLp
  have hRn_u : R_n.mulVec u.ofLp = w_j.ofLp := posDef_mulVec_inv_mulVec' hRn w_j.ofLp
  have h_inner_u : ⟪u, w_j⟫_ℂ = (q : ℂ) := by
    rw [← dotProduct_star_eq_inner']
    have hcomm := hRn.inv.isHermitian.star_dotProduct_mulVec_comm w_j.ofLp w_j.ofLp
    have hsymm : star u.ofLp ⬝ᵥ w_j.ofLp = star w_j.ofLp ⬝ᵥ R_n⁻¹.mulVec w_j.ofLp := by
      calc
        star u.ofLp ⬝ᵥ w_j.ofLp
          = star (star w_j.ofLp ⬝ᵥ u.ofLp) := by
            simp [dotProduct, star_sum, star_mul, mul_comm]
        _ = star w_j.ofLp ⬝ᵥ R_n⁻¹.mulVec w_j.ofLp := hcomm
    rw [hsymm]
    exact isHermitian_dotProduct_mulVec_eq_ofReal_re' hRn.inv.isHermitian w_j.ofLp
  have h_den_u : (star u.ofLp ⬝ᵥ R_n.mulVec u.ofLp).re = q := by
    rw [hRn_u, dotProduct_star_eq_inner', h_inner_u, Complex.ofReal_re]
  rw [objectSnr_def, ← re_dotProduct_star_totalNoiseCov_mulVec, desiredSignalVar_def]
  change δ_j * Q_j * ‖⟪u, w_j⟫_ℂ‖ ^ 2 / (star u.ofLp ⬝ᵥ R_n.mulVec u.ofLp).re = δ_j * Q_j * q
  rw [h_inner_u, h_den_u, Complex.norm_real, Real.norm_of_nonneg hq_nonneg, sq, mul_div_assoc]
  by_cases hq0 : q = 0
  · simp [hq0]
  · rw [mul_div_cancel_right₀ q hq0]

/-- Slot-sum formula for the whitened MRC SNR:
$\mathrm{SNR}_j(\mathbf{v}_j^{(\mathrm{WMR})}) = \delta_j Q_j \sum_{k=1}^K
\frac{\alpha_k |g_{j k}|^2 \|\mathbf{f}_k\|_2^2}{\alpha_k \sigma_{n_k}^2 \|\mathbf{f}_k\|_2^2 +
\sigma_{\mathrm{fc}}^2}$. -/
theorem objectSnr_whitenedMrcCombiner_eq_sum {K R : ℕ}
    (δ_j Q_j : ℝ)
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) :
    objectSnr δ_j Q_j (vmaciChannelVec α g_j f) α σ_sq_s f σ_fc_sq
        (whitenedMrcCombiner α σ_sq_s g_j f σ_fc_sq) =
      δ_j * Q_j *
        ∑ k : Fin K,
          α k * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 2 / (α k * σ_sq_s k * ‖f k‖ ^ 2 + σ_fc_sq) := by
  rw [objectSnr_whitenedMrcCombiner_eq δ_j Q_j hα hσ g_j f hfc]
  congr 1
  have hdot :
      star (vmaciChannelVec α g_j f).ofLp ⬝ᵥ
          (totalNoiseCov α σ_sq_s f σ_fc_sq)⁻¹.mulVec (vmaciChannelVec α g_j f).ofLp =
        ∑ k : Fin K,
          ((α k * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 2 / (α k * σ_sq_s k * ‖f k‖ ^ 2 + σ_fc_sq) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfk : (‖f k‖ : ℂ) ^ 2 = ∑ r : Fin R, star (f k r) * f k r := by
      rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
      push_cast
      refine Finset.sum_congr rfl fun r _ ↦ (star_mul_self_complex _).symm
    have hgk : (‖g_j k‖ : ℂ) ^ 2 = star (g_j k) * g_j k := (star_mul_self_complex _).symm
    have hsqrt : (Real.sqrt (α k) : ℂ) * (Real.sqrt (α k) : ℂ) = (α k : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt (hα k)
    have hstar_sqrt : star (Real.sqrt (α k) : ℂ) = (Real.sqrt (α k) : ℂ) :=
      Complex.conj_ofReal _
    have hcast :
        ((α k * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 2 / (α k * σ_sq_s k * ‖f k‖ ^ 2 + σ_fc_sq) : ℝ) : ℂ) =
          (((α k * σ_sq_s k * ‖f k‖ ^ 2 + σ_fc_sq)⁻¹ : ℝ) : ℂ) *
            ((Real.sqrt (α k) : ℂ) * (Real.sqrt (α k) : ℂ)) *
            (star (g_j k) * g_j k) * (‖f k‖ : ℂ) ^ 2 := by
      rw [div_eq_mul_inv]; push_cast; rw [hsqrt, ← hgk]; ring
    rw [hcast, hfk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change star (vmaciChannelVec α g_j f (k, r)) *
        whitenedMrcCombiner α σ_sq_s g_j f σ_fc_sq (k, r) = _
    rw [whitenedMrcCombiner_apply hα hσ g_j f hfc, vmaciChannelVec_apply, star_mul, star_mul,
      hstar_sqrt]
    ring
  rw [hdot, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by norm_cast

/-- **Global SNR Optimality of Whitened MRC under Colored Noise**: when $\delta_j, Q_j, \alpha_k,
\sigma_{n_k}^2 \ge 0$ and $\sigma_{\mathrm{fc}}^2 > 0$, `whitenedMrcCombiner` maximizes
`objectSnr` over every combining vector $\mathbf{v} \in \mathbb{C}^{K \times R}$. -/
theorem objectSnr_le_whitenedMrcCombiner {K R : ℕ}
    {δ_j Q_j : ℝ} (hδ : 0 ≤ δ_j) (hQ : 0 ≤ Q_j)
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq)
    (v : EuclideanSpace ℂ (Fin K × Fin R)) :
    objectSnr δ_j Q_j (vmaciChannelVec α g_j f) α σ_sq_s f σ_fc_sq v ≤
      objectSnr δ_j Q_j (vmaciChannelVec α g_j f) α σ_sq_s f σ_fc_sq
        (whitenedMrcCombiner α σ_sq_s g_j f σ_fc_sq) := by
  set R_n := totalNoiseCov α σ_sq_s f σ_fc_sq
  have hRn : R_n.PosDef := totalNoiseCov_posDef hα hσ hfc f
  set w_j := vmaciChannelVec α g_j f
  rw [objectSnr_whitenedMrcCombiner_eq δ_j Q_j hα hσ g_j f hfc]
  by_cases hv : v = 0
  · rw [hv, objectSnr_zero]
    have hq_nonneg : 0 ≤ (star w_j.ofLp ⬝ᵥ R_n⁻¹.mulVec w_j.ofLp).re :=
      posSemidef_re_dotProduct_mulVec_nonneg' hRn.inv.posSemidef w_j.ofLp
    positivity
  · rw [objectSnr_def, ← re_dotProduct_star_totalNoiseCov_mulVec, desiredSignalVar_def]
    have hv_lp : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 h)
    have hden_pos : 0 < (star v.ofLp ⬝ᵥ R_n.mulVec v.ofLp).re :=
      posDef_re_dotProduct_mulVec_pos' hRn hv_lp
    change δ_j * Q_j * ‖⟪v, w_j⟫_ℂ‖ ^ 2 / (star v.ofLp ⬝ᵥ R_n.mulVec v.ofLp).re ≤ _
    rw [div_le_iff₀ hden_pos]
    set u : (Fin K × Fin R) → ℂ := R_n⁻¹.mulVec w_j.ofLp
    have hRn_u : R_n.mulVec u = w_j.ofLp := posDef_mulVec_inv_mulVec' hRn w_j.ofLp
    have hu_quad : star u ⬝ᵥ w_j.ofLp = star w_j.ofLp ⬝ᵥ R_n⁻¹.mulVec w_j.ofLp := by
      have hcomm := hRn.inv.isHermitian.star_dotProduct_mulVec_comm w_j.ofLp w_j.ofLp
      calc
        star u ⬝ᵥ w_j.ofLp
          = star (star w_j.ofLp ⬝ᵥ u) := by
            simp [dotProduct, star_sum, star_mul, mul_comm]
        _ = star w_j.ofLp ⬝ᵥ R_n⁻¹.mulVec w_j.ofLp := hcomm
    have hcs_complex := hRn.star_dotProduct_mulVec_mul_le v.ofLp u
    dsimp only at hcs_complex
    rw [hRn_u, hu_quad, dotProduct_star_eq_inner'] at hcs_complex
    have h_lhs :
        star ⟪v, w_j⟫_ℂ * ⟪v, w_j⟫_ℂ = ((‖⟪v, w_j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_mul_self_complex, ← Complex.ofReal_pow]
    have h_rhs :
        (star v.ofLp ⬝ᵥ R_n.mulVec v.ofLp) * (star w_j.ofLp ⬝ᵥ R_n⁻¹.mulVec w_j.ofLp) =
          (((star v.ofLp ⬝ᵥ R_n.mulVec v.ofLp).re *
            (star w_j.ofLp ⬝ᵥ R_n⁻¹.mulVec w_j.ofLp).re : ℝ) : ℂ) := by
      conv_lhs =>
        rw [isHermitian_dotProduct_mulVec_eq_ofReal_re' hRn.isHermitian v.ofLp,
          isHermitian_dotProduct_mulVec_eq_ofReal_re' hRn.inv.isHermitian w_j.ofLp]
      exact (Complex.ofReal_mul _ _).symm
    rw [h_lhs, h_rhs, ← sub_nonneg, ← Complex.ofReal_sub, RCLike.nonneg_iff] at hcs_complex
    have hsub_nonneg :
        0 ≤ (star v.ofLp ⬝ᵥ R_n.mulVec v.ofLp).re *
          (star w_j.ofLp ⬝ᵥ R_n⁻¹.mulVec w_j.ofLp).re - ‖⟪v, w_j⟫_ℂ‖ ^ 2 :=
      hcs_complex.1
    have hcs_real :
        ‖⟪v, w_j⟫_ℂ‖ ^ 2 ≤
          (star v.ofLp ⬝ᵥ R_n.mulVec v.ofLp).re *
            (star w_j.ofLp ⬝ᵥ R_n⁻¹.mulVec w_j.ofLp).re := by
      linarith
    have hmul_cs := mul_le_mul_of_nonneg_left hcs_real (mul_nonneg hδ hQ)
    linarith

/-- **Colored-Noise Counterexample to Unwhitened MRC Eq. (19) (`\eqref{MRC0}`)**: for a genuine
$K = 2, R = 1$ system with $\delta_j = Q_j = 1$, $\alpha = (2, 2)$,
$\sigma_{n_k}^2 = \sigma_{\mathrm{fc}}^2 = 1/2$, $g_j = (1, 1)$, and heterogeneous sensor-to-FC
channels $f_0 = (2)$, $f_1 = (1)$ (all strictly positive), the unwhitened combiner
`mrcCombiner` achieves SNR $100/39$, strictly less than the $28/9$ achieved by
`whitenedMrcCombiner`. -/
theorem exists_heterogeneous_snr_gt_mrcCombiner :
    let δ_j : ℝ := 1
    let Q_j : ℝ := 1
    let α : Fin 2 → ℝ := ![2, 2]
    let σ_sq_s : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let σ_fc_sq : ℝ := 1 / 2
    let g_j : Fin 2 → ℂ := ![1, 1]
    let f : Fin 2 → EuclideanSpace ℂ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ ↦ (2 : ℂ)), WithLp.toLp 2 (fun _ ↦ (1 : ℂ))]
    objectSnr δ_j Q_j (vmaciChannelVec α g_j f) α σ_sq_s f σ_fc_sq (mrcCombiner α g_j f) <
      objectSnr δ_j Q_j (vmaciChannelVec α g_j f) α σ_sq_s f σ_fc_sq
        (whitenedMrcCombiner α σ_sq_s g_j f σ_fc_sq) := by
  intro δ_j Q_j α σ_sq_s σ_fc_sq g_j f
  have hα : ∀ k : Fin 2, 0 ≤ α k := fun k ↦ by fin_cases k <;> norm_num [α]
  have hσ : ∀ k : Fin 2, 0 ≤ σ_sq_s k := fun k ↦ by fin_cases k <;> norm_num [σ_sq_s]
  have hfc : 0 < σ_fc_sq := by norm_num [σ_fc_sq]
  have hf0 : ‖f 0‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [f]; norm_num
  have hf1 : ‖f 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [f]
  have hf0_4 : ‖f 0‖ ^ 4 = 16 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hf0]; norm_num
  have hf1_4 : ‖f 1‖ ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hf1]; norm_num
  have hmrc :
      objectSnr δ_j Q_j (vmaciChannelVec α g_j f) α σ_sq_s f σ_fc_sq (mrcCombiner α g_j f) =
        100 / 39 := by
    rw [objectSnr_def, desiredSignalVar_mrcCombiner_eq _ _ hα, sensorNoiseVar_mrcCombiner_eq hα,
      fcNoiseVar_mrcCombiner_eq _ hα, mrcDesiredPower_def, mrcSensorNoisePower_def,
      mrcFcNoisePower_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [δ_j, Q_j, α, σ_sq_s, σ_fc_sq, g_j, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_one, one_pow, hf0, hf1, hf0_4, hf1_4]
    norm_num
  have hwmrc :
      objectSnr δ_j Q_j (vmaciChannelVec α g_j f) α σ_sq_s f σ_fc_sq
          (whitenedMrcCombiner α σ_sq_s g_j f σ_fc_sq) = 28 / 9 := by
    rw [objectSnr_whitenedMrcCombiner_eq_sum δ_j Q_j hα hσ g_j f hfc, Fin.sum_univ_two]
    simp only [δ_j, Q_j, α, σ_sq_s, σ_fc_sq, g_j, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_one, one_pow, hf0, hf1]
    norm_num
  rw [hmrc, hwmrc]
  norm_num

end Papers.arxiv_2205_08263
