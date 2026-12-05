module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dmitry Mineev, Evgeny Bobrov, and Viktor
Kuznetsov, "On the Interference Cancellation by Reduced Channel Zero Forcing Class of Precodings
in Massive MIMO Systems", arXiv:2202.00340 (v1), https://arxiv.org/abs/2202.00340. Original
paper copyright (c) 2022 Dmitry Mineev, Evgeny Bobrov, and Viktor Kuznetsov, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2202_00340.HermitianSplitting
public import Papers.arxiv_2202_00340.RCZFPrecoding
public import Papers.arxiv_2202_00340.SystemModel

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Topology.Instances.Matrix

/-!
# MMSE-IRC and MIMO Generalized LSE Detection

Formalizes the MMSE-IRC receiver analysis (Theorem 2) and MIMO generalized LSE
$\lambda$-independence (Proposition 2) from Section 4 (`\label{sec:detection_options}`) of
*On the Interference Cancellation by Reduced Channel Zero Forcing Class of Precodings in Massive
MIMO Systems* (`arXiv:2202.00340v1`):

1. **Transmitting Matrix, Noise Covariances, and MMSE-IRC (`\label{theorem:mmse_irc}`, Theorem 2)**:
   defines the transmitting matrix $A_k = H_k W_k$, noiseless inter-user interference covariance
   $R_{0,k} = H_k (\sum_{j \neq k} W_j W_jᴴ) H_kᴴ$, total noise covariance
   $R_k(L_k) = R_{0,k} + L_k L_kᴴ$, noiseless total covariance $\Omega_k = A_k A_kᴴ + R_{0,k}$,
   and MMSE-IRC detector $G_k = A_kᴴ (A_k A_kᴴ + R_k)⁻¹$. Proves $\Omega_k B_kᴴ = A_k$, exact
   coincidence $G_k = B_k$ in the noiseless regime (matching the unique interference-canceling
   detector of Theorem 1), the noisy factorization
   $G_k(L_k) = B_k (I + L_k L_kᴴ \Omega_k⁻¹)⁻¹$, and asymptotic convergence $G_k(L_k) \to B_k$
   and $r_k(L_k) \to s_k$ as $L_k \to 0$.
2. **MIMO Generalized LSE $\lambda$-Independence (Proposition 2)**: identifies
   $\mathrm{Im}(R_{0,k})$ with the interference subspace $\sum_{j \neq k} \mathrm{Im}(H_k W_j)$,
   proves automatic invertibility of $\Omega_k$ under maximal RCZF precoding with
   $\mathrm{rk}(B_i) = \mathrm{rk}(W_i)$, deduces $\lambda$-independence of
   $A_kᴴ (A_k A_kᴴ + \lambda R_{0,k})⁻¹$ for $\lambda \neq 0$, and obtains unconditional
   `RCLike` versions of Theorem 2 under the Section 4 standing assumptions.
3. **Scalar-Noise MMSE Detector & Interference Obstruction (Section 5)**: defines the
   scalar-noise MMSE detector $Aᴴ (A Aᴴ + \sigma^2 I)⁻¹$, proves its high-SNR limit
   $(Aᴴ A)⁻¹ Aᴴ$ as $\sigma^2 \to 0^+$, and characterizes interference annihilation
   $((Aᴴ A)⁻¹ Aᴴ) R_0 = 0 \iff Aᴴ R_0 = 0$.

## Main declarations

- `Papers.arxiv_2202_00340.transmittingMatrix`, `Papers.arxiv_2202_00340.interferenceCov`,
  `Papers.arxiv_2202_00340.totalNoiseCov`, `Papers.arxiv_2202_00340.noiselessTotalCov`,
  `Papers.arxiv_2202_00340.mmseIrcDetector`: Section 4 covariance and MMSE-IRC definitions.
- `Papers.arxiv_2202_00340.card_le_sum_card_of_isUnit_noiselessTotalCov`,
  `Papers.arxiv_2202_00340.noiselessTotalCov_mul_conjTranspose_eq_transmittingMatrix`,
  `Papers.arxiv_2202_00340.mmseIrcDetector_noiseless_eq`,
  `Papers.arxiv_2202_00340.mmseIrcDetector_noiseless_eq_unique`,
  `Papers.arxiv_2202_00340.mmseIrcDetector_noisy_factorization`,
  `Papers.arxiv_2202_00340.tendsto_mmseIrcDetector_nhds_zero`,
  `Papers.arxiv_2202_00340.tendsto_mmseIrc_restored_signal_nhds_zero`:
  Theorem 2 (`\label{theorem:mmse_irc}`).
- `Papers.arxiv_2202_00340.range_interferenceCov_eq_interferenceSubspace`,
  `Papers.arxiv_2202_00340.compl_range_transmittingMatrix_interferenceCov`,
  `Papers.arxiv_2202_00340.isUnit_noiselessTotalCov_det`,
  `Papers.arxiv_2202_00340.generalizedLseDetector_noiseless_eq_of_isRCZFMatrix`,
  `Papers.arxiv_2202_00340.generalizedLseDetector_noiseless_eq_reducing_matrix`:
  Proposition 2 in the MIMO model.
- `Papers.arxiv_2202_00340.mmseIrcDetector_noiseless_eq_of_isRCZFMatrix`,
  `Papers.arxiv_2202_00340.mmseIrcDetector_noiseless_eq_unique_of_isRCZFMatrix`,
  `Papers.arxiv_2202_00340.tendsto_mmseIrcDetector_nhds_zero_of_isRCZFMatrix`,
  `Papers.arxiv_2202_00340.tendsto_mmseIrc_restored_signal_nhds_zero_of_isRCZFMatrix`:
  Theorem 2 corollaries with automatic $\Omega_k$ invertibility over `RCLike` fields.
- `Papers.arxiv_2202_00340.scalarMmseDetector`,
  `Papers.arxiv_2202_00340.tendsto_scalarMmseDetector_nhdsWithin_Ioi`,
  `Papers.arxiv_2202_00340.scalarMmse_limit_mul_interferenceCov_eq_zero_iff`:
  Section 5 scalar-noise MMSE detector and interference obstruction.

## Source correspondence

- `main.tex`, Section `\label{sec:detection_options}`:
  - Transmitting matrix $A_k = H_k W_k$ and noise covariance $R_k$ (lines 223–225):
    `Papers.arxiv_2202_00340.transmittingMatrix`, `Papers.arxiv_2202_00340.interferenceCov`,
    `Papers.arxiv_2202_00340.totalNoiseCov`, `Papers.arxiv_2202_00340.noiselessTotalCov`.
  - MMSE-IRC detector and Theorem 2 (`\label{theorem:mmse_irc}`, lines 227–238):
    `Papers.arxiv_2202_00340.mmseIrcDetector`,
    `Papers.arxiv_2202_00340.card_le_sum_card_of_isUnit_noiselessTotalCov`,
    `Papers.arxiv_2202_00340.noiselessTotalCov_mul_conjTranspose_eq_transmittingMatrix`,
    `Papers.arxiv_2202_00340.mmseIrcDetector_noiseless_eq`,
    `Papers.arxiv_2202_00340.mmseIrcDetector_noiseless_eq_unique`,
    `Papers.arxiv_2202_00340.mmseIrcDetector_noisy_factorization`,
    `Papers.arxiv_2202_00340.tendsto_mmseIrcDetector_nhds_zero`,
    `Papers.arxiv_2202_00340.tendsto_mmseIrc_restored_signal_nhds_zero`,
    `Papers.arxiv_2202_00340.mmseIrcDetector_noiseless_eq_of_isRCZFMatrix`,
    `Papers.arxiv_2202_00340.mmseIrcDetector_noiseless_eq_unique_of_isRCZFMatrix`,
    `Papers.arxiv_2202_00340.tendsto_mmseIrcDetector_nhds_zero_of_isRCZFMatrix`,
    `Papers.arxiv_2202_00340.tendsto_mmseIrc_restored_signal_nhds_zero_of_isRCZFMatrix`.
  - Proposition 2 (lines 255–263):
    `Papers.arxiv_2202_00340.range_interferenceCov_eq_interferenceSubspace`,
    `Papers.arxiv_2202_00340.compl_range_transmittingMatrix_interferenceCov`,
    `Papers.arxiv_2202_00340.isUnit_noiselessTotalCov_det`,
    `Papers.arxiv_2202_00340.generalizedLseDetector_noiseless_eq_of_isRCZFMatrix`,
    `Papers.arxiv_2202_00340.generalizedLseDetector_noiseless_eq_reducing_matrix`.
- `main.tex`, Section `\label{sec:experiments}`:
  - Scalar-noise MMSE detector comparison (lines 311–313):
    `Papers.arxiv_2202_00340.scalarMmseDetector`,
    `Papers.arxiv_2202_00340.tendsto_scalarMmseDetector_nhdsWithin_Ioi`,
    `Papers.arxiv_2202_00340.scalarMmse_limit_mul_interferenceCov_eq_zero_iff`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace Topology ComplexOrder

namespace Papers.arxiv_2202_00340

/-! ### 1. Transmitting Matrix, Covariance Matrices, and MMSE-IRC (Theorem 2) -/

section MMSEIRCDefs

variable {𝕜 ι T : Type*} {P Q : ι → Type*}

/-- Transmitting matrix $A_k = H_k W_k \in \mathbb{K}^{q_k \times p_k}$ for user `k`. -/
def transmittingMatrix [Semiring 𝕜] [Fintype T]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    Matrix (Q k) (P k) 𝕜 :=
  H k * W k

/-- Definitional characterization of `Papers.arxiv_2202_00340.transmittingMatrix`. -/
theorem transmittingMatrix_def [Semiring 𝕜] [Fintype T]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    transmittingMatrix H W k = H k * W k := rfl

/-- Entrywise evaluation of `Papers.arxiv_2202_00340.transmittingMatrix`. -/
@[simp, grind =]
theorem transmittingMatrix_apply [Semiring 𝕜] [Fintype T]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) (q : Q k) (p : P k) :
    transmittingMatrix H W k q p = (H k * W k) q p := rfl

/-- Noiseless inter-user interference covariance matrix
$R_{0,k} = H_k (\sum_{j \neq k} W_j W_jᴴ) H_kᴴ$ at receiver `k`. -/
def interferenceCov [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    Matrix (Q k) (Q k) 𝕜 :=
  H k * (∑ j ∈ Finset.univ.erase k, W j * (W j)ᴴ) * (H k)ᴴ

/-- Definitional characterization of `Papers.arxiv_2202_00340.interferenceCov`. -/
theorem interferenceCov_def [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    interferenceCov H W k = H k * (∑ j ∈ Finset.univ.erase k, W j * (W j)ᴴ) * (H k)ᴴ := rfl

/-- Distributivity expansion $R_{0,k} = \sum_{j \neq k} (H_k W_j)(H_k W_j)ᴴ$. -/
theorem interferenceCov_eq_sum [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    interferenceCov H W k = ∑ j ∈ Finset.univ.erase k, (H k * W j) * (H k * W j)ᴴ := by
  rw [interferenceCov_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma isHermitian_finset_sum {α n R : Type*} [AddCommMonoid R] [StarAddMonoid R]
    (s : Finset α) (f : α → Matrix n n R) (hf : ∀ a ∈ s, (f a).IsHermitian) :
    (∑ a ∈ s, f a).IsHermitian := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact Matrix.isHermitian_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The inter-user interference covariance matrix `interferenceCov H W k` is Hermitian. -/
theorem isHermitian_interferenceCov [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι]
    [Fintype T] [∀ k, Fintype (P k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    (interferenceCov H W k).IsHermitian := by
  rw [interferenceCov_eq_sum]
  exact isHermitian_finset_sum _ _ fun j _ ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Total noise covariance matrix $R_k(L_k) = R_{0,k} + L_k L_kᴴ$ at receiver `k`. -/
def totalNoiseCov [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)] [∀ k, Fintype (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι)
    (L_k : Matrix (Q k) (Q k) 𝕜) : Matrix (Q k) (Q k) 𝕜 :=
  interferenceCov H W k + L_k * L_kᴴ

/-- Definitional characterization of `Papers.arxiv_2202_00340.totalNoiseCov`. -/
theorem totalNoiseCov_def [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)] [∀ k, Fintype (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι)
    (L_k : Matrix (Q k) (Q k) 𝕜) :
    totalNoiseCov H W k L_k = interferenceCov H W k + L_k * L_kᴴ := rfl

/-- At `L_k = 0`, `totalNoiseCov H W k 0` reduces to `interferenceCov H W k`. -/
@[simp, grind =]
theorem totalNoiseCov_zero [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)] [∀ k, Fintype (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    totalNoiseCov H W k 0 = interferenceCov H W k := by
  simp [totalNoiseCov_def]

/-- The total noise covariance matrix `totalNoiseCov H W k L_k` is Hermitian. -/
theorem isHermitian_totalNoiseCov [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι]
    [Fintype T] [∀ k, Fintype (P k)] [∀ k, Fintype (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι)
    (L_k : Matrix (Q k) (Q k) 𝕜) :
    (totalNoiseCov H W k L_k).IsHermitian :=
  (isHermitian_interferenceCov H W k).add (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])

/-- Noiseless total received covariance matrix $\Omega_k = A_k A_kᴴ + R_{0,k}$. -/
def noiselessTotalCov [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    Matrix (Q k) (Q k) 𝕜 :=
  transmittingMatrix H W k * (transmittingMatrix H W k)ᴴ + interferenceCov H W k

/-- Definitional characterization of `Papers.arxiv_2202_00340.noiselessTotalCov`. -/
theorem noiselessTotalCov_def [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    noiselessTotalCov H W k =
      transmittingMatrix H W k * (transmittingMatrix H W k)ᴴ + interferenceCov H W k := rfl

/-- Total covariance identity $\Omega_k = H_k (\sum_j W_j W_jᴴ) H_kᴴ$. -/
theorem noiselessTotalCov_eq_sum [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    noiselessTotalCov H W k = H k * (∑ j : ι, W j * (W j)ᴴ) * (H k)ᴴ := by
  rw [noiselessTotalCov_def, transmittingMatrix_def, interferenceCov_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Matrix.mul_add, Matrix.add_mul]
  congr 1
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Block factorization $\Omega_k = (H_k W)(H_k W)ᴴ$ using `commonPrecodingMatrix W`. -/
theorem noiselessTotalCov_eq_commonPrecodingMatrix [CommRing 𝕜] [StarRing 𝕜] [Fintype ι]
    [DecidableEq ι] [Fintype T] [∀ k, Fintype (P k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    noiselessTotalCov H W k =
      (H k * commonPrecodingMatrix W) * (H k * commonPrecodingMatrix W)ᴴ := by
  have hW : commonPrecodingMatrix W * (commonPrecodingMatrix W)ᴴ = ∑ j : ι, W j * (W j)ᴴ := by
    ext t₁ t₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma,
      commonPrecodingMatrix_apply, Matrix.sum_apply]
  rw [noiselessTotalCov_eq_sum, ← hW, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The noiseless total covariance matrix `noiselessTotalCov H W k` is Hermitian. -/
theorem isHermitian_noiselessTotalCov [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι]
    [Fintype T] [∀ k, Fintype (P k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    (noiselessTotalCov H W k).IsHermitian := by
  rw [noiselessTotalCov_eq_commonPrecodingMatrix]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Total covariance identity in the noisy regime:
$A_k A_kᴴ + R_k(L_k) = \Omega_k + L_k L_kᴴ$. -/
theorem transmittingMatrix_mul_conjTranspose_add_totalNoiseCov
    [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)] [∀ k, Fintype (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι)
    (L_k : Matrix (Q k) (Q k) 𝕜) :
    transmittingMatrix H W k * (transmittingMatrix H W k)ᴴ + totalNoiseCov H W k L_k =
      noiselessTotalCov H W k + L_k * L_kᴴ := by
  rw [totalNoiseCov_def, noiselessTotalCov_def, add_assoc]

/-- MMSE-IRC detector $G_k = A_kᴴ (A_k A_kᴴ + R_k)⁻¹$. -/
noncomputable def mmseIrcDetector {𝕜 Q P : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] [Fintype P]
    (A : Matrix Q P 𝕜) (R : Matrix Q Q 𝕜) : Matrix P Q 𝕜 :=
  Aᴴ * (A * Aᴴ + R)⁻¹

/-- Definitional characterization of `Papers.arxiv_2202_00340.mmseIrcDetector`. -/
theorem mmseIrcDetector_def {𝕜 Q P : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] [Fintype P]
    (A : Matrix Q P 𝕜) (R : Matrix Q Q 𝕜) :
    mmseIrcDetector A R = Aᴴ * (A * Aᴴ + R)⁻¹ := rfl

/-- Entrywise evaluation of `Papers.arxiv_2202_00340.mmseIrcDetector`. -/
@[simp, grind =]
theorem mmseIrcDetector_apply {𝕜 Q P : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] [Fintype P]
    (A : Matrix Q P 𝕜) (R : Matrix Q Q 𝕜) (i : P) (j : Q) :
    mmseIrcDetector A R i j = (Aᴴ * (A * Aᴴ + R)⁻¹) i j := rfl

/-- The MMSE-IRC detector coincides with the generalized LSE detector at $\lambda = 1$. -/
theorem mmseIrcDetector_eq_generalizedLseDetector {𝕜 Q P : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] [Fintype P]
    (A : Matrix Q P 𝕜) (R : Matrix Q Q 𝕜) :
    mmseIrcDetector A R = generalizedLseDetector A R 1 := by
  rw [mmseIrcDetector_def, generalizedLseDetector_def, one_smul]

end MMSEIRCDefs

section PosSemidefCov

variable {𝕜 ι T : Type*} {P Q : ι → Type*}
variable [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]
variable [Fintype ι] [DecidableEq ι] [Fintype T] [∀ k, Fintype (P k)] [∀ k, Fintype (Q k)]

private lemma posSemidef_finset_sum {α n : Type*} (s : Finset α) (f : α → Matrix n n 𝕜)
    (hf : ∀ a ∈ s, (f a).PosSemidef) : (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

omit [∀ k, Fintype (Q k)] in
/-- `interferenceCov H W k` is positive semidefinite. -/
theorem posSemidef_interferenceCov [∀ k, Finite (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    (interferenceCov H W k).PosSemidef := by
  rw [interferenceCov_eq_sum]
  exact posSemidef_finset_sum _ _ fun j _ ↦ Matrix.posSemidef_self_mul_conjTranspose (H k * W j)

/-- `totalNoiseCov H W k L_k` is positive semidefinite. -/
theorem posSemidef_totalNoiseCov
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι)
    (L_k : Matrix (Q k) (Q k) 𝕜) :
    (totalNoiseCov H W k L_k).PosSemidef :=
  (posSemidef_interferenceCov H W k).add (Matrix.posSemidef_self_mul_conjTranspose L_k)

/-- When `L_k` has unit determinant, `totalNoiseCov H W k L_k` is positive definite. -/
theorem posDef_totalNoiseCov_of_isUnit [∀ k, DecidableEq (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι)
    {L_k : Matrix (Q k) (Q k) 𝕜} (hL : IsUnit L_k.det) :
    (totalNoiseCov H W k L_k).PosDef := by
  have hLU : IsUnit L_k := (Matrix.isUnit_iff_isUnit_det L_k).mpr hL
  have hLpos : (L_k * L_kᴴ).PosDef :=
    Matrix.PosDef.mul_conjTranspose_self L_k (Matrix.vecMul_injective_of_isUnit hLU)
  exact hLpos.posSemidef_add (posSemidef_interferenceCov H W k)

omit [∀ k, Fintype (Q k)] in
/-- `noiselessTotalCov H W k` is positive semidefinite. -/
theorem posSemidef_noiselessTotalCov [∀ k, Finite (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    (noiselessTotalCov H W k).PosSemidef := by
  rw [noiselessTotalCov_eq_commonPrecodingMatrix]
  exact Matrix.posSemidef_self_mul_conjTranspose _

end PosSemidefCov

section Theorem2

variable {𝕜 ι T : Type*} {P Q : ι → Type*}

/-- Dimension remark in the proof of Theorem 2 (`main.tex` line 232): for `noiselessTotalCov H W k`
to be invertible, the total number of layers across all users must be at least `q_k`. -/
theorem card_le_sum_card_of_isUnit_noiselessTotalCov [Field 𝕜] [StarRing 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype T] [∀ k, Fintype (P k)] [∀ k, Fintype (Q k)]
    [∀ k, DecidableEq (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι)
    (hΩ : IsUnit (noiselessTotalCov H W k).det) :
    Fintype.card (Q k) ≤ ∑ j : ι, Fintype.card (P j) := by
  have hrank : (noiselessTotalCov H W k).rank = Fintype.card (Q k) :=
    Matrix.rank_of_isUnit (noiselessTotalCov H W k)
      ((Matrix.isUnit_iff_isUnit_det (noiselessTotalCov H W k)).mpr hΩ)
  rw [noiselessTotalCov_eq_commonPrecodingMatrix] at hrank
  calc Fintype.card (Q k)
      = ((H k * commonPrecodingMatrix W) * (H k * commonPrecodingMatrix W)ᴴ).rank := hrank.symm
    _ ≤ (H k * commonPrecodingMatrix W).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Σ j : ι, P j) := (H k * commonPrecodingMatrix W).rank_le_card_width
    _ = ∑ j : ι, Fintype.card (P j) := Fintype.card_sigma

/-- Core algebraic identity of Theorem 2 (`main.tex` line 235): under `V_k W_k = 1` and
`V_k W_j = 0` (`j ≠ k`), $\Omega_k B_kᴴ = A_k$. -/
theorem noiselessTotalCov_mul_conjTranspose_eq_transmittingMatrix
    [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)] [∀ k, DecidableEq (P k)] [∀ k, Fintype (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    {k : ι} (hself : reducedChannelMatrix H B k * W k = 1)
    (hne : ∀ j, j ≠ k → reducedChannelMatrix H B k * W j = 0) :
    noiselessTotalCov H W k * (B k)ᴴ = transmittingMatrix H W k := by
  have hWk : W k * (W k)ᴴ * (reducedChannelMatrix H B k)ᴴ = W k := by
    have h1 := congrArg Matrix.conjTranspose hself
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at h1
    calc W k * (W k)ᴴ * (reducedChannelMatrix H B k)ᴴ
        = W k * ((W k)ᴴ * (reducedChannelMatrix H B k)ᴴ) := Matrix.mul_assoc _ _ _
      _ = W k * (1 : Matrix (P k) (P k) 𝕜) := by rw [h1]
      _ = W k := Matrix.mul_one (W k)
  have hWj : ∀ j, j ≠ k → W j * (W j)ᴴ * (reducedChannelMatrix H B k)ᴴ = 0 := by
    intro j hjk
    have h1 := congrArg Matrix.conjTranspose (hne j hjk)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at h1
    calc W j * (W j)ᴴ * (reducedChannelMatrix H B k)ᴴ
        = W j * ((W j)ᴴ * (reducedChannelMatrix H B k)ᴴ) := Matrix.mul_assoc _ _ _
      _ = W j * (0 : Matrix (P j) (P k) 𝕜) := by rw [h1]
      _ = 0 := Matrix.mul_zero (W j)
  have hVdag : (H k)ᴴ * (B k)ᴴ = (reducedChannelMatrix H B k)ᴴ := by
    rw [reducedChannelMatrix_def, Matrix.conjTranspose_mul]
  calc noiselessTotalCov H W k * (B k)ᴴ
      = (H k * (∑ j : ι, W j * (W j)ᴴ) * (H k)ᴴ) * (B k)ᴴ := by
          rw [noiselessTotalCov_eq_sum]
    _ = H k * (∑ j : ι, W j * (W j)ᴴ) * ((H k)ᴴ * (B k)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = H k * (∑ j : ι, W j * (W j)ᴴ * (reducedChannelMatrix H B k)ᴴ) := by
          rw [hVdag, Matrix.mul_assoc, Matrix.sum_mul]
    _ = H k * (W k * (W k)ᴴ * (reducedChannelMatrix H B k)ᴴ +
          ∑ j ∈ Finset.univ.erase k, W j * (W j)ᴴ * (reducedChannelMatrix H B k)ᴴ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    _ = H k * (W k + 0) := by
          rw [hWk, Finset.sum_eq_zero fun j hj ↦ hWj j (Finset.ne_of_mem_erase hj)]
    _ = transmittingMatrix H W k := by
          rw [add_zero, transmittingMatrix_def]

/-- **Theorem 2 (`\label{theorem:mmse_irc}`, Part 1 — noiseless coincidence)**:
in the noiseless MIMO system with RCZF precoding (`V_k W_k = 1`, `V_k W_j = 0` for `j ≠ k`) and
invertible total covariance $\Omega_k$, the MMSE-IRC detector coincides with `B k`. -/
theorem mmseIrcDetector_noiseless_eq
    [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)] [∀ k, DecidableEq (P k)] [∀ k, Fintype (Q k)] [∀ k, DecidableEq (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    {k : ι} (hself : reducedChannelMatrix H B k * W k = 1)
    (hne : ∀ j, j ≠ k → reducedChannelMatrix H B k * W j = 0)
    (hΩ : IsUnit (noiselessTotalCov H W k).det) :
    mmseIrcDetector (transmittingMatrix H W k) (interferenceCov H W k) = B k := by
  have hA : (transmittingMatrix H W k)ᴴ = B k * noiselessTotalCov H W k := by
    rw [← noiselessTotalCov_mul_conjTranspose_eq_transmittingMatrix hself hne,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (isHermitian_noiselessTotalCov H W k).eq]
  rw [mmseIrcDetector_def, ← noiselessTotalCov_def]
  calc (transmittingMatrix H W k)ᴴ * (noiselessTotalCov H W k)⁻¹
      = (B k * noiselessTotalCov H W k) * (noiselessTotalCov H W k)⁻¹ := by rw [hA]
    _ = B k * (noiselessTotalCov H W k * (noiselessTotalCov H W k)⁻¹) := Matrix.mul_assoc _ _ _
    _ = B k := by rw [Matrix.mul_nonsing_inv _ hΩ, Matrix.mul_one]

/-- **Theorem 2 (`\label{theorem:mmse_irc}`, Part 1 — unique interference-canceling detector)**:
under maximal RCZF precoding with `rk B_i = rk W_i` and `V_i W_i = 1`, the noiseless MMSE-IRC
detector coincides with the unique interference-canceling detector of Theorem 1. -/
theorem mmseIrcDetector_noiseless_eq_unique
    [Field 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)] [∀ k, DecidableEq (P k)] [∀ k, Fintype (Q k)] [∀ k, DecidableEq (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ i, (B i).rank = (W i).rank)
    (hself : ∀ i, reducedChannelMatrix H B i * W i = 1)
    {k : ι} (hΩ : IsUnit (noiselessTotalCov H W k).det)
    {G : ∀ i, Matrix (P i) (Q i) 𝕜} (hG : CancelsInterferenceMatrix H W G) :
    mmseIrcDetector (transmittingMatrix H W k) (interferenceCov H W k) = G k := by
  have hB_cancels : CancelsInterferenceMatrix H W B := by
    intro i
    refine ⟨?_, fun j hji ↦ ?_⟩
    · rw [← reducedChannelMatrix_def]
      exact hself i
    · rw [← reducedChannelMatrix_def]
      exact hRCZF.1 i j hji
  have hBG : B = G := cancelsInterferenceMatrix_eq_of_rank_eq hRCZF hmax hrank hB_cancels hG
  rw [mmseIrcDetector_noiseless_eq (hself k) (fun j hjk ↦ hRCZF.1 k j hjk) hΩ, hBG]

/-- Noisy MMSE-IRC factorization (`main.tex` line 237):
$G_k(L_k) = B_k \Omega_k (\Omega_k + L_k L_kᴴ)⁻¹ = B_k (I + L_k L_kᴴ \Omega_k⁻¹)⁻¹$. -/
theorem mmseIrcDetector_noisy_factorization
    [CommRing 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)] [∀ k, DecidableEq (P k)] [∀ k, Fintype (Q k)] [∀ k, DecidableEq (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    {k : ι} (hself : reducedChannelMatrix H B k * W k = 1)
    (hne : ∀ j, j ≠ k → reducedChannelMatrix H B k * W j = 0)
    (hΩ : IsUnit (noiselessTotalCov H W k).det)
    (L_k : Matrix (Q k) (Q k) 𝕜) :
    mmseIrcDetector (transmittingMatrix H W k) (totalNoiseCov H W k L_k) =
      B k * (1 + L_k * L_kᴴ * (noiselessTotalCov H W k)⁻¹)⁻¹ := by
  have hA : (transmittingMatrix H W k)ᴴ = B k * noiselessTotalCov H W k := by
    rw [← noiselessTotalCov_mul_conjTranspose_eq_transmittingMatrix hself hne,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (isHermitian_noiselessTotalCov H W k).eq]
  have hfac : noiselessTotalCov H W k + L_k * L_kᴴ =
      (1 + L_k * L_kᴴ * (noiselessTotalCov H W k)⁻¹) * noiselessTotalCov H W k := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hΩ, Matrix.mul_one]
  by_cases hsum : IsUnit (noiselessTotalCov H W k + L_k * L_kᴴ).det
  · have hleft : IsUnit (1 + L_k * L_kᴴ * (noiselessTotalCov H W k)⁻¹).det := by
      rw [hfac, Matrix.det_mul, IsUnit.mul_iff] at hsum
      exact hsum.1
    have hinv : (noiselessTotalCov H W k + L_k * L_kᴴ)⁻¹ =
        (noiselessTotalCov H W k)⁻¹ * (1 + L_k * L_kᴴ * (noiselessTotalCov H W k)⁻¹)⁻¹ := by
      apply Matrix.inv_eq_right_inv
      calc (noiselessTotalCov H W k + L_k * L_kᴴ) *
            ((noiselessTotalCov H W k)⁻¹ * (1 + L_k * L_kᴴ * (noiselessTotalCov H W k)⁻¹)⁻¹)
          = ((1 + L_k * L_kᴴ * (noiselessTotalCov H W k)⁻¹) * noiselessTotalCov H W k) *
              ((noiselessTotalCov H W k)⁻¹ * (1 + L_k * L_kᴴ * (noiselessTotalCov H W k)⁻¹)⁻¹) := by
              rw [hfac]
        _ = (1 + L_k * L_kᴴ * (noiselessTotalCov H W k)⁻¹) *
              (noiselessTotalCov H W k * (noiselessTotalCov H W k)⁻¹) *
              (1 + L_k * L_kᴴ * (noiselessTotalCov H W k)⁻¹)⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = (1 + L_k * L_kᴴ * (noiselessTotalCov H W k)⁻¹) *
              (1 + L_k * L_kᴴ * (noiselessTotalCov H W k)⁻¹)⁻¹ := by
              rw [Matrix.mul_nonsing_inv _ hΩ, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv _ hleft
    rw [mmseIrcDetector_def, transmittingMatrix_mul_conjTranspose_add_totalNoiseCov,
      hA, hinv]
    calc (B k * noiselessTotalCov H W k) *
          ((noiselessTotalCov H W k)⁻¹ * (1 + L_k * L_kᴴ * (noiselessTotalCov H W k)⁻¹)⁻¹)
        = B k * (noiselessTotalCov H W k * (noiselessTotalCov H W k)⁻¹) *
            (1 + L_k * L_kᴴ * (noiselessTotalCov H W k)⁻¹)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = B k * (1 + L_k * L_kᴴ * (noiselessTotalCov H W k)⁻¹)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hΩ, Matrix.mul_one]
  · have hleft : ¬ IsUnit (1 + L_k * L_kᴴ * (noiselessTotalCov H W k)⁻¹).det := by
      intro hleft
      apply hsum
      rw [hfac, Matrix.det_mul]
      exact hleft.mul hΩ
    rw [mmseIrcDetector_def, transmittingMatrix_mul_conjTranspose_add_totalNoiseCov,
      Matrix.nonsing_inv_apply_not_isUnit _ hsum, Matrix.nonsing_inv_apply_not_isUnit _ hleft,
      Matrix.mul_zero, Matrix.mul_zero]

/-- **Theorem 2 (`\label{theorem:mmse_irc}`, Part 2 — detector limit)**:
in the noisy MIMO system with RCZF precoding, as `L_k → 0`, the MMSE-IRC detector converges to
`B k` (the unique interference-canceling detector). -/
theorem tendsto_mmseIrcDetector_nhds_zero
    [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)] [∀ k, DecidableEq (P k)] [∀ k, Fintype (Q k)] [∀ k, DecidableEq (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    {k : ι} (hself : reducedChannelMatrix H B k * W k = 1)
    (hne : ∀ j, j ≠ k → reducedChannelMatrix H B k * W j = 0)
    (hΩ : IsUnit (noiselessTotalCov H W k).det) :
    Filter.Tendsto
      (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
        mmseIrcDetector (transmittingMatrix H W k) (totalNoiseCov H W k L_k))
      (nhds 0) (nhds (B k)) := by
  have hcont_Ldag : Continuous fun L_k : Matrix (Q k) (Q k) 𝕜 ↦ L_kᴴ := by
    refine continuous_matrix fun i j ↦ ?_
    exact continuous_star.comp (continuous_id.matrix_elem j i)
  have hcont_fam : Continuous fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
      noiselessTotalCov H W k + L_k * L_kᴴ :=
    continuous_const.add (continuous_id.matrix_mul hcont_Ldag)
  have hdet0 : (noiselessTotalCov H W k +
      (0 : Matrix (Q k) (Q k) 𝕜) * (0 : Matrix (Q k) (Q k) 𝕜)ᴴ).det ≠ 0 := by
    simpa using hΩ.ne_zero
  have hcont_inv : ContinuousAt
      (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦ (noiselessTotalCov H W k + L_k * L_kᴴ)⁻¹) 0 :=
    ContinuousAt.matrix_inv hcont_fam.continuousAt hdet0
  have hcont_det : ContinuousAt
      (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
        mmseIrcDetector (transmittingMatrix H W k) (totalNoiseCov H W k L_k)) 0 := by
    have hrew : (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
        mmseIrcDetector (transmittingMatrix H W k) (totalNoiseCov H W k L_k)) =
        fun L_k ↦ (transmittingMatrix H W k)ᴴ * (noiselessTotalCov H W k + L_k * L_kᴴ)⁻¹ := by
      ext L_k
      rw [mmseIrcDetector_def, transmittingMatrix_mul_conjTranspose_add_totalNoiseCov]
    rw [hrew]
    exact (continuous_const.matrix_mul continuous_id).continuousAt.comp hcont_inv
  have h0 := hcont_det.tendsto
  have hzero : totalNoiseCov H W k (0 : Matrix (Q k) (Q k) 𝕜) = interferenceCov H W k :=
    totalNoiseCov_zero H W k
  simpa only [hzero, mmseIrcDetector_noiseless_eq hself hne hΩ] using h0

/-- **Theorem 2 (`\label{theorem:mmse_irc}`, Part 2 — restored signal limit)**:
in the noisy MIMO system $r_k = G_k(L_k)(H_k W s + L_k n'_k)$ with RCZF precoding, as `L_k → 0`,
the restored signal converges to the sent symbol vector `s k`. -/
theorem tendsto_mmseIrc_restored_signal_nhds_zero
    [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
    [∀ k, Fintype (P k)] [∀ k, DecidableEq (P k)] [∀ k, Fintype (Q k)] [∀ k, DecidableEq (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    {k : ι} (hself : reducedChannelMatrix H B k * W k = 1)
    (hne : ∀ j, j ≠ k → reducedChannelMatrix H B k * W j = 0)
    (hΩ : IsUnit (noiselessTotalCov H W k).det)
    (s : ∀ j, P j → 𝕜) (n' : Q k → 𝕜) :
    Filter.Tendsto
      (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
        mmseIrcDetector (transmittingMatrix H W k) (totalNoiseCov H W k L_k) *ᵥ
          ((H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s + L_k *ᵥ n'))
      (nhds 0) (nhds (s k)) := by
  have hG := tendsto_mmseIrcDetector_nhds_zero hself hne hΩ
  have hy : Filter.Tendsto
      (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
        (H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s + L_k *ᵥ n')
      (nhds 0) (nhds ((H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s)) := by
    have hcont : Continuous fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
        (H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s + L_k *ᵥ n' :=
      continuous_const.add (continuous_id.matrix_mulVec continuous_const)
    simpa using hcont.tendsto 0
  have hcont_mul : Continuous fun p : Matrix (P k) (Q k) 𝕜 × (Q k → 𝕜) ↦ p.1 *ᵥ p.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  have hprod :=
    (hcont_mul.tendsto (B k, (H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s)).comp
      (hG.prodMk_nhds hy)
  have hrec : B k *ᵥ ((H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s) = s k := by
    rw [mul_commonPrecodingMatrix_mulVec, Matrix.mulVec_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hself' : B k *ᵥ ((H k * W k) *ᵥ s k) = s k := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← reducedChannelMatrix_def, hself,
        Matrix.one_mulVec]
    have hother : ∑ j ∈ Finset.univ.erase k, B k *ᵥ ((H k * W j) *ᵥ s j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← reducedChannelMatrix_def,
        hne j (Finset.ne_of_mem_erase hj), Matrix.zero_mulVec]
    rw [hself', hother, add_zero]
  simpa only [Function.comp_def, hrec] using hprod

end Theorem2

/-! ### 2. MIMO Generalized LSE $\lambda$-Independence (Proposition 2) -/

section Proposition2

variable {𝕜 ι T : Type*} {P Q : ι → Type*}
variable [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
variable [∀ k, Fintype (P k)] [∀ k, Fintype (Q k)]

/-- Range identity $\mathrm{Im}(R_{0,k}) = \sum_{j \neq k} \mathrm{Im}(H_k W_j)$ identifying the
image of the noiseless interference covariance matrix with the interference subspace. -/
theorem range_interferenceCov_eq_interferenceSubspace
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    LinearMap.range (interferenceCov H W k).mulVecLin =
      interferenceSubspace (fun j ↦ (H j).mulVecLin) (fun j ↦ (W j).mulVecLin) k := by
  classical
  let eQ : EuclideanSpace 𝕜 (Q k) ≃ₗ[𝕜] (Q k → 𝕜) := WithLp.linearEquiv 2 𝕜 (Q k → 𝕜)
  let φ := Submodule.orderIsoMapComap eQ.symm
  suffices hEuc : LinearMap.range (interferenceCov H W k).toEuclideanLin =
      φ (interferenceSubspace (fun j ↦ (H j).mulVecLin) (fun j ↦ (W j).mulVecLin) k) by
    have hmap : LinearMap.range (interferenceCov H W k).toEuclideanLin =
        φ (LinearMap.range (interferenceCov H W k).mulVecLin) := by
      ext x
      simp only [φ, Submodule.orderIsoMapComap_apply, Submodule.mem_map_equiv,
        LinearEquiv.symm_symm, LinearMap.mem_range]
      refine ⟨fun ⟨v, hv⟩ ↦ ⟨eQ v, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨eQ.symm w, ?_⟩⟩
      · simpa [eQ] using congrArg eQ hv
      · simpa [eQ] using congrArg eQ.symm hw
    rw [hmap, φ.injective.eq_iff] at hEuc
    exact hEuc
  have hφ_int : φ (interferenceSubspace (fun j ↦ (H j).mulVecLin) (fun j ↦ (W j).mulVecLin) k) =
      ⨆ (j : ι) (_ : j ≠ k), LinearMap.range (H k * W j).toEuclideanLin := by
    simp only [interferenceSubspace_def, map_iSup]
    refine iSup_congr fun j ↦ iSup_congr fun _ ↦ ?_
    ext x
    simp only [φ, Submodule.orderIsoMapComap_apply, Submodule.mem_map_equiv,
      LinearEquiv.symm_symm, LinearMap.mem_range, LinearMap.comp_apply]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨(WithLp.linearEquiv 2 𝕜 (P j → 𝕜)).symm v, ?_⟩,
      fun ⟨v, hv⟩ ↦ ⟨WithLp.linearEquiv 2 𝕜 (P j → 𝕜) v, ?_⟩⟩
    · ext q
      have hq := congrArg (fun f : Q k → 𝕜 ↦ f q) hv
      simpa [eQ, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hq
    · ext q
      have hq := congrArg (fun u : EuclideanSpace 𝕜 (Q k) ↦ u.ofLp q) hv
      simpa [eQ, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hq
  rw [hφ_int]
  set I_sub : Submodule 𝕜 (EuclideanSpace 𝕜 (Q k)) :=
    ⨆ (j : ι) (_ : j ≠ k), LinearMap.range (H k * W j).toEuclideanLin
  have hle : LinearMap.range (interferenceCov H W k).toEuclideanLin ≤ I_sub := by
    rintro _ ⟨x, rfl⟩
    rw [interferenceCov_eq_sum]
    have hsum : (∑ j ∈ Finset.univ.erase k, (H k * W j) * (H k * W j)ᴴ).toEuclideanLin x =
        ∑ j ∈ Finset.univ.erase k,
          (H k * W j).toEuclideanLin ((H k * W j)ᴴ.toEuclideanLin x) := by
      ext q
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hsum]
    refine Submodule.sum_mem I_sub fun j hj ↦ ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    exact Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem hjk (LinearMap.mem_range_self _ _))
  have hge : I_sub ≤ LinearMap.range (interferenceCov H W k).toEuclideanLin := by
    have hsym : LinearMap.IsSymmetric (interferenceCov H W k).toEuclideanLin :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_interferenceCov H W k)
    refine le_trans (fun u hu y hy ↦ ?_)
      (Submodule.orthogonal_orthogonal
        (LinearMap.range (interferenceCov H W k).toEuclideanLin)).le
    rw [hsym.orthogonal_range, LinearMap.mem_ker] at hy
    have hinner0 : ⟪y, (interferenceCov H W k).toEuclideanLin y⟫_𝕜 = 0 := by
      rw [hy, inner_zero_right]
    rw [interferenceCov_eq_sum] at hinner0
    have hsum_inner :
        ∑ j ∈ Finset.univ.erase k, ‖(H k * W j)ᴴ.toEuclideanLin y‖ ^ 2 = 0 := by
      have hre := congrArg RCLike.re hinner0
      rw [map_zero] at hre
      have hexp : RCLike.re ⟪y, (∑ j ∈ Finset.univ.erase k,
          (H k * W j) * (H k * W j)ᴴ).toEuclideanLin y⟫_𝕜 =
          ∑ j ∈ Finset.univ.erase k, ‖(H k * W j)ᴴ.toEuclideanLin y‖ ^ 2 := by
        have hlin : (∑ j ∈ Finset.univ.erase k,
            (H k * W j) * (H k * W j)ᴴ).toEuclideanLin y =
            ∑ j ∈ Finset.univ.erase k,
              (H k * W j).toEuclideanLin ((H k * W j)ᴴ.toEuclideanLin y) := by
          ext q
          simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [hlin, inner_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.adjoint_inner_left,
          inner_self_eq_norm_sq (𝕜 := 𝕜)]
      rwa [hexp] at hre
    have hzero_term : ∀ j, j ≠ k → (H k * W j)ᴴ.toEuclideanLin y = 0 := by
      intro j hjk
      have hjmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
      have hle_j : ‖(H k * W j)ᴴ.toEuclideanLin y‖ ^ 2 ≤
          ∑ i ∈ Finset.univ.erase k, ‖(H k * W i)ᴴ.toEuclideanLin y‖ ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ ‖(H k * W i)ᴴ.toEuclideanLin y‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) hjmem
      rw [hsum_inner] at hle_j
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle_j (sq_nonneg _)))
    have horth : I_sub ≤ (𝕜 ∙ y)ᗮ := by
      rw [iSup_le_iff]
      intro j
      rw [iSup_le_iff]
      intro hjk
      rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hzero_term j hjk, inner_zero_right]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (horth hu)
  exact le_antisymm hle hge

/-- Under maximal RCZF precoding with `rk B_i = rk W_i`, the signal subspace
`Im((H_k W_k).mulVecLin)` and interference covariance range `Im(R_{0,k}.mulVecLin)` are
disjoint and span `Q_k → 𝕜`. -/
theorem compl_range_transmittingMatrix_interferenceCov
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ i, (B i).rank = (W i).rank) (k : ι) :
    Disjoint (LinearMap.range (transmittingMatrix H W k).mulVecLin)
      (LinearMap.range (interferenceCov H W k).mulVecLin) ∧
    LinearMap.range (transmittingMatrix H W k).mulVecLin ⊔
      LinearMap.range (interferenceCov H W k).mulVecLin = ⊤ := by
  have hB_lin := (isRCZFMatrixWith_iff_toLin' H W B).mp hRCZF
  have hmax_lin := (isMaximalReducedChannelMatrix_iff_toLin' H W B).mp hmax
  have hrank_lin : ∀ i, Module.finrank 𝕜 (LinearMap.range (B i).mulVecLin) =
      Module.finrank 𝕜 (LinearMap.range (W i).mulVecLin) := hrank
  have hcompl := isCompl_range_interferenceSubspace hB_lin hmax_lin hrank_lin k
  have hA_eq : LinearMap.range (transmittingMatrix H W k).mulVecLin =
      LinearMap.range ((H k).mulVecLin ∘ₗ (W k).mulVecLin) := by
    rw [transmittingMatrix_def, Matrix.mulVecLin_mul]
  rw [hA_eq, range_interferenceCov_eq_interferenceSubspace H W k]
  exact ⟨hcompl.disjoint, hcompl.sup_eq_top⟩

/-- Automatic invertibility of the noiseless total covariance $\Omega_k = A_k A_kᴴ + R_{0,k}$
under maximal RCZF precoding with `rk B_i = rk W_i`. -/
theorem isUnit_noiselessTotalCov_det [∀ k, DecidableEq (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ i, (B i).rank = (W i).rank) (k : ι) :
    IsUnit (noiselessTotalCov H W k).det := by
  classical
  obtain ⟨hdisj, hsup⟩ := compl_range_transmittingMatrix_interferenceCov hRCZF hmax hrank k
  have hAA : (transmittingMatrix H W k * (transmittingMatrix H W k)ᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hrange : LinearMap.range (transmittingMatrix H W k * (transmittingMatrix H W k)ᴴ).mulVecLin =
      LinearMap.range (transmittingMatrix H W k).mulVecLin := by
    apply le_antisymm
    · rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rintro _ ⟨x, rfl⟩
      have hx' : (transmittingMatrix H W k).toEuclideanLin (WithLp.toLp 2 x) ∈
          LinearMap.range (transmittingMatrix H W k).toEuclideanLin :=
        LinearMap.mem_range_self _ _
      rw [← LinearMap.range_self_comp_adjoint (transmittingMatrix H W k).toEuclideanLin,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hx'
      obtain ⟨z, hz⟩ := hx'
      rw [LinearMap.comp_apply] at hz
      refine ⟨z.ofLp, ?_⟩
      ext q
      have hzq := congrArg (fun v : EuclideanSpace 𝕜 (Q k) ↦ v.ofLp q) hz
      simpa only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mulVecLin_apply] using hzq
  have h1 := hermitianMatrix_add_smul_isUnit hAA (isHermitian_interferenceCov H W k)
    (hrange.symm ▸ hdisj) (hrange.symm ▸ hsup) (one_ne_zero : (1 : 𝕜) ≠ 0)
  simpa only [one_smul, ← noiselessTotalCov_def] using h1

/-- **Proposition 2 (MIMO generalized LSE $\lambda$-independence)**:
in the noiseless MIMO system with maximal RCZF precoding (`rk B_i = rk W_i`), the generalized LSE
detector $A_kᴴ (A_k A_kᴴ + \lambda R_{0,k})⁻¹$ does not depend on $\lambda \neq 0$. -/
theorem generalizedLseDetector_noiseless_eq_of_isRCZFMatrix [∀ k, DecidableEq (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ i, (B i).rank = (W i).rank) (k : ι)
    {lam₁ lam₂ : 𝕜} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) :
    generalizedLseDetector (transmittingMatrix H W k) (interferenceCov H W k) lam₁ =
      generalizedLseDetector (transmittingMatrix H W k) (interferenceCov H W k) lam₂ := by
  obtain ⟨hdisj, hsup⟩ := compl_range_transmittingMatrix_interferenceCov hRCZF hmax hrank k
  exact generalizedLseDetector_eq_of_isHermitian_of_compl_range
    (transmittingMatrix H W k) (isHermitian_interferenceCov H W k) hdisj hsup hlam₁ hlam₂

/-- **Proposition 2 + Theorem 2 corollary**: under maximal RCZF precoding with
`rk B_i = rk W_i` and `V_k W_k = 1`, `generalizedLseDetector A_k R_{0,k} lam = B k` for all
`lam ≠ 0`. -/
theorem generalizedLseDetector_noiseless_eq_reducing_matrix
    [∀ k, DecidableEq (P k)] [∀ k, DecidableEq (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ i, (B i).rank = (W i).rank)
    {k : ι} (hself : reducedChannelMatrix H B k * W k = 1)
    {lam : 𝕜} (hlam : lam ≠ 0) :
    generalizedLseDetector (transmittingMatrix H W k) (interferenceCov H W k) lam = B k := by
  rw [generalizedLseDetector_noiseless_eq_of_isRCZFMatrix hRCZF hmax hrank k hlam one_ne_zero,
    ← mmseIrcDetector_eq_generalizedLseDetector]
  exact mmseIrcDetector_noiseless_eq hself (fun j hjk ↦ hRCZF.1 k j hjk)
    (isUnit_noiselessTotalCov_det hRCZF hmax hrank k)

/-- **Theorem 2 (`\label{theorem:mmse_irc}`, Part 1 — unconditional `RCLike` form)**:
under maximal RCZF precoding with `rk B_i = rk W_i` and `V_k W_k = 1`, the noiseless MMSE-IRC
detector coincides with `B k`. -/
theorem mmseIrcDetector_noiseless_eq_of_isRCZFMatrix
    [∀ k, DecidableEq (P k)] [∀ k, DecidableEq (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ i, (B i).rank = (W i).rank)
    {k : ι} (hself : reducedChannelMatrix H B k * W k = 1) :
    mmseIrcDetector (transmittingMatrix H W k) (interferenceCov H W k) = B k :=
  mmseIrcDetector_noiseless_eq hself (fun j hjk ↦ hRCZF.1 k j hjk)
    (isUnit_noiselessTotalCov_det hRCZF hmax hrank k)

/-- **Theorem 2 (`\label{theorem:mmse_irc}`, Part 1 — unique detector in `RCLike` form)**:
under maximal RCZF precoding with `rk B_i = rk W_i` and `V_i W_i = 1`, the noiseless MMSE-IRC
detector coincides with the unique interference-canceling detector of Theorem 1. -/
theorem mmseIrcDetector_noiseless_eq_unique_of_isRCZFMatrix
    [∀ k, DecidableEq (P k)] [∀ k, DecidableEq (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ i, (B i).rank = (W i).rank)
    (hself : ∀ i, reducedChannelMatrix H B i * W i = 1) (k : ι)
    {G : ∀ i, Matrix (P i) (Q i) 𝕜} (hG : CancelsInterferenceMatrix H W G) :
    mmseIrcDetector (transmittingMatrix H W k) (interferenceCov H W k) = G k :=
  mmseIrcDetector_noiseless_eq_unique hRCZF hmax hrank hself
    (isUnit_noiselessTotalCov_det hRCZF hmax hrank k) hG

/-- **Theorem 2 (`\label{theorem:mmse_irc}`, Part 2 — detector limit in `RCLike` form)**:
under maximal RCZF precoding with `rk B_i = rk W_i` and `V_k W_k = 1`, as `L_k → 0`, the MMSE-IRC
detector converges to `B k`. -/
theorem tendsto_mmseIrcDetector_nhds_zero_of_isRCZFMatrix
    [∀ k, DecidableEq (P k)] [∀ k, DecidableEq (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ i, (B i).rank = (W i).rank)
    {k : ι} (hself : reducedChannelMatrix H B k * W k = 1) :
    Filter.Tendsto
      (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
        mmseIrcDetector (transmittingMatrix H W k) (totalNoiseCov H W k L_k))
      (nhds 0) (nhds (B k)) :=
  tendsto_mmseIrcDetector_nhds_zero hself (fun j hjk ↦ hRCZF.1 k j hjk)
    (isUnit_noiselessTotalCov_det hRCZF hmax hrank k)

/-- **Theorem 2 (`\label{theorem:mmse_irc}`, Part 2 — restored signal limit in `RCLike` form)**:
under maximal RCZF precoding with `rk B_i = rk W_i` and `V_k W_k = 1`, as `L_k → 0`, the restored
signal converges to the sent symbol vector `s k`. -/
theorem tendsto_mmseIrc_restored_signal_nhds_zero_of_isRCZFMatrix
    [∀ k, DecidableEq (P k)] [∀ k, DecidableEq (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ i, (B i).rank = (W i).rank)
    {k : ι} (hself : reducedChannelMatrix H B k * W k = 1)
    (s : ∀ j, P j → 𝕜) (n' : Q k → 𝕜) :
    Filter.Tendsto
      (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
        mmseIrcDetector (transmittingMatrix H W k) (totalNoiseCov H W k L_k) *ᵥ
          ((H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s + L_k *ᵥ n'))
      (nhds 0) (nhds (s k)) :=
  tendsto_mmseIrc_restored_signal_nhds_zero hself (fun j hjk ↦ hRCZF.1 k j hjk)
    (isUnit_noiselessTotalCov_det hRCZF hmax hrank k) s n'

end Proposition2

/-! ### 3. Scalar-Noise MMSE Detector & Interference Obstruction (Section 5) -/

section ScalarMmseComparison

/-- Standard scalar-noise MMSE detector $Aᴴ (A Aᴴ + \sigma^2 I)⁻¹$, which models external plus
interference noise as an isotropic scalar covariance $\sigma^2 I$. -/
noncomputable def scalarMmseDetector {𝕜 Q P : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] [Fintype P]
    (A : Matrix Q P 𝕜) (σ2 : 𝕜) : Matrix P Q 𝕜 :=
  Aᴴ * (A * Aᴴ + σ2 • (1 : Matrix Q Q 𝕜))⁻¹

/-- Definitional characterization of `Papers.arxiv_2202_00340.scalarMmseDetector`. -/
theorem scalarMmseDetector_def {𝕜 Q P : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] [Fintype P]
    (A : Matrix Q P 𝕜) (σ2 : 𝕜) :
    scalarMmseDetector A σ2 = Aᴴ * (A * Aᴴ + σ2 • (1 : Matrix Q Q 𝕜))⁻¹ := rfl

/-- The scalar-noise MMSE detector coincides with `generalizedLseDetector A 1 σ2`. -/
theorem scalarMmseDetector_eq_generalizedLseDetector {𝕜 Q P : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] [Fintype P]
    (A : Matrix Q P 𝕜) (σ2 : 𝕜) :
    scalarMmseDetector A σ2 = generalizedLseDetector A 1 σ2 := rfl

/-- High-SNR ($\sigma^2 \to 0^+$) limit of the scalar-noise MMSE detector for injective `A.mulVec`:
`scalarMmseDetector A σ2 → (Aᴴ * A)⁻¹ * Aᴴ`. -/
theorem tendsto_scalarMmseDetector_nhdsWithin_Ioi
    {𝕜 Q P : Type*} [RCLike 𝕜] [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
    (A : Matrix Q P 𝕜) (hA : Function.Injective A.mulVec) :
    Filter.Tendsto (fun σ2 : ℝ ↦ scalarMmseDetector A (σ2 : 𝕜))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((Aᴴ * A)⁻¹ * Aᴴ)) := by
  have h1 := tendsto_generalizedLseDetector_nhdsWithin_Ioi
    (Matrix.PosDef.one (n := Q) (R := 𝕜)) hA
  simpa only [inv_one, Matrix.mul_one, scalarMmseDetector_eq_generalizedLseDetector] using h1

/-- **Scalar-MMSE interference obstruction**: when `A.mulVec` is injective, the high-SNR
scalar-MMSE limit `(Aᴴ * A)⁻¹ * Aᴴ` annihilates the interference covariance `R₀` if and only if
the signal and interference subspaces are orthogonal (`Aᴴ * R₀ = 0`). -/
theorem scalarMmse_limit_mul_interferenceCov_eq_zero_iff
    {𝕜 Q P : Type*} [RCLike 𝕜] [Fintype Q] [Fintype P] [DecidableEq P]
    (A : Matrix Q P 𝕜) (hA : Function.Injective A.mulVec) (R₀ : Matrix Q Q 𝕜) :
    ((Aᴴ * A)⁻¹ * Aᴴ) * R₀ = 0 ↔ Aᴴ * R₀ = 0 := by
  have hpos : (Aᴴ * A).PosDef := Matrix.PosDef.conjTranspose_mul_self A hA
  have hdet : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc Aᴴ * R₀ = ((Aᴴ * A) * (Aᴴ * A)⁻¹) * (Aᴴ * R₀) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      _ = (Aᴴ * A) * (((Aᴴ * A)⁻¹ * Aᴴ) * R₀) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero]
  · rw [Matrix.mul_assoc, h, Matrix.mul_zero]

end ScalarMmseComparison

end Papers.arxiv_2202_00340
