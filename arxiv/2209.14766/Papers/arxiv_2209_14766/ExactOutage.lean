module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhang, Zhengtao Liao, Zheng Shi,
   Guanghua Yang, Qingping Dou, Shaodan Ma, "Outage Performance Analysis of Type-I HARQ Aided
   V2V Communications", arXiv:2209.14766 (v1), https://arxiv.org/abs/2209.14766. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MeijerG.BesselK
public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# System Model and Exact Outage Probability of Type-I HARQ Aided MIMO-V2V Communications

Formalization of Sections II and III of Huan Zhang, Zhengtao Liao, Zheng Shi, Guanghua Yang,
Qingping Dou, and Shaodan Ma, *Outage Performance Analysis of Type-I HARQ Aided V2V
Communications* (`arXiv:2209.14766v1`):

1. **MIMO keyhole channel model and rank-one structure**:
   - The $N_R \times N_T$ keyhole channel matrix $\mathbf{H} = \mathbf{u} \mathbf{v}^{\mathrm{H}}$
     (`keyholeChannelMatrix`), its entrywise expansion $H_{i,j} = u_i v_j^*$, rank-one upper bound
     $\mathrm{rank}(\mathbf{H}) \le 1$ (`rank_keyholeChannelMatrix_le_one`), exact rank-one
     characterization for nonzero channel vectors (`rank_keyholeChannelMatrix_eq_one`), Gram matrix
     factorization $\mathbf{H} \mathbf{H}^{\mathrm{H}} = \lVert \mathbf{v} \rVert^2
     \mathbf{u} \mathbf{u}^{\mathrm{H}}$ (`keyholeChannelMatrix_mul_conjTranspose`), and
     Sylvester/Weinstein--Aronszajn determinant reduction
     $\det(\mathbf{I}_{N_R} + \frac{\gamma}{N_T} \mathbf{H} \mathbf{H}^{\mathrm{H}}) =
     1 + \frac{\gamma}{N_T} \lVert \mathbf{u} \rVert^2 \lVert \mathbf{v} \rVert^2$
     (`det_one_add_smul_keyholeChannelMatrix_mul_conjTranspose`).
2. **Type-I HARQ accumulated mutual information**:
   - Single-round mutual information (`roundMutualInfo`) and $K$-round Type-I HARQ accumulated
     mutual information $I = \max_{k=1,\dots,K} \log_2 \det[\mathbf{I}_{N_R} +
     \frac{\gamma_k}{N_T} \mathbf{H}_k \mathbf{H}_k^{\mathrm{H}}]$ (`accumulatedMutualInfo`),
     together with the equivalent channel gain reduction (`roundMutualInfo_keyholeChannelMatrix`,
     `accumulatedMutualInfo_keyholeChannelMatrix`).
3. **Equivalent channel gain distribution, canonical Meijer $G$-function formulas, and exact outage
   probability**:
   - Canonical isotropic proper complex Gaussian probability laws for single-round
     (`keyholeRoundMeasure`) and $K$-round independent Type-I HARQ (`keyholeHARQMeasure`) keyhole
     channels, the central chi-square and Gamma laws of the squared Euclidean norms
     (`map_two_mul_sum_norm_sq_eq_chiSquared`, `map_keyholeGain_keyholeRoundMeasure`), and the
     product-of-Gammas density in terms of the canonical Mellin--Barnes Meijer $G$-function
     `Real.meijerG` (`map_mul_prod_gammaMeasure`).
   - Exact Bessel-$K$ probability density function
     $f_{X_k}(x) =
     \frac{2 x^{(N_T + N_R)/2 - 1} K_{|N_T - N_R|}(2\sqrt{x})}{\Gamma(N_T)\Gamma(N_R)}$
     (`keyholeGainPDF`, `map_keyholeGain_eq_withDensity`, `hasPDF_keyholeGain`) and its canonical
     Meijer $G$-function expression (`keyholeGainPDF_eq_meijerG`).
   - Exact cumulative distribution function $F_{X_k}(x) = \int_0^x f_{X_k}(y)\,dy =
     \frac{G_{1,3}^{2,1}(1; N_T, N_R, 0 \mid x)}{\Gamma(N_T)\Gamma(N_R)}$
     (`keyholeGainCDF`, `keyholeGainCDF_eq_integral`, `keyholeGainCDF_eq_meijerG`,
     `keyholeGainCDF_pos`, `keyholeGainCDF_lt_one`) and the exact $K$-round Type-I HARQ outage
     probability (`outageProb`, `outageProb_eq_prod_round_and_cdf`, `outageProb_eq_prod_meijerG`,
     `hasLaw_outageProb_eq_prod_meijerG`).

## Main declarations

- `Papers.«arxiv-2209.14766».keyholeChannelMatrix`
- `Papers.«arxiv-2209.14766».rank_keyholeChannelMatrix_le_one`
- `Papers.«arxiv-2209.14766».rank_keyholeChannelMatrix_eq_one`
- `Papers.«arxiv-2209.14766».keyholeGain`
- `Papers.«arxiv-2209.14766».keyholeGain_eq_euclidean_norm_sq`
- `Papers.«arxiv-2209.14766».det_one_add_smul_keyholeChannelMatrix_mul_conjTranspose`
- `Papers.«arxiv-2209.14766».roundMutualInfo`
- `Papers.«arxiv-2209.14766».accumulatedMutualInfo`
- `Papers.«arxiv-2209.14766».keyholeRoundMeasure`
- `Papers.«arxiv-2209.14766».keyholeHARQMeasure`
- `Papers.«arxiv-2209.14766».map_two_mul_sum_norm_sq_eq_chiSquared`
- `Papers.«arxiv-2209.14766».keyholeGainPDF`
- `Papers.«arxiv-2209.14766».keyholeGainPDF_eq_meijerG`
- `Papers.«arxiv-2209.14766».map_keyholeGain_eq_withDensity`
- `Papers.«arxiv-2209.14766».hasPDF_keyholeGain`
- `Papers.«arxiv-2209.14766».keyholeGainCDF`
- `Papers.«arxiv-2209.14766».keyholeGainCDF_eq_integral`
- `Papers.«arxiv-2209.14766».keyholeGainCDF_eq_meijerG`
- `Papers.«arxiv-2209.14766».keyholeGainCDF_pos`
- `Papers.«arxiv-2209.14766».keyholeGainCDF_lt_one`
- `Papers.«arxiv-2209.14766».outageProb`
- `Papers.«arxiv-2209.14766».outageProb_eq_prod_round_and_cdf`
- `Papers.«arxiv-2209.14766».outageProb_eq_prod_meijerG`
- `Papers.«arxiv-2209.14766».hasLaw_outageProb_eq_prod_meijerG`

## Source correspondence

- `main_conference.tex`:
  - `\label{sec:sys_mod}`, `\label{eqn:channel_model}` (Eq. (1)): `keyholeChannelMatrix`,
    `keyholeChannelMatrix_apply`, `rank_keyholeChannelMatrix_le_one`,
    `rank_keyholeChannelMatrix_eq_one`, `keyholeChannelMatrix_mul_conjTranspose`,
    `det_one_add_smul_keyholeChannelMatrix_mul_conjTranspose`.
  - `\label{eqn:mu}` (Eq. (2)): `roundMutualInfo`, `accumulatedMutualInfo`,
    `roundMutualInfo_keyholeChannelMatrix`, `accumulatedMutualInfo_keyholeChannelMatrix`.
  - `\label{sec:out}`, `\label{eqn:out_probI}` (Eq. (3)): `keyholeGain`,
    `keyholeGain_eq_euclidean_norm_sq`, `keyholeRoundMeasure`, `keyholeHARQMeasure`,
    `map_two_mul_sum_norm_sq_eq_chiSquared`, `keyholeGainCDF`, `outageProb`,
    `outageProb_eq_prod_round_and_cdf`, `hasLaw_outageProb_eq_prod_cdf`.
  - `\label{eqn:pdf_X_l}` (Eq. (4)): `keyholeGainPDF`, `map_keyholeGain_eq_withDensity`,
    `hasPDF_keyholeGain`, `integral_keyholeGainPDF_Ioi`.
  - `\label{eqn:pdf_X_l_Meij}` (Eq. (5)): `keyholeGainPDF_eq_meijerG` (via canonical
    `Real.meijerG 2 0 ![] ![(N_T : ℝ), (N_R : ℝ)]` and `Real.meijerG_two_zero_eq_besselK`).
  - `\label{eqn:CDF_Zl}` (Eq. (6)): `keyholeGainCDF_eq_integral`, `keyholeGainCDF_eq_meijerG`
    (via canonical `Real.meijerG 2 1 ![1] ![(N_T : ℝ), (N_R : ℝ), 0]` and
    `Real.integral_meijerG_two_zero_div_eq_meijerG_two_one`).
  - `\label{eqn:op_type_I}` (Eq. (7)): `outageProb_eq_prod_meijerG`,
    `hasLaw_outageProb_eq_prod_meijerG`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Real Set
open scoped Topology ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2209_14766

open TauCeti TauCeti.Probability

/-! ### Section II: MIMO Keyhole Channel Matrix and Type-I HARQ Mutual Information -/

/-- The $N_R \times N_T$ MIMO keyhole channel matrix
$\mathbf{H} = \mathbf{u} \mathbf{v}^{\mathrm{H}}$ with entries $H_{i,j} = u_i v_j^*$. -/
def keyholeChannelMatrix {N_T N_R : ℕ} (u : Fin N_R → ℂ) (v : Fin N_T → ℂ) :
    Matrix (Fin N_R) (Fin N_T) ℂ :=
  vecMulVec u (star v)

/-- Unfolding formula for `keyholeChannelMatrix`. -/
theorem keyholeChannelMatrix_def {N_T N_R : ℕ} (u : Fin N_R → ℂ) (v : Fin N_T → ℂ) :
    keyholeChannelMatrix u v = vecMulVec u (star v) := by rfl

@[simp, grind =]
theorem keyholeChannelMatrix_apply {N_T N_R : ℕ} (u : Fin N_R → ℂ) (v : Fin N_T → ℂ)
    (i : Fin N_R) (j : Fin N_T) :
    keyholeChannelMatrix u v i j = u i * star (v j) := by rfl

@[simp, grind =]
theorem conjTranspose_keyholeChannelMatrix {N_T N_R : ℕ} (u : Fin N_R → ℂ) (v : Fin N_T → ℂ) :
    (keyholeChannelMatrix u v)ᴴ = vecMulVec v (star u) := by
  rw [keyholeChannelMatrix_def, conjTranspose_vecMulVec, star_star]

/-- In the presence of the keyhole effect, the channel matrix
$\mathbf{H} = \mathbf{u}\mathbf{v}^{\mathrm{H}}$ has rank at most $1$. -/
theorem rank_keyholeChannelMatrix_le_one {N_T N_R : ℕ} (u : Fin N_R → ℂ) (v : Fin N_T → ℂ) :
    (keyholeChannelMatrix u v).rank ≤ 1 :=
  rank_vecMulVec_le u (star v)

/-- For nonzero channel vectors $\mathbf{u} \ne 0$ and $\mathbf{v} \ne 0$, the keyhole channel
matrix $\mathbf{H} = \mathbf{u}\mathbf{v}^{\mathrm{H}}$ has exact rank $1$. -/
theorem rank_keyholeChannelMatrix_eq_one {N_T N_R : ℕ} {u : Fin N_R → ℂ} {v : Fin N_T → ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (keyholeChannelMatrix u v).rank = 1 := by
  refine le_antisymm (rank_keyholeChannelMatrix_le_one u v) (Nat.pos_of_ne_zero fun h0 ↦ ?_)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hbot : LinearMap.range (keyholeChannelMatrix u v).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp h0
  have hmem : (keyholeChannelMatrix u v).mulVecLin (Pi.single j 1) ∈
      LinearMap.range (keyholeChannelMatrix u v).mulVecLin := LinearMap.mem_range_self _ _
  rw [hbot, Submodule.mem_bot] at hmem
  have happ := congrFun hmem i
  simp only [mulVecLin_apply, mulVec_single, MulOpposite.op_one, one_smul, col_apply,
    keyholeChannelMatrix_apply, Pi.zero_apply, mul_eq_zero, star_eq_zero] at happ
  exact happ.elim hi hj

/-- Equivalent channel gain $X = \lVert \mathbf{u} \rVert^2 \lVert \mathbf{v} \rVert^2 =
(\sum_{i=1}^{N_R} \lVert u_i \rVert^2)(\sum_{j=1}^{N_T} \lVert v_j \rVert^2)$ of a keyhole MIMO
link. -/
def keyholeGain {N_T N_R : ℕ} (u : Fin N_R → ℂ) (v : Fin N_T → ℂ) : ℝ :=
  (∑ i : Fin N_R, ‖u i‖ ^ 2) * (∑ j : Fin N_T, ‖v j‖ ^ 2)

/-- Unfolding formula for `keyholeGain`. -/
theorem keyholeGain_def {N_T N_R : ℕ} (u : Fin N_R → ℂ) (v : Fin N_T → ℂ) :
    keyholeGain u v = (∑ i : Fin N_R, ‖u i‖ ^ 2) * (∑ j : Fin N_T, ‖v j‖ ^ 2) := by rfl

/-- Equivalent expression of `keyholeGain` in terms of the canonical `EuclideanSpace` ($L^2$)
norms of $\mathbf{u}$ and $\mathbf{v}$. -/
theorem keyholeGain_eq_euclidean_norm_sq {N_T N_R : ℕ} (u : Fin N_R → ℂ) (v : Fin N_T → ℂ) :
    keyholeGain u v = ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N_R))‖ ^ 2 *
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N_T))‖ ^ 2 := by
  rw [keyholeGain_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]

/-- Nonnegativity of the equivalent keyhole channel gain $X = \lVert \mathbf{u} \rVert^2
\lVert \mathbf{v} \rVert^2$. -/
theorem keyholeGain_nonneg {N_T N_R : ℕ} (u : Fin N_R → ℂ) (v : Fin N_T → ℂ) :
    0 ≤ keyholeGain u v :=
  mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Continuity of `keyholeGain` on `(Fin N_R → ℂ) × (Fin N_T → ℂ)`. -/
@[fun_prop]
theorem continuous_keyholeGain (N_T N_R : ℕ) :
    Continuous (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦ keyholeGain p.1 p.2) := by
  unfold keyholeGain; fun_prop

/-- Measurability of `keyholeGain` on `(Fin N_R → ℂ) × (Fin N_T → ℂ)`. -/
@[fun_prop]
theorem measurable_keyholeGain (N_T N_R : ℕ) :
    Measurable (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦ keyholeGain p.1 p.2) :=
  (continuous_keyholeGain N_T N_R).measurable

private lemma star_dotProduct_self_eq_ofReal_sum_norm_sq {n : ℕ} (w : Fin n → ℂ) :
    star w ⬝ᵥ w = ((∑ i : Fin n, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
    Complex.ofReal_pow]

/-- Gram matrix factorization $\mathbf{H} \mathbf{H}^{\mathrm{H}} = \lVert \mathbf{v} \rVert^2
\mathbf{u} \mathbf{u}^{\mathrm{H}}$ for $\mathbf{H} = \mathbf{u} \mathbf{v}^{\mathrm{H}}$. -/
theorem keyholeChannelMatrix_mul_conjTranspose {N_T N_R : ℕ} (u : Fin N_R → ℂ) (v : Fin N_T → ℂ) :
    keyholeChannelMatrix u v * (keyholeChannelMatrix u v)ᴴ =
      ((∑ j : Fin N_T, ‖v j‖ ^ 2 : ℝ) : ℂ) • vecMulVec u (star u) := by
  rw [conjTranspose_keyholeChannelMatrix, keyholeChannelMatrix_def, vecMulVec_mul_vecMulVec,
    star_dotProduct_self_eq_ofReal_sum_norm_sq, vecMulVec_smul]

/-- By the Weinstein--Aronszajn determinant identity $\det(\mathbf{I} + \mathbf{A}\mathbf{B}) =
\det(\mathbf{I} + \mathbf{B}\mathbf{A})$, the keyhole Gram determinant satisfies
$\det(\mathbf{I}_{N_R} + c \mathbf{H} \mathbf{H}^{\mathrm{H}}) = 1 + c \lVert \mathbf{u} \rVert^2
\lVert \mathbf{v} \rVert^2$. -/
theorem det_one_add_smul_keyholeChannelMatrix_mul_conjTranspose {N_T N_R : ℕ}
    (c : ℝ) (u : Fin N_R → ℂ) (v : Fin N_T → ℂ) :
    (1 + (c : ℂ) • (keyholeChannelMatrix u v * (keyholeChannelMatrix u v)ᴴ)).det =
      ((1 + c * keyholeGain u v : ℝ) : ℂ) := by
  rw [keyholeChannelMatrix_mul_conjTranspose, smul_smul, ← smul_vecMulVec,
    vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
    star_dotProduct_self_eq_ofReal_sum_norm_sq, smul_eq_mul, keyholeGain_def]
  push_cast
  ring

/-- Real part of the keyhole Gram determinant
$\det(\mathbf{I}_{N_R} + c \mathbf{H} \mathbf{H}^{\mathrm{H}})$. -/
theorem re_det_one_add_smul_keyholeChannelMatrix_mul_conjTranspose {N_T N_R : ℕ}
    (c : ℝ) (u : Fin N_R → ℂ) (v : Fin N_T → ℂ) :
    (1 + (c : ℂ) • (keyholeChannelMatrix u v * (keyholeChannelMatrix u v)ᴴ)).det.re =
      1 + c * keyholeGain u v := by
  rw [det_one_add_smul_keyholeChannelMatrix_mul_conjTranspose, Complex.ofReal_re]

/-- Single-round mutual information $\log_2 \det[\mathbf{I}_{N_R} + \frac{\gamma}{N_T}
\mathbf{H} \mathbf{H}^{\mathrm{H}}]$ of an $N_R \times N_T$ MIMO channel at average transmit SNR
$\gamma$. -/
def roundMutualInfo (N_T N_R : ℕ) (γ : ℝ) (H : Matrix (Fin N_R) (Fin N_T) ℂ) : ℝ :=
  Real.logb 2 (1 + ((γ / (N_T : ℝ) : ℝ) : ℂ) • (H * Hᴴ)).det.re

/-- Unfolding formula for `roundMutualInfo`. -/
theorem roundMutualInfo_def (N_T N_R : ℕ) (γ : ℝ) (H : Matrix (Fin N_R) (Fin N_T) ℂ) :
    roundMutualInfo N_T N_R γ H =
      Real.logb 2 (1 + ((γ / (N_T : ℝ) : ℝ) : ℂ) • (H * Hᴴ)).det.re := by rfl

/-- For a keyhole channel matrix $\mathbf{H} = \mathbf{u} \mathbf{v}^{\mathrm{H}}$, the single-round
mutual information reduces to $\log_2(1 + \frac{\gamma}{N_T} \lVert \mathbf{u} \rVert^2
\lVert \mathbf{v} \rVert^2)$. -/
@[simp, grind =]
theorem roundMutualInfo_keyholeChannelMatrix {N_T N_R : ℕ} (γ : ℝ)
    (u : Fin N_R → ℂ) (v : Fin N_T → ℂ) :
    roundMutualInfo N_T N_R γ (keyholeChannelMatrix u v) =
      Real.logb 2 (1 + γ / (N_T : ℝ) * keyholeGain u v) := by
  rw [roundMutualInfo_def, re_det_one_add_smul_keyholeChannelMatrix_mul_conjTranspose]

/-- Accumulated mutual information after $K$ Type-I HARQ rounds:
$I = \max_{k=1,\dots,K} \log_2 \det[\mathbf{I}_{N_R} + \frac{\gamma_k}{N_T} \mathbf{H}_k
\mathbf{H}_k^{\mathrm{H}}]$. -/
def accumulatedMutualInfo (N_T N_R K : ℕ) [NeZero K] (γ : Fin K → ℝ)
    (H : Fin K → Matrix (Fin N_R) (Fin N_T) ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ roundMutualInfo N_T N_R (γ k) (H k))

/-- Unfolding formula for `accumulatedMutualInfo`. -/
theorem accumulatedMutualInfo_def (N_T N_R K : ℕ) [NeZero K] (γ : Fin K → ℝ)
    (H : Fin K → Matrix (Fin N_R) (Fin N_T) ℂ) :
    accumulatedMutualInfo N_T N_R K γ H =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ roundMutualInfo N_T N_R (γ k) (H k)) := by rfl

/-- For keyhole channel matrices $\mathbf{H}_k = \mathbf{u}_k \mathbf{v}_k^{\mathrm{H}}$, the
Type-I HARQ accumulated mutual information is
$\max_{k=1,\dots,K} \log_2(1 + \frac{\gamma_k}{N_T} \lVert \mathbf{u}_k \rVert^2
\lVert \mathbf{v}_k \rVert^2)$. -/
theorem accumulatedMutualInfo_keyholeChannelMatrix (N_T N_R K : ℕ) [NeZero K] (γ : Fin K → ℝ)
    (u : Fin K → Fin N_R → ℂ) (v : Fin K → Fin N_T → ℂ) :
    accumulatedMutualInfo N_T N_R K γ (fun k ↦ keyholeChannelMatrix (u k) (v k)) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ Real.logb 2 (1 + γ k / (N_T : ℝ) * keyholeGain (u k) (v k))) := by
  simp only [accumulatedMutualInfo_def, roundMutualInfo_keyholeChannelMatrix]

/-- The accumulated Type-I HARQ mutual information is strictly less than the target rate $R$ if and
only if every round's mutual information is strictly less than $R$. -/
@[simp, grind =]
theorem accumulatedMutualInfo_lt_iff {N_T N_R K : ℕ} [NeZero K] (γ : Fin K → ℝ)
    (H : Fin K → Matrix (Fin N_R) (Fin N_T) ℂ) (R : ℝ) :
    accumulatedMutualInfo N_T N_R K γ H < R ↔
      ∀ k : Fin K, roundMutualInfo N_T N_R (γ k) (H k) < R := by
  rw [accumulatedMutualInfo_def, Finset.sup'_lt_iff]
  simp

/-- Single-round outage threshold equivalence: for $N_T > 0$ and $\gamma > 0$,
$\log_2(1 + \frac{\gamma}{N_T} X) < R \iff X < \frac{N_T}{\gamma}(2^R - 1)$ whenever $X \ge 0$. -/
theorem logb_two_one_add_div_mul_lt_iff {N_T : ℕ} (hNT : 0 < N_T) {γ X : ℝ} (hγ : 0 < γ)
    (hX : 0 ≤ X) (R : ℝ) :
    Real.logb 2 (1 + γ / (N_T : ℝ) * X) < R ↔ X < (N_T : ℝ) / γ * ((2 : ℝ) ^ R - 1) := by
  have hNT_pos : (0 : ℝ) < (N_T : ℝ) := Nat.cast_pos.mpr hNT
  have hpos : 0 < 1 + γ / (N_T : ℝ) * X := by positivity
  rw [Real.logb, div_lt_iff₀ (Real.log_pos one_lt_two), Real.log_lt_iff_lt_exp hpos,
    show R * Real.log 2 = Real.log 2 * R by ring, ← Real.rpow_def_of_pos two_pos,
    ← lt_sub_iff_add_lt', div_mul_eq_mul_div, div_lt_iff₀ hNT_pos, ← lt_div_iff₀' hγ,
    show ((2 : ℝ) ^ R - 1) * (N_T : ℝ) / γ = (N_T : ℝ) / γ * ((2 : ℝ) ^ R - 1) by ring]

/-! ### Section III: Channel Gain Distribution and Canonical Meijer $G$ Formulas -/

/-- Probability density function of the equivalent keyhole channel gain
$X_k = \lVert \mathbf{u}_k \rVert^2 \lVert \mathbf{v}_k \rVert^2$:
$f_{X_k}(x) = \frac{2 x^{(N_T + N_R)/2 - 1} K_{|N_T - N_R|}(2\sqrt{x})}{\Gamma(N_T)\Gamma(N_R)}$
for $x > 0$ (and $0$ for $x \le 0$). -/
def keyholeGainPDF (N_T N_R : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    2 * x ^ (((N_T : ℝ) + (N_R : ℝ)) / 2 - 1) *
      Real.besselK |(N_T : ℝ) - (N_R : ℝ)| (2 * Real.sqrt x) /
      (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ))
  else 0

/-- Unfolding formula for `keyholeGainPDF`. -/
theorem keyholeGainPDF_def (N_T N_R : ℕ) (x : ℝ) :
    keyholeGainPDF N_T N_R x =
      if 0 < x then
        2 * x ^ (((N_T : ℝ) + (N_R : ℝ)) / 2 - 1) *
          Real.besselK |(N_T : ℝ) - (N_R : ℝ)| (2 * Real.sqrt x) /
          (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ))
      else 0 := by rfl

@[simp, grind =]
theorem keyholeGainPDF_of_nonpos (N_T N_R : ℕ) {x : ℝ} (hx : x ≤ 0) :
    keyholeGainPDF N_T N_R x = 0 := by
  rw [keyholeGainPDF_def, ite_eq_right (not_lt.mpr hx)]

/-- For $x > 0$, `keyholeGainPDF N_T N_R x` evaluates to its Bessel-$K$ closed form. -/
theorem keyholeGainPDF_of_pos (N_T N_R : ℕ) {x : ℝ} (hx : 0 < x) :
    keyholeGainPDF N_T N_R x =
      2 * x ^ (((N_T : ℝ) + (N_R : ℝ)) / 2 - 1) *
        Real.besselK |(N_T : ℝ) - (N_R : ℝ)| (2 * Real.sqrt x) /
        (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ)) := by
  rw [keyholeGainPDF_def, ite_eq_left hx]

/-- **Canonical Meijer $G$-function expression for the PDF $f_{X_k}$** (Eq. (5)):
$f_{X_k}(x) = \frac{G_{0,2}^{2,0}(-; N_T, N_R \mid x)}{x \Gamma(N_T) \Gamma(N_R)}$ for $x > 0$. -/
theorem keyholeGainPDF_eq_meijerG (N_T N_R : ℕ) {x : ℝ} (hx : 0 < x) :
    keyholeGainPDF N_T N_R x =
      Real.meijerG 2 0 ![] ![(N_T : ℝ), (N_R : ℝ)] x /
        (x * Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ)) := by
  rw [keyholeGainPDF_of_pos N_T N_R hx, Real.meijerG_two_zero_eq_besselK (N_T : ℝ) (N_R : ℝ) hx]
  have hx_pow : x ^ (((N_T : ℝ) + (N_R : ℝ)) / 2) =
      x * x ^ (((N_T : ℝ) + (N_R : ℝ)) / 2 - 1) := by
    conv_lhs =>
      rw [show ((N_T : ℝ) + (N_R : ℝ)) / 2 = 1 + (((N_T : ℝ) + (N_R : ℝ)) / 2 - 1) by ring,
        Real.rpow_add hx, Real.rpow_one]
  rw [hx_pow]
  field_simp [hx.ne']

/-- Strict positivity of `keyholeGainPDF N_T N_R x` for $N_T, N_R > 0$ and $x > 0$. -/
theorem keyholeGainPDF_pos {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R) {x : ℝ} (hx : 0 < x) :
    0 < keyholeGainPDF N_T N_R x := by
  rw [keyholeGainPDF_eq_meijerG N_T N_R hx]
  exact div_pos (Real.meijerG_two_zero_pos _ _ hx)
    (mul_pos (mul_pos hx (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hNT)))
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hNR)))

/-- Nonnegativity of `keyholeGainPDF N_T N_R x` for $N_T, N_R > 0$ and all $x \in \mathbb{R}$. -/
theorem keyholeGainPDF_nonneg {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R) (x : ℝ) :
    0 ≤ keyholeGainPDF N_T N_R x := by
  by_cases hx : 0 < x
  · exact (keyholeGainPDF_pos hNT hNR hx).le
  · rw [keyholeGainPDF_of_nonpos N_T N_R (not_lt.mp hx)]

private lemma measurable_ite_Ioi_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    Measurable (fun x : ℝ ↦ if 0 < x then f x else 0) := by
  have hm : Measurable ((Ioi (0 : ℝ)).piecewise f (fun _ ↦ (0 : ℝ))) :=
    hf.measurable_piecewise continuousOn_const measurableSet_Ioi
  rwa [show (fun x : ℝ ↦ if 0 < x then f x else 0) = (Ioi (0 : ℝ)).piecewise f (fun _ ↦ 0) by
    ext x; simp [Set.piecewise]]

/-- Borel measurability of `keyholeGainPDF N_T N_R`. -/
@[fun_prop]
theorem measurable_keyholeGainPDF (N_T N_R : ℕ) : Measurable (keyholeGainPDF N_T N_R) := by
  have hK : ContinuousOn (fun x : ℝ ↦ Real.besselK |(N_T : ℝ) - (N_R : ℝ)| (2 * Real.sqrt x))
      (Ioi 0) :=
    (Real.contDiffOn_besselK_Ioi _).continuousOn.comp
      (continuous_const.mul Real.continuous_sqrt).continuousOn
      (fun x (hx : 0 < x) ↦ mul_pos two_pos (Real.sqrt_pos.mpr hx))
  exact measurable_ite_Ioi_of_continuousOn
    (((continuousOn_const.mul
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne')).mul hK).div_const _)

/-- Total probability integral $\int_0^\infty f_{X_k}(x) \, dx = 1$ for $N_T, N_R > 0$. -/
theorem integral_keyholeGainPDF_Ioi {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R) :
    ∫ x in Ioi (0 : ℝ), keyholeGainPDF N_T N_R x = 1 := by
  have hNT_pos : (0 : ℝ) < (N_T : ℝ) := Nat.cast_pos.mpr hNT
  have hNR_pos : (0 : ℝ) < (N_R : ℝ) := Nat.cast_pos.mpr hNR
  have hcongr : (∫ x in Ioi (0 : ℝ), keyholeGainPDF N_T N_R x) =
      (∫ x in Ioi (0 : ℝ), x ^ ((0 : ℝ) - 1) *
        Real.meijerG 2 0 ![] ![(N_T : ℝ), (N_R : ℝ)] x) /
        (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ)) := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [keyholeGainPDF_eq_meijerG N_T N_R hx, zero_sub, Real.rpow_neg_one]
    ring
  have habs : |(N_T : ℝ) - (N_R : ℝ)| < (N_T : ℝ) + (N_R : ℝ) + 2 * 0 := by
    rw [abs_lt]; constructor <;> linarith
  rw [hcongr, Real.integral_rpow_mul_meijerG_two_zero habs, add_zero, add_zero,
    div_self (mul_pos (Real.Gamma_pos_of_pos hNT_pos) (Real.Gamma_pos_of_pos hNR_pos)).ne']

private lemma gammaPDFReal_mul_gammaPDFReal_inv_eq (a b : ℝ) {u y : ℝ} (hu : 0 < u) (hy : 0 < y) :
    gammaPDFReal a 1 u * gammaPDFReal b (1 / u) y =
      u ^ (a - 1) * Real.exp (-u) * (y / u) ^ b * Real.exp (-(y / u)) /
        (y * Real.Gamma a * Real.Gamma b) := by
  rw [gammaPDFReal_of_nonneg hu.le, gammaPDFReal_of_nonneg hy.le, Real.one_rpow, one_mul,
    show 1 / u * y = y / u by ring]
  have hpow : (1 / u) ^ b * y ^ (b - 1) = (y / u) ^ b / y := by
    rw [div_eq_mul_inv y u, Real.mul_rpow hy.le (inv_pos.mpr hu).le, one_div]
    have hyb : y ^ (b - 1) = y ^ b / y := by
      rw [show b - 1 = b + (-1) by ring, Real.rpow_add hy, Real.rpow_neg_one, div_eq_mul_inv]
    rw [hyb]; ring
  calc (1 / Real.Gamma a * u ^ (a - 1) * Real.exp (-u)) *
          ((1 / u) ^ b / Real.Gamma b * y ^ (b - 1) * Real.exp (-(y / u)))
      = (u ^ (a - 1) * Real.exp (-u) * ((1 / u) ^ b * y ^ (b - 1)) * Real.exp (-(y / u))) /
          (Real.Gamma a * Real.Gamma b) := by ring
    _ = (u ^ (a - 1) * Real.exp (-u) * ((y / u) ^ b / y) * Real.exp (-(y / u))) /
          (Real.Gamma a * Real.Gamma b) := by rw [hpow]
    _ = u ^ (a - 1) * Real.exp (-u) * (y / u) ^ b * Real.exp (-(y / u)) /
          (y * Real.Gamma a * Real.Gamma b) := by ring

private lemma integrableOn_mellin_conv (a b : ℝ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn
      (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u) * (y / u) ^ b * Real.exp (-(y / u))) (Ioi 0) := by
  have hsq : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have himg : (fun w : ℝ ↦ Real.sqrt y * w) '' Ioi 0 = Ioi 0 := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ mul_pos hsq hw,
      fun hu ↦ ⟨u / Real.sqrt y, div_pos hu hsq, mul_div_cancel₀ u hsq.ne'⟩⟩
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun w _ ↦ ((hasDerivAt_id' w).const_mul (Real.sqrt y)).congr_deriv
      (mul_one _) |>.hasDerivWithinAt)
    (mul_right_injective₀ hsq.ne').injOn]
  have hbass : IntegrableOn
      (fun w : ℝ ↦ y ^ ((a + b) / 2) *
        (w ^ (a - b - 1) * Real.exp (-(2 * Real.sqrt y / 2) * (w + w⁻¹)))) (Ioi 0) :=
    (Real.integrableOn_bassetMacdonald (a - b) (mul_pos two_pos hsq)).const_mul _
  refine hbass.congr_fun (fun w (hw : 0 < w) ↦ ?_) measurableSet_Ioi
  have hdiv : y / (Real.sqrt y * w) = Real.sqrt y * w⁻¹ := by
    rw [div_mul_eq_div_div, Real.div_sqrt, div_eq_mul_inv]
  rw [smul_eq_mul, abs_of_pos hsq, hdiv, Real.mul_rpow hsq.le hw.le,
    Real.mul_rpow hsq.le (inv_pos.mpr hw).le, Real.inv_rpow hw.le, ← Real.rpow_neg hw.le]
  have hy_pow : Real.sqrt y * (Real.sqrt y) ^ (a - 1) * (Real.sqrt y) ^ b =
      y ^ ((a + b) / 2) := by
    have h1 : Real.sqrt y * (Real.sqrt y) ^ (a - 1) = (Real.sqrt y) ^ a := by
      conv_rhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hsq, Real.rpow_one]
    rw [h1, ← Real.rpow_add hsq, Real.sqrt_eq_rpow, ← Real.rpow_mul hy.le]
    congr 1; ring
  have hw_pow : w ^ (a - 1) * w ^ (-b) = w ^ (a - b - 1) := by
    rw [← Real.rpow_add hw]; congr 1; ring
  have hexp : Real.exp (-(Real.sqrt y * w)) * Real.exp (-(Real.sqrt y * w⁻¹)) =
      Real.exp (-(2 * Real.sqrt y / 2) * (w + w⁻¹)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc y ^ ((a + b) / 2) * (w ^ (a - b - 1) * Real.exp (-(2 * Real.sqrt y / 2) * (w + w⁻¹)))
      = (Real.sqrt y * (Real.sqrt y) ^ (a - 1) * (Real.sqrt y) ^ b) *
          ((w ^ (a - 1) * w ^ (-b)) *
            (Real.exp (-(Real.sqrt y * w)) * Real.exp (-(Real.sqrt y * w⁻¹)))) := by
          rw [hy_pow, hw_pow, hexp]
    _ = Real.sqrt y * ((Real.sqrt y) ^ (a - 1) * w ^ (a - 1) * Real.exp (-(Real.sqrt y * w)) *
          ((Real.sqrt y) ^ b * w ^ (-b)) * Real.exp (-(Real.sqrt y * w⁻¹))) := by ring

private lemma integral_gammaPDFReal_mul_gammaPDFReal_inv (a b : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ u in Ioi (0 : ℝ), gammaPDFReal a 1 u * gammaPDFReal b (1 / u) y) =
      Real.meijerG 2 0 ![] ![a, b] y / (y * Real.Gamma a * Real.Gamma b) := by
  rw [Real.meijerG_two_zero_eq_integral a b hy, ← integral_div]
  exact setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦
    gammaPDFReal_mul_gammaPDFReal_inv_eq a b hu hy

private lemma lintegral_gammaPDFReal_mul_gammaPDFReal_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun y : ℝ ↦ ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (gammaPDFReal a 1 u) * ENNReal.ofReal (gammaPDFReal b (1 / u) y)) =ᵐ[volume]
      (fun y : ℝ ↦ ENNReal.ofReal
        (if 0 < y then
          Real.meijerG 2 0 ![] ![a, b] y / (y * Real.Gamma a * Real.Gamma b)
        else 0)) := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with y hy0
  by_cases hy : 0 < y
  · rw [ite_eq_left hy, ← integral_gammaPDFReal_mul_gammaPDFReal_inv a b hy]
    have hint1 : IntegrableOn
        (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u) * (y / u) ^ b * Real.exp (-(y / u)) /
          (y * Real.Gamma a * Real.Gamma b)) (Ioi 0) :=
      (integrableOn_mellin_conv a b hy).div_const (y * Real.Gamma a * Real.Gamma b)
    have hint : IntegrableOn
        (fun u : ℝ ↦ gammaPDFReal a 1 u * gammaPDFReal b (1 / u) y) (Ioi 0) :=
      IntegrableOn.congr_fun hint1
        (fun u hu ↦ (gammaPDFReal_mul_gammaPDFReal_inv_eq a b hu hy).symm) measurableSet_Ioi
    rw [ofReal_integral_eq_lintegral_ofReal hint]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha one_pos u)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact mul_nonneg (gammaPDFReal_nonneg ha one_pos u)
        (gammaPDFReal_nonneg hb (one_div_pos.mpr hu) y)
  · have hlt : y < 0 := lt_of_le_of_ne (not_lt.mp hy) hy0
    rw [ite_eq_right hy, ENNReal.ofReal_zero]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_).trans lintegral_zero
    have h0 : gammaPDFReal b (1 / u) y = 0 := by
      unfold gammaPDFReal; rw [ite_eq_right (not_le.mpr hlt)]
    rw [h0, ENNReal.ofReal_zero, mul_zero]

/-- Multiplicative pushforward of two independent unit-rate Gamma distributions:
for $a > 0$ and $b > 0$, the product $(u, v) \mapsto u v$ under
$\mathrm{Gamma}(a, 1) \otimes \mathrm{Gamma}(b, 1)$ has Lebesgue density
$y \mapsto \frac{G_{0,2}^{2,0}(-; a, b \mid y)}{y \Gamma(a)\Gamma(b)}$ on $(0, \infty)$. -/
theorem map_mul_prod_gammaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((gammaMeasure a 1).prod (gammaMeasure b 1)).map (fun z : ℝ × ℝ ↦ z.1 * z.2) =
      volume.withDensity (fun y : ℝ ↦ ENNReal.ofReal
        (if 0 < y then
          Real.meijerG 2 0 ![] ![a, b] y / (y * Real.Gamma a * Real.Gamma b)
        else 0)) := by
  ext s hs
  have hmeas_mul : Measurable (fun z : ℝ × ℝ ↦ z.1 * z.2) := measurable_fst.mul measurable_snd
  have hmeas_sec : Measurable (fun u : ℝ ↦
      gammaMeasure b 1 (Prod.mk u ⁻¹' ((fun z : ℝ × ℝ ↦ z.1 * z.2) ⁻¹' s))) :=
    measurable_measure_prodMk_left (hmeas_mul hs)
  rw [Measure.map_apply hmeas_mul hs, Measure.prod_apply (hmeas_mul hs),
    gammaMeasure_eq_withDensity_restrict_Ioi a 1,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF a 1) hmeas_sec]
  simp only [Pi.mul_apply]
  have hinner : ∀ u ∈ Ioi (0 : ℝ),
      gammaMeasure b 1 (Prod.mk u ⁻¹' ((fun z : ℝ × ℝ ↦ z.1 * z.2) ⁻¹' s)) =
        ∫⁻ y in s, ENNReal.ofReal (gammaPDFReal b (1 / u) y) := fun u (hu : 0 < u) ↦ by
    have hmap : (gammaMeasure b 1).map (fun v : ℝ ↦ u * v) = gammaMeasure b (1 / u) := by
      simpa [one_div] using gammaMeasure_map_const_mul (a := b) (r := 1) hu
    have happ := congrArg (fun μ : Measure ℝ ↦ μ s) hmap
    rw [Measure.map_apply (measurable_const_mul u) hs] at happ
    rw [show Prod.mk u ⁻¹' ((fun z : ℝ × ℝ ↦ z.1 * z.2) ⁻¹' s) = (fun v : ℝ ↦ u * v) ⁻¹' s by
      rfl, happ, gammaMeasure_eq_withDensity_ofReal, withDensity_apply _ hs]
  have hstep1 : (∫⁻ u in Ioi (0 : ℝ), gammaPDF a 1 u *
      gammaMeasure b 1 (Prod.mk u ⁻¹' ((fun z : ℝ × ℝ ↦ z.1 * z.2) ⁻¹' s))) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y in s,
        ENNReal.ofReal (gammaPDFReal a 1 u) * ENNReal.ofReal (gammaPDFReal b (1 / u) y) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [hinner u hu, show gammaPDF a 1 u = ENNReal.ofReal (gammaPDFReal a 1 u) from rfl,
      ← lintegral_const_mul _ (by fun_prop)]
  have hmeas_joint : AEMeasurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (gammaPDFReal a 1 p.1) *
        ENNReal.ofReal (gammaPDFReal b (1 / p.1) p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict s)) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (gammaPDFReal a 1 p.1)) :=
      (measurable_gammaPDFReal a 1).comp measurable_fst |>.ennreal_ofReal
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (gammaPDFReal b (1 / p.1) p.2)) := by
      unfold gammaPDFReal
      refine (Measurable.ite (measurableSet_Ici.preimage measurable_snd) ?_
        measurable_const).ennreal_ofReal
      fun_prop
    exact (hm1.mul hm2).aemeasurable
  rw [hstep1, lintegral_lintegral_swap hmeas_joint, withDensity_apply _ hs]
  exact lintegral_congr_ae
    (ae_restrict_of_ae (lintegral_gammaPDFReal_mul_gammaPDFReal_inv ha hb))

/-- Canonical single-round keyhole probability measure
$(\mathbf{u}_k, \mathbf{v}_k) \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_{N_R}) \otimes
\mathcal{CN}(\mathbf{0}, \mathbf{I}_{N_T})$. -/
def keyholeRoundMeasure (N_T N_R : ℕ) : Measure ((Fin N_R → ℂ) × (Fin N_T → ℂ)) :=
  (properComplexGaussianMeasure (0 : Fin N_R → ℂ) 1).prod
    (properComplexGaussianMeasure (0 : Fin N_T → ℂ) 1)

/-- Unfolding formula for `keyholeRoundMeasure`. -/
theorem keyholeRoundMeasure_def (N_T N_R : ℕ) :
    keyholeRoundMeasure N_T N_R =
      (properComplexGaussianMeasure (0 : Fin N_R → ℂ) 1).prod
        (properComplexGaussianMeasure (0 : Fin N_T → ℂ) 1) := by rfl

instance isProbabilityMeasure_keyholeRoundMeasure (N_T N_R : ℕ) :
    IsProbabilityMeasure (keyholeRoundMeasure N_T N_R) := by
  rw [keyholeRoundMeasure_def]; infer_instance

/-- Canonical $K$-round Type-I HARQ keyhole probability measure, modeling $K$ independent rounds
$(\mathbf{u}_1, \mathbf{v}_1), \dots, (\mathbf{u}_K, \mathbf{v}_K)$. -/
def keyholeHARQMeasure (N_T N_R K : ℕ) :
    Measure (Fin K → (Fin N_R → ℂ) × (Fin N_T → ℂ)) :=
  Measure.pi (fun _ : Fin K ↦ keyholeRoundMeasure N_T N_R)

/-- Unfolding formula for `keyholeHARQMeasure`. -/
theorem keyholeHARQMeasure_def (N_T N_R K : ℕ) :
    keyholeHARQMeasure N_T N_R K =
      Measure.pi (fun _ : Fin K ↦ keyholeRoundMeasure N_T N_R) := by rfl

instance isProbabilityMeasure_keyholeHARQMeasure (N_T N_R K : ℕ) :
    IsProbabilityMeasure (keyholeHARQMeasure N_T N_R K) := by
  rw [keyholeHARQMeasure_def]; infer_instance

/-- Under $\mathbf{w} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_n)$ with $n > 0$, twice the squared
Euclidean norm $2 \lVert \mathbf{w} \rVert^2$ follows the canonical central chi-square distribution
$\chi^2_{2n}$ (equivalently $\lVert \mathbf{w} \rVert^2 \sim \mathrm{Gamma}(n, 1)$). -/
theorem map_two_mul_sum_norm_sq_eq_chiSquared {n : ℕ} (hn : 0 < n) :
    (properComplexGaussianMeasure (0 : Fin n → ℂ) 1).map
        (fun w : Fin n → ℂ ↦ 2 * ∑ i : Fin n, ‖w i‖ ^ 2) =
      chiSquaredMeasure (2 * (n : ℝ)) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcomp : (fun w : Fin n → ℂ ↦ 2 * ∑ i : Fin n, ‖w i‖ ^ 2) =
      (fun x : ℝ ↦ 2 * x) ∘ (fun w : Fin n → ℂ ↦ ∑ i : Fin n, ‖w i‖ ^ 2) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_sum_norm_sq_properComplexGaussianMeasure (Fin n), Fintype.card_fin,
    gammaMeasure_map_const_mul two_pos, chiSquaredMeasure_eq_gammaMeasure (by positivity),
    show 2 * (n : ℝ) / 2 = (n : ℝ) by ring, one_div]

/-- Under `keyholeRoundMeasure N_T N_R` (with $N_T, N_R > 0$), the squared norms
$(\lVert \mathbf{u}_k \rVert^2, \lVert \mathbf{v}_k \rVert^2)$ are independent
$\mathrm{Gamma}(N_R, 1)$ and $\mathrm{Gamma}(N_T, 1)$ random variables, so their product
$X_k = \lVert \mathbf{u}_k \rVert^2 \lVert \mathbf{v}_k \rVert^2$ has the multiplicative
product-of-Gammas law. -/
theorem map_keyholeGain_keyholeRoundMeasure {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R) :
    (keyholeRoundMeasure N_T N_R).map (fun p ↦ keyholeGain p.1 p.2) =
      ((gammaMeasure (N_R : ℝ) 1).prod (gammaMeasure (N_T : ℝ) 1)).map
        (fun z : ℝ × ℝ ↦ z.1 * z.2) := by
  have _ : Nonempty (Fin N_T) := Fin.pos_iff_nonempty.mp hNT
  have _ : Nonempty (Fin N_R) := Fin.pos_iff_nonempty.mp hNR
  have hcomp : (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦ keyholeGain p.1 p.2) =
      (fun z : ℝ × ℝ ↦ z.1 * z.2) ∘
        Prod.map (fun u : Fin N_R → ℂ ↦ ∑ i : Fin N_R, ‖u i‖ ^ 2)
          (fun v : Fin N_T → ℂ ↦ ∑ j : Fin N_T, ‖v j‖ ^ 2) := rfl
  rw [keyholeRoundMeasure_def, hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    map_sum_norm_sq_properComplexGaussianMeasure (Fin N_R),
    map_sum_norm_sq_properComplexGaussianMeasure (Fin N_T),
    Fintype.card_fin, Fintype.card_fin]

/-- **Exact probability density function of $X_k = \lVert \mathbf{u}_k \rVert^2
\lVert \mathbf{v}_k \rVert^2$** (Eq. (4)): for $N_T, N_R > 0$, the distribution of `keyholeGain`
under `keyholeRoundMeasure N_T N_R` has Lebesgue density `keyholeGainPDF N_T N_R`. -/
theorem map_keyholeGain_eq_withDensity {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R) :
    (keyholeRoundMeasure N_T N_R).map (fun p ↦ keyholeGain p.1 p.2) =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (keyholeGainPDF N_T N_R x)) := by
  rw [map_keyholeGain_keyholeRoundMeasure hNT hNR,
    map_mul_prod_gammaMeasure (Nat.cast_pos.mpr hNR) (Nat.cast_pos.mpr hNT)]
  congr 1; funext x
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, keyholeGainPDF_eq_meijerG N_T N_R hx, Real.meijerG_two_zero_comm (N_R : ℝ)]
    ring_nf
  · rw [ite_eq_right hx, keyholeGainPDF_of_nonpos N_T N_R (not_lt.mp hx)]

/-- For any random pair $(\mathbf{u}_k, \mathbf{v}_k)$ with law `keyholeRoundMeasure N_T N_R`
($N_T, N_R > 0$), the equivalent channel gain $X_k = \lVert \mathbf{u}_k \rVert^2
\lVert \mathbf{v}_k \rVert^2$ admits a Lebesgue PDF (`HasPDF`) equal a.e. to `keyholeGainPDF`. -/
theorem hasPDF_keyholeGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R)
    {uv : Ω → (Fin N_R → ℂ) × (Fin N_T → ℂ)} (huv : HasLaw uv (keyholeRoundMeasure N_T N_R) P) :
    HasPDF (fun ω ↦ keyholeGain (uv ω).1 (uv ω).2) P ∧
      pdf (fun ω ↦ keyholeGain (uv ω).1 (uv ω).2) P =ᵐ[volume]
        fun x : ℝ ↦ ENNReal.ofReal (keyholeGainPDF N_T N_R x) := by
  have hlaw : HasLaw (fun ω ↦ keyholeGain (uv ω).1 (uv ω).2)
      (volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (keyholeGainPDF N_T N_R x))) P :=
    (HasLaw.mk (measurable_keyholeGain N_T N_R).aemeasurable
      (map_keyholeGain_eq_withDensity hNT hNR)).fun_comp huv
  exact ⟨hasPDF_of_hasLaw_withDensity
      (measurable_keyholeGainPDF N_T N_R).ennreal_ofReal.aemeasurable hlaw,
    pdf_eq_of_hasLaw_withDensity
      (measurable_keyholeGainPDF N_T N_R).ennreal_ofReal.aemeasurable hlaw⟩

/-- Cumulative distribution function $F_{X_k}(x)$ of the equivalent keyhole channel gain
$X_k = \lVert \mathbf{u}_k \rVert^2 \lVert \mathbf{v}_k \rVert^2$. -/
def keyholeGainCDF (N_T N_R : ℕ) (x : ℝ) : ℝ :=
  cdf ((keyholeRoundMeasure N_T N_R).map (fun p ↦ keyholeGain p.1 p.2)) x

/-- Unfolding formula for `keyholeGainCDF`. -/
theorem keyholeGainCDF_def (N_T N_R : ℕ) (x : ℝ) :
    keyholeGainCDF N_T N_R x =
      cdf ((keyholeRoundMeasure N_T N_R).map (fun p ↦ keyholeGain p.1 p.2)) x := by rfl

/-- The pushforward law of `keyholeGain` has null singletons for $N_T, N_R > 0$. -/
theorem nullSingletonClass_map_keyholeGain {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R) :
    NullSingletonClass ((keyholeRoundMeasure N_T N_R).map (fun p ↦ keyholeGain p.1 p.2)) := by
  rw [map_keyholeGain_eq_withDensity hNT hNR]
  infer_instance

/-- Because $X_k$ has an atomless Lebesgue density for $N_T, N_R > 0$, the strict outage probability
$\Pr(X_k < x)$ equals the cumulative distribution function $F_{X_k}(x) = \Pr(X_k \le x)$. -/
theorem measureReal_keyholeGain_lt_eq_keyholeGainCDF {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R)
    (x : ℝ) :
    (keyholeRoundMeasure N_T N_R).real {p | keyholeGain p.1 p.2 < x} =
      keyholeGainCDF N_T N_R x := by
  let μ := (keyholeRoundMeasure N_T N_R).map (fun p ↦ keyholeGain p.1 p.2)
  have _ : NullSingletonClass μ := nullSingletonClass_map_keyholeGain hNT hNR
  have hmap :
      (keyholeRoundMeasure N_T N_R).real {p | keyholeGain p.1 p.2 < x} = μ.real (Iio x) := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply (measurable_keyholeGain N_T N_R) measurableSet_Iio]
    rfl
  rw [hmap, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, keyholeGainCDF_def]

/-- For $x \le 0$, $F_{X_k}(x) = 0$ when $N_T, N_R > 0$. -/
@[simp, grind =]
theorem keyholeGainCDF_of_nonpos {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R)
    {x : ℝ} (hx : x ≤ 0) :
    keyholeGainCDF N_T N_R x = 0 := by
  rw [keyholeGainCDF_def, cdf_eq_real, measureReal_def,
    map_keyholeGain_eq_withDensity hNT hNR, withDensity_apply _ measurableSet_Iic]
  have hzero : ∫⁻ y in Iic x, ENNReal.ofReal (keyholeGainPDF N_T N_R y) = 0 :=
    (setLIntegral_congr_fun measurableSet_Iic fun y hy ↦ by
      simp [keyholeGainPDF_of_nonpos N_T N_R (hy.trans hx)]).trans lintegral_zero
  rw [hzero, ENNReal.toReal_zero]

/-- **Integral representation of the CDF $F_{X_k}(x)$** (Eq. (6)): for $N_T, N_R > 0$ and
$0 \le x$, $F_{X_k}(x) = \int_0^x f_{X_k}(y) \, dy$. -/
theorem keyholeGainCDF_eq_integral {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R)
    {x : ℝ} (hx : 0 ≤ x) :
    keyholeGainCDF N_T N_R x = ∫ y in (0 : ℝ)..x, keyholeGainPDF N_T N_R y := by
  let μ := (keyholeRoundMeasure N_T N_R).map (fun p ↦ keyholeGain p.1 p.2)
  rw [keyholeGainCDF_def, cdf_eq_real, measureReal_def,
    map_keyholeGain_eq_withDensity hNT hNR, withDensity_apply _ measurableSet_Iic,
    intervalIntegral.integral_of_le hx]
  have hzero : ∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (keyholeGainPDF N_T N_R y) = 0 :=
    (setLIntegral_congr_fun measurableSet_Iic fun y hy ↦ by
      simp [keyholeGainPDF_of_nonpos N_T N_R hy]).trans lintegral_zero
  have hsplit : ∫⁻ y in Iic x, ENNReal.ofReal (keyholeGainPDF N_T N_R y) =
      ∫⁻ y in Ioc 0 x, ENNReal.ofReal (keyholeGainPDF N_T N_R y) := by
    rw [← Iic_union_Ioc_eq_Iic hx,
      lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl), hzero, zero_add]
  rw [hsplit, ← integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun y ↦ keyholeGainPDF_nonneg hNT hNR y)
    (measurable_keyholeGainPDF N_T N_R).aestronglyMeasurable.restrict]

/-- **Canonical Meijer $G$-function expression for the CDF $F_{X_k}(x)$** (Eq. (6)):
for $N_T, N_R > 0$ and $0 \le x$,
$F_{X_k}(x) = \int_0^x f_{X_k}(y) \, dy =
\frac{G_{1,3}^{2,1}(1; N_T, N_R, 0 \mid x)}{\Gamma(N_T)\Gamma(N_R)}$. -/
theorem keyholeGainCDF_eq_meijerG {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R)
    {x : ℝ} (hx : 0 ≤ x) :
    keyholeGainCDF N_T N_R x =
      Real.meijerG 2 1 ![1] ![(N_T : ℝ), (N_R : ℝ), 0] x /
        (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ)) := by
  rw [keyholeGainCDF_eq_integral hNT hNR hx,
    ← Real.integral_meijerG_two_zero_div_eq_meijerG_two_one
      (Nat.cast_pos.mpr hNT) (Nat.cast_pos.mpr hNR) hx,
    intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
  rw [keyholeGainPDF_eq_meijerG N_T N_R hy.1]
  ring

/-- Strict positivity of $F_{X_k}(x)$ for $N_T, N_R > 0$ and $x > 0$. -/
theorem keyholeGainCDF_pos {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R) {x : ℝ} (hx : 0 < x) :
    0 < keyholeGainCDF N_T N_R x := by
  rw [keyholeGainCDF_eq_meijerG hNT hNR hx.le]
  exact div_pos (Real.meijerG_two_one_pos (Nat.cast_pos.mpr hNT) (Nat.cast_pos.mpr hNR) hx)
    (mul_pos (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hNT))
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hNR)))

/-- Strict upper bound $F_{X_k}(x) < 1$ for $N_T, N_R > 0$ and every $x \in \mathbb{R}$. -/
theorem keyholeGainCDF_lt_one {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R) (x : ℝ) :
    keyholeGainCDF N_T N_R x < 1 := by
  let μ := (keyholeRoundMeasure N_T N_R).map (fun p ↦ keyholeGain p.1 p.2)
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_keyholeGain N_T N_R).aemeasurable).mpr
      inferInstance
  have hcomp : μ.real (Iic x) + μ.real (Ioi x) = 1 := by
    have hdisj : Disjoint (Iic x) (Ioi x) := Iic_disjoint_Ioi le_rfl
    rw [← measureReal_union hdisj measurableSet_Ioi, Iic_union_Ioi, probReal_univ]
  have htail_pos : 0 < μ.real (Ioi x) := by
    have hpos_enn : 0 < μ (Ioi x) := by
      rw [show μ = volume.withDensity (fun y ↦ ENNReal.ofReal (keyholeGainPDF N_T N_R y)) from
        map_keyholeGain_eq_withDensity hNT hNR, withDensity_apply _ measurableSet_Ioi]
      have hsub : Ioi (max x 0) ⊆ Ioi x := Ioi_subset_Ioi (le_max_left x 0)
      refine lt_of_lt_of_le ?_ (lintegral_mono_set hsub)
      rw [setLIntegral_pos_iff (measurable_keyholeGainPDF N_T N_R).ennreal_ofReal]
      have hsupp : Ioi (max x 0) ⊆
          Function.support (fun y ↦ ENNReal.ofReal (keyholeGainPDF N_T N_R y)) ∩ Ioi (max x 0) :=
        fun y hy ↦ ⟨by
          rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
          exact keyholeGainPDF_pos hNT hNR (lt_of_le_of_lt (le_max_right x 0) hy), hy⟩
      exact lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top) (measure_mono hsupp)
    rw [measureReal_def]
    exact ENNReal.toReal_pos hpos_enn.ne' (measure_ne_top μ (Ioi x))
  rw [keyholeGainCDF_def, cdf_eq_real]
  linarith

/-! ### Exact Outage Probability of $K$-Round Type-I HARQ Aided MIMO-V2V Communications -/

/-- Exact outage probability $P_{\mathrm{out}} = \Pr(I < R)$ of the $K$-round Type-I HARQ aided
MIMO-V2V communication system over independent keyhole channels. -/
def outageProb (N_T N_R K : ℕ) [NeZero K] (γ : Fin K → ℝ) (R : ℝ) : ℝ :=
  (keyholeHARQMeasure N_T N_R K).real
    {ω | accumulatedMutualInfo N_T N_R K γ
      (fun k ↦ keyholeChannelMatrix (ω k).1 (ω k).2) < R}

/-- Unfolding formula for `outageProb`. -/
theorem outageProb_def (N_T N_R K : ℕ) [NeZero K] (γ : Fin K → ℝ) (R : ℝ) :
    outageProb N_T N_R K γ R =
      (keyholeHARQMeasure N_T N_R K).real
        {ω | accumulatedMutualInfo N_T N_R K γ
          (fun k ↦ keyholeChannelMatrix (ω k).1 (ω k).2) < R} := by rfl

/-- General measure-space factorization of the Type-I HARQ outage probability across $K$
independent keyhole transmission rounds (Eq. (3)): for any measurable space $(\Omega, P)$ and
independent rounds $(\mathbf{u}_k, \mathbf{v}_k)$ with law `keyholeRoundMeasure N_T N_R`,
$\Pr(I < R) = \prod_{k=1}^K \Pr(\log_2(1 + \frac{\gamma_k}{N_T} \lVert \mathbf{u}_k \rVert^2
\lVert \mathbf{v}_k \rVert^2) < R) = \prod_{k=1}^K F_{X_k}(\frac{N_T}{\gamma_k}(2^R - 1))$. -/
theorem hasLaw_outageProb_eq_prod_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_T N_R K : ℕ} [NeZero K] (hNT : 0 < N_T) (hNR : 0 < N_R)
    {γ : Fin K → ℝ} (hγ : ∀ k : Fin K, 0 < γ k) (R : ℝ)
    {uv : Fin K → Ω → (Fin N_R → ℂ) × (Fin N_T → ℂ)}
    (hind : iIndepFun uv P)
    (hlaw : ∀ k : Fin K, HasLaw (uv k) (keyholeRoundMeasure N_T N_R) P) :
    P.real {ω | accumulatedMutualInfo N_T N_R K γ
        (fun k ↦ keyholeChannelMatrix (uv k ω).1 (uv k ω).2) < R} =
      ∏ k : Fin K, P.real {ω | Real.logb 2
        (1 + γ k / (N_T : ℝ) * keyholeGain (uv k ω).1 (uv k ω).2) < R} ∧
    P.real {ω | accumulatedMutualInfo N_T N_R K γ
        (fun k ↦ keyholeChannelMatrix (uv k ω).1 (uv k ω).2) < R} =
      ∏ k : Fin K, keyholeGainCDF N_T N_R ((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)) := by
  let f : Fin K → Ω → ℝ := fun k ω ↦
    Real.logb 2 (1 + γ k / (N_T : ℝ) * keyholeGain (uv k ω).1 (uv k ω).2)
  have hset : {ω | accumulatedMutualInfo N_T N_R K γ
      (fun k ↦ keyholeChannelMatrix (uv k ω).1 (uv k ω).2) < R} =
      ⋂ k ∈ (Finset.univ : Finset (Fin K)), f k ⁻¹' Iio R := by
    ext ω
    simp [f, accumulatedMutualInfo_lt_iff]
  have hmeas_round (k : Fin K) :
      Measurable (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦
        Real.logb 2 (1 + γ k / (N_T : ℝ) * keyholeGain p.1 p.2)) := by
    unfold Real.logb
    exact (Real.measurable_log.comp
      (measurable_const.add (measurable_const.mul (measurable_keyholeGain N_T N_R)))).div_const _
  have hind_info : iIndepFun f P :=
    hind.comp (fun k p ↦ Real.logb 2 (1 + γ k / (N_T : ℝ) * keyholeGain p.1 p.2)) hmeas_round
  have hprod : P.real {ω | accumulatedMutualInfo N_T N_R K γ
      (fun k ↦ keyholeChannelMatrix (uv k ω).1 (uv k ω).2) < R} =
      ∏ k : Fin K, P.real {ω | Real.logb 2
        (1 + γ k / (N_T : ℝ) * keyholeGain (uv k ω).1 (uv k ω).2) < R} := by
    rw [hset, measureReal_def,
      hind_info.meas_biInter (S := Finset.univ) (fun k _ ↦
        ⟨Iio R, measurableSet_Iio, rfl⟩),
      ENNReal.toReal_prod]
    rfl
  refine ⟨hprod, hprod.trans <| Finset.prod_congr rfl fun k _ ↦ ?_⟩
  have hthresh : {ω | Real.logb 2 (1 + γ k / (N_T : ℝ) * keyholeGain (uv k ω).1 (uv k ω).2) < R} =
      {ω | keyholeGain (uv k ω).1 (uv k ω).2 < (N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)} := by
    ext ω
    exact logb_two_one_add_div_mul_lt_iff hNT (hγ k) (keyholeGain_nonneg _ _) R
  rw [hthresh,
    (hlaw k).measureReal_eq
      (p := fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦
        keyholeGain p.1 p.2 < (N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1))
      (measurableSet_Iio.preimage (measurable_keyholeGain N_T N_R)),
    measureReal_keyholeGain_lt_eq_keyholeGainCDF hNT hNR]

/-- **Product factorization of the Type-I HARQ outage probability** (Eq. (3)): for
$N_T, N_R, K > 0$ and $\gamma_k > 0$,
$P_{\mathrm{out}} = \prod_{k=1}^K \Pr(\log_2(1 + \frac{\gamma_k}{N_T} \lVert \mathbf{u}_k \rVert^2
\lVert \mathbf{v}_k \rVert^2) < R) = \prod_{k=1}^K F_{X_k}(\frac{N_T}{\gamma_k}(2^R - 1))$. -/
theorem outageProb_eq_prod_round_and_cdf {N_T N_R K : ℕ} [NeZero K]
    (hNT : 0 < N_T) (hNR : 0 < N_R) {γ : Fin K → ℝ} (hγ : ∀ k : Fin K, 0 < γ k) (R : ℝ) :
    outageProb N_T N_R K γ R =
      ∏ k : Fin K, (keyholeHARQMeasure N_T N_R K).real
        {ω | Real.logb 2 (1 + γ k / (N_T : ℝ) * keyholeGain (ω k).1 (ω k).2) < R} ∧
    outageProb N_T N_R K γ R =
      ∏ k : Fin K, keyholeGainCDF N_T N_R ((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)) := by
  rw [outageProb_def]
  exact hasLaw_outageProb_eq_prod_cdf hNT hNR hγ R
    (iIndepFun_pi (μ := fun _ : Fin K ↦ keyholeRoundMeasure N_T N_R) (fun _ ↦ aemeasurable_id))
    (fun k ↦ ⟨(measurable_pi_apply k).aemeasurable,
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin K ↦ keyholeRoundMeasure N_T N_R) k).map_eq⟩)

/-- **Closed-form canonical Meijer $G$-function expression for the Type-I HARQ outage probability**
(Eq. (7)) on an arbitrary probability space $(\Omega, P)$: for $N_T, N_R, K > 0$, $\gamma_k > 0$,
and $R \ge 0$,
$\Pr(I < R) = \frac{1}{(\Gamma(N_T)\Gamma(N_R))^K} \prod_{k=1}^K
G_{1,3}^{2,1}\left(\begin{array}{c} 1 \\ N_T, N_R, 0 \end{array} \middle|
\frac{N_T}{\gamma_k}(2^R - 1)\right)$. -/
theorem hasLaw_outageProb_eq_prod_meijerG {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_T N_R K : ℕ} [NeZero K] (hNT : 0 < N_T) (hNR : 0 < N_R)
    {γ : Fin K → ℝ} (hγ : ∀ k : Fin K, 0 < γ k) {R : ℝ} (hR : 0 ≤ R)
    {uv : Fin K → Ω → (Fin N_R → ℂ) × (Fin N_T → ℂ)}
    (hind : iIndepFun uv P)
    (hlaw : ∀ k : Fin K, HasLaw (uv k) (keyholeRoundMeasure N_T N_R) P) :
    P.real {ω | accumulatedMutualInfo N_T N_R K γ
        (fun k ↦ keyholeChannelMatrix (uv k ω).1 (uv k ω).2) < R} =
      1 / (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ)) ^ K *
        ∏ k : Fin K, Real.meijerG 2 1 ![1] ![(N_T : ℝ), (N_R : ℝ), 0]
          ((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)) := by
  rw [(hasLaw_outageProb_eq_prod_cdf hNT hNR hγ R hind hlaw).2]
  have h2R : 0 ≤ (2 : ℝ) ^ R - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow one_le_two hR)
  have hcongr : (∏ k : Fin K, keyholeGainCDF N_T N_R ((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1))) =
      ∏ k : Fin K, (Real.meijerG 2 1 ![1] ![(N_T : ℝ), (N_R : ℝ), 0]
          ((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)) /
        (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ))) :=
    Finset.prod_congr rfl fun k _ ↦
      keyholeGainCDF_eq_meijerG hNT hNR
        (mul_nonneg (div_nonneg (Nat.cast_nonneg N_T) (hγ k).le) h2R)
  rw [hcongr, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_div_mul_eq_div]

/-- **Closed-form canonical Meijer $G$-function expression for the Type-I HARQ outage probability**
(Eq. (7)): for $N_T, N_R, K > 0$, $\gamma_k > 0$, and $R \ge 0$,
$P_{\mathrm{out}} = \frac{1}{(\Gamma(N_T)\Gamma(N_R))^K} \prod_{k=1}^K
G_{1,3}^{2,1}\left(\begin{array}{c} 1 \\ N_T, N_R, 0 \end{array} \middle|
\frac{N_T}{\gamma_k}(2^R - 1)\right)$. -/
theorem outageProb_eq_prod_meijerG {N_T N_R K : ℕ} [NeZero K]
    (hNT : 0 < N_T) (hNR : 0 < N_R) {γ : Fin K → ℝ} (hγ : ∀ k : Fin K, 0 < γ k)
    {R : ℝ} (hR : 0 ≤ R) :
    outageProb N_T N_R K γ R =
      1 / (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ)) ^ K *
        ∏ k : Fin K, Real.meijerG 2 1 ![1] ![(N_T : ℝ), (N_R : ℝ), 0]
          ((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)) := by
  rw [outageProb_def]
  exact hasLaw_outageProb_eq_prod_meijerG hNT hNR hγ hR
    (iIndepFun_pi (μ := fun _ : Fin K ↦ keyholeRoundMeasure N_T N_R) (fun _ ↦ aemeasurable_id))
    (fun k ↦ ⟨(measurable_pi_apply k).aemeasurable,
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin K ↦ keyholeRoundMeasure N_T N_R) k).map_eq⟩)

end Papers.arxiv_2209_14766
