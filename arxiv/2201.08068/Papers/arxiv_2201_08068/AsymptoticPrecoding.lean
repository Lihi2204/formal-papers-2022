module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Bobrov, Boris Chinyaev, Viktor
   Kuznetsov, Dmitrii Minenkov, Daniil Yudakov, "Power Allocation Algorithms for Massive MIMO
   Systems with Multi-Antenna Users", arXiv:2201.08068 (v4), https://arxiv.org/abs/2201.08068.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2201_08068.PrecodingDetection
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic
import Mathlib.Topology.Instances.Matrix

/-!
# Asymptotic Diagonalization of Precoding and Similarity of Conjugate and MMSE-IRC Detection

Sections 3.1–3.2 of Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Dmitrii Minenkov, and Daniil
Yudakov, *"Power Allocation Algorithms for Massive MIMO Systems with Multi-Antenna Users"*
(`arXiv:2201.08068v4`).

## Source correspondence

- **Definition 2 & Remark 1** (`\label{IRC 1}`, `interacttfssample.tex:325-338, 384-386`):
  `IsAsymptoticDiag`, `isAsymptoticDiag_def`, `isAsymptoticDiag_iff`, `IsAsymptoticDiag.tendsto`,
  `IsAsymptoticDiag.unique`, `IsAsymptoticDiag.eq_mimoPowerMatrix`.
- **Lemma 3** (`\label{lemm inv}`, `\label{epslem}`, `interacttfssample.tex:349-365`):
  `eventually_isUnit_det_add_smul`, `continuousAt_inv_add_smul`,
  `inv_add_smul_sub_firstOrder_isBigO`, `inv_add_smul_sub_inv_isBigO`, `hasDerivAt_inv_add_smul`.
- **ZF, RZF, and ARZF asymptotic diagonalization** (`interacttfssample.tex:367-382`):
  `isAsymptoticDiag_mimoPrecodingZF`, `mimoPrecodingRZF_sub_mimoPrecodingZF_isBigO`,
  `mimoPrecodingRZF_isBigO_one`, `isAsymptoticDiag_mimoPrecodingRZF`,
  `mimoPrecodingARZF_sub_mimoPrecodingZF_isBigO`, `mimoPrecodingARZF_isBigO_one`,
  `isAsymptoticDiag_mimoPrecodingARZF`.
- **Lemma 4** (`\label{lemma_conj_det}`, `\label{IRC 4}`, `\label{model_conj}`,
  `interacttfssample.tex:393-420`): `MimoUserSVD.eq_detectionConjugate_iff`,
  `MimoChannelDecomposition.blockDiagonal'_mul_H_eq_iff`,
  `MimoChannelDecomposition.blockDiagonal'_eq_detectionConjugate_iff`,
  `MimoChannelDecomposition.mimoReceivedVector_detectionConjugate`,
  `MimoChannelDecomposition.mimoReceivedVector_detectionConjugate_zf`.
- **Theorem 5 & Remarks 2–3** (`\label{IRC 2}`, `interacttfssample.tex:424-461`):
  `MimoChannelDecomposition.mul_conjTranspose_tildeV_sub_isBigO`,
  `MimoChannelDecomposition.isUnit_det_H_mul_cov_of_fullLayers`,
  `MimoChannelDecomposition.mimoDetectionIRC_sub_detectionConjugate_isBigO`,
  `MimoChannelDecomposition.mimoDetectionIRC_sub_detectionConjugate_isBigO_of_fullLayers`,
  `MimoChannelDecomposition.tendsto_mimoDetectionIRC_detectionConjugate`,
  `MimoChannelDecomposition.mimoDetectionIRC_zf_zero_eq_detectionConjugate`,
  `MimoChannelDecomposition.mimoDetectionIRC_zf_zero_eq_detectionConjugate_of_fullLayers`,
  `MimoChannelDecomposition.mimoDetectionMMSE_zf_zero_eq_detectionConjugate`,
  `MimoUserSVD.H_eq_tildeU_conjTranspose_mul_tildeS_mul_tildeV`.
-/

public section

open Filter Topology Asymptotics
open scoped Matrix BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2201_08068

/-! ### 1. Asymptotic Diagonalization Property -/

private lemma tendsto_of_sub_isBigO_id {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a : E}
    (h : (fun lam : ℝ ↦ f lam - a) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam)) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  have hAdd := (h.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).add
    (tendsto_const_nhds (x := a))
  rw [zero_add] at hAdd; exact hAdd.congr fun _ ↦ sub_add_cancel _ _

private lemma isBigO_one_of_sub_isBigO_id {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a : E}
    (h : (fun lam : ℝ ↦ f lam - a) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam)) :
    f =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  ((h.trans ((tendsto_id.mono_left nhdsWithin_le_nhds).isBigO_one ℝ)).add
    (isBigO_const_one ℝ a (𝓝[>] (0 : ℝ)))).congr_left fun _ ↦ sub_add_cancel _ _

/-- Asymptotic diagonalization of $\widetilde{\bm V}$ by $\bm W(\lambda)$ toward $\bm P$:
$\widetilde{\bm V} \bm W(\lambda) - \bm P = \mathcal{O}(\lambda)$ as $\lambda \to 0^+$. -/
def IsAsymptoticDiag {ιL : Type*} [Fintype ιL] {T : ℕ} (V : Matrix ιL (Fin T) ℂ)
    (W : ℝ → Matrix (Fin T) ιL ℂ) (P : Matrix ιL ιL ℂ) : Prop :=
  (fun lam : ℝ ↦ V * W lam - P) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam)

theorem isAsymptoticDiag_def {ιL : Type*} [Fintype ιL] {T : ℕ} (V : Matrix ιL (Fin T) ℂ)
    (W : ℝ → Matrix (Fin T) ιL ℂ) (P : Matrix ιL ιL ℂ) : IsAsymptoticDiag V W P =
      ((fun lam : ℝ ↦ V * W lam - P) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam)) := by rfl

@[simp, grind =]
theorem isAsymptoticDiag_iff {ιL : Type*} [Fintype ιL] {T : ℕ} (V : Matrix ιL (Fin T) ℂ)
    (W : ℝ → Matrix (Fin T) ιL ℂ) (P : Matrix ιL ιL ℂ) : IsAsymptoticDiag V W P ↔
      (fun lam : ℝ ↦ V * W lam - P) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) := by rfl

/-- Asymptotic diagonalization implies $\widetilde{\bm V} \bm W(\lambda) \to \bm P$. -/
theorem IsAsymptoticDiag.tendsto {ιL : Type*} [Fintype ιL] {T : ℕ} {V : Matrix ιL (Fin T) ℂ}
    {W : ℝ → Matrix (Fin T) ιL ℂ} {P : Matrix ιL ιL ℂ} (h : IsAsymptoticDiag V W P) :
    Tendsto (fun lam : ℝ ↦ V * W lam) (𝓝[>] (0 : ℝ)) (𝓝 P) := tendsto_of_sub_isBigO_id h

/-- Uniqueness of the asymptotic diagonalization target matrix $\bm P$ as $\lambda \to 0^+$. -/
theorem IsAsymptoticDiag.unique {ιL : Type*} [Fintype ιL] {T : ℕ} {V : Matrix ιL (Fin T) ℂ}
    {W : ℝ → Matrix (Fin T) ιL ℂ} {P₁ P₂ : Matrix ιL ιL ℂ}
    (h₁ : IsAsymptoticDiag V W P₁) (h₂ : IsAsymptoticDiag V W P₂) : P₁ = P₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- Coincidence of an asymptotic diagonalization target $\bm P$ with `mimoPowerMatrix p`. -/
theorem IsAsymptoticDiag.eq_mimoPowerMatrix {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    {V : Matrix ιL (Fin T) ℂ} {W : ℝ → Matrix (Fin T) ιL ℂ} {P : Matrix ιL ιL ℂ} {p : ιL → ℝ}
    (hP : IsAsymptoticDiag V W P) (hp : IsAsymptoticDiag V W (mimoPowerMatrix p)) :
    P = mimoPowerMatrix p := hP.unique hp

/-! ### 2. Perturbed Matrix Inverse Expansion -/

private lemma continuous_add_complex_smul {m n : Type*} (M N : Matrix m n ℂ) :
    Continuous (fun lam : ℝ ↦ M + (lam : ℂ) • N) :=
  continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

private lemma continuousAt_complex_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M.det) :
    ContinuousAt (Inv.inv : Matrix n n ℂ → Matrix n n ℂ) M := by
  refine continuousAt_matrix_inv M ?_
  rw [show Ring.inverse = (Inv.inv : ℂ → ℂ) from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ hM.ne_zero

private lemma matrix_mul_isBigO {α l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {flt : Filter α} {A : α → Matrix l m ℂ} {B : α → Matrix m n ℂ} {g₁ g₂ : α → ℝ}
    (hA : A =O[flt] g₁) (hB : B =O[flt] g₂) :
    (fun x ↦ A x * B x) =O[flt] (fun x ↦ g₁ x * g₂ x) := by
  rcases hA.exists_nonneg with ⟨C₁, hC₁, hABound⟩; rcases hB.exists_nonneg with ⟨C₂, _, hBBound⟩
  refine IsBigO.of_bound (C₁ * C₂) ?_
  filter_upwards [hABound.bound, hBBound.bound] with x hxA hxB
  calc ‖A x * B x‖ ≤ ‖A x‖ * ‖B x‖ := Matrix.frobenius_norm_mul (A x) (B x)
    _ ≤ (C₁ * ‖g₁ x‖) * (C₂ * ‖g₂ x‖) :=
      mul_le_mul hxA hxB (norm_nonneg _) (mul_nonneg hC₁ (norm_nonneg _))
    _ = (C₁ * C₂) * ‖g₁ x * g₂ x‖ := by rw [norm_mul]; ring

private lemma const_mul_matrix_isBigO {α l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {flt : Filter α} (A : Matrix l m ℂ) {B : α → Matrix m n ℂ} {g : α → ℝ} (hB : B =O[flt] g) :
    (fun x ↦ A * B x) =O[flt] g := by simpa using matrix_mul_isBigO (isBigO_const_one ℝ A flt) hB

private lemma matrix_mul_const_isBigO {α l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {flt : Filter α} {A : α → Matrix l m ℂ} (B : Matrix m n ℂ) {g : α → ℝ} (hA : A =O[flt] g) :
    (fun x ↦ A x * B) =O[flt] g := by simpa using matrix_mul_isBigO hA (isBigO_const_one ℝ B flt)

private lemma conjTranspose_matrix_isBigO {α m n : Type*} [Fintype m] [Fintype n]
    {flt : Filter α} {A : α → Matrix m n ℂ} {g : α → ℝ} (hA : A =O[flt] g) :
    (fun x ↦ (A x)ᴴ) =O[flt] g := by
  rcases hA.exists_nonneg with ⟨C, _, hBound⟩; refine IsBigO.of_bound C ?_
  filter_upwards [hBound.bound] with x hx; rwa [Matrix.frobenius_norm_conjTranspose]

private lemma complex_smul_const_isBigO_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E) : (fun lam : ℝ ↦ (lam : ℂ) • A) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) := by
  have hScal : (fun lam : ℝ ↦ (lam : ℂ)) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by simp)
  simpa using hScal.smul (isBigO_const_one ℝ A (𝓝[>] (0 : ℝ)))

private lemma resolvent_secondOrder_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M.det) (N : Matrix n n ℂ) {lam : ℝ}
    (hlam : IsUnit (M + (lam : ℂ) • N).det) :
    (M + (lam : ℂ) • N)⁻¹ - (M⁻¹ - (lam : ℂ) • (M⁻¹ * N * M⁻¹)) =
      ((lam : ℂ) ^ 2) • ((M + (lam : ℂ) • N)⁻¹ * (N * M⁻¹ * N * M⁻¹)) := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hCancel : M * (M⁻¹ * N * M⁻¹) = N * M⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMM, Matrix.one_mul]
  have hProd : (M + (lam : ℂ) • N) * (M⁻¹ - (lam : ℂ) • (M⁻¹ * N * M⁻¹)) =
      1 - ((lam : ℂ) ^ 2) • (N * M⁻¹ * N * M⁻¹) := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, hMM, hCancel, ← sq]
    simp only [Matrix.mul_assoc]; abel
  have hLeft := congrArg ((M + (lam : ℂ) • N)⁻¹ * ·) hProd
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hlam, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at hLeft
  rw [hLeft]; abel

/-- Invertibility of $\det(\bm M + \lambda \bm N)$ for $\lambda \in \mathbb{R}$ near $0$ when
$\det \bm M$ is a unit. -/
theorem eventually_isUnit_det_add_smul {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : IsUnit M.det) (N : Matrix n n ℂ) :
    ∀ᶠ lam : ℝ in 𝓝 (0 : ℝ), IsUnit (M + (lam : ℂ) • N).det := by
  have hAtZero := (continuous_add_complex_smul M N).matrix_det.continuousAt (x := (0 : ℝ))
  have hMem : (M + ((0 : ℝ) : ℂ) • N).det ∈ {z : ℂ | z ≠ 0} := by simpa using hM.ne_zero
  filter_upwards [hAtZero.preimage_mem_nhds (isOpen_ne.mem_nhds hMem)] with _ hlam
  exact isUnit_iff_ne_zero.mpr hlam

/-- Continuity of $\lambda \mapsto (\bm M + \lambda \bm N)^{-1}$ at $\lambda = 0$ when
$\det \bm M$ is a unit. -/
theorem continuousAt_inv_add_smul {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : IsUnit M.det) (N : Matrix n n ℂ) :
    ContinuousAt (fun lam : ℝ ↦ (M + (lam : ℂ) • N)⁻¹) (0 : ℝ) :=
  ContinuousAt.comp (by simpa using continuousAt_complex_matrix_inv hM)
    (continuous_add_complex_smul M N).continuousAt

private lemma inv_add_smul_secondOrder_nhds {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M.det) (N : Matrix n n ℂ) :
    (fun lam : ℝ ↦ (M + (lam : ℂ) • N)⁻¹ - (M⁻¹ - (lam : ℂ) • (M⁻¹ * N * M⁻¹)))
      =O[𝓝 (0 : ℝ)] (fun lam : ℝ ↦ lam ^ 2) := by
  refine EventuallyEq.trans_isBigO ((eventually_isUnit_det_add_smul hM N).mono
    fun _ hlam ↦ resolvent_secondOrder_eq hM N hlam) ?_
  have hScal : (fun lam : ℝ ↦ (lam : ℂ) ^ 2) =O[𝓝 (0 : ℝ)] (fun lam : ℝ ↦ lam ^ 2) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by simp)
  simpa using hScal.smul (matrix_mul_const_isBigO (N * M⁻¹ * N * M⁻¹)
    ((continuousAt_inv_add_smul hM N).tendsto.isBigO_one ℝ))

/-- Second-order resolvent expansion: $(\bm M + \lambda \bm N)^{-1} -
(\bm M^{-1} - \lambda \bm M^{-1} \bm N \bm M^{-1}) = \mathcal{O}(\lambda^2)$ as
$\lambda \to 0^+$. -/
theorem inv_add_smul_sub_firstOrder_isBigO {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M.det) (N : Matrix n n ℂ) :
    (fun lam : ℝ ↦ (M + (lam : ℂ) • N)⁻¹ - (M⁻¹ - (lam : ℂ) • (M⁻¹ * N * M⁻¹)))
      =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ 2) :=
  (inv_add_smul_secondOrder_nhds hM N).mono nhdsWithin_le_nhds

/-- First-order resolvent expansion $(\bm M + \lambda \bm N)^{-1} - \bm M^{-1} =
\mathcal{O}(\lambda)$ as $\lambda \to 0^+$. -/
theorem inv_add_smul_sub_inv_isBigO {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : IsUnit M.det) (N : Matrix n n ℂ) :
    (fun lam : ℝ ↦ (M + (lam : ℂ) • N)⁻¹ - M⁻¹) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) := by
  have hSecond := (inv_add_smul_sub_firstOrder_isBigO hM N).trans
    (((isLittleO_pow_id (𝕜 := ℝ) (by norm_num)).mono nhdsWithin_le_nhds).isBigO)
  exact (hSecond.sub (complex_smul_const_isBigO_id (M⁻¹ * N * M⁻¹))).congr'
    (Eventually.of_forall fun _ ↦ by abel_nf) EventuallyEq.rfl

/-- Derivative of $\bm F(\lambda) = (\bm M + \lambda \bm N)^{-1}$ at $\lambda = 0$:
$\bm F'(0) = -\bm M^{-1} \bm N \bm M^{-1}$. -/
theorem hasDerivAt_inv_add_smul {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : IsUnit M.det) (N : Matrix n n ℂ) :
    HasDerivAt (fun lam : ℝ ↦ (M + (lam : ℂ) • N)⁻¹) (-(M⁻¹ * N * M⁻¹)) (0 : ℝ) := by
  refine HasDerivAt.of_isLittleO (((inv_add_smul_secondOrder_nhds hM N).trans_isLittleO
    (isLittleO_pow_id (𝕜 := ℝ) (by norm_num))).congr' (Eventually.of_forall fun lam ↦ ?_)
    (Eventually.of_forall fun lam ↦ (sub_zero lam).symm))
  have hSmul : (lam : ℝ) • (-(M⁻¹ * N * M⁻¹)) = -((lam : ℂ) • (M⁻¹ * N * M⁻¹)) := by
    ext i j; simp [Complex.real_smul]
  simp only [Complex.ofReal_zero, zero_smul, add_zero, sub_zero, hSmul]; abel

/-! ### 3. ZF, RZF, and ARZF Satisfy Asymptotic Diagonalization -/

section PrecodingAsymptotics

variable {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}

private lemma precoding_reg_sub_zf_isBigO {V : Matrix ιL (Fin T) ℂ} (hV : IsUnit (V * Vᴴ).det)
    (R P : Matrix ιL ιL ℂ) :
    (fun lam : ℝ ↦ Vᴴ * (V * Vᴴ + (lam : ℂ) • R)⁻¹ * P - mimoPrecodingZF V P)
      =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) := by
  refine (matrix_mul_const_isBigO P
    (const_mul_matrix_isBigO Vᴴ (inv_add_smul_sub_inv_isBigO hV R))).congr' ?_ EventuallyEq.rfl
  filter_upwards with _
  rw [mimoPrecodingZF_def, mimoRightPseudoinv_def, Matrix.mul_sub, Matrix.sub_mul]

private lemma isAsymptoticDiag_of_sub_zf_isBigO {V : Matrix ιL (Fin T) ℂ} (hV : IsUnit (V * Vᴴ).det)
    {W : ℝ → Matrix (Fin T) ιL ℂ} {P : Matrix ιL ιL ℂ}
    (hW : (fun lam : ℝ ↦ W lam - mimoPrecodingZF V P) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam)) :
    IsAsymptoticDiag V W P :=
  isAsymptoticDiag_iff _ _ _ |>.mpr <| (const_mul_matrix_isBigO V hW).congr_left
    fun _ ↦ by rw [Matrix.mul_sub, mul_mimoPrecodingZF hV P]

/-- Zero-Forcing precoding $\bm W_{\mathrm{ZF}}$ satisfies asymptotic diagonalization when
$\det(\widetilde{\bm V} \widetilde{\bm V}^{\mathrm{H}})$ is a unit. -/
theorem isAsymptoticDiag_mimoPrecodingZF {V : Matrix ιL (Fin T) ℂ} (hV : IsUnit (V * Vᴴ).det)
    (P : Matrix ιL ιL ℂ) : IsAsymptoticDiag V (fun _ : ℝ ↦ mimoPrecodingZF V P) P :=
  isAsymptoticDiag_of_sub_zf_isBigO hV <|
    (isBigO_zero _ _).congr_left fun _ ↦ (sub_self _).symm

/-- First-order convergence $\bm W_{\mathrm{RZF}}(\lambda) - \bm W_{\mathrm{ZF}} =
\mathcal{O}(\lambda)$ as $\lambda \to 0^+$. -/
theorem mimoPrecodingRZF_sub_mimoPrecodingZF_isBigO {V : Matrix ιL (Fin T) ℂ}
    (hV : IsUnit (V * Vᴴ).det) (P : Matrix ιL ιL ℂ) :
    (fun lam : ℝ ↦ mimoPrecodingRZF V (lam : ℂ) P - mimoPrecodingZF V P)
      =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) := by
  simpa only [mimoPrecodingRZF_def, mimoBasePrecodingRZF_def] using
    precoding_reg_sub_zf_isBigO hV 1 P

/-- Boundedness $\bm W_{\mathrm{RZF}}(\lambda) = \mathcal{O}(1)$ as $\lambda \to 0^+$. -/
theorem mimoPrecodingRZF_isBigO_one {V : Matrix ιL (Fin T) ℂ} (hV : IsUnit (V * Vᴴ).det)
    (P : Matrix ιL ιL ℂ) :
    (fun lam : ℝ ↦ mimoPrecodingRZF V (lam : ℂ) P) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  isBigO_one_of_sub_isBigO_id (mimoPrecodingRZF_sub_mimoPrecodingZF_isBigO hV P)

/-- Regularized Zero-Forcing precoding $\bm W_{\mathrm{RZF}}(\lambda)$ satisfies asymptotic
diagonalization when $\det(\widetilde{\bm V} \widetilde{\bm V}^{\mathrm{H}})$ is a unit. -/
theorem isAsymptoticDiag_mimoPrecodingRZF {V : Matrix ιL (Fin T) ℂ} (hV : IsUnit (V * Vᴴ).det)
    (P : Matrix ιL ιL ℂ) : IsAsymptoticDiag V (fun lam : ℝ ↦ mimoPrecodingRZF V (lam : ℂ) P) P :=
  isAsymptoticDiag_of_sub_zf_isBigO hV (mimoPrecodingRZF_sub_mimoPrecodingZF_isBigO hV P)

/-- First-order convergence $\bm W_{\mathrm{ARZF}}(\lambda) - \bm W_{\mathrm{ZF}} =
\mathcal{O}(\lambda)$ as $\lambda \to 0^+$. -/
theorem mimoPrecodingARZF_sub_mimoPrecodingZF_isBigO {V : Matrix ιL (Fin T) ℂ}
    (hV : IsUnit (V * Vᴴ).det) (S P : Matrix ιL ιL ℂ) :
    (fun lam : ℝ ↦ mimoPrecodingARZF V S (lam : ℂ) P - mimoPrecodingZF V P)
      =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) := by
  simpa only [mimoPrecodingARZF_def, mimoBasePrecodingARZF_def] using
    precoding_reg_sub_zf_isBigO hV ((S ^ 2)⁻¹) P

/-- Boundedness $\bm W_{\mathrm{ARZF}}(\lambda) = \mathcal{O}(1)$ as $\lambda \to 0^+$. -/
theorem mimoPrecodingARZF_isBigO_one {V : Matrix ιL (Fin T) ℂ} (hV : IsUnit (V * Vᴴ).det)
    (S P : Matrix ιL ιL ℂ) :
    (fun lam : ℝ ↦ mimoPrecodingARZF V S (lam : ℂ) P) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  isBigO_one_of_sub_isBigO_id (mimoPrecodingARZF_sub_mimoPrecodingZF_isBigO hV S P)

/-- Adaptive Regularized Zero-Forcing precoding $\bm W_{\mathrm{ARZF}}(\lambda)$ satisfies
asymptotic diagonalization when $\det(\widetilde{\bm V} \widetilde{\bm V}^{\mathrm{H}})$ is a
unit. -/
theorem isAsymptoticDiag_mimoPrecodingARZF {V : Matrix ιL (Fin T) ℂ} (hV : IsUnit (V * Vᴴ).det)
    (S P : Matrix ιL ιL ℂ) :
    IsAsymptoticDiag V (fun lam : ℝ ↦ mimoPrecodingARZF V S (lam : ℂ) P) P :=
  isAsymptoticDiag_of_sub_zf_isBigO hV (mimoPrecodingARZF_sub_mimoPrecodingZF_isBigO hV S P)

end PrecodingAsymptotics

/-! ### 4. Characterization of Conjugate Detection and Channel Model -/

/-- Per-user characterization of Conjugate Detection: $\bm G_k = \bm G_k^C$ holds iff
$\bm G_k \bm H_k = \bm P_k^{-1} \widetilde{\bm V}_k$. -/
theorem MimoUserSVD.eq_detectionConjugate_iff {R_k L_k T : ℕ} (u : MimoUserSVD R_k T)
    (hL : L_k ≤ R_k) (P_k : Matrix (Fin L_k) (Fin L_k) ℂ) (G_k : Matrix (Fin L_k) (Fin R_k) ℂ) :
    G_k = u.detectionConjugate hL P_k ↔ G_k * u.H = P_k⁻¹ * u.tildeV hL := by
  rw [← u.mul_H_inj G_k (u.detectionConjugate hL P_k), u.detectionConjugate_mul_H hL]

namespace MimoChannelDecomposition

variable {K T : ℕ} {R L : Fin K → ℕ} (d : MimoChannelDecomposition K T R)
  (hL : ∀ k : Fin K, L k ≤ R k)

local notation "LayerIdx" n:arg => Σ k : Fin K, Fin (n k)

/-- Equivalence between $\mathrm{bdiag}(\bm G) \bm H = \mathrm{bdiag}(\bm P^{-1}) \widetilde{\bm V}$
and $\forall k,\, \bm G_k \bm H_k = \bm P_k^{-1} \widetilde{\bm V}_k$. -/
theorem blockDiagonal'_mul_H_eq_iff (P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (L k)) ℂ)
    (G : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (R k)) ℂ) :
    Matrix.blockDiagonal' G * d.H = Matrix.blockDiagonal' (fun k ↦ (P k)⁻¹) * d.tildeV hL ↔
      ∀ k : Fin K, G k * (d.user k).H = (P k)⁻¹ * (d.user k).tildeV (hL k) := by
  constructor
  · intro hGlobal k; ext l t
    simpa [H_def, tildeV_def, blockDiagonal'_mul_mimoStackRows] using
      congrFun (congrFun hGlobal ⟨k, l⟩) t
  · intro hPerUser
    rw [H_def, tildeV_def, blockDiagonal'_mul_mimoStackRows, blockDiagonal'_mul_mimoStackRows]
    ext ⟨k, l⟩ t; simp [hPerUser k]

/-- Block-diagonal characterization of Conjugate Detection: $\mathrm{bdiag}(\bm G) = \bm G^C$ iff
$\mathrm{bdiag}(\bm G) \bm H = \mathrm{bdiag}(\bm P^{-1}) \widetilde{\bm V}$. -/
theorem blockDiagonal'_eq_detectionConjugate_iff
    (P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (L k)) ℂ)
    (G : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (R k)) ℂ) :
    Matrix.blockDiagonal' G = d.detectionConjugate hL P ↔
      Matrix.blockDiagonal' G * d.H =
        Matrix.blockDiagonal' (fun k ↦ (P k)⁻¹) * d.tildeV hL := by
  rw [d.blockDiagonal'_mul_H_eq_iff hL P G]; constructor
  · intro hEq k
    have hGk : G k = (d.user k).detectionConjugate (hL k) (P k) := by
      ext l r; simpa [d.detectionConjugate_def hL P] using congrFun (congrFun hEq ⟨k, l⟩) ⟨k, r⟩
    rw [hGk, (d.user k).detectionConjugate_mul_H (hL k)]
  · intro hPerUser; rw [d.detectionConjugate_def hL P]; ext ⟨k₁, l⟩ ⟨k₂, r⟩
    by_cases hk : k₁ = k₂
    · subst hk
      simp [(d.user k₁).eq_detectionConjugate_iff (hL k₁) (P k₁) (G k₁) |>.mpr (hPerUser k₁)]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk, Matrix.blockDiagonal'_apply_ne _ _ _ hk]

/-- Simplified multi-user received vector under Conjugate Detection:
$\bm r = (\bm P^{-1} \widetilde{\bm V} \bm W) \bm x + (\bm P^{-1} \widetilde{\bm S}^{-1}
\widetilde{\bm U}) \bm n$. -/
theorem mimoReceivedVector_detectionConjugate (P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (L k)) ℂ)
    (W : Matrix (Fin T) (LayerIdx L) ℂ) (x : LayerIdx L → ℂ) (n : LayerIdx R → ℂ) :
    mimoReceivedVector (d.detectionConjugate hL P) d.H W x n =
      (Matrix.blockDiagonal' (fun k ↦ (P k)⁻¹) * d.tildeV hL * W).mulVec x +
        (Matrix.blockDiagonal' (fun k ↦ (P k)⁻¹) * d.tildeSInv hL * d.tildeU hL).mulVec n := by
  rw [mimoReceivedVector_eq, d.detectionConjugate_mul_H hL]; congr 2
  rw [d.detectionConjugate_def hL P, d.tildeSInv_def hL, d.tildeU_def hL,
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  ext ⟨k₁, l⟩ ⟨k₂, r⟩; by_cases hk : k₁ = k₂
  · subst hk
    simp [MimoUserSVD.detectionConjugate_def, MimoUserSVD.conjugateBase_def, Matrix.mul_assoc]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk, Matrix.blockDiagonal'_apply_ne _ _ _ hk]

/-- Under Conjugate Detection and ZF precoding with invertible
$\widetilde{\bm V} \widetilde{\bm V}^{\mathrm{H}}$ and $\bm P_k$,
$\bm r = \bm x + (\bm P^{-1} \widetilde{\bm S}^{-1} \widetilde{\bm U}) \bm n$. -/
theorem mimoReceivedVector_detectionConjugate_zf (P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (L k)) ℂ)
    (hV : IsUnit (d.tildeV hL * (d.tildeV hL)ᴴ).det) (hP : ∀ k : Fin K, IsUnit (P k).det)
    (x : LayerIdx L → ℂ) (n : LayerIdx R → ℂ) :
    mimoReceivedVector (d.detectionConjugate hL P) d.H
        (mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P)) x n =
      x + (Matrix.blockDiagonal' (fun k ↦ (P k)⁻¹) * d.tildeSInv hL * d.tildeU hL).mulVec n := by
  rw [d.mimoReceivedVector_detectionConjugate hL P, Matrix.mul_assoc,
    mul_mimoPrecodingZF hV (Matrix.blockDiagonal' P), ← Matrix.blockDiagonal'_mul]
  have hOne : Matrix.blockDiagonal' (fun k ↦ (P k)⁻¹ * P k) = 1 := by
    simp_rw [fun k ↦ Matrix.nonsing_inv_mul (P k) (hP k)]
    exact Matrix.blockDiagonal'_one
  rw [hOne, Matrix.one_mulVec]

/-! ### 5. Asymptotic Equivalence of MMSE-IRC and Conjugate Detection -/

private def userLayerProj (k : Fin K) : Matrix (Fin (L k)) (LayerIdx L) ℂ :=
  (1 : Matrix (LayerIdx L) _ ℂ).submatrix (fun l ↦ ⟨k, l⟩) id

private lemma mul_userLayerProj_conjTranspose (W : Matrix (Fin T) (LayerIdx L) ℂ) (k : Fin K) :
    W * (userLayerProj k)ᴴ = mimoUserCols W k := by
  ext t l; simp [userLayerProj, Matrix.mul_apply, Matrix.one_apply]

private lemma userLayerProj_mul_tildeV (k : Fin K) :
    userLayerProj k * d.tildeV hL = (d.user k).tildeV (hL k) := by
  ext l t; simp [userLayerProj, Matrix.mul_apply, Matrix.one_apply, tildeV_def]

private lemma blockDiagonal'_mul_userLayerProj_conjTranspose
    (Q : ∀ k' : Fin K, Matrix (Fin (L k')) (Fin (L k')) ℂ) (k : Fin K) :
    Matrix.blockDiagonal' Q * (userLayerProj k)ᴴ = (userLayerProj k)ᴴ * Q k := by
  ext ⟨k', l'⟩ l; by_cases hk : k' = k
  · subst hk; simp [userLayerProj, Matrix.mul_apply, Matrix.one_apply]
  · simpa [userLayerProj, Matrix.mul_apply, Matrix.one_apply, hk] using
      Matrix.blockDiagonal'_apply_ne _ _ _ hk

private lemma userLayerProj_mul_blockDiagonal'
    (Q : ∀ k' : Fin K, Matrix (Fin (L k')) (Fin (L k')) ℂ) (k : Fin K) :
    userLayerProj k * Matrix.blockDiagonal' Q = Q k * userLayerProj k := by
  simpa [Matrix.conjTranspose_mul, Matrix.blockDiagonal'_conjTranspose] using
    congrArg Matrix.conjTranspose
      (blockDiagonal'_mul_userLayerProj_conjTranspose (fun k' ↦ (Q k')ᴴ) k)

private lemma userLayerProj_mul_conjTranspose (k : Fin K) :
    userLayerProj (L := L) k * (userLayerProj (L := L) k)ᴴ = 1 := by
  ext l₁ l₂; simp [userLayerProj, Matrix.mul_apply, Matrix.one_apply]

private lemma irc_numerator_sub_eq {k : Fin K} (u : MimoUserSVD (R k) T) (hLk : L k ≤ R k)
    {P_k : Matrix (Fin (L k)) (Fin (L k)) ℂ} (hPk : IsUnit P_k.det)
    (W_lam : Matrix (Fin T) (LayerIdx L) ℂ) (lam : ℂ) :
    (u.H * mimoUserCols W_lam k)ᴴ -
        u.detectionConjugate hLk P_k * ((u.H * W_lam) * (u.H * W_lam)ᴴ + lam • 1) =
      -P_k⁻¹ * (W_lam * W_lamᴴ * (u.tildeV hLk)ᴴ - mimoUserCols W_lam k * P_kᴴ)ᴴ * u.Hᴴ -
        lam • u.detectionConjugate hLk P_k := by
  have hGCM : u.detectionConjugate hLk P_k * ((u.H * W_lam) * (u.H * W_lam)ᴴ) =
      P_k⁻¹ * u.tildeV hLk * W_lam * W_lamᴴ * u.Hᴴ := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      u.detectionConjugate_mul_H hLk]
  have hAdj : (W_lam * W_lamᴴ * (u.tildeV hLk)ᴴ - mimoUserCols W_lam k * P_kᴴ)ᴴ =
      u.tildeV hLk * W_lam * W_lamᴴ - P_k * (mimoUserCols W_lam k)ᴴ := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hPinvWk :
      P_k⁻¹ * (P_k * (mimoUserCols W_lam k)ᴴ) * u.Hᴴ = (u.H * mimoUserCols W_lam k)ᴴ := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P_k hPk, Matrix.one_mul,
      Matrix.conjTranspose_mul]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hGCM, hAdj, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.mul_sub, Matrix.sub_mul, hPinvWk]
  simp only [Matrix.mul_assoc]; abel

/-- Asymptotic diagonalization consequence: when $\widetilde{\bm V} \bm W(\lambda) -
\mathrm{bdiag}(\bm P) = \mathcal{O}(\lambda)$, $\bm P_k^{\mathrm{H}} = \bm P_k$, and
$\bm W(\lambda) = \mathcal{O}(1)$, $\bm W(\lambda) \bm W(\lambda)^{\mathrm{H}}
\widetilde{\bm V}_k^{\mathrm{H}} - \bm W_k(\lambda) \bm P_k = \mathcal{O}(\lambda)$. -/
theorem mul_conjTranspose_tildeV_sub_isBigO {W : ℝ → Matrix (Fin T) (LayerIdx L) ℂ}
    {P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (L k)) ℂ}
    (hDiag : IsAsymptoticDiag (d.tildeV hL) W (Matrix.blockDiagonal' P))
    (hBounded : W =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ))) (k : Fin K) (hPk : (P k)ᴴ = P k) :
    (fun lam : ℝ ↦ W lam * (W lam)ᴴ * ((d.user k).tildeV (hL k))ᴴ - mimoUserCols (W lam) k * P k)
      =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) := by
  have hBlock := matrix_mul_const_isBigO (userLayerProj (L := L) k)ᴴ
    (conjTranspose_matrix_isBigO (isAsymptoticDiag_iff _ _ _ |>.mp hDiag))
  have hProd : (fun lam : ℝ ↦
      W lam * ((d.tildeV hL * W lam - Matrix.blockDiagonal' P)ᴴ * (userLayerProj (L := L) k)ᴴ))
      =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) := by simpa using matrix_mul_isBigO hBounded hBlock
  refine (hProd.congr_left fun lam ↦ ?_)
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul, d.userLayerProj_mul_tildeV hL k,
    Matrix.blockDiagonal'_conjTranspose, blockDiagonal'_mul_userLayerProj_conjTranspose,
    hPk, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_userLayerProj_conjTranspose]

/-- When $L_k = R_k$, invertibility of $(\bm H_k \bm W_0)(\bm H_k \bm W_0)^{\mathrm{H}}$ follows
automatically from $\widetilde{\bm V} \bm W_0 = \mathrm{bdiag}(\bm P)$ and $\det \bm P_k \ne 0$. -/
theorem isUnit_det_H_mul_cov_of_fullLayers {W₀ : Matrix (Fin T) (LayerIdx L) ℂ}
    {P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (L k)) ℂ}
    (hVW₀ : d.tildeV hL * W₀ = Matrix.blockDiagonal' P)
    (k : Fin K) (hFull : L k = R k) (hPk : IsUnit (P k).det) :
    IsUnit (((d.user k).H * W₀) * ((d.user k).H * W₀)ᴴ).det := by
  let u := d.user k; let e : Fin (L k) ≃ Fin (R k) := finCongr hFull
  have hGramV : (u.tildeV (hL k) * W₀) * (u.tildeV (hL k) * W₀)ᴴ = P k * (P k)ᴴ := by
    have hVkW₀ : u.tildeV (hL k) * W₀ = P k * userLayerProj k := by
      rw [← d.userLayerProj_mul_tildeV hL k, Matrix.mul_assoc, hVW₀,
        userLayerProj_mul_blockDiagonal']
    rw [hVkW₀, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (userLayerProj k),
      userLayerProj_mul_conjTranspose, Matrix.one_mul]
  have hTildeVSub : u.V = (u.tildeV (hL k)).submatrix e.symm id := by
    ext r t; rw [Matrix.submatrix_apply, id_eq, MimoUserSVD.tildeV_apply]; congr 1
  have hGramVR : (u.V * W₀) * (u.V * W₀)ᴴ = (P k * (P k)ᴴ).submatrix e.symm e.symm := by
    ext r₁ r₂; rw [hTildeVSub]
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
      using congrFun (congrFun hGramV (e.symm r₁)) (e.symm r₂)
  have hExpand : (u.H * W₀) * (u.H * W₀)ᴴ =
      u.Uᴴ * u.S * (P k * (P k)ᴴ).submatrix e.symm e.symm * u.Sᴴ * u.U := by
    rw [MimoUserSVD.H_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [← Matrix.mul_assoc]; rw [show u.Uᴴ * u.S * u.V * W₀ * W₀ᴴ * u.Vᴴ =
      u.Uᴴ * u.S * ((u.V * W₀) * (u.V * W₀)ᴴ) by simp [Matrix.mul_assoc], hGramVR]
  rw [hExpand]
  have hDetU : IsUnit u.U.det := Matrix.isUnit_det_of_right_inverse u.u_mul_conjTranspose
  have hDetS : IsUnit u.S.det := Matrix.isUnit_det_of_right_inverse u.S_mul_SInv
  have hDetSub : IsUnit ((P k * (P k)ᴴ).submatrix e.symm e.symm).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_submatrix_equiv,
      Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_conjTranspose]
    exact hPk.mul hPk.star
  simp only [Matrix.det_mul, Matrix.det_conjTranspose]
  exact (((hDetU.star.mul hDetS).mul hDetSub).mul hDetS.star).mul hDetU

/-- Asymptotic similarity $\bm G_k^{\mathrm{IRC}}(\lambda) - \bm G_k^C = \mathcal{O}(\lambda)$ as
$\lambda \to 0^+$ under asymptotic diagonalization, first-order convergence $\bm W(\lambda) -
\bm W_0 = \mathcal{O}(\lambda)$, Hermitian invertible $\bm P_k$, and invertible
$(\bm H_k \bm W_0)(\bm H_k \bm W_0)^{\mathrm{H}}$. -/
theorem mimoDetectionIRC_sub_detectionConjugate_isBigO
    {W : ℝ → Matrix (Fin T) (LayerIdx L) ℂ} {W₀ : Matrix (Fin T) (LayerIdx L) ℂ}
    {P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (L k)) ℂ}
    (hDiag : IsAsymptoticDiag (d.tildeV hL) W (Matrix.blockDiagonal' P))
    (hW : (fun lam : ℝ ↦ W lam - W₀) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam))
    (k : Fin K) (hPk : IsUnit (P k).det) (hPkHerm : (P k)ᴴ = P k)
    (hCov : IsUnit (((d.user k).H * W₀) * ((d.user k).H * W₀)ᴴ).det) :
    (fun lam : ℝ ↦ mimoDetectionIRC (d.user k).H (W lam) (mimoUserCols (W lam) k) (lam : ℂ) -
        (d.user k).detectionConjugate (hL k) (P k)) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) := by
  let u := d.user k; let M₀ : Matrix (Fin (R k)) (Fin (R k)) ℂ := (u.H * W₀) * (u.H * W₀)ᴴ
  let M : ℝ → Matrix (Fin (R k)) (Fin (R k)) ℂ :=
    fun lam ↦ (u.H * W lam) * (u.H * W lam)ᴴ + (lam : ℂ) • 1
  have hMTendsto : Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 M₀) := by
    have hContM : Continuous (fun X : Matrix (Fin T) (LayerIdx L) ℂ ↦ (u.H * X) * (u.H * X)ᴴ) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul
        (continuous_const.matrix_mul continuous_id).matrix_conjTranspose
    have hLam : Tendsto (fun lam : ℝ ↦ (lam : ℂ) • (1 : Matrix (Fin (R k)) (Fin (R k)) ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_of_sub_isBigO_id (by simpa using complex_smul_const_isBigO_id 1)
    simpa [M, M₀] using ((hContM.tendsto W₀).comp (tendsto_of_sub_isBigO_id hW)).add hLam
  have hMUnit : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ), IsUnit (M lam).det :=
    ((continuous_id.matrix_det.tendsto M₀ |>.comp hMTendsto).eventually
      (isOpen_ne.mem_nhds hCov.ne_zero)).mono fun _ ↦ isUnit_iff_ne_zero.mpr
  have hMInvBounded : (fun lam : ℝ ↦ (M lam)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((continuousAt_complex_matrix_inv hCov).tendsto.comp hMTendsto).isBigO_one ℝ
  have hIRC2 := d.mul_conjTranspose_tildeV_sub_isBigO hL hDiag
    (isBigO_one_of_sub_isBigO_id hW) k hPkHerm
  have hTerm1 := matrix_mul_const_isBigO u.Hᴴ
    (const_mul_matrix_isBigO (-(P k)⁻¹) (conjTranspose_matrix_isBigO hIRC2))
  have hNum : (fun lam : ℝ ↦
      (u.H * mimoUserCols (W lam) k)ᴴ - u.detectionConjugate (hL k) (P k) * M lam)
      =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) :=
    (hTerm1.sub (complex_smul_const_isBigO_id (u.detectionConjugate (hL k) (P k)))).congr_left
      fun lam ↦ by
        have hEq := irc_numerator_sub_eq u (hL k) hPk (W lam) (lam : ℂ)
        rw [hPkHerm] at hEq; exact hEq.symm
  have hProd : (fun lam : ℝ ↦
      ((u.H * mimoUserCols (W lam) k)ᴴ - u.detectionConjugate (hL k) (P k) * M lam) * (M lam)⁻¹)
      =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) := by simpa using matrix_mul_isBigO hNum hMInvBounded
  refine hProd.congr' ?_ EventuallyEq.rfl; filter_upwards [hMUnit] with lam hlam
  rw [mimoDetectionIRC_eq_total_covariance, Matrix.sub_mul,
    Matrix.mul_nonsing_inv_cancel_right _ _ hlam]

/-- Full-layer specialization ($L_k = R_k$) of asymptotic MMSE-IRC and Conjugate Detection
similarity. -/
theorem mimoDetectionIRC_sub_detectionConjugate_isBigO_of_fullLayers
    {W : ℝ → Matrix (Fin T) (LayerIdx L) ℂ} {W₀ : Matrix (Fin T) (LayerIdx L) ℂ}
    {P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (L k)) ℂ}
    (hDiag : IsAsymptoticDiag (d.tildeV hL) W (Matrix.blockDiagonal' P))
    (hW : (fun lam : ℝ ↦ W lam - W₀) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam))
    (k : Fin K) (hFull : L k = R k) (hPk : IsUnit (P k).det) (hPkHerm : (P k)ᴴ = P k) :
    (fun lam : ℝ ↦ mimoDetectionIRC (d.user k).H (W lam) (mimoUserCols (W lam) k) (lam : ℂ) -
        (d.user k).detectionConjugate (hL k) (P k)) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) := by
  have hVW₀ : d.tildeV hL * W₀ = Matrix.blockDiagonal' P := tendsto_nhds_unique
    ((continuous_const.matrix_mul continuous_id).tendsto W₀ |>.comp (tendsto_of_sub_isBigO_id hW))
    hDiag.tendsto
  exact d.mimoDetectionIRC_sub_detectionConjugate_isBigO hL hDiag hW k hPk hPkHerm
    (d.isUnit_det_H_mul_cov_of_fullLayers hL hVW₀ k hFull hPk)

/-- Convergence $\bm G_k^{\mathrm{IRC}}(\lambda) \to \bm G_k^C$ as $\lambda \to 0^+$. -/
theorem tendsto_mimoDetectionIRC_detectionConjugate
    {W : ℝ → Matrix (Fin T) (LayerIdx L) ℂ} {W₀ : Matrix (Fin T) (LayerIdx L) ℂ}
    {P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (L k)) ℂ}
    (hDiag : IsAsymptoticDiag (d.tildeV hL) W (Matrix.blockDiagonal' P))
    (hW : (fun lam : ℝ ↦ W lam - W₀) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam))
    (k : Fin K) (hPk : IsUnit (P k).det) (hPkHerm : (P k)ᴴ = P k)
    (hCov : IsUnit (((d.user k).H * W₀) * ((d.user k).H * W₀)ᴴ).det) :
    Tendsto
      (fun lam : ℝ ↦ mimoDetectionIRC (d.user k).H (W lam) (mimoUserCols (W lam) k) (lam : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((d.user k).detectionConjugate (hL k) (P k))) :=
  tendsto_of_sub_isBigO_id
    (d.mimoDetectionIRC_sub_detectionConjugate_isBigO hL hDiag hW k hPk hPkHerm hCov)

/-! ### 6. Zero-Noise ZF Identities and Full-Rank Partial SVD -/

/-- General zero-noise ($L_k \le R_k$) ZF precoding identity for MMSE-IRC whenever
$(\bm H_k \bm W_{\mathrm{ZF}})(\bm H_k \bm W_{\mathrm{ZF}})^{\mathrm{H}}$ is invertible:
$\bm G_k^{\mathrm{IRC}}(0) = \bm G_k^C$. -/
theorem mimoDetectionIRC_zf_zero_eq_detectionConjugate
    (P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (L k)) ℂ)
    (hV : IsUnit (d.tildeV hL * (d.tildeV hL)ᴴ).det) (k : Fin K) (hPk : IsUnit (P k).det)
    (hCov : IsUnit (((d.user k).H * mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P)) *
      ((d.user k).H * mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P))ᴴ).det) :
    mimoDetectionIRC (d.user k).H (mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P))
        (mimoUserCols (mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P)) k) 0 =
      (d.user k).detectionConjugate (hL k) (P k) := by
  let W := mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P)
  have hVW : d.tildeV hL * W = Matrix.blockDiagonal' P :=
    mul_mimoPrecodingZF hV (Matrix.blockDiagonal' P)
  have hVkWW : W * Wᴴ * ((d.user k).tildeV (hL k))ᴴ = mimoUserCols W k * (P k)ᴴ := by
    have hVkW : (d.user k).tildeV (hL k) * W = P k * userLayerProj k := by
      rw [← d.userLayerProj_mul_tildeV hL k, Matrix.mul_assoc, hVW,
        userLayerProj_mul_blockDiagonal']
    have hAdj := congrArg Matrix.conjTranspose hVkW
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at hAdj
    rw [Matrix.mul_assoc W, hAdj, ← Matrix.mul_assoc, mul_userLayerProj_conjTranspose]
  have hSub := irc_numerator_sub_eq (d.user k) (hL k) hPk W 0
  simp only [hVkWW, sub_self, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
    zero_smul, add_zero, sub_eq_zero] at hSub
  rw [mimoDetectionIRC_eq_total_covariance, zero_smul, add_zero]
  change ((d.user k).H * mimoUserCols W k)ᴴ * (((d.user k).H * W) * ((d.user k).H * W)ᴴ)⁻¹ = _
  rw [hSub, Matrix.mul_nonsing_inv_cancel_right _ _ hCov]

/-- Full-layer ($L_k = R_k$) zero-noise ZF precoding identity for MMSE-IRC:
$\bm G_k^{\mathrm{IRC}}(0) = \bm G_k^C$. -/
theorem mimoDetectionIRC_zf_zero_eq_detectionConjugate_of_fullLayers
    (P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (L k)) ℂ)
    (hV : IsUnit (d.tildeV hL * (d.tildeV hL)ᴴ).det) (k : Fin K)
    (hFull : L k = R k) (hPk : IsUnit (P k).det) :
    mimoDetectionIRC (d.user k).H (mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P))
        (mimoUserCols (mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P)) k) 0 =
      (d.user k).detectionConjugate (hL k) (P k) := by
  let W := mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P)
  have hVW : d.tildeV hL * W = Matrix.blockDiagonal' P :=
    mul_mimoPrecodingZF hV (Matrix.blockDiagonal' P)
  exact d.mimoDetectionIRC_zf_zero_eq_detectionConjugate hL P hV k hPk
    (d.isUnit_det_H_mul_cov_of_fullLayers hL hVW k hFull hPk)

/-- Zero-noise ($L_k = R_k$) ZF precoding identity for MMSE:
$\bm G_k^{\mathrm{MMSE}}(0) = \bm A_k^{-1} = \bm G_k^C$. -/
theorem mimoDetectionMMSE_zf_zero_eq_detectionConjugate
    (P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (L k)) ℂ)
    (hV : IsUnit (d.tildeV hL * (d.tildeV hL)ᴴ).det) (k : Fin K)
    (hFull : L k = R k) (hPk : IsUnit (P k).det) :
    mimoDetectionMMSE (mimoEffectiveChannel (d.user k).H
        (mimoUserCols (mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P)) k)) 0 =
      (d.user k).detectionConjugate (hL k) (P k) := by
  let u := d.user k
  let W := mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P)
  let A_k := mimoEffectiveChannel u.H (mimoUserCols W k)
  let G_k := u.detectionConjugate (hL k) (P k)
  let e : Fin (L k) ≃ Fin (R k) := finCongr hFull
  have hVW : d.tildeV hL * W = Matrix.blockDiagonal' P :=
    mul_mimoPrecodingZF hV (Matrix.blockDiagonal' P)
  have hVkWk : u.tildeV (hL k) * mimoUserCols W k = P k := by
    ext l₁ l₂; have hEntry := congrFun (congrFun hVW ⟨k, l₁⟩) ⟨k, l₂⟩
    rwa [tildeV_def, mimoStackRows_mul_UserCols, Matrix.blockDiagonal'_apply_eq] at hEntry
  have hGA : G_k * A_k = 1 := by
    rw [show G_k = u.detectionConjugate (hL k) (P k) from rfl,
      show A_k = u.H * mimoUserCols W k from mimoEffectiveChannel_def _ _, ← Matrix.mul_assoc,
      u.detectionConjugate_mul_H (hL k) (P k), Matrix.mul_assoc, hVkWk,
      Matrix.nonsing_inv_mul (P k) hPk]
  let A_sq : Matrix (Fin (L k)) (Fin (L k)) ℂ := A_k.submatrix e id
  let G_sq : Matrix (Fin (L k)) (Fin (L k)) ℂ := G_k.submatrix id e
  have hGsqA : G_sq * A_sq = 1 := by
    ext l₁ l₂
    have hEntry := congrFun (congrFun hGA l₁) l₂
    simp only [Matrix.mul_apply, Matrix.one_apply] at hEntry ⊢
    rw [← hEntry]
    exact Equiv.sum_comp e (fun r ↦ G_k l₁ r * A_k r l₂)
  have hAGsq : A_sq * G_sq = 1 := mul_eq_one_comm.mp hGsqA
  have hAG : A_k * G_k = 1 := by
    ext r₁ r₂
    have hEntry := congrFun (congrFun hAGsq (e.symm r₁)) (e.symm r₂)
    simp only [Matrix.mul_apply, Matrix.one_apply, A_sq, G_sq, Matrix.submatrix_apply, id_eq,
      e.apply_symm_apply, e.symm.apply_eq_iff_eq] at hEntry ⊢
    exact hEntry
  have hDetA_sq : IsUnit A_sq.det := Matrix.isUnit_det_of_left_inverse hGsqA
  have hAhA_unit : IsUnit (A_kᴴ * A_k).det := by
    have hEq : A_k = A_sq.submatrix e.symm id := by
      ext r l; simp [A_sq]
    have hMulEq : A_kᴴ * A_k = A_sqᴴ * A_sq := by
      ext l₁ l₂; rw [hEq]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
      exact Equiv.sum_comp e.symm fun r ↦ star (A_sq r l₁) * A_sq r l₂
    change IsUnit (A_kᴴ * A_k).det
    rw [hMulEq, Matrix.det_mul, Matrix.det_conjTranspose]
    exact hDetA_sq.star.mul hDetA_sq
  rw [mimoDetectionMMSE_def, zero_smul, add_zero]
  have hCancel : (A_kᴴ * A_k)⁻¹ * A_kᴴ * A_k = G_k * A_k := by
    rw [Matrix.mul_assoc _ A_kᴴ A_k, Matrix.nonsing_inv_mul _ hAhA_unit, hGA]
  have hMulG := congrArg (· * G_k) hCancel
  rwa [Matrix.mul_assoc _ A_k G_k, Matrix.mul_assoc G_k A_k G_k, hAG, Matrix.mul_one,
    Matrix.mul_one] at hMulG

end MimoChannelDecomposition

/-- When all $R_k$ singular layers are retained ($L_k = R_k$), the partial SVD reconstruction
$\widetilde{\bm U}_k^{\mathrm{H}} \widetilde{\bm S}_k \widetilde{\bm V}_k$ equals $\bm H_k$. -/
theorem MimoUserSVD.H_eq_tildeU_conjTranspose_mul_tildeS_mul_tildeV {R_k T : ℕ}
    (u : MimoUserSVD R_k T) : u.H = (u.tildeU le_rfl)ᴴ * u.tildeS le_rfl * u.tildeV le_rfl := by
  rw [u.tildeU_self, u.tildeS_self, u.tildeV_self, u.H_def]

end Papers.arxiv_2201_08068
