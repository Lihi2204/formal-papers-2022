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
public import Papers.arxiv_2202_00340.DetectionOptions
public import Papers.arxiv_2202_00340.HermitianSplitting
public import Papers.arxiv_2202_00340.RCZFPrecoding
public import Papers.arxiv_2202_00340.SystemModel

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Topology.Instances.Matrix

/-!
# QR-MLD Asymptotic Interference Cancellation and Scalar-MMSE Comparison

Formalizes the QR-MLD asymptotic interference cancellation theorem (Theorem 3) from Section 4
(`\label{sec:detection_options}`) and the scalar-noise MMSE obstruction and concrete complex MIMO
witness from Section 5 (`\label{sec:experiments}`) of
*On the Interference Cancellation by Reduced Channel Zero Forcing Class of Precodings in Massive
MIMO Systems* (`arXiv:2202.00340v1`):

1. **Block Schur-Complement Identity & QR-MLD Convergence (`\label{theorem:qr_mld_2}`, Theorem 3)**:
   constructs an orthonormal basis matrix $C$ of $\mathrm{Im}(R_{0,k}) = \ker B_k$ and complementary
   oblique projector $D = Cᴴ (I - A_k B_k)$ so that $R_{0,k} = C \Sigma Cᴴ$ with $\Sigma > 0$.
   Using $2 \times 2$ block matrix inversion (Schur complement), proves the exact algebraic identity
   $(A_kᴴ R_k(L_k)⁻¹ A_k)⁻¹ A_kᴴ R_k(L_k)⁻¹ = B_k - E_{12} (\Sigma + E_{22})⁻¹ D$ whenever
   $R_k(L_k) = R_{0,k} + L_k L_kᴴ$ is invertible. Deduces convergence of the QR-MLD linear part
   $\mathcal{R}_k⁻¹ Q_kᴴ \mathcal{L}_k⁻¹ \to B_k$ and exact symbol-by-symbol recovery of the
   discretized nonlinear QR-MLD detector (`Papers.arxiv_2202_00340.qrMldDetect`) as $L_k \to 0$
   (and for isotropic noise $L_k = \sigma I$ as $\sigma \to 0^+$), together with non-vacuity
   (`Filter.NeBot`) of the invertible-noise filter.
2. **Non-Orthogonal Complex MIMO Joint Witness (Section 5)**:
   exhibits a concrete 2-user complex RCZF MIMO system ($t = 4, q_k = 2, p_k = 1$) with
   $A_kᴴ R_{0,k} \neq 0$ jointly inhabiting Theorems 1–3 and Propositions 1–4 while separating
   MMSE-IRC and QR-MLD from scalar MMSE (`Papers.arxiv_2202_00340.scalarMmseDetector`).

## Main declarations

- `Papers.arxiv_2202_00340.exists_schurComplement_glse_limit_eq_sub`,
  `Papers.arxiv_2202_00340.neBot_nhdsWithin_isUnit_add_mul_conjTranspose`,
  `Papers.arxiv_2202_00340.tendsto_glse_limit_nhdsWithin`: exact Schur-complement formula and
  generalized LSE limit as $L_k \to 0$.
- `Papers.arxiv_2202_00340.neBot_nhdsWithin_isUnit_totalNoiseCov`,
  `Papers.arxiv_2202_00340.tendsto_qrMldLinearPart_nhdsWithin`,
  `Papers.arxiv_2202_00340.tendsto_qrMldLinearPart_signal_nhdsWithin`,
  `Papers.arxiv_2202_00340.tendsto_qrMld_chosen_nhdsWithin`,
  `Papers.arxiv_2202_00340.tendsto_qrMldLinearPart_isotropic_nhdsWithin_Ioi`,
  `Papers.arxiv_2202_00340.eventually_qrMldDetect_eq_of_locallyConstant_slice`,
  `Papers.arxiv_2202_00340.tendsto_qrMldDetect_nhdsWithin`: Theorem 3 (`\label{theorem:qr_mld_2}`).
- `Papers.arxiv_2202_00340.exists_twoUserComplex_nonOrthogonal_rczf_joint_witness`: Section 5 joint
  intended-domain witness and scalar-MMSE separation.

## Source correspondence

- `main.tex`, Section `\label{sec:detection_options}`:
  - Theorem 3 (`\label{theorem:qr_mld_2}`, lines 289–295):
    `Papers.arxiv_2202_00340.exists_schurComplement_glse_limit_eq_sub`,
    `Papers.arxiv_2202_00340.neBot_nhdsWithin_isUnit_add_mul_conjTranspose`,
    `Papers.arxiv_2202_00340.tendsto_glse_limit_nhdsWithin`,
    `Papers.arxiv_2202_00340.neBot_nhdsWithin_isUnit_totalNoiseCov`,
    `Papers.arxiv_2202_00340.tendsto_qrMldLinearPart_nhdsWithin`,
    `Papers.arxiv_2202_00340.tendsto_qrMldLinearPart_signal_nhdsWithin`,
    `Papers.arxiv_2202_00340.tendsto_qrMld_chosen_nhdsWithin`,
    `Papers.arxiv_2202_00340.tendsto_qrMldLinearPart_isotropic_nhdsWithin_Ioi`,
    `Papers.arxiv_2202_00340.eventually_qrMldDetect_eq_of_locallyConstant_slice`,
    `Papers.arxiv_2202_00340.tendsto_qrMldDetect_nhdsWithin`.
- `main.tex`, Section `\label{sec:experiments}`:
  - Non-orthogonal complex MIMO witness separating MMSE-IRC and QR-MLD from scalar MMSE
    (lines 311–313): `exists_twoUserComplex_nonOrthogonal_rczf_joint_witness`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace Topology ComplexOrder

namespace Papers.arxiv_2202_00340

private lemma inner_toLp_eq_dotProduct {𝕜 Q : Type*} [RCLike 𝕜] [Fintype Q] (u v : Q → 𝕜) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_𝕜 = star u ⬝ᵥ v := by
  simp only [PiLp.inner_apply, dotProduct, Pi.star_apply, RCLike.inner_apply,
    RCLike.star_def, mul_comm]

/-! ### 1. Block Schur-Complement Identity and Theorem 3 (`\label{theorem:qr_mld_2}`) -/

section SchurComplementAndTheorem3

variable {𝕜 P Q : Type*} [RCLike 𝕜] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
private lemma range_eq_ker_of_compl_and_mul_eq_one
    {A : Matrix Q P 𝕜} {B : Matrix P Q 𝕜} {R₀ : Matrix Q Q 𝕜}
    (hBA : B * A = 1)
    (hsup : LinearMap.range A.mulVecLin ⊔ LinearMap.range R₀.mulVecLin = ⊤)
    (hBR₀ : B * R₀ = 0) :
    LinearMap.range R₀.mulVecLin = LinearMap.ker B.mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    change B *ᵥ (R₀ *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hBR₀, Matrix.zero_mulVec]
  · intro x hx
    have hmem : x ∈ LinearMap.range A.mulVecLin ⊔ LinearMap.range R₀.mulVecLin := by
      rw [hsup]; exact Submodule.mem_top
    obtain ⟨_, ⟨u, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.mp hmem
    have hBr : B *ᵥ r = 0 := by
      obtain ⟨v, rfl⟩ := hr
      change B *ᵥ (R₀ *ᵥ v) = 0
      rw [Matrix.mulVec_mulVec, hBR₀, Matrix.zero_mulVec]
    have hx' : B *ᵥ (A *ᵥ u + r) = 0 := hx
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, hBr, add_zero] at hx'
    subst hx'
    simpa using hr

private lemma exists_orthonormal_range_split
    (A : Matrix Q P 𝕜) (B : Matrix P Q 𝕜) (R₀ : Matrix Q Q 𝕜)
    (hBA : B * A = 1) (hR₀_psd : R₀.PosSemidef) (hBR₀ : B * R₀ = 0)
    (hsup : LinearMap.range A.mulVecLin ⊔ LinearMap.range R₀.mulVecLin = ⊤) :
    ∃ (r : ℕ) (C : Matrix Q (Fin r) 𝕜) (D : Matrix (Fin r) Q 𝕜)
      (sigmaMat : Matrix (Fin r) (Fin r) 𝕜),
      sigmaMat.PosDef ∧
      R₀ = C * sigmaMat * Cᴴ ∧
      B * C = 0 ∧ D * A = 0 ∧ D * C = 1 ∧ A * B + C * D = 1 := by
  let V_R : Submodule 𝕜 (EuclideanSpace 𝕜 Q) := LinearMap.range R₀.toEuclideanLin
  let r : ℕ := Module.finrank 𝕜 V_R
  let bC : OrthonormalBasis (Fin r) 𝕜 V_R := stdOrthonormalBasis 𝕜 V_R
  let C : Matrix Q (Fin r) 𝕜 := Matrix.of fun q i ↦ (bC i : EuclideanSpace 𝕜 Q).ofLp q
  let D : Matrix (Fin r) Q 𝕜 := Cᴴ * (1 - A * B)
  let sigmaMat : Matrix (Fin r) (Fin r) 𝕜 := Cᴴ * R₀ * C
  have hCC : Cᴴ * C = 1 := by
    ext i j
    have hinner : (Cᴴ * C) i j = ⟪bC i, bC j⟫_𝕜 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, C, Matrix.of_apply,
        Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp bC.orthonormal, Matrix.one_apply]
  have hCC_proj : ∀ y : EuclideanSpace 𝕜 Q, y ∈ V_R → (C * Cᴴ) *ᵥ y.ofLp = y.ofLp := by
    intro y hy
    have hsum := congrArg (fun z : V_R ↦ (z : EuclideanSpace 𝕜 Q)) (bC.sum_repr ⟨y, hy⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
    ext q
    have hq := congrArg (fun v : EuclideanSpace 𝕜 Q ↦ v.ofLp q) hsum
    have hrepr : ∀ i : Fin r, bC.repr ⟨y, hy⟩ i = (Cᴴ *ᵥ y.ofLp) i := fun i ↦ by
      rw [bC.repr_apply_apply]
      simp only [Submodule.coe_inner, PiLp.inner_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, C, Matrix.of_apply, RCLike.inner_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun q' _ ↦ mul_comm _ _
    have hsum_q : (∑ i : Fin r, bC.repr ⟨y, hy⟩ i • (bC i : EuclideanSpace 𝕜 Q)).ofLp q =
        ∑ i : Fin r, bC.repr ⟨y, hy⟩ i * (bC i : EuclideanSpace 𝕜 Q).ofLp q := by
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsum_q] at hq
    rw [← Matrix.mulVec_mulVec, ← hq, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrepr i, mul_comm]
    rfl
  have hCCR₀ : C * Cᴴ * R₀ = R₀ := by
    ext q₁ q₂
    have hy : R₀.toEuclideanLin (WithLp.toLp 2 (Pi.single q₂ 1)) ∈ V_R :=
      LinearMap.mem_range_self _ _
    have hcol : (R₀.toEuclideanLin (WithLp.toLp 2 (Pi.single q₂ 1))).ofLp =
        fun q ↦ R₀ q q₂ := by
      ext q
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_single_one, Matrix.col_apply]
    have hp := congrFun (hCC_proj _ hy) q₁
    rw [hcol] at hp
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hp
  have hRC : R₀ = C * sigmaMat * Cᴴ := by
    have hR₀CC : R₀ * C * Cᴴ = R₀ := by
      have h1 := congrArg Matrix.conjTranspose hCCR₀
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hR₀_psd.isHermitian.eq, Matrix.mul_assoc] using h1
    calc R₀ = (C * Cᴴ * R₀) * C * Cᴴ := by rw [hCCR₀, hR₀CC]
      _ = C * (Cᴴ * R₀ * C) * Cᴴ := by simp only [Matrix.mul_assoc]
  have hBC : B * C = 0 := by
    ext p i
    obtain ⟨x, hx⟩ := (bC i).2
    have hcol : (fun q ↦ C q i) = R₀ *ᵥ x.ofLp := by
      ext q
      have hxq := congrArg (fun v : EuclideanSpace 𝕜 Q ↦ v.ofLp q) hx
      simpa only [C, Matrix.of_apply, Matrix.toLpLin_apply] using hxq.symm
    have hmul : (B * C) p i = (B *ᵥ (fun q ↦ C q i)) p := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hmul, hcol, Matrix.mulVec_mulVec, hBR₀, Matrix.zero_mulVec, Pi.zero_apply,
      Matrix.zero_apply]
  have hDA : D * A = 0 := by
    calc D * A = Cᴴ * (1 - A * B) * A := rfl
      _ = Cᴴ * (A - A * (B * A)) := by
          rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hBA, Matrix.mul_one, sub_self, Matrix.mul_zero]
  have hDC : D * C = 1 := by
    calc D * C = Cᴴ * (1 - A * B) * C := rfl
      _ = Cᴴ * (C - A * (B * C)) := by
          rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hBC, Matrix.mul_zero, sub_zero, hCC]
  have hker : LinearMap.range R₀.mulVecLin = LinearMap.ker B.mulVecLin :=
    range_eq_ker_of_compl_and_mul_eq_one hBA hsup hBR₀
  have hABCD : A * B + C * D = 1 := by
    ext q₁ q₂
    have hv : (1 - A * B) *ᵥ Pi.single q₂ 1 ∈ LinearMap.ker B.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_sub,
        Matrix.mul_one, ← Matrix.mul_assoc, hBA, Matrix.one_mul, sub_self, Matrix.zero_mulVec]
    rw [← hker] at hv
    obtain ⟨w, hw⟩ := hv
    have hw_euc : R₀.toEuclideanLin (WithLp.toLp 2 w) ∈ V_R := LinearMap.mem_range_self _ _
    have hproj := hCC_proj (R₀.toEuclideanLin (WithLp.toLp 2 w)) hw_euc
    have hw_ofLp : (R₀.toEuclideanLin (WithLp.toLp 2 w)).ofLp = (1 - A * B) *ᵥ Pi.single q₂ 1 := by
      ext q
      exact congrFun hw q
    rw [hw_ofLp] at hproj
    have hsum : ((A * B + C * D) *ᵥ Pi.single q₂ 1) q₁ =
        (Pi.single (M := fun _ ↦ 𝕜) q₂ 1) q₁ := by
      rw [Matrix.add_mulVec]
      have hCD : (C * D) *ᵥ Pi.single q₂ 1 = (1 - A * B) *ᵥ Pi.single q₂ 1 := by
        dsimp only [D]
        rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hproj]
      rw [hCD, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
    rw [Matrix.mulVec_single_one] at hsum
    rw [Matrix.one_apply, ← Matrix.col_apply (A * B + C * D) q₂ q₁, hsum, Pi.single_apply]
  have hSigma : sigmaMat.PosDef := by
    rw [(hR₀_psd.conjTranspose_mul_mul_same C).posDef_iff_mulVec_injective]
    intro x y hxy
    have h0 : sigmaMat *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hdot : star (C *ᵥ (x - y)) ⬝ᵥ (R₀ *ᵥ (C *ᵥ (x - y))) = 0 := by
      have h1 : star (x - y) ⬝ᵥ (sigmaMat *ᵥ (x - y)) = 0 := by simp [h0]
      simpa only [sigmaMat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.star_mulVec] using h1
    have hRCx : R₀ *ᵥ (C *ᵥ (x - y)) = 0 := hR₀_psd.dotProduct_mulVec_zero_iff.mp hdot
    have hCx_vec : C *ᵥ (x - y) = (∑ i : Fin r, (x - y) i • (bC i : EuclideanSpace 𝕜 Q)).ofLp := by
      ext q
      rw [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    have hCx_mem : WithLp.toLp 2 (C *ᵥ (x - y)) ∈ V_R := by
      rw [hCx_vec, WithLp.toLp_ofLp]
      exact Submodule.sum_mem V_R fun i _ ↦ Submodule.smul_mem V_R _ (bC i).2
    obtain ⟨w, hw⟩ := hCx_mem
    have hw_eq : R₀ *ᵥ w.ofLp = C *ᵥ (x - y) := by
      ext q
      have hq := congrArg (fun v : EuclideanSpace 𝕜 Q ↦ v.ofLp q) hw
      simpa only [Matrix.toLpLin_apply] using hq
    have hCx0 : C *ᵥ (x - y) = 0 := by
      have hdot_self : star (C *ᵥ (x - y)) ⬝ᵥ (C *ᵥ (x - y)) = 0 := by
        calc star (C *ᵥ (x - y)) ⬝ᵥ (C *ᵥ (x - y))
            = star (R₀ *ᵥ w.ofLp) ⬝ᵥ (C *ᵥ (x - y)) := by rw [hw_eq]
          _ = star w.ofLp ⬝ᵥ (R₀ *ᵥ (C *ᵥ (x - y))) := by
              rw [Matrix.star_mulVec, hR₀_psd.isHermitian.eq, ← Matrix.dotProduct_mulVec]
          _ = 0 := by rw [hRCx, dotProduct_zero]
      have hinner0 : ⟪WithLp.toLp 2 (C *ᵥ (x - y)), WithLp.toLp 2 (C *ᵥ (x - y))⟫_𝕜 = 0 :=
        (inner_toLp_eq_dotProduct _ _).trans hdot_self
      have hz0 : WithLp.toLp 2 (C *ᵥ (x - y)) = 0 := inner_self_eq_zero.mp hinner0
      ext q
      exact congrArg (fun v : EuclideanSpace 𝕜 Q ↦ v.ofLp q) hz0
    have hxy0 : x - y = 0 := by
      calc x - y = (Cᴴ * C) *ᵥ (x - y) := by rw [hCC, Matrix.one_mulVec]
        _ = Cᴴ *ᵥ (C *ᵥ (x - y)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hCx0, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hxy0
  exact ⟨r, C, D, sigmaMat, hSigma, hRC, hBC, hDA, hDC, hABCD⟩

private lemma schurComplement_glse_limit_eq_sub_of_split
    {r : ℕ} (A : Matrix Q P 𝕜) (B : Matrix P Q 𝕜) (R₀ : Matrix Q Q 𝕜)
    (C : Matrix Q (Fin r) 𝕜) (D : Matrix (Fin r) Q 𝕜) (sigmaMat : Matrix (Fin r) (Fin r) 𝕜)
    (hBA : B * A = 1) (hSigma : sigmaMat.PosDef) (hRC : R₀ = C * sigmaMat * Cᴴ)
    (hBC : B * C = 0) (hDA : D * A = 0) (hDC : D * C = 1) (hABCD : A * B + C * D = 1)
    (L_k : Matrix Q Q 𝕜) (hRL : IsUnit (R₀ + L_k * L_kᴴ).det) :
    let R_L := R₀ + L_k * L_kᴴ
    let E₁₁ := B * L_k * L_kᴴ * Bᴴ
    let E₁₂ := B * L_k * L_kᴴ * Dᴴ
    let E₂₁ := D * L_k * L_kᴴ * Bᴴ
    let E₂₂ := D * L_k * L_kᴴ * Dᴴ
    let S := E₁₁ - E₁₂ * (sigmaMat + E₂₂)⁻¹ * E₂₁
    IsUnit (sigmaMat + E₂₂).det ∧
    IsUnit S.det ∧
    (Aᴴ * R_L⁻¹ * A)⁻¹ = S ∧
    (Aᴴ * R_L⁻¹ * A)⁻¹ * Aᴴ * R_L⁻¹ = B - E₁₂ * (sigmaMat + E₂₂)⁻¹ * D := by
  dsimp only
  set R_L := R₀ + L_k * L_kᴴ
  set E₁₁ := B * L_k * L_kᴴ * Bᴴ
  set E₁₂ := B * L_k * L_kᴴ * Dᴴ
  set E₂₁ := D * L_k * L_kᴴ * Bᴴ
  set E₂₂ := D * L_k * L_kᴴ * Dᴴ
  set D_K := sigmaMat + E₂₂
  set S := E₁₁ - E₁₂ * D_K⁻¹ * E₂₁
  have hDK_pos : D_K.PosDef := by
    have hDK_eq : D_K = sigmaMat + (D * L_k) * (D * L_k)ᴴ := by
      simp only [D_K, E₂₂, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hDK_eq]
    exact hSigma.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose (D * L_k))
  have hDK_det : IsUnit D_K.det := (Matrix.isUnit_iff_isUnit_det D_K).mp hDK_pos.isUnit
  let M : Matrix Q (P ⊕ Fin r) 𝕜 := Matrix.fromCols A C
  let N : Matrix (P ⊕ Fin r) Q 𝕜 := Matrix.fromRows B D
  have hNM : N * M = 1 := by
    rw [Matrix.fromRows_mul_fromCols, hBA, hBC, hDA, hDC, Matrix.fromBlocks_one]
  have hMN : M * N = 1 := by
    rw [Matrix.fromCols_mul_fromRows, hABCD]
  have hK_eq : N * R_L * Nᴴ = Matrix.fromBlocks E₁₁ E₁₂ E₂₁ D_K := by
    have hNR₀ : N * R₀ * Nᴴ = Matrix.fromBlocks 0 0 0 sigmaMat := by
      have hNC : N * C = Matrix.fromRows 0 (1 : Matrix (Fin r) (Fin r) 𝕜) := by
        rw [Matrix.fromRows_mul, hBC, hDC]
      have hCN : Cᴴ * Nᴴ = Matrix.fromCols 0 (1 : Matrix (Fin r) (Fin r) 𝕜) := by
        have h1 := congrArg Matrix.conjTranspose hNC
        simpa only [Matrix.conjTranspose_mul,
          Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
          Matrix.conjTranspose_zero, Matrix.conjTranspose_one] using h1
      calc N * R₀ * Nᴴ
          = (N * C) * sigmaMat * (Cᴴ * Nᴴ) := by rw [hRC]; simp only [Matrix.mul_assoc]
        _ = Matrix.fromRows 0 (1 : Matrix (Fin r) (Fin r) 𝕜) * sigmaMat *
              Matrix.fromCols 0 (1 : Matrix (Fin r) (Fin r) 𝕜) := by rw [hNC, hCN]
        _ = Matrix.fromBlocks 0 0 0 sigmaMat := by
            rw [Matrix.fromRows_mul, Matrix.zero_mul, Matrix.one_mul,
              Matrix.fromRows_mul_fromCols, Matrix.zero_mul, Matrix.zero_mul,
              Matrix.mul_zero, Matrix.mul_one]
    have hNL : N * (L_k * L_kᴴ) * Nᴴ = Matrix.fromBlocks E₁₁ E₁₂ E₂₁ E₂₂ := by
      have hNL1 : N * L_k = Matrix.fromRows (B * L_k) (D * L_k) := Matrix.fromRows_mul _ _ _
      have hNL2 : L_kᴴ * Nᴴ = Matrix.fromCols (L_kᴴ * Bᴴ) (L_kᴴ * Dᴴ) := by
        have h1 := congrArg Matrix.conjTranspose hNL1
        simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose] using h1
      calc N * (L_k * L_kᴴ) * Nᴴ
          = (N * L_k) * (L_kᴴ * Nᴴ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.fromRows (B * L_k) (D * L_k) * Matrix.fromCols (L_kᴴ * Bᴴ) (L_kᴴ * Dᴴ) := by
            rw [hNL1, hNL2]
        _ = Matrix.fromBlocks E₁₁ E₁₂ E₂₁ E₂₂ := by
            rw [Matrix.fromRows_mul_fromCols]
            simp only [E₁₁, E₁₂, E₂₁, E₂₂, Matrix.mul_assoc]
    calc N * R_L * Nᴴ
        = N * R₀ * Nᴴ + N * (L_k * L_kᴴ) * Nᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = Matrix.fromBlocks 0 0 0 sigmaMat + Matrix.fromBlocks E₁₁ E₁₂ E₂₁ E₂₂ := by
          rw [hNR₀, hNL]
      _ = Matrix.fromBlocks E₁₁ E₁₂ E₂₁ D_K := by
          rw [Matrix.fromBlocks_add]
          simp only [zero_add, D_K, add_comm sigmaMat E₂₂]
  set K : Matrix (P ⊕ Fin r) (P ⊕ Fin r) 𝕜 := Matrix.fromBlocks E₁₁ E₁₂ E₂₁ D_K
  have hNH_MH : Nᴴ * Mᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hMN, Matrix.conjTranspose_one]
  have hMH_NH : Mᴴ * Nᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hNM, Matrix.conjTranspose_one]
  have hKmul : K * (Mᴴ * R_L⁻¹ * M) = 1 := by
    calc K * (Mᴴ * R_L⁻¹ * M)
        = (N * R_L * Nᴴ) * (Mᴴ * R_L⁻¹ * M) := by rw [hK_eq]
      _ = N * R_L * (Nᴴ * Mᴴ) * R_L⁻¹ * M := by simp only [Matrix.mul_assoc]
      _ = N * (R_L * (R_L⁻¹ * M)) := by
          rw [hNH_MH, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [← Matrix.mul_assoc R_L R_L⁻¹ M, Matrix.mul_nonsing_inv R_L hRL, Matrix.one_mul, hNM]
  have hKinv : K⁻¹ = Mᴴ * R_L⁻¹ * M :=
    Matrix.inv_eq_right_inv hKmul
  have hRL_inv : R_L⁻¹ = Nᴴ * K⁻¹ * N := by
    rw [hKinv]
    calc R_L⁻¹
        = 1 * R_L⁻¹ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Nᴴ * Mᴴ) * R_L⁻¹ * (M * N) := by rw [hNH_MH, hMN]
      _ = Nᴴ * (Mᴴ * R_L⁻¹ * M) * N := by simp only [Matrix.mul_assoc]
  have hK_det : IsUnit K.det := by
    refine IsUnit.of_mul_eq_one (Mᴴ * R_L⁻¹ * M).det ?_
    rw [← Matrix.det_mul, hKmul, Matrix.det_one]
  let iD : Invertible D_K := Matrix.invertibleOfIsUnitDet D_K hDK_det
  let iK : Invertible K := Matrix.invertibleOfIsUnitDet K hK_det
  let iS : Invertible (E₁₁ - E₁₂ * ⅟D_K * E₂₁) :=
    @Matrix.invertibleOfFromBlocks₂₂Invertible P (Fin r) 𝕜 _ _ _ _ _ E₁₁ E₁₂ E₂₁ D_K iD iK
  have hS'_eq : E₁₁ - E₁₂ * ⅟D_K * E₂₁ = S := by
    simp only [S, Matrix.invOf_eq_nonsing_inv]
  have hS_det : IsUnit S.det := by
    refine IsUnit.of_mul_eq_one (⅟(E₁₁ - E₁₂ * ⅟D_K * E₂₁)).det ?_
    rw [← hS'_eq, ← Matrix.det_mul, iS.mul_invOf_self, Matrix.det_one]
  have hK_block_inv : K⁻¹ =
      Matrix.fromBlocks S⁻¹ (-(S⁻¹ * E₁₂ * D_K⁻¹)) (-(D_K⁻¹ * E₂₁ * S⁻¹))
        (D_K⁻¹ + D_K⁻¹ * E₂₁ * S⁻¹ * E₁₂ * D_K⁻¹) := by
    have hinv := @Matrix.invOf_fromBlocks₂₂_eq P (Fin r) 𝕜 _ _ _ _ _ E₁₁ E₁₂ E₂₁ D_K iD iS iK
    change ⅟K = _ at hinv
    rw [Matrix.invOf_eq_nonsing_inv, Matrix.invOf_eq_nonsing_inv,
      Matrix.invOf_eq_nonsing_inv] at hinv
    exact hinv
  have hGram_eq : Aᴴ * R_L⁻¹ * A = S⁻¹ := by
    have hM_quad : Mᴴ * R_L⁻¹ * M =
        Matrix.fromBlocks (Aᴴ * R_L⁻¹ * A) (Aᴴ * R_L⁻¹ * C) (Cᴴ * R_L⁻¹ * A) (Cᴴ * R_L⁻¹ * C) := by
      have hMdag : Mᴴ = Matrix.fromRows Aᴴ Cᴴ :=
        Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose A C
      rw [hMdag, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
    have h11 := congrArg Matrix.toBlocks₁₁ (hK_block_inv.symm.trans (hKinv.trans hM_quad))
    exact h11.symm
  have hGram_inv : (Aᴴ * R_L⁻¹ * A)⁻¹ = S := by
    rw [hGram_eq]
    apply Matrix.inv_eq_right_inv
    exact Matrix.nonsing_inv_mul S hS_det
  have hA_col : A = M * Matrix.fromRows (1 : Matrix P P 𝕜) (0 : Matrix (Fin r) P 𝕜) := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hAdag_row : Aᴴ = Matrix.fromCols (1 : Matrix P P 𝕜) (0 : Matrix P (Fin r) 𝕜) * Mᴴ := by
    have h1 := congrArg Matrix.conjTranspose hA_col
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.conjTranspose_one, Matrix.conjTranspose_zero] using h1
  refine ⟨hDK_det, hS_det, hGram_inv, ?_⟩
  rw [hGram_inv, hAdag_row, hRL_inv]
  have htop : Matrix.fromCols (1 : Matrix P P 𝕜) (0 : Matrix P (Fin r) 𝕜) * K⁻¹ =
      Matrix.fromCols S⁻¹ (-(S⁻¹ * E₁₂ * D_K⁻¹)) := by
    rw [hK_block_inv]
    ext i (j | j)
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.one_apply, Matrix.zero_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, Matrix.zero_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
  have hprod : (Matrix.fromCols (1 : Matrix P P 𝕜) (0 : Matrix P (Fin r) 𝕜) * Mᴴ) *
      (Nᴴ * K⁻¹ * N) = S⁻¹ * (B - E₁₂ * D_K⁻¹ * D) := by
    calc (Matrix.fromCols (1 : Matrix P P 𝕜) (0 : Matrix P (Fin r) 𝕜) * Mᴴ) * (Nᴴ * K⁻¹ * N)
        = Matrix.fromCols (1 : Matrix P P 𝕜) (0 : Matrix P (Fin r) 𝕜) * (Mᴴ * Nᴴ) * K⁻¹ * N := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.fromCols (1 : Matrix P P 𝕜) (0 : Matrix P (Fin r) 𝕜) * K⁻¹) *
            Matrix.fromRows B D := by rw [hMH_NH, Matrix.mul_one]
      _ = Matrix.fromCols S⁻¹ (-(S⁻¹ * E₁₂ * D_K⁻¹)) * Matrix.fromRows B D := by rw [htop]
      _ = S⁻¹ * B + (-(S⁻¹ * E₁₂ * D_K⁻¹)) * D := Matrix.fromCols_mul_fromRows _ _ _ _
      _ = S⁻¹ * (B - E₁₂ * D_K⁻¹ * D) := by
            rw [Matrix.mul_sub, sub_eq_add_neg, Matrix.neg_mul]
            simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc S (Matrix.fromCols (1 : Matrix P P 𝕜) (0 : Matrix P (Fin r) 𝕜) * Mᴴ)
    (Nᴴ * K⁻¹ * N), hprod, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS_det, Matrix.one_mul]

/-- **Exact Block Schur-Complement Identity**: given `B * A = 1`, positive-semidefinite `R₀`
with `B * R₀ = 0`, and spanning ranges `range A ⊔ range R₀ = ⊤`, there exist an orthonormal
basis matrix `C : Matrix Q (Fin r) 𝕜` of `Im(R₀)`, `D : Matrix (Fin r) Q 𝕜`, and positive-definite
`sigmaMat : Matrix (Fin r) (Fin r) 𝕜` with `R₀ = C * sigmaMat * Cᴴ` such that for every `L_k`
with `IsUnit (R₀ + L_k * L_kᴴ).det`, letting `R_L := R₀ + L_k * L_kᴴ`,
`E₁₁ := B * L_k * L_kᴴ * Bᴴ`, `E₁₂ := B * L_k * L_kᴴ * Dᴴ`, `E₂₁ := D * L_k * L_kᴴ * Bᴴ`,
`E₂₂ := D * L_k * L_kᴴ * Dᴴ`, and `S := E₁₁ - E₁₂ * (sigmaMat + E₂₂)⁻¹ * E₂₁`, both
`sigmaMat + E₂₂` and `S` have unit determinant, `(Aᴴ * R_L⁻¹ * A)⁻¹ = S`, and
`(Aᴴ * R_L⁻¹ * A)⁻¹ * Aᴴ * R_L⁻¹ = B - E₁₂ * (sigmaMat + E₂₂)⁻¹ * D`. -/
theorem exists_schurComplement_glse_limit_eq_sub
    (A : Matrix Q P 𝕜) (B : Matrix P Q 𝕜) (R₀ : Matrix Q Q 𝕜)
    (hBA : B * A = 1) (hR₀_psd : R₀.PosSemidef) (hBR₀ : B * R₀ = 0)
    (hsup : LinearMap.range A.mulVecLin ⊔ LinearMap.range R₀.mulVecLin = ⊤) :
    ∃ (r : ℕ) (C : Matrix Q (Fin r) 𝕜) (D : Matrix (Fin r) Q 𝕜)
      (sigmaMat : Matrix (Fin r) (Fin r) 𝕜),
      sigmaMat.PosDef ∧
      R₀ = C * sigmaMat * Cᴴ ∧
      B * C = 0 ∧ D * A = 0 ∧ D * C = 1 ∧ A * B + C * D = 1 ∧
      ∀ (L_k : Matrix Q Q 𝕜), IsUnit (R₀ + L_k * L_kᴴ).det →
        let R_L := R₀ + L_k * L_kᴴ
        let E₁₁ := B * L_k * L_kᴴ * Bᴴ
        let E₁₂ := B * L_k * L_kᴴ * Dᴴ
        let E₂₁ := D * L_k * L_kᴴ * Bᴴ
        let E₂₂ := D * L_k * L_kᴴ * Dᴴ
        let S := E₁₁ - E₁₂ * (sigmaMat + E₂₂)⁻¹ * E₂₁
        IsUnit (sigmaMat + E₂₂).det ∧
        IsUnit S.det ∧
        (Aᴴ * R_L⁻¹ * A)⁻¹ = S ∧
        (Aᴴ * R_L⁻¹ * A)⁻¹ * Aᴴ * R_L⁻¹ = B - E₁₂ * (sigmaMat + E₂₂)⁻¹ * D := by
  obtain ⟨r, C, D, sigmaMat, hSigma, hRC, hBC, hDA, hDC, hABCD⟩ :=
    exists_orthonormal_range_split A B R₀ hBA hR₀_psd hBR₀ hsup
  exact ⟨r, C, D, sigmaMat, hSigma, hRC, hBC, hDA, hDC, hABCD, fun L_k hRL ↦
    schurComplement_glse_limit_eq_sub_of_split A B R₀ C D sigmaMat
      hBA hSigma hRC hBC hDA hDC hABCD L_k hRL⟩

/-- Non-vacuity (`Filter.NeBot`) of the punctured neighborhood filter of invertible perturbed
covariances `{L_k : Matrix Q Q 𝕜 | IsUnit (R₀ + L_k * L_kᴴ).det}` at `0` for any
positive-semidefinite matrix `R₀`. -/
theorem neBot_nhdsWithin_isUnit_add_mul_conjTranspose
    {R₀ : Matrix Q Q 𝕜} (hR₀ : R₀.PosSemidef) :
    (nhdsWithin (0 : Matrix Q Q 𝕜)
      {L_k : Matrix Q Q 𝕜 | IsUnit (R₀ + L_k * L_kᴴ).det}).NeBot := by
  have hmap : Filter.Tendsto (fun σ : ℝ ↦ ((σ : 𝕜) • (1 : Matrix Q Q 𝕜)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhdsWithin 0 {L_k : Matrix Q Q 𝕜 | IsUnit (R₀ + L_k * L_kᴴ).det}) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous fun σ : ℝ ↦ ((σ : 𝕜) • (1 : Matrix Q Q 𝕜)) :=
        (RCLike.continuous_ofReal (K := 𝕜)).smul continuous_const
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ_ne : (σ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hσ).ne'
      have hdet : IsUnit (((σ : 𝕜) • (1 : Matrix Q Q 𝕜)).det) := by
        rw [Matrix.det_smul, Matrix.det_one, mul_one]
        exact (IsUnit.mk0 (σ : 𝕜) hσ_ne).pow _
      have hLU : IsUnit ((σ : 𝕜) • (1 : Matrix Q Q 𝕜)) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr hdet
      have hLpos : (((σ : 𝕜) • (1 : Matrix Q Q 𝕜)) * ((σ : 𝕜) • (1 : Matrix Q Q 𝕜))ᴴ).PosDef :=
        Matrix.PosDef.mul_conjTranspose_self _ (Matrix.vecMul_injective_of_isUnit hLU)
      have hpos := hLpos.posSemidef_add hR₀
      exact (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  exact hmap.neBot

/-- Convergence of the generalized LSE limit
`(Aᴴ * (R₀ + L_k * L_kᴴ)⁻¹ * A)⁻¹ * Aᴴ * (R₀ + L_k * L_kᴴ)⁻¹`
to `B` as `L_k → 0` over `{L_k | IsUnit (R₀ + L_k * L_kᴴ).det}`. -/
theorem tendsto_glse_limit_nhdsWithin
    (A : Matrix Q P 𝕜) (B : Matrix P Q 𝕜) (R₀ : Matrix Q Q 𝕜)
    (hBA : B * A = 1) (hR₀_psd : R₀.PosSemidef) (hBR₀ : B * R₀ = 0)
    (hsup : LinearMap.range A.mulVecLin ⊔ LinearMap.range R₀.mulVecLin = ⊤) :
    Filter.Tendsto
      (fun L_k : Matrix Q Q 𝕜 ↦
        (Aᴴ * (R₀ + L_k * L_kᴴ)⁻¹ * A)⁻¹ * Aᴴ * (R₀ + L_k * L_kᴴ)⁻¹)
      (nhdsWithin 0 {L_k : Matrix Q Q 𝕜 | IsUnit (R₀ + L_k * L_kᴴ).det})
      (nhds B) := by
  obtain ⟨r, C, D, sigmaMat, hSigma, _, _, _, _, _, hspec⟩ :=
    exists_schurComplement_glse_limit_eq_sub A B R₀ hBA hR₀_psd hBR₀ hsup
  have hev : (fun L_k : Matrix Q Q 𝕜 ↦
        (Aᴴ * (R₀ + L_k * L_kᴴ)⁻¹ * A)⁻¹ * Aᴴ * (R₀ + L_k * L_kᴴ)⁻¹) =ᶠ[
      nhdsWithin 0 {L_k : Matrix Q Q 𝕜 | IsUnit (R₀ + L_k * L_kᴴ).det}]
      fun L_k ↦ B - (B * L_k * L_kᴴ * Dᴴ) * (sigmaMat + D * L_k * L_kᴴ * Dᴴ)⁻¹ * D := by
    filter_upwards [self_mem_nhdsWithin] with L_k hL
    exact (hspec L_k hL).2.2.2
  have hcont_Ldag : Continuous fun L_k : Matrix Q Q 𝕜 ↦ L_kᴴ := by
    refine continuous_matrix fun i j ↦ ?_
    exact continuous_star.comp (continuous_id.matrix_elem j i)
  have hcont_LL : Continuous fun L_k : Matrix Q Q 𝕜 ↦ L_k * L_kᴴ :=
    continuous_id.matrix_mul hcont_Ldag
  have hcont_E12 : Continuous fun L_k : Matrix Q Q 𝕜 ↦ B * L_k * L_kᴴ * Dᴴ := by
    have h1 : Continuous fun L_k : Matrix Q Q 𝕜 ↦ B * (L_k * L_kᴴ) * Dᴴ :=
      (continuous_const.matrix_mul hcont_LL).matrix_mul continuous_const
    simpa only [Matrix.mul_assoc] using h1
  have hcont_DK : Continuous fun L_k : Matrix Q Q 𝕜 ↦ sigmaMat + D * L_k * L_kᴴ * Dᴴ := by
    have h1 : Continuous fun L_k : Matrix Q Q 𝕜 ↦ sigmaMat + D * (L_k * L_kᴴ) * Dᴴ :=
      continuous_const.add ((continuous_const.matrix_mul hcont_LL).matrix_mul continuous_const)
    simpa only [Matrix.mul_assoc] using h1
  have hdet0 : (sigmaMat + D * (0 : Matrix Q Q 𝕜) * (0 : Matrix Q Q 𝕜)ᴴ * Dᴴ).det ≠ 0 := by
    simpa using ((Matrix.isUnit_iff_isUnit_det sigmaMat).mp hSigma.isUnit).ne_zero
  have hcont_DKinv : ContinuousAt
      (fun L_k : Matrix Q Q 𝕜 ↦ (sigmaMat + D * L_k * L_kᴴ * Dᴴ)⁻¹) 0 :=
    ContinuousAt.matrix_inv hcont_DK.continuousAt hdet0
  have hcont_mul₁ : Continuous
      fun p : Matrix P (Fin r) 𝕜 × Matrix (Fin r) (Fin r) 𝕜 ↦ p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  have hcont_mul₂ : Continuous
      fun p : Matrix P (Fin r) 𝕜 × Matrix (Fin r) Q 𝕜 ↦ p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  have hcont_prod1 : ContinuousAt
      (fun L_k : Matrix Q Q 𝕜 ↦
        (B * L_k * L_kᴴ * Dᴴ) * (sigmaMat + D * L_k * L_kᴴ * Dᴴ)⁻¹) 0 :=
    (hcont_mul₁.tendsto _).comp (hcont_E12.continuousAt.prodMk hcont_DKinv)
  have hcont_rhs : ContinuousAt
      (fun L_k : Matrix Q Q 𝕜 ↦
        B - (B * L_k * L_kᴴ * Dᴴ) * (sigmaMat + D * L_k * L_kᴴ * Dᴴ)⁻¹ * D) 0 :=
    continuousAt_const.sub
      ((hcont_mul₂.tendsto _).comp (hcont_prod1.prodMk continuousAt_const))
  have h0 := hcont_rhs.tendsto
  simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero] at h0
  exact (h0.mono_left nhdsWithin_le_nhds).congr' hev.symm

end SchurComplementAndTheorem3

section Theorem3MIMO

variable {𝕜 ι T : Type*} {P Q : ι → Type*}
variable [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype T]
variable [∀ k, Fintype (P k)] [∀ k, DecidableEq (P k)] [∀ k, Fintype (Q k)] [∀ k, DecidableEq (Q k)]

omit [∀ k, DecidableEq (P k)] [∀ k, DecidableEq (Q k)] in
private lemma reducing_mul_interferenceCov_eq_zero
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (k : ι) :
    B k * interferenceCov H W k = 0 := by
  rw [interferenceCov_eq_sum, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← reducedChannelMatrix_def,
    hRCZF.1 k j (Finset.ne_of_mem_erase hj), Matrix.zero_mul]

omit [∀ k, DecidableEq (P k)] in
/-- Non-vacuity (`Filter.NeBot`) of the punctured neighborhood filter of invertible total noise
covariances `{L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det}` at `0`. -/
theorem neBot_nhdsWithin_isUnit_totalNoiseCov
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (k : ι) :
    (nhdsWithin (0 : Matrix (Q k) (Q k) 𝕜)
      {L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det}).NeBot :=
  neBot_nhdsWithin_isUnit_add_mul_conjTranspose (posSemidef_interferenceCov H W k)

/-- **Theorem 3 (`\label{theorem:qr_mld_2}`, linear part)**:
in the noisy MIMO system with maximal RCZF precoding (`rk B_i = rk W_i` and `V_k W_k = 1`),
as `L_k → 0` (through external noise matrices making `R_k = R_{0,k} + L_k L_kᴴ` invertible), the
linear part $\mathcal{R}_k⁻¹ Q_kᴴ \mathcal{L}_k⁻¹$ of any Cholesky + thin QR factorization of
$R_k$ and $\mathcal{L}_k⁻¹ A_k$ converges to `B k` (the unique interference-canceling detector). -/
theorem tendsto_qrMldLinearPart_nhdsWithin
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ i, (B i).rank = (W i).rank)
    {k : ι} (hself : reducedChannelMatrix H B k * W k = 1)
    (L_chol : Matrix (Q k) (Q k) 𝕜 → Matrix (Q k) (Q k) 𝕜)
    (Q_mat : Matrix (Q k) (Q k) 𝕜 → Matrix (Q k) (P k) 𝕜)
    (R_mat : Matrix (Q k) (Q k) 𝕜 → Matrix (P k) (P k) 𝕜)
    (hchol : ∀ L_k, IsUnit (totalNoiseCov H W k L_k).det →
      L_chol L_k * (L_chol L_k)ᴴ = totalNoiseCov H W k L_k ∧ IsUnit (L_chol L_k).det)
    (hqr : ∀ L_k, IsUnit (totalNoiseCov H W k L_k).det →
      (Q_mat L_k)ᴴ * Q_mat L_k = 1 ∧ IsUnit (R_mat L_k).det ∧
        (L_chol L_k)⁻¹ * transmittingMatrix H W k = Q_mat L_k * R_mat L_k) :
    Filter.Tendsto
      (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦ qrMldLinearPart (L_chol L_k) (Q_mat L_k) (R_mat L_k))
      (nhdsWithin 0 {L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det})
      (nhds (B k)) := by
  have hBA : B k * transmittingMatrix H W k = 1 := by
    rw [transmittingMatrix_def, ← Matrix.mul_assoc, ← reducedChannelMatrix_def]
    exact hself
  have hsup := (compl_range_transmittingMatrix_interferenceCov hRCZF hmax hrank k).2
  have hlim := tendsto_glse_limit_nhdsWithin (transmittingMatrix H W k) (B k)
    (interferenceCov H W k) hBA (posSemidef_interferenceCov H W k)
    (reducing_mul_interferenceCov_eq_zero hRCZF k) hsup
  have hev : (fun L_k ↦ qrMldLinearPart (L_chol L_k) (Q_mat L_k) (R_mat L_k)) =ᶠ[
      nhdsWithin 0 {L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det}]
      fun L_k ↦ ((transmittingMatrix H W k)ᴴ * (interferenceCov H W k + L_k * L_kᴴ)⁻¹ *
        transmittingMatrix H W k)⁻¹ * (transmittingMatrix H W k)ᴴ *
        (interferenceCov H W k + L_k * L_kᴴ)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with L_k hL
    obtain ⟨hLL, hLdet⟩ := hchol L_k hL
    obtain ⟨hQ, hRdet, hQR⟩ := hqr L_k hL
    rw [qrMldLinearPart_eq_glse_limit hLL hLdet hQ hRdet hQR, totalNoiseCov_def]
  exact hlim.congr' hev.symm

/-- **Theorem 3 (`\label{theorem:qr_mld_2}`, restored signal via QR-MLD linear part)**:
applying the QR-MLD linear part $\mathcal{R}_k⁻¹ Q_kᴴ \mathcal{L}_k⁻¹$ to the noisy received vector
$H_k W s + L_k n'_k$ converges to the sent symbol vector `s k` as `L_k → 0`. -/
theorem tendsto_qrMldLinearPart_signal_nhdsWithin
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ i, (B i).rank = (W i).rank)
    {k : ι} (hself : reducedChannelMatrix H B k * W k = 1)
    (L_chol : Matrix (Q k) (Q k) 𝕜 → Matrix (Q k) (Q k) 𝕜)
    (Q_mat : Matrix (Q k) (Q k) 𝕜 → Matrix (Q k) (P k) 𝕜)
    (R_mat : Matrix (Q k) (Q k) 𝕜 → Matrix (P k) (P k) 𝕜)
    (hchol : ∀ L_k, IsUnit (totalNoiseCov H W k L_k).det →
      L_chol L_k * (L_chol L_k)ᴴ = totalNoiseCov H W k L_k ∧ IsUnit (L_chol L_k).det)
    (hqr : ∀ L_k, IsUnit (totalNoiseCov H W k L_k).det →
      (Q_mat L_k)ᴴ * Q_mat L_k = 1 ∧ IsUnit (R_mat L_k).det ∧
        (L_chol L_k)⁻¹ * transmittingMatrix H W k = Q_mat L_k * R_mat L_k)
    (s : ∀ j, P j → 𝕜) (n' : Q k → 𝕜) :
    Filter.Tendsto
      (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
        qrMldLinearPart (L_chol L_k) (Q_mat L_k) (R_mat L_k) *ᵥ
          ((H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s + L_k *ᵥ n'))
      (nhdsWithin 0 {L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det})
      (nhds (s k)) := by
  have hG := tendsto_qrMldLinearPart_nhdsWithin hRCZF hmax hrank hself L_chol Q_mat R_mat hchol hqr
  have hy : Filter.Tendsto
      (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
        (H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s + L_k *ᵥ n')
      (nhdsWithin 0 {L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det})
      (nhds ((H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s)) := by
    have hcont : Continuous fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
        (H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s + L_k *ᵥ n' :=
      continuous_const.add (continuous_id.matrix_mulVec continuous_const)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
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
        hRCZF.1 k j (Finset.ne_of_mem_erase hj), Matrix.zero_mulVec]
    rw [hself', hother, add_zero]
  simpa only [Function.comp_def, hrec] using hprod

/-- **Theorem 3 (`\label{theorem:qr_mld_2}`, chosen Cholesky + thin QR realization)**:
there exist Cholesky and thin QR factor functions on `{L_k | IsUnit (totalNoiseCov H W k L_k).det}`
whose QR-MLD linear part converges to `B k` as `L_k → 0`. -/
theorem tendsto_qrMld_chosen_nhdsWithin [∀ k, LinearOrder (P k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ i, (B i).rank = (W i).rank)
    {k : ι} (hself : reducedChannelMatrix H B k * W k = 1) :
    ∃ (L_chol : Matrix (Q k) (Q k) 𝕜 → Matrix (Q k) (Q k) 𝕜)
      (Q_mat : Matrix (Q k) (Q k) 𝕜 → Matrix (Q k) (P k) 𝕜)
      (R_mat : Matrix (Q k) (Q k) 𝕜 → Matrix (P k) (P k) 𝕜),
      (∀ L_k, IsUnit (totalNoiseCov H W k L_k).det →
        L_chol L_k * (L_chol L_k)ᴴ = totalNoiseCov H W k L_k ∧
        IsUnit (L_chol L_k).det ∧
        (Q_mat L_k)ᴴ * Q_mat L_k = 1 ∧
        (R_mat L_k).IsUpperTriangular ∧
        IsUnit (R_mat L_k).det ∧
        (L_chol L_k)⁻¹ * transmittingMatrix H W k = Q_mat L_k * R_mat L_k) ∧
      Filter.Tendsto
        (fun L_k ↦ qrMldLinearPart (L_chol L_k) (Q_mat L_k) (R_mat L_k))
        (nhdsWithin 0 {L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det})
        (nhds (B k)) := by
  classical
  have hAinj : Function.Injective (transmittingMatrix H W k).mulVec := by
    intro x y hxy
    have h1 := congrArg (B k *ᵥ ·) hxy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, transmittingMatrix_def,
      ← Matrix.mul_assoc, ← reducedChannelMatrix_def, hself, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
    exact h1
  have hex : ∀ L_k : Matrix (Q k) (Q k) 𝕜,
      ∃ (L : Matrix (Q k) (Q k) 𝕜) (Qm : Matrix (Q k) (P k) 𝕜) (Rm : Matrix (P k) (P k) 𝕜),
        IsUnit (totalNoiseCov H W k L_k).det →
          L * Lᴴ = totalNoiseCov H W k L_k ∧ IsUnit L.det ∧ Qmᴴ * Qm = 1 ∧
            Rm.IsUpperTriangular ∧ IsUnit Rm.det ∧
            L⁻¹ * transmittingMatrix H W k = Qm * Rm := by
    intro L_k
    by_cases hL : IsUnit (totalNoiseCov H W k L_k).det
    · have hpos : (totalNoiseCov H W k L_k).PosDef := by
        rw [(posSemidef_totalNoiseCov H W k L_k).posDef_iff_mulVec_injective]
        exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hL)
      obtain ⟨L, Qm, Rm, h1, h2, h3, h4, h5, h6⟩ :=
        exists_cholesky_and_thin_qr (totalNoiseCov H W k L_k) hpos (transmittingMatrix H W k) hAinj
      exact ⟨L, Qm, Rm, fun _ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · exact ⟨1, 0, 1, fun h ↦ absurd h hL⟩
  choose L_chol Q_mat R_mat hspec using hex
  exact ⟨L_chol, Q_mat, R_mat, hspec,
    tendsto_qrMldLinearPart_nhdsWithin hRCZF hmax hrank hself L_chol Q_mat R_mat
      (fun L_k hL ↦ ⟨(hspec L_k hL).1, (hspec L_k hL).2.1⟩)
      (fun L_k hL ↦ ⟨(hspec L_k hL).2.2.1, (hspec L_k hL).2.2.2.2.1,
        (hspec L_k hL).2.2.2.2.2⟩)⟩

/-- **Theorem 3 (`\label{theorem:qr_mld_2}`, isotropic high-SNR specialization)**:
for isotropic noise $L_k = \sigma I$ with $\sigma > 0$, as $\sigma \to 0^+$, the QR-MLD linear part
converges to `B k`. -/
theorem tendsto_qrMldLinearPart_isotropic_nhdsWithin_Ioi
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ i, (B i).rank = (W i).rank)
    {k : ι} (hself : reducedChannelMatrix H B k * W k = 1)
    (L_chol : Matrix (Q k) (Q k) 𝕜 → Matrix (Q k) (Q k) 𝕜)
    (Q_mat : Matrix (Q k) (Q k) 𝕜 → Matrix (Q k) (P k) 𝕜)
    (R_mat : Matrix (Q k) (Q k) 𝕜 → Matrix (P k) (P k) 𝕜)
    (hchol : ∀ L_k, IsUnit (totalNoiseCov H W k L_k).det →
      L_chol L_k * (L_chol L_k)ᴴ = totalNoiseCov H W k L_k ∧ IsUnit (L_chol L_k).det)
    (hqr : ∀ L_k, IsUnit (totalNoiseCov H W k L_k).det →
      (Q_mat L_k)ᴴ * Q_mat L_k = 1 ∧ IsUnit (R_mat L_k).det ∧
        (L_chol L_k)⁻¹ * transmittingMatrix H W k = Q_mat L_k * R_mat L_k) :
    Filter.Tendsto
      (fun σ : ℝ ↦
        qrMldLinearPart (L_chol ((σ : 𝕜) • 1)) (Q_mat ((σ : 𝕜) • 1)) (R_mat ((σ : 𝕜) • 1)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (B k)) := by
  have hlim :=
    tendsto_qrMldLinearPart_nhdsWithin hRCZF hmax hrank hself L_chol Q_mat R_mat hchol hqr
  have hmap : Filter.Tendsto (fun σ : ℝ ↦ ((σ : 𝕜) • (1 : Matrix (Q k) (Q k) 𝕜)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhdsWithin 0 {L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det}) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous fun σ : ℝ ↦ ((σ : 𝕜) • (1 : Matrix (Q k) (Q k) 𝕜)) :=
        (RCLike.continuous_ofReal (K := 𝕜)).smul continuous_const
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ_ne : (σ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hσ).ne'
      have hdet : IsUnit (((σ : 𝕜) • (1 : Matrix (Q k) (Q k) 𝕜)).det) := by
        rw [Matrix.det_smul, Matrix.det_one, mul_one]
        exact (IsUnit.mk0 (σ : 𝕜) hσ_ne).pow _
      exact (Matrix.isUnit_iff_isUnit_det _).mp
        (posDef_totalNoiseCov_of_isUnit H W k hdet).isUnit
  exact hlim.comp hmap

end Theorem3MIMO

section DiscretizedQRMLD

variable {𝕜 Q : Type*} [RCLike 𝕜] [Fintype Q] [DecidableEq Q] {p : ℕ}

private lemma inv_mul_conjTranspose_eq
    {L_chol R_L : Matrix Q Q 𝕜} (hLL : L_chol * L_cholᴴ = R_L) (hL : IsUnit L_chol.det) :
    R_L⁻¹ = L_cholᴴ⁻¹ * L_chol⁻¹ := by
  have hLdag : IsUnit L_cholᴴ.det := by rw [Matrix.det_conjTranspose]; exact hL.star
  rw [← hLL]
  apply Matrix.inv_eq_right_inv
  calc (L_chol * L_cholᴴ) * (L_cholᴴ⁻¹ * L_chol⁻¹)
      = L_chol * (L_cholᴴ * L_cholᴴ⁻¹) * L_chol⁻¹ := by simp only [Matrix.mul_assoc]
    _ = L_chol * L_chol⁻¹ := by rw [Matrix.mul_nonsing_inv L_cholᴴ hLdag, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv L_chol hL

private lemma norm_toLp_inv_mulVec_sq
    {L_chol R_L : Matrix Q Q 𝕜} (hLL : L_chol * L_cholᴴ = R_L) (hL : IsUnit L_chol.det)
    (w : Q → 𝕜) :
    ‖WithLp.toLp 2 (L_chol⁻¹ *ᵥ w)‖ ^ 2 = RCLike.re (star w ⬝ᵥ (R_L⁻¹ *ᵥ w)) := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_toLp_eq_dotProduct, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.conjTranspose_nonsing_inv,
    ← inv_mul_conjTranspose_eq hLL hL]

private lemma re_dotProduct_mulVec_inv_le_of_posSemidef
    {R₀ L_k : Matrix Q Q 𝕜} (hR₀ : R₀.PosSemidef) (hRL : IsUnit (R₀ + L_k * L_kᴴ).det)
    (v₀ n' : Q → 𝕜) :
    RCLike.re (star (R₀ *ᵥ v₀) ⬝ᵥ ((R₀ + L_k * L_kᴴ)⁻¹ *ᵥ (R₀ *ᵥ v₀))) ≤
      RCLike.re (star v₀ ⬝ᵥ (R₀ *ᵥ v₀)) ∧
    RCLike.re (star (L_k *ᵥ n') ⬝ᵥ ((R₀ + L_k * L_kᴴ)⁻¹ *ᵥ (L_k *ᵥ n'))) ≤
      ‖WithLp.toLp 2 n'‖ ^ 2 := by
  set R_L := R₀ + L_k * L_kᴴ
  have hRL_herm : R_L.IsHermitian :=
    hR₀.isHermitian.add (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])
  have hRLinv_herm : R_L⁻¹.IsHermitian := hRL_herm.inv
  have hPDP : R_L⁻¹ * R_L * R_L⁻¹ = R_L⁻¹ := by
    rw [Matrix.nonsing_inv_mul R_L hRL, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · have hblk_psd : (Matrix.fromBlocks R₀ R₀ R₀ R_L).PosSemidef := by
      have h1 : Matrix.fromBlocks R₀ R₀ R₀ R_L =
          (Matrix.fromCols (1 : Matrix Q Q 𝕜) 1)ᴴ * R₀ * Matrix.fromCols 1 1 +
            (Matrix.fromCols (0 : Matrix Q Q 𝕜) 1)ᴴ * (L_k * L_kᴴ) * Matrix.fromCols 0 1 := by
        rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
          Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
          Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
          Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
          Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
          Matrix.fromBlocks_add]
        simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
          add_zero, R_L]
      rw [h1]
      exact (hR₀.conjTranspose_mul_mul_same _).add
        ((Matrix.posSemidef_self_mul_conjTranspose L_k).conjTranspose_mul_mul_same _)
    have hblk' : (Matrix.fromBlocks R₀ R₀ R₀ᴴ R_L).PosSemidef := by
      simpa only [hR₀.isHermitian.eq] using hblk_psd
    have hschur : (R₀ - R₀ * R_L⁻¹ * R₀).PosSemidef := by
      simpa only [hR₀.isHermitian.eq] using hblk'.schur_complement₂₂ hRLinv_herm hPDP
    have hnonneg : (0 : 𝕜) ≤ star v₀ ⬝ᵥ ((R₀ - R₀ * R_L⁻¹ * R₀) *ᵥ v₀) :=
      hschur.dotProduct_mulVec_nonneg v₀
    have hre := (RCLike.nonneg_iff.mp hnonneg).1
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hre
    have heq : star (R₀ *ᵥ v₀) ⬝ᵥ (R_L⁻¹ *ᵥ (R₀ *ᵥ v₀)) =
        star v₀ ⬝ᵥ ((R₀ * R_L⁻¹ * R₀) *ᵥ v₀) := by
      rw [Matrix.star_mulVec, hR₀.isHermitian.eq, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rwa [heq]
  · have hblk_psd : (Matrix.fromBlocks (1 : Matrix Q Q 𝕜) L_kᴴ (L_kᴴ)ᴴ R_L).PosSemidef := by
      have h1 : Matrix.fromBlocks (1 : Matrix Q Q 𝕜) L_kᴴ (L_kᴴ)ᴴ R_L =
          (Matrix.fromCols (1 : Matrix Q Q 𝕜) L_kᴴ)ᴴ * (1 : Matrix Q Q 𝕜) *
              Matrix.fromCols 1 L_kᴴ +
            (Matrix.fromCols (0 : Matrix Q Q 𝕜) 1)ᴴ * R₀ * Matrix.fromCols 0 1 := by
        rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
          Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
          Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
          Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
          Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
          Matrix.fromBlocks_add]
        simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
          Matrix.conjTranspose_conjTranspose, add_zero, R_L, add_comm (L_k * L_kᴴ) R₀]
      rw [h1]
      exact (Matrix.PosSemidef.one.conjTranspose_mul_mul_same _).add
        (hR₀.conjTranspose_mul_mul_same _)
    have hschur : (1 - L_kᴴ * R_L⁻¹ * (L_kᴴ)ᴴ).PosSemidef :=
      hblk_psd.schur_complement₂₂ hRLinv_herm hPDP
    rw [Matrix.conjTranspose_conjTranspose] at hschur
    have hnonneg : (0 : 𝕜) ≤ star n' ⬝ᵥ ((1 - L_kᴴ * R_L⁻¹ * L_k) *ᵥ n') :=
      hschur.dotProduct_mulVec_nonneg n'
    have hre := (RCLike.nonneg_iff.mp hnonneg).1
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub,
      sub_nonneg] at hre
    have heq : star (L_k *ᵥ n') ⬝ᵥ (R_L⁻¹ *ᵥ (L_k *ᵥ n')) =
        star n' ⬝ᵥ ((L_kᴴ * R_L⁻¹ * L_k) *ᵥ n') := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hnorm : RCLike.re (star n' ⬝ᵥ n') = ‖WithLp.toLp 2 n'‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_toLp_eq_dotProduct]
    rwa [← heq, hnorm] at hre

omit [DecidableEq Q] in
private lemma norm_conjTranspose_mulVec_apply_le
    {Q_mat : Matrix Q (Fin p) 𝕜} (hQ : Q_matᴴ * Q_mat = 1) (v : Q → 𝕜) (i : Fin p) :
    ‖(Q_matᴴ *ᵥ v) i‖ ≤ ‖WithLp.toLp 2 v‖ := by
  let q_i : EuclideanSpace 𝕜 Q := WithLp.toLp 2 (fun q ↦ Q_mat q i)
  have hinner : (Q_matᴴ *ᵥ v) i = ⟪q_i, WithLp.toLp 2 v⟫_𝕜 := by
    simp only [q_i, PiLp.inner_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      RCLike.inner_apply, RCLike.star_def, mul_comm]
  have hq_norm : ‖q_i‖ = 1 := by
    have hsq : ‖q_i‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
      have h1 : ⟪q_i, q_i⟫_𝕜 = (Q_matᴴ * Q_mat) i i := by
        simp only [q_i, PiLp.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          RCLike.inner_apply, RCLike.star_def, mul_comm]
      rw [h1, hQ, Matrix.one_apply_eq, RCLike.one_re]
    nlinarith [norm_nonneg q_i]
  rw [hinner]
  calc ‖⟪q_i, WithLp.toLp 2 v⟫_𝕜‖
      ≤ ‖q_i‖ * ‖WithLp.toLp 2 v‖ := norm_inner_le_norm _ _
    _ = ‖WithLp.toLp 2 v‖ := by rw [hq_norm, one_mul]

private lemma inv_upperTriangular_diag_eq
    {R_mat : Matrix (Fin p) (Fin p) 𝕜} (hR : R_mat.IsUpperTriangular)
    (hdet : IsUnit R_mat.det) (i : Fin p) :
    R_mat⁻¹ i i = (R_mat i i)⁻¹ := by
  have hcol : R_mat⁻¹ *ᵥ Pi.single i 1 = backSubst R_mat (Pi.single i 1) :=
    (backSubst_eq_inv_mulVec hR hdet (Pi.single i 1)).symm
  have hgt : ∀ m : ℕ, ∀ j : Fin p, p - 1 - j.val ≤ m → i < j →
      backSubst R_mat (Pi.single i 1) j = 0 := by
    intro m
    induction m with
    | zero =>
      intro j hjm hij
      rw [backSubst_apply]
      have hno : ∀ l : Fin p, ¬ j < l := by
        intro l hjl
        have _hj : j.val < p := j.isLt
        have _hl : l.val < p := l.isLt
        have _hjl : j.val < l.val := hjl
        omega
      have hsum : (∑ l : Fin p,
          if j < l then R_mat j l * backSubst R_mat (Pi.single i 1) l else 0) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by simp [hno l]
      rw [hsum, sub_zero, Pi.single_eq_of_ne hij.ne', zero_div]
    | succ m ih =>
      intro j hjm hij
      rw [backSubst_apply]
      have hsum : (∑ l : Fin p,
          if j < l then R_mat j l * backSubst R_mat (Pi.single i 1) l else 0) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        split_ifs with hjl
        · have _hj : j.val < p := j.isLt
          have _hl : l.val < p := l.isLt
          have _hjl : j.val < l.val := hjl
          rw [ih l (by omega) (hij.trans hjl), mul_zero]
        · rfl
      rw [hsum, sub_zero, Pi.single_eq_of_ne hij.ne', zero_div]
  have hi_val : backSubst R_mat (Pi.single i 1) i = (R_mat i i)⁻¹ := by
    rw [backSubst_apply]
    have hsum : (∑ l : Fin p,
        if i < l then R_mat i l * backSubst R_mat (Pi.single i 1) l else 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with hil
      · rw [hgt (p - 1 - l.val) l le_rfl hil, mul_zero]
      · rfl
    rw [hsum, sub_zero, Pi.single_eq_same, one_div]
  have h_entry : (R_mat⁻¹ *ᵥ Pi.single i 1) i = R_mat⁻¹ i i := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [← h_entry, hcol, hi_val]

private lemma norm_inv_diag_sq_le_sum
    {r : ℕ} {A : Matrix Q (Fin p) 𝕜} {B : Matrix (Fin p) Q 𝕜}
    {D : Matrix (Fin r) Q 𝕜} {sigmaMat : Matrix (Fin r) (Fin r) 𝕜}
    (hSigma : sigmaMat.PosDef)
    {R_L L_k L_chol : Matrix Q Q 𝕜} {Q_mat : Matrix Q (Fin p) 𝕜}
    {R_mat : Matrix (Fin p) (Fin p) 𝕜}
    (hLL : L_chol * L_cholᴴ = R_L) (hLdet : IsUnit L_chol.det)
    (hQ : Q_matᴴ * Q_mat = 1) (hRtri : R_mat.IsUpperTriangular)
    (hRdet : IsUnit R_mat.det) (hQR : L_chol⁻¹ * A = Q_mat * R_mat)
    (hS : (Aᴴ * R_L⁻¹ * A)⁻¹ =
      B * L_k * L_kᴴ * Bᴴ -
        (B * L_k * L_kᴴ * Dᴴ) * (sigmaMat + D * L_k * L_kᴴ * Dᴴ)⁻¹ * (D * L_k * L_kᴴ * Bᴴ))
    (i : Fin p) :
    ‖(R_mat i i)⁻¹‖ ^ 2 ≤ ∑ q : Q, ‖(B * L_k) i q‖ ^ 2 := by
  have hRmat_dag : IsUnit R_matᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact hRdet.star
  have hA : A = L_chol * Q_mat * R_mat := by
    calc A = (L_chol * L_chol⁻¹) * A := by rw [Matrix.mul_nonsing_inv L_chol hLdet, Matrix.one_mul]
      _ = L_chol * (L_chol⁻¹ * A) := Matrix.mul_assoc _ _ _
      _ = L_chol * (Q_mat * R_mat) := by rw [hQR]
      _ = L_chol * Q_mat * R_mat := (Matrix.mul_assoc _ _ _).symm
  have hLdag : IsUnit L_cholᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact hLdet.star
  have hRL_inv : R_L⁻¹ = L_cholᴴ⁻¹ * L_chol⁻¹ := inv_mul_conjTranspose_eq hLL hLdet
  have hGram : Aᴴ * R_L⁻¹ * A = R_matᴴ * R_mat := by
    have hAdag : Aᴴ = R_matᴴ * Q_matᴴ * L_cholᴴ := by
      rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    calc Aᴴ * R_L⁻¹ * A
        = (R_matᴴ * Q_matᴴ * L_cholᴴ) * (L_cholᴴ⁻¹ * L_chol⁻¹) * (L_chol * Q_mat * R_mat) := by
          rw [hAdag, hRL_inv, hA]
      _ = R_matᴴ * Q_matᴴ * (L_cholᴴ * L_cholᴴ⁻¹) * (L_chol⁻¹ * L_chol) * Q_mat * R_mat := by
          simp only [Matrix.mul_assoc]
      _ = R_matᴴ * (Q_matᴴ * Q_mat) * R_mat := by
          rw [Matrix.mul_nonsing_inv L_cholᴴ hLdag, Matrix.nonsing_inv_mul L_chol hLdet]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = R_matᴴ * R_mat := by rw [hQ, Matrix.mul_one]
  have hRinv_prod : R_mat⁻¹ * R_mat⁻¹ᴴ = (Aᴴ * R_L⁻¹ * A)⁻¹ := by
    rw [hGram, Matrix.conjTranspose_nonsing_inv]
    symm
    apply Matrix.inv_eq_left_inv
    calc (R_mat⁻¹ * R_matᴴ⁻¹) * (R_matᴴ * R_mat)
        = R_mat⁻¹ * (R_matᴴ⁻¹ * R_matᴴ) * R_mat := by simp only [Matrix.mul_assoc]
      _ = R_mat⁻¹ * R_mat := by rw [Matrix.nonsing_inv_mul R_matᴴ hRmat_dag, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul R_mat hRdet
  have hdiag_le : ‖(R_mat i i)⁻¹‖ ^ 2 ≤ RCLike.re ((R_mat⁻¹ * R_mat⁻¹ᴴ) i i) := by
    rw [← inv_upperTriangular_diag_eq hRtri hRdet i, Matrix.mul_apply, map_sum]
    have hterm : ‖R_mat⁻¹ i i‖ ^ 2 = RCLike.re (R_mat⁻¹ i i * R_mat⁻¹ᴴ i i) := by
      rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, RCLike.re_ofReal_pow]
    rw [hterm]
    refine Finset.single_le_sum (f := fun j ↦ RCLike.re (R_mat⁻¹ i j * R_mat⁻¹ᴴ j i))
      (fun j _ ↦ ?_) (Finset.mem_univ i)
    rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, RCLike.re_ofReal_pow]
    exact sq_nonneg _
  have hDK_pos : (sigmaMat + D * L_k * L_kᴴ * Dᴴ).PosDef := by
    have hE22 : D * L_k * L_kᴴ * Dᴴ = (D * L_k) * (D * L_k)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hE22]
    exact hSigma.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose (D * L_k))
  have hsub_psd :
      ((B * L_k * L_kᴴ * Dᴴ) * (sigmaMat + D * L_k * L_kᴴ * Dᴴ)⁻¹ *
        (D * L_k * L_kᴴ * Bᴴ)).PosSemidef := by
    have hE12_dag : (B * L_k * L_kᴴ * Dᴴ)ᴴ = D * L_k * L_kᴴ * Bᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← hE12_dag]
    exact hDK_pos.inv.posSemidef.mul_mul_conjTranspose_same _
  have hS_le : RCLike.re ((R_mat⁻¹ * R_mat⁻¹ᴴ) i i) ≤
      RCLike.re ((B * L_k * L_kᴴ * Bᴴ) i i) := by
    rw [hRinv_prod, hS, Matrix.sub_apply, map_sub]
    have hdiag0 : (0 : 𝕜) ≤
        ((B * L_k * L_kᴴ * Dᴴ) * (sigmaMat + D * L_k * L_kᴴ * Dᴴ)⁻¹ *
          (D * L_k * L_kᴴ * Bᴴ)) i i := hsub_psd.diag_nonneg
    have hre0 := (RCLike.nonneg_iff.mp hdiag0).1
    linarith
  have hE11_eq : RCLike.re ((B * L_k * L_kᴴ * Bᴴ) i i) = ∑ q : Q, ‖(B * L_k) i q‖ ^ 2 := by
    have hfac : B * L_k * L_kᴴ * Bᴴ = (B * L_k) * (B * L_k)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hfac, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, RCLike.re_ofReal_pow]
  exact hdiag_le.trans (hS_le.trans_eq hE11_eq)

/-- **Theorem 3 (`\label{theorem:qr_mld_2}`, discretized nonlinear QR-MLD symbol recovery)**:
for any constellation slicer `slice : 𝕜 → 𝕜` that is locally constant at each sent symbol `s k i`
(`∀ i, ∀ᶠ w in nhds (s k i), slice w = s k i`), as `L_k → 0` through external noise matrices
making `R_k = R_{0,k} + L_k L_kᴴ` invertible, the recursive symbol-by-symbol discretized QR-MLD
detector (`qrMldDetect`) recovers the exact sent symbol vector `s k` for all sufficiently
small `L_k`. -/
theorem eventually_qrMldDetect_eq_of_locallyConstant_slice
    {ι T : Type*} {p : ι → ℕ} {Q : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype T] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)]
    {H : ∀ j, Matrix (Q j) T 𝕜} {W : ∀ j, Matrix T (Fin (p j)) 𝕜}
    {B : ∀ j, Matrix (Fin (p j)) (Q j) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ i, (B i).rank = (W i).rank)
    {k : ι} (hself : reducedChannelMatrix H B k * W k = 1)
    (L_chol : Matrix (Q k) (Q k) 𝕜 → Matrix (Q k) (Q k) 𝕜)
    (Q_mat : Matrix (Q k) (Q k) 𝕜 → Matrix (Q k) (Fin (p k)) 𝕜)
    (R_mat : Matrix (Q k) (Q k) 𝕜 → Matrix (Fin (p k)) (Fin (p k)) 𝕜)
    (hchol : ∀ L_k, IsUnit (totalNoiseCov H W k L_k).det →
      L_chol L_k * (L_chol L_k)ᴴ = totalNoiseCov H W k L_k ∧ IsUnit (L_chol L_k).det)
    (hqr : ∀ L_k, IsUnit (totalNoiseCov H W k L_k).det →
      (Q_mat L_k)ᴴ * Q_mat L_k = 1 ∧ (R_mat L_k).IsUpperTriangular ∧ IsUnit (R_mat L_k).det ∧
        (L_chol L_k)⁻¹ * transmittingMatrix H W k = Q_mat L_k * R_mat L_k)
    (s : ∀ j, Fin (p j) → 𝕜) (n' : Q k → 𝕜) (slice : 𝕜 → 𝕜)
    (hslice : ∀ i : Fin (p k), ∀ᶠ w in nhds (s k i), slice w = s k i) :
    ∀ᶠ L_k : Matrix (Q k) (Q k) 𝕜 in
      nhdsWithin 0 {L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det},
      qrMldDetect (R_mat L_k) slice
        ((Q_mat L_k)ᴴ *ᵥ ((L_chol L_k)⁻¹ *ᵥ
          ((H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s + L_k *ᵥ n'))) =
        s k := by
  set A_k := transmittingMatrix H W k
  set B_k := B k
  set R₀ := interferenceCov H W k
  have hBA : B_k * A_k = 1 := by
    rw [show A_k = H k * W k from rfl, ← Matrix.mul_assoc, ← reducedChannelMatrix_def]
    exact hself
  have hsup := (compl_range_transmittingMatrix_interferenceCov hRCZF hmax hrank k).2
  obtain ⟨r, C, D, sigmaMat, hSigma, _, _, _, _, _, hspec⟩ :=
    exists_schurComplement_glse_limit_eq_sub A_k B_k R₀ hBA (posSemidef_interferenceCov H W k)
      (reducing_mul_interferenceCov_eq_zero hRCZF k) hsup
  let u : Q k → 𝕜 := ∑ j ∈ Finset.univ.erase k, (H k * W j) *ᵥ s j
  have hu_mem : u ∈ LinearMap.range R₀.mulVecLin := by
    rw [range_interferenceCov_eq_interferenceSubspace H W k]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    exact Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem hjk ⟨s j, by simp [Matrix.mulVec_mulVec]⟩)
  obtain ⟨v₀, hv₀⟩ := hu_mem
  have hv₀_eq : R₀ *ᵥ v₀ = u := hv₀
  have hsig_decomp : (H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s =
      A_k *ᵥ s k + u := by
    rw [mul_commonPrecodingMatrix_mulVec, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    rfl
  let M_const : ℝ := Real.sqrt (max 0 (RCLike.re (star v₀ ⬝ᵥ (R₀ *ᵥ v₀)))) + ‖WithLp.toLp 2 n'‖
  have hdiag_tendsto : ∀ i : Fin (p k),
      Filter.Tendsto (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦ (R_mat L_k i i)⁻¹)
        (nhdsWithin 0 {L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det})
        (nhds 0) := by
    intro i
    have hsum_cont : Continuous fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
        ∑ q : Q k, ‖(B_k * L_k) i q‖ ^ 2 := by
      have hterm : ∀ q : Q k, Continuous fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
          ‖(B_k * L_k) i q‖ ^ 2 := fun q ↦
        (continuous_norm.comp ((continuous_const.matrix_mul continuous_id).matrix_elem i q)).pow 2
      have hgen : ∀ s : Finset (Q k), Continuous fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
          ∑ q ∈ s, ‖(B_k * L_k) i q‖ ^ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hterm a).add ih
      exact hgen Finset.univ
    have hsum0 : Filter.Tendsto (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
        ∑ q : Q k, ‖(B_k * L_k) i q‖ ^ 2)
        (nhdsWithin 0 {L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det})
        (nhds 0) := by
      have h0 : Filter.Tendsto (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
          ∑ q : Q k, ‖(B_k * L_k) i q‖ ^ 2) (nhds 0) (nhds 0) := by
        simpa using hsum_cont.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum0
      simpa using hsqrt)
    filter_upwards [self_mem_nhdsWithin] with L_k hL
    obtain ⟨hLL, hLdet⟩ := hchol L_k hL
    obtain ⟨hQ, hRtri, hRdet, hQR⟩ := hqr L_k hL
    have hsq := norm_inv_diag_sq_le_sum hSigma hLL hLdet hQ hRtri hRdet hQR
      (hspec L_k hL).2.2.1 i
    exact Real.le_sqrt_of_sq_le hsq
  have herr_tendsto : ∀ i : Fin (p k),
      Filter.Tendsto
        (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
          (R_mat L_k i i)⁻¹ *
            ((Q_mat L_k)ᴴ *ᵥ ((L_chol L_k)⁻¹ *ᵥ (u + L_k *ᵥ n'))) i)
        (nhdsWithin 0 {L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det})
        (nhds 0) := by
    intro i
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      have hmul := (hdiag_tendsto i).norm.mul_const M_const
      simpa only [norm_zero, zero_mul] using hmul)
    filter_upwards [self_mem_nhdsWithin] with L_k hL
    obtain ⟨hLL, hLdet⟩ := hchol L_k hL
    obtain ⟨hQ, _, _, _⟩ := hqr L_k hL
    have hq_le := norm_conjTranspose_mulVec_apply_le hQ
      ((L_chol L_k)⁻¹ *ᵥ (u + L_k *ᵥ n')) i
    have hsplit : WithLp.toLp 2 ((L_chol L_k)⁻¹ *ᵥ (u + L_k *ᵥ n')) =
        WithLp.toLp 2 ((L_chol L_k)⁻¹ *ᵥ u) +
          WithLp.toLp 2 ((L_chol L_k)⁻¹ *ᵥ (L_k *ᵥ n')) := by
      ext q
      simp [Matrix.mulVec_add]
    have htri : ‖WithLp.toLp 2 ((L_chol L_k)⁻¹ *ᵥ (u + L_k *ᵥ n'))‖ ≤
        ‖WithLp.toLp 2 ((L_chol L_k)⁻¹ *ᵥ u)‖ +
          ‖WithLp.toLp 2 ((L_chol L_k)⁻¹ *ᵥ (L_k *ᵥ n'))‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    have hbounds := re_dotProduct_mulVec_inv_le_of_posSemidef
      (posSemidef_interferenceCov H W k) hL v₀ n'
    have hu_le : ‖WithLp.toLp 2 ((L_chol L_k)⁻¹ *ᵥ u)‖ ≤
        Real.sqrt (max 0 (RCLike.re (star v₀ ⬝ᵥ (R₀ *ᵥ v₀)))) := by
      apply Real.le_sqrt_of_sq_le
      rw [norm_toLp_inv_mulVec_sq hLL hLdet u, ← hv₀_eq]
      exact hbounds.1.trans (le_max_right _ _)
    have hn_le : ‖WithLp.toLp 2 ((L_chol L_k)⁻¹ *ᵥ (L_k *ᵥ n'))‖ ≤ ‖WithLp.toLp 2 n'‖ := by
      have hsq : ‖WithLp.toLp 2 ((L_chol L_k)⁻¹ *ᵥ (L_k *ᵥ n'))‖ ^ 2 ≤ ‖WithLp.toLp 2 n'‖ ^ 2 := by
        rw [norm_toLp_inv_mulVec_sq hLL hLdet (L_k *ᵥ n')]
        exact hbounds.2
      nlinarith [norm_nonneg (WithLp.toLp 2 ((L_chol L_k)⁻¹ *ᵥ (L_k *ᵥ n'))),
        norm_nonneg (WithLp.toLp 2 n')]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hq_le.trans (htri.trans (add_le_add hu_le hn_le)))
      (norm_nonneg _)
  have hstep_ev : ∀ i : Fin (p k), ∀ᶠ L_k : Matrix (Q k) (Q k) 𝕜 in
      nhdsWithin 0 {L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det},
      slice (s k i + (R_mat L_k i i)⁻¹ *
        ((Q_mat L_k)ᴴ *ᵥ ((L_chol L_k)⁻¹ *ᵥ (u + L_k *ᵥ n'))) i) = s k i := by
    intro i
    have hshift : Filter.Tendsto
        (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
          s k i + (R_mat L_k i i)⁻¹ *
            ((Q_mat L_k)ᴴ *ᵥ ((L_chol L_k)⁻¹ *ᵥ (u + L_k *ᵥ n'))) i)
        (nhdsWithin 0 {L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det})
        (nhds (s k i)) := by
      simpa using tendsto_const_nhds.add (herr_tendsto i)
    exact hshift.eventually (hslice i)
  have hall_ev : ∀ᶠ L_k : Matrix (Q k) (Q k) 𝕜 in
      nhdsWithin 0 {L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det},
      IsUnit (totalNoiseCov H W k L_k).det ∧
        ∀ i : Fin (p k), slice (s k i + (R_mat L_k i i)⁻¹ *
          ((Q_mat L_k)ᴴ *ᵥ ((L_chol L_k)⁻¹ *ᵥ (u + L_k *ᵥ n'))) i) = s k i :=
    Filter.Eventually.and self_mem_nhdsWithin (Filter.eventually_all.mpr hstep_ev)
  filter_upwards [hall_ev] with L_k ⟨hL, hL_slice⟩
  obtain ⟨hLL, hLdet⟩ := hchol L_k hL
  obtain ⟨hQ, hRtri, hRdet, hQR⟩ := hqr L_k hL
  have hdiag_ne : ∀ i : Fin (p k), R_mat L_k i i ≠ 0 := by
    have hprod : ∏ i : Fin (p k), R_mat L_k i i ≠ 0 := by
      rw [← Matrix.det_of_isUpperTriangular hRtri]
      exact hRdet.ne_zero
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  set z : Fin (p k) → 𝕜 := (Q_mat L_k)ᴴ *ᵥ ((L_chol L_k)⁻¹ *ᵥ
    ((H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s + L_k *ᵥ n'))
  have hz_eq : z = R_mat L_k *ᵥ s k +
      (Q_mat L_k)ᴴ *ᵥ ((L_chol L_k)⁻¹ *ᵥ (u + L_k *ᵥ n')) := by
    dsimp only [z]
    rw [hsig_decomp, add_assoc, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (Q_mat L_k)ᴴ (L_chol L_k)⁻¹ A_k,
      hQR, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  have hmul : ∀ i : Fin (p k), (R_mat L_k *ᵥ s k) i =
      R_mat L_k i i * s k i + ∑ j : Fin (p k), if i < j then R_mat L_k i j * s k j else 0 := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    have hsplit : ∀ j : Fin (p k), R_mat L_k i j * s k j =
        (if j = i then R_mat L_k i i * s k i else 0) +
          (if i < j then R_mat L_k i j * s k j else 0) := by
      intro j
      rcases lt_trichotomy i j with hij | rfl | hij
      · simp [hij.ne', hij]
      · simp
      · simp [hij.ne, not_lt_of_gt hij, hRtri hij]
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_eq_single i]
    · simp only [ite_true]
    · intro j _ hji
      simp only [hji, ite_false]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  suffices hmain : ∀ m : ℕ, ∀ i : Fin (p k), p k - 1 - i.val ≤ m →
      qrMldDetect (R_mat L_k) slice z i = s k i by
    ext i
    exact hmain (p k - 1 - i.val) i le_rfl
  intro m
  induction m with
  | zero =>
    intro i him
    rw [qrMldDetect_apply]
    have hno : ∀ j : Fin (p k), ¬ i < j := by
      intro j hij
      have _hi : i.val < p k := i.isLt
      have _hj : j.val < p k := j.isLt
      have _hij : i.val < j.val := hij
      omega
    have hsum0 : (∑ j : Fin (p k),
        if i < j then R_mat L_k i j * qrMldDetect (R_mat L_k) slice z j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hno j]
    have htail : (∑ j : Fin (p k), if i < j then R_mat L_k i j * s k j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hno j]
    have hzi : z i = R_mat L_k i i * s k i +
        ((Q_mat L_k)ᴴ *ᵥ ((L_chol L_k)⁻¹ *ᵥ (u + L_k *ᵥ n'))) i := by
      rw [hz_eq, Pi.add_apply, hmul i, htail, add_zero]
    rw [hsum0, sub_zero, hzi, add_div, mul_div_cancel_left₀ _ (hdiag_ne i), div_eq_inv_mul]
    exact hL_slice i
  | succ m ih =>
    intro i him
    rw [qrMldDetect_apply]
    have hsum : (∑ j : Fin (p k),
        if i < j then R_mat L_k i j * qrMldDetect (R_mat L_k) slice z j else 0) =
        ∑ j : Fin (p k), if i < j then R_mat L_k i j * s k j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · have _hi : i.val < p k := i.isLt
        have _hj : j.val < p k := j.isLt
        have _hij : i.val < j.val := hij
        rw [ih j (by omega)]
      · rfl
    have hzi : z i = R_mat L_k i i * s k i +
        (∑ j : Fin (p k), if i < j then R_mat L_k i j * s k j else 0) +
        ((Q_mat L_k)ᴴ *ᵥ ((L_chol L_k)⁻¹ *ᵥ (u + L_k *ᵥ n'))) i := by
      rw [hz_eq, Pi.add_apply, hmul i]
    rw [hsum, hzi, add_right_comm (R_mat L_k i i * s k i) _ _, add_sub_cancel_right,
      add_div, mul_div_cancel_left₀ _ (hdiag_ne i), div_eq_inv_mul]
    exact hL_slice i

/-- **Theorem 3 (`\label{theorem:qr_mld_2}`, convergence of discretized nonlinear QR-MLD)**:
under the hypotheses of `eventually_qrMldDetect_eq_of_locallyConstant_slice`, the discretized
QR-MLD detector converges to `s k` as `L_k → 0`. -/
theorem tendsto_qrMldDetect_nhdsWithin
    {ι T : Type*} {p : ι → ℕ} {Q : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype T] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)]
    {H : ∀ j, Matrix (Q j) T 𝕜} {W : ∀ j, Matrix T (Fin (p j)) 𝕜}
    {B : ∀ j, Matrix (Fin (p j)) (Q j) 𝕜}
    (hRCZF : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ i, (B i).rank = (W i).rank)
    {k : ι} (hself : reducedChannelMatrix H B k * W k = 1)
    (L_chol : Matrix (Q k) (Q k) 𝕜 → Matrix (Q k) (Q k) 𝕜)
    (Q_mat : Matrix (Q k) (Q k) 𝕜 → Matrix (Q k) (Fin (p k)) 𝕜)
    (R_mat : Matrix (Q k) (Q k) 𝕜 → Matrix (Fin (p k)) (Fin (p k)) 𝕜)
    (hchol : ∀ L_k, IsUnit (totalNoiseCov H W k L_k).det →
      L_chol L_k * (L_chol L_k)ᴴ = totalNoiseCov H W k L_k ∧ IsUnit (L_chol L_k).det)
    (hqr : ∀ L_k, IsUnit (totalNoiseCov H W k L_k).det →
      (Q_mat L_k)ᴴ * Q_mat L_k = 1 ∧ (R_mat L_k).IsUpperTriangular ∧ IsUnit (R_mat L_k).det ∧
        (L_chol L_k)⁻¹ * transmittingMatrix H W k = Q_mat L_k * R_mat L_k)
    (s : ∀ j, Fin (p j) → 𝕜) (n' : Q k → 𝕜) (slice : 𝕜 → 𝕜)
    (hslice : ∀ i : Fin (p k), ∀ᶠ w in nhds (s k i), slice w = s k i) :
    Filter.Tendsto
      (fun L_k : Matrix (Q k) (Q k) 𝕜 ↦
        qrMldDetect (R_mat L_k) slice
          ((Q_mat L_k)ᴴ *ᵥ ((L_chol L_k)⁻¹ *ᵥ
            ((H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s + L_k *ᵥ n'))))
      (nhdsWithin 0 {L_k : Matrix (Q k) (Q k) 𝕜 | IsUnit (totalNoiseCov H W k L_k).det})
      (nhds (s k)) :=
  tendsto_const_nhds.congr'
    (Filter.EventuallyEq.symm
      (eventually_qrMldDetect_eq_of_locallyConstant_slice hRCZF hmax hrank hself
        L_chol Q_mat R_mat hchol hqr s n' slice hslice))

end DiscretizedQRMLD

/-! ### 2. Non-Orthogonal Complex MIMO Joint Witness (Section 5) -/

section Section5ComparisonAndWitness

private lemma rank_eq_card_of_mul_eq_one_witness {K m n : Type*} [Field K] [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n K) (R : Matrix n m K) (h : A * R = 1) :
    A.rank = Fintype.card m := by
  refine le_antisymm A.rank_le_card_height ?_
  calc Fintype.card m = (1 : Matrix m m K).rank := Matrix.rank_one.symm
    _ = (A * R).rank := by rw [h]
    _ ≤ A.rank := Matrix.rank_mul_le_left A R

private noncomputable def witnessH : Fin 2 → Matrix (Fin 2) (Fin 4) ℂ := fun k ↦
  if k = 0 then Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 2 then Complex.I
    else if i = 1 ∧ j = 1 then 1 else if i = 1 ∧ j = 3 then 1 else 0
  else Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = 2 then 1
    else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 3 then Complex.I else 0

private def witnessB : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ :=
  fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then 1 else 0

private noncomputable def witnessPinvM : Matrix (Fin 4) (Σ _ : Fin 2, Fin 1) ℂ :=
  (1 / 3 : ℂ) • Matrix.of fun t kp ↦
    if kp.1 = 0 then
      if t = 0 then 2 else if t = 1 then Complex.I else if t = 2 then -Complex.I else 0
    else
      if t = 0 then -Complex.I else if t = 1 then 2 else if t = 2 then 1 else 0

private lemma witnessStacked_pinv_eq :
    (stackedReducedChannel witnessH witnessB).pinv = witnessPinvM := by
  let V := stackedReducedChannel witnessH witnessB
  have hVM : V * witnessPinvM = 1 := by
    ext ⟨k₁, p₁⟩ ⟨k₂, p₂⟩
    fin_cases k₁ <;> fin_cases p₁ <;> fin_cases k₂ <;> fin_cases p₂
    all_goals
      simp only [V, witnessPinvM, witnessH, witnessB, stackedReducedChannel_apply,
        reducedChannelMatrix_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.one_apply, Fin.sum_univ_four, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Fin.reduceEq, Sigma.mk.injEq, zero_ne_one, one_ne_zero, and_true,
        false_and, true_and, heq_eq_eq, ite_true, ite_false, smul_eq_mul, one_mul, zero_mul,
        add_zero]
    all_goals first | (ring_nf; simp only [Complex.I_sq]; norm_num) | ring_nf
  have hMV_herm : (witnessPinvM * V).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    all_goals
      simp only [V, witnessPinvM, witnessH, witnessB, stackedReducedChannel_apply,
        reducedChannelMatrix_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
        Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, Fin.reduceFinMk, Fin.reduceEq,
        and_true, and_false, ite_true, ite_false, smul_eq_mul, mul_one, one_mul, zero_mul,
        add_zero, RCLike.star_def, map_add, map_mul, map_neg, map_div₀, map_one, map_zero,
        map_ofNat, Complex.conj_I]
    all_goals first | (ring_nf; simp only [Complex.I_sq]; norm_num) | ring_nf
  refine (Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, ?_, hMV_herm⟩).symm
  · rw [hVM, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hVM, Matrix.mul_one]
  · rw [hVM]; exact Matrix.isHermitian_one

private lemma witness_finrank_pos {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) (hij : M i j ≠ 0) :
    0 < Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
  by_contra! h0
  have hbot := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp h0)
  have hmem : M *ᵥ Pi.single j 1 ∈ LinearMap.range M.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact hij (by simpa [Matrix.mulVec_single_one] using congrFun hmem i)

/-- **Joint Intended-Domain Non-Vacuity & Scalar-MMSE Separation Witness**:
constructs a concrete 2-user complex MIMO system ($t = 4, q_k = 2, p_k = 1$) with full-rank
channels `H`, maximal RCZF precoding `W = pinvPrecoding H B`, `rk B_k = rk W_k = 1`,
`V_k W_k = 1`, invertible `noiselessTotalCov H W k`, unique interference-canceling detector
`G = B`, MMSE-IRC, generalized LSE, and QR-MLD convergence to `B`, **and** genuinely
non-orthogonal signal and interference subspaces `A_kᴴ * R_{0,k} ≠ 0` for which the high-SNR
scalar-MMSE detector `(A_kᴴ * A_k)⁻¹ * A_kᴴ` fails to annihilate interference. -/
theorem exists_twoUserComplex_nonOrthogonal_rczf_joint_witness :
    ∃ (H : Fin 2 → Matrix (Fin 2) (Fin 4) ℂ) (B : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ),
      let W := pinvPrecoding H B
      IsFullRankChannelMatrix H ∧
      IsRCZFMatrixWith H W B ∧
      IsMaximalReducedChannelMatrix H W B ∧
      (∀ k, (B k).rank = (W k).rank) ∧
      (∀ k, reducedChannelMatrix H B k * W k = 1) ∧
      (∀ k, IsUnit (noiselessTotalCov H W k).det) ∧
      (∃! G : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ, CancelsInterferenceMatrix H W G) ∧
      (∀ k, mmseIrcDetector (transmittingMatrix H W k) (interferenceCov H W k) = B k) ∧
      (∀ k (lam : ℂ), lam ≠ 0 →
        generalizedLseDetector (transmittingMatrix H W k) (interferenceCov H W k) lam = B k) ∧
      (∀ k, ∃ (L_chol : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
        (Q_mat : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 1) ℂ)
        (R_mat : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 1) (Fin 1) ℂ),
        (∀ L_k, IsUnit (totalNoiseCov H W k L_k).det →
          L_chol L_k * (L_chol L_k)ᴴ = totalNoiseCov H W k L_k ∧
          IsUnit (L_chol L_k).det ∧
          (Q_mat L_k)ᴴ * Q_mat L_k = 1 ∧
          (R_mat L_k).IsUpperTriangular ∧
          IsUnit (R_mat L_k).det ∧
          (L_chol L_k)⁻¹ * transmittingMatrix H W k = Q_mat L_k * R_mat L_k) ∧
        Filter.Tendsto
          (fun L_k ↦ qrMldLinearPart (L_chol L_k) (Q_mat L_k) (R_mat L_k))
          (nhdsWithin 0 {L_k | IsUnit (totalNoiseCov H W k L_k).det})
          (nhds (B k))) ∧
      (∀ k, (transmittingMatrix H W k)ᴴ * interferenceCov H W k ≠ 0) ∧
      (∀ k,
        let A := transmittingMatrix H W k
        let R₀ := interferenceCov H W k
        ((Aᴴ * A)⁻¹ * Aᴴ) * R₀ ≠ 0) := by
  let V := stackedReducedChannel witnessH witnessB
  let W := pinvPrecoding witnessH witnessB
  have hH_full : IsFullRankChannelMatrix witnessH := by
    intro k; fin_cases k
    · refine rank_eq_card_of_mul_eq_one_witness (witnessH 0)
        (Matrix.of fun i j ↦ if i.val = j.val then 1 else 0) ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [witnessH, Matrix.mul_apply, Fin.sum_univ_four]
    · refine rank_eq_card_of_mul_eq_one_witness (witnessH 1)
        (Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else 0) ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [witnessH, Matrix.mul_apply]
  have hV_rank : V.rank = Fintype.card (Σ _ : Fin 2, Fin 1) := by
    refine rank_eq_card_of_mul_eq_one_witness V
      (Matrix.of fun t kp ↦ if t.val = kp.1.val then 1 else 0) ?_
    ext ⟨k₁, p₁⟩ ⟨k₂, p₂⟩
    fin_cases k₁ <;> fin_cases p₁ <;> fin_cases k₂ <;> fin_cases p₂ <;>
      simp [V, witnessH, witnessB, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  have hRCZF : IsRCZFMatrixWith witnessH W witnessB := isRCZFMatrixWith_pinvPrecoding hV_rank
  have hself : ∀ k, reducedChannelMatrix witnessH witnessB k * W k = 1 :=
    reducedChannelMatrix_pinvPrecoding_self hV_rank
  have hH0W1_10 : (witnessH 0 * W 1) 1 0 ≠ 0 := by
    simp [W, pinvPrecoding_apply, witnessStacked_pinv_eq, witnessPinvM, witnessH,
      Matrix.mul_apply, Fin.sum_univ_four]
  have hH1W0_10 : (witnessH 1 * W 0) 1 0 ≠ 0 := by
    simp [W, pinvPrecoding_apply, witnessStacked_pinv_eq, witnessPinvM, witnessH,
      Matrix.mul_apply, Fin.sum_univ_four]
  have hBrank : ∀ k, (witnessB k).rank = 1 := fun k ↦
    rank_eq_card_of_mul_eq_one_witness (witnessB k) (witnessH k * W k)
      (by rw [← Matrix.mul_assoc, ← reducedChannelMatrix_def]; exact hself k)
  have hmax : IsMaximalReducedChannelMatrix witnessH W witnessB := by
    intro k
    have hle : interferenceSubspace (fun k ↦ (witnessH k).mulVecLin)
        (fun k ↦ (W k).mulVecLin) k ≤ LinearMap.ker (witnessB k).mulVecLin := by
      rw [interferenceSubspace_le_ker_iff]
      intro j hjk
      refine LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.zero_apply]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        reducedChannelMatrix_pinvPrecoding_ne hV_rank hjk, Matrix.zero_mulVec]
    have hker_dim : Module.finrank ℂ (LinearMap.ker (witnessB k).mulVecLin) = 1 := by
      have hsum := (witnessB k).mulVecLin.finrank_range_add_finrank_ker
      rw [← Matrix.rank, hBrank k, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
      omega
    have hsub_ge : 1 ≤ Module.finrank ℂ
        (interferenceSubspace (fun k ↦ (witnessH k).mulVecLin) (fun k ↦ (W k).mulVecLin) k) := by
      fin_cases k
      · have hpos0 : 0 < Module.finrank ℂ
            (LinearMap.range ((witnessH 0).mulVecLin ∘ₗ (W 1).mulVecLin)) := by
          rw [← Matrix.mulVecLin_mul]
          exact witness_finrank_pos (witnessH 0 * W 1) 1 0 hH0W1_10
        exact (Nat.succ_le_of_lt hpos0).trans
          (Submodule.finrank_mono (range_comp_le_interferenceSubspace
            (fun k ↦ (witnessH k).mulVecLin) (fun k ↦ (W k).mulVecLin) (j := 1) (k := 0)
            (by decide)))
      · have hpos1 : 0 < Module.finrank ℂ
            (LinearMap.range ((witnessH 1).mulVecLin ∘ₗ (W 0).mulVecLin)) := by
          rw [← Matrix.mulVecLin_mul]
          exact witness_finrank_pos (witnessH 1 * W 0) 1 0 hH1W0_10
        exact (Nat.succ_le_of_lt hpos1).trans
          (Submodule.finrank_mono (range_comp_le_interferenceSubspace
            (fun k ↦ (witnessH k).mulVecLin) (fun k ↦ (W k).mulVecLin) (j := 0) (k := 1)
            (by decide)))
    have hsub_le := Submodule.finrank_mono hle
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  have hrank_eq : ∀ k, (witnessB k).rank = (W k).rank := fun k ↦ by
    rw [hBrank k, (hRCZF.2 k).2, Fintype.card_fin]
  have hΩ : ∀ k, IsUnit (noiselessTotalCov witnessH W k).det :=
    isUnit_noiselessTotalCov_det hRCZF hmax hrank_eq
  have hnonorth : ∀ k, (transmittingMatrix witnessH W k)ᴴ * interferenceCov witnessH W k ≠ 0 := by
    have herase : ∀ k : Fin 2, Finset.univ.erase k = {if k = 0 then 1 else 0} := by
      intro k; fin_cases k <;> decide
    intro k hzero
    have h01 := congrFun (congrFun hzero 0) 1
    rw [transmittingMatrix_def, interferenceCov_eq_sum, herase k, Finset.sum_singleton] at h01
    have him := congrArg Complex.im h01
    fin_cases k
    all_goals
      simp [W, pinvPrecoding_apply, witnessStacked_pinv_eq, witnessPinvM, witnessH,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] at him
  have hAinj : ∀ k, Function.Injective (transmittingMatrix witnessH W k).mulVec := by
    intro k x y hxy
    have h1 := congrArg (witnessB k *ᵥ ·) hxy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, transmittingMatrix_def,
      ← Matrix.mul_assoc, ← reducedChannelMatrix_def, hself k, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
    exact h1
  refine ⟨witnessH, witnessB, hH_full, hRCZF, hmax, hrank_eq, hself, hΩ,
    unique_cancelsInterferenceMatrix_of_rank_eq hRCZF hmax hrank_eq,
    fun k ↦ mmseIrcDetector_noiseless_eq (hself k) (fun j hjk ↦ hRCZF.1 k j hjk) (hΩ k),
    fun k lam hlam ↦ generalizedLseDetector_noiseless_eq_reducing_matrix
      hRCZF hmax hrank_eq (hself k) hlam,
    fun k ↦ tendsto_qrMld_chosen_nhdsWithin hRCZF hmax hrank_eq (hself k),
    hnonorth, fun k hsm ↦ hnonorth k
      ((scalarMmse_limit_mul_interferenceCov_eq_zero_iff
        (transmittingMatrix witnessH W k) (hAinj k) (interferenceCov witnessH W k)).mp hsm)⟩

end Section5ComparisonAndWitness

end Papers.arxiv_2202_00340
