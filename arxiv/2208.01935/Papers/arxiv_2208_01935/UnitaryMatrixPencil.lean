module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weidong Li, Haifan Yin, Ziao Qin, Yandi
   Cao, Merouane Debbah, "A Multi-Dimensional Matrix Pencil-Based Channel Prediction Method for
   Massive MIMO with Mobility", arXiv:2208.01935 (v1), https://arxiv.org/abs/2208.01935.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01935.MatrixPencilRank
public import PaperLib.Analysis.Matrix.UnitaryMatrixPencil
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Unitary Matrix Pencil Transformation, Real UMP Rank, and Case-1 Errata

This module recalls the paper-independent centro-Hermitian and Unitary Matrix Pencil (UMP)
theory from `PaperLib.Analysis.Matrix.CentroHermitianTransform` and
`PaperLib.Analysis.Matrix.UnitaryMatrixPencil` (`umpPencilMatrix_eq_similarity`,
`isDiag_conj_of_similarity_of_injective`), establishes exact rank `P` of the real-valued
UMP transformed 3-D angle-delay and angle-Doppler matrices (`G_{u,re}(t)` and `𝒢_{u,re}(f_1)`),
and formalizes the Section III Case-1 errata counterexamples.

## Formalization Notes

- In Eqs. `RealMatrix_EOD_AOD`, `RealMatrix_EOD`, `RealMatrix_EOD_f1_kdelay`, and
  `RealMatrix_AOD_f1_kdelay`, the shuffled signal subspace is written with `Q S Q^H U_s` instead
  of `Q^H S Q U_s` (`erratum_ump_conjugation_order_counterexample`).
- In Eqs. `Tan_EOD_AOD`, `Tan_EOD`, `Z_doppler_EOD`, and `Z_doppler_AOD`, `+tan(α_p / 2)` is
  printed instead of `-tan(α_p / 2)` (`erratum_ump_tan_sign_counterexample`).
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2208_01935

/-! ### Section 1: Recalls of Centro-Hermitian and UMP Similarity Theory -/

/-- Exchange (anti-identity) matrix `Υ_μ` of order `μ` (recalled from `Matrix.antiId`). -/
abbrev antiId (μ : ℕ) : Matrix (Fin μ) (Fin μ) ℂ := Matrix.antiId μ

/-- Entrywise formula for `antiId`. -/
@[simp, grind =]
theorem antiId_apply (μ : ℕ) (i j : Fin μ) :
    antiId μ i j = if i = j.rev then 1 else 0 :=
  Matrix.antiId_apply μ i j

/-- Unitary left-`Π`-real matrix `Q_μ` (recalled from `Matrix.umpTransform`). -/
noncomputable abbrev umpTransform (μ : ℕ) : Matrix (Fin μ) (Fin μ) ℂ :=
  Matrix.umpTransform μ

/-- Left-`Π`-reality of `Q_μ`: `Υ_μ * Q_μ = Q_μ.map star`. -/
theorem antiId_mul_umpTransform (μ : ℕ) :
    antiId μ * umpTransform μ = (umpTransform μ).map star :=
  Matrix.antiId_mul_umpTransform μ

/-- Columns of `umpTransform μ` are orthonormal: `Q_μᴴ * Q_μ = 1`. -/
theorem umpTransform_conjTranspose_mul_self (μ : ℕ) :
    (umpTransform μ)ᴴ * umpTransform μ = 1 :=
  Matrix.umpTransform_conjTranspose_mul_self μ

/-- Rows of `umpTransform μ` are orthonormal: `Q_μ * Q_μᴴ = 1`. -/
theorem umpTransform_mul_conjTranspose_self (μ : ℕ) :
    umpTransform μ * (umpTransform μ)ᴴ = 1 :=
  Matrix.umpTransform_mul_conjTranspose_self μ

/-- `umpTransform μ` belongs to `Matrix.unitaryGroup (Fin μ) ℂ`. -/
theorem umpTransform_mem_unitaryGroup (μ : ℕ) :
    umpTransform μ ∈ Matrix.unitaryGroup (Fin μ) ℂ :=
  Matrix.umpTransform_mem_unitaryGroup μ

/-- `umpTransform μ` is invertible. -/
theorem isUnit_umpTransform (μ : ℕ) : IsUnit (umpTransform μ) :=
  Matrix.isUnit_umpTransform μ

/-- Centro-Hermitian extended matrix `G_ex = [G : Υ_{μ₁} G^* Υ_{μ₂}]`. -/
abbrev extendedMPMatrix {μ₁ μ₂ : ℕ} (G : Matrix (Fin μ₁) (Fin μ₂) ℂ) :
    Matrix (Fin μ₁) (Fin (2 * μ₂)) ℂ :=
  Matrix.extendedMPMatrix G

/-- Real-valued UMP transformed matrix `G_re = Q_{μ₁}ᴴ * G_ex * Q_{2 μ₂}`. -/
noncomputable abbrev realMPMatrix {μ₁ μ₂ : ℕ} (G : Matrix (Fin μ₁) (Fin μ₂) ℂ) :
    Matrix (Fin μ₁) (Fin (2 * μ₂)) ℂ :=
  Matrix.realMPMatrix G

/-- Reality of `realMPMatrix G`: `(realMPMatrix G).map star = realMPMatrix G`. -/
theorem realMPMatrix_isReal {μ₁ μ₂ : ℕ} (G : Matrix (Fin μ₁) (Fin μ₂) ℂ) :
    (realMPMatrix G).map star = realMPMatrix G :=
  Matrix.realMPMatrix_isReal G

/-- Every entry of `realMPMatrix G` has zero imaginary part. -/
theorem realMPMatrix_im_eq_zero {μ₁ μ₂ : ℕ} (G : Matrix (Fin μ₁) (Fin μ₂) ℂ)
    (i : Fin μ₁) (j : Fin (2 * μ₂)) : (realMPMatrix G i j).im = 0 :=
  Matrix.realMPMatrix_im_eq_zero G i j

/-- Conjugating a real centrosymmetric matrix `P` by `Q_μ` yields a real matrix `Q_μᴴ * P * Q_μ`. -/
theorem conj_realShuffle_isReal {μ : ℕ} (P : Matrix (Fin μ) (Fin μ) ℂ)
    (hreal : P.map star = P) (hcomm : antiId μ * P = P * antiId μ) :
    ((umpTransform μ)ᴴ * P * umpTransform μ).map star =
      (umpTransform μ)ᴴ * P * umpTransform μ :=
  Matrix.conj_realShuffle_isReal P hreal hcomm

/-- Left and right block selectors `J_left` and `J_right`. -/
abbrev selLeftBlock (M B : ℕ) : Matrix (Fin ((M - 1) * B)) (Fin (M * B)) ℂ :=
  Matrix.selLeftBlock M B

/-- Right block selector `J_right`. -/
abbrev selRightBlock (M B : ℕ) : Matrix (Fin ((M - 1) * B)) (Fin (M * B)) ℂ :=
  Matrix.selRightBlock M B

/-- Real UMP pencil matrix `Ψ`. -/
noncomputable abbrev umpPencilMatrix (M B : ℕ) {P : ℕ}
    (U_s : Matrix (Fin (M * B)) (Fin P) ℂ) : Matrix (Fin P) (Fin P) ℂ :=
  Matrix.umpPencilMatrix M B U_s

/-- Stacked Vandermonde-block factor `vandermondeBlock`. -/
noncomputable abbrev vandermondeBlock (M B : ℕ) {P : ℕ}
    (E_inner : Matrix (Fin B) (Fin P) ℂ) (α : Fin P → ℝ) :
    Matrix (Fin (M * B)) (Fin P) ℂ :=
  Matrix.vandermondeBlock M B E_inner α

/-- UMP shift-invariance similarity theorem (basis-free form). -/
theorem umpPencilMatrix_eq_similarity_of_basis {M B P : ℕ} (hM : 1 ≤ M)
    (α : Fin P → ℝ) (E_inner : Matrix (Fin B) (Fin P) ℂ)
    (T : Matrix (Fin P) (Fin P) ℂ) (U_s : Matrix (Fin (M * B)) (Fin P) ℂ)
    (hT : IsUnit T)
    (hU : U_s = (umpTransform (M * B))ᴴ * vandermondeBlock M B E_inner α * T)
    (hE_inj : Function.Injective (selLeftBlock M B * vandermondeBlock M B E_inner α).mulVec)
    (hcos : ∀ p, Real.cos (α p / 2) ≠ 0) :
    umpPencilMatrix M B U_s =
      T⁻¹ * diagonal (fun p ↦ (-Real.tan (α p / 2) : ℂ)) * T :=
  Matrix.umpPencilMatrix_eq_similarity_of_basis hM α E_inner T U_s hT hU hE_inj hcos

/-- General UMP shift-invariance similarity theorem. -/
theorem umpPencilMatrix_eq_similarity {M B P : ℕ} (hM : 2 ≤ M) (hB : 1 ≤ B)
    (α : Fin P → ℝ) (E_inner : Matrix (Fin B) (Fin P) ℂ)
    (Δ_inner w : Fin P → ℂ)
    (hE_inner : antiId B * E_inner.map star = E_inner * diagonal Δ_inner)
    (hw : ∀ p, ‖w p‖ = 1 ∧
      w p ^ 2 = Δ_inner p * Complex.exp (-Complex.I * (((M - 1 : ℕ) : ℝ) * α p)))
    (T : Matrix (Fin P) (Fin P) ℂ) (U_s : Matrix (Fin (M * B)) (Fin P) ℂ)
    (hT : IsUnit T)
    (hU : U_s = (umpTransform (M * B))ᴴ * vandermondeBlock M B E_inner α * T)
    (hE_inj : Function.Injective (selLeftBlock M B * vandermondeBlock M B E_inner α).mulVec)
    (hcos : ∀ p, Real.cos (α p / 2) ≠ 0) :
    umpPencilMatrix M B U_s =
      (diagonal w * T)⁻¹ * diagonal (fun p ↦ (-Real.tan (α p / 2) : ℂ)) * (diagonal w * T) ∧
      IsUnit (diagonal w * T) ∧
      ((umpTransform (M * B))ᴴ * vandermondeBlock M B E_inner α * diagonal w).map star =
        (umpTransform (M * B))ᴴ * vandermondeBlock M B E_inner α * diagonal w :=
  Matrix.umpPencilMatrix_eq_similarity hM hB α E_inner Δ_inner w hE_inner hw T U_s hT hU hE_inj hcos

/-- Simultaneous diagonalization of commuting UMP pencil matrices. -/
theorem isDiag_conj_of_similarity_of_injective {P : ℕ}
    (A B T W : Matrix (Fin P) (Fin P) ℂ) (hT : IsUnit T) (hW : IsUnit W)
    (d₁ d₂ : Fin P → ℂ) (hd₁ : Function.Injective d₁)
    (hA : A = T⁻¹ * diagonal d₁ * T) (hB : B = T⁻¹ * diagonal d₂ * T)
    (hdiag : ∀ i j : Fin P, i ≠ j → (W⁻¹ * A * W) i j = 0) :
    ∃ σ : Equiv.Perm (Fin P),
      W⁻¹ * A * W = diagonal (d₁ ∘ σ) ∧ W⁻¹ * B * W = diagonal (d₂ ∘ σ) :=
  Matrix.isDiag_conj_of_similarity_of_injective A B T W hT hW d₁ d₂ hd₁ hA hB hdiag

/-! ### Section 2: Flattened 3-D MP Factors and Real UMP Rank Preservation -/

/-- Flattened 3-D angle-delay left factor `Ě_2` of size `(K * (R * L)) × P`. -/
@[expose] noncomputable def mp3dLeftFlat {P : ℕ} (L R K : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) : Matrix (Fin (K * (R * L))) (Fin P) ℂ :=
  Matrix.of fun idx p ↦
    horizSignature arr (paths p) ^ ((idx : ℕ) % L) *
      vertSignature arr (paths p) ^ (((idx : ℕ) % (R * L)) / L) *
      delayPhase arr (paths p) t ^ ((idx : ℕ) / (R * L))

/-- Entrywise evaluation of `mp3dLeftFlat`. -/
@[simp, grind =]
theorem mp3dLeftFlat_apply {P : ℕ} (L R K : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (idx : Fin (K * (R * L))) (p : Fin P) :
    mp3dLeftFlat L R K arr paths t idx p =
      horizSignature arr (paths p) ^ ((idx : ℕ) % L) *
        vertSignature arr (paths p) ^ (((idx : ℕ) % (R * L)) / L) *
        delayPhase arr (paths p) t ^ ((idx : ℕ) / (R * L)) :=
  rfl

/-- Flattened 3-D angle-Doppler left factor `Ě_{ω,2}` of size `(Q * (R * L)) × P`. -/
@[expose] noncomputable def mp3dDopplerLeftFlat {P : ℕ} (L R Q : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) : Matrix (Fin (Q * (R * L))) (Fin P) ℂ :=
  Matrix.of fun idx p ↦
    horizSignature arr (paths p) ^ ((idx : ℕ) % L) *
      vertSignature arr (paths p) ^ (((idx : ℕ) % (R * L)) / L) *
      dopplerPhase arr (paths p) ^ ((idx : ℕ) / (R * L))

/-- Entrywise evaluation of `mp3dDopplerLeftFlat`. -/
@[simp, grind =]
theorem mp3dDopplerLeftFlat_apply {P : ℕ} (L R Q : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (idx : Fin (Q * (R * L))) (p : Fin P) :
    mp3dDopplerLeftFlat L R Q arr paths idx p =
      horizSignature arr (paths p) ^ ((idx : ℕ) % L) *
        vertSignature arr (paths p) ^ (((idx : ℕ) % (R * L)) / L) *
        dopplerPhase arr (paths p) ^ ((idx : ℕ) / (R * L)) :=
  rfl

/-- Flattened 3-D angle-delay right factor `F̌_2`. -/
@[expose] noncomputable def mp3dRightFlat {P : ℕ} (L R K : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) :
    Matrix (Fin P) (Fin ((arr.numSubcarriers - K + 1) *
      ((arr.numVert - R + 1) * (arr.numHoriz - L + 1)))) ℂ :=
  (mp3dLeftFlat (arr.numHoriz - L + 1) (arr.numVert - R + 1) (arr.numSubcarriers - K + 1)
    arr paths t)ᵀ

/-- Entrywise evaluation of `mp3dRightFlat`. -/
@[simp, grind =]
theorem mp3dRightFlat_apply {P : ℕ} (L R K : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (p : Fin P)
    (idx : Fin ((arr.numSubcarriers - K + 1) *
      ((arr.numVert - R + 1) * (arr.numHoriz - L + 1)))) :
    mp3dRightFlat L R K arr paths t p idx =
      horizSignature arr (paths p) ^ ((idx : ℕ) % (arr.numHoriz - L + 1)) *
        vertSignature arr (paths p) ^
          (((idx : ℕ) % ((arr.numVert - R + 1) * (arr.numHoriz - L + 1))) /
            (arr.numHoriz - L + 1)) *
        delayPhase arr (paths p) t ^
          ((idx : ℕ) / ((arr.numVert - R + 1) * (arr.numHoriz - L + 1))) :=
  rfl

/-- Flattened 3-D angle-Doppler right factor `F̌_{ω,2}`. -/
@[expose] noncomputable def mp3dDopplerRightFlat {P : ℕ} (L R Q N_s : ℕ)
    (arr : WidebandMimoArray) (paths : Fin P → PropagationPath) :
    Matrix (Fin P) (Fin ((N_s - Q + 1) *
      ((arr.numVert - R + 1) * (arr.numHoriz - L + 1)))) ℂ :=
  (mp3dDopplerLeftFlat (arr.numHoriz - L + 1) (arr.numVert - R + 1) (N_s - Q + 1)
    arr paths)ᵀ

/-- Entrywise evaluation of `mp3dDopplerRightFlat`. -/
@[simp, grind =]
theorem mp3dDopplerRightFlat_apply {P : ℕ} (L R Q N_s : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (p : Fin P)
    (idx : Fin ((N_s - Q + 1) * ((arr.numVert - R + 1) * (arr.numHoriz - L + 1)))) :
    mp3dDopplerRightFlat L R Q N_s arr paths p idx =
      horizSignature arr (paths p) ^ ((idx : ℕ) % (arr.numHoriz - L + 1)) *
        vertSignature arr (paths p) ^
          (((idx : ℕ) % ((arr.numVert - R + 1) * (arr.numHoriz - L + 1))) /
            (arr.numHoriz - L + 1)) *
        dopplerPhase arr (paths p) ^
          ((idx : ℕ) / ((arr.numVert - R + 1) * (arr.numHoriz - L + 1))) :=
  rfl

/-- Flattened 3-D angle-delay MP matrix `G_u(t) = Ě_2 * Y * F̌_2` for centro-Hermitian UMP
transformation `G_{u,re}(t) = realMPMatrix (mp3dAngleDelayFlat ...)`. -/
@[expose] noncomputable def mp3dAngleDelayFlat {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (L R K : ℕ) :
    Matrix (Fin (K * (R * L))) (Fin ((arr.numSubcarriers - K + 1) *
      ((arr.numVert - R + 1) * (arr.numHoriz - L + 1)))) ℂ :=
  mp3dLeftFlat L R K arr paths t * angleDelayGainDiag arr paths t *
    mp3dRightFlat L R K arr paths t

/-- Flattened 3-D angle-Doppler MP matrix `𝒢_u(f_1) = Ě_{ω,2} * Y_ω * F̌_{ω,2}` for
centro-Hermitian UMP transformation `𝒢_{u,re}(f_1) = realMPMatrix (mp3dAngleDopplerFlat ...)`. -/
@[expose] noncomputable def mp3dAngleDopplerFlat {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (L R Q N_s : ℕ) :
    Matrix (Fin (Q * (R * L))) (Fin ((N_s - Q + 1) *
      ((arr.numVert - R + 1) * (arr.numHoriz - L + 1)))) ℂ :=
  mp3dDopplerLeftFlat L R Q arr paths * angleDopplerGainDiag arr paths *
    mp3dDopplerRightFlat L R Q N_s arr paths

private lemma star_unit_pow_sub {z : ℂ} (hz : ‖z‖ = 1) {N n : ℕ} (hn : n ≤ N) :
    star (z ^ (N - n)) = star z ^ N * z ^ n := by
  have hmul : star z * z = 1 := by
    have h := Complex.mul_conj z
    change z * star z = (Complex.normSq z : ℂ) at h
    rw [Complex.normSq_eq_norm_sq, hz] at h
    simpa [mul_comm] using h
  calc
    star (z ^ (N - n)) = star z ^ (N - n) := star_pow z (N - n)
    _ = star z ^ (N - n) * (star z * z) ^ n := by rw [hmul, one_pow, mul_one]
    _ = star z ^ (N - n + n) * z ^ n := by rw [mul_pow, pow_add]; ring
    _ = star z ^ N * z ^ n := by rw [Nat.sub_add_cancel hn]

private lemma idx_rev_decomp_three {L R K : ℕ} (idx : Fin (K * (R * L))) :
    (idx.rev : ℕ) % L = L - 1 - (idx : ℕ) % L ∧
      ((idx.rev : ℕ) % (R * L)) / L = R - 1 - ((idx : ℕ) % (R * L)) / L ∧
      (idx.rev : ℕ) / (R * L) = K - 1 - (idx : ℕ) / (R * L) := by
  have hK : 0 < K := Nat.pos_of_mul_pos_right idx.pos
  have hRL : 0 < R * L := Nat.pos_of_mul_pos_left idx.pos
  have hR : 0 < R := Nat.pos_of_mul_pos_right hRL
  have hL : 0 < L := Nat.pos_of_mul_pos_left hRL
  let l := (idx : ℕ) % L
  let r := ((idx : ℕ) % (R * L)) / L
  let k := (idx : ℕ) / (R * L)
  have hl : l < L := Nat.mod_lt _ hL
  have hr : r < R := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (Nat.mod_lt _ hRL) (mul_comm R L))
  have hk : k < K := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm K (R * L)))
  have hidx_eq : (idx : ℕ) = k * (R * L) + r * L + l := by
    have h1 : (idx : ℕ) = k * (R * L) + (idx : ℕ) % (R * L) := by
      simpa [k, mul_comm] using (Nat.div_add_mod (idx : ℕ) (R * L)).symm
    have h2 : (idx : ℕ) % (R * L) = r * L + ((idx : ℕ) % (R * L)) % L := by
      simpa [r, mul_comm] using (Nat.div_add_mod ((idx : ℕ) % (R * L)) L).symm
    have h3 : ((idx : ℕ) % (R * L)) % L = l := Nat.mod_mod_of_dvd _ (dvd_mul_left L R)
    omega
  let l' := L - 1 - l
  let r' := R - 1 - r
  let k' := K - 1 - k
  have hl' : l' < L := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pred_lt hL.ne')
  have hr' : r' < R := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pred_lt hR.ne')
  have hk' : k' < K := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pred_lt hK.ne')
  have hsum : (idx : ℕ) + (k' * (R * L) + r' * L + l') + 1 = K * (R * L) := by
    rw [hidx_eq]
    dsimp only [k', r', l']
    zify [show l ≤ L - 1 by omega, show r ≤ R - 1 by omega, show k ≤ K - 1 by omega,
      show 1 ≤ L by omega, show 1 ≤ R by omega, show 1 ≤ K by omega]
    ring
  have hrev_eq : (idx.rev : ℕ) = k' * (R * L) + r' * L + l' := by
    rw [Fin.val_rev]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hrev_eq, show k' * (R * L) + r' * L + l' = l' + (k' * R + r') * L by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl']
  · rw [hrev_eq, show k' * (R * L) + r' * L + l' = (r' * L + l') + k' * (R * L) by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by nlinarith),
      show r' * L + l' = l' + r' * L by ring, Nat.add_mul_div_right _ _ hL,
      Nat.div_eq_of_lt hl', zero_add]
  · rw [hrev_eq, show k' * (R * L) + r' * L + l' = (r' * L + l') + k' * (R * L) by ring,
      Nat.add_mul_div_right _ _ hRL, Nat.div_eq_of_lt (by nlinarith), zero_add]

private lemma antiId_mul_vandermonde3d_map_star {L R K P : ℕ}
    (z₁ z₂ z₃ : Fin P → ℂ) (hz₁ : ∀ p, ‖z₁ p‖ = 1) (hz₂ : ∀ p, ‖z₂ p‖ = 1)
    (hz₃ : ∀ p, ‖z₃ p‖ = 1) :
    let E : Matrix (Fin (K * (R * L))) (Fin P) ℂ := Matrix.of fun idx p ↦
      z₁ p ^ ((idx : ℕ) % L) * z₂ p ^ (((idx : ℕ) % (R * L)) / L) * z₃ p ^ ((idx : ℕ) / (R * L))
    antiId (K * (R * L)) * E.map star = E * diagonal (fun p ↦
      star (z₁ p) ^ (L - 1) * star (z₂ p) ^ (R - 1) * star (z₃ p) ^ (K - 1)) := by
  intro E
  ext idx p
  have hK : 0 < K := Nat.pos_of_mul_pos_right idx.pos
  have hRL : 0 < R * L := Nat.pos_of_mul_pos_left idx.pos
  have hR : 0 < R := Nat.pos_of_mul_pos_right hRL
  have hL : 0 < L := Nat.pos_of_mul_pos_left hRL
  rcases idx_rev_decomp_three idx with ⟨h1, h2, h3⟩
  have hl_le : (idx : ℕ) % L ≤ L - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hL)
  have hr_le : ((idx : ℕ) % (R * L)) / L ≤ R - 1 :=
    Nat.le_pred_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (Nat.mod_lt _ hRL) (mul_comm R L)))
  have hk_le : (idx : ℕ) / (R * L) ≤ K - 1 :=
    Nat.le_pred_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm K (R * L))))
  rw [Matrix.antiId_mul_apply, Matrix.map_apply, Matrix.mul_diagonal]
  dsimp only [E, Matrix.of_apply]
  rw [h1, h2, h3, star_mul', star_mul', star_unit_pow_sub (hz₁ p) hl_le,
    star_unit_pow_sub (hz₂ p) hr_le, star_unit_pow_sub (hz₃ p) hk_le]
  ring

private lemma vandermonde3d_transpose_map_star_mul_antiId {L R K P : ℕ}
    (z₁ z₂ z₃ : Fin P → ℂ) (hz₁ : ∀ p, ‖z₁ p‖ = 1) (hz₂ : ∀ p, ‖z₂ p‖ = 1)
    (hz₃ : ∀ p, ‖z₃ p‖ = 1) :
    let E : Matrix (Fin (K * (R * L))) (Fin P) ℂ := Matrix.of fun idx p ↦
      z₁ p ^ ((idx : ℕ) % L) * z₂ p ^ (((idx : ℕ) % (R * L)) / L) * z₃ p ^ ((idx : ℕ) / (R * L))
    Eᵀ.map star * antiId (K * (R * L)) = diagonal (fun p ↦
      star (z₁ p) ^ (L - 1) * star (z₂ p) ^ (R - 1) * star (z₃ p) ^ (K - 1)) * Eᵀ := by
  intro E
  have h := congrArg Matrix.transpose
    (antiId_mul_vandermonde3d_map_star (L := L) (R := R) (K := K) z₁ z₂ z₃ hz₁ hz₂ hz₃)
  rw [Matrix.transpose_mul, Matrix.antiId_transpose, Matrix.transpose_mul,
    Matrix.diagonal_transpose] at h
  have hmap : (E.map star)ᵀ = Eᵀ.map star := by ext i j; simp
  rwa [hmap] at h

private lemma rank_vandermonde3d_left {L R K P : ℕ} (hPL : P ≤ L) (hPR : P ≤ R) (hK : 1 ≤ K)
    (z₁ z₂ z₃ : Fin P → ℂ)
    (hinj : Function.Injective fun p ↦ (z₁ p, z₂ p)) :
    (Matrix.of (fun (idx : Fin (K * (R * L))) (p : Fin P) ↦
      z₁ p ^ ((idx : ℕ) % L) * z₂ p ^ (((idx : ℕ) % (R * L)) / L) *
        z₃ p ^ ((idx : ℕ) / (R * L)))).rank = P := by
  classical
  let E : Matrix (Fin (K * (R * L))) (Fin P) ℂ := Matrix.of fun idx p ↦
    z₁ p ^ ((idx : ℕ) % L) * z₂ p ^ (((idx : ℕ) % (R * L)) / L) * z₃ p ^ ((idx : ℕ) / (R * L))
  have hinj' : Function.Injective fun p ↦ (z₂ p, z₁ p) :=
    fun p q h ↦ hinj (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  have hkr := PaperLib.Matrix.mulVec_khatriRao_colVandermonde_injective hPR hPL hinj'
  have hE_inj : Function.Injective E.mulVec := by
    intro x y hxy
    apply hkr
    ext ⟨r, l⟩
    have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) l.isLt
    have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le _) r.isLt
    have hrl_lt : (r : ℕ) * L + (l : ℕ) < R * L := by
      have : ((r : ℕ) + 1) * L ≤ R * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt r.isLt)
      nlinarith [l.isLt]
    have hidx_lt : (r : ℕ) * L + (l : ℕ) < K * (R * L) :=
      lt_of_lt_of_le hrl_lt (Nat.le_mul_of_pos_left (R * L) hK)
    have hrow := congrFun hxy ⟨(r : ℕ) * L + (l : ℕ), hidx_lt⟩
    have hmodL : ((r : ℕ) * L + (l : ℕ)) % L = (l : ℕ) := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l.isLt]
    have hmodRL : ((r : ℕ) * L + (l : ℕ)) % (R * L) = (r : ℕ) * L + (l : ℕ) :=
      Nat.mod_eq_of_lt hrl_lt
    have hdivL : ((r : ℕ) * L + (l : ℕ)) / L = (r : ℕ) := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt l.isLt, zero_add]
    have hdivRL : ((r : ℕ) * L + (l : ℕ)) / (R * L) = 0 := Nat.div_eq_of_lt hrl_lt
    simp only [E, Matrix.mulVec, dotProduct, Matrix.of_apply, hmodL, hmodRL, hdivL, hdivRL,
      pow_zero, mul_one] at hrow
    simpa [Matrix.mulVec, dotProduct, Matrix.khatriRao_apply,
      PaperLib.Matrix.colVandermonde_apply, mul_comm (z₂ _ ^ _)] using hrow
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hE_inj, Module.finrank_pi, Fintype.card_fin]

private lemma rank_realMPMatrix_vandermonde3d_eq {L₁ R₁ K₁ L₂ R₂ K₂ P : ℕ}
    (hPL₁ : P ≤ L₁) (hPR₁ : P ≤ R₁) (hK₁ : 1 ≤ K₁)
    (hPL₂ : P ≤ L₂) (hPR₂ : P ≤ R₂) (hK₂ : 1 ≤ K₂)
    (z₁ z₂ z₃ d : Fin P → ℂ)
    (hz₁ : ∀ p, ‖z₁ p‖ = 1) (hz₂ : ∀ p, ‖z₂ p‖ = 1) (hz₃ : ∀ p, ‖z₃ p‖ = 1)
    (hinj : Function.Injective fun p ↦ (z₁ p, z₂ p)) (hd : ∀ p, d p ≠ 0) :
    let E : Matrix (Fin (K₁ * (R₁ * L₁))) (Fin P) ℂ := Matrix.of fun idx p ↦
      z₁ p ^ ((idx : ℕ) % L₁) * z₂ p ^ (((idx : ℕ) % (R₁ * L₁)) / L₁) *
        z₃ p ^ ((idx : ℕ) / (R₁ * L₁))
    let F : Matrix (Fin P) (Fin (K₂ * (R₂ * L₂))) ℂ := (Matrix.of fun idx p ↦
      z₁ p ^ ((idx : ℕ) % L₂) * z₂ p ^ (((idx : ℕ) % (R₂ * L₂)) / L₂) *
        z₃ p ^ ((idx : ℕ) / (R₂ * L₂)))ᵀ
    (realMPMatrix (E * diagonal d * F)).rank = P := by
  classical
  intro E F
  have hE_rank : E.rank = P := rank_vandermonde3d_left hPL₁ hPR₁ hK₁ z₁ z₂ z₃ hinj
  have hF_rank : F.rank = P := by
    rw [← Matrix.rank_transpose]; exact rank_vandermonde3d_left hPL₂ hPR₂ hK₂ z₁ z₂ z₃ hinj
  have hD_rank : (diagonal d).rank = P := by rw [Matrix.rank_diagonal]; simp [hd]
  have hED_le : (E * diagonal d).rank ≤ P := le_trans (Matrix.rank_mul_le_left _ _) hE_rank.le
  have hED_ge : P ≤ (E * diagonal d).rank := by
    have hsyl := Matrix.rank_mul_ge E (diagonal d)
    simp only [Fintype.card_fin] at hsyl; omega
  have hED : (E * diagonal d).rank = P := le_antisymm hED_le hED_ge
  have hEDF_le : (E * diagonal d * F).rank ≤ P :=
    le_trans (Matrix.rank_mul_le_left _ _) hED.le
  have hEDF_ge : P ≤ (E * diagonal d * F).rank := by
    have hsyl := Matrix.rank_mul_ge (E * diagonal d) F
    simp only [Fintype.card_fin] at hsyl; omega
  have hEDF : (E * diagonal d * F).rank = P := le_antisymm hEDF_le hEDF_ge
  exact Matrix.rank_realMPMatrix_eq_of_factorization _ E (diagonal d) F _ _ rfl hEDF
    (antiId_mul_vandermonde3d_map_star z₁ z₂ z₃ hz₁ hz₂ hz₃)
    (vandermonde3d_transpose_map_star_mul_antiId z₁ z₂ z₃ hz₁ hz₂ hz₃)

private lemma norm_delayPhase (arr : WidebandMimoArray) (path : PropagationPath) (t : ℝ) :
    ‖delayPhase arr path t‖ = 1 := by
  rw [delayPhase_def, show -Complex.I * (2 * Real.pi * arr.subcarrierSpacing *
      pathDelay arr path t : ℝ) = Complex.I * (-(2 * Real.pi * arr.subcarrierSpacing *
      pathDelay arr path t) : ℝ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal _

private lemma norm_dopplerPhase (arr : WidebandMimoArray) (path : PropagationPath) :
    ‖dopplerPhase arr path‖ = 1 := by
  rw [dopplerPhase_def]; exact Complex.norm_exp_I_mul_ofReal _

/-- Exact rank `P` of the real-valued UMP transformed 3-D angle-delay matrix `G_{u,re}(t)`
via `Matrix.rank_realMPMatrix_eq_of_factorization`. -/
theorem rank_realMPMatrix_mp3dAngleDelayFlat_eq {P L R K : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ)
    (hPL : P ≤ L) (hPR : P ≤ R)
    (hPL' : P ≤ arr.numHoriz - L + 1) (hPR' : P ≤ arr.numVert - R + 1) (hKpos : 1 ≤ K)
    (hinj : Function.Injective fun p ↦
      (horizSignature arr (paths p), vertSignature arr (paths p)))
    (hamp : ∀ p, (paths p).amplitude ≠ 0) :
    (realMPMatrix (mp3dAngleDelayFlat arr paths t L R K)).rank = P :=
  rank_realMPMatrix_vandermonde3d_eq hPL hPR hKpos hPL' hPR' (by omega)
    (fun p ↦ horizSignature arr (paths p)) (fun p ↦ vertSignature arr (paths p))
    (fun p ↦ delayPhase arr (paths p) t) _
    (fun p ↦ norm_horizSignature arr (paths p)) (fun p ↦ norm_vertSignature arr (paths p))
    (fun p ↦ norm_delayPhase arr (paths p) t) hinj
    (fun p ↦ mul_ne_zero (mul_ne_zero (mul_ne_zero (hamp p) (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _))

/-- Exact rank `P` of the real-valued UMP transformed 3-D angle-Doppler matrix `𝒢_{u,re}(f_1)`
via `Matrix.rank_realMPMatrix_eq_of_factorization`. -/
theorem rank_realMPMatrix_mp3dAngleDopplerFlat_eq {P L R Q N_s : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (hPL : P ≤ L) (hPR : P ≤ R)
    (hPL' : P ≤ arr.numHoriz - L + 1) (hPR' : P ≤ arr.numVert - R + 1) (hQpos : 1 ≤ Q)
    (hinj : Function.Injective fun p ↦
      (horizSignature arr (paths p), vertSignature arr (paths p)))
    (hamp : ∀ p, (paths p).amplitude ≠ 0) :
    (realMPMatrix (mp3dAngleDopplerFlat arr paths L R Q N_s)).rank = P :=
  rank_realMPMatrix_vandermonde3d_eq hPL hPR hQpos hPL' hPR' (by omega)
    (fun p ↦ horizSignature arr (paths p)) (fun p ↦ vertSignature arr (paths p))
    (fun p ↦ dopplerPhase arr (paths p)) _
    (fun p ↦ norm_horizSignature arr (paths p)) (fun p ↦ norm_vertSignature arr (paths p))
    (fun p ↦ norm_dopplerPhase arr (paths p)) hinj
    (fun p ↦ mul_ne_zero (mul_ne_zero (hamp p) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _))

/-! ### Section 3: Case-1 Errata Counterexamples -/

/-- Horizontal shuffling permutation on `Fin 8` corresponding to `L = R = K = 2`. -/
@[expose] def shufflePerm222 : Equiv.Perm (Fin 8) where
  toFun := ![0, 2, 4, 6, 1, 3, 5, 7]
  invFun := ![0, 4, 1, 5, 2, 6, 3, 7]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Counterexample witnessing that the shuffled UMP subspace transform requires `Qᴴ P Q U_s`
rather than `Q P Qᴴ U_s` on the `L = R = K = 2` shuffling permutation. -/
theorem erratum_ump_conjugation_order_counterexample :
    ∃ (P_perm : Matrix (Fin 8) (Fin 8) ℂ) (U_s : Matrix (Fin 8) (Fin 1) ℂ),
      P_perm.map star = P_perm ∧
      antiId 8 * P_perm = P_perm * antiId 8 ∧
      P_perm * P_permᴴ = 1 ∧
      U_s.map star = U_s ∧
      U_sᴴ * U_s = 1 ∧
      umpTransform 8 * P_perm * (umpTransform 8)ᴴ * U_s ≠
        (umpTransform 8)ᴴ * P_perm * umpTransform 8 * U_s := by
  let P_perm : Matrix (Fin 8) (Fin 8) ℂ :=
    fun i j ↦ if shufflePerm222 i = j then 1 else 0
  let U_s : Matrix (Fin 8) (Fin 1) ℂ :=
    fun i _ ↦ if i = (1 : Fin 8) then 1 else 0
  refine ⟨P_perm, U_s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; rw [Matrix.map_apply]; dsimp [P_perm]; split_ifs <;> simp
  · ext i j; rw [Matrix.antiId_mul_apply, Matrix.mul_antiId_apply]
    dsimp [P_perm]; fin_cases i <;> fin_cases j <;> simp [shufflePerm222]
  · ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, Fin.sum_univ_eight]
    dsimp [P_perm]; fin_cases i <;> fin_cases j <;> simp [shufflePerm222]
  · ext i j; rw [Matrix.map_apply]; dsimp [U_s]; split_ifs <;> simp
  · ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, Fin.sum_univ_eight]
    dsimp [U_s]; simp
  · intro heq
    have h30 := congrFun (congrFun heq (3 : Fin 8)) (0 : Fin 1)
    have hlhs : (umpTransform 8 * P_perm * (umpTransform 8)ᴴ * U_s) 3 0 = 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_eight]
      dsimp only [umpTransform, U_s, P_perm, shufflePerm222]
      simp only [Matrix.umpTransform_apply]
      norm_num
    have hrhs : ((umpTransform 8)ᴴ * P_perm * umpTransform 8 * U_s) 3 0 = 1 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_eight]
      dsimp only [umpTransform, U_s, P_perm, shufflePerm222]
      simp only [Matrix.umpTransform_apply]
      norm_num
      have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hsq]; norm_num
    rw [hlhs, hrhs] at h30
    exact zero_ne_one h30

/-- Counterexample witnessing the missing minus sign in the positive-exponent UMP tangent
eigenvalue formulas at `α = π / 2`. -/
theorem erratum_ump_tan_sign_counterexample :
    ∃ (U_s : Matrix (Fin 2) (Fin 1) ℂ) (T : Matrix (Fin 1) (Fin 1) ℂ),
      U_s.map star = U_s ∧
      U_sᴴ * U_s = 1 ∧
      IsUnit T ∧
      U_s = (umpTransform 2)ᴴ *
        vandermondeBlock 2 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ Real.pi / 2) * T ∧
      umpPencilMatrix 2 1 U_s = diagonal ![(-1 : ℂ)] ∧
      umpPencilMatrix 2 1 U_s ≠
        diagonal (fun _ : Fin 1 ↦ (Real.tan ((Real.pi / 2) / 2) : ℂ)) := by
  obtain ⟨U_s, T, h1, h2, h3, h4, h5⟩ := Matrix.umpPencilMatrix_fin_two_witness
  refine ⟨U_s, T, h1, h2, h3, h4, h5, ?_⟩
  change Matrix.umpPencilMatrix 2 1 U_s ≠ _
  rw [h5]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have htan : Real.tan ((Real.pi / 2) / 2) = 1 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
  simp [htan] at h00
  norm_num at h00

end Papers.arxiv_2208_01935
