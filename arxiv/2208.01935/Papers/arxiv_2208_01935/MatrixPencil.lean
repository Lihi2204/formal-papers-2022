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

public import Papers.arxiv_2208_01935.ChannelModel
public import PaperLib.LinearAlgebra.Matrix.VandermondeKhatriRao
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.Ring

/-!
# Multi-Dimensional Matrix Pencil Factorizations and Rank Theory

This module formalizes the multi-dimensional matrix pencil (MP) constructions, factorizations,
and rank theory for wideband massive MIMO channels under mobility (`arXiv:2208.01935v1`,
Sections III.A–B and Appendix B), under standard Lean axioms.

## Formalization Notes

- In Eq. `1D-MP-Gu` (L796), the vertical phase factor is printed as `Z_θ^r` for 1-based `r`,
  whereas `Z_θ^{r - 1}` is required to match row `r` of the BS panel and Eqs. `Eleft_1`–`Eright_1`
  (`erratum_mp1d_exponent_counterexample`).
-/

public section

open Matrix
open scoped Kronecker Matrix

namespace Papers.arxiv_2208_01935

/-! ### Section 1: Angle-Delay 1-D, 2-D, and 3-D Matrix Pencil Factorizations -/

/-- Inter-subcarrier delay phase factor `exp(-j * 2π * Δf * τ_p(t))` of a path. -/
@[expose] noncomputable def delayPhase (arr : WidebandMimoArray) (path : PropagationPath)
    (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (2 * Real.pi * arr.subcarrierSpacing * pathDelay arr path t : ℝ))

/-- Definitional expansion of `delayPhase`. -/
theorem delayPhase_def (arr : WidebandMimoArray) (path : PropagationPath) (t : ℝ) :
    delayPhase arr path t = Complex.exp (-Complex.I *
      (2 * Real.pi * arr.subcarrierSpacing * pathDelay arr path t : ℝ)) :=
  rfl

/-- Left horizontal steering factor `X_{θ,φ,1}` of size `L × P`. -/
@[expose] noncomputable def horizLeftFactor {P : ℕ} (L : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) : Matrix (Fin L) (Fin P) ℂ :=
  Matrix.of fun l p ↦ horizSignature arr (paths p) ^ (l : ℕ)

/-- Entrywise evaluation of `horizLeftFactor`. -/
@[simp, grind =]
theorem horizLeftFactor_apply {P : ℕ} (L : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (l : Fin L) (p : Fin P) :
    horizLeftFactor L arr paths l p = horizSignature arr (paths p) ^ (l : ℕ) :=
  rfl

/-- Right horizontal steering factor `X_{θ,φ,2}` of size `P × (N_h - L + 1)`. -/
@[expose] noncomputable def horizRightFactor {P : ℕ} (L : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) : Matrix (Fin P) (Fin (arr.numHoriz - L + 1)) ℂ :=
  Matrix.of fun p c ↦ horizSignature arr (paths p) ^ (c : ℕ)

/-- Entrywise evaluation of `horizRightFactor`. -/
@[simp, grind =]
theorem horizRightFactor_apply {P : ℕ} (L : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (p : Fin P) (c : Fin (arr.numHoriz - L + 1)) :
    horizRightFactor L arr paths p c = horizSignature arr (paths p) ^ (c : ℕ) :=
  rfl

/-- Diagonal matrix `Z_τ` of inter-subcarrier delay phase shifts. -/
@[expose] noncomputable def delayPhaseDiag {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) : Matrix (Fin P) (Fin P) ℂ :=
  Matrix.diagonal fun p ↦ delayPhase arr (paths p) t

/-- Definitional expansion of `delayPhaseDiag`. -/
theorem delayPhaseDiag_def {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) :
    delayPhaseDiag arr paths t = Matrix.diagonal fun p ↦ delayPhase arr (paths p) t :=
  rfl

/-- Diagonal matrix `Z_θ` of vertical antenna spatial phase shifts. -/
@[expose] noncomputable def vertPhaseDiag {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) : Matrix (Fin P) (Fin P) ℂ :=
  Matrix.diagonal fun p ↦ vertSignature arr (paths p)

/-- Definitional expansion of `vertPhaseDiag`. -/
theorem vertPhaseDiag_def {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) :
    vertPhaseDiag arr paths = Matrix.diagonal fun p ↦ vertSignature arr (paths p) :=
  rfl

/-- Diagonal matrix `Y` combining path gains, Doppler phases, and first-subcarrier delays. -/
@[expose] noncomputable def angleDelayGainDiag {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) : Matrix (Fin P) (Fin P) ℂ :=
  Matrix.diagonal fun p ↦ dopplerGainVec arr paths t p *
    Complex.exp (-Complex.I * (2 * Real.pi * arr.firstSubcarrier *
      pathDelay arr (paths p) t : ℝ))

/-- Definitional expansion of `angleDelayGainDiag`. -/
theorem angleDelayGainDiag_def {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) :
    angleDelayGainDiag arr paths t =
      Matrix.diagonal fun p ↦ dopplerGainVec arr paths t p *
        Complex.exp (-Complex.I * (2 * Real.pi * arr.firstSubcarrier *
          pathDelay arr (paths p) t : ℝ)) :=
  rfl

/-- When `0 < N_f`, `angleDelayGainDiag` equals `diag(dopplerGainVec * delayMatrix · 0)`. -/
theorem angleDelayGainDiag_eq_mul_delayMatrix_zero {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (hNf : 0 < arr.numSubcarriers) :
    angleDelayGainDiag arr paths t =
      Matrix.diagonal fun p ↦
        dopplerGainVec arr paths t p * delayMatrix arr paths t p ⟨0, hNf⟩ := by
  rw [angleDelayGainDiag_def]
  congr 1; ext p; rw [delayMatrix_apply, WidebandMimoArray.subcarrierFreq_def]; simp

/-- Horizontal Hankel matrix pencil `G_{u,r}(t, n_f)` for row `r` and subcarrier `n_f`. -/
@[expose] noncomputable def mp1dAngleDelay {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (L : ℕ) (hL : L ≤ arr.numHoriz)
    (r : Fin arr.numVert) (n_f : Fin arr.numSubcarriers) :
    Matrix (Fin L) (Fin (arr.numHoriz - L + 1)) ℂ :=
  Matrix.of fun l c ↦
    channelResponse arr paths t (arr.subcarrierFreq n_f) ⟨l.1 + c.1, by omega⟩ r

/-- Entrywise evaluation of `mp1dAngleDelay`. -/
@[simp, grind =]
theorem mp1dAngleDelay_apply {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (L : ℕ) (hL : L ≤ arr.numHoriz)
    (r : Fin arr.numVert) (n_f : Fin arr.numSubcarriers)
    (l : Fin L) (c : Fin (arr.numHoriz - L + 1)) :
    mp1dAngleDelay arr paths t L hL r n_f l c =
      channelResponse arr paths t (arr.subcarrierFreq n_f) ⟨l.1 + c.1, by omega⟩ r :=
  rfl

private theorem exp_subcarrier_delay_split (arr : WidebandMimoArray) (path : PropagationPath)
    (t : ℝ) (n_f : Fin arr.numSubcarriers) :
    Complex.exp (-Complex.I *
        (2 * Real.pi * arr.subcarrierFreq n_f * pathDelay arr path t : ℝ)) =
      Complex.exp (-Complex.I * (2 * Real.pi * arr.firstSubcarrier * pathDelay arr path t : ℝ)) *
        delayPhase arr path t ^ (n_f : ℕ) := by
  rw [WidebandMimoArray.subcarrierFreq_def, delayPhase_def, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Factorization of the horizontal matrix pencil `G_{u,r}(t, n_f)` with 0-based exponents `r` and
`n_f` (corrected vertical-phase exponent). -/
theorem mp1dAngleDelay_eq_factorization {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (L : ℕ) (hL : L ≤ arr.numHoriz)
    (r : Fin arr.numVert) (n_f : Fin arr.numSubcarriers) :
    mp1dAngleDelay arr paths t L hL r n_f =
      horizLeftFactor L arr paths * (vertPhaseDiag arr paths ^ (r : ℕ)) *
        angleDelayGainDiag arr paths t * (delayPhaseDiag arr paths t ^ (n_f : ℕ)) *
        horizRightFactor L arr paths := by
  rw [vertPhaseDiag_def, angleDelayGainDiag_def, delayPhaseDiag_def,
    Matrix.diagonal_pow, Matrix.diagonal_pow]
  ext l c
  rw [mp1dAngleDelay_apply, ← channelVecAtFreq_apply, channelVecAtFreq_eq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.mul_diagonal, horizLeftFactor_apply, horizRightFactor_apply,
    steeringVec_apply, Pi.pow_apply, dopplerGainVec_apply, exp_subcarrier_delay_split, pow_add]
  ring

/-- Counterexample showing that raising `vertPhaseDiag` to `r + 1` (the printed 1-based exponent
`Z_θ^r` at `r = 1`) disagrees with `mp1dAngleDelay` on a physical one-path array with
`d_v * sin θ / λ_0 = 1 / 4`. -/
theorem erratum_mp1d_exponent_counterexample :
    ∃ (arr : WidebandMimoArray) (paths : Fin 1 → PropagationPath) (t : ℝ)
      (L : ℕ) (hL : L ≤ arr.numHoriz) (r : Fin arr.numVert) (n_f : Fin arr.numSubcarriers),
      arr.IsPhysical ∧ (paths 0).amplitude ≠ 0 ∧
        mp1dAngleDelay arr paths t L hL r n_f ≠
          horizLeftFactor L arr paths * (vertPhaseDiag arr paths ^ ((r : ℕ) + 1)) *
            angleDelayGainDiag arr paths t * (delayPhaseDiag arr paths t ^ (n_f : ℕ)) *
            horizRightFactor L arr paths := by
  let arr : WidebandMimoArray := {
    speedOfLight := 1, carrierFreq := 1, numHoriz := 2, numVert := 2, numSubcarriers := 2,
    horizSpacing := 1 / 2, vertSpacing := 1 / 4, firstSubcarrier := 1, subcarrierSpacing := 1,
    samplePeriod := 1, uePos := ![0, 0, 0], speed := 0, velElev := 0, velAzim := 0 }
  let p0 : PropagationPath := {
    amplitude := 1, eoa := 0, aoa := 0, eod := Real.pi / 2, aod := 0, initDelay := 0 }
  refine ⟨arr, fun _ ↦ p0, 0, 1, by decide, ⟨0, by decide⟩, ⟨0, by decide⟩, ?_, ?_, ?_⟩
  · rw [WidebandMimoArray.isPhysical_def]; simp only [arr]; norm_num
  · simp [p0]
  · intro heq
    have hentry := congr_fun (congr_fun heq ⟨0, by decide⟩) ⟨0, by decide⟩
    rw [mp1dAngleDelay_eq_factorization] at hentry
    have hvert : vertSignature arr p0 = Complex.I := by
      rw [vertSignature_def, WidebandMimoArray.wavelength_def]
      simp only [arr, p0, div_one, Real.sin_pi_div_two, mul_one]
      have harg : Complex.I * ((2 * Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ) =
          (Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_pi_div_two_mul_I]
    have hgain : dopplerGainVec arr (fun _ : Fin 1 ↦ p0) 0 0 *
        Complex.exp (-Complex.I * (2 * Real.pi * arr.firstSubcarrier *
          pathDelay arr p0 0 : ℝ)) = 1 := by
      simp [dopplerGainVec_apply, pathDelay_def, arr, p0, dotProduct, Fin.sum_univ_three]
    simp only [pow_zero, mul_one, one_mul, Matrix.mul_apply, Fin.sum_univ_one,
      horizLeftFactor_apply, horizRightFactor_apply, vertPhaseDiag_def, angleDelayGainDiag_def,
      Matrix.diagonal_apply_eq, hvert, hgain] at hentry
    have hre := congr_arg Complex.re hentry
    norm_num at hre

/-- Left angular factor `Ě_1` of the 2-D angle-delay matrix pencil. -/
@[expose] noncomputable def mp2dLeftFactor {P : ℕ} (L R : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) : Matrix (Fin R × Fin L) (Fin P) ℂ :=
  Matrix.of fun rl p ↦
    horizSignature arr (paths p) ^ (rl.2 : ℕ) * vertSignature arr (paths p) ^ (rl.1 : ℕ)

/-- Entrywise evaluation of `mp2dLeftFactor`. -/
@[simp, grind =]
theorem mp2dLeftFactor_apply {P : ℕ} (L R : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (r_1 : Fin R) (l : Fin L) (p : Fin P) :
    mp2dLeftFactor L R arr paths (r_1, l) p =
      horizSignature arr (paths p) ^ (l : ℕ) * vertSignature arr (paths p) ^ (r_1 : ℕ) :=
  rfl

/-- Right angular factor `F̌_1` of the 2-D angle-delay matrix pencil. -/
@[expose] noncomputable def mp2dRightFactor {P : ℕ} (L R : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) :
    Matrix (Fin P) (Fin (arr.numVert - R + 1) × Fin (arr.numHoriz - L + 1)) ℂ :=
  Matrix.of fun p rc ↦
    vertSignature arr (paths p) ^ (rc.1 : ℕ) * horizSignature arr (paths p) ^ (rc.2 : ℕ)

/-- Entrywise evaluation of `mp2dRightFactor`. -/
@[simp, grind =]
theorem mp2dRightFactor_apply {P : ℕ} (L R : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (p : Fin P)
    (r_2 : Fin (arr.numVert - R + 1)) (c : Fin (arr.numHoriz - L + 1)) :
    mp2dRightFactor L R arr paths p (r_2, c) =
      vertSignature arr (paths p) ^ (r_2 : ℕ) * horizSignature arr (paths p) ^ (c : ℕ) :=
  rfl

/-- Two-dimensional angular Hankel matrix pencil `G_u(t, n_f)` at subcarrier `n_f`. -/
@[expose] noncomputable def mp2dAngleDelay {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (L R : ℕ)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert) (n_f : Fin arr.numSubcarriers) :
    Matrix (Fin R × Fin L) (Fin (arr.numVert - R + 1) × Fin (arr.numHoriz - L + 1)) ℂ :=
  Matrix.of fun rl rc ↦
    mp1dAngleDelay arr paths t L hL ⟨rl.1.1 + rc.1.1, by omega⟩ n_f rl.2 rc.2

/-- Entrywise evaluation of `mp2dAngleDelay`. -/
@[simp, grind =]
theorem mp2dAngleDelay_apply {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (L R : ℕ)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert) (n_f : Fin arr.numSubcarriers)
    (r_1 : Fin R) (l : Fin L) (r_2 : Fin (arr.numVert - R + 1)) (c : Fin (arr.numHoriz - L + 1)) :
    mp2dAngleDelay arr paths t L R hL hR n_f (r_1, l) (r_2, c) =
      mp1dAngleDelay arr paths t L hL ⟨r_1.1 + r_2.1, by omega⟩ n_f l c :=
  rfl

/-- Factorization `G_u(t, n_f) = Ě_1 * Y * Z_τ^{n_f} * F̌_1` of the 2-D angle-delay MP matrix. -/
theorem mp2dAngleDelay_eq_factorization {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (L R : ℕ)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert) (n_f : Fin arr.numSubcarriers) :
    mp2dAngleDelay arr paths t L R hL hR n_f =
      mp2dLeftFactor L R arr paths * angleDelayGainDiag arr paths t *
        (delayPhaseDiag arr paths t ^ (n_f : ℕ)) * mp2dRightFactor L R arr paths := by
  ext ⟨r_1, l⟩ ⟨r_2, c⟩
  rw [mp2dAngleDelay_apply, mp1dAngleDelay_eq_factorization, vertPhaseDiag_def,
    angleDelayGainDiag_def, delayPhaseDiag_def, Matrix.diagonal_pow, Matrix.diagonal_pow,
    Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.mul_diagonal, horizLeftFactor_apply, horizRightFactor_apply,
    mp2dLeftFactor_apply, mp2dRightFactor_apply, pow_add, Pi.mul_apply, Pi.pow_apply]
  ring

/-- Left factor `Ě_2` of the 3-D angle-delay matrix pencil. -/
@[expose] noncomputable def mp3dLeftFactor {P : ℕ} (L R K : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) :
    Matrix (Fin K × (Fin R × Fin L)) (Fin P) ℂ :=
  Matrix.of fun krl p ↦
    mp2dLeftFactor L R arr paths krl.2 p * delayPhase arr (paths p) t ^ (krl.1 : ℕ)

/-- Entrywise evaluation of `mp3dLeftFactor`. -/
@[simp, grind =]
theorem mp3dLeftFactor_apply {P : ℕ} (L R K : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (k_1 : Fin K) (rl : Fin R × Fin L) (p : Fin P) :
    mp3dLeftFactor L R K arr paths t (k_1, rl) p =
      mp2dLeftFactor L R arr paths rl p * delayPhase arr (paths p) t ^ (k_1 : ℕ) :=
  rfl

/-- Right factor `F̌_2` of the 3-D angle-delay matrix pencil. -/
@[expose] noncomputable def mp3dRightFactor {P : ℕ} (L R K : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) :
    Matrix (Fin P) (Fin (arr.numSubcarriers - K + 1) ×
      (Fin (arr.numVert - R + 1) × Fin (arr.numHoriz - L + 1))) ℂ :=
  Matrix.of fun p krc ↦
    delayPhase arr (paths p) t ^ (krc.1 : ℕ) * mp2dRightFactor L R arr paths p krc.2

/-- Entrywise evaluation of `mp3dRightFactor`. -/
@[simp, grind =]
theorem mp3dRightFactor_apply {P : ℕ} (L R K : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (p : Fin P)
    (k_2 : Fin (arr.numSubcarriers - K + 1))
    (rc : Fin (arr.numVert - R + 1) × Fin (arr.numHoriz - L + 1)) :
    mp3dRightFactor L R K arr paths t p (k_2, rc) =
      delayPhase arr (paths p) t ^ (k_2 : ℕ) * mp2dRightFactor L R arr paths p rc :=
  rfl

/-- Three-dimensional angle-delay Hankel matrix pencil `G_u(t)`. -/
@[expose] noncomputable def mp3dAngleDelay {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (L R K : ℕ)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert) (hK : K ≤ arr.numSubcarriers) :
    Matrix (Fin K × (Fin R × Fin L))
      (Fin (arr.numSubcarriers - K + 1) ×
        (Fin (arr.numVert - R + 1) × Fin (arr.numHoriz - L + 1))) ℂ :=
  Matrix.of fun krl krc ↦
    mp2dAngleDelay arr paths t L R hL hR ⟨krl.1.1 + krc.1.1, by omega⟩ krl.2 krc.2

/-- Entrywise evaluation of `mp3dAngleDelay`. -/
@[simp, grind =]
theorem mp3dAngleDelay_apply {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (L R K : ℕ)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert) (hK : K ≤ arr.numSubcarriers)
    (k_1 : Fin K) (rl : Fin R × Fin L) (k_2 : Fin (arr.numSubcarriers - K + 1))
    (rc : Fin (arr.numVert - R + 1) × Fin (arr.numHoriz - L + 1)) :
    mp3dAngleDelay arr paths t L R K hL hR hK (k_1, rl) (k_2, rc) =
      mp2dAngleDelay arr paths t L R hL hR ⟨k_1.1 + k_2.1, by omega⟩ rl rc :=
  rfl

/-- Factorization `G_u(t) = Ě_2 * Y * F̌_2` of the 3-D angle-delay MP matrix. -/
theorem mp3dAngleDelay_eq_factorization {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (L R K : ℕ)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert) (hK : K ≤ arr.numSubcarriers) :
    mp3dAngleDelay arr paths t L R K hL hR hK =
      mp3dLeftFactor L R K arr paths t * angleDelayGainDiag arr paths t *
        mp3dRightFactor L R K arr paths t := by
  ext ⟨k_1, rl⟩ ⟨k_2, rc⟩
  rw [mp3dAngleDelay_apply, mp2dAngleDelay_eq_factorization, angleDelayGainDiag_def,
    delayPhaseDiag_def, Matrix.diagonal_pow, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.mul_diagonal, mp3dLeftFactor_apply, mp3dRightFactor_apply,
    pow_add, Pi.mul_apply, Pi.pow_apply]
  ring

/-! ### Section 2: Angle-Doppler 2-D and 3-D Matrix Pencil Factorizations -/

/-- Effective Doppler frequency `ω_{τ_p} = ω_p - f_1 * k_{τ_p}` at the first subcarrier. -/
@[expose] noncomputable def dopplerShiftFreq (arr : WidebandMimoArray)
    (path : PropagationPath) : ℝ :=
  dopplerFreq arr path - arr.firstSubcarrier * delayRate arr path

/-- Definitional expansion of `dopplerShiftFreq`. -/
theorem dopplerShiftFreq_def (arr : WidebandMimoArray) (path : PropagationPath) :
    dopplerShiftFreq arr path =
      dopplerFreq arr path - arr.firstSubcarrier * delayRate arr path :=
  rfl

/-- Inter-sample Doppler phase shift `exp(j * 2π * ω_{τ_p} * T)` of a path. -/
@[expose] noncomputable def dopplerPhase (arr : WidebandMimoArray) (path : PropagationPath) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * dopplerShiftFreq arr path * arr.samplePeriod : ℝ))

/-- Definitional expansion of `dopplerPhase`. -/
theorem dopplerPhase_def (arr : WidebandMimoArray) (path : PropagationPath) :
    dopplerPhase arr path = Complex.exp (Complex.I *
      (2 * Real.pi * dopplerShiftFreq arr path * arr.samplePeriod : ℝ)) :=
  rfl

/-- Diagonal matrix `Z_{ω_τ}` of inter-sample Doppler phase shifts. -/
@[expose] noncomputable def dopplerPhaseDiag {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) : Matrix (Fin P) (Fin P) ℂ :=
  Matrix.diagonal fun p ↦ dopplerPhase arr (paths p)

/-- Definitional expansion of `dopplerPhaseDiag`. -/
theorem dopplerPhaseDiag_def {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) :
    dopplerPhaseDiag arr paths = Matrix.diagonal fun p ↦ dopplerPhase arr (paths p) :=
  rfl

/-- Diagonal matrix `Y_ω` combining time-independent path gains and initial first-subcarrier
delays. -/
@[expose] noncomputable def angleDopplerGainDiag {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) : Matrix (Fin P) (Fin P) ℂ :=
  Matrix.diagonal fun p ↦ initialGainVec arr paths p *
    Complex.exp (-Complex.I * (2 * Real.pi * arr.firstSubcarrier * (paths p).initDelay : ℝ))

/-- Definitional expansion of `angleDopplerGainDiag`. -/
theorem angleDopplerGainDiag_def {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) :
    angleDopplerGainDiag arr paths =
      Matrix.diagonal fun p ↦ initialGainVec arr paths p *
        Complex.exp (-Complex.I * (2 * Real.pi * arr.firstSubcarrier *
          (paths p).initDelay : ℝ)) :=
  rfl

/-- When `0 < N_f`, `angleDopplerGainDiag` equals `diag(initialGainVec * initialDelayMatrix · 0)`.
-/
theorem angleDopplerGainDiag_eq_mul_initialDelayMatrix_zero {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (hNf : 0 < arr.numSubcarriers) :
    angleDopplerGainDiag arr paths =
      Matrix.diagonal fun p ↦
        initialGainVec arr paths p * initialDelayMatrix arr paths p ⟨0, hNf⟩ := by
  rw [angleDopplerGainDiag_def]
  congr 1; ext p; rw [initialDelayMatrix_apply, WidebandMimoArray.subcarrierFreq_def]; simp

/-- Two-dimensional angular matrix pencil `𝒢_u(n_s, f_1)` evaluated at sample time `n_s * T` and
frequency `f_1`. -/
@[expose] noncomputable def mp2dAngleDoppler {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (L R : ℕ)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert) (n_s : ℕ) :
    Matrix (Fin R × Fin L) (Fin (arr.numVert - R + 1) × Fin (arr.numHoriz - L + 1)) ℂ :=
  Matrix.of fun rl rc ↦
    channelResponse arr paths ((n_s : ℝ) * arr.samplePeriod) arr.firstSubcarrier
      ⟨rl.2.1 + rc.2.1, by omega⟩ ⟨rl.1.1 + rc.1.1, by omega⟩

/-- Entrywise evaluation of `mp2dAngleDoppler`. -/
@[simp, grind =]
theorem mp2dAngleDoppler_apply {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (L R : ℕ)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert) (n_s : ℕ)
    (r_1 : Fin R) (l : Fin L) (r_2 : Fin (arr.numVert - R + 1)) (c : Fin (arr.numHoriz - L + 1)) :
    mp2dAngleDoppler arr paths L R hL hR n_s (r_1, l) (r_2, c) =
      channelResponse arr paths ((n_s : ℝ) * arr.samplePeriod) arr.firstSubcarrier
        ⟨l.1 + c.1, by omega⟩ ⟨r_1.1 + r_2.1, by omega⟩ :=
  rfl

private theorem exp_sample_doppler_split (arr : WidebandMimoArray) (path : PropagationPath)
    (n_s : ℕ) :
    Complex.exp (Complex.I *
        (2 * Real.pi * dopplerFreq arr path * ((n_s : ℝ) * arr.samplePeriod) : ℝ)) *
      Complex.exp (-Complex.I *
        (2 * Real.pi * arr.firstSubcarrier *
          pathDelay arr path ((n_s : ℝ) * arr.samplePeriod) : ℝ)) =
      Complex.exp (-Complex.I * (2 * Real.pi * arr.firstSubcarrier * path.initDelay : ℝ)) *
        dopplerPhase arr path ^ n_s := by
  rw [pathDelay_def, dopplerPhase_def, dopplerShiftFreq_def, ← Complex.exp_nat_mul,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Factorization `𝒢_u(n_s, f_1) = Ě_1 * Y_ω * Z_{ω_τ}^{n_s} * F̌_1` of the 2-D angle-Doppler
matrix pencil. -/
theorem mp2dAngleDoppler_eq_factorization {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (L R : ℕ)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert) (n_s : ℕ) :
    mp2dAngleDoppler arr paths L R hL hR n_s =
      mp2dLeftFactor L R arr paths * angleDopplerGainDiag arr paths *
        (dopplerPhaseDiag arr paths ^ n_s) * mp2dRightFactor L R arr paths := by
  rw [angleDopplerGainDiag_def, dopplerPhaseDiag_def, Matrix.diagonal_pow]
  ext ⟨r_1, l⟩ ⟨r_2, c⟩
  rw [mp2dAngleDoppler_apply, ← channelVecAtFreq_apply, channelVecAtFreq_eq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.mul_diagonal, mp2dLeftFactor_apply, mp2dRightFactor_apply,
    steeringVec_apply, initialGainVec_apply, Pi.pow_apply, pow_add]
  have hsplit := exp_sample_doppler_split arr (paths p) n_s
  linear_combination
    (paths p).amplitude *
      Complex.exp (Complex.I * (2 * Real.pi * ((paths p).rxUnitVec ⬝ᵥ arr.uePos) /
        arr.wavelength : ℝ)) *
      horizSignature arr (paths p) ^ (l : ℕ) * horizSignature arr (paths p) ^ (c : ℕ) *
      vertSignature arr (paths p) ^ (r_1 : ℕ) * vertSignature arr (paths p) ^ (r_2 : ℕ) * hsplit

/-- Left factor `Ě_{ω,2}` of the 3-D angle-Doppler matrix pencil. -/
@[expose] noncomputable def mp3dDopplerLeftFactor {P : ℕ} (L R Q : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) : Matrix (Fin Q × (Fin R × Fin L)) (Fin P) ℂ :=
  Matrix.of fun qrl p ↦
    mp2dLeftFactor L R arr paths qrl.2 p * dopplerPhase arr (paths p) ^ (qrl.1 : ℕ)

/-- Entrywise evaluation of `mp3dDopplerLeftFactor`. -/
@[simp, grind =]
theorem mp3dDopplerLeftFactor_apply {P : ℕ} (L R Q : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (q_1 : Fin Q) (rl : Fin R × Fin L) (p : Fin P) :
    mp3dDopplerLeftFactor L R Q arr paths (q_1, rl) p =
      mp2dLeftFactor L R arr paths rl p * dopplerPhase arr (paths p) ^ (q_1 : ℕ) :=
  rfl

/-- Right factor `F̌_{ω,2}` of the 3-D angle-Doppler matrix pencil. -/
@[expose] noncomputable def mp3dDopplerRightFactor {P : ℕ} (L R Q N_s : ℕ)
    (arr : WidebandMimoArray) (paths : Fin P → PropagationPath) :
    Matrix (Fin P) (Fin (N_s - Q + 1) ×
      (Fin (arr.numVert - R + 1) × Fin (arr.numHoriz - L + 1))) ℂ :=
  Matrix.of fun p qrc ↦
    dopplerPhase arr (paths p) ^ (qrc.1 : ℕ) * mp2dRightFactor L R arr paths p qrc.2

/-- Entrywise evaluation of `mp3dDopplerRightFactor`. -/
@[simp, grind =]
theorem mp3dDopplerRightFactor_apply {P : ℕ} (L R Q N_s : ℕ) (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (p : Fin P) (q_2 : Fin (N_s - Q + 1))
    (rc : Fin (arr.numVert - R + 1) × Fin (arr.numHoriz - L + 1)) :
    mp3dDopplerRightFactor L R Q N_s arr paths p (q_2, rc) =
      dopplerPhase arr (paths p) ^ (q_2 : ℕ) * mp2dRightFactor L R arr paths p rc :=
  rfl

/-- Three-dimensional angle-Doppler Hankel matrix pencil `𝒢_u(f_1)` over `N_s` samples. -/
@[expose] noncomputable def mp3dAngleDoppler {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (L R Q N_s : ℕ)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert) :
    Matrix (Fin Q × (Fin R × Fin L))
      (Fin (N_s - Q + 1) ×
        (Fin (arr.numVert - R + 1) × Fin (arr.numHoriz - L + 1))) ℂ :=
  Matrix.of fun qrl qrc ↦
    mp2dAngleDoppler arr paths L R hL hR (qrl.1.1 + qrc.1.1) qrl.2 qrc.2

/-- Entrywise evaluation of `mp3dAngleDoppler`. -/
@[simp, grind =]
theorem mp3dAngleDoppler_apply {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (L R Q N_s : ℕ)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert)
    (q_1 : Fin Q) (rl : Fin R × Fin L) (q_2 : Fin (N_s - Q + 1))
    (rc : Fin (arr.numVert - R + 1) × Fin (arr.numHoriz - L + 1)) :
    mp3dAngleDoppler arr paths L R Q N_s hL hR (q_1, rl) (q_2, rc) =
      mp2dAngleDoppler arr paths L R hL hR (q_1.1 + q_2.1) rl rc :=
  rfl

/-- Factorization `𝒢_u(f_1) = Ě_{ω,2} * Y_ω * F̌_{ω,2}` of the 3-D angle-Doppler MP matrix. -/
theorem mp3dAngleDoppler_eq_factorization {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (L R Q N_s : ℕ)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert) :
    mp3dAngleDoppler arr paths L R Q N_s hL hR =
      mp3dDopplerLeftFactor L R Q arr paths * angleDopplerGainDiag arr paths *
        mp3dDopplerRightFactor L R Q N_s arr paths := by
  ext ⟨q_1, rl⟩ ⟨q_2, rc⟩
  rw [mp3dAngleDoppler_apply, mp2dAngleDoppler_eq_factorization, angleDopplerGainDiag_def,
    dopplerPhaseDiag_def, Matrix.diagonal_pow, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.mul_diagonal, mp3dDopplerLeftFactor_apply, mp3dDopplerRightFactor_apply,
    pow_add, Pi.mul_apply, Pi.pow_apply]
  ring


end Papers.arxiv_2208_01935
