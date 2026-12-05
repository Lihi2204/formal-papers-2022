module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04080.GaussianSkewThermalBridge

/-!
# Single-Mode Mixed Thermal Gaussian Saturation vs. Heisenberg Gap

Formalizes the `[FLZ20]` single-mode Gaussian saturation remark in Subsection 4.3 (lines 1535–1546)
of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum systems: a tutorial"*, `arXiv:2205.04080v1`,
under standard Lean axioms.

## Main declarations
- `thermalGaussian_luo_saturation_and_heisenberg_gap`: exact infinite-dimensional Fock values
  of $V_q, V_p, I_q, I_p$, Luo saturation $U_q U_p = 1/4$, strict Heisenberg gap for $t \in (0, 1)$,
  and finite-cutoff convergence.
- `luo_saturated_singleMode_thermal_vs_heisenberg`: finite-cutoff saturation under arbitrary unitary
  conjugation, displacements, and symplectic squeezing, with Heisenberg saturation iff $t = 0$.
- `fockNumberState_luo_strict_gap_fin1`: pure non-Gaussian $|1\rangle\langle 1|$ strict gap witness.
-/

public section

namespace Papers.arxiv_2205_04080

open Matrix SymmetricFock Filter Topology
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder

section ThermalGaussianSaturation

private lemma norm_sq_invSqrt2C : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
    Real.sq_sqrt (by norm_num)]

private lemma invSqrt2_sq_C :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma invSqrt2I_mul_neg_C :
    (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
      (-(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) = (1 / 2 : ℂ) := by
  linear_combination (1 / 2 : ℂ) * Complex.I_sq.symm + (-Complex.I * Complex.I) * invSqrt2_sq_C

private lemma isHermitian_smul_real {m : Type*} (c : ℝ) {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    ((c : ℂ) • X).IsHermitian := by
  simpa [Matrix.IsHermitian, conjTranspose_smul] using congrArg ((c : ℂ) • ·) hX

private lemma trace_unitary_conj {m : Type*} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ}
    (hW' : Wᴴ * W = 1) (A : Matrix m m ℂ) : (W * A * Wᴴ).trace = A.trace := by
  rw [Matrix.mul_assoc W A Wᴴ, trace_mul_comm, Matrix.mul_assoc A Wᴴ W, hW', Matrix.mul_one]

private lemma numberState_quad_combo_moments {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ ^ 2 = 1 / 2)
    (hc₂ : ‖c₂‖ ^ 2 = 1 / 2) (k : ℕ) :
    let ket (n : ℕ) : (numberOpSqrt (H := EuclideanSpace ℂ (Fin 1))).domain :=
      ⟨modeNumberState 0 n, modeNumberState_mem_numberOpSqrt_domain 0 n⟩
    let act (n : ℕ) : ModeFock (Fin 1) :=
      c₁ • createOpLinear (modeBasis 0) (ket n) + c₂ • annihilOpLinear (modeBasis 0) (ket n)
    ‖act k‖ ^ 2 = (k : ℝ) + 1 / 2 ∧
      ‖⟪(ket (k + 1) : ModeFock (Fin 1)), act k⟫_ℂ‖ ^ 2 +
        ‖⟪(ket k : ModeFock (Fin 1)), act (k + 1)⟫_ℂ‖ ^ 2 = (k : ℝ) + 1 := by
  intro ket act
  have hcr : ∀ n : ℕ, createOpLinear (modeBasis 0) (ket n) =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • modeNumberState 0 (n + 1) :=
    modeCreateOp_numberState 0
  have han : ∀ n : ℕ, annihilOpLinear (modeBasis 0) (ket n) =
      ((Real.sqrt n : ℝ) : ℂ) • modeNumberState 0 (n - 1) :=
    Nat.rec
      (by
        rw [show ket 0 = ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ from
          Subtype.ext (modeNumberState_zero 0).symm]
        exact (annihilOp_vacuum (modeBasis 0)).trans (by simp))
      (fun m _ ↦ by rw [Nat.cast_add_one]; exact modeAnnihilOp_numberState_succ 0 m)
  have hnorm_ket : ∀ n : ℕ, ‖modeNumberState (0 : Fin 1) n‖ = 1 := fun n ↦ by
    have h := congrArg Complex.re (inner_modeNumberState_fin1 n n)
    rw [inner_self_eq_norm_sq_to_K] at h
    simp only [↓reduceIte, Complex.one_re] at h
    exact (sq_eq_one_iff.mp (by exact_mod_cast h)).resolve_right
      (by linarith [norm_nonneg (modeNumberState (0 : Fin 1) n)])
  have hn_sq : ‖act k‖ ^ 2 = (k : ℝ) + 1 / 2 := by
    dsimp only [act]
    rw [hcr k, han k, @norm_add_sq ℂ,
      show ⟪c₁ • (((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) • modeNumberState (0 : Fin 1) (k + 1)),
          c₂ • (((Real.sqrt (k : ℝ) : ℝ) : ℂ) • modeNumberState (0 : Fin 1) (k - 1))⟫_ℂ = 0 by
        simp [inner_modeNumberState_fin1, show k + 1 ≠ k - 1 by omega]]
    simp only [map_zero, mul_zero, add_zero, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), hnorm_ket, mul_one, mul_pow, hc₁, hc₂]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg k)]
    ring
  have h1 : ⟪(ket (k + 1) : ModeFock (Fin 1)), act k⟫_ℂ =
      c₁ * ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) := by
    dsimp only [act]
    rw [hcr k, han k]
    change ⟪modeNumberState 0 (k + 1), _⟫_ℂ = _
    have hne : k + 1 ≠ k - 1 := by omega
    simp only [inner_add_right, inner_smul_right, inner_modeNumberState_fin1, ↓reduceIte,
      eq_false hne, mul_one, mul_zero, add_zero]
  have h2 : ⟪(ket k : ModeFock (Fin 1)), act (k + 1)⟫_ℂ =
      c₂ * ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) := by
    dsimp only [act]
    rw [hcr (k + 1), han (k + 1)]
    change ⟪modeNumberState 0 k, _⟫_ℂ = _
    have hne : k ≠ k + 2 := by omega
    simp only [inner_add_right, inner_smul_right, inner_modeNumberState_fin1, eq_false hne,
      ↓reduceIte, mul_zero, add_tsub_cancel_right, mul_one, zero_add, Nat.cast_add_one]
  refine ⟨hn_sq, ?_⟩
  rw [h1, h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, mul_pow, hc₁, hc₂, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  ring

/-- Mixed thermal Gaussian states ($t \in (0, 1)$) on `ModeFock (Fin 1)` have unit trace, explicit
$V_q, V_p, I_q, I_p$ coinciding with the finite-cutoff limits of
`quantumVariance (thermalCutoffMat N t) _` and `wignerYanaseSkewInfo (thermalCutoffMat N t) _`,
Luo saturation $U_q U_p = 1/4$, and strict Heisenberg gap $\sqrt{V_q}\sqrt{V_p} > 1/2$
(`[FLZ20]` remark, lines 1535–1545). -/
theorem thermalGaussian_luo_saturation_and_heisenberg_gap {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let p := thermalWeight t
    let ket (k : ℕ) : (numberOpSqrt (H := EuclideanSpace ℂ (Fin 1))).domain :=
      ⟨modeNumberState 0 k, modeNumberState_mem_numberOpSqrt_domain 0 k⟩
    let Vq := ∑' k : ℕ, p k * ‖modePosOp 0 (ket k)‖ ^ 2
    let Vp := ∑' k : ℕ, p k * ‖modeMomOp 0 (ket k)‖ ^ 2
    let Iq := (1 / 2 : ℝ) * ∑' k : ℕ, (Real.sqrt (p k) - Real.sqrt (p (k + 1))) ^ 2 *
      (‖⟪(ket (k + 1) : ModeFock (Fin 1)), modePosOp 0 (ket k)⟫_ℂ‖ ^ 2 +
        ‖⟪(ket k : ModeFock (Fin 1)), modePosOp 0 (ket (k + 1))⟫_ℂ‖ ^ 2)
    let Ip := (1 / 2 : ℝ) * ∑' k : ℕ, (Real.sqrt (p k) - Real.sqrt (p (k + 1))) ^ 2 *
      (‖⟪(ket (k + 1) : ModeFock (Fin 1)), modeMomOp 0 (ket k)⟫_ℂ‖ ^ 2 +
        ‖⟪(ket k : ModeFock (Fin 1)), modeMomOp 0 (ket (k + 1))⟫_ℂ‖ ^ 2)
    let Uq := Real.sqrt (Vq ^ 2 - (Vq - Iq) ^ 2)
    let Up := Real.sqrt (Vp ^ 2 - (Vp - Ip) ^ 2)
    (∑' k : ℕ, p k) = 1 ∧
    Vq = (1 + t ^ 2) / (2 * (1 - t ^ 2)) ∧
    Vp = (1 + t ^ 2) / (2 * (1 - t ^ 2)) ∧
    Iq = (1 - t) / (2 * (1 + t)) ∧
    Ip = (1 - t) / (2 * (1 + t)) ∧
    Uq * Up = 1 / 4 ∧
    (1 / 2 : ℝ) < Real.sqrt Vq * Real.sqrt Vp ∧
    Tendsto (fun N ↦ luoUncertainty (thermalCutoffMat N t) (truncPosMat N)) atTop (𝓝 Uq) ∧
    Tendsto (fun N ↦ luoUncertainty (thermalCutoffMat N t) (truncMomMat N)) atTop (𝓝 Up) := by
  intro p ket Vq Vp Iq Ip Uq Up
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : t < 1 := ht.2
  have ht_ico : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht0, ht1⟩
  let d := 1 - t ^ 2
  let Vval := (1 + t ^ 2) / (2 * d)
  let Ival := (1 - t) / (2 * (1 + t))
  have h1t2 : 0 < d := by dsimp [d]; nlinarith [ht.1, ht.2]
  have hsum_p : (∑' k : ℕ, p k) = 1 := (hasSum_thermalWeight ht_ico).tsum_eq
  let cq : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let cp : ℂ := cq * Complex.I
  have hcq : ‖cq‖ ^ 2 = 1 / 2 := norm_sq_invSqrt2C
  have hcp : ‖cp‖ ^ 2 = 1 / 2 := by rw [norm_mul, Complex.norm_I, mul_one]; exact hcq
  have hsum_V : (∑' k : ℕ, p k * ((k : ℝ) + 1 / 2)) = Vval :=
    (hasSum_thermalWeight_var ht_ico).tsum_eq
  have hsum_I : (1 / 2 : ℝ) * ∑' k : ℕ,
      (Real.sqrt (p k) - Real.sqrt (p (k + 1))) ^ 2 * ((k : ℝ) + 1) = Ival := by
    rw [tsum_mul_left.symm]
    exact (hasSum_thermalWeight_skew ht_ico).tsum_eq
  have hVI : ∀ (op : _ → ModeFock (Fin 1)) (c₁ c₂ : ℂ), ‖c₁‖ ^ 2 = 1 / 2 → ‖c₂‖ ^ 2 = 1 / 2 →
      (∀ n, op (ket n) = c₁ • createOpLinear (modeBasis 0) (ket n) +
        c₂ • annihilOpLinear (modeBasis 0) (ket n)) →
      (∑' k, p k * ‖op (ket k)‖ ^ 2) = Vval ∧
      (1 / 2 : ℝ) * (∑' k, (Real.sqrt (p k) - Real.sqrt (p (k + 1))) ^ 2 *
        (‖⟪(ket (k + 1) : ModeFock (Fin 1)), op (ket k)⟫_ℂ‖ ^ 2 +
          ‖⟪(ket k : ModeFock (Fin 1)), op (ket (k + 1))⟫_ℂ‖ ^ 2)) = Ival :=
    fun op c₁ c₂ h1 h2 hop ↦ by
      have hm := numberState_quad_combo_moments h1 h2
      refine ⟨by
        simp_rw [show ∀ k, ‖op (ket k)‖ ^ 2 = (k : ℝ) + 1 / 2 from
          fun k ↦ (congrArg (‖·‖ ^ 2) (hop k)).trans (hm k).1]
        exact hsum_V, ?_⟩
      simp_rw [show ∀ k, ‖⟪(ket (k + 1) : ModeFock (Fin 1)), op (ket k)⟫_ℂ‖ ^ 2 +
          ‖⟪(ket k : ModeFock (Fin 1)), op (ket (k + 1))⟫_ℂ‖ ^ 2 = (k : ℝ) + 1 from
        fun k ↦ by rw [hop k, hop (k + 1)]; exact (hm k).2]
      exact hsum_I
  obtain ⟨hVq, hIq⟩ := hVI (modePosOp 0) cq cq hcq hcq fun n ↦
    (congrArg (cq • ·) (fieldOp_apply (modeBasis 0) (ket n))).trans (smul_add _ _ _)
  obtain ⟨hVp, hIp⟩ := hVI (modeMomOp 0) cp (-cp) hcp (by rwa [norm_neg]) fun n ↦
    (congrArg (cp • ·) (antiFieldOp_apply (modeBasis 0) (ket n))).trans
      (by rw [smul_sub, sub_eq_add_neg, neg_smul]; rfl)
  have hU_half : ∀ (V I : ℝ), V = Vval → I = Ival →
      Real.sqrt (V ^ 2 - (V - I) ^ 2) = 1 / 2 := fun V I hV hI ↦ by
    rw [show V ^ 2 - (V - I) ^ 2 = (1 / 2 : ℝ) ^ 2 by
      rw [hV, hI]; dsimp [Vval, Ival, d]
      rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
      field_simp [show 1 + t ≠ 0 by linarith [ht.1], show 1 - t ≠ 0 by linarith [ht.2]]
      ring, Real.sqrt_sq (by norm_num)]
  have hUq_half : Uq = 1 / 2 := hU_half Vq Iq hVq hIq
  have hUp_half : Up = 1 / 2 := hU_half Vp Ip hVp hIp
  have hgap : (1 / 2 : ℝ) < Real.sqrt Vq * Real.sqrt Vp := by
    dsimp only [Vq, Vp]
    rw [hVp, ← hVq, Real.mul_self_sqrt (by rw [hVq]; positivity), hVq, lt_div_iff₀ (by positivity)]
    dsimp [d]
    nlinarith [ht.1, ht.2]
  obtain ⟨hTq, hTp, _⟩ := tendsto_luoUncertainty_and_comm_thermalCutoffMat ht_ico
  exact ⟨hsum_p, hVq, hVp, hIq, hIp, by rw [hUq_half, hUp_half]; norm_num, hgap,
    hUq_half ▸ hTq, hUp_half ▸ hTp⟩

/-- Single-mode Gaussian saturation vs. Heisenberg gap under arbitrary unitary conjugation,
quadrature displacements, and symplectic squeezing (`[FLZ20]` remark, lines 1535–1538):
for every $t \in [0, 1)$, unitary sequence $W_N$, squeezing $\lambda \ne 0$, and mean shifts
$(c_q, c_p)$, the cutoff thermal state $\rho_N = W_N \rho_N(t) W_N^\dagger$ and shifted-squeezed
quadratures $(Q_N', P_N')$ satisfy Luo and Heisenberg uncertainty for every $N$, saturate Luo's
uncertainty bound $\lim_{N \to \infty} U(\rho_N, Q_N') U(\rho_N, P_N') = \frac{1}{4}$ across all
pure ($t = 0$) and mixed ($t > 0$) parameters, while Heisenberg saturation holds iff $t = 0$. -/
theorem luo_saturated_singleMode_thermal_vs_heisenberg {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (W : (N : ℕ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hWW : ∀ N, W N * (W N)ᴴ = 1) (hW' : ∀ N, (W N)ᴴ * W N = 1)
    {lam : ℝ} (hlam : lam ≠ 0) (cq cp : ℝ) :
    let ρN (N : ℕ) := W N * thermalCutoffMat N t * (W N)ᴴ
    let QN (N : ℕ) := W N * ((lam : ℂ) • truncPosMat N + (cq : ℂ) • 1) * (W N)ᴴ
    let PN (N : ℕ) := W N * (((lam⁻¹ : ℝ) : ℂ) • truncMomMat N + (cp : ℂ) • 1) * (W N)ᴴ
    (∀ N : ℕ, (ρN N).PosSemidef ∧ (ρN N).trace = 1 ∧
      (QN N).IsHermitian ∧ (PN N).IsHermitian ∧
      (1 / 4 : ℝ) * ‖(ρN N * (QN N * PN N - PN N * QN N)).trace‖ ^ 2 ≤
        luoUncertainty (ρN N) (QN N) * luoUncertainty (ρN N) (PN N)) ∧
    Tendsto (fun N ↦ luoUncertainty (ρN N) (QN N) * luoUncertainty (ρN N) (PN N)) atTop
      (𝓝 (1 / 4 : ℝ)) ∧
    Tendsto (fun N ↦ (1 / 4 : ℝ) * ‖(ρN N * (QN N * PN N - PN N * QN N)).trace‖ ^ 2) atTop
      (𝓝 (1 / 4 : ℝ)) ∧
    Tendsto (fun N ↦ Real.sqrt (quantumVariance (ρN N) (QN N)) *
        Real.sqrt (quantumVariance (ρN N) (PN N))) atTop
      (𝓝 ((1 + t ^ 2) / (2 * (1 - t ^ 2)))) ∧
    (t = 0 ↔ (1 + t ^ 2) / (2 * (1 - t ^ 2)) = 1 / 2) ∧
    (0 < t → (1 / 2 : ℝ) < (1 + t ^ 2) / (2 * (1 - t ^ 2))) := by
  intro ρN QN PN
  have hlam_abs : |lam| * |lam⁻¹| = 1 := by rw [← abs_mul, mul_inv_cancel₀ hlam, abs_one]
  have hlam_sq : lam ^ 2 * (lam⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hlam, one_pow]
  have hρ_psd : ∀ N, (ρN N).PosSemidef := fun N ↦ by
    simpa [ρN, Matrix.mul_assoc] using
      (thermalCutoffMat_posSemidef ht N).mul_mul_conjTranspose_same (W N)
  have hρ_tr : ∀ N, (ρN N).trace = 1 := fun N ↦ by
    dsimp only [ρN]
    rw [trace_unitary_conj (hW' N), thermalCutoffMat_trace ht N]
  have hQ_herm : ∀ N, (QN N).IsHermitian := fun N ↦ isHermitian_mul_mul_conjTranspose (W N)
    ((isHermitian_smul_real lam (isHermitian_truncPosMat N)).add
      (isHermitian_smul_real cq isHermitian_one))
  have hP_herm : ∀ N, (PN N).IsHermitian := fun N ↦ isHermitian_mul_mul_conjTranspose (W N)
    ((isHermitian_smul_real lam⁻¹ (isHermitian_truncMomMat N)).add
      (isHermitian_smul_real cp isHermitian_one))
  have hUQ : ∀ N, luoUncertainty (ρN N) (QN N) =
      lam ^ 2 * luoUncertainty (thermalCutoffMat N t) (truncPosMat N) := fun N ↦ by
    dsimp only [ρN, QN]
    rw [luoUncertainty_unitary_conj (thermalCutoffMat_posSemidef ht N) (hWW N) (hW' N),
      luoUncertainty_add_smul_one (thermalCutoffMat_posSemidef ht N).isHermitian
        (thermalCutoffMat_trace ht N) (isHermitian_smul_real lam (isHermitian_truncPosMat N)) cq,
      luoUncertainty_smul]
  have hUP : ∀ N, luoUncertainty (ρN N) (PN N) =
      (lam⁻¹) ^ 2 * luoUncertainty (thermalCutoffMat N t) (truncMomMat N) := fun N ↦ by
    dsimp only [ρN, PN]
    rw [luoUncertainty_unitary_conj (thermalCutoffMat_posSemidef ht N) (hWW N) (hW' N),
      luoUncertainty_add_smul_one (thermalCutoffMat_posSemidef ht N).isHermitian
        (thermalCutoffMat_trace ht N) (isHermitian_smul_real lam⁻¹ (isHermitian_truncMomMat N)) cp,
      luoUncertainty_smul]
  have hVQ : ∀ N, quantumVariance (ρN N) (QN N) =
      lam ^ 2 * quantumVariance (thermalCutoffMat N t) (truncPosMat N) := fun N ↦ by
    dsimp only [ρN, QN]
    rw [quantumVariance_unitary_conj (hWW N) (hW' N),
      quantumVariance_add_smul_one (thermalCutoffMat_posSemidef ht N).isHermitian
        (thermalCutoffMat_trace ht N) (isHermitian_smul_real lam (isHermitian_truncPosMat N)) cq,
      quantumVariance_smul]
  have hVP : ∀ N, quantumVariance (ρN N) (PN N) =
      (lam⁻¹) ^ 2 * quantumVariance (thermalCutoffMat N t) (truncMomMat N) := fun N ↦ by
    dsimp only [ρN, PN]
    rw [quantumVariance_unitary_conj (hWW N) (hW' N),
      quantumVariance_add_smul_one (thermalCutoffMat_posSemidef ht N).isHermitian
        (thermalCutoffMat_trace ht N) (isHermitian_smul_real lam⁻¹ (isHermitian_truncMomMat N)) cp,
      quantumVariance_smul]
  have hcomm_eq : ∀ N, (ρN N * (QN N * PN N - PN N * QN N)).trace =
      (thermalCutoffMat N t * (truncPosMat N * truncMomMat N -
        truncMomMat N * truncPosMat N)).trace := fun N ↦ by
    dsimp only [ρN, QN, PN]
    rw [trace_comm_unitary_conj (hW' N), show ((lam : ℂ) • truncPosMat N + (cq : ℂ) • 1) *
        (((lam⁻¹ : ℝ) : ℂ) • truncMomMat N + (cp : ℂ) • 1) -
        (((lam⁻¹ : ℝ) : ℂ) • truncMomMat N + (cp : ℂ) • 1) *
        ((lam : ℂ) • truncPosMat N + (cq : ℂ) • 1) =
        truncPosMat N * truncMomMat N - truncMomMat N * truncPosMat N by
      have hl : (lam : ℂ) * ((lam⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hlam
      have hl' : ((lam⁻¹ : ℝ) : ℂ) * (lam : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hlam
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, smul_add, smul_smul, hl, hl', one_smul]
      rw [mul_comm (lam : ℂ) (cp : ℂ), mul_comm (cq : ℂ) ((lam⁻¹ : ℝ) : ℂ),
        mul_comm (cq : ℂ) (cp : ℂ)]
      abel]
  obtain ⟨hTq, hTp, hTc⟩ := tendsto_luoUncertainty_and_comm_thermalCutoffMat ht
  obtain ⟨hVq_t, hVp_t⟩ := tendsto_quantumVariance_thermalCutoffMat ht
  have hLuo_prod : Tendsto (fun N ↦ luoUncertainty (ρN N) (QN N) *
      luoUncertainty (ρN N) (PN N)) atTop (𝓝 (1 / 4 : ℝ)) := by
    have heq : (fun N ↦ luoUncertainty (ρN N) (QN N) * luoUncertainty (ρN N) (PN N)) =
        fun N ↦ luoUncertainty (thermalCutoffMat N t) (truncPosMat N) *
          luoUncertainty (thermalCutoffMat N t) (truncMomMat N) := by
      ext N; rw [hUQ N, hUP N]; linear_combination
        (luoUncertainty (thermalCutoffMat N t) (truncPosMat N) *
          luoUncertainty (thermalCutoffMat N t) (truncMomMat N)) * hlam_sq
    rw [heq]; convert hTq.mul hTp using 2; norm_num
  have hComm_prod : Tendsto (fun N ↦ (1 / 4 : ℝ) *
      ‖(ρN N * (QN N * PN N - PN N * QN N)).trace‖ ^ 2) atTop (𝓝 (1 / 4 : ℝ)) := by
    simp_rw [hcomm_eq]; simpa using (tendsto_const_nhds.mul (hTc.pow 2))
  have hHeis_prod : Tendsto (fun N ↦ Real.sqrt (quantumVariance (ρN N) (QN N)) *
      Real.sqrt (quantumVariance (ρN N) (PN N))) atTop
      (𝓝 ((1 + t ^ 2) / (2 * (1 - t ^ 2)))) := by
    have heq : (fun N ↦ Real.sqrt (quantumVariance (ρN N) (QN N)) *
        Real.sqrt (quantumVariance (ρN N) (PN N))) =
        fun N ↦ Real.sqrt (quantumVariance (thermalCutoffMat N t) (truncPosMat N)) *
          Real.sqrt (quantumVariance (thermalCutoffMat N t) (truncMomMat N)) := by
      ext N
      rw [hVQ N, hVP N, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_mul (sq_nonneg lam⁻¹),
        Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
      linear_combination (Real.sqrt (quantumVariance (thermalCutoffMat N t) (truncPosMat N)) *
        Real.sqrt (quantumVariance (thermalCutoffMat N t) (truncMomMat N))) * hlam_abs
    rw [heq]
    have hVnonneg : 0 ≤ (1 + t ^ 2) / (2 * (1 - t ^ 2)) := by
      have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      positivity
    simpa [Real.mul_self_sqrt hVnonneg] using hVq_t.sqrt.mul hVp_t.sqrt
  have ht2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  refine ⟨fun N ↦ ⟨hρ_psd N, hρ_tr N, hQ_herm N, hP_herm N,
      luo_uncertainty_relation (hρ_psd N) (hρ_tr N) (hQ_herm N) (hP_herm N)⟩,
    hLuo_prod, hComm_prod, hHeis_prod, ?_, ?_⟩
  · exact ⟨fun ht0 ↦ by subst ht0; norm_num, fun hEq ↦ sq_eq_zero_iff.mp <| by
      rw [div_eq_iff (by positivity)] at hEq; linarith⟩
  · intro _; rw [lt_div_iff₀ (by positivity)]; nlinarith [ht.2]

/-- Non-Gaussian Fock number-state counterexample (`[FLZ20]` converse illustration): on any cutoff
$N \ge 2$, the pure first excited state $\rho = |1\rangle\langle 1|$ satisfies
$\frac{1}{4}\|\mathrm{Tr}(\rho [Q_N, P_N])\|^2 = \frac{1}{4}$ while
$U(\rho, Q_N) U(\rho, P_N) = \frac{9}{4} > \frac{1}{4}$. -/
theorem fockNumberState_luo_strict_gap_fin1 (N : ℕ) (hN : 2 ≤ N) :
    let i1 : Fin (N + 1) := ⟨1, by omega⟩
    let ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.diagonal (Pi.single i1 (1 : ℂ))
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ * ρ = ρ ∧
    (1 / 4 : ℝ) * ‖(ρ * (truncPosMat N * truncMomMat N -
        truncMomMat N * truncPosMat N)).trace‖ ^ 2 = 1 / 4 ∧
    luoUncertainty ρ (truncPosMat N) * luoUncertainty ρ (truncMomMat N) = 9 / 4 := by
  intro i1 ρ
  have hρ_psd : ρ.PosSemidef := PosSemidef.diagonal fun k ↦ by
    by_cases hk : k = i1 <;> simp [hk]
  have hρ_tr : ρ.trace = 1 := by simp [ρ, trace_diagonal]
  have hρ_pure : ρ * ρ = ρ := by
    rw [diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab; by_cases ha : a = i1 <;> simp [ρ, Pi.single_apply, ha]
    · simp [ρ, hab]
  have hpos := diag_tridiag_mul_self N ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ)
    invSqrt2_sq_C (truncPosMat N) (truncPosMat_apply N)
  have hmom := diag_tridiag_mul_self N (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
    (-(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) invSqrt2I_mul_neg_C (truncMomMat N)
    (truncMomMat_apply N)
  have htr_diag : ∀ A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ, (ρ * A).trace = A i1 i1 := fun A ↦ by
    simp_rw [ρ, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    rw [Finset.sum_eq_single i1]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  have hVQ : quantumVariance ρ (truncPosMat N) = 3 / 2 := by
    rw [quantumVariance_def, htr_diag, htr_diag, hpos.1 i1, hpos.2 i1]
    simp [i1, show (1 : ℕ) < N by omega]; norm_num
  have hVP : quantumVariance ρ (truncMomMat N) = 3 / 2 := by
    rw [quantumVariance_def, htr_diag, htr_diag, hmom.1 i1, hmom.2 i1]
    simp [i1, show (1 : ℕ) < N by omega]; norm_num
  have hIQ : wignerYanaseSkewInfo ρ (truncPosMat N) = 3 / 2 :=
    (wignerYanaseSkewInfo_eq_quantumVariance_of_pure hρ_psd hρ_tr hρ_pure
      (isHermitian_truncPosMat N)).trans hVQ
  have hIP : wignerYanaseSkewInfo ρ (truncMomMat N) = 3 / 2 :=
    (wignerYanaseSkewInfo_eq_quantumVariance_of_pure hρ_psd hρ_tr hρ_pure
      (isHermitian_truncMomMat N)).trans hVP
  have hcomm : (ρ * (truncPosMat N * truncMomMat N - truncMomMat N * truncPosMat N)).trace =
      Complex.I := by
    rw [htr_diag, diag_truncPos_comm_truncMom]; simp [i1, show (1 : ℕ) < N by omega]
  refine ⟨hρ_psd, hρ_tr, hρ_pure, by rw [hcomm, Complex.norm_I]; norm_num, ?_⟩
  rw [luoUncertainty_def, luoUncertainty_def, hVQ, hIQ, hVP, hIP,
    show (3 / 2 : ℝ) ^ 2 - (3 / 2 - 3 / 2) ^ 2 = (3 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

end ThermalGaussianSaturation

end Papers.arxiv_2205_04080
