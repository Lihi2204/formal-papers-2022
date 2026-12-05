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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2201_08068.PrecodingDetection
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic

/-!
# Low-Correlated SINR Asymptotics, Spectral Efficiency Simplifications, and Equal Power Optimality

Formalization of Sections 3.3–3.5 and 4.1 (Lemma 6, Theorem 7, Equations (26)–(37), and
Theorem 8 with Remark 4) of Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Dmitrii Minenkov, and
Daniil Yudakov, *"Power Allocation Algorithms for Massive MIMO Systems with Multi-Antenna Users"*
(`arXiv:2201.08068v4`).

## Source correspondence

- Eq. (18) (`\label{eq:singular_channel}`, `interacttfssample.tex:473-475`):
  `mul_mimoBasePrecodingRZF_sub_one_sub_smul_isBigO_sq`
- Lemma 6 (`\label{lemma:singular_channel}`, `interacttfssample.tex:469-479`):
  `detectionConjugate_mul_H_mul_rzf_isBigO_sq`
- Theorem 7 (`\label{SINR layer}`, `interacttfssample.tex:482-493`):
  `mimoSymbolSINR_conjugate_isEquivalent`
- Eqs. (21) & (24) (`\label{SU SINR}`, `\label{sinr_zf}`, `interacttfssample.tex:528-558`):
  `mimoSymbolSINR_zf_conjugate_eq`, `mimoEffectiveSINRGeom_zf_conjugate_eq`,
  `mimoEffectiveSINRGeom_conjugate_isEquivalent`
- Eqs. (22)–(23) (`\label{SE_geom1}`, `\label{SE_geom2}`, `interacttfssample.tex:541-567`):
  `logb_one_add_sub_logb_isBigO_inv`, `mimoSpectralEfficiency_sub_leading_isBigO`,
  `sum_mul_logb_mimoSingleUserEffectiveSINR_eq`
- Eq. (25), Theorem 8 & Remark 4 (`\label{eq_pa}`, `interacttfssample.tex:584-605`):
  `mimoEqualPowerAllocation`, `isTotalPowerFeasible_mimoEqualPowerAllocation`,
  `mimoColNormSq_mimoEqualPowerAllocation`, `prod_colPower_le_of_isTotalPowerFeasible`,
  `sum_logb_le_mimoEqualPowerAllocation`, `sum_logb_eq_mimoEqualPowerAllocation_iff`,
  `sum_logb_lt_mimoEqualPowerAllocation_of_ne`,
  `tendsto_mimoSpectralEfficiency_diff_mimoEqualPowerAllocation`,
  `eventually_mimoSpectralEfficiency_lt_mimoEqualPowerAllocation`
-/

public section

open Filter Asymptotics
open scoped Matrix BigOperators Topology Matrix.Norms.Frobenius

namespace Papers.arxiv_2201_08068

/-! ### 1. Low-Correlated Users and Second-Order RZF Expansion (Section 3.3) -/

private lemma blockDiag_power_inv_eq {K : ℕ} {L : Fin K → ℕ}
    {p : (Σ k : Fin K, Fin (L k)) → ℝ} (hp : ∀ i, 0 < p i) :
    Matrix.blockDiagonal' (fun k : Fin K ↦ (mimoPowerMatrix (fun l : Fin (L k) ↦ p ⟨k, l⟩))⁻¹) =
      (mimoPowerMatrix p)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  have hBD : mimoPowerMatrix p =
      Matrix.blockDiagonal' (fun k : Fin K ↦ mimoPowerMatrix (fun l : Fin (L k) ↦ p ⟨k, l⟩)) := by
    simp only [mimoPowerMatrix_def]
    exact (Matrix.blockDiagonal'_diagonal (fun k l ↦ (Real.sqrt (p ⟨k, l⟩) : ℂ))).symm
  rw [hBD, ← Matrix.blockDiagonal'_mul]
  simp_rw [fun k ↦ Matrix.nonsing_inv_mul _ (isUnit_det_mimoPowerMatrix fun l ↦ hp ⟨k, l⟩)]
  exact Matrix.blockDiagonal'_one

/-- Second-order asymptotic expansion $\bm V(\lambda) \bm W'_{\mathrm{RZF}}(\lambda) =
(1 - \lambda)\bm I + \mathcal{O}(\lambda^2)$ as $\lambda \to 0^+$ when
$\|\bm V(\lambda) \bm V(\lambda)^{\mathrm{H}} - \bm I\| = \mathcal{O}(\lambda)$. -/
theorem mul_mimoBasePrecodingRZF_sub_one_sub_smul_isBigO_sq
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ} {V : ℝ → Matrix ιL (Fin T) ℂ}
    (hC : (fun lam : ℝ ↦ V lam * (V lam)ᴴ - 1) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam)) :
    (fun lam : ℝ ↦ V lam * mimoBasePrecodingRZF (V lam) (lam : ℂ) -
        ((1 - (lam : ℂ)) • (1 : Matrix ιL ιL ℂ)))
      =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ 2) := by
  let A : ℝ → Matrix ιL ιL ℂ := fun lam ↦ V lam * (V lam)ᴴ + (lam : ℂ) • 1
  have hId0 : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hGram : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hSub0 : Tendsto (fun lam : ℝ ↦ V lam * (V lam)ᴴ - 1) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hC.trans_tendsto hId0
    have hM1 : Tendsto (fun lam : ℝ ↦ V lam * (V lam)ᴴ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa only [sub_add_cancel, zero_add] using
        hSub0.add (tendsto_const_nhds (x := (1 : Matrix ιL ιL ℂ)))
    have hLam0 : Tendsto (fun lam : ℝ ↦ (lam : ℂ) • (1 : Matrix ιL ιL ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Complex.ofReal_zero, zero_smul] using
        (Complex.continuous_ofReal.tendsto 0 |>.mono_left nhdsWithin_le_nhds).smul_const
          (1 : Matrix ιL ιL ℂ)
    simpa only [A, add_zero] using hM1.add hLam0
  have hDet : Tendsto (fun lam : ℝ ↦ (A lam).det) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa only [Function.comp_def, id_eq, Matrix.det_one] using
      (continuous_id.matrix_det.tendsto (1 : Matrix ιL ιL ℂ)).comp hGram
  have hEv :
      (fun lam : ℝ ↦ V lam * mimoBasePrecodingRZF (V lam) (lam : ℂ) - ((1 - (lam : ℂ)) • 1))
        =ᶠ[𝓝[>] (0 : ℝ)]
      (fun lam : ℝ ↦ ((lam : ℂ) • ((V lam * (V lam)ᴴ - 1) + (lam : ℂ) • 1)) * (A lam)⁻¹) := by
    filter_upwards [(hDet.eventually_ne one_ne_zero).mono fun _ h ↦ isUnit_iff_ne_zero.mpr h]
      with lam hUnit
    rw [mimoBasePrecodingRZF_def, ← Matrix.mul_assoc]
    have hId : (V lam * (V lam)ᴴ * (A lam)⁻¹ - (1 - (lam : ℂ)) • 1) * A lam =
        (lam : ℂ) • ((V lam * (V lam)ᴴ - 1) + (lam : ℂ) • 1) := by
      rw [sub_mul, (A lam).nonsing_inv_mul_cancel_right _ hUnit, Matrix.smul_mul, Matrix.one_mul]
      ext i j; simp only [A, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hCancel := congrArg (· * (A lam)⁻¹) hId
    dsimp only [A] at hCancel ⊢; rwa [Matrix.mul_nonsing_inv_cancel_right _ _ hUnit] at hCancel
  refine hEv.trans_isBigO ?_
  have hLam : (fun lam : ℝ ↦ (lam : ℂ)) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) :=
    isBigO_of_le _ fun lam ↦ by simp
  have hScaled : (fun lam : ℝ ↦ (lam : ℂ) • ((V lam * (V lam)ᴴ - 1) + (lam : ℂ) • 1))
      =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam * lam) := by
    have hLamMat : (fun lam : ℝ ↦ (lam : ℂ) • (1 : Matrix ιL ιL ℂ)) =O[𝓝[>] (0 : ℝ)]
        (fun lam : ℝ ↦ lam) := by
      simpa only [smul_eq_mul, mul_one] using hLam.smul (isBigO_const_one ℝ (1 : Matrix ιL ιL ℂ) _)
    simpa only [smul_eq_mul] using hLam.smul (hC.add hLamMat)
  have hInv : (fun lam : ℝ ↦ (A lam)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hContInv := continuousAt_matrix_inv (1 : Matrix ιL ιL ℂ) (by rw [Matrix.det_one]; simp)
    exact (show Tendsto (fun lam : ℝ ↦ (A lam)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1) by
      simpa only [Function.comp_def, inv_one] using hContInv.tendsto.comp hGram).isBigO_one ℝ
  simpa only [mul_one, sq] using hScaled.mul hInv

/-- Second-order post-detection expansion $\bm G^C(\lambda) \bm H(\lambda)
\bm W_{\mathrm{RZF}}(\lambda) = (1 - \lambda)\bm I + \mathcal{O}(\lambda^2)$ as $\lambda \to 0^+$
for RZF precoding with $p_i > 0$ and $\|\widetilde{\bm C}(\lambda)\| = \mathcal{O}(\lambda)$. -/
theorem detectionConjugate_mul_H_mul_rzf_isBigO_sq
    {K T : ℕ} {R L : Fin K → ℕ}
    (d : ℝ → MimoChannelDecomposition K T R) (hL : ∀ k : Fin K, L k ≤ R k)
    {p : (Σ k : Fin K, Fin (L k)) → ℝ} (hp : ∀ i, 0 < p i)
    (hC : (fun lam : ℝ ↦ (d lam).tildeC hL) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam)) :
    (fun lam : ℝ ↦
      (d lam).detectionConjugate hL (fun k ↦ mimoPowerMatrix (fun l ↦ p ⟨k, l⟩)) * (d lam).H *
        mimoPrecodingRZF ((d lam).tildeV hL) (lam : ℂ) (mimoPowerMatrix p) -
        ((1 - (lam : ℂ)) • (1 : Matrix (Σ k : Fin K, Fin (L k)) (Σ k : Fin K, Fin (L k)) ℂ)))
      =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ 2) := by
  let P := mimoPowerMatrix p
  have hBase := mul_mimoBasePrecodingRZF_sub_one_sub_smul_isBigO_sq (by
    simpa only [MimoChannelDecomposition.tildeC_def] using hC)
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ (isUnit_det_mimoPowerMatrix hp)
  have hConj : ∀ lam : ℝ,
      (d lam).detectionConjugate hL (fun k ↦ mimoPowerMatrix (fun l ↦ p ⟨k, l⟩)) * (d lam).H *
        mimoPrecodingRZF ((d lam).tildeV hL) (lam : ℂ) P - ((1 - (lam : ℂ)) • 1) =
      P⁻¹ * ((d lam).tildeV hL *
        mimoBasePrecodingRZF ((d lam).tildeV hL) (lam : ℂ) - ((1 - (lam : ℂ)) • 1)) * P := by
    intro lam
    rw [(d lam).detectionConjugate_mul_H hL, blockDiag_power_inv_eq hp, mimoPrecodingRZF_def,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_assoc, Matrix.mul_assoc, hPinvP]; simp only [P, Matrix.mul_assoc]
  rw [show (fun lam : ℝ ↦
      (d lam).detectionConjugate hL (fun k ↦ mimoPowerMatrix (fun l ↦ p ⟨k, l⟩)) * (d lam).H *
        mimoPrecodingRZF ((d lam).tildeV hL) (lam : ℂ) (mimoPowerMatrix p) - ((1 - (lam : ℂ)) • 1))
      = fun lam : ℝ ↦ P⁻¹ * ((d lam).tildeV hL *
        mimoBasePrecodingRZF ((d lam).tildeV hL) (lam : ℂ) - ((1 - (lam : ℂ)) • 1)) * P
    from funext hConj]
  simpa only [one_mul, mul_one, P] using
    ((isBigO_const_one ℝ P⁻¹ _).mul hBase).mul (isBigO_const_one ℝ P _)

/-! ### 2. Per-Layer, Effective SINR, and Zero-Forcing Identities (Sections 3.3–3.5) -/

section FixedChannel
variable {K T : ℕ} {R L : Fin K → ℕ}
variable (d : MimoChannelDecomposition K T R) (hL : ∀ k : Fin K, L k ≤ R k)

private lemma conjugate_layerCoupling_eq {p : (Σ k : Fin K, Fin (L k)) → ℝ} (hp : ∀ i, 0 < p i)
    (W : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ)
    (k : Fin K) (l : Fin (L k)) (i : Σ k' : Fin K, Fin (L k')) :
    mimoLayerCoupling (d.user k).H W
        ((d.user k).detectionConjugate (hL k) (mimoPowerMatrix (fun j ↦ p ⟨k, j⟩)) l) i =
      ((mimoPowerMatrix p)⁻¹ * (d.tildeV hL * W)) ⟨k, l⟩ i := by
  rw [mimoLayerCoupling_blockDiagonal'_eq (fun k' ↦ (d.user k').H)
    (fun k' ↦ (d.user k').detectionConjugate (hL k') (mimoPowerMatrix (fun j ↦ p ⟨k', j⟩))),
    ← d.H_def, ← d.detectionConjugate_def hL, d.detectionConjugate_mul_H hL,
    blockDiag_power_inv_eq hp, Matrix.mul_assoc]

private lemma singleUserEffectiveSINR_eq_rpow_prod {p : (Σ k : Fin K, Fin (L k)) → ℝ}
    (hp : ∀ i, 0 < p i) {sigmaSq : ℝ} (hSig : 0 < sigmaSq) (k : Fin K) (hLk : 0 < L k) :
    mimoSingleUserEffectiveSINR (fun l ↦ (d.user k).s (Fin.castLE (hL k) l))
        (fun l ↦ p ⟨k, l⟩) sigmaSq =
      (∏ l : Fin (L k),
        (p ⟨k, l⟩ * ((d.user k).s (Fin.castLE (hL k) l)) ^ 2 / sigmaSq)) ^ (1 / (L k : ℝ)) := by
  rw [mimoSingleUserEffectiveSINR_def]
  have hRewrite :
      (∏ l : Fin (L k), (p ⟨k, l⟩ * ((d.user k).s (Fin.castLE (hL k) l)) ^ 2 / sigmaSq)) =
        (∏ l : Fin (L k), (((d.user k).s (Fin.castLE (hL k) l)) ^ 2 * p ⟨k, l⟩)) /
          sigmaSq ^ L k := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact congrArg (· / _) (Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _)
  rw [hRewrite, Real.div_rpow (Finset.prod_nonneg fun l _ ↦
    mul_nonneg (sq_nonneg _) (hp ⟨k, l⟩).le) (pow_nonneg hSig.le _),
    ← Real.rpow_natCast sigmaSq (L k), ← Real.rpow_mul hSig.le,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hLk.ne'), Real.rpow_one, one_div_mul_eq_div]

/-- Asymptotic per-layer SINR equivalence $\mathrm{SINR}_l(\bm W(\lambda), \bm H_k,
\bm g_l^C, \lambda P) \sim p_l s_l^2 / (\lambda P)$ as $\lambda = \sigma^2 / P \to 0^+$ under
Conjugate Detection whenever $\widetilde{\bm V} \bm W(\lambda) = \bm P + \mathcal{O}(\lambda)$. -/
theorem mimoSymbolSINR_conjugate_isEquivalent
    {p : (Σ k : Fin K, Fin (L k)) → ℝ} (hp : ∀ i, 0 < p i)
    {P_tot : ℝ} (hP : 0 < P_tot) {W : ℝ → Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ}
    (hW : (fun lam : ℝ ↦ d.tildeV hL * W lam - mimoPowerMatrix p) =O[𝓝[>] (0 : ℝ)]
      (fun lam : ℝ ↦ lam))
    (k : Fin K) (l : Fin (L k)) :
    (fun lam : ℝ ↦ mimoSymbolSINR (W lam) (d.user k).H
        ((d.user k).detectionConjugate (hL k) (mimoPowerMatrix (fun j ↦ p ⟨k, j⟩)) l)
        (lam * P_tot) ⟨k, l⟩)
      ~[𝓝[>] (0 : ℝ)]
    (fun lam : ℝ ↦ p ⟨k, l⟩ * ((d.user k).s (Fin.castLE (hL k) l)) ^ 2 / (lam * P_tot)) := by
  let idx : Σ k', Fin (L k') := ⟨k, l⟩
  let s_kl : ℝ := (d.user k).s (Fin.castLE (hL k) l)
  let E : ℝ → Matrix (Σ k', Fin (L k')) (Σ k', Fin (L k')) ℂ :=
    fun lam ↦ (mimoPowerMatrix p)⁻¹ * (d.tildeV hL * W lam)
  have hE_sub : (fun lam : ℝ ↦ E lam - 1) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) := by
    have hPinvP := Matrix.nonsing_inv_mul _ (isUnit_det_mimoPowerMatrix hp)
    rw [show (fun lam : ℝ ↦ E lam - 1) =
        fun lam : ℝ ↦ (mimoPowerMatrix p)⁻¹ * (d.tildeV hL * W lam - mimoPowerMatrix p) by
      ext lam i j; simp only [E, Matrix.mul_sub, hPinvP]]
    simpa only [one_mul] using (isBigO_const_one ℝ (mimoPowerMatrix p)⁻¹ _).mul hW
  have hEntryO : ∀ i, (fun lam : ℝ ↦ (E lam - 1) idx i) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) :=
    fun i ↦ (isBigO_of_le _ fun lam ↦ Matrix.norm_apply_le_frobenius_norm _ idx i).trans hE_sub
  have hId0 : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hDiagTendsto :
      Tendsto (fun lam : ℝ ↦ Complex.normSq (E lam idx idx)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hSub0 : Tendsto (fun lam : ℝ ↦ E lam idx idx - 1) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa only [Matrix.sub_apply, Matrix.one_apply_eq] using (hEntryO idx).trans_tendsto hId0
    have hE1 : Tendsto (fun lam : ℝ ↦ E lam idx idx) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
      simpa only [sub_add_cancel, zero_add] using hSub0.add (tendsto_const_nhds (x := (1 : ℂ)))
    simpa only [Function.comp_def, map_one] using (Complex.continuous_normSq.tendsto 1).comp hE1
  have hSumSq : (fun lam : ℝ ↦ ∑ i ∈ Finset.univ.erase idx, Complex.normSq (E lam idx i))
      =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ 2) := by
    refine (IsBigO.sum (s := Finset.univ.erase idx) fun i hi ↦ ?_).congr_left
      fun lam ↦ Finset.sum_apply lam _ _
    have hEntry : (fun lam : ℝ ↦ E lam idx i) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) := by
      simpa only [Matrix.sub_apply, Matrix.one_apply_ne (Finset.ne_of_mem_erase hi).symm,
        sub_zero] using hEntryO i
    simpa only [Complex.normSq_eq_norm_sq, sq] using hEntry.norm_left.mul hEntry.norm_left
  have hDen : Tendsto (fun lam : ℝ ↦ (p idx * s_kl ^ 2 / P_tot) *
      ((∑ i ∈ Finset.univ.erase idx, Complex.normSq (E lam idx i)) / lam) + 1)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hLittle : (fun lam : ℝ ↦ ∑ i ∈ Finset.univ.erase idx, Complex.normSq (E lam idx i))
        =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) := hSumSq.trans_isLittleO (by
      simpa only [sq, mul_one] using
        (isBigO_refl (fun lam : ℝ ↦ lam) _).mul_isLittleO ((isLittleO_one_iff ℝ).mpr hId0))
    have h0 : Tendsto (fun lam : ℝ ↦ (p idx * s_kl ^ 2 / P_tot) *
        ((∑ i ∈ Finset.univ.erase idx, Complex.normSq (E lam idx i)) / lam))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using hLittle.tendsto_div_nhds_zero.const_mul (p idx * s_kl ^ 2 / P_tot)
    simpa only [zero_add] using h0.add (tendsto_const_nhds (x := (1 : ℝ)))
  refine isEquivalent_of_tendsto_one (Tendsto.congr' ?_
    (by simpa only [Pi.div_def, div_one] using hDiagTendsto.div hDen one_ne_zero))
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  symm
  change mimoSymbolSINR (W lam) (d.user k).H
      ((d.user k).detectionConjugate (hL k) (mimoPowerMatrix (fun j ↦ p ⟨k, j⟩)) l)
      (lam * P_tot) idx / (p idx * s_kl ^ 2 / (lam * P_tot)) = _
  rw [mimoSymbolSINR_def,
    (d.user k).mimoVecNormSq_detectionConjugate_row (hL k) (fun j ↦ hp ⟨k, j⟩) l]
  simp_rw [conjugate_layerCoupling_eq d hL hp (W lam) k l]
  have h1 := hlam.ne'; have h2 := hP.ne'; have h3 := (hp ⟨k, l⟩).ne'
  have h4 := ((d.user k).s_pos (Fin.castLE (hL k) l)).ne'
  dsimp only [E, idx, s_kl]; field_simp

/-- Asymptotic equivalence of user $k$'s geometric-mean Effective SINR to
`mimoSingleUserEffectiveSINR` as $\lambda = \sigma^2 / P \to 0^+$ under Conjugate Detection. -/
theorem mimoEffectiveSINRGeom_conjugate_isEquivalent
    {p : (Σ k : Fin K, Fin (L k)) → ℝ} (hp : ∀ i, 0 < p i)
    {P_tot : ℝ} (hP : 0 < P_tot) {W : ℝ → Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ}
    (hW : (fun lam : ℝ ↦ d.tildeV hL * W lam - mimoPowerMatrix p) =O[𝓝[>] (0 : ℝ)]
      (fun lam : ℝ ↦ lam))
    (k : Fin K) (hLk : 0 < L k) :
    (fun lam : ℝ ↦ mimoEffectiveSINRGeom (Finset.univ : Finset (Fin (L k)))
        (fun l ↦ mimoSymbolSINR (W lam) (d.user k).H
          ((d.user k).detectionConjugate (hL k) (mimoPowerMatrix (fun j ↦ p ⟨k, j⟩)) l)
          (lam * P_tot) ⟨k, l⟩))
      ~[𝓝[>] (0 : ℝ)]
    (fun lam : ℝ ↦ mimoSingleUserEffectiveSINR
      (fun l ↦ (d.user k).s (Fin.castLE (hL k) l)) (fun l ↦ p ⟨k, l⟩) (lam * P_tot)) := by
  let f : ℝ → Fin (L k) → ℝ := fun lam l ↦ mimoSymbolSINR (W lam) (d.user k).H
    ((d.user k).detectionConjugate (hL k) (mimoPowerMatrix (fun j ↦ p ⟨k, j⟩)) l)
    (lam * P_tot) ⟨k, l⟩
  let g : ℝ → Fin (L k) → ℝ := fun lam l ↦
    p ⟨k, l⟩ * ((d.user k).s (Fin.castLE (hL k) l)) ^ 2 / (lam * P_tot)
  have hProdTendsto : Tendsto (fun lam : ℝ ↦ (∏ l, f lam l) / (∏ l, g lam l))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp (IsEquivalent.finsetProd fun l _ ↦
      mimoSymbolSINR_conjugate_isEquivalent d hL hp hP hW k l)
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    exact ne_of_gt (Finset.prod_pos fun l _ ↦
      div_pos (mul_pos (hp ⟨k, l⟩) (sq_pos_of_pos ((d.user k).s_pos _))) (mul_pos hlam hP))
  have hRpow : Tendsto (fun lam : ℝ ↦ ((∏ l, f lam l) / (∏ l, g lam l)) ^ (1 / (L k : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hMul : Tendsto (fun lam ↦ Real.log ((∏ l, f lam l) / (∏ l, g lam l)) * (1 / (L k : ℝ)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one, zero_mul] using
        ((Real.continuousAt_log one_ne_zero).tendsto.comp hProdTendsto).mul_const (1 / (L k : ℝ))
    refine Tendsto.congr' ?_ (show Tendsto (fun lam ↦ Real.exp
        (Real.log ((∏ l, f lam l) / (∏ l, g lam l)) * (1 / (L k : ℝ)))) (𝓝[>] (0 : ℝ)) (𝓝 1) by
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hMul)
    filter_upwards [hProdTendsto.eventually_const_lt zero_lt_one] with lam hPos
    exact (Real.rpow_def_of_pos hPos _).symm
  refine isEquivalent_of_tendsto_one (Tendsto.congr' ?_ hRpow)
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  have hSigPos : 0 < lam * P_tot := mul_pos hlam hP
  have hNonneg : ∀ l, 0 ≤ f lam l := fun l ↦ by
    dsimp only [f]; rw [mimoSymbolSINR_def]
    exact div_nonneg (Complex.normSq_nonneg _) (add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      (mul_nonneg hSigPos.le (mimoVecNormSq_nonneg _)))
  rw [show ((fun lam ↦ mimoEffectiveSINRGeom Finset.univ (f lam)) / _) lam =
    mimoEffectiveSINRGeom Finset.univ (f lam) / _ from rfl,
    mimoEffectiveSINRGeom_def, Finset.card_univ, Fintype.card_fin,
    singleUserEffectiveSINR_eq_rpow_prod d hL hp hSigPos k hLk,
    Real.div_rpow (Finset.prod_nonneg fun l _ ↦ hNonneg l) (Finset.prod_nonneg fun l _ ↦
      div_nonneg (mul_nonneg (hp ⟨k, l⟩).le (sq_nonneg _)) hSigPos.le)]

/-- Exact per-layer SINR identity $\mathrm{SINR}_l(\bm W_{\mathrm{ZF}}, \bm H_k, \bm g_l^C,
\sigma^2) = p_l s_l^2 / \sigma^2$ under Zero-Forcing precoding and Conjugate Detection. -/
theorem mimoSymbolSINR_zf_conjugate_eq (hV : IsUnit ((d.tildeV hL) * (d.tildeV hL)ᴴ).det)
    {p : (Σ k : Fin K, Fin (L k)) → ℝ} (hp : ∀ i, 0 < p i)
    {sigmaSq : ℝ} (hSig : 0 < sigmaSq) (k : Fin K) (l : Fin (L k)) :
    mimoSymbolSINR (mimoPrecodingZF (d.tildeV hL) (mimoPowerMatrix p)) (d.user k).H
        ((d.user k).detectionConjugate (hL k) (mimoPowerMatrix (fun j ↦ p ⟨k, j⟩)) l)
        sigmaSq ⟨k, l⟩ =
      p ⟨k, l⟩ * ((d.user k).s (Fin.castLE (hL k) l)) ^ 2 / sigmaSq := by
  rw [mimoSymbolSINR_def]
  simp_rw [conjugate_layerCoupling_eq d hL hp
    (mimoPrecodingZF (d.tildeV hL) (mimoPowerMatrix p)) k l]
  rw [mul_mimoPrecodingZF hV (mimoPowerMatrix p),
    Matrix.nonsing_inv_mul _ (isUnit_det_mimoPowerMatrix hp),
    (d.user k).mimoVecNormSq_detectionConjugate_row (hL k) (fun j ↦ hp ⟨k, j⟩) l,
    Finset.sum_eq_zero fun i hi ↦ by simp [Matrix.one_apply_ne (Finset.ne_of_mem_erase hi).symm],
    zero_add, Matrix.one_apply_eq, map_one]
  have hs := ((d.user k).s_pos (Fin.castLE (hL k) l)).ne'; have hp' := (hp ⟨k, l⟩).ne'
  have hSig' := hSig.ne'; field_simp

/-- Exact reduction of user $k$'s geometric-mean Effective SINR to `mimoSingleUserEffectiveSINR`
under Zero-Forcing precoding and Conjugate Detection. -/
theorem mimoEffectiveSINRGeom_zf_conjugate_eq (hV : IsUnit ((d.tildeV hL) * (d.tildeV hL)ᴴ).det)
    {p : (Σ k : Fin K, Fin (L k)) → ℝ} (hp : ∀ i, 0 < p i)
    {sigmaSq : ℝ} (hSig : 0 < sigmaSq) (k : Fin K) (hLk : 0 < L k) :
    mimoEffectiveSINRGeom (Finset.univ : Finset (Fin (L k)))
        (fun l ↦ mimoSymbolSINR (mimoPrecodingZF (d.tildeV hL) (mimoPowerMatrix p)) (d.user k).H
          ((d.user k).detectionConjugate (hL k) (mimoPowerMatrix (fun j ↦ p ⟨k, j⟩)) l)
          sigmaSq ⟨k, l⟩) =
      mimoSingleUserEffectiveSINR (fun l ↦ (d.user k).s (Fin.castLE (hL k) l))
        (fun l ↦ p ⟨k, l⟩) sigmaSq := by
  rw [mimoEffectiveSINRGeom_def, Finset.card_univ, Fintype.card_fin,
    singleUserEffectiveSINR_eq_rpow_prod d hL hp hSig k hLk]
  simp_rw [mimoSymbolSINR_zf_conjugate_eq d hL hV hp hSig k]

/-- Exact algebraic decomposition of the leading-order sum Spectral Efficiency under the
single-user geometric-mean Effective SINR model into channel gain, noise floor, and
$\log_2 \prod_{l=1}^L p_l$. -/
theorem sum_mul_logb_mimoSingleUserEffectiveSINR_eq (hLk : ∀ k : Fin K, 0 < L k)
    {p : (Σ k : Fin K, Fin (L k)) → ℝ} (hp : ∀ i, 0 < p i) {sigmaSq : ℝ} (hSig : 0 < sigmaSq) :
    (∑ k : Fin K, (L k : ℝ) * Real.logb 2 (mimoSingleUserEffectiveSINR
        (fun l ↦ (d.user k).s (Fin.castLE (hL k) l)) (fun l ↦ p ⟨k, l⟩) sigmaSq)) =
      (∑ k : Fin K, Real.logb 2 (∏ l : Fin (L k), ((d.user k).s (Fin.castLE (hL k) l)) ^ 2)) -
        (∑ k : Fin K, Real.logb 2 (∏ _l : Fin (L k), sigmaSq)) +
        Real.logb 2 (∏ i : (Σ k : Fin K, Fin (L k)), p i) := by
  have hPerUser : ∀ k : Fin K,
      (L k : ℝ) * Real.logb 2 (mimoSingleUserEffectiveSINR
        (fun l ↦ (d.user k).s (Fin.castLE (hL k) l)) (fun l ↦ p ⟨k, l⟩) sigmaSq) =
        Real.logb 2 (∏ l : Fin (L k), ((d.user k).s (Fin.castLE (hL k) l)) ^ 2) -
          Real.logb 2 (∏ _l : Fin (L k), sigmaSq) + Real.logb 2 (∏ l : Fin (L k), p ⟨k, l⟩) := by
    intro k; rw [mimoSingleUserEffectiveSINR_def]
    have hProdPos := Finset.prod_pos fun l (_ : l ∈ Finset.univ) ↦
      mul_pos (sq_pos_of_pos ((d.user k).s_pos (Fin.castLE (hL k) l))) (hp ⟨k, l⟩)
    rw [Real.logb_mul (one_div_ne_zero hSig.ne') (Real.rpow_pos_of_pos hProdPos _).ne',
      Real.logb_rpow_eq_mul_logb_of_pos hProdPos, mul_add, ← mul_assoc,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (hLk k).ne'), one_mul, one_div, Real.logb_inv,
      Finset.prod_mul_distrib,
      Real.logb_mul (Finset.prod_pos fun _ _ ↦ sq_pos_of_pos ((d.user k).s_pos _)).ne'
        (Finset.prod_pos fun l _ ↦ hp ⟨k, l⟩).ne',
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.logb_pow]
    ring
  simp_rw [hPerUser, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1; rw [Fintype.prod_sigma, Real.logb_prod]
  exact fun k _ ↦ (Finset.prod_pos fun l _ ↦ hp ⟨k, l⟩).ne'

end FixedChannel

/-- High-SNR base-2 logarithm expansion $\log_2(1 + x) - \log_2 x = \mathcal{O}(x^{-1})$ as
$x \to +\infty$. -/
theorem logb_one_add_sub_logb_isBigO_inv :
    (fun x : ℝ ↦ Real.logb 2 (1 + x) - Real.logb 2 x) =O[atTop] (fun x : ℝ ↦ x⁻¹) := by
  rw [isBigO_iff]; refine ⟨(Real.log 2)⁻¹, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hEq : Real.logb 2 (1 + x) - Real.logb 2 x = Real.log (1 + x⁻¹) / Real.log 2 := by
    rw [Real.logb, Real.logb, ← sub_div, ← Real.log_div (by linarith) hx.ne']
    congr 2; have hx_ne := hx.ne'; field_simp; ring
  have hUpper : Real.log (1 + x⁻¹) ≤ x⁻¹ := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x⁻¹)
  have hNN : 0 ≤ Real.log (1 + x⁻¹) := Real.log_nonneg (by linarith [inv_pos.mpr hx])
  rw [hEq, Real.norm_of_nonneg (div_nonneg hNN hlog2.le),
    Real.norm_of_nonneg (inv_pos.mpr hx).le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hUpper (inv_nonneg.mpr hlog2.le)

/-- High-SNR sum Spectral Efficiency expansion
$\mathrm{SE}(\lambda) - \sum_{k=1}^K L_k \log_2(\mathrm{SINR}_k^{\mathrm{eff}}(\lambda)) =
\mathcal{O}(\sum_{k=1}^K (\mathrm{SINR}_k^{\mathrm{eff}}(\lambda))^{-1})$. -/
theorem mimoSpectralEfficiency_sub_leading_isBigO
    {K : ℕ} (L : Fin K → ℕ) {sinrEff : ℝ → Fin K → ℝ} {flt : Filter ℝ}
    (hTop : ∀ k : Fin K, Tendsto (fun lam : ℝ ↦ sinrEff lam k) flt atTop) :
    (fun lam : ℝ ↦ mimoSpectralEfficiency L (sinrEff lam) -
        ∑ k : Fin K, (L k : ℝ) * Real.logb 2 (sinrEff lam k))
      =O[flt] (fun lam : ℝ ↦ ∑ k : Fin K, (sinrEff lam k)⁻¹) := by
  rw [show (fun lam : ℝ ↦ mimoSpectralEfficiency L (sinrEff lam) -
        ∑ k : Fin K, (L k : ℝ) * Real.logb 2 (sinrEff lam k)) = fun lam : ℝ ↦ ∑ k : Fin K,
        (L k : ℝ) * (Real.logb 2 (1 + sinrEff lam k) - Real.logb 2 (sinrEff lam k)) by
      ext lam; rw [mimoSpectralEfficiency_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm]
  have hAllPos : ∀ᶠ lam : ℝ in flt, ∀ j : Fin K, 0 < sinrEff lam j :=
    eventually_all.mpr fun j ↦ (hTop j).eventually_gt_atTop 0
  refine (IsBigO.sum (s := (Finset.univ : Finset (Fin K))) fun k _ ↦ ?_).congr_left
    fun lam ↦ Finset.sum_apply lam _ _
  have hComp : (fun lam : ℝ ↦ Real.logb 2 (1 + sinrEff lam k) - Real.logb 2 (sinrEff lam k))
      =O[flt] (fun lam : ℝ ↦ (sinrEff lam k)⁻¹) :=
    logb_one_add_sub_logb_isBigO_inv.comp_tendsto (hTop k)
  refine (hComp.const_mul_left (L k : ℝ)).trans (isBigO_iff.mpr ⟨1, ?_⟩)
  filter_upwards [hAllPos] with lam hPos
  rw [one_mul, Real.norm_of_nonneg (inv_nonneg.mpr (hPos k).le),
    Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (hPos j).le)]
  exact Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hPos j).le) (Finset.mem_univ k)

/-! ### 3. Equal Power Allocation under Total Power Constraint (Section 4.1) -/

section EqualPower
variable {T : ℕ} {ιL : Type*} [Fintype ιL]

/-- Equal transmit power allocation $p_l^{\mathrm{eq}} = (P / L) / \|\bm w'_l\|^2$ across all $L$
system layers for direction matrix $\bm W'$ and total transmit power $P$. -/
noncomputable def mimoEqualPowerAllocation (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (l : ιL) : ℝ :=
  (P_tot / (Fintype.card ιL : ℝ)) / mimoColNormSq W' l

theorem mimoEqualPowerAllocation_def (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (l : ιL) :
    mimoEqualPowerAllocation W' P_tot l =
      (P_tot / (Fintype.card ιL : ℝ)) / mimoColNormSq W' l := by rfl

@[simp, grind =]
theorem mimoEqualPowerAllocation_apply (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (l : ιL) :
    mimoEqualPowerAllocation W' P_tot l =
      (P_tot / (Fintype.card ιL : ℝ)) / mimoColNormSq W' l := by rfl

/-- Under `mimoEqualPowerAllocation`, every precoded column $\bm w_l = \sqrt{p_l^{\mathrm{eq}}}
\bm w'_l$ has equal squared Euclidean norm $\|\bm w_l\|^2 = P / L$. -/
theorem mimoColNormSq_mimoEqualPowerAllocation [DecidableEq ιL] {W' : Matrix (Fin T) ιL ℂ}
    {P_tot : ℝ} (hP : 0 ≤ P_tot) (hCol : ∀ l : ιL, 0 < mimoColNormSq W' l) (l : ιL) :
    mimoColNormSq (W' * mimoPowerMatrix (mimoEqualPowerAllocation W' P_tot)) l =
      P_tot / (Fintype.card ιL : ℝ) := by
  have hp_nn : 0 ≤ mimoEqualPowerAllocation W' P_tot l := by
    rw [mimoEqualPowerAllocation_def]
    exact div_nonneg (div_nonneg hP (Nat.cast_nonneg _)) (hCol l).le
  rw [mimoColNormSq_def, mimoPowerMatrix_def]
  have hTerm : ∀ t : Fin T, Complex.normSq ((W' * Matrix.diagonal
      (fun i ↦ (Real.sqrt (mimoEqualPowerAllocation W' P_tot i) : ℂ))) t l) =
      Complex.normSq (W' t l) * mimoEqualPowerAllocation W' P_tot l := fun t ↦ by
    rw [Matrix.mul_diagonal, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hp_nn]
  simp_rw [hTerm, ← Finset.sum_mul, ← mimoColNormSq_def, mimoEqualPowerAllocation_def,
    mul_div_cancel₀ _ (hCol l).ne']

variable [Nonempty ιL] {W' : Matrix (Fin T) ιL ℂ} {P_tot : ℝ}

theorem mimoEqualPowerAllocation_pos (hP : 0 < P_tot) (hCol : ∀ l : ιL, 0 < mimoColNormSq W' l)
    (l : ιL) : 0 < mimoEqualPowerAllocation W' P_tot l := by
  rw [mimoEqualPowerAllocation_def]
  exact div_pos (div_pos hP (Nat.cast_pos.mpr Fintype.card_pos)) (hCol l)

/-- Total Power Constraint feasibility of `mimoEqualPowerAllocation` for $P > 0$ and non-zero
columns of $\bm W'$. -/
theorem isTotalPowerFeasible_mimoEqualPowerAllocation (hP : 0 < P_tot)
    (hCol : ∀ l : ιL, 0 < mimoColNormSq W' l) :
    IsTotalPowerFeasible W' (mimoEqualPowerAllocation W' P_tot) P_tot := by
  rw [isTotalPowerFeasible_iff, mimoTotalPower_def]
  refine ⟨mimoEqualPowerAllocation_pos hP hCol, ?_⟩
  have hEach : ∀ l : ιL, mimoColNormSq W' l * mimoEqualPowerAllocation W' P_tot l =
      P_tot / (Fintype.card ιL : ℝ) :=
    fun l ↦ by rw [mimoEqualPowerAllocation_def, mul_div_cancel₀ _ (hCol l).ne']
  simp_rw [hEach]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

variable {p : ιL → ℝ}

private lemma sum_log_div_le_zero_of_isTotalPowerFeasible (hP : 0 < P_tot)
    (hCol : ∀ l : ιL, 0 < mimoColNormSq W' l) (hFeas : IsTotalPowerFeasible W' p P_tot) :
    (∑ l : ιL, Real.log (p l / mimoEqualPowerAllocation W' P_tot l)) ≤ 0 ∧
      ((∑ l : ιL, Real.log (p l / mimoEqualPowerAllocation W' P_tot l)) = 0 ↔
        p = mimoEqualPowerAllocation W' P_tot) := by
  obtain ⟨hp_pos, hTot⟩ := (isTotalPowerFeasible_iff W' p P_tot).mp hFeas
  let p_eq := mimoEqualPowerAllocation W' P_tot
  have hp_eq_pos := mimoEqualPowerAllocation_pos hP hCol
  have hCardPos : 0 < (Fintype.card ιL : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hRatioEq : ∀ l : ιL,
      p l / p_eq l = (mimoColNormSq W' l * p l) * ((Fintype.card ιL : ℝ) / P_tot) := fun l ↦ by
    dsimp only [p_eq]; rw [mimoEqualPowerAllocation_def]
    have h1 := (hCol l).ne'; have h2 := hP.ne'; have h3 := hCardPos.ne'; field_simp
  have hSumRatioLe : (∑ l : ιL, (p l / p_eq l - 1)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sub_nonpos]
    simp_rw [hRatioEq, ← Finset.sum_mul, ← mimoTotalPower_def]
    exact (mul_le_mul_of_nonneg_right hTot (div_pos hCardPos hP).le).trans_eq
      (mul_div_cancel₀ _ hP.ne')
  have hTermLe : ∀ l : ιL, Real.log (p l / p_eq l) ≤ p l / p_eq l - 1 := fun l ↦
    Real.log_le_sub_one_of_pos (div_pos (hp_pos l) (hp_eq_pos l))
  refine ⟨(Finset.sum_le_sum fun l _ ↦ hTermLe l).trans hSumRatioLe, ⟨fun hEqZero ↦ ?_, ?_⟩⟩
  · ext l; by_contra hne
    have hSumLt := Finset.sum_lt_sum (fun i _ ↦ hTermLe i) ⟨l, Finset.mem_univ l,
      Real.log_lt_sub_one_of_pos (div_pos (hp_pos l) (hp_eq_pos l))
        (fun hOne ↦ hne ((div_eq_one_iff_eq (hp_eq_pos l).ne').mp hOne))⟩
    linarith
  · rintro rfl
    exact Finset.sum_eq_zero fun l _ ↦ by rw [div_self (hp_eq_pos l).ne', Real.log_one]

private lemma sum_logb_sub_eq_sum_log_div (hP : 0 < P_tot)
    (hCol : ∀ l : ιL, 0 < mimoColNormSq W' l) (hp : ∀ l : ιL, 0 < p l) :
    (∑ l : ιL, Real.logb 2 (p l)) -
        (∑ l : ιL, Real.logb 2 (mimoEqualPowerAllocation W' P_tot l)) =
      (∑ l : ιL, Real.log (p l / mimoEqualPowerAllocation W' P_tot l)) / Real.log 2 := by
  have hp_eq_pos := mimoEqualPowerAllocation_pos hP hCol
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Real.logb_div (hp l).ne' (hp_eq_pos l).ne', Real.logb]

/-- Box-volume / AM-GM optimality under the Total Power Constraint: for any TPC-feasible $p$,
$\prod_{l=1}^L (\|\bm w'_l\|^2 p_l) \le (P / L)^L$, with equality iff $p = p^{\mathrm{eq}}$. -/
theorem prod_colPower_le_of_isTotalPowerFeasible (hP : 0 < P_tot)
    (hCol : ∀ l : ιL, 0 < mimoColNormSq W' l) (hFeas : IsTotalPowerFeasible W' p P_tot) :
    (∏ l : ιL, (mimoColNormSq W' l * p l)) ≤
        (P_tot / (Fintype.card ιL : ℝ)) ^ Fintype.card ιL ∧
      ((∏ l : ιL, (mimoColNormSq W' l * p l)) =
          (P_tot / (Fintype.card ιL : ℝ)) ^ Fintype.card ιL ↔
        p = mimoEqualPowerAllocation W' P_tot) := by
  obtain ⟨hp_pos, _⟩ := (isTotalPowerFeasible_iff W' p P_tot).mp hFeas
  obtain ⟨hLogLe, hLogEqIff⟩ := sum_log_div_le_zero_of_isTotalPowerFeasible hP hCol hFeas
  have hp_eq_pos := mimoEqualPowerAllocation_pos hP hCol
  have hRHS_pos : 0 < (P_tot / (Fintype.card ιL : ℝ)) ^ Fintype.card ιL :=
    pow_pos (div_pos hP (Nat.cast_pos.mpr Fintype.card_pos)) _
  have hDivPos : 0 < (∏ l : ιL, (mimoColNormSq W' l * p l)) /
      ((P_tot / (Fintype.card ιL : ℝ)) ^ Fintype.card ιL) :=
    div_pos (Finset.prod_pos fun l _ ↦ mul_pos (hCol l) (hp_pos l)) hRHS_pos
  have hLogRatio : Real.log ((∏ l : ιL, (mimoColNormSq W' l * p l)) /
      ((P_tot / (Fintype.card ιL : ℝ)) ^ Fintype.card ιL)) =
      ∑ l : ιL, Real.log (p l / mimoEqualPowerAllocation W' P_tot l) := by
    rw [show (∏ l : ιL, (mimoColNormSq W' l * p l)) /
          ((P_tot / (Fintype.card ιL : ℝ)) ^ Fintype.card ιL) =
          ∏ l : ιL, (p l / mimoEqualPowerAllocation W' P_tot l) by
        rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        rw [mimoEqualPowerAllocation_def, Finset.card_univ]; have h1 := (hCol l).ne'; field_simp,
      Real.log_prod]
    exact fun l _ ↦ (div_pos (hp_pos l) (hp_eq_pos l)).ne'
  refine ⟨by rw [← div_le_one hRHS_pos, ← Real.log_nonpos_iff hDivPos.le, hLogRatio]; exact hLogLe,
    ?_⟩
  rw [← div_eq_one_iff_eq hRHS_pos.ne', ← hLogEqIff, ← hLogRatio, Real.log_eq_zero]
  exact ⟨fun h ↦ Or.inr (Or.inl h), fun h ↦ by rcases h with h0 | h1 | hneg <;> linarith⟩

/-- Simplified Total Power Constraint global optimality: for every TPC-feasible $p$,
$\sum_l \log_2(p_l) \le \sum_l \log_2(p_l^{\mathrm{eq}})$. -/
theorem sum_logb_le_mimoEqualPowerAllocation (hP : 0 < P_tot)
    (hCol : ∀ l : ιL, 0 < mimoColNormSq W' l) (hFeas : IsTotalPowerFeasible W' p P_tot) :
    (∑ l : ιL, Real.logb 2 (p l)) ≤
      ∑ l : ιL, Real.logb 2 (mimoEqualPowerAllocation W' P_tot l) := by
  obtain ⟨hp_pos, _⟩ := (isTotalPowerFeasible_iff W' p P_tot).mp hFeas
  rw [← sub_nonpos, sum_logb_sub_eq_sum_log_div hP hCol hp_pos]
  exact div_nonpos_of_nonpos_of_nonneg
    (sum_log_div_le_zero_of_isTotalPowerFeasible hP hCol hFeas).1 (Real.log_pos one_lt_two).le

/-- Unique global optimality on the simplified Total Power Constraint objective:
$\sum_l \log_2(p_l) = \sum_l \log_2(p_l^{\mathrm{eq}}) \iff p = p^{\mathrm{eq}}$. -/
theorem sum_logb_eq_mimoEqualPowerAllocation_iff (hP : 0 < P_tot)
    (hCol : ∀ l : ιL, 0 < mimoColNormSq W' l) (hFeas : IsTotalPowerFeasible W' p P_tot) :
    (∑ l : ιL, Real.logb 2 (p l)) =
      (∑ l : ιL, Real.logb 2 (mimoEqualPowerAllocation W' P_tot l)) ↔
      p = mimoEqualPowerAllocation W' P_tot := by
  obtain ⟨hp_pos, _⟩ := (isTotalPowerFeasible_iff W' p P_tot).mp hFeas
  rw [← sub_eq_zero, sum_logb_sub_eq_sum_log_div hP hCol hp_pos, div_eq_zero_iff,
    or_iff_left (Real.log_pos one_lt_two).ne']
  exact (sum_log_div_le_zero_of_isTotalPowerFeasible hP hCol hFeas).2

/-- Strict optimality gap on the simplified Total Power Constraint objective for
$p \ne p^{\mathrm{eq}}$. -/
theorem sum_logb_lt_mimoEqualPowerAllocation_of_ne (hP : 0 < P_tot)
    (hCol : ∀ l : ιL, 0 < mimoColNormSq W' l) (hFeas : IsTotalPowerFeasible W' p P_tot)
    (hne : p ≠ mimoEqualPowerAllocation W' P_tot) :
    (∑ l : ιL, Real.logb 2 (p l)) <
        (∑ l : ιL, Real.logb 2 (mimoEqualPowerAllocation W' P_tot l)) ∧
      0 < ∑ l : ιL, Real.logb 2 (mimoEqualPowerAllocation W' P_tot l / p l) := by
  obtain ⟨hp_pos, _⟩ := (isTotalPowerFeasible_iff W' p P_tot).mp hFeas
  have hLt := lt_of_le_of_ne (sum_logb_le_mimoEqualPowerAllocation hP hCol hFeas)
    fun hEq ↦ hne ((sum_logb_eq_mimoEqualPowerAllocation_iff hP hCol hFeas).mp hEq)
  have hp_eq_pos := mimoEqualPowerAllocation_pos hP hCol
  refine ⟨hLt, ?_⟩
  have hDiff : (∑ l, Real.logb 2 (mimoEqualPowerAllocation W' P_tot l / p l)) =
      (∑ l, Real.logb 2 (mimoEqualPowerAllocation W' P_tot l)) - ∑ l, Real.logb 2 (p l) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ Real.logb_div (hp_eq_pos l).ne' (hp_pos l).ne'
  linarith

end EqualPower

section AsymptoticOptimality
variable {K T : ℕ} {R L : Fin K → ℕ}
variable (d : MimoChannelDecomposition K T R) (hL : ∀ k : Fin K, L k ≤ R k)

/-- Convergence of sum Spectral Efficiency minus its leading log-SINR approximation to $0$ as
$\lambda = \sigma^2 / P \to 0^+$. -/
theorem tendsto_se_sub_leading_nhds_zero (hLk : ∀ k : Fin K, 0 < L k)
    {p : (Σ k : Fin K, Fin (L k)) → ℝ} (hp : ∀ i, 0 < p i)
    {P_tot : ℝ} (hP : 0 < P_tot) {W : ℝ → Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ}
    (hW : (fun lam : ℝ ↦ d.tildeV hL * W lam - mimoPowerMatrix p) =O[𝓝[>] (0 : ℝ)]
      (fun lam : ℝ ↦ lam)) :
    Tendsto (fun lam : ℝ ↦ mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ
        (fun l ↦ mimoSymbolSINR (W lam) (d.user k).H
          ((d.user k).detectionConjugate (hL k) (mimoPowerMatrix (fun j ↦ p ⟨k, j⟩)) l)
          (lam * P_tot) ⟨k, l⟩)) -
      ∑ k : Fin K, (L k : ℝ) * Real.logb 2 (mimoSingleUserEffectiveSINR
        (fun l ↦ (d.user k).s (Fin.castLE (hL k) l)) (fun l ↦ p ⟨k, l⟩) (lam * P_tot)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let g : ℝ → Fin K → ℝ := fun lam k ↦ mimoEffectiveSINRGeom Finset.univ
    (fun l ↦ mimoSymbolSINR (W lam) (d.user k).H
      ((d.user k).detectionConjugate (hL k) (mimoPowerMatrix (fun j ↦ p ⟨k, j⟩)) l)
      (lam * P_tot) ⟨k, l⟩)
  let su : ℝ → Fin K → ℝ := fun lam k ↦ mimoSingleUserEffectiveSINR
    (fun l ↦ (d.user k).s (Fin.castLE (hL k) l)) (fun l ↦ p ⟨k, l⟩) (lam * P_tot)
  have hEquiv := fun k ↦ mimoEffectiveSINRGeom_conjugate_isEquivalent d hL hp hP hW k (hLk k)
  have hSuTop : ∀ k, Tendsto (fun lam ↦ su lam k) (𝓝[>] (0 : ℝ)) atTop := fun k ↦ by
    have hMul0 : Tendsto (fun lam : ℝ ↦ lam * P_tot) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have hId : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa only [zero_mul] using hId.mul_const P_tot,
        by filter_upwards [self_mem_nhdsWithin] with lam (h : 0 < lam); exact mul_pos h hP⟩
    have hSuPos : 0 < (∏ l : Fin (L k), (((d.user k).s (Fin.castLE (hL k) l)) ^ 2 * p ⟨k, l⟩)) ^
        (1 / (L k : ℝ)) := Real.rpow_pos_of_pos (Finset.prod_pos fun l _ ↦
      mul_pos (sq_pos_of_pos ((d.user k).s_pos _)) (hp ⟨k, l⟩)) _
    rw [show (fun lam ↦ su lam k) = fun lam ↦ (lam * P_tot)⁻¹ *
        (∏ l : Fin (L k), (((d.user k).s (Fin.castLE (hL k) l)) ^ 2 * p ⟨k, l⟩)) ^ (1 / (L k : ℝ))
      by ext lam; simp only [su, mimoSingleUserEffectiveSINR_def, one_div]]
    exact (tendsto_inv_nhdsGT_zero.comp hMul0).atTop_mul_const hSuPos
  have hGTop : ∀ k, Tendsto (fun lam ↦ g lam k) (𝓝[>] (0 : ℝ)) atTop :=
    fun k ↦ (hEquiv k).symm.tendsto_atTop (hSuTop k)
  have hTerm1 : Tendsto (fun lam ↦ mimoSpectralEfficiency L (g lam) -
      ∑ k : Fin K, (L k : ℝ) * Real.logb 2 (g lam k)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (mimoSpectralEfficiency_sub_leading_isBigO L hGTop).trans_tendsto (by
      simpa only [Function.comp_def, Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ fun k _ ↦ tendsto_inv_atTop_zero.comp (hGTop k))
  have hTerm2 : Tendsto (fun lam ↦ (∑ k, (L k : ℝ) * Real.logb 2 (g lam k)) -
      ∑ k, (L k : ℝ) * Real.logb 2 (su lam k)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [show (fun lam ↦ (∑ k, (L k : ℝ) * Real.logb 2 (g lam k)) -
          ∑ k, (L k : ℝ) * Real.logb 2 (su lam k)) = fun lam ↦ ∑ k,
          (L k : ℝ) * (Real.logb 2 (g lam k) - Real.logb 2 (su lam k)) by
        ext lam; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm]
    have hEach : ∀ k, Tendsto (fun lam ↦ (L k : ℝ) *
        (Real.logb 2 (g lam k) - Real.logb 2 (su lam k))) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun k ↦ by
      have hRatio1 := (isEquivalent_iff_tendsto_one
        (((hSuTop k).eventually_gt_atTop 0).mono fun _ h ↦ h.ne')).mp (hEquiv k)
      have hLogSub0 : Tendsto (fun lam ↦ Real.logb 2 (g lam k) - Real.logb 2 (su lam k))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine Tendsto.congr' ?_
          (by simpa only [Real.logb_one] using hRatio1.logb (b := 2) one_ne_zero)
        filter_upwards [(hGTop k).eventually_gt_atTop 0,
          (hSuTop k).eventually_gt_atTop 0] with lam hg hsu
        exact Real.logb_div hg.ne' hsu.ne'
      simpa only [mul_zero] using hLogSub0.const_mul (L k : ℝ)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun k _ ↦ hEach k
  simpa only [g, su, sub_add_sub_cancel, zero_add] using hTerm1.add hTerm2

/-- General asymptotic Spectral Efficiency difference formula for any two positive power
allocations $p_1, p_2$ with asymptotically diagonalizing precoders $\bm W_1, \bm W_2$ under
Conjugate Detection: $\mathrm{SE}(\bm W_1(\lambda)) - \mathrm{SE}(\bm W_2(\lambda)) \to
\sum_i \log_2(p_{1,i} / p_{2,i})$ as $\lambda = \sigma^2 / P \to 0^+$. -/
theorem tendsto_mimoSpectralEfficiency_diff (hLk : ∀ k : Fin K, 0 < L k)
    {P_tot : ℝ} (hP : 0 < P_tot) {p₁ p₂ : (Σ k : Fin K, Fin (L k)) → ℝ}
    (hp₁ : ∀ i, 0 < p₁ i) (hp₂ : ∀ i, 0 < p₂ i)
    {W₁ W₂ : ℝ → Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ}
    (hW₁ : (fun lam : ℝ ↦ d.tildeV hL * W₁ lam - mimoPowerMatrix p₁) =O[𝓝[>] (0 : ℝ)]
      (fun lam : ℝ ↦ lam))
    (hW₂ : (fun lam : ℝ ↦ d.tildeV hL * W₂ lam - mimoPowerMatrix p₂) =O[𝓝[>] (0 : ℝ)]
      (fun lam : ℝ ↦ lam)) :
    Tendsto (fun lam : ℝ ↦
      mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦ mimoSymbolSINR
        (W₁ lam) (d.user k).H ((d.user k).detectionConjugate (hL k)
          (mimoPowerMatrix (fun j ↦ p₁ ⟨k, j⟩)) l) (lam * P_tot) ⟨k, l⟩)) -
      mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦ mimoSymbolSINR
        (W₂ lam) (d.user k).H ((d.user k).detectionConjugate (hL k)
          (mimoPowerMatrix (fun j ↦ p₂ ⟨k, j⟩)) l) (lam * P_tot) ⟨k, l⟩)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : (Σ k : Fin K, Fin (L k)), Real.logb 2 (p₁ i / p₂ i))) := by
  have hSub := (tendsto_se_sub_leading_nhds_zero d hL hLk hp₁ hP hW₁).sub
    (tendsto_se_sub_leading_nhds_zero d hL hLk hp₂ hP hW₂)
  have hLeadDiff :
      (fun _ : ℝ ↦ ∑ i, Real.logb 2 (p₁ i / p₂ i)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun lam : ℝ ↦
        (∑ k : Fin K, (L k : ℝ) * Real.logb 2 (mimoSingleUserEffectiveSINR
          (fun l ↦ (d.user k).s (Fin.castLE (hL k) l)) (fun l ↦ p₁ ⟨k, l⟩) (lam * P_tot))) -
        (∑ k : Fin K, (L k : ℝ) * Real.logb 2 (mimoSingleUserEffectiveSINR
          (fun l ↦ (d.user k).s (Fin.castLE (hL k) l)) (fun l ↦ p₂ ⟨k, l⟩) (lam * P_tot)))) := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [sum_mul_logb_mimoSingleUserEffectiveSINR_eq d hL hLk hp₁ (mul_pos hlam hP),
      sum_mul_logb_mimoSingleUserEffectiveSINR_eq d hL hLk hp₂ (mul_pos hlam hP)]
    have hCanc : ∀ a b c₁ c₂ : ℝ, (a - b + c₁) - (a - b + c₂) = c₁ - c₂ := fun _ _ _ _ ↦ by ring
    rw [hCanc, Real.logb_prod _ _ (fun i _ ↦ (hp₁ i).ne'),
      Real.logb_prod _ _ (fun i _ ↦ (hp₂ i).ne'), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Real.logb_div (hp₁ i).ne' (hp₂ i).ne'
  have hComb := hSub.add (Tendsto.congr' hLeadDiff (tendsto_const_nhds (f := 𝓝[>] (0 : ℝ))))
  refine Tendsto.congr' ?_ (by simpa only [sub_self, zero_add] using hComb)
  exact Eventually.of_forall fun _ ↦ by ring

variable [Nonempty (Σ k : Fin K, Fin (L k))] {W' : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ}
variable {P_tot : ℝ} {p : (Σ k : Fin K, Fin (L k)) → ℝ}
variable {W_eq W : ℝ → Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ}

/-- Asymptotic optimality of `mimoEqualPowerAllocation` on the unsimplified sum Spectral
Efficiency functional: as $\lambda = \sigma^2 / P \to 0^+$,
$\mathrm{SE}(p^{\mathrm{eq}}) - \mathrm{SE}(p) \to \sum_i \log_2(p_i^{\mathrm{eq}} / p_i)$. -/
theorem tendsto_mimoSpectralEfficiency_diff_mimoEqualPowerAllocation (hLk : ∀ k : Fin K, 0 < L k)
    (hCol : ∀ i, 0 < mimoColNormSq W' i) (hP : 0 < P_tot) (hFeas : IsTotalPowerFeasible W' p P_tot)
    (hW_eq : (fun lam : ℝ ↦ d.tildeV hL * W_eq lam -
        mimoPowerMatrix (mimoEqualPowerAllocation W' P_tot)) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam))
    (hW : (fun lam : ℝ ↦ d.tildeV hL * W lam - mimoPowerMatrix p) =O[𝓝[>] (0 : ℝ)]
      (fun lam : ℝ ↦ lam)) :
    Tendsto (fun lam : ℝ ↦
      mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦ mimoSymbolSINR
        (W_eq lam) (d.user k).H ((d.user k).detectionConjugate (hL k)
          (mimoPowerMatrix (fun j ↦ mimoEqualPowerAllocation W' P_tot ⟨k, j⟩)) l)
        (lam * P_tot) ⟨k, l⟩)) -
      mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦ mimoSymbolSINR
        (W lam) (d.user k).H ((d.user k).detectionConjugate (hL k)
          (mimoPowerMatrix (fun j ↦ p ⟨k, j⟩)) l) (lam * P_tot) ⟨k, l⟩)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : (Σ k : Fin K, Fin (L k)),
        Real.logb 2 (mimoEqualPowerAllocation W' P_tot i / p i))) :=
  tendsto_mimoSpectralEfficiency_diff d hL hLk hP (mimoEqualPowerAllocation_pos hP hCol)
    ((isTotalPowerFeasible_iff W' p P_tot).mp hFeas).1 hW_eq hW

/-- Eventual strict superiority of `mimoEqualPowerAllocation` on the unsimplified sum Spectral
Efficiency functional as $\lambda = \sigma^2 / P \to 0^+$ over any TPC-feasible
$p \ne p^{\mathrm{eq}}$. -/
theorem eventually_mimoSpectralEfficiency_lt_mimoEqualPowerAllocation (hLk : ∀ k : Fin K, 0 < L k)
    (hCol : ∀ i, 0 < mimoColNormSq W' i) (hP : 0 < P_tot) (hFeas : IsTotalPowerFeasible W' p P_tot)
    (hne : p ≠ mimoEqualPowerAllocation W' P_tot)
    (hW_eq : (fun lam : ℝ ↦ d.tildeV hL * W_eq lam -
        mimoPowerMatrix (mimoEqualPowerAllocation W' P_tot)) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam))
    (hW : (fun lam : ℝ ↦ d.tildeV hL * W lam - mimoPowerMatrix p) =O[𝓝[>] (0 : ℝ)]
      (fun lam : ℝ ↦ lam)) :
    ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ),
      mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦ mimoSymbolSINR
        (W lam) (d.user k).H ((d.user k).detectionConjugate (hL k)
          (mimoPowerMatrix (fun j ↦ p ⟨k, j⟩)) l) (lam * P_tot) ⟨k, l⟩)) <
      mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦ mimoSymbolSINR
        (W_eq lam) (d.user k).H ((d.user k).detectionConjugate (hL k)
          (mimoPowerMatrix (fun j ↦ mimoEqualPowerAllocation W' P_tot ⟨k, j⟩)) l)
        (lam * P_tot) ⟨k, l⟩)) :=
  ((tendsto_mimoSpectralEfficiency_diff_mimoEqualPowerAllocation d hL hLk hCol hP hFeas hW_eq hW
    ).eventually_const_lt
      (sum_logb_lt_mimoEqualPowerAllocation_of_ne hP hCol hFeas hne).2).mono
    fun _ hPos ↦ sub_pos.mp hPos

end AsymptoticOptimality

end Papers.arxiv_2201_08068
