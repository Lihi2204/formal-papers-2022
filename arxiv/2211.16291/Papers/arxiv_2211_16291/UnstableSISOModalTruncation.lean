module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.UnstableSISOPoles
public import Papers.arxiv_2211_16291.UnstableSISOWinding

/-!
# Repaired Theorem 3 for SISO Modal Truncation (`arxiv.tex` Section 5.2)

This module proves the full repaired forms of Theorem 3 (`theorem:modal_truncation_SISO`,
`arxiv.tex` Section 5.2 and Appendix C.3):

1. **`theorem_modal_truncation_SISO_lqg_bound`**: the repaired LQG performance bound
   `J(K_r) ≤ ‖(1 + X Δ)⁻¹‖_{L_∞}² (J(K) + lqgModalS1 G K K_r + lqgModalS2 G K K_r)` for any
   internally stabilizing `K`, `K_r` with `HasNoImagPole (K - K_r)` (`Erratum 2b`, `Erratum 2c`).
2. **`theorem_modal_truncation_SISO_stable_of_memRHInf`** and
   **`theorem_modal_truncation_SISO_of_memRHInf`**: the sign-repaired `(1 + X Δ)⁻¹ ∈ RH_∞` regime
   (`Erratum 2a`, valid on stable-mode truncations by `Erratum 2d`), automatically deducing
   `HasNoImagPole (K - K_r)`.
3. **`theorem_modal_truncation_SISO`** and
   **`theorem_modal_truncation_SISO_of_real_modal_split`**: the full repaired Theorem 3 combining
   the Nyquist winding criterion (`W(1 + X Δ) = n_p(K) - n_p(K_r)`) with the repaired LQG
   performance bound on arbitrary (possibly unstable) mode truncations.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix Metric Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### Repaired Theorem 3: LQG Bound, `RH_∞` Regime, and Winding-Based Main Results -/

section RepairedTheorem3

/-- **Repaired LQG performance bound (`arxiv.tex` Theorem 3, eq. (22))**:
for any SISO controllers `K` and `K_r` internally stabilizing `G` with `HasNoImagPole (K - K_r)`
(`Erratum 2b`), we automatically have `(1 + X Δ)⁻¹ ∈ RL_∞` (where `Δ = K - K_r`) and
`J(K_r) ≤ ‖(1 + X Δ)⁻¹‖_{L_∞}² (J(K) + lqgModalS1 G K K_r + lqgModalS2 G K K_r)`. -/
theorem theorem_modal_truncation_SISO_lqg_bound {n q q_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype q_r] [DecidableEq q_r]
    [Fintype m] [DecidableEq m] [Unique m] [Fintype p] [DecidableEq p] [Unique p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_Kr : Matrix q_r q_r ℝ} {B_Kr : Matrix q_r p ℝ} {C_Kr : Matrix m q_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hstab_r : IsInternallyStabilizing A B C A_Kr B_Kr C_Kr)
    (hΔ_im : HasNoImagPole (transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr)) :
    let G := transferMatrix A B C
    let K := transferMatrix A_K B_K C_K
    let K_r := transferMatrix A_Kr B_Kr C_Kr
    let X := (1 - G * K)⁻¹ * G
    let Δ := K - K_r
    MemRLInf (1 + X * Δ)⁻¹ ∧
      lqgCost G K_r ≤
        lInfNorm (1 + X * Δ)⁻¹ ^ 2 * (lqgCost G K + lqgModalS1 G K K_r + lqgModalS2 G K K_r) := by
  intro G K K_r X Δ
  set Δ' : Matrix m p (RatFunc ℝ) := K_r - K
  set Y : Matrix p p (RatFunc ℝ) := (1 - G * K)⁻¹
  have hG_sp : IsStrictlyProper G := isStrictlyProper_transferMatrix A B C
  have hK_sp : IsStrictlyProper K := isStrictlyProper_transferMatrix A_K B_K C_K
  have hKr_sp : IsStrictlyProper K_r := isStrictlyProper_transferMatrix A_Kr B_Kr C_Kr
  have hT : MemRHInf (closedLoopTransfer G K) := (lemma_stability_frequency_forward hstab).2
  have hTr : MemRHInf (closedLoopTransfer G K_r) := (lemma_stability_frequency_forward hstab_r).2
  obtain ⟨hX_rh2, hXK_rh2, hY_rhinf, hKX_rh2, hKY_rh2⟩ :=
    closedLoop_blocks_memRH_of_memRHInf hG_sp hK_sp hT
  have hKX_rh2' : MemRH2 (K * X) := by simpa [X, Y, Matrix.mul_assoc] using hKX_rh2
  obtain ⟨hXr_rh2, _, _, _, _⟩ := closedLoop_blocks_memRH_of_memRHInf hG_sp hKr_sp hTr
  have hX_inf : MemRHInf X := hX_rh2.memRHInf
  have hKX_inf : MemRHInf (K * X) := hKX_rh2'.memRHInf
  have hXr_inf : MemRHInf ((1 - G * K_r)⁻¹ * G) := hXr_rh2.memRHInf
  have hΔ_rl2 : MemRL2 Δ := ⟨isStrictlyProper_sub hK_sp hKr_sp, hΔ_im⟩
  have hΔ_rlinf : MemRLInf Δ := hΔ_rl2.memRLInf
  have hΔ'_eq : Δ' = -Δ := by simp [Δ', Δ]
  have hΔ'_rl2 : MemRL2 Δ' := by
    rw [hΔ'_eq]
    refine ⟨isStrictlyProper_neg hΔ_rl2.1, fun i j ω ↦ ?_⟩
    rw [Matrix.neg_apply, denomPolyℂ_neg]
    exact hΔ_im i j ω
  have hΔ'_rlinf : MemRLInf Δ' := hΔ'_rl2.memRLInf
  have hl2_Δ' : l2Norm Δ' = l2Norm Δ := by rw [hΔ'_eq, l2Norm_neg]
  have hlInf_Δ' : lInfNorm Δ' = lInfNorm Δ := by rw [hΔ'_eq, lInfNorm_neg]
  have h1GK := isUnit_one_sub_feedback hG_sp hK_sp.isProper
  have hXΔ'_sp : IsStrictlyProper (X * Δ') :=
    isStrictlyProper_mul_isProper hX_rh2.1 hΔ'_rl2.1.isProper
  have hΔ'X_sp : IsStrictlyProper (Δ' * X) :=
    isProper_mul_isStrictlyProper hΔ'_rl2.1.isProper hX_rh2.1
  have h1XΔ'_u : IsUnit (1 - X * Δ') :=
    (isUnit_one_sub_and_isProper_inv_of_isStrictlyProper hXΔ'_sp).1
  have h1Δ'X_u : IsUnit (1 - Δ' * X) :=
    (isUnit_one_sub_and_isProper_inv_of_isStrictlyProper hΔ'X_sp).1
  obtain ⟨_, _, h13, h14, h15, h16⟩ := closedLoop_perturbed_identities h1GK.1 h1XΔ'_u h1Δ'X_u
  have hplus_eq : (1 : Matrix p p (RatFunc ℝ)) + X * Δ = 1 - X * Δ' := by
    rw [hΔ'_eq, Matrix.mul_neg, sub_neg_eq_add]
  have hinv_id : (1 - X * Δ')⁻¹ = 1 + ((1 - G * K_r)⁻¹ * G) * Δ' := by
    have hmul : (1 - X * Δ')⁻¹ * (1 - X * Δ') = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1XΔ'_u)
    calc (1 - X * Δ')⁻¹
        = (1 - X * Δ')⁻¹ * ((1 - X * Δ') + X * Δ') := by simp
      _ = (1 - X * Δ')⁻¹ * (1 - X * Δ') + (1 - X * Δ')⁻¹ * (X * Δ') := Matrix.mul_add _ _ _
      _ = 1 + ((1 - X * Δ')⁻¹ * X) * Δ' := by rw [hmul]; simp only [X, Matrix.mul_assoc]
      _ = 1 + ((1 - G * K_r)⁻¹ * G) * Δ' := by rw [← h13]
  have hInv_XΔ' : MemRLInf (1 - X * Δ')⁻¹ := by
    rw [hinv_id]
    exact memRLInf_add memRHInf_one.memRLInf (memRLInf_mul hXr_inf.memRLInf hΔ'_rlinf)
  have hInv_Δ'X : MemRLInf (1 - Δ' * X)⁻¹ :=
    (siso_memRLInf_inv_one_sub_comm X Δ').mpr hInv_XΔ'
  have hM_comm : lInfNorm (1 - Δ' * X)⁻¹ = lInfNorm (1 - X * Δ')⁻¹ :=
    siso_lInfNorm_inv_one_sub_comm X Δ'
  set M : ℝ := lInfNorm (1 - X * Δ')⁻¹
  have hM_ge1 : 1 ≤ M := one_le_lInfNorm_inv_one_sub hXΔ'_sp hInv_XΔ'
  have hM_nn : 0 ≤ M := by linarith
  have hb1 : h2Norm ((1 - G * K_r)⁻¹ * G) ≤ M * h2Norm X := by
    rw [h13]
    exact l2Norm_mul_left_le hInv_XΔ' hX_rh2.memRL2
  have hb2 : h2Norm ((1 - G * K_r)⁻¹ * G * K_r) ≤
      M * (h2Norm (X * K) + lInfNorm Δ * h2Norm X) := by
    have hprod_rl2 : MemRL2 ((1 - X * Δ')⁻¹ * (X * K)) :=
      ⟨isProper_mul_isStrictlyProper hInv_XΔ'.1 hXK_rh2.1,
        hasNoImagPole_mul hInv_XΔ'.2 hXK_rh2.memRL2.2⟩
    have hrem_rl2 : MemRL2 (((1 - G * K_r)⁻¹ * G) * Δ') :=
      ⟨isStrictlyProper_mul_isProper hXr_rh2.1 hΔ'_rlinf.1,
        hasNoImagPole_mul hXr_rh2.memRL2.2 hΔ'_rlinf.2⟩
    have heq : (1 - G * K_r)⁻¹ * G * K_r =
        (1 - X * Δ')⁻¹ * (X * K) + ((1 - G * K_r)⁻¹ * G) * Δ' := by
      rw [h14, ← Matrix.mul_assoc (1 - X * Δ')⁻¹ X Δ', ← h13]
    rw [heq]
    calc l2Norm ((1 - X * Δ')⁻¹ * (X * K) + ((1 - G * K_r)⁻¹ * G) * Δ')
        ≤ l2Norm ((1 - X * Δ')⁻¹ * (X * K)) + l2Norm (((1 - G * K_r)⁻¹ * G) * Δ') :=
          l2Norm_add_le hprod_rl2 hrem_rl2
      _ ≤ M * h2Norm (X * K) + h2Norm ((1 - G * K_r)⁻¹ * G) * lInfNorm Δ' :=
          add_le_add (l2Norm_mul_left_le hInv_XΔ' hXK_rh2.memRL2)
            (l2Norm_mul_right_le hXr_rh2.memRL2 hΔ'_rlinf)
      _ ≤ M * h2Norm (X * K) + (M * h2Norm X) * lInfNorm Δ := by
          rw [hlInf_Δ']
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb1 (hInfNorm_nonneg hΔ_rlinf))
      _ = M * (h2Norm (X * K) + lInfNorm Δ * h2Norm X) := by ring
  have h1ΔX_ΔY_rl2 : MemRL2 ((1 - Δ' * X)⁻¹ * (Δ' * Y)) :=
    ⟨isProper_mul_isStrictlyProper hInv_Δ'X.1 (isStrictlyProper_mul_isProper hΔ'_rl2.1 hY_rhinf.1),
      hasNoImagPole_mul hInv_Δ'X.2 (hasNoImagPole_mul hΔ'_rl2.2 hY_rhinf.memRLInf.2)⟩
  have hKX_1ΔX_ΔY_rl2 : MemRL2 ((K * X) * (1 - Δ' * X)⁻¹ * (Δ' * Y)) := by
    rw [Matrix.mul_assoc]
    exact ⟨isStrictlyProper_mul_isProper hKX_rh2'.1
        (isProper_mul hInv_Δ'X.1 (isProper_mul hΔ'_rlinf.1 hY_rhinf.1)),
      hasNoImagPole_mul hKX_rh2'.memRL2.2
        (hasNoImagPole_mul hInv_Δ'X.2 (hasNoImagPole_mul hΔ'_rlinf.2 hY_rhinf.memRLInf.2))⟩
  have hrem3_rl2 : MemRL2 ((K * X) * (1 - Δ' * X)⁻¹ * (Δ' * Y) + (1 - Δ' * X)⁻¹ * (Δ' * Y)) :=
    ⟨isStrictlyProper_add hKX_1ΔX_ΔY_rl2.1 h1ΔX_ΔY_rl2.1,
      hasNoImagPole_add hKX_1ΔX_ΔY_rl2.2 h1ΔX_ΔY_rl2.2⟩
  have hb3 : h2Norm (K_r * (1 - G * K_r)⁻¹) ≤
      h2Norm (K * Y) + M * (hInfNorm Y * (lInfNorm Δ * h2Norm (K * X) + l2Norm Δ)) := by
    have htermA : l2Norm ((K * X) * (1 - Δ' * X)⁻¹ * (Δ' * Y)) ≤
        M * (hInfNorm Y * (lInfNorm Δ * h2Norm (K * X))) := by
      rw [Matrix.mul_assoc]
      calc l2Norm ((K * X) * ((1 - Δ' * X)⁻¹ * (Δ' * Y)))
          ≤ h2Norm (K * X) * lInfNorm ((1 - Δ' * X)⁻¹ * (Δ' * Y)) :=
            l2Norm_mul_right_le hKX_rh2'.memRL2
              (memRLInf_mul hInv_Δ'X (memRLInf_mul hΔ'_rlinf hY_rhinf.memRLInf))
        _ ≤ h2Norm (K * X) * (lInfNorm (1 - Δ' * X)⁻¹ * lInfNorm (Δ' * Y)) :=
            mul_le_mul_of_nonneg_left
              (lInfNorm_mul_le hInv_Δ'X (memRLInf_mul hΔ'_rlinf hY_rhinf.memRLInf))
              (l2Norm_nonneg _)
        _ ≤ h2Norm (K * X) * (M * (lInfNorm Δ' * hInfNorm Y)) := by
            rw [hM_comm]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (lInfNorm_mul_le hΔ'_rlinf hY_rhinf.memRLInf) hM_nn)
              (l2Norm_nonneg _)
        _ = M * (hInfNorm Y * (lInfNorm Δ * h2Norm (K * X))) := by rw [hlInf_Δ']; ring
    have htermB : l2Norm ((1 - Δ' * X)⁻¹ * (Δ' * Y)) ≤ M * (hInfNorm Y * l2Norm Δ) := by
      calc l2Norm ((1 - Δ' * X)⁻¹ * (Δ' * Y))
          ≤ lInfNorm (1 - Δ' * X)⁻¹ * l2Norm (Δ' * Y) :=
            l2Norm_mul_left_le hInv_Δ'X ⟨isStrictlyProper_mul_isProper hΔ'_rl2.1 hY_rhinf.1,
              hasNoImagPole_mul hΔ'_rl2.2 hY_rhinf.memRLInf.2⟩
        _ ≤ M * (l2Norm Δ' * hInfNorm Y) := by
            rw [hM_comm]
            exact mul_le_mul_of_nonneg_left
              (l2Norm_mul_right_le hΔ'_rl2 hY_rhinf.memRLInf) hM_nn
        _ = M * (hInfNorm Y * l2Norm Δ) := by rw [hl2_Δ']; ring
    rw [h15, add_assoc]
    calc l2Norm (K * Y + ((K * X) * (1 - Δ' * X)⁻¹ * (Δ' * Y) + (1 - Δ' * X)⁻¹ * (Δ' * Y)))
        ≤ h2Norm (K * Y) +
            l2Norm ((K * X) * (1 - Δ' * X)⁻¹ * (Δ' * Y) + (1 - Δ' * X)⁻¹ * (Δ' * Y)) :=
          l2Norm_add_le hKY_rh2.memRL2 hrem3_rl2
      _ ≤ h2Norm (K * Y) +
            (l2Norm ((K * X) * (1 - Δ' * X)⁻¹ * (Δ' * Y)) +
              l2Norm ((1 - Δ' * X)⁻¹ * (Δ' * Y))) :=
          add_le_add le_rfl (l2Norm_add_le hKX_1ΔX_ΔY_rl2 h1ΔX_ΔY_rl2)
      _ ≤ h2Norm (K * Y) +
            (M * (hInfNorm Y * (lInfNorm Δ * h2Norm (K * X))) + M * (hInfNorm Y * l2Norm Δ)) :=
          add_le_add le_rfl (add_le_add htermA htermB)
      _ = h2Norm (K * Y) + M * (hInfNorm Y * (lInfNorm Δ * h2Norm (K * X) + l2Norm Δ)) := by ring
  have h1ΔX_ΔX_rl2 : MemRL2 ((1 - Δ' * X)⁻¹ * (Δ' * X)) :=
    ⟨isProper_mul_isStrictlyProper hInv_Δ'X.1 (isProper_mul_isStrictlyProper hΔ'_rlinf.1 hX_rh2.1),
      hasNoImagPole_mul hInv_Δ'X.2 (hasNoImagPole_mul hΔ'_rlinf.2 hX_rh2.memRL2.2)⟩
  have hKX_1ΔX_ΔX_rl2 : MemRL2 ((K * X) * (1 - Δ' * X)⁻¹ * (Δ' * X)) := by
    rw [Matrix.mul_assoc]
    exact ⟨isProper_mul_isStrictlyProper hKX_inf.1 h1ΔX_ΔX_rl2.1,
      hasNoImagPole_mul hKX_inf.memRLInf.2 h1ΔX_ΔX_rl2.2⟩
  have hrem4_rl2 : MemRL2 ((K * X) * (1 - Δ' * X)⁻¹ * (Δ' * X) + (1 - Δ' * X)⁻¹ * (Δ' * X)) :=
    ⟨isStrictlyProper_add hKX_1ΔX_ΔX_rl2.1 h1ΔX_ΔX_rl2.1,
      hasNoImagPole_add hKX_1ΔX_ΔX_rl2.2 h1ΔX_ΔX_rl2.2⟩
  have hb4 : h2Norm (K_r * (1 - G * K_r)⁻¹ * G) ≤
      h2Norm (K * X) + M * (h2Norm X * (lInfNorm Δ * hInfNorm (K * X) + lInfNorm Δ)) := by
    have hcore : l2Norm ((1 - Δ' * X)⁻¹ * (Δ' * X)) ≤ M * (lInfNorm Δ * h2Norm X) := by
      calc l2Norm ((1 - Δ' * X)⁻¹ * (Δ' * X))
          ≤ lInfNorm (1 - Δ' * X)⁻¹ * l2Norm (Δ' * X) :=
            l2Norm_mul_left_le hInv_Δ'X ⟨isProper_mul_isStrictlyProper hΔ'_rlinf.1 hX_rh2.1,
              hasNoImagPole_mul hΔ'_rlinf.2 hX_rh2.memRL2.2⟩
        _ ≤ M * (lInfNorm Δ' * h2Norm X) := by
            rw [hM_comm]
            exact mul_le_mul_of_nonneg_left
              (l2Norm_mul_left_le hΔ'_rlinf hX_rh2.memRL2) hM_nn
        _ = M * (lInfNorm Δ * h2Norm X) := by rw [hlInf_Δ']
    have htermA : l2Norm ((K * X) * (1 - Δ' * X)⁻¹ * (Δ' * X)) ≤
        M * (h2Norm X * (lInfNorm Δ * hInfNorm (K * X))) := by
      rw [Matrix.mul_assoc]
      calc l2Norm ((K * X) * ((1 - Δ' * X)⁻¹ * (Δ' * X)))
          ≤ hInfNorm (K * X) * l2Norm ((1 - Δ' * X)⁻¹ * (Δ' * X)) :=
            l2Norm_mul_left_le hKX_inf.memRLInf h1ΔX_ΔX_rl2
        _ ≤ hInfNorm (K * X) * (M * (lInfNorm Δ * h2Norm X)) :=
            mul_le_mul_of_nonneg_left hcore (hInfNorm_nonneg hKX_inf.memRLInf)
        _ = M * (h2Norm X * (lInfNorm Δ * hInfNorm (K * X))) := by ring
    rw [h16, add_assoc]
    calc l2Norm (K * X + ((K * X) * (1 - Δ' * X)⁻¹ * (Δ' * X) + (1 - Δ' * X)⁻¹ * (Δ' * X)))
        ≤ h2Norm (K * X) +
            l2Norm ((K * X) * (1 - Δ' * X)⁻¹ * (Δ' * X) + (1 - Δ' * X)⁻¹ * (Δ' * X)) :=
          l2Norm_add_le hKX_rh2'.memRL2 hrem4_rl2
      _ ≤ h2Norm (K * X) +
            (l2Norm ((K * X) * (1 - Δ' * X)⁻¹ * (Δ' * X)) +
              l2Norm ((1 - Δ' * X)⁻¹ * (Δ' * X))) :=
          add_le_add le_rfl (l2Norm_add_le hKX_1ΔX_ΔX_rl2 h1ΔX_ΔX_rl2)
      _ ≤ h2Norm (K * X) +
            (M * (h2Norm X * (lInfNorm Δ * hInfNorm (K * X))) + M * (lInfNorm Δ * h2Norm X)) :=
          add_le_add le_rfl (add_le_add htermA hcore)
      _ = h2Norm (K * X) + M * (h2Norm X * (lInfNorm Δ * hInfNorm (K * X) + lInfNorm Δ)) := by ring
  refine ⟨by rw [hplus_eq]; exact hInv_XΔ', ?_⟩
  rw [hplus_eq, lqgCost_eq_sum_blocks hG_sp hKr_sp hTr, lqgCost_eq_sum_blocks hG_sp hK_sp hT]
  have hsq_M : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (a + M * b) ^ 2 ≤ M ^ 2 * (a ^ 2 + 2 * a * b + b ^ 2) := fun a b ha hb ↦ by
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    have hM_le_M2 : M ≤ M ^ 2 := by nlinarith
    have ha2 : a ^ 2 ≤ M ^ 2 * a ^ 2 := le_mul_of_one_le_left (sq_nonneg a) hM2
    have h2ab : 2 * a * M * b ≤ M ^ 2 * (2 * a * b) := by
      have hab : 0 ≤ 2 * a * b := by positivity
      calc 2 * a * M * b = M * (2 * a * b) := by ring
        _ ≤ M ^ 2 * (2 * a * b) := mul_le_mul_of_nonneg_right hM_le_M2 hab
    nlinarith [sq_nonneg b]
  have hp1 := pow_le_pow_left₀ (l2Norm_nonneg _) hb1 2
  have hp2 := pow_le_pow_left₀ (l2Norm_nonneg _) hb2 2
  have hp3 := (pow_le_pow_left₀ (l2Norm_nonneg _) hb3 2).trans (hsq_M _ _ (l2Norm_nonneg _)
    (mul_nonneg (hInfNorm_nonneg hY_rhinf.memRLInf)
      (add_nonneg (mul_nonneg (hInfNorm_nonneg hΔ_rlinf) (l2Norm_nonneg _)) (l2Norm_nonneg _))))
  have hp4 := (pow_le_pow_left₀ (l2Norm_nonneg _) hb4 2).trans (hsq_M _ _ (l2Norm_nonneg _)
    (mul_nonneg (l2Norm_nonneg _)
      (add_nonneg (mul_nonneg (hInfNorm_nonneg hΔ_rlinf) (hInfNorm_nonneg hKX_inf.memRLInf))
        (hInfNorm_nonneg hΔ_rlinf))))
  have hKX_eq : h2Norm (K * (1 - G * K)⁻¹ * G) ^ 2 = h2Norm (K * X) ^ 2 := by
    rw [Matrix.mul_assoc]
  rw [lqgModalS1_def, lqgModalS2_def, hKX_eq]
  change _ ≤ M ^ 2 * _
  linarith [hp1, hp2, hp3, hp4]

/-- **Stable-mode stability criterion (`arxiv.tex` Theorem 3 under `(1 + X Δ)⁻¹ ∈ RH_∞`)**:
for a minimal SISO controller `(A_K, B_K, C_K)` internally stabilizing `(A, B, C)` and a
Jordan-subset truncation `(A_Kr, B_Kr, C_Kr)` that is continuously stabilizable and detectable,
if `(1 + X Δ)⁻¹ ∈ RH_∞` (`Δ = K - K_r`), then `K_r` internally stabilizes `(A, B, C)`. -/
theorem theorem_modal_truncation_SISO_stable_of_memRHInf {n q q_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype q_r] [DecidableEq q_r]
    [Fintype m] [Unique m] [Fintype p] [DecidableEq p] [Unique p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_Kr : Matrix q_r q_r ℝ} {B_Kr : Matrix q_r p ℝ} {C_Kr : Matrix m q_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hK_obs : A_K.IsObservable C_K)
    (hKr_stab : A_Kr.IsContinuousStabilizable B_Kr)
    (hKr_det : A_Kr.IsContinuousDetectable C_Kr)
    {k : ℕ} {r : Fin k → ℕ} {μ : Fin k → ℂ} {hsum : ∑ i, r i = Fintype.card q}
    {B_blk : ∀ i, Matrix (Fin (r i)) p ℂ} {C_blk : ∀ i, Matrix m (Fin (r i)) ℂ}
    {P : (Matrix (Fin (Fintype.card q)) (Fin (Fintype.card q)) ℂ)ˣ}
    (hr_pos : ∀ i, 0 < r i)
    (hJ : P.val * (A_K.reindex (Fintype.equivFin q) (Fintype.equivFin q)).map Complex.ofRealHom *
        P.inv = Matrix.jordanNormalMatrix r μ hsum)
    (hK_sum : ratFuncRealToComplexMat (transferMatrix A_K B_K C_K) =
      ∑ i : Fin k, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
        (B_blk i) (C_blk i))
    (S_drop : Finset (Fin k))
    (hKr_sum : ratFuncRealToComplexMat (transferMatrix A_Kr B_Kr C_Kr) =
      ∑ i ∈ S_dropᶜ, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
        (B_blk i) (C_blk i))
    (hInv_rhinf : MemRHInf (1 + ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr))⁻¹) :
    IsInternallyStabilizing A B C A_Kr B_Kr C_Kr := by
  classical
  set G := transferMatrix A B C
  set K := transferMatrix A_K B_K C_K
  set K_r := transferMatrix A_Kr B_Kr C_Kr
  set Y := (1 - G * K)⁻¹
  set X := Y * G
  set Δ' := K_r - K
  have hG_sp : IsStrictlyProper G := isStrictlyProper_transferMatrix A B C
  have hK_sp : IsStrictlyProper K := isStrictlyProper_transferMatrix A_K B_K C_K
  have hT_rhinf : MemRHInf (closedLoopTransfer G K) := (lemma_stability_frequency_forward hstab).2
  obtain ⟨hX_rh2, hXK_rh2, _, hKX_rh2, hKY_rh2⟩ :=
    closedLoop_blocks_memRH_of_memRHInf hG_sp hK_sp hT_rhinf
  have hKX_rh2' : MemRH2 (K * X) := by simpa [X, Y, Matrix.mul_assoc] using hKX_rh2
  obtain ⟨hXΔ', hΔ'Y, hΔ'X⟩ := siso_modal_closedLoop_products_memRHInf hstab hK_obs hr_pos hJ
    hK_sum S_drop hKr_sum
  have hplus_eq : (1 : Matrix p p (RatFunc ℝ)) + X * (K - K_r) = 1 - X * Δ' := by
    rw [show K - K_r = -Δ' by simp [Δ'], Matrix.mul_neg, ← sub_eq_add_neg]
  have h1XΔ'_rhinf : MemRHInf (1 - X * Δ')⁻¹ := by rwa [← hplus_eq]
  have h1Δ'X_rhinf : MemRHInf (1 - Δ' * X)⁻¹ :=
    (siso_memRHInf_inv_one_sub_comm X Δ').mpr h1XΔ'_rhinf
  have h1GK := isUnit_one_sub_feedback hG_sp hK_sp.isProper
  have hXΔ'_sp : IsStrictlyProper (X * Δ') :=
    isStrictlyProper_mul_isProper hX_rh2.1 (isStrictlyProper_sub
      (isStrictlyProper_transferMatrix A_Kr B_Kr C_Kr) hK_sp).isProper
  have hΔ'X_sp : IsStrictlyProper (Δ' * X) :=
    isProper_mul_isStrictlyProper (isStrictlyProper_sub
      (isStrictlyProper_transferMatrix A_Kr B_Kr C_Kr) hK_sp).isProper hX_rh2.1
  have h1XΔ'_u := (isUnit_one_sub_and_isProper_inv_of_isStrictlyProper hXΔ'_sp).1
  have h1Δ'X_u := (isUnit_one_sub_and_isProper_inv_of_isStrictlyProper hΔ'X_sp).1
  obtain ⟨_, _, h13, h14, h15, h16⟩ := closedLoop_perturbed_identities h1GK.1 h1XΔ'_u h1Δ'X_u
  have h11 : MemRHInf ((1 - G * K_r)⁻¹ * G) := by
    rw [h13]; exact memRHInf_mul h1XΔ'_rhinf hX_rh2.memRHInf
  have h12 : MemRHInf ((1 - G * K_r)⁻¹ * G * K_r) := by
    rw [h14]
    exact memRHInf_add (memRHInf_mul h1XΔ'_rhinf hXK_rh2.memRHInf) (memRHInf_mul h1XΔ'_rhinf hXΔ')
  have h22 : MemRHInf (K_r * (1 - G * K_r)⁻¹) := by
    rw [h15]
    exact memRHInf_add
      (memRHInf_add hKY_rh2.memRHInf
        (memRHInf_mul (memRHInf_mul hKX_rh2'.memRHInf h1Δ'X_rhinf) hΔ'Y))
      (memRHInf_mul h1Δ'X_rhinf hΔ'Y)
  have h21 : MemRHInf (K_r * (1 - G * K_r)⁻¹ * G) := by
    rw [h16]
    exact memRHInf_add
      (memRHInf_add hKX_rh2'.memRHInf
        (memRHInf_mul (memRHInf_mul hKX_rh2'.memRHInf h1Δ'X_rhinf) hΔ'X))
      (memRHInf_mul h1Δ'X_rhinf hΔ'X)
  have hTr_rhinf : MemRHInf (closedLoopTransfer G K_r) := by
    rw [closedLoopTransfer_def]
    refine ⟨?_, ?_⟩
    · rintro (i | i) (j | j) <;>
        (first | exact h11.1 i j | exact h12.1 i j | exact h21.1 i j | exact h22.1 i j)
    · rintro (i | i) (j | j) s hs <;>
        (first | exact h11.2 i j s hs | exact h12.2 i j s hs |
          exact h21.2 i j s hs | exact h22.2 i j s hs)
  exact (lemma_stability_frequency (isContinuousStabilizable_plant_of_isInternallyStabilizing hstab)
    (isContinuousDetectable_plant_of_isInternallyStabilizing hstab) hKr_stab hKr_det).mpr hTr_rhinf

/-- **Repaired `arxiv.tex` Theorem 3 (stable-mode regime under `(1 + X Δ)⁻¹ ∈ RH_∞`)**:
derives both internal stability and the repaired LQG bound, automatically deducing
`HasNoImagPole (K - K_r)` from `Erratum 2d` without an extra imaginary-pole hypothesis. -/
theorem theorem_modal_truncation_SISO_of_memRHInf {n q q_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype q_r] [DecidableEq q_r]
    [Fintype m] [DecidableEq m] [Unique m] [Fintype p] [DecidableEq p] [Unique p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_Kr : Matrix q_r q_r ℝ} {B_Kr : Matrix q_r p ℝ} {C_Kr : Matrix m q_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hK_obs : A_K.IsObservable C_K)
    (hKr_stab : A_Kr.IsContinuousStabilizable B_Kr)
    (hKr_det : A_Kr.IsContinuousDetectable C_Kr)
    {k : ℕ} {r : Fin k → ℕ} {μ : Fin k → ℂ} {hsum : ∑ i, r i = Fintype.card q}
    {B_blk : ∀ i, Matrix (Fin (r i)) p ℂ} {C_blk : ∀ i, Matrix m (Fin (r i)) ℂ}
    {P : (Matrix (Fin (Fintype.card q)) (Fin (Fintype.card q)) ℂ)ˣ}
    (hr_pos : ∀ i, 0 < r i)
    (hJ : P.val * (A_K.reindex (Fintype.equivFin q) (Fintype.equivFin q)).map Complex.ofRealHom *
        P.inv = Matrix.jordanNormalMatrix r μ hsum)
    (hmin : ∀ i, (Matrix.upperJordanBlock (r i) (μ i)).IsControllable (B_blk i) ∧
      (Matrix.upperJordanBlock (r i) (μ i)).IsObservable (C_blk i))
    (hK_sum : ratFuncRealToComplexMat (transferMatrix A_K B_K C_K) =
      ∑ i : Fin k, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
        (B_blk i) (C_blk i))
    (S_drop : Finset (Fin k))
    (hKr_sum : ratFuncRealToComplexMat (transferMatrix A_Kr B_Kr C_Kr) =
      ∑ i ∈ S_dropᶜ, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
        (B_blk i) (C_blk i))
    (hInv_rhinf : MemRHInf (1 + ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr))⁻¹) :
    let G := transferMatrix A B C; let K := transferMatrix A_K B_K C_K
    let K_r := transferMatrix A_Kr B_Kr C_Kr
    IsInternallyStabilizing A B C A_Kr B_Kr C_Kr ∧
      lqgCost G K_r ≤
        hInfNorm (1 + ((1 - G * K)⁻¹ * G) * (K - K_r))⁻¹ ^ 2 *
          (lqgCost G K + lqgModalS1 G K K_r + lqgModalS2 G K K_r) := by
  classical
  have hstab_r := theorem_modal_truncation_SISO_stable_of_memRHInf hstab hK_obs hKr_stab hKr_det
    hr_pos hJ hK_sum S_drop hKr_sum hInv_rhinf
  have hre_neg : ∀ i ∈ S_drop, (μ i).re < 0 := fun i hi ↦ by
    by_contra hge
    exact not_memRHInf_inv_one_add_of_truncated_nonneg_pole hstab hK_obs hr_pos hJ hmin hK_sum
      S_drop hKr_sum hi (not_lt.mp hge) hInv_rhinf
  have hΔ_im : HasNoImagPole (transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr) := by
    intro l j ω hpole
    rw [Unique.eq_default l, Unique.eq_default j] at hpole
    have hΔ_sum : ratFuncRealToComplexMat (transferMatrix A_K B_K C_K -
        transferMatrix A_Kr B_Kr C_Kr) =
        ∑ i ∈ S_drop, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
          (B_blk i) (C_blk i) := by
      have hmap : ratFuncRealToComplexMat (transferMatrix A_K B_K C_K -
          transferMatrix A_Kr B_Kr C_Kr) =
          ratFuncRealToComplexMat (transferMatrix A_K B_K C_K) -
            ratFuncRealToComplexMat (transferMatrix A_Kr B_Kr C_Kr) :=
        Matrix.ext fun a b ↦ by simp [ratFuncRealToComplexMat_apply, map_sub]
      rw [hmap, hK_sum, hKr_sum]
      have hpart := (Finset.sum_add_sum_compl S_drop fun i ↦
        complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i)) (B_blk i) (C_blk i)).symm
      rw [hpart]; abel
    obtain ⟨N_Δ, hN_Δ⟩ := exists_complexTransferMatrix_sum_eq_div r μ B_blk C_blk S_drop
      default default
    set D_Δ : ℂ[X] := ∏ i ∈ S_drop, (Polynomial.X - Polynomial.C (μ i)) ^ (r i)
    have hDΔ0 : D_Δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    have hΔ_c₀ : ratFuncRealToComplex ((transferMatrix A_K B_K C_K -
        transferMatrix A_Kr B_Kr C_Kr) default default) =
        (∑ i ∈ S_drop, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
          (B_blk i) (C_blk i)) default default := by
      simpa [ratFuncRealToComplexMat_apply] using congrFun (congrFun hΔ_sum default) default
    have hdvd : denomPolyℂ ((transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr)
        default default) ∣ D_Δ :=
      denomPolyℂ_dvd_of_ratFuncRealToComplex_div hDΔ0 (hΔ_c₀.trans hN_Δ)
    obtain ⟨c, hc⟩ := hdvd
    have hD_ev : D_Δ.eval (Complex.I * ω) = 0 := by
      rw [hc, Polynomial.eval_mul, hpole, zero_mul]
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hD_ev
    obtain ⟨i, hi, hi0⟩ := hD_ev
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      pow_eq_zero_iff', sub_eq_zero] at hi0
    have hlt := hre_neg i hi
    have hre0 : (μ i).re = 0 := by rw [← hi0.1]; simp
    linarith
  exact ⟨hstab_r, (theorem_modal_truncation_SISO_lqg_bound hstab hstab_r hΔ_im).2⟩

private lemma theorem_modal_truncation_SISO_of_hasNoImagPole_XΔ {n q q_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype q_r] [DecidableEq q_r]
    [Fintype m] [DecidableEq m] [Unique m] [Fintype p] [DecidableEq p] [Unique p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_Kr : Matrix q_r q_r ℝ} {B_Kr : Matrix q_r p ℝ} {C_Kr : Matrix m q_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hKr_stab : A_Kr.IsContinuousStabilizable B_Kr)
    (hKr_det : A_Kr.IsContinuousDetectable C_Kr)
    (hKr_im : HasNoImagPole (transferMatrix A_Kr B_Kr C_Kr))
    (hΔ_im : HasNoImagPole (transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr))
    (hXΔ_im : HasNoImagPole (((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K)))
    (hInv_rlinf : MemRLInf (1 + ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr))⁻¹)
    (hwind : TauCeti.Contour.windingNumber
        (fun t ↦ 1 - cayleyMatrix (((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
          transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K))
          (circleMap 0 1 t) default default) 0 (2 * Real.pi) 0 =
      (rhpRootCount A_K.charpoly : ℂ) - (rhpRootCount A_Kr.charpoly : ℂ)) :
    IsInternallyStabilizing A B C A_Kr B_Kr C_Kr ∧
      lqgCost (transferMatrix A B C) (transferMatrix A_Kr B_Kr C_Kr) ≤
        lInfNorm (1 + ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
            transferMatrix A B C) *
          (transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr))⁻¹ ^ 2 *
          (lqgCost (transferMatrix A B C) (transferMatrix A_K B_K C_K) +
            lqgModalS1 (transferMatrix A B C) (transferMatrix A_K B_K C_K)
              (transferMatrix A_Kr B_Kr C_Kr) +
            lqgModalS2 (transferMatrix A B C) (transferMatrix A_K B_K C_K)
              (transferMatrix A_Kr B_Kr C_Kr)) := by
  have hG_sp := isStrictlyProper_transferMatrix A B C
  have hK_sp := isStrictlyProper_transferMatrix A_K B_K C_K
  have hKr_sp := isStrictlyProper_transferMatrix A_Kr B_Kr C_Kr
  have h1GK := isUnit_one_sub_feedback hG_sp hK_sp.isProper
  have hF_sp : IsStrictlyProper (((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K)) :=
    isStrictlyProper_mul_isProper (isProper_mul_isStrictlyProper h1GK.2.1 hG_sp)
      (isStrictlyProper_sub hKr_sp hK_sp).isProper
  have hInv_rlinf' : MemRLInf (1 - ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K))⁻¹ := by
    have heq : (1 : Matrix p p (RatFunc ℝ)) + ((1 - transferMatrix A B C *
        transferMatrix A_K B_K C_K)⁻¹ * transferMatrix A B C) *
        (transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr) =
        1 - ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ * transferMatrix A B C) *
          (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) := by
      have hneg : transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr =
          -(transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) := by abel
      rw [hneg, Matrix.mul_neg, ← sub_eq_add_neg]
    rwa [← heq]
  have hcirc_ne : ∀ w ∈ sphere (0 : ℂ) 1,
      1 - cayleyMatrix (((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
        transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K))
        w default default ≠ 0 :=
    fun w hw ↦ siso_one_sub_cayleyMatrix_ne_zero_of_memRLInf hF_sp hXΔ_im hInv_rlinf' hw
  have hstab_r := theorem_modal_truncation_SISO_stable_of_winding hstab hKr_stab hKr_det hKr_im
    hXΔ_im hcirc_ne hwind
  exact ⟨hstab_r, (theorem_modal_truncation_SISO_lqg_bound hstab hstab_r hΔ_im).2⟩

/-- **Repaired `arxiv.tex` Theorem 3 (general SISO modal truncation, possibly unstable modes)**:
given a minimal SISO stabilizing controller `(A_K, B_K, C_K)` and Jordan-subset truncation
`(A_Kr, B_Kr, C_Kr)` with `HasNoImagPole (K - K_r)` (`Erratum 2b`), if `(1 + X Δ)⁻¹ ∈ RL_∞`
and `W(1 + X Δ) = rhpRootCount A_K.charpoly - rhpRootCount A_Kr.charpoly`, then `K_r` internally
stabilizes `(A, B, C)` and satisfies the repaired LQG bound
`J(K_r) ≤ ‖(1 + X Δ)⁻¹‖_{L_∞}² (J(K) + lqgModalS1 G K K_r + lqgModalS2 G K K_r)`. -/
theorem theorem_modal_truncation_SISO {n q q_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype q_r] [DecidableEq q_r]
    [Fintype m] [DecidableEq m] [Unique m] [Fintype p] [DecidableEq p] [Unique p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_Kr : Matrix q_r q_r ℝ} {B_Kr : Matrix q_r p ℝ} {C_Kr : Matrix m q_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hK_obs : A_K.IsObservable C_K)
    (hKr_stab : A_Kr.IsContinuousStabilizable B_Kr)
    (hKr_det : A_Kr.IsContinuousDetectable C_Kr)
    (hKr_im : HasNoImagPole (transferMatrix A_Kr B_Kr C_Kr))
    (hΔ_im : HasNoImagPole (transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr))
    {k : ℕ} {r : Fin k → ℕ} {μ : Fin k → ℂ} {hsum : ∑ i, r i = Fintype.card q}
    {B_blk : ∀ i, Matrix (Fin (r i)) p ℂ} {C_blk : ∀ i, Matrix m (Fin (r i)) ℂ}
    {P : (Matrix (Fin (Fintype.card q)) (Fin (Fintype.card q)) ℂ)ˣ}
    (hr_pos : ∀ i, 0 < r i)
    (hJ : P.val * (A_K.reindex (Fintype.equivFin q) (Fintype.equivFin q)).map Complex.ofRealHom *
        P.inv = Matrix.jordanNormalMatrix r μ hsum)
    (hK_sum : ratFuncRealToComplexMat (transferMatrix A_K B_K C_K) =
      ∑ i : Fin k, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
        (B_blk i) (C_blk i))
    (S_drop : Finset (Fin k))
    (hKr_sum : ratFuncRealToComplexMat (transferMatrix A_Kr B_Kr C_Kr) =
      ∑ i ∈ S_dropᶜ, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
        (B_blk i) (C_blk i))
    (hInv_rlinf : MemRLInf (1 + ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr))⁻¹)
    (hwind : TauCeti.Contour.windingNumber
        (fun t ↦ 1 - cayleyMatrix (((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
          transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K))
          (circleMap 0 1 t) default default) 0 (2 * Real.pi) 0 =
      (rhpRootCount A_K.charpoly : ℂ) - (rhpRootCount A_Kr.charpoly : ℂ)) :
    let G := transferMatrix A B C; let K := transferMatrix A_K B_K C_K
    let K_r := transferMatrix A_Kr B_Kr C_Kr
    let X := (1 - G * K)⁻¹ * G; let Δ := K - K_r
    IsInternallyStabilizing A B C A_Kr B_Kr C_Kr ∧
      lqgCost G K_r ≤
        lInfNorm (1 + X * Δ)⁻¹ ^ 2 * (lqgCost G K + lqgModalS1 G K K_r + lqgModalS2 G K K_r) :=
  theorem_modal_truncation_SISO_of_hasNoImagPole_XΔ hstab hKr_stab hKr_det hKr_im hΔ_im
    (siso_modal_closedLoop_products_memRHInf hstab hK_obs hr_pos hJ hK_sum S_drop
      hKr_sum).1.memRLInf.2
    hInv_rlinf hwind

/-- **Real modal-split specialization of Theorem 3**: when `K` splits over `ℝ` into retained and
truncated state-space realizations `K = K_r + Δ` (with `A_Kr` and `A_Δ` stabilizable/detectable,
no imaginary-axis poles, and `W(1 + X Δ) = n_p(K) - n_p(K_r)`), internal stability and the
repaired LQG bound follow directly without passing complex Jordan data. -/
theorem theorem_modal_truncation_SISO_of_real_modal_split {n q q_r q_d m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype q_r] [DecidableEq q_r] [Fintype q_d] [DecidableEq q_d]
    [Fintype m] [DecidableEq m] [Unique m] [Fintype p] [DecidableEq p] [Unique p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_Kr : Matrix q_r q_r ℝ} {B_Kr : Matrix q_r p ℝ} {C_Kr : Matrix m q_r ℝ}
    {A_d : Matrix q_d q_d ℝ} {B_d : Matrix q_d p ℝ} {C_d : Matrix m q_d ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hsplit : transferMatrix A_K B_K C_K =
      transferMatrix A_Kr B_Kr C_Kr + transferMatrix A_d B_d C_d)
    (hKr_stab : A_Kr.IsContinuousStabilizable B_Kr)
    (hKr_det : A_Kr.IsContinuousDetectable C_Kr)
    (hKr_im : HasNoImagPole (transferMatrix A_Kr B_Kr C_Kr))
    (hd_im : HasNoImagPole (transferMatrix A_d B_d C_d))
    (hXΔ_im : HasNoImagPole (((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K)))
    (hInv_rlinf : MemRLInf (1 + ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr))⁻¹)
    (hwind : TauCeti.Contour.windingNumber
        (fun t ↦ 1 - cayleyMatrix (((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
          transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K))
          (circleMap 0 1 t) default default) 0 (2 * Real.pi) 0 =
      (rhpRootCount A_K.charpoly : ℂ) - (rhpRootCount A_Kr.charpoly : ℂ)) :
    let G := transferMatrix A B C; let K := transferMatrix A_K B_K C_K
    let K_r := transferMatrix A_Kr B_Kr C_Kr
    let X := (1 - G * K)⁻¹ * G; let Δ := K - K_r
    IsInternallyStabilizing A B C A_Kr B_Kr C_Kr ∧
      lqgCost G K_r ≤
        lInfNorm (1 + X * Δ)⁻¹ ^ 2 * (lqgCost G K + lqgModalS1 G K K_r + lqgModalS2 G K K_r) := by
  have hΔ_im : HasNoImagPole (transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr) := by
    rw [show transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr =
      transferMatrix A_d B_d C_d by rw [hsplit]; abel]
    exact hd_im
  exact theorem_modal_truncation_SISO_of_hasNoImagPole_XΔ hstab hKr_stab hKr_det hKr_im hΔ_im
    hXΔ_im hInv_rlinf hwind

end RepairedTheorem3

end Papers.arxiv_2211_16291
