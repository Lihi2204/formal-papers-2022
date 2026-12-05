module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Luo, Haishan Ye, "Decentralized
   Stochastic Variance Reduced Extragradient Method", arXiv:2202.00509v1,
   https://arxiv.org/abs/2202.00509v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00509.McsvreUnconstrainedLemmas

/-!
# Unconstrained Lyapunov Contraction and Main Theorem for Multi-Consensus SVRE (`MC-SVRE`)

Section 4.1 and Appendix B.5–B.6 Lyapunov contraction (Lemma 4.4,
`\label{lem:scsc-unconstrained}`) and main unconstrained strongly-convex-strongly-concave
convergence and SFO/communication complexity theorem (Theorem 4.1,
`\label{thm:scsc-unconstrained}`) for Algorithm 2 (`MC-SVRE`, `\label{alg:dsvre}`) of Luo and Ye,
"Decentralized Stochastic Variance Reduced Extragradient Method" (`arXiv:2202.00509`).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2202_00509

/-! ### Lyapunov Contraction and Main Unconstrained Theorem -/

section LyapunovAndMainTheorem

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Consensus coupling coefficient `C = 8 L η (2 κ + 3 L η) / m` (`main.tex:417`). -/
noncomputable def mcsvreLyapunovC (m : ℕ) (L μ η : ℝ) : ℝ :=
  8 * L * η * (2 * (L / μ) + 3 * L * η) / (m : ℝ)

theorem mcsvreLyapunovC_def (m : ℕ) (L μ η : ℝ) :
    mcsvreLyapunovC m L μ η = 8 * L * η * (2 * (L / μ) + 3 * L * η) / (m : ℝ) := by rfl

/-- Reference-point Lyapunov weight `c₁ = (2 η μ + 4 p) / (η μ + 4 p)` (`main.tex:418`). -/
noncomputable def mcsvreLyapunovC1 (μ η p : ℝ) : ℝ :=
  (2 * η * μ + 4 * p) / (η * μ + 4 * p)

theorem mcsvreLyapunovC1_def (μ η p : ℝ) :
    mcsvreLyapunovC1 μ η p = (2 * η * μ + 4 * p) / (η * μ + 4 * p) := by rfl

/-- Consensus-error Lyapunov weight `c₂ = 3 / p` (`main.tex:419`). -/
noncomputable def mcsvreLyapunovC2 (p : ℝ) : ℝ :=
  3 / p

theorem mcsvreLyapunovC2_def (p : ℝ) :
    mcsvreLyapunovC2 p = 3 / p := by rfl

/-- Unconstrained `MC-SVRE` Lyapunov function `V_t` (`main.tex:414`, `appendix.tex:684`). -/
noncomputable def mcsvreLyapunovV (m : ℕ) (L μ η p : ℝ)
    (zStar : ZPoint E₁ E₂) (st : McsvreState E₁ E₂ m) : ℝ :=
  let c₁ := mcsvreLyapunovC1 μ η p
  let c₂ := mcsvreLyapunovC2 p
  let C := mcsvreLyapunovC m L μ η
  let denom := 1 + η * μ / 2 - c₁ * p
  ‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
    (c₁ / denom) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2 +
    (c₂ * C / denom) * mcsvreErrVecSq η st

theorem mcsvreLyapunovV_def (m : ℕ) (L μ η p : ℝ)
    (zStar : ZPoint E₁ E₂) (st : McsvreState E₁ E₂ m) :
    mcsvreLyapunovV m L μ η p zStar st =
      (let c₁ := mcsvreLyapunovC1 μ η p
       let c₂ := mcsvreLyapunovC2 p
       let C := mcsvreLyapunovC m L μ η
       let denom := 1 + η * μ / 2 - c₁ * p
       ‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
         (c₁ / denom) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2 +
         (c₂ * C / denom) * mcsvreErrVecSq η st) := by rfl

/-- Shared algebraic rate bounds on `(1 - p) / denom`, `(p + c₁ (1 - p)) / c₁`, and `denom > 0`
(`appendix.tex:616-649`), reused by both `lem_scsc_unconstrained` and `thm_scsc_constrained`. -/
theorem mcsvre_lyapunov_rate_bounds (hn : 0 < n) {L μ p η : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hp : p = (2 * (n : ℝ))⁻¹) (hη : η = (6 * Real.sqrt n * L)⁻¹) :
    let c₁ := mcsvreLyapunovC1 μ η p
    let denom := 1 + η * μ / 2 - c₁ * p
    let rate := 1 - (6 * ((n : ℝ) + 4 * (L / μ) * Real.sqrt n))⁻¹
    0 < c₁ ∧ c₁ ≤ 2 ∧ 0 < denom ∧ 0 ≤ rate ∧
      (1 - p) / denom ≤ rate ∧
      (p + c₁ * (1 - p)) / denom ≤ rate * (c₁ / denom) := by
  intro c₁ denom rate
  obtain ⟨hn_pos, hn_ge1, hsn_pos, hsn_ge1⟩ := nat_cast_pos_and_sqrt hn
  have hκ1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
  have hp_pos : 0 < p := by rw [hp]; positivity
  have hp_half : p ≤ 1 / 2 := by
    rw [hp, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hημ_eq : η * μ = (6 * (L / μ) * Real.sqrt n)⁻¹ := by
    rw [hη]; field_simp [hL.ne', hμ.ne', hsn_pos.ne']
  have hημ_pos : 0 < η * μ := mul_pos hη_pos hμ
  have hημ_le : η * μ ≤ 1 / 6 := by
    rw [hημ_eq, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
  have hd_c1 : 0 < η * μ + 4 * p := by positivity
  have hc1_pos : 0 < c₁ := by simp only [c₁, mcsvreLyapunovC1_def]; positivity
  have hc1_le2 : c₁ ≤ 2 := by
    simp only [c₁, mcsvreLyapunovC1_def]
    rw [div_le_iff₀ hd_c1]; linarith
  have hdenom_eq : denom =
      ((η * μ) ^ 2 + 2 * η * μ + 8 * p * (1 - p)) / (2 * (η * μ + 4 * p)) := by
    simp only [denom, c₁, mcsvreLyapunovC1_def]
    field_simp [hd_c1.ne']; ring
  have hp1_nn : 0 ≤ 1 - p := by linarith
  have hdenom_pos : 0 < denom := by rw [hdenom_eq]; positivity
  have hB_ge1 : 1 ≤ 6 * ((n : ℝ) + 4 * (L / μ) * Real.sqrt n) := by nlinarith
  have hrate0 : 0 ≤ rate := sub_nonneg.mpr (inv_le_one_of_one_le₀ hB_ge1)
  -- First contraction: `(1 - p) / denom ≤ 1 - η * μ / 4 ≤ rate` (`appendix.tex:617-627`)
  have hr1 : (1 - p) / denom ≤ rate := by
    have hstep1 : (1 - p) / denom ≤ 1 - η * μ / 4 := by
      rw [div_le_iff₀ hdenom_pos]
      have hgap2 : (1 - η * μ / 4) * denom - (1 - p) =
          η * μ * ((η * μ) * (2 - η * μ) + 8 * p ^ 2) / (8 * (η * μ + 4 * p)) := by
        rw [hdenom_eq]; field_simp [hd_c1.ne']; ring
      have hnum_nn : 0 ≤ η * μ * ((η * μ) * (2 - η * μ) + 8 * p ^ 2) :=
        mul_nonneg hημ_pos.le (by nlinarith [hημ_le, sq_nonneg p])
      linarith [div_nonneg hnum_nn (by positivity : 0 ≤ 8 * (η * μ + 4 * p))]
    have hstep2 : 1 - η * μ / 4 ≤ rate := by
      simp only [rate]
      have h4 : (6 * ((n : ℝ) + 4 * (L / μ) * Real.sqrt n))⁻¹ ≤ η * μ / 4 := by
        rw [hημ_eq]
        have heq : (6 * (L / μ) * Real.sqrt n)⁻¹ / 4 =
            (24 * (L / μ) * Real.sqrt n)⁻¹ := by ring
        rw [heq]
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
      linarith
    exact hstep1.trans hstep2
  -- Second contraction: `(p + c₁ (1 - p)) / c₁ ≤ 1 - (6 * (n + 4 κ √n))⁻¹` (`appendix.tex:630-635`)
  have hr2 : (p + c₁ * (1 - p)) / denom ≤ rate * (c₁ / denom) := by
    have hratio : (p + c₁ * (1 - p)) / c₁ ≤ rate := by
      simp only [c₁, mcsvreLyapunovC1_def, rate]
      have hc1_num_pos : 0 < 2 * η * μ + 4 * p := by positivity
      have h1 : (p + (2 * η * μ + 4 * p) / (η * μ + 4 * p) * (1 - p)) /
          ((2 * η * μ + 4 * p) / (η * μ + 4 * p)) =
          1 - p * (η * μ) / (2 * (η * μ) + 4 * p) := by
        field_simp [hd_c1.ne', hc1_num_pos.ne']; ring
      have h2 : p * (η * μ) / (2 * (η * μ) + 4 * p) =
          (4 * (n : ℝ) + 24 * (L / μ) * Real.sqrt n)⁻¹ := by
        rw [hp, hημ_eq]
        field_simp [hn_pos.ne', hsn_pos.ne', (by positivity : 0 < L / μ).ne']
        ring
      rw [h1, h2]
      have hinv : (6 * ((n : ℝ) + 4 * (L / μ) * Real.sqrt n))⁻¹ ≤
          (4 * (n : ℝ) + 24 * (L / μ) * Real.sqrt n)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
      linarith
    have hm := mul_le_mul_of_nonneg_right hratio (div_nonneg hc1_pos.le hdenom_pos.le)
    have hcancel : (p + c₁ * (1 - p)) / c₁ * (c₁ / denom) = (p + c₁ * (1 - p)) / denom := by
      field_simp [hc1_pos.ne', hdenom_pos.ne']
    rwa [hcancel] at hm
  exact ⟨hc1_pos, hc1_le2, hdenom_pos, hrate0, hr1, hr2⟩

/-- Target `FastMix` contraction tolerance `min (1 / √291) (1 / √(12 m n c₂ C))` for unconstrained
`MC-SVRE` (`main.tex:426`, `appendix.tex:605`). -/
noncomputable def mcsvreUnconstrainedRhoTarget (m n : ℕ) (L μ : ℝ) : ℝ :=
  let p := (2 * (n : ℝ))⁻¹
  let η := (6 * Real.sqrt n * L)⁻¹
  min (1 / Real.sqrt 291)
    (1 / Real.sqrt (12 * (m : ℝ) * (n : ℝ) * mcsvreLyapunovC2 p * mcsvreLyapunovC m L μ η))

theorem mcsvreUnconstrainedRhoTarget_def (m n : ℕ) (L μ : ℝ) :
    mcsvreUnconstrainedRhoTarget m n L μ =
      (let p := (2 * (n : ℝ))⁻¹
       let η := (6 * Real.sqrt n * L)⁻¹
       min (1 / Real.sqrt 291)
         (1 / Real.sqrt
           (12 * (m : ℝ) * (n : ℝ) * mcsvreLyapunovC2 p * mcsvreLyapunovC m L μ η))) := by rfl

/-- Explicit inner `FastMix` round count `K` for unconstrained `MC-SVRE` (`main.tex:426`),
achieving `O(√χ log(κ n))` rounds per iteration. -/
noncomputable def mcsvreUnconstrainedK (W : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) (L μ : ℝ) : ℕ :=
  Nat.ceil (4 * Real.sqrt (gossipChi W) *
    Real.log (Real.sqrt 14 / mcsvreUnconstrainedRhoTarget m n L μ))

theorem mcsvreUnconstrainedK_def (W : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) (L μ : ℝ) :
    mcsvreUnconstrainedK W n L μ =
      Nat.ceil (4 * Real.sqrt (gossipChi W) *
        Real.log (Real.sqrt 14 / mcsvreUnconstrainedRhoTarget m n L μ)) := by rfl

theorem mcsvreUnconstrainedRhoTarget_pos (hm : 0 < m) (hn : 0 < n) {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) :
    0 < mcsvreUnconstrainedRhoTarget m n L μ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [mcsvreUnconstrainedRhoTarget_def]
  dsimp only
  rw [mcsvreLyapunovC2_def, mcsvreLyapunovC_def]
  exact lt_min (by positivity) (div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity)))

/-- Unconstrained `MC-SVRE` Lyapunov linear contraction (`lem:scsc-unconstrained`,
`main.tex:411-427`). -/
theorem lem_scsc_unconstrained [CompleteSpace E₁] [CompleteSpace E₂]
    [Nontrivial (ZPoint E₁ E₂)] {L μ : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hsc : IsGlobalStronglyConvexConcave μ f)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    (hm : 0 < m) (hn : 0 < n) {p η : ℝ} (hp : p = (2 * (n : ℝ))⁻¹)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : η = (6 * Real.sqrt n * L)⁻¹)
    {K : ℕ} (hK : fastMixBound W K ≤ mcsvreUnconstrainedRhoTarget m n L μ)
    {st : McsvreState E₁ E₂ m} (hvv : st.vv = aggSaddleGrad gx gy st.vw)
    (hvs : Matrix.agentMean st.vs = Matrix.agentMean st.vv)
    {zStar : ZPoint E₁ E₂}
    (hzStar : IsSaddlePointOn Set.univ Set.univ (globalObjective f)
      (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2) :
    let μ_step := mcsvreStepMeasure m n hn p hp0 hp1
    ∫ ξ, mcsvreLyapunovV m L μ η p zStar (mcsvreStep id gx gy W p η K st ξ) ∂μ_step ≤
      (1 - (6 * ((n : ℝ) + 4 * (L / μ) * Real.sqrt n))⁻¹) *
        mcsvreLyapunovV m L μ η p zStar st := by
  intro μ_step
  have hL : 0 < L := hsmooth.pos
  have hμ : 0 < μ := hsc.pos
  have hμL : μ ≤ L := hsc.mu_le_L hm hn hsmooth
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set ρ := mcsvreUnconstrainedRhoTarget m n L μ
  have hρ_pos : 0 < ρ := mcsvreUnconstrainedRhoTarget_pos hm hn hL hμ
  have hρ_291 : ρ ≤ 1 / Real.sqrt 291 := by
    rw [show ρ = mcsvreUnconstrainedRhoTarget m n L μ from rfl, mcsvreUnconstrainedRhoTarget_def]
    exact min_le_left _ _
  have hρ_1 : fastMixBound W K ≤ 1 := by
    refine hK.trans (hρ_291.trans ?_)
    have hs : (1 : ℝ) ≤ Real.sqrt 291 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact div_le_one_of_le₀ hs (Real.sqrt_nonneg _)
  set c₁ := mcsvreLyapunovC1 μ η p
  set c₂ := mcsvreLyapunovC2 p
  set C := mcsvreLyapunovC m L μ η
  set denom := 1 + η * μ / 2 - c₁ * p
  set rate := 1 - (6 * ((n : ℝ) + 4 * (L / μ) * Real.sqrt n))⁻¹
  obtain ⟨hc1_pos, _, hdenom_pos, _, hr1, hr2⟩ :=
    mcsvre_lyapunov_rate_bounds hn hL hμ hμL hp hη
  have hzw : denom *
        (∫ ξ, ‖Matrix.agentMean (mcsvreStep id gx gy W p η K st ξ).vz - zStar‖ ^ 2 ∂μ_step) +
      c₁ * (∫ ξ, ‖Matrix.agentMean (mcsvreStep id gx gy W p η K st ξ).vw - zStar‖ ^ 2 ∂μ_step) ≤
      (1 - p) * ‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
        (p + c₁ * (1 - p)) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2 -
        mcsvreExpectedDelta id gx gy W hn p hp0 hp1 η K st / (3 * (n : ℝ)) +
        8 * L * η * (2 * (L / μ) + 3 * L * η) * mcsvreErrVecSq η st / (m : ℝ) :=
    lem_zw hsmooth hsc W hm hn hp hp0 hp1 hη c₁ hρ_1 hvv hvs hzStar
  have herr : (∫ ξ, mcsvreErrVecSq η (mcsvreStep id gx gy W p η K st ξ) ∂μ_step) ≤
      (1 - (3 * (n : ℝ))⁻¹) * mcsvreErrVecSq η st +
        4 * ρ ^ 2 * (m : ℝ) * mcsvreExpectedDelta id gx gy W hn p hp0 hp1 η K st :=
    lem_error hsmooth W hn hp hp0 hp1 hη hK hρ_291 hvv
  have hC_pos : 0 < C := by
    simp only [C, mcsvreLyapunovC_def]; rw [hη]; positivity
  have hc2_pos : 0 < c₂ := by simp only [c₂, mcsvreLyapunovC2_def]; rw [hp]; positivity
  have hcancel_delta : 4 * c₂ * C * ρ ^ 2 * (m : ℝ) ≤ (3 * (n : ℝ))⁻¹ := by
    have hρ_c : ρ ≤ 1 / Real.sqrt (12 * (m : ℝ) * (n : ℝ) * c₂ * C) := by
      rw [show ρ = mcsvreUnconstrainedRhoTarget m n L μ from rfl, mcsvreUnconstrainedRhoTarget_def]
      simpa only [c₂, C, ← hp, ← hη] using min_le_right _ _
    have hsq := (pow_le_pow_left₀ hρ_pos.le hρ_c 2).trans_eq
      (by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)])
    have hm1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * c₂ * C * (m : ℝ))
    refine (by linarith : 4 * c₂ * C * ρ ^ 2 * (m : ℝ) ≤
      4 * c₂ * C * (m : ℝ) * (1 / (12 * (m : ℝ) * (n : ℝ) * c₂ * C))).trans_eq ?_
    field_simp [hm_pos.ne', hn_pos.ne', hc2_pos.ne', hC_pos.ne']; ring
  have hm_err := mul_le_mul_of_nonneg_left herr (mul_pos hc2_pos hC_pos).le
  have hdelta_nn := mcsvreExpectedDelta_nonneg id gx gy W hn p hp0 hp1 η K st
  have hdrop_delta : 0 ≤ ((3 * (n : ℝ))⁻¹ - 4 * c₂ * C * ρ ^ 2 * (m : ℝ)) *
      mcsvreExpectedDelta id gx gy W hn p hp0 hp1 η K st :=
    mul_nonneg (sub_nonneg.mpr hcancel_delta) hdelta_nn
  have hC_eq : 8 * L * η * (2 * (L / μ) + 3 * L * η) * mcsvreErrVecSq η st / (m : ℝ) =
      C * mcsvreErrVecSq η st := by simp only [C, mcsvreLyapunovC_def]; ring
  rw [hC_eq] at hzw
  have hcomb_raw : denom *
        (∫ ξ, ‖Matrix.agentMean (mcsvreStep id gx gy W p η K st ξ).vz - zStar‖ ^ 2 ∂μ_step) +
      c₁ * (∫ ξ, ‖Matrix.agentMean (mcsvreStep id gx gy W p η K st ξ).vw - zStar‖ ^ 2 ∂μ_step) +
      (c₂ * C) * (∫ ξ, mcsvreErrVecSq η (mcsvreStep id gx gy W p η K st ξ) ∂μ_step) ≤
      (1 - p) * ‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
        (p + c₁ * (1 - p)) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2 +
        (1 + c₂ * (1 - (3 * (n : ℝ))⁻¹)) * C * mcsvreErrVecSq η st := by
    generalize (∫ ξ, ‖Matrix.agentMean (mcsvreStep id gx gy W p η K st ξ).vz - zStar‖ ^ 2
      ∂μ_step) = I_vz at hzw ⊢
    generalize (∫ ξ, ‖Matrix.agentMean (mcsvreStep id gx gy W p η K st ξ).vw - zStar‖ ^ 2
      ∂μ_step) = I_vw at hzw ⊢
    generalize (∫ ξ, mcsvreErrVecSq η (mcsvreStep id gx gy W p η K st ξ) ∂μ_step) = I_err
      at hm_err ⊢
    set Δ := mcsvreExpectedDelta id gx gy W hn p hp0 hp1 η K st
    set E := mcsvreErrVecSq η st
    linarith [show -(Δ / (3 * (n : ℝ))) +
          c₂ * C * ((1 - (3 * (n : ℝ))⁻¹) * E + 4 * ρ ^ 2 * (m : ℝ) * Δ) +
          ((3 * (n : ℝ))⁻¹ - 4 * c₂ * C * ρ ^ 2 * (m : ℝ)) * Δ =
        (c₂ * (1 - (3 * (n : ℝ))⁻¹)) * (C * E) by ring,
      show C * E + (c₂ * (1 - (3 * (n : ℝ))⁻¹)) * (C * E) =
        (1 + c₂ * (1 - (3 * (n : ℝ))⁻¹)) * C * E by ring]
  have hdiv := mul_le_mul_of_nonneg_left hcomb_raw (inv_nonneg.mpr hdenom_pos.le)
  -- Express LHS as `∫ ξ, mcsvreLyapunovV ...`
  have hlhs_eq : (∫ ξ, mcsvreLyapunovV m L μ η p zStar
        (mcsvreStep id gx gy W p η K st ξ) ∂μ_step) =
      denom⁻¹ * (denom *
        (∫ ξ, ‖Matrix.agentMean (mcsvreStep id gx gy W p η K st ξ).vz - zStar‖ ^ 2 ∂μ_step) +
        c₁ * (∫ ξ, ‖Matrix.agentMean (mcsvreStep id gx gy W p η K st ξ).vw - zStar‖ ^ 2 ∂μ_step) +
        (c₂ * C) * (∫ ξ, mcsvreErrVecSq η (mcsvreStep id gx gy W p η K st ξ) ∂μ_step)) := by
    simp_rw [mcsvreLyapunovV_def]
    rw [integral_add (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
        (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
      integral_add (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
        (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
      integral_const_mul, integral_const_mul]
    change (∫ ξ, ‖Matrix.agentMean (mcsvreStep id gx gy W p η K st ξ).vz - zStar‖ ^ 2 ∂μ_step) +
        (c₁ / denom) *
          (∫ ξ, ‖Matrix.agentMean (mcsvreStep id gx gy W p η K st ξ).vw - zStar‖ ^ 2 ∂μ_step) +
        (c₂ * C / denom) *
          (∫ ξ, mcsvreErrVecSq η (mcsvreStep id gx gy W p η K st ξ) ∂μ_step) = _
    rw [mul_add, mul_add, inv_mul_cancel_left₀ hdenom_pos.ne']
    ring
  have hr3 : (1 + c₂ * (1 - (3 * (n : ℝ))⁻¹)) * C / denom ≤ rate * (c₂ * C / denom) := by
    have hc2_eq : c₂ = 6 * (n : ℝ) := by
      simp only [c₂, mcsvreLyapunovC2_def]; rw [hp]; field_simp [hn_pos.ne']; ring
    have h1 : (1 + c₂ * (1 - (3 * (n : ℝ))⁻¹)) / c₂ = 1 - (6 * (n : ℝ))⁻¹ := by
      rw [hc2_eq]; field_simp [hn_pos.ne']; ring
    have h2 : 1 - (6 * (n : ℝ))⁻¹ ≤ rate := by
      simp only [rate]
      have hle : (6 * ((n : ℝ) + 4 * (L / μ) * Real.sqrt n))⁻¹ ≤ (6 * (n : ℝ))⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr
          (by linarith [mul_pos (div_pos hL hμ) (Real.sqrt_pos.mpr hn_pos)])
      linarith
    have hm := mul_le_mul_of_nonneg_right (h1.le.trans h2)
      (by positivity : 0 ≤ c₂ * C / denom)
    have hcancel : (1 + c₂ * (1 - (3 * (n : ℝ))⁻¹)) / c₂ * (c₂ * C / denom) =
        (1 + c₂ * (1 - (3 * (n : ℝ))⁻¹)) * C / denom := by
      field_simp [hc2_pos.ne', hdenom_pos.ne']
    rwa [hcancel] at hm
  have hm_r1 := mul_le_mul_of_nonneg_right hr1 (sq_nonneg ‖Matrix.agentMean st.vz - zStar‖)
  have hm_r2 := mul_le_mul_of_nonneg_right hr2 (sq_nonneg ‖Matrix.agentMean st.vw - zStar‖)
  have hm_r3 := mul_le_mul_of_nonneg_right hr3 (mcsvreErrVecSq_nonneg η st)
  rw [hlhs_eq, mcsvreLyapunovV_def]
  dsimp only
  refine hdiv.trans ?_
  have hdiv_expand : denom⁻¹ * ((1 - p) * ‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
        (p + c₁ * (1 - p)) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2 +
        (1 + c₂ * (1 - (3 * (n : ℝ))⁻¹)) * C * mcsvreErrVecSq η st) =
      ((1 - p) / denom) * ‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
        ((p + c₁ * (1 - p)) / denom) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2 +
        ((1 + c₂ * (1 - (3 * (n : ℝ))⁻¹)) * C / denom) * mcsvreErrVecSq η st := by
    ring
  rw [hdiv_expand]
  simp only [denom, c₁, c₂, C, rate] at hm_r3 ⊢
  linarith [show (1 - (6 * ((n : ℝ) + 4 * (L / μ) * Real.sqrt n))⁻¹) *
        (‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
          mcsvreLyapunovC1 μ η p / (1 + η * μ / 2 - mcsvreLyapunovC1 μ η p * p) *
            ‖Matrix.agentMean st.vw - zStar‖ ^ 2 +
          mcsvreLyapunovC2 p * mcsvreLyapunovC m L μ η /
            (1 + η * μ / 2 - mcsvreLyapunovC1 μ η p * p) * mcsvreErrVecSq η st) =
      (1 - (6 * ((n : ℝ) + 4 * (L / μ) * Real.sqrt n))⁻¹) *
          ‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
        (1 - (6 * ((n : ℝ) + 4 * (L / μ) * Real.sqrt n))⁻¹) *
          (mcsvreLyapunovC1 μ η p / (1 + η * μ / 2 - mcsvreLyapunovC1 μ η p * p)) *
            ‖Matrix.agentMean st.vw - zStar‖ ^ 2 +
        (1 - (6 * ((n : ℝ) + 4 * (L / μ) * Real.sqrt n))⁻¹) *
          (mcsvreLyapunovC2 p * mcsvreLyapunovC m L μ η /
            (1 + η * μ / 2 - mcsvreLyapunovC1 μ η p * p)) * mcsvreErrVecSq η st by ring]

/-- Initial `FastMix` round count `K₀` for unconstrained `MC-SVRE` (`main.tex:437`). -/
noncomputable def mcsvreUnconstrainedK₀ (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    (L μ : ℝ) (z₀ : ZPoint E₁ E₂) (ε : ℝ) : ℕ :=
  let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
  Nat.ceil (4 * Real.sqrt (gossipChi W) *
    Real.log (Real.sqrt 14 *
      Real.sqrt (10 * (L / μ) * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ ^ 2 /
        (3 * (m : ℝ) * Real.sqrt n * L ^ 2 * ε))))

theorem mcsvreUnconstrainedK₀_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    (L μ : ℝ) (z₀ : ZPoint E₁ E₂) (ε : ℝ) :
    mcsvreUnconstrainedK₀ gx gy W L μ z₀ ε =
      (let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
       Nat.ceil (4 * Real.sqrt (gossipChi W) *
         Real.log (Real.sqrt 14 *
           Real.sqrt (10 * (L / μ) * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ ^ 2 /
             (3 * (m : ℝ) * Real.sqrt n * L ^ 2 * ε))))) := by rfl

/-- Outer iteration count `T = ⌈6 (n + 4 κ √n) log((6 ‖z₀ - zStar‖ ^ 2 + ε) / ε)⌉` for
unconstrained `MC-SVRE` (`main.tex:436`). -/
noncomputable def mcsvreUnconstrainedT (n : ℕ) (L μ : ℝ) (z₀ zStar : ZPoint E₁ E₂) (ε : ℝ) : ℕ :=
  Nat.ceil (6 * ((n : ℝ) + 4 * (L / μ) * Real.sqrt n) *
    Real.log ((6 * ‖z₀ - zStar‖ ^ 2 + ε) / ε))

omit [InnerProductSpace ℝ E₁] [InnerProductSpace ℝ E₂] in
theorem mcsvreUnconstrainedT_def (n : ℕ) (L μ : ℝ) (z₀ zStar : ZPoint E₁ E₂) (ε : ℝ) :
    mcsvreUnconstrainedT n L μ z₀ zStar ε =
      Nat.ceil (6 * ((n : ℝ) + 4 * (L / μ) * Real.sqrt n) *
        Real.log ((6 * ‖z₀ - zStar‖ ^ 2 + ε) / ε)) := by rfl

/-- Main unconstrained strongly-convex-strongly-concave convergence and complexity theorem for
Algorithm 2 (`MC-SVRE`, `thm:scsc-unconstrained`, `main.tex:432-444`): for `2 ≤ n`, achieves
`E[‖bz_T - zStar‖ ^ 2] ≤ ε` with expected SFO calls `n + (3 / 2) * T = O((n + κ √n) log(1/ε))` per
agent and `O((n + κ √n) √χ log(κ n) log(1/ε))` communication rounds. -/
theorem thm_scsc_unconstrained [CompleteSpace E₁] [CompleteSpace E₂]
    [Nontrivial (ZPoint E₁ E₂)] {L μ ε : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hsc : IsGlobalStronglyConvexConcave μ f)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    (hm : 0 < m) (hn2 : 2 ≤ n) (hε : 0 < ε) {z₀ zStar : ZPoint E₁ E₂}
    (hzStar : IsSaddlePointOn Set.univ Set.univ (globalObjective f)
      (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2) :
    let hn : 0 < n := by omega
    let p : ℝ := (2 * (n : ℝ))⁻¹
    have hp0 : 0 ≤ p := inv_nonneg.mpr (by positivity)
    have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)
    let η : ℝ := (6 * Real.sqrt n * L)⁻¹
    let K : ℕ := mcsvreUnconstrainedK W n L μ
    let K₀ : ℕ := mcsvreUnconstrainedK₀ gx gy W L μ z₀ ε
    let T : ℕ := mcsvreUnconstrainedT n L μ z₀ zStar ε
    let μ_run := mcsvreRunMeasure m n hn p hp0 hp1 T
    let κ := L / μ
    let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
    (∫ ω, ‖Matrix.agentMean (mcsvreRun id gx gy W p η K₀ K z₀ T ω).vz - zStar‖ ^ 2 ∂μ_run ≤ ε) ∧
      (∫ ω, (mcsvreSfoCallsPerAgent n T ω : ℝ) ∂μ_run ≤
        (n : ℝ) + 9 * ((n : ℝ) + 4 * κ * Real.sqrt n) *
          Real.log ((6 * ‖z₀ - zStar‖ ^ 2 + ε) / ε) + 3 / 2) ∧
      (mcsvreCommRounds K₀ K T : ℝ) ≤
        (4 * Real.sqrt (gossipChi W) *
          max 0 (Real.log (Real.sqrt 14 *
            Real.sqrt (10 * κ * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ ^ 2 /
              (3 * (m : ℝ) * Real.sqrt n * L ^ 2 * ε)))) + 1) +
        4 * (4 * Real.sqrt (gossipChi W) *
          Real.log (Real.sqrt 14 / mcsvreUnconstrainedRhoTarget m n L μ) + 1) *
          (6 * ((n : ℝ) + 4 * κ * Real.sqrt n) *
            Real.log ((6 * ‖z₀ - zStar‖ ^ 2 + ε) / ε) + 1) := by
  intro hn p hp0 hp1 η K K₀ T μ_run κ g₀
  have hL : 0 < L := hsmooth.pos
  have hμ : 0 < μ := hsc.pos
  have hμL : μ ≤ L := hsc.mu_le_L hm hn hsmooth
  have hκ1 : 1 ≤ κ := (one_le_div hμ).mpr hμL
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨hn_pos, _, hsn_pos, hsn_ge1⟩ := nat_cast_pos_and_sqrt hn
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2
  have hρ_pos := mcsvreUnconstrainedRhoTarget_pos hm hn hL hμ
  have hK_bound : fastMixBound W K ≤ mcsvreUnconstrainedRhoTarget m n L μ :=
    fastMixBound_le_of_ceil W hρ_pos (le_of_eq (mcsvreUnconstrainedK_def W n L μ).symm)
  set rate := 1 - (6 * ((n : ℝ) + 4 * κ * Real.sqrt n))⁻¹
  obtain ⟨hc1_pos, hc1_le2, hdenom_pos, hrate0, _, _⟩ :=
    mcsvre_lyapunov_rate_bounds hn hL hμ hμL (rfl : p = (2 * (n : ℝ))⁻¹)
      (rfl : η = (6 * Real.sqrt n * L)⁻¹)
  -- Iterated tower expectation: `E[V_t] ≤ rate^t * V_0`
  have hiter : ∀ t : ℕ,
      ∫ ω, mcsvreLyapunovV m L μ η p zStar (mcsvreRun id gx gy W p η K₀ K z₀ t ω)
          ∂(mcsvreRunMeasure m n hn p hp0 hp1 t) ≤
        rate ^ t * mcsvreLyapunovV m L μ η p zStar (mcsvreInit gx gy W K₀ z₀) := by
    intro t
    induction t with
    | zero =>
      rw [integral_mcsvreRunMeasure_zero, mcsvreRun_zero, pow_zero, one_mul]
    | succ t ih =>
      rw [integral_mcsvreRunMeasure_succ]
      have hstep_le : ∀ hist : Fin t → StepSample m n,
          (∫ ξ, mcsvreLyapunovV m L μ η p zStar
              (mcsvreRun id gx gy W p η K₀ K z₀ (t + 1) (Fin.snoc hist ξ))
              ∂(mcsvreStepMeasure m n hn p hp0 hp1)) ≤
            rate * mcsvreLyapunovV m L μ η p zStar
              (mcsvreRun id gx gy W p η K₀ K z₀ t hist) := fun hist ↦ by
        simp_rw [mcsvreRun_snoc]
        have hvv := mcsvreRun_vv_eq id gx gy W p η K₀ K z₀ t hist
        have hvs : Matrix.agentMean (mcsvreRun id gx gy W p η K₀ K z₀ t hist).vs =
            Matrix.agentMean (mcsvreRun id gx gy W p η K₀ K z₀ t hist).vv := by
          rw [hvv]; exact lem_stst12_s id gx gy W p η K₀ K z₀ t hist
        exact lem_scsc_unconstrained hsmooth hsc W hm hn rfl hp0 hp1 rfl hK_bound hvv hvs hzStar
      refine (integral_mcsvreRunMeasure_mono m n hn p hp0 hp1 t hstep_le).trans ?_
      rw [integral_const_mul, pow_succ, mul_comm (rate ^ t) rate, mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hrate0
  -- Upper bound `V_0 ≤ 6 * ‖z₀ - zStar‖ ^ 2 + ε` (`appendix.tex:660-714`)
  have hV0_le : mcsvreLyapunovV m L μ η p zStar (mcsvreInit gx gy W K₀ z₀) ≤
      6 * ‖z₀ - zStar‖ ^ 2 + ε := by
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    set c₁ := mcsvreLyapunovC1 μ η p
    set c₂ := mcsvreLyapunovC2 p
    set C := mcsvreLyapunovC m L μ η
    set denom := 1 + η * μ / 2 - c₁ * p
    have hp_quarter : p ≤ 1 / 4 := by
      simp only [p]; rw [← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hdenom_half : 1 / 2 ≤ denom := by
      have hcp : c₁ * p ≤ 1 / 2 :=
        (mul_le_mul hc1_le2 hp_quarter hp0 (by norm_num)).trans_eq (by norm_num)
      have hημ0 : 0 ≤ η * μ / 2 := by positivity
      simp only [denom]; linarith
    have hc1_div_le : c₁ / denom ≤ 4 := by
      rw [div_le_iff₀ hdenom_pos]; linarith
    have hc2C_div_le : c₂ * C / denom ≤ 120 * κ * Real.sqrt n / (m : ℝ) := by
      have hc2C : c₂ * C = 4 * (4 * κ * Real.sqrt n + 1) / (m : ℝ) := by
        simp only [c₂, C, mcsvreLyapunovC2_def, mcsvreLyapunovC_def, p, η, κ]
        field_simp [hm_pos.ne', hn_pos.ne', hsn_pos.ne', hL.ne', hμ.ne']
        rw [Real.sq_sqrt hn_pos.le]; ring
      have hc2C_le : c₂ * C ≤ 20 * κ * Real.sqrt n / (m : ℝ) := by
        rw [hc2C]
        refine div_le_div_of_nonneg_right ?_ hm_pos.le
        linarith [one_le_mul_of_one_le_of_one_le hκ1 hsn_ge1]
      rw [div_le_iff₀ hdenom_pos]
      have hm_d := mul_le_mul_of_nonneg_left hdenom_half
        (by positivity : 0 ≤ 120 * κ * Real.sqrt n / (m : ℝ))
      have hpos : 0 ≤ κ * Real.sqrt n / (m : ℝ) := by positivity
      linarith [show 120 * κ * Real.sqrt n / (m : ℝ) * (1 / 2) =
        20 * κ * Real.sqrt n / (m : ℝ) + 40 * (κ * Real.sqrt n / (m : ℝ)) by ring]
    have hr0 : mcsvreErrVecSq η (mcsvreInit gx gy W K₀ z₀) =
        η ^ 2 * ‖fastMix W K₀ g₀ - replicateLp (Matrix.agentMean g₀)‖ ^ 2 := by
      rw [mcsvreErrVecSq_def, mcsvreInit_vz, mcsvreInit_vw, mcsvreInit_vs,
        agentMean_replicateLp, sub_self, norm_zero, agentMean_fastMix]
      simp [g₀]
    have hinit_tracker : (120 * κ * Real.sqrt n / (m : ℝ)) *
          (η ^ 2 * ‖fastMix W K₀ g₀ - replicateLp (Matrix.agentMean g₀)‖ ^ 2) ≤ ε := by
      have halg : (120 * κ * Real.sqrt n / (m : ℝ)) * η ^ 2 =
          10 * κ / (3 * (m : ℝ) * Real.sqrt n * L ^ 2) := by
        simp only [η]
        have hsq : (6 * Real.sqrt n * L)⁻¹ ^ 2 = (36 * (n : ℝ) * L ^ 2)⁻¹ := by
          rw [inv_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
        rw [hsq]
        field_simp [hm_pos.ne', hn_pos.ne', hsn_pos.ne', hL.ne']
        rw [Real.sq_sqrt hn_pos.le]; ring
      rw [← mul_assoc, halg]
      by_cases hg0 : ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ = 0
      · have hle := (lem_fm W K₀ g₀).2
        rw [hg0, mul_zero] at hle
        have h0 : ‖fastMix W K₀ g₀ - replicateLp (Matrix.agentMean g₀)‖ = 0 :=
          le_antisymm hle (norm_nonneg _)
        rw [h0]; simp [hε.le]
      · have hg_pos : 0 < ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
        set ρ₀ := Real.sqrt (3 * (m : ℝ) * Real.sqrt n * L ^ 2 * ε /
          (10 * κ * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ ^ 2))
        have hρ₀_pos : 0 < ρ₀ := Real.sqrt_pos.mpr (by positivity)
        have hK₀_ge : Nat.ceil (4 * Real.sqrt (gossipChi W) * Real.log (Real.sqrt 14 / ρ₀)) ≤
            K₀ := by
          have hdiv : Real.sqrt 14 / ρ₀ = Real.sqrt 14 *
              Real.sqrt (10 * κ * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ ^ 2 /
                (3 * (m : ℝ) * Real.sqrt n * L ^ 2 * ε)) := by
            simp only [ρ₀]
            rw [div_eq_mul_inv, ← Real.sqrt_inv, inv_div]
          rw [hdiv]; exact le_of_eq (mcsvreUnconstrainedK₀_def gx gy W L μ z₀ ε).symm
        have hfm := norm_fastMix_sub_replicateLp_le W K₀
          (fastMixBound_le_of_ceil W hρ₀_pos hK₀_ge) g₀
        have hfm_sq : ‖fastMix W K₀ g₀ - replicateLp (Matrix.agentMean g₀)‖ ^ 2 ≤
            3 * (m : ℝ) * Real.sqrt n * L ^ 2 * ε / (10 * κ) := by
          refine (pow_le_pow_left₀ (norm_nonneg _) hfm 2).trans_eq ?_
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          field_simp [hg_pos.ne', (by positivity : 0 < 10 * κ).ne']
        refine (mul_le_mul_of_nonneg_left hfm_sq (by positivity)).trans_eq ?_
        field_simp [hm_pos.ne', hsn_pos.ne', hL.ne', (by positivity : 0 < κ).ne']
    rw [mcsvreLyapunovV_def]
    dsimp only
    rw [mcsvreInit_vz, mcsvreInit_vw, agentMean_replicateLp, hr0]
    have hm1 := mul_le_mul_of_nonneg_right hc1_div_le (sq_nonneg ‖z₀ - zStar‖)
    have hm2 := mul_le_mul_of_nonneg_right hc2C_div_le
      (mul_nonneg (sq_nonneg η) (sq_nonneg ‖fastMix W K₀ g₀ - replicateLp (Matrix.agentMean g₀)‖))
    linarith [sq_nonneg ‖z₀ - zStar‖]
  -- Conclude `E[‖bz_T - zStar‖ ^ 2] ≤ ε`
  have hvz_le_V : ∀ ω : Fin T → StepSample m n,
      ‖Matrix.agentMean (mcsvreRun id gx gy W p η K₀ K z₀ T ω).vz - zStar‖ ^ 2 ≤
        mcsvreLyapunovV m L μ η p zStar (mcsvreRun id gx gy W p η K₀ K z₀ T ω) := fun ω ↦ by
    rw [mcsvreLyapunovV_def]; dsimp only
    have h1 : 0 ≤ mcsvreLyapunovC1 μ η p /
        (1 + η * μ / 2 - mcsvreLyapunovC1 μ η p * p) *
        ‖Matrix.agentMean (mcsvreRun id gx gy W p η K₀ K z₀ T ω).vw - zStar‖ ^ 2 :=
      mul_nonneg (div_nonneg hc1_pos.le hdenom_pos.le) (sq_nonneg _)
    have h2 : 0 ≤ mcsvreLyapunovC2 p * mcsvreLyapunovC m L μ η /
        (1 + η * μ / 2 - mcsvreLyapunovC1 μ η p * p) *
        mcsvreErrVecSq η (mcsvreRun id gx gy W p η K₀ K z₀ T ω) := by
      have hc2p : 0 ≤ mcsvreLyapunovC2 p := by rw [mcsvreLyapunovC2_def]; positivity
      have hCp : 0 ≤ mcsvreLyapunovC m L μ η := by rw [mcsvreLyapunovC_def]; positivity
      exact mul_nonneg (div_nonneg (mul_nonneg hc2p hCp) hdenom_pos.le)
        (mcsvreErrVecSq_nonneg _ _)
    linarith
  have hconv : ∫ ω, ‖Matrix.agentMean (mcsvreRun id gx gy W p η K₀ K z₀ T ω).vz - zStar‖ ^ 2
        ∂μ_run ≤ ε := by
    have h1 := (integral_mcsvreRunMeasure_mono m n hn p hp0 hp1 T hvz_le_V).trans (hiter T)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hV0_le (pow_nonneg hrate0 T))
    refine h2.trans ?_
    set B := 6 * ((n : ℝ) + 4 * κ * Real.sqrt n)
    have hB_pos : 0 < B := by positivity
    set M0 := (6 * ‖z₀ - zStar‖ ^ 2 + ε) / ε
    have hM0_ge1 : 1 ≤ M0 := by
      simp only [M0]; rw [one_le_div hε]; linarith [sq_nonneg ‖z₀ - zStar‖]
    have hT_ge : B * Real.log M0 ≤ (T : ℝ) := by
      rw [show T = mcsvreUnconstrainedT n L μ z₀ zStar ε from rfl, mcsvreUnconstrainedT_def]
      exact Nat.le_ceil _
    have hlog_le : Real.log M0 ≤ (T : ℝ) * B⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hB_pos]; linarith
    have hpow : rate ^ T ≤ M0⁻¹ := by
      have hexp1 : rate ≤ Real.exp (-B⁻¹) := by
        simp only [rate, B]; linarith [Real.add_one_le_exp (-B⁻¹)]
      calc rate ^ T ≤ (Real.exp (-B⁻¹)) ^ T := pow_le_pow_left₀ hrate0 hexp1 T
        _ = Real.exp (-(T : ℝ) * B⁻¹) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log M0) := Real.exp_le_exp.mpr (by linarith)
        _ = M0⁻¹ := by rw [Real.exp_neg, Real.exp_log (lt_of_lt_of_le zero_lt_one hM0_ge1)]
    calc rate ^ T * (6 * ‖z₀ - zStar‖ ^ 2 + ε)
        ≤ M0⁻¹ * (6 * ‖z₀ - zStar‖ ^ 2 + ε) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = ε := by
          simp only [M0]
          have hd : 0 < 6 * ‖z₀ - zStar‖ ^ 2 + ε := by positivity
          field_simp [hε.ne', hd.ne']
  -- Expected SFO and communication complexity bounds
  have hlogT_nn : 0 ≤ Real.log ((6 * ‖z₀ - zStar‖ ^ 2 + ε) / ε) :=
    Real.log_nonneg ((one_le_div hε).mpr (by linarith [sq_nonneg ‖z₀ - zStar‖]))
  have hT_lt : (T : ℝ) ≤
      6 * ((n : ℝ) + 4 * κ * Real.sqrt n) * Real.log ((6 * ‖z₀ - zStar‖ ^ 2 + ε) / ε) + 1 := by
    rw [show T = mcsvreUnconstrainedT n L μ z₀ zStar ε from rfl, mcsvreUnconstrainedT_def]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hsfo : ∫ ω, (mcsvreSfoCallsPerAgent n T ω : ℝ) ∂μ_run ≤
      (n : ℝ) + 9 * ((n : ℝ) + 4 * κ * Real.sqrt n) *
        Real.log ((6 * ‖z₀ - zStar‖ ^ 2 + ε) / ε) + 3 / 2 := by
    rw [integral_mcsvreSfoCallsPerAgent_half_inv m n hn T]
    linarith
  have hcomm : (mcsvreCommRounds K₀ K T : ℝ) ≤
      (4 * Real.sqrt (gossipChi W) *
        max 0 (Real.log (Real.sqrt 14 *
          Real.sqrt (10 * κ * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ ^ 2 /
            (3 * (m : ℝ) * Real.sqrt n * L ^ 2 * ε)))) + 1) +
      4 * (4 * Real.sqrt (gossipChi W) *
        Real.log (Real.sqrt 14 / mcsvreUnconstrainedRhoTarget m n L μ) + 1) *
        (6 * ((n : ℝ) + 4 * κ * Real.sqrt n) *
          Real.log ((6 * ‖z₀ - zStar‖ ^ 2 + ε) / ε) + 1) := by
    have hlogK_nn : 0 ≤ Real.log (Real.sqrt 14 / mcsvreUnconstrainedRhoTarget m n L μ) := by
      refine Real.log_nonneg ((one_le_div hρ_pos).mpr ?_)
      have h1 : mcsvreUnconstrainedRhoTarget m n L μ ≤ 1 / Real.sqrt 291 := by
        rw [mcsvreUnconstrainedRhoTarget_def]; exact min_le_left _ _
      have hs1 : (1 : ℝ) ≤ Real.sqrt 291 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hs14 : (1 : ℝ) ≤ Real.sqrt 14 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact (h1.trans (div_le_one_of_le₀ hs1 (Real.sqrt_nonneg _))).trans hs14
    have hK_lt : (K : ℝ) ≤ 4 * Real.sqrt (gossipChi W) *
        Real.log (Real.sqrt 14 / mcsvreUnconstrainedRhoTarget m n L μ) + 1 := by
      rw [show K = mcsvreUnconstrainedK W n L μ from rfl, mcsvreUnconstrainedK_def]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have hK₀_le_max : K₀ ≤ Nat.ceil (4 * Real.sqrt (gossipChi W) *
        max 0 (Real.log (Real.sqrt 14 *
          Real.sqrt (10 * κ * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ ^ 2 /
            (3 * (m : ℝ) * Real.sqrt n * L ^ 2 * ε))))) := by
      rw [show K₀ = mcsvreUnconstrainedK₀ gx gy W L μ z₀ ε from rfl, mcsvreUnconstrainedK₀_def]
      exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    have hK₀_lt : (K₀ : ℝ) ≤ 4 * Real.sqrt (gossipChi W) *
        max 0 (Real.log (Real.sqrt 14 *
          Real.sqrt (10 * κ * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ ^ 2 /
            (3 * (m : ℝ) * Real.sqrt n * L ^ 2 * ε)))) + 1 :=
      (Nat.cast_le.mpr hK₀_le_max).trans
        (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (le_max_left _ _))).le
    rw [mcsvreCommRounds_def]; push_cast
    have hKT := mul_le_mul hK_lt hT_lt (Nat.cast_nonneg T) (by positivity)
    linarith
  exact ⟨hconv, hsfo, hcomm⟩

end LyapunovAndMainTheorem

end Papers.arxiv_2202_00509
