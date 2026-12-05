module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Klöppelt, Julian Berberich, Frank
   Allgöwer, Matthias A. Müller, "A novel constraint tightening approach for robust data-driven
   predictive control", arXiv:2203.07055 (v1), https://arxiv.org/abs/2203.07055. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07055.OutputFeedbackStabilityHelpers

/-!
# Single-Block IOSS Lyapunov Contraction and Candidate Feasibility for Output-Feedback MPC

Isolates the discrete-time IOSS Lyapunov contraction and the shifted-and-
steered candidate construction `z'(t + n) = (α', σ', ν̄', ȳ')` used in the
proof of Theorem 2 (, Subsection 4.1) of Klöppelt, Berberich, Allgöwer, and Müller
(`arXiv:2203.07055v1`).

## Main declarations

- `IsIossLyapMatrixOF`, `iossLyapWeightedOF`, `compositeLyapWeightedOF`: discrete-time IOSS
  Lyapunov function `W(ξ) = ξᵀ P_W ξ` for the Schur pre-stabilized companion matrix `Ã_K` and
  composite Lyapunov function `V_t = J_L^*(ν̄_{[0,n-1]}^*(t-n), y_{[t-n,t-1]}) + γ W(ξ_t)`.
- `iossLyapWeightedOF_one_step`, `iossLyapWeightedOF_dim_step`: one-step and `n`-step block IOSS
  dissipation bounds.
- `HasShiftRegisterDeadbeatOF`, `IsObservableCompanionOF`: deadbeat controllability and
  `n`-step observability bounds on the pre-stabilized companion system `(Ã_K, B̃, C̃_K, D)`.
- `candidateNuOF`, `candidateAlphaOF`, `candidateYOF`, `candidateSigmaOF`, `candidateDecisionOF`,
  `candidateAlphaOF_hankel_eq`: shifted-and-steered candidate solution at time `t + n` and exact
  Hankel dynamics identity.
- `pastInputAtOF`, `pastOutputAtOF`, `closedLoopInputOF`, `IsClosedLoopRunOF`: `n`-step
  output-feedback closed-loop MPC execution.

## Source correspondence

Corresponds to `paper_ck.tex` (`arXiv:2203.07055v1`), Subsection 4.1.
-/

@[expose] public section

namespace Papers.arxiv_2203_07055

open Matrix
open scoped NNReal

section IossLyapunovOF

/-- Discrete-time Lyapunov inequality `Ã_Kᵀ P_W Ã_K + I ≤ P_W` certifying Schur stability of the
pre-stabilized companion matrix `Ã_K`. -/
def IsIossLyapMatrixOF {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (ATildeK : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ)
    (P_W : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ) : Prop :=
  ∀ xi : ExtIdx dim m p → ℝ,
    (ATildeK *ᵥ xi) ⬝ᵥ (P_W *ᵥ (ATildeK *ᵥ xi)) +
      (∑ idx : ExtIdx dim m p, (xi idx) ^ 2) ≤
      xi ⬝ᵥ (P_W *ᵥ xi)

/-- Quadratic IOSS Lyapunov function `W(ξ) = ξᵀ P_W ξ`. -/
def iossLyapWeightedOF {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (P_W : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ)
    (xi : ExtIdx dim m p → ℝ) : ℝ :=
  xi ⬝ᵥ (P_W *ᵥ xi)

/-- Definitional expansion of `iossLyapWeightedOF`. -/
theorem iossLyapWeightedOF_def {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (P_W : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ)
    (xi : ExtIdx dim m p → ℝ) :
    iossLyapWeightedOF P_W xi = xi ⬝ᵥ (P_W *ᵥ xi) := rfl

/-- Composite output-feedback Lyapunov function
`V_t = J_L^*(ν̄_{[0,n-1]}^*(t-n), y_{[t-n,t-1]}) + γ W(ξ_t)`. -/
noncomputable def compositeLyapWeightedOF {m p : Type*} [Fintype m] [Fintype p]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (lamAlpha lamSigma wTildeMax : ℝ)
    (nu_d : ℕ → m → ℝ) (y_d : ℕ → p → ℝ) (N L dim : ℕ)
    (etaA etaB etaC etaD kTilBar uMax yMax gamma : ℝ)
    (P_W : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ)
    (nuPast : Fin dim → m → ℝ) (yPast : Fin dim → p → ℝ)
    (xi : ExtIdx dim m p → ℝ) : ℝ :=
  optimalValueOF Q R lamAlpha lamSigma wTildeMax nu_d y_d N L dim etaA etaB etaC etaD kTilBar
    uMax yMax nuPast yPast xi + gamma * iossLyapWeightedOF P_W xi

/-- Definitional expansion of `compositeLyapWeightedOF`. -/
theorem compositeLyapWeightedOF_def {m p : Type*} [Fintype m] [Fintype p]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (lamAlpha lamSigma wTildeMax : ℝ)
    (nu_d : ℕ → m → ℝ) (y_d : ℕ → p → ℝ) (N L dim : ℕ)
    (etaA etaB etaC etaD kTilBar uMax yMax gamma : ℝ)
    (P_W : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ)
    (nuPast : Fin dim → m → ℝ) (yPast : Fin dim → p → ℝ)
    (xi : ExtIdx dim m p → ℝ) :
    compositeLyapWeightedOF Q R lamAlpha lamSigma wTildeMax nu_d y_d N L dim etaA etaB etaC etaD
      kTilBar uMax yMax gamma P_W nuPast yPast xi =
      optimalValueOF Q R lamAlpha lamSigma wTildeMax nu_d y_d N L dim etaA etaB etaC etaD kTilBar
        uMax yMax nuPast yPast xi + gamma * iossLyapWeightedOF P_W xi := rfl

lemma iossLyapWeightedOF_nonneg {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    {P_W : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ} (hPW : P_W.PosDef)
    (xi : ExtIdx dim m p → ℝ) : 0 ≤ iossLyapWeightedOF P_W xi := by
  simpa [iossLyapWeightedOF] using Matrix.PosSemidef.dotProduct_mulVec_nonneg hPW.posSemidef xi

lemma norm_sq_le_sum_sq_ext {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (xi : ExtIdx dim m p → ℝ) :
    ‖xi‖ ^ 2 ≤ ∑ idx : ExtIdx dim m p, (xi idx) ^ 2 := by
  by_cases hne : Nonempty (ExtIdx dim m p)
  · obtain ⟨idx₀, hidx₀⟩ := Finset.exists_max_image Finset.univ (fun idx ↦ ‖xi idx‖₊)
      (Finset.univ_nonempty_iff.mpr hne)
    have h1 : ‖xi‖ ≤ |xi idx₀| := by
      rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro idx
      simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr (hidx₀.2 idx (Finset.mem_univ idx))
    calc
      ‖xi‖ ^ 2 ≤ |xi idx₀| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (xi idx₀) ^ 2 := sq_abs _
      _ ≤ ∑ idx : ExtIdx dim m p, (xi idx) ^ 2 :=
            Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx₀)
  · have h0 : xi = 0 := funext fun idx ↦ False.elim (hne ⟨idx⟩)
    simp [h0]

/-- One-step IOSS Lyapunov dissipation bound for `W(ξ) = ξᵀ P_W ξ`. -/
lemma iossLyapWeightedOF_one_step {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    {ATildeK : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ}
    {BTilde : Matrix (ExtIdx dim m p) m ℝ}
    {ETilde : Matrix (ExtIdx dim m p) p ℝ}
    {P_W : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ}
    (hPW_lyap : IsIossLyapMatrixOF ATildeK P_W)
    {CPW etaA etaB wTildeMax : ℝ}
    (hCPW_nn : 0 ≤ CPW) (hCPW_entry : ∀ i j, |P_W i j| ≤ CPW)
    (hetaA : Matrix.maxRowL1Norm ATildeK ≤ etaA)
    (hetaB : Matrix.maxRowL1Norm BTilde ≤ etaB)
    (hetaE : Matrix.maxRowL1Norm ETilde ≤ 1)
    (xi : ExtIdx dim m p → ℝ) (nu : m → ℝ) (w : p → ℝ)
    (hw : inDisturbanceBox wTildeMax w) :
    let dExt : ℝ := (Fintype.card (ExtIdx dim m p) : ℝ)
    let C_PW : ℝ := dExt ^ 2 * CPW
    let rhoW1 : ℝ := 1 - 1 / (2 * (C_PW + 1))
    let epsW : ℝ := 1 / (2 * (C_PW * etaA ^ 2 + 1))
    let C_v : ℝ := C_PW * (1 + 1 / epsW)
    let CW1_nu : ℝ := 2 * C_v * etaB ^ 2
    let CW1_w : ℝ := 2 * C_v
    iossLyapWeightedOF P_W (ATildeK *ᵥ xi + BTilde *ᵥ nu + ETilde *ᵥ w) ≤
      rhoW1 * iossLyapWeightedOF P_W xi +
        CW1_nu * (∑ r : m, (nu r) ^ 2) +
        CW1_w * wTildeMax ^ 2 := by
  dsimp only
  have hetaA_nn : 0 ≤ etaA := le_trans (Matrix.maxRowL1Norm_nonneg ATildeK) hetaA
  have hetaB_nn : 0 ≤ etaB := le_trans (Matrix.maxRowL1Norm_nonneg BTilde) hetaB
  obtain ⟨dExt, hdExt⟩ : ∃ x, x = (Fintype.card (ExtIdx dim m p) : ℝ) := ⟨_, rfl⟩
  obtain ⟨C_PW, hCPW⟩ : ∃ x, x = dExt ^ 2 * CPW := ⟨_, rfl⟩
  obtain ⟨rhoW1, hrhoW1⟩ : ∃ x, x = 1 - 1 / (2 * (C_PW + 1)) := ⟨_, rfl⟩
  obtain ⟨epsW, hepsW⟩ : ∃ x, x = 1 / (2 * (C_PW * etaA ^ 2 + 1)) := ⟨_, rfl⟩
  obtain ⟨C_v, hCv⟩ : ∃ x, x = C_PW * (1 + 1 / epsW) := ⟨_, rfl⟩
  rw [← hdExt, ← hCPW, ← hrhoW1, ← hepsW, ← hCv]
  have hdExt_nn : 0 ≤ dExt := hdExt.symm ▸ Nat.cast_nonneg _
  have hCPW_nn' : 0 ≤ C_PW := by rw [hCPW]; positivity
  have hepsW_pos : 0 < epsW := by rw [hepsW]; positivity
  have hCv_nn : 0 ≤ C_v := by rw [hCv]; positivity
  let u : ExtIdx dim m p → ℝ := ATildeK *ᵥ xi
  let v : ExtIdx dim m p → ℝ := BTilde *ᵥ nu + ETilde *ᵥ w
  have huv_eq : ATildeK *ᵥ xi + BTilde *ᵥ nu + ETilde *ᵥ w = u + v := by
    dsimp only [u, v]; abel
  rw [iossLyapWeightedOF, huv_eq]
  have hquad := quad_diff_le_of_entry_bound_of P_W CPW hCPW_entry hCPW_nn u v
  rw [← hdExt, ← hCPW] at hquad
  have hlyap := hPW_lyap xi
  have hu_norm : ‖u‖ ≤ etaA * ‖xi‖ :=
    le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul ATildeK xi)
      (mul_le_mul_of_nonneg_right hetaA (norm_nonneg xi))
  have hv_norm : ‖v‖ ≤ etaB * ‖nu‖ + wTildeMax := by
    dsimp only [v]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · exact le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul BTilde nu)
        (mul_le_mul_of_nonneg_right hetaB (norm_nonneg nu))
    · have h1 := le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul ETilde w)
        (mul_le_mul_of_nonneg_right hetaE (norm_nonneg w))
      have hw' : ‖w‖ ≤ wTildeMax := hw
      linarith only [h1, hw']
  have hnu_sq : ‖nu‖ ^ 2 ≤ ∑ r : m, (nu r) ^ 2 := by
    by_cases hm : Nonempty m
    · obtain ⟨r₀, hr₀⟩ := Finset.exists_max_image Finset.univ (fun r : m ↦ ‖nu r‖₊)
        (Finset.univ_nonempty_iff.mpr hm)
      have h1 : ‖nu‖ ≤ |nu r₀| := by
        rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
        intro r
        simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr (hr₀.2 r (Finset.mem_univ r))
      calc
        ‖nu‖ ^ 2 ≤ |nu r₀| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (nu r₀) ^ 2 := sq_abs _
        _ ≤ ∑ r : m, (nu r) ^ 2 :=
              Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
    · have h0 : nu = 0 := funext fun r ↦ False.elim (hm ⟨r⟩)
      simp [h0]
  have hv_sq : ‖v‖ ^ 2 ≤ 2 * etaB ^ 2 * (∑ r : m, (nu r) ^ 2) + 2 * wTildeMax ^ 2 := by
    have h1 : ‖v‖ ^ 2 ≤ (etaB * ‖nu‖ + wTildeMax) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
    have h2 : (etaB * ‖nu‖ + wTildeMax) ^ 2 ≤ 2 * ((etaB * ‖nu‖) ^ 2 + wTildeMax ^ 2) := by
      nlinarith [sq_nonneg (etaB * ‖nu‖ - wTildeMax)]
    have h3 : 2 * ((etaB * ‖nu‖) ^ 2 + wTildeMax ^ 2) =
        2 * etaB ^ 2 * ‖nu‖ ^ 2 + 2 * wTildeMax ^ 2 := by ring
    have h4 := mul_le_mul_of_nonneg_left hnu_sq
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg etaB))
    linarith only [h1, h2, h3, h4]
  have hamgm : 2 * ‖u‖ * ‖v‖ ≤ epsW * (etaA ^ 2 * ‖xi‖ ^ 2) + (1 / epsW) * ‖v‖ ^ 2 := by
    have hsq : 0 ≤ (epsW * ‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
    have hdiv : 2 * ‖u‖ * ‖v‖ ≤ epsW * ‖u‖ ^ 2 + (1 / epsW) * ‖v‖ ^ 2 := by
      have hmul : epsW * (2 * ‖u‖ * ‖v‖) ≤ epsW * (epsW * ‖u‖ ^ 2 + (1 / epsW) * ‖v‖ ^ 2) := by
        have hid : epsW * (epsW * ‖u‖ ^ 2 + (1 / epsW) * ‖v‖ ^ 2) - epsW * (2 * ‖u‖ * ‖v‖) =
            (epsW * ‖u‖ - ‖v‖) ^ 2 := by
          field_simp [hepsW_pos.ne']
          ring
        linarith only [hsq, hid]
      exact le_of_mul_le_mul_left hmul hepsW_pos
    have hu2 : ‖u‖ ^ 2 ≤ etaA ^ 2 * ‖xi‖ ^ 2 := by
      calc
        ‖u‖ ^ 2 ≤ (etaA * ‖xi‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_norm 2
        _ = etaA ^ 2 * ‖xi‖ ^ 2 := by ring
    have hmul_eps := mul_le_mul_of_nonneg_left hu2 hepsW_pos.le
    linarith only [hdiv, hmul_eps]
  have hsum_xi : ‖xi‖ ^ 2 ≤ ∑ idx : ExtIdx dim m p, (xi idx) ^ 2 := norm_sq_le_sum_sq_ext xi
  have hCPW_eps : C_PW * epsW * etaA ^ 2 ≤ 1 / 2 := by
    rw [hepsW]
    have h1 : 0 ≤ C_PW * etaA ^ 2 := by positivity
    have hden_pos : (0 : ℝ) < 2 * (C_PW * etaA ^ 2 + 1) := by positivity
    have h2 : C_PW * (1 / (2 * (C_PW * etaA ^ 2 + 1))) * etaA ^ 2 * (2 * (C_PW * etaA ^ 2 + 1)) =
        C_PW * etaA ^ 2 := by
      field_simp [hden_pos.ne']
    have h3 : (1 / 2 : ℝ) * (2 * (C_PW * etaA ^ 2 + 1)) = C_PW * etaA ^ 2 + 1 := by ring
    exact le_of_mul_le_mul_right (by linarith only [h1, h2, h3]) hden_pos
  have hW_ub : iossLyapWeightedOF P_W xi ≤ (C_PW + 1) * (∑ idx : ExtIdx dim m p, (xi idx) ^ 2) := by
    have h1 := quad_le_of_entry_bound_of P_W CPW hCPW_entry hCPW_nn xi
    rw [← hdExt, ← hCPW] at h1
    have h2 : xi ⬝ᵥ (P_W *ᵥ xi) ≤ C_PW * (∑ idx : ExtIdx dim m p, (xi idx) ^ 2) :=
      le_trans h1 (mul_le_mul_of_nonneg_left hsum_xi hCPW_nn')
    have hsum_nn : 0 ≤ ∑ idx : ExtIdx dim m p, (xi idx) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [iossLyapWeightedOF]
    linarith only [h2, hsum_nn]
  have hW_decay :
      rhoW1 * iossLyapWeightedOF P_W xi ≥
        iossLyapWeightedOF P_W xi - (1 / 2) * (∑ idx : ExtIdx dim m p, (xi idx) ^ 2) := by
    rw [hrhoW1]
    have h1 : (1 / (2 * (C_PW + 1))) * iossLyapWeightedOF P_W xi ≤
        (1 / (2 * (C_PW + 1))) * ((C_PW + 1) * (∑ idx : ExtIdx dim m p, (xi idx) ^ 2)) :=
      mul_le_mul_of_nonneg_left hW_ub (by positivity)
    have h2 : (1 / (2 * (C_PW + 1))) * ((C_PW + 1) * (∑ idx : ExtIdx dim m p, (xi idx) ^ 2)) =
        (1 / 2) * (∑ idx : ExtIdx dim m p, (xi idx) ^ 2) := by
      field_simp [show C_PW + 1 ≠ 0 by linarith only [hCPW_nn']]
    linarith only [h1, h2]
  have hstep1 :
      (u + v) ⬝ᵥ (P_W *ᵥ (u + v)) ≤
        iossLyapWeightedOF P_W xi - (∑ idx : ExtIdx dim m p, (xi idx) ^ 2) +
          C_PW * (epsW * (etaA ^ 2 * ‖xi‖ ^ 2)) + C_v * ‖v‖ ^ 2 := by
    have hmul_c := mul_le_mul_of_nonneg_left (add_le_add_left hamgm (‖v‖ ^ 2)) hCPW_nn'
    have hdist : C_PW * (‖v‖ ^ 2 + (epsW * (etaA ^ 2 * ‖xi‖ ^ 2) + (1 / epsW) * ‖v‖ ^ 2)) =
        C_PW * (epsW * (etaA ^ 2 * ‖xi‖ ^ 2)) + C_v * ‖v‖ ^ 2 := by
      rw [hCv]; ring
    dsimp only [iossLyapWeightedOF, u] at hlyap ⊢
    linarith only [hquad, hlyap, hmul_c, hdist]
  have hstep2 :
      C_PW * (epsW * (etaA ^ 2 * ‖xi‖ ^ 2)) ≤ (1 / 2) * (∑ idx : ExtIdx dim m p, (xi idx) ^ 2) := by
    have h1 : C_PW * (epsW * (etaA ^ 2 * ‖xi‖ ^ 2)) = (C_PW * epsW * etaA ^ 2) * ‖xi‖ ^ 2 := by ring
    have h2 := mul_le_mul_of_nonneg_right hCPW_eps (sq_nonneg ‖xi‖)
    have h3 := mul_le_mul_of_nonneg_left hsum_xi (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    linarith only [h1, h2, h3]
  have hstep3 :
      C_v * ‖v‖ ^ 2 ≤ 2 * C_v * etaB ^ 2 * (∑ r : m, (nu r) ^ 2) + 2 * C_v * wTildeMax ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hv_sq hCv_nn
    have heq : C_v * (2 * etaB ^ 2 * (∑ r : m, (nu r) ^ 2) + 2 * wTildeMax ^ 2) =
        2 * C_v * etaB ^ 2 * (∑ r : m, (nu r) ^ 2) + 2 * C_v * wTildeMax ^ 2 := by ring
    linarith only [h1, heq]
  linarith only [hstep1, hstep2, hstep3, hW_decay]

/-- `dim`-step block IOSS Lyapunov bound on `W(ξ_{t+n})`. -/
lemma iossLyapWeightedOF_dim_step {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    {ATildeK : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ}
    {BTilde : Matrix (ExtIdx dim m p) m ℝ}
    {ETilde : Matrix (ExtIdx dim m p) p ℝ}
    {P_W : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ}
    (hPW_lyap : IsIossLyapMatrixOF ATildeK P_W)
    {CPW etaA etaB wTildeMax : ℝ}
    (hCPW_nn : 0 ≤ CPW) (hCPW_entry : ∀ i j, |P_W i j| ≤ CPW)
    (hetaA : Matrix.maxRowL1Norm ATildeK ≤ etaA)
    (hetaB : Matrix.maxRowL1Norm BTilde ≤ etaB)
    (hetaE : Matrix.maxRowL1Norm ETilde ≤ 1)
    (xiBlock : ℕ → ExtIdx dim m p → ℝ) (nu : Fin dim → m → ℝ) (wBlock : ℕ → p → ℝ)
    (hwBlock : ∀ j < dim, inDisturbanceBox wTildeMax (wBlock j))
    (hstep_xi : ∀ (j : ℕ) (hj : j < dim),
      xiBlock (j + 1) = ATildeK *ᵥ xiBlock j + BTilde *ᵥ nu ⟨j, hj⟩ + ETilde *ᵥ wBlock j) :
    let dExt : ℝ := (Fintype.card (ExtIdx dim m p) : ℝ)
    let C_PW : ℝ := dExt ^ 2 * CPW
    let rhoW1 : ℝ := 1 - 1 / (2 * (C_PW + 1))
    let epsW : ℝ := 1 / (2 * (C_PW * etaA ^ 2 + 1))
    let C_v : ℝ := C_PW * (1 + 1 / epsW)
    let CW_nu : ℝ := 2 * C_v * etaB ^ 2
    let CW_w : ℝ := 2 * C_v * (dim : ℝ)
    0 ≤ rhoW1 ∧ rhoW1 < 1 ∧
    iossLyapWeightedOF P_W (xiBlock dim) ≤
      (rhoW1 ^ dim) * iossLyapWeightedOF P_W (xiBlock 0) +
        CW_nu * (∑ j : Fin dim, ∑ r : m, (nu j r) ^ 2) +
        CW_w * wTildeMax ^ 2 := by
  dsimp only
  have hetaA_nn : 0 ≤ etaA := le_trans (Matrix.maxRowL1Norm_nonneg ATildeK) hetaA
  have hetaB_nn : 0 ≤ etaB := le_trans (Matrix.maxRowL1Norm_nonneg BTilde) hetaB
  obtain ⟨dExt, hdExt⟩ : ∃ x, x = (Fintype.card (ExtIdx dim m p) : ℝ) := ⟨_, rfl⟩
  obtain ⟨C_PW, hCPW⟩ : ∃ x, x = dExt ^ 2 * CPW := ⟨_, rfl⟩
  obtain ⟨rhoW1, hrhoW1⟩ : ∃ x, x = 1 - 1 / (2 * (C_PW + 1)) := ⟨_, rfl⟩
  obtain ⟨epsW, hepsW⟩ : ∃ x, x = 1 / (2 * (C_PW * etaA ^ 2 + 1)) := ⟨_, rfl⟩
  obtain ⟨C_v, hCv⟩ : ∃ x, x = C_PW * (1 + 1 / epsW) := ⟨_, rfl⟩
  rw [← hdExt, ← hCPW, ← hrhoW1, ← hepsW, ← hCv]
  have hdExt_nn : 0 ≤ dExt := hdExt.symm ▸ Nat.cast_nonneg _
  have hCPW_nn' : 0 ≤ C_PW := by rw [hCPW]; positivity
  have hepsW_pos : 0 < epsW := by rw [hepsW]; positivity
  have hCv_nn : 0 ≤ C_v := by rw [hCv]; positivity
  have hrho_nn : 0 ≤ rhoW1 := by
    rw [hrhoW1]
    have h1 : 1 / (2 * (C_PW + 1)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hCPW_nn'])
    linarith only [h1]
  have hrho_lt : rhoW1 < 1 := by
    rw [hrhoW1]
    have : 0 < 1 / (2 * (C_PW + 1)) := by positivity
    linarith only [this]
  refine ⟨hrho_nn, hrho_lt, ?_⟩
  have hrec : ∀ k ≤ dim,
      iossLyapWeightedOF P_W (xiBlock k) ≤
        (rhoW1 ^ k) * iossLyapWeightedOF P_W (xiBlock 0) +
          (2 * C_v * etaB ^ 2) * (∑ j ∈ Finset.range k,
            if hj : j < dim then ∑ r : m, (nu ⟨j, hj⟩ r) ^ 2 else 0) +
          (2 * C_v * (k : ℝ)) * wTildeMax ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk_lt : k < dim := Nat.lt_of_succ_le hk
      have ih_k := ih hk_lt.le
      have h1 := iossLyapWeightedOF_one_step hPW_lyap hCPW_nn hCPW_entry hetaA hetaB hetaE
        (xiBlock k) (nu ⟨k, hk_lt⟩) (wBlock k) (hwBlock k hk_lt)
      dsimp only at h1
      rw [← hdExt, ← hCPW, ← hrhoW1, ← hepsW, ← hCv, ← hstep_xi k hk_lt] at h1
      have hmul := mul_le_mul_of_nonneg_left ih_k hrho_nn
      have hrho_le1 : rhoW1 ≤ 1 := hrho_lt.le
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k,
          if hj : j < dim then ∑ r : m, (nu ⟨j, hj⟩ r) ^ 2 else 0 :=
        Finset.sum_nonneg fun j _ ↦ by
          split_ifs
          · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          · exact le_rfl
      have hnu_k_nn : 0 ≤ ∑ r : m, (nu ⟨k, hk_lt⟩ r) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hrange : (∑ j ∈ Finset.range (k + 1),
          if hj : j < dim then ∑ r : m, (nu ⟨j, hj⟩ r) ^ 2 else 0) =
          (∑ j ∈ Finset.range k, if hj : j < dim then ∑ r : m, (nu ⟨j, hj⟩ r) ^ 2 else 0) +
          (∑ r : m, (nu ⟨k, hk_lt⟩ r) ^ 2) := by
        rw [Finset.sum_range_succ]
        simp [hk_lt]
      have h_ab : rhoW1 * ((2 * C_v * etaB ^ 2) *
          (∑ j ∈ Finset.range k, if hj : j < dim then ∑ r : m, (nu ⟨j, hj⟩ r) ^ 2 else 0)) ≤
          1 * ((2 * C_v * etaB ^ 2) *
          (∑ j ∈ Finset.range k, if hj : j < dim then ∑ r : m, (nu ⟨j, hj⟩ r) ^ 2 else 0)) :=
        mul_le_mul_of_nonneg_right hrho_le1 (by positivity)
      have h_cd : rhoW1 * ((2 * C_v * (k : ℝ)) * wTildeMax ^ 2) ≤
          1 * ((2 * C_v * (k : ℝ)) * wTildeMax ^ 2) :=
        mul_le_mul_of_nonneg_right hrho_le1 (by positivity)
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
      rw [hrange, hcast, pow_succ']
      have heq :
          rhoW1 * ((rhoW1 ^ k) * iossLyapWeightedOF P_W (xiBlock 0) +
            (2 * C_v * etaB ^ 2) *
              (∑ j ∈ Finset.range k, if hj : j < dim then ∑ r : m, (nu ⟨j, hj⟩ r) ^ 2 else 0) +
            (2 * C_v * (k : ℝ)) * wTildeMax ^ 2) =
          (rhoW1 * rhoW1 ^ k) * iossLyapWeightedOF P_W (xiBlock 0) +
            rhoW1 * ((2 * C_v * etaB ^ 2) *
              (∑ j ∈ Finset.range k, if hj : j < dim then ∑ r : m, (nu ⟨j, hj⟩ r) ^ 2 else 0)) +
            rhoW1 * ((2 * C_v * (k : ℝ)) * wTildeMax ^ 2) := by ring
      have heq2 :
          (2 * C_v * etaB ^ 2) *
            ((∑ j ∈ Finset.range k, if hj : j < dim then ∑ r : m, (nu ⟨j, hj⟩ r) ^ 2 else 0) +
              ∑ r : m, (nu ⟨k, hk_lt⟩ r) ^ 2) +
          2 * C_v * ((k : ℝ) + 1) * wTildeMax ^ 2 =
          1 * ((2 * C_v * etaB ^ 2) *
            (∑ j ∈ Finset.range k, if hj : j < dim then ∑ r : m, (nu ⟨j, hj⟩ r) ^ 2 else 0)) +
          2 * C_v * etaB ^ 2 * (∑ r : m, (nu ⟨k, hk_lt⟩ r) ^ 2) +
          1 * ((2 * C_v * (k : ℝ)) * wTildeMax ^ 2) + 2 * C_v * wTildeMax ^ 2 := by ring
      linarith only [h1, hmul, heq, heq2, h_ab, h_cd]
  have hdim_rec := hrec dim le_rfl
  have hsum_eq : (∑ j ∈ Finset.range dim,
      if hj : j < dim then ∑ r : m, (nu ⟨j, hj⟩ r) ^ 2 else 0) =
      ∑ j : Fin dim, ∑ r : m, (nu j r) ^ 2 := by
    symm
    refine Finset.sum_bij (fun j _ ↦ j.1)
      (fun j _ ↦ Finset.mem_range.mpr j.2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun b hb ↦ ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ by simp [j.2])
  rw [hsum_eq] at hdim_rec
  exact hdim_rec

end IossLyapunovOF

section CandidateOF

/-- Shifted-and-steered candidate input sequence `ν̄'(t + n)` over `L + dim` steps: keeps
`ν̄^*_{[0, L - dim - 1]}(t)` on `0 .. L - dim - 1`, applies the
`dim`-step deadbeat input `ν_db` on `L - dim .. L - 1`, and appends `0_n` on `L .. L + dim - 1`. -/
def candidateNuOF {m : Type*} {L dim : ℕ} (h2dimL : 2 * dim ≤ L)
    (nuStar : Fin (L + dim) → m → ℝ) (nuDb : Fin dim → m → ℝ) :
    Fin (L + dim) → m → ℝ :=
  fun k ↦
    if hk1 : k.1 < L - dim then nuStar ⟨dim + k.1, by omega⟩
    else if hk2 : k.1 < L then nuDb ⟨k.1 - (L - dim), by omega⟩
    else 0

/-- Definitional expansion of `candidateNuOF`. -/
theorem candidateNuOF_def {m : Type*} {L dim : ℕ} (h2dimL : 2 * dim ≤ L)
    (nuStar : Fin (L + dim) → m → ℝ) (nuDb : Fin dim → m → ℝ) (k : Fin (L + dim)) :
    candidateNuOF h2dimL nuStar nuDb k =
      if hk1 : k.1 < L - dim then nuStar ⟨dim + k.1, by omega⟩
      else if hk2 : k.1 < L then nuDb ⟨k.1 - (L - dim), by omega⟩
      else 0 := rfl

/-- Candidate Hankel multiplier `α'(t + n)` computed via the Moore–Penrose pseudoinverse of
`[H_{L+dim}(ν^d); H_1(ξ̂^d)]`. -/
noncomputable def candidateAlphaOF {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (nu_d : ℕ → m → ℝ) (xiHat_d : ℕ → ExtIdx dim m p → ℝ)
    (L N : ℕ) (nuCand : Fin (L + dim) → m → ℝ) (xiInit : ExtIdx dim m p → ℝ) :
    Fin (N + 1 - (L + dim)) → ℝ :=
  candidateAlphaSF nu_d xiHat_d (L + dim) N (Fintype.card (ExtIdx dim m p)) nuCand xiInit

/-- Definitional expansion of `candidateAlphaOF`. -/
theorem candidateAlphaOF_def {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (nu_d : ℕ → m → ℝ) (xiHat_d : ℕ → ExtIdx dim m p → ℝ)
    (L N : ℕ) (nuCand : Fin (L + dim) → m → ℝ) (xiInit : ExtIdx dim m p → ℝ) :
    candidateAlphaOF nu_d xiHat_d L N nuCand xiInit =
      candidateAlphaSF nu_d xiHat_d (L + dim) N (Fintype.card (ExtIdx dim m p)) nuCand xiInit := rfl

/-- Candidate output trajectory `ȳ'(t + n)` over `L + dim` steps: sets
`ȳ'_{[0, dim-1]} = yBlock_{[0, dim-1]}`,
`ȳ'_{[dim, L-1]} = (H_{L+dim}(ŷ^d) α')_{[dim, L-1]}`, and `ȳ'_{[L, L+dim-1]} = 0_n`. -/
noncomputable def candidateYOF {dim : ℕ} {p : Type*}
    (yHat_d : ℕ → p → ℝ) (L N : ℕ)
    (alphaCand : Fin (N + 1 - (L + dim)) → ℝ)
    (yBlock : ℕ → p → ℝ) : Fin (L + dim) → p → ℝ :=
  fun k ↦
    if k.1 < dim then yBlock k.1
    else if k.1 < L then
      fun s : p ↦ (Matrix.colBlockHankel yHat_d (L + dim) (N + 1 - (L + dim)) *ᵥ alphaCand) (k, s)
    else 0

/-- Definitional expansion of `candidateYOF`. -/
theorem candidateYOF_def {dim : ℕ} {p : Type*}
    (yHat_d : ℕ → p → ℝ) (L N : ℕ)
    (alphaCand : Fin (N + 1 - (L + dim)) → ℝ)
    (yBlock : ℕ → p → ℝ) (k : Fin (L + dim)) :
    candidateYOF (dim := dim) yHat_d L N alphaCand yBlock k =
      if k.1 < dim then yBlock k.1
      else if k.1 < L then
        fun s : p ↦ (Matrix.colBlockHankel yHat_d (L + dim) (N + 1 - (L + dim)) *ᵥ alphaCand) (k, s)
      else 0 := rfl

/-- Candidate slack variable `σ'(t + n) = H_{L+dim}(y^d) α'(t + n) - ȳ'(t + n)`. -/
noncomputable def candidateSigmaOF {dim : ℕ} {p : Type*}
    (y_d : ℕ → p → ℝ) (L N : ℕ)
    (alphaCand : Fin (N + 1 - (L + dim)) → ℝ)
    (yCand : Fin (L + dim) → p → ℝ) : Fin (L + dim) → p → ℝ :=
  fun k s ↦
    (Matrix.colBlockHankel y_d (L + dim) (N + 1 - (L + dim)) *ᵥ alphaCand) (k, s) - yCand k s

/-- Definitional expansion of `candidateSigmaOF`. -/
theorem candidateSigmaOF_def {dim : ℕ} {p : Type*}
    (y_d : ℕ → p → ℝ) (L N : ℕ)
    (alphaCand : Fin (N + 1 - (L + dim)) → ℝ)
    (yCand : Fin (L + dim) → p → ℝ) (k : Fin (L + dim)) (s : p) :
    candidateSigmaOF y_d L N alphaCand yCand k s =
      (Matrix.colBlockHankel y_d (L + dim) (N + 1 - (L + dim)) *ᵥ alphaCand) (k, s) -
        yCand k s := rfl

/-- Bundled candidate decision tuple `z'(t + n) = (α', σ', ν̄', ȳ')` for . -/
noncomputable def candidateDecisionOF {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (nu_d : ℕ → m → ℝ) (y_d yHat_d : ℕ → p → ℝ) (xiHat_d : ℕ → ExtIdx dim m p → ℝ)
    {L : ℕ} (h2dimL : 2 * dim ≤ L) (N : ℕ) (zStar : DecisionOF m p L dim (N + 1 - (L + dim)))
    (yBlock : ℕ → p → ℝ) (nuDb : Fin dim → m → ℝ) (xiInit : ExtIdx dim m p → ℝ) :
    DecisionOF m p L dim (N + 1 - (L + dim)) :=
  let nuCand := candidateNuOF h2dimL zStar.2.2.1 nuDb
  let alphaCand := candidateAlphaOF nu_d xiHat_d L N nuCand xiInit
  let yCand : Fin (L + dim) → p → ℝ :=
    candidateYOF (dim := dim) yHat_d L N alphaCand yBlock
  let sigmaCand := candidateSigmaOF y_d L N alphaCand yCand
  (alphaCand, sigmaCand, nuCand, yCand)

/-- Definitional expansion of `candidateDecisionOF`. -/
theorem candidateDecisionOF_def {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (nu_d : ℕ → m → ℝ) (y_d yHat_d : ℕ → p → ℝ) (xiHat_d : ℕ → ExtIdx dim m p → ℝ)
    {L : ℕ} (h2dimL : 2 * dim ≤ L) (N : ℕ) (zStar : DecisionOF m p L dim (N + 1 - (L + dim)))
    (yBlock : ℕ → p → ℝ) (nuDb : Fin dim → m → ℝ) (xiInit : ExtIdx dim m p → ℝ) :
    candidateDecisionOF nu_d y_d yHat_d xiHat_d h2dimL N zStar yBlock nuDb xiInit =
      (candidateAlphaOF nu_d xiHat_d L N (candidateNuOF h2dimL zStar.2.2.1 nuDb) xiInit,
        candidateSigmaOF y_d L N
          (candidateAlphaOF nu_d xiHat_d L N (candidateNuOF h2dimL zStar.2.2.1 nuDb) xiInit)
          (candidateYOF (dim := dim) yHat_d L N
            (candidateAlphaOF nu_d xiHat_d L N (candidateNuOF h2dimL zStar.2.2.1 nuDb) xiInit)
            yBlock),
        candidateNuOF h2dimL zStar.2.2.1 nuDb,
        candidateYOF (dim := dim) yHat_d L N
          (candidateAlphaOF nu_d xiHat_d L N (candidateNuOF h2dimL zStar.2.2.1 nuDb) xiInit)
          yBlock) := rfl

/-- Exact Hankel dynamics and noiseless companion output identity for `candidateAlphaOF`. -/
lemma candidateAlphaOF_hankel_eq {dim : ℕ} {m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    {ATildeK : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ}
    {BTilde : Matrix (ExtIdx dim m p) m ℝ}
    {CTildeK : Matrix p (ExtIdx dim m p) ℝ}
    {D : Matrix p m ℝ}
    (hctrl : Matrix.IsControllable ATildeK BTilde)
    {nu_d : ℕ → m → ℝ} {xiHat_d : ℕ → ExtIdx dim m p → ℝ} {yHat_d : ℕ → p → ℝ}
    {N L : ℕ} (hdim : 0 < dim)
    (hLN : L + dim + Fintype.card (ExtIdx dim m p) ≤ N)
    (hlti_d : Matrix.IsLtiTrajectory ATildeK BTilde CTildeK D xiHat_d nu_d yHat_d N)
    (hPE : Matrix.IsColPersistentlyExciting nu_d ((L + dim) + Fintype.card (ExtIdx dim m p))
      (N + 1 - ((L + dim) + Fintype.card (ExtIdx dim m p))))
    (nuCand : Fin (L + dim) → m → ℝ) (xiInit : ExtIdx dim m p → ℝ) :
    let M_cols := N + 1 - (L + dim)
    let alphaCand := candidateAlphaOF nu_d xiHat_d L N nuCand xiInit
    let nuExt : ℕ → m → ℝ := fun i ↦ if hi : i < L + dim then nuCand ⟨i, hi⟩ else 0
    (∀ (k : Fin (L + dim)) (r : m),
      (Matrix.colBlockHankel nu_d (L + dim) M_cols *ᵥ alphaCand) (k, r) = nuCand k r) ∧
    (∀ (k : Fin (L + dim)) (s : p),
      (Matrix.colBlockHankel yHat_d (L + dim) M_cols *ᵥ alphaCand) (k, s) =
        Matrix.seqLtiOutput CTildeK D
          (Matrix.controlTrajectory ATildeK BTilde xiInit nuExt) nuExt k.1 s) := by
  classical
  dsimp only
  let M_cols := N + 1 - (L + dim)
  let alphaCand := candidateAlphaOF nu_d xiHat_d L N nuCand xiInit
  let nuExt : ℕ → m → ℝ := fun i ↦ if hi : i < L + dim then nuCand ⟨i, hi⟩ else 0
  have hLd1 : 1 ≤ L + dim := by omega
  have hpinv := hankelInputUndistState_mul_pinv hctrl hLd1 hLN hlti_d.1 hPE
  have hH_mul :
      hankelInputUndistState nu_d xiHat_d (L + dim) N *ᵥ alphaCand =
        Sum.elim (fun q : Fin (L + dim) × m ↦ nuCand q.1 q.2) xiInit := by
    dsimp only [alphaCand]
    rw [candidateAlphaOF_def, candidateAlphaSF_def]
    rw [Matrix.mulVec_mulVec, hpinv, Matrix.one_mulVec]
  have hnu_eq : ∀ (k : Fin (L + dim)) (r : m),
      (Matrix.colBlockHankel nu_d (L + dim) M_cols *ᵥ alphaCand) (k, r) = nuCand k r := by
    intro k r
    simpa [hankelInputUndistState_def] using congrFun hH_mul (Sum.inl (k, r))
  have hxi0_eq : ∀ idx : ExtIdx dim m p,
      (Matrix.colBlockHankel xiHat_d (L + dim + 1) M_cols *ᵥ alphaCand)
        (⟨0, Nat.zero_lt_succ (L + dim)⟩, idx) = xiInit idx :=
    fun idx ↦ congrFun hH_mul (Sum.inr idx)
  have hxi_traj : ∀ k : Fin (L + dim),
      (fun idx ↦ (Matrix.colBlockHankel xiHat_d (L + dim + 1) M_cols *ᵥ alphaCand)
        (k.castSucc, idx)) =
      Matrix.controlTrajectory ATildeK BTilde xiInit nuExt k.1 := by
    intro k
    induction hk : k.1 generalizing k with
    | zero =>
      have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
      rw [hk0, Matrix.controlTrajectory_zero]
      ext idx
      exact hxi0_eq idx
    | succ r ih =>
      have hr : r < L + dim := by omega
      have hkr : k = ⟨r + 1, by omega⟩ := Fin.ext hk
      rw [hkr, Matrix.controlTrajectory_succ]
      have ihr := ih ⟨r, by omega⟩ rfl
      rw [← ihr]
      ext idx
      have hnu_r := hnu_eq ⟨r, hr⟩
      simp only [Matrix.colBlockHankel_mulVec_apply, Fin.val_castSucc] at hnu_r ⊢
      have hstep : ∑ j : Fin M_cols, xiHat_d (r + 1 + j.1) idx * alphaCand j =
          ∑ j : Fin M_cols, (ATildeK *ᵥ xiHat_d (r + j.1) + BTilde *ᵥ nu_d (r + j.1)) idx *
            alphaCand j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hjr : r + j.1 + 1 < N := by omega
        have hidx : r + 1 + j.1 = r + j.1 + 1 := by omega
        rw [hidx, hlti_d.1 (r + j.1) hjr]
      rw [hstep]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mulVec, dotProduct, Finset.sum_mul,
        nuExt, hr, ↓reduceDIte]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, hnu_r q]
  refine ⟨hnu_eq, fun k s ↦ ?_⟩
  have hnu_k := hnu_eq k
  have hxi_k := congrFun (hxi_traj k)
  simp only [Matrix.colBlockHankel_mulVec_apply, Fin.val_castSucc] at hnu_k hxi_k ⊢
  rw [Matrix.seqLtiOutput_def]
  have hy_step : ∑ j : Fin M_cols, yHat_d (k.1 + j.1) s * alphaCand j =
      ∑ j : Fin M_cols, (CTildeK *ᵥ xiHat_d (k.1 + j.1) + D *ᵥ nu_d (k.1 + j.1)) s *
        alphaCand j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hkj : k.1 + j.1 < N := by omega
    have h2 := congrFun (hlti_d.2 (k.1 + j.1) hkj) s
    rw [Matrix.seqLtiOutput_def] at h2
    rw [h2]
  rw [hy_step]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mulVec, dotProduct, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hxi_k idx]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hnu_k r]
    simp only [k.2, ↓reduceDIte]

end CandidateOF

section ClosedLoopOF

/-- Past `dim`-step input window `ν̄_{[0, dim - 1]}^*(t - dim)` at block `mStep`, initialized
with `uPast₀` at `mStep = 0`. -/
def pastInputAtOF {dim L M : ℕ} {m p : Type*} (hdimL : dim ≤ L)
    (uPast₀ : Fin dim → m → ℝ) (z : ℕ → DecisionOF m p L dim M) :
    ℕ → Fin dim → m → ℝ
  | 0 => uPast₀
  | mStep + 1 => fun k : Fin dim ↦ (z mStep).2.2.1 ⟨dim + k.1, by omega⟩

/-- Past `dim`-step output window `y_{[t - dim, t - 1]}` at block `mStep`, initialized with
`yPast₀` at `mStep = 0`. -/
def pastOutputAtOF {dim : ℕ} {p : Type*}
    (yPast₀ : Fin dim → p → ℝ) (y : ℕ → p → ℝ) :
    ℕ → Fin dim → p → ℝ
  | 0 => yPast₀
  | mStep + 1 => fun k : Fin dim ↦ y (mStep * dim + k.1)

/-- Closed-loop control input `u_t = K̃ ξ_t + ν̄_{t mod dim}^*(⌊t/dim⌋ dim)` for the `n`-step
output-feedback MPC scheme. -/
def closedLoopInputOF {dim L M : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (KTilde : Matrix m (ExtIdx dim m p) ℝ) (hdimL : dim ≤ L) (hdim : 0 < dim)
    (z : ℕ → DecisionOF m p L dim M) (xi : ℕ → ExtIdx dim m p → ℝ) (t : ℕ) : m → ℝ :=
  KTilde *ᵥ xi t + (z (t / dim)).2.2.1 ⟨dim + t % dim, by have := Nat.mod_lt t hdim; omega⟩

/-- Definitional expansion of `closedLoopInputOF`. -/
theorem closedLoopInputOF_def {dim L M : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (KTilde : Matrix m (ExtIdx dim m p) ℝ) (hdimL : dim ≤ L) (hdim : 0 < dim)
    (z : ℕ → DecisionOF m p L dim M) (xi : ℕ → ExtIdx dim m p → ℝ) (t : ℕ) :
    closedLoopInputOF KTilde hdimL hdim z xi t =
      KTilde *ᵥ xi t +
        (z (t / dim)).2.2.1 ⟨dim + t % dim, by have := Nat.mod_lt t hdim; omega⟩ := rfl

/-- Predicate characterizing a closed-loop `n`-step output-feedback MPC trajectory `(xi, y, z)`
under process/measurement disturbance `wTilde`. -/
def IsClosedLoopRunOF {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (ATildeK : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ)
    (BTilde : Matrix (ExtIdx dim m p) m ℝ)
    (CTildeK : Matrix p (ExtIdx dim m p) ℝ)
    (D : Matrix p m ℝ)
    (ETilde : Matrix (ExtIdx dim m p) p ℝ)
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ)
    (lamAlpha lamSigma wTildeMax : ℝ)
    (nu_d : ℕ → m → ℝ) (y_d : ℕ → p → ℝ) (N L : ℕ)
    (hdim : 0 < dim) (hdimL : dim ≤ L)
    (etaA etaB etaC etaD kTilBar uMax yMax : ℝ)
    (uPast₀ : Fin dim → m → ℝ) (yPast₀ : Fin dim → p → ℝ)
    (wTilde : ℕ → p → ℝ)
    (xi : ℕ → ExtIdx dim m p → ℝ) (y : ℕ → p → ℝ)
    (z : ℕ → DecisionOF m p L dim (N + 1 - (L + dim))) : Prop :=
  xi 0 = assembleExtState uPast₀ yPast₀ ∧
  (∀ t : ℕ, inDisturbanceBox wTildeMax (wTilde t)) ∧
  (∀ mStep : ℕ,
    IsOptimalOF Q R lamAlpha lamSigma wTildeMax nu_d y_d N L dim etaA etaB etaC etaD kTilBar
      uMax yMax (pastInputAtOF hdimL uPast₀ z mStep) (pastOutputAtOF yPast₀ y mStep)
      (xi (mStep * dim)) (z mStep)) ∧
  (∀ t : ℕ,
    xi (t + 1) =
      ATildeK *ᵥ xi t +
        BTilde *ᵥ (z (t / dim)).2.2.1 ⟨dim + t % dim, by have := Nat.mod_lt t hdim; omega⟩ +
        ETilde *ᵥ wTilde t) ∧
  (∀ t : ℕ,
    y t =
      CTildeK *ᵥ xi t +
        D *ᵥ (z (t / dim)).2.2.1 ⟨dim + t % dim, by have := Nat.mod_lt t hdim; omega⟩ +
        wTilde t)

end ClosedLoopOF

end Papers.arxiv_2203_07055
