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

public import Papers.arxiv_2203_07055.StateFeedbackStability
public import Mathlib.Tactic.NormNum

/-!
# Per-Step Slack Norm Counterexample for the State-Feedback OCP

Formalizes a genuine-carrier counterexample showing that replacing the full-horizon slack norm
`‖σ(t)‖_∞` with the literal per-step slack norm `‖σ_k(t)‖_∞` for `k = 0, ..., L - 1` in
– (`paper_ck.tex:162–163`,
`arXiv:2203.07055v1`) leaves `σ_L(t)` unconstrained and violates
at step `L`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsLiteralPerStepSigmaFeasibleSF`, `erratum_ocp_sf_per_step_sigma_false`
-/

public section

namespace Papers.arxiv_2203_07055

open Matrix

/-- Literal state-feedback OCP feasibility using per-step slack norm `‖σ_k(t)‖_∞`
(`z.2.1 k.castSucc`) for `k = 0, ..., L - 1` as written in –
 (`paper_ck.tex:162–163`), leaving the terminal slack component `σ_L(t)`
unconstrained. -/
def IsLiteralPerStepSigmaFeasibleSF {n m : Type*} [Fintype n] [Fintype m]
    (nu_d : ℕ → m → ℝ) (x_d : ℕ → n → ℝ) (K : Matrix m n ℝ)
    (N L : ℕ) (hdim : 0 < Fintype.card n) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax uMax kBar : ℝ) (x_t : n → ℝ)
    (z : DecisionSF n m L (N + 1 - L)) : Prop :=
  (∀ (k : Fin L) (r : m),
    (Matrix.colBlockHankel nu_d L (N + 1 - L) *ᵥ z.1) (k, r) = z.2.2.1 k r) ∧
  (∀ (k : Fin (L + 1)) (i : n),
    (Matrix.colBlockHankel x_d (L + 1) (N + 1 - L) *ᵥ z.1) (k, i) = z.2.2.2 k i + z.2.1 k i) ∧
  z.2.2.2 ⟨0, Nat.succ_pos L⟩ = x_t ∧
  z.2.2.2 ⟨L, Nat.lt_succ_self L⟩ = 0 ∧
  (∀ k : Fin L,
    ‖z.2.2.2 k.castSucc‖ +
      aU (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax k.1 *
        (∑ j : Fin L, ∑ r : m, |z.2.2.1 j r|) +
      aAlpha (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax k.1 *
        (∑ j : Fin (N + 1 - L), |z.1 j|) +
      aSigma (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax k.1 *
        ‖z.2.1 k.castSucc‖ +
      aC (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax k.1 ≤ xMax) ∧
  (∀ k : Fin L,
    ‖z.2.2.1 k‖ +
      bU (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax kBar k.1 *
        (∑ j : Fin L, ∑ r : m, |z.2.2.1 j r|) +
      bAlpha (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax kBar k.1 *
        (∑ j : Fin (N + 1 - L), |z.1 j|) +
      bSigma (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax kBar k.1 *
        ‖z.2.1 k.castSucc‖ +
      bC (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax kBar k.1 +
      ‖K *ᵥ z.2.2.2 k.castSucc‖ ≤ uMax)

/-- **Per-step slack norm counterexample**:
under the literal per-step slack constraint `‖σ_k(t)‖_∞` for `k = 0, ..., L - 1` in
–, `σ_L` is unconstrained (and even restricting to steps
`0 ≤ k < L`, `σ_0` is not constrained by `a_{σ,L}`), so a feasible tuple `z*` with
`‖z*‖_∞` bounded on `0 ≤ k < L` (`σ_0 = 0`, `σ_1 = 1`) satisfies
`IsLiteralPerStepSigmaFeasibleSF` yet violates  at step `L = 1`
even when `‖σ(t)‖_∞` is replaced by `sup_{k < L} ‖σ_k(t)‖_∞`. -/
theorem erratum_ocp_sf_per_step_sigma_false :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := 0
    let A_K := preStabMatrix A B K
    let L := 1; let N := 5
    let nu_d : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 1 ∨ k = 3 ∨ k = 4 then 1 else 0
    let w_d : ℕ → Fin 1 → ℝ := 0
    let wMax : ℝ := 1 / 100
    let xHat_d : ℕ → Fin 1 → ℝ := Matrix.controlTrajectory A_K B 0 nu_d
    let x_d := fun k ↦ xHat_d k + cumulatedDisturbance A_K w_d k
    let dBar := canonicalDisturbanceBound A_K wMax
    let rhoA := canonicalPowerBound A_K
    let cPe := cPeConstant nu_d xHat_d L N
    let Gamma : ℝ := 1
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1
    let alphaStar : Fin (N + 1 - L) → ℝ := Pi.single ⟨4, by decide⟩ 1
    let nuStar : Fin L → Fin 1 → ℝ := fun _ _ ↦ 1
    let xBarStar : Fin (L + 1) → Fin 1 → ℝ := fun k _ ↦ if k.1 = 0 then 1 else 0
    let sigmaStar : Fin (L + 1) → Fin 1 → ℝ := fun k _ ↦ if k.1 = 1 then 1 else 0
    let zStar : DecisionSF (Fin 1) (Fin 1) L (N + 1 - L) :=
      (alphaStar, sigmaStar, nuStar, xBarStar)
    let xHatL := openLoopPredictedState A_K B x₀
      (fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0) L
    Matrix.IsControllable A B ∧ IsDisturbedStateTrajectory A_K B x_d nu_d w_d N ∧
    (∀ i < N, inDisturbanceBox wMax (w_d i)) ∧
    Matrix.IsColPersistentlyExciting nu_d (L + 1 + 1) (N + 1 - (L + 1 + 1)) ∧
    IsLiteralPerStepSigmaFeasibleSF nu_d x_d K N L (by decide) rhoA dBar cPe Gamma
      2 2 0 x₀ zStar ∧
    ¬ IsFeasibleSF nu_d x_d K N L (by decide) rhoA dBar cPe Gamma 2 2 0 x₀ zStar ∧
    ‖xHatL - zStar.2.2.2 ⟨L, Nat.lt_succ_self L⟩‖ >
      cAlpha rhoA dBar N L L * (∑ j : Fin (N + 1 - L), |zStar.1 j|) +
      cSigma rhoA L * ‖zStar.2.1 ⟨0, by decide⟩‖ := by
  intro A B K A_K L N nu_d w_d wMax xHat_d x_d dBar rhoA cPe Gamma x₀
    alphaStar nuStar xBarStar sigmaStar zStar xHatL
  have hAK : A_K = 0 := by ext i j; simp [A_K, preStabMatrix_def, A, K]
  have hctrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff, eq_top_iff]; intro x _
    have hx : x = x 0 • ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ ↦ 1)) := by
      ext i; rw [Fin.eq_zero i]; simp
    rw [hx]; exact Submodule.smul_mem _ _ (Matrix.mulVec_mem_reachableSubmodule _ _ _)
  have htraj : IsDisturbedStateTrajectory A_K B x_d nu_d w_d N := fun k _ ↦ by
    simp only [x_d, xHat_d, controlTrajectory_succ, cumulatedDisturbance_succ, mulVec_add]
    abel
  have hw : ∀ i < N, inDisturbanceBox wMax (w_d i) := fun i _ ↦ by
    rw [inDisturbanceBox_iff]; simp [w_d, wMax]
  have hnu0 : nu_d 0 0 = 0 := rfl
  have hnu1 : nu_d 1 0 = 1 := rfl
  have hnu2 : nu_d 2 0 = 0 := rfl
  have hnu3 : nu_d 3 0 = 1 := rfl
  have hnu4 : nu_d 4 0 = 1 := rfl
  have hPE : Matrix.IsColPersistentlyExciting nu_d (L + 1 + 1) (N + 1 - (L + 1 + 1)) := by
    rw [Matrix.isColPersistentlyExciting_iff_mulVec_surjective]
    dsimp only [L, N]
    intro v
    refine ⟨![v (⟨1, by decide⟩, 0) + v (⟨0, by decide⟩, 0) - v (⟨2, by decide⟩, 0),
      v (⟨0, by decide⟩, 0), v (⟨2, by decide⟩, 0) - v (⟨0, by decide⟩, 0)], ?_⟩
    ext ⟨⟨i, hi⟩, r⟩; rw [Fin.eq_zero r, colBlockHankel_mulVec_apply]
    rcases i with _ | _ | _ | i
    · erw [Fin.sum_univ_three]
      simp [hnu0, hnu1, hnu2]
    · erw [Fin.sum_univ_three]
      simp [hnu1, hnu2, hnu3]
    · erw [Fin.sum_univ_three]
      simp [hnu2, hnu3, hnu4]
    · omega
  have hxHat_val : ∀ k, xHat_d k 0 = if k = 2 ∨ k = 4 ∨ k = 5 then 1 else 0 := fun k ↦ by
    cases k with
    | zero => simp [xHat_d]
    | succ k =>
      simp only [xHat_d, controlTrajectory_succ, hAK, zero_mulVec, zero_add, B,
        Matrix.one_mulVec, nu_d]
      by_cases h : k = 1 ∨ k = 3 ∨ k = 4
      · rcases h with rfl | rfl | rfl <;> simp
      · have hne1 : k + 1 ≠ 2 := by omega
        have hne2 : k + 1 ≠ 4 := by omega
        have hne3 : k + 1 ≠ 5 := by omega
        simp [h, hne1, hne2, hne3]
  have hxd_val : ∀ k, x_d k 0 = if k = 2 ∨ k = 4 ∨ k = 5 then 1 else 0 := fun k ↦ by
    simp [x_d, hxHat_val, w_d, cumulatedDisturbance_def]
  have hrho0 : rhoA 0 = 1 := le_antisymm
    ((maxRowL1Norm_le_iff _).mpr ⟨zero_le_one, fun i ↦ by rw [Fin.eq_zero i]; simp [rowL1Norm_def]⟩)
    (le_trans (by simp [rowL1Norm_def]) (rowL1Norm_le_maxRowL1Norm _ 0))
  have hrho_pos : ∀ k, 1 ≤ k → rhoA k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    dsimp [rhoA]
    rw [canonicalPowerBound_def, hAK, zero_pow (by omega), maxRowL1Norm_zero]
  have hd0 : dBar 0 = 0 := by simp [dBar, canonicalDisturbanceBound_def]
  have hd_pos : ∀ k, 1 ≤ k → dBar k = 1 / 100 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    dsimp [dBar, canonicalDisturbanceBound_def]
    rw [Finset.sum_eq_single m (fun i hi hne ↦ by
      have hi_lt := Finset.mem_range.mp hi
      have hpos : 1 ≤ m + 1 - 1 - i := by omega
      have hr : canonicalPowerBound A_K (m - i) = 0 := hrho_pos (m + 1 - 1 - i) hpos
      rw [canonicalPowerBound_def] at hr
      rw [hr, zero_mul]) (by simp)]
    simp only [Nat.sub_self, pow_zero]
    have hr0 : canonicalPowerBound A_K 0 = 1 := hrho0
    rw [canonicalPowerBound_def, pow_zero] at hr0
    rw [hr0, one_mul]
  have hsum_a : (∑ j : Fin (N + 1 - L), |alphaStar j|) = 1 := by
    dsimp [alphaStar, N, L]
    rw [Finset.sum_eq_single ⟨4, by decide⟩
      (fun b _ hb ↦ by rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (show (b : ℕ) ≠ 4 from
        fun h ↦ hb (Fin.ext h)))]; simp) (by simp)]
    simp
  have hca0_eq : cAlpha rhoA dBar N L 0 = 1 / 50 := by
    rw [cAlpha_def, show N - L = 4 by rfl, hrho0, hd_pos 4 (by decide)]
    norm_num
  have hca1_eq : cAlpha rhoA dBar N L 1 = 1 / 100 := by
    rw [cAlpha_def, show N - L = 4 by rfl, hrho_pos 1 le_rfl, hd_pos 5 (by decide)]
    norm_num
  have hca0 : cAlpha rhoA dBar N L 0 ≤ 1 / 5 := by linarith [hca0_eq]
  have hca1 : cAlpha rhoA dBar N L 1 ≤ 1 / 5 := by linarith [hca1_eq]
  have hca0_nn : 0 ≤ cAlpha rhoA dBar N L 0 := by linarith [hca0_eq]
  have hcs_eq : cSigma rhoA 0 = 2 ∧ cSigma rhoA 1 = 1 := by
    refine ⟨?_, ?_⟩ <;> simp [cSigma_def, hrho0, hrho_pos]; norm_num
  have hlit_feas : IsLiteralPerStepSigmaFeasibleSF nu_d x_d K N L (by decide) rhoA dBar
      cPe Gamma 2 2 0 x₀ zStar := by
    refine ⟨fun k r ↦ ?_, fun k i ↦ ?_, rfl, rfl, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [Fin.eq_zero r, Fin.eq_zero k, colBlockHankel_mulVec_apply]
      dsimp only [L, N, zStar, alphaStar, nuStar]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp [nu_d]
    · rw [Fin.eq_zero i, colBlockHankel_mulVec_apply]
      dsimp only [L, N, zStar, alphaStar, sigmaStar, xBarStar] at k ⊢
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      fin_cases k <;> simp [hxd_val]
    · rw [Fin.eq_zero k]
      have hst0 := stateTighteningTuple_of_lt (dim := Fintype.card (Fin 1)) (N := N) (L := L)
        (by decide) rhoA dBar cPe Gamma 2 (k := 0) (by decide)
      have hsig0 : ‖zStar.2.1 (0 : Fin 1).castSucc‖ = 0 := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg le_rfl).mpr fun i ↦ ?_) (norm_nonneg _)
        rw [Fin.eq_zero i]; simp [zStar, sigmaStar]
      have hnu1 : (∑ j : Fin L, ∑ r : Fin 1, |zStar.2.2.1 j r|) = 1 := by
        simp [L, zStar, nuStar]
      have hx0 : ‖zStar.2.2.2 (0 : Fin 1).castSucc‖ = 1 := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
        · rw [Fin.eq_zero i]; simp [zStar, xBarStar]
        · have h : |zStar.2.2.2 (0 : Fin 1).castSucc 0| ≤ ‖zStar.2.2.2 (0 : Fin 1).castSucc‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (zStar.2.2.2 (0 : Fin 1).castSucc) 0
          have hval : zStar.2.2.2 (0 : Fin 1).castSucc 0 = 1 := by simp [zStar, xBarStar]
          rwa [hval, abs_one] at h
      change ‖zStar.2.2.2 (0 : Fin 1).castSucc‖ +
        (stateTighteningTuple 1 N L (by decide) rhoA dBar cPe Gamma 2 0).1 *
          (∑ j : Fin L, ∑ r : Fin 1, |zStar.2.2.1 j r|) +
        (stateTighteningTuple 1 N L (by decide) rhoA dBar cPe Gamma 2 0).2.1 *
          (∑ j : Fin (N + 1 - L), |zStar.1 j|) +
        (stateTighteningTuple 1 N L (by decide) rhoA dBar cPe Gamma 2 0).2.2.1 *
          ‖zStar.2.1 (0 : Fin 1).castSucc‖ +
        (stateTighteningTuple 1 N L (by decide) rhoA dBar cPe Gamma 2 0).2.2.2 ≤ 2
      have hst0' : stateTighteningTuple 1 N L (by decide) rhoA dBar cPe Gamma 2 0 =
          (0, cAlpha rhoA dBar N L 0, 2, 0) := by
        simpa only [Fintype.card_fin, hcs_eq.1, hd0] using hst0
      rw [hx0, hnu1, hsum_a, hsig0, hst0']
      nlinarith
    · rw [Fin.eq_zero k]
      have hin0 := inputTighteningTuple_of_lt (dim := Fintype.card (Fin 1)) (N := N) (L := L)
        (by decide) rhoA dBar cPe Gamma 2 (kBar := 0) (k := 0) (by decide)
      have hnu0 : ‖zStar.2.2.1 0‖ = 1 := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r ↦ ?_) ?_
        · rw [Fin.eq_zero r]; simp [zStar, nuStar]
        · have h : |zStar.2.2.1 0 0| ≤ ‖zStar.2.2.1 0‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (zStar.2.2.1 0) 0
          have hval : zStar.2.2.1 0 0 = 1 := by simp [zStar, nuStar]
          rwa [hval, abs_one] at h
      change ‖zStar.2.2.1 0‖ +
        (inputTighteningTuple 1 N L (by decide) rhoA dBar cPe Gamma 2 0 0).1 *
          (∑ j : Fin L, ∑ r : Fin 1, |zStar.2.2.1 j r|) +
        (inputTighteningTuple 1 N L (by decide) rhoA dBar cPe Gamma 2 0 0).2.1 *
          (∑ j : Fin (N + 1 - L), |zStar.1 j|) +
        (inputTighteningTuple 1 N L (by decide) rhoA dBar cPe Gamma 2 0 0).2.2.1 *
          ‖zStar.2.1 (0 : Fin 1).castSucc‖ +
        (inputTighteningTuple 1 N L (by decide) rhoA dBar cPe Gamma 2 0 0).2.2.2 +
        ‖K *ᵥ zStar.2.2.2 (0 : Fin 1).castSucc‖ ≤ 2
      have hin0' : inputTighteningTuple 1 N L (by decide) rhoA dBar cPe Gamma 2 0 0 =
          (0, 0, 0, 0) := by
        simpa only [Fintype.card_fin, zero_mul] using hin0
      rw [hnu0, hin0']
      simp [zStar, K]
  have hnot_feas : ¬ IsFeasibleSF nu_d x_d K N L (by decide) rhoA dBar cPe Gamma
      2 2 0 x₀ zStar := by
    intro hfeas
    have hsc := hfeas.2.2.2.2.1 ⟨0, by decide⟩
    have hst0 := stateTighteningTuple_of_lt (dim := Fintype.card (Fin 1)) (N := N) (L := L)
      (by decide) rhoA dBar cPe Gamma 2 (k := 0) (by decide)
    have hsig_ge : (1 : ℝ) ≤ ‖zStar.2.1‖ := by
      have h1 : ‖zStar.2.1 ⟨1, by decide⟩‖ ≤ ‖zStar.2.1‖ :=
        norm_le_pi_norm zStar.2.1 ⟨1, by decide⟩
      have h2 : (1 : ℝ) ≤ ‖zStar.2.1 ⟨1, by decide⟩‖ := by
        have h3 : |zStar.2.1 ⟨1, by decide⟩ 0| ≤ ‖zStar.2.1 ⟨1, by decide⟩‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (zStar.2.1 ⟨1, by decide⟩) 0
        have hval : zStar.2.1 ⟨1, by decide⟩ 0 = 1 := by simp [zStar, sigmaStar]
        rwa [hval, abs_one] at h3
      exact le_trans h2 h1
    have hnu_nn : 0 ≤ ∑ j : Fin L, ∑ r : Fin 1, |zStar.2.2.1 j r| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hx0 : ‖zStar.2.2.2 (0 : Fin 1).castSucc‖ = 1 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
      · rw [Fin.eq_zero i]; simp [zStar, xBarStar]
      · have h : |zStar.2.2.2 (0 : Fin 1).castSucc 0| ≤ ‖zStar.2.2.2 (0 : Fin 1).castSucc‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (zStar.2.2.2 (0 : Fin 1).castSucc) 0
        have hval : zStar.2.2.2 (0 : Fin 1).castSucc 0 = 1 := by simp [zStar, xBarStar]
        rwa [hval, abs_one] at h
    change ‖zStar.2.2.2 (0 : Fin 1).castSucc‖ +
      (stateTighteningTuple 1 N L (by decide) rhoA dBar cPe Gamma 2 0).1 *
        (∑ j : Fin L, ∑ r : Fin 1, |zStar.2.2.1 j r|) +
      (stateTighteningTuple 1 N L (by decide) rhoA dBar cPe Gamma 2 0).2.1 *
        (∑ j : Fin (N + 1 - L), |zStar.1 j|) +
      (stateTighteningTuple 1 N L (by decide) rhoA dBar cPe Gamma 2 0).2.2.1 * ‖zStar.2.1‖ +
      (stateTighteningTuple 1 N L (by decide) rhoA dBar cPe Gamma 2 0).2.2.2 ≤ 2 at hsc
    have hst0' : stateTighteningTuple 1 N L (by decide) rhoA dBar cPe Gamma 2 0 =
        (0, cAlpha rhoA dBar N L 0, 2, 0) := by
      simpa only [Fintype.card_fin, hcs_eq.1, hd0] using hst0
    rw [hx0, hsum_a, hst0'] at hsc
    nlinarith only [hsc, hnu_nn, hca0_nn, hsig_ge]
  have hxHatL_one : ‖xHatL - zStar.2.2.2 ⟨L, Nat.lt_succ_self L⟩‖ = 1 := by
    have hx1 : xHatL = fun _ ↦ 1 := by
      dsimp [xHatL, L]
      rw [openLoopPredictedState_succ, openLoopPredictedState_zero, hAK, Matrix.zero_mulVec,
        zero_add]
      ext i; rw [Fin.eq_zero i]; simp [B, zStar, nuStar]
    rw [hx1]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · rw [Fin.eq_zero i]; simp [zStar, xBarStar, L]
    · have h : |((fun _ : Fin 1 ↦ (1 : ℝ)) - zStar.2.2.2 ⟨L, Nat.lt_succ_self L⟩) 0| ≤
          ‖(fun _ : Fin 1 ↦ (1 : ℝ)) - zStar.2.2.2 ⟨L, Nat.lt_succ_self L⟩‖ := by
        simpa [Real.norm_eq_abs] using
          norm_le_pi_norm ((fun _ : Fin 1 ↦ (1 : ℝ)) - zStar.2.2.2 ⟨L, Nat.lt_succ_self L⟩) 0
      have hval : ((fun _ : Fin 1 ↦ (1 : ℝ)) - zStar.2.2.2 ⟨L, Nat.lt_succ_self L⟩) 0 = 1 := by
        simp [zStar, xBarStar, L]
      rwa [hval, abs_one] at h
  refine ⟨hctrl, htraj, hw, hPE, hlit_feas, hnot_feas, ?_⟩
  have hsig0 : ‖zStar.2.1 ⟨0, by decide⟩‖ = 0 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg le_rfl).mpr fun i ↦ ?_) (norm_nonneg _)
    rw [Fin.eq_zero i]; simp [zStar, sigmaStar]
  rw [hxHatL_one, hsum_a, hsig0, mul_zero, add_zero, mul_one]
  linarith [hca1]

end Papers.arxiv_2203_07055
