module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anilkumar Parsi, Andrea Iannelli, Roy S.
   Smith, "An explicit dual control approach for constrained reference tracking of uncertain
   linear systems", arXiv:2202.02351 (v1), https://arxiv.org/abs/2202.02351. Original paper
   copyright (c) 2022 Anilkumar Parsi, Andrea Iannelli, Roy S. Smith, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02351.RobustTubeTerminal
public import Papers.arxiv_2202_02351.PredictedTubeCost

/-!
# Simulation Models, Assumption Verification, and Benchmark Errata Witnesses

This module formalizes under standard Lean axioms Section V of Parsi, Iannelli, and Smith
(`arXiv:2202.02351v1`), together with standing-assumption-compliant counterexamples for the
literal typographical discrepancies in Sections II–III on the paper's two-state benchmark system:

1. **Two-state benchmark (`twoStateSystem`, Section V.A, `eq:ExampleSystem`)**: full verification
   of domain well-posedness, initial parameter membership, unit-hyperbox polytope validity,
   support constants (`supportWBar = 1 / 10`, `maxSupportFBar = 1 / 3`), full-rank setpoint
   solvability (Assumption 2), $\lambda$-contractivity with $\lambda_c = 24 / 25$ and robust
   stabilization (Assumptions 3–4).
2. **Six-state mass-spring-damper (`sixStateSystem`, Section V.B)**: Euler discretization
   ($t_s = 1 / 10$) of the three-mass spring-damper benchmark (both the physically coupled model
   `sixStateSystem` and the literal printed matrix `literalSixStateSystem`), with domain
   well-posedness, full-rank setpoint solvability, and rigid-translation equilibrium separation.
3. **Source-errata counterexamples on `twoStateSystem`**: non-falsified residual indexing
   (`eq:Dtdt`), offline terminal center subtraction (`eq:OfflineTerminalSet3`), online terminal
   input vertex (`eq:x_jNk`), and predicted tube residual vertex (`eq:x_til_jlk`).

## Main declarations

- **Section V.A**: `box2Normal`, `twoStateSystem`, `twoStateQ`, `twoStateR`,
  `twoStateInitialThetaBar`, `twoStatePolytope`, `twoStateGain`, `twoStateLambda`,
  `mem_twoStateSystem_paramSet_iff`, `mem_twoStateSystem_disturbanceSet_iff`,
  `mem_twoStateSystem_constraintSet_iff`, `twoStateSystem_isWellPosedDomains`,
  `twoStateInitialThetaBar_mem_paramSet`, `twoStatePolytope_isValidPolytope`,
  `supportWBar_twoState`, `maxSupportFBar_twoState`, `twoStateSystem_satisfiesFullRankSetpoint`,
  `twoStateSystem_isLambdaContractive`, `twoStateSystem_isContractiveTubeShape`,
  `twoStateSystem_isRobustlyStabilizing`.
- **Section V.B**: `sixStateSystemWith`, `sixStateSystem`, `literalSixStateSystem`, `sixStateQ`,
  `sixStateR`, `sixStateSystem_isWellPosedDomains`, `literalSixStateSystem_isWellPosedDomains`,
  `sixStateSystem_satisfiesFullRankSetpoint`, `literalSixStateSystem_satisfiesFullRankSetpoint`,
  `sixStateSystem_stateMat_rigidTranslation`,
  `literalSixStateSystem_stateMat_zero_rigidTranslation_ne`.
- **Errata witnesses**: `twoState_erratum_literalNonFalsifiedSet`,
  `twoState_erratum_literalOfflineTerminalIneq`, `twoState_erratum_literalOnlineTerminalLP`,
  `twoState_erratum_literalPredictedTubeLP`.

## Source correspondence

- Section V.A (`Sec:2StateEx`, `eq:ExampleSystem`, `main.tex` lines 1057–1075): `twoStateSystem`
  through `twoStateSystem_isRobustlyStabilizing`.
- Section V.B (`Sec:6StateEx`, `main.tex` lines 1115–1160): `sixStateSystem` through
  `literalSixStateSystem_stateMat_zero_rigidTranslation_ne`.
- Section II.A (`eq:Dtdt`, line 229), Section II.D.1 (`eq:OfflineTerminalSet3`, lines 414–415),
  Section II.D.2 (`eq:x_jNk`, line 438), and Section III.B (`eq:x_til_jlk`, line 608):
  `twoState_erratum_literalNonFalsifiedSet` through `twoState_erratum_literalPredictedTubeLP`.

## Formalization Notes

- In Section V.B (`main.tex` line 1130 of `arXiv:2202.02351v1`), row 4 of the continuous-time
  matrix $A$ omits the $(x_3, v_3)$ spring-damper coupling $(k_{23}, c_{23})$ in columns 5–6,
  writing `0 & 0` instead of `k_{23} & c_{23}`; `sixStateSystem` includes the physical coupling
  while `literalSixStateSystem` records the literal printed matrix.
- The four counterexamples `twoState_erratum_*` exhibit the Section II–III errata (`eq:Dtdt`,
  `eq:OfflineTerminalSet3`, `eq:x_jNk`, `eq:x_til_jlk`) on `twoStateSystem`, which satisfies all
  standing assumptions of the paper.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2202_02351

/-! ### 1. Generic hyperbox and rank-surjectivity helpers -/

section HyperboxAndRankHelpers

/-- Standard `2 * d × d` hyperbox normal matrix `[e_0ᵀ; -e_0ᵀ; ...; e_{d-1}ᵀ; -e_{d-1}ᵀ]`. -/
def hyperboxMat (d : ℕ) : Matrix (Fin (2 * d)) (Fin d) ℝ :=
  Matrix.of fun r c ↦ if r.val / 2 = c.val then (if r.val % 2 = 0 then (1 : ℝ) else -1) else 0

lemma hyperboxMat_def (d : ℕ) :
    hyperboxMat d = Matrix.of fun r c ↦
      if r.val / 2 = c.val then (if r.val % 2 = 0 then (1 : ℝ) else -1) else 0 := rfl

@[simp, grind =] lemma hyperboxMat_apply (d : ℕ) (r : Fin (2 * d)) (c : Fin d) :
    hyperboxMat d r c = if r.val / 2 = c.val then (if r.val % 2 = 0 then (1 : ℝ) else -1) else 0 :=
  rfl

private lemma hyperboxMat_mulVec_apply {d : ℕ} (v : Fin d → ℝ) (r : Fin (2 * d)) :
    (hyperboxMat d *ᵥ v) r =
      if r.val % 2 = 0 then v ⟨r.val / 2, by omega⟩ else -v ⟨r.val / 2, by omega⟩ := by
  let c₀ : Fin d := ⟨r.val / 2, by omega⟩
  change ∑ c : Fin d, hyperboxMat d r c * v c = _
  rw [Finset.sum_eq_single c₀]
  · simp only [c₀, hyperboxMat_apply, ite_true]
    split_ifs <;> simp
  · intro c _ hc
    have hne : r.val / 2 ≠ c.val := fun h ↦ hc (Fin.ext h.symm)
    simp [hne]
  · intro hc₀
    exact False.elim (hc₀ (Finset.mem_univ c₀))

private lemma hyperboxMat_mulVec_le_const_iff {d : ℕ} {b : ℝ} (v : Fin d → ℝ) :
    hyperboxMat d *ᵥ v ≤ (fun _ ↦ b) ↔ ∀ c : Fin d, |v c| ≤ b := by
  constructor
  · intro h c
    rw [abs_le]
    have h0 := h ⟨2 * c.val, by omega⟩
    have h1 := h ⟨2 * c.val + 1, by omega⟩
    rw [hyperboxMat_mulVec_apply] at h0 h1
    have hmod0 : (2 * c.val) % 2 = 0 := by omega
    have hmod1 : (2 * c.val + 1) % 2 ≠ 0 := by omega
    have hdiv0 : (⟨(2 * c.val) / 2, by omega⟩ : Fin d) = c := by
      ext; simp [Nat.mul_div_right _ (by omega : 0 < 2)]
    have hdiv1 : (⟨(2 * c.val + 1) / 2, by omega⟩ : Fin d) = c := by
      ext; simp; omega
    simp only [hmod0, hdiv0, ite_true, hmod1, hdiv1, ite_false] at h0 h1
    exact ⟨by linarith, h0⟩
  · intro h r
    rw [hyperboxMat_mulVec_apply]
    have hc := abs_le.mp (h ⟨r.val / 2, by omega⟩)
    split_ifs
    · exact hc.2
    · linarith

private lemma isCompact_hyperbox {d : ℕ} (b : ℝ) (hb : 0 ≤ b) :
    IsCompact (Matrix.matrixPolyhedron (hyperboxMat d) (fun _ ↦ b)) := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨Matrix.isClosed_matrixPolyhedron _ _, isBounded_iff_forall_norm_le.mpr ⟨b, fun v hv ↦ ?_⟩⟩
  rw [pi_norm_le_iff_of_nonneg hb]
  intro c
  rw [Real.norm_eq_abs]
  exact (hyperboxMat_mulVec_le_const_iff v).mp hv c

/-- Block state-input constraint matrix `F` encoding `‖x‖_∞ ≤ 1 / a` in the first `2 * n` rows. -/
def blockBoxConstraintF (n m : ℕ) (a : ℝ) : Matrix (Fin (2 * n + 2 * m)) (Fin n) ℝ :=
  Matrix.of fun r c ↦ if h : r.val < 2 * n then a * hyperboxMat n ⟨r.val, h⟩ c else 0

lemma blockBoxConstraintF_def (n m : ℕ) (a : ℝ) :
    blockBoxConstraintF n m a = Matrix.of fun r c ↦
      if h : r.val < 2 * n then a * hyperboxMat n ⟨r.val, h⟩ c else 0 := rfl

/-- Block state-input constraint matrix `G` encoding `‖u‖_∞ ≤ 1 / b` in the last `2 * m` rows. -/
def blockBoxConstraintG (n m : ℕ) (b : ℝ) : Matrix (Fin (2 * n + 2 * m)) (Fin m) ℝ :=
  Matrix.of fun r c ↦
    if h : 2 * n ≤ r.val then b * hyperboxMat m ⟨r.val - 2 * n, by omega⟩ c else 0

lemma blockBoxConstraintG_def (n m : ℕ) (b : ℝ) :
    blockBoxConstraintG n m b = Matrix.of fun r c ↦
      if h : 2 * n ≤ r.val then b * hyperboxMat m ⟨r.val - 2 * n, by omega⟩ c else 0 := rfl

private lemma blockBoxConstraintF_mulVec_apply {n m : ℕ} {a : ℝ} (x : Fin n → ℝ)
    (r : Fin (2 * n + 2 * m)) :
    (blockBoxConstraintF n m a *ᵥ x) r =
      if h : r.val < 2 * n then a * (hyperboxMat n *ᵥ x) ⟨r.val, h⟩ else 0 := by
  change ∑ c : Fin n, blockBoxConstraintF n m a r c * x c = _
  by_cases h : r.val < 2 * n
  · simp only [blockBoxConstraintF, Matrix.of_apply, h, dite_true, mul_assoc]
    rw [← Finset.mul_sum]; congr 1
  · simp [blockBoxConstraintF, h]

private lemma blockBoxConstraintG_mulVec_apply {n m : ℕ} {b : ℝ} (u : Fin m → ℝ)
    (r : Fin (2 * n + 2 * m)) :
    (blockBoxConstraintG n m b *ᵥ u) r =
      if h : 2 * n ≤ r.val then b * (hyperboxMat m *ᵥ u) ⟨r.val - 2 * n, by omega⟩ else 0 := by
  change ∑ c : Fin m, blockBoxConstraintG n m b r c * u c = _
  by_cases h : 2 * n ≤ r.val
  · simp only [blockBoxConstraintG, Matrix.of_apply, h, dite_true, mul_assoc]
    rw [← Finset.mul_sum]; congr 1
  · simp [blockBoxConstraintG, h]

private lemma blockBoxConstraint_le_one_iff {n m : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    blockBoxConstraintF n m a *ᵥ x + blockBoxConstraintG n m b *ᵥ u ≤ 1 ↔
      (∀ i : Fin n, |x i| ≤ 1 / a) ∧ (∀ j : Fin m, |u j| ≤ 1 / b) := by
  have hiff : blockBoxConstraintF n m a *ᵥ x + blockBoxConstraintG n m b *ᵥ u ≤ 1 ↔
      (hyperboxMat n *ᵥ x ≤ fun _ ↦ 1 / a) ∧ (hyperboxMat m *ᵥ u ≤ fun _ ↦ 1 / b) := by
    constructor
    · intro h
      refine ⟨fun r₁ ↦ ?_, fun r₂ ↦ ?_⟩
      · have hr := h ⟨r₁.val, by omega⟩
        simp only [Pi.add_apply, Pi.one_apply, blockBoxConstraintF_mulVec_apply,
          blockBoxConstraintG_mulVec_apply] at hr
        have hlt : (⟨r₁.val, by omega⟩ : Fin (2 * n + 2 * m)).val < 2 * n := r₁.isLt
        have hge : ¬ (2 * n ≤ (⟨r₁.val, by omega⟩ : Fin (2 * n + 2 * m)).val) := by omega
        simp only [hlt, hge, dite_true, dite_false, add_zero] at hr
        exact (le_div_iff₀ ha).mpr (by linarith)
      · have hr := h ⟨2 * n + r₂.val, by omega⟩
        simp only [Pi.add_apply, Pi.one_apply, blockBoxConstraintF_mulVec_apply,
          blockBoxConstraintG_mulVec_apply] at hr
        have hlt : ¬ (2 * n + r₂.val < 2 * n) := by omega
        have hge : 2 * n ≤ 2 * n + r₂.val := by omega
        have hsub : (⟨2 * n + r₂.val - 2 * n, by omega⟩ : Fin (2 * m)) = r₂ := by
          ext; simp
        simp only [hlt, hge, dite_false, dite_true, zero_add, hsub] at hr
        exact (le_div_iff₀ hb).mpr (by linarith)
    · rintro ⟨hx, hu⟩ r
      simp only [Pi.add_apply, Pi.one_apply, blockBoxConstraintF_mulVec_apply,
        blockBoxConstraintG_mulVec_apply]
      by_cases hlt : r.val < 2 * n
      · have hge : ¬ (2 * n ≤ r.val) := by omega
        simp only [hlt, hge, dite_true, dite_false, add_zero]
        have hle := (le_div_iff₀ ha).mp (hx ⟨r.val, hlt⟩)
        linarith
      · have hge : 2 * n ≤ r.val := by omega
        simp only [hlt, hge, dite_false, dite_true, zero_add]
        have hle := (le_div_iff₀ hb).mp (hu ⟨r.val - 2 * n, by omega⟩)
        linarith
  rw [hiff, hyperboxMat_mulVec_le_const_iff, hyperboxMat_mulVec_le_const_iff]

private lemma isCompact_blockBoxConstraint {n m p n_y n_θ n_w : ℕ}
    (sys : UncertainLinearSystem n m p n_y n_θ n_w (2 * n + 2 * m)) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hF : sys.F = blockBoxConstraintF n m a)
    (hG : sys.G = blockBoxConstraintG n m b) : IsCompact sys.constraintSet := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨sys.isClosed_constraintSet, ?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨max (1 / a) (1 / b), fun xu hxu ↦ ?_⟩
  rw [sys.mem_constraintSet_iff, hF, hG, blockBoxConstraint_le_one_iff ha hb] at hxu
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; rw [Real.norm_eq_abs]; exact (hxu.1 i).trans (le_max_left _ _)
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j; rw [Real.norm_eq_abs]; exact (hxu.2 j).trans (le_max_right _ _)

private lemma rank_eq_card_of_surjective {R_idx C_idx : Type*} [Fintype R_idx] [Fintype C_idx]
    (M : Matrix R_idx C_idx ℝ) (hsurj : Function.Surjective M.mulVecLin) :
    M.rank = Fintype.card R_idx := by
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi]

private lemma stackedStateMat_mulVec_stackVec {n m p n_y n_θ n_w n_c N : ℕ}
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (θ : Fin p → ℝ)
    (X : Fin N → Fin n → ℝ) (l : Fin N) (i : Fin n) :
    (sys.stackedStateMat N θ *ᵥ Matrix.stackVec X) (l, i) =
      (sys.stateMat θ *ᵥ X l) i -
        if h : l.val + 1 < N then X ⟨l.val + 1, h⟩ i else 0 := by
  change ∑ q : Fin N × Fin n, sys.stackedStateMat N θ (l, i) q * Matrix.stackVec X q = _
  rw [Fintype.sum_prod_type]
  by_cases hlt : l.val + 1 < N
  · let l_next : Fin N := ⟨l.val + 1, hlt⟩
    have hne : l ≠ l_next := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [l_next] at hv; omega
    rw [Finset.sum_eq_add l l_next hne]
    · have hdiag : ∑ j : Fin n, sys.stackedStateMat N θ (l, i) (l, j) * Matrix.stackVec X (l, j) =
          (sys.stateMat θ *ᵥ X l) i := by
        simp [Matrix.mulVec, dotProduct]
      have hsup : ∑ j : Fin n,
          sys.stackedStateMat N θ (l, i) (l_next, j) * Matrix.stackVec X (l_next, j) =
            -X l_next i := by
        have hv : l_next.val = l.val + 1 := rfl
        simp [hv, Matrix.one_apply]
      rw [hdiag, hsup]
      simp only [hlt, dite_true, sub_eq_add_neg, l_next]
    · rintro l' _ ⟨hl'1, hl'2⟩
      have hv1 : l'.val ≠ l.val := fun hv ↦ hl'1 (Fin.ext hv)
      have hv2 : l'.val ≠ l.val + 1 := fun hv ↦ hl'2 (Fin.ext hv)
      simp [hv1, hv2]
    · exact fun hl ↦ False.elim (hl (Finset.mem_univ l))
    · exact fun hl ↦ False.elim (hl (Finset.mem_univ l_next))
  · rw [Finset.sum_eq_single l]
    · simp [Matrix.mulVec, dotProduct, hlt]
    · intro l' _ hl'
      have hv1 : l'.val ≠ l.val := fun hv ↦ hl' (Fin.ext hv)
      have hv2 : l'.val ≠ l.val + 1 := by omega
      simp [hv1, hv2]
    · exact fun hl ↦ False.elim (hl (Finset.mem_univ l))

private lemma one_kronecker_mulVec_stackVec {N d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ)
    (V : Fin N → Fin d₂ → ℝ) (l : Fin N) (i : Fin d₁) :
    (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M) *ᵥ Matrix.stackVec V) (l, i) = (M *ᵥ V l) i := by
  change ∑ q : Fin N × Fin d₂,
    ((1 : Matrix (Fin N) (Fin N) ℝ) l q.1 * M i q.2) * Matrix.stackVec V q = (M *ᵥ V l) i
  rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
  · simp [Matrix.mulVec, dotProduct]
  · intro l' _ hl'
    simp [hl'.symm]
  · exact fun hl ↦ False.elim (hl (Finset.mem_univ l))

end HyperboxAndRankHelpers

/-! ### 2. Two-state benchmark system and Assumptions 1–4 (Section V.A) -/

section TwoStateBenchmark

/-- Unit 2D hyperbox normal matrix `box2Normal` for `[-1, 1]^2`. -/
def box2Normal : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; -1, 0; 0, 1; 0, -1]

lemma box2Normal_def : box2Normal = !![1, 0; -1, 0; 0, 1; 0, -1] := rfl

private lemma box2Normal_eq_hyperboxMat : box2Normal = hyperboxMat 2 := by
  ext r c; fin_cases r <;> fin_cases c <;> rfl

/-- Two-state, two-input, two-parameter uncertain linear benchmark system with box parameter,
disturbance, and state-input constraint sets. -/
noncomputable def twoStateSystem : UncertainLinearSystem 2 2 2 2 4 4 8 where
  A0 := !![17 / 20, 1 / 2; 1 / 5, 7 / 10]
  A_param := fun i ↦ if i = 0 then !![1 / 10, 0; 0, 1 / 5] else 0
  B0 := !![1, 2 / 5; 1 / 5, 3 / 5]
  B_param := fun i ↦ if i = 0 then 0 else !![0, 1 / 5; 0, 7 / 20]
  C := 1
  H_θ := box2Normal
  h_θ := ![1, 1, 1, 1]
  H_w := box2Normal
  h_w := ![1 / 10, 1 / 10, 1 / 10, 1 / 10]
  F := blockBoxConstraintF 2 2 (1 / 3)
  G := blockBoxConstraintG 2 2 (1 / 2)

lemma twoStateSystem_def : twoStateSystem =
    { A0 := !![17 / 20, 1 / 2; 1 / 5, 7 / 10]
      A_param := fun i ↦ if i = 0 then !![1 / 10, 0; 0, 1 / 5] else 0
      B0 := !![1, 2 / 5; 1 / 5, 3 / 5]
      B_param := fun i ↦ if i = 0 then 0 else !![0, 1 / 5; 0, 7 / 20]
      C := 1
      H_θ := box2Normal
      h_θ := ![1, 1, 1, 1]
      H_w := box2Normal
      h_w := ![1 / 10, 1 / 10, 1 / 10, 1 / 10]
      F := blockBoxConstraintF 2 2 (1 / 3)
      G := blockBoxConstraintG 2 2 (1 / 2) } := rfl

/-- Output stage cost matrix $Q = 2 I_2$ for `twoStateSystem`. -/
def twoStateQ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1

lemma twoStateQ_def : twoStateQ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Input stage cost matrix $R = I_2$ for `twoStateSystem`. -/
def twoStateR : Matrix (Fin 2) (Fin 2) ℝ := 1

lemma twoStateR_def : twoStateR = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Initial nominal parameter estimate $\bar{\theta}_0 = [0.1, 0.1]^\top$ for `twoStateSystem`. -/
noncomputable def twoStateInitialThetaBar : Fin 2 → ℝ := ![1 / 10, 1 / 10]

lemma twoStateInitialThetaBar_def : twoStateInitialThetaBar = ![1 / 10, 1 / 10] := rfl

/-- Unit 2D hyperbox base tube polytope $\mathbb{X}_0 = [-1, 1]^2$ for `twoStateSystem`. -/
def twoStatePolytope : TubePolytope 2 4 4 where
  H_x := box2Normal
  vertices := ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]]

lemma twoStatePolytope_def : twoStatePolytope =
    { H_x := box2Normal, vertices := ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]] } := rfl

/-- Prestabilizing affine feedback gain $K = -0.6 I_2$ for `twoStateSystem`. -/
noncomputable def twoStateGain : Matrix (Fin 2) (Fin 2) ℝ := -(3 / 5 : ℝ) • 1

lemma twoStateGain_def : twoStateGain = -(3 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Tube contractivity factor $\lambda_c = 0.96 = 24 / 25$ for `twoStateSystem`. -/
noncomputable def twoStateLambda : ℝ := 24 / 25

lemma twoStateLambda_def : twoStateLambda = 24 / 25 := rfl

/-- Exact coordinatewise characterization of `twoStateSystem.paramSet`. -/
theorem mem_twoStateSystem_paramSet_iff {θ : Fin 2 → ℝ} :
    θ ∈ twoStateSystem.paramSet ↔ |θ 0| ≤ 1 ∧ |θ 1| ≤ 1 := by
  rw [twoStateSystem.mem_paramSet_iff, twoStateSystem_def]
  have h1 : (![1, 1, 1, 1] : Fin 4 → ℝ) = fun _ ↦ 1 := by ext r; fin_cases r <;> rfl
  change box2Normal *ᵥ θ ≤ ![1, 1, 1, 1] ↔ _
  rw [h1, box2Normal_eq_hyperboxMat, hyperboxMat_mulVec_le_const_iff, Fin.forall_fin_two]

/-- Exact coordinatewise characterization of `twoStateSystem.disturbanceSet`. -/
theorem mem_twoStateSystem_disturbanceSet_iff {w : Fin 2 → ℝ} :
    w ∈ twoStateSystem.disturbanceSet ↔ |w 0| ≤ 1 / 10 ∧ |w 1| ≤ 1 / 10 := by
  rw [twoStateSystem.mem_disturbanceSet_iff, twoStateSystem_def]
  have h1 : (![1 / 10, 1 / 10, 1 / 10, 1 / 10] : Fin 4 → ℝ) = fun _ ↦ 1 / 10 := by
    ext r; fin_cases r <;> rfl
  change box2Normal *ᵥ w ≤ ![1 / 10, 1 / 10, 1 / 10, 1 / 10] ↔ _
  rw [h1, box2Normal_eq_hyperboxMat, hyperboxMat_mulVec_le_const_iff, Fin.forall_fin_two]

/-- Exact coordinatewise characterization of `twoStateSystem.constraintSet`. -/
theorem mem_twoStateSystem_constraintSet_iff {x u : Fin 2 → ℝ} :
    (x, u) ∈ twoStateSystem.constraintSet ↔ |x 0| ≤ 3 ∧ |x 1| ≤ 3 ∧ |u 0| ≤ 2 ∧ |u 1| ≤ 2 := by
  rw [twoStateSystem.mem_constraintSet_iff, twoStateSystem_def]
  change blockBoxConstraintF 2 2 (1 / 3) *ᵥ x + blockBoxConstraintG 2 2 (1 / 2) *ᵥ u ≤ 1 ↔ _
  rw [blockBoxConstraint_le_one_iff (by norm_num) (by norm_num), Fin.forall_fin_two,
    Fin.forall_fin_two]
  norm_num; tauto

/-- Exact coordinatewise characterization of `twoStatePolytope.halfspaceSet`. -/
private lemma mem_twoStatePolytope_halfspaceSet_iff {x : Fin 2 → ℝ} :
    x ∈ twoStatePolytope.halfspaceSet ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
  rw [twoStatePolytope.mem_halfspaceSet_iff, twoStatePolytope_def]
  have h1 : (1 : Fin 4 → ℝ) = fun _ ↦ 1 := rfl
  change box2Normal *ᵥ x ≤ 1 ↔ _
  rw [h1, box2Normal_eq_hyperboxMat, hyperboxMat_mulVec_le_const_iff, Fin.forall_fin_two]

/-- Standing domain well-posedness for `twoStateSystem`. -/
theorem twoStateSystem_isWellPosedDomains : twoStateSystem.IsWellPosedDomains := by
  rw [twoStateSystem.isWellPosedDomains_iff]
  have hθ_ne : twoStateSystem.paramSet.Nonempty :=
    ⟨0, mem_twoStateSystem_paramSet_iff.mpr (by norm_num)⟩
  have hθ_comp : IsCompact twoStateSystem.paramSet := by
    rw [twoStateSystem.paramSet_def, twoStateSystem.paramSetOf_def, twoStateSystem_def]
    have h1 : (![1, 1, 1, 1] : Fin 4 → ℝ) = fun _ ↦ 1 := by ext r; fin_cases r <;> rfl
    change IsCompact (Matrix.matrixPolyhedron box2Normal ![1, 1, 1, 1])
    rw [h1, box2Normal_eq_hyperboxMat]; exact isCompact_hyperbox 1 (by norm_num)
  have hw0 : (0 : Fin 2 → ℝ) ∈ twoStateSystem.disturbanceSet :=
    mem_twoStateSystem_disturbanceSet_iff.mpr (by norm_num)
  have hw_comp : IsCompact twoStateSystem.disturbanceSet := by
    rw [twoStateSystem.disturbanceSet_def, twoStateSystem_def]
    have h1 : (![1 / 10, 1 / 10, 1 / 10, 1 / 10] : Fin 4 → ℝ) = fun _ ↦ 1 / 10 := by
      ext r; fin_cases r <;> rfl
    change IsCompact (Matrix.matrixPolyhedron box2Normal ![1 / 10, 1 / 10, 1 / 10, 1 / 10])
    rw [h1, box2Normal_eq_hyperboxMat]; exact isCompact_hyperbox (1 / 10) (by norm_num)
  have hZ_comp : IsCompact twoStateSystem.constraintSet :=
    isCompact_blockBoxConstraint twoStateSystem (by norm_num) (by norm_num) rfl rfl
  exact ⟨hθ_ne, hθ_comp, hw0, hw_comp, hZ_comp⟩

/-- The initial nominal estimate `twoStateInitialThetaBar` lies in `twoStateSystem.paramSet`. -/
theorem twoStateInitialThetaBar_mem_paramSet :
    twoStateInitialThetaBar ∈ twoStateSystem.paramSet := by
  rw [mem_twoStateSystem_paramSet_iff, twoStateInitialThetaBar_def]
  norm_num

private lemma matrixPolyhedron_box2_eq_convexHull_corners
    (verts : Fin 4 → Fin 2 → ℝ)
    (hverts : verts = ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]]) :
    Matrix.matrixPolyhedron box2Normal ![1, 1, 1, 1] = convexHull ℝ (Set.range verts) := by
  have h1 : (![1, 1, 1, 1] : Fin 4 → ℝ) = fun _ ↦ 1 := by ext r; fin_cases r <;> rfl
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rw [Matrix.mem_matrixPolyhedron_iff, h1, box2Normal_eq_hyperboxMat,
      hyperboxMat_mulVec_le_const_iff, Fin.forall_fin_two] at hx
    rcases abs_le.mp hx.1 with ⟨hx0_lo, hx0_hi⟩
    rcases abs_le.mp hx.2 with ⟨hx1_lo, hx1_hi⟩
    let a0 : ℝ := (1 + x 0) / 2
    let b0 : ℝ := (1 - x 0) / 2
    let a1 : ℝ := (1 + x 1) / 2
    let b1 : ℝ := (1 - x 1) / 2
    let p_pos : Fin 2 → ℝ := a1 • verts 0 + b1 • verts 1
    let p_neg : Fin 2 → ℝ := a1 • verts 2 + b1 • verts 3
    have hpos : p_pos ∈ convexHull ℝ (Set.range verts) :=
      convex_convexHull ℝ (Set.range verts)
        (subset_convexHull ℝ (Set.range verts) ⟨0, rfl⟩)
        (subset_convexHull ℝ (Set.range verts) ⟨1, rfl⟩)
        (by dsimp [a1]; linarith) (by dsimp [b1]; linarith) (by dsimp [a1, b1]; ring)
    have hneg : p_neg ∈ convexHull ℝ (Set.range verts) :=
      convex_convexHull ℝ (Set.range verts)
        (subset_convexHull ℝ (Set.range verts) ⟨2, rfl⟩)
        (subset_convexHull ℝ (Set.range verts) ⟨3, rfl⟩)
        (by dsimp [a1]; linarith) (by dsimp [b1]; linarith) (by dsimp [a1, b1]; ring)
    have hcomb : a0 • p_pos + b0 • p_neg = x := by
      ext i; fin_cases i <;> simp [p_pos, p_neg, a0, b0, a1, b1, hverts] <;> ring
    rw [← hcomb]
    exact convex_convexHull ℝ (Set.range verts) hpos hneg
      (by dsimp [a0]; linarith) (by dsimp [b0]; linarith) (by dsimp [a0, b0]; ring)
  · refine convexHull_min ?_ (Matrix.convex_matrixPolyhedron box2Normal ![1, 1, 1, 1])
    rintro _ ⟨j, rfl⟩
    rw [Matrix.mem_matrixPolyhedron_iff, h1, box2Normal_eq_hyperboxMat,
      hyperboxMat_mulVec_le_const_iff, Fin.forall_fin_two]
    fin_cases j <;> simp [hverts]

/-- `twoStatePolytope` is a valid polytope (`0 < 4` and `halfspaceSet = vertexHull`). -/
theorem twoStatePolytope_isValidPolytope : twoStatePolytope.IsValidPolytope := by
  rw [twoStatePolytope.isValidPolytope_iff]
  refine ⟨by omega, ?_⟩
  rw [twoStatePolytope.halfspaceSet_def, twoStatePolytope.vertexHull_def, twoStatePolytope_def]
  have h1 : (1 : Fin 4 → ℝ) = ![1, 1, 1, 1] := by ext r; fin_cases r <;> rfl
  change Matrix.matrixPolyhedron box2Normal 1 = _
  rw [h1]
  exact matrixPolyhedron_box2_eq_convexHull_corners _ rfl

/-- Exact disturbance support values $\bar{w}_r = 1 / 10$ on
`(twoStateSystem, twoStatePolytope)`. -/
theorem supportWBar_twoState (r : Fin 4) :
    supportWBar twoStateSystem twoStatePolytope r = 1 / 10 := by
  have hw_ne : twoStateSystem.disturbanceSet.Nonempty :=
    ⟨0, twoStateSystem_isWellPosedDomains.2.2.1⟩
  have hw_comp : IsCompact twoStateSystem.disturbanceSet :=
    twoStateSystem_isWellPosedDomains.2.2.2.1
  refine le_antisymm ?_ ?_
  · rw [← forall_mem_disturbanceSet_le_iff_supportWBar_le hw_ne hw_comp twoStatePolytope r]
    intro w hw
    rw [mem_twoStateSystem_disturbanceSet_iff] at hw
    rcases abs_le.mp hw.1 with ⟨h0l, h0u⟩
    rcases abs_le.mp hw.2 with ⟨h1l, h1u⟩
    fin_cases r <;> simp [twoStatePolytope_def, box2Normal_def, Matrix.mulVec, dotProduct] <;>
      linarith
  · let w_opt : Fin 2 → ℝ := if r.val % 2 = 0 then ![1 / 10, 1 / 10] else ![-(1 / 10), -(1 / 10)]
    have hw_opt : w_opt ∈ twoStateSystem.disturbanceSet := by
      rw [mem_twoStateSystem_disturbanceSet_iff]
      fin_cases r <;> simp only [w_opt] <;> norm_num
    have hle := le_supportWBar hw_comp twoStatePolytope hw_opt r
    have heval : (twoStatePolytope.H_x *ᵥ w_opt) r = 1 / 10 := by
      fin_cases r <;> simp [w_opt, twoStatePolytope_def, box2Normal_def, Matrix.mulVec, dotProduct]
    linarith

/-- Peak constraint support constant $\bar{\bar{f}} = 1 / 3$ for
`(twoStateSystem, twoStatePolytope, twoStateGain)`. -/
theorem maxSupportFBar_twoState :
    maxSupportFBar twoStateSystem twoStatePolytope twoStateGain = 1 / 3 := by
  have hX0 := twoStatePolytope_isValidPolytope
  have hle_all (i : Fin 8) :
      supportFBar twoStateSystem twoStatePolytope twoStateGain i ≤ 1 / 3 := by
    rw [← forall_mem_halfspaceSet_le_iff_supportFBar_le twoStateSystem hX0 twoStateGain i]
    intro x hx
    rw [mem_twoStatePolytope_halfspaceSet_iff] at hx
    rcases abs_le.mp hx.1 with ⟨h0l, h0u⟩
    rcases abs_le.mp hx.2 with ⟨h1l, h1u⟩
    fin_cases i <;>
      simp [twoStateSystem_def, twoStateGain_def, blockBoxConstraintF, blockBoxConstraintG,
        box2Normal_def, Matrix.mulVec, dotProduct, Matrix.add_apply] <;> linarith
  refine le_antisymm ?_ ?_
  · rw [maxSupportFBar_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    exact hle_all i
  · have hx_opt : (![1, 1] : Fin 2 → ℝ) ∈ twoStatePolytope.halfspaceSet :=
      mem_twoStatePolytope_halfspaceSet_iff.mpr (by norm_num)
    have hle0 := le_supportFBar twoStateSystem hX0 twoStateGain hx_opt 0
    have heval0 : ((twoStateSystem.F + twoStateSystem.G * twoStateGain) *ᵥ ![1, 1]) 0 = 1 / 3 := by
      simp [twoStateSystem_def, twoStateGain_def, blockBoxConstraintF, blockBoxConstraintG,
        box2Normal_def, Matrix.mulVec, dotProduct, Matrix.add_apply]
    have hf0 := supportFBar_le_maxSupportFBar twoStateSystem twoStatePolytope twoStateGain 0
    linarith

/-- Explicit coordinatewise closed-loop matrix entries for `twoStateSystem` under `twoStateGain`. -/
private lemma twoState_closedLoopMat_apply (θ : Fin 2 → ℝ) :
    twoStateSystem.closedLoopMat twoStateGain θ 0 0 = 1 / 4 + (1 / 10) * θ 0 ∧
    twoStateSystem.closedLoopMat twoStateGain θ 0 1 = 13 / 50 - (3 / 25) * θ 1 ∧
    twoStateSystem.closedLoopMat twoStateGain θ 1 0 = 2 / 25 ∧
    twoStateSystem.closedLoopMat twoStateGain θ 1 1 =
      17 / 50 + (1 / 5) * θ 0 - (21 / 100) * θ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [-mul_eq_mul_right_iff, UncertainLinearSystem.closedLoopMat_apply,
      UncertainLinearSystem.stateMat_apply, UncertainLinearSystem.inputMat_apply, Fin.sum_univ_two,
      twoStateSystem_def, twoStateGain_def] <;> ring

/-- Undisturbed $\lambda$-contractivity (`IsLambdaContractive`) for `twoStateSystem` with
`twoStateGain` and $\lambda_c = 24 / 25$. -/
theorem twoStateSystem_isLambdaContractive :
    IsLambdaContractive twoStateSystem twoStatePolytope twoStateGain twoStateLambda := by
  rw [isLambdaContractive_iff]
  refine ⟨by norm_num [twoStateLambda_def], by norm_num [twoStateLambda_def], fun θ hθ x hx ↦ ?_⟩
  rw [mem_twoStateSystem_paramSet_iff] at hθ
  rw [mem_twoStatePolytope_halfspaceSet_iff] at hx
  rcases abs_le.mp hθ.1 with ⟨ht0l, ht0u⟩
  rcases abs_le.mp hθ.2 with ⟨ht1l, ht1u⟩
  rcases abs_le.mp hx.1 with ⟨hx0l, hx0u⟩
  rcases abs_le.mp hx.2 with ⟨hx1l, hx1u⟩
  obtain ⟨h00, h01, h10, h11⟩ := twoState_closedLoopMat_apply θ
  have hy0 : |(twoStateSystem.closedLoopMat twoStateGain θ *ᵥ x) 0| ≤ twoStateLambda := by
    have hcalc : (twoStateSystem.closedLoopMat twoStateGain θ *ᵥ x) 0 =
        twoStateSystem.closedLoopMat twoStateGain θ 0 0 * x 0 +
          twoStateSystem.closedLoopMat twoStateGain θ 0 1 * x 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hcalc, h00, h01]
    have ha0 : |1 / 4 + (1 / 10) * θ 0| ≤ 7 / 20 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ha1 : |13 / 50 - (3 / 25) * θ 1| ≤ 19 / 50 := abs_le.mpr ⟨by linarith, by linarith⟩
    have htri := abs_add_le ((1 / 4 + (1 / 10) * θ 0) * x 0) ((13 / 50 - (3 / 25) * θ 1) * x 1)
    rw [abs_mul, abs_mul] at htri
    have hm0 := mul_le_mul ha0 hx.1 (abs_nonneg _) (by norm_num)
    have hm1 := mul_le_mul ha1 hx.2 (abs_nonneg _) (by norm_num)
    rw [twoStateLambda_def]; linarith
  have hy1 : |(twoStateSystem.closedLoopMat twoStateGain θ *ᵥ x) 1| ≤ twoStateLambda := by
    have hcalc : (twoStateSystem.closedLoopMat twoStateGain θ *ᵥ x) 1 =
        twoStateSystem.closedLoopMat twoStateGain θ 1 0 * x 0 +
          twoStateSystem.closedLoopMat twoStateGain θ 1 1 * x 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hcalc, h10, h11]
    have ha1 : |17 / 50 + (1 / 5) * θ 0 - (21 / 100) * θ 1| ≤ 3 / 4 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have htri := abs_add_le ((2 / 25 : ℝ) * x 0)
      ((17 / 50 + (1 / 5) * θ 0 - (21 / 100) * θ 1) * x 1)
    rw [abs_mul, abs_mul] at htri
    have hm0 : |(2 / 25 : ℝ)| * |x 0| ≤ (2 / 25 : ℝ) * 1 := by
      rw [show |(2 / 25 : ℝ)| = 2 / 25 by norm_num]; linarith [hx.1]
    have hm1 := mul_le_mul ha1 hx.2 (abs_nonneg _) (by norm_num)
    rw [twoStateLambda_def]; linarith
  have hrow : twoStatePolytope.H_x *ᵥ (twoStateSystem.closedLoopMat twoStateGain θ *ᵥ x) ≤
      fun _ ↦ twoStateLambda := by
    change box2Normal *ᵥ _ ≤ _
    rw [box2Normal_eq_hyperboxMat, hyperboxMat_mulVec_le_const_iff, Fin.forall_fin_two]
    exact ⟨hy0, hy1⟩
  have h1 : (twoStateLambda • (1 : Fin 4 → ℝ)) = fun _ ↦ twoStateLambda := by ext; simp
  rwa [h1]

/-- Full contractive tube-shape design condition (`IsContractiveTubeShape`) for
`(twoStateSystem, twoStatePolytope, twoStateGain, twoStateLambda)`. -/
theorem twoStateSystem_isContractiveTubeShape :
    IsContractiveTubeShape twoStateSystem twoStatePolytope twoStateGain twoStateLambda := by
  rw [isContractiveTubeShape_iff]
  refine ⟨twoStateSystem_isLambdaContractive, fun j ↦ ?_⟩
  rw [supportWBar_twoState j, maxSupportFBar_twoState, twoStateLambda_def]
  norm_num

/-- Robust Schur stabilization (`IsRobustlyStabilizing`) for `twoStateSystem` under
`twoStateGain`. -/
theorem twoStateSystem_isRobustlyStabilizing : twoStateSystem.IsRobustlyStabilizing twoStateGain :=
  twoStateSystem_isLambdaContractive.isRobustlyStabilizing twoStatePolytope_isValidPolytope

/-- Explicit inverse of `twoStateSystem.inputMat θ` on `twoStateSystem.paramSet`. -/
private noncomputable def twoStateInputInv (θ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (13 / 25 + (31 / 100) * θ 1)⁻¹ • !![3 / 5 + (7 / 20) * θ 1, -(2 / 5 + (1 / 5) * θ 1); -(1 / 5), 1]

private lemma twoState_inputMat_mulVec_inv {θ : Fin 2 → ℝ} (hθ : θ ∈ twoStateSystem.paramSet)
    (y : Fin 2 → ℝ) :
    twoStateSystem.inputMat θ *ᵥ (twoStateInputInv θ *ᵥ y) = y := by
  rw [mem_twoStateSystem_paramSet_iff] at hθ
  rcases abs_le.mp hθ.2 with ⟨ht1l, ht1u⟩
  have hdet : 13 / 25 + (31 / 100) * θ 1 ≠ 0 := by linarith
  have hb00 : twoStateSystem.inputMat θ 0 0 = 1 := by
    simp [Fin.sum_univ_two, twoStateSystem_def]
  have hb01 : twoStateSystem.inputMat θ 0 1 = 2 / 5 + (1 / 5) * θ 1 := by
    simp [Fin.sum_univ_two, twoStateSystem_def]; ring
  have hb10 : twoStateSystem.inputMat θ 1 0 = 1 / 5 := by
    simp [Fin.sum_univ_two, twoStateSystem_def]
  have hb11 : twoStateSystem.inputMat θ 1 1 = 3 / 5 + (7 / 20) * θ 1 := by
    simp [Fin.sum_univ_two, twoStateSystem_def]; ring
  have hinv0 : (13 / 25 + (31 / 100) * θ 1)⁻¹ * (13 / 25 + (31 / 100) * θ 1) = 1 :=
    inv_mul_cancel₀ hdet
  ext i; rcases i with ⟨k, hk⟩
  match k with
  | 0 =>
    rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb00, hb01, twoStateInputInv,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    calc _ = ((13 / 25 + (31 / 100) * θ 1)⁻¹ * (13 / 25 + (31 / 100) * θ 1)) * y 0 := by ring
      _ = y 0 := by rw [hinv0, one_mul]
  | 1 =>
    rw [show (⟨1, hk⟩ : Fin 2) = 1 from rfl]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb10, hb11, twoStateInputInv,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    calc _ = ((13 / 25 + (31 / 100) * θ 1)⁻¹ * (13 / 25 + (31 / 100) * θ 1)) * y 1 := by ring
      _ = y 1 := by rw [hinv0, one_mul]

/-- Full-rank setpoint solvability (`SatisfiesFullRankSetpoint`) for `twoStateSystem` at every
horizon `N`. -/
theorem twoStateSystem_satisfiesFullRankSetpoint :
    ∀ N : ℕ, twoStateSystem.SatisfiesFullRankSetpoint N := by
  intro N
  rw [twoStateSystem.satisfiesFullRankSetpoint_iff]
  refine ⟨le_rfl, fun θ hθ ↦ ⟨?_, ?_⟩⟩
  · refine (rank_eq_card_of_surjective _ fun b ↦ ?_).trans (by simp; omega)
    let X : Fin N → Fin 2 → ℝ := fun l i ↦ b (Sum.inr (l, i))
    let U : Fin N → Fin 2 → ℝ := fun l ↦ twoStateInputInv θ *ᵥ fun i ↦
      b (Sum.inl (l, i)) - (twoStateSystem.stateMat θ *ᵥ X l) i +
        if h : l.val + 1 < N then X ⟨l.val + 1, h⟩ i else 0
    refine ⟨Sum.elim (Matrix.stackVec X) (Matrix.stackVec U), ?_⟩
    change twoStateSystem.stackedSetpointMat N θ *ᵥ _ = b
    rw [twoStateSystem.stackedSetpointMat_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
      add_zero]
    ext idx
    rcases idx with ⟨l, i⟩ | ⟨l, i⟩
    · simp only [Sum.elim_inl, Pi.add_apply]
      change (twoStateSystem.stackedStateMat N θ *ᵥ Matrix.stackVec X) (l, i) +
        (twoStateSystem.stackedInputMat N θ *ᵥ Matrix.stackVec U) (l, i) = b (Sum.inl (l, i))
      rw [stackedStateMat_mulVec_stackVec, twoStateSystem.stackedInputMat_def,
        one_kronecker_mulVec_stackVec, twoState_inputMat_mulVec_inv hθ]
      ring
    · simp only [Sum.elim_inr]
      change (twoStateSystem.stackedOutputMat N *ᵥ Matrix.stackVec X) (l, i) = b (Sum.inr (l, i))
      rw [twoStateSystem.stackedOutputMat_def, one_kronecker_mulVec_stackVec]
      have hC : twoStateSystem.C = 1 := rfl
      rw [hC, Matrix.one_mulVec]
  · refine (rank_eq_card_of_surjective _ fun b ↦ ?_).trans (by simp)
    let x : Fin 2 → ℝ := fun i ↦ b (Sum.inr i)
    let u : Fin 2 → ℝ := twoStateInputInv θ *ᵥ
      (fun i ↦ b (Sum.inl i) - ((twoStateSystem.stateMat θ - 1) *ᵥ x) i)
    refine ⟨Sum.elim x u, ?_⟩
    change twoStateSystem.terminalSetpointMat θ *ᵥ Sum.elim x u = b
    rw [twoStateSystem.terminalSetpointMat_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
      add_zero]
    ext idx
    rcases idx with i | i
    · simp only [Sum.elim_inl, Pi.add_apply]
      change ((twoStateSystem.stateMat θ - 1) *ᵥ x) i + (twoStateSystem.inputMat θ *ᵥ u) i =
        b (Sum.inl i)
      dsimp only [u]
      rw [twoState_inputMat_mulVec_inv hθ]
      ring
    · simp only [Sum.elim_inr]
      change (twoStateSystem.C *ᵥ x) i = b (Sum.inr i)
      have hC : twoStateSystem.C = 1 := rfl
      rw [hC, Matrix.one_mulVec]

end TwoStateBenchmark

/-! ### 3. Six-state three-mass spring-damper system (Section V.B) -/

section SixStateBenchmark

/-- Nominal continuous-time state matrix $A_{c,0}$ for the three-mass spring-damper system,
parameterized by `physicalCoupling` for the `(x_3, v_3)` coupling terms in the fourth row. -/
noncomputable def sixStateContinuousA0 (physicalCoupling : Bool) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 1, 0, 0, 0, 0;
    -(16 / 5), -(23 / 10), 16 / 5, 23 / 10, 0, 0;
    0, 0, 0, 1, 0, 0;
    16 / 5, 23 / 10, -9, -(34 / 5), if physicalCoupling then 29 / 5 else 0,
      if physicalCoupling then 9 / 2 else 0;
    0, 0, 0, 0, 0, 1;
    0, 0, 29 / 5, 9 / 2, -(29 / 5), -(9 / 2)]

lemma sixStateContinuousA0_def (physicalCoupling : Bool) :
    sixStateContinuousA0 physicalCoupling =
      !![0, 1, 0, 0, 0, 0;
        -(16 / 5), -(23 / 10), 16 / 5, 23 / 10, 0, 0;
        0, 0, 0, 1, 0, 0;
        16 / 5, 23 / 10, -9, -(34 / 5), if physicalCoupling then 29 / 5 else 0,
          if physicalCoupling then 9 / 2 else 0;
        0, 0, 0, 0, 0, 1;
        0, 0, 29 / 5, 9 / 2, -(29 / 5), -(9 / 2)] := rfl

/-- Parametric continuous-time basis matrices $A_{c,i}$ (`i : Fin 5`) for `k_{12}, k_{23}, c_{12},
c_{23}, F_g`, parameterized by `physicalCoupling` for fourth-row `(x_3, v_3)` entries. -/
noncomputable def sixStateContinuousAParam (physicalCoupling : Bool) :
    Fin 5 → Matrix (Fin 6) (Fin 6) ℝ
  | ⟨0, _⟩ => !![0, 0, 0, 0, 0, 0;
      -(8 / 25), 0, 8 / 25, 0, 0, 0;
      0, 0, 0, 0, 0, 0;
      8 / 25, 0, -(8 / 25), 0, 0, 0;
      0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0]
  | ⟨1, _⟩ => !![0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0;
      0, 0, -(29 / 50), 0, if physicalCoupling then 29 / 50 else 0, 0;
      0, 0, 0, 0, 0, 0;
      0, 0, 29 / 50, 0, -(29 / 50), 0]
  | ⟨2, _⟩ => !![0, 0, 0, 0, 0, 0;
      0, -(23 / 200), 0, 23 / 200, 0, 0;
      0, 0, 0, 0, 0, 0;
      0, 23 / 200, 0, -(23 / 200), 0, 0;
      0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0]
  | ⟨3, _⟩ => !![0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0;
      0, 0, 0, -(9 / 40), 0, if physicalCoupling then 9 / 40 else 0;
      0, 0, 0, 0, 0, 0;
      0, 0, 0, 9 / 40, 0, -(9 / 40)]
  | ⟨4, _⟩ => 0

lemma sixStateContinuousAParam_def (physicalCoupling : Bool) (i : Fin 5) :
    sixStateContinuousAParam physicalCoupling i = match i with
      | ⟨0, _⟩ => !![0, 0, 0, 0, 0, 0; -(8 / 25), 0, 8 / 25, 0, 0, 0;
          0, 0, 0, 0, 0, 0; 8 / 25, 0, -(8 / 25), 0, 0, 0;
          0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0]
      | ⟨1, _⟩ => !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0;
          0, 0, 0, 0, 0, 0; 0, 0, -(29 / 50), 0, if physicalCoupling then 29 / 50 else 0, 0;
          0, 0, 0, 0, 0, 0; 0, 0, 29 / 50, 0, -(29 / 50), 0]
      | ⟨2, _⟩ => !![0, 0, 0, 0, 0, 0; 0, -(23 / 200), 0, 23 / 200, 0, 0;
          0, 0, 0, 0, 0, 0; 0, 23 / 200, 0, -(23 / 200), 0, 0;
          0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0]
      | ⟨3, _⟩ => !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0;
          0, 0, 0, 0, 0, 0; 0, 0, 0, -(9 / 40), 0, if physicalCoupling then 9 / 40 else 0;
          0, 0, 0, 0, 0, 0; 0, 0, 0, 9 / 40, 0, -(9 / 40)]
      | ⟨4, _⟩ => 0 := by fin_cases i <;> rfl

/-- Parameterized Euler-discretized ($t_s = 1 / 10$) six-state three-mass spring-damper system. -/
noncomputable def sixStateSystemWith (physicalCoupling : Bool) :
    UncertainLinearSystem 6 3 5 3 10 12 18 where
  A0 := 1 + (1 / 10 : ℝ) • sixStateContinuousA0 physicalCoupling
  A_param := fun i ↦ (1 / 10 : ℝ) • sixStateContinuousAParam physicalCoupling i
  B0 := (1 / 10 : ℝ) • !![0, 0, 0; 32 / 5, 0, 0; 0, 0, 0; 0, 32 / 5, 0; 0, 0, 0; 0, 0, 32 / 5]
  B_param := fun i ↦ if i = 4 then
      (1 / 10 : ℝ) • !![0, 0, 0; 56 / 125, 0, 0; 0, 0, 0; 0, 56 / 125, 0; 0, 0, 0; 0, 0, 56 / 125]
    else 0
  C := !![1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0]
  H_θ := hyperboxMat 5
  h_θ := fun _ ↦ 1
  H_w := hyperboxMat 6
  h_w := fun _ ↦ 1 / 20
  F := blockBoxConstraintF 6 3 (1 / 5)
  G := blockBoxConstraintG 6 3 (1 / 5)

lemma sixStateSystemWith_def (physicalCoupling : Bool) :
    sixStateSystemWith physicalCoupling =
      { A0 := 1 + (1 / 10 : ℝ) • sixStateContinuousA0 physicalCoupling
        A_param := fun i ↦ (1 / 10 : ℝ) • sixStateContinuousAParam physicalCoupling i
        B0 := (1 / 10 : ℝ) • !![0, 0, 0; 32 / 5, 0, 0; 0, 0, 0; 0, 32 / 5, 0; 0, 0, 0; 0, 0, 32 / 5]
        B_param := fun i ↦ if i = 4 then (1 / 10 : ℝ) •
            !![0, 0, 0; 56 / 125, 0, 0; 0, 0, 0; 0, 56 / 125, 0; 0, 0, 0; 0, 0, 56 / 125]
          else 0
        C := !![1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0]
        H_θ := hyperboxMat 5
        h_θ := fun _ ↦ 1
        H_w := hyperboxMat 6
        h_w := fun _ ↦ 1 / 20
        F := blockBoxConstraintF 6 3 (1 / 5)
        G := blockBoxConstraintG 6 3 (1 / 5) } := rfl

/-- Physically coupled Euler-discretized ($t_s = 1 / 10$) six-state three-mass spring-damper
benchmark system including `(k_{23}, c_{23})` coupling on the middle mass. -/
noncomputable def sixStateSystem : UncertainLinearSystem 6 3 5 3 10 12 18 :=
  sixStateSystemWith true

lemma sixStateSystem_def : sixStateSystem = sixStateSystemWith true := rfl

/-- Literal six-state three-mass spring-damper system with `(0, 0)` in the fourth row's `(x_3, v_3)`
entries. -/
noncomputable def literalSixStateSystem : UncertainLinearSystem 6 3 5 3 10 12 18 :=
  sixStateSystemWith false

lemma literalSixStateSystem_def : literalSixStateSystem = sixStateSystemWith false := rfl

/-- Output stage cost matrix $Q = 2 I_3$ for `sixStateSystem`. -/
def sixStateQ : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1

lemma sixStateQ_def : sixStateQ = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl

/-- Input stage cost matrix $R = I_3$ for `sixStateSystem`. -/
def sixStateR : Matrix (Fin 3) (Fin 3) ℝ := 1

lemma sixStateR_def : sixStateR = (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl

private lemma mem_sixStateSystemWith_paramSet_iff {b : Bool} {θ : Fin 5 → ℝ} :
    θ ∈ (sixStateSystemWith b).paramSet ↔ ∀ i : Fin 5, |θ i| ≤ 1 := by
  rw [(sixStateSystemWith b).mem_paramSet_iff, sixStateSystemWith_def]
  exact hyperboxMat_mulVec_le_const_iff θ

private lemma sixStateSystemWith_isWellPosedDomains (b : Bool) :
    (sixStateSystemWith b).IsWellPosedDomains := by
  rw [(sixStateSystemWith b).isWellPosedDomains_iff]
  have hθ_ne : (sixStateSystemWith b).paramSet.Nonempty :=
    ⟨0, mem_sixStateSystemWith_paramSet_iff.mpr fun _ ↦ by norm_num⟩
  have hθ_comp : IsCompact (sixStateSystemWith b).paramSet := by
    rw [(sixStateSystemWith b).paramSet_def, (sixStateSystemWith b).paramSetOf_def,
      sixStateSystemWith_def]
    exact isCompact_hyperbox 1 (by norm_num)
  have hw0 : (0 : Fin 6 → ℝ) ∈ (sixStateSystemWith b).disturbanceSet := by
    rw [(sixStateSystemWith b).mem_disturbanceSet_iff, sixStateSystemWith_def]
    intro r; simp [Matrix.mulVec_zero]
  have hw_comp : IsCompact (sixStateSystemWith b).disturbanceSet := by
    rw [(sixStateSystemWith b).disturbanceSet_def, sixStateSystemWith_def]
    exact isCompact_hyperbox (1 / 20) (by norm_num)
  have hZ_comp : IsCompact (sixStateSystemWith b).constraintSet :=
    isCompact_blockBoxConstraint (sixStateSystemWith b) (by norm_num) (by norm_num) rfl rfl
  exact ⟨hθ_ne, hθ_comp, hw0, hw_comp, hZ_comp⟩

/-- Standing domain well-posedness for `sixStateSystem`. -/
theorem sixStateSystem_isWellPosedDomains : sixStateSystem.IsWellPosedDomains :=
  sixStateSystemWith_isWellPosedDomains true

/-- Standing domain well-posedness for `literalSixStateSystem`. -/
theorem literalSixStateSystem_isWellPosedDomains : literalSixStateSystem.IsWellPosedDomains :=
  sixStateSystemWith_isWellPosedDomains false

private lemma sixStateSystemWith_pos_rows (b : Bool) (θ : Fin 5 → ℝ) (x : Fin 6 → ℝ) :
    ((sixStateSystemWith b).stateMat θ *ᵥ x) 0 = x 0 + (1 / 10 : ℝ) * x 1 ∧
    ((sixStateSystemWith b).stateMat θ *ᵥ x) 2 = x 2 + (1 / 10 : ℝ) * x 3 ∧
    ((sixStateSystemWith b).stateMat θ *ᵥ x) 4 = x 4 + (1 / 10 : ℝ) * x 5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [-mul_eq_mul_right_iff, UncertainLinearSystem.stateMat_apply, sixStateSystemWith_def,
      sixStateContinuousA0_def, sixStateContinuousAParam_def, Fin.sum_univ_five, Fin.sum_univ_six,
      Matrix.mulVec, dotProduct]

private lemma sixStateSystemWith_input_mulVec (b : Bool) (θ : Fin 5 → ℝ) (u : Fin 3 → ℝ) :
    ((sixStateSystemWith b).inputMat θ *ᵥ u) 0 = 0 ∧
    ((sixStateSystemWith b).inputMat θ *ᵥ u) 1 = (16 / 25 + (28 / 625) * θ 4) * u 0 ∧
    ((sixStateSystemWith b).inputMat θ *ᵥ u) 2 = 0 ∧
    ((sixStateSystemWith b).inputMat θ *ᵥ u) 3 = (16 / 25 + (28 / 625) * θ 4) * u 1 ∧
    ((sixStateSystemWith b).inputMat θ *ᵥ u) 4 = 0 ∧
    ((sixStateSystemWith b).inputMat θ *ᵥ u) 5 = (16 / 25 + (28 / 625) * θ 4) * u 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [UncertainLinearSystem.inputMat_apply, sixStateSystemWith_def, Fin.sum_univ_five,
      Fin.sum_univ_three, Matrix.mulVec, dotProduct]
  · simp [-mul_eq_mul_right_iff, UncertainLinearSystem.inputMat_apply, sixStateSystemWith_def,
      Fin.sum_univ_five, Fin.sum_univ_three, Matrix.mulVec, dotProduct]; ring
  · simp [UncertainLinearSystem.inputMat_apply, sixStateSystemWith_def, Fin.sum_univ_five,
      Fin.sum_univ_three, Matrix.mulVec, dotProduct]
  · simp [-mul_eq_mul_right_iff, UncertainLinearSystem.inputMat_apply, sixStateSystemWith_def,
      Fin.sum_univ_five, Fin.sum_univ_three, Matrix.mulVec, dotProduct]; ring
  · simp [UncertainLinearSystem.inputMat_apply, sixStateSystemWith_def, Fin.sum_univ_five,
      Fin.sum_univ_three, Matrix.mulVec, dotProduct]
  · simp [-mul_eq_mul_right_iff, UncertainLinearSystem.inputMat_apply, sixStateSystemWith_def,
      Fin.sum_univ_five, Fin.sum_univ_three, Matrix.mulVec, dotProduct]; ring

private lemma sixStateSystemWith_C_mulVec (b : Bool) (x : Fin 6 → ℝ) :
    ((sixStateSystemWith b).C *ᵥ x) 0 = x 0 ∧
    ((sixStateSystemWith b).C *ᵥ x) 1 = x 2 ∧
    ((sixStateSystemWith b).C *ᵥ x) 2 = x 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [sixStateSystemWith_def, Fin.sum_univ_six, Matrix.mulVec, dotProduct]

private lemma sixStateSystemWith_satisfiesFullRankSetpoint (b : Bool) (N : ℕ) :
    (sixStateSystemWith b).SatisfiesFullRankSetpoint N := by
  rw [(sixStateSystemWith b).satisfiesFullRankSetpoint_iff]
  refine ⟨by omega, fun θ hθ ↦ ⟨?_, ?_⟩⟩
  · have hθ4 := abs_le.mp (mem_sixStateSystemWith_paramSet_iff.mp hθ 4)
    have hfg : (16 / 25 : ℝ) + (28 / 625) * θ 4 ≠ 0 := by linarith
    refine (rank_eq_card_of_surjective _ fun rhs ↦ ?_).trans (by simp; omega)
    let nextPos (l : Fin N) (j : Fin 3) : ℝ :=
      if h : l.val + 1 < N then rhs (Sum.inr (⟨l.val + 1, h⟩, j)) else 0
    let X : Fin N → Fin 6 → ℝ := fun l ↦
      ![rhs (Sum.inr (l, 0)),
        10 * (rhs (Sum.inl (l, 0)) + nextPos l 0 - rhs (Sum.inr (l, 0))),
        rhs (Sum.inr (l, 1)),
        10 * (rhs (Sum.inl (l, 2)) + nextPos l 1 - rhs (Sum.inr (l, 1))),
        rhs (Sum.inr (l, 2)),
        10 * (rhs (Sum.inl (l, 4)) + nextPos l 2 - rhs (Sum.inr (l, 2)))]
    let nextX (l : Fin N) (i : Fin 6) : ℝ :=
      if h : l.val + 1 < N then X ⟨l.val + 1, h⟩ i else 0
    let fg : ℝ := 16 / 25 + (28 / 625) * θ 4
    let U : Fin N → Fin 3 → ℝ := fun l ↦
      ![fg⁻¹ * (rhs (Sum.inl (l, 1)) - ((sixStateSystemWith b).stateMat θ *ᵥ X l) 1 + nextX l 1),
        fg⁻¹ * (rhs (Sum.inl (l, 3)) - ((sixStateSystemWith b).stateMat θ *ᵥ X l) 3 + nextX l 3),
        fg⁻¹ * (rhs (Sum.inl (l, 5)) - ((sixStateSystemWith b).stateMat θ *ᵥ X l) 5 + nextX l 5)]
    refine ⟨Sum.elim (Matrix.stackVec X) (Matrix.stackVec U), ?_⟩
    change (sixStateSystemWith b).stackedSetpointMat N θ *ᵥ _ = rhs
    rw [(sixStateSystemWith b).stackedSetpointMat_def, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, add_zero]
    ext idx
    rcases idx with ⟨l, i⟩ | ⟨l, j⟩
    · simp only [Sum.elim_inl, Pi.add_apply]
      change ((sixStateSystemWith b).stackedStateMat N θ *ᵥ Matrix.stackVec X) (l, i) +
        ((sixStateSystemWith b).stackedInputMat N θ *ᵥ Matrix.stackVec U) (l, i) =
          rhs (Sum.inl (l, i))
      rw [stackedStateMat_mulVec_stackVec, (sixStateSystemWith b).stackedInputMat_def,
        one_kronecker_mulVec_stackVec]
      obtain ⟨hp0, hp2, hp4⟩ := sixStateSystemWith_pos_rows b θ (X l)
      obtain ⟨hi0, hi1, hi2, hi3, hi4, hi5⟩ := sixStateSystemWith_input_mulVec b θ (U l)
      have hnp0 : (if h : l.val + 1 < N then X ⟨l.val + 1, h⟩ 0 else 0) = nextPos l 0 := by
        dsimp only [nextPos]; split_ifs <;> simp [X]
      have hnp2 : (if h : l.val + 1 < N then X ⟨l.val + 1, h⟩ 2 else 0) = nextPos l 1 := by
        dsimp only [nextPos]; split_ifs <;> simp [X]
      have hnp4 : (if h : l.val + 1 < N then X ⟨l.val + 1, h⟩ 4 else 0) = nextPos l 2 := by
        dsimp only [nextPos]; split_ifs <;> simp [X]
      rcases i with ⟨k, hk⟩
      match k with
      | 0 =>
        change ((sixStateSystemWith b).stateMat θ *ᵥ X l) 0 -
          (if h : l.val + 1 < N then X ⟨l.val + 1, h⟩ 0 else 0) +
          ((sixStateSystemWith b).inputMat θ *ᵥ U l) 0 = rhs (Sum.inl (l, 0))
        rw [hp0, hi0, hnp0]; dsimp [X]; ring
      | 1 =>
        change ((sixStateSystemWith b).stateMat θ *ᵥ X l) 1 -
          (if h : l.val + 1 < N then X ⟨l.val + 1, h⟩ 1 else 0) +
          ((sixStateSystemWith b).inputMat θ *ᵥ U l) 1 = rhs (Sum.inl (l, 1))
        rw [hi1]; dsimp only [U, fg, Matrix.cons_val_zero]; rw [mul_inv_cancel_left₀ hfg]
        dsimp [nextX]; ring
      | 2 =>
        change ((sixStateSystemWith b).stateMat θ *ᵥ X l) 2 -
          (if h : l.val + 1 < N then X ⟨l.val + 1, h⟩ 2 else 0) +
          ((sixStateSystemWith b).inputMat θ *ᵥ U l) 2 = rhs (Sum.inl (l, 2))
        rw [hp2, hi2, hnp2]; dsimp [X]; ring
      | 3 =>
        change ((sixStateSystemWith b).stateMat θ *ᵥ X l) 3 -
          (if h : l.val + 1 < N then X ⟨l.val + 1, h⟩ 3 else 0) +
          ((sixStateSystemWith b).inputMat θ *ᵥ U l) 3 = rhs (Sum.inl (l, 3))
        rw [hi3]; dsimp only [U, fg, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [mul_inv_cancel_left₀ hfg]; dsimp [nextX]; ring
      | 4 =>
        change ((sixStateSystemWith b).stateMat θ *ᵥ X l) 4 -
          (if h : l.val + 1 < N then X ⟨l.val + 1, h⟩ 4 else 0) +
          ((sixStateSystemWith b).inputMat θ *ᵥ U l) 4 = rhs (Sum.inl (l, 4))
        rw [hp4, hi4, hnp4]; dsimp [X]; ring
      | 5 =>
        have hU2 : fg * U l 2 =
            rhs (Sum.inl (l, 5)) - ((sixStateSystemWith b).stateMat θ *ᵥ X l) 5 + nextX l 5 :=
          mul_inv_cancel_left₀ hfg _
        change ((sixStateSystemWith b).stateMat θ *ᵥ X l) 5 - nextX l 5 +
          ((sixStateSystemWith b).inputMat θ *ᵥ U l) 5 = rhs (Sum.inl (l, 5))
        rw [hi5]
        change ((sixStateSystemWith b).stateMat θ *ᵥ X l) 5 - nextX l 5 + fg * U l 2 =
          rhs (Sum.inl (l, 5))
        rw [hU2]; ring
    · simp only [Sum.elim_inr]
      change ((sixStateSystemWith b).stackedOutputMat N *ᵥ Matrix.stackVec X) (l, j) =
        rhs (Sum.inr (l, j))
      rw [(sixStateSystemWith b).stackedOutputMat_def, one_kronecker_mulVec_stackVec]
      obtain ⟨hC0, hC1, hC2⟩ := sixStateSystemWith_C_mulVec b (X l)
      rcases j with ⟨k, hk⟩
      match k with
      | 0 => change ((sixStateSystemWith b).C *ᵥ X l) 0 = rhs (Sum.inr (l, 0)); rw [hC0]; rfl
      | 1 => change ((sixStateSystemWith b).C *ᵥ X l) 1 = rhs (Sum.inr (l, 1)); rw [hC1]; rfl
      | 2 => change ((sixStateSystemWith b).C *ᵥ X l) 2 = rhs (Sum.inr (l, 2)); rw [hC2]; rfl
  · have hθ4 := abs_le.mp (mem_sixStateSystemWith_paramSet_iff.mp hθ 4)
    have hfg : (16 / 25 : ℝ) + (28 / 625) * θ 4 ≠ 0 := by linarith
    refine (rank_eq_card_of_surjective _ fun rhs ↦ ?_).trans (by simp)
    let x : Fin 6 → ℝ :=
      ![rhs (Sum.inr 0), 10 * rhs (Sum.inl 0),
        rhs (Sum.inr 1), 10 * rhs (Sum.inl 2),
        rhs (Sum.inr 2), 10 * rhs (Sum.inl 4)]
    let fg : ℝ := 16 / 25 + (28 / 625) * θ 4
    let u : Fin 3 → ℝ :=
      ![fg⁻¹ * (rhs (Sum.inl 1) - (((sixStateSystemWith b).stateMat θ - 1) *ᵥ x) 1),
        fg⁻¹ * (rhs (Sum.inl 3) - (((sixStateSystemWith b).stateMat θ - 1) *ᵥ x) 3),
        fg⁻¹ * (rhs (Sum.inl 5) - (((sixStateSystemWith b).stateMat θ - 1) *ᵥ x) 5)]
    refine ⟨Sum.elim x u, ?_⟩
    change (sixStateSystemWith b).terminalSetpointMat θ *ᵥ Sum.elim x u = rhs
    rw [(sixStateSystemWith b).terminalSetpointMat_def, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, add_zero]
    ext idx
    rcases idx with i | j
    · simp only [Sum.elim_inl, Pi.add_apply]
      obtain ⟨hp0, hp2, hp4⟩ := sixStateSystemWith_pos_rows b θ x
      obtain ⟨hi0, hi1, hi2, hi3, hi4, hi5⟩ := sixStateSystemWith_input_mulVec b θ u
      rcases i with ⟨k, hk⟩
      match k with
      | 0 =>
        change (((sixStateSystemWith b).stateMat θ - 1) *ᵥ x) 0 +
          ((sixStateSystemWith b).inputMat θ *ᵥ u) 0 = rhs (Sum.inl 0)
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hp0, hi0]; dsimp [x]; ring
      | 1 =>
        change (((sixStateSystemWith b).stateMat θ - 1) *ᵥ x) 1 +
          ((sixStateSystemWith b).inputMat θ *ᵥ u) 1 = rhs (Sum.inl 1)
        rw [hi1]; dsimp only [u, fg, Matrix.cons_val_zero]; rw [mul_inv_cancel_left₀ hfg]; ring
      | 2 =>
        change (((sixStateSystemWith b).stateMat θ - 1) *ᵥ x) 2 +
          ((sixStateSystemWith b).inputMat θ *ᵥ u) 2 = rhs (Sum.inl 2)
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hp2, hi2]; dsimp [x]; ring
      | 3 =>
        change (((sixStateSystemWith b).stateMat θ - 1) *ᵥ x) 3 +
          ((sixStateSystemWith b).inputMat θ *ᵥ u) 3 = rhs (Sum.inl 3)
        rw [hi3]; dsimp only [u, fg, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [mul_inv_cancel_left₀ hfg]; ring
      | 4 =>
        change (((sixStateSystemWith b).stateMat θ - 1) *ᵥ x) 4 +
          ((sixStateSystemWith b).inputMat θ *ᵥ u) 4 = rhs (Sum.inl 4)
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hp4, hi4]; dsimp [x]; ring
      | 5 =>
        have hu2 : fg * u 2 = rhs (Sum.inl 5) - (((sixStateSystemWith b).stateMat θ - 1) *ᵥ x) 5 :=
          mul_inv_cancel_left₀ hfg _
        change (((sixStateSystemWith b).stateMat θ - 1) *ᵥ x) 5 +
          ((sixStateSystemWith b).inputMat θ *ᵥ u) 5 = rhs (Sum.inl 5)
        rw [hi5]
        change (((sixStateSystemWith b).stateMat θ - 1) *ᵥ x) 5 + fg * u 2 = rhs (Sum.inl 5)
        rw [hu2]; ring
    · simp only [Sum.elim_inr]
      obtain ⟨hC0, hC1, hC2⟩ := sixStateSystemWith_C_mulVec b x
      rcases j with ⟨k, hk⟩
      match k with
      | 0 => change ((sixStateSystemWith b).C *ᵥ x) 0 = rhs (Sum.inr 0); rw [hC0]; rfl
      | 1 => change ((sixStateSystemWith b).C *ᵥ x) 1 = rhs (Sum.inr 1); rw [hC1]; rfl
      | 2 => change ((sixStateSystemWith b).C *ᵥ x) 2 = rhs (Sum.inr 2); rw [hC2]; rfl

/-- Full-rank setpoint solvability (`SatisfiesFullRankSetpoint`) for `sixStateSystem` at every
horizon `N`. -/
theorem sixStateSystem_satisfiesFullRankSetpoint :
    ∀ N : ℕ, sixStateSystem.SatisfiesFullRankSetpoint N :=
  sixStateSystemWith_satisfiesFullRankSetpoint true

/-- Full-rank setpoint solvability (`SatisfiesFullRankSetpoint`) for `literalSixStateSystem` at
every horizon `N`. -/
theorem literalSixStateSystem_satisfiesFullRankSetpoint :
    ∀ N : ℕ, literalSixStateSystem.SatisfiesFullRankSetpoint N :=
  sixStateSystemWith_satisfiesFullRankSetpoint false

/-- Rigid-translation equilibrium property of the physically coupled `sixStateSystem`: every uniform
shift `(1, 0, 1, 0, 1, 0)` is a fixed point of `sixStateSystem.stateMat θ` for all `θ`. -/
theorem sixStateSystem_stateMat_rigidTranslation (θ : Fin 5 → ℝ) :
    sixStateSystem.stateMat θ *ᵥ ![1, 0, 1, 0, 1, 0] = ![1, 0, 1, 0, 1, 0] := by
  ext i
  fin_cases i <;>
    simp [sixStateSystem_def, UncertainLinearSystem.stateMat_apply, sixStateSystemWith_def,
      sixStateContinuousA0_def, sixStateContinuousAParam_def, Fin.sum_univ_five, Fin.sum_univ_six,
      Matrix.mulVec, dotProduct] <;> ring

/-- Non-equilibrium of uniform rigid shifts under `literalSixStateSystem`: omitting `(k_{23},
c_{23})` in the fourth row breaks rigid-translation invariance even at nominal `θ = 0`. -/
theorem literalSixStateSystem_stateMat_zero_rigidTranslation_ne :
    literalSixStateSystem.stateMat 0 *ᵥ ![1, 0, 1, 0, 1, 0] ≠ ![1, 0, 1, 0, 1, 0] := by
  intro h
  have h3 := congrFun h 3
  simp [literalSixStateSystem_def, sixStateSystemWith_def, sixStateContinuousA0_def,
    Fin.sum_univ_six, Matrix.mulVec, dotProduct] at h3
  norm_num at h3

end SixStateBenchmark

/-! ### 4. Source-errata counterexamples on `twoStateSystem` (Sections II–III) -/

section TwoStateSourceErrata

/-- On `twoStateSystem`, along a valid disturbance-free trajectory in `twoStateSystem.constraintSet`
generated by `θ_star = 0`, `0 ∈ nonFalsifiedSet` holds while `0 ∉ literalNonFalsifiedSet`. -/
theorem twoState_erratum_literalNonFalsifiedSet :
    ∃ (θ_star : Fin 2 → ℝ) (x_hist : ℕ → Fin 2 → ℝ) (u_hist : ℕ → Fin 2 → ℝ)
      (w_hist : ℕ → Fin 2 → ℝ),
      θ_star ∈ twoStateSystem.paramSet ∧
      (∀ i, w_hist i ∈ twoStateSystem.disturbanceSet) ∧
      (∀ i, x_hist (i + 1) = twoStateSystem.step θ_star (x_hist i) (u_hist i) (w_hist i)) ∧
      (∀ i, (x_hist i, u_hist i) ∈ twoStateSystem.constraintSet) ∧
      θ_star ∈ twoStateSystem.nonFalsifiedSet x_hist u_hist 2 2 ∧
      θ_star ∉ twoStateSystem.literalNonFalsifiedSet x_hist u_hist 2 2 := by
  let x_hist : ℕ → Fin 2 → ℝ :=
    Nat.rec 0 fun i x_i ↦
      twoStateSystem.step 0 x_i (if i = 0 then ![1, 0] else twoStateGain *ᵥ x_i) 0
  let u_hist : ℕ → Fin 2 → ℝ := fun i ↦ if i = 0 then ![1, 0] else twoStateGain *ᵥ x_hist i
  have htraj : ∀ i : ℕ, x_hist (i + 1) = twoStateSystem.step 0 (x_hist i) (u_hist i) 0 :=
    fun i ↦ rfl
  have hx1 : x_hist 1 = ![1, 1 / 5] := by
    ext r; fin_cases r <;> simp [x_hist, twoStateSystem_def, Matrix.mulVec, dotProduct]
  have hxbnd : ∀ i : ℕ, |x_hist i 0| ≤ 1 ∧ |x_hist i 1| ≤ 1 := by
    intro i
    induction i with
    | zero => simp [x_hist]
    | succ i ih =>
      by_cases hi : i = 0
      · subst hi; rw [show (0 + 1 : ℕ) = 1 from rfl, hx1]; norm_num
      · have hstep : x_hist (i + 1) = twoStateSystem.closedLoopMat twoStateGain 0 *ᵥ x_hist i := by
          rw [htraj, twoStateSystem.step_def, twoStateSystem.closedLoopMat_mulVec]
          simp [u_hist, hi]
        have hx_half : x_hist i ∈ twoStatePolytope.halfspaceSet :=
          mem_twoStatePolytope_halfspaceSet_iff.mpr ih
        have hcontr := twoStateSystem_isLambdaContractive.2.2 0
          (mem_twoStateSystem_paramSet_iff.mpr (by norm_num)) (x_hist i) hx_half
        have hbox : (twoStateSystem.closedLoopMat twoStateGain 0 *ᵥ x_hist i) ∈
            twoStatePolytope.halfspaceSet := fun r ↦ by
          have hr := hcontr r
          simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at hr ⊢
          linarith [show twoStateLambda ≤ 1 by norm_num [twoStateLambda_def]]
        rw [hstep]
        exact mem_twoStatePolytope_halfspaceSet_iff.mp hbox
  have hZ : ∀ i : ℕ, (x_hist i, u_hist i) ∈ twoStateSystem.constraintSet := by
    intro i
    rw [mem_twoStateSystem_constraintSet_iff]
    refine ⟨(hxbnd i).1.trans (by norm_num), (hxbnd i).2.trans (by norm_num), ?_, ?_⟩ <;>
      by_cases hi : i = 0
    · simp [u_hist, hi]
    · simp only [u_hist, hi, ite_false, twoStateGain_def, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul]
      have h35 : |-(3 / 5 : ℝ)| = 3 / 5 := by norm_num
      rw [h35]; linarith [(hxbnd i).1]
    · simp [u_hist, hi]
    · simp only [u_hist, hi, ite_false, twoStateGain_def, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul]
      have h35 : |-(3 / 5 : ℝ)| = 3 / 5 := by norm_num
      rw [h35]; linarith [(hxbnd i).2]
  have hw0 : ∀ i : ℕ, (0 : Fin 2 → ℝ) ∈ twoStateSystem.disturbanceSet := fun _ ↦
    twoStateSystem_isWellPosedDomains.2.2.1
  have hmem_nf : (0 : Fin 2 → ℝ) ∈ twoStateSystem.nonFalsifiedSet x_hist u_hist 2 2 :=
    twoStateSystem.mem_nonFalsifiedSet_of_trajectory (fun i _ ↦ htraj i) (fun i _ ↦ hw0 i)
  have hnot_lit : (0 : Fin 2 → ℝ) ∉ twoStateSystem.literalNonFalsifiedSet x_hist u_hist 2 2 := by
    rw [twoStateSystem.mem_literalNonFalsifiedSet_iff]
    intro hlit
    have h0 := hlit 0 (by simp) 0
    have hx2 : x_hist 2 = ![151 / 500, 37 / 250] := by
      have h1 : (1 : ℕ) ≠ 0 := by omega
      ext r; fin_cases r <;>
        simp [htraj 1, hx1, u_hist, h1, twoStateSystem_def, twoStateGain_def, Matrix.mulVec,
          dotProduct] <;> norm_num
    have h2 : (2 : ℕ) ≠ 0 := by omega
    simp only [Matrix.mulVec_zero, Pi.zero_apply, Pi.add_apply] at h0
    rw [twoStateSystem.literalNominalResidual_def, show (0 + 1 : ℕ) = 1 from rfl, hx1, hx2] at h0
    simp [u_hist, h2, hx2, twoStateSystem_def, twoStateGain_def, box2Normal_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0
  exact ⟨0, x_hist, u_hist, 0, mem_twoStateSystem_paramSet_iff.mpr (by norm_num), hw0, htraj, hZ,
    hmem_nf, hnot_lit⟩

private lemma twoState_stateMat_mulVec_entry (θ x : Fin 2 → ℝ) :
    (twoStateSystem.stateMat θ *ᵥ x) 0 = (17 / 20 + (1 / 10) * θ 0) * x 0 + (1 / 2) * x 1 ∧
    (twoStateSystem.stateMat θ *ᵥ x) 1 = (1 / 5) * x 0 + (7 / 10 + (1 / 5) * θ 0) * x 1 := by
  refine ⟨?_, ?_⟩ <;>
    simp [-mul_eq_mul_right_iff, UncertainLinearSystem.stateMat_apply, Fin.sum_univ_two,
      twoStateSystem_def, Matrix.mulVec, dotProduct] <;> ring

private lemma twoState_inputMat_mulVec_entry (θ u : Fin 2 → ℝ) :
    (twoStateSystem.inputMat θ *ᵥ u) 0 = u 0 + (2 / 5 + (1 / 5) * θ 1) * u 1 ∧
    (twoStateSystem.inputMat θ *ᵥ u) 1 = (1 / 5) * u 0 + (3 / 5 + (7 / 20) * θ 1) * u 1 := by
  refine ⟨?_, ?_⟩ <;>
    simp [-mul_eq_mul_right_iff, UncertainLinearSystem.inputMat_apply, Fin.sum_univ_two,
      twoStateSystem_def, Matrix.mulVec, dotProduct] <;> ring

/-- On `twoStateSystem`, for the nonzero reference `r_term = ![1, 0]` and equilibrium center
`x_tilde = ![1, 0], u_tilde = ![17 / 52, -(23 / 52)], α_tilde = 3 / 2`,
`SatisfiesOfflineTerminalConstraints` (and genuine `IsRobustlyInvariant`) holds while
`SatisfiesLiteralOfflineTerminalIneq` fails. -/
theorem twoState_erratum_literalOfflineTerminalIneq :
    twoStateSystem.paramSet =
      convexHull ℝ (Set.range (![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]] : Fin 4 → Fin 2 → ℝ)) ∧
    SatisfiesOfflineTerminalConstraints twoStateSystem twoStatePolytope twoStateGain
      ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]] ![1, 0] 0 ![1, 0] ![1, 0]
      ![17 / 52, -(23 / 52)] ![17 / 52, -(23 / 52)] (3 / 2) ∧
    twoStateSystem.IsRobustlyInvariant
        (affineControlLaw twoStateGain ![1, 0] ![17 / 52, -(23 / 52)])
      (twoStatePolytope.homotheticSet ![1, 0] (3 / 2)) ∧
    ¬ SatisfiesLiteralOfflineTerminalIneq twoStateSystem twoStatePolytope twoStateGain
        ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]] ![1, 0] ![17 / 52, -(23 / 52)] (3 / 2) := by
  let θ_verts : Fin 4 → Fin 2 → ℝ := ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]]
  let x_tilde : Fin 2 → ℝ := ![1, 0]
  let u_tilde : Fin 2 → ℝ := ![17 / 52, -(23 / 52)]
  have hΘ : twoStateSystem.paramSet = convexHull ℝ (Set.range θ_verts) := by
    rw [twoStateSystem.paramSet_def, twoStateSystem.paramSetOf_def, twoStateSystem_def]
    exact matrixPolyhedron_box2_eq_convexHull_corners θ_verts rfl
  have hterm : twoStateSystem.IsTerminalSetpoint 0 x_tilde u_tilde ![1, 0] := by
    rw [twoStateSystem.isTerminalSetpoint_iff]
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [twoStateSystem_def, x_tilde, u_tilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hc_vert : ∀ j : Fin 4,
      twoStateSystem.F *ᵥ (x_tilde + (3 / 2 : ℝ) • twoStatePolytope.vertices j) +
        twoStateSystem.G *ᵥ
          (u_tilde + (3 / 2 : ℝ) • (twoStateGain *ᵥ twoStatePolytope.vertices j)) ≤ 1 := by
    intro j
    rw [show twoStateSystem.F = blockBoxConstraintF 2 2 (1 / 3) from rfl,
      show twoStateSystem.G = blockBoxConstraintG 2 2 (1 / 2) from rfl,
      blockBoxConstraint_le_one_iff (by norm_num) (by norm_num), Fin.forall_fin_two,
      Fin.forall_fin_two]
    fin_cases j <;>
      simp [x_tilde, u_tilde, twoStatePolytope_def, twoStateGain_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;> norm_num
  have hinv_vert : ∀ i : Fin 4, ∀ j : Fin 4,
      twoStatePolytope.H_x *ᵥ
        (twoStateSystem.stateMat (θ_verts i) *ᵥ
            (x_tilde + (3 / 2 : ℝ) • twoStatePolytope.vertices j) +
          twoStateSystem.inputMat (θ_verts i) *ᵥ
            (u_tilde + (3 / 2 : ℝ) • (twoStateGain *ᵥ twoStatePolytope.vertices j)) - x_tilde) +
        supportWBar twoStateSystem twoStatePolytope ≤ (3 / 2 : ℝ) • 1 := by
    intro i j r
    let x_j := x_tilde + (3 / 2 : ℝ) • twoStatePolytope.vertices j
    let u_j := u_tilde + (3 / 2 : ℝ) • (twoStateGain *ᵥ twoStatePolytope.vertices j)
    obtain ⟨hs0, hs1⟩ := twoState_stateMat_mulVec_entry (θ_verts i) x_j
    obtain ⟨hi0, hi1⟩ := twoState_inputMat_mulVec_entry (θ_verts i) u_j
    have hH : ∀ v : Fin 2 → ℝ,
        (twoStatePolytope.H_x *ᵥ v) r = ![v 0, -v 0, v 1, -v 1] r := fun v ↦ by
      fin_cases r <;>
        simp [twoStatePolytope_def, box2Normal_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
      supportWBar_twoState r]
    change (twoStatePolytope.H_x *ᵥ
      (twoStateSystem.stateMat (θ_verts i) *ᵥ x_j + twoStateSystem.inputMat (θ_verts i) *ᵥ u_j -
        x_tilde)) r + 1 / 10 ≤ 3 / 2
    rw [hH]
    simp only [Pi.sub_apply, Pi.add_apply, hs0, hs1, hi0, hi1]
    have hKx : ∀ idx : Fin 2, (twoStateGain *ᵥ twoStatePolytope.vertices j) idx =
        -(3 / 5 : ℝ) * twoStatePolytope.vertices j idx := fun idx ↦ by
      fin_cases idx <;>
        simp [twoStateGain_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [x_j, u_j, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hKx]
    fin_cases i <;> fin_cases j <;> fin_cases r <;>
      simp [θ_verts, x_tilde, u_tilde, twoStatePolytope_def] <;> norm_num
  have hoff : SatisfiesOfflineTerminalConstraints twoStateSystem twoStatePolytope twoStateGain
      θ_verts ![1, 0] 0 x_tilde x_tilde u_tilde u_tilde (3 / 2) := by
    rw [satisfiesOfflineTerminalConstraints_iff]
    exact ⟨by norm_num, hterm, hc_vert, hinv_vert⟩
  have hrob := isRobustlyInvariant_of_satisfiesOfflineTerminalConstraints
    twoStatePolytope_isValidPolytope twoStateSystem_isWellPosedDomains.2.2.2.1 twoStateGain
    θ_verts hΘ hoff
  have hnot_lit : ¬ SatisfiesLiteralOfflineTerminalIneq twoStateSystem twoStatePolytope twoStateGain
      θ_verts x_tilde u_tilde (3 / 2) := by
    rw [satisfiesLiteralOfflineTerminalIneq_iff]
    intro hlit
    have h000 := hlit 0 0 0
    let x_0 := x_tilde + (3 / 2 : ℝ) • twoStatePolytope.vertices 0
    let u_0 := u_tilde + (3 / 2 : ℝ) • (twoStateGain *ᵥ twoStatePolytope.vertices 0)
    obtain ⟨hs0, hs1⟩ := twoState_stateMat_mulVec_entry (θ_verts 0) x_0
    obtain ⟨hi0, hi1⟩ := twoState_inputMat_mulVec_entry (θ_verts 0) u_0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
      supportWBar_twoState 0] at h000
    change (twoStatePolytope.H_x *ᵥ
      (twoStateSystem.stateMat (θ_verts 0) *ᵥ x_0 + twoStateSystem.inputMat (θ_verts 0) *ᵥ u_0)) 0 +
      1 / 10 ≤ 3 / 2 at h000
    have hH0 : ∀ v : Fin 2 → ℝ, (twoStatePolytope.H_x *ᵥ v) 0 = v 0 := fun v ↦ by
      simp [twoStatePolytope_def, box2Normal_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hH0] at h000; simp only [Pi.add_apply, hs0, hi0] at h000
    have hKx00 : (twoStateGain *ᵥ twoStatePolytope.vertices 0) 0 = -(3 / 5 : ℝ) := by
      simp [twoStateGain_def, twoStatePolytope_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hKx01 : (twoStateGain *ᵥ twoStatePolytope.vertices 0) 1 = -(3 / 5 : ℝ) := by
      simp [twoStateGain_def, twoStatePolytope_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    dsimp only [x_0, u_0] at h000; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h000
    rw [hKx00, hKx01] at h000
    simp only [θ_verts, x_tilde, u_tilde, twoStatePolytope_def] at h000; norm_num at h000
  exact ⟨hΘ, hoff, hrob, hnot_lit⟩

/-- At the origin terminal witness `x_tilde = 0, u_tilde = 0, α_tilde = 3` on `twoStateSystem`,
`SatisfiesOnlineTerminalLP` is feasible, whereas `SatisfiesLiteralOnlineTerminalLP` with
`(z_N, α_N) = (0, 0)` is infeasible. -/
theorem twoState_erratum_literalOnlineTerminalLP :
    (∃ Λ_tilde : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ,
      SatisfiesOnlineTerminalLP twoStateSystem twoStatePolytope twoStateGain
        twoStateSystem.h_θ 0 0 3 Λ_tilde) ∧
    ¬ ∃ Λ_tilde : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ,
      SatisfiesLiteralOnlineTerminalLP twoStateSystem twoStatePolytope twoStateGain
        twoStateSystem.h_θ 0 0 0 0 3 Λ_tilde := by
  constructor
  · have hθ0 : (0 : Fin 2 → ℝ) ∈ twoStateSystem.paramSetOf twoStateSystem.h_θ :=
      mem_twoStateSystem_paramSet_iff.mpr (by norm_num)
    have hex := exists_onlineTerminalLP_of_isContractiveTubeShape (n := 2) (by omega)
      twoStatePolytope_isValidPolytope twoStateSystem_isWellPosedDomains.2.2.2.2
      ⟨0, twoStateSystem_isWellPosedDomains.2.2.1⟩ twoStateSystem_isWellPosedDomains.2.2.2.1
      ⟨_, hθ0⟩ (fun _ h ↦ h) twoStateSystem_isContractiveTubeShape
    have hα : 1 / maxSupportFBar twoStateSystem twoStatePolytope twoStateGain = 3 := by
      rw [maxSupportFBar_twoState]; norm_num
    rwa [hα] at hex
  · rintro ⟨Λ_tilde, _, hnn, _, hineq, heq⟩
    let θ : Fin 2 → ℝ := ![1, 0]
    have hθ : twoStateSystem.H_θ *ᵥ θ ≤ twoStateSystem.h_θ := by
      change θ ∈ twoStateSystem.paramSet
      rw [mem_twoStateSystem_paramSet_iff]; simp [θ]
    have hmul_le : ((twoStatePolytope.H_x *
        literalTerminalRegressorVertex twoStateSystem twoStatePolytope twoStateGain 0 0 0 0 3 0)
        *ᵥ θ) 0 ≤ (Λ_tilde 0 *ᵥ twoStateSystem.h_θ) 0 := by
      rw [heq 0, ← Matrix.mulVec_mulVec]
      change ∑ c : Fin 4, Λ_tilde 0 0 c * (twoStateSystem.H_θ *ᵥ θ) c ≤
        ∑ c : Fin 4, Λ_tilde 0 0 c * twoStateSystem.h_θ c
      exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hθ c) (hnn 0 0 c)
    have hr := hineq 0 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
      Pi.neg_apply, supportWBar_twoState 0] at hr
    have hDθ : ((twoStatePolytope.H_x *
        literalTerminalRegressorVertex twoStateSystem twoStatePolytope twoStateGain 0 0 0 0 3 0)
        *ᵥ θ) 0 = 3 / 10 := by
      simp [literalTerminalRegressorVertex_apply, terminalVertex_apply,
        literalTerminalInputVertex_apply, tubeVertex_apply, twoStatePolytope_def,
        twoStateSystem_def, box2Normal_def, θ, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two]
      norm_num
    have hd0 : (twoStatePolytope.H_x *ᵥ
        literalTerminalResidualVertex twoStateSystem twoStatePolytope twoStateGain 0 0 0 0 3 0) 0 =
        81 / 20 := by
      simp [literalTerminalResidualVertex_apply, terminalVertex_apply,
        literalTerminalInputVertex_apply, tubeVertex_apply, twoStatePolytope_def,
        twoStateSystem_def, box2Normal_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hDθ] at hmul_le; rw [hd0] at hr; linarith

/-- On `twoStateSystem` with `N = 2, N_θ = 2`, `(z = 0, α = ![3, 3, 3])` is a valid robust tube
and `(z_hat = 0, α_hat = ![0, 1/10, 1/5])` is a strictly tighter predicted tube satisfying
`SatisfiesPredictedTubeSemantics` and `SatisfiesPredictedTubeLP`, yet no `Λ_hat` satisfies
`SatisfiesLiteralPredictedTubeLP`. -/
theorem twoState_erratum_literalPredictedTubeLP :
    let α : Fin 3 → ℝ := ![3, 3, 3]
    let α_hat : Fin 3 → ℝ := ![0, 1 / 10, 1 / 5]
    (∀ l : Fin 3, 0 ≤ α_hat l ∧ α_hat l ≤ α l ∧
      twoStatePolytope.homotheticSet 0 (α_hat l) ⊆ twoStatePolytope.homotheticSet 0 (α l)) ∧
    SatisfiesRobustTubeSemantics twoStateSystem twoStatePolytope twoStateGain 2 0
      twoStateSystem.h_θ 0 0 α 0 ∧
    (∃ Λ, SatisfiesRobustTubeLP twoStateSystem twoStatePolytope twoStateGain 2 0
      twoStateSystem.h_θ 0 0 α 0 Λ) ∧
    SatisfiesPredictedTubeSemantics twoStateSystem twoStatePolytope twoStateGain 2 2 0
      twoStateSystem.h_θ twoStateInitialThetaBar 0 0 α_hat 0 ∧
    (∃ Λ_hat, SatisfiesPredictedTubeLP twoStateSystem twoStatePolytope twoStateGain 2 2 0
      twoStateSystem.h_θ twoStateInitialThetaBar 0 0 α_hat 0 Λ_hat) ∧
    ¬ ∃ Λ_hat, SatisfiesLiteralPredictedTubeLP twoStateSystem twoStatePolytope twoStateGain 2 2 0
      twoStateSystem.h_θ twoStateInitialThetaBar 0 0 α 0 α_hat 0 Λ_hat := by
  intro α α_hat
  have hX0 := twoStatePolytope_isValidPolytope
  have hwp := twoStateSystem_isWellPosedDomains
  have hw_ne : twoStateSystem.disturbanceSet.Nonempty := ⟨0, hwp.2.2.1⟩
  have hθ0_mem : (0 : Fin 2 → ℝ) ∈ twoStateSystem.paramSetOf twoStateSystem.h_θ :=
    mem_twoStateSystem_paramSet_iff.mpr (by norm_num)
  have hα_nn : ∀ l : Fin 3, 0 ≤ α l := fun l ↦ by fin_cases l <;> norm_num [α]
  have hαh_nn : ∀ l : Fin 3, 0 ≤ α_hat l := fun l ↦ by fin_cases l <;> norm_num [α_hat]
  have hsub : ∀ l : Fin 3, 0 ≤ α_hat l ∧ α_hat l ≤ α l ∧
      twoStatePolytope.homotheticSet 0 (α_hat l) ⊆ twoStatePolytope.homotheticSet 0 (α l) := by
    intro l
    have hle : α_hat l ≤ α l := by fin_cases l <;> simp [α, α_hat] <;> norm_num
    exact ⟨hαh_nn l, hle, twoStatePolytope.homotheticSet_mono 0 (hαh_nn l) hle⟩
  have hrob : SatisfiesRobustTubeSemantics twoStateSystem twoStatePolytope twoStateGain 2 0
      twoStateSystem.h_θ 0 0 α 0 := by
    rw [satisfiesRobustTubeSemantics_iff]
    refine ⟨twoStatePolytope.center_mem_homotheticSet _ _,
      fun l x hx ↦ ?_, fun l x hx θ hθ w hw ↦ ?_⟩
    · have hα_eq : α l.castSucc = 3 := by fin_cases l <;> simp [α]
      have h0z : (0 : Fin 3 → Fin 2 → ℝ) l.castSucc = 0 := rfl
      rw [hα_eq, h0z, twoStatePolytope.mem_homotheticSet_iff_halfspace hX0 (by norm_num),
        sub_zero] at hx
      have hbox : (3⁻¹ : ℝ) • x ∈ twoStatePolytope.halfspaceSet := fun r ↦ by
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        have hr := hx r
        simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply] at hr
        linarith
      have hxb := mem_twoStatePolytope_halfspaceSet_iff.mp hbox
      rw [mem_twoStateSystem_constraintSet_iff]
      simp only [affineControlLaw_apply, Pi.zero_apply, sub_zero, add_zero, twoStateGain_def,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul]
      have hx0 : |x 0| ≤ 3 := by
        have h := hxb.1
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, show |(3⁻¹ : ℝ)| = 3⁻¹ by norm_num] at h
        linarith
      have hx1 : |x 1| ≤ 3 := by
        have h := hxb.2
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, show |(3⁻¹ : ℝ)| = 3⁻¹ by norm_num] at h
        linarith
      have h35 : |-(3 / 5 : ℝ)| = 3 / 5 := by norm_num
      rw [h35]
      exact ⟨hx0, hx1, by linarith, by linarith⟩
    · have hαc : α l.castSucc = 3 := by fin_cases l <;> simp [α]
      have hαs : α l.succ = 3 := by fin_cases l <;> simp [α]
      have h0c : (0 : Fin 3 → Fin 2 → ℝ) l.castSucc = 0 := rfl
      have h0s : (0 : Fin 3 → Fin 2 → ℝ) l.succ = 0 := rfl
      rw [hαc, h0c] at hx
      rcases twoStatePolytope.mem_homotheticSet_iff.mp hx with ⟨y, hy, rfl⟩
      rw [zero_add, hαs, h0s, twoStatePolytope.mem_homotheticSet_iff_halfspace hX0 (by norm_num),
        sub_zero]
      have hstep : twoStateSystem.step θ ((3 : ℝ) • y)
          (affineControlLaw twoStateGain 0 (0 : Fin 2 → ℝ) ((3 : ℝ) • y)) w =
          (3 : ℝ) • (twoStateSystem.closedLoopMat twoStateGain θ *ᵥ y) + w := by
        rw [twoStateSystem.step_affineControlLaw]; simp [Matrix.mulVec_smul]
      change twoStatePolytope.H_x *ᵥ (twoStateSystem.step θ ((3 : ℝ) • y)
        (affineControlLaw twoStateGain 0 (0 : Fin 2 → ℝ) ((3 : ℝ) • y)) w) ≤ 3 • 1
      rw [hstep, Matrix.mulVec_add, Matrix.mulVec_smul]
      have hcontr := twoStateSystem_isLambdaContractive.2.2 θ hθ y hy
      have hw_r := le_supportWBar hwp.2.2.2.1 twoStatePolytope hw
      intro r
      have hc := hcontr r
      have hw' := hw_r r
      rw [supportWBar_twoState r] at hw'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at hc ⊢
      rw [twoStateLambda_def] at hc
      linarith
  have hrob_lp : ∃ Λ, SatisfiesRobustTubeLP twoStateSystem twoStatePolytope twoStateGain 2 0
      twoStateSystem.h_θ 0 0 α 0 Λ :=
    (robustTubeSemantics_iff_exists_dual hX0 ⟨0, hθ0_mem⟩ hw_ne hwp.2.2.2.1 twoStateGain 2 0 0 0
      hα_nn 0).mp hrob
  have hpred : SatisfiesPredictedTubeSemantics twoStateSystem twoStatePolytope twoStateGain 2 2 0
      twoStateSystem.h_θ twoStateInitialThetaBar 0 0 α_hat 0 := by
    rw [satisfiesPredictedTubeSemantics_iff]
    refine ⟨twoStatePolytope.center_mem_homotheticSet _ _, fun l x hx θ hθ w hw ↦ ?_⟩
    have hθ_p : θ ∈ twoStateSystem.paramSet :=
      predictedParamSet_subset_paramSetOf twoStateSystem twoStateSystem.h_θ twoStateGain
        twoStateInitialThetaBar 0 0 0 _ hθ
    fin_cases l
    · have hx0 : x = 0 := by
        have h0 : α_hat 0 = 0 := rfl
        change x ∈ twoStatePolytope.homotheticSet 0 (α_hat 0) at hx
        rwa [h0, twoStatePolytope.homotheticSet_zero, Set.mem_singleton_iff] at hx
      subst hx0
      have hstep : twoStateSystem.step θ 0 (affineControlLaw twoStateGain 0 0 0) w = w := by
        simp [twoStateSystem.step_def]
      have h1 : α_hat 1 = 1 / 10 := rfl
      change twoStateSystem.step θ 0 (affineControlLaw twoStateGain 0 0 0) w ∈
        twoStatePolytope.homotheticSet 0 (α_hat 1)
      rw [hstep, h1, twoStatePolytope.mem_homotheticSet_iff_halfspace hX0 (by norm_num), sub_zero]
      intro r
      have hwr := le_supportWBar hwp.2.2.2.1 twoStatePolytope hw r
      rw [supportWBar_twoState r] at hwr
      simpa using hwr
    · have h1 : α_hat 1 = 1 / 10 := rfl
      have h2 : α_hat 2 = 1 / 5 := rfl
      change x ∈ twoStatePolytope.homotheticSet 0 (α_hat 1) at hx
      rw [h1] at hx
      rcases twoStatePolytope.mem_homotheticSet_iff.mp hx with ⟨y, hy, rfl⟩
      rw [zero_add]
      change twoStateSystem.step θ ((1 / 10 : ℝ) • y)
          (affineControlLaw twoStateGain 0 0 ((1 / 10 : ℝ) • y)) w ∈
        twoStatePolytope.homotheticSet 0 (α_hat 2)
      rw [h2, twoStatePolytope.mem_homotheticSet_iff_halfspace hX0 (by norm_num), sub_zero]
      have hstep : twoStateSystem.step θ ((1 / 10 : ℝ) • y)
          (affineControlLaw twoStateGain 0 0 ((1 / 10 : ℝ) • y)) w =
          (1 / 10 : ℝ) • (twoStateSystem.closedLoopMat twoStateGain θ *ᵥ y) + w := by
        rw [twoStateSystem.step_affineControlLaw]; simp [Matrix.mulVec_smul]
      rw [hstep, Matrix.mulVec_add, Matrix.mulVec_smul]
      have hcontr := twoStateSystem_isLambdaContractive.2.2 θ hθ_p y hy
      have hw_r := le_supportWBar hwp.2.2.2.1 twoStatePolytope hw
      intro r
      have hc := hcontr r
      have hw' := hw_r r
      rw [supportWBar_twoState r] at hw'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at hc ⊢
      rw [twoStateLambda_def] at hc
      linarith
  have hpred_lp : ∃ Λ_hat, SatisfiesPredictedTubeLP twoStateSystem twoStatePolytope twoStateGain
      2 2 0 twoStateSystem.h_θ twoStateInitialThetaBar 0 0 α_hat 0 Λ_hat :=
    (predictedTubeSemantics_iff_exists_dual hX0 twoStateGain 2 2 0
      twoStateInitialThetaBar_mem_paramSet hwp.2.2.1 hwp.2.2.2.1 0 0 hαh_nn 0).mp hpred
  refine ⟨hsub, hrob, hrob_lp, hpred, hpred_lp, ?_⟩
  rintro ⟨Λ_hat, hnn, _, hineq, _⟩
  have hr := hineq 0 0 0
  have hΛ_nonneg : 0 ≤ (Λ_hat 0 0 *ᵥ predictedParamRhs (N := 2) twoStateSystem
      twoStateSystem.h_θ twoStateGain twoStateInitialThetaBar 0 0 0 (min (0 : Fin 2).val 2)) 0 := by
    simp only [Fin.val_zero, Matrix.mulVec, dotProduct]
    refine Finset.sum_nonneg fun c _ ↦ mul_nonneg (hnn 0 0 0 c) ?_
    rcases c with c₁ | ⟨t, _⟩
    · fin_cases c₁ <;> simp [twoStateSystem_def]
    · exact Fin.elim0 t
  have hres : (twoStatePolytope.H_x *ᵥ literalPredTubeResidualVertex twoStateSystem
      twoStatePolytope twoStateGain ((0 : Fin 3 → Fin 2 → ℝ) (Fin.castSucc 0))
      ((0 : Fin 3 → Fin 2 → ℝ) (Fin.succ 0)) ((0 : Fin 3 → Fin 2 → ℝ) (Fin.castSucc 0))
      (α (Fin.castSucc 0)) ((0 : Fin 2 → Fin 2 → ℝ) 0) 0) 0 = 153 / 100 := by
    simp [literalPredTubeResidualVertex_apply, predTubeVertex_apply, predTubeInputVertex_apply,
      twoStatePolytope_def, twoStateSystem_def, twoStateGain_def, box2Normal_def, α, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
    norm_num
  have hα1 : α_hat (Fin.succ (0 : Fin 2)) = 1 / 10 := rfl
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
    Pi.neg_apply, supportWBar_twoState 0] at hr
  rw [hres, hα1] at hr
  linarith

end TwoStateSourceErrata

end Papers.arxiv_2202_02351
