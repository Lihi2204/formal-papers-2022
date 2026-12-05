module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kuruzov, Mohammad Alkousa, Fedor
   Stonyakin, Alexander Gasnikov, "Gradient-Type Methods For Decentralized Optimization Problems
   With Polyak-{\L}ojasiewicz Condition Over Time-Varying Networks", arXiv:2210.03810 (v1),
   https://arxiv.org/abs/2210.03810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03810.Consensus
public import Papers.arxiv_2210_03810.Defs
public import Papers.arxiv_2210_03810.Oracles

import PaperLib.Optimization.Minimax.InexactDescent

/-!
# Deterministic Decentralized Gradient Descent under the PL Condition

Formalizes deterministic decentralized gradient descent with multi-round consensus, its average
inexact Polyak–Łojasiewicz convergence rate, the repaired communication-round consensus bound,
the main deterministic complexity guarantees, and counterexamples on genuine carriers for the
unamended consensus bound formula under standard Lean axioms (`arXiv:2210.03810v1`, §2.4).
-/

public section

open Finset Metric Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2210_03810

/-! ### 1. Cumulative Communication Clock and Decentralized Gradient Descent -/

section Algorithm

/-- Cumulative global communication round clock `t_k = ∑_{i < k} T_i` after `k` outer steps. -/
def commClock (T : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => commClock T k + T k

/-- Initial value of `commClock`. -/
@[simp, grind =] theorem commClock_zero (T : ℕ → ℕ) : commClock T 0 = 0 := by rfl
/-- Step recurrence of `commClock`. -/
@[simp, grind =] theorem commClock_succ (T : ℕ → ℕ) (k : ℕ) :
    commClock T (k + 1) = commClock T k + T k := by rfl

/-- Summation formula for `commClock T k` over `Finset.range k`. -/
theorem commClock_eq_sum_range (T : ℕ → ℕ) (k : ℕ) :
    commClock T k = ∑ i ∈ Finset.range k, T i := by
  induction k with
  | zero => simp
  | succ k ih => rw [commClock_succ, ih, Finset.sum_range_succ]

/-- Defining function equality for `commClock`. -/
theorem commClock_def (T : ℕ → ℕ) : commClock T = fun k ↦ ∑ i ∈ Finset.range k, T i :=
  funext (commClock_eq_sum_range T)

/-- Under a constant communication schedule `fun _ ↦ t`, `commClock` equals `k * t`. -/
@[simp] theorem commClock_const (t k : ℕ) : commClock (fun _ ↦ t) k = k * t := by
  rw [commClock_eq_sum_range, Finset.sum_const, Finset.card_range, smul_eq_mul]

section DgdIterates
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section StepDefs
variable (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (gTil : NetSpace n E → NetSpace n E)
  (γ : ℝ) (T : ℕ → ℕ) (X₀ : NetSpace n E)

/-- Decentralized gradient descent with multi-round consensus subroutine starting at `X₀`. -/
def dgdConsensus : ℕ → NetSpace n E
  | 0 => X₀
  | k + 1 => consensusRun W (commClock T k) (T k) (dgdConsensus k - γ • gTil (dgdConsensus k))

/-- Initial iterate of `dgdConsensus`. -/
@[simp, grind =] theorem dgdConsensus_zero : dgdConsensus W gTil γ T X₀ 0 = X₀ := by rfl
/-- Outer-step recurrence for `dgdConsensus`. -/
@[simp, grind =] theorem dgdConsensus_succ (k : ℕ) :
    dgdConsensus W gTil γ T X₀ (k + 1) = consensusRun W (commClock T k) (T k)
      (dgdConsensus W gTil γ T X₀ k - γ • gTil (dgdConsensus W gTil γ T X₀ k)) := by rfl

/-- Defining recurrence characterization of `dgdConsensus`. -/
theorem dgdConsensus_def (k : ℕ) :
    dgdConsensus W gTil γ T X₀ k = Nat.casesOn k X₀ (fun m ↦ consensusRun W (commClock T m) (T m)
      (dgdConsensus W gTil γ T X₀ m - γ • gTil (dgdConsensus W gTil γ T X₀ m))) := by
  cases k <;> rfl

/-- Pre-consensus local gradient step `Z^{k+1} = X^k - γ • gTil (X^k)` at outer iteration `k`. -/
def dgdConsensusPreStep (k : ℕ) : NetSpace n E :=
  dgdConsensus W gTil γ T X₀ k - γ • gTil (dgdConsensus W gTil γ T X₀ k)

/-- Unapplied defining formula for `dgdConsensusPreStep`. -/
theorem dgdConsensusPreStep_def : dgdConsensusPreStep W gTil γ T X₀ =
    fun k ↦ dgdConsensus W gTil γ T X₀ k - γ • gTil (dgdConsensus W gTil γ T X₀ k) := by rfl
/-- Evaluation of `dgdConsensusPreStep` at outer step `k`. -/
@[simp, grind =] theorem dgdConsensusPreStep_apply (k : ℕ) :
    dgdConsensusPreStep W gTil γ T X₀ k =
      dgdConsensus W gTil γ T X₀ k - γ • gTil (dgdConsensus W gTil γ T X₀ k) := by rfl
/-- Outer-step recurrence of `dgdConsensus` expressed via `dgdConsensusPreStep`. -/
theorem dgdConsensus_preStep (k : ℕ) : dgdConsensus W gTil γ T X₀ (k + 1) =
    consensusRun W (commClock T k) (T k) (dgdConsensusPreStep W gTil γ T X₀ k) := by rfl

end StepDefs

/-- Under `∀ t, 1 ᵥ* W t = 1`, `netAvg` evolves by `netAvg (X k) - γ • netAvg (gTil (X k))`. -/
theorem netAvg_dgdConsensus_succ {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hcol : ∀ t, 1 ᵥ* W t = 1)
    (gTil : NetSpace n E → NetSpace n E) (γ : ℝ) (T : ℕ → ℕ) (X₀ : NetSpace n E) (k : ℕ) :
    netAvg (dgdConsensus W gTil γ T X₀ (k + 1)) =
      netAvg (dgdConsensus W gTil γ T X₀ k) -
        γ • netAvg (gTil (dgdConsensus W gTil γ T X₀ k)) := by
  rw [dgdConsensus_succ, netAvg_consensusRun hcol, netAvg_sub, netAvg_smul]

/-- Under `∀ t, 1 ᵥ* W t = 1`, `consensusProj (X (k + 1))` equals `consensusProj` of pre-step. -/
theorem consensusProj_dgdConsensus_succ {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ t, 1 ᵥ* W t = 1) (gTil : NetSpace n E → NetSpace n E) (γ : ℝ)
    (T : ℕ → ℕ) (X₀ : NetSpace n E) (k : ℕ) :
    consensusProj (dgdConsensus W gTil γ T X₀ (k + 1)) =
      consensusProj (dgdConsensusPreStep W gTil γ T X₀ k) := by
  rw [dgdConsensus_preStep, consensusProj_consensusRun hcol]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Stacked objective evaluated on `consensusLift n x` equals `(n : ℝ) * sumObj f x`. -/
theorem stackedObj_consensusLift [NeZero n] (f : Fin n → E → ℝ) (x : E) :
    stackedObj f (consensusLift n x) = (n : ℝ) * sumObj f x := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [stackedObj_apply, sumObj_apply]; simp only [consensusLift_apply]
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- Stacked objective evaluated on `consensusProj X` equals `(n : ℝ) * sumObj f (netAvg X)`. -/
theorem stackedObj_consensusProj [NeZero n] (f : Fin n → E → ℝ) (X : NetSpace n E) :
    stackedObj f (consensusProj X) = (n : ℝ) * sumObj f (netAvg X) := by
  rw [consensusProj_def, stackedObj_consensusLift]

/-- Uniform average of `stackedGrad g (consensusLift n x)` equals `sumGrad g x`. -/
@[simp, grind =] theorem netAvg_stackedGrad_consensusLift (g : Fin n → E → E) (x : E) :
    netAvg (stackedGrad g (consensusLift n x)) = sumGrad g x := by
  rw [netAvg_def, sumGrad_apply]; simp only [stackedGrad_apply, consensusLift_apply]

/-- Uniform average of `stackedGrad g (consensusProj X)` equals `sumGrad g (netAvg X)`. -/
@[simp, grind =] theorem netAvg_stackedGrad_consensusProj (g : Fin n → E → E) (X : NetSpace n E) :
    netAvg (stackedGrad g (consensusProj X)) = sumGrad g (netAvg X) := by
  rw [consensusProj_def, netAvg_stackedGrad_consensusLift]

end DgdIterates
end Algorithm

/-! ### 2. Deterministic Inexact PL Descent and Average-Iterate Rate -/

section InexactPLDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step deterministic inexact gradient descent inequality under `L`-smoothness (`0 < L`) and
the Polyak–Łojasiewicz condition when `0 ≤ γ ≤ L⁻¹` and `‖g' - g x‖ ≤ e`. -/
theorem inexact_pl_descent_step_le {L μ fStar γ e : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hL_pos : 0 < L)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hγ₀ : 0 ≤ γ) (hγL : γ ≤ L⁻¹) {x g' : E} (herr : ‖g' - g x‖ ≤ e) :
    f (x - γ • g') - fStar ≤ (1 - γ * μ) * (f x - fStar) + (γ / 2) * e ^ 2 := by
  have hstep := Optimization.inexact_descent_step_le hL γ x g'
  have hLγ : L * γ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hγL hL_pos.le).trans_eq (mul_inv_cancel₀ hL_pos.ne')
  have hquad : L / 2 * γ ^ 2 * ‖g'‖ ^ 2 ≤ (γ / 2) * ‖g'‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg ‖g'‖)
  have hid : -2 * ⟪g x, g'⟫ + ‖g'‖ ^ 2 = ‖g' - g x‖ ^ 2 - ‖g x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]; ring
  have herr_sq := pow_le_pow_left₀ (norm_nonneg _) herr 2
  have hpl_sq := hPL.two_mul_sub_le_norm_sq x
  calc f (x - γ • g') - fStar
      ≤ f x - fStar - γ * ⟪g x, g'⟫ + (γ / 2) * ‖g'‖ ^ 2 := by linarith
    _ = f x - fStar + (γ / 2) * (‖g' - g x‖ ^ 2 - ‖g x‖ ^ 2) := by rw [← hid]; ring
    _ ≤ (1 - γ * μ) * (f x - fStar) + (γ / 2) * e ^ 2 := by nlinarith

/-- Iterated deterministic inexact PL descent bound on a complete inner product space when
`x (j + 1) = x j - γ • g' j` and `‖g' j - g (x j)‖ ≤ e` for all `j < k`. -/
theorem inexact_pl_descent_iter_le [CompleteSpace E] {L μ fStar γ e : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hL_pos : 0 < L)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hγ₀ : 0 ≤ γ) (hγL : γ ≤ L⁻¹) {x g' : ℕ → E} {k : ℕ}
    (hx : ∀ j < k, x (j + 1) = x j - γ • g' j) (herr : ∀ j < k, ‖g' j - g (x j)‖ ≤ e) :
    f (x k) - fStar ≤ (1 - γ * μ) ^ k * (f (x 0) - fStar) + e ^ 2 / (2 * μ) := by
  have hμ_pos : 0 < μ := hPL.pos
  by_cases hne : ∃ y : E, f y ≠ fStar
  · obtain ⟨xStar, hxStar⟩ := optSet_nonempty hL hPL
    have hμL : μ ≤ L := mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz hL hPL hxStar hne
    have h1_nn : 0 ≤ 1 - γ * μ := by
      have hγμ : γ * μ ≤ L⁻¹ * L := mul_le_mul hγL hμL hμ_pos.le (inv_pos.mpr hL_pos).le
      rw [inv_mul_cancel₀ hL_pos.ne'] at hγμ; linarith
    induction k with
    | zero =>
      simp only [pow_zero, one_mul]
      linarith [div_nonneg (sq_nonneg e) (mul_pos two_pos hμ_pos).le]
    | succ k ih =>
      have hk_prev := ih (fun j hj ↦ hx j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ herr j (Nat.lt_succ_of_lt hj))
      have hstep : f (x (k + 1)) - fStar ≤ (1 - γ * μ) * (f (x k) - fStar) + (γ / 2) * e ^ 2 := by
        rw [hx k (Nat.lt_succ_self k)]
        exact inexact_pl_descent_step_le hL hL_pos hPL hγ₀ hγL (herr k (Nat.lt_succ_self k))
      have hfp : (1 - γ * μ) * (e ^ 2 / (2 * μ)) + (γ / 2) * e ^ 2 = e ^ 2 / (2 * μ) := by
        have := hμ_pos.ne'; field_simp; ring
      have hmul := mul_le_mul_of_nonneg_left hk_prev h1_nn
      linarith [show (1 - γ * μ) ^ (k + 1) * (f (x 0) - fStar) + e ^ 2 / (2 * μ) =
        (1 - γ * μ) * ((1 - γ * μ) ^ k * (f (x 0) - fStar) + e ^ 2 / (2 * μ)) + (γ / 2) * e ^ 2 by
          rw [mul_add, ← mul_assoc, ← pow_succ', add_assoc, hfp]]
  · push Not at hne; rw [hne (x k), hne (x 0), sub_self, mul_zero, zero_add]
    exact div_nonneg (sq_nonneg e) (mul_pos two_pos hμ_pos).le

/-- Stacked oracle deviation from `stackedGrad g (consensusProj X)` under `√δ'` consensus error. -/
theorem norm_oracle_sub_stackedGrad_consensusProj_le {n : ℕ} {L : Fin n → ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} {δ δ' : ℝ} {gTil : NetSpace n E → NetSpace n E} {X : NetSpace n E}
    (hSmooth : IsLocalSmoothFamily L f g) (hOracle : IsDetBiasedOracle δ (stackedGrad g) gTil)
    (hX : ‖X - consensusProj X‖ ≤ Real.sqrt δ') :
    ‖gTil X - stackedGrad g (consensusProj X)‖ ≤ δ + localLip L * Real.sqrt δ' := by
  have hL_nn : 0 ≤ localLip L := localLip_nonneg fun i ↦ (hSmooth i).1.le
  have htri : ‖gTil X - stackedGrad g (consensusProj X)‖ ≤
      ‖gTil X - stackedGrad g X‖ + ‖stackedGrad g X - stackedGrad g (consensusProj X)‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (gTil X - stackedGrad g X)
      (stackedGrad g X - stackedGrad g (consensusProj X))
  exact htri.trans ((add_le_add (hOracle.2 X)
    (hSmooth.hasLipschitzGrad_stackedObj.lipschitz X (consensusProj X))).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hX hL_nn) δ))

/-- Norm-scaling identity relating averaged oracle error on `E` to projected stacked error. -/
theorem norm_netAvg_oracle_sub_sumGrad_sq_eq {n : ℕ} (g : Fin n → E → E)
    (gTil : NetSpace n E → NetSpace n E) (X : NetSpace n E) :
    ‖netAvg (gTil X) - sumGrad g (netAvg X)‖ ^ 2 = (n : ℝ)⁻¹ *
      ‖consensusProj (gTil X) - consensusProj (stackedGrad g (consensusProj X))‖ ^ 2 := by
  rw [← netAvg_stackedGrad_consensusProj g X, ← netAvg_sub, norm_netAvg_sq_eq, consensusProj_sub]

/-- Squared error bound `‖netAvg (gTil X) - sumGrad g (netAvg X)‖ ^ 2 ≤ (δ + L_l √δ') ^ 2 / n`. -/
theorem norm_netAvg_oracle_sub_sumGrad_sq_le {n : ℕ} {L : Fin n → ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} {δ δ' : ℝ} {gTil : NetSpace n E → NetSpace n E} {X : NetSpace n E}
    (hSmooth : IsLocalSmoothFamily L f g) (hOracle : IsDetBiasedOracle δ (stackedGrad g) gTil)
    (hX : ‖X - consensusProj X‖ ≤ Real.sqrt δ') :
    ‖netAvg (gTil X) - sumGrad g (netAvg X)‖ ^ 2 ≤
      (δ + localLip L * Real.sqrt δ') ^ 2 / (n : ℝ) := by
  rw [norm_netAvg_oracle_sub_sumGrad_sq_eq, ← consensusProj_sub, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_consensusProj_le _).trans
      (norm_oracle_sub_stackedGrad_consensusProj_le hSmooth hOracle hX)) 2)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Average-iterate convergence rate of `dgdConsensus` under prefix consensus accuracy `√δ'`. -/
theorem dgdConsensus_convergence_rate {n : ℕ} [NeZero n] [CompleteSpace E] {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} {μ fStar δ δ' γ : ℝ}
    {gTil : NetSpace n E → NetSpace n E} {G : ℕ → SimpleGraph (Fin n)}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ : ℕ} {lam : ℝ} {T : ℕ → ℕ} {X₀ : NetSpace n E} {k : ℕ}
    (hSmooth : IsLocalSmoothFamily L f g)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (sumObj f) (sumGrad g))
    (hOracle : IsDetBiasedOracle δ (stackedGrad g) gTil)
    (hW : IsMixingMatrixSeq G W τ lam) (hγ₀ : 0 ≤ γ) (hγL : γ ≤ (globalLip L)⁻¹)
    (hcons : ∀ j < k,
      ‖dgdConsensus W gTil γ T X₀ j - consensusProj (dgdConsensus W gTil γ T X₀ j)‖ ≤
        Real.sqrt δ') :
    sumObj f (netAvg (dgdConsensus W gTil γ T X₀ k)) - fStar ≤
      (1 - γ * μ) ^ k * (sumObj f (netAvg X₀) - fStar) +
        (δ + localLip L * Real.sqrt δ') ^ 2 / (2 * μ * (n : ℝ)) := by
  let X := dgdConsensus W gTil γ T X₀
  let Δ := δ + localLip L * Real.sqrt δ'
  let e := (Real.sqrt n)⁻¹ * Δ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have herr : ∀ j < k, ‖netAvg (gTil (X j)) - sumGrad g (netAvg (X j))‖ ≤ e := fun j hj ↦ by
    rw [← netAvg_stackedGrad_consensusProj g (X j), ← netAvg_sub]
    exact (norm_netAvg_le _).trans (mul_le_mul_of_nonneg_left
      (norm_oracle_sub_stackedGrad_consensusProj_le hSmooth hOracle (hcons j hj)) (by positivity))
  have hiter := inexact_pl_descent_iter_le hSmooth.hasLipschitzGrad_sumObj
    (globalLip_pos fun i ↦ (hSmooth i).1) hPL hγ₀ hγL (x := fun j ↦ netAvg (X j))
    (g' := fun j ↦ netAvg (gTil (X j)))
    (fun j _ ↦ netAvg_dgdConsensus_succ hW.one_vecMul gTil γ T X₀ j) herr
  have he_sq : e ^ 2 / (2 * μ) = Δ ^ 2 / (2 * μ * (n : ℝ)) := by
    dsimp only [e]; rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
    have := hPL.pos.ne'; have := hn_pos.ne'; field_simp
  simpa only [X, dgdConsensus_zero, he_sq] using hiter

end InexactPLDescent

/-! ### 3. Repaired Consensus Bound and Main Deterministic Theorem -/

section MainTheoremDet

section RepairedBoundDefs
variable {n : ℕ} (L : Fin n → ℝ) (μ δ δ' γ gap Gopt : ℝ)

/-- Square-root form of the repaired deterministic pre-consensus disagreement bound `√D`. -/
noncomputable def detConsensusBoundSqrt : ℝ :=
  γ * Gopt + Real.sqrt δ' + γ * (1 + localLip L / μ) * (δ + localLip L * Real.sqrt δ') +
    γ * localLip L * Real.sqrt ((2 / μ) * gap)

/-- Defining formula for `detConsensusBoundSqrt`. -/
theorem detConsensusBoundSqrt_def : detConsensusBoundSqrt L μ δ δ' γ gap Gopt =
    γ * Gopt + Real.sqrt δ' + γ * (1 + localLip L / μ) * (δ + localLip L * Real.sqrt δ') +
      γ * localLip L * Real.sqrt ((2 / μ) * gap) := by rfl
/-- Evaluation lemma for `detConsensusBoundSqrt`. -/
@[simp, grind =] theorem detConsensusBoundSqrt_apply : detConsensusBoundSqrt L μ δ δ' γ gap Gopt =
    γ * Gopt + Real.sqrt δ' + γ * (1 + localLip L / μ) * (δ + localLip L * Real.sqrt δ') +
      γ * localLip L * Real.sqrt ((2 / μ) * gap) := detConsensusBoundSqrt_def L μ δ δ' γ gap Gopt

/-- Repaired deterministic squared pre-consensus disagreement bound `D = (√D)^2`. -/
noncomputable def detConsensusBound : ℝ := (detConsensusBoundSqrt L μ δ δ' γ gap Gopt) ^ 2

/-- Defining formula for `detConsensusBound`. -/
theorem detConsensusBound_def : detConsensusBound L μ δ δ' γ gap Gopt =
    (detConsensusBoundSqrt L μ δ δ' γ gap Gopt) ^ 2 := by rfl
/-- Evaluation lemma for `detConsensusBound`. -/
@[simp, grind =] theorem detConsensusBound_apply : detConsensusBound L μ δ δ' γ gap Gopt =
    (detConsensusBoundSqrt L μ δ δ' γ gap Gopt) ^ 2 := detConsensusBound_def L μ δ δ' γ gap Gopt
/-- Nonnegativity of `detConsensusBound`. -/
theorem detConsensusBound_nonneg : 0 ≤ detConsensusBound L μ δ δ' γ gap Gopt := by
  rw [detConsensusBound_def]; exact sq_nonneg _

end RepairedBoundDefs

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine le_of_sq_le_sq ?_ (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt (add_nonneg ha hb)]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma pow_one_sub_mul_sub_le_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L μ fStar γ : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hL_pos : 0 < L)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hγ₀ : 0 ≤ γ) (hγL : γ ≤ L⁻¹) (x₀ : E) (k : ℕ) :
    (1 - γ * μ) ^ k * (f x₀ - fStar) ≤ f x₀ - fStar := by
  by_cases hne : ∃ y : E, f y ≠ fStar
  · obtain ⟨xStar, hxStar⟩ := optSet_nonempty hL hPL
    have hμL : μ ≤ L := mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz hL hPL hxStar hne
    have h1_nn : 0 ≤ 1 - γ * μ := by
      have hγμ : γ * μ ≤ L⁻¹ * L := mul_le_mul hγL hμL hPL.pos.le (inv_pos.mpr hL_pos).le
      rw [inv_mul_cancel₀ hL_pos.ne'] at hγμ; linarith
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) h1_nn
      (by linarith [mul_nonneg hγ₀ hPL.pos.le])) (hPL.sub_nonneg x₀)).trans_eq (one_mul _)
  · push Not at hne; simp [hne x₀]

section ConsensusStep
variable {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {L : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
  {μ fStar δ δ' γ ε Gopt : ℝ} {gTil : NetSpace n E → NetSpace n E}
  {G : ℕ → SimpleGraph (Fin n)} {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ : ℕ} {lam : ℝ}
  {T : ℕ → ℕ} {X₀ : NetSpace n E}

/-- Pre-consensus disagreement bound at outer step `k` under prefix consensus accuracy `√δ'`. -/
theorem norm_dgdConsensusPreStep_sub_consensusProj_le {k : ℕ} (hSmooth : IsLocalSmoothFamily L f g)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (sumObj f) (sumGrad g))
    (hOracle : IsDetBiasedOracle δ (stackedGrad g) gTil)
    (hW : IsMixingMatrixSeq G W τ lam) (hγ₀ : 0 ≤ γ) (hγL : γ ≤ (globalLip L)⁻¹)
    (hGopt : ∀ xStar ∈ optSet (sumObj f) fStar, ‖stackedGrad g (consensusLift n xStar)‖ ≤ Gopt)
    (hcons : ∀ j ≤ k,
      ‖dgdConsensus W gTil γ T X₀ j - consensusProj (dgdConsensus W gTil γ T X₀ j)‖ ≤
        Real.sqrt δ') :
    let gap := stackedObj f (consensusProj X₀) - (n : ℝ) * fStar
    let Zk := dgdConsensusPreStep W gTil γ T X₀ k
    ‖Zk - consensusProj Zk‖ ≤ detConsensusBoundSqrt L μ δ δ' γ gap Gopt ∧
      ‖Zk - consensusProj Zk‖ ^ 2 ≤ detConsensusBound L μ δ δ' γ gap Gopt := by
  intro gap Zk
  let X := dgdConsensus W gTil γ T X₀
  let Δ := δ + localLip L * Real.sqrt δ'
  have hμ_pos : 0 < μ := hPL.pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hLl_nn : 0 ≤ localLip L := localLip_nonneg fun i ↦ (hSmooth i).1.le
  have hLg_pos : 0 < globalLip L := globalLip_pos fun i ↦ (hSmooth i).1
  have hΔ_nn : 0 ≤ Δ := add_nonneg hOracle.1 (mul_nonneg hLl_nn (Real.sqrt_nonneg δ'))
  have hopt_ne : (optSet (sumObj f) fStar).Nonempty :=
    optSet_nonempty hSmooth.hasLipschitzGrad_sumObj hPL
  have hZ_pt : ∀ xStar ∈ optSet (sumObj f) fStar, ‖Zk - consensusProj Zk‖ ≤
      Real.sqrt δ' + γ * Δ + γ * Gopt +
        γ * localLip L * Real.sqrt n * dist (netAvg (X k)) xStar := fun xStar hxStar ↦ by
    have hproj_le := norm_sub_consensusProj_le_of_mem_consensusSubspace Zk
      (consensusProj_mem_consensusSubspace (X k))
    have hsub_Zk : Zk - consensusProj (X k) = (X k - consensusProj (X k)) - γ • gTil (X k) := by
      dsimp only [Zk, X]; rw [dgdConsensusPreStep_apply]; abel
    have hstep1 : ‖Zk - consensusProj (X k)‖ ≤ ‖X k - consensusProj (X k)‖ + γ * ‖gTil (X k)‖ := by
      rw [hsub_Zk]; exact (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hγ₀])
    let u1 := gTil (X k) - stackedGrad g (consensusProj (X k))
    let u2 := stackedGrad g (consensusProj (X k)) - stackedGrad g (consensusLift n xStar)
    let u3 := stackedGrad g (consensusLift n xStar)
    have htri : ‖gTil (X k)‖ ≤ ‖u1‖ + ‖u2‖ + ‖u3‖ := by
      rw [show gTil (X k) = u1 + u2 + u3 by dsimp [u1, u2, u3]; abel]
      exact (norm_add_le _ _).trans (by linarith [norm_add_le u1 u2])
    have hgTil_le : ‖gTil (X k)‖ ≤
        Δ + localLip L * ‖consensusProj (X k) - consensusLift n xStar‖ + Gopt := by
      have h1 := norm_oracle_sub_stackedGrad_consensusProj_le hSmooth hOracle (hcons k le_rfl)
      have h2 := hSmooth.hasLipschitzGrad_stackedObj.lipschitz
        (consensusProj (X k)) (consensusLift n xStar)
      linarith [hGopt xStar hxStar]
    have hmul_gTil := mul_le_mul_of_nonneg_left hgTil_le hγ₀
    rw [consensusProj_def, ← consensusLift_sub, norm_consensusLift, ← dist_eq_norm] at hmul_gTil
    linarith [hcons k le_rfl]
  have hZ_inf : ‖Zk - consensusProj Zk‖ ≤ Real.sqrt δ' + γ * Δ + γ * Gopt +
      γ * localLip L * Real.sqrt n * infDist (netAvg (X k)) (optSet (sumObj f) fStar) := by
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    set C := γ * localLip L * Real.sqrt n
    have hC_nn : 0 ≤ C := by positivity
    have hC1_pos : 0 < C + 1 := by linarith
    obtain ⟨xStar, hxStar, hdist_lt⟩ := (infDist_lt_iff hopt_ne).mp (lt_add_of_pos_right
      (infDist (netAvg (X k)) (optSet (sumObj f) fStar)) (div_pos hη hC1_pos))
    have hC_le := mul_le_mul_of_nonneg_left hdist_lt.le hC_nn
    have hrem_lt : C * (η / (C + 1)) < η := by
      rw [← mul_div_assoc, div_lt_iff₀ hC1_pos]; nlinarith
    linarith [hZ_pt xStar hxStar]
  have hrate := dgdConsensus_convergence_rate hSmooth hPL hOracle hW hγ₀ hγL
    (k := k) (fun j hj ↦ hcons j hj.le)
  have hdecay := pow_one_sub_mul_sub_le_self hSmooth.hasLipschitzGrad_sumObj hLg_pos hPL hγ₀ hγL
    (netAvg X₀) k
  have hgap_eq : gap = (n : ℝ) * (sumObj f (netAvg X₀) - fStar) := by
    dsimp only [gap]; rw [stackedObj_consensusProj]; ring
  have hgap_nn : 0 ≤ gap := by rw [hgap_eq]; exact mul_nonneg hn_pos.le (hPL.sub_nonneg _)
  have hqg_sq : (Real.sqrt n * infDist (netAvg (X k)) (optSet (sumObj f) fStar)) ^ 2 ≤
      (2 / μ) * gap + (Δ / μ) ^ 2 := by
    have hqg := infDist_optSet_sq_le hSmooth.hasLipschitzGrad_sumObj hPL (netAvg (X k))
    have hfk_le : sumObj f (netAvg (X k)) - fStar ≤
        (sumObj f (netAvg X₀) - fStar) + Δ ^ 2 / (2 * μ * (n : ℝ)) := by linarith
    calc (Real.sqrt n * infDist (netAvg (X k)) (optSet (sumObj f) fStar)) ^ 2
        = (n : ℝ) * infDist (netAvg (X k)) (optSet (sumObj f) fStar) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le]
      _ ≤ (n : ℝ) * ((2 / μ) * ((sumObj f (netAvg X₀) - fStar) + Δ ^ 2 / (2 * μ * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hqg.trans
            (mul_le_mul_of_nonneg_left hfk_le (div_pos two_pos hμ_pos).le)) hn_pos.le
      _ = (2 / μ) * gap + (Δ / μ) ^ 2 := by
          rw [hgap_eq]; have := hμ_pos.ne'; have := hn_pos.ne'; field_simp
  have ha_nn : 0 ≤ (2 / μ) * gap := mul_nonneg (div_pos two_pos hμ_pos).le hgap_nn
  have hqg_sqrt : Real.sqrt n * infDist (netAvg (X k)) (optSet (sumObj f) fStar) ≤
      Real.sqrt ((2 / μ) * gap) + Δ / μ :=
    (le_of_sq_le_sq (by rwa [Real.sq_sqrt (add_nonneg ha_nn (sq_nonneg _))])
      (Real.sqrt_nonneg _)).trans ((sqrt_add_le_sqrt_add_sqrt ha_nn (sq_nonneg _)).trans_eq
        (by rw [Real.sqrt_sq (div_nonneg hΔ_nn hμ_pos.le)]))
  have hnorm_le : ‖Zk - consensusProj Zk‖ ≤ detConsensusBoundSqrt L μ δ δ' γ gap Gopt := by
    have hmul := mul_le_mul_of_nonneg_left hqg_sqrt (mul_nonneg hγ₀ hLl_nn)
    have halg : γ * Δ + γ * localLip L * (Δ / μ) = γ * (1 + localLip L / μ) * Δ := by ring
    rw [detConsensusBoundSqrt_apply]; dsimp only [Δ] at hZ_inf hmul halg; linarith
  exact ⟨hnorm_le, by
    rw [detConsensusBound_apply]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2⟩

/-- Joint consensus-accuracy invariance and convergence-rate theorem for `dgdConsensus`. -/
theorem dgdConsensus_invariance_and_rate (hSmooth : IsLocalSmoothFamily L f g)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (sumObj f) (sumGrad g))
    (hOracle : IsDetBiasedOracle δ (stackedGrad g) gTil)
    (hW : IsMixingMatrixSeq G W τ lam) (hδ' : 0 < δ') (hγ₀ : 0 ≤ γ) (hγL : γ ≤ (globalLip L)⁻¹)
    (hX₀ : ‖X₀ - consensusProj X₀‖ ≤ Real.sqrt δ')
    (hGopt : ∀ xStar ∈ optSet (sumObj f) fStar, ‖stackedGrad g (consensusLift n xStar)‖ ≤ Gopt)
    (hdvd : ∀ k : ℕ, τ ∣ T k)
    (hT : ∀ k : ℕ, commSteps τ lam
      (detConsensusBound L μ δ δ' γ (stackedObj f (consensusProj X₀) - (n : ℝ) * fStar) Gopt)
      δ' ≤ T k) :
    let X := dgdConsensus W gTil γ T X₀
    (∀ k : ℕ, ‖X k - consensusProj (X k)‖ ≤ Real.sqrt δ') ∧
      (∀ k : ℕ, sumObj f (netAvg (X k)) - fStar ≤
        (1 - γ * μ) ^ k * (sumObj f (netAvg X₀) - fStar) +
          (δ + localLip L * Real.sqrt δ') ^ 2 / (2 * μ * (n : ℝ))) := by
  intro X
  have hpref : ∀ k : ℕ, ∀ j ≤ k, ‖X j - consensusProj (X j)‖ ≤ Real.sqrt δ' := fun k ↦ by
    induction k with
    | zero => intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj; simpa [X] using hX₀
    | succ k ih =>
      intro j hj; rcases Nat.of_le_succ hj with hle | rfl
      · exact ih j hle
      · have hZ_sq := (norm_dgdConsensusPreStep_sub_consensusProj_le hSmooth hPL hOracle hW
          hγ₀ hγL hGopt ih).2
        dsimp only [X]; rw [dgdConsensus_preStep, consensusProj_consensusRun hW.one_vecMul]
        exact hW.norm_consensusRun_sub_consensusProj_le_sqrt_of_commSteps_le
          (commClock T k) hδ' (hdvd k) (hT k) hZ_sq
  have hcons_all : ∀ k : ℕ, ‖X k - consensusProj (X k)‖ ≤ Real.sqrt δ' :=
    fun k ↦ hpref k k le_rfl
  exact ⟨hcons_all, fun k ↦ dgdConsensus_convergence_rate hSmooth hPL hOracle hW hγ₀ hγL
    fun j _ ↦ hcons_all j⟩

/-- **Main Deterministic Decentralized PL Convergence Theorem** (repaired consensus bound):
from `X₀ ∈ consensusSubspace n E` with `γ = (globalLip L)⁻¹`, `T_step = commSteps τ lam D δ'`,
and `N = gradSteps (globalLip L) μ (sumObj f (netAvg X₀) - fStar) ε`, the iterates maintain
`‖X k - consensusProj (X k)‖ ≤ √δ'` and reach `ε + (δ + localLip L * √δ')^2 / (2 * μ * n)`. -/
theorem theorem_main_theorem_det (hSmooth : IsLocalSmoothFamily L f g)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (sumObj f) (sumGrad g))
    (hOracle : IsDetBiasedOracle δ (stackedGrad g) gTil)
    (hW : IsMixingMatrixSeq G W τ lam) (hδ' : 0 < δ') (hε : 0 < ε)
    (hX₀ : X₀ ∈ consensusSubspace n E)
    (hGopt : ∀ xStar ∈ optSet (sumObj f) fStar, ‖stackedGrad g (consensusLift n xStar)‖ ≤ Gopt) :
    let γ := (globalLip L)⁻¹; let gap := stackedObj f (consensusProj X₀) - (n : ℝ) * fStar
    let D := detConsensusBound L μ δ δ' γ gap Gopt; let T_step := commSteps τ lam D δ'
    let N := gradSteps (globalLip L) μ (sumObj f (netAvg X₀) - fStar) ε
    let X := dgdConsensus W gTil γ (fun _ ↦ T_step) X₀
    (∀ k : ℕ, ‖X k - consensusProj (X k)‖ ≤ Real.sqrt δ') ∧
      (∀ k : ℕ, sumObj f (netAvg (X k)) - fStar ≤
        (1 - μ / globalLip L) ^ k * (sumObj f (netAvg X₀) - fStar) +
          (δ + localLip L * Real.sqrt δ') ^ 2 / (2 * μ * (n : ℝ))) ∧
      sumObj f (netAvg (X N)) - fStar ≤
        ε + (δ + localLip L * Real.sqrt δ') ^ 2 / (2 * μ * (n : ℝ)) ∧
      ‖X N - consensusProj (X N)‖ ≤ Real.sqrt δ' := by
  intro γ gap D T_step N X
  have hLg_pos : 0 < globalLip L := globalLip_pos fun i ↦ (hSmooth i).1
  have hX₀_norm : ‖X₀ - consensusProj X₀‖ ≤ Real.sqrt δ' := by
    rw [mem_consensusSubspace_iff.mp hX₀, sub_self, norm_zero]; exact Real.sqrt_nonneg δ'
  obtain ⟨hcons, hrate⟩ := dgdConsensus_invariance_and_rate hSmooth hPL hOracle hW hδ'
    (inv_pos.mpr hLg_pos).le le_rfl hX₀_norm hGopt
    (fun _ ↦ dvd_commSteps τ lam D δ') (fun _ ↦ le_rfl)
  have hγμ_eq : γ * μ = μ / globalLip L := inv_mul_eq_div (globalLip L) μ
  have hrate_div : ∀ k : ℕ, sumObj f (netAvg (X k)) - fStar ≤
      (1 - μ / globalLip L) ^ k * (sumObj f (netAvg X₀) - fStar) +
        (δ + localLip L * Real.sqrt δ') ^ 2 / (2 * μ * (n : ℝ)) := fun k ↦ by
    have hk := hrate k; rw [← hγμ_eq]; exact hk
  have hdecay_N : (1 - μ / globalLip L) ^ N * (sumObj f (netAvg X₀) - fStar) ≤ ε := by
    by_cases hne : ∃ y : E, sumObj f y ≠ fStar
    · obtain ⟨xStar, hxStar⟩ := optSet_nonempty hSmooth.hasLipschitzGrad_sumObj hPL
      exact pow_one_sub_div_mul_le_of_gradSteps_le hLg_pos hPL.pos
        (mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz
          hSmooth.hasLipschitzGrad_sumObj hPL hxStar hne)
        (hPL.sub_nonneg (netAvg X₀)) hε le_rfl
    · push Not at hne; rw [hne (netAvg X₀), sub_self, mul_zero]; exact hε.le
  exact ⟨hcons, hrate_div, by linarith [hrate_div N, hdecay_N], hcons N⟩

end ConsensusStep
end MainTheoremDet

/-! ### 4. Literal Source Consensus Bound and Verified Counterexamples -/

section Erratum1Counterexamples
section PaperBoundDefs
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (L : Fin n → ℝ) (f : Fin n → E → ℝ) (g : Fin n → E → E) (μ fStar δ δ' : ℝ)
  (X₀ : NetSpace n E) (xStar : E)

/-- Literal square-root consensus bound formula `√D` evaluated at `xStar`. -/
noncomputable def paperDetBoundSqrt : ℝ :=
  (globalLip L)⁻¹ * ‖stackedGrad g (consensusLift n xStar)‖ + Real.sqrt δ' +
    ((globalLip L)⁻¹ + 1 / μ) * (δ + localLip L * Real.sqrt δ') +
    (globalLip L)⁻¹ * globalLip L * Real.sqrt ((2 / μ) * (1 - μ / globalLip L) *
      (stackedObj f (consensusProj X₀) - (n : ℝ) * fStar))

/-- Defining formula for `paperDetBoundSqrt`. -/
theorem paperDetBoundSqrt_def : paperDetBoundSqrt L f g μ fStar δ δ' X₀ xStar =
    (globalLip L)⁻¹ * ‖stackedGrad g (consensusLift n xStar)‖ + Real.sqrt δ' +
      ((globalLip L)⁻¹ + 1 / μ) * (δ + localLip L * Real.sqrt δ') +
      (globalLip L)⁻¹ * globalLip L * Real.sqrt ((2 / μ) * (1 - μ / globalLip L) *
        (stackedObj f (consensusProj X₀) - (n : ℝ) * fStar)) := by rfl
/-- Evaluation lemma for `paperDetBoundSqrt`. -/
@[simp, grind =] theorem paperDetBoundSqrt_apply : paperDetBoundSqrt L f g μ fStar δ δ' X₀ xStar =
    (globalLip L)⁻¹ * ‖stackedGrad g (consensusLift n xStar)‖ + Real.sqrt δ' +
      ((globalLip L)⁻¹ + 1 / μ) * (δ + localLip L * Real.sqrt δ') +
      (globalLip L)⁻¹ * globalLip L * Real.sqrt ((2 / μ) * (1 - μ / globalLip L) *
        (stackedObj f (consensusProj X₀) - (n : ℝ) * fStar)) :=
  paperDetBoundSqrt_def L f g μ fStar δ δ' X₀ xStar

/-- Literal squared consensus bound `D = (paperDetBoundSqrt ...)^2` evaluated at `xStar`. -/
noncomputable def paperDetBoundD : ℝ := (paperDetBoundSqrt L f g μ fStar δ δ' X₀ xStar) ^ 2

/-- Defining formula for `paperDetBoundD`. -/
theorem paperDetBoundD_def : paperDetBoundD L f g μ fStar δ δ' X₀ xStar =
    (paperDetBoundSqrt L f g μ fStar δ δ' X₀ xStar) ^ 2 := by rfl
/-- Evaluation lemma for `paperDetBoundD`. -/
@[simp, grind =] theorem paperDetBoundD_apply : paperDetBoundD L f g μ fStar δ δ' X₀ xStar =
    (paperDetBoundSqrt L f g μ fStar δ δ' X₀ xStar) ^ 2 :=
  paperDetBoundD_def L f g μ fStar δ δ' X₀ xStar

end PaperBoundDefs

private noncomputable def lazyTwoNodeMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (3 / 4 : ℝ) else 1 / 4

private lemma kronIdMap_lazyTwoNode_sub_consensusProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Z : NetSpace 2 E) :
    Matrix.kronIdMap lazyTwoNodeMatrix Z - consensusProj Z =
      (1 / 2 : ℝ) • (Z - consensusProj Z) := by
  have hmat : lazyTwoNodeMatrix - Matrix.completeConsensus (Fin 2) =
      (1 / 2 : ℝ) • (1 - Matrix.completeConsensus (Fin 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lazyTwoNodeMatrix, Matrix.completeConsensus_apply] <;> norm_num
  rw [consensusProj_eq_kronIdMap, ← LinearMap.sub_apply, ← Matrix.kronIdMap_sub, hmat,
    Matrix.kronIdMap_smul, Matrix.kronIdMap_sub, Matrix.kronIdMap_id, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply]

private lemma isMixingMatrixSeq_lazyTwoNode :
    IsMixingMatrixSeq (fun _ ↦ (⊤ : SimpleGraph (Fin 2)))
      (fun _ ↦ lazyTwoNodeMatrix) 1 (1 / 2) := by
  have hrow : lazyTwoNodeMatrix *ᵥ 1 = 1 := by
    ext i; fin_cases i <;>
      simp [lazyTwoNodeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hcol : 1 ᵥ* lazyTwoNodeMatrix = 1 := by
    ext j; fin_cases j <;>
      simp [lazyTwoNodeMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  refine ⟨Nat.zero_lt_one, by norm_num, by norm_num,
    fun _ _ _ hij hnadj ↦ False.elim (hnadj hij), fun _ ↦ hrow, fun _ ↦ hcol, fun k _ x ↦ ?_⟩
  rw [show windowProd (fun _ ↦ lazyTwoNodeMatrix) k 1 = lazyTwoNodeMatrix by
    simp [windowProd_def, Matrix.transitionProd_succ], kronIdMap_lazyTwoNode_sub_consensusProj,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith

private lemma consensusRun_lazyTwoNode_sub_consensusProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t₀ T : ℕ) (Z : NetSpace 2 E) :
    consensusRun (fun _ ↦ lazyTwoNodeMatrix) t₀ T Z - consensusProj Z =
      ((1 / 2 : ℝ) ^ T) • (Z - consensusProj Z) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hproj := consensusProj_consensusRun isMixingMatrixSeq_lazyTwoNode.one_vecMul t₀ T Z
    rw [consensusRun_succ, ← hproj, kronIdMap_lazyTwoNode_sub_consensusProj, hproj, ih,
      smul_smul, pow_succ']

private lemma gt_sqrt_one_step_of_lazyTwoNode {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (D : ℝ) {gTil : NetSpace 2 E → NetSpace 2 E} {γ : ℝ}
    {X₀ : NetSpace 2 E} (hD₀ : 0 < D) (hD : D ≤ 16)
    (hZ : 64 < ‖dgdConsensusPreStep (fun _ ↦ lazyTwoNodeMatrix) gTil γ
        (fun _ ↦ commSteps 1 (1 / 2) D 1) X₀ 0 -
      consensusProj (dgdConsensusPreStep (fun _ ↦ lazyTwoNodeMatrix) gTil γ
        (fun _ ↦ commSteps 1 (1 / 2) D 1) X₀ 0)‖ ^ 2) :
    let T_step := commSteps 1 (1 / 2) D 1
    let X := dgdConsensus (fun _ ↦ lazyTwoNodeMatrix) gTil γ (fun _ ↦ T_step) X₀
    Real.sqrt 1 < ‖X 1 - consensusProj (X 1)‖ := by
  intro T_step X
  have hT_le : T_step ≤ 3 := by
    dsimp only [T_step]; rw [commSteps_def, one_mul]; refine Nat.ceil_le.mpr ?_
    rw [show (1 : ℝ) / (2 * (1 / 2)) = 1 by norm_num, one_mul, div_one]
    rw [Real.log_le_iff_le_exp hD₀]
    have h1 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
    have h3 : (9 / 8 : ℝ) ^ 24 ≤ Real.exp 3 :=
      (pow_le_pow_left₀ (by positivity) h1 24).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
    exact hD.trans ((by norm_num : (16 : ℝ) ≤ (9 / 8 : ℝ) ^ 24).trans h3)
  dsimp only [X]; rw [Real.sqrt_one, dgdConsensus_preStep,
    consensusProj_consensusRun isMixingMatrixSeq_lazyTwoNode.one_vecMul,
    consensusRun_lazyTwoNode_sub_consensusProj, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpow : (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) ^ T_step := by
    rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 by norm_num]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) hT_le
  have hZ_gt : (8 : ℝ) < ‖dgdConsensusPreStep (fun _ ↦ lazyTwoNodeMatrix) gTil γ
      (fun _ ↦ T_step) X₀ 0 - consensusProj (dgdConsensusPreStep (fun _ ↦ lazyTwoNodeMatrix)
        gTil γ (fun _ ↦ T_step) X₀ 0)‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by norm_num; exact hZ)
  nlinarith

private lemma hasLipschitzGrad_quad_real {a : ℝ} (ha : 0 ≤ a) :
    TauCeti.HasLipschitzGrad a (fun x : ℝ ↦ (a / 2) * x ^ 2) (fun x : ℝ ↦ a * x) := by
  refine ⟨ha, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hbase := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_mul a
    have hfun : (fun z : ℝ ↦ a * (‖z‖ ^ 2 / 2)) = fun z : ℝ ↦ (a / 2) * z ^ 2 := by
      ext z; rw [Real.norm_eq_abs, sq_abs]; ring
    change HasFDerivAt (fun z : ℝ ↦ a * (‖z‖ ^ 2 / 2)) _ x at hbase; rw [hfun] at hbase
    exact hbase.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp; ring)
  · rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha, ← Real.norm_eq_abs]

/-- **Counterexample 1 (missing `k = 0` exponent in `paperDetBoundD`):**
for `n = 2`, `E = ℝ`, `L = ![3, 1]` (`L_g = 2`, `μ = 2`), `1 - μ / L_g = 0` collapses the initial
gap in `paperDetBoundD` (`D = 16`), while `‖Z^1 - consensusProj Z^1‖^2 = 5000` and `X^N` fails
`‖X^N - consensusProj X^N‖ ≤ √δ'`. -/
theorem erratum1_counterexample_k0 :
    ∃ (L : Fin 2 → ℝ) (f : Fin 2 → ℝ → ℝ) (g : Fin 2 → ℝ → ℝ)
      (G : ℕ → SimpleGraph (Fin 2)) (W : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (X₀ : NetSpace 2 ℝ),
      let γ := (globalLip L)⁻¹; let D := paperDetBoundD L f g 2 0 0 1 X₀ 0
      let T_step := commSteps 1 (1 / 2) D 1
      let N := gradSteps (globalLip L) 2 (sumObj f (netAvg X₀) - 0) 5000
      let X := dgdConsensus W (stackedGrad g) γ (fun _ ↦ T_step) X₀
      let Z₁ := dgdConsensusPreStep W (stackedGrad g) γ (fun _ ↦ T_step) X₀ 0
      IsLocalSmoothFamily L f g ∧ TauCeti.IsPolyakLojasiewicz 2 0 (sumObj f) (sumGrad g) ∧
        IsDetBiasedOracle 0 (stackedGrad g) (stackedGrad g) ∧ IsMixingMatrixSeq G W 1 (1 / 2) ∧
        X₀ ∈ consensusSubspace 2 ℝ ∧ optSet (sumObj f) 0 = {(0 : ℝ)} ∧
        D = 16 ∧ ‖Z₁ - consensusProj Z₁‖ ^ 2 = 5000 ∧
        Real.sqrt 1 < ‖X 1 - consensusProj (X 1)‖ ∧
        Real.sqrt 1 < ‖X N - consensusProj (X N)‖ := by
  let L : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 1
  let f : Fin 2 → ℝ → ℝ := fun i x ↦ (L i / 2) * x ^ 2
  let g : Fin 2 → ℝ → ℝ := fun i x ↦ L i * x
  let X₀ : NetSpace 2 ℝ := consensusLift 2 (100 : ℝ)
  have hSmooth : IsLocalSmoothFamily L f g := fun i ↦ by
    fin_cases i <;> exact ⟨by norm_num [L], hasLipschitzGrad_quad_real (by norm_num [L])⟩
  have hLg : globalLip L = 2 := by simp [globalLip_apply, L, Fin.sum_univ_two]; norm_num
  have hLl : localLip L = 3 := le_antisymm
    (by rw [localLip_le_iff]; intro i; fin_cases i <;> norm_num [L]) (le_localLip L 0)
  have hsum_f : ∀ x : ℝ, sumObj f x = x ^ 2 := fun x ↦ by
    simp [sumObj_apply, f, L, Fin.sum_univ_two]; ring
  have hsum_g : ∀ x : ℝ, sumGrad g x = 2 * x := fun x ↦ by
    simp [sumGrad_apply, g, L, Fin.sum_univ_two]; ring
  have hPL : TauCeti.IsPolyakLojasiewicz 2 0 (sumObj f) (sumGrad g) :=
    ⟨two_pos, fun x ↦ ⟨by rw [hsum_f]; positivity, by
      rw [hsum_f, hsum_g, Real.norm_eq_abs, sq_abs]; ring_nf; exact le_rfl⟩⟩
  have hopt : optSet (sumObj f) 0 = {(0 : ℝ)} := by
    ext x; rw [mem_optSet_iff, mem_singleton_iff, hsum_f]; exact sq_eq_zero_iff
  have hgrad0 : stackedGrad g (consensusLift 2 (0 : ℝ)) = 0 := by ext i; simp [g]
  have hD : paperDetBoundD L f g 2 0 0 1 X₀ 0 = 16 := by
    rw [paperDetBoundD_apply, paperDetBoundSqrt_apply, hLg, hLl, hgrad0, norm_zero, Real.sqrt_one]
    rw [show (2 : ℝ) / 2 * (1 - 2 / 2) * (stackedObj f (consensusProj X₀) - (2 : ℕ) * 0) = 0
      by ring, Real.sqrt_zero]; norm_num
  refine ⟨L, f, g, fun _ ↦ ⊤, fun _ ↦ lazyTwoNodeMatrix, X₀, hSmooth, hPL,
    ⟨le_rfl, fun _ ↦ by simp⟩, isMixingMatrixSeq_lazyTwoNode,
    consensusLift_mem_consensusSubspace 100, hopt, hD, ?_⟩
  set T_step := commSteps 1 (1 / 2) (paperDetBoundD L f g 2 0 0 1 X₀ 0) 1
  set Z₁ := dgdConsensusPreStep (fun _ ↦ lazyTwoNodeMatrix) (stackedGrad g) (globalLip L)⁻¹
    (fun _ ↦ T_step) X₀ 0
  have havgZ : netAvg Z₁ = 0 := by
    rw [show Z₁ = X₀ - (globalLip L)⁻¹ • stackedGrad g X₀ from rfl, netAvg_sub, netAvg_smul,
      show X₀ = consensusLift 2 (100 : ℝ) from rfl, netAvg_consensusLift,
      netAvg_stackedGrad_consensusLift, hLg, hsum_g]; norm_num
  have hZ₁_val : ∀ i : Fin 2, (Z₁ - consensusProj Z₁) i = if i = 0 then -50 else 50 := fun i ↦ by
    rw [PiLp.sub_apply, consensusProj_apply, havgZ]; dsimp only [Z₁]
    rw [dgdConsensusPreStep_apply, dgdConsensus_zero, hLg]
    fin_cases i <;> simp [X₀, g, L] <;> norm_num
  have hZ₁_sq : ‖Z₁ - consensusProj Z₁‖ ^ 2 = 5000 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hZ₁_val 0, hZ₁_val 1]; simp; norm_num
  have hX1_gt := gt_sqrt_one_step_of_lazyTwoNode (paperDetBoundD L f g 2 0 0 1 X₀ 0)
    (by rw [hD]; norm_num) (by rw [hD]) (by rw [hZ₁_sq]; norm_num)
  have hN_eq : gradSteps (globalLip L) 2 (sumObj f (netAvg X₀) - 0) 5000 = 1 := by
    rw [gradSteps_def, hLg, show netAvg X₀ = 100 from netAvg_consensusLift 100, hsum_f]
    rw [show (2 : ℝ) / 2 * Real.log ((100 ^ 2 - 0) / 5000) = Real.log 2 by norm_num]
    refine (Nat.ceil_eq_iff one_ne_zero).mpr ⟨by simpa using Real.log_pos (by norm_num), ?_⟩
    rw [Nat.cast_one, Real.log_le_iff_le_exp two_pos]; linarith [Real.add_one_le_exp (1 : ℝ)]
  exact ⟨hZ₁_sq, hX1_gt, by rwa [hN_eq]⟩

/-- **Counterexample 2 (`stackedGrad` is not `globalLip`-Lipschitz on `consensusSubspace`):**
for `n = 2`, `E = ℝ`, `L = ![3, 1]`, `X₁ = (1, 1)` and `X₀ = (0, 0)` violate `globalLip L`. -/
theorem erratum1_counterexample_lip_on_consensus :
    ∃ (L : Fin 2 → ℝ) (f : Fin 2 → ℝ → ℝ) (g : Fin 2 → ℝ → ℝ),
      let X₁ := consensusLift 2 (1 : ℝ); let X₀ := consensusLift 2 (0 : ℝ)
      IsLocalSmoothFamily L f g ∧ X₁ ∈ consensusSubspace 2 ℝ ∧ X₀ ∈ consensusSubspace 2 ℝ ∧
        globalLip L * ‖X₁ - X₀‖ < ‖stackedGrad g X₁ - stackedGrad g X₀‖ := by
  let L : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 1
  let f : Fin 2 → ℝ → ℝ := fun i x ↦ (L i / 2) * x ^ 2
  let g : Fin 2 → ℝ → ℝ := fun i x ↦ L i * x
  have hSmooth : IsLocalSmoothFamily L f g := fun i ↦ by
    fin_cases i <;> exact ⟨by norm_num [L], hasLipschitzGrad_quad_real (by norm_num [L])⟩
  refine ⟨L, f, g, hSmooth, consensusLift_mem_consensusSubspace 1,
    consensusLift_mem_consensusSubspace 0, ?_⟩
  have hLg : globalLip L = 2 := by simp [globalLip_apply, L, Fin.sum_univ_two]; norm_num
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [mul_pow, hLg, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
    Fin.sum_univ_two]; simp [g, L]; norm_num

private lemma hasLipschitzGrad_saddleQuad :
    TauCeti.HasLipschitzGrad 1 (fun x : NodeVec 2 ↦ (x 0 ^ 2 - x 1 ^ 2) / 2)
      (fun x : NodeVec 2 ↦ WithLp.toLp 2 ![x 0, -x 1]) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · let p0 : NodeVec 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p1 : NodeVec 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    have h0 := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x 0)).comp x p0.hasFDerivAt
    have hd := h0.sub
      ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x 1)).comp x p1.hasFDerivAt)
    have hfun : (fun z : NodeVec 2 ↦ ‖p0 z‖ ^ 2 / 2 - ‖p1 z‖ ^ 2 / 2) =
        fun z : NodeVec 2 ↦ (z 0 ^ 2 - z 1 ^ 2) / 2 := by
      ext z; simp [p0, p1, Real.norm_eq_abs, sq_abs]; ring
    change HasFDerivAt (fun z : NodeVec 2 ↦ ‖p0 z‖ ^ 2 / 2 - ‖p1 z‖ ^ 2 / 2) _ x at hd
    rw [hfun] at hd
    exact hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp [p0, p1, PiLp.inner_apply, Fin.sum_univ_two]; ring)
  · refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_one (norm_nonneg _))
    rw [one_mul, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]; ring_nf; exact le_rfl

/-- **Counterexample 3 (non-singleton optimal set in `paperDetBoundD`):**
for `n = 2`, `E = NodeVec 2`, both `(0, 0)` and `X̄₀ = (0, 100)` lie in `optSet (sumObj f) 0`;
`paperDetBoundD` at `(0, 0)` gives `D = 9`, while `‖Z^1 - consensusProj Z^1‖^2 = 20000` and
`‖X^1 - consensusProj X^1‖ > √δ'`. -/
theorem erratum1_counterexample_nonsingleton_optSet :
    ∃ (L : Fin 2 → ℝ) (f : Fin 2 → NodeVec 2 → ℝ) (g : Fin 2 → NodeVec 2 → NodeVec 2)
      (G : ℕ → SimpleGraph (Fin 2)) (W : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (X₀ : NetSpace 2 (NodeVec 2)),
      let γ := (globalLip L)⁻¹; let D := paperDetBoundD L f g 1 0 0 1 X₀ 0
      let T_step := commSteps 1 (1 / 2) D 1
      let X := dgdConsensus W (stackedGrad g) γ (fun _ ↦ T_step) X₀
      let Z₁ := dgdConsensusPreStep W (stackedGrad g) γ (fun _ ↦ T_step) X₀ 0
      IsLocalSmoothFamily L f g ∧ TauCeti.IsPolyakLojasiewicz 1 0 (sumObj f) (sumGrad g) ∧
        IsDetBiasedOracle 0 (stackedGrad g) (stackedGrad g) ∧ IsMixingMatrixSeq G W 1 (1 / 2) ∧
        X₀ ∈ consensusSubspace 2 (NodeVec 2) ∧ (0 : NodeVec 2) ∈ optSet (sumObj f) 0 ∧
        netAvg X₀ ∈ optSet (sumObj f) 0 ∧ D = 9 ∧ ‖Z₁ - consensusProj Z₁‖ ^ 2 = 20000 ∧
        Real.sqrt 1 < ‖X 1 - consensusProj (X 1)‖ := by
  let L : Fin 2 → ℝ := fun _ ↦ 1
  let f : Fin 2 → NodeVec 2 → ℝ := fun i x ↦
    if i = 0 then ‖x‖ ^ 2 / 2 else (x 0 ^ 2 - x 1 ^ 2) / 2
  let g : Fin 2 → NodeVec 2 → NodeVec 2 := fun i x ↦
    if i = 0 then x else WithLp.toLp 2 ![x 0, -x 1]
  let x₀ : NodeVec 2 := WithLp.toLp 2 ![0, 100]
  let X₀ : NetSpace 2 (NodeVec 2) := consensusLift 2 x₀
  have hSmooth : IsLocalSmoothFamily L f g := fun i ↦ by
    fin_cases i
    · exact ⟨zero_lt_one, TauCeti.hasLipschitzGrad_half_norm_sq⟩
    · exact ⟨zero_lt_one, hasLipschitzGrad_saddleQuad⟩
  have hLg : globalLip L = 1 := by simp [globalLip_apply, L]
  have hLl : localLip L = 1 :=
    le_antisymm (by rw [localLip_le_iff]; intro _; exact le_rfl) (le_localLip L 0)
  have hsum_f : ∀ x : NodeVec 2, sumObj f x = x 0 ^ 2 / 2 := fun x ↦ by
    simp [sumObj_apply, f, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    ring
  have hsum_g : ∀ x : NodeVec 2, sumGrad g x = WithLp.toLp 2 ![x 0, 0] := fun x ↦ by
    ext j; fin_cases j <;> simp [sumGrad_apply, g, Fin.sum_univ_two]; ring
  have hPL : TauCeti.IsPolyakLojasiewicz 1 0 (sumObj f) (sumGrad g) :=
    ⟨zero_lt_one, fun x ↦ ⟨by rw [hsum_f]; positivity, by
      rw [hsum_f, hsum_g, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]; ring_nf; exact le_rfl⟩⟩
  have hxStar_opt : (0 : NodeVec 2) ∈ optSet (sumObj f) 0 := by rw [mem_optSet_iff, hsum_f]; simp
  have hx₀_opt : netAvg X₀ ∈ optSet (sumObj f) 0 := by
    rw [show netAvg X₀ = x₀ from netAvg_consensusLift x₀, mem_optSet_iff, hsum_f]; simp [x₀]
  have hgrad0 : stackedGrad g (consensusLift 2 (0 : NodeVec 2)) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g]
  have hD : paperDetBoundD L f g 1 0 0 1 X₀ 0 = 9 := by
    rw [paperDetBoundD_apply, paperDetBoundSqrt_apply, hLg, hLl, hgrad0, norm_zero, Real.sqrt_one,
      stackedObj_consensusProj, mem_optSet_iff.mp hx₀_opt]; norm_num
  refine ⟨L, f, g, fun _ ↦ ⊤, fun _ ↦ lazyTwoNodeMatrix, X₀, hSmooth, hPL,
    ⟨le_rfl, fun _ ↦ by simp⟩, isMixingMatrixSeq_lazyTwoNode,
    consensusLift_mem_consensusSubspace x₀, hxStar_opt, hx₀_opt, hD, ?_⟩
  set T_step := commSteps 1 (1 / 2) (paperDetBoundD L f g 1 0 0 1 X₀ 0) 1
  set Z₁ := dgdConsensusPreStep (fun _ ↦ lazyTwoNodeMatrix) (stackedGrad g) (globalLip L)⁻¹
    (fun _ ↦ T_step) X₀ 0
  have havgZ : netAvg Z₁ = x₀ := by
    have hg_avg : netAvg (stackedGrad g X₀) = 0 := by
      rw [show X₀ = consensusLift 2 x₀ from rfl, netAvg_stackedGrad_consensusLift, hsum_g]
      ext j; fin_cases j <;> simp [x₀]
    rw [show Z₁ = X₀ - (globalLip L)⁻¹ • stackedGrad g X₀ from rfl, netAvg_sub, netAvg_smul,
      hg_avg, smul_zero, sub_zero, netAvg_consensusLift]
  have hZ₁_coord : ∀ i j : Fin 2,
      (Z₁ - consensusProj Z₁) i j = if j = 0 then 0 else if i = 0 then -100 else 100 := by
    intro i j; rw [PiLp.sub_apply, consensusProj_apply, havgZ]; dsimp only [Z₁]
    rw [dgdConsensusPreStep_apply, dgdConsensus_zero, hLg]
    fin_cases i <;> fin_cases j <;> simp [X₀, x₀, g]
  have hZ₁_sq : ‖Z₁ - consensusProj Z₁‖ ^ 2 = 20000 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hZ₁_coord, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs]; norm_num
  exact ⟨hZ₁_sq, gt_sqrt_one_step_of_lazyTwoNode (paperDetBoundD L f g 1 0 0 1 X₀ 0)
    (by rw [hD]; norm_num) (by rw [hD]; norm_num) (by rw [hZ₁_sq]; norm_num)⟩

end Erratum1Counterexamples

end Papers.arxiv_2210_03810
