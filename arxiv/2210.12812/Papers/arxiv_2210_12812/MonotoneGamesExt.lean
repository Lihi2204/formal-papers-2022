module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarath Pattathil, Kaiqing Zhang, Asuman
   Ozdaglar, "Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with
   Parameter Convergence", arXiv:2210.12812v1, https://arxiv.org/abs/2210.12812. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2210_12812.MonotoneGamesCore

/-!
# Unregularized $\varepsilon$-NE, Proximal Point, Extragradient, and Linear FA for Monotone Games

Formalization of Corollary 5.5 and Appendices D.4–D.7 of Pattathil, Zhang, and Ozdaglar,
*Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with Parameter Convergence*
(`arXiv:2210.12812v1`):

* **Unregularized $\varepsilon$-Nash equilibrium guarantee** (Corollary 5.5, `General_Monotone.tex`
  lines 160–172, Appendix D.4): direct unilateral-gap decomposition around the regularized Nash
  equilibrium using only Assumption 5.1 (`IsPseudoGradientOn`, `IsMonotonePseudoGrad`,
  `IsSmoothPseudoGrad`) and avoiding both the non-Lipschitzness of Shannon entropy at the simplex
  boundary and any unstated Lipschitz assumption on `f_i` across opponents' strategies `g_{-i}`.
* **Proximal Point NPG** (Algorithm 4 / Theorem D.6, `Appendix.tex` lines 1021–1044):
  existence and uniqueness of every implicit proximal step for all $\eta \ge 0$, and
  linear KL and parameter convergence for all $0 < \eta\tau < 1$.
* **Extragradient NPG** (Algorithm 5 / Theorem D.7, `Appendix.tex` lines 1158–1190):
  linear KL and parameter convergence across the full stepsize range
  $0 < \eta < 1 / (2 N L + \tau)$.
* **Log-linear function approximation** (Lemma D.8 and Corollary D.9, `Appendix.tex` lines
  1263–1282): equivalence via the orthogonal projection matrix $\Psi$, existence and uniqueness of
  the finite-parameter regularized in-class NE, linear policy and parameter convergence of FA
  Optimistic NPG with explicit feature-matrix left-inverse norm factor, and small-$\tau$
  convergence to an unregularized $\varepsilon$-in-class NE.

## Main declarations

* `nikaidoIsodaRegretOn_le_of_regNE_of_smooth`, `IsLipschitzCosts`, `unilateral_gap_le_of_regNE`,
  `nikaidoIsodaRegretOn_le_of_regNE`, `cor_small_tau_N_player`: unregularized $\varepsilon$-NE and
  duality-gap guarantees.
* `IsPPMonotoneTrajectory`, `existsUnique_ppMonotoneStep`, `exists_isPPMonotoneTrajectory`,
  `prop_pp_conv_mono`: Proximal Point NPG well-posedness and linear convergence.
* `egMonotonePair`, `egMonotoneTheta`, `egMonotoneThetaBar`, `egMonotonePolicy`,
  `egMonotonePolicyBar`, `egMonotone_kl_decay`, `thm_eg_conv_mono`: Extragradient NPG.
* `faFeatureMatrix`, `faPolicy`, `faSimplex`, `faPsiMatrix`, `faPTildeMatrix`, `faLeftInvMatrix`,
  `faInducedCost`, `faInducedPseudoGrad`, `lemma_func_approx_monotone`,
  `exists_faPolicySpaceNE_unreg`, `faOgdaMonotonePair`, `faOgdaMonotoneTheta`,
  `faOgdaMonotonePolicy`, `cor_fa_ogda_monotone_conv`, `cor_fa_small_tau_N_player`:
  linear function approximation.

## Source correspondence

`General_Monotone.tex` (Corollary 5.5) and `Appendix.tex` (Appendices D.4–D.7).

## Formalization Notes

* In Corollary 5.5 (`Appendix.tex` lines 992–994), the proof asserts that `f_i^τ` is Lipschitz on
  `Δ^N` because it is continuous on a compact domain; this fails for `-τ H` near the simplex
  boundary, and Assumption 5.1 (`General_Monotone.tex` lines 16–24) only bounds the partial
  gradients `F_i = ∂f_i/∂g_i` without implying Lipschitzness of `f_i` in `g_{-i}`.
  `unilateral_gap_le_of_regNE_of_smooth`, `cor_small_tau_N_player`, and `cor_fa_small_tau_N_player`
  avoid both gaps via a cross-player difference / mean-value decomposition using only
  Assumption 5.1.
* In Theorem D.6 and Theorem D.7 (`Appendix.tex` lines 1040 and 1187), `V_0` prints
  `‖θ^t - θ⋆‖²` in place of `‖θ^0 - θ⋆‖²`; `prop_pp_conv_mono` and `thm_eg_conv_mono` prove the
  mathematically valid bound with `θ^0`.
* In Lemma D.8 (`Appendix.tex` line 1265), a finite-parameter unregularized in-class NE (`τ = 0`)
  need not exist when every equilibrium lies on the simplex boundary; `lemma_func_approx_monotone`
  proves finite-parameter existence for `τ > 0` while `exists_faPolicySpaceNE_unreg` proves
  policy-space existence in `\tilde{\Delta}^N` for `τ = 0`.
-/

public section

open Filter Set Topology ProbabilityTheory InformationTheory GameTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2210_12812

/-! ### 1. Corollary 5.5 (`General_Monotone.tex:160–172`): unregularized `ε`-NE and duality gap -/

section SmallTau
variable {ι A : Type*} [Fintype ι] [Fintype A]

/-- Aggregate Nikaido–Isoda duality gap bound (`Appendix.tex`, eqs. (D.54)–(D.55)) around a
regularized Nash equilibrium using only `IsPseudoGradientOn` and `IsSmoothPseudoGrad`. -/
theorem nikaidoIsodaRegretOn_le_of_regNE_of_smooth [Nonempty A] [DecidableEq ι]
    {f : ι → (ι → A → ℝ) → ℝ} {F : (ι → A → ℝ) → (ι → A → ℝ)} {L τ : ℝ}
    (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (hgrad : IsPseudoGradientOn f F) (hsmooth : IsSmoothPseudoGrad L F)
    {zStar z : ι → A → ℝ} (hne : IsMonotoneGameNE (entrRegCost f τ) zStar)
    (hz : IsProfileProbDist z) (hsupp : ∀ i a, z i a = 0 → zStar i a = 0) :
    GameTheory.nikaidoIsodaRegretOn (fun _ ↦ {p : A → ℝ | IsProbDist p}) (fun i w ↦ -f i w) z ≤
      (Fintype.card ι : ℝ) *
        (monotoneGradBound F L * Real.sqrt (2 * profileKL zStar z) +
          τ * Real.log (Fintype.card A)) := by
  rw [GameTheory.nikaidoIsodaRegretOn_def]
  refine csSup_le ⟨GameTheory.nikaidoIsoda (fun i w ↦ -f i w) z z, z, fun i _ ↦ hz i, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  simp only [GameTheory.nikaidoIsoda_apply]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq <| by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simpa [sub_neg_eq_add, add_comm (-f i _), sub_eq_add_neg] using
    unilateral_gap_le_of_regNE_of_smooth hL hτ hgrad hsmooth hne hz hsupp i (hy i trivial)

/-- Each player's cost `f_i` is `M`-Lipschitz on the product simplex `Δ^N` with respect to the
product Euclidean distance `√(profileL2NormSq (z - z'))`. -/
@[expose] def IsLipschitzCosts (M : ℝ) (f : ι → (ι → A → ℝ) → ℝ) : Prop :=
  ∀ i z z', IsProfileProbDist z → IsProfileProbDist z' →
    |f i z - f i z'| ≤ M * Real.sqrt (profileL2NormSq (z - z'))

/-- **Direct unilateral deviation bound around a regularized NE** under an explicit Lipschitz
cost hypothesis `IsLipschitzCosts M f`: every player's unregularized unilateral regret is bounded
by `2 M √(2 KL(z⋆ ‖ z)) + τ log |A|` (avoiding any Lipschitz claim on Shannon entropy). -/
theorem unilateral_gap_le_of_regNE [DecidableEq ι]
    {f : ι → (ι → A → ℝ) → ℝ} {M τ : ℝ} (hM : 0 ≤ M) (hτ : 0 ≤ τ)
    (hlip : IsLipschitzCosts M f) {zStar z : ι → A → ℝ}
    (hne : IsMonotoneGameNE (entrRegCost f τ) zStar) (hz : IsProfileProbDist z)
    (hsupp : ∀ i a, z i a = 0 → zStar i a = 0) (i : ι) {g : A → ℝ} (hg : IsProbDist g) :
    f i z - f i (Function.update z i g) ≤
      2 * M * Real.sqrt (2 * profileKL zStar z) + τ * Real.log (Fintype.card A) := by
  have hzStar : IsProfileProbDist zStar := (isMonotoneGameNE_iff.mp hne).1
  have hpin : profileL2NormSq (zStar - z) ≤ 2 * profileKL zStar z := by
    rw [profileL2NormSq_sub_eq_sum_l2Dist_sq]
    exact sum_l2Dist_sq_le_two_mul_profileKL hzStar hz hsupp
  have h1 : f i z - f i zStar ≤ M * Real.sqrt (2 * profileKL zStar z) :=
    (le_abs_self _).trans ((hlip i z zStar hz hzStar).trans (by
      rw [profileL2NormSq_sub_comm]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpin) hM))
  have h2 : f i zStar - f i (Function.update zStar i g) ≤ τ * Real.log (Fintype.card A) := by
    have hopt := (isMonotoneGameNE_iff.mp hne).2 i g hg
    simp only [entrRegCost_apply, Function.update_self] at hopt
    nlinarith [shannonEntropy_le_log_card (hzStar i), shannonEntropy_nonneg hg]
  have hupd_prob : ∀ w, IsProfileProbDist w → IsProfileProbDist (Function.update w i g) :=
    fun w hw j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hg
      · simpa [Function.update_of_ne hji] using hw j
  have hnorm_upd : profileL2NormSq (Function.update zStar i g - Function.update z i g) ≤
      profileL2NormSq (zStar - z) := Finset.sum_le_sum fun j _ ↦ by
    by_cases hji : j = i <;> [subst hji; skip] <;> simp [Function.update_of_ne, *, l2NormSq_nonneg]
  have h3 : f i (Function.update zStar i g) - f i (Function.update z i g) ≤
      M * Real.sqrt (2 * profileKL zStar z) :=
    (le_abs_self _).trans ((hlip i _ _ (hupd_prob zStar hzStar) (hupd_prob z hz)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hnorm_upd.trans hpin)) hM))
  linarith

/-- Aggregate Nikaido–Isoda duality gap bound under an explicit Lipschitz cost hypothesis. -/
theorem nikaidoIsodaRegretOn_le_of_regNE [DecidableEq ι]
    {f : ι → (ι → A → ℝ) → ℝ} {M τ : ℝ} (hM : 0 ≤ M) (hτ : 0 ≤ τ)
    (hlip : IsLipschitzCosts M f) {zStar z : ι → A → ℝ}
    (hne : IsMonotoneGameNE (entrRegCost f τ) zStar) (hz : IsProfileProbDist z)
    (hsupp : ∀ i a, z i a = 0 → zStar i a = 0) :
    GameTheory.nikaidoIsodaRegretOn (fun _ ↦ {p : A → ℝ | IsProbDist p}) (fun i w ↦ -f i w) z ≤
      (Fintype.card ι : ℝ) *
        (2 * M * Real.sqrt (2 * profileKL zStar z) + τ * Real.log (Fintype.card A)) := by
  rw [GameTheory.nikaidoIsodaRegretOn_def]
  refine csSup_le ⟨GameTheory.nikaidoIsoda (fun i w ↦ -f i w) z z, z, fun i _ ↦ hz i, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  simp only [GameTheory.nikaidoIsoda_apply]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq <| by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simpa [sub_neg_eq_add, add_comm (-f i _), sub_eq_add_neg] using
    unilateral_gap_le_of_regNE hM hτ hlip hne hz hsupp i (hy i trivial)

/-- **Corollary 5.5** (`General_Monotone.tex`, lines 160–172):
running Optimistic NPG (Algorithm 3) from `θ_0 = 0` with regularization parameter
`τ = ε / (4 N log |A|)` for `T ≥ (1 / (η τ)) log (8 (monotoneGradBound F L)² N log |A| / ε²)`
iterations (i.e. `T = O((N log |A| / (η ε)) log(1 / ε))`) produces an `ε`-Nash equilibrium (and
`ε`-in-class NE) of the unregularized game (`General_Monotone.tex` eq. (5.1)), using only
Assumption 5.1 (`IsPseudoGradientOn`, `IsMonotonePseudoGrad`, `IsSmoothPseudoGrad`). -/
theorem cor_small_tau_N_player [Nonempty ι] [Nontrivial A] [DecidableEq ι]
    {f : ι → (ι → A → ℝ) → ℝ} {F : (ι → A → ℝ) → (ι → A → ℝ)} {L ε η : ℝ}
    (hL : 0 ≤ L) (hε : 0 < ε)
    (hgrad : IsPseudoGradientOn f F) (hmono : IsMonotonePseudoGrad F)
    (hsmooth : IsSmoothPseudoGrad L F)
    (hη : 0 < η)
    (hstep_sz : η < 1 / (2 * ((Fintype.card ι : ℝ) + 4) * L +
      2 * (ε / (4 * (Fintype.card ι : ℝ) * Real.log (Fintype.card A)))))
    {T : ℕ}
    (hT : (1 / (η * (ε / (4 * (Fintype.card ι : ℝ) * Real.log (Fintype.card A))))) *
        Real.log (8 * (monotoneGradBound F L) ^ 2 * (Fintype.card ι : ℝ) *
          Real.log (Fintype.card A) / ε ^ 2) ≤
      (T : ℝ)) :
    let τ := ε / (4 * (Fintype.card ι : ℝ) * Real.log (Fintype.card A))
    IsMonotoneGameEpsNE f ε (ogdaMonotonePolicy F η τ 0 0 T) ∧
      IsInClassEpsNE f (fun _ ↦ softmax) ε (ogdaMonotoneTheta F η τ 0 0 T) := by
  intro τ
  set B : ℝ := monotoneGradBound F L
  have hB : 0 < B := monotoneGradBound_pos F hL
  set N : ℝ := (Fintype.card ι : ℝ)
  set logA : ℝ := Real.log (Fintype.card A)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hlogA_pos : 0 < logA := Real.log_pos (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  obtain ⟨zStar, hne_reg, hsm, -, -⟩ :=
    lemma_optimal_solution_N_player hL hτ_pos hgrad hmono hsmooth
  have hzStar : IsProfileProbDist zStar := (isMonotoneGameNE_iff.mp hne_reg).1
  have hkl_dec := (ogdaMonotone_kl_decay hL hτ_pos hη hstep_sz hmono hsmooth hzStar hsm 0 T).1
  have hkl0_le : profileKL zStar (ogdaMonotonePolicy F η τ 0 0 0) ≤ N * logA := by
    have hz0 : ogdaMonotonePolicy F η τ 0 0 0 = fun _ _ ↦ (Fintype.card A : ℝ)⁻¹ := by
      ext i a; simp [ogdaMonotonePolicy_apply]
    rw [hz0, profileKL_def]
    exact (Finset.sum_le_sum fun i _ ↦ discreteKLDiv_uniform_right_le (hzStar i)).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hητ_pos : 0 < η * τ := mul_pos hη hτ_pos
  have hητ_lt1 : η * τ < 1 := by
    have h1 := (lt_div_iff₀ (show 0 < 2 * (N + 4) * L + 2 * τ by nlinarith)).mp hstep_sz
    nlinarith [mul_nonneg hη.le hL]
  have hpow_le : (1 - η * τ) ^ T ≤ Real.exp (-(η * τ * (T : ℝ))) := by
    calc (1 - η * τ) ^ T ≤ Real.exp (-(η * τ)) ^ T :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(η * τ))]) T
      _ = Real.exp (-(η * τ * (T : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
  have harg_pos : 0 < 8 * B ^ 2 * N * logA / ε ^ 2 := by positivity
  have hexp_le : Real.exp (-(η * τ * (T : ℝ))) ≤ ε ^ 2 / (8 * B ^ 2 * N * logA) := by
    have hmul : Real.log (8 * B ^ 2 * N * logA / ε ^ 2) ≤ η * τ * (T : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hT hητ_pos.le
      rwa [one_div, ← mul_assoc, mul_inv_cancel₀ hητ_pos.ne', one_mul] at h1
    calc Real.exp (-(η * τ * (T : ℝ))) ≤ Real.exp (-Real.log (8 * B ^ 2 * N * logA / ε ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = ε ^ 2 / (8 * B ^ 2 * N * logA) := by
          rw [Real.exp_neg, Real.exp_log harg_pos, inv_div]
  have hklT_le : profileKL zStar (ogdaMonotonePolicy F η τ 0 0 T) ≤ ε ^ 2 / (8 * B ^ 2) :=
    calc profileKL zStar (ogdaMonotonePolicy F η τ 0 0 T)
        ≤ (1 - η * τ) ^ T * profileKL zStar (ogdaMonotonePolicy F η τ 0 0 0) := hkl_dec
      _ ≤ Real.exp (-(η * τ * (T : ℝ))) * (N * logA) := mul_le_mul hpow_le hkl0_le
          (profileKL_nonneg_softmax hzStar (ogdaMonotoneTheta F η τ 0 0 0)) (Real.exp_pos _).le
      _ ≤ (ε ^ 2 / (8 * B ^ 2 * N * logA)) * (N * logA) :=
          mul_le_mul_of_nonneg_right hexp_le (mul_nonneg hN_pos.le hlogA_pos.le)
      _ = ε ^ 2 / (8 * B ^ 2) := by field_simp [hB.ne', hN_pos.ne', hlogA_pos.ne']
  have hsqrt_le : B * Real.sqrt (2 * profileKL zStar (ogdaMonotonePolicy F η τ 0 0 T)) ≤ ε / 2 := by
    have hs : Real.sqrt (2 * profileKL zStar (ogdaMonotonePolicy F η τ 0 0 T)) ≤ ε / (2 * B) :=
      (Real.sqrt_le_sqrt (by
        rw [show (ε / (2 * B)) ^ 2 = 2 * (ε ^ 2 / (8 * B ^ 2)) by field_simp [hB.ne']; ring]
        linarith)).trans_eq (Real.sqrt_sq (by positivity))
    exact (mul_le_mul_of_nonneg_left hs hB.le).trans_eq (by field_simp [hB.ne'])
  have hτ_term : τ * logA ≤ ε / 2 := by
    have hlogA_ne : Real.log (Fintype.card A) ≠ 0 := hlogA_pos.ne'
    have heq : τ * logA = ε / (4 * N) := by
      dsimp only [τ, N, logA]; field_simp [hN_pos.ne', hlogA_ne]
    have hN_ge : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
    rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hpolicy : IsMonotoneGameEpsNE f ε (ogdaMonotonePolicy F η τ 0 0 T) := by
    rw [isMonotoneGameEpsNE_iff]
    refine ⟨fun i ↦ isProbDist_softmax _, fun i g hg ↦ ?_⟩
    have hgap := unilateral_gap_le_of_regNE_of_smooth hL hτ_pos.le hgrad hsmooth hne_reg
      (z := ogdaMonotonePolicy F η τ 0 0 T) (fun j ↦ isProbDist_softmax _)
      (fun j a ha ↦ absurd ha (softmax_pos _ a).ne') i hg
    linarith
  exact ⟨hpolicy, isInClassEpsNE_iff.mpr fun i θ_i ↦
    (isMonotoneGameEpsNE_iff.mp hpolicy).2 i (softmax θ_i) (isProbDist_softmax θ_i)⟩

end SmallTau

/-- Shared per-player Lyapunov aggregation helper: if every player `i` satisfies the geometric
one-step recursion `l2NormSq (θ (k + 1) i - θStar i) ≤ (1 - η τ / 2) l2NormSq (θ k i - θStar i)
+ C (1 - η τ)^k`, then the aggregate squared parameter error decays as `(1 - η τ / 2)^t V₀`. -/
private lemma profile_param_decay_of_step {ι D : Type*} [Fintype ι] [Fintype D]
    {θ : ℕ → ι → D → ℝ} {θStar : ι → D → ℝ} {η τ C : ℝ}
    (hητ_pos : 0 < η * τ) (hητ_lt1 : η * τ < 1) (hC_nn : 0 ≤ C)
    (hrec : ∀ i k, l2NormSq (θ (k + 1) i - θStar i) ≤
      (1 - η * τ / 2) * l2NormSq (θ k i - θStar i) + C * (1 - η * τ) ^ k) (t : ℕ) :
    profileL2NormSq (θ (t + 1) - θStar) ≤
      (1 - η * τ / 2) ^ t *
        (profileL2NormSq (θ 0 - θStar) + 2 * (Fintype.card ι : ℝ) * C / (η * τ)) := by
  have hplayer : ∀ i : ι,
      l2NormSq (θ (t + 1) i - θStar i) ≤
        (1 - η * τ / 2) ^ t * (l2NormSq (θ 0 i - θStar i) + 2 * C / (η * τ)) := fun i ↦ by
    have hdec := (lyapunov_seq_decay (a := fun k ↦ l2NormSq (θ k i - θStar i))
      (α := η * τ / 2) (C := C) (half_pos hητ_pos) (by linarith) hC_nn
      (fun k ↦ l2NormSq_nonneg _) (by simpa [two_mul, add_halves] using hrec i) t).2
    simpa [div_div_eq_mul_div, mul_comm C 2] using hdec
  calc profileL2NormSq (θ (t + 1) - θStar)
      ≤ ∑ i : ι, (1 - η * τ / 2) ^ t * (l2NormSq (θ 0 i - θStar i) + 2 * C / (η * τ)) :=
        Finset.sum_le_sum fun i _ ↦ hplayer i
    _ = (1 - η * τ / 2) ^ t *
          (profileL2NormSq (θ 0 - θStar) + 2 * (Fintype.card ι : ℝ) * C / (η * τ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, profileL2NormSq_def]
        simp only [Pi.sub_apply]; ring

/-! ### 2. Proximal Point NPG (`alg:pp_monotone` and `prop:pp_conv_mono`, Appendix D.5) -/

section ProximalPoint
variable {ι A : Type*} [Fintype ι] [Fintype A] [Nonempty A]

/-- Implicit Proximal Point NPG trajectory (`Appendix.tex`, Algorithm 4):
`θ_{t+1,i} = (1 - η τ) θ_{t,i} - η F(z_{t+1})_i` where `z_{t+1,j} = softmax (θ_{t+1,j})`. -/
@[expose] def IsPPMonotoneTrajectory (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ : ℕ → ι → A → ℝ) : Prop :=
  ∀ t i, θ (t + 1) i = (1 - η * τ) • θ t i - η • F (fun j ↦ softmax (θ (t + 1) j)) i

/-- **Well-posedness of the Proximal Point step**: for any smooth monotone `F`, `η ≥ 0`, and
current parameter `θ_curr`, the implicit update equation admits a unique solution `θ_next`. -/
theorem existsUnique_ppMonotoneStep {F : (ι → A → ℝ) → (ι → A → ℝ)} {L η : ℝ} (τ : ℝ)
    (hL : 0 ≤ L) (hη : 0 ≤ η) (hmono : IsMonotonePseudoGrad F) (hsmooth : IsSmoothPseudoGrad L F)
    (θ_curr : ι → A → ℝ) :
    ∃! θ_next : ι → A → ℝ,
      ∀ i : ι, θ_next i = (1 - η * τ) • θ_curr i - η • F (fun j ↦ softmax (θ_next j)) i := by
  let T : (ι → A → ℝ) → (ι → A → ℝ) :=
    fun z i ↦ softmax ((1 - η * τ) • θ_curr i - η • F z i)
  have hT_cont : ContinuousOn (fun x : EuclideanSpace ℝ (ι × A) ↦
      toProfileEuclid (T (ofProfileEuclid x))) profileSimplexEuclid := by
    have hF_cont : ContinuousOn (fun x : EuclideanSpace ℝ (ι × A) ↦ F (ofProfileEuclid x))
        profileSimplexEuclid :=
      continuous_ofProfileEuclid.comp_continuousOn
        (continuousOn_toProfileEuclid_of_isSmoothPseudoGrad hL hsmooth)
    have hsm_cont : Continuous (fun w : ι → A → ℝ ↦
        fun i : ι ↦ softmax ((1 - η * τ) • θ_curr i - η • w i)) :=
      continuous_pi fun i ↦ continuous_softmax.comp
        ((continuous_const : Continuous fun _ : ι → A → ℝ ↦ (1 - η * τ) • θ_curr i).sub
          ((continuous_const : Continuous fun _ : ι → A → ℝ ↦ η).smul (continuous_apply i)))
    exact continuous_toProfileEuclid.comp_continuousOn (hsm_cont.comp_continuousOn hF_cont)
  obtain ⟨zNext, -, hfix⟩ :=
    exists_fixedPoint_profileSimplex (T := T) (fun _ _ _ ↦ isProbDist_softmax _) hT_cont
  let θNext : ι → A → ℝ := fun i ↦ (1 - η * τ) • θ_curr i - η • F zNext i
  have hsm_eq : (fun j ↦ softmax (θNext j)) = zNext := funext fun j ↦ congrFun hfix j
  refine ⟨θNext, fun i ↦ by rw [hsm_eq], ?_⟩
  intro θ' hθ'
  set z₁ : ι → A → ℝ := fun j ↦ softmax (θ' j)
  set z₂ : ι → A → ℝ := fun j ↦ softmax (θNext j)
  have hz₁ : IsProfileProbDist z₁ := fun j ↦ isProbDist_softmax _
  have hz₂ : IsProfileProbDist z₂ := fun j ↦ isProbDist_softmax _
  have hinner_i : ∀ i : ι,
      discreteKLDiv (z₁ i) (z₂ i) + discreteKLDiv (z₂ i) (z₁ i) =
        -η * vecInner (F z₁ i - F z₂ i) (z₁ i - z₂ i) := fun i ↦ by
    rw [← vecInner_log_sub_eq_kl_add_kl (softmax_pos _) (softmax_pos _)]
    set c : ℝ := Real.log (∑ b : A, Real.exp (θNext i b)) - Real.log (∑ b : A, Real.exp (θ' i b))
    have hvec : (fun a ↦ Real.log (z₁ i a) - Real.log (z₂ i a)) =
        (-η) • (F z₁ i - F z₂ i) + fun _ ↦ c := by
      ext a
      have h1 := log_softmax (θ' i) a
      have h2 := log_softmax (θNext i) a
      have hsub : θ' i a - θNext i a = -η * (F z₁ i a - F z₂ i a) := by
        have ha1 := congrFun (hθ' i) a
        have ha2 : θNext i a = (1 - η * τ) * θ_curr i a - η * F z₂ i a := by
          rw [hsm_eq]; simp [θNext]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha1; linarith
      simp only [z₁, z₂, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      dsimp only [c]; linarith
    rw [hvec, vecInner_add_left, vecInner_smul_left,
      vecInner_const_sub_eq_zero c (hz₁ i) (hz₂ i), add_zero]
  have hsum : profileKL z₁ z₂ + profileKL z₂ z₁ = -η * profileInner (F z₁ - F z₂) (z₁ - z₂) := by
    rw [profileKL_def, profileKL_def, ← Finset.sum_add_distrib, profileInner_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hinner_i i
  have hkl1_nn : 0 ≤ profileKL z₁ z₂ := profileKL_nonneg_softmax hz₁ θNext
  have hkl2_nn : 0 ≤ profileKL z₂ z₁ := profileKL_nonneg_softmax hz₂ θ'
  have hkl0 : profileKL z₁ z₂ = 0 := by nlinarith [hmono z₁ z₂ hz₁ hz₂]
  have hzeq : z₁ = z₂ := by
    ext i a
    have hi0 : discreteKLDiv (z₁ i) (z₂ i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        discreteKLDiv_nonneg (hz₁ j).nonneg (hz₂ j).nonneg (hz₁ j).sum_eq_one (hz₂ j).sum_eq_one
          fun b hb ↦ absurd hb (softmax_pos _ b).ne').mp hkl0 i (Finset.mem_univ i)
    exact congrFun ((discreteKLDiv_eq_zero_iff (hz₁ i) (hz₂ i) (softmax_pos _)).mp hi0) a
  ext i a
  rw [hθ' i, hzeq, hsm_eq]

/-- Existence of a Proximal Point NPG trajectory from any initial parameter `θ₀`. -/
theorem exists_isPPMonotoneTrajectory {F : (ι → A → ℝ) → (ι → A → ℝ)} {L η : ℝ} (τ : ℝ)
    (hL : 0 ≤ L) (hη : 0 ≤ η) (hmono : IsMonotonePseudoGrad F) (hsmooth : IsSmoothPseudoGrad L F)
    (θ₀ : ι → A → ℝ) :
    ∃ θ : ℕ → ι → A → ℝ, θ 0 = θ₀ ∧ IsPPMonotoneTrajectory F η τ θ := by
  let θ : ℕ → ι → A → ℝ :=
    Nat.rec θ₀ fun _ prev ↦ (existsUnique_ppMonotoneStep τ hL hη hmono hsmooth prev).choose
  exact ⟨θ, rfl, fun t i ↦
    (existsUnique_ppMonotoneStep τ hL hη hmono hsmooth (θ t)).choose_spec.1 i⟩

/-- **Theorem `prop:pp_conv_mono`** (`Appendix.tex`, Appendix D.5):
for any Proximal Point NPG trajectory (`alg:pp_monotone`) with `0 < η`, `0 < τ`, and `η τ < 1`
(generalizing `η τ < 1 / 2` via `lyapunov_param_step_wide`), both policy KL divergence and squared
parameter distance converge linearly:
1. `KL(z⋆ ‖ z_{t+1}) ≤ (1 - η τ)^{t+1} KL(z⋆ ‖ z_0) ≤ (1 - η τ)^t KL(z⋆ ‖ z_0)`,
2. `‖θ_{t+1} - θ⋆‖² ≤ (1 - η τ / 2)^t · V_0`,
with `V_0 = ‖θ_0 - θ⋆‖² + 2 N C / (η τ)` (repairing the source typo `θ^t` in `V_0`) and
`C = 2 η² L² (1 + 2 (1 - η τ)² / (η τ)) KL(z⋆ ‖ z_0)`. -/
theorem prop_pp_conv_mono
    {F : (ι → A → ℝ) → (ι → A → ℝ)} {L η τ : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (hητ_lt1 : η * τ < 1) (hmono : IsMonotonePseudoGrad F) (hsmooth : IsSmoothPseudoGrad L F)
    {zStar : ι → A → ℝ} (hzStar : IsProfileProbDist zStar)
    (hsm : ∀ i : ι, zStar i = softmax (fun a ↦ -F zStar i a / τ))
    {θ : ℕ → ι → A → ℝ} (hpp : IsPPMonotoneTrajectory F η τ θ) (t : ℕ) :
    let z : ℕ → ι → A → ℝ := fun k i ↦ softmax (θ k i)
    let θStar : ι → A → ℝ := fun i a ↦ -F zStar i a / τ
    let C : ℝ := 2 * η ^ 2 * L ^ 2 * (1 + 2 * (1 - η * τ) ^ 2 / (η * τ)) * profileKL zStar (z 0)
    let V₀ : ℝ := profileL2NormSq (θ 0 - θStar) + 2 * (Fintype.card ι : ℝ) * C / (η * τ)
    profileKL zStar (z (t + 1)) ≤ (1 - η * τ) ^ t * profileKL zStar (z 0) ∧
      profileL2NormSq (θ (t + 1) - θStar) ≤ (1 - η * τ / 2) ^ t * V₀ := by
  intro z θStar C V₀
  have hητ_pos : 0 < η * τ := mul_pos hη hτ
  have hkl_step : ∀ k : ℕ, profileKL zStar (z (k + 1)) ≤ (1 - η * τ) * profileKL zStar (z k) := by
    intro k
    have hc1 : (1 - η * τ) * profileKL (z (k + 1)) (z k) +
        η * τ * profileKL (z (k + 1)) zStar + profileKL (z (k + 1)) (z (k + 1)) -
        ∑ i : ι, vecInner (fun a ↦ Real.log (z (k + 1) i a) - Real.log (z (k + 1) i a))
          (z (k + 1) i - z (k + 1) i) + profileKL zStar (z (k + 1)) ≤
        (1 - η * τ) * profileKL zStar (z k) :=
      monotone_common_1 hη.le hτ hmono (zBar := z (k + 1))
        (fun i ↦ isProbDist_softmax _) (fun i a ↦ softmax_pos _ a) hzStar hsm (hpp k)
    have hzero : ∑ i : ι, vecInner (fun a ↦ Real.log (z (k + 1) i a) - Real.log (z (k + 1) i a))
        (z (k + 1) i - z (k + 1) i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [vecInner_apply]
    have hkl1 : 0 ≤ profileKL (z (k + 1)) (z k) :=
      profileKL_nonneg_softmax (fun i ↦ isProbDist_softmax _) (θ k)
    have hkl2 : 0 ≤ profileKL (z (k + 1)) zStar :=
      profileKL_nonneg (fun i ↦ isProbDist_softmax _) hzStar
        fun i a ha ↦ absurd ha (by rw [hsm i]; exact (softmax_pos _ a).ne')
    rw [profileKL_self, hzero] at hc1
    nlinarith
  have hkl_ind : ∀ k : ℕ, profileKL zStar (z k) ≤ (1 - η * τ) ^ k * profileKL zStar (z 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc profileKL zStar (z (k + 1)) ≤ (1 - η * τ) * profileKL zStar (z k) := hkl_step k
        _ ≤ (1 - η * τ) * ((1 - η * τ) ^ k * profileKL zStar (z 0)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - η * τ) ^ (k + 1) * profileKL zStar (z 0) := by rw [pow_succ]; ring
  have hkl0_nn : 0 ≤ profileKL zStar (z 0) := profileKL_nonneg_softmax hzStar (θ 0)
  have hkl_succ : ∀ k : ℕ, profileKL zStar (z (k + 1)) ≤ (1 - η * τ) ^ k * profileKL zStar (z 0) :=
    fun k ↦ (hkl_ind (k + 1)).trans (by
      rw [pow_succ]
      have hpow_nn : 0 ≤ (1 - η * τ) ^ k := pow_nonneg (by linarith) k
      exact mul_le_mul_of_nonneg_right (by nlinarith) hkl0_nn)
  refine ⟨hkl_succ t, profile_param_decay_of_step hητ_pos hητ_lt1 (by dsimp only [C]; positivity)
    (fun i k ↦ ?_) t⟩
  have hdiff : θ (k + 1) i - θStar i =
      (1 - η * τ) • (θ k i - θStar i) + η • (F zStar i - F (z (k + 1)) i) := by
    ext a
    have hstep_a := congrFun (hpp k i) a
    simp only [z, θStar, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hstep_a ⊢
    rw [hstep_a]; field_simp [hτ.ne']; ring
  rw [hdiff]
  have hstep := lyapunov_param_step_wide hητ_pos hητ_lt1 (θ k i - θStar i)
    (η • (F zStar i - F (z (k + 1)) i))
  have herr : l2NormSq (η • (F zStar i - F (z (k + 1)) i)) ≤
      2 * η ^ 2 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) := by
    rw [l2NormSq_smul]
    have hsingle : l2NormSq (F zStar i - F (z (k + 1)) i) ≤
        profileL2NormSq (F zStar - F (z (k + 1))) :=
      Finset.single_le_sum (f := fun j ↦ l2NormSq (F zStar j - F (z (k + 1)) j))
        (fun j _ ↦ l2NormSq_nonneg _) (Finset.mem_univ i)
    have hpin : profileL2NormSq (zStar - z (k + 1)) ≤ 2 * profileKL zStar (z (k + 1)) := by
      rw [profileL2NormSq_sub_eq_sum_l2Dist_sq]
      exact sum_l2Dist_sq_le_two_mul_profileKL hzStar (fun j ↦ isProbDist_softmax _)
        fun j a ha ↦ absurd ha (softmax_pos _ a).ne'
    have hbound : l2NormSq (F zStar i - F (z (k + 1)) i) ≤
        2 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) :=
      calc l2NormSq (F zStar i - F (z (k + 1)) i)
          ≤ L ^ 2 * profileL2NormSq (zStar - z (k + 1)) :=
            hsingle.trans (hsmooth _ _ hzStar (fun j ↦ isProbDist_softmax _))
        _ ≤ L ^ 2 * (2 * ((1 - η * τ) ^ k * profileKL zStar (z 0))) :=
            mul_le_mul_of_nonneg_left (by linarith [hkl_succ k]) (sq_nonneg L)
        _ = 2 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) := by ring
    calc η ^ 2 * l2NormSq (F zStar i - F (z (k + 1)) i)
        ≤ η ^ 2 * (2 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0)) :=
          mul_le_mul_of_nonneg_left hbound (sq_nonneg η)
      _ = 2 * η ^ 2 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) := by ring
  have hfac_nn : 0 ≤ 1 + 2 * (1 - η * τ) ^ 2 / (η * τ) := by positivity
  calc l2NormSq ((1 - η * τ) • (θ k i - θStar i) + η • (F zStar i - F (z (k + 1)) i))
      ≤ (1 - η * τ / 2) * l2NormSq (θ k i - θStar i) +
          (1 + 2 * (1 - η * τ) ^ 2 / (η * τ)) *
            (2 * η ^ 2 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0)) :=
        hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr hfac_nn))
    _ = (1 - η * τ / 2) * l2NormSq (θ k i - θStar i) + C * (1 - η * τ) ^ k := by
        dsimp only [C]; ring

end ProximalPoint

/-! ### 3. Extragradient NPG (`alg:eg_monotone` and `thm:eg_conv_mono`, Appendix D.6) -/

section Extragradient
variable {ι A : Type*} [Fintype A]

/-- Coupled parameter iterates `(θ_t, θ̄_t)` of Extragradient NPG (`Appendix.tex`, Algorithm
5):
`θ̄_{t+1,i} = (1 - η τ) θ_{t,i} - η F(z_t)_i`,
`θ_{t+1,i} = (1 - η τ) θ_{t,i} - η F(z̄_{t+1})_i`. -/
@[expose] noncomputable def egMonotonePair (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ : ι → A → ℝ) : ℕ → (ι → A → ℝ) × (ι → A → ℝ)
  | 0 => (θ₀, θ₀)
  | t + 1 =>
    let θCurr := (egMonotonePair F η τ θ₀ t).1
    let θBarNext := fun i ↦ (1 - η * τ) • θCurr i - η • F (fun j ↦ softmax (θCurr j)) i
    let θNext := fun i ↦ (1 - η * τ) • θCurr i - η • F (fun j ↦ softmax (θBarNext j)) i
    (θNext, θBarNext)

/-- Main parameter sequence `θ_t` of Extragradient NPG (`alg:eg_monotone`). -/
@[expose] noncomputable def egMonotoneTheta (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ : ι → A → ℝ) (t : ℕ) : ι → A → ℝ :=
  (egMonotonePair F η τ θ₀ t).1

/-- Extrapolated parameter sequence `θ̄_t` of Extragradient NPG (`alg:eg_monotone`). -/
@[expose] noncomputable def egMonotoneThetaBar (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ : ι → A → ℝ) (t : ℕ) : ι → A → ℝ :=
  (egMonotonePair F η τ θ₀ t).2

/-- Main softmax policy profile `z_t` of Extragradient NPG. -/
@[expose] noncomputable def egMonotonePolicy (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ : ι → A → ℝ) (t : ℕ) (i : ι) : A → ℝ :=
  softmax (egMonotoneTheta F η τ θ₀ t i)

/-- Extrapolated softmax policy profile `z̄_t` of Extragradient NPG. -/
@[expose] noncomputable def egMonotonePolicyBar (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ : ι → A → ℝ) (t : ℕ) (i : ι) : A → ℝ :=
  softmax (egMonotoneThetaBar F η τ θ₀ t i)

/-- Initial value of `egMonotoneTheta`. -/
@[simp] theorem egMonotoneTheta_zero (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ : ι → A → ℝ) : egMonotoneTheta F η τ θ₀ 0 = θ₀ := rfl

/-- One-step recursion for `egMonotoneThetaBar`. -/
theorem egMonotoneThetaBar_succ (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ : ι → A → ℝ) (t : ℕ) (i : ι) :
    egMonotoneThetaBar F η τ θ₀ (t + 1) i =
      (1 - η * τ) • egMonotoneTheta F η τ θ₀ t i -
        η • F (egMonotonePolicy F η τ θ₀ t) i := rfl

/-- One-step recursion for `egMonotoneTheta`. -/
theorem egMonotoneTheta_succ (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ : ι → A → ℝ) (t : ℕ) (i : ι) :
    egMonotoneTheta F η τ θ₀ (t + 1) i =
      (1 - η * τ) • egMonotoneTheta F η τ θ₀ t i -
        η • F (egMonotonePolicyBar F η τ θ₀ (t + 1)) i := rfl

/-- Inner-product error bound for Extragradient NPG (`Appendix.tex`, Eq. (D.71)
and line 1225). -/
private lemma egMonotone_inner_log_diff_le [Fintype ι] [Nonempty ι] [Nonempty A]
    {F : (ι → A → ℝ) → (ι → A → ℝ)} {L η : ℝ} (τ : ℝ) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hsmooth : IsSmoothPseudoGrad L F) (θ₀ : ι → A → ℝ) (t : ℕ)
    {w : ι → A → ℝ} (hw : IsProfileProbDist w) :
    let z := egMonotonePolicy F η τ θ₀
    let zBar := egMonotonePolicyBar F η τ θ₀
    ∑ i : ι, vecInner (fun a ↦ Real.log (zBar (t + 1) i a) - Real.log (z (t + 1) i a))
        (zBar (t + 1) i - w i) ≤
      (Fintype.card ι : ℝ) * η * L *
        (profileKL (zBar (t + 1)) (z t) + profileKL w (zBar (t + 1))) := by
  intro z zBar
  have hz_t : IsProfileProbDist (z t) := fun i ↦ isProbDist_softmax _
  have hzBar_s : IsProfileProbDist (zBar (t + 1)) := fun i ↦ isProbDist_softmax _
  have hinner_eq : ∑ i : ι,
      vecInner (fun a ↦ Real.log (zBar (t + 1) i a) - Real.log (z (t + 1) i a))
        (zBar (t + 1) i - w i) =
      -η * profileInner (F (z t) - F (zBar (t + 1))) (zBar (t + 1) - w) := by
    rw [profileInner_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set θN := egMonotoneTheta F η τ θ₀ (t + 1) i
    set θBN := egMonotoneThetaBar F η τ θ₀ (t + 1) i
    set c : ℝ := Real.log (∑ b : A, Real.exp (θN b)) - Real.log (∑ b : A, Real.exp (θBN b))
    have hlog : (fun a ↦ Real.log (zBar (t + 1) i a) - Real.log (z (t + 1) i a)) =
        (-η) • (F (z t) i - F (zBar (t + 1)) i) + fun _ ↦ c := by
      ext a
      have h1 := log_softmax θBN a
      have h2 := log_softmax θN a
      have hdiff : θBN a - θN a = -η * (F (z t) i a - F (zBar (t + 1)) i a) := by
        dsimp only [θBN, θN]
        rw [egMonotoneThetaBar_succ, egMonotoneTheta_succ]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [zBar, z, egMonotonePolicyBar, egMonotonePolicy]
      rw [h1, h2]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      dsimp only [c]; linarith
    rw [hlog, vecInner_add_left, vecInner_smul_left,
      vecInner_const_sub_eq_zero c (hzBar_s i) (hw i), add_zero]
    rfl
  rw [hinner_eq]
  set d1 := Real.sqrt (profileL2NormSq (z t - zBar (t + 1)))
  set d2 := Real.sqrt (profileL2NormSq (zBar (t + 1) - w))
  have hcs : -η * profileInner (F (z t) - F (zBar (t + 1))) (zBar (t + 1) - w) ≤
      η * L * (d1 * d2) := by
    have h1 := (neg_le_abs _).trans (abs_profileInner_le_sqrt (F (z t) - F (zBar (t + 1)))
      (zBar (t + 1) - w))
    have h2 : Real.sqrt (profileL2NormSq (F (z t) - F (zBar (t + 1)))) ≤ L * d1 :=
      calc Real.sqrt (profileL2NormSq (F (z t) - F (zBar (t + 1))))
          ≤ Real.sqrt (L ^ 2 * profileL2NormSq (z t - zBar (t + 1))) :=
            Real.sqrt_le_sqrt (hsmooth _ _ hz_t hzBar_s)
        _ = L * d1 := by rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
    have hprod := h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
    nlinarith
  have hd1_sq : d1 ^ 2 ≤ 2 * profileKL (zBar (t + 1)) (z t) := by
    rw [Real.sq_sqrt (profileL2NormSq_nonneg _), profileL2NormSq_sub_comm,
      profileL2NormSq_sub_eq_sum_l2Dist_sq]
    exact sum_l2Dist_sq_le_two_mul_profileKL hzBar_s hz_t
      fun i a ha ↦ absurd ha (softmax_pos _ a).ne'
  have hd2_sq : d2 ^ 2 ≤ 2 * profileKL w (zBar (t + 1)) := by
    rw [Real.sq_sqrt (profileL2NormSq_nonneg _), profileL2NormSq_sub_comm,
      profileL2NormSq_sub_eq_sum_l2Dist_sq]
    exact sum_l2Dist_sq_le_two_mul_profileKL hw hzBar_s
      fun i a ha ↦ absurd ha (softmax_pos _ a).ne'
  have hN_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hkl1 : 0 ≤ profileKL (zBar (t + 1)) (z t) :=
    profileKL_nonneg_softmax hzBar_s (egMonotoneTheta F η τ θ₀ t)
  have hkl2 : 0 ≤ profileKL w (zBar (t + 1)) :=
    profileKL_nonneg_softmax hw (egMonotoneThetaBar F η τ θ₀ (t + 1))
  have hηL : 0 ≤ η * L := mul_nonneg hη hL
  have hyoung : d1 * d2 ≤ (1 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by nlinarith [sq_nonneg (d1 - d2)]
  have hsum_nn : 0 ≤ η * L * (profileKL (zBar (t + 1)) (z t) + profileKL w (zBar (t + 1))) :=
    mul_nonneg hηL (add_nonneg hkl1 hkl2)
  calc -η * profileInner (F (z t) - F (zBar (t + 1))) (zBar (t + 1) - w)
      ≤ η * L * (d1 * d2) := hcs
    _ ≤ η * L * ((1 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2)) := mul_le_mul_of_nonneg_left hyoung hηL
    _ ≤ η * L * (profileKL (zBar (t + 1)) (z t) + profileKL w (zBar (t + 1))) :=
        mul_le_mul_of_nonneg_left (by linarith) hηL
    _ = 1 * (η * L * (profileKL (zBar (t + 1)) (z t) + profileKL w (zBar (t + 1)))) :=
        (one_mul _).symm
    _ ≤ (Fintype.card ι : ℝ) *
          (η * L * (profileKL (zBar (t + 1)) (z t) + profileKL w (zBar (t + 1)))) :=
        mul_le_mul_of_nonneg_right hN_ge hsum_nn
    _ = (Fintype.card ι : ℝ) * η * L *
          (profileKL (zBar (t + 1)) (z t) + profileKL w (zBar (t + 1))) := by ring

/-- Linear policy KL convergence of Extragradient NPG (`alg:eg_monotone`) for all stepsizes
`0 < η < 1 / (2 N L + τ)`. -/
theorem egMonotone_kl_decay [Fintype ι] [Nonempty ι] [Nonempty A]
    {F : (ι → A → ℝ) → (ι → A → ℝ)} {L η τ : ℝ} (hL : 0 ≤ L) (hτ : 0 < τ) (hη : 0 < η)
    (hstep_sz : η < 1 / (2 * (Fintype.card ι : ℝ) * L + τ))
    (hmono : IsMonotonePseudoGrad F) (hsmooth : IsSmoothPseudoGrad L F)
    {zStar : ι → A → ℝ} (hzStar : IsProfileProbDist zStar)
    (hsm : ∀ i : ι, zStar i = softmax (fun a ↦ -F zStar i a / τ))
    (θ₀ : ι → A → ℝ) (t : ℕ) :
    profileKL zStar (egMonotonePolicy F η τ θ₀ t) ≤
        (1 - η * τ) ^ t * profileKL zStar (egMonotonePolicy F η τ θ₀ 0) ∧
      profileKL zStar (egMonotonePolicyBar F η τ θ₀ (t + 1)) ≤
        2 * (1 - η * τ) ^ t * profileKL zStar (egMonotonePolicy F η τ θ₀ 0) := by
  set z := egMonotonePolicy F η τ θ₀
  set zBar := egMonotonePolicyBar F η τ θ₀
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN_ge : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  have hη_bound : 2 * N * η * L + η * τ < 1 := by
    have h1 := (lt_div_iff₀ (show 0 < 2 * N * L + τ by nlinarith)).mp hstep_sz
    linarith
  have hηL_nn : 0 ≤ η * L := mul_nonneg hη.le hL
  have hητ_pos : 0 < η * τ := mul_pos hη hτ
  have hstep_k : ∀ k : ℕ,
      profileKL zStar (z (k + 1)) ≤ (1 - η * τ) * profileKL zStar (z k) ∧
        (1 - N * η * L) * profileKL zStar (zBar (k + 1)) ≤ profileKL zStar (z k) := fun k ↦ by
    have hc1 : (1 - η * τ) * profileKL (zBar (k + 1)) (z k) +
        η * τ * profileKL (zBar (k + 1)) zStar + profileKL (z (k + 1)) (zBar (k + 1)) -
        ∑ i : ι, vecInner (fun a ↦ Real.log (zBar (k + 1) i a) - Real.log (z (k + 1) i a))
          (zBar (k + 1) i - z (k + 1) i) + profileKL zStar (z (k + 1)) ≤
        (1 - η * τ) * profileKL zStar (z k) :=
      monotone_common_1 hη.le hτ hmono (zBar := zBar (k + 1))
        (fun i ↦ isProbDist_softmax _) (fun i a ↦ softmax_pos _ a) hzStar hsm
        (egMonotoneTheta_succ F η τ θ₀ k)
    have herr1 : ∑ i : ι, vecInner
        (fun a ↦ Real.log (zBar (k + 1) i a) - Real.log (z (k + 1) i a))
        (zBar (k + 1) i - z (k + 1) i) ≤
        N * η * L * (profileKL (zBar (k + 1)) (z k) + profileKL (z (k + 1)) (zBar (k + 1))) :=
      egMonotone_inner_log_diff_le τ hL hη.le hsmooth θ₀ k
        (w := z (k + 1)) (fun i ↦ isProbDist_softmax _)
    have hkl_bar_z : 0 ≤ profileKL (zBar (k + 1)) (z k) :=
      profileKL_nonneg_softmax (fun i ↦ isProbDist_softmax _) (egMonotoneTheta F η τ θ₀ k)
    have hkl_bar_s : 0 ≤ profileKL (zBar (k + 1)) zStar :=
      profileKL_nonneg (fun i ↦ isProbDist_softmax _) hzStar
        fun i a ha ↦ absurd ha (by rw [hsm i]; exact (softmax_pos _ a).ne')
    have hkl_zs_bar : 0 ≤ profileKL (z (k + 1)) (zBar (k + 1)) :=
      profileKL_nonneg_softmax (fun i ↦ isProbDist_softmax _)
        (egMonotoneThetaBar F η τ θ₀ (k + 1))
    have hkl_s_zk : 0 ≤ profileKL zStar (z k) :=
      profileKL_nonneg_softmax hzStar (egMonotoneTheta F η τ θ₀ k)
    have hcall : profileKL zStar (z (k + 1)) ≤
        (1 - η * τ) * profileKL zStar (z k) -
          (1 - η * τ - N * η * L) * profileKL (zBar (k + 1)) (z k) -
          η * τ * profileKL (zBar (k + 1)) zStar -
          (1 - N * η * L) * profileKL (z (k + 1)) (zBar (k + 1)) := by linarith
    have hc2 := monotone_common_2 (zStar := zStar) (zBar := zBar (k + 1)) (zNext := z (k + 1))
      (fun i a ↦ softmax_pos _ a) (fun i a ↦ softmax_pos _ a)
    have herr2 : ∑ i : ι, vecInner
        (fun a ↦ Real.log (zBar (k + 1) i a) - Real.log (z (k + 1) i a))
        (zBar (k + 1) i - zStar i) ≤
        N * η * L * (profileKL (zBar (k + 1)) (z k) + profileKL zStar (zBar (k + 1))) :=
      egMonotone_inner_log_diff_le τ hL hη.le hsmooth θ₀ k hzStar
    have hflip : -∑ i : ι, vecInner (zStar i - zBar (k + 1) i)
          (fun a ↦ Real.log (zBar (k + 1) i a) - Real.log (z (k + 1) i a)) =
        ∑ i : ι, vecInner (fun a ↦ Real.log (zBar (k + 1) i a) - Real.log (z (k + 1) i a))
          (zBar (k + 1) i - zStar i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [vecInner_comm, vecInner_apply, vecInner_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by simp only [Pi.sub_apply]; ring
    have hkl_bar_zn : 0 ≤ profileKL (zBar (k + 1)) (z (k + 1)) :=
      profileKL_nonneg_softmax (fun i ↦ isProbDist_softmax _) (egMonotoneTheta F η τ θ₀ (k + 1))
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (1 - η * τ - N * η * L) * profileKL (zBar (k + 1)) (z k) :=
        mul_nonneg (by nlinarith) hkl_bar_z
      have : 0 ≤ η * τ * profileKL (zBar (k + 1)) zStar := mul_nonneg hητ_pos.le hkl_bar_s
      have : 0 ≤ (1 - N * η * L) * profileKL (z (k + 1)) (zBar (k + 1)) :=
        mul_nonneg (by nlinarith) hkl_zs_bar
      linarith
    · have : 0 ≤ (1 - η * τ - 2 * N * η * L) * profileKL (zBar (k + 1)) (z k) :=
        mul_nonneg (by linarith) hkl_bar_z
      have : 0 ≤ η * τ * profileKL (zBar (k + 1)) zStar := mul_nonneg hητ_pos.le hkl_bar_s
      have : 0 ≤ (1 - N * η * L) * profileKL (z (k + 1)) (zBar (k + 1)) :=
        mul_nonneg (by nlinarith) hkl_zs_bar
      nlinarith
  have hkl_ind : ∀ k : ℕ, profileKL zStar (z k) ≤ (1 - η * τ) ^ k * profileKL zStar (z 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc profileKL zStar (z (k + 1)) ≤ (1 - η * τ) * profileKL zStar (z k) := (hstep_k k).1
        _ ≤ (1 - η * τ) * ((1 - η * τ) ^ k * profileKL zStar (z 0)) :=
            mul_le_mul_of_nonneg_left ih (by nlinarith)
        _ = (1 - η * τ) ^ (k + 1) * profileKL zStar (z 0) := by rw [pow_succ]; ring
  have hkl_bar_nn : 0 ≤ profileKL zStar (zBar (t + 1)) :=
    profileKL_nonneg_softmax hzStar (egMonotoneThetaBar F η τ θ₀ (t + 1))
  refine ⟨hkl_ind t, ?_⟩
  have hhalf : (1 / 2 : ℝ) * profileKL zStar (zBar (t + 1)) ≤
      (1 - N * η * L) * profileKL zStar (zBar (t + 1)) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hkl_bar_nn
  linarith [(hstep_k t).2, hkl_ind t]

/-- **Theorem `thm:eg_conv_mono`** (`Appendix.tex`, Appendix D.6):
for Extragradient NPG (`alg:eg_monotone`) across the full stepsize range
`0 < η < 1 / (2 N L + τ)` (using `lyapunov_param_step_wide` so no extra `η τ < 1 / 2` restriction
is needed), both policy KL divergence and squared parameter distance converge linearly:
1. `max { KL(z⋆ ‖ z_t), KL(z⋆ ‖ z̄_{t+1}) } ≤ (1 - η τ)^t · 2 KL(z⋆ ‖ z_0)`,
2. `‖θ_{t+1} - θ⋆‖² ≤ (1 - η τ / 2)^t · V_0`,
with `V_0 = ‖θ_0 - θ⋆‖² + 2 N C / (η τ)` (repairing the source typo `θ^t` in `V_0`) and
`C = 4 η² L² (1 + 2 (1 - η τ)² / (η τ)) KL(z⋆ ‖ z_0)`. -/
theorem thm_eg_conv_mono [Fintype ι] [Nonempty ι] [Nonempty A]
    {F : (ι → A → ℝ) → (ι → A → ℝ)} {L η τ : ℝ} (hL : 0 ≤ L) (hτ : 0 < τ) (hη : 0 < η)
    (hstep_sz : η < 1 / (2 * (Fintype.card ι : ℝ) * L + τ))
    (hmono : IsMonotonePseudoGrad F) (hsmooth : IsSmoothPseudoGrad L F)
    {zStar : ι → A → ℝ} (hzStar : IsProfileProbDist zStar)
    (hsm : ∀ i : ι, zStar i = softmax (fun a ↦ -F zStar i a / τ))
    (θ₀ : ι → A → ℝ) (t : ℕ) :
    let z := egMonotonePolicy F η τ θ₀
    let zBar := egMonotonePolicyBar F η τ θ₀
    let θ := egMonotoneTheta F η τ θ₀
    let θStar : ι → A → ℝ := fun i a ↦ -F zStar i a / τ
    let C : ℝ := 4 * η ^ 2 * L ^ 2 * (1 + 2 * (1 - η * τ) ^ 2 / (η * τ)) * profileKL zStar (z 0)
    let V₀ : ℝ := profileL2NormSq (θ 0 - θStar) + 2 * (Fintype.card ι : ℝ) * C / (η * τ)
    max (profileKL zStar (z t)) (profileKL zStar (zBar (t + 1))) ≤
        (1 - η * τ) ^ t * (2 * profileKL zStar (z 0)) ∧
      profileL2NormSq (θ (t + 1) - θStar) ≤ (1 - η * τ / 2) ^ t * V₀ := by
  intro z zBar θ θStar C V₀
  have hkl_all : ∀ k, profileKL zStar (z k) ≤ (1 - η * τ) ^ k * profileKL zStar (z 0) ∧
      profileKL zStar (zBar (k + 1)) ≤ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) :=
    fun k ↦ egMonotone_kl_decay hL hτ hη hstep_sz hmono hsmooth hzStar hsm θ₀ k
  have hN_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hητ_pos : 0 < η * τ := mul_pos hη hτ
  have hητ_lt1 : η * τ < 1 := by
    have h1 := (lt_div_iff₀ (show 0 < 2 * (Fintype.card ι : ℝ) * L + τ by nlinarith)).mp hstep_sz
    nlinarith [mul_nonneg hη.le hL]
  have hkl0_nn : 0 ≤ profileKL zStar (z 0) :=
    profileKL_nonneg_softmax hzStar (egMonotoneTheta F η τ θ₀ 0)
  refine ⟨max_le (by nlinarith [(hkl_all t).1, pow_nonneg (show 0 ≤ 1 - η * τ by linarith) t])
    (by linarith [(hkl_all t).2]),
    profile_param_decay_of_step hητ_pos hητ_lt1 (by dsimp only [C]; positivity) (fun i k ↦ ?_) t⟩
  have hdiff : θ (k + 1) i - θStar i =
      (1 - η * τ) • (θ k i - θStar i) + η • (F zStar i - F (zBar (k + 1)) i) := by
    ext a
    simp only [θ, egMonotoneTheta_succ, θStar, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    field_simp [hτ.ne']; ring
  rw [hdiff]
  have hstep := lyapunov_param_step_wide hητ_pos hητ_lt1 (θ k i - θStar i)
    (η • (F zStar i - F (zBar (k + 1)) i))
  have herr : l2NormSq (η • (F zStar i - F (zBar (k + 1)) i)) ≤
      4 * η ^ 2 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) := by
    rw [l2NormSq_smul]
    have hsingle : l2NormSq (F zStar i - F (zBar (k + 1)) i) ≤
        profileL2NormSq (F zStar - F (zBar (k + 1))) :=
      Finset.single_le_sum (f := fun j ↦ l2NormSq (F zStar j - F (zBar (k + 1)) j))
        (fun j _ ↦ l2NormSq_nonneg _) (Finset.mem_univ i)
    have hpin : profileL2NormSq (zStar - zBar (k + 1)) ≤
        2 * profileKL zStar (zBar (k + 1)) := by
      rw [profileL2NormSq_sub_eq_sum_l2Dist_sq]
      exact sum_l2Dist_sq_le_two_mul_profileKL hzStar (fun j ↦ isProbDist_softmax _)
        fun j a ha ↦ absurd ha (softmax_pos _ a).ne'
    have hbound : l2NormSq (F zStar i - F (zBar (k + 1)) i) ≤
        4 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) :=
      calc l2NormSq (F zStar i - F (zBar (k + 1)) i)
          ≤ L ^ 2 * profileL2NormSq (zStar - zBar (k + 1)) :=
            hsingle.trans (hsmooth _ _ hzStar (fun j ↦ isProbDist_softmax _))
        _ ≤ L ^ 2 * (2 * (2 * (1 - η * τ) ^ k * profileKL zStar (z 0))) :=
            mul_le_mul_of_nonneg_left (by linarith [(hkl_all k).2]) (sq_nonneg L)
        _ = 4 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) := by ring
    calc η ^ 2 * l2NormSq (F zStar i - F (zBar (k + 1)) i)
        ≤ η ^ 2 * (4 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0)) :=
          mul_le_mul_of_nonneg_left hbound (sq_nonneg η)
      _ = 4 * η ^ 2 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) := by ring
  have hfac_nn : 0 ≤ 1 + 2 * (1 - η * τ) ^ 2 / (η * τ) := by positivity
  calc l2NormSq ((1 - η * τ) • (θ k i - θStar i) + η • (F zStar i - F (zBar (k + 1)) i))
      ≤ (1 - η * τ / 2) * l2NormSq (θ k i - θStar i) +
          (1 + 2 * (1 - η * τ) ^ 2 / (η * τ)) *
            (4 * η ^ 2 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0)) :=
        hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr hfac_nn))
    _ = (1 - η * τ / 2) * l2NormSq (θ k i - θStar i) + C * (1 - η * τ) ^ k := by
        dsimp only [C]; ring

end Extragradient

/-! ### 4. Linear function approximation (`lemma:func_approx_monotone` & FA Corollary, App. D.7) -/

section FunctionApprox
variable {ι D R : Type*}

/-- Block feature matrix `Φ = [M | 0] : Matrix D (D ⊕ R) ℝ` (`FA_Matrix.tex`, Assumption
4.1), acting on active actions `D` and tail actions `R`. -/
@[expose] def faFeatureMatrix (M : Matrix D D ℝ) : Matrix D (D ⊕ R) ℝ :=
  Matrix.of fun k a ↦ match a with
    | Sum.inl j => M k j
    | Sum.inr _ => 0

/-- Log-linear softmax policy `g_θ = softmax (Φᵀ *ᵥ θ)` under feature matrix `Φ = [M | 0]`. -/
@[expose] noncomputable def faPolicy [Fintype D] [Fintype R] (M : Matrix D D ℝ) (θ : D → ℝ) :
    (D ⊕ R) → ℝ :=
  softmax ((faFeatureMatrix (R := R) M)ᵀ *ᵥ θ)

/-- Constrained simplex `Δ̃ = {μ ∈ Δ : μ(inr r₁) = μ(inr r₂) ∀ r₁, r₂}`
(`FA_Matrix.tex`, Eq. (4.5)). -/
@[expose] def faSimplex [Fintype D] [Fintype R] : Set ((D ⊕ R) → ℝ) :=
  {μ | IsProbDist μ ∧ ∀ r₁ r₂ : R, μ (Sum.inr r₁) = μ (Sum.inr r₂)}

/-- Orthogonal projection matrix `Ψ` (`FA_Matrix.tex`, Eq. (4.7)): identity on
`D` and uniform averaging `(1 / |R|) · 1 1ᵀ` on `R`. -/
@[expose] noncomputable def faPsiMatrix [DecidableEq D] [Fintype R] : Matrix (D ⊕ R) (D ⊕ R) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | Sum.inl j₁, Sum.inl j₂ => if j₁ = j₂ then 1 else 0
    | Sum.inr _, Sum.inr _ => (Fintype.card R : ℝ)⁻¹
    | _, _ => 0

/-- Tail-centering projection matrix `\tilde{P}` (`FA_Matrix.tex`, line 158): maps `v` to
`(v(inl j) - avg_R(v), 0)`. -/
@[expose] noncomputable def faPTildeMatrix [DecidableEq D] [Fintype R] : Matrix (D ⊕ R) (D ⊕ R) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | Sum.inl j₁, Sum.inl j₂ => if j₁ = j₂ then 1 else 0
    | Sum.inl _, Sum.inr _ => -((Fintype.card R : ℝ)⁻¹)
    | Sum.inr _, _ => 0

/-- Left-inverse feature matrix `[(Mᵀ)⁻¹ | 0] : Matrix D (D ⊕ R) ℝ` (`Appendix.tex`, line 1275). -/
@[expose] noncomputable def faLeftInvMatrix [Fintype D] [DecidableEq D] (M : Matrix D D ℝ) :
    Matrix D (D ⊕ R) ℝ :=
  Matrix.of fun k a ↦ match a with
    | Sum.inl j => (Mᵀ)⁻¹ k j
    | Sum.inr _ => 0

/-- Symmetry `\Psiᵀ = \Psi`. -/
theorem faPsiMatrix_transpose [DecidableEq D] [Fintype R] :
    (faPsiMatrix (D := D) (R := R))ᵀ = faPsiMatrix := by
  ext a b; cases a <;> cases b <;> simp [faPsiMatrix, eq_comm]

/-- Explicit coordinate formula for `faPsiMatrix *ᵥ v` on `Sum.inl`. -/
@[simp] theorem faPsiMatrix_mulVec_inl [Fintype D] [DecidableEq D] [Fintype R]
    (v : (D ⊕ R) → ℝ) (j : D) :
    (faPsiMatrix *ᵥ v) (Sum.inl j) = v (Sum.inl j) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, faPsiMatrix]

/-- Explicit coordinate formula for `faPsiMatrix *ᵥ v` on `Sum.inr`. -/
@[simp] theorem faPsiMatrix_mulVec_inr [Fintype D] [DecidableEq D] [Fintype R]
    (v : (D ⊕ R) → ℝ) (r : R) :
    (faPsiMatrix *ᵥ v) (Sum.inr r) = (Fintype.card R : ℝ)⁻¹ * ∑ r' : R, v (Sum.inr r') := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, faPsiMatrix, Finset.mul_sum]

/-- Invariance `\Psi μ = μ` for every `μ ∈ faSimplex` (`Appendix.tex`, line 1291). -/
theorem faPsiMatrix_mulVec_of_mem_faSimplex [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    {μ : (D ⊕ R) → ℝ} (hμ : μ ∈ faSimplex) : faPsiMatrix *ᵥ μ = μ := by
  ext a; cases a with
  | inl j => simp
  | inr r =>
    rw [faPsiMatrix_mulVec_inr]
    have hconst : ∑ r' : R, μ (Sum.inr r') = (Fintype.card R : ℝ) * μ (Sum.inr r) := by
      calc ∑ r' : R, μ (Sum.inr r') = ∑ _r' : R, μ (Sum.inr r) :=
            Finset.sum_congr rfl fun r' _ ↦ hμ.2 r' r
        _ = (Fintype.card R : ℝ) * μ (Sum.inr r) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hconst, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- `\Psi` maps the full simplex `Δ` into the constrained simplex `faSimplex`. -/
theorem faPsiMatrix_mulVec_mem_faSimplex [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    {μ : (D ⊕ R) → ℝ} (hμ : IsProbDist μ) : faPsiMatrix *ᵥ μ ∈ faSimplex := by
  refine ⟨isProbDist_iff.mpr ⟨fun a ↦ ?_, ?_⟩, fun r₁ r₂ ↦ by simp⟩
  · cases a with
    | inl j => simpa using hμ.nonneg (Sum.inl j)
    | inr r =>
      rw [faPsiMatrix_mulVec_inr]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun r' _ ↦ hμ.nonneg (Sum.inr r'))
  · rw [Fintype.sum_sum_type]
    have hR_ne : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsumR : ∑ r : R, (faPsiMatrix *ᵥ μ) (Sum.inr r) = ∑ r : R, μ (Sum.inr r) := by
      simp only [faPsiMatrix_mulVec_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel_left₀ hR_ne]
    simp only [faPsiMatrix_mulVec_inl, hsumR]
    simpa [Fintype.sum_sum_type] using hμ.sum_eq_one

/-- Every log-linear policy `faPolicy M θ` belongs to `faSimplex`. -/
theorem faPolicy_mem_faSimplex [Fintype D] [Fintype R] [Nonempty R]
    (M : Matrix D D ℝ) (θ : D → ℝ) : faPolicy (R := R) M θ ∈ faSimplex := by
  have hne : Nonempty (D ⊕ R) := ⟨Sum.inr (Classical.arbitrary R)⟩
  refine ⟨isProbDist_softmax _, fun r₁ r₂ ↦ ?_⟩
  simp only [faPolicy, softmax_apply]
  have h0 : ∀ r : R, ((faFeatureMatrix (R := R) M)ᵀ *ᵥ θ) (Sum.inr r) = 0 := fun r ↦ by
    simp [Matrix.mulVec, dotProduct, faFeatureMatrix]
  rw [h0 r₁, h0 r₂]

/-- `\Psi` is non-expansive in `ℓ²`: `l2NormSq (\Psi *ᵥ v) ≤ l2NormSq v`. -/
theorem l2NormSq_faPsiMatrix_mulVec_le [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (v : (D ⊕ R) → ℝ) : l2NormSq (faPsiMatrix *ᵥ v) ≤ l2NormSq v := by
  simp only [l2NormSq_apply, Fintype.sum_sum_type, faPsiMatrix_mulVec_inl, faPsiMatrix_mulVec_inr]
  refine add_le_add le_rfl ?_
  have hR_pos : (0 : ℝ) < (Fintype.card R : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset R)
    (fun _ ↦ (1 : ℝ)) (fun r ↦ v (Sum.inr r))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, inv_pow]
  have h1 : (Fintype.card R : ℝ) * (((Fintype.card R : ℝ) ^ 2)⁻¹ * (∑ r : R, v (Sum.inr r)) ^ 2) =
      (∑ r : R, v (Sum.inr r)) ^ 2 / (Fintype.card R : ℝ) := by field_simp [hR_pos.ne']
  rw [h1, div_le_iff₀ hR_pos]; linarith

/-- Key projection identity: when `M` is invertible (`IsUnit M.det`),
`Φᵀ *ᵥ ([(Mᵀ)⁻¹ | 0] *ᵥ (\tilde{P} *ᵥ v))` equals `\Psi *ᵥ v` shifted by the constant
`-(1 / |R|) ∑_r v(inr r)`. -/
theorem faFeatureMatrix_transpose_mulVec_leftInv_pTilde [Fintype D] [DecidableEq D] [Fintype R]
    {M : Matrix D D ℝ} (hM : IsUnit M.det) (v : (D ⊕ R) → ℝ) :
    (faFeatureMatrix (R := R) M)ᵀ *ᵥ (faLeftInvMatrix (R := R) M *ᵥ (faPTildeMatrix *ᵥ v)) =
      fun a ↦ (faPsiMatrix *ᵥ v) a - (Fintype.card R : ℝ)⁻¹ * ∑ r : R, v (Sum.inr r) := by
  have hdetT : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  have hmul : Mᵀ * (Mᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Mᵀ hdetT
  have hleft : faLeftInvMatrix (R := R) M *ᵥ (faPTildeMatrix *ᵥ v) =
      (Mᵀ)⁻¹ *ᵥ (fun j : D ↦ v (Sum.inl j) - (Fintype.card R : ℝ)⁻¹ * ∑ r : R, v (Sum.inr r)) := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, faLeftInvMatrix, faPTildeMatrix,
      Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    simp [Finset.mem_univ, Finset.mul_sum, sub_eq_add_neg]
  rw [hleft]
  ext a; cases a with
  | inl j =>
    have hcoord : ((faFeatureMatrix (R := R) M)ᵀ *ᵥ
        ((Mᵀ)⁻¹ *ᵥ fun k : D ↦ v (Sum.inl k) -
          (Fintype.card R : ℝ)⁻¹ * ∑ r : R, v (Sum.inr r))) (Sum.inl j) =
        (Mᵀ *ᵥ ((Mᵀ)⁻¹ *ᵥ fun k : D ↦ v (Sum.inl k) -
          (Fintype.card R : ℝ)⁻¹ * ∑ r : R, v (Sum.inr r))) j := by
      simp [Matrix.mulVec, dotProduct, faFeatureMatrix]
    rw [hcoord, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, faPsiMatrix_mulVec_inl]
  | inr r =>
    rw [faPsiMatrix_mulVec_inr]
    simp [Matrix.mulVec, dotProduct, faFeatureMatrix]

/-- Induced full-simplex cost `f_Ψ(z) = f(Ψ z)` (`Appendix.tex`, Lemma D.8). -/
@[expose] noncomputable def faInducedCost [Fintype D] [DecidableEq D] [Fintype R]
    (f : ι → (ι → (D ⊕ R) → ℝ) → ℝ) (i : ι) (z : ι → (D ⊕ R) → ℝ) : ℝ :=
  f i (fun j ↦ faPsiMatrix *ᵥ z j)

/-- Induced full-simplex pseudo-gradient `F_Ψ(z)_i = Ψᵀ F(Ψ z)_i` (`Appendix.tex`, Eq. (D.80)). -/
@[expose] noncomputable def faInducedPseudoGrad [Fintype D] [DecidableEq D] [Fintype R]
    (F : (ι → (D ⊕ R) → ℝ) → (ι → (D ⊕ R) → ℝ)) (z : ι → (D ⊕ R) → ℝ) (i : ι) : (D ⊕ R) → ℝ :=
  faPsiMatrixᵀ *ᵥ F (fun j ↦ faPsiMatrix *ᵥ z j) i

/-- Chain rule (`Appendix.tex`, Eq. (D.80)):
`faInducedPseudoGrad F` is the exact pseudo-gradient of `faInducedCost f` on `Δ^N`. -/
theorem isPseudoGradientOn_faInduced [DecidableEq ι] [Fintype D] [DecidableEq D] [Fintype R]
    [Nonempty R] {f : ι → (ι → (D ⊕ R) → ℝ) → ℝ} {F : (ι → (D ⊕ R) → ℝ) → (ι → (D ⊕ R) → ℝ)}
    (hgrad : IsPseudoGradientOn f F) :
    IsPseudoGradientOn (faInducedCost f) (faInducedPseudoGrad F) := by
  intro z hz i
  let ψCLM : ((D ⊕ R) → ℝ) →L[ℝ] ((D ⊕ R) → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (faPsiMatrix (D := D) (R := R)))
  have hΨz : IsProfileProbDist (fun j ↦ faPsiMatrix *ᵥ z j) :=
    fun j ↦ (faPsiMatrix_mulVec_mem_faSimplex (hz j)).1
  have hcomp := (hgrad (fun j ↦ faPsiMatrix *ᵥ z j) hΨz i).comp (z i) ψCLM.hasFDerivAt
  have hfun : ((fun g ↦ f i (Function.update (fun j ↦ faPsiMatrix *ᵥ z j) i g)) ∘
        fun g ↦ faPsiMatrix *ᵥ g) = fun g ↦ faInducedCost f i (Function.update z i g) := by
    ext g; simp only [Function.comp_apply, faInducedCost]; congr 1; ext j a
    by_cases hji : j = i <;> [subst hji; skip] <;> simp [Function.update_of_ne, *]
  have hclm : (monoVecInnerCLM (F (fun j ↦ faPsiMatrix *ᵥ z j) i)).comp ψCLM =
      monoVecInnerCLM (faInducedPseudoGrad F z i) := by
    ext g
    simp only [ContinuousLinearMap.comp_apply, monoVecInnerCLM_apply]
    change vecInner (F (fun j ↦ faPsiMatrix *ᵥ z j) i) (faPsiMatrix *ᵥ g) =
      vecInner (faInducedPseudoGrad F z i) g
    simp only [faInducedPseudoGrad, vecInner_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hfun, hclm] at hcomp
  exact hcomp

/-- `faInducedPseudoGrad F` inherits monotonicity from `F`. -/
theorem isMonotonePseudoGrad_faInduced [Fintype ι] [Fintype D] [DecidableEq D] [Fintype R]
    [Nonempty R] {F : (ι → (D ⊕ R) → ℝ) → (ι → (D ⊕ R) → ℝ)}
    (hmono : IsMonotonePseudoGrad F) : IsMonotonePseudoGrad (faInducedPseudoGrad F) := by
  intro z z' hz hz'
  have h1 : IsProfileProbDist (fun j ↦ faPsiMatrix *ᵥ z j) :=
    fun j ↦ (faPsiMatrix_mulVec_mem_faSimplex (hz j)).1
  have h2 : IsProfileProbDist (fun j ↦ faPsiMatrix *ᵥ z' j) :=
    fun j ↦ (faPsiMatrix_mulVec_mem_faSimplex (hz' j)).1
  have heq : profileInner (faInducedPseudoGrad F z - faInducedPseudoGrad F z') (z - z') =
      profileInner (F (fun j ↦ faPsiMatrix *ᵥ z j) - F (fun j ↦ faPsiMatrix *ᵥ z' j))
        ((fun j ↦ faPsiMatrix *ᵥ z j) - (fun j ↦ faPsiMatrix *ᵥ z' j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply, faInducedPseudoGrad, ← Matrix.mulVec_sub, vecInner_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [heq]
  exact hmono _ _ h1 h2

/-- `faInducedPseudoGrad F` inherits `L`-smoothness from `F` with the exact same constant `L`. -/
theorem isSmoothPseudoGrad_faInduced [Fintype ι] [Fintype D] [DecidableEq D] [Fintype R]
    [Nonempty R] {L : ℝ} {F : (ι → (D ⊕ R) → ℝ) → (ι → (D ⊕ R) → ℝ)}
    (hsmooth : IsSmoothPseudoGrad L F) : IsSmoothPseudoGrad L (faInducedPseudoGrad F) := by
  intro z z' hz hz'
  have h1 : IsProfileProbDist (fun j ↦ faPsiMatrix *ᵥ z j) :=
    fun j ↦ (faPsiMatrix_mulVec_mem_faSimplex (hz j)).1
  have h2 : IsProfileProbDist (fun j ↦ faPsiMatrix *ᵥ z' j) :=
    fun j ↦ (faPsiMatrix_mulVec_mem_faSimplex (hz' j)).1
  calc profileL2NormSq (faInducedPseudoGrad F z - faInducedPseudoGrad F z')
      = ∑ i : ι, l2NormSq (faPsiMatrix *ᵥ
          (F (fun j ↦ faPsiMatrix *ᵥ z j) i - F (fun j ↦ faPsiMatrix *ᵥ z' j) i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.sub_apply, faInducedPseudoGrad, faPsiMatrix_transpose, Matrix.mulVec_sub]
    _ ≤ profileL2NormSq (F (fun j ↦ faPsiMatrix *ᵥ z j) - F (fun j ↦ faPsiMatrix *ᵥ z' j)) :=
        Finset.sum_le_sum fun i _ ↦ l2NormSq_faPsiMatrix_mulVec_le _
    _ ≤ L ^ 2 * profileL2NormSq ((fun j ↦ faPsiMatrix *ᵥ z j) - (fun j ↦ faPsiMatrix *ᵥ z' j)) :=
        hsmooth _ _ h1 h2
    _ ≤ L ^ 2 * profileL2NormSq (z - z') := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg L)
        simpa only [Pi.sub_apply, Matrix.mulVec_sub] using
          l2NormSq_faPsiMatrix_mulVec_le (z i - z' i)

/-- **Lemma D.8** (`Appendix.tex`, Appendix D.7, regularized case `τ > 0`):
under Assumption 4.1 (`IsUnit M.det`), the regularized monotone game with
log-linear function approximation Eq. (D.78) admits a finite-parameter in-class
Nash equilibrium `θ⋆`, whose unique policy profile `z⋆` belongs to `faSimplex` and coincides with
the unique full-simplex Nash equilibrium of `entrRegCost (faInducedCost f) τ`. -/
theorem lemma_func_approx_monotone [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {M : Matrix D D ℝ} (hM : IsUnit M.det)
    {f : ι → (ι → (D ⊕ R) → ℝ) → ℝ} {F : (ι → (D ⊕ R) → ℝ) → (ι → (D ⊕ R) → ℝ)} {L τ : ℝ}
    (hL : 0 ≤ L) (hτ : 0 < τ) (hgrad : IsPseudoGradientOn f F)
    (hmono : IsMonotonePseudoGrad F) (hsmooth : IsSmoothPseudoGrad L F) :
    ∃ zStar : ι → (D ⊕ R) → ℝ,
      IsMonotoneGameNE (entrRegCost (faInducedCost f) τ) zStar ∧
      (∀ i : ι, zStar i ∈ faSimplex) ∧
      (∀ i : ι, zStar i = softmax (fun a ↦ -faInducedPseudoGrad F zStar i a / τ)) ∧
      (let θStar : ι → D → ℝ := fun i ↦
        -(1 / τ) • (faLeftInvMatrix (R := R) M *ᵥ (faPTildeMatrix *ᵥ F zStar i))
       (∀ i : ι, faPolicy (R := R) M (θStar i) = zStar i) ∧
         IsInClassNE (entrRegCost f τ) (fun _ ↦ faPolicy (R := R) M) θStar) ∧
      (∀ θ : ι → D → ℝ,
        IsInClassNE (entrRegCost f τ) (fun _ ↦ faPolicy (R := R) M) θ ↔
          IsMonotoneGameNE (entrRegCost (faInducedCost f) τ)
            (fun i ↦ faPolicy (R := R) M (θ i))) := by
  have hne_DR : Nonempty (D ⊕ R) := ⟨Sum.inr (Classical.arbitrary R)⟩
  have hgradΨ := isPseudoGradientOn_faInduced hgrad
  have hmonoΨ := isMonotonePseudoGrad_faInduced hmono
  have hsmoothΨ := isSmoothPseudoGrad_faInduced hsmooth
  obtain ⟨zStar, hneΨ, hsmΨ, -, -⟩ :=
    lemma_optimal_solution_N_player hL hτ hgradΨ hmonoΨ hsmoothΨ
  have hzStar_mem : ∀ i : ι, zStar i ∈ faSimplex := fun i ↦ by
    refine ⟨(isMonotoneGameNE_iff.mp hneΨ).1 i, fun r₁ r₂ ↦ ?_⟩
    rw [hsmΨ i, softmax_apply, softmax_apply]
    simp [faInducedPseudoGrad, faPsiMatrix_transpose]
  have hΨzStar : (fun j ↦ faPsiMatrix *ᵥ zStar j) = zStar :=
    funext fun j ↦ faPsiMatrix_mulVec_of_mem_faSimplex (hzStar_mem j)
  let θStar : ι → D → ℝ :=
    fun i ↦ -(1 / τ) • (faLeftInvMatrix (R := R) M *ᵥ (faPTildeMatrix *ᵥ F zStar i))
  have hpol_eq : ∀ i : ι, faPolicy (R := R) M (θStar i) = zStar i := fun i ↦ by
    have hlin : (faFeatureMatrix (R := R) M)ᵀ *ᵥ θStar i =
        fun a ↦ (-faInducedPseudoGrad F zStar i a / τ) +
          ((Fintype.card R : ℝ)⁻¹ * ∑ r : R, F zStar i (Sum.inr r)) / τ := by
      dsimp only [θStar]
      rw [Matrix.mulVec_smul, faFeatureMatrix_transpose_mulVec_leftInv_pTilde hM]
      ext a
      simp only [Pi.smul_apply, smul_eq_mul, faInducedPseudoGrad, faPsiMatrix_transpose, hΨzStar]
      field_simp [hτ.ne']; ring
    rw [faPolicy, hlin, softmax_add_const, ← hsmΨ i]
  have hequiv : ∀ θ : ι → D → ℝ,
      IsInClassNE (entrRegCost f τ) (fun _ ↦ faPolicy (R := R) M) θ ↔
        IsMonotoneGameNE (entrRegCost (faInducedCost f) τ)
          (fun i ↦ faPolicy (R := R) M (θ i)) := by
    intro θ
    set z : ι → (D ⊕ R) → ℝ := fun i ↦ faPolicy (R := R) M (θ i)
    have hz_mem : ∀ i, z i ∈ faSimplex := fun i ↦ faPolicy_mem_faSimplex M (θ i)
    have hz_prob : IsProfileProbDist z := fun i ↦ (hz_mem i).1
    have hcost_eq : ∀ i (g : (D ⊕ R) → ℝ), g ∈ faSimplex →
        entrRegCost (faInducedCost f) τ i (Function.update z i g) =
          entrRegCost f τ i (Function.update z i g) := fun i g hg ↦ by
      simp only [entrRegCost_apply, faInducedCost]
      congr 2; ext j a
      by_cases hji : j = i
      · subst hji; simp [faPsiMatrix_mulVec_of_mem_faSimplex hg]
      · simp [Function.update_of_ne hji, faPsiMatrix_mulVec_of_mem_faSimplex (hz_mem j)]
    have hcost_self : ∀ i, entrRegCost (faInducedCost f) τ i z = entrRegCost f τ i z := fun i ↦ by
      simpa using hcost_eq i (z i) (hz_mem i)
    constructor
    · intro hne_in
      rw [isMonotoneGameNE_entrRegCost_iff_softmax hL hτ hgradΨ hmonoΨ hsmoothΨ hz_prob]
      let φ : ι → (D ⊕ R) → ℝ := fun i ↦ (faFeatureMatrix (R := R) M)ᵀ *ᵥ θ i
      have hφ_ne : IsInClassNE (entrRegCost (faInducedCost f) τ) (fun _ ↦ softmax) φ := by
        rw [isInClassNE_iff]; intro i ψ
        set p : (D ⊕ R) → ℝ := softmax ψ
        set q : (D ⊕ R) → ℝ := faPsiMatrix *ᵥ p
        have hp_prob : IsProbDist p := isProbDist_softmax ψ
        have hq_mem : q ∈ faSimplex := faPsiMatrix_mulVec_mem_faSimplex hp_prob
        have hq_pos : ∀ a, 0 < q a := fun a ↦ by
          cases a with
          | inl j => simpa [q] using softmax_pos ψ (Sum.inl j)
          | inr r =>
            rw [show q (Sum.inr r) = (Fintype.card R : ℝ)⁻¹ * ∑ r' : R, p (Sum.inr r') from
              faPsiMatrix_mulVec_inr p r]
            exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
              (Finset.sum_pos (fun r' _ ↦ softmax_pos ψ (Sum.inr r')) Finset.univ_nonempty)
        have hH_le : shannonEntropy p ≤ shannonEntropy q := by
          have hkl_nn : 0 ≤ discreteKLDiv p q := discreteKLDiv_nonneg hp_prob.nonneg
            hq_mem.1.nonneg hp_prob.sum_eq_one hq_mem.1.sum_eq_one
            fun a ha ↦ absurd ha (hq_pos a).ne'
          have hlogq : ∑ a : D ⊕ R, p a * Real.log (q a) = ∑ a : D ⊕ R, q a * Real.log (q a) := by
            rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
            congr 1
            · exact Finset.sum_congr rfl fun j _ ↦ by simp [q]
            · let r₀ : R := Classical.arbitrary R
              have hR_ne : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              have hconst : ∀ u : (D ⊕ R) → ℝ,
                  ∑ r : R, u (Sum.inr r) * Real.log (q (Sum.inr r)) =
                    (∑ r : R, u (Sum.inr r)) * Real.log (q (Sum.inr r₀)) := fun u ↦ by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hq_mem.2 r r₀]
              have hsum_eq : ∑ r : R, q (Sum.inr r) = ∑ r : R, p (Sum.inr r) := by
                simp only [q, faPsiMatrix_mulVec_inr, Finset.sum_const, Finset.card_univ,
                  nsmul_eq_mul, mul_inv_cancel_left₀ hR_ne]
              rw [hconst p, hconst q, hsum_eq]
          have hkl_eq : discreteKLDiv p q = shannonEntropy q - shannonEntropy p := by
            rw [discreteKLDiv_eq_sum_log_sub hq_pos, shannonEntropy_eq_neg_sum_mul_log,
              shannonEntropy_eq_neg_sum_mul_log]
            have hsplit : ∑ a : D ⊕ R, p a * (Real.log (p a) - Real.log (q a)) =
                (∑ a : D ⊕ R, p a * Real.log (p a)) - ∑ a : D ⊕ R, p a * Real.log (q a) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hsplit, hlogq]; ring
          linarith
        let r₀ : R := Classical.arbitrary R
        let θ_q : D → ℝ :=
          (Mᵀ)⁻¹ *ᵥ fun j : D ↦ Real.log (q (Sum.inl j)) - Real.log (q (Sum.inr r₀))
        have hpol_q : faPolicy (R := R) M θ_q = q := by
          have hmul : Mᵀ * (Mᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Mᵀ (by rwa [Matrix.det_transpose])
          have hlin : (faFeatureMatrix (R := R) M)ᵀ *ᵥ θ_q =
              fun a ↦ Real.log (q a) + (-Real.log (q (Sum.inr r₀))) := by
            ext a; cases a with
            | inl j =>
              have hc : ((faFeatureMatrix (R := R) M)ᵀ *ᵥ θ_q) (Sum.inl j) = (Mᵀ *ᵥ θ_q) j := by
                simp [Matrix.mulVec, dotProduct, faFeatureMatrix]
              rw [hc]; dsimp only [θ_q]; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]; ring
            | inr r => simp [Matrix.mulVec, dotProduct, faFeatureMatrix, hq_mem.2 r r₀]
          rw [faPolicy, hlin, softmax_add_const, softmax_log_eq hq_mem.1 hq_pos]
        have hmin_q : entrRegCost f τ i z ≤ entrRegCost f τ i (Function.update z i q) := by
          simpa [z, hpol_q] using isInClassNE_iff.mp hne_in i θ_q
        have hΨupd : faInducedCost f i (Function.update z i p) = f i (Function.update z i q) := by
          simp only [faInducedCost]; congr 1; ext j a
          by_cases hji : j = i
          · subst hji; simp [q]
          · simp [Function.update_of_ne hji, faPsiMatrix_mulVec_of_mem_faSimplex (hz_mem j)]
        change entrRegCost (faInducedCost f) τ i z ≤
          entrRegCost (faInducedCost f) τ i (Function.update z i p)
        rw [hcost_self i]
        simp only [entrRegCost_apply, Function.update_self, hΨupd] at hmin_q ⊢; nlinarith
      exact (isInClassNE_entrRegCost_iff_softmax hτ hgradΨ hmonoΨ).mp hφ_ne
    · intro hne_full; rw [isInClassNE_iff]; intro i θ_i
      have h := (isMonotoneGameNE_iff.mp hne_full).2 i (faPolicy (R := R) M θ_i)
        (faPolicy_mem_faSimplex M θ_i).1
      rwa [hcost_self i, hcost_eq i _ (faPolicy_mem_faSimplex M θ_i)] at h
  refine ⟨zStar, hneΨ, hzStar_mem, hsmΨ, ⟨hpol_eq, ?_⟩, hequiv⟩
  rw [hequiv θStar, show (fun i ↦ faPolicy (R := R) M (θStar i)) = zStar from funext hpol_eq]
  exact hneΨ

/-- **Unregularized policy-space NE in `faSimplex`** (`τ = 0` companion to
`lemma_func_approx_monotone`): an unregularized Nash equilibrium always exists in the closed
constrained simplex `faSimplex^N` (note: a finite-parameter unregularized in-class NE may fail to
exist when every equilibrium lies on the boundary of `faSimplex`). -/
theorem exists_faPolicySpaceNE_unreg [Fintype ι] [DecidableEq ι] [Fintype D]
    [Fintype R] [Nonempty R] {f : ι → (ι → (D ⊕ R) → ℝ) → ℝ}
    {F : (ι → (D ⊕ R) → ℝ) → (ι → (D ⊕ R) → ℝ)} {L : ℝ} (hL : 0 ≤ L)
    (hgrad : IsPseudoGradientOn f F) (hmono : IsMonotonePseudoGrad F)
    (hsmooth : IsSmoothPseudoGrad L F) :
    ∃ zStar : ι → (D ⊕ R) → ℝ,
      GameTheory.IsNashEquilibriumOn (fun _ ↦ faSimplex (D := D) (R := R)) (fun i w ↦ -f i w)
        zStar := by
  classical
  have hne_DR : Nonempty (D ⊕ R) := ⟨Sum.inr (Classical.arbitrary R)⟩
  obtain ⟨z, hz_ne⟩ := exists_isMonotoneGameNE_of_monotone_smooth hL
    (isPseudoGradientOn_faInduced hgrad) (isMonotonePseudoGrad_faInduced hmono)
    (isSmoothPseudoGrad_faInduced hsmooth)
  refine ⟨fun j ↦ faPsiMatrix *ᵥ z j, GameTheory.isNashEquilibriumOn_iff.mpr ⟨fun i ↦
    faPsiMatrix_mulVec_mem_faSimplex ((isMonotoneGameNE_iff.mp hz_ne).1 i), fun i g hg ↦ ?_⟩⟩
  rw [neg_le_neg_iff]
  have h := (isMonotoneGameNE_iff.mp hz_ne).2 i g hg.1
  simp only [faInducedCost] at h
  have hupd : (fun j ↦ faPsiMatrix *ᵥ Function.update z i g j) =
      Function.update (fun j ↦ faPsiMatrix *ᵥ z j) i g := by
    ext j a
    by_cases hji : j = i
    · subst hji; simp [faPsiMatrix_mulVec_of_mem_faSimplex hg]
    · simp [Function.update_of_ne hji]
  rwa [hupd] at h

/-- Coupled parameter iterates `(θ_t, θ̄_t)` of Optimistic NPG under linear function approximation
(`Appendix.tex`, Appendix D.7 Corollary):
`θ̄_{t+1,i} = (1 - η τ) θ_{t,i} - η [(Mᵀ)⁻¹ | 0] \tilde{P} F(z̄_t)_i`,
`θ_{t+1,i} = (1 - η τ) θ_{t,i} - η [(Mᵀ)⁻¹ | 0] \tilde{P} F(z̄_{t+1})_i`. -/
@[expose] noncomputable def faOgdaMonotonePair [Fintype D] [DecidableEq D] [Fintype R]
    (M : Matrix D D ℝ) (F : (ι → (D ⊕ R) → ℝ) → (ι → (D ⊕ R) → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → D → ℝ) : ℕ → (ι → D → ℝ) × (ι → D → ℝ)
  | 0 => (θ₀, θBar₀)
  | t + 1 =>
    let prev := faOgdaMonotonePair M F η τ θ₀ θBar₀ t
    let L_M := faLeftInvMatrix (R := R) M
    let θBarNext := fun i ↦
      (1 - η * τ) • prev.1 i -
        η • (L_M *ᵥ (faPTildeMatrix *ᵥ F (fun j ↦ faPolicy M (prev.2 j)) i))
    let θNext := fun i ↦
      (1 - η * τ) • prev.1 i -
        η • (L_M *ᵥ (faPTildeMatrix *ᵥ F (fun j ↦ faPolicy M (θBarNext j)) i))
    (θNext, θBarNext)

/-- Main low-dimensional parameter sequence `θ_t` of FA Optimistic NPG. -/
@[expose] noncomputable def faOgdaMonotoneTheta [Fintype D] [DecidableEq D] [Fintype R]
    (M : Matrix D D ℝ) (F : (ι → (D ⊕ R) → ℝ) → (ι → (D ⊕ R) → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → D → ℝ) (t : ℕ) : ι → D → ℝ :=
  (faOgdaMonotonePair M F η τ θ₀ θBar₀ t).1

/-- Extrapolated low-dimensional parameter sequence `θ̄_t` of FA Optimistic NPG. -/
@[expose] noncomputable def faOgdaMonotoneThetaBar [Fintype D] [DecidableEq D] [Fintype R]
    (M : Matrix D D ℝ) (F : (ι → (D ⊕ R) → ℝ) → (ι → (D ⊕ R) → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → D → ℝ) (t : ℕ) : ι → D → ℝ :=
  (faOgdaMonotonePair M F η τ θ₀ θBar₀ t).2

/-- Main log-linear policy profile `z_t` of FA Optimistic NPG. -/
@[expose] noncomputable def faOgdaMonotonePolicy [Fintype D] [DecidableEq D] [Fintype R]
    (M : Matrix D D ℝ) (F : (ι → (D ⊕ R) → ℝ) → (ι → (D ⊕ R) → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → D → ℝ) (t : ℕ) (i : ι) : (D ⊕ R) → ℝ :=
  faPolicy M (faOgdaMonotoneTheta M F η τ θ₀ θBar₀ t i)

/-- Extrapolated log-linear policy profile `z̄_t` of FA Optimistic NPG. -/
@[expose] noncomputable def faOgdaMonotonePolicyBar [Fintype D] [DecidableEq D] [Fintype R]
    (M : Matrix D D ℝ) (F : (ι → (D ⊕ R) → ℝ) → (ι → (D ⊕ R) → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → D → ℝ) (t : ℕ) (i : ι) : (D ⊕ R) → ℝ :=
  faPolicy M (faOgdaMonotoneThetaBar M F η τ θ₀ θBar₀ t i)

/-- Exact policy-space equivalence between FA Optimistic NPG and tabular Optimistic NPG on the
induced operator `faInducedPseudoGrad F`. -/
theorem faOgdaMonotonePolicy_eq_ogdaMonotonePolicy [Fintype D] [DecidableEq D] [Fintype R]
    [Nonempty R] {M : Matrix D D ℝ} (hM : IsUnit M.det)
    (F : (ι → (D ⊕ R) → ℝ) → (ι → (D ⊕ R) → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → D → ℝ) (t : ℕ) :
    let φ₀ : ι → (D ⊕ R) → ℝ := fun i ↦ (faFeatureMatrix (R := R) M)ᵀ *ᵥ θ₀ i
    let φBar₀ : ι → (D ⊕ R) → ℝ := fun i ↦ (faFeatureMatrix (R := R) M)ᵀ *ᵥ θBar₀ i
    faOgdaMonotonePolicy M F η τ θ₀ θBar₀ t =
        ogdaMonotonePolicy (faInducedPseudoGrad F) η τ φ₀ φBar₀ t ∧
      faOgdaMonotonePolicyBar M F η τ θ₀ θBar₀ t =
        ogdaMonotonePolicyBar (faInducedPseudoGrad F) η τ φ₀ φBar₀ t := by
  intro φ₀ φBar₀
  have hne_DR : Nonempty (D ⊕ R) := ⟨Sum.inr (Classical.arbitrary R)⟩
  have hstep_gen : ∀ {θ_a : ι → D → ℝ} {φ_a : ι → (D ⊕ R) → ℝ}
      {z_fa z_tab : ι → (D ⊕ R) → ℝ},
      (∀ i, ∃ c : ℝ, (faFeatureMatrix (R := R) M)ᵀ *ᵥ θ_a i = fun a ↦ φ_a i a + c) →
      (∀ i, z_fa i ∈ faSimplex) → z_fa = z_tab →
      ∀ i : ι, ∃ c : ℝ,
        (faFeatureMatrix (R := R) M)ᵀ *ᵥ
          ((1 - η * τ) • θ_a i - η • (faLeftInvMatrix (R := R) M *ᵥ (faPTildeMatrix *ᵥ F z_fa i))) =
        fun a ↦ ((1 - η * τ) • φ_a i - η • faInducedPseudoGrad F z_tab i) a + c := by
    intro θ_a φ_a z_fa z_tab hθ hz_mem hzeq i
    obtain ⟨c₁, hc₁⟩ := hθ i
    have hΨ : (fun j ↦ faPsiMatrix *ᵥ z_tab j) = z_fa :=
      hzeq ▸ funext fun j ↦ faPsiMatrix_mulVec_of_mem_faSimplex (hz_mem j)
    refine ⟨(1 - η * τ) * c₁ + η * ((Fintype.card R : ℝ)⁻¹ * ∑ r : R, F z_fa i (Sum.inr r)), ?_⟩
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hc₁,
      faFeatureMatrix_transpose_mulVec_leftInv_pTilde hM]
    ext a
    simp only [faInducedPseudoGrad, faPsiMatrix_transpose, hΨ, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hshift : ∀ k : ℕ,
      (∀ i : ι, ∃ c : ℝ,
        (faFeatureMatrix (R := R) M)ᵀ *ᵥ faOgdaMonotoneTheta M F η τ θ₀ θBar₀ k i =
          fun a ↦ ogdaMonotoneTheta (faInducedPseudoGrad F) η τ φ₀ φBar₀ k i a + c) ∧
      (∀ i : ι, ∃ c : ℝ,
        (faFeatureMatrix (R := R) M)ᵀ *ᵥ faOgdaMonotoneThetaBar M F η τ θ₀ θBar₀ k i =
          fun a ↦ ogdaMonotoneThetaBar (faInducedPseudoGrad F) η τ φ₀ φBar₀ k i a + c) := by
    intro k; induction k with
    | zero =>
      exact ⟨fun i ↦ ⟨0, by ext a; simp [faOgdaMonotoneTheta, faOgdaMonotonePair, φ₀]⟩,
        fun i ↦ ⟨0, by ext a; simp [faOgdaMonotoneThetaBar, faOgdaMonotonePair, φBar₀]⟩⟩
    | succ k ih =>
      have hbar_pol : faOgdaMonotonePolicyBar M F η τ θ₀ θBar₀ k =
          ogdaMonotonePolicyBar (faInducedPseudoGrad F) η τ φ₀ φBar₀ k := by
        ext i a; obtain ⟨c, hc⟩ := ih.2 i
        simp only [faOgdaMonotonePolicyBar, faPolicy, hc, softmax_add_const,
          ogdaMonotonePolicyBar_apply]
      have hstep_bar : ∀ i : ι, ∃ c : ℝ,
          (faFeatureMatrix (R := R) M)ᵀ *ᵥ faOgdaMonotoneThetaBar M F η τ θ₀ θBar₀ (k + 1) i =
            fun a ↦ ogdaMonotoneThetaBar (faInducedPseudoGrad F) η τ φ₀ φBar₀ (k + 1) i a + c :=
        hstep_gen ih.1 (fun j ↦ faPolicy_mem_faSimplex M _) hbar_pol
      have hbar_pol_s : faOgdaMonotonePolicyBar M F η τ θ₀ θBar₀ (k + 1) =
          ogdaMonotonePolicyBar (faInducedPseudoGrad F) η τ φ₀ φBar₀ (k + 1) := by
        ext i a; obtain ⟨c, hc⟩ := hstep_bar i
        simp only [faOgdaMonotonePolicyBar, faPolicy, hc, softmax_add_const,
          ogdaMonotonePolicyBar_apply]
      exact ⟨hstep_gen ih.1 (fun j ↦ faPolicy_mem_faSimplex M _) hbar_pol_s, hstep_bar⟩
  exact ⟨by ext i a; obtain ⟨c, hc⟩ := (hshift t).1 i
            simp only [faOgdaMonotonePolicy, faPolicy, hc, softmax_add_const,
              ogdaMonotonePolicy_apply],
         by ext i a; obtain ⟨c, hc⟩ := (hshift t).2 i
            simp only [faOgdaMonotonePolicyBar, faPolicy, hc, softmax_add_const,
              ogdaMonotonePolicyBar_apply]⟩

/-- **FA Monotone Corollary** (`Appendix.tex`, Appendix D.7, lines 1272–1282):
for FA Optimistic NPG under `IsUnit M.det` and stepsize `0 < η < 1 / (2 (N + 4) L + 2 τ)`, both
the policy KL divergence and the squared low-dimensional parameter distance to
`θ⋆_i = -(1 / τ) [(Mᵀ)⁻¹ | 0] \tilde{P} F(z⋆)_i` converge linearly, with explicit feature-matrix
left-inverse norm factor `matrixFrobSq (faLeftInvMatrix M * faPTildeMatrix)`. -/
theorem cor_fa_ogda_monotone_conv [Fintype ι] [Nonempty ι] [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {M : Matrix D D ℝ} (hM : IsUnit M.det)
    {F : (ι → (D ⊕ R) → ℝ) → (ι → (D ⊕ R) → ℝ)} {L η τ : ℝ} (hL : 0 ≤ L) (hτ : 0 < τ) (hη : 0 < η)
    (hstep_sz : η < 1 / (2 * ((Fintype.card ι : ℝ) + 4) * L + 2 * τ))
    (hmono : IsMonotonePseudoGrad F) (hsmooth : IsSmoothPseudoGrad L F)
    {zStar : ι → (D ⊕ R) → ℝ} (hzStar : IsProfileProbDist zStar)
    (hsmΨ : ∀ i : ι, zStar i = softmax (fun a ↦ -faInducedPseudoGrad F zStar i a / τ))
    (θ₀ : ι → D → ℝ) (t : ℕ) :
    let z := faOgdaMonotonePolicy M F η τ θ₀ θ₀
    let zBar := faOgdaMonotonePolicyBar M F η τ θ₀ θ₀
    let θ := faOgdaMonotoneTheta M F η τ θ₀ θ₀
    let K : ℝ := matrixFrobSq (faLeftInvMatrix (R := R) M * faPTildeMatrix)
    let θStar : ι → D → ℝ := fun i ↦
      -(1 / τ) • (faLeftInvMatrix (R := R) M *ᵥ (faPTildeMatrix *ᵥ F zStar i))
    let C : ℝ := 4 * η ^ 2 * K * L ^ 2 * (1 + (1 - η * τ) ^ 2 / (η * τ)) * profileKL zStar (z 0)
    let V₀ : ℝ := profileL2NormSq (θ 0 - θStar) + 2 * (Fintype.card ι : ℝ) * C / (η * τ)
    max (profileKL zStar (z t)) (profileKL zStar (zBar (t + 1))) ≤
        (1 - η * τ) ^ t * (2 * profileKL zStar (z 0)) ∧
      profileL2NormSq (θ (t + 1) - θStar) ≤ (1 - η * τ / 2) ^ t * V₀ := by
  intro z zBar θ K θStar C V₀
  have hne_DR : Nonempty (D ⊕ R) := ⟨Sum.inr (Classical.arbitrary R)⟩
  let φ₀ : ι → (D ⊕ R) → ℝ := fun i ↦ (faFeatureMatrix (R := R) M)ᵀ *ᵥ θ₀ i
  have hpol : ∀ k, z k = ogdaMonotonePolicy (faInducedPseudoGrad F) η τ φ₀ φ₀ k ∧
      zBar k = ogdaMonotonePolicyBar (faInducedPseudoGrad F) η τ φ₀ φ₀ k :=
    fun k ↦ faOgdaMonotonePolicy_eq_ogdaMonotonePolicy hM F η τ θ₀ θ₀ k
  have hkl_all : ∀ k, profileKL zStar (z k) ≤ (1 - η * τ) ^ k * profileKL zStar (z 0) ∧
      profileKL zStar (zBar (k + 1)) ≤ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) := fun k ↦ by
    rw [(hpol k).1, (hpol (k + 1)).2, (hpol 0).1]
    exact ogdaMonotone_kl_decay hL hτ hη hstep_sz (isMonotonePseudoGrad_faInduced hmono)
      (isSmoothPseudoGrad_faInduced hsmooth) hzStar hsmΨ φ₀ k
  have hN_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hητ_pos : 0 < η * τ := mul_pos hη hτ
  have hητ_lt_half : η * τ < 1 / 2 := by
    have h1 := (lt_div_iff₀ (show 0 < 2 * ((Fintype.card ι : ℝ) + 4) * L + 2 * τ by nlinarith)).mp
      hstep_sz
    nlinarith [mul_nonneg hη.le hL]
  have hkl0_nn : 0 ≤ profileKL zStar (z 0) :=
    profileKL_nonneg hzStar (fun i ↦ isProbDist_softmax _)
      fun i a ha ↦ absurd ha (softmax_pos _ a).ne'
  have hK_nn : 0 ≤ K := matrixFrobSq_nonneg _
  have hfac_nn : 0 ≤ 1 + (1 - η * τ) ^ 2 / (η * τ) :=
    add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hητ_pos.le)
  refine ⟨max_le (by nlinarith [(hkl_all t).1, pow_nonneg (show 0 ≤ 1 - η * τ by linarith) t])
    (by linarith [(hkl_all t).2]),
    profile_param_decay_of_step hητ_pos (by linarith) (by dsimp only [C]; positivity)
      (fun i k ↦ ?_) t⟩
  let Q := faLeftInvMatrix (R := R) M * faPTildeMatrix
  have hdiff : θ (k + 1) i - θStar i =
      (1 - η * τ) • (θ k i - θStar i) + η • (Q *ᵥ (F zStar i - F (zBar (k + 1)) i)) := by
    have hstep_k : θ (k + 1) i = (1 - η * τ) • θ k i - η • (Q *ᵥ F (zBar (k + 1)) i) := by
      change (1 - η * τ) • θ k i -
          η • (faLeftInvMatrix (R := R) M *ᵥ (faPTildeMatrix *ᵥ F (zBar (k + 1)) i)) = _
      rw [Matrix.mulVec_mulVec]
    have hstar_k : θStar i = -(1 / τ) • (Q *ᵥ F zStar i) := by
      dsimp only [θStar, Q]; rw [Matrix.mulVec_mulVec]
    rw [hstep_k, Matrix.mulVec_sub]
    ext d
    have hsd := congrFun hstar_k d
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsd ⊢
    rw [hsd]; field_simp [hτ.ne']; ring
  rw [hdiff]
  have hstep := lyapunov_param_step_half hητ_pos (θ k i - θStar i)
    (η • (Q *ᵥ (F zStar i - F (zBar (k + 1)) i)))
  have herr : l2NormSq (η • (Q *ᵥ (F zStar i - F (zBar (k + 1)) i))) ≤
      4 * η ^ 2 * K * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) := by
    rw [l2NormSq_smul]
    have hsingle : l2NormSq (F zStar i - F (zBar (k + 1)) i) ≤
        profileL2NormSq (F zStar - F (zBar (k + 1))) :=
      Finset.single_le_sum (f := fun j ↦ l2NormSq (F zStar j - F (zBar (k + 1)) j))
        (fun j _ ↦ l2NormSq_nonneg _) (Finset.mem_univ i)
    have hpin : profileL2NormSq (zStar - zBar (k + 1)) ≤
        2 * profileKL zStar (zBar (k + 1)) := by
      rw [profileL2NormSq_sub_eq_sum_l2Dist_sq]
      exact sum_l2Dist_sq_le_two_mul_profileKL hzStar (fun j ↦ isProbDist_softmax _)
        fun j a ha ↦ absurd ha (softmax_pos _ a).ne'
    have hQ := l2NormSq_mulVec_le_frobSq Q (F zStar i - F (zBar (k + 1)) i)
    have hbound : l2NormSq (F zStar i - F (zBar (k + 1)) i) ≤
        4 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) :=
      calc l2NormSq (F zStar i - F (zBar (k + 1)) i)
          ≤ L ^ 2 * profileL2NormSq (zStar - zBar (k + 1)) :=
            hsingle.trans (hsmooth _ _ hzStar (fun j ↦ isProbDist_softmax _))
        _ ≤ L ^ 2 * (2 * (2 * (1 - η * τ) ^ k * profileKL zStar (z 0))) :=
            mul_le_mul_of_nonneg_left (by linarith [(hkl_all k).2]) (sq_nonneg L)
        _ = 4 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) := by ring
    calc η ^ 2 * l2NormSq (Q *ᵥ (F zStar i - F (zBar (k + 1)) i))
        ≤ η ^ 2 * (K * l2NormSq (F zStar i - F (zBar (k + 1)) i)) :=
          mul_le_mul_of_nonneg_left hQ (sq_nonneg η)
      _ ≤ η ^ 2 * (K * (4 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound hK_nn) (sq_nonneg η)
      _ = 4 * η ^ 2 * K * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) := by ring
  calc l2NormSq ((1 - η * τ) • (θ k i - θStar i) +
        η • (Q *ᵥ (F zStar i - F (zBar (k + 1)) i)))
      ≤ (1 - η * τ / 2) * l2NormSq (θ k i - θStar i) +
          (1 + (1 - η * τ) ^ 2 / (η * τ)) *
            (4 * η ^ 2 * K * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0)) := by
        have hquad : 1 - η * τ + (η * τ) ^ 2 ≤ 1 - η * τ / 2 := by nlinarith
        exact hstep.trans (add_le_add (mul_le_mul_of_nonneg_right hquad (l2NormSq_nonneg _))
          (mul_le_mul_of_nonneg_left herr hfac_nn))
    _ = (1 - η * τ / 2) * l2NormSq (θ k i - θStar i) + C * (1 - η * τ) ^ k := by
        dsimp only [C]; ring

/-- **Small-`τ` unregularized `ε`-in-class NE guarantee under linear function approximation**
(`Appendix.tex`, Corollary D.9, lines 1272–1282): running FA Optimistic NPG from `θ_0 = 0` with
`τ = ε / (4 N log |D ⊕ R|)` produces an `ε`-in-class NE (Definition D.3) of the unregularized
monotone game under `faPolicy M`, using only Assumption 5.1 (`IsPseudoGradientOn`,
`IsMonotonePseudoGrad`, `IsSmoothPseudoGrad`). -/
theorem cor_fa_small_tau_N_player [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [Nontrivial (D ⊕ R)]
    {M : Matrix D D ℝ} (hM : IsUnit M.det)
    {f : ι → (ι → (D ⊕ R) → ℝ) → ℝ} {F : (ι → (D ⊕ R) → ℝ) → (ι → (D ⊕ R) → ℝ)}
    {L ε η : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (hgrad : IsPseudoGradientOn f F) (hmono : IsMonotonePseudoGrad F)
    (hsmooth : IsSmoothPseudoGrad L F) (hη : 0 < η)
    (hstep_sz : η < 1 / (2 * ((Fintype.card ι : ℝ) + 4) * L +
      2 * (ε / (4 * (Fintype.card ι : ℝ) * Real.log (Fintype.card (D ⊕ R))))))
    {T : ℕ}
    (hT : (1 / (η * (ε / (4 * (Fintype.card ι : ℝ) * Real.log (Fintype.card (D ⊕ R)))))) *
        Real.log (8 * (monotoneGradBound F L) ^ 2 * (Fintype.card ι : ℝ) *
          Real.log (Fintype.card (D ⊕ R)) / ε ^ 2) ≤ (T : ℝ)) :
    let τ := ε / (4 * (Fintype.card ι : ℝ) * Real.log (Fintype.card (D ⊕ R)))
    IsInClassEpsNE f (fun _ ↦ faPolicy (R := R) M) ε (faOgdaMonotoneTheta M F η τ 0 0 T) := by
  intro τ
  let zUnif : ι → (D ⊕ R) → ℝ := fun _ _ ↦ (Fintype.card (D ⊕ R) : ℝ)⁻¹
  have hΨ_u : (fun j ↦ faPsiMatrix *ᵥ zUnif j) = zUnif := funext fun j ↦
    faPsiMatrix_mulVec_of_mem_faSimplex ⟨GameTheory.isProbDist_uniform, fun _ _ ↦ rfl⟩
  have hB_le : monotoneGradBound (faInducedPseudoGrad (D := D) (R := R) F) L ≤
      monotoneGradBound F L := monotoneGradBound_le_of_uniform <| Finset.sum_le_sum fun i _ ↦ by
    have hfu : faInducedPseudoGrad (D := D) (R := R) F zUnif i = faPsiMatrix *ᵥ F zUnif i := by
      simp only [faInducedPseudoGrad, faPsiMatrix_transpose]
      exact congrArg (fun g ↦ faPsiMatrix *ᵥ F g i) hΨ_u
    change l2NormSq (faInducedPseudoGrad (D := D) (R := R) F zUnif i) ≤ l2NormSq (F zUnif i)
    rw [hfu]; exact l2NormSq_faPsiMatrix_mulVec_le (F zUnif i)
  have hB_pos := monotoneGradBound_pos (faInducedPseudoGrad (D := D) (R := R) F) hL
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_pos : 0 < Real.log (Fintype.card (D ⊕ R)) :=
    Real.log_pos (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have harg_pos : 0 < 8 * (monotoneGradBound (faInducedPseudoGrad (D := D) (R := R) F) L) ^ 2 *
      (Fintype.card ι : ℝ) * Real.log (Fintype.card (D ⊕ R)) / ε ^ 2 := by positivity
  have hT_ind : (1 / (η * τ)) * Real.log
      (8 * (monotoneGradBound (faInducedPseudoGrad (D := D) (R := R) F) L) ^ 2 *
        (Fintype.card ι : ℝ) * Real.log (Fintype.card (D ⊕ R)) / ε ^ 2) ≤ (T : ℝ) := by
    have hsq : (monotoneGradBound (faInducedPseudoGrad (D := D) (R := R) F) L) ^ 2 ≤
        (monotoneGradBound F L) ^ 2 := by nlinarith [hB_pos.le, hB_le]
    exact (mul_le_mul_of_nonneg_left
      (Real.log_le_log harg_pos (by gcongr)) (by positivity)).trans hT
  have htab := (cor_small_tau_N_player hL hε (isPseudoGradientOn_faInduced hgrad)
    (isMonotonePseudoGrad_faInduced hmono) (isSmoothPseudoGrad_faInduced hsmooth)
    hη hstep_sz hT_ind).1
  have hpol_eq : faOgdaMonotonePolicy M F η τ 0 0 T =
      ogdaMonotonePolicy (faInducedPseudoGrad F) η τ 0 0 T := by
    simpa only [show (fun i : ι ↦ (faFeatureMatrix (R := R) M)ᵀ *ᵥ (0 : ι → D → ℝ) i) = 0 by
      ext i a; simp] using (faOgdaMonotonePolicy_eq_ogdaMonotonePolicy hM F η τ 0 0 T).1
  rw [isInClassEpsNE_iff]; intro i θ_i
  have h := (isMonotoneGameEpsNE_iff.mp htab).2 i (faPolicy (R := R) M θ_i)
    (faPolicy_mem_faSimplex M θ_i).1
  rw [← hpol_eq] at h
  have hΨ_T : (fun j ↦ faPsiMatrix *ᵥ faOgdaMonotonePolicy M F η τ 0 0 T j) =
      faOgdaMonotonePolicy M F η τ 0 0 T :=
    funext fun j ↦ faPsiMatrix_mulVec_of_mem_faSimplex (faPolicy_mem_faSimplex M _)
  have hΨ_upd : (fun j ↦ faPsiMatrix *ᵥ
        Function.update (faOgdaMonotonePolicy M F η τ 0 0 T) i (faPolicy (R := R) M θ_i) j) =
      Function.update (faOgdaMonotonePolicy M F η τ 0 0 T) i (faPolicy (R := R) M θ_i) := by
    ext j a
    by_cases hji : j = i
    · subst hji; simp [faPsiMatrix_mulVec_of_mem_faSimplex (faPolicy_mem_faSimplex M θ_i)]
    · simp [Function.update_of_ne hji, congrFun hΨ_T j]
  simp only [faInducedCost, hΨ_T, hΨ_upd] at h
  exact h

end FunctionApprox

end Papers.arxiv_2210_12812
