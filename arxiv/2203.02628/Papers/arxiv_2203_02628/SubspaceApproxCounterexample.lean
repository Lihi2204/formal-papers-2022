module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, John Paul Clarke, Siva Theja
   Maguluri, "Target Network and Truncation Overcome The Deadly Triad in $Q$-Learning",
   arXiv:2203.02628 (v2), https://arxiv.org/abs/2203.02628. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2203_02628.MainTheorem
import Mathlib.Tactic

/-!
# Counterexamples for Subspace Approximation Error and Subspace Bellman Completeness

Genuine Algorithm 1 (`alg1TruncQ`) and outer-loop operator (`truncProjBellmanOp`) counterexamples
for *Target Network and Truncation Overcome the Deadly Triad in $Q$-learning*
(`arXiv:2203.02628v2`, Zaiwei Chen, John-Paul Clarke, Siva Theja Maguluri), under standard Lean
axioms:

1. `boundaryMDP`: a 2-state, 1-action, 1-feature MDP where `alg1TruncQ` starting at
   $\hat{\theta}_0 = 0$ with constant $\alpha \le \lambda_{\min}(1 - \gamma)^2 / 130$ and
   $K \ge t_\alpha + 1$ strictly violates both Proposition 4.2 and
   Theorem 3.1 when `approxError` (over $B_r$) is replaced by
   `subspaceApproxError` (over $\mathcal{W} \cap B_r$).
2. `outerErrata` at $T = 1$: satisfies $\mathcal{H}(\mathcal{W}) \subseteq \mathcal{W}$, yet
   `alg1TruncQ` with $\hat{\theta}_0 \ne 0$ violates $E_4 = 0$.
3. `triadMDP`: a 3-state, 2-action, 2-feature MDP satisfying all standing assumptions and
   $\mathcal{H}(\mathcal{W}) \subseteq \mathcal{W}$ (`subspaceApproxError = 0`), yet
   `0 < approxError` and `truncProjBellmanOp` admits a second fixed point $Q^\dagger \in B_r$
   with $\|Q^\dagger - Q^*\|_\infty \ge 10$.
-/
public section
open scoped BigOperators Matrix Topology
noncomputable section
namespace Papers.arxiv_2203_02628
open ProbabilityTheory
local notation "E" d:max => EuclideanSpace ℝ (Fin d)
variable {S A : Type*}
local notation "Y_tr" => S × A × S

/-! ### Part 1: Shared Inner-Loop and Mixing Helpers -/

private lemma saWeight_pos_of_isBehavior [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
    {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ} (hP : IsMDPTransition P)
    (hMC : IsBehaviorPolicyMC P π_b) (sa : S × A) :
    0 < saStationaryWeight (stationaryDist P π_b hP hMC) π_b sa :=
  saStationaryWeight_pos (stationaryDist_pos hP hMC) hMC.pos sa

private lemma alg1TruncQ_succ_sub_tpb_expect_le [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [Nonempty A] {d : ℕ} [NeZero d] {P : A → Matrix S S ℝ} {R : S × A → ℝ}
    {γ : ℝ} {Φ : Matrix (S × A) (Fin d) ℝ} {π_b : Matrix S A ℝ} {μ₀ : S → ℝ}
    (hP : IsMDPTransition P) (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hRank : HasFullColumnRank Φ) (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b)
    (hμ₀ : IsProbDist μ₀) {α : ℝ} (hα_pos : 0 < α)
    (hStep : α * ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ) ≤
      lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * (1 - γ) ^ 2 / 130)
    {K : ℕ} (hK : stateMixingTime P π_b hP hMC α + 1 ≤ K) (θHat₀ : E d) (i : ℕ) :
    let μ := stationaryDist P π_b hP hMC; let lamMin := lambdaMin Φ μ π_b
    let t_α := stateMixingTime P π_b hP hMC α
    markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀)
        (K * (i + 1)) (fun h ↦ ‖alg1TruncQ R γ Φ (fun _ ↦ α) θHat₀ K (i + 1) h -
          truncProjBellmanOp P R γ Φ μ π_b
            (alg1TruncQ R γ Φ (fun _ ↦ α) θHat₀ K i (takePrefix h))‖) ≤
      2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / (√lamMin * (1 - γ)) +
        24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ)) := by
  classical
  intro μ lamMin t_α
  let P_tr := tripleTransitionMatrix P π_b; let ν₀ := tripleInitialDist P π_b μ₀
  let hP_tr := isStochasticMatrix_tripleTransitionMatrix hP hMC.isStochasticMatrix
  let hν₀ := isProbDist_tripleInitialDist hP hMC.isStochasticMatrix hμ₀
  let innerB := 2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) /
      (√lamMin * (1 - γ)) + 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ))
  refine (markovHistoryExpect_mono hP_tr hν₀ (φ₂ := fun h ↦
      ‖linApprox Φ (alg4InnerIter R γ Φ (alg1TargetIter R γ Φ (fun _ ↦ α) θHat₀ K i
        (takePrefix h)) (fun _ ↦ α) 0 K (dropPrefix h)) - projW Φ μ π_b (bellmanOp P R γ
        (vecTrunc (truncRadius γ) (linApprox Φ (alg1TargetIter R γ Φ (fun _ ↦ α) θHat₀ K i
        (takePrefix h)))))‖) fun h ↦ by
    rw [← alg1TruncQ_def R γ Φ (fun _ ↦ α) θHat₀ K i (takePrefix h)]
    exact norm_alg1TruncQ_succ_sub_truncProjBellmanOp_le P R γ Φ μ π_b _ θHat₀ K i h).trans ?_
  rw [markovHistoryExpect_split P_tr ν₀ (K * i) K
    (fun h₀ h₁ ↦ ‖linApprox Φ (alg4InnerIter R γ Φ (alg1TargetIter R γ Φ (fun _ ↦ α) θHat₀ K i
      h₀) (fun _ ↦ α) 0 K h₁) - projW Φ μ π_b (bellmanOp P R γ (vecTrunc (truncRadius γ)
      (linApprox Φ (alg1TargetIter R γ Φ (fun _ ↦ α) θHat₀ K i h₀))))‖)]
  exact (markovChainExpect_mono hP_tr hν₀ (k := K * i) (g₂ := fun _ _ ↦ innerB) fun h₀ y_n ↦
    alg4Inner_linf_expect_bound hP hR hγ₀ hγ₁ hRank hΦ hMC (isProbDist_single y_n)
      (alg1TargetIter R γ Φ (fun _ ↦ α) θHat₀ K i h₀) hα_pos hStep hK).trans_eq
    (markovChainExpect_const hP_tr hν₀ innerB (K * i))

private lemma exists_K_rpow_half_lt {c δ : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) (hδ : 0 < δ)
    (m₀ : ℕ) : ∃ K : ℕ, m₀ ≤ K ∧ ∀ t₁ : ℕ, t₁ ≤ m₀ →
      c ^ (((K - t₁ : ℕ) : ℝ) / 2) < δ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ hc₁
  refine ⟨m₀ + 2 * N, Nat.le_add_right m₀ _, fun t₁ ht₁ ↦ ?_⟩
  have hle : (N : ℝ) ≤ ((m₀ + 2 * N - t₁ : ℕ) : ℝ) / 2 := by
    have hnat : 2 * N ≤ m₀ + 2 * N - t₁ := by omega
    have hreal : (2 * N : ℝ) ≤ ((m₀ + 2 * N - t₁ : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  exact (Real.rpow_le_rpow_of_exponent_ge hc₀ hc₁.le hle).trans_lt (by simpa using hN)

private lemma maxActionQ_fin_one' {S : Type*} (Q : S × Fin 1 → ℝ) (s : S) :
    maxActionQ Q s = Q (s, 0) :=
  le_antisymm (maxActionQ_le_iff.mpr fun a ↦ by fin_cases a; exact le_rfl)
    (apply_le_maxActionQ Q s 0)

/-! ### Part 2: `boundaryMDP` — Genuine `alg1TruncQ` Disproof for `subspaceApproxError` -/

/-- Two-state transition kernel $P_0(\cdot, 0) = 99/100$, $P_0(\cdot, 1) = 1/100$ on `Fin 2`. -/
def boundaryP : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then (99 / 100 : ℝ) else (1 / 100 : ℝ)
@[simp, grind =] theorem boundaryP_apply (a : Fin 1) (i j : Fin 2) :
    boundaryP a i j = if j = 0 then (99 / 100 : ℝ) else (1 / 100 : ℝ) := by rfl
/-- Deterministic single-action behavior policy $\pi_b \equiv 1$ on `Fin 2 × Fin 1`. -/
def boundaryPi : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
@[simp, grind =] theorem boundaryPi_apply (s : Fin 2) (a : Fin 1) : boundaryPi s a = 1 := by rfl
/-- Unit reward $R \equiv 1$ on `Fin 2 × Fin 1`. -/
def boundaryR : Fin 2 × Fin 1 → ℝ := fun _ ↦ 1
@[simp, grind =] theorem boundaryR_apply (sa : Fin 2 × Fin 1) : boundaryR sa = 1 := by rfl
/-- Normalized 1D feature vector $\Phi = (1/10, 1)^\top$ on `Fin 2 × Fin 1`. -/
def boundaryPhi : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ :=
  Matrix.of fun sa _ ↦ if sa.1 = 0 then (1 / 10 : ℝ) else 1
@[simp, grind =] theorem boundaryPhi_apply (sa : Fin 2 × Fin 1) (j : Fin 1) :
    boundaryPhi sa j = if sa.1 = 0 then (1 / 10 : ℝ) else 1 := by rfl
/-- Stationary state distribution $\mu = (99/100, 1/100)$ on `Fin 2`. -/
def boundaryMu : Fin 2 → ℝ := fun s ↦ if s = 0 then (99 / 100 : ℝ) else (1 / 100 : ℝ)
@[simp, grind =] theorem boundaryMu_apply (s : Fin 2) :
    boundaryMu s = if s = 0 then (99 / 100 : ℝ) else (1 / 100 : ℝ) := by rfl

theorem isMDPTransition_boundaryP : IsMDPTransition boundaryP :=
  isMDPTransition_iff.mpr fun _ ↦ (isStochasticMatrix_iff _).mpr ⟨fun _ j ↦ by
    rw [boundaryP_apply]; split_ifs <;> norm_num, fun _ ↦ by simp [Fin.sum_univ_two]; norm_num⟩
theorem isBoundedReward_boundaryR : IsBoundedReward boundaryR :=
  isBoundedReward_iff.mpr fun _ ↦ by norm_num [boundaryR_apply]
theorem hasFullColumnRank_boundaryPhi : HasFullColumnRank boundaryPhi := by
  rw [hasFullColumnRank_iff_injective_linApprox]; intro θ₁ θ₂ h
  have h1 := congr_fun h (1, 0)
  simp only [linApprox_apply, Fin.sum_univ_one, boundaryPhi_apply] at h1
  exact WithLp.ofLp_injective 2 (funext fun j ↦ by fin_cases j; simpa using h1)
theorem isNormalizedFeature_boundaryPhi : IsNormalizedFeature boundaryPhi :=
  isNormalizedFeature_iff.mpr fun ⟨s, _⟩ ↦ by
    fin_cases s <;> norm_num [Fin.sum_univ_one, boundaryPhi_apply]
theorem isBehaviorPolicyMC_boundary : IsBehaviorPolicyMC boundaryP boundaryPi := by
  rw [isBehaviorPolicyMC_iff]
  have hpos (i j : Fin 2) : 0 < inducedStateMatrix boundaryP boundaryPi i j := by
    simp only [inducedStateMatrix_apply, Fin.sum_univ_one, boundaryPi_apply, one_mul,
      boundaryP_apply]; split_ifs <;> norm_num
  rcases (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp ⟨fun i j ↦ (hpos i j).le, 1,
    Nat.one_pos, fun i j ↦ by simpa only [pow_one] using hpos i j⟩ with ⟨hirr, haper⟩
  exact ⟨(isStochasticMatrix_iff _).mpr ⟨fun _ _ ↦ by norm_num, fun _ ↦ by simp⟩,
    fun _ _ ↦ by simp, hirr, haper⟩
theorem stationaryDist_boundary : stationaryDist boundaryP boundaryPi
    isMDPTransition_boundaryP isBehaviorPolicyMC_boundary = boundaryMu := by
  symm; refine eq_stationaryDist isMDPTransition_boundaryP isBehaviorPolicyMC_boundary
    (isProbDist_iff.mpr ⟨fun s ↦ by fin_cases s <;> norm_num, by
      simp [Fin.sum_univ_two]; norm_num⟩) ((isStationaryMeasure_iff _ _).mpr ?_)
  ext j; fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, inducedStateMatrix_apply] <;> norm_num
theorem lambdaMin_boundary : lambdaMin boundaryPhi boundaryMu boundaryPi = (199 / 10000 : ℝ) := by
  refine lambdaMin_of_gramMatrix_eq_smul_one ?_; ext i j; fin_cases i; fin_cases j
  simp [gramMatrix_apply, Fintype.sum_prod_type, Fin.sum_univ_two, saStationaryWeight_apply]
  norm_num
theorem stateMixingTime_boundary_le_one {α : ℝ} (hα : 0 < α) :
    stateMixingTime boundaryP boundaryPi isMDPTransition_boundaryP
      isBehaviorPolicyMC_boundary α ≤ 1 := by
  rw [stateMixingTime_def, stationaryDist_boundary]; refine Matrix.mixingTime_le_of_le ?_
  rw [Matrix.maxTvDist_eq_sup']; refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
  have hrow : ((inducedStateMatrix boundaryP boundaryPi) ^ 1) s = boundaryMu := by
    ext s'; fin_cases s' <;> simp [inducedStateMatrix_apply]
  rw [hrow, tvDistVec_self]; exact hα.le
theorem optimalQ_boundary : optimalQ boundaryP boundaryR (3 / 10)
    isMDPTransition_boundaryP (by norm_num) (by norm_num) = fun _ ↦ (10 / 7 : ℝ) := by
  symm; refine eq_optimalQ_of_bellmanOp_eq isMDPTransition_boundaryP (by norm_num) (by norm_num) ?_
  ext ⟨s, a⟩; fin_cases a; simp only [bellmanOp_apply, maxActionQ_fin_one', Fin.sum_univ_two,
    boundaryP_apply, boundaryR_apply]; norm_num
private lemma projParam_boundary (v : Fin 2 × Fin 1 → ℝ) :
    projParam boundaryPhi boundaryMu boundaryPi v =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (990 * v (0, 0) + 100 * v (1, 0)) / 199) := by
  have hW : ∀ sa, 0 < saStationaryWeight boundaryMu boundaryPi sa := fun ⟨s, _⟩ ↦ by
    fin_cases s <;> norm_num [saStationaryWeight_apply]
  symm; refine (eq_projParam_iff hasFullColumnRank_boundaryPhi hW).mpr ?_
  refine WithLp.ofLp_injective 2 (funext fun j ↦ by
    fin_cases j
    simp only [gramOp_ofLp, gramRhs_ofLp, Matrix.mulVec, dotProduct, gramMatrix_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, saStationaryWeight_apply,
      boundaryMu_apply, boundaryPi_apply, boundaryPhi_apply]
    norm_num; ring)
private lemma projW_boundary (v : Fin 2 × Fin 1 → ℝ) (s : Fin 2) (a : Fin 1) :
    projW boundaryPhi boundaryMu boundaryPi v (s, a) =
      if s = 0 then (99 * v (0, 0) + 10 * v (1, 0)) / 199
      else (990 * v (0, 0) + 100 * v (1, 0)) / 199 := by
  rw [projW_def, projParam_boundary, linApprox_apply, Fin.sum_univ_one, boundaryPhi_apply]
  by_cases hs : s = 0 <;> simp [hs]
  ring
private lemma bellmanOp_boundary (Q : Fin 2 × Fin 1 → ℝ) (sa : Fin 2 × Fin 1) :
    bellmanOp boundaryP boundaryR (3 / 10) Q sa =
      1 + (3 / 10 : ℝ) * ((99 / 100 : ℝ) * Q (0, 0) + (1 / 100 : ℝ) * Q (1, 0)) := by
  simp only [bellmanOp_apply, maxActionQ_fin_one', Fin.sum_univ_two, boundaryP_apply,
    boundaryR_apply]; norm_num
private lemma truncProjBellmanOp_boundary (Q : Fin 2 × Fin 1 → ℝ) (s : Fin 2) (a : Fin 1) :
    let c := 1 + (3 / 10 : ℝ) * ((99 / 100 : ℝ) * Q (0, 0) + (1 / 100 : ℝ) * Q (1, 0))
    truncProjBellmanOp boundaryP boundaryR (3 / 10) boundaryPhi boundaryMu boundaryPi Q (s, a) =
      if s = 0 then scalarTrunc (10 / 7) ((109 / 199 : ℝ) * c)
      else scalarTrunc (10 / 7) ((1090 / 199 : ℝ) * c) := by
  intro c; have hr : truncRadius (3 / 10 : ℝ) = 10 / 7 := by rw [truncRadius_def]; norm_num
  rw [truncProjBellmanOp_def, vecTrunc_apply, hr, projW_boundary, bellmanOp_boundary,
    bellmanOp_boundary]; fin_cases s <;> simp <;> congr 1 <;> ring
private lemma subspaceApproxError_boundary_le :
    subspaceApproxError boundaryP boundaryR (3 / 10) boundaryPhi boundaryMu boundaryPi ≤
      3327 / 7000 := by
  rw [subspaceApproxError_def]
  refine csSup_le ⟨_, 0, ⟨mem_featureSubspace_iff.mpr ⟨0, linApprox_zero _⟩,
    by rw [mem_linfBall_iff, norm_zero, truncRadius_def]; norm_num⟩, rfl⟩ ?_
  rintro e ⟨Q, ⟨hQW, hQr⟩, rfl⟩; obtain ⟨θ, rfl⟩ := mem_featureSubspace_iff.mp hQW
  let x : ℝ := θ.ofLp 0
  have hx_le : |x| ≤ 10 / 7 := by
    have h1 := norm_le_pi_norm (linApprox boundaryPhi θ) (1, 0)
    have h2 : linApprox boundaryPhi θ (1, 0) = x := by
      simp only [linApprox_apply, Fin.sum_univ_one, boundaryPhi_apply]; norm_num; rfl
    have hr : truncRadius (3 / 10 : ℝ) = 10 / 7 := by rw [truncRadius_def]; norm_num
    rw [mem_linfBall_iff, hr] at hQr; rw [h2, Real.norm_eq_abs] at h1; exact h1.trans hQr
  have hQ0 : linApprox boundaryPhi θ (0, 0) = x / 10 := by
    simp only [linApprox_apply, Fin.sum_univ_one, boundaryPhi_apply]; dsimp [x]; norm_num; ring
  have hQ1 : linApprox boundaryPhi θ (1, 0) = x := by
    simp only [linApprox_apply, Fin.sum_univ_one, boundaryPhi_apply]; norm_num; rfl
  let c : ℝ := 1 + (3 / 10 : ℝ) * ((99 / 100 : ℝ) * (x / 10) + (1 / 100 : ℝ) * x)
  have hc_lo : 6673 / 7000 ≤ c := by
    rcases abs_le.mp hx_le with ⟨hlo, hhi⟩; dsimp [c]; linarith
  have hc_hi : c ≤ 7327 / 7000 := by
    rcases abs_le.mp hx_le with ⟨hlo, hhi⟩; dsimp [c]; linarith
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun ⟨s, a⟩ ↦ ?_
  fin_cases a; rw [Pi.sub_apply, truncProjBellmanOp_boundary, bellmanOp_boundary, hQ0, hQ1]
  change |(_ : ℝ) - c| ≤ 3327 / 7000
  by_cases hs : s = 0
  · have hmin : min (10 / 7 : ℝ) ((109 / 199 : ℝ) * c) = (109 / 199 : ℝ) * c :=
      min_eq_right (by linarith)
    have hmax : max (-(10 / 7 : ℝ)) ((109 / 199 : ℝ) * c) = (109 / 199 : ℝ) * c :=
      max_eq_right (by linarith)
    simp only [hs, ↓reduceIte]; rw [scalarTrunc_def, hmin, hmax, abs_le]; constructor <;> linarith
  · have hmin : min (10 / 7 : ℝ) ((1090 / 199 : ℝ) * c) = 10 / 7 := min_eq_left (by linarith)
    have hmax : max (-(10 / 7 : ℝ)) (10 / 7 : ℝ) = 10 / 7 := max_eq_right (by norm_num)
    simp only [hs, ↓reduceIte]; rw [scalarTrunc_def, hmin, hmax, abs_le]; constructor <;> linarith
private def boundaryDetIter : ℕ → Fin 2 × Fin 1 → ℝ
  | 0 => 0
  | t + 1 => truncProjBellmanOp boundaryP boundaryR (3 / 10) boundaryPhi boundaryMu
      boundaryPi (boundaryDetIter t)
private lemma boundaryDetIter_three_sub_opt :
    (21991836846981 / 386149351000000 : ℝ) + ((3 / 10 : ℝ) ^ 3 * (10 / 7 : ℝ) +
      (3327 / 7000 : ℝ) / (1 - (3 / 10 : ℝ))) ≤ ‖boundaryDetIter 3 -
      optimalQ boundaryP boundaryR (3 / 10) isMDPTransition_boundaryP (by norm_num)
        (by norm_num)‖ := by
  have h1 : boundaryDetIter 1 (0, 0) = 109 / 199 ∧ boundaryDetIter 1 (1, 0) = 10 / 7 := by
    rw [show boundaryDetIter 1 = truncProjBellmanOp boundaryP boundaryR (3 / 10) boundaryPhi
      boundaryMu boundaryPi (boundaryDetIter 0) from rfl]
    constructor <;> (rw [truncProjBellmanOp_boundary]; norm_num [boundaryDetIter, scalarTrunc_def])
  have h2 : boundaryDetIter 2 (0, 0) = 177188329 / 277207000 ∧
      boundaryDetIter 2 (1, 0) = 10 / 7 := by
    rw [show boundaryDetIter 2 = truncProjBellmanOp boundaryP boundaryR (3 / 10) boundaryPhi
      boundaryMu boundaryPi (boundaryDetIter 1) from rfl]
    constructor <;> (rw [truncProjBellmanOp_boundary, h1.1, h1.2]; norm_num [scalarTrunc_def])
  have h3 : boundaryDetIter 3 (0, 0) = 36081176044717 / 55164193000000 := by
    rw [show boundaryDetIter 3 = truncProjBellmanOp boundaryP boundaryR (3 / 10) boundaryPhi
      boundaryMu boundaryPi (boundaryDetIter 2) from rfl,
      truncProjBellmanOp_boundary, h2.1, h2.2]
    norm_num [scalarTrunc_def]
  have hle := norm_le_pi_norm (boundaryDetIter 3 - optimalQ boundaryP boundaryR (3 / 10)
    isMDPTransition_boundaryP (by norm_num) (by norm_num)) (0, 0)
  rw [Pi.sub_apply, h3, optimalQ_boundary, Real.norm_eq_abs] at hle
  rw [optimalQ_boundary]; norm_num at hle; linarith
private lemma norm_tpb_boundary_sub_le (Q₁ Q₂ : Fin 2 × Fin 1 → ℝ) :
    ‖truncProjBellmanOp boundaryP boundaryR (3 / 10) boundaryPhi boundaryMu boundaryPi Q₁ -
      truncProjBellmanOp boundaryP boundaryR (3 / 10) boundaryPhi boundaryMu boundaryPi Q₂‖ ≤
      2 * ‖Q₁ - Q₂‖ := by
  have hr : truncRadius (3 / 10 : ℝ) = 10 / 7 := by rw [truncRadius_def]; norm_num
  have hpw : ∀ sa : Fin 2 × Fin 1, |bellmanOp boundaryP boundaryR (3 / 10) Q₁ sa -
      bellmanOp boundaryP boundaryR (3 / 10) Q₂ sa| ≤ (3 / 10 : ℝ) * ‖Q₁ - Q₂‖ := by
    intro sa; simpa only [← Real.norm_eq_abs, ← Pi.sub_apply] using
      (norm_le_pi_norm _ sa).trans (norm_bellmanOp_sub_le (R := boundaryR)
        isMDPTransition_boundaryP (by norm_num) Q₁ Q₂)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ⟨s, a⟩ ↦ ?_
  fin_cases a; rw [Pi.sub_apply, truncProjBellmanOp_def, truncProjBellmanOp_def, vecTrunc_apply,
    vecTrunc_apply, hr]
  refine (abs_scalarTrunc_sub_scalarTrunc_le (10 / 7) _ _).trans ?_
  rw [projW_boundary, projW_boundary]
  let d0 := bellmanOp boundaryP boundaryR (3 / 10) Q₁ (0, 0) -
    bellmanOp boundaryP boundaryR (3 / 10) Q₂ (0, 0)
  let d1 := bellmanOp boundaryP boundaryR (3 / 10) Q₁ (1, 0) -
    bellmanOp boundaryP boundaryR (3 / 10) Q₂ (1, 0)
  have h0 : |d0| ≤ (3 / 10 : ℝ) * ‖Q₁ - Q₂‖ := hpw (0, 0)
  have h1 : |d1| ≤ (3 / 10 : ℝ) * ‖Q₁ - Q₂‖ := hpw (1, 0)
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]
    have hdiff : (99 * bellmanOp boundaryP boundaryR (3 / 10) Q₁ (0, 0) +
        10 * bellmanOp boundaryP boundaryR (3 / 10) Q₁ (1, 0)) / 199 -
        (99 * bellmanOp boundaryP boundaryR (3 / 10) Q₂ (0, 0) +
        10 * bellmanOp boundaryP boundaryR (3 / 10) Q₂ (1, 0)) / 199 =
        (99 * d0 + 10 * d1) / 199 := by dsimp [d0, d1]; ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 199)]
    have htri := (abs_add_le (99 * d0) (10 * d1)).trans (add_le_add
      (by rw [abs_mul, abs_of_pos (by norm_num)])
      (by rw [abs_mul, abs_of_pos (by norm_num)]))
    linarith [norm_nonneg (Q₁ - Q₂)]
  · simp only [hs, ↓reduceIte]
    have hdiff : (990 * bellmanOp boundaryP boundaryR (3 / 10) Q₁ (0, 0) +
        100 * bellmanOp boundaryP boundaryR (3 / 10) Q₁ (1, 0)) / 199 -
        (990 * bellmanOp boundaryP boundaryR (3 / 10) Q₂ (0, 0) +
        100 * bellmanOp boundaryP boundaryR (3 / 10) Q₂ (1, 0)) / 199 =
        (990 * d0 + 100 * d1) / 199 := by dsimp [d0, d1]; ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 199)]
    have htri := (abs_add_le (990 * d0) (100 * d1)).trans (add_le_add
      (by rw [abs_mul, abs_of_pos (by norm_num)])
      (by rw [abs_mul, abs_of_pos (by norm_num)]))
    linarith [norm_nonneg (Q₁ - Q₂)]

private lemma boundary_alg1_witness :
    let α : ℝ := 1 / 10 ^ 13
    ∃ K : ℕ, stateMixingTime boundaryP boundaryPi isMDPTransition_boundaryP
        isBehaviorPolicyMC_boundary α + 1 ≤ K ∧
      (∀ i < 3, markovHistoryExpect (tripleTransitionMatrix boundaryP boundaryPi)
        (tripleInitialDist boundaryP boundaryPi boundaryMu) (K * (i + 1)) (fun h ↦
          ‖alg1TruncQ boundaryR (3 / 10) boundaryPhi (fun _ ↦ α) 0 K (i + 1) h -
            truncProjBellmanOp boundaryP boundaryR (3 / 10) boundaryPhi boundaryMu boundaryPi
              (alg1TruncQ boundaryR (3 / 10) boundaryPhi (fun _ ↦ α) 0 K i
                (takePrefix h))‖) ≤
        2 * (1 - (199 / 10000 : ℝ) * α) ^ (((K - (stateMixingTime boundaryP boundaryPi
          isMDPTransition_boundaryP isBehaviorPolicyMC_boundary α + 1) : ℕ) : ℝ) / 2) /
          (√(199 / 10000 : ℝ) * (1 - 3 / 10)) +
          24 * √(α * ((stateMixingTime boundaryP boundaryPi isMDPTransition_boundaryP
            isBehaviorPolicyMC_boundary α + 1 : ℕ) : ℝ)) /
          ((199 / 10000 : ℝ) * (1 - 3 / 10))) ∧
      (3 / 10 : ℝ) ^ 3 * (10 / 7 : ℝ) +
        2 * (1 - (199 / 10000 : ℝ) * α) ^ (((K - (stateMixingTime boundaryP boundaryPi
          isMDPTransition_boundaryP isBehaviorPolicyMC_boundary α + 1) : ℕ) : ℝ) / 2) /
          (√(199 / 10000 : ℝ) * (1 - 3 / 10) ^ 2) +
        24 * √(α * ((stateMixingTime boundaryP boundaryPi isMDPTransition_boundaryP
          isBehaviorPolicyMC_boundary α + 1 : ℕ) : ℝ)) /
          ((199 / 10000 : ℝ) * (1 - 3 / 10) ^ 2) +
        subspaceApproxError boundaryP boundaryR (3 / 10) boundaryPhi boundaryMu boundaryPi /
          (1 - 3 / 10) <
      markovHistoryExpect (tripleTransitionMatrix boundaryP boundaryPi)
        (tripleInitialDist boundaryP boundaryPi boundaryMu) (K * 3)
        (fun h ↦ ‖alg1TruncQ boundaryR (3 / 10) boundaryPhi (fun _ ↦ α) 0 K 3 h -
          fun _ ↦ (10 / 7 : ℝ)‖) := by
  intro α
  let γ : ℝ := 3 / 10
  let μ := boundaryMu
  let lamMin : ℝ := 199 / 10000
  let Qstar : Fin 2 × Fin 1 → ℝ := fun _ ↦ 10 / 7
  have hLam_eq : lambdaMin boundaryPhi (stationaryDist boundaryP boundaryPi
      isMDPTransition_boundaryP isBehaviorPolicyMC_boundary) boundaryPi = lamMin := by
    rw [stationaryDist_boundary]; exact lambdaMin_boundary
  have hProbMu : IsProbDist boundaryMu := isProbDist_iff.mpr ⟨fun s ↦ by fin_cases s <;> norm_num,
    by simp [Fin.sum_univ_two]; norm_num⟩
  have hα_pos : 0 < α := by norm_num [α]
  let t_α := stateMixingTime boundaryP boundaryPi isMDPTransition_boundaryP
    isBehaviorPolicyMC_boundary α
  have ht_le : t_α + 1 ≤ 2 := Nat.succ_le_succ (stateMixingTime_boundary_le_one hα_pos)
  have hStep : α * ((t_α + 1 : ℕ) : ℝ) ≤ lambdaMin boundaryPhi (stationaryDist boundaryP
      boundaryPi isMDPTransition_boundaryP isBehaviorPolicyMC_boundary) boundaryPi *
      (1 - γ) ^ 2 / 130 := by
    have h2 : ((t_α + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast ht_le
    rw [hLam_eq]; dsimp [lamMin, γ]; nlinarith [show α = 1 / 10 ^ 13 from rfl]
  have hc₀ : 0 < 1 - lamMin * α := by norm_num [lamMin, α]
  have hc₁ : 1 - lamMin * α < 1 := by norm_num [lamMin, α]
  obtain ⟨K, hK2, hKrpow⟩ := exists_K_rpow_half_lt hc₀ hc₁ (by norm_num : (0 : ℝ) < 1 / 10 ^ 6) 2
  have hK : t_α + 1 ≤ K := ht_le.trans hK2
  have hbias_small := hKrpow (t_α + 1) ht_le
  let innerB := 2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) /
      (√lamMin * (1 - γ)) + 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ))
  have hsqrt_lam : (1 / 10 : ℝ) ≤ √lamMin :=
    (by norm_num : (1 / 10 : ℝ) = √(1 / 100)).trans_le (Real.sqrt_le_sqrt (by norm_num [lamMin]))
  have hsqrt_at : √(α * ((t_α + 1 : ℕ) : ℝ)) ≤ 1 / 10 ^ 6 := by
    have h2 : ((t_α + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast ht_le
    have hbound : α * ((t_α + 1 : ℕ) : ℝ) ≤ (1 / 10 ^ 6) ^ 2 := by dsimp [α]; nlinarith
    exact (Real.sqrt_le_sqrt hbound).trans_eq (Real.sqrt_sq (by norm_num))
  have hB1 : 2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) /
      (√lamMin * (1 - γ)) ≤ 1 / 10 ^ 4 := by
    have hden : 0 < √lamMin * (1 - γ) := by positivity
    have h1 : (7 / 100 : ℝ) ≤ √lamMin * (1 - γ) := by dsimp [γ]; linarith
    rw [div_le_iff₀ hden]; linarith
  have hB2 : 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ)) ≤ 3 / 10 ^ 3 := by
    rw [div_le_iff₀ (by norm_num [lamMin, γ])]; dsimp [lamMin, γ]; linarith
  have hinner_le : innerB ≤ 4 / 10 ^ 3 := by dsimp [innerB]; linarith
  have hE2_le : 2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) /
      (√lamMin * (1 - γ) ^ 2) ≤ 1 / 10 ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have hden : (49 / 1000 : ℝ) ≤ √lamMin * (1 - γ) ^ 2 := by dsimp [γ]; linarith
    linarith
  have hE3_le : 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ) ^ 2) ≤ 4 / 10 ^ 3 := by
    rw [div_le_iff₀ (by norm_num [lamMin, γ])]; dsimp [lamMin, γ]; linarith
  let P_tr := tripleTransitionMatrix boundaryP boundaryPi
  let ν₀ := tripleInitialDist boundaryP boundaryPi boundaryMu
  have hP_tr := isStochasticMatrix_tripleTransitionMatrix isMDPTransition_boundaryP
    isBehaviorPolicyMC_boundary.isStochasticMatrix
  have hν₀ := isProbDist_tripleInitialDist isMDPTransition_boundaryP
    isBehaviorPolicyMC_boundary.isStochasticMatrix hProbMu
  have hdelta (i : ℕ) : markovHistoryExpect P_tr ν₀ (K * (i + 1)) (fun h ↦
      ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K (i + 1) h -
        truncProjBellmanOp boundaryP boundaryR γ boundaryPhi μ boundaryPi
          (alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K i (takePrefix h))‖) ≤ innerB := by
    simpa only [stationaryDist_boundary, lambdaMin_boundary] using
      alg1TruncQ_succ_sub_tpb_expect_le isMDPTransition_boundaryP isBoundedReward_boundaryR
        (by norm_num) (by norm_num) hasFullColumnRank_boundaryPhi isNormalizedFeature_boundaryPhi
        isBehaviorPolicyMC_boundary hProbMu hα_pos hStep hK 0 i
  have hdet_step (t : ℕ) : markovHistoryExpect P_tr ν₀ (K * (t + 1)) (fun h ↦
      ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K (t + 1) h -
        boundaryDetIter (t + 1)‖) ≤ innerB + 2 * markovHistoryExpect P_tr ν₀ (K * t)
      (fun h ↦ ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K t h -
        boundaryDetIter t‖) := by
    refine (markovHistoryExpect_mono hP_tr hν₀ (k := K * t + K) (φ₂ := fun h ↦
      ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K (t + 1) h -
        truncProjBellmanOp boundaryP boundaryR γ boundaryPhi μ boundaryPi
          (alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K t (takePrefix h))‖ +
      2 * ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K t (takePrefix h) -
        boundaryDetIter t‖) fun h ↦ ?_).trans ?_
    · refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl ?_)
      simpa only [boundaryDetIter] using norm_tpb_boundary_sub_le _ (boundaryDetIter t)
    · rw [markovHistoryExpect_add, markovHistoryExpect_const_mul,
        markovHistoryExpect_takePrefix hP_tr ν₀ (K * t) K (fun h₀ ↦
          ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K t h₀ - boundaryDetIter t‖)]
      exact add_le_add (hdelta t) le_rfl
  have hzero_tr : vecTrunc (truncRadius γ) (0 : Fin 2 × Fin 1 → ℝ) = 0 :=
    (vecTrunc_eq_self_iff (truncRadius_nonneg (by norm_num [γ]))).mpr
      (by rw [norm_zero]; exact truncRadius_nonneg (by norm_num [γ]))
  have hd0 : markovHistoryExpect P_tr ν₀ (K * 0) (fun h ↦
      ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K 0 h - boundaryDetIter 0‖) = 0 := by
    simp_rw [alg1TruncQ_zero, linApprox_zero, hzero_tr, boundaryDetIter, sub_zero, norm_zero]
    exact markovHistoryExpect_const hP_tr hν₀ 0 (K * 0)
  have hd1 := hdet_step 0; rw [hd0, mul_zero, add_zero] at hd1
  have hd2 := hdet_step 1; have hd3 := hdet_step 2
  have hdev3 : markovHistoryExpect P_tr ν₀ (K * 3) (fun h ↦
      ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K 3 h - boundaryDetIter 3‖) ≤
      7 * innerB := by linarith [hdelta 0, hdelta 1, hdelta 2]
  have htri : ‖boundaryDetIter 3 - Qstar‖ ≤ markovHistoryExpect P_tr ν₀ (K * 3) (fun h ↦
      ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K 3 h - Qstar‖) +
      markovHistoryExpect P_tr ν₀ (K * 3) (fun h ↦
        ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K 3 h - boundaryDetIter 3‖) := by
    have hpw (h : Fin (K * 3) → Fin 2 × Fin 1 × Fin 2) :
        ‖boundaryDetIter 3 - Qstar‖ ≤
          ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K 3 h - Qstar‖ +
          ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K 3 h - boundaryDetIter 3‖ := by
      rw [norm_sub_rev (alg1TruncQ boundaryR γ boundaryPhi _ 0 K 3 h) (boundaryDetIter 3),
        add_comm]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hm := markovHistoryExpect_mono hP_tr hν₀ hpw
    rwa [markovHistoryExpect_const hP_tr hν₀ _ (K * 3), markovHistoryExpect_add] at hm
  have hsub_le : subspaceApproxError boundaryP boundaryR γ boundaryPhi μ boundaryPi / (1 - γ) ≤
      (3327 / 7000 : ℝ) / (1 - (3 / 10 : ℝ)) :=
    div_le_div_of_nonneg_right subspaceApproxError_boundary_le (by norm_num [γ])
  have hdet_lb := boundaryDetIter_three_sub_opt
  rw [optimalQ_boundary] at hdet_lb
  refine ⟨K, hK, fun i hi ↦ hdelta i, ?_⟩
  dsimp only [γ, μ, lamMin, t_α, Qstar, innerB, P_tr, ν₀] at *
  linarith

/-- Genuine Algorithm 1 (`alg1TruncQ`) counterexample refuting Proposition 4.2 when
`approxError` is replaced by `subspaceApproxError`. -/
theorem prop_outer_loop_subspaceApproxError_false_for_alg1 :
    let γ : ℝ := 3 / 10
    let μ := stationaryDist boundaryP boundaryPi isMDPTransition_boundaryP
      isBehaviorPolicyMC_boundary
    let lamMin := lambdaMin boundaryPhi μ boundaryPi
    let Qstar := optimalQ boundaryP boundaryR γ isMDPTransition_boundaryP
      (by norm_num) (by norm_num)
    ∃ α : ℝ, ∃ K : ℕ, (0 < α ∧ α ≤ lamMin * (1 - γ) ^ 2 / 130) ∧
      stateMixingTime boundaryP boundaryPi isMDPTransition_boundaryP
        isBehaviorPolicyMC_boundary α + 1 ≤ K ∧
      γ ^ 3 * ‖vecTrunc (truncRadius γ) (linApprox boundaryPhi (0 : E 1)) - Qstar‖ +
        subspaceApproxError boundaryP boundaryR γ boundaryPhi μ boundaryPi / (1 - γ) +
        ∑ i ∈ Finset.range 3, γ ^ (3 - 1 - i) *
          markovHistoryExpect (tripleTransitionMatrix boundaryP boundaryPi)
            (tripleInitialDist boundaryP boundaryPi boundaryMu) (K * (i + 1)) (fun h ↦
              ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K (i + 1) h -
                truncProjBellmanOp boundaryP boundaryR γ boundaryPhi μ boundaryPi
                  (alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K i
                    (takePrefix h))‖) <
        markovHistoryExpect (tripleTransitionMatrix boundaryP boundaryPi)
          (tripleInitialDist boundaryP boundaryPi boundaryMu) (K * 3)
          (fun h ↦ ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K 3 h - Qstar‖) := by
  intro γ μ lamMin Qstar
  obtain ⟨K, hK, hδ, hlt⟩ := boundary_alg1_witness
  have hμ : μ = boundaryMu := stationaryDist_boundary
  have hLam : lamMin = 199 / 10000 := by dsimp [lamMin]; rw [hμ]; exact lambdaMin_boundary
  have hQs : Qstar = fun _ ↦ (10 / 7 : ℝ) := optimalQ_boundary
  let α : ℝ := 1 / 10 ^ 13
  have hα : 0 < α ∧ α ≤ lamMin * (1 - γ) ^ 2 / 130 := by rw [hLam]; norm_num [α, γ]
  have hLam_pos : 0 < lamMin := lambdaMin_pos hasFullColumnRank_boundaryPhi
    (saWeight_pos_of_isBehavior isMDPTransition_boundaryP isBehaviorPolicyMC_boundary)
  have hsum_le : ∑ i ∈ Finset.range 3, γ ^ (3 - 1 - i) *
      markovHistoryExpect (tripleTransitionMatrix boundaryP boundaryPi)
        (tripleInitialDist boundaryP boundaryPi boundaryMu) (K * (i + 1)) (fun h ↦
          ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K (i + 1) h -
            truncProjBellmanOp boundaryP boundaryR γ boundaryPhi μ boundaryPi
              (alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K i (takePrefix h))‖) ≤
      2 * (1 - lamMin * α) ^ (((K - (stateMixingTime boundaryP boundaryPi
        isMDPTransition_boundaryP isBehaviorPolicyMC_boundary α + 1) : ℕ) : ℝ) / 2) /
        (√lamMin * (1 - γ) ^ 2) + 24 * √(α * ((stateMixingTime boundaryP boundaryPi
          isMDPTransition_boundaryP isBehaviorPolicyMC_boundary α + 1 : ℕ) : ℝ)) /
        (lamMin * (1 - γ) ^ 2) := by
    let B := 2 * (1 - lamMin * α) ^ (((K - (stateMixingTime boundaryP boundaryPi
        isMDPTransition_boundaryP isBehaviorPolicyMC_boundary α + 1) : ℕ) : ℝ) / 2) /
        (√lamMin * (1 - γ)) + 24 * √(α * ((stateMixingTime boundaryP boundaryPi
          isMDPTransition_boundaryP isBehaviorPolicyMC_boundary α + 1 : ℕ) : ℝ)) /
        (lamMin * (1 - γ))
    have h1 : ∑ i ∈ Finset.range 3, γ ^ (3 - 1 - i) *
        markovHistoryExpect (tripleTransitionMatrix boundaryP boundaryPi)
          (tripleInitialDist boundaryP boundaryPi boundaryMu) (K * (i + 1)) (fun h ↦
            ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K (i + 1) h -
              truncProjBellmanOp boundaryP boundaryR γ boundaryPhi μ boundaryPi
                (alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K i (takePrefix h))‖) ≤
        (∑ i ∈ Finset.range 3, γ ^ (3 - 1 - i)) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (by norm_num [γ])
      dsimp only [B]; rw [hμ, hLam]; exact hδ i (Finset.mem_range.mp hi)
    have hgeom : (∑ i ∈ Finset.range 3, γ ^ (3 - 1 - i)) ≤ 1 / (1 - γ) := by
      simp [Finset.sum_range_succ, γ]; norm_num
    have hB_nn : 0 ≤ B := by
      have h1m : 0 ≤ 1 - lamMin * α := by rw [hLam]; norm_num [α]
      dsimp [B]; positivity
    have hmul : (∑ i ∈ Finset.range 3, γ ^ (3 - 1 - i)) * B ≤ (1 / (1 - γ)) * B :=
      mul_le_mul_of_nonneg_right hgeom hB_nn
    exact (h1.trans hmul).trans_eq (by
      dsimp [B]; field_simp [(by norm_num [γ] : (1 - γ) ≠ 0),
        (Real.sqrt_pos.mpr hLam_pos).ne', hLam_pos.ne'])
  have hzero : vecTrunc (truncRadius γ) (linApprox boundaryPhi (0 : E 1)) = 0 := by
    rw [linApprox_zero, (vecTrunc_eq_self_iff (truncRadius_nonneg (by norm_num [γ]))).mpr
      (by rw [norm_zero]; exact truncRadius_nonneg (by norm_num [γ]))]
  have hQnorm : ‖Qstar‖ = 10 / 7 := by
    rw [hQs]; exact le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by norm_num)
      ((by norm_num : (10 / 7 : ℝ) = ‖(10 / 7 : ℝ)‖).trans_le
        (norm_le_pi_norm (fun _ : Fin 2 × Fin 1 ↦ (10 / 7 : ℝ)) (0, 0)))
  refine ⟨α, K, hα, hK, ?_⟩
  rw [hzero, zero_sub, norm_neg, hQnorm, hμ, hQs]
  rw [hμ, hLam] at hsum_le
  dsimp only [γ] at hsum_le ⊢
  linarith

/-- Genuine Algorithm 1 (`alg1TruncQ`) counterexample refuting Theorem 3.1
for $\hat{\theta}_0 = 0$ when `approxError` is replaced by `subspaceApproxError`. -/
theorem thm_main_zero_init_subspaceApproxError_false :
    let γ : ℝ := 3 / 10
    let μ := stationaryDist boundaryP boundaryPi isMDPTransition_boundaryP
      isBehaviorPolicyMC_boundary
    let lamMin := lambdaMin boundaryPhi μ boundaryPi
    let Qstar := optimalQ boundaryP boundaryR γ isMDPTransition_boundaryP
      (by norm_num) (by norm_num)
    ∃ α : ℝ, ∃ K : ℕ, (0 < α ∧ α ≤ lamMin * (1 - γ) ^ 2 / 130) ∧
      stateMixingTime boundaryP boundaryPi isMDPTransition_boundaryP
        isBehaviorPolicyMC_boundary α + 1 ≤ K ∧
      γ ^ 3 * ‖Qstar‖ +
        2 * (1 - lamMin * α) ^ (((K - (stateMixingTime boundaryP boundaryPi
          isMDPTransition_boundaryP isBehaviorPolicyMC_boundary α + 1) : ℕ) : ℝ) / 2) /
          (√lamMin * (1 - γ) ^ 2) +
        24 * √(α * ((stateMixingTime boundaryP boundaryPi isMDPTransition_boundaryP
          isBehaviorPolicyMC_boundary α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ) ^ 2) +
        subspaceApproxError boundaryP boundaryR γ boundaryPhi μ boundaryPi / (1 - γ) <
      markovHistoryExpect (tripleTransitionMatrix boundaryP boundaryPi)
        (tripleInitialDist boundaryP boundaryPi boundaryMu) (K * 3)
        (fun h ↦ ‖alg1TruncQ boundaryR γ boundaryPhi (fun _ ↦ α) 0 K 3 h - Qstar‖) := by
  intro γ μ lamMin Qstar
  obtain ⟨K, hK, _, hlt⟩ := boundary_alg1_witness
  have hμ : μ = boundaryMu := stationaryDist_boundary
  have hLam : lamMin = 199 / 10000 := by dsimp [lamMin]; rw [hμ]; exact lambdaMin_boundary
  have hQs : Qstar = fun _ ↦ (10 / 7 : ℝ) := optimalQ_boundary
  have hQnorm : ‖Qstar‖ = 10 / 7 := by
    rw [hQs]; exact le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by norm_num)
      ((by norm_num : (10 / 7 : ℝ) = ‖(10 / 7 : ℝ)‖).trans_le
        (norm_le_pi_norm (fun _ : Fin 2 × Fin 1 ↦ (10 / 7 : ℝ)) (0, 0)))
  refine ⟨1 / 10 ^ 13, K, ⟨by norm_num, by rw [hLam]; norm_num [γ]⟩, hK, ?_⟩
  rw [hμ, hLam, hQnorm, hQs]; exact hlt

/-! ### Part 3: Subspace Completeness Insufficient for Nonzero $\hat{\theta}_0$ (`outerErrata`) -/

private lemma outerErrata_pow_apply (k : ℕ) (i j : Fin 3) :
    ((inducedStateMatrix outerErrataP outerErrataPi) ^ k) i j =
      (1 / 3 : ℝ) + (17 / 20 : ℝ) ^ k * (if i = j then (2 / 3 : ℝ) else -(1 / 3 : ℝ)) := by
  have h1 (a b : Fin 3) : inducedStateMatrix outerErrataP outerErrataPi a b =
      if a = b then (9 / 10 : ℝ) else (1 / 20 : ℝ) := by
    simp [inducedStateMatrix_apply, outerErrataPi_apply, outerErrataP_apply]
  induction k generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, ih i 0, ih i 1, ih i 2, h1 0 j, h1 1 j,
      h1 2 j]
    fin_cases i <;> fin_cases j <;> simp <;> ring
private lemma stateMixingTime_outerErrata_le_250 :
    stateMixingTime outerErrataP outerErrataPi isMDPTransition_outerErrataP
      isBehaviorPolicyMC_outerErrata (1 / 10 ^ 13) ≤ 250 := by
  rw [stateMixingTime_def, stationaryDist_outerErrata]
  refine Matrix.mixingTime_le_of_le ?_; rw [Matrix.maxTvDist_eq_sup']
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  have htv : tvDistVec (((inducedStateMatrix outerErrataP outerErrataPi) ^ 250) i)
      (fun _ ↦ (1 / 3 : ℝ)) = (2 / 3 : ℝ) * (17 / 20 : ℝ) ^ 250 := by
    rw [tvDistVec_apply, Fin.sum_univ_three, outerErrata_pow_apply, outerErrata_pow_apply,
      outerErrata_pow_apply]
    fin_cases i <;> simp [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 20)
      250)] <;> ring
  have hpow5 : (17 / 20 : ℝ) ^ 5 ≤ 1 / 2 := by norm_num
  have hpow250 : (17 / 20 : ℝ) ^ 250 ≤ 1 / 2 ^ 50 := by
    rw [show (250 : ℕ) = 5 * 50 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hpow5 50).trans_eq (by rw [one_div_pow])
  rw [htv]; exact (mul_le_mul_of_nonneg_left hpow250 (by norm_num)).trans (by norm_num)
private lemma one_third_le_lambdaMin_outerErrata :
    (1 / 3 : ℝ) ≤ lambdaMin outerErrataPhi (fun _ ↦ (1 / 3 : ℝ)) outerErrataPi := by
  rw [lambdaMin_def, ite_eq_right_iff.mpr fun h ↦ by cases h]
  refine le_csInf ⟨_, EuclideanSpace.single 0 1, by simp, rfl⟩ ?_
  rintro r ⟨θ, hθ, rfl⟩
  have hsq : θ.ofLp 0 ^ 2 + θ.ofLp 1 ^ 2 = 1 := by
    have h1 := congr_arg (· ^ 2) hθ
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa only [Real.norm_eq_abs, sq_abs, one_pow] using h1
  have hval : weightedDNormSq (fun _ ↦ (1 / 3 : ℝ)) outerErrataPi (linApprox outerErrataPhi θ) =
      (1 / 3 : ℝ) * (θ.ofLp 0 ^ 2 + θ.ofLp 1 ^ 2) +
        (1 / 12 : ℝ) * (θ.ofLp 0 + θ.ofLp 1) ^ 2 := by
    simp only [weightedDNormSq_def, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one,
      Fin.sum_univ_two, saStationaryWeight_apply, linApprox_apply, outerErrataPhi_apply,
      outerErrataPi_apply]; ring
  rw [hval, hsq]; nlinarith [sq_nonneg (θ.ofLp 0 + θ.ofLp 1)]

/-- Counterexample showing that subspace Bellman completeness
$\mathcal{H}(\mathcal{W}) \subseteq \mathcal{W}$ does not eliminate $E_4$ for `alg1TruncQ` when
$\hat{\theta}_0 \ne 0$: on `outerErrata` at $T = 1$, all standing and Theorem 3.1 hypotheses
hold yet the $E_4 = 0$ bound fails strictly. -/
theorem alg1TruncQ_bellman_complete_nonzero_init_counterexample :
    let γ : ℝ := 4 / 5
    let μ := stationaryDist outerErrataP outerErrataPi isMDPTransition_outerErrataP
      isBehaviorPolicyMC_outerErrata
    let lamMin := lambdaMin outerErrataPhi μ outerErrataPi
    let Qstar := optimalQ outerErrataP outerErrataR γ isMDPTransition_outerErrataP
      (by norm_num) (by norm_num)
    let θHat₀ : E 2 := WithLp.toLp 2 ![-20, 0]
    (∀ Q ∈ featureSubspace outerErrataPhi,
      bellmanOp outerErrataP outerErrataR γ Q ∈ featureSubspace outerErrataPhi) ∧
      ∃ α : ℝ, ∃ K : ℕ, (0 < α ∧ α ≤ lamMin * (1 - γ) ^ 2 / 130) ∧
        stateMixingTime outerErrataP outerErrataPi isMDPTransition_outerErrataP
          isBehaviorPolicyMC_outerErrata α + 1 ≤ K ∧
        γ ^ 1 * ‖vecTrunc (truncRadius γ) (linApprox outerErrataPhi θHat₀) - Qstar‖ +
          2 * (1 - lamMin * α) ^ (((K - (stateMixingTime outerErrataP outerErrataPi
            isMDPTransition_outerErrataP isBehaviorPolicyMC_outerErrata α + 1) : ℕ) : ℝ) / 2) /
            (√lamMin * (1 - γ) ^ 2) +
          24 * √(α * ((stateMixingTime outerErrataP outerErrataPi isMDPTransition_outerErrataP
            isBehaviorPolicyMC_outerErrata α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ) ^ 2) <
          markovHistoryExpect (tripleTransitionMatrix outerErrataP outerErrataPi)
            (tripleInitialDist outerErrataP outerErrataPi μ) (K * 1)
            (fun h ↦ ‖alg1TruncQ outerErrataR γ outerErrataPhi (fun _ ↦ α) θHat₀ K 1 h -
              Qstar‖) := by
  intro γ μ lamMin Qstar θHat₀
  have hμ : μ = fun _ ↦ (1 / 3 : ℝ) := stationaryDist_outerErrata
  have hComp : ∀ Q ∈ featureSubspace outerErrataPhi,
      bellmanOp outerErrataP outerErrataR γ Q ∈ featureSubspace outerErrataPhi := by
    intro Q hQ; obtain ⟨θ, rfl⟩ := mem_featureSubspace_iff.mp hQ
    refine mem_featureSubspace_iff.mpr ⟨WithLp.toLp 2 ![1 + (37 / 50 : ℝ) * θ.ofLp 0 +
      (3 / 50 : ℝ) * θ.ofLp 1, (3 / 50 : ℝ) * θ.ofLp 0 + (37 / 50 : ℝ) * θ.ofLp 1], ?_⟩
    ext ⟨s, a⟩; fin_cases a
    simp only [bellmanOp_apply, maxActionQ_fin_one', linApprox_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, outerErrataP_apply, outerErrataR_apply, outerErrataPhi_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    fin_cases s <;> norm_num [γ] <;> ring
  have hW := saWeight_pos_of_isBehavior isMDPTransition_outerErrataP isBehaviorPolicyMC_outerErrata
  have hLam_lb : (1 / 3 : ℝ) ≤ lamMin := by
    dsimp only [lamMin]; rw [hμ]; exact one_third_le_lambdaMin_outerErrata
  have hLam_le : lamMin ≤ 1 := lambdaMin_le_one isNormalizedFeature_outerErrataPhi
    (fun sa ↦ (hW sa).le) (isProbDist_saStationaryWeight (isProbDist_stationaryDist
      isMDPTransition_outerErrataP isBehaviorPolicyMC_outerErrata)
      isBehaviorPolicyMC_outerErrata.isStochasticMatrix).sum_eq_one
  let α : ℝ := 1 / 10 ^ 13
  have hα_val : α = 1 / 10 ^ 13 := rfl
  have hα_pos : 0 < α := by norm_num [α]
  have hα_le : α ≤ lamMin * (1 - γ) ^ 2 / 130 := by
    have h1 : (1 / 10 ^ 13 : ℝ) ≤ (1 / 3 : ℝ) * (1 - 4 / 5) ^ 2 / 130 := by norm_num
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hLam_lb
      (sq_nonneg _)) (by norm_num))
  let t_α := stateMixingTime outerErrataP outerErrataPi isMDPTransition_outerErrataP
    isBehaviorPolicyMC_outerErrata α
  have ht_le : t_α + 1 ≤ 252 := (Nat.succ_le_succ stateMixingTime_outerErrata_le_250).trans
    (by decide)
  have hStep : α * ((t_α + 1 : ℕ) : ℝ) ≤ lamMin * (1 - γ) ^ 2 / 130 := by
    have h1 : ((t_α + 1 : ℕ) : ℝ) ≤ 252 := by exact_mod_cast ht_le
    have h2 : α * ((t_α + 1 : ℕ) : ℝ) ≤ (1 / 3 : ℝ) * (1 - 4 / 5) ^ 2 / 130 := by
      rw [hα_val]; nlinarith
    exact h2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hLam_lb
      (sq_nonneg _)) (by norm_num))
  have hc₀ : 0 < 1 - lamMin * α := by rw [hα_val]; nlinarith [hLam_le]
  have hc₁ : 1 - lamMin * α < 1 := by rw [hα_val]; nlinarith [hLam_lb]
  obtain ⟨K, hK2, hKrpow⟩ := exists_K_rpow_half_lt hc₀ hc₁ (by norm_num : (0 : ℝ) < 1 / 10 ^ 6) 252
  have hK : t_α + 1 ≤ K := ht_le.trans hK2
  have hbias_small := hKrpow (t_α + 1) ht_le
  have hsqrt_lam : (1 / 2 : ℝ) ≤ √lamMin :=
    (by norm_num : (1 / 2 : ℝ) = √(1 / 4)).trans_le (Real.sqrt_le_sqrt (by linarith))
  have hsqrt_at : √(α * ((t_α + 1 : ℕ) : ℝ)) ≤ 1 / 10 ^ 5 := by
    have h2 : ((t_α + 1 : ℕ) : ℝ) ≤ 252 := by exact_mod_cast ht_le
    have hle : α * ((t_α + 1 : ℕ) : ℝ) ≤ (1 / 10 ^ 5) ^ 2 := by rw [hα_val]; nlinarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
  have hE2_le : 2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) /
      (√lamMin * (1 - γ) ^ 2) ≤ 1 / 10 ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have hden : (1 / 50 : ℝ) ≤ √lamMin * (1 - γ) ^ 2 := by dsimp [γ]; linarith
    linarith
  have hE3_le : 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ) ^ 2) ≤ 2 / 10 ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hden : (1 / 75 : ℝ) ≤ lamMin * (1 - γ) ^ 2 := by dsimp [γ]; linarith
    nlinarith
  have hinner_le : 2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) /
      (√lamMin * (1 - γ)) + 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ)) ≤
      1 / 10 ^ 2 := by
    have hden1 : (1 / 10 : ℝ) ≤ √lamMin * (1 - γ) := by dsimp [γ]; linarith
    have hden2 : (1 / 15 : ℝ) ≤ lamMin * (1 - γ) := by dsimp [γ]; linarith
    have hb1 : 2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) /
        (√lamMin * (1 - γ)) ≤ 1 / 10 ^ 4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hb2 : 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ)) ≤ 5 / 10 ^ 3 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have hμProb := isProbDist_stationaryDist isMDPTransition_outerErrataP
    isBehaviorPolicyMC_outerErrata
  have hdelta := alg1TruncQ_succ_sub_tpb_expect_le isMDPTransition_outerErrataP
    isBoundedReward_outerErrataR (by norm_num) (by norm_num) hasFullColumnRank_outerErrataPhi
    isNormalizedFeature_outerErrataPhi isBehaviorPolicyMC_outerErrata hμProb hα_pos hStep hK
    θHat₀ 0
  let QHat₀ := vecTrunc (truncRadius γ) (linApprox outerErrataPhi θHat₀)
  let TP0 := truncProjBellmanOp outerErrataP outerErrataR γ outerErrataPhi μ outerErrataPi QHat₀
  have hr : truncRadius γ = 5 := by rw [truncRadius_def]; norm_num [γ]
  have hQ₀ : QHat₀ = fun sa ↦ match sa.1 with | 0 => -5 | 1 => -5 | 2 => 0 := by
    ext ⟨s, a⟩; fin_cases a; simp only [QHat₀, θHat₀, hr, vecTrunc_apply, scalarTrunc_def,
      linApprox_apply, Fin.sum_univ_two, outerErrataPhi_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; fin_cases s <;> norm_num
  have hθ₂ : projParam outerErrataPhi μ outerErrataPi (bellmanOp outerErrataP outerErrataR γ
      QHat₀) = WithLp.toLp 2 ![-101 / 30, -29 / 30] := by
    have hW_const : ∀ sa : Fin 3 × Fin 1,
        0 < saStationaryWeight (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) outerErrataPi sa :=
      fun _ ↦ by norm_num [saStationaryWeight_apply]
    rw [hμ]; symm; refine (eq_projParam_iff hasFullColumnRank_outerErrataPhi hW_const).mpr ?_
    refine WithLp.ofLp_injective 2 (funext fun j ↦ ?_)
    simp only [gramOp_ofLp, gramRhs_ofLp, Matrix.mulVec, dotProduct, gramMatrix_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one, Fin.sum_univ_two,
      saStationaryWeight_apply, outerErrataPi_apply, outerErrataPhi_apply, bellmanOp_apply,
      maxActionQ_fin_one', hQ₀, outerErrataP_apply, outerErrataR_apply, γ, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    fin_cases j <;> norm_num
  have hTP0_lb : (1783 / 240 : ℝ) ≤ ‖TP0 - Qstar‖ := by
    have hval : TP0 (0, 0) = -101 / 30 := by
      dsimp only [TP0]; rw [truncProjBellmanOp_def, projW_def, hθ₂, hr, vecTrunc_apply,
        scalarTrunc_def, linApprox_apply, Fin.sum_univ_two]; norm_num [outerErrataPhi_apply]
    have h := norm_le_pi_norm (TP0 - Qstar) (0, 0)
    rw [Real.norm_eq_abs, Pi.sub_apply, hval, show Qstar (0, 0) = 65 / 16 from by
      rw [show Qstar = fun sa ↦ match sa.1 with | 0 => 65 / 16 | 1 => 5 / 2 | 2 => 15 / 16
        from optimalQ_outerErrata]] at h
    exact (by norm_num : (1783 / 240 : ℝ) = |(-101 / 30 : ℝ) - 65 / 16|).trans_le h
  have hQ₀_norm : ‖QHat₀ - Qstar‖ = 145 / 16 := by
    have hQs : Qstar = fun sa ↦ match sa.1 with | 0 => 65 / 16 | 1 => 5 / 2 | 2 => 15 / 16 :=
      optimalQ_outerErrata
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun ⟨s, a⟩ ↦ ?_) ?_
    · fin_cases a; fin_cases s <;> norm_num [hQ₀, hQs]
    · have h00 : (QHat₀ - Qstar) (0, 0) = -145 / 16 := by
        rw [Pi.sub_apply, hQ₀, hQs]; norm_num
      calc (145 / 16 : ℝ) = ‖(QHat₀ - Qstar) (0, 0)‖ := by rw [h00, Real.norm_eq_abs]; norm_num
        _ ≤ ‖QHat₀ - Qstar‖ := norm_le_pi_norm (QHat₀ - Qstar) (0, 0)
  have hP_tr := isStochasticMatrix_tripleTransitionMatrix isMDPTransition_outerErrataP
    isBehaviorPolicyMC_outerErrata.isStochasticMatrix
  have hν₀ := isProbDist_tripleInitialDist isMDPTransition_outerErrataP
    isBehaviorPolicyMC_outerErrata.isStochasticMatrix hμProb
  have htri : ‖TP0 - Qstar‖ ≤ markovHistoryExpect (tripleTransitionMatrix outerErrataP
      outerErrataPi) (tripleInitialDist outerErrataP outerErrataPi μ) (K * 1)
      (fun h ↦ ‖alg1TruncQ outerErrataR γ outerErrataPhi (fun _ ↦ α) θHat₀ K 1 h - Qstar‖) +
      markovHistoryExpect (tripleTransitionMatrix outerErrataP outerErrataPi)
        (tripleInitialDist outerErrataP outerErrataPi μ) (K * 1) (fun h ↦
          ‖alg1TruncQ outerErrataR γ outerErrataPhi (fun _ ↦ α) θHat₀ K 1 h - TP0‖) := by
    have hpw (h : Fin (K * 1) → Fin 3 × Fin 1 × Fin 3) : ‖TP0 - Qstar‖ ≤
        ‖alg1TruncQ outerErrataR γ outerErrataPhi (fun _ ↦ α) θHat₀ K 1 h - Qstar‖ +
        ‖alg1TruncQ outerErrataR γ outerErrataPhi (fun _ ↦ α) θHat₀ K 1 h - TP0‖ := by
      rw [norm_sub_rev _ TP0, add_comm]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hm := markovHistoryExpect_mono hP_tr hν₀ hpw
    rwa [markovHistoryExpect_const hP_tr hν₀ _ (K * 1), markovHistoryExpect_add] at hm
  simp only [alg1TruncQ_zero] at hdelta
  exact ⟨hComp, α, K, ⟨hα_pos, hα_le⟩, hK, by
    dsimp only [γ, μ, lamMin, t_α, Qstar, QHat₀, TP0] at *
    linarith [hdelta, hinner_le]⟩

/-! ### Part 4: `triadMDP` — Spurious Fixed Point under $\mathcal{W}$-Completeness -/

/-- Three-state, two-action transition kernel `triadP` satisfying $\mathcal{H}(\mathcal{W})
\subseteq \mathcal{W}$. -/
def triadP : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun a ↦ Matrix.of fun s s' ↦
  match a, s, s' with
  | 0, 0, 0 => 1 / 20 | 0, 0, 1 => 7 / 20 | 0, 0, 2 => 3 / 5
  | 0, 1, 0 => 3 / 10 | 0, 1, 1 => 133 / 200 | 0, 1, 2 => 7 / 200
  | 0, 2, 0 => 7 / 40 | 0, 2, 1 => 203 / 400 | 0, 2, 2 => 127 / 400
  | 1, 0, 0 => 13 / 20 | 1, 0, 1 => 3 / 10 | 1, 0, 2 => 1 / 20
  | 1, 1, 0 => 3 / 10 | 1, 1, 1 => 133 / 200 | 1, 1, 2 => 7 / 200
  | 1, 2, 0 => 19 / 40 | 1, 2, 1 => 193 / 400 | 1, 2, 2 => 17 / 400
@[simp, grind =] theorem triadP_apply (a : Fin 2) (s s' : Fin 3) : triadP a s s' =
    match a, s, s' with
    | 0, 0, 0 => 1 / 20 | 0, 0, 1 => 7 / 20 | 0, 0, 2 => 3 / 5
    | 0, 1, 0 => 3 / 10 | 0, 1, 1 => 133 / 200 | 0, 1, 2 => 7 / 200
    | 0, 2, 0 => 7 / 40 | 0, 2, 1 => 203 / 400 | 0, 2, 2 => 127 / 400
    | 1, 0, 0 => 13 / 20 | 1, 0, 1 => 3 / 10 | 1, 0, 2 => 1 / 20
    | 1, 1, 0 => 3 / 10 | 1, 1, 1 => 133 / 200 | 1, 1, 2 => 7 / 200
    | 1, 2, 0 => 19 / 40 | 1, 2, 1 => 193 / 400 | 1, 2, 2 => 17 / 400 := by rfl
/-- Behavior policy `triadPi` with positive exploration probabilities on `Fin 3 × Fin 2`. -/
def triadPi : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun s a ↦
  match s, a with
  | 0, 0 => 999 / 1000 | 0, 1 => 1 / 1000
  | 1, 0 => 1 / 2 | 1, 1 => 1 / 2
  | 2, 0 => 999 / 1000 | 2, 1 => 1 / 1000
@[simp, grind =] theorem triadPi_apply (s : Fin 3) (a : Fin 2) : triadPi s a =
    match s, a with
    | 0, 0 => 999 / 1000 | 0, 1 => 1 / 1000
    | 1, 0 => 1 / 2 | 1, 1 => 1 / 2
    | 2, 0 => 999 / 1000 | 2, 1 => 1 / 1000 := by rfl
/-- Two-dimensional normalized feature matrix `triadPhi` on `Fin 3 × Fin 2`. -/
def triadPhi : Matrix (Fin 3 × Fin 2) (Fin 2) ℝ := Matrix.of fun sa j ↦
  match sa.1, sa.2, j with
  | 0, 0, 0 => 1 / 2 | 0, 0, 1 => 0
  | 0, 1, 0 => 1 / 2 | 0, 1, 1 => 1 / 2
  | 1, 0, 0 => 1 / 2 | 1, 0, 1 => -(1 / 20)
  | 1, 1, 0 => 1 / 2 | 1, 1, 1 => -(1 / 20)
  | 2, 0, 0 => 1 / 2 | 2, 0, 1 => -(1 / 40)
  | 2, 1, 0 => 1 / 2 | 2, 1, 1 => 9 / 40
@[simp, grind =] theorem triadPhi_apply (sa : Fin 3 × Fin 2) (j : Fin 2) : triadPhi sa j =
    match sa.1, sa.2, j with
    | 0, 0, 0 => 1 / 2 | 0, 0, 1 => 0
    | 0, 1, 0 => 1 / 2 | 0, 1, 1 => 1 / 2
    | 1, 0, 0 => 1 / 2 | 1, 0, 1 => -(1 / 20)
    | 1, 1, 0 => 1 / 2 | 1, 1, 1 => -(1 / 20)
    | 2, 0, 0 => 1 / 2 | 2, 0, 1 => -(1 / 40)
    | 2, 1, 0 => 1 / 2 | 2, 1, 1 => 9 / 40 := by rfl
/-- Bounded reward `triadR = triadPhi (1/5, 8/5)` in $[1/50, 9/10]$ on `Fin 3 × Fin 2`. -/
def triadR : Fin 3 × Fin 2 → ℝ := fun sa ↦
  match sa.1, sa.2 with
  | 0, 0 => 1 / 10 | 0, 1 => 9 / 10
  | 1, 0 => 1 / 50 | 1, 1 => 1 / 50
  | 2, 0 => 3 / 50 | 2, 1 => 23 / 50
@[simp, grind =] theorem triadR_apply (sa : Fin 3 × Fin 2) : triadR sa =
    match sa.1, sa.2 with
    | 0, 0 => 1 / 10 | 0, 1 => 9 / 10
    | 1, 0 => 1 / 50 | 1, 1 => 1 / 50
    | 2, 0 => 3 / 50 | 2, 1 => 23 / 50 := by rfl
/-- Exact stationary state distribution `triadMu` of `inducedStateMatrix triadP triadPi`. -/
def triadMu : Fin 3 → ℝ := ![210968 / 967175, 543143 / 967175, 213064 / 967175]
@[simp, grind =] theorem triadMu_apply (s : Fin 3) :
    triadMu s = (![210968 / 967175, 543143 / 967175, 213064 / 967175] : Fin 3 → ℝ) s := by rfl

theorem isMDPTransition_triadP : IsMDPTransition triadP :=
  isMDPTransition_iff.mpr fun a ↦ (isStochasticMatrix_iff _).mpr ⟨fun s s' ↦ by
    fin_cases a <;> fin_cases s <;> fin_cases s' <;> norm_num, fun s ↦ by
    fin_cases a <;> fin_cases s <;> simp [Fin.sum_univ_three] <;> norm_num⟩
theorem isBoundedReward_triadR : IsBoundedReward triadR :=
  isBoundedReward_iff.mpr fun ⟨s, a⟩ ↦ by fin_cases s <;> fin_cases a <;> norm_num [triadR_apply]
theorem hasFullColumnRank_triadPhi : HasFullColumnRank triadPhi := by
  rw [hasFullColumnRank_iff_injective_linApprox]; intro θ₁ θ₂ h
  have h00 := congr_fun h (0, 0); have h01 := congr_fun h (0, 1)
  simp only [linApprox_apply, Fin.sum_univ_two, triadPhi_apply] at h00 h01
  norm_num at h00 h01
  have hj0 : θ₁.ofLp 0 = θ₂.ofLp 0 := by linarith
  have hj1 : θ₁.ofLp 1 = θ₂.ofLp 1 := by linarith
  exact WithLp.ofLp_injective 2 (funext fun j ↦ by fin_cases j <;> assumption)
theorem isNormalizedFeature_triadPhi : IsNormalizedFeature triadPhi :=
  isNormalizedFeature_iff.mpr fun ⟨s, a⟩ ↦ by
    fin_cases s <;> fin_cases a <;> norm_num [Fin.sum_univ_two, triadPhi_apply]
theorem isBehaviorPolicyMC_triad : IsBehaviorPolicyMC triadP triadPi := by
  rw [isBehaviorPolicyMC_iff]
  have hpos (i j : Fin 3) : 0 < inducedStateMatrix triadP triadPi i j := by
    fin_cases i <;> fin_cases j <;>
      simp [inducedStateMatrix_apply, Fin.sum_univ_two] <;> norm_num
  rcases (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp ⟨fun i j ↦ (hpos i j).le, 1,
    Nat.one_pos, fun i j ↦ by simpa only [pow_one] using hpos i j⟩ with ⟨hirr, haper⟩
  exact ⟨(isStochasticMatrix_iff _).mpr ⟨fun s a ↦ by fin_cases s <;> fin_cases a <;> norm_num,
    fun s ↦ by fin_cases s <;> simp [Fin.sum_univ_two] <;> norm_num⟩,
    fun s a ↦ by fin_cases s <;> fin_cases a <;> norm_num, hirr, haper⟩
theorem stationaryDist_triad : stationaryDist triadP triadPi
    isMDPTransition_triadP isBehaviorPolicyMC_triad = triadMu := by
  symm; refine eq_stationaryDist isMDPTransition_triadP isBehaviorPolicyMC_triad
    (isProbDist_iff.mpr ⟨fun s ↦ by fin_cases s <;> norm_num, by
      simp [Fin.sum_univ_three]; norm_num⟩) ((isStationaryMeasure_iff _ _).mpr ?_)
  ext j; fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      inducedStateMatrix_apply] <;> norm_num
private lemma maxActionQ_fin_two_triad {S : Type*} (Q : S × Fin 2 → ℝ) (s : S) :
    maxActionQ Q s = max (Q (s, 0)) (Q (s, 1)) :=
  le_antisymm (maxActionQ_le_iff.mpr fun a ↦ by fin_cases a <;> simp)
    (max_le (apply_le_maxActionQ Q s 0) (apply_le_maxActionQ Q s 1))
theorem triad_bellman_complete_on_subspace :
    ∀ Q ∈ featureSubspace triadPhi,
      bellmanOp triadP triadR (19 / 20) Q ∈ featureSubspace triadPhi := by
  intro Q hQ; obtain ⟨θ, rfl⟩ := mem_featureSubspace_iff.mp hQ
  set v0 := maxActionQ (linApprox triadPhi θ) 0
  set v1 := maxActionQ (linApprox triadPhi θ) 1
  have hv2 : maxActionQ (linApprox triadPhi θ) 2 = (v0 + v1) / 2 := by
    have h10 : linApprox triadPhi θ (1, 0) = linApprox triadPhi θ (1, 1) := by
      simp only [linApprox_apply, Fin.sum_univ_two, triadPhi_apply]
    have h20 : linApprox triadPhi θ (2, 0) =
        (linApprox triadPhi θ (0, 0) + linApprox triadPhi θ (1, 0)) / 2 := by
      simp only [linApprox_apply, Fin.sum_univ_two, triadPhi_apply]; norm_num; ring
    have h21 : linApprox triadPhi θ (2, 1) =
        (linApprox triadPhi θ (0, 1) + linApprox triadPhi θ (1, 0)) / 2 := by
      simp only [linApprox_apply, Fin.sum_univ_two, triadPhi_apply]; norm_num; ring
    dsimp only [v0, v1]; rw [maxActionQ_fin_two_triad, maxActionQ_fin_two_triad,
      maxActionQ_fin_two_triad, h20, h21, h10, max_self]; simp only [max_def]
    split_ifs <;> linarith
  let u00 := bellmanOp triadP triadR (19 / 20) (linApprox triadPhi θ) (0, 0)
  let u01 := bellmanOp triadP triadR (19 / 20) (linApprox triadPhi θ) (0, 1)
  refine mem_featureSubspace_iff.mpr ⟨WithLp.toLp 2 ![2 * u00, 2 * (u01 - u00)], ?_⟩
  ext ⟨s, a⟩
  simp only [u00, u01, bellmanOp_apply, Fin.sum_univ_three, hv2, triadP_apply, triadR_apply]
  fin_cases s <;> fin_cases a <;>
    simp only [linApprox_apply, Fin.sum_univ_two, triadPhi_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> norm_num <;> ring
theorem optimalQ_triad : optimalQ triadP triadR (19 / 20) isMDPTransition_triadP
    (by norm_num) (by norm_num) =
    linApprox triadPhi (WithLp.toLp 2 ![30148 / 1761, 12800 / 5283]) := by
  symm; refine eq_optimalQ_of_bellmanOp_eq isMDPTransition_triadP (by norm_num) (by norm_num) ?_
  ext ⟨s, a⟩; fin_cases s <;> fin_cases a <;>
    simp only [bellmanOp_apply, maxActionQ_fin_two_triad, linApprox_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, triadPhi_apply, triadP_apply, triadR_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> norm_num

/-- Spurious fixed point $Q^\dagger \in B_{20}$ of `truncProjBellmanOp` on `triadMDP`. -/
def triadQSpurious : Fin 3 × Fin 2 → ℝ :=
  vecTrunc (truncRadius (19 / 20)) (linApprox triadPhi
    (WithLp.toLp 2 ![31797693366475174 / 875044311907425, 2578212734707348 / 175008862381485]))

theorem truncProjBellmanOp_multiple_fixedPoints_of_bellman_complete :
    let γ : ℝ := 19 / 20
    let μ := stationaryDist triadP triadPi isMDPTransition_triadP isBehaviorPolicyMC_triad
    let Qstar := optimalQ triadP triadR γ isMDPTransition_triadP (by norm_num) (by norm_num)
    IsMDPTransition triadP ∧ IsBoundedReward triadR ∧ HasFullColumnRank triadPhi ∧
      IsNormalizedFeature triadPhi ∧ IsBehaviorPolicyMC triadP triadPi ∧
      (∀ Q ∈ featureSubspace triadPhi, bellmanOp triadP triadR γ Q ∈ featureSubspace triadPhi) ∧
      subspaceApproxError triadP triadR γ triadPhi μ triadPi = 0 ∧
      0 < approxError triadP triadR γ triadPhi μ triadPi ∧
      triadQSpurious ∈ linfBall (truncRadius γ) ∧
      truncProjBellmanOp triadP triadR γ triadPhi μ triadPi triadQSpurious = triadQSpurious ∧
      10 ≤ ‖triadQSpurious - Qstar‖ := by
  intro γ μ Qstar
  have hP := isMDPTransition_triadP; have hMC := isBehaviorPolicyMC_triad
  have hμ : μ = triadMu := stationaryDist_triad
  have hW := saWeight_pos_of_isBehavior hP hMC
  have hr : truncRadius γ = 20 := by rw [truncRadius_def]; norm_num [γ]
  have hsub0 : subspaceApproxError triadP triadR γ triadPhi μ triadPi = 0 :=
    subspaceApproxError_eq_zero_of_bellman_complete hP isBoundedReward_triadR (by norm_num [γ])
      (by norm_num [γ]) hasFullColumnRank_triadPhi hW triad_bellman_complete_on_subspace
  let θ_sp : E 2 := WithLp.toLp 2
    ![31797693366475174 / 875044311907425, 2578212734707348 / 175008862381485]
  have hQsp_eval : ∀ (s : Fin 3) (a : Fin 2), triadQSpurious (s, a) = match s, a with
      | 0, 0 => 15898846683237587 / 875044311907425
      | 0, 1 => 20 | 1, 0 => 610171739982430 / 35001772476297
      | 1, 1 => 610171739982430 / 35001772476297
      | 2, 0 => 944034550993889 / 53032988600450 | 2, 1 => 20 := by
    intro s a; rw [triadQSpurious, vecTrunc_apply, hr, scalarTrunc_def, linApprox_apply,
      Fin.sum_univ_two]
    fin_cases s <;> fin_cases a <;>
      simp only [triadPhi_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hgram : gramOp triadPhi μ triadPi θ_sp =
      gramRhs triadPhi μ triadPi (bellmanOp triadP triadR γ triadQSpurious) := by
    refine WithLp.ofLp_injective 2 (funext fun j ↦ by
      simp only [gramOp_ofLp, gramRhs_ofLp, Matrix.mulVec, dotProduct, gramMatrix_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, hμ,
        saStationaryWeight_apply, triadMu_apply, triadPi_apply, triadPhi_apply, bellmanOp_apply,
        maxActionQ_fin_two_triad, hQsp_eval, triadP_apply, triadR_apply, γ, θ_sp,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      fin_cases j <;> norm_num)
  have hTP : truncProjBellmanOp triadP triadR γ triadPhi μ triadPi triadQSpurious =
      triadQSpurious := by
    rw [truncProjBellmanOp_def, projW_def, ← (eq_projParam_iff hasFullColumnRank_triadPhi hW).mpr
      hgram]; rfl
  have hmem : triadQSpurious ∈ linfBall (truncRadius γ) := mem_linfBall_iff.mpr
    (norm_vecTrunc_le (truncRadius_nonneg (by norm_num [γ])) _)
  have hdist : 10 ≤ ‖triadQSpurious - Qstar‖ := by
    have h01 := norm_le_pi_norm (triadQSpurious - Qstar) (0, 1)
    have hQs01 : Qstar (0, 1) = 51622 / 5283 := by
      rw [show Qstar = _ from optimalQ_triad, linApprox_apply, Fin.sum_univ_two]
      simp only [triadPhi_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [Pi.sub_apply, hQsp_eval 0 1, hQs01, Real.norm_eq_abs] at h01
    norm_num at h01; linarith
  have happ_pos : 0 < approxError triadP triadR γ triadPhi μ triadPi := by
    have hpt : (0 : ℝ) <
        |(triadQSpurious - bellmanOp triadP triadR γ triadQSpurious) (0, 1)| := by
      simp only [Pi.sub_apply, bellmanOp_apply, maxActionQ_fin_two_triad, Fin.sum_univ_three,
        hQsp_eval, triadR_apply, triadP_apply, γ]; norm_num
    have h01 : (0 : ℝ) <
        ‖truncProjBellmanOp triadP triadR γ triadPhi μ triadPi triadQSpurious -
          bellmanOp triadP triadR γ triadQSpurious‖ := by
      rw [← Real.norm_eq_abs] at hpt
      have h1 : (0 : ℝ) < ‖(truncProjBellmanOp triadP triadR γ triadPhi μ triadPi triadQSpurious -
          bellmanOp triadP triadR γ triadQSpurious) (0, 1)‖ := by rw [hTP]; exact hpt
      exact h1.trans_le (norm_le_pi_norm (truncProjBellmanOp triadP triadR γ triadPhi μ triadPi
        triadQSpurious - bellmanOp triadP triadR γ triadQSpurious) (0, 1))
    exact h01.trans_le (norm_truncProjBellmanOp_sub_bellmanOp_le_approxError hP
      isBoundedReward_triadR (by norm_num [γ]) (by norm_num [γ]) (mem_linfBall_iff.mp hmem))
  exact ⟨hP, isBoundedReward_triadR, hasFullColumnRank_triadPhi, isNormalizedFeature_triadPhi,
    hMC, triad_bellman_complete_on_subspace, hsub0, happ_pos, hmem, hTP, hdist⟩

end Papers.arxiv_2203_02628
end
