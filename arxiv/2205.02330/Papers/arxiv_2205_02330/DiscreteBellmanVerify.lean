module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Angiuli, Nils Detering, Jean-Pierre
   Fouque, Mathieu Laurière, Jimin Lin, "Reinforcement Learning Algorithm for Mixed Mean Field
   Control Games", arXiv:2205.02330 (v1), https://arxiv.org/abs/2205.02330. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02330.DiscreteMFCG

/-!
# McKean–Vlasov Bellman Verification and Finite-Horizon Extended DP

Dynamic programming verification for both formulations in `Papers.arxiv_2205_02330.DiscreteMFCG`:

1. **Infinite-horizon MKV Bellman verification**: generalizes `DiscreteMFCG` to arbitrary
   state–action dependent families `μ_xa : X → A → X → ℝ` as in `\eqref{MKV-Bellman}`, where
   $\mu^{*,\mu}_{x,a} = \lim_{t \to \infty} \mathcal{L}(X_t^{\alpha^*_{x,a}, \mu})$ agrees with
   $\mu_{\mathrm{loc}}$ along the greedy diagonal $(x', \alpha^*(x'))$.
2. **Finite-horizon extended DP verification**: connects `mfcgExtendedCost` with backward DP
   (`mfcgExtendedVStar`, `mfcgExtendedQStar`, `mfcgExtendedGreedyPolicy`) via simplex invariance,
   backward suffix cost (`mfcgExtendedSuffixCost`), action-value lookahead
   (`mfcgExtendedActionValue`), diagonal Bellman consistency for general `ν_mod`, and global
   optimality for fixed local flows `ν_loc`.

## Main declarations

* `Papers.arxiv_2205_02330.mfcgAsymptoticCost_greedyOptimalQ_eq_inf_of_diag`,
  `Papers.arxiv_2205_02330.mfcgActionValue_greedyOptimalQ_eq_mfcgOptimalQ_of_diag`,
  `Papers.arxiv_2205_02330.mfcgActionValue_greedyOptimalQ_eq_mfcgOptimalQ_of_tendsto`,
  `Papers.arxiv_2205_02330.witness_mkvBellman_nonconst`:
  infinite-horizon MKV Bellman verification for general `μ_xa` and non-constant witness on
  `Fin 2 × Fin 2`.
* `Papers.arxiv_2205_02330.mem_discreteSimplex_mfcgExtendedStateFlow`,
  `Papers.arxiv_2205_02330.mfcgExtendedSuffixCost`,
  `Papers.arxiv_2205_02330.mfcgExtendedActionValue`,
  `Papers.arxiv_2205_02330.mfcgExtendedCost_eq_sum_suffixCost`:
  finite-horizon simplex preservation, stage-$t$ suffix cost, action-value lookahead, and
  telescoping identification with `mfcgExtendedCost`.
* `Papers.arxiv_2205_02330.mfcgExtendedSuffixCost_greedy_eq_VStar_of_diag`,
  `Papers.arxiv_2205_02330.mfcgExtendedCost_greedy_eq_sum_VStar_of_diag`,
  `Papers.arxiv_2205_02330.mfcgExtendedActionValue_greedy_eq_QStar_of_diag`:
  diagonal-consistency Bellman verification for general state–action–time-dependent `ν_mod`.
* `Papers.arxiv_2205_02330.mfcgExtendedVStar_le_suffixCost`,
  `Papers.arxiv_2205_02330.mfcgExtendedQStar_le_actionValue`,
  `Papers.arxiv_2205_02330.sum_mfcgExtendedVStar_le_cost`,
  `Papers.arxiv_2205_02330.isLeast_mfcgExtendedCost_greedy`:
  global fixed-flow DP lower bounds and `IsLeast` optimality for `mfcgExtendedGreedyPolicy`.
* `Papers.arxiv_2205_02330.witness_extendedDP_nonconst`:
  non-degenerate `T = 2`, `Fin 2 × Fin 2` witness verifying non-constant `ν_mod` diagonal
  consistency and fixed-flow global optimality with strict suboptimality.

## Source correspondence

* `main.tex` (`arXiv:2205.02330v4`):
  * , ,  (lines 242–262):
    infinite-horizon MKV Bellman verification for $\mu^{*,\mu}_{x,a}$.
  * , Section 3.2 (lines 219–295): finite-horizon extended MFCG cost,
    $Q^*_{t,\nu}$, $V^*_{t,\nu}$, and backward dynamic programming optimality verification.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2205_02330

open Finset Filter Matrix PaperLib.ProbabilityTheory ProbabilityTheory Topology

private lemma single_mem_discreteSimplex_local {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    (Pi.single x (1 : ℝ) : X → ℝ) ∈ discreteSimplex X := by
  rw [mem_discreteSimplex_iff]
  refine ⟨fun y ↦ ?_, by simp⟩
  by_cases hy : y = x
  · subst hy; simp
  · simp [Pi.single_eq_of_ne hy]

/-- Starting from a point mass $\delta_x$, the infinite-horizon asymptotic cost of the greedy
policy $\alpha^* = \arg\min_{a'} Q^*(x, a')$ for `Qstar := mfcgOptimalQ p f γ μ μ_xa` equals
$\min_{a' \in A} Q^*(x, a')$ whenever `μ_xa` agrees with `μ_loc` along the greedy diagonal
`(x', αstar x')`. -/
theorem mfcgAsymptoticCost_greedyOptimalQ_eq_inf_of_diag
    {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [Nonempty A]
    {p : X → A → (X → ℝ) → X → ℝ} (f : X → A → (X → ℝ) → (X → ℝ) → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : X → ℝ}
    (hp : ∀ x a, p x a μ ∈ discreteSimplex X)
    (μ_loc : X → ℝ) (μ_xa : X → A → X → ℝ)
    (hdiag : ∀ x', μ_xa x' (greedyPolicyOfQ (mfcgOptimalQ p f γ μ μ_xa) x') = μ_loc)
    (x : X) :
    let Qstar := mfcgOptimalQ p f γ μ μ_xa
    let αstar := greedyPolicyOfQ Qstar
    mfcgAsymptoticCost p f γ (Pi.single x 1) μ μ_loc αstar =
      Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ Qstar (x, a')) := by
  intro Qstar αstar
  let J : X → ℝ := fun z ↦ mfcgAsymptoticCost p f γ (Pi.single z 1) μ μ_loc αstar
  let V : X → ℝ := fun z ↦ Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ Qstar (z, a'))
  have hJ : ∀ z : X,
      J z = f z (αstar z) μ μ_loc + γ * ∑ x' : X, p z (αstar z) μ x' * J x' := by
    intro z
    have hsum :=
      summable_mfcgAsymptoticCost f hγ₀ hγ₁ (single_mem_discreteSimplex_local z) hp μ_loc αstar
    have hpush : mfcgPushforward (mfcgPolicyMatrix p μ αstar) (Pi.single z 1) =
        p z (αstar z) μ := by
      ext y; simp [mfcgPushforward_apply, mfcgPolicyMatrix_apply, Pi.single_apply]
    have hlin : γ * mfcgAsymptoticCost p f γ (p z (αstar z) μ) μ μ_loc αstar =
        γ * ∑ x' : X, p z (αstar z) μ x' * J x' := by
      have h1 := mfcgActionValue_apply p f γ μ μ_loc μ_xa αstar z (αstar z)
      have h2 := mfcgActionValue_eq_bellman_asymptoticCost f hγ₀ hγ₁ hp μ_loc μ_xa αstar z
        (αstar z)
      linarith
    dsimp only [J]
    rw [mfcgAsymptoticCost_def, hsum.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, mfcgPushforwardIter_zero, Pi.single_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1
    have htail : (∑' t : ℕ, γ ^ (t + 1) *
        ∑ y : X, mfcgPushforwardIter (mfcgPolicyMatrix p μ αstar) (Pi.single z 1) (t + 1) y *
          f y (αstar y) μ μ_loc) =
        γ * mfcgAsymptoticCost p f γ (p z (αstar z) μ) μ μ_loc αstar := by
      rw [mfcgAsymptoticCost_def, ← tsum_mul_left]
      refine tsum_congr fun t ↦ ?_
      rw [pow_succ', mul_assoc, mfcgPushforwardIter_def, Function.iterate_succ_apply,
        ← mfcgPushforwardIter_def, hpush]
    rw [htail, hlin]
  have hV : ∀ z : X,
      V z = f z (αstar z) μ μ_loc + γ * ∑ x' : X, p z (αstar z) μ x' * V x' := by
    intro z
    dsimp only [V]
    rw [← apply_greedyPolicyOfQ Qstar z]
    dsimp only [Qstar, αstar]
    rw [mfcgOptimalQ_eq f hγ₀ hγ₁ hp μ_xa z (greedyPolicyOfQ (mfcgOptimalQ p f γ μ μ_xa) z),
      hdiag z]
  have hX : Nonempty X := ⟨x⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun z : X ↦ |J z - V z|)
  have hM_le : M ≤ γ * M := by
    refine Finset.sup'_le _ _ fun z _ ↦ ?_
    have hdiff : J z - V z = γ * ∑ x' : X, p z (αstar z) μ x' * (J x' - V x') := by
      rw [hJ z, hV z, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg (γ * ·) (Finset.sum_congr rfl fun x' _ ↦ (mul_sub _ _ _).symm)
    have hpz := mem_discreteSimplex_iff.mp (hp z (αstar z))
    rw [hdiff, abs_mul, abs_of_nonneg hγ₀]
    refine mul_le_mul_of_nonneg_left ?_ hγ₀
    calc |∑ x' : X, p z (αstar z) μ x' * (J x' - V x')|
        ≤ ∑ x' : X, |p z (αstar z) μ x' * (J x' - V x')| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x' : X, p z (αstar z) μ x' * |J x' - V x'| :=
        Finset.sum_congr rfl fun x' _ ↦ by rw [abs_mul, abs_of_nonneg (hpz.1 x')]
      _ ≤ ∑ x' : X, p z (αstar z) μ x' * M := Finset.sum_le_sum fun x' _ ↦
        mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun w : X ↦ |J w - V w|) (Finset.mem_univ x')) (hpz.1 x')
      _ = M := by rw [← Finset.sum_mul, hpz.2, one_mul]
  have hM_zero : M = 0 := by
    have hnonneg : 0 ≤ M :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun z : X ↦ |J z - V z|) (Finset.mem_univ x))
    nlinarith
  have hle : |J x - V x| ≤ M :=
    Finset.le_sup' (fun z : X ↦ |J z - V z|) (Finset.mem_univ x)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [abs_nonneg (J x - V x)]))

/-- Bellman optimality verification (`\eqref{MKV-Bellman}`) for a general modified local
distribution family $\mu_{x,a}$: under diagonal consistency `hdiag`, the action-value function
`mfcgActionValue` of the greedy optimal policy coincides identically with `mfcgOptimalQ`. -/
theorem mfcgActionValue_greedyOptimalQ_eq_mfcgOptimalQ_of_diag
    {X A : Type*} [Fintype X] [Fintype A] [Nonempty A]
    {p : X → A → (X → ℝ) → X → ℝ} (f : X → A → (X → ℝ) → (X → ℝ) → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : X → ℝ}
    (hp : ∀ x a, p x a μ ∈ discreteSimplex X)
    (μ_loc : X → ℝ) (μ_xa : X → A → X → ℝ)
    (hdiag : ∀ x', μ_xa x' (greedyPolicyOfQ (mfcgOptimalQ p f γ μ μ_xa) x') = μ_loc)
    (x : X) (a : A) :
    mfcgActionValue p f γ μ μ_loc μ_xa (greedyPolicyOfQ (mfcgOptimalQ p f γ μ μ_xa)) x a =
      mfcgOptimalQ p f γ μ μ_xa (x, a) := by
  classical
  rw [mfcgActionValue_eq_bellman_asymptoticCost f hγ₀ hγ₁ hp μ_loc μ_xa _ x a,
    mfcgOptimalQ_eq f hγ₀ hγ₁ hp μ_xa x a]
  congr 2
  exact Finset.sum_congr rfl fun x' _ ↦
    congrArg (p x a μ x' * ·)
      (mfcgAsymptoticCost_greedyOptimalQ_eq_inf_of_diag f hγ₀ hγ₁ hp μ_loc μ_xa hdiag x')

/-- Corollary of `mfcgActionValue_greedyOptimalQ_eq_mfcgOptimalQ_of_diag` deriving diagonal
consistency automatically when `μ_loc` and `μ_xa x a` are the limiting distributions of the
controlled Markov chain under $\alpha^*$ and $\alpha^*_{x,a}$ from initial distribution $\mu_0$.
-/
theorem mfcgActionValue_greedyOptimalQ_eq_mfcgOptimalQ_of_tendsto
    {X A : Type*} [Fintype X] [Fintype A] [Nonempty A]
    {p : X → A → (X → ℝ) → X → ℝ} (f : X → A → (X → ℝ) → (X → ℝ) → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : X → ℝ}
    (hp : ∀ x a, p x a μ ∈ discreteSimplex X)
    {μ₀ : X → ℝ} (μ_loc : X → ℝ) (μ_xa : X → A → X → ℝ)
    (hμ_loc : Tendsto
      (mfcgPushforwardIter (mfcgPolicyMatrix p μ (greedyPolicyOfQ (mfcgOptimalQ p f γ μ μ_xa)))
        μ₀) atTop (𝓝 μ_loc))
    (hμ_xa : ∀ x a, Tendsto
      (mfcgPushforwardIter
        (mfcgPolicyMatrix p μ
          (modifyPolicy (greedyPolicyOfQ (mfcgOptimalQ p f γ μ μ_xa)) x a))
        μ₀) atTop (𝓝 (μ_xa x a)))
    (x : X) (a : A) :
    mfcgActionValue p f γ μ μ_loc μ_xa (greedyPolicyOfQ (mfcgOptimalQ p f γ μ μ_xa)) x a =
      mfcgOptimalQ p f γ μ μ_xa (x, a) := by
  have hdiag : ∀ x', μ_xa x' (greedyPolicyOfQ (mfcgOptimalQ p f γ μ μ_xa) x') = μ_loc := by
    intro x'
    have hx' := hμ_xa x' (greedyPolicyOfQ (mfcgOptimalQ p f γ μ μ_xa) x')
    rw [modifyPolicy_id] at hx'
    exact tendsto_nhds_unique hx' hμ_loc
  exact mfcgActionValue_greedyOptimalQ_eq_mfcgOptimalQ_of_diag
    f hγ₀ hγ₁ hp μ_loc μ_xa hdiag x a

/-- Non-degenerate witness verifying `mfcgActionValue_greedyOptimalQ_eq_mfcgOptimalQ_of_tendsto`
for a genuinely `(x, a)`-varying limiting local distribution family `μ_xa` on `Fin 2 × Fin 2`
(where deviating from the greedy policy at state `0` vs `1` changes the stationary law). -/
theorem witness_mkvBellman_nonconst (x a : Fin 2) :
    let μ_xa : Fin 2 → Fin 2 → Fin 2 → ℝ := fun x₀ a₀ z ↦
      if a₀ = 0 then witnessStationaryDist z
      else if x₀ = 0 then (if z = 0 then 1 / 4 else 3 / 4)
      else (if z = 0 then 3 / 4 else 1 / 4)
    μ_xa 0 1 ≠ witnessStationaryDist ∧
      mfcgActionValue witnessKernel witnessCost (1 / 2) witnessStationaryDist
        witnessStationaryDist μ_xa
        (greedyPolicyOfQ (mfcgOptimalQ witnessKernel witnessCost (1 / 2) witnessStationaryDist
          μ_xa)) x a =
        mfcgOptimalQ witnessKernel witnessCost (1 / 2) witnessStationaryDist μ_xa (x, a) := by
  intro μ_xa
  let Q0 : Fin 2 × Fin 2 → ℝ := fun xa ↦
    if xa.2 = 0 then (if xa.1 = 0 then 5 / 3 else 7 / 3)
    else (if xa.1 = 0 then 49 / 12 else 47 / 12)
  have hQ0_inf : ∀ x' : Fin 2,
      Finset.univ.inf' Finset.univ_nonempty (fun a' : Fin 2 ↦ Q0 (x', a')) = Q0 (x', 0) := by
    intro x'
    rw [← apply_greedyPolicyOfQ Q0 x']
    have hgr : greedyPolicyOfQ Q0 x' = 0 := by
      refine greedyPolicyOfQ_eq_of_lt fun a' ha' ↦ ?_
      fin_cases x' <;> fin_cases a' <;> first | exact absurd rfl ha' | norm_num [Q0]
    rw [hgr]
  have hQ0_fp : mfcgMKVBellmanOp witnessKernel witnessCost (1 / 2)
      witnessStationaryDist μ_xa Q0 = Q0 := by
    ext ⟨x', a'⟩
    simp only [mfcgMKVBellmanOp_apply, Fin.sum_univ_two, hQ0_inf]
    fin_cases x' <;> fin_cases a' <;>
      norm_num [witnessKernel_def, witnessCost_def, witnessStationaryDist_def, μ_xa, Q0]
  have hQ_eq : Q0 = mfcgOptimalQ witnessKernel witnessCost (1 / 2) witnessStationaryDist μ_xa :=
    eq_mfcgOptimalQ_of_fixedPt witnessCost (by norm_num) (by norm_num)
      (fun x' a' ↦ witnessKernel_mem_discreteSimplex x' a' witnessStationaryDist) μ_xa hQ0_fp
  have hα : greedyPolicyOfQ (mfcgOptimalQ witnessKernel witnessCost (1 / 2)
      witnessStationaryDist μ_xa) = fun _ ↦ 0 := by
    refine funext fun x' ↦ ?_
    rw [← hQ_eq]
    refine greedyPolicyOfQ_eq_of_lt fun a' ha' ↦ ?_
    fin_cases x' <;> fin_cases a' <;> first | exact absurd rfl ha' | norm_num [Q0]
  have hstat0 : IsMFCGStationaryDist (mfcgPolicyMatrix witnessKernel witnessStationaryDist
      (fun _ ↦ 0)) witnessStationaryDist := by
    refine ⟨witnessStationaryDist_mem_discreteSimplex, ?_⟩
    ext z; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, mfcgPolicyMatrix_apply]
    fin_cases z <;> norm_num [witnessKernel_def, witnessStationaryDist_def]
  have hconst0 : mfcgPushforwardIter (mfcgPolicyMatrix witnessKernel witnessStationaryDist
      (fun _ ↦ 0)) witnessStationaryDist = fun _ ↦ witnessStationaryDist :=
    funext fun t ↦ mfcgPushforwardIter_eq_self_of_stationary hstat0 t
  have hμ_loc : Tendsto
      (mfcgPushforwardIter (mfcgPolicyMatrix witnessKernel witnessStationaryDist
        (greedyPolicyOfQ (mfcgOptimalQ witnessKernel witnessCost (1 / 2)
          witnessStationaryDist μ_xa))) witnessStationaryDist)
      atTop (𝓝 witnessStationaryDist) := by
    rw [hα, hconst0]
    exact tendsto_const_nhds
  have hμ_xa : ∀ x₀ a₀, Tendsto
      (mfcgPushforwardIter (mfcgPolicyMatrix witnessKernel witnessStationaryDist
        (modifyPolicy (greedyPolicyOfQ (mfcgOptimalQ witnessKernel witnessCost (1 / 2)
          witnessStationaryDist μ_xa)) x₀ a₀)) witnessStationaryDist)
      atTop (𝓝 (μ_xa x₀ a₀)) := by
    intro x₀ a₀
    rw [hα]
    by_cases ha0 : a₀ = 0
    · subst ha0
      have hmod : modifyPolicy (fun _ : Fin 2 ↦ (0 : Fin 2)) x₀ 0 = fun _ ↦ 0 := by
        refine funext fun z ↦ ?_
        by_cases hz : z = x₀ <;> simp [hz]
      have hμ0 : μ_xa x₀ 0 = witnessStationaryDist := rfl
      rw [hmod, hμ0, hconst0]
      exact tendsto_const_nhds
    · have ha1 : a₀ = 1 := by fin_cases a₀ <;> first | contradiction | rfl
      subst ha1
      have hpush_any : ∀ ν ∈ discreteSimplex (Fin 2),
          mfcgPushforward (mfcgPolicyMatrix witnessKernel witnessStationaryDist
            (modifyPolicy (fun _ : Fin 2 ↦ (0 : Fin 2)) x₀ 1)) ν = μ_xa x₀ 1 := by
        intro ν hν
        have hsum : ν 0 + ν 1 = 1 := by
          have h := (mem_discreteSimplex_iff.mp hν).2
          exact (Fin.sum_univ_two (f := ν)).symm.trans h
        ext z
        simp only [mfcgPushforward_apply, mfcgPolicyMatrix_apply, Fin.sum_univ_two]
        fin_cases x₀ <;> fin_cases z <;> simp [witnessKernel_def, μ_xa] <;> linarith
      have hst : IsStochasticMatrix (mfcgPolicyMatrix witnessKernel witnessStationaryDist
          (modifyPolicy (fun _ : Fin 2 ↦ (0 : Fin 2)) x₀ 1)) :=
        isStochasticMatrix_mfcgPolicyMatrix
          (fun x' a' ↦ witnessKernel_mem_discreteSimplex x' a' witnessStationaryDist) _
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun t ht ↦ ?_
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht) with ⟨k, rfl⟩
      rw [mfcgPushforwardIter_succ]
      exact hpush_any _ (mem_discreteSimplex_mfcgPushforwardIter hst
        witnessStationaryDist_mem_discreteSimplex k)
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    norm_num [μ_xa, witnessStationaryDist_def] at h0
  · exact mfcgActionValue_greedyOptimalQ_eq_mfcgOptimalQ_of_tendsto witnessCost (by norm_num)
      (by norm_num) (fun x' a' ↦ witnessKernel_mem_discreteSimplex x' a' witnessStationaryDist)
      witnessStationaryDist μ_xa hμ_loc hμ_xa x a

/-! ### Finite-Horizon Extended Dynamic Programming Verification -/

section ExtendedBellmanVerification

/-- If the initial distribution `μ₀` and every controlled transition row `p x a (ν t.castSucc)` lie
in `discreteSimplex X`, then every forward state distribution `mfcgExtendedStateFlow p μ₀ ν α s`
lies in `discreteSimplex X`. -/
theorem mem_discreteSimplex_mfcgExtendedStateFlow {X A : Type*} [Fintype X] {T : ℕ}
    {p : X → A → (X × A → ℝ) → X → ℝ} {μ₀ : X → ℝ} {ν : Fin (T + 1) → X × A → ℝ}
    (hμ₀ : μ₀ ∈ discreteSimplex X)
    (hp : ∀ (t : Fin T) (x : X) (a : A), p x a (ν t.castSucc) ∈ discreteSimplex X)
    (α : Fin T → X → A) (s : Fin (T + 1)) :
    mfcgExtendedStateFlow p μ₀ ν α s ∈ discreteSimplex X := by
  induction s using Fin.induction with
  | zero => simpa only [mfcgExtendedStateFlow_zero] using hμ₀
  | succ t ih =>
    rw [mem_discreteSimplex_iff] at ih ⊢
    refine ⟨fun x' ↦ ?_, ?_⟩
    · rw [mfcgExtendedStateFlow_succ]
      exact Finset.sum_nonneg fun x _ ↦
        mul_nonneg (ih.1 x) ((mem_discreteSimplex_iff.mp (hp t x (α t x))).1 x')
    · simp only [mfcgExtendedStateFlow_succ]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, fun x ↦ (mem_discreteSimplex_iff.mp (hp t x (α t x))).2, mul_one]
      exact ih.2

section SuffixAndCost

variable {X A : Type*} [Fintype X] [Fintype A] {T : ℕ} (p : X → A → (X × A → ℝ) → X → ℝ)
  (f : X → A → (X × A → ℝ) → (X × A → ℝ) → ℝ) (g : X → (X → ℝ) → (X → ℝ) → ℝ)

/-- Backward-defined stage-`t` suffix expected cost starting from state `x` under policy `α`,
global flow `ν`, and local flow `ν_loc`. -/
def mfcgExtendedSuffixCost (ν ν_loc : Fin (T + 1) → X × A → ℝ) (α : Fin T → X → A) :
    Fin (T + 1) → X → ℝ :=
  Fin.reverseInduction (motive := fun _ ↦ X → ℝ)
    (fun x ↦ g x (firstMarginal (ν (Fin.last T))) (firstMarginal (ν_loc (Fin.last T))))
    (fun t suffix x ↦ f x (α t x) (ν t.castSucc) (ν_loc t.castSucc) +
      ∑ x' : X, p x (α t x) (ν t.castSucc) x' * suffix x')

/-- Definitional formula for `mfcgExtendedSuffixCost`. -/
lemma mfcgExtendedSuffixCost_def (ν ν_loc : Fin (T + 1) → X × A → ℝ) (α : Fin T → X → A) :
    mfcgExtendedSuffixCost p f g ν ν_loc α =
      Fin.reverseInduction (motive := fun _ ↦ X → ℝ)
        (fun x ↦ g x (firstMarginal (ν (Fin.last T))) (firstMarginal (ν_loc (Fin.last T))))
        (fun t suffix x ↦ f x (α t x) (ν t.castSucc) (ν_loc t.castSucc) +
          ∑ x' : X, p x (α t x) (ν t.castSucc) x' * suffix x') := by rfl

/-- Terminal slice `t = Fin.last T` of `mfcgExtendedSuffixCost`. -/
@[simp, grind =]
lemma mfcgExtendedSuffixCost_last (ν ν_loc : Fin (T + 1) → X × A → ℝ) (α : Fin T → X → A)
    (x : X) :
    mfcgExtendedSuffixCost p f g ν ν_loc α (Fin.last T) x =
      g x (firstMarginal (ν (Fin.last T))) (firstMarginal (ν_loc (Fin.last T))) :=
  congrFun (Fin.reverseInduction_last (motive := fun _ ↦ X → ℝ)) x

/-- Backward recurrence step of `mfcgExtendedSuffixCost` at stage `t.castSucc`. -/
lemma mfcgExtendedSuffixCost_castSucc (ν ν_loc : Fin (T + 1) → X × A → ℝ) (α : Fin T → X → A)
    (t : Fin T) (x : X) :
    mfcgExtendedSuffixCost p f g ν ν_loc α t.castSucc x =
      f x (α t x) (ν t.castSucc) (ν_loc t.castSucc) +
        ∑ x' : X, p x (α t x) (ν t.castSucc) x' *
          mfcgExtendedSuffixCost p f g ν ν_loc α t.succ x' := by
  simp only [mfcgExtendedSuffixCost_def, Fin.reverseInduction_castSucc]

/-- Finite-horizon stage-`t` action-value function obtained by taking action `a` at state `x` with
modified local distribution `ν_mod t x a` and following policy `α` from stage `t.succ` onward. -/
def mfcgExtendedActionValue (ν ν_loc : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (α : Fin T → X → A) (t : Fin T) (x : X) (a : A) : ℝ :=
  f x a (ν t.castSucc) (ν_mod t x a) +
    ∑ x' : X, p x a (ν t.castSucc) x' * mfcgExtendedSuffixCost p f g ν ν_loc α t.succ x'

/-- Definitional formula for `mfcgExtendedActionValue`. -/
lemma mfcgExtendedActionValue_def (ν ν_loc : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (α : Fin T → X → A) :
    mfcgExtendedActionValue p f g ν ν_loc ν_mod α = fun t x a ↦
      f x a (ν t.castSucc) (ν_mod t x a) +
        ∑ x' : X, p x a (ν t.castSucc) x' *
          mfcgExtendedSuffixCost p f g ν ν_loc α t.succ x' := by rfl

/-- Pointwise evaluation of `mfcgExtendedActionValue`. -/
@[simp, grind =]
lemma mfcgExtendedActionValue_apply (ν ν_loc : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (α : Fin T → X → A) (t : Fin T) (x : X) (a : A) :
    mfcgExtendedActionValue p f g ν ν_loc ν_mod α t x a =
      f x a (ν t.castSucc) (ν_mod t x a) +
        ∑ x' : X, p x a (ν t.castSucc) x' *
          mfcgExtendedSuffixCost p f g ν ν_loc α t.succ x' := by rfl

/-- Telescoping identification connecting the forward state-flow objective `mfcgExtendedCost` with
the initial slice of the backward suffix cost `mfcgExtendedSuffixCost`. -/
theorem mfcgExtendedCost_eq_sum_suffixCost (μ₀ : X → ℝ) (ν ν_loc : Fin (T + 1) → X × A → ℝ)
    (α : Fin T → X → A) :
    mfcgExtendedCost p f g μ₀ ν ν_loc α =
      ∑ x : X, μ₀ x * mfcgExtendedSuffixCost p f g ν ν_loc α 0 x := by
  let m := mfcgExtendedStateFlow p μ₀ ν α
  let V := mfcgExtendedSuffixCost p f g ν ν_loc α
  let φ : Fin (T + 1) → ℝ := fun s ↦ ∑ x : X, m s x * V s x
  let c : Fin T → ℝ :=
    fun t ↦ ∑ x : X, m t.castSucc x * f x (α t x) (ν t.castSucc) (ν_loc t.castSucc)
  have hstep : ∀ t : Fin T, c t + φ t.succ = φ t.castSucc := fun t ↦ by
    have hV : φ t.castSucc = c t +
        ∑ x : X, ∑ x' : X, m t.castSucc x * (p x (α t x) (ν t.castSucc) x' * V t.succ x') := by
      simp only [φ, c, V, mfcgExtendedSuffixCost_castSucc, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
    have hm : φ t.succ =
        ∑ x : X, ∑ x' : X, m t.castSucc x * (p x (α t x) (ν t.castSucc) x' * V t.succ x') := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
      simp only [m, mfcgExtendedStateFlow_succ, Finset.sum_mul, mul_assoc]
    linarith
  have hsum_step : (∑ t : Fin T, c t) + ∑ t : Fin T, φ t.succ = ∑ t : Fin T, φ t.castSucc := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ hstep t
  have hlast : φ (Fin.last T) = ∑ x : X, m (Fin.last T) x *
      g x (firstMarginal (ν (Fin.last T))) (firstMarginal (ν_loc (Fin.last T))) := by
    simp [φ, V, mfcgExtendedSuffixCost_last]
  have hzero : φ 0 = ∑ x : X, μ₀ x * V 0 x := by simp [φ, m, mfcgExtendedStateFlow_zero]
  rw [mfcgExtendedCost_def, ← hlast, ← hzero]
  change (∑ t : Fin T, c t) + φ (Fin.last T) = φ 0
  linarith [Fin.sum_univ_succ φ, Fin.sum_univ_castSucc φ]

end SuffixAndCost

section GreedyAndOptimality

variable {X A : Type*} [Fintype X] [Fintype A] [Nonempty A] {T : ℕ}
  (p : X → A → (X × A → ℝ) → X → ℝ) (f : X → A → (X × A → ℝ) → (X × A → ℝ) → ℝ)
  (g : X → (X → ℝ) → (X → ℝ) → ℝ)

/-- Under diagonal consistency `hdiag` along `mfcgExtendedGreedyPolicy` and terminal matching `hT`,
the backward suffix cost under the greedy policy equals `mfcgExtendedVStar` at every stage `t` and
state `x`. -/
theorem mfcgExtendedSuffixCost_greedy_eq_VStar_of_diag (ν ν_loc : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (ν_loc_T : X × A → ℝ)
    (hdiag : ∀ t x,
      ν_mod t x (mfcgExtendedGreedyPolicy p f g ν ν_mod ν_loc_T t x) = ν_loc t.castSucc)
    (hT : ν_loc_T = ν_loc (Fin.last T)) (t : Fin (T + 1)) (x : X) :
    mfcgExtendedSuffixCost p f g ν ν_loc (mfcgExtendedGreedyPolicy p f g ν ν_mod ν_loc_T) t x =
      mfcgExtendedVStar p f g ν ν_mod ν_loc_T t x := by
  induction t using Fin.reverseInduction generalizing x with
  | last => rw [mfcgExtendedSuffixCost_last, mfcgExtendedVStar_last, hT]
  | cast t ih =>
    let αstar := mfcgExtendedGreedyPolicy p f g ν ν_mod ν_loc_T
    rw [mfcgExtendedSuffixCost_castSucc, ← hdiag t x]
    have hsum : ∑ x' : X, p x (αstar t x) (ν t.castSucc) x' *
          mfcgExtendedSuffixCost p f g ν ν_loc αstar t.succ x' =
        ∑ x' : X, p x (αstar t x) (ν t.castSucc) x' *
          mfcgExtendedVStar p f g ν ν_mod ν_loc_T t.succ x' :=
      Finset.sum_congr rfl fun x' _ ↦ congrArg _ (ih x')
    rw [hsum, ← mfcgExtendedQStar_castSucc p f g ν ν_mod ν_loc_T t x (αstar t x)]
    exact mfcgExtendedQStar_greedy_eq_VStar p f g ν ν_mod ν_loc_T t x

/-- Under diagonal consistency `hdiag` and terminal matching `hT`, the total finite-horizon cost
of `mfcgExtendedGreedyPolicy` equals the `μ₀`-weighted initial optimal value sum. -/
theorem mfcgExtendedCost_greedy_eq_sum_VStar_of_diag (μ₀ : X → ℝ)
    (ν ν_loc : Fin (T + 1) → X × A → ℝ) (ν_mod : Fin T → X → A → X × A → ℝ)
    (ν_loc_T : X × A → ℝ)
    (hdiag : ∀ t x,
      ν_mod t x (mfcgExtendedGreedyPolicy p f g ν ν_mod ν_loc_T t x) = ν_loc t.castSucc)
    (hT : ν_loc_T = ν_loc (Fin.last T)) :
    mfcgExtendedCost p f g μ₀ ν ν_loc (mfcgExtendedGreedyPolicy p f g ν ν_mod ν_loc_T) =
      ∑ x : X, μ₀ x * mfcgExtendedVStar p f g ν ν_mod ν_loc_T 0 x := by
  rw [mfcgExtendedCost_eq_sum_suffixCost]
  exact Finset.sum_congr rfl fun x _ ↦ congrArg (μ₀ x * ·)
    (mfcgExtendedSuffixCost_greedy_eq_VStar_of_diag p f g ν ν_loc ν_mod ν_loc_T hdiag hT 0 x)

/-- Under diagonal consistency `hdiag` and terminal matching `hT`, `mfcgExtendedActionValue` of
`mfcgExtendedGreedyPolicy` equals `mfcgExtendedQStar` for every `(t, x, a)` and general `ν_mod`. -/
theorem mfcgExtendedActionValue_greedy_eq_QStar_of_diag (ν ν_loc : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (ν_loc_T : X × A → ℝ)
    (hdiag : ∀ t x,
      ν_mod t x (mfcgExtendedGreedyPolicy p f g ν ν_mod ν_loc_T t x) = ν_loc t.castSucc)
    (hT : ν_loc_T = ν_loc (Fin.last T)) (t : Fin T) (x : X) (a : A) :
    mfcgExtendedActionValue p f g ν ν_loc ν_mod
        (mfcgExtendedGreedyPolicy p f g ν ν_mod ν_loc_T) t x a =
      mfcgExtendedQStar p f g ν ν_mod ν_loc_T t.castSucc x a := by
  rw [mfcgExtendedActionValue_apply, mfcgExtendedQStar_castSucc]
  refine congrArg (_ + ·)
    (Finset.sum_congr rfl fun x' _ ↦ congrArg (p x a (ν t.castSucc) x' * ·) ?_)
  exact mfcgExtendedSuffixCost_greedy_eq_VStar_of_diag
    p f g ν ν_loc ν_mod ν_loc_T hdiag hT t.succ x'

/-- Global backward dynamic programming lower bound for fixed local flow `ν_loc`: for every
policy `α`, stage `t`, and state `x`, `mfcgExtendedVStar ≤ mfcgExtendedSuffixCost`. -/
theorem mfcgExtendedVStar_le_suffixCost (ν ν_loc : Fin (T + 1) → X × A → ℝ)
    (hp_nonneg : ∀ (t : Fin T) (x : X) (a : A) (x' : X), 0 ≤ p x a (ν t.castSucc) x')
    (α : Fin T → X → A) (t : Fin (T + 1)) (x : X) :
    mfcgExtendedVStar p f g ν (fun t _ _ ↦ ν_loc t.castSucc) (ν_loc (Fin.last T)) t x ≤
      mfcgExtendedSuffixCost p f g ν ν_loc α t x := by
  induction t using Fin.reverseInduction generalizing x with
  | last => rw [mfcgExtendedVStar_last, mfcgExtendedSuffixCost_last]
  | cast t ih =>
    rw [mfcgExtendedVStar_castSucc, mfcgExtendedSuffixCost_castSucc]
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ (α t x))) ?_
    exact add_le_add le_rfl (Finset.sum_le_sum fun x' _ ↦
      mul_le_mul_of_nonneg_left (ih x') (hp_nonneg t x (α t x) x'))

/-- Global action-value lower bound for fixed local flow `ν_loc`: for every policy `α`, stage `t`,
state `x`, and action `a`, `mfcgExtendedQStar ≤ mfcgExtendedActionValue`. -/
theorem mfcgExtendedQStar_le_actionValue (ν ν_loc : Fin (T + 1) → X × A → ℝ)
    (hp_nonneg : ∀ (t : Fin T) (x : X) (a : A) (x' : X), 0 ≤ p x a (ν t.castSucc) x')
    (α : Fin T → X → A) (t : Fin T) (x : X) (a : A) :
    mfcgExtendedQStar p f g ν (fun t _ _ ↦ ν_loc t.castSucc) (ν_loc (Fin.last T))
        t.castSucc x a ≤
      mfcgExtendedActionValue p f g ν ν_loc (fun t _ _ ↦ ν_loc t.castSucc) α t x a := by
  rw [mfcgExtendedQStar_castSucc, mfcgExtendedActionValue_apply]
  exact add_le_add le_rfl (Finset.sum_le_sum fun x' _ ↦
    mul_le_mul_of_nonneg_left
      (mfcgExtendedVStar_le_suffixCost p f g ν ν_loc hp_nonneg α t.succ x') (hp_nonneg t x a x'))

/-- Global cost lower bound for fixed local flow `ν_loc`: the `μ₀`-weighted initial optimal value
is a lower bound for `mfcgExtendedCost p f g μ₀ ν ν_loc α` over every policy `α`. -/
theorem sum_mfcgExtendedVStar_le_cost (μ₀ : X → ℝ) (ν ν_loc : Fin (T + 1) → X × A → ℝ)
    (hμ₀_nonneg : ∀ x, 0 ≤ μ₀ x)
    (hp_nonneg : ∀ (t : Fin T) (x : X) (a : A) (x' : X), 0 ≤ p x a (ν t.castSucc) x')
    (α : Fin T → X → A) :
    ∑ x : X, μ₀ x *
        mfcgExtendedVStar p f g ν (fun t _ _ ↦ ν_loc t.castSucc) (ν_loc (Fin.last T)) 0 x ≤
      mfcgExtendedCost p f g μ₀ ν ν_loc α := by
  rw [mfcgExtendedCost_eq_sum_suffixCost]
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
    (mfcgExtendedVStar_le_suffixCost p f g ν ν_loc hp_nonneg α 0 x) (hμ₀_nonneg x)

/-- For fixed local flow `ν_loc`, `mfcgExtendedGreedyPolicy` attains the exact global minimum of
`mfcgExtendedCost p f g μ₀ ν ν_loc α` over all policies `α : Fin T → X → A`. -/
theorem isLeast_mfcgExtendedCost_greedy (μ₀ : X → ℝ) (ν ν_loc : Fin (T + 1) → X × A → ℝ)
    (hμ₀_nonneg : ∀ x, 0 ≤ μ₀ x)
    (hp_nonneg : ∀ (t : Fin T) (x : X) (a : A) (x' : X), 0 ≤ p x a (ν t.castSucc) x') :
    IsLeast (Set.range fun α : Fin T → X → A ↦ mfcgExtendedCost p f g μ₀ ν ν_loc α)
      (mfcgExtendedCost p f g μ₀ ν ν_loc (mfcgExtendedGreedyPolicy p f g ν
        (fun t _ _ ↦ ν_loc t.castSucc) (ν_loc (Fin.last T)))) := by
  let αstar :=
    mfcgExtendedGreedyPolicy p f g ν (fun t _ _ ↦ ν_loc t.castSucc) (ν_loc (Fin.last T))
  refine ⟨⟨αstar, rfl⟩, ?_⟩
  rintro _ ⟨α, rfl⟩
  rw [mfcgExtendedCost_greedy_eq_sum_VStar_of_diag p f g μ₀ ν ν_loc
    (fun t _ _ ↦ ν_loc t.castSucc) (ν_loc (Fin.last T)) (fun _ _ ↦ rfl) rfl]
  exact sum_mfcgExtendedVStar_le_cost p f g μ₀ ν ν_loc hμ₀_nonneg hp_nonneg α

private lemma mfcgExtendedGreedyPolicy_eq_of_lt (ν : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (ν_loc_T : X × A → ℝ) {t : Fin T} {x : X} {astar : A}
    (hlt : ∀ a : A, a ≠ astar →
      mfcgExtendedQStar p f g ν ν_mod ν_loc_T t.castSucc x astar <
        mfcgExtendedQStar p f g ν ν_mod ν_loc_T t.castSucc x a) :
    mfcgExtendedGreedyPolicy p f g ν ν_mod ν_loc_T t x = astar := by
  by_contra hne
  have hle : mfcgExtendedQStar p f g ν ν_mod ν_loc_T t.castSucc x
      (mfcgExtendedGreedyPolicy p f g ν ν_mod ν_loc_T t x) ≤
      mfcgExtendedQStar p f g ν ν_mod ν_loc_T t.castSucc x astar := by
    rw [mfcgExtendedQStar_greedy_eq_VStar, mfcgExtendedVStar_eq_inf_QStar]
    exact Finset.inf'_le _ (Finset.mem_univ astar)
  exact (hlt _ hne).not_ge hle

end GreedyAndOptimality

/-- Non-degenerate `T = 2`, `Fin 2 × Fin 2` witness verifying both the general non-constant
`ν_mod` diagonal-consistency theorems (`ν_mod 0 0 1 ≠ ν_loc 0`, exact cost/`V*`/`Q*` equality)
and the fixed-flow global optimality (`mfcgExtendedCost ... αstar_fixed ≤ mfcgExtendedCost ... α`
for all `α`, with strict suboptimality for the non-greedy policy `fun _ _ ↦ 1`). -/
theorem witness_extendedDP_nonconst :
    let p : Fin 2 → Fin 2 → (Fin 2 × Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun x a ν x' ↦ witnessKernel x a (firstMarginal ν) x'
    let f : Fin 2 → Fin 2 → (Fin 2 × Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → ℝ :=
      fun x a ν ν_loc ↦ witnessCost x a (firstMarginal ν) (firstMarginal ν_loc) + ν_loc (1, 1)
    let g : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ :=
      fun x μ μ_loc ↦ (x : ℝ) + (μ 1) ^ 2 + μ_loc 1
    let μ₀ : Fin 2 → ℝ := witnessStationaryDist
    let ν : Fin 3 → Fin 2 × Fin 2 → ℝ := fun t xa ↦
      if t = 0 then (if xa.2 = 0 then 1 / 2 else 0) else 1 / 4
    let ν_loc : Fin 3 → Fin 2 × Fin 2 → ℝ := fun t xa ↦
      if t = 2 then (if xa.2 = 0 then (if xa.1 = 0 then 3 / 4 else 1 / 4) else 0)
      else if xa.2 = 0 then 1 / 2 else 0
    let ν_mod : Fin 2 → Fin 2 → Fin 2 → Fin 2 × Fin 2 → ℝ := fun t x a xa ↦
      if a = 0 then ν_loc t.castSucc xa
      else if xa = (0, 1) then (if t = 0 then (if x = 0 then 1 / 4 else 3 / 4) else
        if x = 0 then 1 / 8 else 7 / 8)
      else if xa = (1, 1) then (if t = 0 then (if x = 0 then 3 / 4 else 1 / 4) else
        if x = 0 then 7 / 8 else 1 / 8)
      else 0
    let αstar := mfcgExtendedGreedyPolicy p f g ν ν_mod (ν_loc (Fin.last 2))
    let ν_mod_fixed : Fin 2 → Fin 2 → Fin 2 → Fin 2 × Fin 2 → ℝ := fun t _ _ ↦ ν_loc t.castSucc
    let αstar_fixed := mfcgExtendedGreedyPolicy p f g ν ν_mod_fixed (ν_loc (Fin.last 2))
    μ₀ ∈ discreteSimplex (Fin 2) ∧
      (∀ t : Fin 3, ν t ∈ discreteSimplex (Fin 2 × Fin 2) ∧
        ν_loc t ∈ discreteSimplex (Fin 2 × Fin 2)) ∧
      (∀ t x a, ν_mod t x a ∈ discreteSimplex (Fin 2 × Fin 2)) ∧
      ν_mod 0 0 1 ≠ ν_loc 0 ∧
      mfcgExtendedCost p f g μ₀ ν ν_loc αstar =
        ∑ x : Fin 2, μ₀ x * mfcgExtendedVStar p f g ν ν_mod (ν_loc (Fin.last 2)) 0 x ∧
      (∀ (t : Fin 3) (x : Fin 2), mfcgExtendedSuffixCost p f g ν ν_loc αstar t x =
        mfcgExtendedVStar p f g ν ν_mod (ν_loc (Fin.last 2)) t x) ∧
      (∀ (t : Fin 2) (x a : Fin 2), mfcgExtendedActionValue p f g ν ν_loc ν_mod αstar t x a =
        mfcgExtendedQStar p f g ν ν_mod (ν_loc (Fin.last 2)) t.castSucc x a) ∧
      (∀ α : Fin 2 → Fin 2 → Fin 2, mfcgExtendedCost p f g μ₀ ν ν_loc αstar_fixed ≤
        mfcgExtendedCost p f g μ₀ ν ν_loc α) ∧
      mfcgExtendedCost p f g μ₀ ν ν_loc αstar_fixed <
        mfcgExtendedCost p f g μ₀ ν ν_loc (fun _ _ ↦ 1) := by
  intro p f g μ₀ ν ν_loc ν_mod αstar ν_mod_fixed αstar_fixed
  have hμ₀_mem : μ₀ ∈ discreteSimplex (Fin 2) := witnessStationaryDist_mem_discreteSimplex
  have hν_mem : ∀ t : Fin 3,
      ν t ∈ discreteSimplex (Fin 2 × Fin 2) ∧ ν_loc t ∈ discreteSimplex (Fin 2 × Fin 2) :=
        fun t ↦ by
    refine ⟨?_, ?_⟩ <;> rw [mem_discreteSimplex_iff, Fintype.sum_prod_type] <;> refine ⟨?_, ?_⟩
    · intro ⟨x, a⟩; fin_cases t <;> fin_cases x <;> fin_cases a <;> norm_num [ν]
    · simp only [Fin.sum_univ_two]; fin_cases t <;> norm_num [ν]
    · intro ⟨x, a⟩; fin_cases t <;> fin_cases x <;> fin_cases a <;> norm_num [ν_loc]
    · simp only [Fin.sum_univ_two]; fin_cases t <;> norm_num [ν_loc]
  have hν_mod_mem : ∀ t x a, ν_mod t x a ∈ discreteSimplex (Fin 2 × Fin 2) := by
    intro t x a; rw [mem_discreteSimplex_iff, Fintype.sum_prod_type]
    refine ⟨fun ⟨x', a'⟩ ↦ ?_, ?_⟩
    · fin_cases t <;> fin_cases x <;> fin_cases a <;> fin_cases x' <;> fin_cases a' <;>
        norm_num [ν_mod, ν_loc]
    · simp only [Fin.sum_univ_two]; fin_cases t <;> fin_cases x <;> fin_cases a <;>
        norm_num [ν_mod, ν_loc]
  have hne : ν_mod 0 0 1 ≠ ν_loc 0 := by
    intro h; have h11 := congr_fun h (1, 1); norm_num [ν_mod, ν_loc] at h11
  have hgreedy_zero : ∀ (ν_m : Fin 2 → Fin 2 → Fin 2 → Fin 2 × Fin 2 → ℝ),
      (∀ t x, ν_m t x 0 = ν_loc t.castSucc) →
      (∀ t x, f x 1 (ν t.castSucc) (ν_m t x 1) > f x 0 (ν t.castSucc) (ν_loc t.castSucc) + 1) →
      mfcgExtendedGreedyPolicy p f g ν ν_m (ν_loc (Fin.last 2)) = fun _ _ ↦ 0 := by
    intro ν_m hdiag0 hgap
    have hstep : ∀ (t : Fin 2) (c : ℝ),
        (∀ x' : Fin 2, mfcgExtendedVStar p f g ν ν_m (ν_loc (Fin.last 2)) t.succ x' =
          (x' : ℝ) + c) →
        ∀ x : Fin 2, mfcgExtendedGreedyPolicy p f g ν ν_m (ν_loc (Fin.last 2)) t x = 0 := by
      intro t c hVsucc x
      refine mfcgExtendedGreedyPolicy_eq_of_lt p f g ν ν_m (ν_loc (Fin.last 2)) fun a ha ↦ ?_
      have ha1 : a = 1 := by fin_cases a <;> first | contradiction | rfl
      subst ha1
      rw [mfcgExtendedQStar_castSucc, mfcgExtendedQStar_castSucc, hdiag0 t x]
      simp only [Fin.sum_univ_two, hVsucc]
      have hdiff : p x 0 (ν t.castSucc) 0 * ((0 : Fin 2) + c) +
          p x 0 (ν t.castSucc) 1 * ((1 : Fin 2) + c) ≤ p x 1 (ν t.castSucc) 0 * ((0 : Fin 2) + c) +
          p x 1 (ν t.castSucc) 1 * ((1 : Fin 2) + c) + 1 := by
        fin_cases x <;> norm_num [p, witnessKernel_def] <;> linarith
      linarith [hgap t x]
    have hV2 : ∀ x' : Fin 2, mfcgExtendedVStar p f g ν ν_m (ν_loc (Fin.last 2)) (Fin.last 2) x' =
        (x' : ℝ) + 1 / 2 := fun x' ↦ by
      rw [mfcgExtendedVStar_last]; simp only [g, firstMarginal_apply, Fin.sum_univ_two]
      fin_cases x' <;> norm_num [ν, ν_loc]
    have h1 := hstep 1 (1 / 2) hV2
    have hV1 : ∀ x' : Fin 2,
        mfcgExtendedVStar p f g ν ν_m (ν_loc (Fin.last 2)) (1 : Fin 2).castSucc x' =
          (x' : ℝ) + 3 / 2 := fun x' ↦ by
      rw [← mfcgExtendedQStar_greedy_eq_VStar, h1 x', mfcgExtendedQStar_castSucc, hdiag0 1 x',
        Fin.sum_univ_two, show (1 : Fin 2).succ = Fin.last 2 from rfl, hV2 0, hV2 1]
      simp only [f, witnessCost_def, firstMarginal_apply, p, witnessKernel_def, Fin.sum_univ_two]
      fin_cases x' <;> norm_num [ν, ν_loc]
    have h0 := hstep 0 (3 / 2) hV1
    ext t x; fin_cases t <;> [simpa using h0 x; simpa using h1 x]
  have hαstar : αstar = fun _ _ ↦ 0 := by
    refine hgreedy_zero ν_mod (fun t x ↦ by simp [ν_mod]) fun t x ↦ ?_
    simp only [f, witnessCost_def, firstMarginal_apply, Fin.sum_univ_two]
    fin_cases t <;> fin_cases x <;> norm_num [ν, ν_loc, ν_mod]
  have hαstar_fixed : αstar_fixed = fun _ _ ↦ 0 := by
    refine hgreedy_zero ν_mod_fixed (fun _ _ ↦ rfl) fun t x ↦ ?_
    simp only [f, witnessCost_def, firstMarginal_apply, Fin.sum_univ_two]
    fin_cases t <;> fin_cases x <;> norm_num [ν, ν_loc, ν_mod_fixed]
  have hdiag : ∀ t x, ν_mod t x (αstar t x) = ν_loc t.castSucc := fun t x ↦ by
    rw [hαstar]; simp [ν_mod]
  have hp_nonneg : ∀ (t : Fin 2) (x a x' : Fin 2), 0 ≤ p x a (ν t.castSucc) x' :=
    fun _ x a x' ↦ (witnessKernel_pos x a _ x').le
  have hflow_const : ∀ (a : Fin 2) (s : Fin 3) (x' : Fin 2),
      mfcgExtendedStateFlow p μ₀ ν (fun _ _ ↦ a) s x' = 1 / 2 := by
    intro a s; induction s using Fin.induction with
    | zero => intro x'; simp [mfcgExtendedStateFlow_zero, μ₀, witnessStationaryDist_def]
    | succ t ih =>
      intro x'; rw [mfcgExtendedStateFlow_succ, Fin.sum_univ_two, ih 0, ih 1]
      fin_cases a <;> fin_cases x' <;> norm_num [p, witnessKernel_def]
  have hcost : ∀ a : Fin 2, mfcgExtendedCost p f g μ₀ ν ν_loc (fun _ _ ↦ a) =
      if a = 0 then 3 else 7 := fun a ↦ by
    simp only [mfcgExtendedCost_def, Fin.sum_univ_two, hflow_const]
    fin_cases a <;> norm_num [f, g, witnessCost_def, firstMarginal_apply, ν, ν_loc]
  refine ⟨hμ₀_mem, hν_mem, hν_mod_mem, hne,
    mfcgExtendedCost_greedy_eq_sum_VStar_of_diag p f g μ₀ ν ν_loc ν_mod _ hdiag rfl,
    mfcgExtendedSuffixCost_greedy_eq_VStar_of_diag p f g ν ν_loc ν_mod _ hdiag rfl,
    mfcgExtendedActionValue_greedy_eq_QStar_of_diag p f g ν ν_loc ν_mod _ hdiag rfl,
    fun α ↦ (isLeast_mfcgExtendedCost_greedy p f g μ₀ ν ν_loc
      (fun x ↦ (mem_discreteSimplex_iff.mp hμ₀_mem).1 x) hp_nonneg).2 ⟨α, rfl⟩, ?_⟩
  rw [hαstar_fixed, hcost 0, hcost 1]; norm_num

end ExtendedBellmanVerification

end Papers.arxiv_2205_02330
