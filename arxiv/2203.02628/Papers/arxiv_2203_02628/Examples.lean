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
public import Papers.arxiv_2203_02628.Projection
import Mathlib.Tactic

/-!
# Counterexamples: Insufficiency of Target Network Alone and Baird's 7-State MDP

Counterexamples and complete-basis contrast for *Target Network and Truncation Overcome the
Deadly Triad in $Q$-learning* (Zaiwei Chen, John-Paul Clarke, and Siva Theja Maguluri,
`arXiv:2203.02628v2`), formalized under standard Lean axioms.

## Main declarations and source correspondence

* Section 4.3, Example 4.1 (, lines
  314–335), Lemma 4.1 (, lines 317–320 and Appendix C.3 lines 612–674),
  Section 4.4 (line 400), and Appendix D.1 (line 696): `chenExampleP`, `chenExampleR`,
  `chenExamplePhi`, `chenExamplePi`, `chenExampleMu`, `chenAlwaysA2`,
  `chenExample_projectedBellmanOp_piecewise`, `chenExample_projectedBellmanOp_indicator`,
  `chenExample_fixedPoint_projectedBellmanOp_iff`, `chenExample_not_exists_fixedPoint`,
  `chenExample_tendsto_projectedBellmanOp_atTop`, `chenExample_optimalQ_not_mem_featureSubspace`,
  and `policyQValue_chenAlwaysA2_eq_optimalQ`.
* Section 4.2 (line 289), Section 4.3 (line 312), and Appendix A (,
  , lines 429–441): `bairdP`, `bairdR`, `bairdPi`, `bairdMu`,
  `bairdRawPhi`, `bairdNormPhi`, `isBehaviorPolicyMC_baird`, `stationaryDist_baird`,
  `stateMixingTime_baird_le_one`, `linApprox_bairdRawPhi_state1_solid`,
  `hasFullColumnRank_bairdRawPhi`, `bijective_linApprox_bairdRawPhi`,
  `isNormalizedFeature_bairdNormPhi`, `approxError_bairdNormPhi_eq_zero`,
  `phiInfNorm_projectedBellmanOp_baird_le`,
  `existsUnique_fixedPoint_projectedBellmanOp_bairdNormPhi`, and
  `tendsto_projectedBellmanOp_bairdNormPhi_zero`.
-/
public section
open scoped BigOperators Matrix Topology
noncomputable section

namespace Papers.arxiv_2203_02628
open ProbabilityTheory

private theorem forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (a : Fin 2) : P a := by
  fin_cases a; · exact h0
  exact h1
private theorem isPrimitive_of_pos {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hpos : ∀ i j, 0 < M i j) : M.IsPrimitive :=
  ⟨fun i j ↦ (hpos i j).le, 1, Nat.one_pos, fun i j ↦ by simpa only [pow_one] using hpos i j⟩
private theorem maxActionQ_fin_two {S : Type*} (Q : S × Fin 2 → ℝ) (s : S) :
    maxActionQ Q s = max (Q (s, 0)) (Q (s, 1)) :=
  le_antisymm (maxActionQ_le_iff.mpr (forall_fin_two (le_max_left _ _) (le_max_right _ _)))
    (max_le (apply_le_maxActionQ Q s 0) (apply_le_maxActionQ Q s 1))

/-! ### Part 1: Two-State, Two-Action Counterexample and Projected Bellman Divergence -/

/-- Transition kernel on two states and two actions where action `0` transitions deterministically
to state `0` and action `1` transitions deterministically to state `1`. -/
def chenExampleP (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ s' ↦ if a = 0 then (if s' = 0 then 1 else 0) else (if s' = 1 then 1 else 0)
theorem chenExampleP_def (a : Fin 2) : chenExampleP a = Matrix.of fun _ s' ↦
    if a = 0 then (if s' = 0 then 1 else 0) else (if s' = 1 then 1 else 0) := by rfl
@[simp, grind =] theorem chenExampleP_apply (a s s' : Fin 2) : chenExampleP a s s' =
    if a = 0 then (if s' = 0 then 1 else 0) else (if s' = 1 then 1 else 0) := by rfl
/-- Reward function taking values `1`, `2`, `2`, `4` on `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
def chenExampleR : Fin 2 × Fin 2 → ℝ :=
  fun sa ↦ if sa.1 = 0 then (if sa.2 = 0 then 1 else 2) else (if sa.2 = 0 then 2 else 4)
theorem chenExampleR_def : chenExampleR =
    fun sa ↦ if sa.1 = 0 then (if sa.2 = 0 then 1 else 2) else (if sa.2 = 0 then 2 else 4) := by
  rfl
@[simp, grind =] theorem chenExampleR_apply (sa : Fin 2 × Fin 2) : chenExampleR sa =
    if sa.1 = 0 then (if sa.2 = 0 then 1 else 2) else (if sa.2 = 0 then 2 else 4) := by rfl
/-- Single-column feature matrix with basis vector `[1, 2, 2, 4]ᵀ`. -/
def chenExamplePhi : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ := Matrix.of fun sa _ ↦
  if sa.1 = 0 then (if sa.2 = 0 then 1 else 2) else (if sa.2 = 0 then 2 else 4)
theorem chenExamplePhi_def : chenExamplePhi = Matrix.of fun sa _ ↦
    if sa.1 = 0 then (if sa.2 = 0 then 1 else 2) else (if sa.2 = 0 then 2 else 4) := by rfl
@[simp, grind =] theorem chenExamplePhi_apply_zero (sa : Fin 2 × Fin 2) : chenExamplePhi sa 0 =
    if sa.1 = 0 then (if sa.2 = 0 then 1 else 2) else (if sa.2 = 0 then 2 else 4) := by rfl
theorem chenExamplePhi_apply (sa : Fin 2 × Fin 2) (i : Fin 1) : chenExamplePhi sa i =
    if sa.1 = 0 then (if sa.2 = 0 then 1 else 2) else (if sa.2 = 0 then 2 else 4) := by rfl
/-- Uniform behavior policy assigning probability `1 / 2` to each action in every state. -/
def chenExamplePi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
theorem chenExamplePi_def : chenExamplePi = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by rfl
@[simp, grind =] theorem chenExamplePi_apply (s a : Fin 2) : chenExamplePi s a = 1 / 2 := by rfl
/-- Uniform stationary state distribution `(1 / 2, 1 / 2)` on `Fin 2`. -/
def chenExampleMu : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
theorem chenExampleMu_def : chenExampleMu = fun _ ↦ (1 / 2 : ℝ) := by rfl
@[simp, grind =] theorem chenExampleMu_apply (s : Fin 2) : chenExampleMu s = 1 / 2 := by rfl
/-- Deterministic greedy policy always selecting the second action `1`. -/
def chenAlwaysA2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ a ↦ if a = 1 then 1 else 0
theorem chenAlwaysA2_def : chenAlwaysA2 = Matrix.of fun _ a ↦ if a = 1 then 1 else 0 := by rfl
@[simp, grind =] theorem chenAlwaysA2_apply (s a : Fin 2) :
    chenAlwaysA2 s a = if a = 1 then 1 else 0 := by rfl

theorem isMDPTransition_chenExampleP : IsMDPTransition chenExampleP := by
  rw [isMDPTransition_iff]; refine forall_fin_two ?_ ?_ <;> rw [isStochasticMatrix_iff] <;>
    exact ⟨fun _ ↦ forall_fin_two (by norm_num) (by norm_num),
      fun _ ↦ by rw [Fin.sum_univ_two]; norm_num⟩
theorem hasFullColumnRank_chenExamplePhi : HasFullColumnRank chenExamplePhi := by
  rw [hasFullColumnRank_iff_injective_mulVec]; intro v₁ v₂ h; ext i; fin_cases i
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using congr_fun h (0, 0)
theorem isStochasticMatrix_chenExamplePi : IsStochasticMatrix chenExamplePi :=
  (isStochasticMatrix_iff _).mpr
    ⟨fun _ _ ↦ by norm_num, fun _ ↦ by rw [Fin.sum_univ_two]; norm_num⟩
theorem inducedStateMatrix_chenExample :
    inducedStateMatrix chenExampleP chenExamplePi = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
  refine Matrix.ext fun _ ↦ forall_fin_two ?_ ?_ <;>
    (rw [inducedStateMatrix_apply, Fin.sum_univ_two]; norm_num)
theorem isBehaviorPolicyMC_chenExample : IsBehaviorPolicyMC chenExampleP chenExamplePi := by
  rw [isBehaviorPolicyMC_iff]
  have hirr := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (isPrimitive_of_pos (M := inducedStateMatrix chenExampleP chenExamplePi)
      fun _ _ ↦ by rw [inducedStateMatrix_chenExample]; norm_num)
  exact ⟨isStochasticMatrix_chenExamplePi, fun _ _ ↦ by norm_num, hirr.1, hirr.2⟩
theorem stationaryDist_chenExample :
    stationaryDist chenExampleP chenExamplePi
      isMDPTransition_chenExampleP isBehaviorPolicyMC_chenExample = chenExampleMu := by
  symm; refine eq_stationaryDist isMDPTransition_chenExampleP isBehaviorPolicyMC_chenExample
    (isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩) ?_
  rw [isStationaryMeasure_iff]; refine funext (forall_fin_two ?_ ?_) <;>
    (rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two, inducedStateMatrix_chenExample]; norm_num)
theorem saStationaryWeight_chenExample (sa : Fin 2 × Fin 2) :
    saStationaryWeight chenExampleMu chenExamplePi sa = 1 / 4 := by
  rw [saStationaryWeight_apply, chenExampleMu_apply, chenExamplePi_apply]; norm_num
theorem weightDiagMatrix_chenExample :
    weightDiagMatrix chenExampleMu chenExamplePi =
      (1 / 4 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
  ext sa sa'; by_cases h : sa = sa'
  · subst h; rw [weightDiagMatrix_apply_self, saStationaryWeight_chenExample]; norm_num
  · rw [weightDiagMatrix_def, Matrix.diagonal_apply_ne _ h, Matrix.smul_apply,
      Matrix.one_apply_ne h, smul_zero]
theorem gramMatrix_chenExample :
    gramMatrix chenExamplePhi chenExampleMu chenExamplePi 0 0 = 25 / 4 := by
  rw [gramMatrix_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]; norm_num
theorem linApprox_chenExamplePhi_apply (θ : EuclideanSpace ℝ (Fin 1)) (sa : Fin 2 × Fin 2) :
    linApprox chenExamplePhi θ sa = chenExamplePhi sa 0 * θ.ofLp 0 := by
  rw [linApprox_apply, Fin.sum_univ_one]
private theorem maxActionQ_chenExamplePhi_zero (θ : EuclideanSpace ℝ (Fin 1)) :
    maxActionQ (linApprox chenExamplePhi θ) 0 =
      if 0 ≤ θ.ofLp 0 then 2 * θ.ofLp 0 else θ.ofLp 0 := by
  rw [maxActionQ_fin_two, linApprox_chenExamplePhi_apply, linApprox_chenExamplePhi_apply]
  simp only [chenExamplePhi_apply_zero, one_ne_zero, ↓reduceIte, one_mul]
  split_ifs with ht; · exact max_eq_right (by linarith)
  exact max_eq_left (by linarith)
private theorem maxActionQ_chenExamplePhi_one (θ : EuclideanSpace ℝ (Fin 1)) :
    maxActionQ (linApprox chenExamplePhi θ) 1 =
      if 0 ≤ θ.ofLp 0 then 4 * θ.ofLp 0 else 2 * θ.ofLp 0 := by
  rw [maxActionQ_fin_two, linApprox_chenExamplePhi_apply, linApprox_chenExamplePhi_apply]
  simp only [chenExamplePhi_apply_zero, one_ne_zero, ↓reduceIte]
  split_ifs with ht; · exact max_eq_right (by linarith)
  exact max_eq_left (by linarith)
theorem bellmanOp_chenExample_00 (γ : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    bellmanOp chenExampleP chenExampleR γ (linApprox chenExamplePhi θ) (0, 0) =
      if 0 ≤ θ.ofLp 0 then 1 + 2 * γ * θ.ofLp 0 else 1 + γ * θ.ofLp 0 := by
  rw [bellmanOp_apply, Fin.sum_univ_two, maxActionQ_chenExamplePhi_zero]
  simp only [chenExampleR_apply, chenExampleP_apply, one_ne_zero, ↓reduceIte]; split_ifs <;> ring
theorem bellmanOp_chenExample_01 (γ : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    bellmanOp chenExampleP chenExampleR γ (linApprox chenExamplePhi θ) (0, 1) =
      if 0 ≤ θ.ofLp 0 then 2 + 4 * γ * θ.ofLp 0 else 2 + 2 * γ * θ.ofLp 0 := by
  rw [bellmanOp_apply, Fin.sum_univ_two, maxActionQ_chenExamplePhi_one]
  simp only [chenExampleR_apply, chenExampleP_apply, one_ne_zero, zero_ne_one, ↓reduceIte]
  split_ifs <;> ring
theorem bellmanOp_chenExample_10 (γ : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    bellmanOp chenExampleP chenExampleR γ (linApprox chenExamplePhi θ) (1, 0) =
      if 0 ≤ θ.ofLp 0 then 2 + 2 * γ * θ.ofLp 0 else 2 + γ * θ.ofLp 0 := by
  rw [bellmanOp_apply, Fin.sum_univ_two, maxActionQ_chenExamplePhi_zero]
  simp only [chenExampleR_apply, chenExampleP_apply, one_ne_zero, ↓reduceIte]; split_ifs <;> ring
theorem bellmanOp_chenExample_11 (γ : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    bellmanOp chenExampleP chenExampleR γ (linApprox chenExamplePhi θ) (1, 1) =
      if 0 ≤ θ.ofLp 0 then 4 + 4 * γ * θ.ofLp 0 else 4 + 2 * γ * θ.ofLp 0 := by
  rw [bellmanOp_apply, Fin.sum_univ_two, maxActionQ_chenExamplePhi_one]
  simp only [chenExampleR_apply, chenExampleP_apply, one_ne_zero, zero_ne_one, ↓reduceIte]
  split_ifs <;> ring
/-- Explicit piecewise formula for the projected Bellman operator on the two-state MDP. -/
theorem chenExample_projectedBellmanOp_piecewise (γ : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    (projectedBellmanOp chenExampleP chenExampleR γ chenExamplePhi
      chenExampleMu chenExamplePi θ).ofLp 0 =
      if 0 ≤ θ.ofLp 0 then 1 + (6 / 5 : ℝ) * γ * θ.ofLp 0
      else 1 + (3 / 5 : ℝ) * γ * θ.ofLp 0 := by
  have hW : ∀ sa, 0 < saStationaryWeight chenExampleMu chenExamplePi sa := fun sa ↦ by
    rw [saStationaryWeight_chenExample]; norm_num
  set c : ℝ := if 0 ≤ θ.ofLp 0 then 1 + (6 / 5 : ℝ) * γ * θ.ofLp 0
    else 1 + (3 / 5 : ℝ) * γ * θ.ofLp 0
  have heq : WithLp.toLp 2 (fun _ : Fin 1 ↦ c) =
      projectedBellmanOp chenExampleP chenExampleR γ chenExamplePhi
        chenExampleMu chenExamplePi θ := by
    rw [projectedBellmanOp_def, eq_projParam_iff hasFullColumnRank_chenExamplePhi hW]
    apply WithLp.ofLp_injective 2; ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [gramOp_ofLp, gramRhs_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      gramMatrix_chenExample]; dsimp only
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      bellmanOp_chenExample_00, bellmanOp_chenExample_01, bellmanOp_chenExample_10,
      bellmanOp_chenExample_11]
    simp only [saStationaryWeight_chenExample, chenExamplePhi_apply_zero, one_ne_zero, ↓reduceIte,
      c]
    split_ifs <;> ring
  exact (congr_fun (congr_arg WithLp.ofLp heq) 0).symm
/-- Explicit indicator formula for the projected Bellman operator on the two-state MDP. -/
theorem chenExample_projectedBellmanOp_indicator (γ : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    (projectedBellmanOp chenExampleP chenExampleR γ chenExamplePhi
      chenExampleMu chenExamplePi θ).ofLp 0 =
      1 + (9 * γ / 10) * θ.ofLp 0 + (3 * γ * θ.ofLp 0 / 10) *
        ((if 0 ≤ θ.ofLp 0 then (1 : ℝ) else 0) - (if θ.ofLp 0 < 0 then (1 : ℝ) else 0)) := by
  rw [chenExample_projectedBellmanOp_piecewise]; by_cases ht : 0 ≤ θ.ofLp 0
  · simp only [ht, not_lt.mpr ht, ↓reduceIte]; ring
  · simp only [ht, not_le.mp ht, ↓reduceIte]; ring
/-- Projected Bellman fixed-point equation in scalar indicator form. -/
theorem chenExample_fixedPoint_projectedBellmanOp_iff (γ : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    θ = projectedBellmanOp chenExampleP chenExampleR γ chenExamplePhi
      chenExampleMu chenExamplePi θ ↔
      θ.ofLp 0 = 1 + (9 * γ / 10) * θ.ofLp 0 + (3 * γ * θ.ofLp 0 / 10) *
        ((if 0 ≤ θ.ofLp 0 then (1 : ℝ) else 0) - (if θ.ofLp 0 < 0 then (1 : ℝ) else 0)) := by
  rw [← chenExample_projectedBellmanOp_indicator]
  exact ⟨fun h ↦ congr_fun (congr_arg WithLp.ofLp h) 0,
    fun h ↦ WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i; exact h)⟩
/-- Non-existence of any projected Bellman fixed point for discount factors `γ ∈ [5 / 6, 1)`. -/
theorem chenExample_not_exists_fixedPoint {γ : ℝ} (hγ₀ : 5 / 6 ≤ γ) (hγ₁ : γ < 1) :
    ¬ ∃ θ : EuclideanSpace ℝ (Fin 1),
      projectedBellmanOp chenExampleP chenExampleR γ chenExamplePhi
        chenExampleMu chenExamplePi θ = θ := by
  rintro ⟨θ, hfp⟩; have h0 := congr_fun (congr_arg WithLp.ofLp hfp) 0
  rw [chenExample_projectedBellmanOp_piecewise] at h0; split_ifs at h0 with ht
  · nlinarith
  · have hlt : θ.ofLp 0 < 0 := not_le.mp ht; nlinarith
/-- Divergence to `+∞` of exact projected Bellman fixed-point iteration from any nonnegative
initialization when `5 / 6 < γ`. -/
theorem chenExample_tendsto_projectedBellmanOp_atTop {γ : ℝ} {θ₀ : EuclideanSpace ℝ (Fin 1)}
    (hγ : 5 / 6 < γ) (hθ₀ : 0 ≤ θ₀.ofLp 0) :
    Filter.Tendsto
      (fun k : ℕ ↦ ((projectedBellmanOp chenExampleP chenExampleR γ chenExamplePhi
        chenExampleMu chenExamplePi)^[k] θ₀).ofLp 0)
      Filter.atTop Filter.atTop := by
  set F := projectedBellmanOp chenExampleP chenExampleR γ chenExamplePhi
    chenExampleMu chenExamplePi
  have hge : ∀ k : ℕ, (k : ℝ) ≤ (F^[k] θ₀).ofLp 0 := fun k ↦ by
    induction k with
    | zero => simpa using hθ₀
    | succ k ih =>
      have hk_nn : 0 ≤ (F^[k] θ₀).ofLp 0 := (Nat.cast_nonneg k).trans ih
      rw [Function.iterate_succ_apply', chenExample_projectedBellmanOp_piecewise,
        ite_eq_left_iff.mpr fun h ↦ (h hk_nn).elim]; push_cast; nlinarith
  exact Filter.tendsto_atTop_mono hge tendsto_natCast_atTop_atTop

private def chenOptimalQExplicit (γ : ℝ) (sa : Fin 2 × Fin 2) : ℝ :=
  if sa.1 = 0 then if sa.2 = 0 then 1 + γ * ((2 + 2 * γ) / (1 - γ)) else (2 + 2 * γ) / (1 - γ)
  else if sa.2 = 0 then 2 + γ * ((2 + 2 * γ) / (1 - γ)) else 4 / (1 - γ)
private theorem maxActionQ_chenOptimalQExplicit_zero {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    maxActionQ (chenOptimalQExplicit γ) 0 = (2 + 2 * γ) / (1 - γ) := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [maxActionQ_fin_two]; simp only [chenOptimalQExplicit, one_ne_zero, ↓reduceIte]
  refine max_eq_right ((le_div_iff₀ hpos).mpr ?_)
  have : γ * ((2 + 2 * γ) / (1 - γ)) * (1 - γ) = γ * (2 + 2 * γ) := by field_simp [hpos.ne']
  nlinarith
private theorem maxActionQ_chenOptimalQExplicit_one {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    maxActionQ (chenOptimalQExplicit γ) 1 = 4 / (1 - γ) := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [maxActionQ_fin_two]; simp only [chenOptimalQExplicit, one_ne_zero, ↓reduceIte]
  refine max_eq_right ((le_div_iff₀ hpos).mpr ?_)
  have : γ * ((2 + 2 * γ) / (1 - γ)) * (1 - γ) = γ * (2 + 2 * γ) := by field_simp [hpos.ne']
  nlinarith
private theorem optimalQ_chenExample_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optimalQ chenExampleP chenExampleR γ isMDPTransition_chenExampleP hγ₀ hγ₁ =
      chenOptimalQExplicit γ := by
  symm; refine eq_optimalQ_of_bellmanOp_eq isMDPTransition_chenExampleP hγ₀ hγ₁ ?_
  have hne : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'; ext ⟨s, a⟩; revert a; revert s
  refine forall_fin_two (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_) <;>
    (rw [bellmanOp_apply, Fin.sum_univ_two, maxActionQ_chenOptimalQExplicit_zero hγ₀ hγ₁,
      maxActionQ_chenOptimalQExplicit_one hγ₀ hγ₁]
     simp only [chenExampleR_apply, chenExampleP_apply, chenOptimalQExplicit, one_ne_zero,
       zero_ne_one, ↓reduceIte]; field_simp [hne]; ring)
/-- For `γ ∈ (0, 1)`, the optimal value function `Q*` lies strictly outside the linear feature
subspace spanned by `[1, 2, 2, 4]ᵀ`. -/
theorem chenExample_optimalQ_not_mem_featureSubspace {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    optimalQ chenExampleP chenExampleR γ isMDPTransition_chenExampleP hγ₀.le hγ₁ ∉
      featureSubspace chenExamplePhi := by
  rw [mem_featureSubspace_iff, optimalQ_chenExample_eq hγ₀.le hγ₁]; rintro ⟨θ, hθ⟩
  have h01 := congr_fun hθ (0, 1); have h11 := congr_fun hθ (1, 1)
  rw [linApprox_chenExamplePhi_apply] at h01 h11
  simp only [chenExamplePhi_apply_zero, chenOptimalQExplicit, one_ne_zero, ↓reduceIte] at h01 h11
  have hne : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  linarith [(eq_div_iff hne).mp h01, (eq_div_iff hne).mp h11]
/-- Any positive scalar parameter `θ.ofLp 0 > 0` ranks action `1` strictly above action `0` in
every state. -/
theorem linApprox_chenExamplePhi_strict_greedy {θ : EuclideanSpace ℝ (Fin 1)}
    (hθ : 0 < θ.ofLp 0) (s : Fin 2) :
    linApprox chenExamplePhi θ (s, 0) < linApprox chenExamplePhi θ (s, 1) := by
  revert s; refine forall_fin_two ?_ ?_ <;>
    (rw [linApprox_chenExamplePhi_apply, linApprox_chenExamplePhi_apply]
     simp only [chenExamplePhi_apply_zero, one_ne_zero, ↓reduceIte]; linarith)
theorem isStochasticMatrix_chenAlwaysA2 : IsStochasticMatrix chenAlwaysA2 :=
  (isStochasticMatrix_iff _).mpr ⟨fun _ ↦ forall_fin_two (by norm_num) (by norm_num),
    fun _ ↦ by rw [Fin.sum_univ_two]; norm_num⟩
/-- Despite `Q* ∉ W`, the greedy policy always selecting action `1` induced by any positive scalar
parameter achieves exact optimality `Q^π = Q*`. -/
theorem policyQValue_chenAlwaysA2_eq_optimalQ {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    policyQValue chenExampleP chenExampleR γ chenAlwaysA2
      isMDPTransition_chenExampleP isStochasticMatrix_chenAlwaysA2 hγ₀ hγ₁ =
      optimalQ chenExampleP chenExampleR γ isMDPTransition_chenExampleP hγ₀ hγ₁ := by
  refine policyQValue_eq_optimalQ_of_supported_argmax isMDPTransition_chenExampleP
    isStochasticMatrix_chenAlwaysA2 hγ₀ hγ₁ fun s a hpos ↦ ?_
  have ha : a = 1 := by by_contra hne; simp [chenAlwaysA2_apply, hne] at hpos
  subst ha; rw [optimalQ_chenExample_eq hγ₀ hγ₁]; revert s; refine forall_fin_two ?_ ?_
  · rw [maxActionQ_chenOptimalQExplicit_zero hγ₀ hγ₁]; simp [chenOptimalQExplicit, one_ne_zero]
  · rw [maxActionQ_chenOptimalQExplicit_one hγ₀ hγ₁]; simp [chenOptimalQExplicit, one_ne_zero]

/-! ### Part 2: Baird's Seven-State, Two-Action Counterexample and Complete-Basis Contraction -/

/-- Transition kernel for Baird's 7-state, 2-action MDP: dashed action `0` transitions uniformly
to states `0..5` (`1 / 6` each), while solid action `1` transitions deterministically to `6`. -/
def bairdP (a : Fin 2) : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of fun _ s' ↦
  if a = 0 then (if s'.val < 6 then (1 / 6 : ℝ) else 0) else (if s'.val = 6 then 1 else 0)
theorem bairdP_def (a : Fin 2) : bairdP a = Matrix.of fun _ s' ↦
    if a = 0 then (if s'.val < 6 then (1 / 6 : ℝ) else 0) else (if s'.val = 6 then 1 else 0) := by
  rfl
@[simp, grind =] theorem bairdP_apply (a : Fin 2) (s s' : Fin 7) : bairdP a s s' =
    if a = 0 then (if s'.val < 6 then (1 / 6 : ℝ) else 0) else (if s'.val = 6 then 1 else 0) := by
  rfl
/-- Identically zero reward function on Baird's 7-state, 2-action MDP. -/
def bairdR : Fin 7 × Fin 2 → ℝ := 0
theorem bairdR_def : bairdR = 0 := by rfl
@[simp, grind =] theorem bairdR_apply (sa : Fin 7 × Fin 2) : bairdR sa = 0 := by rfl
/-- Uniform behavior policy assigning probability `1 / 2` to dashed (`0`) and solid (`1`) actions
in every state. -/
def bairdPi : Matrix (Fin 7) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
theorem bairdPi_def : bairdPi = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by rfl
@[simp, grind =] theorem bairdPi_apply (s : Fin 7) (a : Fin 2) : bairdPi s a = 1 / 2 := by rfl
/-- Stationary state distribution of Baird's MDP: `1 / 12` on states `0..5` and `1 / 2` on `6`. -/
def bairdMu : Fin 7 → ℝ := fun s ↦ if s.val < 6 then (1 / 12 : ℝ) else (1 / 2 : ℝ)
theorem bairdMu_def : bairdMu = fun s ↦ if s.val < 6 then (1 / 12 : ℝ) else (1 / 2 : ℝ) := by rfl
@[simp, grind =] theorem bairdMu_apply (s : Fin 7) :
    bairdMu s = if s.val < 6 then (1 / 12 : ℝ) else (1 / 2 : ℝ) := by rfl
/-- Exact 14-parameter linear feature matrix for Baird's 7-state, 2-action MDP:
`Q_θ(s, dash) = θ_{7 + s}` for `s ∈ {0..6}`, `Q_θ(s, solid) = θ_0 + 2 θ_{s + 1}` for
`s ∈ {0..5}`, and `Q_θ(6, solid) = 2 θ_0 + θ_7`. -/
def bairdRawPhi : Matrix (Fin 7 × Fin 2) (Fin 14) ℝ := Matrix.of fun sa i ↦
  if sa.2 = 0 then (if i.val = 7 + sa.1.val then 1 else 0)
  else if sa.1.val < 6 then (if i.val = 0 then 1 else if i.val = sa.1.val + 1 then 2 else 0)
  else (if i.val = 0 then 2 else if i.val = 7 then 1 else 0)
theorem bairdRawPhi_def : bairdRawPhi = Matrix.of fun sa i ↦
    if sa.2 = 0 then (if i.val = 7 + sa.1.val then 1 else 0)
    else if sa.1.val < 6 then (if i.val = 0 then 1 else if i.val = sa.1.val + 1 then 2 else 0)
    else (if i.val = 0 then 2 else if i.val = 7 then 1 else 0) := by rfl
@[simp, grind =] theorem bairdRawPhi_apply (sa : Fin 7 × Fin 2) (i : Fin 14) : bairdRawPhi sa i =
    if sa.2 = 0 then (if i.val = 7 + sa.1.val then 1 else 0)
    else if sa.1.val < 6 then (if i.val = 0 then 1 else if i.val = sa.1.val + 1 then 2 else 0)
    else (if i.val = 0 then 2 else if i.val = 7 then 1 else 0) := by rfl
/-- Normalized 14-parameter Baird feature matrix `(1 / 3) • bairdRawPhi` satisfying row
`ℓ₁`-normalization `‖φ(s, a)‖₁ ≤ 1`. -/
def bairdNormPhi : Matrix (Fin 7 × Fin 2) (Fin 14) ℝ := (1 / 3 : ℝ) • bairdRawPhi
theorem bairdNormPhi_def : bairdNormPhi = (1 / 3 : ℝ) • bairdRawPhi := by rfl
@[simp, grind =] theorem bairdNormPhi_apply (sa : Fin 7 × Fin 2) (i : Fin 14) :
    bairdNormPhi sa i = (1 / 3 : ℝ) * bairdRawPhi sa i := by rfl

theorem isMDPTransition_bairdP : IsMDPTransition bairdP := by
  rw [isMDPTransition_iff]; refine forall_fin_two ?_ ?_ <;> rw [isStochasticMatrix_iff]
  · refine ⟨fun _ _ ↦ by rw [bairdP_apply]; split_ifs <;> norm_num, fun _ ↦ ?_⟩
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, bairdP_apply, Fin.val_zero, Fin.val_succ]
    norm_num
  · refine ⟨fun _ _ ↦ by rw [bairdP_apply]; split_ifs <;> norm_num, fun _ ↦ ?_⟩
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, bairdP_apply, one_ne_zero, ↓reduceIte,
      Fin.val_zero, Fin.val_succ]; norm_num
theorem isBoundedReward_bairdR : IsBoundedReward bairdR := isBoundedReward_iff.mpr fun _ ↦ by simp
theorem optimalQ_baird {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optimalQ bairdP bairdR γ isMDPTransition_bairdP hγ₀ hγ₁ = 0 :=
  (eq_optimalQ_of_bellmanOp_eq isMDPTransition_bairdP hγ₀ hγ₁ (by ext sa; simp)).symm
theorem isStochasticMatrix_bairdPi : IsStochasticMatrix bairdPi :=
  (isStochasticMatrix_iff _).mpr
    ⟨fun _ _ ↦ by norm_num, fun _ ↦ by rw [Fin.sum_univ_two]; norm_num⟩
theorem inducedStateMatrix_baird_apply (s s' : Fin 7) :
    inducedStateMatrix bairdP bairdPi s s' =
      if s'.val < 6 then (1 / 12 : ℝ) else (1 / 2 : ℝ) := by
  rw [inducedStateMatrix_apply, Fin.sum_univ_two]
  simp only [bairdPi_apply, bairdP_apply, one_ne_zero, ↓reduceIte]
  by_cases h : s'.val < 6
  · simp only [h, show s'.val ≠ 6 by omega, ↓reduceIte]; norm_num
  · simp only [show s'.val = 6 by omega, ↓reduceIte]; norm_num
theorem inducedStateMatrix_baird_pos (s s' : Fin 7) :
    0 < inducedStateMatrix bairdP bairdPi s s' := by
  rw [inducedStateMatrix_baird_apply]; split_ifs <;> norm_num
theorem isBehaviorPolicyMC_baird : IsBehaviorPolicyMC bairdP bairdPi := by
  rw [isBehaviorPolicyMC_iff]
  have hirr := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (isPrimitive_of_pos inducedStateMatrix_baird_pos)
  exact ⟨isStochasticMatrix_bairdPi, fun _ _ ↦ by norm_num, hirr.1, hirr.2⟩
theorem isProbDist_bairdMu : IsProbDist bairdMu := by
  rw [isProbDist_iff]; refine ⟨fun s ↦ by rw [bairdMu_apply]; split_ifs <;> norm_num, ?_⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, bairdMu_apply, Fin.val_zero, Fin.val_succ]
  norm_num
theorem stationaryDist_baird :
    stationaryDist bairdP bairdPi isMDPTransition_bairdP isBehaviorPolicyMC_baird = bairdMu := by
  symm
  refine eq_stationaryDist isMDPTransition_bairdP isBehaviorPolicyMC_baird isProbDist_bairdMu
    ((isStationaryMeasure_iff _ _).mpr ?_)
  ext s'; simp only [Matrix.vecMul, dotProduct, inducedStateMatrix_baird_apply, ← bairdMu_apply]
  rw [← Finset.sum_mul, isProbDist_bairdMu.sum_eq_one, one_mul]
theorem saStationaryWeight_baird_pos (sa : Fin 7 × Fin 2) :
    0 < saStationaryWeight bairdMu bairdPi sa :=
  saStationaryWeight_pos (fun s ↦ by rw [bairdMu_apply]; split_ifs <;> norm_num)
    (fun _ _ ↦ by norm_num) sa
theorem stateMixingTime_baird_le_one {δ : ℝ} (hδ : 0 ≤ δ) :
    stateMixingTime bairdP bairdPi isMDPTransition_bairdP isBehaviorPolicyMC_baird δ ≤ 1 := by
  rw [stateMixingTime_def, stationaryDist_baird]; refine Matrix.mixingTime_le_of_le (t := 1) ?_
  rw [Matrix.maxTvDist_eq_sup']; refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
  have hrow : ((inducedStateMatrix bairdP bairdPi) ^ 1) s = bairdMu := by
    ext s'; rw [pow_one, inducedStateMatrix_baird_apply, bairdMu_apply]
  rw [hrow, tvDistVec_self]; exact hδ

private theorem linApprox_bairdRawPhi_dash (θ : EuclideanSpace ℝ (Fin 14)) (s : Fin 7) :
    linApprox bairdRawPhi θ (s, 0) = θ.ofLp ⟨7 + s.val, by omega⟩ := by
  rw [linApprox_apply]; set k : Fin 14 := ⟨7 + s.val, by omega⟩
  have hterm : ∀ i : Fin 14, bairdRawPhi (s, 0) i * θ.ofLp i =
      if i = k then θ.ofLp k else 0 := fun i ↦ by
    by_cases hik : i = k; · subst hik; simp [k]
    simp [hik, show i.val ≠ 7 + s.val from fun h ↦ hik (Fin.ext h)]
  simp_rw [hterm]; simp
private theorem linApprox_bairdRawPhi_solid_lt (θ : EuclideanSpace ℝ (Fin 14)) {s : Fin 7}
    (hs : s.val < 6) :
    linApprox bairdRawPhi θ (s, 1) = θ.ofLp 0 + 2 * θ.ofLp ⟨s.val + 1, by omega⟩ := by
  rw [linApprox_apply]; set k : Fin 14 := ⟨s.val + 1, by omega⟩
  have h0k : (0 : Fin 14) ≠ k := fun h ↦ by have := congr_arg Fin.val h; dsimp [k] at this; omega
  have hterm : ∀ i : Fin 14, bairdRawPhi (s, 1) i * θ.ofLp i =
      (if i = 0 then θ.ofLp 0 else 0) + (if i = k then 2 * θ.ofLp k else 0) := fun i ↦ by
    by_cases hi0 : i = 0; · subst hi0; simp [h0k, hs, one_ne_zero]
    by_cases hik : i = k; · subst hik; simp [hi0, hs, one_ne_zero, k]
    simp [hi0, hik, hs, show i.val ≠ 0 from fun h ↦ hi0 (Fin.ext h),
      show i.val ≠ s.val + 1 from fun h ↦ hik (Fin.ext h), one_ne_zero]
  simp_rw [hterm, Finset.sum_add_distrib]; simp
private theorem linApprox_bairdRawPhi_solid_six (θ : EuclideanSpace ℝ (Fin 14)) :
    linApprox bairdRawPhi θ (6, 1) = 2 * θ.ofLp 0 + θ.ofLp 7 := by
  rw [linApprox_apply]
  have hterm : ∀ i : Fin 14, bairdRawPhi (6, 1) i * θ.ofLp i =
      (if i = 0 then 2 * θ.ofLp 0 else 0) + (if i = 7 then θ.ofLp 7 else 0) := fun i ↦ by
    by_cases hi0 : i = 0; · subst hi0; simp [one_ne_zero]
    by_cases hi7 : i = 7; · subst hi7; simp [one_ne_zero]
    simp [hi0, hi7, show i.val ≠ 0 from fun h ↦ hi0 (Fin.ext h),
      show i.val ≠ 7 from fun h ↦ hi7 (Fin.ext h), one_ne_zero]
  simp_rw [hterm, Finset.sum_add_distrib]; simp
/-- At state `0` (state 1 in 1-based indexing) and solid action `1`, `Q_θ = θ_0 + 2 θ_1`. -/
theorem linApprox_bairdRawPhi_state1_solid (θ : EuclideanSpace ℝ (Fin 14)) :
    linApprox bairdRawPhi θ (0, 1) = θ.ofLp 0 + 2 * θ.ofLp 1 :=
  linApprox_bairdRawPhi_solid_lt θ (by decide)

private def bairdRawInv (Q : Fin 7 × Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 14) :=
  WithLp.toLp 2 fun i ↦
    if i.val = 0 then (Q (6, 1) - Q (0, 0)) / 2
    else if h : i.val < 7 then (Q (⟨i.val - 1, by omega⟩, 1) - (Q (6, 1) - Q (0, 0)) / 2) / 2
    else Q (⟨i.val - 7, by omega⟩, 0)
private theorem linApprox_bairdRawPhi_bairdRawInv (Q : Fin 7 × Fin 2 → ℝ) :
    linApprox bairdRawPhi (bairdRawInv Q) = Q := by
  ext ⟨s, a⟩; revert a; refine forall_fin_two ?_ ?_
  · rw [linApprox_bairdRawPhi_dash]; simp [bairdRawInv, show ¬ (7 + s.val < 7) by omega]
  · by_cases hs : s.val < 6
    · rw [linApprox_bairdRawPhi_solid_lt _ hs]
      simp [bairdRawInv, show s.val + 1 < 7 by omega]; ring
    · obtain rfl : s = 6 := by ext; change s.val = 6; omega
      rw [linApprox_bairdRawPhi_solid_six]; simp [bairdRawInv]; ring
private theorem bairdRawInv_linApprox_bairdRawPhi (θ : EuclideanSpace ℝ (Fin 14)) :
    bairdRawInv (linApprox bairdRawPhi θ) = θ := by
  apply WithLp.ofLp_injective 2; ext i; simp only [bairdRawInv, WithLp.ofLp_toLp]
  have hd0 := linApprox_bairdRawPhi_dash θ 0; have hs6 := linApprox_bairdRawPhi_solid_six θ
  rw [show (⟨7 + (0 : Fin 7).val, by omega⟩ : Fin 14) = 7 by ext; simp] at hd0
  split_ifs with h0 h7
  · obtain rfl : i = 0 := Fin.ext h0; linarith
  · set s : Fin 7 := ⟨i.val - 1, by omega⟩
    have hsl := linApprox_bairdRawPhi_solid_lt θ (s := s) (by dsimp [s]; omega)
    rw [show (⟨s.val + 1, by omega⟩ : Fin 14) = i by ext; dsimp [s]; omega] at hsl; linarith
  · set s : Fin 7 := ⟨i.val - 7, by omega⟩
    have hd := linApprox_bairdRawPhi_dash θ s
    rw [show (⟨7 + s.val, by omega⟩ : Fin 14) = i by ext; dsimp [s]; omega] at hd; exact hd
theorem bijective_linApprox_bairdRawPhi : Function.Bijective (linApprox bairdRawPhi) :=
  ⟨Function.LeftInverse.injective bairdRawInv_linApprox_bairdRawPhi,
    Function.RightInverse.surjective linApprox_bairdRawPhi_bairdRawInv⟩
theorem hasFullColumnRank_bairdRawPhi : HasFullColumnRank bairdRawPhi :=
  (hasFullColumnRank_iff_injective_linApprox bairdRawPhi).mpr
    bijective_linApprox_bairdRawPhi.injective
private theorem linApprox_bairdNormPhi_eq (θ : EuclideanSpace ℝ (Fin 14)) :
    linApprox bairdNormPhi θ = linApprox bairdRawPhi ((1 / 3 : ℝ) • θ) := by
  ext sa
  simp only [linApprox_apply, bairdNormPhi_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem bijective_linApprox_bairdNormPhi : Function.Bijective (linApprox bairdNormPhi) := by
  refine ⟨fun θ₁ θ₂ h ↦ ?_, fun Q ↦ ⟨(3 : ℝ) • bairdRawInv Q, ?_⟩⟩
  · rw [linApprox_bairdNormPhi_eq, linApprox_bairdNormPhi_eq] at h
    have hsmul := bijective_linApprox_bairdRawPhi.injective h
    calc θ₁ = (3 : ℝ) • ((1 / 3 : ℝ) • θ₁) := by rw [smul_smul]; norm_num
      _ = (3 : ℝ) • ((1 / 3 : ℝ) • θ₂) := by rw [hsmul]
      _ = θ₂ := by rw [smul_smul]; norm_num
  · rw [linApprox_bairdNormPhi_eq, smul_smul]; norm_num; exact linApprox_bairdRawPhi_bairdRawInv Q
theorem hasFullColumnRank_bairdNormPhi : HasFullColumnRank bairdNormPhi :=
  (hasFullColumnRank_iff_injective_linApprox bairdNormPhi).mpr
    bijective_linApprox_bairdNormPhi.injective
theorem isNormalizedFeature_bairdNormPhi : IsNormalizedFeature bairdNormPhi := by
  rw [isNormalizedFeature_iff]; rintro ⟨s, a⟩
  set ones : EuclideanSpace ℝ (Fin 14) := WithLp.toLp 2 fun _ ↦ 1
  have hnn : ∀ i : Fin 14, 0 ≤ bairdNormPhi (s, a) i := fun i ↦ by
    rw [bairdNormPhi_apply, bairdRawPhi_apply]; split_ifs <;> norm_num
  have hsum : ∑ i : Fin 14, |bairdNormPhi (s, a) i| =
      (1 / 3 : ℝ) * linApprox bairdRawPhi ones (s, a) := by
    rw [linApprox_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [abs_of_nonneg (hnn i), bairdNormPhi_apply]; simp [ones]
  rw [hsum]; revert a; refine forall_fin_two ?_ ?_
  · rw [linApprox_bairdRawPhi_dash]; simp [ones]; norm_num
  · by_cases hs : s.val < 6
    · rw [linApprox_bairdRawPhi_solid_lt _ hs]; simp [ones]; norm_num
    · obtain rfl : s = 6 := by ext; change s.val = 6; omega
      rw [linApprox_bairdRawPhi_solid_six]; simp [ones]; norm_num
theorem approxError_bairdNormPhi_eq_zero {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    approxError bairdP bairdR γ bairdNormPhi bairdMu bairdPi = 0 :=
  approxError_eq_zero_of_surjective isMDPTransition_bairdP isBoundedReward_bairdR hγ₀ hγ₁
    hasFullColumnRank_bairdNormPhi saStationaryWeight_baird_pos
    bijective_linApprox_bairdNormPhi.surjective
theorem phiInfNorm_projectedBellmanOp_baird_sub_le {γ : ℝ} (hγ : 0 ≤ γ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin 14)) :
    phiInfNorm bairdNormPhi
      (projectedBellmanOp bairdP bairdR γ bairdNormPhi bairdMu bairdPi θ₁ -
        projectedBellmanOp bairdP bairdR γ bairdNormPhi bairdMu bairdPi θ₂) ≤
      γ * phiInfNorm bairdNormPhi (θ₁ - θ₂) :=
  phiInfNorm_projectedBellmanOp_sub_le hasFullColumnRank_bairdNormPhi saStationaryWeight_baird_pos
    isMDPTransition_bairdP hγ bijective_linApprox_bairdNormPhi.surjective θ₁ θ₂
@[simp] theorem projectedBellmanOp_bairdNormPhi_zero (γ : ℝ) :
    projectedBellmanOp bairdP bairdR γ bairdNormPhi bairdMu bairdPi 0 = 0 := by
  apply bijective_linApprox_bairdNormPhi.injective
  rw [linApprox_projectedBellmanOp_of_surjective hasFullColumnRank_bairdNormPhi
    saStationaryWeight_baird_pos bijective_linApprox_bairdNormPhi.surjective, linApprox_zero]
  ext sa; simp
/-- Complete-basis `γ`-contraction of `projectedBellmanOp` toward `0` on Baird's MDP. -/
theorem phiInfNorm_projectedBellmanOp_baird_le {γ : ℝ} (hγ : 0 ≤ γ)
    (θ : EuclideanSpace ℝ (Fin 14)) :
    phiInfNorm bairdNormPhi
      (projectedBellmanOp bairdP bairdR γ bairdNormPhi bairdMu bairdPi θ) ≤
      γ * phiInfNorm bairdNormPhi θ := by
  simpa using phiInfNorm_projectedBellmanOp_baird_sub_le hγ θ 0
/-- Unique fixed point `0` of `projectedBellmanOp` on Baird's counterexample for `γ ∈ [0, 1)`. -/
theorem existsUnique_fixedPoint_projectedBellmanOp_bairdNormPhi {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) : ∃! θ : EuclideanSpace ℝ (Fin 14),
      projectedBellmanOp bairdP bairdR γ bairdNormPhi bairdMu bairdPi θ = θ := by
  refine ⟨0, projectedBellmanOp_bairdNormPhi_zero γ, fun θ hθ ↦ ?_⟩
  apply bijective_linApprox_bairdNormPhi.injective
  rw [linApprox_zero, ← optimalQ_baird hγ₀ hγ₁]
  refine eq_optimalQ_of_bellmanOp_eq isMDPTransition_bairdP hγ₀ hγ₁ ?_
  rw [← linApprox_projectedBellmanOp_of_surjective hasFullColumnRank_bairdNormPhi
    saStationaryWeight_baird_pos bijective_linApprox_bairdNormPhi.surjective, hθ]
/-- Exact projected Bellman fixed-point iteration on Baird's normalized 14-feature MDP converges
to `0` for every initialization `θ₀` and discount factor `γ ∈ [0, 1)`. -/
theorem tendsto_projectedBellmanOp_bairdNormPhi_zero {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (θ₀ : EuclideanSpace ℝ (Fin 14)) : Filter.Tendsto
      (fun k : ℕ ↦ (projectedBellmanOp bairdP bairdR γ bairdNormPhi bairdMu bairdPi)^[k] θ₀)
      Filter.atTop (nhds 0) := by
  set F := projectedBellmanOp bairdP bairdR γ bairdNormPhi bairdMu bairdPi
  set s := √(lambdaMin bairdNormPhi bairdMu bairdPi)
  have hs : 0 < s := Real.sqrt_pos.mpr
    (lambdaMin_pos hasFullColumnRank_bairdNormPhi saStationaryWeight_baird_pos)
  have hWsum := (isProbDist_saStationaryWeight isProbDist_bairdMu
    isStochasticMatrix_bairdPi).sum_eq_one
  have hnorm : ∀ θ, ‖θ‖ ≤ phiInfNorm bairdNormPhi θ / s := fun θ ↦ by
    rw [phiInfNorm_def, le_div_iff₀' hs]
    exact (sqrt_lambdaMin_mul_norm_le bairdNormPhi (fun sa ↦ (saStationaryWeight_baird_pos sa).le)
      θ).trans (weightedDNorm_le_norm (fun sa ↦ (saStationaryWeight_baird_pos sa).le) hWsum _)
  have hit : ∀ k : ℕ,
      phiInfNorm bairdNormPhi (F^[k] θ₀) ≤ γ ^ k * phiInfNorm bairdNormPhi θ₀ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (phiInfNorm_projectedBellmanOp_baird_le hγ₀ _).trans
        (mul_le_mul_of_nonneg_left ih hγ₀)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const
    (phiInfNorm bairdNormPhi θ₀ / s)
  rw [zero_mul] at hlim
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim)
  rw [sub_zero]; exact (hnorm (F^[k] θ₀)).trans
    ((div_le_div_of_nonneg_right (hit k) hs.le).trans_eq (mul_div_assoc _ _ _))
end Papers.arxiv_2203_02628
