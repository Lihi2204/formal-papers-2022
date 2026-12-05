module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, John Paul Clarke, Siva Theja
   Maguluri, "Target Network and Truncation Overcome The Deadly Triad in $Q$-Learning",
   arXiv:2203.02628 (v1), https://arxiv.org/abs/2203.02628. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2203_02628.Projection
import Mathlib.Tactic

/-!
# Related Literature and Limitations: Negative Drift, Modified Bellman, and Coupled $Q$-Learning

Formalization of Appendix E (, lines 741–834) of *Target Network and
Truncation Overcome the Deadly Triad in $Q$-learning* (Zaiwei Chen, John-Paul Clarke, and Siva
Theja Maguluri, `arXiv:2203.02628v1`), analyzing limitations of prior linear $Q$-learning
approaches under standard Lean axioms.

## Main declarations and source correspondence
* Appendix E.1 (, Condition , Lemma
  , lines 745–774): `NegativeDriftCondition`, `otherFeatureOrthogonal`,
  `mem_otherFeatureOrthogonal_iff`, `surjective_linApprox_of_card_eq`,
  `exists_mem_otherFeatureOrthogonal_pos`, `gamma_sq_lt_half_policy_of_negativeDriftCondition`,
  `not_negativeDriftCondition_of_card_eq`, `not_negativeDriftCondition_stationaryDist_of_card_eq`.
* Appendix E.2 (, Eqs.  and , lines 775–790):
  `IsModifiedBellmanFixedPt`, `isModifiedBellmanFixedPt_iff_forall_apply`,
  `isModifiedBellmanFixedPt_uniform_iff`, `modifiedBellmanOp`, `modifiedBellmanOptimalQ`,
  `existsUnique_isModifiedBellmanFixedPt`, `not_isModifiedBellmanFixedPt_optimalQ`,
  `modifiedBellmanOptimalQ_ne_optimalQ`.
* Appendix E.3 (, Eqs. –, Theorem
   / Eq. , lines 792–834): `IsCoupledQLimit`,
  `coupledBiasError`, `sigma_le_one_div_dim`, `coupledFastOp`, `coupledFastLimit`,
  `coupledSlowLimit`, `existsUnique_isCoupledQLimit`, `carvalho_coupled_q_bound`,
  `coupledBiasError_lt_truncRadius_iff`, `coupledBiasError_ge_norm_optimalQ_of_sigma_le_gamma`,
  `gamma_lt_one_div_dim_of_coupledBiasError_lt`, `tabularFeatureMatrix`,
  `gramMatrix_tabularFeatureMatrix_eq_smul_one_iff`, `isCoupledQLimit_tabular_uniform_iff`,
  `coupledSlowLimit_tabular_uniform_eq_optimalQ`.
-/
public section
open scoped BigOperators Matrix Topology
noncomputable section
namespace Papers.arxiv_2203_02628
open ProbabilityTheory
variable {S A : Type*}

private theorem abs_apply_le_norm_pi {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) :
    |f i| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm f i
private theorem maxActionQ_smul_of_nonneg [Fintype A] [Nonempty A] {c : ℝ} (hc : 0 ≤ c)
    (Q : S × A → ℝ) (s : S) : maxActionQ (c • Q) s = c * maxActionQ Q s := by
  refine le_antisymm (maxActionQ_le_iff.mpr fun a ↦
    mul_le_mul_of_nonneg_left (apply_le_maxActionQ Q s a) hc) ?_
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a' : A ↦ Q (s, a'))
  rw [maxActionQ_def, ha]; exact apply_le_maxActionQ (c • Q) s a

/-! ### Part 1: Strong Negative Drift Assumption and Infeasibility -/
/-- Strong negative drift condition $2\gamma^2 \mathbb{E}_\mu[(\max_a \phi(S, a)^\top \theta)^2] <
\mathbb{E}_{\mu, \pi_b}[(\phi(S, A)^\top \theta)^2]$ for all $\theta \ne 0$. -/
def NegativeDriftCondition [Fintype S] [Fintype A] [Nonempty A] {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) (μ : S → ℝ) (π_b : Matrix S A ℝ) (γ : ℝ) : Prop :=
  ∀ θ : EuclideanSpace ℝ (Fin d), θ ≠ 0 →
    2 * γ ^ 2 * (∑ s : S, μ s * (maxActionQ (linApprox Φ θ) s) ^ 2) <
      weightedDNormSq μ π_b (linApprox Φ θ)
theorem negativeDriftCondition_def [Fintype S] [Fintype A] [Nonempty A] {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) (μ : S → ℝ) (π_b : Matrix S A ℝ) (γ : ℝ) :
    NegativeDriftCondition Φ μ π_b γ = ∀ θ : EuclideanSpace ℝ (Fin d), θ ≠ 0 →
      2 * γ ^ 2 * (∑ s : S, μ s * (maxActionQ (linApprox Φ θ) s) ^ 2) <
        weightedDNormSq μ π_b (linApprox Φ θ) := by rfl
@[simp, grind =] theorem negativeDriftCondition_iff [Fintype S] [Fintype A] [Nonempty A] {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ} {μ : S → ℝ} {π_b : Matrix S A ℝ} {γ : ℝ} :
    NegativeDriftCondition Φ μ π_b γ ↔ ∀ θ : EuclideanSpace ℝ (Fin d), θ ≠ 0 →
      2 * γ ^ 2 * (∑ s : S, μ s * (maxActionQ (linApprox Φ θ) s) ^ 2) <
        weightedDNormSq μ π_b (linApprox Φ θ) := by rfl
/-- Orthogonal complement $\Theta_{s, a} = \mathrm{span}(\{\phi(s', a') \mid (s', a') \ne
(s, a)\})^\perp$ in `EuclideanSpace ℝ (Fin d)`. -/
def otherFeatureOrthogonal {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (sa : S × A) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (Submodule.span ℝ {v | ∃ sa' : S × A, sa' ≠ sa ∧ v = featureVec Φ sa'})ᗮ
theorem otherFeatureOrthogonal_def {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (sa : S × A) :
    otherFeatureOrthogonal Φ sa =
      (Submodule.span ℝ {v | ∃ sa' : S × A, sa' ≠ sa ∧ v = featureVec Φ sa'})ᗮ := by rfl
@[simp, grind =] theorem mem_otherFeatureOrthogonal_iff {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    {sa : S × A} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ otherFeatureOrthogonal Φ sa ↔ ∀ sa' : S × A, sa' ≠ sa → linApprox Φ θ sa' = 0 := by
  rw [otherFeatureOrthogonal_def, Submodule.mem_orthogonal]
  refine ⟨fun h sa' hsa' ↦ linApprox_apply_eq_inner Φ θ sa' ▸
    h (featureVec Φ sa') (Submodule.subset_span ⟨sa', hsa', rfl⟩),
    fun h u hu ↦ Submodule.span_induction ?_ (inner_zero_left θ) ?_ ?_ hu⟩
  · rintro _ ⟨sa', hsa', rfl⟩; rw [← linApprox_apply_eq_inner]; exact h sa' hsa'
  · intro _ _ _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
  · intro _ _ _ hx; rw [real_inner_smul_left, hx, mul_zero]

section NegativeDrift
variable [Fintype S] [Fintype A] {d : ℕ}
/-- Full-column-rank feature matrix with $d = |\mathcal{S}||\mathcal{A}|$ induces a surjective
linear approximation map $\theta \mapsto \Phi \theta$. -/
theorem surjective_linApprox_of_card_eq (hd : d = Fintype.card S * Fintype.card A)
    {Φ : Matrix (S × A) (Fin d) ℝ} (hRank : HasFullColumnRank Φ) :
    Function.Surjective (linApprox Φ) := by
  classical
  let e : S × A ≃ Fin d := Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, hd])
  let M : Matrix (Fin d) (Fin d) ℝ := Φ.submatrix e.symm id
  have hinjΦ := (hasFullColumnRank_iff_injective_mulVec Φ).mp hRank
  have hUnit : IsUnit M := (Matrix.mulVec_injective_iff_isUnit (A := M)).mp fun u v huv ↦
    hinjΦ <| funext fun sa ↦ by
      simpa [M, Matrix.submatrix_apply, Matrix.mulVec, dotProduct] using congr_fun huv (e sa)
  intro Q; refine ⟨WithLp.toLp 2 (M⁻¹.mulVec (Q ∘ e.symm)), ?_⟩
  have hmul : (M * M⁻¹).mulVec (Q ∘ e.symm) = Q ∘ e.symm := by
    rw [Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hUnit), Matrix.one_mulVec]
  rw [linApprox_def]; ext sa; have key := congr_fun hmul (e sa)
  rw [← Matrix.mulVec_mulVec] at key
  simpa [M, Matrix.submatrix_apply, Matrix.mulVec, dotProduct] using key
/-- When $d = |\mathcal{S}||\mathcal{A}|$ and $\Phi$ has full column rank, for every $(s, a)$
there exists $\theta \in \Theta_{s, a}$ with $\phi(s, a)^\top \theta > 0$. -/
theorem exists_mem_otherFeatureOrthogonal_pos (hd : d = Fintype.card S * Fintype.card A)
    {Φ : Matrix (S × A) (Fin d) ℝ} (hRank : HasFullColumnRank Φ) (sa : S × A) :
    ∃ θ ∈ otherFeatureOrthogonal Φ sa, 0 < linApprox Φ θ sa := by
  classical
  obtain ⟨θ, hθ⟩ := surjective_linApprox_of_card_eq hd hRank (Pi.single sa (1 : ℝ))
  exact ⟨θ, mem_otherFeatureOrthogonal_iff.mpr fun sa' hsa' ↦ by rw [hθ, Pi.single_eq_of_ne hsa'],
    by rw [hθ, Pi.single_eq_same]; exact one_pos⟩
/-- Pointwise bound implied by the negative drift condition when $\mu(s) > 0$. -/
theorem gamma_sq_lt_half_policy_of_negativeDriftCondition [Nonempty A]
    (hd : d = Fintype.card S * Fintype.card A) {Φ : Matrix (S × A) (Fin d) ℝ}
    (hRank : HasFullColumnRank Φ) {μ : S → ℝ} {π_b : Matrix S A ℝ} {γ : ℝ}
    (hDrift : NegativeDriftCondition Φ μ π_b γ) {s : S} (hμs : 0 < μ s) (a : A) :
    γ ^ 2 < π_b s a / 2 := by
  classical
  obtain ⟨θ, hθ_orth, hθ_pos⟩ := exists_mem_otherFeatureOrthogonal_pos hd hRank (s, a)
  have hθ_zero := mem_otherFeatureOrthogonal_iff.mp hθ_orth
  have hθ_ne : θ ≠ 0 := fun h0 ↦ by simp [h0] at hθ_pos
  have hmax_eq : maxActionQ (linApprox Φ θ) s = linApprox Φ θ (s, a) := by
    refine le_antisymm (maxActionQ_le_iff.mpr fun a' ↦ ?_) (apply_le_maxActionQ _ s a)
    by_cases ha' : a' = a; · subst ha'; exact le_rfl
    rw [hθ_zero (s, a') fun h ↦ ha' (Prod.mk.inj h).2]; exact hθ_pos.le
  have hmax_ne (s' : S) (hs' : s' ≠ s) : maxActionQ (linApprox Φ θ) s' = 0 := by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have h0 (a' : A) := hθ_zero (s', a') fun h ↦ hs' (Prod.mk.inj h).1
    exact le_antisymm (maxActionQ_le_iff.mpr fun a' ↦ (h0 a').le)
      ((h0 a₀).symm.le.trans (apply_le_maxActionQ _ s' a₀))
  have hlhs : ∑ s' : S, μ s' * (maxActionQ (linApprox Φ θ) s') ^ 2 =
      μ s * (linApprox Φ θ (s, a)) ^ 2 := by
    rw [Fintype.sum_eq_single s fun s' hs' ↦ by rw [hmax_ne s' hs', sq, mul_zero, mul_zero],
      hmax_eq]
  have hrhs : weightedDNormSq μ π_b (linApprox Φ θ) =
      μ s * π_b s a * (linApprox Φ θ (s, a)) ^ 2 := by
    rw [congr_fun (weightedDNormSq_def μ π_b) (linApprox Φ θ), Fintype.sum_eq_single (s, a)
      fun sa' hsa' ↦ by rw [hθ_zero sa' hsa', sq, mul_zero, mul_zero], saStationaryWeight_apply]
  have hineq := hDrift θ hθ_ne; rw [hlhs, hrhs] at hineq
  have := mul_pos hμs (sq_pos_of_pos hθ_pos); nlinarith
/-- Infeasibility of the strong negative drift condition when $d = |\mathcal{S}||\mathcal{A}|$
and $\gamma \ge 1 / \sqrt{2|\mathcal{A}|}$. -/
theorem not_negativeDriftCondition_of_card_eq [Nonempty A]
    (hd : d = Fintype.card S * Fintype.card A) {Φ : Matrix (S × A) (Fin d) ℝ}
    (hRank : HasFullColumnRank Φ) {μ : S → ℝ} (hμ : IsProbDist μ) {π_b : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π_b) {γ : ℝ} (hγ : 1 / √(2 * (Fintype.card A : ℝ)) ≤ γ) :
    ¬ NegativeDriftCondition Φ μ π_b γ := by
  intro hDrift; obtain ⟨s, hμs⟩ : ∃ s : S, 0 < μ s := by
    by_contra! hle
    have := Finset.sum_eq_zero (s := Finset.univ) fun s _ ↦ le_antisymm (hle s) (hμ.nonneg s)
    linarith [hμ.sum_eq_one]
  have hsum_lt : ∑ _a : A, (2 * γ ^ 2) < ∑ a : A, π_b s a :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ by
      linarith [gamma_sq_lt_half_policy_of_negativeDriftCondition hd hRank hDrift hμs a]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hπ.row_sum s] at hsum_lt
  have h2A_pos : 0 < 2 * (Fintype.card A : ℝ) :=
    mul_pos two_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have hsq_ge := pow_le_pow_left₀ (div_pos one_pos (Real.sqrt_pos.mpr h2A_pos)).le hγ 2
  rw [div_pow, one_pow, Real.sq_sqrt h2A_pos.le] at hsq_ge
  have hmul := mul_le_mul_of_nonneg_left hsq_ge h2A_pos.le
  rw [mul_one_div_cancel (ne_of_gt h2A_pos)] at hmul; linarith
/-- Specialization of negative-drift infeasibility to the stationary distribution $\mu$. -/
theorem not_negativeDriftCondition_stationaryDist_of_card_eq [DecidableEq S] [Nonempty S]
    [Nonempty A] (hd : d = Fintype.card S * Fintype.card A) {Φ : Matrix (S × A) (Fin d) ℝ}
    (hRank : HasFullColumnRank Φ) {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ}
    (hP : IsMDPTransition P) (hMC : IsBehaviorPolicyMC P π_b) {γ : ℝ}
    (hγ : 1 / √(2 * (Fintype.card A : ℝ)) ≤ γ) :
    ¬ NegativeDriftCondition Φ (stationaryDist P π_b hP hMC) π_b γ :=
  not_negativeDriftCondition_of_card_eq hd hRank (isProbDist_stationaryDist hP hMC)
    hMC.isStochasticMatrix hγ
end NegativeDrift

/-! ### Part 2: Modified Bellman Equation with Regularization Parameter $\eta$ -/
section ModifiedBellman
variable [Fintype S] [Fintype A]
private theorem weightDiagMatrix_inv_eq [DecidableEq (S × A)] {μ : S → ℝ} {π_b : Matrix S A ℝ}
    (hW : ∀ sa : S × A, saStationaryWeight μ π_b sa ≠ 0) :
    (weightDiagMatrix μ π_b)⁻¹ = Matrix.diagonal fun sa ↦ (saStationaryWeight μ π_b sa)⁻¹ := by
  apply Matrix.inv_eq_right_inv; rw [weightDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext sa; exact mul_inv_cancel₀ (hW sa)
variable [Nonempty A]
section ModifiedBellmanDefs
variable (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ η : ℝ) (μ : S → ℝ) (π_b : Matrix S A ℝ)
/-- Modified Bellman equation $(I + \eta D^{-1}) Q = \mathcal{H}(Q)$ with parameter $\eta$. -/
def IsModifiedBellmanFixedPt [DecidableEq (S × A)] (Q : S × A → ℝ) : Prop :=
  ((1 : Matrix (S × A) (S × A) ℝ) + η • (weightDiagMatrix μ π_b)⁻¹).mulVec Q = bellmanOp P R γ Q
theorem isModifiedBellmanFixedPt_def [DecidableEq (S × A)] (Q : S × A → ℝ) :
    IsModifiedBellmanFixedPt P R γ η μ π_b Q =
      (((1 : Matrix (S × A) (S × A) ℝ) + η • (weightDiagMatrix μ π_b)⁻¹).mulVec Q =
        bellmanOp P R γ Q) := by rfl
/-- Resolved modified Bellman operator $Q \mapsto (I + \eta D^{-1})^{-1} \mathcal{H}(Q)$. -/
def modifiedBellmanOp (Q : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ (1 + η / saStationaryWeight μ π_b sa)⁻¹ * bellmanOp P R γ Q sa
theorem modifiedBellmanOp_def (Q : S × A → ℝ) : modifiedBellmanOp P R γ η μ π_b Q =
    fun sa ↦ (1 + η / saStationaryWeight μ π_b sa)⁻¹ * bellmanOp P R γ Q sa := by rfl
@[simp, grind =] theorem modifiedBellmanOp_apply (Q : S × A → ℝ) (sa : S × A) :
    modifiedBellmanOp P R γ η μ π_b Q sa =
      (1 + η / saStationaryWeight μ π_b sa)⁻¹ * bellmanOp P R γ Q sa := by rfl
end ModifiedBellmanDefs
section ModifiedBellmanProps
variable {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ η : ℝ} {μ : S → ℝ} {π_b : Matrix S A ℝ}
@[simp, grind =] theorem isModifiedBellmanFixedPt_iff [DecidableEq (S × A)] {Q : S × A → ℝ} :
    IsModifiedBellmanFixedPt P R γ η μ π_b Q ↔
      ((1 : Matrix (S × A) (S × A) ℝ) + η • (weightDiagMatrix μ π_b)⁻¹).mulVec Q =
        bellmanOp P R γ Q := by rfl
/-- Coordinatewise characterization $(1 + \eta / d(s, a)) Q(s, a) = (\mathcal{H} Q)(s, a)$ of the
modified Bellman equation whenever all stationary weights $d(s, a)$ are nonzero. -/
theorem isModifiedBellmanFixedPt_iff_forall_apply [DecidableEq (S × A)]
    (hW : ∀ sa : S × A, saStationaryWeight μ π_b sa ≠ 0) {Q : S × A → ℝ} :
    IsModifiedBellmanFixedPt P R γ η μ π_b Q ↔
      ∀ sa : S × A, (1 + η / saStationaryWeight μ π_b sa) * Q sa = bellmanOp P R γ Q sa := by
  rw [isModifiedBellmanFixedPt_iff, weightDiagMatrix_inv_eq hW, funext_iff]
  refine forall_congr' fun sa ↦ ?_
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    Matrix.mulVec_diagonal]; simp [div_eq_mul_inv, add_mul, mul_assoc]
theorem IsModifiedBellmanFixedPt.apply_eq [DecidableEq (S × A)]
    (hW : ∀ sa : S × A, saStationaryWeight μ π_b sa ≠ 0) {Q : S × A → ℝ}
    (hQ : IsModifiedBellmanFixedPt P R γ η μ π_b Q) (sa : S × A) :
    (1 + η / saStationaryWeight μ π_b sa) * Q sa = bellmanOp P R γ Q sa :=
  (isModifiedBellmanFixedPt_iff_forall_apply hW).mp hQ sa
/-- Under uniform exploration $d(s, a) = 1 / |\mathcal{S} \times \mathcal{A}|$, the modified
Bellman equation is equivalent to a Bellman equation with scaled reward and discount. -/
theorem isModifiedBellmanFixedPt_uniform_iff [Nonempty S] [DecidableEq (S × A)] (hη : 0 ≤ η)
    (hUnif : saStationaryWeight μ π_b = fun _ ↦ 1 / (Fintype.card (S × A) : ℝ)) {Q : S × A → ℝ} :
    IsModifiedBellmanFixedPt P R γ η μ π_b Q ↔
      Q = bellmanOp P ((1 / (1 + η * (Fintype.card (S × A) : ℝ))) • R)
        (γ / (1 + η * (Fintype.card (S × A) : ℝ))) Q := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (S × A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hW : ∀ sa : S × A, saStationaryWeight μ π_b sa ≠ 0 := fun sa ↦ by
    rw [congr_fun hUnif sa]; exact ne_of_gt (div_pos one_pos hcard_pos)
  have hden_ne : 1 + η * (Fintype.card (S × A) : ℝ) ≠ 0 := ne_of_gt (by positivity)
  rw [isModifiedBellmanFixedPt_iff_forall_apply hW, funext_iff]; refine forall_congr' fun sa ↦ ?_
  rw [congr_fun hUnif sa, one_div (Fintype.card (S × A) : ℝ), div_inv_eq_mul, bellmanOp_apply,
    bellmanOp_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun h ↦ mul_left_cancel₀ hden_ne (h.trans (by field_simp [hden_ne])),
    fun h ↦ by rw [h]; field_simp [hden_ne]⟩
/-- Coordinatewise uniform-exploration form of the modified Bellman equation with
$|\mathcal{S}||\mathcal{A}|$. -/
theorem isModifiedBellmanFixedPt_uniform_iff_forall [Nonempty S] [DecidableEq (S × A)]
    (hη : 0 ≤ η) (hUnif : saStationaryWeight μ π_b = fun _ ↦ 1 / (Fintype.card (S × A) : ℝ))
    {Q : S × A → ℝ} : IsModifiedBellmanFixedPt P R γ η μ π_b Q ↔ ∀ sa : S × A,
      Q sa = (1 / (1 + η * ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)))) * R sa +
        (γ / (1 + η * ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)))) *
          ∑ s' : S, P sa.2 sa.1 s' * maxActionQ Q s' := by
  rw [isModifiedBellmanFixedPt_uniform_iff hη hUnif, funext_iff]
  exact forall_congr' fun sa ↦ by simp [bellmanOp_apply, Fintype.card_prod, Nat.cast_mul]
theorem contractingWith_modifiedBellmanOp (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hη : 0 ≤ η) (hW : ∀ sa : S × A, 0 < saStationaryWeight μ π_b sa) :
    ContractingWith ⟨γ, hγ₀⟩ (modifiedBellmanOp P R γ η μ π_b) := by
  refine ⟨hγ₁, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩; rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun sa ↦ ?_
  have hd : 0 ≤ η / saStationaryWeight μ π_b sa := div_nonneg hη (hW sa).le
  rw [Real.norm_eq_abs, Pi.sub_apply, modifiedBellmanOp_apply, modifiedBellmanOp_apply,
    ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact (mul_le_mul (inv_le_one_of_one_le₀ (by linarith))
    (abs_apply_le_norm_pi (bellmanOp P R γ Q₁ - bellmanOp P R γ Q₂) sa) (abs_nonneg _)
    zero_le_one).trans (by rw [one_mul]; exact norm_bellmanOp_sub_le hP hγ₀ Q₁ Q₂)
end ModifiedBellmanProps
section ModifiedBellmanOptDef
variable (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ η : ℝ) (μ : S → ℝ) (π_b : Matrix S A ℝ)
  (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 ≤ η)
  (hW : ∀ sa : S × A, 0 < saStationaryWeight μ π_b sa)
/-- Unique solution $Q_\eta^*$ of $(I + \eta D^{-1}) Q = \mathcal{H}(Q)$. -/
def modifiedBellmanOptimalQ : S × A → ℝ := (contractingWith_modifiedBellmanOp hP hγ₀ hγ₁ hη hW
  ).efixedPoint (modifiedBellmanOp P R γ η μ π_b) 0 (edist_ne_top _ _)
theorem modifiedBellmanOptimalQ_def : modifiedBellmanOptimalQ P R γ η μ π_b hP hγ₀ hγ₁ hη hW =
    (contractingWith_modifiedBellmanOp hP hγ₀ hγ₁ hη hW).efixedPoint
      (modifiedBellmanOp P R γ η μ π_b) 0 (edist_ne_top _ _) := by rfl
end ModifiedBellmanOptDef
section ModifiedBellmanUnique
variable {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ η : ℝ} {μ : S → ℝ} {π_b : Matrix S A ℝ}
private theorem modifiedBellmanOp_eq_iff [DecidableEq (S × A)] (hη : 0 ≤ η)
    (hW : ∀ sa : S × A, 0 < saStationaryWeight μ π_b sa) {Q : S × A → ℝ} :
    modifiedBellmanOp P R γ η μ π_b Q = Q ↔ IsModifiedBellmanFixedPt P R γ η μ π_b Q := by
  rw [isModifiedBellmanFixedPt_iff_forall_apply fun sa ↦ ne_of_gt (hW sa), funext_iff]
  refine forall_congr' fun sa ↦ ?_; rw [modifiedBellmanOp_apply]
  have hd_ne := ne_of_gt (add_pos_of_pos_of_nonneg one_pos (div_nonneg hη (hW sa).le))
  exact ⟨fun h ↦ by rw [← h, mul_inv_cancel_left₀ hd_ne],
    fun h ↦ by rw [← h, inv_mul_cancel_left₀ hd_ne]⟩
theorem isModifiedBellmanFixedPt_modifiedBellmanOptimalQ [DecidableEq (S × A)]
    (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 ≤ η)
    (hW : ∀ sa : S × A, 0 < saStationaryWeight μ π_b sa) :
    IsModifiedBellmanFixedPt P R γ η μ π_b
      (modifiedBellmanOptimalQ P R γ η μ π_b hP hγ₀ hγ₁ hη hW) :=
  (modifiedBellmanOp_eq_iff hη hW).mp <|
    (contractingWith_modifiedBellmanOp hP hγ₀ hγ₁ hη hW).efixedPoint_isFixedPt (edist_ne_top _ _)
theorem eq_modifiedBellmanOptimalQ_of_isModifiedBellmanFixedPt [DecidableEq (S × A)]
    (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 ≤ η)
    (hW : ∀ sa : S × A, 0 < saStationaryWeight μ π_b sa) {Q : S × A → ℝ}
    (hQ : IsModifiedBellmanFixedPt P R γ η μ π_b Q) :
    Q = modifiedBellmanOptimalQ P R γ η μ π_b hP hγ₀ hγ₁ hη hW := by
  let hC := contractingWith_modifiedBellmanOp (R := R) hP hγ₀ hγ₁ hη hW
  exact hC.fixedPoint_unique' ((modifiedBellmanOp_eq_iff hη hW).mpr hQ)
    (hC.efixedPoint_isFixedPt (edist_ne_top _ _))
theorem existsUnique_isModifiedBellmanFixedPt [DecidableEq (S × A)] (hP : IsMDPTransition P)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 ≤ η)
    (hW : ∀ sa : S × A, 0 < saStationaryWeight μ π_b sa) :
    ∃! Q : S × A → ℝ, IsModifiedBellmanFixedPt P R γ η μ π_b Q :=
  ⟨modifiedBellmanOptimalQ P R γ η μ π_b hP hγ₀ hγ₁ hη hW,
    isModifiedBellmanFixedPt_modifiedBellmanOptimalQ hP hγ₀ hγ₁ hη hW,
    fun _ hQ ↦ eq_modifiedBellmanOptimalQ_of_isModifiedBellmanFixedPt hP hγ₀ hγ₁ hη hW hQ⟩
/-- Under uniform exploration, $Q_\eta^*$ coincides with the optimal $Q$-function of the MDP
with scaled reward and discount factor. -/
theorem modifiedBellmanOptimalQ_uniform_eq_optimalQ [Nonempty S] (hP : IsMDPTransition P)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 ≤ η) (hW : ∀ sa : S × A, 0 < saStationaryWeight μ π_b sa)
    (hUnif : saStationaryWeight μ π_b = fun _ ↦ 1 / (Fintype.card (S × A) : ℝ)) :
    modifiedBellmanOptimalQ P R γ η μ π_b hP hγ₀ hγ₁ hη hW =
      optimalQ P ((1 / (1 + η * (Fintype.card (S × A) : ℝ))) • R)
        (γ / (1 + η * (Fintype.card (S × A) : ℝ))) hP (div_nonneg hγ₀ (by positivity))
        ((div_lt_iff₀ (by positivity)).mpr (by
          have : 0 ≤ η * (Fintype.card (S × A) : ℝ) := mul_nonneg hη (Nat.cast_nonneg _)
          linarith)) := by
  classical
  exact eq_optimalQ_of_bellmanOp_eq hP _ _ ((isModifiedBellmanFixedPt_uniform_iff hη hUnif).mp
    (isModifiedBellmanFixedPt_modifiedBellmanOptimalQ hP hγ₀ hγ₁ hη hW)).symm
/-- Whenever $\eta \ne 0$, all stationary weights are nonzero, and $\mathcal{R} \ne 0$, $Q^*$ is
not a solution of the modified Bellman equation. -/
theorem not_isModifiedBellmanFixedPt_optimalQ [DecidableEq (S × A)] (hP : IsMDPTransition P)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : η ≠ 0)
    (hW : ∀ sa : S × A, saStationaryWeight μ π_b sa ≠ 0) (hR : R ≠ 0) :
    ¬ IsModifiedBellmanFixedPt P R γ η μ π_b (optimalQ P R γ hP hγ₀ hγ₁) := by
  intro hMod; set Qstar := optimalQ P R γ hP hγ₀ hγ₁
  have hQ0 : Qstar = 0 := funext fun sa ↦ by
    have h1 := hMod.apply_eq hW sa
    have h2 := congr_fun (bellmanOp_optimalQ (R := R) hP hγ₀ hγ₁) sa
    change (1 + η / saStationaryWeight μ π_b sa) * Qstar sa = bellmanOp P R γ Qstar sa at h1
    change bellmanOp P R γ Qstar sa = Qstar sa at h2
    exact (mul_eq_zero.mp (by linarith : (η / saStationaryWeight μ π_b sa) * Qstar sa = 0)
      ).resolve_left (div_ne_zero hη (hW sa))
  apply hR; ext sa; have h2 := congr_fun (bellmanOp_optimalQ (R := R) hP hγ₀ hγ₁) sa
  change bellmanOp P R γ Qstar sa = Qstar sa at h2; rw [hQ0] at h2
  simpa [bellmanOp_apply] using h2
/-- Strict discrepancy between $Q_\eta^*$ and $Q^*$ when $\eta > 0$ and $\mathcal{R} \ne 0$. -/
theorem modifiedBellmanOptimalQ_ne_optimalQ (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hη : 0 < η) (hW : ∀ sa : S × A, 0 < saStationaryWeight μ π_b sa) (hR : R ≠ 0) :
    modifiedBellmanOptimalQ P R γ η μ π_b hP hγ₀ hγ₁ hη.le hW ≠ optimalQ P R γ hP hγ₀ hγ₁ := by
  classical
  exact fun hEq ↦ not_isModifiedBellmanFixedPt_optimalQ hP hγ₀ hγ₁ hη.ne'
    (fun sa ↦ (hW sa).ne') hR
    (hEq ▸ isModifiedBellmanFixedPt_modifiedBellmanOptimalQ hP hγ₀ hγ₁ hη.le hW)
end ModifiedBellmanUnique
end ModifiedBellman

/-! ### Part 3: Coupled $Q$-Learning Limit System and Error Analysis -/
/-- Asymptotic bias term $\mathcal{E}_\sigma = \frac{1 - \sigma}{\sigma} \frac{\gamma}{(1 -
\gamma)^2}$ in the coupled $Q$-learning performance bound. -/
def coupledBiasError (σ γ : ℝ) : ℝ := ((1 - σ) / σ) * (γ / (1 - γ) ^ 2)
theorem coupledBiasError_def (σ γ : ℝ) :
    coupledBiasError σ γ = ((1 - σ) / σ) * (γ / (1 - γ) ^ 2) := by rfl
/-- Canonical tabular identity feature matrix $\Phi = I_{|\mathcal{S} \times \mathcal{A}|}$ via
$e : \mathcal{S} \times \mathcal{A} \simeq \mathrm{Fin}\,d$. -/
def tabularFeatureMatrix {d : ℕ} (e : S × A ≃ Fin d) : Matrix (S × A) (Fin d) ℝ :=
  Matrix.of fun sa i ↦ if e sa = i then 1 else 0
theorem tabularFeatureMatrix_def {d : ℕ} (e : S × A ≃ Fin d) :
    tabularFeatureMatrix e = Matrix.of fun sa i ↦ if e sa = i then 1 else 0 := by rfl
@[simp, grind =] theorem tabularFeatureMatrix_apply {d : ℕ} (e : S × A ≃ Fin d) (sa : S × A)
    (i : Fin d) : tabularFeatureMatrix e sa i = if e sa = i then 1 else 0 := by rfl
theorem linApprox_tabularFeatureMatrix {d : ℕ} (e : S × A ≃ Fin d)
    (θ : EuclideanSpace ℝ (Fin d)) (sa : S × A) :
    linApprox (tabularFeatureMatrix e) θ sa = θ.ofLp (e sa) := by
  rw [linApprox_apply]; simp [tabularFeatureMatrix_apply]
theorem norm_featureVec_tabularFeatureMatrix {d : ℕ} (e : S × A ≃ Fin d) (sa : S × A) :
    ‖featureVec (tabularFeatureMatrix e) sa‖ = 1 := by
  have hsq : ‖featureVec (tabularFeatureMatrix e) sa‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, featureVec_ofLp]; simp [tabularFeatureMatrix_apply]
  nlinarith [norm_nonneg (featureVec (tabularFeatureMatrix e) sa)]

section CoupledQLearning
variable [Fintype S] [Fintype A] {d : ℕ}
/-- Limit-point equations $u^* = \Phi^\top D \mathcal{H}(\Phi u^*)$ and
$v^* = (\Phi^\top D \Phi)^{-1} u^*$ of coupled $Q$-learning. -/
def IsCoupledQLimit [Nonempty A] (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ)
    (Φ : Matrix (S × A) (Fin d) ℝ) (μ : S → ℝ) (π_b : Matrix S A ℝ)
    (uStar vStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  uStar = gramRhs Φ μ π_b (bellmanOp P R γ (linApprox Φ uStar)) ∧
    vStar = WithLp.toLp 2 ((gramMatrix Φ μ π_b)⁻¹.mulVec uStar.ofLp)
theorem isCoupledQLimit_def [Nonempty A] (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ)
    (Φ : Matrix (S × A) (Fin d) ℝ) (μ : S → ℝ) (π_b : Matrix S A ℝ)
    (uStar vStar : EuclideanSpace ℝ (Fin d)) : IsCoupledQLimit P R γ Φ μ π_b uStar vStar =
      (uStar = gramRhs Φ μ π_b (bellmanOp P R γ (linApprox Φ uStar)) ∧
        vStar = WithLp.toLp 2 ((gramMatrix Φ μ π_b)⁻¹.mulVec uStar.ofLp)) := by rfl
@[simp, grind =] theorem isCoupledQLimit_iff [Nonempty A] {P : A → Matrix S S ℝ} {R : S × A → ℝ}
    {γ : ℝ} {Φ : Matrix (S × A) (Fin d) ℝ} {μ : S → ℝ} {π_b : Matrix S A ℝ}
    {uStar vStar : EuclideanSpace ℝ (Fin d)} : IsCoupledQLimit P R γ Φ μ π_b uStar vStar ↔
      uStar = gramRhs Φ μ π_b (bellmanOp P R γ (linApprox Φ uStar)) ∧
        vStar = WithLp.toLp 2 ((gramMatrix Φ μ π_b)⁻¹.mulVec uStar.ofLp) := by rfl
private theorem norm_linApprox_le_of_norm_featureVec_le_one {Φ : Matrix (S × A) (Fin d) ℝ}
    (hΦ : ∀ sa : S × A, ‖featureVec Φ sa‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖linApprox Φ θ‖ ≤ ‖θ‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg θ)).mpr fun sa ↦ by
  rw [Real.norm_eq_abs, linApprox_apply_eq_inner]; exact (abs_real_inner_le_norm _ θ).trans
    ((mul_le_mul_of_nonneg_right (hΦ sa) (norm_nonneg θ)).trans_eq (one_mul _))
private theorem norm_gramRhs_le_norm {Φ : Matrix (S × A) (Fin d) ℝ} {μ : S → ℝ}
    {π_b : Matrix S A ℝ} (hμ : IsProbDist μ) (hπ : IsStochasticMatrix π_b)
    (hΦ : ∀ sa : S × A, ‖featureVec Φ sa‖ ≤ 1) (Q : S × A → ℝ) : ‖gramRhs Φ μ π_b Q‖ ≤ ‖Q‖ := by
  have hd := isProbDist_saStationaryWeight hμ hπ
  have hsum_eq : gramRhs Φ μ π_b Q =
      ∑ sa : S × A, (saStationaryWeight μ π_b sa * Q sa) • featureVec Φ sa :=
    WithLp.ofLp_injective 2 <| funext fun i ↦ by
      simp only [gramRhs_ofLp, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        featureVec_ofLp, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_eq]; refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun sa ↦ saStationaryWeight μ π_b sa * ‖Q‖ * 1) fun sa _ ↦
      ?_).trans_eq ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd.nonneg sa)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_apply_le_norm_pi Q sa) (hd.nonneg sa))
      (hΦ sa) (norm_nonneg _) (mul_nonneg (hd.nonneg sa) (norm_nonneg Q))
  · simp_rw [mul_one, ← Finset.sum_mul, hd.sum_eq_one, one_mul]
/-- Spectral trace bound: under $\|\phi(s, a)\|_2 \le 1$ and $\Phi^\top D \Phi = \sigma I_d$, we
have $d \sigma \le 1$ and hence $\sigma \le 1 / d$. -/
theorem sigma_le_one_div_dim [NeZero d] {Φ : Matrix (S × A) (Fin d) ℝ} {μ : S → ℝ}
    {π_b : Matrix S A ℝ} {σ : ℝ} (hμ : IsProbDist μ) (hπ : IsStochasticMatrix π_b)
    (hΦ : ∀ sa : S × A, ‖featureVec Φ sa‖ ≤ 1)
    (hG : gramMatrix Φ μ π_b = σ • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    (d : ℝ) * σ ≤ 1 ∧ σ ≤ 1 / (d : ℝ) := by
  have hd_prob := isProbDist_saStationaryWeight hμ hπ
  have hsq_le (sa : S × A) : ∑ i : Fin d, (Φ sa i) ^ 2 ≤ 1 := by
    have heq : ∑ i : Fin d, (Φ sa i) ^ 2 = ‖featureVec Φ sa‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, featureVec_ofLp]; exact Finset.sum_congr rfl fun _ _ ↦ sq _
    nlinarith [norm_nonneg (featureVec Φ sa), hΦ sa]
  have htrace : (d : ℝ) * σ =
      ∑ sa : S × A, saStationaryWeight μ π_b sa * ∑ i : Fin d, (Φ sa i) ^ 2 := by
    rw [show (d : ℝ) * σ = ∑ i : Fin d, gramMatrix Φ μ π_b i i by rw [hG]; simp]
    simp only [gramMatrix_apply]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun sa _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdσ : (d : ℝ) * σ ≤ 1 := htrace.trans_le <| (Finset.sum_le_sum fun sa _ ↦
    mul_le_mul_of_nonneg_left (hsq_le sa) (hd_prob.nonneg sa)).trans_eq
      (by simp_rw [mul_one]; exact hd_prob.sum_eq_one)
  exact ⟨hdσ, (le_div_iff₀' (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d)))).mpr hdσ⟩
theorem sigma_le_one [NeZero d] {Φ : Matrix (S × A) (Fin d) ℝ} {μ : S → ℝ} {π_b : Matrix S A ℝ}
    {σ : ℝ} (hμ : IsProbDist μ) (hπ : IsStochasticMatrix π_b)
    (hΦ : ∀ sa : S × A, ‖featureVec Φ sa‖ ≤ 1)
    (hG : gramMatrix Φ μ π_b = σ • (1 : Matrix (Fin d) (Fin d) ℝ)) : σ ≤ 1 :=
  (sigma_le_one_div_dim hμ hπ hΦ hG).2.trans (div_le_one_of_le₀
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)) (by positivity))
private theorem smul_one_inv_eq {σ : ℝ} (hσ : σ ≠ 0) :
    (σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = σ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hσ, one_smul]
private theorem projParam_eq_inv_smul_gramRhs {Φ : Matrix (S × A) (Fin d) ℝ} {μ : S → ℝ}
    {π_b : Matrix S A ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (hG : gramMatrix Φ μ π_b = σ • (1 : Matrix (Fin d) (Fin d) ℝ)) (Q : S × A → ℝ) :
    projParam Φ μ π_b Q = σ⁻¹ • gramRhs Φ μ π_b Q := WithLp.ofLp_injective 2 <| by
  rw [projParam_ofLp, hG, smul_one_inv_eq hσ, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
private theorem projW_sub (Φ : Matrix (S × A) (Fin d) ℝ) (μ : S → ℝ) (π_b : Matrix S A ℝ)
    (Q₁ Q₂ : S × A → ℝ) : projW Φ μ π_b (Q₁ - Q₂) = projW Φ μ π_b Q₁ - projW Φ μ π_b Q₂ := by
  have hp : projParam Φ μ π_b (Q₁ - Q₂) = projParam Φ μ π_b Q₁ - projParam Φ μ π_b Q₂ :=
    WithLp.ofLp_injective 2 <| by rw [WithLp.ofLp_sub, projParam_ofLp, projParam_ofLp,
      projParam_ofLp, gramRhs_sub, WithLp.ofLp_sub, Matrix.mulVec_sub]
  rw [projW_def, hp, linApprox_sub, ← projW_def, ← projW_def]
private theorem norm_projW_le_inv_sigma_mul {Φ : Matrix (S × A) (Fin d) ℝ} {μ : S → ℝ}
    {π_b : Matrix S A ℝ} {σ : ℝ} (hμ : IsProbDist μ) (hπ : IsStochasticMatrix π_b)
    (hΦ : ∀ sa : S × A, ‖featureVec Φ sa‖ ≤ 1) (hσ : 0 < σ)
    (hG : gramMatrix Φ μ π_b = σ • (1 : Matrix (Fin d) (Fin d) ℝ)) (Q : S × A → ℝ) :
    ‖projW Φ μ π_b Q‖ ≤ (1 / σ) * ‖Q‖ := by
  rw [projW_def, projParam_eq_inv_smul_gramRhs hσ.ne' hG, linApprox_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hσ.le), one_div]
  exact mul_le_mul_of_nonneg_left
    ((norm_linApprox_le_of_norm_featureVec_le_one hΦ _).trans (norm_gramRhs_le_norm hμ hπ hΦ Q))
    (inv_nonneg.mpr hσ.le)

section CoupledFixedPt
variable [Nonempty A]
section CoupledDefs
variable (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ) (Φ : Matrix (S × A) (Fin d) ℝ)
  (μ : S → ℝ) (π_b : Matrix S A ℝ)
/-- Fast-timescale operator $u \mapsto \Phi^\top D \mathcal{H}(\Phi u)$ of coupled
$Q$-learning. -/
def coupledFastOp (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gramRhs Φ μ π_b (bellmanOp P R γ (linApprox Φ u))
theorem coupledFastOp_def (u : EuclideanSpace ℝ (Fin d)) :
    coupledFastOp P R γ Φ μ π_b u = gramRhs Φ μ π_b (bellmanOp P R γ (linApprox Φ u)) := by rfl
end CoupledDefs
theorem contractingWith_coupledFastOp {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    {Φ : Matrix (S × A) (Fin d) ℝ} {μ : S → ℝ} {π_b : Matrix S A ℝ} (hP : IsMDPTransition P)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hμ : IsProbDist μ) (hπ : IsStochasticMatrix π_b)
    (hΦ : ∀ sa : S × A, ‖featureVec Φ sa‖ ≤ 1) :
    ContractingWith ⟨γ, hγ₀⟩ (coupledFastOp P R γ Φ μ π_b) := by
  refine ⟨hγ₁, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, coupledFastOp_def, coupledFastOp_def, ← gramRhs_sub]
  change _ ≤ γ * ‖u₁ - u₂‖
  refine (norm_gramRhs_le_norm hμ hπ hΦ _).trans ((norm_bellmanOp_sub_le hP hγ₀ _ _).trans ?_)
  rw [← linApprox_sub]
  exact mul_le_mul_of_nonneg_left (norm_linApprox_le_of_norm_featureVec_le_one hΦ _) hγ₀
section CoupledLimits
variable (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ) (Φ : Matrix (S × A) (Fin d) ℝ)
  (μ : S → ℝ) (π_b : Matrix S A ℝ) (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
  (hμ : IsProbDist μ) (hπ : IsStochasticMatrix π_b) (hΦ : ∀ sa : S × A, ‖featureVec Φ sa‖ ≤ 1)
/-- Unique fast-timescale limit point $u^*$ of coupled $Q$-learning. -/
def coupledFastLimit : EuclideanSpace ℝ (Fin d) := (contractingWith_coupledFastOp (R := R) hP hγ₀
  hγ₁ hμ hπ hΦ).efixedPoint (coupledFastOp P R γ Φ μ π_b) 0 (edist_ne_top _ _)
theorem coupledFastLimit_def : coupledFastLimit P R γ Φ μ π_b hP hγ₀ hγ₁ hμ hπ hΦ =
    (contractingWith_coupledFastOp (R := R) hP hγ₀ hγ₁ hμ hπ hΦ).efixedPoint
      (coupledFastOp P R γ Φ μ π_b) 0 (edist_ne_top _ _) := by rfl
/-- Unique slow-timescale limit $v^* = (\Phi^\top D \Phi)^{-1} u^*$ of coupled $Q$-learning. -/
def coupledSlowLimit : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((gramMatrix Φ μ π_b)⁻¹.mulVec
  (coupledFastLimit P R γ Φ μ π_b hP hγ₀ hγ₁ hμ hπ hΦ).ofLp)
theorem coupledSlowLimit_def : coupledSlowLimit P R γ Φ μ π_b hP hγ₀ hγ₁ hμ hπ hΦ =
    WithLp.toLp 2 ((gramMatrix Φ μ π_b)⁻¹.mulVec
      (coupledFastLimit P R γ Φ μ π_b hP hγ₀ hγ₁ hμ hπ hΦ).ofLp) := by rfl
end CoupledLimits
section CoupledResults
variable {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ} {Φ : Matrix (S × A) (Fin d) ℝ}
  {μ : S → ℝ} {π_b : Matrix S A ℝ}
theorem isCoupledQLimit_coupledLimit (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hμ : IsProbDist μ) (hπ : IsStochasticMatrix π_b) (hΦ : ∀ sa : S × A, ‖featureVec Φ sa‖ ≤ 1) :
    IsCoupledQLimit P R γ Φ μ π_b (coupledFastLimit P R γ Φ μ π_b hP hγ₀ hγ₁ hμ hπ hΦ)
      (coupledSlowLimit P R γ Φ μ π_b hP hγ₀ hγ₁ hμ hπ hΦ) :=
  ⟨((contractingWith_coupledFastOp (R := R) hP hγ₀ hγ₁ hμ hπ hΦ).efixedPoint_isFixedPt
      (edist_ne_top _ _)).symm, rfl⟩
/-- Existence and uniqueness of $(u^*, v^*)$ under $\|\phi(s, a)\|_2 \le 1$ and $\gamma < 1$. -/
theorem existsUnique_isCoupledQLimit (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hμ : IsProbDist μ) (hπ : IsStochasticMatrix π_b) (hΦ : ∀ sa : S × A, ‖featureVec Φ sa‖ ≤ 1) :
    ∃! uv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      IsCoupledQLimit P R γ Φ μ π_b uv.1 uv.2 := by
  let hC := contractingWith_coupledFastOp (R := R) hP hγ₀ hγ₁ hμ hπ hΦ
  refine ⟨(coupledFastLimit P R γ Φ μ π_b hP hγ₀ hγ₁ hμ hπ hΦ,
      coupledSlowLimit P R γ Φ μ π_b hP hγ₀ hγ₁ hμ hπ hΦ),
    isCoupledQLimit_coupledLimit hP hγ₀ hγ₁ hμ hπ hΦ, fun ⟨u, v⟩ hLim ↦ ?_⟩
  rcases isCoupledQLimit_iff.mp hLim with ⟨hu, hv⟩
  have hu_eq : u = coupledFastLimit P R γ Φ μ π_b hP hγ₀ hγ₁ hμ hπ hΦ :=
    hC.fixedPoint_unique' hu.symm (hC.efixedPoint_isFixedPt (edist_ne_top _ _))
  subst hu_eq; exact Prod.ext rfl hv
/-- Performance bound $\|Q_{v^*} - Q^*\|_\infty \le \frac{1}{1 - \gamma} \|Q^* -
\mathrm{Proj}_{\mathcal{W}}(Q^*)\|_\infty + \mathcal{E}_\sigma$ for coupled $Q$-learning. -/
theorem carvalho_coupled_q_bound [NeZero d] {σ : ℝ} {uStar vStar : EuclideanSpace ℝ (Fin d)}
    (hP : IsMDPTransition P) (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hμ : IsProbDist μ) (hπ : IsStochasticMatrix π_b) (hΦ : ∀ sa : S × A, ‖featureVec Φ sa‖ ≤ 1)
    (hσ : 0 < σ) (hG : gramMatrix Φ μ π_b = σ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hLim : IsCoupledQLimit P R γ Φ μ π_b uStar vStar) :
    ‖linApprox Φ vStar - optimalQ P R γ hP hγ₀ hγ₁‖ ≤
      (1 / (1 - γ)) * ‖optimalQ P R γ hP hγ₀ hγ₁ - projW Φ μ π_b (optimalQ P R γ hP hγ₀ hγ₁)‖ +
        coupledBiasError σ γ := by
  set Qstar := optimalQ P R γ hP hγ₀ hγ₁; set Qv := linApprox Φ vStar
  rcases isCoupledQLimit_iff.mp hLim with ⟨hu, hv⟩; have hσ1 : σ ≤ 1 := sigma_le_one hμ hπ hΦ hG
  have hv_eq : vStar = σ⁻¹ • uStar := WithLp.ofLp_injective 2 <| by
    rw [hv, hG, smul_one_inv_eq hσ.ne', Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  have hu_eq : uStar = σ • vStar := by rw [hv_eq, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  have hQv_fp : Qv = projW Φ μ π_b (bellmanOp P R γ (σ • Qv)) := by
    rw [projW_def]; exact congr_arg (linApprox Φ) (by
      rw [projParam_eq_inv_smul_gramRhs hσ.ne' hG, ← linApprox_smul, ← hu_eq, ← hu, hv_eq])
  set t₁ := projW Φ μ π_b (bellmanOp P R γ (σ • Qv) - bellmanOp P R γ (σ • Qstar))
  set t₂ := projW Φ μ π_b (bellmanOp P R γ (σ • Qstar) - bellmanOp P R γ Qstar)
  have hdecomp : Qv - Qstar = t₁ + t₂ + (projW Φ μ π_b Qstar - Qstar) := by
    dsimp only [t₁, t₂]; rw [projW_sub, projW_sub, bellmanOp_optimalQ hP hγ₀ hγ₁, ← hQv_fp]; abel
  have hterm1 : ‖t₁‖ ≤ γ * ‖Qv - Qstar‖ := (norm_projW_le_inv_sigma_mul hμ hπ hΦ hσ hG _).trans
    ((mul_le_mul_of_nonneg_left (norm_bellmanOp_sub_le hP hγ₀ _ _) (by positivity)).trans_eq <|
      by rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]; field_simp [hσ.ne'])
  have hterm2 : ‖t₂‖ ≤ ((1 - σ) / σ) * (γ / (1 - γ)) := by
    have hQstar_le : ‖Qstar‖ ≤ 1 / (1 - γ) :=
      truncRadius_def γ ▸ norm_optimalQ_le_truncRadius hP hR hγ₀ hγ₁
    refine (norm_projW_le_inv_sigma_mul hμ hπ hΦ hσ hG _).trans
      ((mul_le_mul_of_nonneg_left (norm_bellmanOp_sub_le hP hγ₀ _ _) (by positivity)).trans ?_)
    rw [show σ • Qstar - Qstar = (σ - 1) • Qstar by ext sa; simp [sub_mul], norm_smul,
      Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    exact ((le_of_eq (by ring : (1 / σ) * (γ * (-(σ - 1) * ‖Qstar‖)) =
      ((1 - σ) / σ) * γ * ‖Qstar‖)).trans (mul_le_mul_of_nonneg_left hQstar_le
      (mul_nonneg (div_nonneg (by linarith) hσ.le) hγ₀))).trans_eq (by ring)
  have ha := norm_add_le (t₁ + t₂) (projW Φ μ π_b Qstar - Qstar)
  rw [← hdecomp, norm_sub_rev (projW Φ μ π_b Qstar) Qstar] at ha
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlin : (1 - γ) * ‖Qv - Qstar‖ ≤
      ‖Qstar - projW Φ μ π_b Qstar‖ + ((1 - σ) / σ) * (γ / (1 - γ)) := by
    linarith [norm_add_le t₁ t₂]
  refine ((le_div_iff₀' h1γ_pos).mpr hlin).trans_eq ?_
  rw [coupledBiasError_def]; field_simp [hσ.ne', ne_of_gt h1γ_pos]
end CoupledResults
end CoupledFixedPt
/-- The bias error $\mathcal{E}_\sigma$ improves over $1 / (1 - \gamma)$ iff $\gamma < \sigma$. -/
theorem coupledBiasError_lt_truncRadius_iff {σ γ : ℝ} (hσ : 0 < σ) (hγ₁ : γ < 1) :
    coupledBiasError σ γ < truncRadius γ ↔ γ < σ := by
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [show coupledBiasError σ γ = ((1 - σ) * γ) / (σ * (1 - γ) ^ 2) by
        rw [coupledBiasError_def, mul_div_mul_comm],
    show truncRadius γ = (σ * (1 - γ)) / (σ * (1 - γ) ^ 2) by
        rw [truncRadius_def]; field_simp [hσ.ne', ne_of_gt h1γ_pos],
    div_lt_div_iff_of_pos_right (mul_pos hσ (sq_pos_of_pos h1γ_pos))]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
/-- Whenever $0 < \sigma \le \gamma < 1$, $1 / (1 - \gamma) \le \mathcal{E}_\sigma$ and
$\|Q^*\|_\infty \le \mathcal{E}_\sigma$. -/
theorem coupledBiasError_ge_norm_optimalQ_of_sigma_le_gamma [Nonempty A] {P : A → Matrix S S ℝ}
    {R : S × A → ℝ} {σ γ : ℝ} (hP : IsMDPTransition P) (hR : IsBoundedReward R) (hσ : 0 < σ)
    (hσγ : σ ≤ γ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    1 / (1 - γ) ≤ coupledBiasError σ γ ∧ ‖optimalQ P R γ hP hγ₀ hγ₁‖ ≤ coupledBiasError σ γ := by
  have hge : 1 / (1 - γ) ≤ coupledBiasError σ γ := by
    rw [← truncRadius_def]; by_contra! hlt
    exact not_lt_of_ge hσγ ((coupledBiasError_lt_truncRadius_iff hσ hγ₁).mp hlt)
  exact ⟨hge, (norm_optimalQ_le_truncRadius hP hR hγ₀ hγ₁).trans (by rwa [truncRadius_def])⟩
/-- Combining $\mathcal{E}_\sigma < 1 / (1 - \gamma)$ with $\sigma \le 1 / d$ forces
$\gamma < 1 / d$. -/
theorem gamma_lt_one_div_dim_of_coupledBiasError_lt [NeZero d] {Φ : Matrix (S × A) (Fin d) ℝ}
    {μ : S → ℝ} {π_b : Matrix S A ℝ} {σ γ : ℝ} (hμ : IsProbDist μ) (hπ : IsStochasticMatrix π_b)
    (hΦ : ∀ sa : S × A, ‖featureVec Φ sa‖ ≤ 1) (hσ : 0 < σ) (hγ₁ : γ < 1)
    (hG : gramMatrix Φ μ π_b = σ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hBias : coupledBiasError σ γ < 1 / (1 - γ)) : γ < 1 / (d : ℝ) :=
  ((coupledBiasError_lt_truncRadius_iff hσ hγ₁).mp (by rwa [truncRadius_def])).trans_le
    (sigma_le_one_div_dim hμ hπ hΦ hG).2
section TabularCoupled
variable [Nonempty S] [Nonempty A] (e : S × A ≃ Fin d)
/-- In the tabular setting $\Phi = I_{|\mathcal{S} \times \mathcal{A}|}$, $\Phi^\top D \Phi =
\sigma I_d$ reduces to uniform exploration $d(s, a) = 1 / |\mathcal{S} \times \mathcal{A}|$. -/
theorem gramMatrix_tabularFeatureMatrix_eq_smul_one_iff {μ : S → ℝ} {π_b : Matrix S A ℝ} {σ : ℝ}
    (hμ : IsProbDist μ) (hπ : IsStochasticMatrix π_b) :
    gramMatrix (tabularFeatureMatrix e) μ π_b = σ • (1 : Matrix (Fin d) (Fin d) ℝ) ↔
      σ = 1 / (Fintype.card (S × A) : ℝ) ∧
        ∀ sa : S × A, saStationaryWeight μ π_b sa = 1 / (Fintype.card (S × A) : ℝ) := by
  have hgram (i j : Fin d) : gramMatrix (tabularFeatureMatrix e) μ π_b i j =
      if i = j then saStationaryWeight μ π_b (e.symm i) else 0 := by
    rw [gramMatrix_apply, ← e.symm.sum_comp]
    simp only [tabularFeatureMatrix_apply, Equiv.apply_symm_apply]
    by_cases hij : i = j; · subst hij; rw [Fintype.sum_eq_single i fun k hk ↦ by simp [hk]]; simp
    simp only [hij, ↓reduceIte]; exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hki : k = i <;> simp [hki, hij]
  refine ⟨fun hG ↦ ?_, fun ⟨rfl, hUnif⟩ ↦ Matrix.ext fun i j ↦ ?_⟩
  · have hw (sa : S × A) : saStationaryWeight μ π_b sa = σ := by
      have hdiag := congr_fun (congr_fun hG (e sa)) (e sa)
      rw [hgram, Equiv.symm_apply_apply] at hdiag; simpa using hdiag
    have hsum := (isProbDist_saStationaryWeight hμ hπ).sum_eq_one
    simp_rw [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hcard_ne : (Fintype.card (S × A) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
    have hσ : σ = 1 / (Fintype.card (S × A) : ℝ) := by field_simp [hcard_ne]; linarith
    exact ⟨hσ, fun sa ↦ (hw sa).trans hσ⟩
  · rw [hgram i j]; by_cases hij : i = j; · subst hij; rw [hUnif (e.symm i)]; simp
    simp [hij]
/-- Tabular uniform-exploration reduction of coupled $Q$-learning limit equations. -/
theorem isCoupledQLimit_tabular_uniform_iff {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    {μ : S → ℝ} {π_b : Matrix S A ℝ} (hμ : IsProbDist μ) (hπ : IsStochasticMatrix π_b)
    (hUnif : ∀ sa : S × A, saStationaryWeight μ π_b sa = 1 / (Fintype.card (S × A) : ℝ))
    {uStar vStar : EuclideanSpace ℝ (Fin d)} :
    IsCoupledQLimit P R γ (tabularFeatureMatrix e) μ π_b uStar vStar ↔
      linApprox (tabularFeatureMatrix e) uStar = (1 / (Fintype.card (S × A) : ℝ)) •
          bellmanOp P R γ (linApprox (tabularFeatureMatrix e) uStar) ∧
        vStar = (Fintype.card (S × A) : ℝ) • uStar := by
  have hcard_ne : (Fintype.card (S × A) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hG := (gramMatrix_tabularFeatureMatrix_eq_smul_one_iff e hμ hπ).mpr ⟨rfl, hUnif⟩
  have hrhs (Q : S × A → ℝ) (i : Fin d) : (gramRhs (tabularFeatureMatrix e) μ π_b Q).ofLp i =
      (1 / (Fintype.card (S × A) : ℝ)) * Q (e.symm i) := by
    rw [gramRhs_ofLp]; dsimp only; rw [← e.symm.sum_comp]
    simp only [tabularFeatureMatrix_apply, Equiv.apply_symm_apply]
    rw [Fintype.sum_eq_single i fun k hk ↦ by simp [hk], hUnif (e.symm i)]; simp
  rw [isCoupledQLimit_iff]; refine and_congr ⟨fun hu ↦ funext fun sa ↦ ?_, fun hu ↦ ?_⟩ ?_
  · rw [linApprox_tabularFeatureMatrix, Pi.smul_apply, smul_eq_mul]
    have hi := congr_fun (congr_arg WithLp.ofLp hu) (e sa)
    rwa [hrhs _ (e sa), Equiv.symm_apply_apply] at hi
  · apply WithLp.ofLp_injective 2; ext i; rw [hrhs _ i]; have hi := congr_fun hu (e.symm i)
    rwa [linApprox_tabularFeatureMatrix, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] at hi
  · rw [hG, smul_one_inv_eq (div_ne_zero one_ne_zero hcard_ne), one_div, inv_inv]
    constructor <;> intro hv <;> apply WithLp.ofLp_injective 2 <;>
      · rw [hv, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
/-- Tabular uniform-exploration identity: $Q_{v^*}$ equals $Q^*$ with discount
$\gamma / |\mathcal{S} \times \mathcal{A}|$. -/
theorem coupledSlowLimit_tabular_uniform_eq_optimalQ {P : A → Matrix S S ℝ} {R : S × A → ℝ}
    {γ : ℝ} {μ : S → ℝ} {π_b : Matrix S A ℝ} (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hμ : IsProbDist μ) (hπ : IsStochasticMatrix π_b)
    (hUnif : ∀ sa : S × A, saStationaryWeight μ π_b sa = 1 / (Fintype.card (S × A) : ℝ))
    {uStar vStar : EuclideanSpace ℝ (Fin d)}
    (hLim : IsCoupledQLimit P R γ (tabularFeatureMatrix e) μ π_b uStar vStar) :
    linApprox (tabularFeatureMatrix e) vStar =
      optimalQ P R (γ / (Fintype.card (S × A) : ℝ)) hP (div_nonneg hγ₀ (Nat.cast_nonneg _))
        ((div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by
          have : (1 : ℝ) ≤ (Fintype.card (S × A) : ℝ) :=
            by exact_mod_cast Fintype.card_pos (α := S × A)
          nlinarith)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (S × A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card (S × A) : ℝ) ≠ 0 := ne_of_gt hcard_pos
  rcases (isCoupledQLimit_tabular_uniform_iff e hμ hπ hUnif).mp hLim with ⟨hu, hv⟩
  set Qu := linApprox (tabularFeatureMatrix e) uStar
  set Qv := linApprox (tabularFeatureMatrix e) vStar
  have hQu : Qu = (1 / (Fintype.card (S × A) : ℝ)) • Qv := by
    have hQv : Qv = (Fintype.card (S × A) : ℝ) • Qu := by
      change linApprox (tabularFeatureMatrix e) vStar = _; rw [hv, linApprox_smul]
    rw [hQv, smul_smul, one_div_mul_cancel hcard_ne, one_smul]
  refine eq_optimalQ_of_bellmanOp_eq hP _ _ (funext fun sa ↦ ?_)
  have hmax_sum : ∑ s' : S, P sa.2 sa.1 s' *
      maxActionQ ((1 / (Fintype.card (S × A) : ℝ)) • Qv) s' =
      (1 / (Fintype.card (S × A) : ℝ)) * ∑ s' : S, P sa.2 sa.1 s' * maxActionQ Qv s' := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [maxActionQ_smul_of_nonneg (div_nonneg zero_le_one hcard_pos.le)]; ring
  have husa := congr_fun hu sa
  rw [Pi.smul_apply, smul_eq_mul, bellmanOp_apply, hQu, hmax_sum, Pi.smul_apply, smul_eq_mul]
    at husa
  rw [bellmanOp_apply]; field_simp [hcard_ne] at husa ⊢; linarith
end TabularCoupled
end CoupledQLearning
end Papers.arxiv_2203_02628
