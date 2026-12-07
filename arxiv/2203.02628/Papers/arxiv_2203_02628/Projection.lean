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
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2203_02628.Setup
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Markovian Exploration, Weighted Projection, and Projected Bellman Operators

Markov chain exploration and geometric mixing, stationary weights $D$, weighted norm
$\|\cdot\|_D$, Gram matrix $\Phi^\top D \Phi$ and spectral $\lambda_{\min}$, projection
$\mathrm{Proj}_{\mathcal{W}}$, projected Bellman operator $\mathcal{H}_\Phi$, and approximation
error $\mathcal{E}_{\mathrm{approx}}$ for *Target Network and Truncation Overcome the Deadly Triad
in $Q$-learning* (Zaiwei Chen, John-Paul Clarke, Siva Theja Maguluri, `arXiv:2203.02628v2`),
under standard Lean axioms.

## Main declarations and source correspondence
* Section 3.2, Assumption 3.1 & line 201: `inducedStateMatrix`,
  `IsBehaviorPolicyMC`, `stationaryDist`, `exists_geometric_mixing_of_isBehaviorPolicyMC`,
  `stateMixingTime`, `saStationaryWeight`, `weightDiagMatrix`, `weightedDNorm`, `gramMatrix`,
  `lambdaMin`, `exists_eigenvalue_eq_lambdaMin`, `projParam`, `projW`, `approxError`.
* Section 4.1–4.4 & Appendices B.2, D.1 (–): `projectedBellmanOp`,
  `phiInfNorm`, `weightedDNormSq_linApprox_sub_eq`, `norm_projParam_bellmanOp_vecTrunc_le`,
  `norm_projValueIter_sub_optimalQ_le`, `truncProjBellmanOp`.
-/
public section
open scoped BigOperators Matrix Topology
noncomputable section
namespace Papers.arxiv_2203_02628
open ProbabilityTheory
variable {S A : Type*}

/-! ### Part 1: Behavior Policy Markov Chain, Stationary $\mu$, and Geometric Mixing -/
/-- Induced state transition matrix $P_{\pi_b}(s, s') = \sum_a \pi_b(a \mid s) P_a(s, s')$. -/
def inducedStateMatrix [Fintype A] (P : A → Matrix S S ℝ) (π_b : Matrix S A ℝ) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a : A, π_b s a * P a s s'
theorem inducedStateMatrix_def [Fintype A] (P : A → Matrix S S ℝ) (π_b : Matrix S A ℝ) :
    inducedStateMatrix P π_b = Matrix.of fun s s' ↦ ∑ a : A, π_b s a * P a s s' := by rfl
@[simp, grind =] theorem inducedStateMatrix_apply [Fintype A] (P : A → Matrix S S ℝ)
    (π_b : Matrix S A ℝ) (s s' : S) :
    inducedStateMatrix P π_b s s' = ∑ a : A, π_b s a * P a s s' := by rfl
theorem isStochasticMatrix_inducedStateMatrix [Fintype S] [Fintype A] {P : A → Matrix S S ℝ}
    {π_b : Matrix S A ℝ} (hP : IsMDPTransition P) (hπ : IsStochasticMatrix π_b) :
    IsStochasticMatrix (inducedStateMatrix P π_b) := by
  rw [isStochasticMatrix_iff]; refine ⟨fun s s' ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hπ.nonneg s a) (hP.nonneg a s s'), fun s ↦ ?_⟩
  simp only [inducedStateMatrix_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hP.row_sum, mul_one, hπ.row_sum]
section BehaviorMC
variable [Fintype S] [DecidableEq S] [Fintype A]
/-- Behavior policy condition: $\pi_b$ is row-stochastic with $\pi_b(a \mid s) > 0$ everywhere and
induces an irreducible and aperiodic state Markov chain $P_{\pi_b}$. -/
def IsBehaviorPolicyMC (P : A → Matrix S S ℝ) (π_b : Matrix S A ℝ) : Prop :=
  IsStochasticMatrix π_b ∧ (∀ (s : S) (a : A), 0 < π_b s a) ∧
    (inducedStateMatrix P π_b).IsIrreducible ∧ (inducedStateMatrix P π_b).IsAperiodic
theorem isBehaviorPolicyMC_def (P : A → Matrix S S ℝ) (π_b : Matrix S A ℝ) :
    IsBehaviorPolicyMC P π_b = (IsStochasticMatrix π_b ∧ (∀ (s : S) (a : A), 0 < π_b s a) ∧
      (inducedStateMatrix P π_b).IsIrreducible ∧ (inducedStateMatrix P π_b).IsAperiodic) := by rfl
@[simp, grind =] theorem isBehaviorPolicyMC_iff {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ} :
    IsBehaviorPolicyMC P π_b ↔ IsStochasticMatrix π_b ∧ (∀ (s : S) (a : A), 0 < π_b s a) ∧
      (inducedStateMatrix P π_b).IsIrreducible ∧ (inducedStateMatrix P π_b).IsAperiodic := by rfl
section BehaviorMCProj
variable {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ} (hMC : IsBehaviorPolicyMC P π_b)
include hMC
theorem IsBehaviorPolicyMC.isStochasticMatrix : IsStochasticMatrix π_b := hMC.1
theorem IsBehaviorPolicyMC.pos (s : S) (a : A) : 0 < π_b s a := hMC.2.1 s a
theorem IsBehaviorPolicyMC.isIrreducible : (inducedStateMatrix P π_b).IsIrreducible := hMC.2.2.1
theorem IsBehaviorPolicyMC.isAperiodic : (inducedStateMatrix P π_b).IsAperiodic := hMC.2.2.2
theorem IsBehaviorPolicyMC.isPrimitive : (inducedStateMatrix P π_b).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr
    ⟨hMC.isIrreducible, hMC.isAperiodic⟩
end BehaviorMCProj
section StationaryAndMixing
variable [Nonempty S]
theorem IsBehaviorPolicyMC.isUnichain {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ}
    (hP : IsMDPTransition P) (hMC : IsBehaviorPolicyMC P π_b) :
    (inducedStateMatrix P π_b).IsUnichain :=
  hMC.isIrreducible.isUnichain (isStochasticMatrix_inducedStateMatrix hP hMC.isStochasticMatrix)
section StationaryDefs
variable (P : A → Matrix S S ℝ) (π_b : Matrix S A ℝ)
variable (hP : IsMDPTransition P) (hMC : IsBehaviorPolicyMC P π_b)
/-- Unique stationary distribution $\mu \in \Delta^{|\mathcal{S}|}$ of $P_{\pi_b}$. -/
def stationaryDist : S → ℝ := (hMC.isUnichain hP).stationary
theorem stationaryDist_def :
    stationaryDist P π_b hP hMC = (hMC.isUnichain hP).stationary := by rfl
/-- Mixing time $t_\delta$ of the induced state Markov chain $P_{\pi_b}$. -/
def stateMixingTime (δ : ℝ) : ℕ :=
  (inducedStateMatrix P π_b).mixingTime (stationaryDist P π_b hP hMC) δ
theorem stateMixingTime_def : stateMixingTime P π_b hP hMC =
    (inducedStateMatrix P π_b).mixingTime (stationaryDist P π_b hP hMC) := by rfl
end StationaryDefs
private theorem maxTvDist_add_le {M : Matrix S S ℝ} {μ : S → ℝ} (hM : IsStochasticMatrix M)
    (hμ_prob : IsProbDist μ) (hμ_stat : IsStationaryMeasure M μ) (m n : ℕ) :
    M.maxTvDist μ (m + n) ≤ 2 * M.maxTvDist μ m * M.maxTvDist μ n := by
  rw [Matrix.maxTvDist_eq_sup']; refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
  have hrow : ∑ z : S, ((M ^ m) s z - μ z) = 0 := by
    rw [Finset.sum_sub_distrib, (hM.pow m).row_sum s, hμ_prob.sum_eq_one, sub_self]
  have hdiff (s' : S) : (M ^ (m + n)) s s' - μ s' =
      ∑ z : S, ((M ^ m) s z - μ z) * ((M ^ n) z s' - μ s') := by
    have h1 : ∑ z : S, ((M ^ m) s z - μ z) * ((M ^ n) z s' - μ s') =
        (∑ z : S, (M ^ m) s z * (M ^ n) z s') - (∑ z : S, μ z * (M ^ n) z s') -
          (∑ z : S, ((M ^ m) s z - μ z)) * μ s' := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, ← Matrix.mul_apply, ← pow_add, show ∑ z : S, μ z * (M ^ n) z s' = μ s' from
      congr_fun ((isStationaryMeasure_iff _ _).mp (hμ_stat.pow n)) s', hrow, zero_mul, sub_zero]
  have hle (t : ℕ) (z : S) : tvDistVec ((M ^ t) z) μ ≤ M.maxTvDist μ t := by
    rw [Matrix.maxTvDist_eq_sup']
    exact Finset.le_sup' (fun x ↦ tvDistVec ((M ^ t) x) μ) (Finset.mem_univ z)
  calc tvDistVec ((M ^ (m + n)) s) μ ≤ (1 / 2 : ℝ) *
        ∑ s' : S, ∑ z : S, |(M ^ m) s z - μ z| * |(M ^ n) z s' - μ s'| := by
        rw [tvDistVec_apply]; gcongr with s'; rw [hdiff s']
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ = ∑ z : S, |(M ^ m) s z - μ z| * tvDistVec ((M ^ n) z) μ := by
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [tvDistVec_apply, ← Finset.mul_sum]; ring
    _ ≤ 2 * M.maxTvDist μ m * M.maxTvDist μ n := by
        refine (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hle n z)
          (abs_nonneg _)).trans ?_
        rw [← Finset.sum_mul, show ∑ z : S, |(M ^ m) s z - μ z| = 2 * tvDistVec ((M ^ m) s) μ by
          rw [tvDistVec_apply]; ring]
        exact mul_le_mul_of_nonneg_right (by linarith [hle m s]) (Matrix.maxTvDist_nonneg M μ n)
section StationaryProps
variable {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ}
variable (hP : IsMDPTransition P) (hMC : IsBehaviorPolicyMC P π_b)
theorem isProbDist_stationaryDist : IsProbDist (stationaryDist P π_b hP hMC) :=
  (hMC.isUnichain hP).isProbDist_stationary
theorem isStationaryMeasure_stationaryDist :
    IsStationaryMeasure (inducedStateMatrix P π_b) (stationaryDist P π_b hP hMC) :=
  (hMC.isUnichain hP).isStationaryMeasure_stationary
theorem eq_stationaryDist {μ : S → ℝ} (hμ_prob : IsProbDist μ)
    (hμ_stat : IsStationaryMeasure (inducedStateMatrix P π_b) μ) :
    μ = stationaryDist P π_b hP hMC := (hMC.isUnichain hP).eq_stationary hμ_prob hμ_stat
theorem stationaryDist_pos (s : S) : 0 < stationaryDist P π_b hP hMC s := by
  change 0 < (hMC.isUnichain hP).stationary s
  rw [(hMC.isUnichain hP).stationary_pos_iff_mem_uniqueClosedClass,
    hMC.isIrreducible.uniqueClosedClass_eq_univ (hMC.isUnichain hP)]; exact Set.mem_univ s
/-- Geometric total variation mixing of $P_{\pi_b}$ derived from `IsBehaviorPolicyMC`. -/
theorem exists_geometric_mixing_of_isBehaviorPolicyMC : ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
    (inducedStateMatrix P π_b).maxTvDist (stationaryDist P π_b hP hMC) k ≤ C * ρ ^ k := by
  set M := inducedStateMatrix P π_b; set μ := stationaryDist P π_b hP hMC
  have hM := isStochasticMatrix_inducedStateMatrix hP hMC.isStochasticMatrix
  have hμp := isProbDist_stationaryDist hP hMC
  have hμs := isStationaryMeasure_stationaryDist hP hMC
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (hMC.isPrimitive.tendsto_maxTvDist hM hμs hμp) (1 / 4 : ℝ) (by norm_num)
  set N : ℕ := max N₀ 1; have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)
  have hN_le : M.maxTvDist μ N ≤ 1 / 4 := by
    have hlt := hN₀ N (le_max_left N₀ 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.maxTvDist_nonneg M μ N)] at hlt
    exact hlt.le
  have hblock (q : ℕ) : M.maxTvDist μ (q * N) ≤ (1 / 2 : ℝ) ^ q := by
    induction q with
    | zero =>
      simp only [zero_mul, pow_zero, Matrix.maxTvDist_eq_sup']
      exact Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦
        tvDistVec_le_one (isProbDist_iff.mpr ⟨(hM.pow 0).nonneg s, (hM.pow 0).row_sum s⟩) hμp
    | succ q ih =>
      rw [Nat.succ_mul, pow_succ]; exact (maxTvDist_add_le hM hμp hμs _ _).trans (by
        nlinarith [Matrix.maxTvDist_nonneg M μ N, Matrix.maxTvDist_nonneg M μ (q * N),
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) q])
  set ρ : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / (N : ℝ))
  have hN_cast : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  refine ⟨2, two_pos, ρ, ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one (by norm_num) (by norm_num) (div_pos one_pos hN_cast)⟩, fun k ↦ ?_⟩
  set q : ℕ := k / N; have hrpow : (1 / 2 : ℝ) ^ ((q : ℝ) + 1) ≤ ρ ^ k := by
    rw [← Real.rpow_natCast ρ k, ← Real.rpow_mul (by norm_num), one_div_mul_eq_div]
    refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ((div_le_iff₀ hN_cast).mpr
      (by exact_mod_cast ((Nat.div_lt_iff_lt_mul hN_pos).mp (Nat.lt_succ_self q)).le))
  have heq : (1 / 2 : ℝ) ^ ((q : ℝ) + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ q := by
    rw [show (q : ℝ) + 1 = ((q + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_succ']
  exact ((Matrix.maxTvDist_antitone hM hμs (Nat.div_mul_le_self k N)).trans (hblock q)).trans
    (by linarith)
theorem maxTvDist_stateMixingTime_le {δ : ℝ} (hδ : 0 < δ) : (inducedStateMatrix P π_b).maxTvDist
    (stationaryDist P π_b hP hMC) (stateMixingTime P π_b hP hMC δ) ≤ δ :=
  hMC.isPrimitive.maxTvDist_mixingTime_le (isStochasticMatrix_inducedStateMatrix hP
    hMC.isStochasticMatrix) (isStationaryMeasure_stationaryDist hP hMC)
    (isProbDist_stationaryDist hP hMC) hδ
end StationaryProps
end StationaryAndMixing
end BehaviorMC
/-- Logarithmic mixing time bound under geometric total variation decay $C \rho^k$. -/
theorem mixingTime_le_ceil_log [Fintype S] [DecidableEq S] {M : Matrix S S ℝ} {μ : S → ℝ}
    {C ρ δ : ℝ} (hC : 0 < C) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (hbound : ∀ k : ℕ, M.maxTvDist μ k ≤ C * ρ ^ k) :
    M.mixingTime μ δ ≤ Nat.ceil (Real.log (C / δ) / Real.log (1 / ρ)) := by
  rcases hρ with ⟨hρ₀, hρ₁⟩; set k := Nat.ceil (Real.log (C / δ) / Real.log (1 / ρ))
  have hmul : Real.log (C / δ) ≤ (k : ℝ) * Real.log (1 / ρ) :=
    (div_le_iff₀ (Real.log_pos (one_lt_one_div hρ₀ hρ₁))).mp (Nat.le_ceil _)
  rw [one_div, Real.log_inv] at hmul; have hpow : ρ ^ k ≤ δ / C := by
    rw [← Real.exp_log (pow_pos hρ₀ k), ← Real.exp_log (div_pos hδ hC)]
    exact Real.exp_le_exp.mpr (by rw [Real.log_pow, ← inv_div, Real.log_inv]; linarith)
  exact Matrix.mixingTime_le_of_le ((hbound k).trans
    ((mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (mul_div_cancel₀ δ (ne_of_gt hC))))
/-- Logarithmic mixing time bound under `IsBehaviorPolicyMC`. -/
theorem exists_stateMixingTime_log_bound [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
    {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ} (hP : IsMDPTransition P)
    (hMC : IsBehaviorPolicyMC P π_b) : ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ ⦃δ : ℝ⦄, 0 < δ →
      stateMixingTime P π_b hP hMC δ ≤ Nat.ceil (Real.log (C / δ) / Real.log (1 / ρ)) := by
  obtain ⟨C, hC, ρ, hρ, hbound⟩ := exists_geometric_mixing_of_isBehaviorPolicyMC hP hMC
  exact ⟨C, hC, ρ, hρ, fun _ hδ ↦ mixingTime_le_ceil_log hC hρ hδ hbound⟩

/-! ### Part 2: Stationary Weights, Weighted Norm, Gram Matrix, and Spectral $\lambda_{\min}$ -/
/-- Stationary state-action weight $d(s, a) = \mu(s) \pi_b(a \mid s)$. -/
def saStationaryWeight (μ : S → ℝ) (π_b : Matrix S A ℝ) (sa : S × A) : ℝ := μ sa.1 * π_b sa.1 sa.2
theorem saStationaryWeight_def (μ : S → ℝ) (π_b : Matrix S A ℝ) :
    saStationaryWeight μ π_b = fun sa ↦ μ sa.1 * π_b sa.1 sa.2 := by rfl
@[simp, grind =] theorem saStationaryWeight_apply (μ : S → ℝ) (π_b : Matrix S A ℝ) (sa : S × A) :
    saStationaryWeight μ π_b sa = μ sa.1 * π_b sa.1 sa.2 := by rfl
theorem saStationaryWeight_pos {μ : S → ℝ} {π_b : Matrix S A ℝ} (hμ : ∀ s, 0 < μ s)
    (hπ : ∀ s a, 0 < π_b s a) (sa : S × A) : 0 < saStationaryWeight μ π_b sa :=
  mul_pos (hμ sa.1) (hπ sa.1 sa.2)
theorem isProbDist_saStationaryWeight [Fintype S] [Fintype A] {μ : S → ℝ} {π_b : Matrix S A ℝ}
    (hμ : IsProbDist μ) (hπ : IsStochasticMatrix π_b) :
    IsProbDist (saStationaryWeight μ π_b) := by
  refine isProbDist_iff.mpr ⟨fun sa ↦ mul_nonneg (hμ.nonneg sa.1) (hπ.nonneg sa.1 sa.2), ?_⟩
  simp only [saStationaryWeight_apply, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hπ.row_sum, mul_one, hμ.sum_eq_one]
section WeightDiag
variable [DecidableEq (S × A)] (μ : S → ℝ) (π_b : Matrix S A ℝ)
/-- Diagonal weight matrix $D$ with diagonal entries $\mu(s) \pi_b(a \mid s)$. -/
def weightDiagMatrix : Matrix (S × A) (S × A) ℝ := Matrix.diagonal (saStationaryWeight μ π_b)
theorem weightDiagMatrix_def : weightDiagMatrix μ π_b =
    Matrix.diagonal (saStationaryWeight μ π_b) := by rfl
@[simp, grind =] theorem weightDiagMatrix_apply_self (sa : S × A) :
    weightDiagMatrix μ π_b sa sa = saStationaryWeight μ π_b sa := Matrix.diagonal_apply_eq _ sa
end WeightDiag
section WeightedDNorm
variable [Fintype S] [Fintype A]
section WeightedDefs
variable (μ : S → ℝ) (π_b : Matrix S A ℝ)
/-- Weighted inner product $\langle Q_1, Q_2 \rangle_D = Q_1^\top D Q_2$. -/
def weightedDInner (Q₁ Q₂ : S × A → ℝ) : ℝ :=
  ∑ sa : S × A, saStationaryWeight μ π_b sa * Q₁ sa * Q₂ sa
theorem weightedDInner_def (Q₁ Q₂ : S × A → ℝ) : weightedDInner μ π_b Q₁ Q₂ =
    ∑ sa : S × A, saStationaryWeight μ π_b sa * Q₁ sa * Q₂ sa := by rfl
/-- Squared weighted norm $\|Q\|_D^2 = Q^\top D Q$. -/
def weightedDNormSq (Q : S × A → ℝ) : ℝ := ∑ sa : S × A, saStationaryWeight μ π_b sa * (Q sa) ^ 2
theorem weightedDNormSq_def : weightedDNormSq μ π_b =
    fun Q ↦ ∑ sa : S × A, saStationaryWeight μ π_b sa * (Q sa) ^ 2 := by rfl
/-- Weighted $\ell_2$-norm $\|Q\|_D = (Q^\top D Q)^{1/2}$. -/
def weightedDNorm (Q : S × A → ℝ) : ℝ := √(weightedDNormSq μ π_b Q)
theorem weightedDNorm_def : weightedDNorm μ π_b = fun Q ↦ √(weightedDNormSq μ π_b Q) := by rfl
theorem weightedDInner_comm (Q₁ Q₂ : S × A → ℝ) :
    weightedDInner μ π_b Q₁ Q₂ = weightedDInner μ π_b Q₂ Q₁ :=
  Finset.sum_congr rfl fun _ _ ↦ by ring
theorem weightedDNormSq_eq_weightedDInner (Q : S × A → ℝ) :
    weightedDNormSq μ π_b Q = weightedDInner μ π_b Q Q := Finset.sum_congr rfl fun _ _ ↦ by ring
theorem weightedDNormSq_sub (Q₁ Q₂ : S × A → ℝ) : weightedDNormSq μ π_b (Q₁ - Q₂) =
    weightedDNormSq μ π_b Q₁ - 2 * weightedDInner μ π_b Q₁ Q₂ + weightedDNormSq μ π_b Q₂ := by
  simp only [weightedDNormSq_def, weightedDInner_def, Pi.sub_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem weightedDNormSq_neg (Q : S × A → ℝ) :
    weightedDNormSq μ π_b (-Q) = weightedDNormSq μ π_b Q := by simp [weightedDNormSq_def]
theorem weightedDNormSq_smul (c : ℝ) (Q : S × A → ℝ) :
    weightedDNormSq μ π_b (c • Q) = c ^ 2 * weightedDNormSq μ π_b Q := by
  simp only [weightedDNormSq_def, Finset.mul_sum, Pi.smul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
end WeightedDefs
section WeightedSignProps
variable {μ : S → ℝ} {π_b : Matrix S A ℝ}
theorem weightedDNormSq_nonneg (hW : ∀ sa, 0 ≤ saStationaryWeight μ π_b sa) (Q : S × A → ℝ) :
    0 ≤ weightedDNormSq μ π_b Q := Finset.sum_nonneg fun sa _ ↦ mul_nonneg (hW sa) (sq_nonneg _)
theorem weightedDNormSq_eq_zero_iff (hW : ∀ sa, 0 < saStationaryWeight μ π_b sa) {Q : S × A → ℝ} :
    weightedDNormSq μ π_b Q = 0 ↔ Q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, weightedDNormSq_def]⟩
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun sa _ ↦
    mul_nonneg (hW sa).le (sq_nonneg (Q sa))).mp h
  ext sa; exact sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (h0 sa (Finset.mem_univ sa))).resolve_left (ne_of_gt (hW sa)))
theorem weightedDNorm_eq_zero_iff (hW : ∀ sa, 0 < saStationaryWeight μ π_b sa) {Q : S × A → ℝ} :
    weightedDNorm μ π_b Q = 0 ↔ Q = 0 := by
  rw [weightedDNorm_def, Real.sqrt_eq_zero (weightedDNormSq_nonneg (fun sa ↦ (hW sa).le) Q),
    weightedDNormSq_eq_zero_iff hW]
theorem weightedDNorm_const_one (hsum : ∑ sa : S × A, saStationaryWeight μ π_b sa = 1) :
    weightedDNorm μ π_b (fun _ ↦ (1 : ℝ)) = 1 := by
  rw [weightedDNorm_def, weightedDNormSq_def]; simp_rw [one_pow, mul_one, hsum, Real.sqrt_one]
theorem weightedDNorm_le_norm (hW : ∀ sa, 0 ≤ saStationaryWeight μ π_b sa)
    (hsum : ∑ sa : S × A, saStationaryWeight μ π_b sa = 1) (Q : S × A → ℝ) :
    weightedDNorm μ π_b Q ≤ ‖Q‖ := by
  rw [weightedDNorm_def, ← Real.sqrt_sq (norm_nonneg Q)]; refine Real.sqrt_le_sqrt ?_
  rw [← one_mul (‖Q‖ ^ 2), ← hsum, Finset.sum_mul, weightedDNormSq_def]
  exact Finset.sum_le_sum fun sa _ ↦ mul_le_mul_of_nonneg_left (sq_abs (Q sa) ▸ pow_le_pow_left₀
    (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm Q sa) 2) (hW sa)
end WeightedSignProps
section GramExplicit
variable {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (μ : S → ℝ) (π_b : Matrix S A ℝ)
/-- Feature Gram matrix $\Phi^\top D \Phi \in \mathbb{R}^{d \times d}$. -/
def gramMatrix : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∑ sa : S × A, saStationaryWeight μ π_b sa * Φ sa i * Φ sa j
theorem gramMatrix_def : gramMatrix Φ μ π_b =
    Matrix.of fun i j ↦ ∑ sa : S × A, saStationaryWeight μ π_b sa * Φ sa i * Φ sa j := by rfl
@[simp, grind =] theorem gramMatrix_apply (i j : Fin d) :
    gramMatrix Φ μ π_b i j = ∑ sa : S × A, saStationaryWeight μ π_b sa * Φ sa i * Φ sa j := by rfl
theorem gramMatrix_eq_transpose_mul_diagonal_mul [DecidableEq (S × A)] :
    gramMatrix Φ μ π_b = Φᵀ * weightDiagMatrix μ π_b * Φ := by
  ext i j; rw [weightDiagMatrix_def, gramMatrix_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem gramMatrix_isSymm : (gramMatrix Φ μ π_b).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, gramMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem gramMatrix_isHermitian : (gramMatrix Φ μ π_b).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (gramMatrix_isSymm Φ μ π_b)
/-- Weighted feature correlation vector $\Phi^\top D Q$ in `EuclideanSpace ℝ (Fin d)`. -/
def gramRhs (Q : S × A → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ∑ sa : S × A, saStationaryWeight μ π_b sa * Φ sa i * Q sa
theorem gramRhs_def : gramRhs Φ μ π_b = fun Q ↦
    WithLp.toLp 2 fun i ↦ ∑ sa : S × A, saStationaryWeight μ π_b sa * Φ sa i * Q sa := by rfl
@[simp, grind =] theorem gramRhs_ofLp (Q : S × A → ℝ) : (gramRhs Φ μ π_b Q).ofLp =
    fun i ↦ ∑ sa : S × A, saStationaryWeight μ π_b sa * Φ sa i * Q sa := by rfl
theorem gramRhs_sub (Q₁ Q₂ : S × A → ℝ) :
    gramRhs Φ μ π_b (Q₁ - Q₂) = gramRhs Φ μ π_b Q₁ - gramRhs Φ μ π_b Q₂ := by
  apply WithLp.ofLp_injective 2; ext i; simp only [gramRhs_ofLp, WithLp.ofLp_sub, Pi.sub_apply,
    ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Gram linear operator $\theta \mapsto (\Phi^\top D \Phi) \theta$. -/
def gramOp (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((gramMatrix Φ μ π_b).mulVec θ.ofLp)
theorem gramOp_def :
    gramOp Φ μ π_b = fun θ ↦ WithLp.toLp 2 ((gramMatrix Φ μ π_b).mulVec θ.ofLp) := by rfl
@[simp, grind =] theorem gramOp_ofLp (θ : EuclideanSpace ℝ (Fin d)) :
    (gramOp Φ μ π_b θ).ofLp = (gramMatrix Φ μ π_b).mulVec θ.ofLp := by rfl
theorem inner_gramRhs (θ : EuclideanSpace ℝ (Fin d)) (Q : S × A → ℝ) :
    inner ℝ θ (gramRhs Φ μ π_b Q) = weightedDInner μ π_b (linApprox Φ θ) Q := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp only [dotProduct, gramRhs_ofLp, weightedDInner_def, linApprox_apply, Finset.mul_sum,
    Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem gramRhs_linApprox (θ : EuclideanSpace ℝ (Fin d)) :
    gramRhs Φ μ π_b (linApprox Φ θ) = gramOp Φ μ π_b θ := by
  apply WithLp.ofLp_injective 2; ext i; simp only [gramRhs_ofLp, gramOp_ofLp, Matrix.mulVec,
    dotProduct, gramMatrix_apply, linApprox_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem inner_gramOp (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) : inner ℝ θ₁ (gramOp Φ μ π_b θ₂) =
    weightedDInner μ π_b (linApprox Φ θ₁) (linApprox Φ θ₂) := by
  rw [← gramRhs_linApprox, inner_gramRhs]
theorem inner_gramOp_self (θ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ θ (gramOp Φ μ π_b θ) = weightedDNormSq μ π_b (linApprox Φ θ) := by
  rw [inner_gramOp, weightedDNormSq_eq_weightedDInner]
/-- Minimum Rayleigh quotient / eigenvalue $\lambda_{\min}$ of $\Phi^\top D \Phi$. -/
def lambdaMin : ℝ := if d = 0 then 1 else sInf {r : ℝ |
  ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 ∧ r = weightedDNormSq μ π_b (linApprox Φ θ)}
theorem lambdaMin_def : lambdaMin Φ μ π_b = if d = 0 then 1 else sInf {r : ℝ |
    ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 ∧ r = weightedDNormSq μ π_b (linApprox Φ θ)} := by rfl
private theorem weightedDNormSq_eigenvectorBasis (i : Fin d) :
    weightedDNormSq μ π_b (linApprox Φ ((gramMatrix_isHermitian Φ μ π_b).eigenvectorBasis i)) =
      (gramMatrix_isHermitian Φ μ π_b).eigenvalues i := by
  set hH := gramMatrix_isHermitian Φ μ π_b
  rw [← inner_gramOp_self, show gramOp Φ μ π_b (hH.eigenvectorBasis i) =
    (hH.eigenvalues i) • hH.eigenvectorBasis i from
      WithLp.ofLp_injective 2 (hH.mulVec_eigenvectorBasis i), real_inner_smul_right,
    real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one]
private theorem eigenvalue_le_weightedDNormSq_of_min {i₀ : Fin d}
    (hi₀ : ∀ i : Fin d, (gramMatrix_isHermitian Φ μ π_b).eigenvalues i₀ ≤
      (gramMatrix_isHermitian Φ μ π_b).eigenvalues i)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ = 1) :
    (gramMatrix_isHermitian Φ μ π_b).eigenvalues i₀ ≤ weightedDNormSq μ π_b (linApprox Φ θ) := by
  set hH := gramMatrix_isHermitian Φ μ π_b; set b := hH.eigenvectorBasis
  have hrepr (i : Fin d) : b.repr (gramOp Φ μ π_b θ) i = hH.eigenvalues i * b.repr θ i := by
    rw [b.repr_apply_apply, inner_gramOp, weightedDInner_comm, ← inner_gramOp,
      show gramOp Φ μ π_b (b i) = (hH.eigenvalues i) • b i from
        WithLp.ofLp_injective 2 (hH.mulVec_eigenvectorBasis i),
      real_inner_smul_right, real_inner_comm, ← b.repr_apply_apply]
  have hsum_sq : ∑ i : Fin d, (b.repr θ i) ^ 2 = 1 := by
    have h1 : inner ℝ (b.repr θ) (b.repr θ) = 1 := by
      rw [b.repr.inner_map_map, real_inner_self_eq_norm_sq, hθ, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h1
    simpa [sq] using h1
  rw [← inner_gramOp_self, ← b.repr.inner_map_map θ (gramOp Φ μ π_b θ),
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    show hH.eigenvalues i₀ = ∑ i : Fin d, hH.eigenvalues i₀ * (b.repr θ i) ^ 2 by
      rw [← Finset.mul_sum, hsum_sq, mul_one]]
  refine Finset.sum_le_sum fun i _ ↦ ?_; change _ ≤ b.repr (gramOp Φ μ π_b θ) i * b.repr θ i
  rw [hrepr i, mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right (hi₀ i) (sq_nonneg _)
private theorem bddBelow_rayleighSet [NeZero d] : BddBelow {r : ℝ |
    ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 ∧ r = weightedDNormSq μ π_b (linApprox Φ θ)} := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
    (gramMatrix_isHermitian Φ μ π_b).eigenvalues Finset.univ_nonempty
  exact ⟨(gramMatrix_isHermitian Φ μ π_b).eigenvalues i₀, fun _ ⟨_, hθ, hr⟩ ↦
    hr ▸ eigenvalue_le_weightedDNormSq_of_min Φ μ π_b (fun i ↦ hi₀ i (Finset.mem_univ i)) hθ⟩
/-- Spectral upper bound: $\lambda_{\min}$ is at most every eigenvalue of $\Phi^\top D \Phi$. -/
theorem lambdaMin_le_eigenvalues [NeZero d] (i : Fin d) :
    lambdaMin Φ μ π_b ≤ (gramMatrix_isHermitian Φ μ π_b).eigenvalues i := by
  rw [lambdaMin_def, ite_eq_right_iff.mpr fun h ↦ (NeZero.ne d h).elim]
  exact csInf_le (bddBelow_rayleighSet Φ μ π_b) ⟨(gramMatrix_isHermitian Φ μ π_b).eigenvectorBasis
    i, (gramMatrix_isHermitian Φ μ π_b).eigenvectorBasis.orthonormal.1 i,
    (weightedDNormSq_eigenvectorBasis Φ μ π_b i).symm⟩
/-- Spectral attainment: $\lambda_{\min}$ equals the smallest eigenvalue of $\Phi^\top D \Phi$. -/
theorem exists_eigenvalue_eq_lambdaMin [NeZero d] :
    ∃ i : Fin d, (gramMatrix_isHermitian Φ μ π_b).eigenvalues i = lambdaMin Φ μ π_b := by
  set hH := gramMatrix_isHermitian Φ μ π_b
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  refine ⟨i₀, le_antisymm ?_ (lambdaMin_le_eigenvalues Φ μ π_b i₀)⟩
  rw [lambdaMin_def, ite_eq_right_iff.mpr fun h ↦ (NeZero.ne d h).elim]
  exact le_csInf ⟨_, hH.eigenvectorBasis i₀, hH.eigenvectorBasis.orthonormal.1 i₀,
    (weightedDNormSq_eigenvectorBasis Φ μ π_b i₀).symm⟩ fun _ ⟨_, hθ, hr⟩ ↦
      hr ▸ eigenvalue_le_weightedDNormSq_of_min Φ μ π_b (fun i ↦ hi₀ i (Finset.mem_univ i)) hθ
theorem lambdaMin_mul_norm_sq_le (θ : EuclideanSpace ℝ (Fin d)) :
    lambdaMin Φ μ π_b * ‖θ‖ ^ 2 ≤ weightedDNormSq μ π_b (linApprox Φ θ) := by
  by_cases hθ : θ = 0; · subst hθ; simp [weightedDNormSq_def]
  have hd : d ≠ 0 := by rintro rfl; exact hθ (Subsingleton.elim θ 0)
  have : NeZero d := ⟨hd⟩; have hpos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  have hle : lambdaMin Φ μ π_b ≤ weightedDNormSq μ π_b (linApprox Φ (‖θ‖⁻¹ • θ)) := by
    rw [lambdaMin_def, ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
    exact csInf_le (bddBelow_rayleighSet Φ μ π_b) ⟨‖θ‖⁻¹ • θ, by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hpos)], rfl⟩
  rwa [linApprox_smul, weightedDNormSq_smul, inv_pow,
    le_inv_mul_iff₀' (sq_pos_of_pos hpos)] at hle
theorem lambdaMin_mul_norm_sq_le_inner (θ : EuclideanSpace ℝ (Fin d)) :
    lambdaMin Φ μ π_b * ‖θ‖ ^ 2 ≤ inner ℝ θ (gramOp Φ μ π_b θ) := by
  rw [inner_gramOp_self]; exact lambdaMin_mul_norm_sq_le Φ μ π_b θ
/-- Least-squares parameter projection $(\Phi^\top D \Phi)^{-1} \Phi^\top D Q$. -/
def projParam (Q : S × A → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((gramMatrix Φ μ π_b)⁻¹.mulVec (gramRhs Φ μ π_b Q).ofLp)
theorem projParam_def : projParam Φ μ π_b =
    fun Q ↦ WithLp.toLp 2 ((gramMatrix Φ μ π_b)⁻¹.mulVec (gramRhs Φ μ π_b Q).ofLp) := by rfl
@[simp, grind =] theorem projParam_ofLp (Q : S × A → ℝ) :
    (projParam Φ μ π_b Q).ofLp = (gramMatrix Φ μ π_b)⁻¹.mulVec (gramRhs Φ μ π_b Q).ofLp := by rfl
/-- Weighted projection $\Phi (\Phi^\top D \Phi)^{-1} \Phi^\top D Q$ onto $\mathcal{W}$. -/
def projW (Q : S × A → ℝ) : S × A → ℝ := linApprox Φ (projParam Φ μ π_b Q)
theorem projW_def (Q : S × A → ℝ) : projW Φ μ π_b Q = linApprox Φ (projParam Φ μ π_b Q) := by rfl
theorem projW_mem_featureSubspace (Q : S × A → ℝ) : projW Φ μ π_b Q ∈ featureSubspace Φ :=
  mem_featureSubspace_iff.mpr ⟨projParam Φ μ π_b Q, rfl⟩
end GramExplicit
section LambdaMinAndProjProps
variable {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ} {μ : S → ℝ} {π_b : Matrix S A ℝ}
theorem lambdaMin_nonneg (Φ : Matrix (S × A) (Fin d) ℝ)
    (hW : ∀ sa, 0 ≤ saStationaryWeight μ π_b sa) : 0 ≤ lambdaMin Φ μ π_b := by
  by_cases hd : d = 0; · simp [lambdaMin_def, hd]
  have : NeZero d := ⟨hd⟩; obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambdaMin Φ μ π_b
  rw [← hi, ← weightedDNormSq_eigenvectorBasis]; exact weightedDNormSq_nonneg hW _
theorem sqrt_lambdaMin_mul_norm_le (Φ : Matrix (S × A) (Fin d) ℝ)
    (hW : ∀ sa, 0 ≤ saStationaryWeight μ π_b sa) (θ : EuclideanSpace ℝ (Fin d)) :
    √(lambdaMin Φ μ π_b) * ‖θ‖ ≤ weightedDNorm μ π_b (linApprox Φ θ) := by
  rw [← Real.sqrt_sq (norm_nonneg θ), weightedDNorm_def, ← Real.sqrt_mul (lambdaMin_nonneg Φ hW)]
  exact Real.sqrt_le_sqrt (lambdaMin_mul_norm_sq_le Φ μ π_b θ)
theorem lambdaMin_le_one [NeZero d] (hΦ : IsNormalizedFeature Φ)
    (hW : ∀ sa, 0 ≤ saStationaryWeight μ π_b sa)
    (hsum : ∑ sa : S × A, saStationaryWeight μ π_b sa = 1) : lambdaMin Φ μ π_b ≤ 1 := by
  set u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1; have hu : ‖u‖ = 1 := by simp [u]
  exact Real.sqrt_le_one.mp <| by
    simpa [hu] using ((sqrt_lambdaMin_mul_norm_le Φ hW u).trans
      ((weightedDNorm_le_norm hW hsum _).trans ((norm_linApprox_le_norm hΦ u).trans hu.le)))
theorem lambdaMin_of_gramMatrix_eq_smul_one [NeZero d] {σ : ℝ}
    (hG : gramMatrix Φ μ π_b = σ • (1 : Matrix (Fin d) (Fin d) ℝ)) : lambdaMin Φ μ π_b = σ := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambdaMin Φ μ π_b
  set hH := gramMatrix_isHermitian Φ μ π_b; set v := hH.eigenvectorBasis i
  rw [← hi, ← weightedDNormSq_eigenvectorBasis, ← inner_gramOp_self, show gramOp Φ μ π_b v =
    σ • v from WithLp.ofLp_injective 2 (by simp [gramOp_ofLp, hG, Matrix.smul_mulVec]),
    real_inner_smul_right, real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 i,
    one_pow, mul_one]
section FullRankProj
variable (hRank : HasFullColumnRank Φ) (hW : ∀ sa, 0 < saStationaryWeight μ π_b sa)
include hRank hW
theorem lambdaMin_pos : 0 < lambdaMin Φ μ π_b := by
  by_cases hd : d = 0; · simp [lambdaMin_def, hd]
  have : NeZero d := ⟨hd⟩; obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambdaMin Φ μ π_b
  set v := (gramMatrix_isHermitian Φ μ π_b).eigenvectorBasis i
  have hne : linApprox Φ v ≠ 0 := fun h0 ↦
    (gramMatrix_isHermitian Φ μ π_b).eigenvectorBasis.orthonormal.ne_zero i <|
      (hasFullColumnRank_iff_injective_linApprox Φ).mp hRank (by rw [h0, linApprox_zero])
  rw [← hi, ← weightedDNormSq_eigenvectorBasis]; exact lt_of_le_of_ne
    (weightedDNormSq_nonneg (fun sa ↦ (hW sa).le) _)
    (Ne.symm ((weightedDNormSq_eq_zero_iff hW).not.mpr hne))
private theorem gramOp_injective : Function.Injective (gramOp Φ μ π_b) := fun θ₁ θ₂ h ↦ by
  have hle := lambdaMin_mul_norm_sq_le_inner Φ μ π_b (θ₁ - θ₂)
  have hsub : gramOp Φ μ π_b (θ₁ - θ₂) = 0 := WithLp.ofLp_injective 2 (by
    rw [gramOp_ofLp, WithLp.ofLp_sub, Matrix.mulVec_sub, ← gramOp_ofLp, ← gramOp_ofLp, h,
      sub_self]; rfl)
  rw [hsub, inner_zero_right] at hle; exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle (lambdaMin_pos hRank hW)) (sq_nonneg _))))
theorem isUnit_gramMatrix : IsUnit (gramMatrix Φ μ π_b) :=
  (Matrix.mulVec_injective_iff_isUnit (A := gramMatrix Φ μ π_b)).mp fun _ _ h ↦
    congr_arg WithLp.ofLp (gramOp_injective hRank hW (WithLp.ofLp_injective 2 h))

/-! ### Part 3: Weighted Projection, Projected Bellman Operator, and Approximation Error -/
theorem gramOp_projParam (Q : S × A → ℝ) :
    gramOp Φ μ π_b (projParam Φ μ π_b Q) = gramRhs Φ μ π_b Q := WithLp.ofLp_injective 2 (by
  rw [gramOp_ofLp, projParam_ofLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMatrix hRank hW)), Matrix.one_mulVec])
theorem eq_projParam_iff {θ : EuclideanSpace ℝ (Fin d)} {Q : S × A → ℝ} :
    θ = projParam Φ μ π_b Q ↔ gramOp Φ μ π_b θ = gramRhs Φ μ π_b Q :=
  ⟨fun h ↦ h ▸ gramOp_projParam hRank hW Q,
    fun h ↦ gramOp_injective hRank hW (h.trans (gramOp_projParam hRank hW Q).symm)⟩
theorem projParam_linApprox (θ : EuclideanSpace ℝ (Fin d)) : projParam Φ μ π_b (linApprox Φ θ) =
    θ := ((eq_projParam_iff hRank hW).mpr (gramRhs_linApprox Φ μ π_b θ).symm).symm
theorem projW_linApprox (θ : EuclideanSpace ℝ (Fin d)) :
    projW Φ μ π_b (linApprox Φ θ) = linApprox Φ θ := by
  rw [projW_def, projParam_linApprox hRank hW]
theorem projW_eq_self_of_mem {Q : S × A → ℝ} (hQ : Q ∈ featureSubspace Φ) : projW Φ μ π_b Q = Q :=
  by obtain ⟨θ, rfl⟩ := mem_featureSubspace_iff.mp hQ; exact projW_linApprox hRank hW θ
theorem projW_idem (Q : S × A → ℝ) : projW Φ μ π_b (projW Φ μ π_b Q) = projW Φ μ π_b Q :=
  projW_eq_self_of_mem hRank hW (projW_mem_featureSubspace Φ μ π_b Q)
theorem weightedDInner_linApprox_sub_projW (θ : EuclideanSpace ℝ (Fin d)) (Q : S × A → ℝ) :
    weightedDInner μ π_b (linApprox Φ θ) (Q - projW Φ μ π_b Q) = 0 := by
  rw [← inner_gramRhs, gramRhs_sub, projW_def, gramRhs_linApprox, gramOp_projParam hRank hW,
    sub_self, inner_zero_right]
/-- Pythagorean identity $\|\Phi \theta - Q\|_D^2 = \|\Phi(\theta - \theta^*)\|_D^2 +
\|\mathrm{Proj}_{\mathcal{W}}(Q) - Q\|_D^2$. -/
theorem weightedDNormSq_linApprox_sub_eq (θ : EuclideanSpace ℝ (Fin d)) (Q : S × A → ℝ) :
    weightedDNormSq μ π_b (linApprox Φ θ - Q) =
      weightedDNormSq μ π_b (linApprox Φ (θ - projParam Φ μ π_b Q)) +
        weightedDNormSq μ π_b (projW Φ μ π_b Q - Q) := by
  rw [show linApprox Φ θ - Q = linApprox Φ (θ - projParam Φ μ π_b Q) - (Q - projW Φ μ π_b Q) by
    rw [linApprox_sub, projW_def]; abel, weightedDNormSq_sub,
    weightedDInner_linApprox_sub_projW hRank hW, mul_zero, sub_zero,
    ← neg_sub (projW Φ μ π_b Q) Q, weightedDNormSq_neg]
theorem weightedDNormSq_projW_sub_le (θ : EuclideanSpace ℝ (Fin d)) (Q : S × A → ℝ) :
    weightedDNormSq μ π_b (projW Φ μ π_b Q - Q) ≤ weightedDNormSq μ π_b (linApprox Φ θ - Q) := by
  rw [weightedDNormSq_linApprox_sub_eq hRank hW θ Q]
  linarith [weightedDNormSq_nonneg (fun sa ↦ (hW sa).le) (linApprox Φ (θ - projParam Φ μ π_b Q))]
theorem weightedDNorm_projW_le (Q : S × A → ℝ) :
    weightedDNorm μ π_b (projW Φ μ π_b Q) ≤ weightedDNorm μ π_b Q := by
  have hp := weightedDNormSq_linApprox_sub_eq hRank hW 0 Q
  simp only [linApprox_zero, zero_sub, weightedDNormSq_neg, linApprox_neg, ← projW_def] at hp
  rw [weightedDNorm_def]; exact Real.sqrt_le_sqrt (by
    linarith [weightedDNormSq_nonneg (fun sa ↦ (hW sa).le) (projW Φ μ π_b Q - Q)])
theorem norm_projParam_le (hsum : ∑ sa : S × A, saStationaryWeight μ π_b sa = 1)
    (Q : S × A → ℝ) : ‖projParam Φ μ π_b Q‖ ≤ ‖Q‖ / √(lambdaMin Φ μ π_b) := by
  rw [le_div_iff₀' (Real.sqrt_pos.mpr (lambdaMin_pos hRank hW))]
  exact (sqrt_lambdaMin_mul_norm_le Φ (fun sa ↦ (hW sa).le) (projParam Φ μ π_b Q)).trans
    ((weightedDNorm_projW_le hRank hW Q).trans
      (weightedDNorm_le_norm (fun sa ↦ (hW sa).le) hsum Q))
end FullRankProj
end LambdaMinAndProjProps
/-- Feature-induced norm $\|\theta\|_{\Phi, \infty} = \|\Phi \theta\|_\infty$. -/
def phiInfNorm {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖linApprox Φ θ‖
theorem phiInfNorm_def {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) :
    phiInfNorm Φ = fun θ ↦ ‖linApprox Φ θ‖ := by rfl
private theorem zero_mem_subspace_linfBall {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) {γ : ℝ}
    (hγ₁ : γ < 1) : (0 : S × A → ℝ) ∈ featureSubspace Φ ∩ linfBall (truncRadius γ) :=
  ⟨mem_featureSubspace_iff.mpr ⟨0, linApprox_zero Φ⟩,
    by rw [mem_linfBall_iff, norm_zero]; exact truncRadius_nonneg hγ₁⟩
section ProjectedBellman
variable [Nonempty A] {d : ℕ}
section ProjectedBellmanDefs
variable (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ)
variable (Φ : Matrix (S × A) (Fin d) ℝ) (μ : S → ℝ) (π_b : Matrix S A ℝ)
/-- Projected Bellman operator $(\Phi^\top D \Phi)^{-1} \Phi^\top D \mathcal{H}(\Phi \theta)$. -/
def projectedBellmanOp (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  projParam Φ μ π_b (bellmanOp P R γ (linApprox Φ θ))
theorem projectedBellmanOp_def (θ : EuclideanSpace ℝ (Fin d)) : projectedBellmanOp P R γ Φ μ π_b
    θ = projParam Φ μ π_b (bellmanOp P R γ (linApprox Φ θ)) := by rfl
theorem linApprox_projectedBellmanOp (θ : EuclideanSpace ℝ (Fin d)) :
    linApprox Φ (projectedBellmanOp P R γ Φ μ π_b θ) =
      projW Φ μ π_b (bellmanOp P R γ (linApprox Φ θ)) := by rfl
/-- Truncated projected Bellman operator on state-action value functions. -/
def truncProjBellmanOp (Q : S × A → ℝ) : S × A → ℝ :=
  vecTrunc (truncRadius γ) (projW Φ μ π_b (bellmanOp P R γ Q))
theorem truncProjBellmanOp_def (Q : S × A → ℝ) : truncProjBellmanOp P R γ Φ μ π_b Q =
    vecTrunc (truncRadius γ) (projW Φ μ π_b (bellmanOp P R γ Q)) := by rfl
/-- Function approximation error over the $\ell_\infty$-ball $B_r$. -/
def approxError : ℝ := sSup {e : ℝ | ∃ Q ∈ linfBall (truncRadius γ),
  e = ‖truncProjBellmanOp P R γ Φ μ π_b Q - bellmanOp P R γ Q‖}
theorem approxError_def : approxError P R γ Φ μ π_b = sSup {e : ℝ |
    ∃ Q ∈ linfBall (truncRadius γ),
      e = ‖truncProjBellmanOp P R γ Φ μ π_b Q - bellmanOp P R γ Q‖} := by rfl
/-- Function approximation error over $\mathcal{W} \cap B_r$. -/
def subspaceApproxError : ℝ := sSup {e : ℝ | ∃ Q ∈ featureSubspace Φ ∩ linfBall (truncRadius γ),
  e = ‖truncProjBellmanOp P R γ Φ μ π_b Q - bellmanOp P R γ Q‖}
theorem subspaceApproxError_def : subspaceApproxError P R γ Φ μ π_b = sSup {e : ℝ |
    ∃ Q ∈ featureSubspace Φ ∩ linfBall (truncRadius γ),
      e = ‖truncProjBellmanOp P R γ Φ μ π_b Q - bellmanOp P R γ Q‖} := by rfl
end ProjectedBellmanDefs
section ProjectedBellmanProps
variable {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
variable {Φ : Matrix (S × A) (Fin d) ℝ} {μ : S → ℝ} {π_b : Matrix S A ℝ}
theorem eq_projectedBellmanOp_iff_linApprox_eq_projW (hRank : HasFullColumnRank Φ)
    (θ : EuclideanSpace ℝ (Fin d)) : θ = projectedBellmanOp P R γ Φ μ π_b θ ↔
      linApprox Φ θ = projW Φ μ π_b (bellmanOp P R γ (linApprox Φ θ)) :=
  ⟨fun h ↦ (congr_arg (linApprox Φ) h).trans (linApprox_projectedBellmanOp P R γ Φ μ π_b θ),
    fun h ↦ (hasFullColumnRank_iff_injective_linApprox Φ).mp hRank h⟩
section SurjBellman
variable (hRank : HasFullColumnRank Φ) (hW : ∀ sa, 0 < saStationaryWeight μ π_b sa)
include hRank hW
theorem gramRhs_bellmanOp_sub_eq_zero_iff (θ : EuclideanSpace ℝ (Fin d)) :
    gramRhs Φ μ π_b (bellmanOp P R γ (linApprox Φ θ) - linApprox Φ θ) = 0 ↔
      θ = projectedBellmanOp P R γ Φ μ π_b θ := by
  rw [gramRhs_sub, gramRhs_linApprox, sub_eq_zero, eq_comm, projectedBellmanOp_def,
    eq_projParam_iff hRank hW]
theorem linApprox_projectedBellmanOp_of_surjective (hSurj : Function.Surjective (linApprox Φ))
    (θ : EuclideanSpace ℝ (Fin d)) :
    linApprox Φ (projectedBellmanOp P R γ Φ μ π_b θ) = bellmanOp P R γ (linApprox Φ θ) := by
  rw [linApprox_projectedBellmanOp,
    projW_eq_self_of_mem hRank hW (mem_featureSubspace_iff.mpr (hSurj _))]
theorem phiInfNorm_projectedBellmanOp_sub_le (hP : IsMDPTransition P) (hγ : 0 ≤ γ)
    (hSurj : Function.Surjective (linApprox Φ)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    phiInfNorm Φ (projectedBellmanOp P R γ Φ μ π_b θ₁ -
      projectedBellmanOp P R γ Φ μ π_b θ₂) ≤ γ * phiInfNorm Φ (θ₁ - θ₂) := by
  simp only [phiInfNorm_def, linApprox_sub,
    linApprox_projectedBellmanOp_of_surjective hRank hW hSurj]
  exact norm_bellmanOp_sub_le hP hγ (linApprox Φ θ₁) (linApprox Φ θ₂)
theorem existsUnique_fixedPoint_projectedBellmanOp_of_surjective (hP : IsMDPTransition P)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hSurj : Function.Surjective (linApprox Φ)) :
    ∃! θstar : EuclideanSpace ℝ (Fin d), projectedBellmanOp P R γ Φ μ π_b θstar = θstar ∧
      linApprox Φ θstar = optimalQ P R γ hP hγ₀ hγ₁ := by
  obtain ⟨θstar, hθstar⟩ := hSurj (optimalQ P R γ hP hγ₀ hγ₁)
  refine ⟨θstar, ⟨(hasFullColumnRank_iff_injective_linApprox Φ).mp hRank ?_, hθstar⟩,
    fun θ ⟨hf, _⟩ ↦ (hasFullColumnRank_iff_injective_linApprox Φ).mp hRank
      ((eq_optimalQ_of_bellmanOp_eq hP hγ₀ hγ₁ (by
        rw [← linApprox_projectedBellmanOp_of_surjective hRank hW hSurj, hf])).trans hθstar.symm)⟩
  rw [linApprox_projectedBellmanOp_of_surjective hRank hW hSurj, hθstar,
    bellmanOp_optimalQ hP hγ₀ hγ₁]
end SurjBellman
theorem norm_projValueIter_sub_optimalQ_le (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Qseq : ℕ → S × A → ℝ} (hstep : ∀ t, Qseq (t + 1) = projW Φ μ π_b (bellmanOp P R γ (Qseq t)))
    (T : ℕ) : ‖Qseq T - optimalQ P R γ hP hγ₀ hγ₁‖ ≤
      γ ^ T * ‖Qseq 0 - optimalQ P R γ hP hγ₀ hγ₁‖ + ∑ i ∈ Finset.range T, γ ^ (T - 1 - i) *
        ‖projW Φ μ π_b (bellmanOp P R γ (Qseq i)) - bellmanOp P R γ (Qseq i)‖ := by
  have hQ := bellmanOp_optimalQ (P := P) (R := R) hP hγ₀ hγ₁
  generalize optimalQ P R γ hP hγ₀ hγ₁ = Qstar at hQ ⊢
  induction T with
  | zero => simp
  | succ t ih =>
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (Qseq (t + 1)) (bellmanOp P R γ (Qseq t)) (bellmanOp P R γ Qstar)
    nth_rw 1 [hQ] at htri; nth_rw 2 [hstep t] at htri
    have hsum : ∑ i ∈ Finset.range (t + 1), γ ^ (t - i) *
        ‖projW Φ μ π_b (bellmanOp P R γ (Qseq i)) - bellmanOp P R γ (Qseq i)‖ =
      γ * (∑ i ∈ Finset.range t, γ ^ (t - 1 - i) *
        ‖projW Φ μ π_b (bellmanOp P R γ (Qseq i)) - bellmanOp P R γ (Qseq i)‖) +
        ‖projW Φ μ π_b (bellmanOp P R γ (Qseq t)) - bellmanOp P R γ (Qseq t)‖ := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_; have := Finset.mem_range.mp hi
      rw [show t - i = (t - 1 - i) + 1 by omega, pow_succ', mul_assoc]
    simp only [Nat.add_sub_cancel]; have hmul := mul_le_mul_of_nonneg_left ih hγ₀
    rw [mul_add, ← mul_assoc, ← pow_succ'] at hmul
    linarith [norm_bellmanOp_sub_le (R := R) hP hγ₀ (Qseq t) Qstar]
section ApproxErrorBounds
variable (hP : IsMDPTransition P) (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
include hP hR hγ₀ hγ₁
theorem norm_truncProjBellmanOp_sub_bellmanOp_le_norm_projW_sub {Q : S × A → ℝ}
    (hQ : ‖Q‖ ≤ truncRadius γ) : ‖truncProjBellmanOp P R γ Φ μ π_b Q - bellmanOp P R γ Q‖ ≤
      ‖projW Φ μ π_b (bellmanOp P R γ Q) - bellmanOp P R γ Q‖ :=
  norm_vecTrunc_sub_bellmanOp_le hP hR hγ₀ hγ₁ hQ (projW Φ μ π_b (bellmanOp P R γ Q))
private theorem bddAbove_approxError_set : BddAbove {e : ℝ | ∃ Q ∈ linfBall (truncRadius γ),
    e = ‖truncProjBellmanOp P R γ Φ μ π_b Q - bellmanOp P R γ Q‖} := by
  refine ⟨2 * truncRadius γ, ?_⟩; rintro e ⟨Q, hQ, rfl⟩; rw [truncProjBellmanOp_def]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_vecTrunc_le (truncRadius_nonneg hγ₁) _)
    (norm_bellmanOp_le_truncRadius hP hR hγ₀ hγ₁ (mem_linfBall_iff.mp hQ))).trans_eq (by ring))
theorem norm_truncProjBellmanOp_sub_bellmanOp_le_approxError {Q : S × A → ℝ}
    (hQ : ‖Q‖ ≤ truncRadius γ) :
    ‖truncProjBellmanOp P R γ Φ μ π_b Q - bellmanOp P R γ Q‖ ≤ approxError P R γ Φ μ π_b :=
  le_csSup (bddAbove_approxError_set hP hR hγ₀ hγ₁) ⟨Q, mem_linfBall_iff.mpr hQ, rfl⟩
theorem norm_truncProjBellmanOp_sub_bellmanOp_le_subspaceApproxError {Q : S × A → ℝ}
    (hQ_mem : Q ∈ featureSubspace Φ) (hQ_norm : ‖Q‖ ≤ truncRadius γ) :
    ‖truncProjBellmanOp P R γ Φ μ π_b Q - bellmanOp P R γ Q‖ ≤
      subspaceApproxError P R γ Φ μ π_b := by
  refine le_csSup ((bddAbove_approxError_set (Φ := Φ) (μ := μ) (π_b := π_b) hP hR hγ₀ hγ₁).mono
    ?_) ⟨Q, ⟨hQ_mem, mem_linfBall_iff.mpr hQ_norm⟩, rfl⟩
  rintro e ⟨Q', hQ', rfl⟩; exact ⟨Q', hQ'.2, rfl⟩
theorem subspaceApproxError_nonneg : 0 ≤ subspaceApproxError P R γ Φ μ π_b :=
  (norm_nonneg _).trans (norm_truncProjBellmanOp_sub_bellmanOp_le_subspaceApproxError hP hR hγ₀
    hγ₁ (zero_mem_subspace_linfBall Φ hγ₁).1
    (mem_linfBall_iff.mp (zero_mem_subspace_linfBall Φ hγ₁).2))
theorem subspaceApproxError_le_approxError :
    subspaceApproxError P R γ Φ μ π_b ≤ approxError P R γ Φ μ π_b := by
  refine csSup_le_csSup (bddAbove_approxError_set hP hR hγ₀ hγ₁)
    ⟨_, 0, zero_mem_subspace_linfBall Φ hγ₁, rfl⟩ ?_; rintro e ⟨Q, hQ, rfl⟩; exact ⟨Q, hQ.2, rfl⟩
theorem approxError_nonneg : 0 ≤ approxError P R γ Φ μ π_b :=
  (subspaceApproxError_nonneg (Φ := Φ) (μ := μ) (π_b := π_b) hP hR hγ₀ hγ₁).trans
    (subspaceApproxError_le_approxError hP hR hγ₀ hγ₁)
section ApproxZero
variable (hRank : HasFullColumnRank Φ) (hW : ∀ sa, 0 < saStationaryWeight μ π_b sa)
include hRank hW
theorem norm_projParam_bellmanOp_vecTrunc_le
    (hsum : ∑ sa : S × A, saStationaryWeight μ π_b sa = 1) (Q : S × A → ℝ) :
    ‖projParam Φ μ π_b (bellmanOp P R γ (vecTrunc (truncRadius γ) Q))‖ ≤
      1 / (√(lambdaMin Φ μ π_b) * (1 - γ)) :=
  (norm_projParam_le hRank hW hsum _).trans ((div_le_div_of_nonneg_right
    (norm_bellmanOp_le_truncRadius hP hR hγ₀ hγ₁ (norm_vecTrunc_le (truncRadius_nonneg hγ₁) Q))
    (Real.sqrt_nonneg _)).trans_eq (by rw [truncRadius_def, div_div, mul_comm (1 - γ)]))
theorem approxError_eq_zero_of_bellman_complete
    (hComp : ∀ Q ∈ linfBall (truncRadius γ), bellmanOp P R γ Q ∈ featureSubspace Φ) :
    approxError P R γ Φ μ π_b = 0 := by
  refine le_antisymm (csSup_le ⟨_, 0, (zero_mem_subspace_linfBall Φ hγ₁).2, rfl⟩ ?_)
    (approxError_nonneg hP hR hγ₀ hγ₁)
  rintro e ⟨Q, hQ, rfl⟩; rw [truncProjBellmanOp_def, projW_eq_self_of_mem hRank hW (hComp Q hQ),
    (vecTrunc_eq_self_iff (truncRadius_nonneg hγ₁)).mpr
      (norm_bellmanOp_le_truncRadius hP hR hγ₀ hγ₁ (mem_linfBall_iff.mp hQ)), sub_self, norm_zero]
theorem approxError_eq_zero_of_surjective (hSurj : Function.Surjective (linApprox Φ)) :
    approxError P R γ Φ μ π_b = 0 := approxError_eq_zero_of_bellman_complete hP hR hγ₀ hγ₁ hRank
  hW fun Q _ ↦ mem_featureSubspace_iff.mpr (hSurj (bellmanOp P R γ Q))
theorem subspaceApproxError_eq_zero_of_bellman_complete
    (hComp : ∀ Q ∈ featureSubspace Φ, bellmanOp P R γ Q ∈ featureSubspace Φ) :
    subspaceApproxError P R γ Φ μ π_b = 0 := by
  refine le_antisymm (csSup_le ⟨_, 0, zero_mem_subspace_linfBall Φ hγ₁, rfl⟩ ?_)
    (subspaceApproxError_nonneg hP hR hγ₀ hγ₁)
  rintro e ⟨Q, ⟨hQW, hQr⟩, rfl⟩
  rw [truncProjBellmanOp_def, projW_eq_self_of_mem hRank hW (hComp Q hQW),
    (vecTrunc_eq_self_iff (truncRadius_nonneg hγ₁)).mpr
      (norm_bellmanOp_le_truncRadius hP hR hγ₀ hγ₁ (mem_linfBall_iff.mp hQr)),
    sub_self, norm_zero]
theorem subspaceApproxError_eq_zero_of_surjective (hSurj : Function.Surjective (linApprox Φ)) :
    subspaceApproxError P R γ Φ μ π_b = 0 := subspaceApproxError_eq_zero_of_bellman_complete hP hR
  hγ₀ hγ₁ hRank hW fun Q _ ↦ mem_featureSubspace_iff.mpr (hSurj (bellmanOp P R γ Q))
end ApproxZero
end ApproxErrorBounds
end ProjectedBellmanProps
end ProjectedBellman
end WeightedDNorm
end Papers.arxiv_2203_02628
