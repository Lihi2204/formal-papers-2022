module

public import PaperLib.Probability.MarkovChain.Unichain
public import TauCeti.Probability.Process.PathLaw.Shift

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Deterministic Finite-Memory Bias Estimation: Core Definitions and Nested Markov Lemma

Core definitions for deterministic finite-memory estimation of a Bernoulli parameter
$\theta \in [0, 1]$ (`EstimationProcedure`, `transitionMatrix`, `cesaroRiskAt`, `asymptoticRisk`,
`minimaxRisk`), the stationary cut-flow balance lemma (`stationaryProcess_flow_eq`,
`stationaryProcess_flow_compl_eq`, and Markov specialization `sum_flow_eq_of_isStationaryMeasure`),
and the stationary distribution formula for nested Markov chains (`NestedMarkovSystem`).

## Main declarations

* `Papers.arxiv_2206_09390.EstimationProcedure`: deterministic $S$-state estimation machine
  $(s_{\mathrm{init}}, f, \hat{\theta})$ with $f : \mathrm{Fin}\, S \times \mathrm{Bool} \to
  \mathrm{Fin}\, S$ and $\hat{\theta} : \mathrm{Fin}\, S \to [0, 1]$.
* `Papers.arxiv_2206_09390.transitionMatrix`: row-stochastic transition matrix of the induced
  Markov chain $\{M_n\}$ under $\mathrm{Bern}(\theta)$.
* `Papers.arxiv_2206_09390.asymptoticRisk`: asymptotic Cesàro quadratic risk
  $R_\theta(f, \hat{\theta})$.
* `Papers.arxiv_2206_09390.minimaxRisk`: deterministic minimax risk $R(S)$.
* `Papers.arxiv_2206_09390.stationaryProcess_flow_eq` &
  `Papers.arxiv_2206_09390.stationaryProcess_flow_compl_eq`: cut-flow balance for any
  stationary process $\{X_n\}$ across any measurable partition $C \sqcup C' = S$
  (Lemma 2 / `lem:flow`), plus finite-Markov specialization `sum_flow_eq_of_isStationaryMeasure`.
* `Papers.arxiv_2206_09390.NestedMarkovSystem`: nested Markov partition with entry states and
  stationary block probability formula
  $\pi_k = \frac{\mathbb{E}[T_k]\mu_k}{\sum_j \mathbb{E}[T_j]\mu_j}$ (Lemma 1 / `lem:Qn_stat`).

## Source correspondence

`estimation_colt.tex` (`arXiv:2206.09390v1`):
* Section 1 (`eq:init`–`eq:MSE`, lines 84–96): `EstimationProcedure`, `transitionMatrix`,
  `cesaroRiskAt`, `asymptoticRisk`, `minimaxRisk`.
* Section 2 (`eq:QnDef`–`eq:MSEnestMark`, Lemma 1 / `lem:Qn_stat`, lines 178–207 & 427–477):
  `NestedMarkovSystem`, `NestedMarkovSystem.stationary_block_prob_eq`.
* Section 3 (Lemma 2 / `lem:flow`, lines 400–424): `stationaryProcess_flow_eq`,
  `stationaryProcess_flow_compl_eq`, `flow_eq_of_equal_marginals`,
  `sum_flow_eq_of_isStationaryMeasure`.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2206_09390

/-! ### 1. Deterministic Finite-Memory Estimation Procedures and Risk -/

/-- A deterministic $S$-state estimation procedure for a Bernoulli bias $\theta \in [0, 1]$,
consisting of an initial state $s_{\mathrm{init}} \in \mathrm{Fin}\, S$, a deterministic state
transition function $f : \mathrm{Fin}\, S \times \mathrm{Bool} \to \mathrm{Fin}\, S$, and an
estimate map $\hat{\theta} : \mathrm{Fin}\, S \to [0, 1]$. -/
@[ext]
structure EstimationProcedure (S : ℕ) where
  /-- Predetermined initial memory state $s_{\mathrm{init}}$. -/
  s_init : Fin S
  /-- Deterministic time-invariant state update rule $f(s, x)$. -/
  update : Fin S → Bool → Fin S
  /-- State-dependent bias estimate $\hat{\theta}(s)$. -/
  est : Fin S → ℝ
  /-- Every output estimate lies in $[0, 1]$. -/
  est_mem : ∀ s : Fin S, est s ∈ Set.Icc (0 : ℝ) 1

lemma EstimationProcedure.est_nonneg {S : ℕ} (proc : EstimationProcedure S) (s : Fin S) :
    0 ≤ proc.est s :=
  (proc.est_mem s).1

lemma EstimationProcedure.est_le_one {S : ℕ} (proc : EstimationProcedure S) (s : Fin S) :
    proc.est s ≤ 1 :=
  (proc.est_mem s).2

/-- Transition matrix $P(\theta)$ of the Markov chain $\{M_n\}$ induced by driving transition
function $f : \mathrm{Fin}\, S \times \mathrm{Bool} \to \mathrm{Fin}\, S$ with i.i.d.
$\mathrm{Bern}(\theta)$ inputs. -/
@[expose] noncomputable def transitionMatrix {S : ℕ} (f : Fin S → Bool → Fin S) (θ : ℝ) :
    Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun i j ↦ (if f i false = j then 1 - θ else 0) + (if f i true = j then θ else 0)

@[simp]
lemma transitionMatrix_apply {S : ℕ} (f : Fin S → Bool → Fin S) (θ : ℝ) (i j : Fin S) :
    transitionMatrix f θ i j =
      (if f i false = j then 1 - θ else 0) + (if f i true = j then θ else 0) :=
  rfl

/-- For every $\theta \in [0, 1]$, `transitionMatrix f θ` is row-stochastic. -/
theorem isStochasticMatrix_transitionMatrix {S : ℕ} (f : Fin S → Bool → Fin S) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsStochasticMatrix (transitionMatrix f θ) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [transitionMatrix_apply]
    split_ifs <;> linarith [hθ.1, hθ.2]
  · simp only [transitionMatrix_apply, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring

/-- Finite-horizon Cesàro average quadratic risk
$\frac{1}{n}\sum_{i=1}^n \mathbb{E}_\theta[(\hat{\theta}(M_i) - \theta)^2]$. -/
@[expose] noncomputable def cesaroRiskAt {S : ℕ} (proc : EstimationProcedure S)
    (θ : ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n,
    ∑ s : Fin S, ((transitionMatrix proc.update θ ^ i) proc.s_init s) * (proc.est s - θ) ^ 2

lemma cesaroRiskAt_def {S : ℕ} (proc : EstimationProcedure S) (θ : ℝ) (n : ℕ) :
    cesaroRiskAt proc θ n = (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n,
      ∑ s : Fin S, ((transitionMatrix proc.update θ ^ i) proc.s_init s) * (proc.est s - θ) ^ 2 :=
  rfl

lemma cesaroRiskAt_eq_range {S : ℕ} (proc : EstimationProcedure S) (θ : ℝ) (n : ℕ) :
    cesaroRiskAt proc θ n = (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
      ∑ s : Fin S, ((transitionMatrix proc.update θ ^ (t + 1)) proc.s_init s) *
        (proc.est s - θ) ^ 2 := by
  rw [cesaroRiskAt_def]
  congr 1
  have hmap : Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hm1, hmn⟩
      refine ⟨m - 1, ?_, ?_⟩ <;> omega
    · rintro ⟨t, htn, rfl⟩
      omega
  rw [hmap, Finset.sum_map]
  rfl

/-- Asymptotic quadratic risk
$R_\theta(f, \hat{\theta}) = \lim_{n \to \infty} \frac{1}{n} \sum_{i=1}^n
\mathbb{E}_\theta[(\hat{\theta}(M_i) - \theta)^2]$. -/
@[expose] noncomputable def asymptoticRisk {S : ℕ} (proc : EstimationProcedure S) (θ : ℝ) : ℝ :=
  @dite ℝ (∃ L, Tendsto (cesaroRiskAt proc θ) atTop (𝓝 L)) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

lemma asymptoticRisk_eq_of_tendsto {S : ℕ} (proc : EstimationProcedure S) (θ : ℝ) {L : ℝ}
    (hL : Tendsto (cesaroRiskAt proc θ) atTop (𝓝 L)) :
    asymptoticRisk proc θ = L := by
  unfold asymptoticRisk
  split_ifs with hex
  · exact tendsto_nhds_unique (Classical.choose_spec hex) hL
  · exact False.elim (hex ⟨L, hL⟩)

/-- Pointwise equality of finite-horizon Cesàro risk implies equality of asymptotic risk. -/
lemma asymptoticRisk_congr {S₁ S₂ : ℕ} {proc₁ : EstimationProcedure S₁}
    {proc₂ : EstimationProcedure S₂} {θ : ℝ}
    (h : ∀ n : ℕ, cesaroRiskAt proc₁ θ n = cesaroRiskAt proc₂ θ n) :
    asymptoticRisk proc₁ θ = asymptoticRisk proc₂ θ := by
  have hfun : cesaroRiskAt proc₁ θ = cesaroRiskAt proc₂ θ := funext h
  by_cases h1 : ∃ L, Tendsto (cesaroRiskAt proc₁ θ) atTop (𝓝 L)
  · rcases h1 with ⟨L, hL⟩
    have hL2 : Tendsto (cesaroRiskAt proc₂ θ) atTop (𝓝 L) := hfun ▸ hL
    rw [asymptoticRisk_eq_of_tendsto proc₁ θ hL, asymptoticRisk_eq_of_tendsto proc₂ θ hL2]
  · have h2 : ¬ ∃ L, Tendsto (cesaroRiskAt proc₂ θ) atTop (𝓝 L) := fun hex ↦ h1 (hfun ▸ hex)
    unfold asymptoticRisk
    simp only [h1, h2, ↓reduceDIte]

private lemma pow_isStochasticMatrix {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsStochasticMatrix P) (k : ℕ) :
    IsStochasticMatrix (P ^ k) := by
  induction k with
  | zero =>
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [pow_zero, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih.1 i m) (hP.1 m j)
    · simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hP.2, mul_one]
      exact ih.2 i

lemma cesaroRiskAt_nonneg {S : ℕ} (proc : EstimationProcedure S) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ cesaroRiskAt proc θ n := by
  rw [cesaroRiskAt_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s _ ↦ ?_)
  exact mul_nonneg
    ((pow_isStochasticMatrix (isStochasticMatrix_transitionMatrix proc.update hθ) i).1 _ _)
    (sq_nonneg _)

lemma cesaroRiskAt_le_one {S : ℕ} (proc : EstimationProcedure S) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    cesaroRiskAt proc θ n ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp [cesaroRiskAt_def]
  have hP := isStochasticMatrix_transitionMatrix proc.update hθ
  have hinner : ∀ i : ℕ, ∑ s : Fin S, ((transitionMatrix proc.update θ ^ i) proc.s_init s) *
      (proc.est s - θ) ^ 2 ≤ 1 := by
    intro i
    have hpow := pow_isStochasticMatrix hP i
    calc ∑ s : Fin S, ((transitionMatrix proc.update θ ^ i) proc.s_init s) * (proc.est s - θ) ^ 2
        ≤ ∑ s : Fin S, ((transitionMatrix proc.update θ ^ i) proc.s_init s) * 1 := by
          refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hpow.1 _ _)
          have h1 : -1 ≤ proc.est s - θ := by linarith [proc.est_nonneg s, hθ.2]
          have h2 : proc.est s - θ ≤ 1 := by linarith [proc.est_le_one s, hθ.1]
          nlinarith
      _ = 1 := by simp [hpow.2]
  rw [cesaroRiskAt_def]
  have hsum : ∑ i ∈ Finset.Icc 1 n, ∑ s : Fin S,
      ((transitionMatrix proc.update θ ^ i) proc.s_init s) * (proc.est s - θ) ^ 2 ≤ n := by
    calc ∑ i ∈ Finset.Icc 1 n, _ ≤ ∑ _i ∈ Finset.Icc 1 n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hinner i
      _ = n := by simp [Nat.card_Icc]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [one_div, inv_mul_le_iff₀ hnpos]
  linarith

/-- When `transitionMatrix proc.update θ` is unichain with stationary distribution $\pi$,
$R_\theta(f, \hat{\theta}) = \sum_s \pi(s)(\hat{\theta}(s) - \theta)^2$. -/
theorem asymptoticRisk_eq_sum_stationary {S : ℕ} (proc : EstimationProcedure S) (θ : ℝ)
    (hU : (transitionMatrix proc.update θ).IsUnichain) :
    asymptoticRisk proc θ = ∑ s : Fin S, hU.stationary s * (proc.est s - θ) ^ 2 := by
  apply asymptoticRisk_eq_of_tendsto
  set P := transitionMatrix proc.update θ
  have hterm : ∀ n : ℕ, cesaroRiskAt proc θ n =
      ∑ x : Fin S, ∑ s : Fin S,
        ((1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (P ^ t) proc.s_init x) *
          (P x s * (proc.est s - θ) ^ 2) := by
    intro n
    rw [cesaroRiskAt_eq_range]
    have hstep : ∀ t : ℕ,
        (∑ s : Fin S, ((transitionMatrix proc.update θ ^ (t + 1)) proc.s_init s) *
          (proc.est s - θ) ^ 2) =
        ∑ x : Fin S, ∑ s : Fin S,
          ((P ^ t) proc.s_init x) * (P x s * (proc.est s - θ) ^ 2) := by
      intro t
      rw [pow_succ]
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp [P]
      ring
    simp_rw [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hmul : ∀ t ∈ Finset.range n,
        (1 / (n : ℝ)) * ((P ^ t) proc.s_init x * (P x s * (proc.est s - θ) ^ 2)) =
        ((1 / (n : ℝ)) * (P ^ t) proc.s_init x) * (P x s * (proc.est s - θ) ^ 2) :=
      fun t _ ↦ (mul_assoc _ _ _).symm
    refine (Finset.sum_congr rfl hmul).trans ?_
    rw [← Finset.sum_mul]
  have hlim_inner : ∀ x : Fin S, Tendsto
      (fun n : ℕ ↦ ∑ s : Fin S,
        ((1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (P ^ t) proc.s_init x) *
          (P x s * (proc.est s - θ) ^ 2))
      atTop
      (𝓝 (∑ s : Fin S, hU.stationary x * (P x s * (proc.est s - θ) ^ 2))) := by
    intro x
    induction (Finset.univ : Finset (Fin S)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hU.tendsto_cesaro_pow proc.s_init x).mul_const _).add ih
  let g_outer : Fin S → ℕ → ℝ := fun x n ↦ ∑ s : Fin S,
    ((1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (P ^ t) proc.s_init x) *
      (P x s * (proc.est s - θ) ^ 2)
  let l_outer : Fin S → ℝ := fun x ↦ ∑ s : Fin S,
    hU.stationary x * (P x s * (proc.est s - θ) ^ 2)
  have hlim : Tendsto (fun n : ℕ ↦ ∑ x : Fin S, g_outer x n)
      atTop (𝓝 (∑ x : Fin S, l_outer x)) := by
    generalize (Finset.univ : Finset (Fin S)) = U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hlim_inner a).add ih
  rw [funext hterm]
  convert hlim using 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  symm
  have hstat_s : (∑ x : Fin S, hU.stationary x * P x s) = hU.stationary s := by
    simpa [Matrix.vecMul, dotProduct] using congrFun hU.isStationaryMeasure_stationary s
  calc ∑ x : Fin S, hU.stationary x * (P x s * (proc.est s - θ) ^ 2)
      = (∑ x : Fin S, hU.stationary x * P x s) * (proc.est s - θ) ^ 2 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = hU.stationary s * (proc.est s - θ) ^ 2 := by rw [hstat_s]

/-- Worst-case asymptotic risk $\sup_{\theta \in [0, 1]} R_\theta(f, \hat{\theta})$ of a
deterministic estimation procedure. -/
@[expose] noncomputable def worstCaseRisk {S : ℕ} (proc : EstimationProcedure S) : ℝ :=
  sSup {r : ℝ | ∃ θ ∈ Set.Icc (0 : ℝ) 1, r = asymptoticRisk proc θ}

/-- Minimax deterministic asymptotic risk
$R(S) = \inf_{f, \hat{\theta}} \sup_{\theta \in [0, 1]} R_\theta(f, \hat{\theta})$. -/
@[expose] noncomputable def minimaxRisk (S : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ proc : EstimationProcedure S, r = worstCaseRisk proc}

lemma asymptoticRisk_nonneg {S : ℕ} (proc : EstimationProcedure S) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ asymptoticRisk proc θ := by
  unfold asymptoticRisk
  split_ifs with hconv
  · exact ge_of_tendsto' (Classical.choose_spec hconv) (cesaroRiskAt_nonneg proc hθ)
  · exact le_rfl

lemma asymptoticRisk_le_one {S : ℕ} (proc : EstimationProcedure S) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    asymptoticRisk proc θ ≤ 1 := by
  unfold asymptoticRisk
  split_ifs with hconv
  · exact le_of_tendsto' (Classical.choose_spec hconv) (cesaroRiskAt_le_one proc hθ)
  · exact zero_le_one

lemma worstCaseRisk_nonneg {S : ℕ} (proc : EstimationProcedure S) :
    0 ≤ worstCaseRisk proc := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  refine (asymptoticRisk_nonneg proc h0).trans (le_csSup ?_ ⟨0, h0, rfl⟩)
  exact ⟨1, by rintro r ⟨θ, hθ, rfl⟩; exact asymptoticRisk_le_one proc hθ⟩

lemma worstCaseRisk_le_of_forall {S : ℕ} (proc : EstimationProcedure S) {B : ℝ}
    (hB : ∀ θ ∈ Set.Icc (0 : ℝ) 1, asymptoticRisk proc θ ≤ B) :
    worstCaseRisk proc ≤ B := by
  refine csSup_le ⟨asymptoticRisk proc 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro r ⟨θ, hθ, rfl⟩
  exact hB θ hθ

lemma minimaxRisk_le_of_procedure {S : ℕ} (proc : EstimationProcedure S) {B : ℝ}
    (hB : ∀ θ ∈ Set.Icc (0 : ℝ) 1, asymptoticRisk proc θ ≤ B) :
    minimaxRisk S ≤ B := by
  refine (csInf_le ⟨0, by rintro r ⟨p, rfl⟩; exact worstCaseRisk_nonneg p⟩
    (show worstCaseRisk proc ∈ {r : ℝ | ∃ p : EstimationProcedure S, r = worstCaseRisk p}
      from ⟨proc, rfl⟩)).trans (worstCaseRisk_le_of_forall proc hB)

lemma le_minimaxRisk_of_forall {S : ℕ} [NeZero S] {L : ℝ}
    (hL : ∀ proc : EstimationProcedure S, ∃ θ ∈ Set.Icc (0 : ℝ) 1, L ≤ asymptoticRisk proc θ) :
    L ≤ minimaxRisk S := by
  have hSpos : 0 < S := NeZero.pos S
  let p₀ : EstimationProcedure S :=
    EstimationProcedure.mk (Fin.mk 0 hSpos) (fun s _ ↦ s) (fun _ ↦ 0)
      (fun _ ↦ And.intro le_rfl zero_le_one)
  have hne : Set.Nonempty {r : ℝ | ∃ proc : EstimationProcedure S, r = worstCaseRisk proc} :=
    Exists.intro (worstCaseRisk p₀) (Exists.intro p₀ rfl)
  refine le_csInf hne ?_
  rintro r ⟨proc, rfl⟩
  rcases hL proc with ⟨θ, hθ, hθL⟩
  refine hθL.trans (le_csSup ?_ ⟨θ, hθ, rfl⟩)
  exact ⟨1, by rintro y ⟨θ', hθ', rfl⟩; exact asymptoticRisk_le_one proc hθ'⟩

/-! ### 2. Stationary Cut-Flow Balance (Lemma 2 / `lem:flow`) -/

/-- **Cut-flow balance for processes with equal one-step marginals**: if $X_n$ and $X_{n+1}$
have equal marginal distributions on a finite measure space $(\Omega, \mu)$ and
$\mathcal{C} \sqcup \mathcal{C}' = \mathcal{S}$ is a measurable partition of the state space,
then $\mu(X_n \in \mathcal{C}, X_{n+1} \in \mathcal{C}') =
\mu(X_n \in \mathcal{C}', X_{n+1} \in \mathcal{C})$. -/
theorem flow_eq_of_equal_marginals {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → S} {n : ℕ}
    (hXn : AEMeasurable (X n) μ) (hXsucc : AEMeasurable (X (n + 1)) μ)
    (hstat : ∀ A : Set S, MeasurableSet A → μ (X (n + 1) ⁻¹' A) = μ (X n ⁻¹' A))
    {C C' : Set S} (hC : MeasurableSet C) (hC' : MeasurableSet C')
    (hdisj : Disjoint C C') (huniv : C ∪ C' = Set.univ) :
    μ (X n ⁻¹' C ∩ X (n + 1) ⁻¹' C') = μ (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C) := by
  have hdisj1 : Disjoint (X n ⁻¹' C ∩ X (n + 1) ⁻¹' C') (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C') := by
    rw [Set.disjoint_iff]
    intro ω ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    exact Set.disjoint_left.mp hdisj h1 h2
  have hunion1 :
      (X n ⁻¹' C ∩ X (n + 1) ⁻¹' C') ∪ (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C') =
        X (n + 1) ⁻¹' C' := by
    ext ω
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      have hmem : X n ω ∈ C ∪ C' := by rw [huniv]; trivial
      rcases hmem with hC_mem | hC'_mem
      · exact Or.inl ⟨hC_mem, h⟩
      · exact Or.inr ⟨hC'_mem, h⟩
  have hdisj2 : Disjoint (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C') (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C) := by
    rw [Set.disjoint_iff]
    intro ω ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    exact Set.disjoint_left.mp hdisj h2 h1
  have hunion2 :
      (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C') ∪ (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C) =
        X n ⁻¹' C' := by
    ext ω
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hmem : X (n + 1) ω ∈ C ∪ C' := by rw [huniv]; trivial
      rcases hmem with hC_mem | hC'_mem
      · exact Or.inr ⟨h, hC_mem⟩
      · exact Or.inl ⟨h, hC'_mem⟩
  have hnC' : NullMeasurableSet (X n ⁻¹' C') μ := hXn.nullMeasurableSet_preimage hC'
  have hsC : NullMeasurableSet (X (n + 1) ⁻¹' C) μ := hXsucc.nullMeasurableSet_preimage hC
  have hsC' : NullMeasurableSet (X (n + 1) ⁻¹' C') μ := hXsucc.nullMeasurableSet_preimage hC'
  have hm1 : μ (X (n + 1) ⁻¹' C') =
      μ (X n ⁻¹' C ∩ X (n + 1) ⁻¹' C') + μ (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C') := by
    conv_lhs => rw [← hunion1]
    exact measure_union₀ (hnC'.inter hsC') hdisj1.aedisjoint
  have hm2 : μ (X n ⁻¹' C') =
      μ (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C') + μ (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C) := by
    conv_lhs => rw [← hunion2]
    exact measure_union₀ (hnC'.inter hsC) hdisj2.aedisjoint
  have heq : μ (X n ⁻¹' C ∩ X (n + 1) ⁻¹' C') + μ (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C') =
      μ (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C) + μ (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C') := by
    calc μ (X n ⁻¹' C ∩ X (n + 1) ⁻¹' C') + μ (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C')
        = μ (X (n + 1) ⁻¹' C') := hm1.symm
      _ = μ (X n ⁻¹' C') := hstat C' hC'
      _ = μ (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C') + μ (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C) := hm2
      _ = μ (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C) + μ (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C') := add_comm _ _
  exact WithTop.add_right_cancel (measure_ne_top μ _) heq

/-- **Lemma 2 (`lem:flow`)**: for any stationary process $\{X_n\}$ over an arbitrary measurable
space $\mathcal{S}$ on a finite measure space $(\Omega, \mu)$ (expressed via left-shift
invariance of its `TauCeti.Probability.pathLaw`) and any measurable disjoint partition
$\mathcal{C} \sqcup \mathcal{C}' = \mathcal{S}$,
$$\mu(X_n \in \mathcal{C}, X_{n+1} \in \mathcal{C}') =
\mu(X_n \in \mathcal{C}', X_{n+1} \in \mathcal{C}).$$ -/
theorem stationaryProcess_flow_eq {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → S}
    (hX : ∀ k, AEMeasurable (X k) μ)
    (hstat : MeasurePreserving (shift S) (pathLaw μ X) (pathLaw μ X))
    (n : ℕ) {C C' : Set S} (hC : MeasurableSet C) (hC' : MeasurableSet C')
    (hdisj : Disjoint C C') (huniv : C ∪ C' = Set.univ) :
    μ (X n ⁻¹' C ∩ X (n + 1) ⁻¹' C') = μ (X n ⁻¹' C' ∩ X (n + 1) ⁻¹' C) := by
  refine flow_eq_of_equal_marginals (hX n) (hX (n + 1)) ?_ hC hC' hdisj huniv
  intro A hA
  have hcoord : ∀ k : ℕ, μ (X k ⁻¹' A) = pathLaw μ X {x : ℕ → S | x k ∈ A} := by
    intro k
    have hpath : AEMeasurable (fun ω i ↦ X i ω) μ := AEMeasurable.of_eval hX
    have hkA : MeasurableSet {x : ℕ → S | x k ∈ A} := hA.preimage (measurable_pi_apply k)
    rw [pathLaw_def, Measure.map_apply_of_aemeasurable hpath hkA]
    rfl
  rw [hcoord (n + 1), hcoord n]
  have hnA : MeasurableSet {x : ℕ → S | x n ∈ A} := hA.preimage (measurable_pi_apply n)
  have hpre : shift S ⁻¹' {x : ℕ → S | x n ∈ A} = {x : ℕ → S | x (n + 1) ∈ A} := by
    ext x; simp [shift_apply]
  rw [← hpre, hstat.measure_preimage hnA.nullMeasurableSet]

/-- **Lemma 2 (`lem:flow`, complement partition form)**: for any stationary process $\{X_n\}$
and any measurable subset $\mathcal{C} \subseteq \mathcal{S}$,
$$\mu(X_n \in \mathcal{C}, X_{n+1} \in \mathcal{C}^c) =
\mu(X_n \in \mathcal{C}^c, X_{n+1} \in \mathcal{C}).$$ -/
theorem stationaryProcess_flow_compl_eq {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → S}
    (hX : ∀ k, AEMeasurable (X k) μ)
    (hstat : MeasurePreserving (shift S) (pathLaw μ X) (pathLaw μ X))
    (n : ℕ) {C : Set S} (hC : MeasurableSet C) :
    μ (X n ⁻¹' C ∩ X (n + 1) ⁻¹' Cᶜ) = μ (X n ⁻¹' Cᶜ ∩ X (n + 1) ⁻¹' C) :=
  stationaryProcess_flow_eq hX hstat n hC hC.compl disjoint_compl_right (Set.union_compl_self C)

/-- Real-valued probability form of Lemma 2 (`lem:flow`). -/
theorem stationaryProcess_flow_real_eq {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → S}
    (hX : ∀ k, AEMeasurable (X k) μ)
    (hstat : MeasurePreserving (shift S) (pathLaw μ X) (pathLaw μ X))
    (n : ℕ) {C : Set S} (hC : MeasurableSet C) :
    μ.real (X n ⁻¹' C ∩ X (n + 1) ⁻¹' Cᶜ) = μ.real (X n ⁻¹' Cᶜ ∩ X (n + 1) ⁻¹' C) := by
  simp only [Measure.real, stationaryProcess_flow_compl_eq hX hstat n hC]

/-- **Stationary cut-flow balance (finite-state Markov specialization)**: for any finite-state
Markov chain with row-stochastic transition matrix $P$ and stationary measure $\mu$, and any
subset $C$ of states, the total probability flux from $C$ to $C^c$ equals the total probability
flux from $C^c$ to $C$. -/
theorem sum_flow_eq_of_isStationaryMeasure {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsStochasticMatrix P) {μ : V → ℝ}
    (hstat : IsStationaryMeasure P μ) (C : Finset V) :
    ∑ x ∈ C, ∑ y ∈ Cᶜ, μ x * P x y = ∑ y ∈ Cᶜ, ∑ x ∈ C, μ y * P y x := by
  have h1 : ∑ y ∈ Cᶜ, μ y =
      ∑ y ∈ Cᶜ, ∑ x ∈ C, μ x * P x y + ∑ y ∈ Cᶜ, ∑ x ∈ Cᶜ, μ x * P x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hy := congrFun hstat y
    simp only [Matrix.vecMul, dotProduct] at hy
    rw [← hy, ← Finset.sum_add_sum_compl C (fun x ↦ μ x * P x y)]
  have h2 : ∑ x ∈ Cᶜ, μ x =
      ∑ x ∈ Cᶜ, ∑ y ∈ C, μ x * P x y + ∑ x ∈ Cᶜ, ∑ y ∈ Cᶜ, μ x * P x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hrowx : ∑ y : V, μ x * P x y = μ x := by
      rw [← Finset.mul_sum, hP.2 x, mul_one]
    conv_lhs => rw [← hrowx, ← Finset.sum_add_sum_compl C (fun y ↦ μ x * P x y)]
  have hswap1 : ∑ y ∈ Cᶜ, ∑ x ∈ C, μ x * P x y = ∑ x ∈ C, ∑ y ∈ Cᶜ, μ x * P x y :=
    Finset.sum_comm
  have hswap2 : ∑ y ∈ Cᶜ, ∑ x ∈ Cᶜ, μ x * P x y = ∑ x ∈ Cᶜ, ∑ y ∈ Cᶜ, μ x * P x y :=
    Finset.sum_comm
  linarith

/-! ### 3. Deterministic Periodic Orbits and Endpoint Risk ($\theta \in \{0, 1\}$) -/

/-- If a deterministic state orbit $o : \mathbb{N} \to \mathrm{Fin}\, S$ is eventually periodic
with period $p \ge 1$ starting at step $T_0$, its Cesàro average converges to the cycle average. -/
theorem tendsto_cesaro_periodic_orbit {S : ℕ} (o : ℕ → Fin S) (g : Fin S → ℝ)
    {T₀ p : ℕ} (hp : 0 < p) (hper : ∀ t : ℕ, T₀ ≤ t → o (t + p) = o t) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n, g (o i))
      atTop (𝓝 ((1 / (p : ℝ)) * ∑ r ∈ Finset.range p, g (o (T₀ + r)))) := by
  have hbound : ∃ B : ℝ, ∀ t : ℕ, |g (o t)| ≤ B := by
    by_cases hS : Nonempty (Fin S)
    · obtain ⟨B, hB⟩ := Finset.exists_le (Finset.univ.image fun s : Fin S ↦ |g s|)
      refine ⟨max B 0, fun t ↦ (hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))).trans
        (le_max_left _ _)⟩
    · exact ⟨0, fun t ↦ False.elim (hS ⟨o t⟩)⟩
  rcases hbound with ⟨B, hB⟩
  set L : ℝ := (1 / (p : ℝ)) * ∑ r ∈ Finset.range p, g (o (T₀ + r))
  have hcycle : ∀ m : ℕ, ∑ r ∈ Finset.range p, g (o (T₀ + m * p + r)) =
      ∑ r ∈ Finset.range p, g (o (T₀ + r)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← ih]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have heq : T₀ + (m + 1) * p + r = (T₀ + m * p + r) + p := by ring
      rw [heq, hper _ (by omega)]
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((2 * ((T₀ : ℝ) + (p : ℝ)) + 1) * (B + 1)) / ε)
  refine ⟨max N₀ (T₀ + p + 1), fun n hn ↦ ?_⟩
  have hn1 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn2 : T₀ + p + 1 ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set M : ℕ := n - T₀
  set q : ℕ := M / p
  set rem : ℕ := M % p
  have hM_eq : M = q * p + rem := by
    have hdiv := (Nat.div_add_mod M p).symm
    rw [Nat.mul_comm] at hdiv
    exact hdiv
  have hrem_lt : rem < p := Nat.mod_lt M hp
  have hIcc : ∑ i ∈ Finset.Icc 1 n, g (o i) =
      (∑ i ∈ Finset.Icc 1 T₀, g (o i)) - g (o T₀) +
      (∑ m ∈ Finset.range q, ∑ r ∈ Finset.range p, g (o (T₀ + m * p + r))) +
      (∑ r ∈ Finset.range (rem + 1), g (o (T₀ + q * p + r))) := by
    have hsplit1 : Finset.Icc 1 n = Finset.Icc 1 T₀ ∪ Finset.Icc (T₀ + 1) n := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj1 : Disjoint (Finset.Icc 1 T₀) (Finset.Icc (T₀ + 1) n) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [hsplit1, Finset.sum_union hdisj1]
    have hshift : ∑ i ∈ Finset.Icc (T₀ + 1) n, g (o i) =
        ∑ k ∈ Finset.Icc 1 M, g (o (T₀ + k)) := by
      have hmap : Finset.Icc (T₀ + 1) n =
          (Finset.Icc 1 M).map ⟨fun k ↦ T₀ + k, add_right_injective T₀⟩ := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hx; exact ⟨x - T₀, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [hmap, Finset.sum_map]
      rfl
    rw [hshift]
    have h0toM : ∑ k ∈ Finset.range (M + 1), g (o (T₀ + k)) =
        g (o T₀) + ∑ k ∈ Finset.Icc 1 M, g (o (T₀ + k)) := by
      rw [Finset.range_eq_Ico]
      have hsp : Finset.Ico 0 (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsp, Finset.sum_insert (by simp)]
      simp
    have hblocks : ∑ k ∈ Finset.range (q * p + (rem + 1)), g (o (T₀ + k)) =
        (∑ m ∈ Finset.range q, ∑ r ∈ Finset.range p, g (o (T₀ + m * p + r))) +
        (∑ r ∈ Finset.range (rem + 1), g (o (T₀ + q * p + r))) := by
      rw [Finset.sum_range_add]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r _ ↦ ?_)
      · induction q with
        | zero => simp
        | succ q' ihq =>
          have hqp : (q' + 1) * p = q' * p + p := by ring
          rw [hqp, Finset.sum_range_add, Finset.sum_range_succ, ihq]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1; congr 1; ring
      · congr 1; congr 1; ring
    have hM1 : M + 1 = q * p + (rem + 1) := by omega
    rw [← hM1] at hblocks
    linarith [h0toM, hblocks]
  simp_rw [hcycle, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hIcc
  have hdiff : (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n, g (o i) - L =
      (1 / (n : ℝ)) * ((∑ i ∈ Finset.Icc 1 T₀, g (o i)) - g (o T₀) +
        (∑ r ∈ Finset.range (rem + 1), g (o (T₀ + q * p + r))) -
        (((T₀ : ℝ) + (rem : ℝ)) * L)) := by
    have hn_cast : (n : ℝ) = (q : ℝ) * (p : ℝ) + ((T₀ : ℝ) + (rem : ℝ)) := by
      have : n = q * p + (T₀ + rem) := by omega
      exact_mod_cast this
    rw [hIcc]
    have hLmul : ((q : ℝ) * (p : ℝ)) * L = (q : ℝ) * ∑ r ∈ Finset.range p, g (o (T₀ + r)) := by
      dsimp [L]; field_simp [hppos.ne']
    calc (1 / (n : ℝ)) * ((∑ i ∈ Finset.Icc 1 T₀, g (o i)) - g (o T₀) +
          (q : ℝ) * ∑ r ∈ Finset.range p, g (o (T₀ + r)) +
          ∑ r ∈ Finset.range (rem + 1), g (o (T₀ + q * p + r))) - L
        = (1 / (n : ℝ)) * ((∑ i ∈ Finset.Icc 1 T₀, g (o i)) - g (o T₀) +
            ((q : ℝ) * (p : ℝ)) * L +
            ∑ r ∈ Finset.range (rem + 1), g (o (T₀ + q * p + r)) - (n : ℝ) * L) := by
          rw [hLmul]; field_simp [hnpos.ne']
      _ = _ := by rw [hn_cast]; ring
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hnpos)]
  have hL_le : |L| ≤ B := by
    dsimp [L]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hppos)]
    calc (1 / (p : ℝ)) * |∑ r ∈ Finset.range p, g (o (T₀ + r))|
        ≤ (1 / (p : ℝ)) * ∑ r ∈ Finset.range p, |g (o (T₀ + r))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (p : ℝ)) * ((p : ℝ) * B) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ r ∈ Finset.range p, |g (o (T₀ + r))| ≤ ∑ _r ∈ Finset.range p, B :=
                Finset.sum_le_sum fun r _ ↦ hB _
            _ = (p : ℝ) * B := by simp
      _ = B := by field_simp [hppos.ne']
  have hnum_le : |(∑ i ∈ Finset.Icc 1 T₀, g (o i)) - g (o T₀) +
      (∑ r ∈ Finset.range (rem + 1), g (o (T₀ + q * p + r))) -
      (((T₀ : ℝ) + (rem : ℝ)) * L)| ≤ (2 * ((T₀ : ℝ) + (p : ℝ)) + 1) * (B + 1) := by
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have h1 : |∑ i ∈ Finset.Icc 1 T₀, g (o i)| ≤ (T₀ : ℝ) * B := by
      calc |∑ i ∈ Finset.Icc 1 T₀, g (o i)| ≤ ∑ i ∈ Finset.Icc 1 T₀, |g (o i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Icc 1 T₀, B := Finset.sum_le_sum fun i _ ↦ hB _
        _ = (T₀ : ℝ) * B := by simp [Nat.card_Icc]
    have h2 : |∑ r ∈ Finset.range (rem + 1), g (o (T₀ + q * p + r))| ≤ (p : ℝ) * B := by
      calc |∑ r ∈ Finset.range (rem + 1), g (o (T₀ + q * p + r))|
            ≤ ∑ r ∈ Finset.range (rem + 1), |g (o (T₀ + q * p + r))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range (rem + 1), B := Finset.sum_le_sum fun r _ ↦ hB _
        _ = ((rem + 1 : ℕ) : ℝ) * B := by simp
        _ ≤ (p : ℝ) * B := by
          have : ((rem + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hrem_lt)
          exact mul_le_mul_of_nonneg_right this hB0
    have hrem_le_p : (rem : ℝ) ≤ (p : ℝ) := by exact_mod_cast hrem_lt.le
    have htri : |(∑ i ∈ Finset.Icc 1 T₀, g (o i)) - g (o T₀) +
        (∑ r ∈ Finset.range (rem + 1), g (o (T₀ + q * p + r))) -
        (((T₀ : ℝ) + (rem : ℝ)) * L)| ≤
        |∑ i ∈ Finset.Icc 1 T₀, g (o i)| + |g (o T₀)| +
        |∑ r ∈ Finset.range (rem + 1), g (o (T₀ + q * p + r))| +
        |((T₀ : ℝ) + (rem : ℝ)) * L| := by
      have ha1 := abs_sub ((∑ i ∈ Finset.Icc 1 T₀, g (o i)) - g (o T₀) +
        ∑ r ∈ Finset.range (rem + 1), g (o (T₀ + q * p + r))) (((T₀ : ℝ) + (rem : ℝ)) * L)
      have ha2 := abs_add_le ((∑ i ∈ Finset.Icc 1 T₀, g (o i)) - g (o T₀))
        (∑ r ∈ Finset.range (rem + 1), g (o (T₀ + q * p + r)))
      have ha3 := abs_sub (∑ i ∈ Finset.Icc 1 T₀, g (o i)) (g (o T₀))
      linarith
    have hterm4 : |((T₀ : ℝ) + (rem : ℝ)) * L| ≤ ((T₀ : ℝ) + (p : ℝ)) * B := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) hL_le (abs_nonneg _) (by positivity)
    have hB_T0 : |g (o T₀)| ≤ B := hB T₀
    have hT0_nonneg : (0 : ℝ) ≤ (T₀ : ℝ) := Nat.cast_nonneg T₀
    have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    nlinarith
  calc (1 / (n : ℝ)) * |(∑ i ∈ Finset.Icc 1 T₀, g (o i)) - g (o T₀) +
        (∑ r ∈ Finset.range (rem + 1), g (o (T₀ + q * p + r))) -
        (((T₀ : ℝ) + (rem : ℝ)) * L)|
      ≤ (1 / (n : ℝ)) * ((2 * ((T₀ : ℝ) + (p : ℝ)) + 1) * (B + 1)) :=
        mul_le_mul_of_nonneg_left hnum_le (by positivity)
    _ < ε := by
        rw [one_div, inv_mul_lt_iff₀ hnpos]
        have hN₀_lt : ((2 * ((T₀ : ℝ) + (p : ℝ)) + 1) * (B + 1)) / ε < (n : ℝ) :=
          hN₀.trans_le (Nat.cast_le.mpr hn1)
        exact (div_lt_iff₀ hε).mp hN₀_lt

/-! ### 4. Nested Markov Structure (Section 2 & Lemma 1 / `lem:Qn_stat`) -/

/-- A nested Markov chain on finite state space `V` partitioned into $K$ disjoint blocks via
$\phi : V \to \mathrm{Fin}\, K$, where every inter-block transition enters block $k$ solely
through a designated entry state $s_k$. -/
structure NestedMarkovSystem (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) where
  /-- Transition matrix $P$ of the full Markov chain $\{M_n\}$. -/
  P : Matrix V V ℝ
  /-- `P` is row-stochastic. -/
  isStochastic : IsStochasticMatrix P
  /-- Partition label $\phi : V \to \mathrm{Fin}\, K$ defining $Q_n = \phi(M_n)$. -/
  blockOf : V → Fin K
  /-- Designated entry state $s_k$ for each block $\mathcal{S}_k$. -/
  entry : Fin K → V
  /-- Each entry state lies in its own block. -/
  blockOf_entry : ∀ k : Fin K, blockOf (entry k) = k
  /-- Every transition into block $j$ from outside block $j$ lands in `entry j`. -/
  enter_through_entry : ∀ x y : V, blockOf x ≠ blockOf y → P x y ≠ 0 → y = entry (blockOf y)
  /-- Transition matrix $P_{\mathrm{samp}}$ of the sampled chain $\{S_n\}$ on $\mathrm{Fin}\, K$. -/
  sampledP : Matrix (Fin K) (Fin K) ℝ
  /-- `sampledP` is row-stochastic. -/
  sampledStochastic : IsStochasticMatrix sampledP
  /-- Sampled chain transitions only between distinct blocks. -/
  sampledDiagZero : ∀ k : Fin K, sampledP k k = 0
  /-- Stationary probability distribution $\mu$ of the sampled chain. -/
  sampledStat : Fin K → ℝ
  /-- $\mu$ is a probability distribution. -/
  sampledStatProb : IsProbDist sampledStat
  /-- $\mu$ is stationary for `sampledP`. -/
  sampledStatMeasure : IsStationaryMeasure sampledP sampledStat
  /-- Expected excursion occupation time $v_k(x)$ at state $x \in \mathcal{S}_k$ before exit. -/
  visitWeight : Fin K → V → ℝ
  /-- Occupation weights are non-negative. -/
  visitWeight_nonneg : ∀ k : Fin K, ∀ x : V, 0 ≤ visitWeight k x
  /-- Occupation weights vanish outside block $k$. -/
  visitWeight_eq_zero_of_ne : ∀ k : Fin K, ∀ x : V, blockOf x ≠ k → visitWeight k x = 0
  /-- Renewal equation inside block $k$:
  $v_k(y) = \mathbf{1}_{y = s_k} + \sum_{x \in \mathcal{S}_k} v_k(x) P(x, y)$. -/
  visitWeight_renewal : ∀ k : Fin K, ∀ y : V, blockOf y = k →
    visitWeight k y = (if y = entry k then 1 else 0) +
      ∑ x ∈ Finset.univ.filter (fun x ↦ blockOf x = k), visitWeight k x * P x y
  /-- Exit probability identity from block $k$ to block $j \neq k$:
  $\sum_{x \in \mathcal{S}_k} v_k(x) P(x, s_j) = P_{\mathrm{samp}}(k, j)$. -/
  visitWeight_exit : ∀ k j : Fin K, k ≠ j →
    ∑ x ∈ Finset.univ.filter (fun x ↦ blockOf x = k), visitWeight k x * P x (entry j) =
      sampledP k j
  /-- Expected holding time $\mathbb{E}[T_k] = \sum_{x \in \mathcal{S}_k} v_k(x) > 0$. -/
  expectedHoldTime_pos : ∀ k : Fin K,
    0 < ∑ x ∈ Finset.univ.filter (fun x ↦ blockOf x = k), visitWeight k x

/-- Expected holding time $\mathbb{E}[T_k]$ in block $k$ of a `NestedMarkovSystem`. -/
@[expose] noncomputable def NestedMarkovSystem.expectedHoldTime {V : Type*} [Fintype V]
    [DecidableEq V] {K : ℕ} (sys : NestedMarkovSystem V K) (k : Fin K) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = k), sys.visitWeight k x

lemma NestedMarkovSystem.expectedHoldTime_def {V : Type*} [Fintype V]
    [DecidableEq V] {K : ℕ} (sys : NestedMarkovSystem V K) (k : Fin K) :
    sys.expectedHoldTime k =
      ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = k), sys.visitWeight k x :=
  rfl

/-- Normalizing denominator $Z = \sum_{j} \mathbb{E}[T_j]\mu_j$ of the nested stationary
distribution. -/
@[expose] noncomputable def NestedMarkovSystem.normConst {V : Type*} [Fintype V] [DecidableEq V]
    {K : ℕ} (sys : NestedMarkovSystem V K) : ℝ :=
  ∑ j : Fin K, sys.expectedHoldTime j * sys.sampledStat j

lemma NestedMarkovSystem.normConst_pos {V : Type*} [Fintype V] [DecidableEq V]
    {K : ℕ} (sys : NestedMarkovSystem V K) :
    0 < sys.normConst := by
  have hsum1 : ∑ j : Fin K, sys.sampledStat j = 1 := sys.sampledStatProb.2
  have hex : ∃ j₀ : Fin K, 0 < sys.sampledStat j₀ := by
    by_contra hall
    push Not at hall
    have hle : ∑ j : Fin K, sys.sampledStat j ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ hall j
    linarith
  rcases hex with ⟨j₀, hj₀⟩
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (sys.expectedHoldTime_pos j).le
    (sys.sampledStatProb.1 j)) ⟨j₀, Finset.mem_univ j₀,
    mul_pos (sys.expectedHoldTime_pos j₀) hj₀⟩

/-- Explicit stationary probability distribution of the full nested Markov chain $\{M_n\}$. -/
@[expose] noncomputable def NestedMarkovSystem.fullStationary {V : Type*} [Fintype V]
    [DecidableEq V] {K : ℕ} (sys : NestedMarkovSystem V K) (x : V) : ℝ :=
  (sys.sampledStat (sys.blockOf x) * sys.visitWeight (sys.blockOf x) x) / sys.normConst

theorem NestedMarkovSystem.isProbDist_fullStationary {V : Type*} [Fintype V] [DecidableEq V]
    {K : ℕ} (sys : NestedMarkovSystem V K) :
    IsProbDist sys.fullStationary := by
  refine ⟨fun x ↦ div_nonneg
    (mul_nonneg (sys.sampledStatProb.1 _) (sys.visitWeight_nonneg _ x))
    sys.normConst_pos.le, ?_⟩
  simp_rw [fullStationary, ← Finset.sum_div]
  rw [div_eq_one_iff_eq sys.normConst_pos.ne']
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset V) sys.blockOf
    (fun x ↦ sys.sampledStat (sys.blockOf x) * sys.visitWeight (sys.blockOf x) x)
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = k),
      sys.sampledStat (sys.blockOf x) * sys.visitWeight (sys.blockOf x) x =
      ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = k),
        sys.sampledStat k * sys.visitWeight k x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [hcongr, ← Finset.mul_sum, expectedHoldTime, mul_comm]

theorem NestedMarkovSystem.isStationaryMeasure_fullStationary {V : Type*} [Fintype V]
    [DecidableEq V] {K : ℕ} (sys : NestedMarkovSystem V K) :
    IsStationaryMeasure sys.P sys.fullStationary := by
  ext y
  simp only [Matrix.vecMul, dotProduct, fullStationary, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  set k : Fin K := sys.blockOf y
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset V) sys.blockOf
    (fun x ↦ sys.sampledStat (sys.blockOf x) * sys.visitWeight (sys.blockOf x) x * sys.P x y)
  rw [← hfib]
  have hsplit : ∑ j : Fin K, ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = j),
      sys.sampledStat (sys.blockOf x) * sys.visitWeight (sys.blockOf x) x * sys.P x y =
      (∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = k),
        sys.sampledStat k * sys.visitWeight k x * sys.P x y) +
      ∑ j ∈ Finset.univ.erase k, ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = j),
        sys.sampledStat j * sys.visitWeight j x * sys.P x y := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2]
  rw [hsplit]
  have hsame : ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = k),
      sys.sampledStat k * sys.visitWeight k x * sys.P x y =
      sys.sampledStat k * ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = k),
        sys.visitWeight k x * sys.P x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsame]
  by_cases hy : y = sys.entry k
  · have hother : ∑ j ∈ Finset.univ.erase k,
        ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = j),
          sys.sampledStat j * sys.visitWeight j x * sys.P x y =
        ∑ j ∈ Finset.univ.erase k, sys.sampledStat j * sys.sampledP j k := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      calc ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = j),
            sys.sampledStat j * sys.visitWeight j x * sys.P x y
          = sys.sampledStat j * ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = j),
              sys.visitWeight j x * sys.P x (sys.entry k) := by
            rw [hy, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = sys.sampledStat j * sys.sampledP j k := by rw [sys.visitWeight_exit j k hjk]
    have hstat_k : ∑ j ∈ Finset.univ.erase k, sys.sampledStat j * sys.sampledP j k =
        sys.sampledStat k := by
      have hk := congrFun sys.sampledStatMeasure k
      simp only [Matrix.vecMul, dotProduct] at hk
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), sys.sampledDiagZero k,
        mul_zero, zero_add] at hk
      exact hk
    have hren := sys.visitWeight_renewal k y rfl
    rw [hy] at hren hother ⊢
    simp only [↓reduceIte] at hren
    rw [hother, hstat_k]
    linarith [show sys.sampledStat k * sys.visitWeight k (sys.entry k) =
      sys.sampledStat k * (1 + ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = k),
        sys.visitWeight k x * sys.P x (sys.entry k)) by rw [hren]]
  · have hother : ∑ j ∈ Finset.univ.erase k,
        ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = j),
          sys.sampledStat j * sys.visitWeight j x * sys.P x y = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun x hx ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      have hxj : sys.blockOf x = j := (Finset.mem_filter.mp hx).2
      have hP0 : sys.P x y = 0 := by
        by_contra hne
        exact hy (sys.enter_through_entry x y (by rw [hxj]; exact hjk) hne)
      rw [hP0, mul_zero]
    have hren := sys.visitWeight_renewal k y rfl
    simp only [hy, ↓reduceIte, zero_add] at hren
    rw [hother, add_zero, ← hren]

/-- **Lemma 1 (`lem:Qn_stat`)**: the stationary probability of block $k \in \mathrm{Fin}\, K$ under
the quantized process $Q_n = \phi(M_n)$ is
$$\pi_k = \frac{\mathbb{E}[T_k]\,\mu_k}{\sum_{j=1}^K \mathbb{E}[T_j]\,\mu_j}.$$ -/
theorem NestedMarkovSystem.stationary_block_prob_eq {V : Type*} [Fintype V] [DecidableEq V]
    {K : ℕ} (sys : NestedMarkovSystem V K) (k : Fin K) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = k), sys.fullStationary x =
      (sys.expectedHoldTime k * sys.sampledStat k) /
        ∑ j : Fin K, sys.expectedHoldTime j * sys.sampledStat j := by
  simp_rw [fullStationary, ← Finset.sum_div]
  congr 1
  have hcongr : ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = k),
      sys.sampledStat (sys.blockOf x) * sys.visitWeight (sys.blockOf x) x =
      ∑ x ∈ Finset.univ.filter (fun x ↦ sys.blockOf x = k),
        sys.sampledStat k * sys.visitWeight k x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [hcongr, ← Finset.mul_sum, expectedHoldTime, mul_comm]

end Papers.arxiv_2206_09390
