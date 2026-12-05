module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhangjie Peng, Xue Liu, Cunhua Pan, Li Li, and Jiangzhou Wang, "Multi-Pair D2D Communications Aided
by An Active RIS over Spatially Correlated Channels with Phase Noise", arXiv:2208.07840 (v1),
https://arxiv.org/abs/2208.07840, DOI: 10.1109/LWC.2022.3193868. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2208_07840.SystemModel

/-!
# Joint Power Control and Discrete Phase Shifts Optimization via Genetic Algorithm

This module formalizes the joint transmit power control and discrete phase shift optimization
problem (Section IV, Eqs. (19a)–(19c)), the wired active-RIS ergodic sum-rate objective and
discrete phase-shift attainment, the genetic algorithm (GA) operations and elitist monotonicity
guarantees (Algorithm 1), and the Section V numerical path-loss, hardware power cutoff, and
concrete multi-pair active-RIS system verification for "Multi-Pair D2D Communications Aided by An
Active RIS over Spatially Correlated Channels with Phase Noise" (Peng et al., arXiv:2208.07840v1).
All results in this module use only standard Lean axioms.

## Main declarations

* `IsFeasiblePower`, `isFeasiblePower_const`, `convex_setOf_isFeasiblePower`: transmit power
  constraint $0 < p_i \le p_{\max}$ for all $i \in \{1, \dots, K\}$ (Eq. (19b)), equal power
  allocation feasibility, and convexity of the feasible power region.
* `discretePhaseVal`, `discretePhaseCodebook`, `IsDiscretePhaseVector`,
  `discretePhaseVectorFinset`, `exists_optimal_discretePhaseVector`: $B$-bit quantized phase
  codebook $\{0, 2\pi / 2^B, \dots, (2^B - 1)2\pi / 2^B\}$ of cardinality $2^B$ (Eq. (19c)), the
  finite set of $N$-element discrete phase vectors of cardinality $(2^B)^N$, and attainment of the
  maximum over discrete phase vectors.
* `IsFeasibleChromosome`, `activeRisSumRate`, `exists_optimal_discretePhaseVector_activeRis`,
  `gaFitness`, `gaFitness_le_gaFitness_iff`, `crossoverChromosome`,
  `isFeasibleChromosome_crossover`, `mutateChromosome`, `isFeasibleChromosome_mutate`,
  `exists_generation_elite`, `elitist_sumRate_mono`: GA chromosome feasibility on `Chromosome`
  from `SystemModel`, wired active-RIS ergodic sum-rate objective $\tilde{R}(\mathbf{p},
  \bm{\theta})$ and attainment over discrete phase shifts, fitness reciprocal
  $f(\mathbf{e}_s) = 1 / \tilde{R}(\mathbf{p}_s, \bm{\theta}_s)$, fitness-minimization /
  sum-rate-maximization duality, feasibility preservation under single-point crossover and
  coordinate mutation, and elitist sum-rate monotonicity across generations (Algorithm 1).
* `pathLossDb`, `pathLossLinear`, `thresholdedActiveRate`, `thresholdedPassiveRate`,
  `sectionV_intended_domain_witness`: Section V path-loss model
  $\mathrm{PL} = -30 - 10\chi\log_{10}(d)$ dB, hardware power cutoff rules
  $P \le N(P_{\mathrm{DC}} + P_{\mathrm{SW}})$ and $P \le N P_{\mathrm{SW}}$, and concrete
  non-degenerate verification on the Section V system parameters ($K = 6$, $N = 32 = 8 \times 4$,
  $B = 3$, $\varepsilon = 4/5$, $\kappa_{\tilde{\theta}} = 4$) wired through the real spatial
  correlation, von Mises phase-noise, and closed-form rate formulas.

## Source correspondence

* Section IV, Eqs. (19a)–(19c):
  `IsFeasiblePower`, `discretePhaseCodebook`, `IsDiscretePhaseVector`,
  `exists_optimal_discretePhaseVector`, `activeRisSumRate`,
  `exists_optimal_discretePhaseVector_activeRis`.
* Section IV, Algorithm 1: `IsFeasibleChromosome`, `gaFitness`,
  `crossoverChromosome`, `mutateChromosome`, `exists_generation_elite`, `elitist_sumRate_mono`.
* Section V, Numerical Results: `pathLossDb`, `pathLossLinear`, `thresholdedActiveRate`,
  `thresholdedPassiveRate`, `sectionV_intended_domain_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_07840

open scoped BigOperators Matrix

/-! ### 1. Joint Power Control and Discrete Phase Shifts Optimization Problem -/

/-- Feasibility of a user transmit power vector $\mathbf{p} = [p_1, \dots, p_K]$ under maximum
per-user power $p_{\max}$: $0 < p_i \le p_{\max}$ for all $i \in \{1, \dots, K\}$. -/
def IsFeasiblePower {K : ℕ} (p_max : ℝ) (p : Fin K → ℝ) : Prop :=
  ∀ i : Fin K, 0 < p i ∧ p i ≤ p_max

lemma isFeasiblePower_iff {K : ℕ} (p_max : ℝ) (p : Fin K → ℝ) :
    IsFeasiblePower p_max p ↔ ∀ i : Fin K, 0 < p i ∧ p i ≤ p_max := Iff.rfl

/-- Every coordinate of a feasible transmit power vector is strictly positive. -/
lemma IsFeasiblePower.pos {K : ℕ} {p_max : ℝ} {p : Fin K → ℝ}
    (hp : IsFeasiblePower p_max p) (i : Fin K) : 0 < p i := (hp i).1

/-- Every coordinate of a feasible transmit power vector is nonnegative. -/
lemma IsFeasiblePower.nonneg {K : ℕ} {p_max : ℝ} {p : Fin K → ℝ}
    (hp : IsFeasiblePower p_max p) (i : Fin K) : 0 ≤ p i := (hp.pos i).le

/-- Every coordinate of a feasible transmit power vector is bounded above by $p_{\max}$. -/
lemma IsFeasiblePower.le_max {K : ℕ} {p_max : ℝ} {p : Fin K → ℝ}
    (hp : IsFeasiblePower p_max p) (i : Fin K) : p i ≤ p_max := (hp i).2

/-- Equal power allocation $p_i = p_0$ is feasible whenever $0 < p_0 \le p_{\max}$. -/
lemma isFeasiblePower_const_of_bounds (K : ℕ) {p_max p₀ : ℝ}
    (h0 : 0 < p₀) (hmax : p₀ ≤ p_max) :
    IsFeasiblePower p_max (fun _ : Fin K ↦ p₀) := fun _ ↦ ⟨h0, hmax⟩

/-- When $K > 0$, equal power allocation $p_i = p_0$ is feasible if and only if
$0 < p_0 \le p_{\max}$. -/
lemma isFeasiblePower_const {K : ℕ} [NeZero K] (p_max p₀ : ℝ) :
    IsFeasiblePower p_max (fun _ : Fin K ↦ p₀) ↔ 0 < p₀ ∧ p₀ ≤ p_max :=
  ⟨fun h ↦ h 0, fun ⟨h0, hmax⟩ ↦ isFeasiblePower_const_of_bounds K h0 hmax⟩

/-- Convexity of the feasible transmit power set $\{\mathbf{p} \in \mathbb{R}^K \mid \forall i,\,
0 < p_i \le p_{\max}\}$. -/
lemma convex_setOf_isFeasiblePower (K : ℕ) (p_max : ℝ) :
    Convex ℝ {p : Fin K → ℝ | IsFeasiblePower p_max p} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab i
  simp only [Set.mem_ofPred_eq, isFeasiblePower_iff] at hp₁ hp₂ ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1pos : 0 < p₁ i := (hp₁ i).1
  have h2pos : 0 < p₂ i := (hp₂ i).1
  have h1le : p₁ i ≤ p_max := (hp₁ i).2
  have h2le : p₂ i ≤ p_max := (hp₂ i).2
  constructor
  · rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; linarith
    · have hap : 0 < a * p₁ i := mul_pos ha_pos h1pos
      have hbp : 0 ≤ b * p₂ i := mul_nonneg hb h2pos.le
      linarith
  · calc a * p₁ i + b * p₂ i
        ≤ a * p_max + b * p_max :=
          add_le_add (mul_le_mul_of_nonneg_left h1le ha) (mul_le_mul_of_nonneg_left h2le hb)
      _ = (a + b) * p_max := by ring
      _ = p_max := by rw [hab, one_mul]

/-- The $m$-th quantized phase value $m \cdot 2\pi / 2^B$ for $m \in \{0, \dots, 2^B - 1\}$ under
$B$-bit discrete phase control. -/
noncomputable def discretePhaseVal (B : ℕ) (m : Fin (2 ^ B)) : ℝ :=
  (m.val : ℝ) * (2 * Real.pi) / (2 ^ B : ℝ)

lemma discretePhaseVal_def (B : ℕ) (m : Fin (2 ^ B)) :
    discretePhaseVal B m = (m.val : ℝ) * (2 * Real.pi) / (2 ^ B : ℝ) := by rfl

lemma discretePhaseVal_zero (B : ℕ) :
    discretePhaseVal B ⟨0, Nat.two_pow_pos B⟩ = 0 := by simp [discretePhaseVal_def]

/-- Every $B$-bit discrete phase value is nonnegative: $0 \le m \cdot 2\pi / 2^B$. -/
lemma discretePhaseVal_nonneg (B : ℕ) (m : Fin (2 ^ B)) :
    0 ≤ discretePhaseVal B m := by rw [discretePhaseVal_def]; positivity

/-- Every $B$-bit discrete phase value is strictly less than $2\pi$:
$m \cdot 2\pi / 2^B < 2\pi$. -/
lemma discretePhaseVal_lt_two_pi (B : ℕ) (m : Fin (2 ^ B)) :
    discretePhaseVal B m < 2 * Real.pi := by
  rw [discretePhaseVal_def]
  have hpow : (0 : ℝ) < (2 ^ B : ℝ) := by positivity
  have hm : (m.val : ℝ) < (2 ^ B : ℝ) := by exact_mod_cast m.isLt
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [div_lt_iff₀ hpow]
  nlinarith

/-- The $B$-bit discrete phase map $m \mapsto m \cdot 2\pi / 2^B$ is injective on
$\mathrm{Fin}(2^B)$. -/
lemma discretePhaseVal_injective (B : ℕ) :
    Function.Injective (discretePhaseVal B) := by
  intro m₁ m₂ h
  rw [discretePhaseVal_def, discretePhaseVal_def] at h
  have hpow : (2 ^ B : ℝ) ≠ 0 := by positivity
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hmul : (m₁.val : ℝ) * (2 * Real.pi) = (m₂.val : ℝ) * (2 * Real.pi) :=
    (div_left_inj₀ hpow).mp h
  exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hpi hmul))

/-- The finite $B$-bit discrete phase shift codebook
$\mathcal{F}_B = \{0, 2\pi / 2^B, \dots, (2^B - 1)2\pi / 2^B\}$ for each RIS element. -/
noncomputable def discretePhaseCodebook (B : ℕ) : Finset ℝ :=
  Finset.univ.image (discretePhaseVal B)

lemma discretePhaseCodebook_def (B : ℕ) :
    discretePhaseCodebook B = Finset.univ.image (discretePhaseVal B) := by rfl

lemma mem_discretePhaseCodebook_iff (B : ℕ) (θ : ℝ) :
    θ ∈ discretePhaseCodebook B ↔ ∃ m : Fin (2 ^ B), discretePhaseVal B m = θ := by
  simp [discretePhaseCodebook_def]

lemma discretePhaseVal_mem_discretePhaseCodebook (B : ℕ) (m : Fin (2 ^ B)) :
    discretePhaseVal B m ∈ discretePhaseCodebook B :=
  Finset.mem_image_of_mem _ (Finset.mem_univ m)

/-- The $B$-bit discrete phase shift codebook has exact cardinality $2^B$. -/
@[simp]
lemma card_discretePhaseCodebook (B : ℕ) :
    (discretePhaseCodebook B).card = 2 ^ B := by
  rw [discretePhaseCodebook_def, Finset.card_image_of_injective _ (discretePhaseVal_injective B),
    Finset.card_univ, Fintype.card_fin]

/-- Zero phase shift $0$ belongs to the $B$-bit discrete phase codebook for every
$B \in \mathbb{N}$. -/
lemma zero_mem_discretePhaseCodebook (B : ℕ) :
    (0 : ℝ) ∈ discretePhaseCodebook B :=
  (mem_discretePhaseCodebook_iff B 0).mpr ⟨⟨0, Nat.two_pow_pos B⟩, discretePhaseVal_zero B⟩

/-- The $B$-bit discrete phase shift codebook is nonempty for every $B \in \mathbb{N}$. -/
lemma discretePhaseCodebook_nonempty (B : ℕ) :
    (discretePhaseCodebook B).Nonempty := ⟨0, zero_mem_discretePhaseCodebook B⟩

/-- Every phase shift $\theta$ in the $B$-bit discrete phase codebook satisfies $0 \le \theta$. -/
lemma nonneg_of_mem_discretePhaseCodebook {B : ℕ} {θ : ℝ}
    (hθ : θ ∈ discretePhaseCodebook B) : 0 ≤ θ := by
  rcases (mem_discretePhaseCodebook_iff B θ).mp hθ with ⟨m, rfl⟩
  exact discretePhaseVal_nonneg B m

/-- Every phase shift $\theta$ in the $B$-bit discrete phase codebook satisfies $\theta < 2\pi$. -/
lemma lt_two_pi_of_mem_discretePhaseCodebook {B : ℕ} {θ : ℝ}
    (hθ : θ ∈ discretePhaseCodebook B) : θ < 2 * Real.pi := by
  rcases (mem_discretePhaseCodebook_iff B θ).mp hθ with ⟨m, rfl⟩
  exact discretePhaseVal_lt_two_pi B m

/-- Feasibility of an $N$-element RIS phase-shift vector $\bm{\theta} = [\theta_1, \dots, \theta_N]$
under $B$-bit discrete phase control: $\theta_n \in \mathcal{F}_B$ for all $n$. -/
def IsDiscretePhaseVector {N : ℕ} (B : ℕ) (θ : Fin N → ℝ) : Prop :=
  ∀ n : Fin N, θ n ∈ discretePhaseCodebook B

lemma isDiscretePhaseVector_iff {N : ℕ} (B : ℕ) (θ : Fin N → ℝ) :
    IsDiscretePhaseVector B θ ↔ ∀ n : Fin N, θ n ∈ discretePhaseCodebook B := Iff.rfl

/-- The all-zero phase shift vector $\bm{\theta} = \mathbf{0}$ satisfies the $B$-bit discrete phase
constraint. -/
lemma isDiscretePhaseVector_zero (N B : ℕ) :
    IsDiscretePhaseVector B (fun _ : Fin N ↦ (0 : ℝ)) :=
  fun _ ↦ zero_mem_discretePhaseCodebook B

/-- The finite set $\mathcal{F}_B^N$ of all $N$-element $B$-bit discrete phase vectors
$\bm{\theta} : \mathrm{Fin}\,N \to \mathbb{R}$. -/
noncomputable def discretePhaseVectorFinset (N B : ℕ) : Finset (Fin N → ℝ) :=
  Fintype.piFinset (fun _ : Fin N ↦ discretePhaseCodebook B)

lemma discretePhaseVectorFinset_def (N B : ℕ) :
    discretePhaseVectorFinset N B =
      Fintype.piFinset (fun _ : Fin N ↦ discretePhaseCodebook B) := by rfl

@[simp]
lemma mem_discretePhaseVectorFinset_iff {N B : ℕ} (θ : Fin N → ℝ) :
    θ ∈ discretePhaseVectorFinset N B ↔ IsDiscretePhaseVector B θ := by
  simp [discretePhaseVectorFinset_def, isDiscretePhaseVector_iff]

/-- The search space of $N$-element $B$-bit discrete phase vectors has exact cardinality
$(2^B)^N$. -/
@[simp]
lemma card_discretePhaseVectorFinset (N B : ℕ) :
    (discretePhaseVectorFinset N B).card = (2 ^ B) ^ N := by
  simp [discretePhaseVectorFinset_def]

/-- The finite search space of $N$-element $B$-bit discrete phase vectors is nonempty. -/
lemma discretePhaseVectorFinset_nonempty (N B : ℕ) :
    (discretePhaseVectorFinset N B).Nonempty :=
  ⟨fun _ ↦ 0, (mem_discretePhaseVectorFinset_iff _).mpr (isDiscretePhaseVector_zero N B)⟩

/-- **Existence of an optimal discrete phase-shift vector**: for every real-valued objective
$F : (\mathrm{Fin}\,N \to \mathbb{R}) \to \mathbb{R}$, there exists a feasible $B$-bit discrete
phase vector $\bm{\theta}^* \in \mathcal{F}_B^N$ that maximizes $F$ over all feasible $B$-bit
discrete phase vectors. -/
theorem exists_optimal_discretePhaseVector (N B : ℕ) (F : (Fin N → ℝ) → ℝ) :
    ∃ θ_opt ∈ discretePhaseVectorFinset N B,
      IsDiscretePhaseVector B θ_opt ∧
        ∀ θ : Fin N → ℝ, IsDiscretePhaseVector B θ → F θ ≤ F θ_opt := by
  obtain ⟨θ_opt, hmem, hmax⟩ :=
    Finset.exists_max_image (discretePhaseVectorFinset N B) F
      (discretePhaseVectorFinset_nonempty N B)
  exact ⟨θ_opt, hmem, (mem_discretePhaseVectorFinset_iff θ_opt).mp hmem,
    fun θ hθ ↦ hmax θ ((mem_discretePhaseVectorFinset_iff θ).mpr hθ)⟩

/-! ### 2. Wired Active-RIS Objective and Genetic Algorithm Properties -/

/-- A chromosome $\mathbf{e}_s = [\mathbf{p}_s, \bm{\theta}_s]$ is feasible for the joint
optimization problem if $\mathbf{p}_s$ satisfies the transmit power constraint and $\bm{\theta}_s$
satisfies the $B$-bit discrete phase constraint. -/
def IsFeasibleChromosome {K N : ℕ} (p_max : ℝ) (B : ℕ) (e : Chromosome K N) : Prop :=
  IsFeasiblePower p_max e.power ∧ IsDiscretePhaseVector B e.phase

lemma isFeasibleChromosome_iff {K N : ℕ} (p_max : ℝ) (B : ℕ) (e : Chromosome K N) :
    IsFeasibleChromosome p_max B e ↔
      IsFeasiblePower p_max e.power ∧ IsDiscretePhaseVector B e.phase := Iff.rfl

/-- Wired closed-form approximate ergodic sum rate $\tilde{R}(\mathbf{p}, \bm{\theta})$ of a
chromosome $\mathbf{e} = [\mathbf{p}, \bm{\theta}]$ evaluated from the physical active-RIS system
parameters via `uniformAmpFactor`, `spatialCorrelationMatrix`, `vonMisesKappa`, `gammaTerm`,
`lAngleTerm`, `lZeroTerm`, `omegaTerm`, `crossCoeff`, `upsilonTerm`, and `approxErgodicSumRate`. -/
noncomputable def activeRisSumRate {K : ℕ} (N N_H : ℕ)
    (d_H d_V lam P_R κ_theta σ_F : ℝ)
    (α β γ_A γ_B φ_a φ_e ζ_a ζ_e σ_static : Fin K → ℝ)
    (σ_dir γ_dir : Fin K → Fin K → ℝ)
    (e : Chromosome K N) : ℝ :=
  let κ := vonMisesKappa κ_theta
  let R : Fin N → Fin N → ℝ := fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q
  let η := uniformAmpFactor P_R N e.power α σ_F
  let Ω : Fin K → Fin K → ℝ := fun i j ↦
    omegaTerm N (α i) (β j) (γ_A i) (γ_B j)
      (gammaTerm N_H d_H d_V lam κ e.phase (φ_a i) (φ_e i) (ζ_a j) (ζ_e j))
      (lAngleTerm N_H d_H d_V lam κ R e.phase (ζ_a j) (ζ_e j))
      (lAngleTerm N_H d_H d_V lam κ R e.phase (φ_a i) (φ_e i))
      (lZeroTerm κ R e.phase)
  let c : Fin K → Fin K → ℝ := fun i j ↦
    crossCoeff κ (σ_dir i j) (α i) (β j) (γ_A i) (γ_B j) (γ_dir i j)
  let Υ : Fin K → Fin K → ℝ := fun i j ↦
    upsilonTerm N_H d_H d_V lam e.phase (φ_a i) (φ_e i) (ζ_a j) (ζ_e j)
  approxErgodicSumRate N e.power η Ω c Υ σ_dir β σ_F σ_static

lemma activeRisSumRate_def {K : ℕ} (N N_H : ℕ)
    (d_H d_V lam P_R κ_theta σ_F : ℝ)
    (α β γ_A γ_B φ_a φ_e ζ_a ζ_e σ_static : Fin K → ℝ)
    (σ_dir γ_dir : Fin K → Fin K → ℝ)
    (e : Chromosome K N) :
    activeRisSumRate N N_H d_H d_V lam P_R κ_theta σ_F α β γ_A γ_B φ_a φ_e ζ_a ζ_e
        σ_static σ_dir γ_dir e =
      approxErgodicSumRate N e.power (uniformAmpFactor P_R N e.power α σ_F)
        (fun i j ↦ omegaTerm N (α i) (β j) (γ_A i) (γ_B j)
          (gammaTerm N_H d_H d_V lam (vonMisesKappa κ_theta) e.phase
            (φ_a i) (φ_e i) (ζ_a j) (ζ_e j))
          (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta)
            (fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q) e.phase
            (ζ_a j) (ζ_e j))
          (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta)
            (fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q) e.phase
            (φ_a i) (φ_e i))
          (lZeroTerm (vonMisesKappa κ_theta)
            (fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q) e.phase))
        (fun i j ↦ crossCoeff (vonMisesKappa κ_theta) (σ_dir i j) (α i) (β j)
          (γ_A i) (γ_B j) (γ_dir i j))
        (fun i j ↦ upsilonTerm N_H d_H d_V lam e.phase (φ_a i) (φ_e i) (ζ_a j) (ζ_e j))
        σ_dir β σ_F σ_static := by rfl

/-- **Attainment of optimal discrete phase shifts for the active-RIS sum rate**: for any feasible
transmit power vector $\mathbf{p}$ satisfying $0 < p_i \le p_{\max}$, there exists a $B$-bit
discrete phase-shift vector $\bm{\theta}^* \in \mathcal{F}_B^N$ such that $[\mathbf{p},
\bm{\theta}^*]$ is feasible and attains the maximum of `activeRisSumRate` over all feasible
$B$-bit discrete phase vectors. -/
theorem exists_optimal_discretePhaseVector_activeRis {K : ℕ} (N N_H B : ℕ)
    (d_H d_V lam P_R κ_theta σ_F : ℝ)
    (α β γ_A γ_B φ_a φ_e ζ_a ζ_e σ_static : Fin K → ℝ)
    (σ_dir γ_dir : Fin K → Fin K → ℝ)
    {p_max : ℝ} {p : Fin K → ℝ} (hp : IsFeasiblePower p_max p) :
    ∃ θ_opt ∈ discretePhaseVectorFinset N B,
      IsFeasibleChromosome p_max B ⟨p, θ_opt⟩ ∧
        ∀ θ : Fin N → ℝ, IsDiscretePhaseVector B θ →
          activeRisSumRate N N_H d_H d_V lam P_R κ_theta σ_F α β γ_A γ_B φ_a φ_e ζ_a ζ_e
            σ_static σ_dir γ_dir ⟨p, θ⟩ ≤
          activeRisSumRate N N_H d_H d_V lam P_R κ_theta σ_F α β γ_A γ_B φ_a φ_e ζ_a ζ_e
            σ_static σ_dir γ_dir ⟨p, θ_opt⟩ := by
  obtain ⟨θ_opt, hmem, hdisc, hmax⟩ := exists_optimal_discretePhaseVector N B
    (fun θ ↦ activeRisSumRate N N_H d_H d_V lam P_R κ_theta σ_F α β γ_A γ_B φ_a φ_e ζ_a ζ_e
      σ_static σ_dir γ_dir ⟨p, θ⟩)
  exact ⟨θ_opt, hmem, ⟨hp, hdisc⟩, hmax⟩

/-- Fitness function $f(\mathbf{e}_s) = 1 / \tilde{R}(\mathbf{p}_s, \bm{\theta}_s)$ evaluated in
the genetic algorithm. -/
noncomputable def gaFitness {K N : ℕ} (sumRate : Chromosome K N → ℝ)
    (e : Chromosome K N) : ℝ := 1 / sumRate e

lemma gaFitness_def {K N : ℕ} (sumRate : Chromosome K N → ℝ) (e : Chromosome K N) :
    gaFitness sumRate e = 1 / sumRate e := by rfl

/-- The GA fitness $f(\mathbf{e}_s) = 1 / \tilde{R}(\mathbf{e}_s)$ is strictly positive whenever
the ergodic sum rate $\tilde{R}(\mathbf{e}_s)$ is strictly positive. -/
lemma gaFitness_pos {K N : ℕ} {sumRate : Chromosome K N → ℝ} {e : Chromosome K N}
    (hR : 0 < sumRate e) : 0 < gaFitness sumRate e := by
  rw [gaFitness_def]; exact one_div_pos.mpr hR

/-- **Fitness-minimization / sum-rate-maximization duality**: for any two chromosomes
$\mathbf{e}_1, \mathbf{e}_2$ with positive ergodic sum rates,
$f(\mathbf{e}_1) \le f(\mathbf{e}_2) \iff \tilde{R}(\mathbf{e}_2) \le \tilde{R}(\mathbf{e}_1)$. -/
theorem gaFitness_le_gaFitness_iff {K N : ℕ} {sumRate : Chromosome K N → ℝ}
    {e₁ e₂ : Chromosome K N} (h₁ : 0 < sumRate e₁) (h₂ : 0 < sumRate e₂) :
    gaFitness sumRate e₁ ≤ gaFitness sumRate e₂ ↔ sumRate e₂ ≤ sumRate e₁ := by
  rw [gaFitness_def, gaFitness_def]; exact one_div_le_one_div h₁ h₂

/-- Strict fitness-minimization / sum-rate-maximization duality: for any two chromosomes
$\mathbf{e}_1, \mathbf{e}_2$ with positive ergodic sum rates,
$f(\mathbf{e}_1) < f(\mathbf{e}_2) \iff \tilde{R}(\mathbf{e}_2) < \tilde{R}(\mathbf{e}_1)$. -/
theorem gaFitness_lt_gaFitness_iff {K N : ℕ} {sumRate : Chromosome K N → ℝ}
    {e₁ e₂ : Chromosome K N} (h₁ : 0 < sumRate e₁) (h₂ : 0 < sumRate e₂) :
    gaFitness sumRate e₁ < gaFitness sumRate e₂ ↔ sumRate e₂ < sumRate e₁ := by
  rw [gaFitness_def, gaFitness_def]; exact one_div_lt_one_div h₁ h₂

/-- Single-point chromosome crossover (hybridization) at cut place $c \in \{1, \dots, K + N\}$:
coordinates before cut place $c$ in the concatenated chromosome $[\mathbf{p}, \bm{\theta}]$ of
length $K + N$ are inherited from `parent₁`, and coordinates from cut place $c$ onward are
inherited from `parent₂`. -/
def crossoverChromosome {K N : ℕ} (c : ℕ)
    (parent₁ parent₂ : Chromosome K N) : Chromosome K N where
  power := fun i ↦ if i.val < c then parent₁.power i else parent₂.power i
  phase := fun n ↦ if K + n.val < c then parent₁.phase n else parent₂.phase n

lemma crossoverChromosome_def {K N : ℕ} (c : ℕ) (parent₁ parent₂ : Chromosome K N) :
    crossoverChromosome c parent₁ parent₂ =
      { power := fun i ↦ if i.val < c then parent₁.power i else parent₂.power i
        phase := fun n ↦ if K + n.val < c then parent₁.phase n else parent₂.phase n } := by rfl

@[simp]
lemma crossoverChromosome_power_apply {K N : ℕ} (c : ℕ)
    (parent₁ parent₂ : Chromosome K N) (i : Fin K) :
    (crossoverChromosome c parent₁ parent₂).power i =
      if i.val < c then parent₁.power i else parent₂.power i := by rfl

@[simp]
lemma crossoverChromosome_phase_apply {K N : ℕ} (c : ℕ)
    (parent₁ parent₂ : Chromosome K N) (n : Fin N) :
    (crossoverChromosome c parent₁ parent₂).phase n =
      if K + n.val < c then parent₁.phase n else parent₂.phase n := by rfl

@[simp]
lemma crossoverChromosome_zero {K N : ℕ} (parent₁ parent₂ : Chromosome K N) :
    crossoverChromosome 0 parent₁ parent₂ = parent₂ := by ext i <;> simp

@[simp]
lemma crossoverChromosome_full {K N : ℕ} (parent₁ parent₂ : Chromosome K N) :
    crossoverChromosome (K + N) parent₁ parent₂ = parent₁ := by
  ext i
  · simp [Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right K N)]
  · simp [Nat.add_lt_add_left i.isLt K]

/-- Single-point crossover preserves transmit power feasibility. -/
lemma isFeasiblePower_crossover {K N : ℕ} {p_max : ℝ} (c : ℕ)
    {parent₁ parent₂ : Chromosome K N}
    (h₁ : IsFeasiblePower p_max parent₁.power) (h₂ : IsFeasiblePower p_max parent₂.power) :
    IsFeasiblePower p_max (crossoverChromosome c parent₁ parent₂).power := by
  intro i; simp only [crossoverChromosome_power_apply]; split_ifs; exacts [h₁ i, h₂ i]

/-- Single-point crossover preserves $B$-bit discrete phase feasibility. -/
lemma isDiscretePhaseVector_crossover {K N : ℕ} {B : ℕ} (c : ℕ)
    {parent₁ parent₂ : Chromosome K N}
    (h₁ : IsDiscretePhaseVector B parent₁.phase)
    (h₂ : IsDiscretePhaseVector B parent₂.phase) :
    IsDiscretePhaseVector B (crossoverChromosome c parent₁ parent₂).phase := by
  intro n; simp only [crossoverChromosome_phase_apply]; split_ifs; exacts [h₁ n, h₂ n]

/-- **Feasibility preservation under single-point chromosome crossover**: hybridizing two feasible
parent chromosomes at any cut place $c$ produces a feasible child chromosome. -/
theorem isFeasibleChromosome_crossover {K N : ℕ} {p_max : ℝ} {B : ℕ} (c : ℕ)
    {parent₁ parent₂ : Chromosome K N}
    (h₁ : IsFeasibleChromosome p_max B parent₁) (h₂ : IsFeasibleChromosome p_max B parent₂) :
    IsFeasibleChromosome p_max B (crossoverChromosome c parent₁ parent₂) :=
  ⟨isFeasiblePower_crossover c h₁.1 h₂.1, isDiscretePhaseVector_crossover c h₁.2 h₂.2⟩

/-- Coordinate mutation of a chromosome $\mathbf{e}$ at mutated power index $n_1' \in
\mathrm{Fin}\,K$ and mutated phase index $n_2' \in \mathrm{Fin}\,N$, updating $p_{n_1'}$ to
$p_{\mathrm{new}}$ and $\theta_{n_2'}$ to $\theta_{\mathrm{new}}$. -/
noncomputable def mutateChromosome {K N : ℕ} (n₁ : Fin K) (n₂ : Fin N)
    (p_new : ℝ) (θ_new : ℝ) (e : Chromosome K N) : Chromosome K N where
  power := Function.update e.power n₁ p_new
  phase := Function.update e.phase n₂ θ_new

lemma mutateChromosome_def {K N : ℕ} (n₁ : Fin K) (n₂ : Fin N)
    (p_new : ℝ) (θ_new : ℝ) (e : Chromosome K N) :
    mutateChromosome n₁ n₂ p_new θ_new e =
      { power := Function.update e.power n₁ p_new
        phase := Function.update e.phase n₂ θ_new } := by rfl

@[simp]
lemma mutateChromosome_power_self {K N : ℕ} (n₁ : Fin K) (n₂ : Fin N)
    (p_new : ℝ) (θ_new : ℝ) (e : Chromosome K N) :
    (mutateChromosome n₁ n₂ p_new θ_new e).power n₁ = p_new := by
  simp [mutateChromosome_def]

@[simp]
lemma mutateChromosome_phase_self {K N : ℕ} (n₁ : Fin K) (n₂ : Fin N)
    (p_new : ℝ) (θ_new : ℝ) (e : Chromosome K N) :
    (mutateChromosome n₁ n₂ p_new θ_new e).phase n₂ = θ_new := by
  simp [mutateChromosome_def]

/-- **Feasibility preservation under chromosome mutation**: updating $p_{n_1'}$ with a feasible
power value $p_{\mathrm{new}} \in (0, p_{\max}]$ and updating $\theta_{n_2'}$ with a quantized
phase value $\theta_{\mathrm{new}} \in \mathcal{F}_B$ preserves chromosome feasibility. -/
theorem isFeasibleChromosome_mutate {K N : ℕ} {p_max : ℝ} {B : ℕ}
    (n₁ : Fin K) (n₂ : Fin N) {p_new θ_new : ℝ} {e : Chromosome K N}
    (he : IsFeasibleChromosome p_max B e)
    (hp : p_new ∈ Set.Ioc 0 p_max)
    (hθ : θ_new ∈ discretePhaseCodebook B) :
    IsFeasibleChromosome p_max B (mutateChromosome n₁ n₂ p_new θ_new e) := by
  rw [mutateChromosome_def]
  constructor
  · intro i; simp only [Function.update_apply]; split_ifs; exacts [hp, he.1 i]
  · intro n; simp only [Function.update_apply]; split_ifs; exacts [hθ, he.2 n]

/-- **Existence of the generation elite** $\mathbf{e}_t$ with the minimum fitness value in any
nonempty finite population $G \subseteq \mathrm{Chromosome}\,K\,N$. -/
theorem exists_generation_elite {K N : ℕ} (sumRate : Chromosome K N → ℝ)
    {G : Finset (Chromosome K N)} (hG : G.Nonempty) :
    ∃ e_t ∈ G, ∀ e ∈ G, gaFitness sumRate e_t ≤ gaFitness sumRate e :=
  Finset.exists_min_image G (gaFitness sumRate) hG

/-- When every chromosome in a generation $G$ has a positive ergodic sum rate, an elite chromosome
$\mathbf{e}_t \in G$ minimizing the fitness $f(\mathbf{e}) = 1 / \tilde{R}(\mathbf{e})$
simultaneously maximizes the ergodic sum rate $\tilde{R}$ over $G$. -/
theorem generation_elite_maximizes_sumRate {K N : ℕ} {sumRate : Chromosome K N → ℝ}
    {G : Finset (Chromosome K N)} {e_t : Chromosome K N}
    (het : e_t ∈ G) (hpos : ∀ e ∈ G, 0 < sumRate e)
    (hmin : ∀ e ∈ G, gaFitness sumRate e_t ≤ gaFitness sumRate e) :
    ∀ e ∈ G, sumRate e ≤ sumRate e_t := fun e he ↦
  (gaFitness_le_gaFitness_iff (hpos e_t het) (hpos e he)).mp (hmin e he)

/-- **Elitist fitness monotonicity across generations**: because the generation-$t$ elite
$\mathbf{e}_t$ is retained in generation $G_{t+1}$, the generation-$(t+1)$ elite $\mathbf{e}_{t+1}$
has fitness at most $f(\mathbf{e}_t)$. -/
theorem elitist_gaFitness_le {K N : ℕ} (sumRate : Chromosome K N → ℝ)
    {G_next : Finset (Chromosome K N)} {e_t e_next : Chromosome K N}
    (h_keep : e_t ∈ G_next)
    (h_elite_next : ∀ e ∈ G_next, gaFitness sumRate e_next ≤ gaFitness sumRate e) :
    gaFitness sumRate e_next ≤ gaFitness sumRate e_t :=
  h_elite_next e_t h_keep

/-- **Elitist ergodic sum-rate monotonicity across generations**: when the generation-$t$ elite
$\mathbf{e}_t$ is retained in $G_{t+1}$ and both elites have positive sum rate, the elite ergodic
sum rate is nondecreasing: $\tilde{R}(\mathbf{e}_t) \le \tilde{R}(\mathbf{e}_{t+1})$. -/
theorem elitist_sumRate_mono {K N : ℕ} {sumRate : Chromosome K N → ℝ}
    {G_next : Finset (Chromosome K N)} {e_t e_next : Chromosome K N}
    (h_keep : e_t ∈ G_next)
    (h_elite_next : ∀ e ∈ G_next, gaFitness sumRate e_next ≤ gaFitness sumRate e)
    (h_pos_t : 0 < sumRate e_t) (h_pos_next : 0 < sumRate e_next) :
    sumRate e_t ≤ sumRate e_next :=
  (gaFitness_le_gaFitness_iff h_pos_next h_pos_t).mp
    (elitist_gaFitness_le sumRate h_keep h_elite_next)

/-! ### 3. Path-Loss Formula, Hardware Power Cutoffs, and Rate Positivity -/

/-- Large-scale path-loss formula in dB: $\mathrm{PL}(\chi, d) = -30 - 10\chi \log_{10}(d)$,
where $\chi$ is the path-loss exponent and $d$ is the link distance in meters. -/
noncomputable def pathLossDb (χ d : ℝ) : ℝ := -30 - 10 * χ * Real.logb 10 d

lemma pathLossDb_def (χ d : ℝ) :
    pathLossDb χ d = -30 - 10 * χ * Real.logb 10 d := by rfl

@[simp]
lemma pathLossDb_one (χ : ℝ) : pathLossDb χ 1 = -30 := by simp [pathLossDb_def]

/-- Large-scale path-loss coefficient in linear scale corresponding to $\mathrm{PL}(\chi, d)$ dB:
$\mathrm{PL}_{\mathrm{lin}}(\chi, d) = 10^{\mathrm{PL}(\chi, d) / 10}$. -/
noncomputable def pathLossLinear (χ d : ℝ) : ℝ := (10 : ℝ) ^ (pathLossDb χ d / 10)

lemma pathLossLinear_def (χ d : ℝ) :
    pathLossLinear χ d = (10 : ℝ) ^ (pathLossDb χ d / 10) := by rfl

/-- The linear-scale large-scale fading coefficient $\mathrm{PL}_{\mathrm{lin}}(\chi, d)$ is
strictly positive for all $\chi, d \in \mathbb{R}$. -/
lemma pathLossLinear_pos (χ d : ℝ) : 0 < pathLossLinear χ d := by
  rw [pathLossLinear_def]; positivity

/-- At reference distance $d = 1$ m, the linear-scale path-loss coefficient equals $10^{-3}$. -/
lemma pathLossLinear_one (χ : ℝ) : pathLossLinear χ 1 = (10 : ℝ) ^ (-3 : ℝ) := by
  rw [pathLossLinear_def, pathLossDb_one]; norm_num

/-- For any positive path-loss exponent $\chi > 0$, the dB path-loss $\mathrm{PL}(\chi, d)$ is
strictly decreasing in distance $d > 0$. -/
lemma pathLossDb_strictAnti {χ d₁ d₂ : ℝ} (hχ : 0 < χ) (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    pathLossDb χ d₂ < pathLossDb χ d₁ := by
  rw [pathLossDb_def, pathLossDb_def]
  have hlog : Real.logb 10 d₁ < Real.logb 10 d₂ := Real.logb_lt_logb (by norm_num) hd₁ hd
  have h10χ : 0 < 10 * χ := by linarith
  have hmul : 10 * χ * Real.logb 10 d₁ < 10 * χ * Real.logb 10 d₂ :=
    mul_lt_mul_of_pos_left hlog h10χ
  linarith

/-- For any positive path-loss exponent $\chi > 0$, the linear-scale large-scale fading coefficient
$\mathrm{PL}_{\mathrm{lin}}(\chi, d)$ is strictly decreasing in distance $d > 0$. -/
lemma pathLossLinear_strictAnti {χ d₁ d₂ : ℝ} (hχ : 0 < χ) (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    pathLossLinear χ d₂ < pathLossLinear χ d₁ := by
  rw [pathLossLinear_def, pathLossLinear_def]
  have hdb : pathLossDb χ d₂ / 10 < pathLossDb χ d₁ / 10 := by
    linarith [pathLossDb_strictAnti hχ hd₁ hd]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hdb

/-- Hardware-thresholded active-RIS ergodic rate: when the total power budget $P$ cannot exceed
the active RIS hardware power consumption $N(P_{\mathrm{DC}} + P_{\mathrm{SW}})$, the ergodic
rate is set to $0$. -/
noncomputable def thresholdedActiveRate (P_budget : ℝ) (N : ℕ) (P_DC P_SW R_tilde : ℝ) : ℝ :=
  if P_budget ≤ (N : ℝ) * (P_DC + P_SW) then 0 else R_tilde

/-- Hardware-thresholded passive-RIS ergodic rate: when the total power budget $P$ cannot exceed
the passive RIS hardware power consumption $N P_{\mathrm{SW}}$, the ergodic rate is set to $0$. -/
noncomputable def thresholdedPassiveRate (P_budget : ℝ) (N : ℕ) (P_SW R_tilde_pas : ℝ) : ℝ :=
  if P_budget ≤ (N : ℝ) * P_SW then 0 else R_tilde_pas

lemma thresholdedActiveRate_def (P_budget : ℝ) (N : ℕ) (P_DC P_SW R_tilde : ℝ) :
    thresholdedActiveRate P_budget N P_DC P_SW R_tilde =
      if P_budget ≤ (N : ℝ) * (P_DC + P_SW) then 0 else R_tilde := by rfl

lemma thresholdedPassiveRate_def (P_budget : ℝ) (N : ℕ) (P_SW R_tilde_pas : ℝ) :
    thresholdedPassiveRate P_budget N P_SW R_tilde_pas =
      if P_budget ≤ (N : ℝ) * P_SW then 0 else R_tilde_pas := by rfl

/-- In the active RIS system, the thresholded ergodic rate vanishes whenever
$P \le N(P_{\mathrm{DC}} + P_{\mathrm{SW}})$. -/
lemma thresholdedActiveRate_eq_zero_of_le {P_budget : ℝ} {N : ℕ} {P_DC P_SW : ℝ}
    (h : P_budget ≤ (N : ℝ) * (P_DC + P_SW)) (R_tilde : ℝ) :
    thresholdedActiveRate P_budget N P_DC P_SW R_tilde = 0 := by
  rw [thresholdedActiveRate_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- In the active RIS system, the thresholded ergodic rate equals $\tilde{R}_j$ whenever
$P > N(P_{\mathrm{DC}} + P_{\mathrm{SW}})$. -/
lemma thresholdedActiveRate_eq_of_gt {P_budget : ℝ} {N : ℕ} {P_DC P_SW : ℝ}
    (h : (N : ℝ) * (P_DC + P_SW) < P_budget) (R_tilde : ℝ) :
    thresholdedActiveRate P_budget N P_DC P_SW R_tilde = R_tilde := by
  rw [thresholdedActiveRate_def]; exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt h)

/-- In the passive RIS system, the thresholded ergodic rate vanishes whenever
$P \le N P_{\mathrm{SW}}$. -/
lemma thresholdedPassiveRate_eq_zero_of_le {P_budget : ℝ} {N : ℕ} {P_SW : ℝ}
    (h : P_budget ≤ (N : ℝ) * P_SW) (R_tilde_pas : ℝ) :
    thresholdedPassiveRate P_budget N P_SW R_tilde_pas = 0 := by
  rw [thresholdedPassiveRate_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- In the passive RIS system, the thresholded ergodic rate equals $\tilde{R}_j^{\mathrm{pas}}$
whenever $P > N P_{\mathrm{SW}}$. -/
lemma thresholdedPassiveRate_eq_of_gt {P_budget : ℝ} {N : ℕ} {P_SW : ℝ}
    (h : (N : ℝ) * P_SW < P_budget) (R_tilde_pas : ℝ) :
    thresholdedPassiveRate P_budget N P_SW R_tilde_pas = R_tilde_pas := by
  rw [thresholdedPassiveRate_def]; exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt h)

/-- Because an active RIS requires positive DC biasing power $P_{\mathrm{DC}} > 0$ per element in
addition to the switch and control circuit power $P_{\mathrm{SW}}$, its hardware power cutoff
$N(P_{\mathrm{DC}} + P_{\mathrm{SW}})$ is strictly larger than the passive RIS cutoff
$N P_{\mathrm{SW}}$ whenever $N > 0$. -/
lemma active_hardware_threshold_gt_passive {N : ℕ} {P_DC : ℝ}
    (hN : 0 < N) (hDC : 0 < P_DC) (P_SW : ℝ) :
    (N : ℝ) * P_SW < (N : ℝ) * (P_DC + P_SW) := by
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  nlinarith

/-- Strict positivity of the uniform active-RIS amplification factor $\eta$ whenever $P_R > 0$,
$N > 0$, $P_i \ge 0$, $\alpha_i \ge 0$, and $\sigma_F > 0$. -/
lemma uniformAmpFactor_pos {K : ℕ} {P_R : ℝ} {N : ℕ} {P α : Fin K → ℝ} {σ_F : ℝ}
    (hPR : 0 < P_R) (hN : 0 < N) (hP : ∀ i, 0 ≤ P i) (hα : ∀ i, 0 ≤ α i) (hσF : 0 < σ_F) :
    0 < uniformAmpFactor P_R N P α σ_F := by
  rw [uniformAmpFactor_def]
  have hsum : 0 ≤ ∑ i : Fin K, P i * α i := Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hP i) (hα i))
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : 0 < (N : ℝ) * ((∑ i : Fin K, P i * α i) + σ_F ^ 2) := by positivity
  exact div_pos (Real.sqrt_pos.mpr hPR) (Real.sqrt_pos.mpr hden)

/-- Strict positivity of the closed-form approximate ergodic rate $\tilde{R}_j$ whenever the
desired signal power numerator is strictly positive and all interference and noise terms in the
denominator are nonnegative with $\sigma_j > 0$. -/
lemma approxErgodicRate_pos {K : ℕ} (N : ℕ) {P : Fin K → ℝ} (η : ℝ)
    {Ω c Υ σ_dir : Fin K → Fin K → ℝ} {β : Fin K → ℝ} (σ_F : ℝ)
    {σ_static : Fin K → ℝ} (j : Fin K)
    (hPj : 0 < P j)
    (hsig : 0 < η ^ 2 * Ω j j + 2 * η * c j j * Υ j j + (σ_dir j j) ^ 2)
    (hint : ∀ i ∈ Finset.univ.erase j,
      0 ≤ P i * (η ^ 2 * Ω i j + 2 * η * c i j * Υ i j + (σ_dir i j) ^ 2))
    (hβ : 0 ≤ β j) (hσ : 0 < σ_static j) :
    0 < approxErgodicRate N P η Ω c Υ σ_dir β σ_F σ_static j := by
  rw [approxErgodicRate_def]
  have hnum : 0 < P j * (η ^ 2 * Ω j j + 2 * η * c j j * Υ j j + (σ_dir j j) ^ 2) :=
    mul_pos hPj hsig
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase j,
      P i * (η ^ 2 * Ω i j + 2 * η * c i j * Υ i j + (σ_dir i j) ^ 2) :=
    Finset.sum_nonneg hint
  have hdyn : 0 ≤ η ^ 2 * (N : ℝ) * β j * σ_F ^ 2 := by positivity
  have hstat : 0 < (σ_static j) ^ 2 := sq_pos_of_pos hσ
  have hden : 0 < (∑ i ∈ Finset.univ.erase j,
        P i * (η ^ 2 * Ω i j + 2 * η * c i j * Υ i j + (σ_dir i j) ^ 2)) +
      η ^ 2 * (N : ℝ) * β j * σ_F ^ 2 + (σ_static j) ^ 2 := by linarith
  have hfrac : 0 < (P j * (η ^ 2 * Ω j j + 2 * η * c j j * Υ j j + (σ_dir j j) ^ 2)) /
      ((∑ i ∈ Finset.univ.erase j,
          P i * (η ^ 2 * Ω i j + 2 * η * c i j * Υ i j + (σ_dir i j) ^ 2)) +
        η ^ 2 * (N : ℝ) * β j * σ_F ^ 2 + (σ_static j) ^ 2) := div_pos hnum hden
  exact Real.logb_pos (by norm_num) (by linarith)

/-- Strict positivity of the closed-form approximate ergodic sum rate
$\tilde{R} = \sum_{j=1}^K \tilde{R}_j$ whenever $K > 0$ and each D2D pair has a strictly positive
approximate ergodic rate $\tilde{R}_j > 0$. -/
lemma approxErgodicSumRate_pos {K : ℕ} [NeZero K] (N : ℕ) (P : Fin K → ℝ) (η : ℝ)
    (Ω c Υ σ_dir : Fin K → Fin K → ℝ) (β : Fin K → ℝ) (σ_F : ℝ)
    (σ_static : Fin K → ℝ)
    (hpos : ∀ j : Fin K, 0 < approxErgodicRate N P η Ω c Υ σ_dir β σ_F σ_static j) :
    0 < approxErgodicSumRate N P η Ω c Υ σ_dir β σ_F σ_static := by
  rw [approxErgodicSumRate_def]
  exact Finset.sum_pos (fun j _ ↦ hpos j) Finset.univ_nonempty

/-! ### 4. Concrete Multi-Pair Active-RIS Configuration and Intended-Domain Witness -/

/-- Number of D2D user pairs $K = 6$ in the numerical simulation setup. -/
def sectionVNumPairs : ℕ := 6

/-- Number of active RIS reflecting elements $N = 32$ in the numerical simulation setup. -/
def sectionVRisElements : ℕ := 32

/-- Horizontal UPA dimension $N_H = 8$ for the $32$-element active RIS ($8 \times 4 = 32$). -/
def sectionVHorizElements : ℕ := 8

/-- Vertical UPA dimension $N_V = 4$ for the $32$-element active RIS ($8 \times 4 = 32$). -/
def sectionVVertElements : ℕ := 4

/-- Number of phase-shift quantization bits $B = 3$ in the numerical simulation setup. -/
def sectionVPhaseBits : ℕ := 3

/-- Power amplifier efficiency $\varepsilon = 0.8 = 4 / 5$ in the numerical simulation setup. -/
noncomputable def sectionVAmpEfficiency : ℝ := 4 / 5

/-- Von Mises phase-noise concentration parameter $\kappa_{\tilde{\theta}} = 4$ in the numerical
simulation setup. -/
noncomputable def sectionVPhaseNoiseConc : ℝ := 4

lemma sectionVRisGrid_eq :
    sectionVHorizElements * sectionVVertElements = sectionVRisElements := by rfl

/-- With $B = 3$ control bits, the discrete phase codebook $\mathcal{F}_3$ contains $2^3 = 8$
quantized phase shifts. -/
lemma card_sectionVPhaseCodebook :
    (discretePhaseCodebook sectionVPhaseBits).card = 8 := by simp [sectionVPhaseBits]

/-- With $N = 32$ RIS elements and $B = 3$ control bits, the discrete phase-shift search space
$\mathcal{F}_3^{32}$ contains $8^{32}$ phase-shift vectors. -/
lemma card_sectionVPhaseVectorFinset :
    (discretePhaseVectorFinset sectionVRisElements sectionVPhaseBits).card = 8 ^ 32 := by
  simp [sectionVRisElements, sectionVPhaseBits]

/-- Equal-power, zero-phase benchmark chromosome $\mathbf{e}_0 = [\mathbf{p}_0, \mathbf{0}]$ for
the $K = 6$, $N = 32$ active-RIS system with per-user transmit power $p_i = 1 / 12$ W. -/
noncomputable def sectionVChromosome :
    Chromosome sectionVNumPairs sectionVRisElements where
  power := fun _ ↦ (1 : ℝ) / 12
  phase := fun _ ↦ 0

/-- The benchmark chromosome `sectionVChromosome` is feasible for $p_{\max} = 1$ W and $B = 3$
quantization bits. -/
lemma isFeasibleChromosome_sectionVChromosome :
    IsFeasibleChromosome 1 sectionVPhaseBits sectionVChromosome := by
  refine ⟨?_, isDiscretePhaseVector_zero sectionVRisElements sectionVPhaseBits⟩
  intro _
  simp only [sectionVChromosome]
  constructor <;> norm_num

private lemma sum_double_eq_diag_add_two_mul_lt {N : ℕ} (M : Fin N → Fin N → ℝ)
    (hsym : ∀ p q, M p q = M q p) :
    (∑ p : Fin N, ∑ q : Fin N, M p q) =
      (∑ p : Fin N, M p p) +
        2 * ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), M p q := by
  have hsplit : ∀ p : Fin N,
      (∑ q : Fin N, M p q) =
        M p p + (∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), M p q) +
          (∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ p < q), M p q) := by
    intro p
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase p) (fun q : Fin N ↦ q < p)]
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext q
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩
    · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext q
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, not_lt]
      exact ⟨fun h ↦ lt_of_le_of_ne h.2 h.1.symm, fun h ↦ ⟨ne_of_gt h, le_of_lt h⟩⟩
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ p < q), M p q) =
        ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), M p q := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1; rw [hsym q p]
  linarith

private lemma nat_add_two_mul_sq_sum_lt_psd_nonneg {N : ℕ} (κ_theta : ℝ)
    (M : Fin N → Fin N → ℝ) (hsym : ∀ p q, M p q = M q p) (hdiag : ∀ p, M p p = 1)
    (hquad : 0 ≤ ∑ p : Fin N, ∑ q : Fin N, M p q) :
    0 ≤ (N : ℝ) + 2 * (vonMisesKappa κ_theta) ^ 2 *
        ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), M p q := by
  have hsum := sum_double_eq_diag_add_two_mul_lt M hsym
  have hdiagSum : (∑ p : Fin N, M p p) = (N : ℝ) := by simp [hdiag]
  rw [hdiagSum] at hsum
  have heq :
      (N : ℝ) + 2 * (vonMisesKappa κ_theta) ^ 2 *
          ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), M p q =
        (1 - (vonMisesKappa κ_theta) ^ 2) * (N : ℝ) +
          (vonMisesKappa κ_theta) ^ 2 * ∑ p : Fin N, ∑ q : Fin N, M p q := by
    rw [hsum]; ring
  rw [heq]
  have ⟨hlo, hhi⟩ := abs_le.mp (abs_vonMisesKappa_le_one κ_theta)
  have hκsq : (vonMisesKappa κ_theta) ^ 2 ≤ 1 := by nlinarith
  exact add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg N))
    (mul_nonneg (sq_nonneg _) hquad)

private lemma sectionV_omega_nonneg (N N_H : ℕ) (d_H d_V lam κ_theta α_i β_j γ_Ai γ_Bj : ℝ)
    (hlam : 0 < lam) (hα : 0 < α_i) (hβ : 0 < β_j) (hγA : 0 ≤ γ_Ai) (hγB : 0 ≤ γ_Bj) :
    0 ≤ omegaTerm N α_i β_j γ_Ai γ_Bj
      (gammaTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun _ : Fin N ↦ (0 : ℝ)) 0 0 0 0)
      (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta)
        (fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q)
        (fun _ : Fin N ↦ (0 : ℝ)) 0 0)
      (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta)
        (fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q)
        (fun _ : Fin N ↦ (0 : ℝ)) 0 0)
      (lZeroTerm (vonMisesKappa κ_theta)
        (fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q)
        (fun _ : Fin N ↦ (0 : ℝ))) := by
  have hΩeq := omegaTerm_eq_omegaTermExpanded N α_i β_j
    (γ_Ai := γ_Ai) (γ_Bj := γ_Bj) (by linarith) (by linarith)
    (gammaTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun _ : Fin N ↦ (0 : ℝ)) 0 0 0 0)
    (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta)
      (fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q)
      (fun _ : Fin N ↦ (0 : ℝ)) 0 0)
    (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta)
      (fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q)
      (fun _ : Fin N ↦ (0 : ℝ)) 0 0)
    (lZeroTerm (vonMisesKappa κ_theta)
      (fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q)
      (fun _ : Fin N ↦ (0 : ℝ)))
  rw [hΩeq, omegaTermExpanded_def]
  have hτ : 0 ≤ tauCoeff α_i β_j γ_Ai γ_Bj := by rw [tauCoeff_def]; positivity
  have hΓ : 0 ≤ (N : ℝ) + gammaTerm N_H d_H d_V lam (vonMisesKappa κ_theta)
      (fun _ : Fin N ↦ (0 : ℝ)) 0 0 0 0 := by
    rw [gammaTerm_def]
    simp_rw [show ∀ p q : Fin N, Real.cos ((0 : ℝ) - 0 + 2 * Real.pi / lam *
      (horizDiff N_H d_H 0 0 0 0 p.val q.val + vertDiff N_H d_V 0 0 p.val q.val)) = 1
      from fun p q ↦ by simp [horizDiff_def, vertDiff_def]]
    exact nat_add_two_mul_sq_sum_lt_psd_nonneg κ_theta (fun _ _ ↦ (1 : ℝ))
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) (by positivity)
  have hL : 0 ≤ (N : ℝ) + lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta)
      (fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q)
      (fun _ : Fin N ↦ (0 : ℝ)) 0 0 := by
    rw [lAngleTerm_def]
    simp_rw [show ∀ p q : Fin N, spatialCorrelationMatrix N N_H d_H d_V lam p q *
      Real.cos ((0 : ℝ) - 0 + 2 * Real.pi / lam *
        (singleHorizDiff N_H d_H 0 0 p.val q.val + singleVertDiff N_H d_V 0 p.val q.val)) =
      spatialCorrelationMatrix N N_H d_H d_V lam p q
      from fun p q ↦ by simp [singleHorizDiff_def, singleVertDiff_def]]
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (posSemidef_spatialCorrelationMatrix N N_H d_H d_V hlam)).2 (fun _ : Fin N ↦ (1 : ℝ))
    exact nat_add_two_mul_sq_sum_lt_psd_nonneg κ_theta
      (fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q)
      (fun p q ↦ by simp [spatialCorrelationEntry_comm])
      (fun p ↦ spatialCorrelationMatrix_diag N N_H d_H d_V lam p)
      (by simpa [dotProduct, Matrix.mulVec] using hpsd)
  have hL0 : 0 ≤ (N : ℝ) + lZeroTerm (vonMisesKappa κ_theta)
      (fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q)
      (fun _ : Fin N ↦ (0 : ℝ)) := by
    rw [lZeroTerm_def]
    simp_rw [show ∀ p q : Fin N,
      (spatialCorrelationMatrix N N_H d_H d_V lam p q) ^ 2 * Real.cos ((0 : ℝ) - 0) =
      (spatialCorrelationMatrix N N_H d_H d_V lam p q) ^ 2 from fun p q ↦ by simp]
    exact nat_add_two_mul_sq_sum_lt_psd_nonneg κ_theta
      (fun p q ↦ (spatialCorrelationMatrix N N_H d_H d_V lam p q) ^ 2)
      (fun p q ↦ by simp [spatialCorrelationEntry_comm]) (fun p ↦ by simp)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact mul_nonneg hτ (by positivity)

/-- Joint non-degeneracy and hypothesis satisfiability verification on the concrete multi-pair
active-RIS benchmark ($K = 6$, $N = 32 = 8 \times 4$, $B = 3$, $\varepsilon = 4/5$,
$\kappa_{\tilde{\theta}} = 4$, $d_H = d_V = \lambda / 4$ with $\lambda = 1$, Rician factors $10$
dB, $P_R = 1/2$ W, $P_{\mathrm{DC}} = 10^{-3.5}$ W, $P_{\mathrm{SW}} = 10^{-4}$ W,
$\sigma_F^2 = 10^{-10}$ W, $\sigma_j^2 = 10^{-11}$ W, path-loss exponents $\chi_r = 2.2$ and
$\chi_d = 3.8$ at link distance $d = 20$ m) using the real spatial correlation matrix, von Mises
phase-noise attenuation, active hardware power budget cutoff, and closed-form rate formulas. -/
theorem sectionV_intended_domain_witness :
    let d_H : ℝ := 1 / 4
    let d_V : ℝ := 1 / 4
    let lam : ℝ := 1
    let P_R : ℝ := 1 / 2
    let σ_F : ℝ := (10 : ℝ) ^ (-5 : ℝ)
    let α : Fin sectionVNumPairs → ℝ := fun _ ↦ pathLossLinear (22 / 10) 20
    let β : Fin sectionVNumPairs → ℝ := fun _ ↦ pathLossLinear (22 / 10) 20
    let γ_A : Fin sectionVNumPairs → ℝ := fun _ ↦ 10
    let γ_B : Fin sectionVNumPairs → ℝ := fun _ ↦ 10
    let φ_a : Fin sectionVNumPairs → ℝ := fun _ ↦ 0
    let φ_e : Fin sectionVNumPairs → ℝ := fun _ ↦ 0
    let ζ_a : Fin sectionVNumPairs → ℝ := fun _ ↦ 0
    let ζ_e : Fin sectionVNumPairs → ℝ := fun _ ↦ 0
    let σ_static : Fin sectionVNumPairs → ℝ := fun _ ↦ (10 : ℝ) ^ (-5.5 : ℝ)
    let σ_dir : Fin sectionVNumPairs → Fin sectionVNumPairs → ℝ :=
      fun _ _ ↦ Real.sqrt (pathLossLinear (38 / 10) 20)
    let γ_dir : Fin sectionVNumPairs → Fin sectionVNumPairs → ℝ := fun _ _ ↦ 10
    let κ : ℝ := vonMisesKappa sectionVPhaseNoiseConc
    let R : Fin sectionVRisElements → Fin sectionVRisElements → ℝ :=
      fun p q ↦ spatialCorrelationMatrix sectionVRisElements sectionVHorizElements d_H d_V lam p q
    let P := sectionVChromosome.power
    let θ := sectionVChromosome.phase
    let η := uniformAmpFactor P_R sectionVRisElements P α σ_F
    let Ω : Fin sectionVNumPairs → Fin sectionVNumPairs → ℝ := fun i j ↦
      omegaTerm sectionVRisElements (α i) (β j) (γ_A i) (γ_B j)
        (gammaTerm sectionVHorizElements d_H d_V lam κ θ (φ_a i) (φ_e i) (ζ_a j) (ζ_e j))
        (lAngleTerm sectionVHorizElements d_H d_V lam κ R θ (ζ_a j) (ζ_e j))
        (lAngleTerm sectionVHorizElements d_H d_V lam κ R θ (φ_a i) (φ_e i))
        (lZeroTerm κ R θ)
    let c : Fin sectionVNumPairs → Fin sectionVNumPairs → ℝ := fun i j ↦
      crossCoeff κ (σ_dir i j) (α i) (β j) (γ_A i) (γ_B j) (γ_dir i j)
    let Υ : Fin sectionVNumPairs → Fin sectionVNumPairs → ℝ := fun i j ↦
      upsilonTerm sectionVHorizElements d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j) (ζ_e j)
    let R_sum : Chromosome sectionVNumPairs sectionVRisElements → ℝ :=
      activeRisSumRate sectionVRisElements sectionVHorizElements d_H d_V lam P_R
        sectionVPhaseNoiseConc σ_F α β γ_A γ_B φ_a φ_e ζ_a ζ_e σ_static σ_dir γ_dir
    let P_DC : ℝ := (10 : ℝ) ^ (-3.5 : ℝ)
    let P_SW : ℝ := (10 : ℝ) ^ (-4 : ℝ)
    let P_tot : ℝ := activeTotalPower P sectionVAmpEfficiency P_R sectionVRisElements P_DC P_SW
    IsFeasibleChromosome 1 sectionVPhaseBits sectionVChromosome ∧
      0 < η ∧
      (∀ j : Fin sectionVNumPairs,
        0 < approxErgodicRate sectionVRisElements P η Ω c Υ σ_dir β σ_F σ_static j) ∧
      0 < R_sum sectionVChromosome ∧
      0 < gaFitness R_sum sectionVChromosome ∧
      (sectionVRisElements : ℝ) * (P_DC + P_SW) < P_tot ∧
      0 < thresholdedActiveRate P_tot sectionVRisElements P_DC P_SW (R_sum sectionVChromosome) := by
  intro d_H d_V lam P_R σ_F α β γ_A γ_B φ_a φ_e ζ_a ζ_e σ_static σ_dir γ_dir κ R P θ η Ω c Υ R_sum
    P_DC P_SW P_tot
  have hfeas : IsFeasibleChromosome 1 sectionVPhaseBits sectionVChromosome :=
    isFeasibleChromosome_sectionVChromosome
  have hη : 0 < η := uniformAmpFactor_pos (by positivity) (by decide)
    (fun _ ↦ by simp only [P, sectionVChromosome]; positivity)
    (fun _ ↦ (pathLossLinear_pos (22 / 10) 20).le) (by positivity)
  have hΩ_nonneg : ∀ i j : Fin sectionVNumPairs, 0 ≤ Ω i j := fun i j ↦
    sectionV_omega_nonneg sectionVRisElements sectionVHorizElements d_H d_V lam
      sectionVPhaseNoiseConc (α i) (β j) (γ_A i) (γ_B j) (by norm_num [lam])
      (pathLossLinear_pos (22 / 10) 20) (pathLossLinear_pos (22 / 10) 20)
      (by norm_num [γ_A]) (by norm_num [γ_B])
  have hc_nonneg : ∀ i j : Fin sectionVNumPairs, 0 ≤ c i j := by
    intro i j
    change 0 ≤ crossCoeff κ (σ_dir i j) (α i) (β j) (γ_A i) (γ_B j) (γ_dir i j)
    rw [crossCoeff_def]
    have hκ0 : 0 ≤ κ := vonMisesKappa_nonneg (by norm_num [sectionVPhaseNoiseConc])
    exact div_nonneg (mul_nonneg (mul_nonneg hκ0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hΥ_nonneg : ∀ i j : Fin sectionVNumPairs, 0 ≤ Υ i j := fun i j ↦ by
    change 0 ≤ upsilonTerm sectionVHorizElements d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j) (ζ_e j)
    rw [upsilonTerm_def]
    exact Finset.sum_nonneg fun n _ ↦ by
      simp [θ, φ_a, φ_e, ζ_a, ζ_e, sectionVChromosome, pathDelay_def]
  have hterm_pos : ∀ i j : Fin sectionVNumPairs,
      0 < η ^ 2 * Ω i j + 2 * η * c i j * Υ i j + (σ_dir i j) ^ 2 := by
    intro i j
    have h1 : 0 ≤ η ^ 2 * Ω i j := mul_nonneg (sq_nonneg η) (hΩ_nonneg i j)
    have h2 : 0 ≤ 2 * η * c i j * Υ i j :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hη.le) (hc_nonneg i j)) (hΥ_nonneg i j)
    have h3 : 0 < (σ_dir i j) ^ 2 := by
      simp only [σ_dir]; rw [Real.sq_sqrt (pathLossLinear_pos (38 / 10) 20).le]
      exact pathLossLinear_pos (38 / 10) 20
    linarith
  have hRj : ∀ j : Fin sectionVNumPairs,
      0 < approxErgodicRate sectionVRisElements P η Ω c Υ σ_dir β σ_F σ_static j := fun j ↦
    approxErgodicRate_pos sectionVRisElements η σ_F j
      (by simp only [P, sectionVChromosome]; positivity) (hterm_pos j j)
      (fun i _ ↦ mul_nonneg (by simp only [P, sectionVChromosome]; positivity)
        (hterm_pos i j).le)
      (pathLossLinear_pos (22 / 10) 20).le (by simp only [σ_static]; positivity)
  have : NeZero sectionVNumPairs := ⟨by decide⟩
  have hRsum : 0 < R_sum sectionVChromosome := by
    change 0 < activeRisSumRate sectionVRisElements sectionVHorizElements d_H d_V lam P_R
      sectionVPhaseNoiseConc σ_F α β γ_A γ_B φ_a φ_e ζ_a ζ_e σ_static σ_dir γ_dir
      sectionVChromosome
    rw [activeRisSumRate_def]
    exact approxErgodicSumRate_pos sectionVRisElements P η Ω c Υ σ_dir β σ_F σ_static hRj
  have hPtot_gt : (sectionVRisElements : ℝ) * (P_DC + P_SW) < P_tot := by
    change (sectionVRisElements : ℝ) * (P_DC + P_SW) <
      activeTotalPower P sectionVAmpEfficiency P_R sectionVRisElements P_DC P_SW
    rw [activeTotalPower_def]
    have hPsum : 0 ≤ ∑ i : Fin sectionVNumPairs, P i :=
      Finset.sum_nonneg fun _ _ ↦ by simp only [P, sectionVChromosome]; positivity
    have hPR_pos : 0 < sectionVAmpEfficiency⁻¹ * P_R := by
      simp only [sectionVAmpEfficiency, P_R]; positivity
    linarith
  have hthresh : 0 < thresholdedActiveRate P_tot sectionVRisElements P_DC P_SW
      (R_sum sectionVChromosome) := by
    rw [thresholdedActiveRate_eq_of_gt hPtot_gt (R_sum sectionVChromosome)]
    exact hRsum
  exact ⟨hfeas, hη, hRj, hRsum, gaFitness_pos hRsum, hPtot_gt, hthresh⟩

end Papers.arxiv_2208_07840

end
