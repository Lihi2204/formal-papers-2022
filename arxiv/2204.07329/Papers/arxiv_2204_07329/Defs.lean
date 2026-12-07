module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Risk-Aware Stability,
   Ultimate Boundedness, and Positive Invariance", arXiv:2204.07329 (v2),
   https://arxiv.org/abs/2204.07329, DOI: https://doi.org/10.1109/TAC.2023.3301817. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Definitions for Risk-Aware Stability, Ultimate Boundedness, and Positive Invariance

Core definitions for Masako Kishida, *"Risk-Aware Stability, Ultimate Boundedness, and Positive
Invariance"* (`arXiv:2204.07329v2`).

## Main declarations

- `Papers.arxiv_2204_07329.cvar`: Conditional Value-at-Risk at tail level `ε ∈ (0, 1)` via the
  Rockafellar–Uryasev variational formula.
- `Papers.arxiv_2204_07329.worstCaseCVaR`: Worst-case CVaR over an ambiguity set `Pset` of
  probability measures.
- `Papers.arxiv_2204_07329.MomentAmbiguitySet` and
  `Papers.arxiv_2204_07329.IidAmbiguitySet`: Second-order moment ambiguity sets for single random
  vectors and finite i.i.d. disturbance sequences.
- `Papers.arxiv_2204_07329.linStateNoInput` and `Papers.arxiv_2204_07329.linStateWithInput`:
  Discrete-time linear stochastic state evolutions without inputs and with bounded inputs.
- `Papers.arxiv_2204_07329.IsPracticalCVaRStable`,
  `Papers.arxiv_2204_07329.IsCVaRUltimateBound`, and
  `Papers.arxiv_2204_07329.IsCVaRPosInvariant`: Input-free worst-case CVaR stability, ultimate
  boundedness, and positive invariance.
- `Papers.arxiv_2204_07329.IsPracticalCVaRISS`,
  `Papers.arxiv_2204_07329.IsCVaRInputUltimateBound`, and
  `Papers.arxiv_2204_07329.IsCVaRRobustPosInvariant`: Bounded-input worst-case CVaR
  input-to-state stability, ultimate boundedness, and robust positive invariance.
- `Papers.arxiv_2204_07329.eventTriggeredPair` and `Papers.arxiv_2204_07329.triggerTime`:
  Discrete-time event-triggered closed-loop trajectory and triggering time sequence.

## Source correspondence

- Section II-B (`root2.tex:141-240`): `cvar`, `worstCaseCVaR`, `MomentAmbiguitySet`,
  `IidAmbiguitySet`.
- Section III (`root2.tex:253-453`): `linStateNoInput`, `blockControllabilityMatrix`,
  `IsPracticalCVaRStable`, `IsCVaRUltimateBound`, `IsCVaRPosInvariant`.
- Section IV (`root2.tex:456-646`): `linStateWithInput`, `maxInputNormSq`,
  `IsPracticalCVaRISS`, `IsCVaRInputUltimateBound`, `IsCVaRRobustPosInvariant`.
- Section V (`root2.tex:649-782`): `eventTriggeredPair`, `eventTriggeredState`,
  `eventTriggeredHeld`, `eventTriggeredError`, `eventTriggeredControl`, `triggerTime`.

## Formalization Notes

None in this definitions module; see `README.md#formalization-notes` for Corollary 5.4.
-/

open MeasureTheory
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2204_07329

@[expose] public section

/-! ### 1. Conditional Value-at-Risk and Moment Ambiguity Sets -/

/-- Conditional Value-at-Risk (`\mathbb{P}\text{-CVaR}_{\varepsilon}[L(\xi)]`) of a loss function
`L : Ω → ℝ` under a probability measure `P` at tail risk level `ε ∈ (0, 1)`, defined via the
Rockafellar–Uryasev infimum formula. -/
noncomputable def cvar {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ε : ℝ) (L : Ω → ℝ) : ℝ :=
  sInf (Set.range fun β : ℝ ↦ β + ε⁻¹ * ∫ ω, max (L ω - β) 0 ∂P)

/-- Definitional unfolding of `cvar`. -/
theorem cvar_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ) (L : Ω → ℝ) :
    cvar P ε L = sInf (Set.range fun β : ℝ ↦ β + ε⁻¹ * ∫ ω, max (L ω - β) 0 ∂P) := by
  rw [cvar]

/-- Worst-case Conditional Value-at-Risk
`\sup_{\mathbb{P} \in \mathcal{P}} \mathbb{P}\text{-CVaR}_{\varepsilon}[L(\xi)]`
over an ambiguity set `Pset` of probability measures. -/
noncomputable def worstCaseCVaR {Ω : Type*} [MeasurableSpace Ω]
    (Pset : Set (Measure Ω)) (ε : ℝ) (L : Ω → ℝ) : ℝ :=
  sSup ((fun P ↦ cvar P ε L) '' Pset)

/-- Definitional unfolding of `worstCaseCVaR`. -/
theorem worstCaseCVaR_def {Ω : Type*} [MeasurableSpace Ω]
    (Pset : Set (Measure Ω)) (ε : ℝ) (L : Ω → ℝ) :
    worstCaseCVaR Pset ε L = sSup ((fun P ↦ cvar P ε L) '' Pset) := by
  rw [worstCaseCVaR]

/-- Second-order moment ambiguity set `\mathcal{P}(\mu, \Sigma)` of all probability measures on
`\mathbb{R}^n` (`EuclideanSpace ℝ (Fin n)`) with finite second moments, mean `μ`, and covariance
matrix `Sigma`. -/
def MomentAmbiguitySet {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin n) (Fin n) ℝ) : Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {P | IsProbabilityMeasure P ∧
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) P ∧
    (∀ i : Fin n, (∫ ξ, ξ.ofLp i ∂P) = μ.ofLp i) ∧
    (∀ i j : Fin n, (∫ ξ, (ξ.ofLp i - μ.ofLp i) * (ξ.ofLp j - μ.ofLp j) ∂P) = Sigma i j)}

/-- Membership characterization for `MomentAmbiguitySet`. -/
@[simp, grind =]
theorem mem_momentAmbiguitySet_iff {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))} :
    P ∈ MomentAmbiguitySet μ Sigma ↔
      IsProbabilityMeasure P ∧
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) P ∧
      (∀ i : Fin n, (∫ ξ, ξ.ofLp i ∂P) = μ.ofLp i) ∧
      (∀ i j : Fin n, (∫ ξ, (ξ.ofLp i - μ.ofLp i) * (ξ.ofLp j - μ.ofLp j) ∂P) = Sigma i j) := by
  rw [MomentAmbiguitySet, Set.mem_ofPred_eq]

/-- Joint second-order moment ambiguity set `\mathcal{P}_m` for a sequence of `m` uncorrelated
zero-mean random vectors in `\mathbb{R}^n` with common covariance `Sigma`, matching
`\mathbb{E}[\bar{\xi}\bar{\xi}^\top] = I_m \otimes \Sigma`. -/
def IidAmbiguitySet {n : ℕ} (m : ℕ) (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    Set (Measure (Fin m → EuclideanSpace ℝ (Fin n))) :=
  {P | IsProbabilityMeasure P ∧
    (∀ s : Fin m, Integrable (fun ξ : Fin m → EuclideanSpace ℝ (Fin n) ↦ ‖ξ s‖ ^ 2) P) ∧
    (∀ (s : Fin m) (i : Fin n), (∫ ξ, (ξ s).ofLp i ∂P) = 0) ∧
    (∀ (s₁ s₂ : Fin m) (i j : Fin n),
      (∫ ξ, (ξ s₁).ofLp i * (ξ s₂).ofLp j ∂P) = if s₁ = s₂ then Sigma i j else 0)}

/-- Membership characterization for `IidAmbiguitySet`. -/
@[simp, grind =]
theorem mem_iidAmbiguitySet_iff {n m : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    {P : Measure (Fin m → EuclideanSpace ℝ (Fin n))} :
    P ∈ IidAmbiguitySet m Sigma ↔
      IsProbabilityMeasure P ∧
      (∀ s : Fin m, Integrable (fun ξ : Fin m → EuclideanSpace ℝ (Fin n) ↦ ‖ξ s‖ ^ 2) P) ∧
      (∀ (s : Fin m) (i : Fin n), (∫ ξ, (ξ s).ofLp i ∂P) = 0) ∧
      (∀ (s₁ s₂ : Fin m) (i j : Fin n),
        (∫ ξ, (ξ s₁).ofLp i * (ξ s₂).ofLp j ∂P) = if s₁ = s₂ then Sigma i j else 0) := by
  rw [IidAmbiguitySet, Set.mem_ofPred_eq]

/-- Flatten a finite tuple `ξ : Fin m → EuclideanSpace ℝ (Fin n)` into a single stacked vector
`\bar{\xi} \in \mathbb{R}^{nm}` (`EuclideanSpace ℝ (Fin m × Fin n)`). -/
def flattenVec {m n : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 (fun p ↦ (ξ p.1).ofLp p.2)

/-- Coordinate evaluation of `flattenVec`. -/
@[simp, grind =]
theorem flattenVec_apply {m n : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin n))
    (p : Fin m × Fin n) :
    (flattenVec ξ).ofLp p = (ξ p.1).ofLp p.2 := by
  rw [flattenVec, WithLp.ofLp_toLp]

/-- Inverse of `flattenVec`, unstacking `EuclideanSpace ℝ (Fin m × Fin n)` into `m` blocks in
`EuclideanSpace ℝ (Fin n)`. -/
def unflattenVec {m n : ℕ} (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    Fin m → EuclideanSpace ℝ (Fin n) :=
  fun s ↦ WithLp.toLp 2 (fun i ↦ z.ofLp (s, i))

/-- Coordinate evaluation of `unflattenVec`. -/
@[simp, grind =]
theorem unflattenVec_apply {m n : ℕ} (z : EuclideanSpace ℝ (Fin m × Fin n))
    (s : Fin m) (i : Fin n) :
    (unflattenVec z s).ofLp i = z.ofLp (s, i) := by
  rw [unflattenVec, WithLp.ofLp_toLp]

/-- Extend a finite `t`-step sequence `Fin t → X` by `0` to `ℕ → X`. -/
def extendFin {X : Type*} [Zero X] {t : ℕ} (w : Fin t → X) (s : ℕ) : X :=
  if hs : s < t then w ⟨s, hs⟩ else 0

/-- Evaluation of `extendFin` within range. -/
@[simp, grind =]
theorem extendFin_of_lt {X : Type*} [Zero X] {t s : ℕ} (w : Fin t → X) (hs : s < t) :
    extendFin w s = w ⟨s, hs⟩ := by
  rw [extendFin, dite_eq_left hs]

/-- Evaluation of `extendFin` outside range. -/
@[simp]
theorem extendFin_of_ge {X : Type*} [Zero X] {t s : ℕ} (w : Fin t → X) (hs : t ≤ s) :
    extendFin w s = 0 := by
  rw [extendFin, dite_eq_right (not_lt.mpr hs)]

/-! ### 2. Discrete-Time Linear Stochastic Systems -/

/-- Block controllability / disturbance-response matrix
`H_t = [A^{t-1} E, A^{t-2} E, ..., E] \in \mathbb{R}^{n_x \times (t n_w)}`. -/
def blockControllabilityMatrix {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (t : ℕ) : Matrix (Fin n_x) (Fin t × Fin n_w) ℝ :=
  Matrix.of fun i kj ↦ ((A ^ (t - 1 - kj.1.1)) * E) i kj.2

/-- Entry evaluation of `blockControllabilityMatrix`. -/
@[simp, grind =]
theorem blockControllabilityMatrix_apply {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (t : ℕ) (i : Fin n_x) (kj : Fin t × Fin n_w) :
    blockControllabilityMatrix A E t i kj = ((A ^ (t - 1 - kj.1.1)) * E) i kj.2 := by
  rw [blockControllabilityMatrix, Matrix.of_apply]

/-- Definitional unfolding lemma for `blockControllabilityMatrix`. -/
theorem blockControllabilityMatrix_def {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (t : ℕ) :
    blockControllabilityMatrix A E t =
      Matrix.of fun i kj ↦ ((A ^ (t - 1 - kj.1.1)) * E) i kj.2 :=
  rfl

/-- State trajectory `x_t` of the input-free discrete-time linear stochastic system
`x_{t+1} = A x_t + E w_t` starting from `x_0`. -/
noncomputable def linStateNoInput {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) :
    ℕ → EuclideanSpace ℝ (Fin n_x)
  | 0 => x₀
  | t + 1 => A.toEuclideanLin (linStateNoInput A E x₀ w t) + E.toEuclideanLin (w t)

/-- Base case `t = 0` of `linStateNoInput`. -/
@[simp, grind =]
theorem linStateNoInput_zero {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) :
    linStateNoInput A E x₀ w 0 = x₀ := by
  rw [linStateNoInput]

/-- Step recurrence `t + 1` of `linStateNoInput`. -/
@[simp, grind =]
theorem linStateNoInput_succ {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    linStateNoInput A E x₀ w (t + 1) =
      A.toEuclideanLin (linStateNoInput A E x₀ w t) + E.toEuclideanLin (w t) := by
  rw [linStateNoInput]

/-- State trajectory `x_t` of the discrete-time linear stochastic system with input
`x_{t+1} = A x_t + D v_t + E w_t` starting from `x_0`. -/
noncomputable def linStateWithInput {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (v : ℕ → EuclideanSpace ℝ (Fin n_v))
    (w : ℕ → EuclideanSpace ℝ (Fin n_w)) :
    ℕ → EuclideanSpace ℝ (Fin n_x)
  | 0 => x₀
  | t + 1 =>
      A.toEuclideanLin (linStateWithInput A D E x₀ v w t) +
        D.toEuclideanLin (v t) + E.toEuclideanLin (w t)

/-- Base case `t = 0` of `linStateWithInput`. -/
@[simp, grind =]
theorem linStateWithInput_zero {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (v : ℕ → EuclideanSpace ℝ (Fin n_v))
    (w : ℕ → EuclideanSpace ℝ (Fin n_w)) :
    linStateWithInput A D E x₀ v w 0 = x₀ := by
  rw [linStateWithInput]

/-- Step recurrence `t + 1` of `linStateWithInput`. -/
@[simp, grind =]
theorem linStateWithInput_succ {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (v : ℕ → EuclideanSpace ℝ (Fin n_v))
    (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    linStateWithInput A D E x₀ v w (t + 1) =
      A.toEuclideanLin (linStateWithInput A D E x₀ v w t) +
        D.toEuclideanLin (v t) + E.toEuclideanLin (w t) := by
  rw [linStateWithInput]

/-! ### 3. Worst-Case CVaR Stability, Ultimate Boundedness, and Positive Invariance -/

/-- Practical asymptotic worst-case CVaR stability (`Definition 3.1`, `defi:stability`) for the
input-free system `x_{t+1} = A x_t + E w_t`: there exist a class-`\mathcal{KL}` function `β` and
a constant `c ≥ 0` such that
`\sup_{\mathbb{P} \in \mathcal{P}_t} \mathbb{P}\text{-CVaR}_{\varepsilon}[\|x_t\|^2]` is at most
`\beta(\|x_0\|^2, t) + c` for all `t ≥ 0`. -/
def IsPracticalCVaRStable {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ) (ε : ℝ) : Prop :=
  ∃ (β : ℝ → ℝ → ℝ) (c : ℝ), ODE.IsClassKL β ∧ 0 ≤ c ∧
    ∀ (x₀ : EuclideanSpace ℝ (Fin n_x)) (t : ℕ),
      worstCaseCVaR (IidAmbiguitySet t Sigmaw) ε
        (fun w ↦ ‖linStateNoInput A E x₀ (extendFin w) t‖ ^ 2) ≤
          β (‖x₀‖ ^ 2) t + c

/-- Definitional unfolding lemma for `IsPracticalCVaRStable`. -/
theorem IsPracticalCVaRStable_def {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ) (ε : ℝ) :
    IsPracticalCVaRStable A E Sigmaw ε ↔
      ∃ (β : ℝ → ℝ → ℝ) (c : ℝ), ODE.IsClassKL β ∧ 0 ≤ c ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin n_x)) (t : ℕ),
          worstCaseCVaR (IidAmbiguitySet t Sigmaw) ε
            (fun w ↦ ‖linStateNoInput A E x₀ (extendFin w) t‖ ^ 2) ≤
              β (‖x₀‖ ^ 2) t + c :=
  Iff.rfl

/-- Worst-case CVaR ultimate bound (`Definition 3.3`) for the input-free system: the sublevel set
`\{x : f(x) \leq 0\}` is an ultimate bound if for every initial state `x_0` there exists `T > 0`
such that `\sup_{\mathbb{P} \in \mathcal{P}_t} \mathbb{P}\text{-CVaR}_{\varepsilon}[f(x_t)] \leq 0`
for all `t ≥ T`. -/
def IsCVaRUltimateBound {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin n_x) → ℝ) : Prop :=
  ∀ x₀ : EuclideanSpace ℝ (Fin n_x), ∃ T : ℕ, 0 < T ∧ ∀ t : ℕ, T ≤ t →
    worstCaseCVaR (IidAmbiguitySet t Sigmaw) ε
      (fun w ↦ f (linStateNoInput A E x₀ (extendFin w) t)) ≤ 0

/-- Definitional unfolding lemma for `IsCVaRUltimateBound`. -/
theorem IsCVaRUltimateBound_def {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin n_x) → ℝ) :
    IsCVaRUltimateBound A E Sigmaw ε f ↔
      ∀ x₀ : EuclideanSpace ℝ (Fin n_x), ∃ T : ℕ, 0 < T ∧ ∀ t : ℕ, T ≤ t →
        worstCaseCVaR (IidAmbiguitySet t Sigmaw) ε
          (fun w ↦ f (linStateNoInput A E x₀ (extendFin w) t)) ≤ 0 :=
  Iff.rfl

/-- Worst-case CVaR positively invariant set (`Definition 3.5`) for the input-free system: the
sublevel set `\{x : f(x) \leq 0\}` is positively invariant if `f(x_0) \leq 0` implies
`\sup_{\mathbb{P} \in \mathcal{P}_k} \mathbb{P}\text{-CVaR}_{\varepsilon}[f(x_k)] \leq 0`
for all `k > 0`. -/
def IsCVaRPosInvariant {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin n_x) → ℝ) : Prop :=
  ∀ x₀ : EuclideanSpace ℝ (Fin n_x), f x₀ ≤ 0 → ∀ k : ℕ, 0 < k →
    worstCaseCVaR (IidAmbiguitySet k Sigmaw) ε
      (fun w ↦ f (linStateNoInput A E x₀ (extendFin w) k)) ≤ 0

/-- Definitional unfolding lemma for `IsCVaRPosInvariant`. -/
theorem IsCVaRPosInvariant_def {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin n_x) → ℝ) :
    IsCVaRPosInvariant A E Sigmaw ε f ↔
      ∀ x₀ : EuclideanSpace ℝ (Fin n_x), f x₀ ≤ 0 → ∀ k : ℕ, 0 < k →
        worstCaseCVaR (IidAmbiguitySet k Sigmaw) ε
          (fun w ↦ f (linStateNoInput A E x₀ (extendFin w) k)) ≤ 0 :=
  Iff.rfl

/-- Running maximum `\max_{\tau \in [0, t-1]} \|v_\tau\|^2` of squared input norms over `[0, t-1]`
(defaulting to `0` at `t = 0`). -/
noncomputable def maxInputNormSq {n_v : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin n_v)) (t : ℕ) : ℝ :=
  if h : 0 < t then
    (Finset.range t).sup' ⟨0, Finset.mem_range.mpr h⟩ (fun τ ↦ ‖v τ‖ ^ 2)
  else
    0

/-- Definitional unfolding lemma for `maxInputNormSq`. -/
theorem maxInputNormSq_def {n_v : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin n_v)) (t : ℕ) :
    maxInputNormSq v t =
      if h : 0 < t then
        (Finset.range t).sup' ⟨0, Finset.mem_range.mpr h⟩ (fun τ ↦ ‖v τ‖ ^ 2)
      else
        0 :=
  rfl

/-- Practical worst-case CVaR input-to-state stability (`Definition 4.1`, `defi:stability2`) for
`x_{t+1} = A x_t + D v_t + E w_t` with `\|v_\tau\| \leq d`: there exist `\beta \in \mathcal{KL}`,
`\gamma \in \mathcal{K}`, and `c \geq 0` bounding
`\sup_{\mathbb{P} \in \mathcal{P}_t} \mathbb{P}\text{-CVaR}_{\varepsilon}[\|x_t\|^2]`. -/
def IsPracticalCVaRISS {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ)
    (ε d : ℝ) : Prop :=
  ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (c : ℝ),
    ODE.IsClassKL β ∧ ODE.IsClassK γ ∧ 0 ≤ c ∧
    ∀ (x₀ : EuclideanSpace ℝ (Fin n_x)) (v : ℕ → EuclideanSpace ℝ (Fin n_v)),
      (∀ τ : ℕ, ‖v τ‖ ≤ d) → ∀ t : ℕ,
        worstCaseCVaR (IidAmbiguitySet t Sigmaw) ε
          (fun w ↦ ‖linStateWithInput A D E x₀ v (extendFin w) t‖ ^ 2) ≤
            β (‖x₀‖ ^ 2) t + γ (maxInputNormSq v t) + c

/-- Definitional unfolding lemma for `IsPracticalCVaRISS`. -/
theorem IsPracticalCVaRISS_def {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ)
    (ε d : ℝ) :
    IsPracticalCVaRISS A D E Sigmaw ε d ↔
      ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (c : ℝ),
        ODE.IsClassKL β ∧ ODE.IsClassK γ ∧ 0 ≤ c ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin n_x)) (v : ℕ → EuclideanSpace ℝ (Fin n_v)),
          (∀ τ : ℕ, ‖v τ‖ ≤ d) → ∀ t : ℕ,
            worstCaseCVaR (IidAmbiguitySet t Sigmaw) ε
              (fun w ↦ ‖linStateWithInput A D E x₀ v (extendFin w) t‖ ^ 2) ≤
                β (‖x₀‖ ^ 2) t + γ (maxInputNormSq v t) + c :=
  Iff.rfl

/-- Worst-case CVaR ultimate bound with bounded input (`Definition 4.3`) for
`x_{t+1} = A x_t + D v_t + E w_t` under `\|v_\tau\| \leq d`. -/
def IsCVaRInputUltimateBound {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ)
    (ε d : ℝ) (f : EuclideanSpace ℝ (Fin n_x) → ℝ) : Prop :=
  ∀ (x₀ : EuclideanSpace ℝ (Fin n_x)) (v : ℕ → EuclideanSpace ℝ (Fin n_v)),
    (∀ τ : ℕ, ‖v τ‖ ≤ d) → ∃ T : ℕ, 0 < T ∧ ∀ t : ℕ, T ≤ t →
      worstCaseCVaR (IidAmbiguitySet t Sigmaw) ε
        (fun w ↦ f (linStateWithInput A D E x₀ v (extendFin w) t)) ≤ 0

/-- Definitional unfolding lemma for `IsCVaRInputUltimateBound`. -/
theorem IsCVaRInputUltimateBound_def {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ)
    (ε d : ℝ) (f : EuclideanSpace ℝ (Fin n_x) → ℝ) :
    IsCVaRInputUltimateBound A D E Sigmaw ε d f ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin n_x)) (v : ℕ → EuclideanSpace ℝ (Fin n_v)),
        (∀ τ : ℕ, ‖v τ‖ ≤ d) → ∃ T : ℕ, 0 < T ∧ ∀ t : ℕ, T ≤ t →
          worstCaseCVaR (IidAmbiguitySet t Sigmaw) ε
            (fun w ↦ f (linStateWithInput A D E x₀ v (extendFin w) t)) ≤ 0 :=
  Iff.rfl

/-- Worst-case CVaR robust positively invariant set (`Definition 4.5`) for
`x_{t+1} = A x_t + D v_t + E w_t` under `\|v_\tau\| \leq d`. -/
def IsCVaRRobustPosInvariant {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ)
    (ε d : ℝ) (f : EuclideanSpace ℝ (Fin n_x) → ℝ) : Prop :=
  ∀ x₀ : EuclideanSpace ℝ (Fin n_x), f x₀ ≤ 0 →
    ∀ (v : ℕ → EuclideanSpace ℝ (Fin n_v)), (∀ τ : ℕ, ‖v τ‖ ≤ d) →
      ∀ k : ℕ, 0 < k →
        worstCaseCVaR (IidAmbiguitySet k Sigmaw) ε
          (fun w ↦ f (linStateWithInput A D E x₀ v (extendFin w) k)) ≤ 0

/-- Definitional unfolding lemma for `IsCVaRRobustPosInvariant`. -/
theorem IsCVaRRobustPosInvariant_def {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ)
    (ε d : ℝ) (f : EuclideanSpace ℝ (Fin n_x) → ℝ) :
    IsCVaRRobustPosInvariant A D E Sigmaw ε d f ↔
      ∀ x₀ : EuclideanSpace ℝ (Fin n_x), f x₀ ≤ 0 →
        ∀ (v : ℕ → EuclideanSpace ℝ (Fin n_v)), (∀ τ : ℕ, ‖v τ‖ ≤ d) →
          ∀ k : ℕ, 0 < k →
            worstCaseCVaR (IidAmbiguitySet k Sigmaw) ε
              (fun w ↦ f (linStateWithInput A D E x₀ v (extendFin w) k)) ≤ 0 :=
  Iff.rfl

/-! ### 4. Event-Triggered Control Dynamics -/

/-- Recursive closed-loop state and held-state pair `(x_t, \hat{x}_t)` for the event-triggered
control system `x_{t+1} = A x_t + B K \hat{x}_t + E w_t` with triggering condition
`trigger x \hat{x}`. At `t = 0`, `(x_0, \hat{x}_0) = (x_0, x_0)`; at `t + 1`, `\hat{x}_{t+1}`
updates to `x_{t+1}` if `trigger x_{t+1} \hat{x}_t` holds and otherwise holds `\hat{x}_t`. -/
noncomputable def eventTriggeredPair {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) :
    ℕ → EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_x)
  | 0 => (x₀, x₀)
  | t + 1 =>
      let prev := eventTriggeredPair A B E K trigger x₀ w t
      let x_next := A.toEuclideanLin prev.1 +
        B.toEuclideanLin (K.toEuclideanLin prev.2) + E.toEuclideanLin (w t)
      (x_next, @ite _ (trigger x_next prev.2) (Classical.propDecidable _) x_next prev.2)

/-- Base case `t = 0` of `eventTriggeredPair`. -/
@[simp, grind =]
theorem eventTriggeredPair_zero {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) :
    eventTriggeredPair A B E K trigger x₀ w 0 = (x₀, x₀) := by
  rw [eventTriggeredPair]

/-- Step recurrence `t + 1` of `eventTriggeredPair`. -/
theorem eventTriggeredPair_succ {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    eventTriggeredPair A B E K trigger x₀ w (t + 1) =
      let prev := eventTriggeredPair A B E K trigger x₀ w t
      let x_next := A.toEuclideanLin prev.1 +
        B.toEuclideanLin (K.toEuclideanLin prev.2) + E.toEuclideanLin (w t)
      (x_next, @ite _ (trigger x_next prev.2) (Classical.propDecidable _) x_next prev.2) := by
  rw [eventTriggeredPair]

/-- State `x_t` of the event-triggered closed-loop system. -/
noncomputable def eventTriggeredState {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n_x) :=
  (eventTriggeredPair A B E K trigger x₀ w t).1

/-- Definitional unfolding lemma for `eventTriggeredState`. -/
theorem eventTriggeredState_def {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    eventTriggeredState A B E K trigger x₀ w t =
      (eventTriggeredPair A B E K trigger x₀ w t).1 :=
  rfl

/-- Base case `t = 0` of `eventTriggeredState`. -/
@[simp, grind =]
theorem eventTriggeredState_zero {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) :
    eventTriggeredState A B E K trigger x₀ w 0 = x₀ := by
  rw [eventTriggeredState, eventTriggeredPair_zero]

/-- Held state `\hat{x}_t` used by the event-triggered controller at time `t`. -/
noncomputable def eventTriggeredHeld {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n_x) :=
  (eventTriggeredPair A B E K trigger x₀ w t).2

/-- Definitional unfolding lemma for `eventTriggeredHeld`. -/
theorem eventTriggeredHeld_def {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    eventTriggeredHeld A B E K trigger x₀ w t =
      (eventTriggeredPair A B E K trigger x₀ w t).2 :=
  rfl

/-- Base case `t = 0` of `eventTriggeredHeld`. -/
@[simp, grind =]
theorem eventTriggeredHeld_zero {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) :
    eventTriggeredHeld A B E K trigger x₀ w 0 = x₀ := by
  rw [eventTriggeredHeld, eventTriggeredPair_zero]

/-- Step recurrence `t + 1` of `eventTriggeredState`. -/
theorem eventTriggeredState_succ {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    eventTriggeredState A B E K trigger x₀ w (t + 1) =
      A.toEuclideanLin (eventTriggeredState A B E K trigger x₀ w t) +
        B.toEuclideanLin (K.toEuclideanLin
          (eventTriggeredHeld A B E K trigger x₀ w t)) +
        E.toEuclideanLin (w t) :=
  rfl

/-- Step recurrence `t + 1` of `eventTriggeredHeld`. -/
theorem eventTriggeredHeld_succ {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    eventTriggeredHeld A B E K trigger x₀ w (t + 1) =
      @ite _ (trigger (eventTriggeredState A B E K trigger x₀ w (t + 1))
          (eventTriggeredHeld A B E K trigger x₀ w t))
        (Classical.propDecidable _)
        (eventTriggeredState A B E K trigger x₀ w (t + 1))
        (eventTriggeredHeld A B E K trigger x₀ w t) :=
  rfl

/-- Event-triggered state error `e_t = \hat{x}_t - x_t`. -/
noncomputable def eventTriggeredError {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n_x) :=
  eventTriggeredHeld A B E K trigger x₀ w t - eventTriggeredState A B E K trigger x₀ w t

/-- Definitional unfolding lemma for `eventTriggeredError`. -/
theorem eventTriggeredError_def {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    eventTriggeredError A B E K trigger x₀ w t =
      eventTriggeredHeld A B E K trigger x₀ w t -
        eventTriggeredState A B E K trigger x₀ w t :=
  rfl

/-- Event-triggered control input `u_t = K \hat{x}_t`. -/
noncomputable def eventTriggeredControl {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n_u) :=
  K.toEuclideanLin (eventTriggeredHeld A B E K trigger x₀ w t)

/-- Explicit triggering time sequence `t_0 = 0`,
`t_{k+1} = \min \{t > t_k : \mathrm{trigger}(x_t, x_{t_k})\}`
(returning `none` once no further triggering event occurs). -/
noncomputable def triggerTime {n_x : ℕ}
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x : ℕ → EuclideanSpace ℝ (Fin n_x)) : ℕ → Option ℕ
  | 0 => some 0
  | k + 1 =>
      match triggerTime trigger x k with
      | none => none
      | some tk =>
          @dite (Option ℕ) (∃ t : ℕ, tk < t ∧ trigger (x t) (x tk))
            (Classical.propDecidable _)
            (fun h ↦ some (@Nat.find _ (Classical.decPred _) h))
            (fun _ ↦ none)

/-- Base case `k = 0` of `triggerTime`. -/
@[simp, grind =]
theorem triggerTime_zero {n_x : ℕ}
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x : ℕ → EuclideanSpace ℝ (Fin n_x)) :
    triggerTime trigger x 0 = some 0 := by
  rw [triggerTime]

/-- Step recurrence `k + 1` of `triggerTime`. -/
theorem triggerTime_succ {n_x : ℕ}
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x : ℕ → EuclideanSpace ℝ (Fin n_x)) (k : ℕ) :
    triggerTime trigger x (k + 1) =
      match triggerTime trigger x k with
      | none => none
      | some tk =>
          @dite (Option ℕ) (∃ t : ℕ, tk < t ∧ trigger (x t) (x tk))
            (Classical.propDecidable _)
            (fun h ↦ some (@Nat.find _ (Classical.decPred _) h))
            (fun _ ↦ none) := by
  rw [triggerTime]

end

end Papers.arxiv_2204_07329
