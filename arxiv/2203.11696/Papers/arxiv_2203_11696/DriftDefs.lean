module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Henrik Metsch, Jonathan Neuhauser,
   Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann Reger, "Accelerating Extremum Seeking
   Convergence by Richardson Extrapolation Methods", arXiv:2203.11696 (v1),
   https://arxiv.org/abs/2203.11696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2203_11696.Defs

/-!
# Shared Definitions: Drift-Perturbed Extremum Seeking Loop, Hierarchy, and Majorants

Defines the exponential drift signal, full drift loop and Riccati ODE predicates, perturbation ODE
hierarchy, mode expansion coefficients, extraction operators, and Catalan majorant parameters from
Metsch, Neuhauser, Jouffroy, Laleg-Kirati, and Reger (`arXiv:2203.11696v1`).
-/

public section

namespace Papers.arxiv_2203_11696

/-- The exponential drift signal $q(t) = q_0 e^{-\delta t}$. -/
noncomputable def driftSignal (q₀ δ t : ℝ) : ℝ := q₀ * Real.exp (-δ * t)

theorem driftSignal_def (q₀ δ t : ℝ) : driftSignal q₀ δ t = q₀ * Real.exp (-δ * t) := by rfl

@[simp]
theorem driftSignal_zero (q₀ δ : ℝ) : driftSignal q₀ δ 0 = q₀ := by simp [driftSignal]

@[fun_prop]
theorem continuous_driftSignal (q₀ δ : ℝ) : Continuous (driftSignal q₀ δ) := by
  unfold driftSignal; fun_prop

/-- Time-dependent quadratic objective $f(x, t) = (x - L - q(t))^2$ for the drift-modified
extremum seeking loop (Section III.B). -/
noncomputable def driftObjective (L q₀ δ x t : ℝ) : ℝ :=
  (x - L - driftSignal q₀ δ t) ^ 2

theorem driftObjective_def (L q₀ δ x t : ℝ) :
    driftObjective L q₀ δ x t = (x - L - driftSignal q₀ δ t) ^ 2 := by rfl

/-- Solution predicate for the noiseless drift-modified extremum seeking loop ODE (Eq. (14),
) on $[0, T_{\max}]$:
$\dot{x}(s) = -(x(s) - L - q(s) + \epsilon\sin(\omega s))^2 \sin(\omega s)$. -/
structure IsDriftLoopSolOn (L ε ω q₀ δ Tmax : ℝ) (x : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn x (Set.Icc 0 Tmax)
  hasDerivWithinAt : ∀ s ∈ Set.Icc 0 Tmax,
    HasDerivWithinAt x
      (-((x s - L - driftSignal q₀ δ s + ε * Real.sin (ω * s)) ^ 2 * Real.sin (ω * s)))
      (Set.Icc 0 Tmax) s

/-- Solution predicate for the first-order drift Riccati ODE (Eq. (15), ) on
$[0, T_{\max}]$:
$\dot{z}(s) = 2\epsilon\sin^2(\omega s) z(s) - \delta q(s) z(s)^2 + \sin(\omega s)$. -/
structure IsDriftRiccatiSolOn (ε ω q₀ δ Tmax : ℝ) (z : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn z (Set.Icc 0 Tmax)
  hasDerivWithinAt : ∀ s ∈ Set.Icc 0 Tmax,
    HasDerivWithinAt z
      (2 * ε * Real.sin (ω * s) ^ 2 * z s - δ * driftSignal q₀ δ s * z s ^ 2 + Real.sin (ω * s))
      (Set.Icc 0 Tmax) s

/-- Predicate characterizing a sequence of $C^1$ functions $z : \mathbb{N} \to \mathbb{R} \to
\mathbb{R}$ solving the recursive perturbation ODE hierarchy (Eqs. (16)–(17)). -/
structure IsDriftPerturbHierarchy (ε ω q₀ δ z₀_init : ℝ) (z : ℕ → ℝ → ℝ) : Prop where
  contDiff : ∀ n : ℕ, ContDiff ℝ 1 (z n)
  zero_init : z 0 0 = z₀_init
  zero_ode : ∀ t : ℝ, deriv (z 0) t - 2 * ε * Real.sin (ω * t) ^ 2 * z 0 t = Real.sin (ω * t)
  succ_init : ∀ n : ℕ, z (n + 1) 0 = 0
  succ_ode : ∀ n : ℕ, ∀ t : ℝ,
    deriv (z (n + 1)) t - 2 * ε * Real.sin (ω * t) ^ 2 * z (n + 1) t =
      -driftSignal q₀ δ t * ∑ j ∈ Finset.range (n + 1), z j t * z (n - j) t

theorem IsDriftPerturbHierarchy.init_of_pos {ε ω q₀ δ z₀_init : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z) {n : ℕ} (hn : 1 ≤ n) : z n 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact hz.succ_init k

theorem IsDriftPerturbHierarchy.ode_of_pos {ε ω q₀ δ z₀_init : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    deriv (z n) t - 2 * ε * Real.sin (ω * t) ^ 2 * z n t =
      -driftSignal q₀ δ t * ∑ j ∈ Finset.range n, z j t * z (n - 1 - j) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using hz.succ_ode k t

theorem IsDriftPerturbHierarchy.differentiable {ε ω q₀ δ z₀_init : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z) (n : ℕ) : Differentiable ℝ (z n) :=
  (hz.contDiff n).differentiable one_ne_zero

theorem IsDriftPerturbHierarchy.continuous {ε ω q₀ δ z₀_init : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z) (n : ℕ) : Continuous (z n) :=
  (hz.contDiff n).continuous

/-- Canonical solution sequence $z_n(t)$ of the drift perturbation ODE hierarchy. -/
noncomputable def driftPerturbSeq (ε ω q₀ δ z₀_init : ℝ) : ℕ → ℝ → ℝ
  | 0 => linearDitherSolution ε ω z₀_init (fun t ↦ Real.sin (ω * t))
  | n + 1 =>
    linearDitherSolution ε ω 0 (fun t ↦ -driftSignal q₀ δ t * ∑ j ∈ (Finset.range (n + 1)).attach,
        have : j.1 < n + 1 := Finset.mem_range.mp j.2
        have : n - j.1 < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n j.1)
        driftPerturbSeq ε ω q₀ δ z₀_init j.1 t * driftPerturbSeq ε ω q₀ δ z₀_init (n - j.1) t)

@[simp]
theorem driftPerturbSeq_zero (ε ω q₀ δ z₀_init : ℝ) :
    driftPerturbSeq ε ω q₀ δ z₀_init 0 =
      linearDitherSolution ε ω z₀_init (fun t ↦ Real.sin (ω * t)) := by rw [driftPerturbSeq]

@[simp]
theorem driftPerturbSeq_succ (ε ω q₀ δ z₀_init : ℝ) (n : ℕ) :
    driftPerturbSeq ε ω q₀ δ z₀_init (n + 1) =
      linearDitherSolution ε ω 0 (fun t ↦ -driftSignal q₀ δ t * ∑ j ∈ Finset.range (n + 1),
          driftPerturbSeq ε ω q₀ δ z₀_init j t * driftPerturbSeq ε ω q₀ δ z₀_init (n - j) t) := by
  rw [driftPerturbSeq]; congr 1; ext t; congr 1
  exact Finset.sum_attach (Finset.range (n + 1)) (fun j ↦
    driftPerturbSeq ε ω q₀ δ z₀_init j t * driftPerturbSeq ε ω q₀ δ z₀_init (n - j) t)

/-- Predicate stating that $f : \mathbb{R} \to \mathbb{R}$ admits a periodic-exponential drift mode
expansion of order $n$ with $T$-periodic $C^1$ coefficient functions $p_0, p_{jk}$. -/
def HasDriftModeExpansion (ε δ T : ℝ) (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p₀ : ℝ → ℝ, ∃ p : ℕ → ℕ → ℝ → ℝ,
    Function.Periodic p₀ T ∧ ContDiff ℝ 1 p₀ ∧
    (∀ j k : ℕ, Function.Periodic (p j k) T ∧ ContDiff ℝ 1 (p j k)) ∧
    ∀ t : ℝ, f t = Real.exp (ε * t) * p₀ t + ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range (j + 2),
        Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * p j k t

/-- Truncated mode coefficient $p_{jk}^{[N]}(t)$ obtained by rearranging the $N$-th partial sum. -/
noncomputable def driftTruncatedModeCoeff (p₀_0 p₁_0 : ℝ → ℝ) (p₀ : ℕ → ℝ → ℝ)
    (p : ℕ → ℕ → ℕ → ℝ → ℝ) (δ : ℝ) (N j k : ℕ) (t : ℝ) : ℝ :=
  if j = 0 then
    if k = 0 then p₀_0 t else if k = 1 then p₁_0 t + ∑ n ∈ Finset.Icc 1 N, δ ^ n * p₀ n t
    else 0
  else ∑ n ∈ Finset.Icc j N, δ ^ (n - j) * p n j k t

theorem driftTruncatedModeCoeff_def (p₀_0 p₁_0 : ℝ → ℝ) (p₀ : ℕ → ℝ → ℝ)
    (p : ℕ → ℕ → ℕ → ℝ → ℝ) (δ : ℝ) (N j k : ℕ) (t : ℝ) :
    driftTruncatedModeCoeff p₀_0 p₁_0 p₀ p δ N j k t = if j = 0 then
        if k = 0 then p₀_0 t else if k = 1 then p₁_0 t + ∑ n ∈ Finset.Icc 1 N, δ ^ n * p₀ n t
        else 0 else ∑ n ∈ Finset.Icc j N, δ ^ (n - j) * p n j k t := by rfl

/-- Infinite-series resummed mode coefficient $p_{jk}(t)$. -/
noncomputable def driftResummedModeCoeff (p₀_0 p₁_0 : ℝ → ℝ) (p₀ : ℕ → ℝ → ℝ)
    (p : ℕ → ℕ → ℕ → ℝ → ℝ) (δ : ℝ) (j k : ℕ) (t : ℝ) : ℝ :=
  if j = 0 then
    if k = 0 then p₀_0 t else if k = 1 then p₁_0 t + ∑' m : ℕ, δ ^ (m + 1) * p₀ (m + 1) t
    else 0
  else ∑' m : ℕ, δ ^ m * p (j + m) j k t

theorem driftResummedModeCoeff_def (p₀_0 p₁_0 : ℝ → ℝ) (p₀ : ℕ → ℝ → ℝ)
    (p : ℕ → ℕ → ℕ → ℝ → ℝ) (δ : ℝ) (j k : ℕ) (t : ℝ) :
    driftResummedModeCoeff p₀_0 p₁_0 p₀ p δ j k t = if j = 0 then
        if k = 0 then p₀_0 t else if k = 1 then p₁_0 t + ∑' m : ℕ, δ ^ (m + 1) * p₀ (m + 1) t
        else 0 else ∑' m : ℕ, δ ^ m * p (j + m) j k t := by rfl

/-- Zeroth-order three-point limit extraction formula $\hat{L}(A; h_0, h_1, h_2)$ for
drift-compensated samples $h_k = x(t + kT) - q(t + kT)$. -/
noncomputable def driftExtractL (A h₀ h₁ h₂ : ℝ) : ℝ :=
  (h₁ * h₀ - (1 + A) * h₂ * h₀ + A * h₂ * h₁) / (-h₂ + (1 + A) * h₁ - A * h₀)

theorem driftExtractL_def (A h₀ h₁ h₂ : ℝ) :
    driftExtractL A h₀ h₁ h₂ =
      (h₁ * h₀ - (1 + A) * h₂ * h₀ + A * h₂ * h₁) / (-h₂ + (1 + A) * h₁ - A * h₀) := by rfl

/-- Six-point annihilator coefficients $\mu_0, \dots, \mu_5$ for the first-order
$\mathcal{O}(\delta^2)$-truncated drift mode expansion with $A = e^{\epsilon T}$ and
$B = e^{-\delta T}$. -/
def driftFirstOrderMu (A B : ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => -A ^ 4 * B ^ 3
  | ⟨1, _⟩ => A * B ^ 2 * (A + A ^ 2 + A ^ 3) + (A + 1) * A ^ 3 * B ^ 3
  | ⟨2, _⟩ => -(A * B * (1 + A + A ^ 2) + (A + 1) * B ^ 2 * (A + A ^ 2 + A ^ 3) + A ^ 3 * B ^ 3)
  | ⟨3, _⟩ => A + B * (1 + A) * (1 + A + A ^ 2) + B ^ 2 * A * (1 + A + A ^ 2)
  | ⟨4, _⟩ => -(1 + A + B * (1 + A + A ^ 2))
  | ⟨5, _⟩ => 1

@[simp] theorem driftFirstOrderMu_zero (A B : ℝ) :
    driftFirstOrderMu A B 0 = -A ^ 4 * B ^ 3 := by rw [driftFirstOrderMu.eq_def]
@[simp] theorem driftFirstOrderMu_one (A B : ℝ) :
    driftFirstOrderMu A B 1 = A * B ^ 2 * (A + A ^ 2 + A ^ 3) + (A + 1) * A ^ 3 * B ^ 3 := by
  rw [driftFirstOrderMu.eq_def]
@[simp] theorem driftFirstOrderMu_two (A B : ℝ) :
    driftFirstOrderMu A B 2 =
      -(A * B * (1 + A + A ^ 2) + (A + 1) * B ^ 2 * (A + A ^ 2 + A ^ 3) + A ^ 3 * B ^ 3) := by
  rw [driftFirstOrderMu.eq_def]
@[simp] theorem driftFirstOrderMu_three (A B : ℝ) :
    driftFirstOrderMu A B 3 =
      A + B * (1 + A) * (1 + A + A ^ 2) + B ^ 2 * A * (1 + A + A ^ 2) := by
  rw [driftFirstOrderMu.eq_def]
@[simp] theorem driftFirstOrderMu_four (A B : ℝ) :
    driftFirstOrderMu A B 4 = -(1 + A + B * (1 + A + A ^ 2)) := by
  rw [driftFirstOrderMu.eq_def]
@[simp] theorem driftFirstOrderMu_five (A B : ℝ) :
    driftFirstOrderMu A B 5 = 1 := by rw [driftFirstOrderMu.eq_def]

/-- The convergence horizon $t_0 = \frac{1}{2\delta}$. -/
noncomputable def driftHorizon (δ : ℝ) : ℝ := 1 / (2 * δ)

theorem driftHorizon_def (δ : ℝ) : driftHorizon δ = 1 / (2 * δ) := by rfl

/-- The supremum norm $u_k = \sup_{0 \le s \le t_0} |z_k(s)|$ over $[0, \frac{1}{2\delta}]$. -/
noncomputable def driftSupNorm (δ : ℝ) (z : ℕ → ℝ → ℝ) (k : ℕ) : ℝ :=
  sSup ((fun s : ℝ ↦ |z k s|) '' Set.Icc 0 (driftHorizon δ))

theorem driftSupNorm_def (δ : ℝ) (z : ℕ → ℝ → ℝ) (k : ℕ) :
    driftSupNorm δ z k = sSup ((fun s : ℝ ↦ |z k s|) '' Set.Icc 0 (driftHorizon δ)) := by rfl

/-- Initial majorant bound $\alpha_0 = |z_{0,\mathrm{init}}| e^{\frac{\epsilon}{2\omega} +
\epsilon t_0} + 2 e^{\frac{\epsilon}{\omega}} t_0$ for $u_0$. -/
noncomputable def driftAlphaZero (ε ω δ z₀_init : ℝ) : ℝ :=
  |z₀_init| * Real.exp (ε / (2 * ω) + ε * driftHorizon δ) + 2 * Real.exp (ε / ω) * driftHorizon δ

theorem driftAlphaZero_def (ε ω δ z₀_init : ℝ) :
    driftAlphaZero ε ω δ z₀_init =
      |z₀_init| * Real.exp (ε / (2 * ω) + ε * driftHorizon δ) +
        2 * Real.exp (ε / ω) * driftHorizon δ := by rfl

/-- Majorant recursion constant $C = 4(e\delta)^{-1} e^{\frac{\epsilon}{\omega}} |q_0|$. -/
noncomputable def driftRecursionConst (ε ω q₀ δ : ℝ) : ℝ :=
  4 * (Real.exp 1 * δ)⁻¹ * Real.exp (ε / ω) * |q₀|

theorem driftRecursionConst_def (ε ω q₀ δ : ℝ) :
    driftRecursionConst ε ω q₀ δ = 4 * (Real.exp 1 * δ)⁻¹ * Real.exp (ε / ω) * |q₀| := by rfl

/-- Majorant sequence $\alpha_n$ defined recursively by $\alpha_0 = \mathrm{driftAlphaZero}$ and
$\alpha_{n+1} = C \sum_{j=0}^n \alpha_j \alpha_{n-j}$. -/
noncomputable def driftAlpha (ε ω q₀ δ z₀_init : ℝ) : ℕ → ℝ
  | 0 => driftAlphaZero ε ω δ z₀_init
  | n + 1 =>
    driftRecursionConst ε ω q₀ δ * ∑ j ∈ (Finset.range (n + 1)).attach,
        have : j.1 < n + 1 := Finset.mem_range.mp j.2
        have : n - j.1 < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n j.1)
        driftAlpha ε ω q₀ δ z₀_init j.1 * driftAlpha ε ω q₀ δ z₀_init (n - j.1)

@[simp]
theorem driftAlpha_zero (ε ω q₀ δ z₀_init : ℝ) :
    driftAlpha ε ω q₀ δ z₀_init 0 = driftAlphaZero ε ω δ z₀_init := by rw [driftAlpha]

@[simp]
theorem driftAlpha_succ (ε ω q₀ δ z₀_init : ℝ) (n : ℕ) :
    driftAlpha ε ω q₀ δ z₀_init (n + 1) = driftRecursionConst ε ω q₀ δ * ∑ j ∈ Finset.range (n + 1),
        driftAlpha ε ω q₀ δ z₀_init j * driftAlpha ε ω q₀ δ z₀_init (n - j) := by
  rw [driftAlpha]; congr 1
  exact Finset.sum_attach (Finset.range (n + 1)) (fun j ↦
    driftAlpha ε ω q₀ δ z₀_init j * driftAlpha ε ω q₀ δ z₀_init (n - j))

/-- Dimensionless sufficient convergence parameter
$\Gamma = 24 e^{\frac{2\epsilon}{\omega}} |q_0| \left(|z(0)| + \frac{1}{\delta}\right)$. -/
noncomputable def driftGamma (ε ω q₀ δ z₀_init : ℝ) : ℝ :=
  24 * Real.exp (2 * ε / ω) * |q₀| * (|z₀_init| + 1 / δ)

theorem driftGamma_def (ε ω q₀ δ z₀_init : ℝ) :
    driftGamma ε ω q₀ δ z₀_init = 24 * Real.exp (2 * ε / ω) * |q₀| * (|z₀_init| + 1 / δ) := by rfl

end Papers.arxiv_2203_11696
