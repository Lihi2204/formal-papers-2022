module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chentong Li, Changsheng Zhou, Junmin Liu,
   Yao Rong, "Application of neural-network hybrid models in estimating the infection functions
   of nonlinear epidemic models", arXiv:2203.05018 (v1), https://arxiv.org/abs/2203.05018.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Hybrid Nonlinear Epidemic ODE System and Structural Conditions (C1)–(C6)

This module formalizes the general compartmental hybrid epidemic ordinary differential equation
system $x' = g(x, f)$ on $\mathbb{R}^{m_1} \times \mathbb{R}^{m_2}$ together with the six structural
hypotheses (C1)–(C6) introduced in Section 2 of Li, Zhou, Liu, and Rong (`arXiv:2203.05018v1`),
and establishes global well-posedness, Grönwall perturbation stability, and disease-free
equilibrium invariance on compact intervals $[0, T]$.

## Main declarations

- `HybridEpidemicSystem`: compartmental vector field $g = (g_S, g_I)$ on
  `EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂)` parameterized by a scalar incidence
  value $y \in \mathbb{R}$.
- `IsHybridSol`: solution predicate for $x'(t) = g(x(t), f(t))$ on $[0, T]$ starting at $x_0$.
- `LipschitzInState`, `LipschitzInControl`, `InfectedInjectiveInControl`,
  `UniquePositiveSusceptibleEq`, `DiseaseFreeInvariance`, `ForwardBifurcation`,
  `HybridEpidemicConditions`: formalizations of Conditions (C1)–(C6).
- `InfectedDecoupled`: structural condition that $g_I$ depends only on $(x_I, y)$.
- `existsUnique_hybridSol`, `hybridSol`, `hybridSol_isHybridSol`, `hybridSol_unique`: global
  existence, uniqueness, and canonical trajectory operator on $[0, T]$ under (C1)–(C2).
- `norm_hybridSol_sub_le`: Grönwall stability bound between trajectories driven by $f_1$ and $f_2$.
- `hybridSol_eq_dfe`: invariance of the disease-free equilibrium $x_{\mathrm{DFE}} = (S^*, 0)$.

## Source correspondence

From `main.tex` (`arXiv:2203.05018v1`, Section 2):

- Equation `\eqref{eq:1}`: `HybridEpidemicSystem`, `HybridEpidemicSystem.g`, `IsHybridSol`.
- Condition (C1) (lines 73–79): `LipschitzInState`.
- Condition (C2) (lines 75–79): `LipschitzInControl`.
- Condition (C3) (lines 77–80): `InfectedInjectiveInControl`.
- Condition (C4) (lines 83–87): `UniquePositiveSusceptibleEq`.
- Condition (C5) (lines 85–87): `DiseaseFreeInvariance`, `HybridEpidemicSystem.dfe`.
- Condition (C6) (lines 98–102): `ForwardBifurcation`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2203_05018

/-! ### State Space and Hybrid Epidemic Vector Field -/

section System

/-- State space $\mathbb{R}^{m_1} \times \mathbb{R}^{m_2}$ split into `m₁` susceptible compartments
and `m₂` infected compartments equipped with Euclidean norms on each block. -/
abbrev HybridState (m₁ m₂ : ℕ) : Type :=
  EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂)

/-- Susceptible component $x_S \in \mathbb{R}^{m_1}$ of a state $x = (x_S, x_I)$. -/
def susceptiblePart {m₁ m₂ : ℕ} (x : HybridState m₁ m₂) : EuclideanSpace ℝ (Fin m₁) := x.1

/-- Infected component $x_I \in \mathbb{R}^{m_2}$ of a state $x = (x_S, x_I)$. -/
def infectedPart {m₁ m₂ : ℕ} (x : HybridState m₁ m₂) : EuclideanSpace ℝ (Fin m₂) := x.2

@[simp]
lemma susceptiblePart_mk {m₁ m₂ : ℕ} (xS : EuclideanSpace ℝ (Fin m₁))
    (xI : EuclideanSpace ℝ (Fin m₂)) : susceptiblePart (xS, xI) = xS := rfl

@[simp]
lemma infectedPart_mk {m₁ m₂ : ℕ} (xS : EuclideanSpace ℝ (Fin m₁))
    (xI : EuclideanSpace ℝ (Fin m₂)) : infectedPart (xS, xI) = xI := rfl

/-- A hybrid nonlinear epidemic ODE vector field $g = (g_S, g_I)$ on
$\mathbb{R}^{m_1} \times \mathbb{R}^{m_2}$ parameterized by a scalar incidence value
$y \in \mathbb{R}$ (Equation `(1)` of `arXiv:2203.05018v1`). -/
@[ext]
structure HybridEpidemicSystem (m₁ m₂ : ℕ) where
  /-- Susceptible compartment dynamics $g_S(x, y)$. -/
  gS : HybridState m₁ m₂ → ℝ → EuclideanSpace ℝ (Fin m₁)
  /-- Infected compartment dynamics $g_I(x, y)$. -/
  gI : HybridState m₁ m₂ → ℝ → EuclideanSpace ℝ (Fin m₂)

namespace HybridEpidemicSystem

variable {m₁ m₂ : ℕ}

/-- Combined vector field $g(x, y) = (g_S(x, y), g_I(x, y))$. -/
def g (sys : HybridEpidemicSystem m₁ m₂) (x : HybridState m₁ m₂) (y : ℝ) : HybridState m₁ m₂ :=
  (sys.gS x y, sys.gI x y)

lemma g_def (sys : HybridEpidemicSystem m₁ m₂) (x : HybridState m₁ m₂) (y : ℝ) :
    sys.g x y = (sys.gS x y, sys.gI x y) := rfl

@[simp]
lemma fst_g (sys : HybridEpidemicSystem m₁ m₂) (x : HybridState m₁ m₂) (y : ℝ) :
    (sys.g x y).1 = sys.gS x y := rfl

@[simp]
lemma snd_g (sys : HybridEpidemicSystem m₁ m₂) (x : HybridState m₁ m₂) (y : ℝ) :
    (sys.g x y).2 = sys.gI x y := rfl

/-- Disease-free equilibrium $x_{\mathrm{DFE}} = (S^*, 0)$ associated with a susceptible
equilibrium $S^* \in \mathbb{R}^{m_1}$. -/
def dfe (SStar : EuclideanSpace ℝ (Fin m₁)) : HybridState m₁ m₂ := (SStar, 0)

lemma dfe_def (SStar : EuclideanSpace ℝ (Fin m₁)) :
    dfe (m₂ := m₂) SStar = (SStar, 0) := rfl

@[simp]
lemma fst_dfe (SStar : EuclideanSpace ℝ (Fin m₁)) :
    (dfe (m₂ := m₂) SStar).1 = SStar := rfl

@[simp]
lemma snd_dfe (SStar : EuclideanSpace ℝ (Fin m₁)) :
    (dfe (m₂ := m₂) SStar).2 = 0 := rfl

/-- A curve $x : \mathbb{R} \to \mathbb{R}^{m_1} \times \mathbb{R}^{m_2}$ is a solution to the
hybrid epidemic ODE $x'(t) = g(x(t), f(t))$ on $[0, T]$ with initial state $x_0$. -/
def IsHybridSol (sys : HybridEpidemicSystem m₁ m₂) (T : ℝ) (x₀ : HybridState m₁ m₂)
    (f : ℝ → ℝ) (x : ℝ → HybridState m₁ m₂) : Prop :=
  ContinuousOn x (Icc 0 T) ∧
  x 0 = x₀ ∧
  (∀ t ∈ Icc 0 T, HasDerivWithinAt x (sys.g (x t) (f t)) (Icc 0 T) t) ∧
  (∀ t ∈ Ioo 0 T, HasDerivAt x (sys.g (x t) (f t)) t)

lemma isHybridSol_def (sys : HybridEpidemicSystem m₁ m₂) (T : ℝ) (x₀ : HybridState m₁ m₂)
    (f : ℝ → ℝ) (x : ℝ → HybridState m₁ m₂) :
    sys.IsHybridSol T x₀ f x ↔
      ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt x (sys.g (x t) (f t)) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt x (sys.g (x t) (f t)) t) := Iff.rfl

end HybridEpidemicSystem

end System

/-! ### Structural Conditions (C1)–(C6) -/

section Conditions

variable {m₁ m₂ : ℕ}

/-- **Condition (C1)** (`arXiv:2203.05018v1`, Section 2): $g(x, y)$ is uniformly Lipschitz in the
state variable $x$ with constant $L_1 > 0$. -/
def LipschitzInState (sys : HybridEpidemicSystem m₁ m₂) (L₁ : ℝ) : Prop :=
  0 < L₁ ∧ ∀ y : ℝ, ∀ x₁ x₂ : HybridState m₁ m₂, ‖sys.g x₁ y - sys.g x₂ y‖ ≤ L₁ * ‖x₁ - x₂‖

/-- **Condition (C2)** (`arXiv:2203.05018v1`, Section 2): $g(x, y)$ is uniformly Lipschitz in the
incidence scalar $y$ with constant $L_2 > 0$. -/
def LipschitzInControl (sys : HybridEpidemicSystem m₁ m₂) (L₂ : ℝ) : Prop :=
  0 < L₂ ∧ ∀ x : HybridState m₁ m₂, ∀ y₁ y₂ : ℝ, ‖sys.g x y₁ - sys.g x y₂‖ ≤ L₂ * |y₁ - y₂|

/-- **Condition (C3)** (`arXiv:2203.05018v1`, Section 2): whenever $x_I \neq 0$, the map
$y \mapsto g_I(x, y)$ is injective ($y_1 \neq y_2 \implies \|g_I(x, y_1) - g_I(x, y_2)\| > 0$). -/
def InfectedInjectiveInControl (sys : HybridEpidemicSystem m₁ m₂) : Prop :=
  ∀ x : HybridState m₁ m₂, x.2 ≠ 0 → ∀ y₁ y₂ : ℝ, y₁ ≠ y₂ → 0 < ‖sys.gI x y₁ - sys.gI x y₂‖

/-- Equivalent characterization of Condition (C3) as injectivity of `y ↦ sys.gI x y` for `x.2 ≠ 0`.
-/
lemma infectedInjectiveInControl_iff_injective (sys : HybridEpidemicSystem m₁ m₂) :
    InfectedInjectiveInControl sys ↔
      ∀ x : HybridState m₁ m₂, x.2 ≠ 0 → Function.Injective (fun y ↦ sys.gI x y) := by
  constructor
  · intro h x hx y₁ y₂ heq
    dsimp only at heq
    by_contra hne
    have hpos := h x hx y₁ y₂ hne
    rw [heq, sub_self, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro h x hx y₁ y₂ hne
    rw [norm_pos_iff, sub_ne_zero]
    exact fun heq ↦ hne (h x hx heq)

/-- **Condition (C4)** (`arXiv:2203.05018v1`, Section 2): the disease-free susceptible subsystem
$x_S' = g_S((x_S, 0), y)$ has a unique strictly positive equilibrium $S^* \in \mathbb{R}^{m_1}$. -/
def UniquePositiveSusceptibleEq (sys : HybridEpidemicSystem m₁ m₂)
    (SStar : EuclideanSpace ℝ (Fin m₁)) : Prop :=
  (∀ i : Fin m₁, 0 < SStar i) ∧
  (∀ y : ℝ, sys.gS (SStar, 0) y = 0) ∧
  ∀ S : EuclideanSpace ℝ (Fin m₁), (∀ i : Fin m₁, 0 < S i) → (∀ y : ℝ, sys.gS (S, 0) y = 0) →
    S = SStar

/-- **Condition (C5)** (`arXiv:2203.05018v1`, Section 2): the disease-free subspace $x_I = 0$ is
invariant, i.e., $g_I((x_S, 0), y) = 0$ for all $x_S$ and $y$. -/
def DiseaseFreeInvariance (sys : HybridEpidemicSystem m₁ m₂) : Prop :=
  ∀ (xS : EuclideanSpace ℝ (Fin m₁)) (y : ℝ), sys.gI (xS, 0) y = 0

/-- Under Conditions (C4) and (C5), $x_{\mathrm{DFE}} = (S^*, 0)$ is an equilibrium of the full
hybrid system $g(x_{\mathrm{DFE}}, y) = 0$ for every $y \in \mathbb{R}$. -/
lemma g_dfe_eq_zero {sys : HybridEpidemicSystem m₁ m₂}
    {SStar : EuclideanSpace ℝ (Fin m₁)} (hC4 : UniquePositiveSusceptibleEq sys SStar)
    (hC5 : DiseaseFreeInvariance sys) (y : ℝ) :
    sys.g (HybridEpidemicSystem.dfe SStar) y = 0 := by
  ext <;> simp [HybridEpidemicSystem.g, HybridEpidemicSystem.dfe, hC4.2.1 y, hC5 SStar y]

/-- Decoupled infected dynamics (`arXiv:2203.05018v1`, Section 2, line 70): $g_I(x, y)$ depends
only on the infected component $x_I$ and scalar output $y$. -/
def InfectedDecoupled (sys : HybridEpidemicSystem m₁ m₂) : Prop :=
  ∀ (xS₁ xS₂ : EuclideanSpace ℝ (Fin m₁)) (xI : EuclideanSpace ℝ (Fin m₂)) (y : ℝ),
    sys.gI (xS₁, xI) y = sys.gI (xS₂, xI) y

/-- **Condition (C6)** (`arXiv:2203.05018v1`, Section 2): forward bifurcation threshold governed
by a basic reproduction number functional $R_0 : (\mathbb{R} \to \mathbb{R}) \to \mathbb{R}$
such that $x_{\mathrm{DFE}} = (S^*, 0)$ is stable when $R_0(f) < 1$ and unstable when $R_0(f) > 1$.
-/
structure ForwardBifurcation (sys : HybridEpidemicSystem m₁ m₂)
    (SStar : EuclideanSpace ℝ (Fin m₁)) where
  /-- Basic reproduction number functional $R_0^f(f)$. -/
  R₀ : (ℝ → ℝ) → ℝ
  /-- Positivity of $R_0(f)$ for positive incidence functions. -/
  R₀_pos : ∀ f : ℝ → ℝ, (∀ t, 0 < f t) → 0 < R₀ f
  /-- Stability of $x_{\mathrm{DFE}}$ on arbitrary horizons $T > 0$ when $R_0(f) < 1$. -/
  stable_of_lt_one : ∀ f : ℝ → ℝ, Continuous f → R₀ f < 1 →
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ : HybridState m₁ m₂, ‖x₀ - HybridEpidemicSystem.dfe SStar‖ < δ →
      ∀ T > 0, ∀ x : ℝ → HybridState m₁ m₂, sys.IsHybridSol T x₀ f x →
        ∀ t ∈ Icc 0 T, ‖x t - HybridEpidemicSystem.dfe SStar‖ < ε
  /-- Instability of $x_{\mathrm{DFE}}$ when $R_0(f) > 1$. -/
  unstable_of_gt_one : ∀ f : ℝ → ℝ, Continuous f → 1 < R₀ f →
    ∃ ε₀ > 0, ∀ δ > 0, ∃ x₀ : HybridState m₁ m₂, ‖x₀ - HybridEpidemicSystem.dfe SStar‖ < δ ∧
      ∃ T > 0, ∃ x : ℝ → HybridState m₁ m₂, sys.IsHybridSol T x₀ f x ∧
        ∃ t ∈ Icc 0 T, ε₀ ≤ ‖x t - HybridEpidemicSystem.dfe SStar‖

/-- Bundled Conditions (C1)–(C6) on a hybrid epidemic system `sys`. -/
structure HybridEpidemicConditions (sys : HybridEpidemicSystem m₁ m₂) where
  /-- State Lipschitz constant $L_1 > 0$ in (C1). -/
  L₁ : ℝ
  /-- Control Lipschitz constant $L_2 > 0$ in (C2). -/
  L₂ : ℝ
  /-- Condition (C1). -/
  hC1 : LipschitzInState sys L₁
  /-- Condition (C2). -/
  hC2 : LipschitzInControl sys L₂
  /-- Condition (C3). -/
  hC3 : InfectedInjectiveInControl sys
  /-- Unique positive susceptible equilibrium $S^*$ in (C4). -/
  SStar : EuclideanSpace ℝ (Fin m₁)
  /-- Condition (C4). -/
  hC4 : UniquePositiveSusceptibleEq sys SStar
  /-- Condition (C5). -/
  hC5 : DiseaseFreeInvariance sys
  /-- Condition (C6). -/
  hC6 : ForwardBifurcation sys SStar

/-- Combined Lipschitz constant $L = \max(L_1, L_2) > 0$ used in Section 3 proofs. -/
def HybridEpidemicConditions.L {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) : ℝ :=
  max cond.L₁ cond.L₂

lemma HybridEpidemicConditions.L_pos {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) : 0 < cond.L :=
  lt_max_of_lt_left cond.hC1.1

lemma HybridEpidemicConditions.le_L_left {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) : cond.L₁ ≤ cond.L :=
  le_max_left _ _

lemma HybridEpidemicConditions.le_L_right {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) : cond.L₂ ≤ cond.L :=
  le_max_right _ _

end Conditions

/-! ### Global Well-Posedness, Grönwall Perturbation Bounds, and DFE Invariance -/

section WellPosedness

variable {m₁ m₂ : ℕ}

/-- **Global existence and uniqueness on `[0, T]` under Conditions (C1)–(C2)**: for any continuous
incidence function `f : ℝ → ℝ` and initial state `x₀`, there exists a unique solution
`x : ℝ → HybridState m₁ m₂` to `x' = g(x, f(t))` on `[0, T]`. -/
theorem existsUnique_hybridSol {sys : HybridEpidemicSystem m₁ m₂} {L₁ L₂ : ℝ}
    (hC1 : LipschitzInState sys L₁) (hC2 : LipschitzInControl sys L₂)
    {T : ℝ} (hT : 0 ≤ T) (x₀ : HybridState m₁ m₂) {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ x : ℝ → HybridState m₁ m₂,
      sys.IsHybridSol T x₀ f x ∧
      ∀ y : ℝ → HybridState m₁ m₂, sys.IsHybridSol T x₀ f y → EqOn y x (Icc 0 T) := by
  let Lnn : NNReal := ⟨L₁, hC1.1.le⟩
  have hv_lip : ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzWith Lnn (fun x : HybridState m₁ m₂ ↦ sys.g x (f t)) :=
    fun t _ ↦ LipschitzWith.of_dist_le_mul fun (x₁ x₂ : HybridState m₁ m₂) ↦ by
      rw [dist_eq_norm]
      exact hC1.2 (f t) x₁ x₂
  have hv_cont : ∀ x : HybridState m₁ m₂, ContinuousOn (fun t ↦ sys.g x (f t)) (Icc (0 : ℝ) T) :=
    fun x ↦ by
      refine Continuous.continuousOn ?_
      rw [continuous_iff_continuousAt]
      intro t₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hcont_f⟩ :=
        Metric.continuousAt_iff.mp hf.continuousAt (ε / L₂) (div_pos hε hC2.1)
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      rw [dist_eq_norm]
      calc
        ‖sys.g x (f t) - sys.g x (f t₀)‖ ≤ L₂ * |f t - f t₀| := hC2.2 x (f t) (f t₀)
        _ = L₂ * dist (f t) (f t₀) := by rw [Real.dist_eq]
        _ < L₂ * (ε / L₂) := mul_lt_mul_of_pos_left (hcont_f ht) hC2.1
        _ = ε := mul_div_cancel₀ ε hC2.1.ne'
  obtain ⟨x, hx_cont, hx_zero, hx_dIcc, hx_dIoo, -, hx_uniq⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz hT hv_cont hv_lip x₀
  refine ⟨x, ⟨hx_cont, hx_zero, hx_dIcc, hx_dIoo⟩, fun y hy ↦ ?_⟩
  exact hx_uniq y hy.1 hy.2.1 hy.2.2.2

/-- Canonical solution operator `hybridSol sys cond hT x₀ f` returning the unique trajectory on
`[0, T]` when `f` is continuous (and `fun _ ↦ x₀` otherwise). -/
noncomputable def hybridSol {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : HybridState m₁ m₂) (f : ℝ → ℝ) : ℝ → HybridState m₁ m₂ := by
  classical
  exact if hf : Continuous f then
    (existsUnique_hybridSol cond.hC1 cond.hC2 hT x₀ hf).choose
  else
    fun _ ↦ x₀

/-- For every continuous incidence function `f`, `hybridSol` solves the hybrid epidemic ODE on
`[0, T]`. -/
theorem hybridSol_isHybridSol {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : HybridState m₁ m₂) {f : ℝ → ℝ} (hf : Continuous f) :
    sys.IsHybridSol T x₀ f (hybridSol cond hT x₀ f) := by
  dsimp only [hybridSol]
  split_ifs
  exact (existsUnique_hybridSol cond.hC1 cond.hC2 hT x₀ hf).choose_spec.1

/-- Uniqueness of `hybridSol`: any solution to the hybrid ODE on `[0, T]` agrees with `hybridSol`
on `[0, T]`. -/
theorem hybridSol_unique {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : HybridState m₁ m₂) {f : ℝ → ℝ} (hf : Continuous f)
    {y : ℝ → HybridState m₁ m₂} (hy : sys.IsHybridSol T x₀ f y) :
    EqOn y (hybridSol cond hT x₀ f) (Icc 0 T) := by
  dsimp only [hybridSol]
  split_ifs
  exact (existsUnique_hybridSol cond.hC1 cond.hC2 hT x₀ hf).choose_spec.2 y hy

/-- **Grönwall perturbation stability bound** (`arXiv:2203.05018v1`, Section 3): if `f₁, f₂` are
continuous with `|f₁ t - f₂ t| ≤ δ` on `[0, T]`, then
`‖hybridSol x₀ f₁ t - hybridSol x₀ f₂ t‖ ≤ gronwallBound 0 L₁ (L₂ * δ) t` for all `t ∈ [0, T]`. -/
theorem norm_hybridSol_sub_le {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : HybridState m₁ m₂) {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {δ : ℝ} (hδ : ∀ t ∈ Ioo 0 T, |f₁ t - f₂ t| ≤ δ) :
    ∀ t ∈ Icc 0 T,
      ‖hybridSol cond hT x₀ f₁ t - hybridSol cond hT x₀ f₂ t‖ ≤
        gronwallBound 0 cond.L₁ (cond.L₂ * δ) t := by
  have hs₁ := hybridSol_isHybridSol cond hT x₀ hf₁
  have hs₂ := hybridSol_isHybridSol cond hT x₀ hf₂
  intro t ht
  have hgr := ODE.norm_sol_sub_le_of_perturbed
    (v₁ := fun r z ↦ sys.g z (f₁ r)) (v₂ := fun r z ↦ sys.g z (f₂ r))
    (s := fun _ ↦ univ) (L := cond.L₁) (δ := cond.L₂ * δ)
    hs₁.1 hs₁.2.2.2 (fun _ _ ↦ mem_univ _) hs₂.1 hs₂.2.2.2 (fun _ _ ↦ mem_univ _)
    (fun r _ u _ w _ ↦ cond.hC1.2 (f₁ r) u w)
    (fun r hr ↦ (cond.hC2.2 (hybridSol cond hT x₀ f₂ r) (f₁ r) (f₂ r)).trans
      (mul_le_mul_of_nonneg_left (hδ r hr) cond.hC2.1.le))
    t ht
  simpa only [hs₁.2.1, hs₂.2.1, sub_self, norm_zero, sub_zero] using hgr

/-- **Disease-free equilibrium invariance**: starting from `x₀ = (S*, 0)`, the trajectory stays
constantly at `(S*, 0)` on `[0, T]` for every continuous incidence function `f`. -/
theorem hybridSol_eq_dfe {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf : Continuous f) :
    EqOn (hybridSol cond hT (HybridEpidemicSystem.dfe cond.SStar) f)
      (fun _ ↦ HybridEpidemicSystem.dfe cond.SStar) (Icc 0 T) := by
  refine (hybridSol_unique cond hT (HybridEpidemicSystem.dfe cond.SStar) hf ?_).symm
  refine ⟨continuousOn_const, rfl, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [g_dfe_eq_zero cond.hC4 cond.hC5 (f t)]
    exact hasDerivWithinAt_const t (Icc 0 T) _
  · rw [g_dfe_eq_zero cond.hC4 cond.hC5 (f t)]
    exact hasDerivAt_const t _

/-- The infected component of `hybridSol` vanishes identically on `[0, T]` when started at
`x₀ = (S*, 0)`. -/
@[simp]
theorem infected_hybridSol_dfe {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (hybridSol cond hT (HybridEpidemicSystem.dfe cond.SStar) f t).2 = 0 := by
  rw [hybridSol_eq_dfe cond hT hf ht, HybridEpidemicSystem.snd_dfe]

end WellPosedness

end Papers.arxiv_2203_05018
