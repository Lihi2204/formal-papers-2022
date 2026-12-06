module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Gowdridge, Nikolaos Dervilis, Keith
   Worden, "On the application of the generating series for nonlinear systems with polynomial
   stiffness", arXiv:2209.05169, https://arxiv.org/abs/2209.05169. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.RingTheory.WordSeries.Basic
public import PaperLib.RingTheory.WordSeries.Calculus
public import PaperLib.RingTheory.WordSeries.Shuffle
public import PaperLib.Analysis.IntegralEquation.VolterraSeries.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Shared Definitions for Gowdridge, Dervilis, and Worden (`arXiv:2209.05169v1`)

Core definitions on canonical `TauCeti.WordSeries`, `TauCeti.WordSeries.invOneSub`,
`TauCeti.WordSeries.shuffleMul`, and `MeasureTheory.stationaryVolterraTerm` carriers.
-/

public section

namespace Papers.arxiv_2209_05169

open scoped BigOperators
open scoped TauCeti.WordSeries

/-- Decidable equality on `FreeMonoid X` induced by `FreeMonoid.toListEquiv`. -/
scoped instance decidableEqFreeMonoid {X : Type*} [DecidableEq X] :
    DecidableEq (FreeMonoid X) := fun w₁ w₂ ↦
  if h : w₁.toList = w₂.toList then isTrue (FreeMonoid.toListEquiv.injective h)
  else isFalse (fun heq ↦ h (congrArg FreeMonoid.toList heq))

/-- Formal geometric-series resolvent $(1 - a x_0)^{-1}$ via `TauCeti.WordSeries.invOneSub`. -/
@[expose] noncomputable def resolvent {R X : Type*} [Ring R] (a : R) (x₀ : X) :
    TauCeti.WordSeries X R :=
  TauCeti.WordSeries.invOneSub (a • TauCeti.WordSeries.X x₀)

theorem resolvent_def {R X : Type*} [Ring R] (a : R) (x₀ : X) :
    resolvent a x₀ = TauCeti.WordSeries.invOneSub (a • TauCeti.WordSeries.X x₀) := rfl

/-- Simple-pole rational generating series block (Section 4 Eq. 32 & Section 4.1 Eq. 33). -/
@[expose] noncomputable def rationalBlock {R X : Type*} [Ring R] (x₀ : X) :
    R → List (X × R) → TauCeti.WordSeries X R
  | b₀, [] => resolvent b₀ x₀
  | b₀, (xᵢ, b) :: rest =>
      resolvent b₀ x₀ * TauCeti.WordSeries.X xᵢ * rationalBlock x₀ b rest

theorem rationalBlock_def_nil {R X : Type*} [Ring R] (x₀ : X) (b₀ : R) :
    rationalBlock x₀ b₀ [] = resolvent b₀ x₀ := rfl

theorem rationalBlock_def_cons {R X : Type*} [Ring R] (x₀ : X) (b₀ : R) (xᵢ : X) (b : R)
    (rest : List (X × R)) :
    rationalBlock x₀ b₀ ((xᵢ, b) :: rest) =
      resolvent b₀ x₀ * TauCeti.WordSeries.X xᵢ * rationalBlock x₀ b rest := rfl

/-- Iterated integral $\int_0^t d\xi_{j_v} \cdots d\xi_{j_0}$ from right to left (Eq. 4). -/
@[expose] noncomputable def listIteratedIntegral {X : Type*} (ξ : X → ℝ → ℝ) :
    List X → ℝ → ℝ
  | [], _ => 1
  | a :: rest, t => ∫ τ in (0 : ℝ)..t, deriv (ξ a) τ * listIteratedIntegral ξ rest τ

theorem listIteratedIntegral_def_nil {X : Type*} (ξ : X → ℝ → ℝ) (t : ℝ) :
    listIteratedIntegral ξ [] t = 1 := rfl

theorem listIteratedIntegral_def_cons {X : Type*} (ξ : X → ℝ → ℝ) (a : X) (rest : List X)
    (t : ℝ) :
    listIteratedIntegral ξ (a :: rest) t =
      ∫ τ in (0 : ℝ)..t, deriv (ξ a) τ * listIteratedIntegral ξ rest τ := rfl

/-- Word-indexed iterated integral $I_w(t) = \int_0^t d\xi_w$ for $w \in X^*$. -/
@[expose] noncomputable def wordIteratedIntegral {X : Type*} (ξ : X → ℝ → ℝ)
    (w : FreeMonoid X) (t : ℝ) : ℝ :=
  listIteratedIntegral ξ w.toList t

theorem wordIteratedIntegral_def {X : Type*} (ξ : X → ℝ → ℝ) (w : FreeMonoid X) (t : ℝ) :
    wordIteratedIntegral ξ w t = listIteratedIntegral ξ w.toList t := rfl

/-- Fliess analytic causal functional $F_g[\xi](t)$ (Section 2.2, Theorem 2.1). -/
@[expose] noncomputable def fliessFunctional {X : Type*} [Fintype X]
    (g : TauCeti.WordSeries X ℝ) (ξ : X → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, ∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
    TauCeti.WordSeries.coeff w g * wordIteratedIntegral ξ w t

theorem fliessFunctional_def {X : Type*} [Fintype X]
    (g : TauCeti.WordSeries X ℝ) (ξ : X → ℝ → ℝ) (t : ℝ) :
    fliessFunctional g ξ t =
      ∑' n : ℕ, ∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
        TauCeti.WordSeries.coeff w g * wordIteratedIntegral ξ w t := rfl

/-- $n$-fold repeated integral $\int_0^t d\tau_n \cdots \int_0^{\tau_2} f(\tau_1)\,d\tau_1$
(Section 4, Eq. 22). -/
@[expose] noncomputable def iteratedIntOp : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, t => f t
  | n + 1, f, t => ∫ τ in (0 : ℝ)..t, iteratedIntOp n f τ

theorem iteratedIntOp_def_zero (f : ℝ → ℝ) (t : ℝ) : iteratedIntOp 0 f t = f t := rfl

theorem iteratedIntOp_def_succ (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedIntOp (n + 1) f t = ∫ τ in (0 : ℝ)..t, iteratedIntOp n f τ := rfl

/-- Exponential-polynomial inverse Laplace-Borel kernel $f_a^\alpha(t)$ (Section 5, Eq. 47). -/
@[expose] noncomputable def laplaceBorelKernel (a : ℝ) (α : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range α,
    (Nat.choose (α - 1) j : ℝ) * (a ^ j * t ^ j / (j.factorial : ℝ))) * Real.exp (a * t)

theorem laplaceBorelKernel_def (a : ℝ) (α : ℕ) (t : ℝ) :
    laplaceBorelKernel a α t =
      (∑ j ∈ Finset.range α,
        (Nat.choose (α - 1) j : ℝ) * (a ^ j * t ^ j / (j.factorial : ℝ))) * Real.exp (a * t) :=
  rfl

/-- Forward Laplace-Borel generating series $g[x] = \sum_{k=0}^\infty x^{(k)}(0)\,x_0^k$
(Table 1). -/
@[expose] noncomputable def laplaceBorelSeries {X : Type*} (x₀ : X) [DecidableEq X] (x : ℝ → ℝ) :
    TauCeti.WordSeries X ℝ :=
  TauCeti.WordSeries.mk fun w ↦
    if w = (FreeMonoid.of x₀) ^ w.toList.length then iteratedDeriv w.toList.length x 0 else 0

theorem laplaceBorelSeries_def {X : Type*} (x₀ : X) [DecidableEq X] (x : ℝ → ℝ) :
    laplaceBorelSeries x₀ x =
      TauCeti.WordSeries.mk fun w ↦
        if w = (FreeMonoid.of x₀) ^ w.toList.length then iteratedDeriv w.toList.length x 0
        else 0 := rfl

/-- Full-line Duhamel convolution $\int_{-\infty}^{+\infty} h(\tau) x(t - \tau)\,d\tau$ (Eq. 9). -/
@[expose] noncomputable def duhamelIntegral (h x : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ : ℝ, h τ * x (t - τ)

theorem duhamelIntegral_def (h x : ℝ → ℝ) (t : ℝ) :
    duhamelIntegral h x t = ∫ τ : ℝ, h τ * x (t - τ) := rfl

/-- General $n$-th order full-line Volterra series term (Section 2.3, Eq. 11 `\label{eq:kern}`). -/
@[expose] noncomputable def volterraFullTerm (h : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) :
    ℕ → ℝ → ℝ
  | 0, _ => h 0 Fin.elim0
  | n + 1, t =>
      ∫ τ : ℝ, volterraFullTerm (fun k args ↦ h (k + 1) (Fin.cons τ args)) x n t * x (t - τ)

@[simp] theorem volterraFullTerm_zero (h : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    volterraFullTerm h x 0 t = h 0 Fin.elim0 := rfl

theorem volterraFullTerm_succ (h : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    volterraFullTerm h x (n + 1) t =
      ∫ τ : ℝ, volterraFullTerm (fun k args ↦ h (k + 1) (Fin.cons τ args)) x n t * x (t - τ) :=
  rfl

/-- $q$-fold causal iterated Volterra integral for blocks ending in $x_1$ (Section 5, Eq. 46). -/
@[expose] noncomputable def fliessVolterraProduct (x : ℝ → ℝ) : List (ℝ × ℕ) → ℝ → ℝ
  | [], _ => 1
  | (a, α) :: rest, t =>
      ∫ τ in (0 : ℝ)..t,
        laplaceBorelKernel a α (t - τ) * x τ * fliessVolterraProduct x rest τ

@[simp] theorem fliessVolterraProduct_nil (x : ℝ → ℝ) (t : ℝ) :
    fliessVolterraProduct x [] t = 1 := rfl

theorem fliessVolterraProduct_cons (x : ℝ → ℝ) (a : ℝ) (α : ℕ) (rest : List (ℝ × ℕ)) (t : ℝ) :
    fliessVolterraProduct x ((a, α) :: rest) t =
      ∫ τ in (0 : ℝ)..t,
        laplaceBorelKernel a α (t - τ) * x τ * fliessVolterraProduct x rest τ := rfl

/-- $q$-fold causal iterated Volterra integral with trailing kernel
$f_{a_{\text{tail}}}^{\alpha_{\text{tail}}}(\tau_1)$ (Eq. 30 & Eq. 46). -/
@[expose] noncomputable def fliessVolterraTail (x : ℝ → ℝ) (aTail : ℝ) (αTail : ℕ) :
    List (ℝ × ℕ) → ℝ → ℝ
  | [], t => laplaceBorelKernel aTail αTail t
  | (a, α) :: rest, t =>
      ∫ τ in (0 : ℝ)..t,
        laplaceBorelKernel a α (t - τ) * x τ * fliessVolterraTail x aTail αTail rest τ

@[simp] theorem fliessVolterraTail_nil (x : ℝ → ℝ) (aTail : ℝ) (αTail : ℕ) (t : ℝ) :
    fliessVolterraTail x aTail αTail [] t = laplaceBorelKernel aTail αTail t := rfl

theorem fliessVolterraTail_cons (x : ℝ → ℝ) (aTail : ℝ) (αTail : ℕ) (a : ℝ) (α : ℕ)
    (rest : List (ℝ × ℕ)) (t : ℝ) :
    fliessVolterraTail x aTail αTail ((a, α) :: rest) t =
      ∫ τ in (0 : ℝ)..t,
        laplaceBorelKernel a α (t - τ) * x τ * fliessVolterraTail x aTail αTail rest τ := rfl

/-- Undamped natural frequency $\omega_0 = \sqrt{k / m}$. -/
@[expose] noncomputable def duffingNatFreq (m k : ℝ) : ℝ := Real.sqrt (k / m)

theorem duffingNatFreq_def (m k : ℝ) : duffingNatFreq m k = Real.sqrt (k / m) := rfl

/-- Dimensionless damping parameter $a = c / (m \omega_0)$ (Eq. 12 `\label{eq:saduff}`). -/
@[expose] noncomputable def duffingScaledDamping (m c k : ℝ) : ℝ := c / (m * duffingNatFreq m k)

theorem duffingScaledDamping_def (m c k : ℝ) :
    duffingScaledDamping m c k = c / (m * duffingNatFreq m k) := rfl

/-- Dimensionless quadratic stiffness parameter $\varepsilon_1 = k_2 y_0 / k$. -/
@[expose] noncomputable def duffingScaledQuad (k k₂ y₀ : ℝ) : ℝ := k₂ * y₀ / k

theorem duffingScaledQuad_def (k k₂ y₀ : ℝ) : duffingScaledQuad k k₂ y₀ = k₂ * y₀ / k := rfl

/-- Dimensionless cubic stiffness parameter $\varepsilon_2 = k_3 y_0^2 / k$. -/
@[expose] noncomputable def duffingScaledCubic (k k₃ y₀ : ℝ) : ℝ := k₃ * y₀ ^ 2 / k

theorem duffingScaledCubic_def (k k₃ y₀ : ℝ) :
    duffingScaledCubic k k₃ y₀ = k₃ * y₀ ^ 2 / k := rfl

/-- Linear Frequency Response Function $H(\omega) = (1 + i \alpha \omega - \omega^2)^{-1}$. -/
@[expose] noncomputable def linearFRF (α ω : ℝ) : ℂ :=
  (((1 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((α * ω : ℝ) : ℂ))⁻¹

theorem linearFRF_def (α ω : ℝ) :
    linearFRF α ω = (((1 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((α * ω : ℝ) : ℂ))⁻¹ := rfl

/-- Two-fold frequency convolution $(Y_1 * Y_2)(\omega)$ (Eqs. 13 & 15). -/
@[expose] noncomputable def freqConv2 (Y₁ Y₂ : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ ω₁ : ℝ, Y₁ ω₁ * Y₂ (ω - ω₁)

theorem freqConv2_def (Y₁ Y₂ : ℝ → ℂ) (ω : ℝ) :
    freqConv2 Y₁ Y₂ ω = ∫ ω₁ : ℝ, Y₁ ω₁ * Y₂ (ω - ω₁) := rfl

/-- Three-fold frequency convolution $(Y_1 * Y_2 * Y_3)(\omega)$ (Eqs. 14 & 16). -/
@[expose] noncomputable def freqConv3 (Y₁ Y₂ Y₃ : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ ω₁ : ℝ, ∫ ω₂ : ℝ, Y₁ ω₁ * Y₂ ω₂ * Y₃ (ω - ω₁ - ω₂)

theorem freqConv3_def (Y₁ Y₂ Y₃ : ℝ → ℂ) (ω : ℝ) :
    freqConv3 Y₁ Y₂ Y₃ ω = ∫ ω₁ : ℝ, ∫ ω₂ : ℝ, Y₁ ω₁ * Y₂ ω₂ * Y₃ (ω - ω₁ - ω₂) := rfl

/-- Two-parameter consolidated perturbation expansion terms $Y_{ij}(\omega)$ (Eqs. 19–21). -/
@[expose] noncomputable def consolidatedTerm (α : ℝ) (ε₁ ε₂ : ℂ) (X : ℝ → ℂ)
    (i j : ℕ) (ω : ℝ) : ℂ :=
  if _h0 : i = 0 ∧ j = 0 then linearFRF α ω * X ω
  else
    (if _hi : 0 < i then
      -ε₁ * linearFRF α ω *
        ∑ i₁ ∈ (Finset.range i).attach, ∑ j₁ ∈ (Finset.range (j + 1)).attach,
          freqConv2 (consolidatedTerm α ε₁ ε₂ X i₁.1 j₁.1)
            (consolidatedTerm α ε₁ ε₂ X (i - 1 - i₁.1) (j - j₁.1)) ω
    else 0) +
    (if _hj : 0 < j then
      -ε₂ * linearFRF α ω *
        ∑ i₁ ∈ (Finset.range (i + 1)).attach, ∑ i₂ ∈ (Finset.range (i + 1 - i₁.1)).attach,
          ∑ j₁ ∈ (Finset.range j).attach, ∑ j₂ ∈ (Finset.range (j - j₁.1)).attach,
            freqConv3 (consolidatedTerm α ε₁ ε₂ X i₁.1 j₁.1)
              (consolidatedTerm α ε₁ ε₂ X i₂.1 j₂.1)
              (consolidatedTerm α ε₁ ε₂ X (i - i₁.1 - i₂.1) (j - 1 - j₁.1 - j₂.1)) ω
    else 0)
termination_by i + j
decreasing_by
  all_goals
    first
    | have := Finset.mem_range.mp i₁.2; have := Finset.mem_range.mp j₁.2; omega
    | have := Finset.mem_range.mp i₁.2; have := Finset.mem_range.mp i₂.2
      have := Finset.mem_range.mp j₁.2; have := Finset.mem_range.mp j₂.2; omega

theorem consolidatedTerm_def (α : ℝ) (ε₁ ε₂ : ℂ) (X : ℝ → ℂ) (i j : ℕ) (ω : ℝ) :
    consolidatedTerm α ε₁ ε₂ X i j ω =
      if _h0 : i = 0 ∧ j = 0 then linearFRF α ω * X ω
      else
        (if _hi : 0 < i then
          -ε₁ * linearFRF α ω *
            ∑ i₁ ∈ (Finset.range i).attach, ∑ j₁ ∈ (Finset.range (j + 1)).attach,
              freqConv2 (consolidatedTerm α ε₁ ε₂ X i₁.1 j₁.1)
                (consolidatedTerm α ε₁ ε₂ X (i - 1 - i₁.1) (j - j₁.1)) ω
        else 0) +
        (if _hj : 0 < j then
          -ε₂ * linearFRF α ω *
            ∑ i₁ ∈ (Finset.range (i + 1)).attach, ∑ i₂ ∈ (Finset.range (i + 1 - i₁.1)).attach,
              ∑ j₁ ∈ (Finset.range j).attach, ∑ j₂ ∈ (Finset.range (j - j₁.1)).attach,
                freqConv3 (consolidatedTerm α ε₁ ε₂ X i₁.1 j₁.1)
                  (consolidatedTerm α ε₁ ε₂ X i₂.1 j₂.1)
                  (consolidatedTerm α ε₁ ε₂ X (i - i₁.1 - i₂.1) (j - 1 - j₁.1 - j₂.1)) ω
        else 0) := by
  rw [consolidatedTerm.eq_def]

/-- Rooted Feynman tree diagrams for quadratic-cubic oscillators (Section 3.1 & `Figure_1.tex`). -/
inductive DuffingTree : Type
  | leaf : DuffingTree
  | quadNode : DuffingTree → DuffingTree → DuffingTree
  | cubicNode : DuffingTree → DuffingTree → DuffingTree → DuffingTree
  deriving DecidableEq, Repr

namespace DuffingTree
/-- Number of quadratic ($\varepsilon_1$, 3-branch) vertices in a `DuffingTree` (Rule 1). -/
@[expose] def quadVertices : DuffingTree → ℕ
  | leaf => 0
  | quadNode t₁ t₂ => quadVertices t₁ + quadVertices t₂ + 1
  | cubicNode t₁ t₂ t₃ => quadVertices t₁ + quadVertices t₂ + quadVertices t₃
@[simp] theorem quadVertices_leaf : quadVertices leaf = 0 := rfl
@[simp] theorem quadVertices_quadNode (t₁ t₂ : DuffingTree) :
    quadVertices (quadNode t₁ t₂) = quadVertices t₁ + quadVertices t₂ + 1 := rfl
@[simp] theorem quadVertices_cubicNode (t₁ t₂ t₃ : DuffingTree) :
    quadVertices (cubicNode t₁ t₂ t₃) = quadVertices t₁ + quadVertices t₂ + quadVertices t₃ := rfl

/-- Number of cubic ($\varepsilon_2$, 4-branch) vertices in a `DuffingTree` (Rule 1). -/
@[expose] def cubicVertices : DuffingTree → ℕ
  | leaf => 0
  | quadNode t₁ t₂ => cubicVertices t₁ + cubicVertices t₂
  | cubicNode t₁ t₂ t₃ => cubicVertices t₁ + cubicVertices t₂ + cubicVertices t₃ + 1
@[simp] theorem cubicVertices_leaf : cubicVertices leaf = 0 := rfl
@[simp] theorem cubicVertices_quadNode (t₁ t₂ : DuffingTree) :
    cubicVertices (quadNode t₁ t₂) = cubicVertices t₁ + cubicVertices t₂ := rfl
@[simp] theorem cubicVertices_cubicNode (t₁ t₂ t₃ : DuffingTree) :
    cubicVertices (cubicNode t₁ t₂ t₃) =
      cubicVertices t₁ + cubicVertices t₂ + cubicVertices t₃ + 1 := rfl

/-- Total number of interaction vertices ($i + j$) in a `DuffingTree` (Rule 2). -/
@[expose] def totalVertices (t : DuffingTree) : ℕ := quadVertices t + cubicVertices t
@[simp] theorem totalVertices_def (t : DuffingTree) :
    totalVertices t = quadVertices t + cubicVertices t := rfl

/-- Number of solid propagator lines ($H(\omega)$) in a `DuffingTree` (Rule 2). -/
@[expose] def solidLines : DuffingTree → ℕ
  | leaf => 0
  | quadNode t₁ t₂ => solidLines t₁ + solidLines t₂ + 1
  | cubicNode t₁ t₂ t₃ => solidLines t₁ + solidLines t₂ + solidLines t₃ + 1
@[simp] theorem solidLines_leaf : solidLines leaf = 0 := rfl
@[simp] theorem solidLines_quadNode (t₁ t₂ : DuffingTree) :
    solidLines (quadNode t₁ t₂) = solidLines t₁ + solidLines t₂ + 1 := rfl
@[simp] theorem solidLines_cubicNode (t₁ t₂ t₃ : DuffingTree) :
    solidLines (cubicNode t₁ t₂ t₃) = solidLines t₁ + solidLines t₂ + solidLines t₃ + 1 := rfl

/-- Number of dashed input leaves ($Y_0(\omega_k)$) in a `DuffingTree` (Rule 3). -/
@[expose] def dashedBranches : DuffingTree → ℕ
  | leaf => 1
  | quadNode t₁ t₂ => dashedBranches t₁ + dashedBranches t₂
  | cubicNode t₁ t₂ t₃ => dashedBranches t₁ + dashedBranches t₂ + dashedBranches t₃
@[simp] theorem dashedBranches_leaf : dashedBranches leaf = 1 := rfl
@[simp] theorem dashedBranches_quadNode (t₁ t₂ : DuffingTree) :
    dashedBranches (quadNode t₁ t₂) = dashedBranches t₁ + dashedBranches t₂ := rfl
@[simp] theorem dashedBranches_cubicNode (t₁ t₂ t₃ : DuffingTree) :
    dashedBranches (cubicNode t₁ t₂ t₃) =
      dashedBranches t₁ + dashedBranches t₂ + dashedBranches t₃ := rfl

/-- Total number of nodes (internal interaction vertices plus dashed leaves) in a `DuffingTree`. -/
@[expose] def allNodes : DuffingTree → ℕ
  | leaf => 1
  | quadNode t₁ t₂ => allNodes t₁ + allNodes t₂ + 1
  | cubicNode t₁ t₂ t₃ => allNodes t₁ + allNodes t₂ + allNodes t₃ + 1
@[simp] theorem allNodes_leaf : allNodes leaf = 1 := rfl
@[simp] theorem allNodes_quadNode (t₁ t₂ : DuffingTree) :
    allNodes (quadNode t₁ t₂) = allNodes t₁ + allNodes t₂ + 1 := rfl
@[simp] theorem allNodes_cubicNode (t₁ t₂ t₃ : DuffingTree) :
    allNodes (cubicNode t₁ t₂ t₃) = allNodes t₁ + allNodes t₂ + allNodes t₃ + 1 := rfl

/-- Root frequency propagated bottom-up from leaf frequencies `ωs` in a `DuffingTree` (Rule 5). -/
@[expose] def treeFreq {R : Type*} [AddCommMonoid R] : DuffingTree → List R → R
  | leaf, ωs => ωs.headD 0
  | quadNode t₁ t₂, ωs =>
      treeFreq t₁ (ωs.take (dashedBranches t₁)) + treeFreq t₂ (ωs.drop (dashedBranches t₁))
  | cubicNode t₁ t₂ t₃, ωs =>
      let n₁ := dashedBranches t₁; let n₂ := dashedBranches t₂
      treeFreq t₁ (ωs.take n₁) + treeFreq t₂ ((ωs.drop n₁).take n₂) +
        treeFreq t₃ (ωs.drop (n₁ + n₂))
@[simp] theorem treeFreq_leaf {R : Type*} [AddCommMonoid R] (ωs : List R) :
    treeFreq leaf ωs = ωs.headD 0 := rfl
@[simp] theorem treeFreq_quadNode {R : Type*} [AddCommMonoid R]
    (t₁ t₂ : DuffingTree) (ωs : List R) :
    treeFreq (quadNode t₁ t₂) ωs =
      treeFreq t₁ (ωs.take (dashedBranches t₁)) + treeFreq t₂ (ωs.drop (dashedBranches t₁)) := rfl
@[simp] theorem treeFreq_cubicNode {R : Type*} [AddCommMonoid R]
    (t₁ t₂ t₃ : DuffingTree) (ωs : List R) :
    treeFreq (cubicNode t₁ t₂ t₃) ωs =
      let n₁ := dashedBranches t₁; let n₂ := dashedBranches t₂
      treeFreq t₁ (ωs.take n₁) + treeFreq t₂ ((ωs.drop n₁).take n₂) +
        treeFreq t₃ (ωs.drop (n₁ + n₂)) := rfl
end DuffingTree

/-- Frequency-domain Feynman integral evaluation of a `DuffingTree` (Section 3.1). -/
@[expose] noncomputable def DuffingTree.eval (α : ℝ) (ε₁ ε₂ : ℂ) (X : ℝ → ℂ) :
    DuffingTree → ℝ → ℂ
  | .leaf, ω => linearFRF α ω * X ω
  | .quadNode t₁ t₂, ω =>
      -ε₁ * linearFRF α ω * freqConv2 (t₁.eval α ε₁ ε₂ X) (t₂.eval α ε₁ ε₂ X) ω
  | .cubicNode t₁ t₂ t₃, ω =>
      -ε₂ * linearFRF α ω *
        freqConv3 (t₁.eval α ε₁ ε₂ X) (t₂.eval α ε₁ ε₂ X) (t₃.eval α ε₁ ε₂ X) ω

@[simp] theorem DuffingTree.eval_leaf (α : ℝ) (ε₁ ε₂ : ℂ) (X : ℝ → ℂ) (ω : ℝ) :
    DuffingTree.eval α ε₁ ε₂ X .leaf ω = linearFRF α ω * X ω := rfl

@[simp] theorem DuffingTree.eval_quadNode (α : ℝ) (ε₁ ε₂ : ℂ) (X : ℝ → ℂ)
    (t₁ t₂ : DuffingTree) (ω : ℝ) :
    DuffingTree.eval α ε₁ ε₂ X (.quadNode t₁ t₂) ω =
      -ε₁ * linearFRF α ω * freqConv2 (t₁.eval α ε₁ ε₂ X) (t₂.eval α ε₁ ε₂ X) ω := rfl

@[simp] theorem DuffingTree.eval_cubicNode (α : ℝ) (ε₁ ε₂ : ℂ) (X : ℝ → ℂ)
    (t₁ t₂ t₃ : DuffingTree) (ω : ℝ) :
    DuffingTree.eval α ε₁ ε₂ X (.cubicNode t₁ t₂ t₃) ω =
      -ε₂ * linearFRF α ω *
        freqConv3 (t₁.eval α ε₁ ε₂ X) (t₂.eval α ε₁ ε₂ X) (t₃.eval α ε₁ ε₂ X) ω := rfl

/-- Factored linear differential operator polynomial $\prod_{i=0}^p (1 - a_i x_0)^{\alpha_i}$
(Eq. 25). -/
@[expose] noncomputable def factoredLinearDenom {R X : Type*} [Ring R] (x₀ : X)
    (roots : List (R × ℕ)) : TauCeti.WordSeries X R :=
  (roots.map fun p ↦ (1 - p.1 • TauCeti.WordSeries.X x₀) ^ p.2).prod

theorem factoredLinearDenom_def {R X : Type*} [Ring R] (x₀ : X) (roots : List (R × ℕ)) :
    factoredLinearDenom x₀ roots =
      (roots.map fun p ↦ (1 - p.1 • TauCeti.WordSeries.X x₀) ^ p.2).prod := rfl

/-- Two-sided inverse $\prod_{i=0}^p (1 - a_i x_0)^{-\alpha_i}$ (Eqs. 26–28). -/
@[expose] noncomputable def factoredLinearInv {R X : Type*} [Ring R] (x₀ : X)
    (roots : List (R × ℕ)) : TauCeti.WordSeries X R :=
  (roots.map fun p ↦ (resolvent p.1 x₀) ^ p.2).prod

theorem factoredLinearInv_def {R X : Type*} [Ring R] (x₀ : X) (roots : List (R × ℕ)) :
    factoredLinearInv x₀ roots = (roots.map fun p ↦ (resolvent p.1 x₀) ^ p.2).prod := rfl

/-- $j$-fold shuffle product of a tuple of generating series via `TauCeti.WordSeries.shuffleMul`. -/
@[expose] noncomputable def shuffleTuple {R X : Type*} [CommSemiring R] :
    ∀ {j : ℕ}, (Fin j → TauCeti.WordSeries X R) → TauCeti.WordSeries X R
  | 0, _ => 1
  | _ + 1, gs => gs 0 ⧢ shuffleTuple fun r ↦ gs r.succ

@[simp] theorem shuffleTuple_zero {R X : Type*} [CommSemiring R]
    (gs : Fin 0 → TauCeti.WordSeries X R) :
    shuffleTuple gs = 1 := rfl

@[simp] theorem shuffleTuple_succ {R X : Type*} [CommSemiring R] {j : ℕ}
    (gs : Fin (j + 1) → TauCeti.WordSeries X R) :
    shuffleTuple gs = gs 0 ⧢ shuffleTuple fun r ↦ gs r.succ := rfl

/-- Recursive generating series terms $g_0, g_1, g_2, \dots$ (Section 4, Eqs. 27–28). -/
@[expose] noncomputable def polyStiffnessGenTerm {R X : Type*} [CommRing R] (x₀ x₁ : X) (n m : ℕ)
    (roots : List (R × ℕ)) (ε : ℕ → R) (k : ℕ) : TauCeti.WordSeries X R :=
  if hk : k = 0 then
    factoredLinearInv x₀ roots *
      TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (n - 1) * FreeMonoid.of x₁) 1
  else
    let k' := k - 1
    let nonlin :=
      ∑ j ∈ Finset.Icc 2 m,
        ε j • ∑ ν ∈ ((Finset.univ : Finset (Fin j)).pi (fun _ : Fin j ↦ Finset.Iic k')).attach,
          if (∑ r : Fin j, ν.1 r (Finset.mem_univ r)) = k' then
            shuffleTuple fun r : Fin j ↦
              polyStiffnessGenTerm x₀ x₁ n m roots ε (ν.1 r (Finset.mem_univ r))
          else 0;
    -(factoredLinearInv x₀ roots * TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ n) 1 * nonlin)
termination_by k
decreasing_by
  have hle := Finset.mem_Iic.mp (Finset.mem_pi.mp ν.2 r (Finset.mem_univ r))
  omega

theorem polyStiffnessGenTerm_def {R X : Type*} [CommRing R] (x₀ x₁ : X) (n m : ℕ)
    (roots : List (R × ℕ)) (ε : ℕ → R) (k : ℕ) :
    polyStiffnessGenTerm x₀ x₁ n m roots ε k =
      if _hk : k = 0 then
        factoredLinearInv x₀ roots *
          TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (n - 1) * FreeMonoid.of x₁) 1
      else
        let k' := k - 1
        let nonlin :=
          ∑ j ∈ Finset.Icc 2 m,
            ε j • ∑ ν ∈ ((Finset.univ : Finset (Fin j)).pi
                (fun _ : Fin j ↦ Finset.Iic k')).attach,
              if (∑ r : Fin j, ν.1 r (Finset.mem_univ r)) = k' then
                shuffleTuple fun r : Fin j ↦
                  polyStiffnessGenTerm x₀ x₁ n m roots ε (ν.1 r (Finset.mem_univ r))
              else 0;
        -(factoredLinearInv x₀ roots * TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ n) 1 *
          nonlin) := by
  rw [polyStiffnessGenTerm.eq_def]

/-- Full infinite formal generating series $g = \sum_{k=0}^\infty g_k$ solving Eq. 24. -/
@[expose] noncomputable def polyStiffnessGenSeries {R X : Type*} [CommRing R] (x₀ x₁ : X) (n m : ℕ)
    (roots : List (R × ℕ)) (ε : ℕ → R) : TauCeti.WordSeries X R :=
  TauCeti.WordSeries.mk fun w ↦
    ∑ k ∈ Finset.range (w.toList.length + 1),
      TauCeti.WordSeries.coeff w (polyStiffnessGenTerm x₀ x₁ n m roots ε k)

theorem polyStiffnessGenSeries_def {R X : Type*} [CommRing R] (x₀ x₁ : X) (n m : ℕ)
    (roots : List (R × ℕ)) (ε : ℕ → R) :
    polyStiffnessGenSeries x₀ x₁ n m roots ε =
      TauCeti.WordSeries.mk fun w ↦
        ∑ k ∈ Finset.range (w.toList.length + 1),
          TauCeti.WordSeries.coeff w (polyStiffnessGenTerm x₀ x₁ n m roots ε k) := rfl

/-- Compact $(2 \times p)$ generating-series array notation (Section 4.2, Eq. 41). -/
@[expose] noncomputable def generatingArray {R X : Type*} [Ring R] (x₀ : X) :
    List (X × R) → TauCeti.WordSeries X R
  | [] => 1
  | (xᵢ, c) :: rest => resolvent (-c) x₀ * TauCeti.WordSeries.X xᵢ * generatingArray x₀ rest

theorem generatingArray_def_nil {R X : Type*} [Ring R] (x₀ : X) :
    generatingArray x₀ ([] : List (X × R)) = 1 := rfl

theorem generatingArray_def_cons {R X : Type*} [Ring R] (x₀ : X) (xᵢ : X) (c : R)
    (rest : List (X × R)) :
    generatingArray x₀ ((xᵢ, c) :: rest) =
      resolvent (-c) x₀ * TauCeti.WordSeries.X xᵢ * generatingArray x₀ rest := rfl

/-- Linear generating series $g_{\text{lin}}$ of the asymmetric Duffing oscillator (Eq. 40). -/
@[expose] noncomputable def duffingLinearGen {R X : Type*} [Ring R] (x₀ x₁ : X) (a₁ a₂ : R) :
    TauCeti.WordSeries X R :=
  generatingArray x₀ [(x₀, -a₁), (x₁, -a₂)]

theorem duffingLinearGen_def {R X : Type*} [Ring R] (x₀ x₁ : X) (a₁ a₂ : R) :
    duffingLinearGen x₀ x₁ a₁ a₂ = generatingArray x₀ [(x₀, -a₁), (x₁, -a₂)] := rfl

/-- Gaussian white noise ensemble-average recursion $\langle \cdot \rangle_{\sigma^2}$ (Eq. 52). -/
@[expose] noncomputable def whiteNoiseExpectation {R X : Type*} [CommRing R] [DecidableEq X]
    (x₀ x₁ : X) (halfSigmaSq : R) : R → List (X × R) → TauCeti.WordSeries X R
  | b₀, [] => resolvent b₀ x₀
  | b₀, (a₁, b₁) :: rest =>
      if a₁ = x₀ then
        resolvent b₀ x₀ * TauCeti.WordSeries.X x₀ *
          whiteNoiseExpectation x₀ x₁ halfSigmaSq b₁ rest
      else if a₁ = x₁ then
        match rest with
        | [] => 0
        | (a₂, b₂) :: rest₂ =>
            if a₂ = x₁ then
              halfSigmaSq • (resolvent b₀ x₀ * TauCeti.WordSeries.X x₀ *
                whiteNoiseExpectation x₀ x₁ halfSigmaSq b₂ rest₂)
            else 0
      else 0

@[simp] theorem whiteNoiseExpectation_nil {R X : Type*} [CommRing R] [DecidableEq X]
    (x₀ x₁ : X) (halfSigmaSq b₀ : R) :
    whiteNoiseExpectation x₀ x₁ halfSigmaSq b₀ [] = resolvent b₀ x₀ := rfl

theorem whiteNoiseExpectation_cons {R X : Type*} [CommRing R] [DecidableEq X]
    (x₀ x₁ : X) (halfSigmaSq b₀ : R) (a₁ : X) (b₁ : R) (rest : List (X × R)) :
    whiteNoiseExpectation x₀ x₁ halfSigmaSq b₀ ((a₁, b₁) :: rest) =
      if a₁ = x₀ then
        resolvent b₀ x₀ * TauCeti.WordSeries.X x₀ *
          whiteNoiseExpectation x₀ x₁ halfSigmaSq b₁ rest
      else if a₁ = x₁ then
        match rest with
        | [] => 0
        | (a₂, b₂) :: rest₂ =>
            if a₂ = x₁ then
              halfSigmaSq • (resolvent b₀ x₀ * TauCeti.WordSeries.X x₀ *
                whiteNoiseExpectation x₀ x₁ halfSigmaSq b₂ rest₂)
            else 0
      else 0 := by rw [whiteNoiseExpectation.eq_def]

/-- Count of excitation letters $x_1$ in a rational block's letter-pole list. -/
@[expose] def countExcitationLetters {R X : Type*} [DecidableEq X] (x₁ : X) :
    List (X × R) → ℕ
  | [] => 0
  | (a, _) :: rest => (if a = x₁ then 1 else 0) + countExcitationLetters x₁ rest

@[simp] theorem countExcitationLetters_nil {R X : Type*} [DecidableEq X] (x₁ : X) :
    countExcitationLetters (R := R) x₁ [] = 0 := rfl

@[simp] theorem countExcitationLetters_cons {R X : Type*} [DecidableEq X] (x₁ a : X) (b : R)
    (rest : List (X × R)) :
    countExcitationLetters x₁ ((a, b) :: rest) =
      (if a = x₁ then 1 else 0) + countExcitationLetters x₁ rest := rfl

/-- Causal first-order Volterra convolution $\int_0^t h(\tau) x(t - \tau)\,d\tau$. -/
@[expose] noncomputable def volterraConvLinear (h x : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, h τ * x (t - τ)

theorem volterraConvLinear_apply (h x : ℝ → ℝ) (t : ℝ) :
    volterraConvLinear h x t = ∫ τ in (0 : ℝ)..t, h τ * x (t - τ) := rfl

/-- Causal second-order bilinear Volterra convolution
$\int_0^t \int_0^t K(s_1, s_2) x(t - s_1) x(t - s_2)\,ds_2\,ds_1$. -/
@[expose] noncomputable def volterraConvBilinear (K : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..t, K s₁ s₂ * x (t - s₁) * x (t - s₂)

theorem volterraConvBilinear_apply (K : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    volterraConvBilinear K x t =
      ∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..t, K s₁ s₂ * x (t - s₁) * x (t - s₂) := rfl

/-- Causal $n$-th order stationary Volterra term on $[0, t]$. -/
@[expose] noncomputable def stationaryVolterraTerm :
    ∀ n : ℕ, ((Fin n → ℝ) → ℝ) → (ℝ → ℝ) → ℝ → ℝ
  | 0, k, _, _ => k Fin.elim0
  | n + 1, k, x, t =>
      ∫ τ in (0 : ℝ)..t, stationaryVolterraTerm n (fun args ↦ k (Fin.cons τ args)) x t * x (t - τ)

@[simp] theorem stationaryVolterraTerm_zero (k : (Fin 0 → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    stationaryVolterraTerm 0 k x t = k Fin.elim0 := rfl

theorem stationaryVolterraTerm_succ (n : ℕ) (k : (Fin (n + 1) → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    stationaryVolterraTerm (n + 1) k x t =
      ∫ τ in (0 : ℝ)..t,
        stationaryVolterraTerm n (fun args ↦ k (Fin.cons τ args)) x t * x (t - τ) := rfl

/-- Causal stationary Volterra series $\sum_{n=0}^\infty y_{n+1}(t)$ on $[0, t]$. -/
@[expose] noncomputable def stationaryVolterraSeries (h : ∀ n : ℕ, (Fin n → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, stationaryVolterraTerm (n + 1) (h (n + 1)) x t

theorem stationaryVolterraSeries_def (h : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    stationaryVolterraSeries h x t =
      ∑' n : ℕ, stationaryVolterraTerm (n + 1) (h (n + 1)) x t := rfl

end Papers.arxiv_2209_05169
