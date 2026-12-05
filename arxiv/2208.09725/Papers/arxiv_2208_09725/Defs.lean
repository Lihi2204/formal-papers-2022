module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "On Robustness in
   Nonconvex Optimization with Application to Defense Planning", arXiv:2208.09725,
   https://arxiv.org/abs/2208.09725. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Definitions for Parametric Nonconvex Sensitivity Analysis

Core spaces, norms, uncertainty sets, nominal and robust objective functions, min-value functions,
active index sets, local Lipschitz moduli, and sensitivity bounds for Johannes O. Royset,
*On Robustness in Nonconvex Optimization with Application to Defense Planning* (`arXiv:2208.09725`).

## Main declarations

- `Papers.arxiv_2208_09725.BlockSpace`, `Papers.arxiv_2208_09725.ParamSpace`,
  `Papers.arxiv_2208_09725.PerturbSpace`, `Papers.arxiv_2208_09725.DecisionSpace`.
- `Papers.arxiv_2208_09725.IsNormOn`, `Papers.arxiv_2208_09725.blockUnitBall`,
  `Papers.arxiv_2208_09725.uncertaintySet`.
- `Papers.arxiv_2208_09725.blockMaxObj`, `Papers.arxiv_2208_09725.nominalObj`,
  `Papers.arxiv_2208_09725.nominalVal`, `Papers.arxiv_2208_09725.minimizerSet`,
  `Papers.arxiv_2208_09725.activeIndices`.
- `Papers.arxiv_2208_09725.robustInnerObj`, `Papers.arxiv_2208_09725.minValueFun`,
  `Papers.arxiv_2208_09725.radiusMinValueFun`, `Papers.arxiv_2208_09725.localLipschitzModulus`,
  `Papers.arxiv_2208_09725.partialGrad1`, `Papers.arxiv_2208_09725.sensitivityRadiusBound`,
  `Papers.arxiv_2208_09725.radiusSensitivityBound`.

## Source correspondence

Anchored to `Royset_elastic_rev_arxiv.tex` (`arXiv:2208.09725`,
Section 2):

- Nominal problem `\eqref{eqn:modelclass}`: `nominalObj`, `nominalVal`, `minimizerSet`.
- Uncertainty set $U(u, \delta)$: `IsNormOn`, `blockUnitBall`, `uncertaintySet`.
- Robust problem `\eqref{eqn:modelclassRobust}` and min-value functions $p(u, \delta)$, $q(\delta)$:
  `robustInnerObj`, `minValueFun`, `radiusMinValueFun`.
- Local Lipschitz modulus $\mathrm{lip} f(\bar x)$, gradient $\nabla_1 f_{ik}$, active sets
  $I_k(x)$, and sensitivity bounds:
  `localLipschitzModulus`, `partialGrad1`, `activeIndices`, `sensitivityRadiusBound`,
  `radiusSensitivityBound`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2208_09725

/-! ### Euclidean Carriers and Block Norms -/

/-- The `k`-th parameter block space $\mathbb{R}^{m_k}$ equipped with the Euclidean norm. -/
abbrev BlockSpace {s : ℕ} (m : Fin s → ℕ) (k : Fin s) : Type :=
  EuclideanSpace ℝ (Fin (m k))

/-- The joint parameter space $\mathbb{R}^m \cong \prod_{k=1}^s \mathbb{R}^{m_k}$ equipped with
the Euclidean $L^2$ norm. -/
abbrev ParamSpace {s : ℕ} (m : Fin s → ℕ) : Type :=
  PiLp 2 (fun k : Fin s ↦ BlockSpace m k)

/-- The joint parameter-radius perturbation space $\mathbb{R}^{m+1} \cong \mathbb{R}^m \times
\mathbb{R}$ equipped with the Euclidean $L^2$ norm $\|(u, \delta)\|_2 = \sqrt{\|u\|_2^2 +
\delta^2}$. -/
abbrev PerturbSpace {s : ℕ} (m : Fin s → ℕ) : Type :=
  WithLp 2 (ParamSpace m × ℝ)

/-- The decision space $\mathbb{R}^n$ equipped with the Euclidean norm. -/
abbrev DecisionSpace (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n)

/-- Point-separating (positive-definite) property characterizing a genuine norm among seminorms. -/
def IsNormOn {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) : Prop :=
  ∀ x : E, p x = 0 → x = 0

/-- Definitional unfolding of `IsNormOn`. -/
theorem isNormOn_def {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) :
    IsNormOn p = ∀ x : E, p x = 0 → x = 0 := rfl

/-- Logical characterization of `IsNormOn`. -/
@[simp, grind =]
theorem isNormOn_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Seminorm ℝ E} :
    IsNormOn p ↔ ∀ x : E, p x = 0 → x = 0 := Iff.rfl

/-- The standard Euclidean norm `normSeminorm ℝ E` satisfies `IsNormOn`. -/
theorem isNormOn_normSeminorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsNormOn (normSeminorm ℝ E) := fun _ hx ↦ norm_eq_zero.1 hx

/-- Closed unit ball `{w | normK k w ≤ 1}` in `BlockSpace m k`. -/
def blockUnitBall {s : ℕ} {m : Fin s → ℕ}
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)) (k : Fin s) : Set (BlockSpace m k) :=
  {w | normK k w ≤ 1}

/-- Definitional unfolding of `blockUnitBall`. -/
theorem blockUnitBall_def {s : ℕ} {m : Fin s → ℕ}
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)) (k : Fin s) :
    blockUnitBall normK k = {w | normK k w ≤ 1} := rfl

/-- Membership characterization for `blockUnitBall`. -/
@[simp, grind =]
theorem mem_blockUnitBall_iff {s : ℕ} {m : Fin s → ℕ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)} {k : Fin s} {w : BlockSpace m k} :
    w ∈ blockUnitBall normK k ↔ normK k w ≤ 1 := Iff.rfl

/-- `0` always lies in `blockUnitBall normK k`. -/
theorem zero_mem_blockUnitBall {s : ℕ} {m : Fin s → ℕ}
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)) (k : Fin s) :
    (0 : BlockSpace m k) ∈ blockUnitBall normK k := by
  simp [blockUnitBall]

/-- `blockUnitBall normK k` is nonempty. -/
theorem nonempty_blockUnitBall {s : ℕ} {m : Fin s → ℕ}
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)) (k : Fin s) :
    (blockUnitBall normK k).Nonempty :=
  ⟨0, zero_mem_blockUnitBall normK k⟩

/-- `blockUnitBall normK k` is convex. -/
theorem convex_blockUnitBall {s : ℕ} {m : Fin s → ℕ}
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)) (k : Fin s) :
    Convex ℝ (blockUnitBall normK k) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_blockUnitBall_iff] at hw₁ hw₂ ⊢
  calc normK k (a • w₁ + b • w₂)
      ≤ normK k (a • w₁) + normK k (b • w₂) := map_add_le_add (normK k) _ _
    _ = |a| * normK k w₁ + |b| * normK k w₂ := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = a * normK k w₁ + b * normK k w₂ := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

/-- Perturbation uncertainty set $U(u, \delta) = \{v \mid \max_k \|v^k - u^k\|_{(k)} \leq
|\delta|\}$. -/
def uncertaintySet {s : ℕ} {m : Fin s → ℕ}
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (u : ParamSpace m) (δ : ℝ) : Set (ParamSpace m) :=
  {v | ∀ k : Fin s, normK k (v k - u k) ≤ |δ|}

/-- Definitional unfolding of `uncertaintySet`. -/
theorem uncertaintySet_def {s : ℕ} {m : Fin s → ℕ}
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (u : ParamSpace m) (δ : ℝ) :
    uncertaintySet normK u δ = {v | ∀ k : Fin s, normK k (v k - u k) ≤ |δ|} := rfl

/-- Membership characterization for `uncertaintySet`. -/
@[simp, grind =]
theorem mem_uncertaintySet_iff {s : ℕ} {m : Fin s → ℕ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    {u v : ParamSpace m} {δ : ℝ} :
    v ∈ uncertaintySet normK u δ ↔ ∀ k : Fin s, normK k (v k - u k) ≤ |δ| := Iff.rfl

/-- The center `u` always belongs to `uncertaintySet normK u δ`. -/
theorem self_mem_uncertaintySet {s : ℕ} {m : Fin s → ℕ}
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)) (u : ParamSpace m) (δ : ℝ) :
    u ∈ uncertaintySet normK u δ := by
  intro k
  simp [abs_nonneg]

/-! ### Nominal and Robust Objectives, Min-Value Functions, and Active Sets -/

/-- Blockwise inner maximum $\max_{i = 1, \dots, r_k} f_{ik}(u^k, x)$ for `0 < r k`. -/
noncomputable def blockMaxObj {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (k : Fin s) (uk : BlockSpace m k) (x : DecisionSpace n) : ℝ :=
  Finset.sup' Finset.univ (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (hr k)))
    (fun i ↦ f k i uk x)

/-- Definitional unfolding of `blockMaxObj`. -/
theorem blockMaxObj_def {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (k : Fin s) (uk : BlockSpace m k) (x : DecisionSpace n) :
    blockMaxObj hr f k uk x =
      Finset.sup' Finset.univ (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (hr k)))
        (fun i ↦ f k i uk x) := rfl

/-- Each item `f k i uk x` is bounded above by `blockMaxObj hr f k uk x`. -/
theorem le_blockMaxObj {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (k : Fin s) (i : Fin (r k)) (uk : BlockSpace m k) (x : DecisionSpace n) :
    f k i uk x ≤ blockMaxObj hr f k uk x :=
  Finset.le_sup' (fun j ↦ f k j uk x) (Finset.mem_univ i)

/-- `blockMaxObj hr f k uk x ≤ c` iff `f k i uk x ≤ c` for all `i : Fin (r k)`. -/
theorem blockMaxObj_le_iff {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {k : Fin s} {uk : BlockSpace m k} {x : DecisionSpace n} {c : ℝ} :
    blockMaxObj hr f k uk x ≤ c ↔ ∀ i : Fin (r k), f k i uk x ≤ c := by
  simp [blockMaxObj]

/-- Nominal objective function $f_0(x) + \sum_{k=1}^s \max_{i=1, \dots, r_k} f_{ik}(u^k, x)$. -/
noncomputable def nominalObj {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (u : ParamSpace m) (x : DecisionSpace n) : ℝ :=
  f₀ x + ∑ k : Fin s, blockMaxObj hr f k (u k) x

/-- Definitional unfolding of `nominalObj`. -/
theorem nominalObj_def {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (u : ParamSpace m) (x : DecisionSpace n) :
    nominalObj hr f₀ f u x = f₀ x + ∑ k : Fin s, blockMaxObj hr f k (u k) x := rfl

/-- Optimal value $\inf_{x \in X} \text{nominalObj}(\bar u, x)$ of the nominal problem. -/
noncomputable def nominalVal {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (X : Set (DecisionSpace n)) (uBar : ParamSpace m) : ℝ :=
  sInf (nominalObj hr f₀ f uBar '' X)

/-- Set $M$ of minimizers of the nominal problem on `X`. -/
def minimizerSet {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (X : Set (DecisionSpace n)) (uBar : ParamSpace m) : Set (DecisionSpace n) :=
  {x ∈ X | IsMinOn (nominalObj hr f₀ f uBar) X x}

/-- Membership characterization for `minimizerSet`. -/
@[simp, grind =]
theorem mem_minimizerSet_iff {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    {hr : ∀ k : Fin s, 0 < r k}
    {f₀ : DecisionSpace n → ℝ}
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {X : Set (DecisionSpace n)} {uBar : ParamSpace m} {x : DecisionSpace n} :
    x ∈ minimizerSet hr f₀ f X uBar ↔ x ∈ X ∧ IsMinOn (nominalObj hr f₀ f uBar) X x := Iff.rfl

/-- Active index set $I_k(x) = \{i \mid f_{ik}(\bar u^k, x) = \max_j f_{jk}(\bar u^k, x)\}$. -/
noncomputable def activeIndices {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (uBar : ParamSpace m) (x : DecisionSpace n) (k : Fin s) : Finset (Fin (r k)) := by
  classical
  exact Finset.univ.filter fun i ↦ ∀ j : Fin (r k), f k j (uBar k) x ≤ f k i (uBar k) x

/-- Membership characterization for `activeIndices`. -/
@[simp, grind =]
theorem mem_activeIndices_iff {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {uBar : ParamSpace m} {x : DecisionSpace n} {k : Fin s} {i : Fin (r k)} :
    i ∈ activeIndices f uBar x k ↔ ∀ j : Fin (r k), f k j (uBar k) x ≤ f k i (uBar k) x := by
  classical
  simp [activeIndices]

/-- `i ∈ activeIndices f uBar x k` iff `f k i (uBar k) x = blockMaxObj hr f k (uBar k) x`. -/
theorem mem_activeIndices_iff_eq_blockMaxObj {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {uBar : ParamSpace m} {x : DecisionSpace n} {k : Fin s} {i : Fin (r k)} :
    i ∈ activeIndices f uBar x k ↔ f k i (uBar k) x = blockMaxObj hr f k (uBar k) x := by
  rw [mem_activeIndices_iff]
  refine ⟨fun h ↦ le_antisymm (le_blockMaxObj hr f k i _ _) ((blockMaxObj_le_iff hr).2 h),
    fun heq j ↦ heq ▸ le_blockMaxObj hr f k j _ _⟩

/-- `activeIndices f uBar x k` is nonempty whenever `0 < r k`. -/
theorem nonempty_activeIndices {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (uBar : ParamSpace m) (x : DecisionSpace n) (k : Fin s) :
    (activeIndices f uBar x k).Nonempty := by
  have hne : (Finset.univ : Finset (Fin (r k))).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (hr k))
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ f k j (uBar k) x) hne
  exact ⟨i, (mem_activeIndices_iff).2 fun j ↦ hi j (Finset.mem_univ j)⟩

/-- Worst-case objective $\sup_{v \in U(u, \delta)} \text{nominalObj}(v, x)$ at decision `x`. -/
noncomputable def robustInnerObj {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (u : ParamSpace m) (δ : ℝ) (x : DecisionSpace n) : ℝ :=
  sSup ((fun v ↦ nominalObj hr f₀ f v x) '' uncertaintySet normK u δ)

/-- Min-value function $p(u, \delta) = \inf_{x \in X} \sup_{v \in U(u, \delta)}
\text{nominalObj}(v, x)$ on `PerturbSpace m`. -/
noncomputable def minValueFun {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (X : Set (DecisionSpace n))
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (z : PerturbSpace m) : ℝ :=
  sInf ((robustInnerObj hr f₀ f normK z.ofLp.1 z.ofLp.2) '' X)

/-- Definitional unfolding of `minValueFun`. -/
theorem minValueFun_def {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (X : Set (DecisionSpace n))
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (z : PerturbSpace m) :
    minValueFun hr f₀ f X normK z =
      sInf ((robustInnerObj hr f₀ f normK z.ofLp.1 z.ofLp.2) '' X) := rfl

/-- Radius-only min-value function $q(\delta) = p(\bar u, \delta)$ with center fixed at `uBar`. -/
noncomputable def radiusMinValueFun {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (X : Set (DecisionSpace n))
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (uBar : ParamSpace m) (δ : ℝ) : ℝ :=
  minValueFun hr f₀ f X normK (WithLp.toLp 2 (uBar, δ))

/-! ### Local Lipschitz Modulus, Partial Gradients, and Sensitivity Bounds -/

/-- Local Lipschitz modulus $\mathrm{lip} f(\bar x) = \limsup_{x, x' \to \bar x, x \neq x'}
\frac{|f(x) - f(x')|}{\|x - x'\|}$ at `xBar`. -/
noncomputable def localLipschitzModulus {E : Type*} [SeminormedAddCommGroup E]
    (f : E → ℝ) (xBar : E) : ℝ :=
  Filter.limsup (fun p : E × E ↦ |f p.1 - f p.2| / ‖p.1 - p.2‖)
    (𝓝 (xBar, xBar) ⊓ Filter.principal {p : E × E | p.1 ≠ p.2})

/-- Definitional unfolding of `localLipschitzModulus`. -/
theorem localLipschitzModulus_def {E : Type*} [SeminormedAddCommGroup E]
    (f : E → ℝ) (xBar : E) :
    localLipschitzModulus f xBar =
      Filter.limsup (fun p : E × E ↦ |f p.1 - f p.2| / ‖p.1 - p.2‖)
        (𝓝 (xBar, xBar) ⊓ Filter.principal {p : E × E | p.1 ≠ p.2}) := rfl

/-- Partial gradient $\nabla_1 f_{ik}(u^k, x)$ of $f_{ik}(\cdot, x)$ at $u^k$. -/
noncomputable def partialGrad1 {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (k : Fin s) (i : Fin (r k)) (uk : BlockSpace m k) (x : DecisionSpace n) : BlockSpace m k :=
  gradient (fun z : BlockSpace m k ↦ f k i z x) uk

/-- Definitional unfolding of `partialGrad1`. -/
theorem partialGrad1_def {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (k : Fin s) (i : Fin (r k)) (uk : BlockSpace m k) (x : DecisionSpace n) :
    partialGrad1 f k i uk x = gradient (fun z : BlockSpace m k ↦ f k i z x) uk := rfl

/-- Upper bound on $\mathrm{lip} p(\bar u, 0)$ in Theorem 2.1. -/
noncomputable def sensitivityRadiusBound {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (X : Set (DecisionSpace n))
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (uBar : ParamSpace m) : ℝ :=
  sSup ((fun xBar ↦ ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
    sSup ((fun w ↦ Real.sqrt (‖partialGrad1 f k i (uBar k) xBar‖ ^ 2 +
      (⟪partialGrad1 f k i (uBar k) xBar, w⟫_ℝ) ^ 2)) '' blockUnitBall normK k)) ''
    minimizerSet hr f₀ f X uBar)

/-- Definitional unfolding of `sensitivityRadiusBound`. -/
theorem sensitivityRadiusBound_def {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (X : Set (DecisionSpace n))
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (uBar : ParamSpace m) :
    sensitivityRadiusBound hr f₀ f X normK uBar =
      sSup ((fun xBar ↦ ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
        sSup ((fun w ↦ Real.sqrt (‖partialGrad1 f k i (uBar k) xBar‖ ^ 2 +
          (⟪partialGrad1 f k i (uBar k) xBar, w⟫_ℝ) ^ 2)) '' blockUnitBall normK k)) ''
        minimizerSet hr f₀ f X uBar) := rfl

/-- Upper bound on $\mathrm{lip} q(0)$ in Corollary 2.2. -/
noncomputable def radiusSensitivityBound {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (X : Set (DecisionSpace n))
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (uBar : ParamSpace m) : ℝ :=
  sSup ((fun xBar ↦ ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
    sSup ((fun w ↦ |⟪partialGrad1 f k i (uBar k) xBar, w⟫_ℝ|) '' blockUnitBall normK k)) ''
    minimizerSet hr f₀ f X uBar)

/-- Definitional unfolding of `radiusSensitivityBound`. -/
theorem radiusSensitivityBound_def {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (X : Set (DecisionSpace n))
    (normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k))
    (uBar : ParamSpace m) :
    radiusSensitivityBound hr f₀ f X normK uBar =
      sSup ((fun xBar ↦ ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
        sSup ((fun w ↦ |⟪partialGrad1 f k i (uBar k) xBar, w⟫_ℝ|) '' blockUnitBall normK k)) ''
        minimizerSet hr f₀ f X uBar) := rfl

end Papers.arxiv_2208_09725
