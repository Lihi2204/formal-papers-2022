module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina,
   "Stabilizing multiple equilibria and cycles with noisy prediction-based control",
   arXiv:2208.08980 (v1), https://arxiv.org/abs/2208.08980, DOI:
   https://doi.org/10.3934/dcdsb.2021281. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Prediction-Based Control for One-Dimensional Maps: Core Definitions and Auxiliary Lemmas

This module formalizes the foundational objects and auxiliary properties of variable
prediction-based control (PBC) for continuous one-dimensional maps from Section 2.1 of Elena
Braverman and Alexandra Rodkina, *Stabilizing multiple equilibria and cycles with noisy
prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean
axioms.

Note on control-sequence indexing: equation `\eqref{eq:PBCvar}` in the source writes
$x_{n+1} = g(x_n) - \alpha_{n+1}(g(x_n) - x_n)$ with $n \in \mathbb{N}_0$ and $\alpha$ indexed
from $1$, whereas `IsPBCSolution` uses $0$-based indexing
$x_{n+1} = g(x_n) - \alpha_n (g(x_n) - x_n)$ so `α n` represents $\alpha_{n+1}$.

## Main declarations

* `Papers.«arxiv-2208.08980».pbcMap`, `Papers.«arxiv-2208.08980».IsPBCSolution`,
  `Papers.«arxiv-2208.08980».pbcTraj`: the controlled map $G(v, x) = (1 - v) g(x) + v x$,
  variable-control PBC solution predicate, and recursive trajectory.
* `Papers.«arxiv-2208.08980».upperIco`, `Papers.«arxiv-2208.08980».upperIoo`,
  `Papers.«arxiv-2208.08980».upperIoc`: unified real intervals $[a, b)$, $(a, b)$, and $(a, b]$
  with extended upper endpoint $b \in \mathbb{R} \cup \{\infty\}$ modeled via `WithTop ℝ`.
* `Papers.«arxiv-2208.08980».isFixedPt_of_tendsto_isPBCSolution`: limit points of PBC
  trajectories under controls bounded away from $1$ are fixed points of $g$.
* `Papers.«arxiv-2208.08980».IsFourEquilibriaMap`: structural assumption for continuous maps on
  $[K_0, K_4)$ with four ordered equilibria $K_0 < K_1 < K_2 < K_3 < K_4$, alternating
  displacement signs, and local two-sided Lipschitz bounds around $K_1$ and $K_3$.
* `Papers.«arxiv-2208.08980».tendsto_sink_of_forall_mem_Ioo`: local contraction and monotone/
  oscillating convergence to a Lipschitz sink equilibrium under variable PBC.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\eqref{eq:PBCvar}` (lines 131--134): `IsPBCSolution`, `pbcTraj`.
  * `\label{as:4eq1}` (lines 214--227): `IsFourEquilibriaMap`.
  * `\label{lem:conv}` (lines 231--234, 990--1001): `isFixedPt_of_tendsto_isPBCSolution`.
  * `\eqref{def:G}` (lines 238--240): `pbcMap`.
  * `\label{lem:Gv}` (lines 242--253, 1003--1010): `pbcMap_one`, `pbcMap_zero`,
    `continuous_pbcMap_Icc_prod`, `tendstoUniformlyOn_pbcMap_sub_self`,
    `tendstoUniformlyOn_pbcMap_sub_map`, `pbcMap_strict_mono_of_lt`,
    `pbcMap_strict_anti_of_gt`, `pbcMap_reparam_Ioo`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Controlled PBC Map and Deterministic Trajectories -/

/-- The prediction-based control (PBC) map $G(v, x) = (1 - v) g(x) + v x$. -/
noncomputable def pbcMap (g : ℝ → ℝ) (v x : ℝ) : ℝ := (1 - v) * g x + v * x

/-- Unapplied definitional unfolding of `pbcMap`. -/
lemma pbcMap_def (g : ℝ → ℝ) : pbcMap g = fun v x ↦ (1 - v) * g x + v * x := by rfl

@[simp, grind =]
lemma pbcMap_apply (g : ℝ → ℝ) (v x : ℝ) : pbcMap g v x = (1 - v) * g x + v * x := by rfl

/-- At control $v = 0$, the PBC map reduces to $g(x)$. -/
lemma pbcMap_zero (g : ℝ → ℝ) (x : ℝ) : pbcMap g 0 x = g x := by simp

/-- At control $v = 1$, the PBC map reduces to the identity $x$. -/
lemma pbcMap_one (g : ℝ → ℝ) (x : ℝ) : pbcMap g 1 x = x := by simp

/-- Any fixed point of $g$ is fixed by `pbcMap g v` for every control parameter $v$. -/
lemma pbcMap_of_isFixedPt {g : ℝ → ℝ} {x : ℝ} (hx : Function.IsFixedPt g x) (v : ℝ) :
    pbcMap g v x = x := by rw [pbcMap_apply, hx.eq]; ring

/-- Displacement of `pbcMap g v x` from $x$ equals $(1 - v)(g(x) - x)$. -/
lemma pbcMap_sub_self (g : ℝ → ℝ) (v x : ℝ) : pbcMap g v x - x = (1 - v) * (g x - x) := by
  rw [pbcMap_apply]; ring

/-- Signed displacement $x - G(v, x) = (1 - v)(x - g(x))$. -/
lemma self_sub_pbcMap (g : ℝ → ℝ) (v x : ℝ) : x - pbcMap g v x = (1 - v) * (x - g x) := by
  rw [pbcMap_apply]; ring

/-- Deviation of `pbcMap g v x` from $g(x)$ equals $v(x - g(x))$. -/
lemma pbcMap_sub_map (g : ℝ → ℝ) (v x : ℝ) : pbcMap g v x - g x = v * (x - g x) := by
  rw [pbcMap_apply]; ring

/-- Deviation of `pbcMap g v x` from a fixed point $c$ of $g$. -/
lemma pbcMap_sub_of_isFixedPt {g : ℝ → ℝ} {c : ℝ} (hc : Function.IsFixedPt g c) (v x : ℝ) :
    pbcMap g v x - c = (1 - v) * (g x - c) + v * (x - c) := by
  rw [pbcMap_apply, ← hc.eq]; ring

/-- Continuity of $x \mapsto G(v, x)$ for continuous $g$. -/
lemma continuous_pbcMap {g : ℝ → ℝ} (hg : Continuous g) (v : ℝ) : Continuous (pbcMap g v) := by
  have heq : pbcMap g v = fun x ↦ (1 - v) * g x + v * x := rfl
  rw [heq]
  exact (continuous_const.mul hg).add (continuous_const.mul continuous_id)

/-- Continuity on a subset $s$ of $x \mapsto G(v, x)$ when $g$ is continuous on $s$. -/
lemma continuousOn_pbcMap {g : ℝ → ℝ} {s : Set ℝ} (hg : ContinuousOn g s) (v : ℝ) :
    ContinuousOn (pbcMap g v) s := by
  have heq : pbcMap g v = fun x ↦ (1 - v) * g x + v * x := rfl
  rw [heq]
  exact (continuousOn_const.mul hg).add (continuousOn_const.mul continuousOn_id)

/-- Joint continuity of $(v, x) \mapsto G(v, x)$ on $\mathbb{R} \times \mathbb{R}$. -/
lemma continuous_uncurry_pbcMap {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun p : ℝ × ℝ ↦ pbcMap g p.1 p.2) := by
  simp only [pbcMap_apply]
  exact ((continuous_const.sub continuous_fst).mul (hg.comp continuous_snd)).add
    (continuous_fst.mul continuous_snd)

/-- Variable-control PBC recurrence $x_{n+1} = g(x_n) - \alpha_n (g(x_n) - x_n)$ for all $n$. -/
def IsPBCSolution (g : ℝ → ℝ) (α x : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, x (n + 1) = g (x n) - α n * (g (x n) - x n)

/-- Definitional unfolding of `IsPBCSolution`. -/
lemma isPBCSolution_def (g : ℝ → ℝ) (α x : ℕ → ℝ) :
    IsPBCSolution g α x = ∀ n : ℕ, x (n + 1) = g (x n) - α n * (g (x n) - x n) := by rfl

@[simp, grind =]
lemma isPBCSolution_iff {g : ℝ → ℝ} {α x : ℕ → ℝ} :
    IsPBCSolution g α x ↔ ∀ n : ℕ, x (n + 1) = g (x n) - α n * (g (x n) - x n) := by rfl

/-- Rewriting one PBC step via `pbcMap`. -/
lemma IsPBCSolution.step_eq_pbcMap {g : ℝ → ℝ} {α x : ℕ → ℝ} (hx : IsPBCSolution g α x) (n : ℕ) :
    x (n + 1) = pbcMap g (α n) (x n) := by rw [isPBCSolution_iff.mp hx n, pbcMap_apply]; ring

/-- Characterization of `IsPBCSolution` in terms of `pbcMap`. -/
lemma isPBCSolution_iff_pbcMap {g : ℝ → ℝ} {α x : ℕ → ℝ} :
    IsPBCSolution g α x ↔ ∀ n : ℕ, x (n + 1) = pbcMap g (α n) (x n) :=
  ⟨fun hx n ↦ hx.step_eq_pbcMap n,
    fun hx ↦ isPBCSolution_iff.mpr fun n ↦ by rw [hx n, pbcMap_apply]; ring⟩

/-- Time-shift invariance of `IsPBCSolution`. -/
lemma IsPBCSolution.shift {g : ℝ → ℝ} {α x : ℕ → ℝ} (hx : IsPBCSolution g α x) (k : ℕ) :
    IsPBCSolution g (fun n ↦ α (n + k)) (fun n ↦ x (n + k)) :=
  isPBCSolution_iff.mpr fun n ↦ by
    simpa only [Nat.add_right_comm n 1 k] using isPBCSolution_iff.mp hx (n + k)

/-- Canonical recursive PBC trajectory starting at $x_0$ under control sequence $\alpha$. -/
noncomputable def pbcTraj (g : ℝ → ℝ) (α : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => pbcMap g (α n) (pbcTraj g α x₀ n)

@[simp, grind =]
lemma pbcTraj_zero (g : ℝ → ℝ) (α : ℕ → ℝ) (x₀ : ℝ) :
    pbcTraj g α x₀ 0 = x₀ := by rfl

@[simp, grind =]
lemma pbcTraj_succ (g : ℝ → ℝ) (α : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    pbcTraj g α x₀ (n + 1) = pbcMap g (α n) (pbcTraj g α x₀ n) := by rfl

/-- `pbcTraj g α x₀` satisfies `IsPBCSolution g α`. -/
lemma isPBCSolution_pbcTraj (g : ℝ → ℝ) (α : ℕ → ℝ) (x₀ : ℝ) :
    IsPBCSolution g α (pbcTraj g α x₀) :=
  isPBCSolution_iff_pbcMap.mpr fun _ ↦ pbcTraj_succ g α x₀ _

/-- Every solution of `IsPBCSolution g α` agrees with `pbcTraj g α` started from `x 0`. -/
lemma IsPBCSolution.eq_pbcTraj {g : ℝ → ℝ} {α x : ℕ → ℝ} (hx : IsPBCSolution g α x) :
    x = pbcTraj g α (x 0) := by
  ext n
  induction n with
  | zero => simp
  | succ n ih => rw [pbcTraj_succ, ← ih, hx.step_eq_pbcMap n]

/-- A constant sequence at a fixed point of $g$ is a PBC solution for any control sequence. -/
lemma isPBCSolution_const_of_isFixedPt {g : ℝ → ℝ} {c : ℝ} (hc : Function.IsFixedPt g c)
    (α : ℕ → ℝ) : IsPBCSolution g α (fun _ ↦ c) :=
  isPBCSolution_iff_pbcMap.mpr fun n ↦ (pbcMap_of_isFixedPt hc (α n)).symm

/-! ### 2. Unified Intervals with `WithTop ℝ` Upper Endpoints -/

/-- Half-open interval $[a, b) \subseteq \mathbb{R}$ with extended upper endpoint $b \le \infty$. -/
def upperIco (a : ℝ) (b : WithTop ℝ) : Set ℝ := { x : ℝ | a ≤ x ∧ (x : WithTop ℝ) < b }

/-- Open interval $(a, b) \subseteq \mathbb{R}$ with extended upper endpoint $b \le \infty$. -/
def upperIoo (a : ℝ) (b : WithTop ℝ) : Set ℝ := { x : ℝ | a < x ∧ (x : WithTop ℝ) < b }

/-- Half-open interval $(a, b] \subseteq \mathbb{R}$ with extended upper endpoint $b \le \infty$. -/
def upperIoc (a : ℝ) (b : WithTop ℝ) : Set ℝ := { x : ℝ | a < x ∧ (x : WithTop ℝ) ≤ b }

/-- Definitional unfolding of `upperIco`. -/
lemma upperIco_def (a : ℝ) (b : WithTop ℝ) :
    upperIco a b = { x : ℝ | a ≤ x ∧ (x : WithTop ℝ) < b } := by rfl

/-- Definitional unfolding of `upperIoo`. -/
lemma upperIoo_def (a : ℝ) (b : WithTop ℝ) :
    upperIoo a b = { x : ℝ | a < x ∧ (x : WithTop ℝ) < b } := by rfl

/-- Definitional unfolding of `upperIoc`. -/
lemma upperIoc_def (a : ℝ) (b : WithTop ℝ) :
    upperIoc a b = { x : ℝ | a < x ∧ (x : WithTop ℝ) ≤ b } := by rfl

@[simp, grind =]
lemma mem_upperIco {a x : ℝ} {b : WithTop ℝ} :
    x ∈ upperIco a b ↔ a ≤ x ∧ (x : WithTop ℝ) < b := by rfl

@[simp, grind =]
lemma mem_upperIoo {a x : ℝ} {b : WithTop ℝ} :
    x ∈ upperIoo a b ↔ a < x ∧ (x : WithTop ℝ) < b := by rfl

@[simp, grind =]
lemma mem_upperIoc {a x : ℝ} {b : WithTop ℝ} :
    x ∈ upperIoc a b ↔ a < x ∧ (x : WithTop ℝ) ≤ b := by rfl

@[simp, grind =]
lemma upperIco_top (a : ℝ) : upperIco a ⊤ = Set.Ici a := by ext x; simp [WithTop.coe_lt_top]

@[simp, grind =]
lemma upperIco_coe (a b : ℝ) : upperIco a (b : WithTop ℝ) = Set.Ico a b := by ext x; simp

@[simp, grind =]
lemma upperIoo_top (a : ℝ) : upperIoo a ⊤ = Set.Ioi a := by ext x; simp [WithTop.coe_lt_top]

@[simp, grind =]
lemma upperIoo_coe (a b : ℝ) : upperIoo a (b : WithTop ℝ) = Set.Ioo a b := by ext x; simp

@[simp, grind =]
lemma upperIoc_top (a : ℝ) : upperIoc a ⊤ = Set.Ioi a := by ext x; simp

@[simp, grind =]
lemma upperIoc_coe (a b : ℝ) : upperIoc a (b : WithTop ℝ) = Set.Ioc a b := by ext x; simp

/-- Inclusion `upperIoo a b ⊆ upperIco a b`. -/
lemma upperIoo_subset_upperIco (a : ℝ) (b : WithTop ℝ) : upperIoo a b ⊆ upperIco a b :=
  fun _ hx ↦ by
    rw [mem_upperIoo] at hx
    exact mem_upperIco.mpr ⟨hx.1.le, hx.2⟩

/-- Inclusion `upperIoo a b ⊆ upperIoc a b`. -/
lemma upperIoo_subset_upperIoc (a : ℝ) (b : WithTop ℝ) : upperIoo a b ⊆ upperIoc a b :=
  fun _ hx ↦ by
    rw [mem_upperIoo] at hx
    exact mem_upperIoc.mpr ⟨hx.1, hx.2.le⟩

/-- Nonemptiness of `upperIoo a b` whenever `(a : WithTop ℝ) < b`. -/
lemma upperIoo_nonempty {a : ℝ} {b : WithTop ℝ} (hab : (a : WithTop ℝ) < b) :
    (upperIoo a b).Nonempty := by
  cases b with
  | top => rw [upperIoo_top]; exact ⟨a + 1, by simp⟩
  | coe b' => rw [upperIoo_coe]; exact Set.nonempty_Ioo.mpr (WithTop.coe_lt_coe.mp hab)

/-! ### 3. Convergence to Fixed Points and Four-Equilibria Structure -/

/-- If $g : \mathbb{R} \to \mathbb{R}$ is continuous and a PBC trajectory $x$ with controls
$\alpha_n \in [0, a]$ ($a \in (0, 1)$) converges to $x^*$, then $x^*$ is a fixed point of $g$. -/
theorem isFixedPt_of_tendsto_isPBCSolution {g : ℝ → ℝ} {α x : ℕ → ℝ} {a xStar : ℝ}
    (hg : Continuous g) (hx : IsPBCSolution g α x) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hα : ∀ n : ℕ, α n ∈ Set.Icc 0 a) (hlim : Filter.Tendsto x Filter.atTop (nhds xStar)) :
    Function.IsFixedPt g xStar := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha.2
  have hstep_lim : Filter.Tendsto (fun n ↦ |x (n + 1) - x n| / (1 - a)) Filter.atTop (nhds 0) := by
    have hdiff := (hlim.comp (Filter.tendsto_add_atTop_nat 1)).sub hlim
    rw [sub_self] at hdiff
    simpa [abs_zero, zero_div] using hdiff.abs.div_const (1 - a)
  have hdisp_zero : Filter.Tendsto (fun n ↦ |g (x n) - x n|) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hstep_lim
      (fun _ ↦ abs_nonneg _) fun n ↦ ?_
    rw [le_div_iff₀ h1a]
    have h1α : 1 - a ≤ 1 - α n := sub_le_sub_left (hα n).2 1
    calc
      |g (x n) - x n| * (1 - a) ≤ |g (x n) - x n| * (1 - α n) :=
        mul_le_mul_of_nonneg_left h1α (abs_nonneg _)
      _ = |(1 - α n) * (g (x n) - x n)| := by
        rw [abs_mul, abs_of_nonneg (le_trans h1a.le h1α), mul_comm]
      _ = |x (n + 1) - x n| := by rw [hx.step_eq_pbcMap n, pbcMap_sub_self]
  have hdisp_cont := ((hg.tendsto xStar).comp hlim |>.sub hlim).abs
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique hdisp_cont hdisp_zero))

/-- Structural assumption on a continuous map $g : \mathbb{R} \to \mathbb{R}$ with invariant
interval $[K_0, K_4)$, four ordered equilibria $K_0 < K_1 < K_2 < K_3 < K_4$, alternating
displacement signs, strict positivity $g(x) > K_0$ on $(K_0, K_4)$, and local Lipschitz constant
$L > 1$ around $K_1$ and $K_3$. -/
def IsFourEquilibriaMap (g : ℝ → ℝ) (K₀ K₁ K₂ K₃ : ℝ) (K₄ : WithTop ℝ) (L δ : ℝ) : Prop :=
  Continuous g ∧ Set.MapsTo g (upperIco K₀ K₄) (upperIco K₀ K₄) ∧
  (K₀ < K₁ ∧ K₁ < K₂ ∧ K₂ < K₃ ∧ (K₃ : WithTop ℝ) < K₄) ∧
  (g K₀ = K₀ ∧ g K₁ = K₁ ∧ g K₂ = K₂ ∧ g K₃ = K₃) ∧
  (∀ x ∈ upperIoo K₀ K₄, K₀ < g x) ∧
  ((∀ x ∈ Set.Ioo K₀ K₁, 0 < g x - x) ∧ (∀ x ∈ Set.Ioo K₁ K₂, g x - x < 0) ∧
    (∀ x ∈ Set.Ioo K₂ K₃, 0 < g x - x) ∧ (∀ x ∈ upperIoo K₃ K₄, g x - x < 0)) ∧
  1 < L ∧
  (0 ≤ δ ∧ δ < K₁ - K₀ ∧ δ < K₂ - K₁ ∧ δ < K₃ - K₂ ∧ ((K₃ + δ : ℝ) : WithTop ℝ) < K₄) ∧
  ((∀ x ∈ Set.Ioo (K₁ - δ) K₂, |g x - K₁| ≤ L * |K₁ - x|) ∧
    (∀ x ∈ Set.Ioo K₂ (K₃ + δ), |K₃ - g x| ≤ L * |x - K₃|))

/-- Definitional unfolding of `IsFourEquilibriaMap`. -/
lemma isFourEquilibriaMap_def (g : ℝ → ℝ) (K₀ K₁ K₂ K₃ : ℝ) (K₄ : WithTop ℝ) (L δ : ℝ) :
    IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ =
      (Continuous g ∧ Set.MapsTo g (upperIco K₀ K₄) (upperIco K₀ K₄) ∧
      (K₀ < K₁ ∧ K₁ < K₂ ∧ K₂ < K₃ ∧ (K₃ : WithTop ℝ) < K₄) ∧
      (g K₀ = K₀ ∧ g K₁ = K₁ ∧ g K₂ = K₂ ∧ g K₃ = K₃) ∧
      (∀ x ∈ upperIoo K₀ K₄, K₀ < g x) ∧
      ((∀ x ∈ Set.Ioo K₀ K₁, 0 < g x - x) ∧ (∀ x ∈ Set.Ioo K₁ K₂, g x - x < 0) ∧
        (∀ x ∈ Set.Ioo K₂ K₃, 0 < g x - x) ∧ (∀ x ∈ upperIoo K₃ K₄, g x - x < 0)) ∧
      1 < L ∧
      (0 ≤ δ ∧ δ < K₁ - K₀ ∧ δ < K₂ - K₁ ∧ δ < K₃ - K₂ ∧ ((K₃ + δ : ℝ) : WithTop ℝ) < K₄) ∧
      ((∀ x ∈ Set.Ioo (K₁ - δ) K₂, |g x - K₁| ≤ L * |K₁ - x|) ∧
        (∀ x ∈ Set.Ioo K₂ (K₃ + δ), |K₃ - g x| ≤ L * |x - K₃|))) := by rfl

@[simp, grind =]
lemma isFourEquilibriaMap_iff {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ : ℝ} {K₄ : WithTop ℝ} {L δ : ℝ} :
    IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ ↔
      Continuous g ∧ Set.MapsTo g (upperIco K₀ K₄) (upperIco K₀ K₄) ∧
      (K₀ < K₁ ∧ K₁ < K₂ ∧ K₂ < K₃ ∧ (K₃ : WithTop ℝ) < K₄) ∧
      (g K₀ = K₀ ∧ g K₁ = K₁ ∧ g K₂ = K₂ ∧ g K₃ = K₃) ∧
      (∀ x ∈ upperIoo K₀ K₄, K₀ < g x) ∧
      ((∀ x ∈ Set.Ioo K₀ K₁, 0 < g x - x) ∧ (∀ x ∈ Set.Ioo K₁ K₂, g x - x < 0) ∧
        (∀ x ∈ Set.Ioo K₂ K₃, 0 < g x - x) ∧ (∀ x ∈ upperIoo K₃ K₄, g x - x < 0)) ∧
      1 < L ∧
      (0 ≤ δ ∧ δ < K₁ - K₀ ∧ δ < K₂ - K₁ ∧ δ < K₃ - K₂ ∧ ((K₃ + δ : ℝ) : WithTop ℝ) < K₄) ∧
      ((∀ x ∈ Set.Ioo (K₁ - δ) K₂, |g x - K₁| ≤ L * |K₁ - x|) ∧
        (∀ x ∈ Set.Ioo K₂ (K₃ + δ), |K₃ - g x| ≤ L * |x - K₃|)) := by rfl

namespace IsFourEquilibriaMap

section Projections

variable {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ : ℝ} {K₄ : WithTop ℝ} {L δ : ℝ}

/-- Continuity of $g$ from `IsFourEquilibriaMap`. -/
lemma continuous (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : Continuous g :=
  (isFourEquilibriaMap_iff.mp h).1

/-- Forward invariance of $[K_0, K_4)$ under $g$. -/
lemma mapsTo (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    Set.MapsTo g (upperIco K₀ K₄) (upperIco K₀ K₄) :=
  (isFourEquilibriaMap_iff.mp h).2.1

/-- Strict inequality $K_0 < K_1$. -/
lemma lt_K₁ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : K₀ < K₁ :=
  (isFourEquilibriaMap_iff.mp h).2.2.1.1

/-- Strict inequality $K_1 < K_2$. -/
lemma lt_K₂ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : K₁ < K₂ :=
  (isFourEquilibriaMap_iff.mp h).2.2.1.2.1

/-- Strict inequality $K_2 < K_3$. -/
lemma lt_K₃ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : K₂ < K₃ :=
  (isFourEquilibriaMap_iff.mp h).2.2.1.2.2.1

/-- Strict inequality $K_3 < K_4$ in `WithTop ℝ`. -/
lemma coe_lt_K₄ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    (K₃ : WithTop ℝ) < K₄ :=
  (isFourEquilibriaMap_iff.mp h).2.2.1.2.2.2

/-- Equilibrium condition $g(K_0) = K_0$. -/
lemma map_K₀ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : g K₀ = K₀ :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.1.1

/-- Equilibrium condition $g(K_1) = K_1$. -/
lemma map_K₁ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : g K₁ = K₁ :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.1.2.1

/-- Equilibrium condition $g(K_2) = K_2$. -/
lemma map_K₂ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : g K₂ = K₂ :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.1.2.2.1

/-- Equilibrium condition $g(K_3) = K_3$. -/
lemma map_K₃ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : g K₃ = K₃ :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.1.2.2.2

/-- `K₀` is a fixed point of `g`. -/
lemma isFixedPt_K₀ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : Function.IsFixedPt g K₀ :=
  h.map_K₀

/-- `K₁` is a fixed point of `g`. -/
lemma isFixedPt_K₁ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : Function.IsFixedPt g K₁ :=
  h.map_K₁

/-- `K₂` is a fixed point of `g`. -/
lemma isFixedPt_K₂ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : Function.IsFixedPt g K₂ :=
  h.map_K₂

/-- `K₃` is a fixed point of `g`. -/
lemma isFixedPt_K₃ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : Function.IsFixedPt g K₃ :=
  h.map_K₃

/-- Strict lower bound $K_0 < g(x)$ on $(K_0, K_4)$. -/
lemma K₀_lt_map (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {x : ℝ}
    (hx : x ∈ upperIoo K₀ K₄) : K₀ < g x :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.2.1 x hx

/-- Positive displacement $g(x) - x > 0$ on $(K_0, K_1)$. -/
lemma sub_pos_Ioo_K₀_K₁ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {x : ℝ}
    (hx : x ∈ Set.Ioo K₀ K₁) : 0 < g x - x :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.2.2.1.1 x hx

/-- Negative displacement $g(x) - x < 0$ on $(K_1, K_2)$. -/
lemma sub_neg_Ioo_K₁_K₂ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {x : ℝ}
    (hx : x ∈ Set.Ioo K₁ K₂) : g x - x < 0 :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.2.2.1.2.1 x hx

/-- Positive displacement $g(x) - x > 0$ on $(K_2, K_3)$. -/
lemma sub_pos_Ioo_K₂_K₃ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {x : ℝ}
    (hx : x ∈ Set.Ioo K₂ K₃) : 0 < g x - x :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.2.2.1.2.2.1 x hx

/-- Negative displacement $g(x) - x < 0$ on $(K_3, K_4)$. -/
lemma sub_neg_upperIoo_K₃_K₄ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {x : ℝ}
    (hx : x ∈ upperIoo K₃ K₄) : g x - x < 0 :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.2.2.1.2.2.2 x hx

/-- Lipschitz constant bound $1 < L$. -/
lemma one_lt_L (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : 1 < L :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.2.2.2.1

/-- Nonnegativity $0 \le \delta$. -/
lemma delta_nonneg (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : 0 ≤ δ :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.2.2.2.2.1.1

/-- Bound $\delta < K_1 - K_0$. -/
lemma delta_lt_sub_K₁_K₀ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : δ < K₁ - K₀ :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.2.2.2.2.1.2.1

/-- Bound $\delta < K_2 - K_1$. -/
lemma delta_lt_sub_K₂_K₁ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : δ < K₂ - K₁ :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.2.2.2.2.1.2.2.1

/-- Bound $\delta < K_3 - K_2$. -/
lemma delta_lt_sub_K₃_K₂ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) : δ < K₃ - K₂ :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.2.2.2.2.1.2.2.2.1

/-- Bound $K_3 + \delta < K_4$ in `WithTop ℝ`. -/
lemma add_delta_coe_lt_K₄ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    ((K₃ + δ : ℝ) : WithTop ℝ) < K₄ :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.2.2.2.2.1.2.2.2.2

/-- Local Lipschitz bound $|g(x) - K_1| \le L |K_1 - x|$ on $(K_1 - \delta, K_2)$. -/
lemma abs_map_sub_K₁_le (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {x : ℝ}
    (hx : x ∈ Set.Ioo (K₁ - δ) K₂) : |g x - K₁| ≤ L * |K₁ - x| :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.2.2.2.2.2.1 x hx

/-- Local Lipschitz bound $|K_3 - g(x)| \le L |x - K_3|$ on $(K_2, K_3 + \delta)$. -/
lemma abs_K₃_sub_map_le (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {x : ℝ}
    (hx : x ∈ Set.Ioo K₂ (K₃ + δ)) : |K₃ - g x| ≤ L * |x - K₃| :=
  (isFourEquilibriaMap_iff.mp h).2.2.2.2.2.2.2.2.2 x hx

/-- Extension by continuity of $|g(x) - K_1| \le L |K_1 - x|$ to $[K_1 - \delta, K_2]$. -/
theorem abs_map_sub_K₁_le_Icc (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {x : ℝ}
    (hx : x ∈ Set.Icc (K₁ - δ) K₂) : |g x - K₁| ≤ L * |K₁ - x| := by
  have hcl : IsClosed { y : ℝ | |g y - K₁| ≤ L * |K₁ - y| } :=
    isClosed_le (h.continuous.sub continuous_const).abs
      (continuous_const.mul (continuous_const.sub continuous_id).abs)
  have hsub := hcl.closure_subset_iff.mpr fun y hy ↦ h.abs_map_sub_K₁_le hy
  rw [closure_Ioo (by linarith [h.lt_K₂, h.delta_nonneg])] at hsub
  exact hsub hx

/-- Extension by continuity of $|K_3 - g(x)| \le L |x - K_3|$ to $[K_2, K_3 + \delta]$. -/
theorem abs_K₃_sub_map_le_Icc (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {x : ℝ}
    (hx : x ∈ Set.Icc K₂ (K₃ + δ)) : |K₃ - g x| ≤ L * |x - K₃| := by
  have hcl : IsClosed { y : ℝ | |K₃ - g y| ≤ L * |y - K₃| } :=
    isClosed_le (continuous_const.sub h.continuous).abs
      (continuous_const.mul (continuous_id.sub continuous_const).abs)
  have hsub := hcl.closure_subset_iff.mpr fun y hy ↦ h.abs_K₃_sub_map_le hy
  rw [closure_Ioo (by linarith [h.lt_K₃, h.delta_nonneg])] at hsub
  exact hsub hx

/-- On $[K_0, K_4)$, the fixed points of $g$ are precisely $K_0, K_1, K_2, K_3$. -/
theorem isFixedPt_iff (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {x : ℝ}
    (hx : x ∈ upperIco K₀ K₄) :
    Function.IsFixedPt g x ↔ x = K₀ ∨ x = K₁ ∨ x = K₂ ∨ x = K₃ := by
  rw [mem_upperIco] at hx
  refine ⟨fun hfix ↦ ?_, ?_⟩
  · have hgx : g x - x = 0 := sub_eq_zero.mpr hfix.eq
    rcases eq_or_lt_of_le hx.1 with rfl | hK₀x
    · exact Or.inl rfl
    · rcases lt_trichotomy x K₁ with hxK₁ | rfl | hK₁x
      · exact False.elim ((h.sub_pos_Ioo_K₀_K₁ ⟨hK₀x, hxK₁⟩).ne' hgx)
      · exact Or.inr (Or.inl rfl)
      · rcases lt_trichotomy x K₂ with hxK₂ | rfl | hK₂x
        · exact False.elim ((h.sub_neg_Ioo_K₁_K₂ ⟨hK₁x, hxK₂⟩).ne hgx)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rcases lt_trichotomy x K₃ with hxK₃ | rfl | hK₃x
          · exact False.elim ((h.sub_pos_Ioo_K₂_K₃ ⟨hK₂x, hxK₃⟩).ne' hgx)
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact False.elim ((h.sub_neg_upperIoo_K₃_K₄ (mem_upperIoo.mpr ⟨hK₃x, hx.2⟩)).ne hgx)
  · rintro (rfl | rfl | rfl | rfl) <;>
      simp only [h.isFixedPt_K₀, h.isFixedPt_K₁, h.isFixedPt_K₂, h.isFixedPt_K₃]

/-- On $(K_0, K_4)$, the fixed points of $g$ are precisely $K_1, K_2, K_3$. -/
theorem isFixedPt_iff_of_mem_upperIoo (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {x : ℝ}
    (hx : x ∈ upperIoo K₀ K₄) :
    Function.IsFixedPt g x ↔ x = K₁ ∨ x = K₂ ∨ x = K₃ := by
  rw [h.isFixedPt_iff (upperIoo_subset_upperIco K₀ K₄ hx)]
  have hx' := mem_upperIoo.mp hx
  exact ⟨fun h' ↦ h'.resolve_left hx'.1.ne', Or.inr⟩

/-- Every open interval $(K_0, K_4)$ is forward invariant under `pbcMap g α` for
$\alpha \in (0, 1)$. -/
theorem mapsTo_pbcMap_upperIoo (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Set.MapsTo (pbcMap g α) (upperIoo K₀ K₄) (upperIoo K₀ K₄) := by
  intro x hx
  have hgK₀ := h.K₀_lt_map hx
  have hgm := mem_upperIco.mp (h.mapsTo (upperIoo_subset_upperIco K₀ K₄ hx))
  have hx' := mem_upperIoo.mp hx
  rw [mem_upperIoo]
  refine ⟨by rw [pbcMap_apply]; nlinarith [hx'.1, hα.1, sub_pos.mpr hα.2], ?_⟩
  cases K₄ with
  | top => exact WithTop.coe_lt_top _
  | coe k₄ =>
    rw [WithTop.coe_lt_coe, pbcMap_apply]
    nlinarith [WithTop.coe_lt_coe.mp hgm.2, WithTop.coe_lt_coe.mp hx'.2, hα.1, sub_pos.mpr hα.2]

end Projections

end IsFourEquilibriaMap

/-! ### 4. Properties of the Controlled Map `pbcMap` -/

/-- Continuity of $(v, x) \mapsto G(v, x)$ on $[0, 1] \times \mathbb{R}$. -/
theorem continuous_pbcMap_Icc_prod {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ ↦ pbcMap g p.1 p.2) :=
  (continuous_uncurry_pbcMap hg).comp (continuous_subtype_val.prodMap continuous_id)

private lemma tendstoUniformlyOn_Icc_mul {g : ℝ → ℝ} {w : ℝ → ℝ} {v₀ K₀ b : ℝ} {t : Set ℝ}
    (hg : ContinuousOn g (Set.Icc K₀ b)) (hw : Continuous w) (hw0 : w v₀ = 0) :
    TendstoUniformlyOn (fun v x ↦ w v * g x) 0 (nhdsWithin v₀ t) (Set.Icc K₀ b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := K₀) (b := b)).exists_bound_of_continuousOn hg
  set M : ℝ := max C 0 + 1
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [nhdsWithin_le_nhds (((hw.abs.mul continuous_const).tendsto' v₀ 0
    (by simp [hw0])).eventually (gt_mem_nhds hε))] with v hv x hx
  rw [Pi.zero_apply, dist_comm, Real.dist_0_eq_abs, abs_mul]
  have hgx : |g x| ≤ M := by
    have hCx : |g x| ≤ C := by simpa [Real.norm_eq_abs] using hC x hx
    linarith [le_max_left C 0]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hgx (abs_nonneg _)) hv

/-- As $v \to 1$ within $[0, 1)$, $G(v, x) - x \to 0$ uniformly on $[K_0, b]$. -/
theorem tendstoUniformlyOn_pbcMap_sub_self {g : ℝ → ℝ} (hg : Continuous g) (K₀ b : ℝ) :
    TendstoUniformlyOn (fun v x ↦ pbcMap g v x - x) 0
      (nhdsWithin 1 (Set.Ico 0 1)) (Set.Icc K₀ b) := by
  simpa only [pbcMap_sub_self] using tendstoUniformlyOn_Icc_mul
    (g := fun x ↦ g x - x) (w := fun v ↦ 1 - v)
    (hg.sub continuous_id).continuousOn (continuous_const.sub continuous_id) (sub_self 1)

/-- As $v \to 0$ within $(0, 1]$, $G(v, x) - g(x) \to 0$ uniformly on $[K_0, b]$. -/
theorem tendstoUniformlyOn_pbcMap_sub_map {g : ℝ → ℝ} (hg : Continuous g) (K₀ b : ℝ) :
    TendstoUniformlyOn (fun v x ↦ pbcMap g v x - g x) 0
      (nhdsWithin 0 (Set.Ioc 0 1)) (Set.Icc K₀ b) := by
  simpa only [pbcMap_sub_map] using tendstoUniformlyOn_Icc_mul
    (g := fun x ↦ x - g x) (w := fun v : ℝ ↦ v)
    (continuous_id.sub hg).continuousOn continuous_id rfl

/-- For $0 < b < a < 1$ and $x < g(x)$, $x < G(a, x) < G(b, x) < g(x)$. -/
theorem pbcMap_strict_mono_of_lt {g : ℝ → ℝ} {a b x : ℝ}
    (hb : 0 < b) (hba : b < a) (ha : a < 1) (hxg : x < g x) :
    x < pbcMap g a x ∧ pbcMap g a x < pbcMap g b x ∧ pbcMap g b x < g x := by
  refine ⟨?_, ?_, ?_⟩
  · linarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hxg), pbcMap_sub_self g a x]
  · have hid : pbcMap g b x - pbcMap g a x = (a - b) * (g x - x) := by
      rw [pbcMap_apply, pbcMap_apply]; ring
    linarith [mul_pos (sub_pos.mpr hba) (sub_pos.mpr hxg), hid]
  · linarith [mul_neg_of_pos_of_neg hb (sub_neg.mpr hxg), pbcMap_sub_map g b x]

/-- For $0 < b < a < 1$ and $g(x) < x$, $g(x) < G(b, x) < G(a, x) < x$. -/
theorem pbcMap_strict_anti_of_gt {g : ℝ → ℝ} {a b x : ℝ}
    (hb : 0 < b) (hba : b < a) (ha : a < 1) (hgx : g x < x) :
    g x < pbcMap g b x ∧ pbcMap g b x < pbcMap g a x ∧ pbcMap g a x < x := by
  refine ⟨?_, ?_, ?_⟩
  · linarith [mul_pos hb (sub_pos.mpr hgx), pbcMap_sub_map g b x]
  · have hid : pbcMap g a x - pbcMap g b x = (a - b) * (x - g x) := by
      rw [pbcMap_apply, pbcMap_apply]; ring
    linarith [mul_pos (sub_pos.mpr hba) (sub_pos.mpr hgx), hid]
  · linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ha) (sub_neg.mpr hgx), pbcMap_sub_self g a x]

/-- Algebraic reparametrization $G(\mu, x) = (1 - \hat{\mu}) G(\mu_0, x) + \hat{\mu} x$ with
$\hat{\mu} = (\mu - \mu_0)/(1 - \mu_0)$ whenever $\mu_0 \neq 1$. -/
theorem pbcMap_reparam {g : ℝ → ℝ} {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 1) (μ x : ℝ) :
    pbcMap g μ x =
      (1 - (μ - μ₀) / (1 - μ₀)) * pbcMap g μ₀ x + ((μ - μ₀) / (1 - μ₀)) * x := by
  have h1 : 1 - μ₀ ≠ 0 := sub_ne_zero.mpr hμ₀.symm
  rw [pbcMap_apply, pbcMap_apply]; field_simp [h1]; ring

/-- Reparametrization identity on $\mu_0 \in (0, 1)$, $\mu \in (\mu_0, 1)$. -/
theorem pbcMap_reparam_Ioo {g : ℝ → ℝ} {μ₀ μ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : μ ∈ Set.Ioo μ₀ 1) (x : ℝ) :
    (μ - μ₀) / (1 - μ₀) ∈ Set.Ioo (0 : ℝ) 1 ∧
      pbcMap g μ x =
        (1 - (μ - μ₀) / (1 - μ₀)) * pbcMap g μ₀ x + ((μ - μ₀) / (1 - μ₀)) * x := by
  have h1 : 0 < 1 - μ₀ := sub_pos.mpr hμ₀.2
  refine ⟨⟨div_pos (sub_pos.mpr hμ.1) h1, (div_lt_one h1).mpr (by linarith [hμ.2])⟩,
    pbcMap_reparam hμ₀.2.ne μ x⟩

/-! ### 5. Local Sink Contraction Helpers -/

/-- Upper bound on $G(\alpha, x) - c$ for $x < c$ under a local Lipschitz bound around $c$. -/
lemma pbcMap_sub_lt_of_lip {g : ℝ → ℝ} {c L α x d : ℝ}
    (hc : Function.IsFixedPt g c) (h1α : 0 ≤ 1 - α) (hcoef : L * (1 - α) - α < d)
    (hlip : |g x - c| ≤ L * |c - x|) (hcx : x < c) :
    pbcMap g α x - c < d * (c - x) := by
  have hgc : g x - c ≤ L * (c - x) := by
    rw [abs_of_pos (sub_pos.mpr hcx)] at hlip; exact le_trans (le_abs_self _) hlip
  rw [pbcMap_sub_of_isFixedPt hc]
  calc (1 - α) * (g x - c) + α * (x - c)
      ≤ (L * (1 - α) - α) * (c - x) := by nlinarith
    _ < d * (c - x) := mul_lt_mul_of_pos_right hcoef (sub_pos.mpr hcx)

/-- Upper bound on $c - G(\alpha, x)$ for $c < x$ under a local Lipschitz bound around $c$. -/
lemma sub_pbcMap_lt_of_lip {g : ℝ → ℝ} {c L α x d : ℝ}
    (hc : Function.IsFixedPt g c) (h1α : 0 ≤ 1 - α) (hcoef : L * (1 - α) - α < d)
    (hlip : |c - g x| ≤ L * |x - c|) (hxc : c < x) :
    c - pbcMap g α x < d * (x - c) := by
  have hcg : c - g x ≤ L * (x - c) := by
    rw [abs_of_pos (sub_pos.mpr hxc)] at hlip; exact le_trans (le_abs_self _) hlip
  have hid : c - pbcMap g α x = (1 - α) * (c - g x) + α * (c - x) := by
    rw [pbcMap_apply, ← hc.eq]; ring
  rw [hid]
  calc (1 - α) * (c - g x) + α * (c - x)
      ≤ (L * (1 - α) - α) * (x - c) := by nlinarith
    _ < d * (x - c) := mul_lt_mul_of_pos_right hcoef (sub_pos.mpr hxc)

/-- Every PBC trajectory confined to $(a, b)$ around a two-sided $L$-Lipschitz sink equilibrium
$c \in (a, b)$ converges to $c$ when controls satisfy $\alpha_n \in [\alpha_*, \alpha^*]$ with
$(L - 1)/(L + 1) < \alpha_* \le \alpha^* < 1$. -/
theorem tendsto_sink_of_forall_mem_Ioo {g : ℝ → ℝ} {a c b L αStar αTop : ℝ}
    {αSeq x : ℕ → ℝ} (hg : Continuous g) (hc : Function.IsFixedPt g c) (hL : 1 < L)
    (hpos : ∀ y ∈ Set.Ioo a c, 0 < g y - y) (hneg : ∀ y ∈ Set.Ioo c b, g y - y < 0)
    (hlip : ∀ y ∈ Set.Ioo a b, |g y - c| ≤ L * |y - c|)
    (hαStar : αStar ∈ Set.Ioo ((L - 1) / (L + 1)) 1) (hαTop : αTop ∈ Set.Ico αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x)
    (hx_mem : ∀ n : ℕ, x n ∈ Set.Ioo a b) :
    Filter.Tendsto x Filter.atTop (nhds c) := by
  have hL1_pos : 0 < L + 1 := by linarith
  have hαStar_pos : 0 < αStar := lt_trans (div_pos (by linarith) hL1_pos) hαStar.1
  have hαTop_Ioo : αTop ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hαStar_pos hαTop.1, hαTop.2⟩
  have hq_raw : L * (1 - αStar) - αStar < 1 := by
    have hlt := (div_lt_iff₀ hL1_pos).mp hαStar.1; nlinarith
  set q : ℝ := max (1 / 2) (L * (1 - αStar) - αStar)
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq_lt_one : q < 1 := max_lt (by norm_num) hq_raw
  have hq_step : ∀ n : ℕ, L * (1 - αSeq n) - αSeq n ≤ q := fun n ↦
    le_trans (by nlinarith [(hαSeq n).1]) (le_max_right _ _)
  have hleft : ∀ n : ℕ, x n < c → x n < x (n + 1) ∧ x (n + 1) - c ≤ q * (c - x n) := by
    intro n hlt
    have h1α : 0 < 1 - αSeq n := sub_pos.mpr (lt_of_le_of_lt (hαSeq n).2 hαTop.2)
    have hstep_pos : x n < x (n + 1) := by
      linarith [mul_pos h1α (hpos (x n) ⟨(hx_mem n).1, hlt⟩),
        hx.step_eq_pbcMap n, pbcMap_sub_self g (αSeq n) (x n)]
    have hgc : g (x n) - c ≤ L * (c - x n) := by
      have habs := hlip (x n) (hx_mem n)
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at habs
      exact le_trans (le_abs_self _) habs
    refine ⟨hstep_pos, ?_⟩
    rw [hx.step_eq_pbcMap n, pbcMap_sub_of_isFixedPt hc]
    calc
      (1 - αSeq n) * (g (x n) - c) + αSeq n * (x n - c)
        ≤ (L * (1 - αSeq n) - αSeq n) * (c - x n) := by nlinarith [h1α.le]
      _ ≤ q * (c - x n) := mul_le_mul_of_nonneg_right (hq_step n) (sub_pos.mpr hlt).le
  have hright : ∀ n : ℕ, c < x n → x (n + 1) < x n ∧ c - x (n + 1) ≤ q * (x n - c) := by
    intro n hgt
    have h1α : 0 < 1 - αSeq n := sub_pos.mpr (lt_of_le_of_lt (hαSeq n).2 hαTop.2)
    have hstep_neg : x (n + 1) < x n := by
      linarith [mul_neg_of_pos_of_neg h1α (hneg (x n) ⟨hgt, (hx_mem n).2⟩),
        hx.step_eq_pbcMap n, pbcMap_sub_self g (αSeq n) (x n)]
    have hcg : c - g (x n) ≤ L * (x n - c) := by
      have habs := hlip (x n) (hx_mem n)
      rw [abs_sub_comm (g (x n)) c, abs_of_pos (sub_pos.mpr hgt)] at habs
      exact le_trans (le_abs_self _) habs
    refine ⟨hstep_neg, ?_⟩
    have hid : c - pbcMap g (αSeq n) (x n) =
        (1 - αSeq n) * (c - g (x n)) + αSeq n * (c - x n) := by rw [pbcMap_apply, ← hc.eq]; ring
    rw [hx.step_eq_pbcMap n, hid]
    calc
      (1 - αSeq n) * (c - g (x n)) + αSeq n * (c - x n)
        ≤ (L * (1 - αSeq n) - αSeq n) * (x n - c) := by nlinarith [h1α.le]
      _ ≤ q * (x n - c) := mul_le_mul_of_nonneg_right (hq_step n) (sub_pos.mpr hgt).le
  by_cases h_ev_le : ∃ N : ℕ, ∀ n ≥ N, x n ≤ c
  · obtain ⟨N, hN⟩ := h_ev_le
    let y : ℕ → ℝ := fun k ↦ x (k + N)
    have hy_mono : Monotone y := monotone_nat_of_le_succ fun k ↦ by
      rcases eq_or_lt_of_le (hN (k + N) (Nat.le_add_left N k)) with heq | hlt
      · dsimp [y]
        rw [Nat.add_right_comm k 1 N, hx.step_eq_pbcMap (k + N), heq, pbcMap_of_isFixedPt hc]
      · simpa only [y, Nat.add_right_comm k 1 N] using (hleft (k + N) hlt).1.le
    have hy_bdd : BddAbove (Set.range y) :=
      ⟨c, by rintro _ ⟨k, rfl⟩; exact hN (k + N) (Nat.le_add_left N k)⟩
    have hy_lim := tendsto_atTop_ciSup hy_mono hy_bdd
    have hfix := isFixedPt_of_tendsto_isPBCSolution hg (hx.shift N) hαTop_Ioo
      (fun k ↦ ⟨le_trans hαStar_pos.le (hαSeq (k + N)).1, (hαSeq (k + N)).2⟩) hy_lim
    have hle_c : ⨆ k, y k ≤ c := ciSup_le fun k ↦ hN (k + N) (Nat.le_add_left N k)
    have hy0_le : y 0 ≤ ⨆ k, y k := le_ciSup hy_bdd 0
    have heq_c : ⨆ k, y k = c := by
      rcases eq_or_lt_of_le hle_c with heq | hlt
      · exact heq
      · have hN0 : y 0 ∈ Set.Ioo a b := by simpa [y] using hx_mem N
        exact False.elim ((hpos _ ⟨lt_of_lt_of_le hN0.1 hy0_le, hlt⟩).ne'
          (sub_eq_zero.mpr hfix.eq))
    rw [heq_c] at hy_lim; exact (Filter.tendsto_add_atTop_iff_nat N).mp hy_lim
  · by_cases h_ev_ge : ∃ N : ℕ, ∀ n ≥ N, c ≤ x n
    · obtain ⟨N, hN⟩ := h_ev_ge
      let y : ℕ → ℝ := fun k ↦ x (k + N)
      have hy_anti : Antitone y := antitone_nat_of_succ_le fun k ↦ by
        rcases eq_or_lt_of_le (hN (k + N) (Nat.le_add_left N k)) with heq | hgt
        · dsimp [y]
          rw [Nat.add_right_comm k 1 N, hx.step_eq_pbcMap (k + N), ← heq, pbcMap_of_isFixedPt hc]
        · simpa only [y, Nat.add_right_comm k 1 N] using (hright (k + N) hgt).1.le
      have hy_bdd : BddBelow (Set.range y) :=
        ⟨c, by rintro _ ⟨k, rfl⟩; exact hN (k + N) (Nat.le_add_left N k)⟩
      have hy_lim := tendsto_atTop_ciInf hy_anti hy_bdd
      have hfix := isFixedPt_of_tendsto_isPBCSolution hg (hx.shift N) hαTop_Ioo
        (fun k ↦ ⟨le_trans hαStar_pos.le (hαSeq (k + N)).1, (hαSeq (k + N)).2⟩) hy_lim
      have hc_le : c ≤ ⨅ k, y k := le_ciInf fun k ↦ hN (k + N) (Nat.le_add_left N k)
      have hle_y0 : ⨅ k, y k ≤ y 0 := ciInf_le hy_bdd 0
      have heq_c : ⨅ k, y k = c := by
        rcases eq_or_lt_of_le hc_le with heq | hgt
        · exact heq.symm
        · have hN0 : y 0 ∈ Set.Ioo a b := by simpa [y] using hx_mem N
          exact False.elim ((hneg _ ⟨hgt, lt_of_le_of_lt hle_y0 hN0.2⟩).ne
            (sub_eq_zero.mpr hfix.eq))
      rw [heq_c] at hy_lim; exact (Filter.tendsto_add_atTop_iff_nat N).mp hy_lim
    · push Not at h_ev_le h_ev_ge
      set d : ℕ → ℝ := fun n ↦ |x n - c|
      have hd_anti : Antitone d := antitone_nat_of_succ_le fun n ↦ by
        dsimp [d]
        rcases lt_trichotomy (x n) c with hlt | heq | hgt
        · obtain ⟨_, h2⟩ := hleft n hlt
          rw [abs_of_neg (sub_neg.mpr hlt)]
          exact abs_le.mpr ⟨by linarith, by nlinarith [hq_lt_one]⟩
        · rw [hx.step_eq_pbcMap n, heq, pbcMap_of_isFixedPt hc, sub_self, abs_zero]
        · obtain ⟨_, h2⟩ := hright n hgt
          rw [abs_of_pos (sub_pos.mpr hgt)]
          exact abs_le.mpr ⟨by nlinarith [hq_lt_one], by linarith⟩
      have hcross_aux :
          ∀ (m t : ℕ), c < x m → x (m + t) ≤ c → ∃ k ≥ m, c < x k ∧ x (k + 1) ≤ c := by
        intro m t; induction t with
        | zero => intro hm hle; exact False.elim (not_lt_of_ge hle hm)
        | succ t ih =>
          intro hm hle
          rcases le_or_gt (x (m + t)) c with hmid | hmid
          · exact ih hm hmid
          · exact ⟨m + t, Nat.le_add_right m t, hmid, hle⟩
      have hcross : ∀ N : ℕ, ∃ k ≥ N, d (k + 1) ≤ q * d k := by
        intro N; obtain ⟨m₁, hm₁N, hm₁⟩ := h_ev_le N; obtain ⟨m₂, hm₂m₁, hm₂⟩ := h_ev_ge m₁
        obtain ⟨k, hkm₁, hk_gt, hk_le⟩ :=
          hcross_aux m₁ (m₂ - m₁) hm₁ (by rw [Nat.add_sub_of_le hm₂m₁]; exact hm₂.le)
        refine ⟨k, le_trans hm₁N hkm₁, ?_⟩
        dsimp [d]
        rw [abs_of_nonpos (sub_nonpos.mpr hk_le), neg_sub, abs_of_pos (sub_pos.mpr hk_gt)]
        exact (hright k hk_gt).2
      have hd_bdd : BddBelow (Set.range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact abs_nonneg _⟩
      set r : ℝ := ⨅ n, d n
      have hr_zero : r = 0 := by
        by_contra hr_ne
        have hr_pos : 0 < r := lt_of_le_of_ne (le_ciInf fun n ↦ abs_nonneg _) (Ne.symm hr_ne)
        obtain ⟨N, hN⟩ :=
          exists_lt_of_ciInf_lt ((lt_div_iff₀ hq_pos).mpr (by nlinarith [hq_lt_one]))
        obtain ⟨k, hkN, hk_q⟩ := hcross N
        have hr_le : r ≤ d (k + 1) := ciInf_le hd_bdd (k + 1)
        have hdk_le : d k ≤ d N := hd_anti hkN
        have hqd : q * d N < r := by have := (lt_div_iff₀ hq_pos).mp hN; linarith
        nlinarith [hq_pos]
      have hd_lim : Filter.Tendsto d Filter.atTop (nhds 0) :=
        hr_zero ▸ tendsto_atTop_ciInf hd_anti hd_bdd
      rw [Metric.tendsto_atTop] at hd_lim ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hd_lim ε hε
      exact ⟨N, fun n hn ↦ by simpa [d, Real.dist_eq] using hN n hn⟩

end Papers.arxiv_2208_08980
