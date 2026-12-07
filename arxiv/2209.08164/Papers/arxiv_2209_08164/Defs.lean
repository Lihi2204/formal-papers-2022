module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Jeffers, Jeffery W. Lyons,
   "Solutions of the Variational Equation for an nth Order Boundary Value Problem with an
   Integral Boundary Condition", arXiv:2209.08164, https://arxiv.org/abs/2209.08164. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LinearScalar
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.MetricSpace.Basic

/-!
# Definitions, Standing Hypotheses, and Variational Equation for an nth-Order Nonlocal BVP

Core mathematical definitions and foundational API for `arXiv:2209.08164`:
- The $n$-th order differential equation $y^{(n)} = f(x, y, y', \ldots, y^{(n-1)})$ on $(a, b)$
  (`IsNthOrderODESol`), its $n$-jet vector `jetVec`, and its first-order companion vector field
  `companionField`.
- Standing regularity, global-extension, and nonlocal disconjugacy hypotheses `(i)`–`(v)`
  (`SatisfiesCondI`, `SatisfiesCondII`, `SatisfiesCondIII`, `SatisfiesCondIV`, `SatisfiesCondV`),
  together with coordinate partial derivatives `partialDerivF` and the $C^1$ Fréchet derivative
  bridge `contDiff_apply_of_satisfiesCondII`.
- The linear variational equation (`IsVariationalSol`) along a solution $y(x)$ and its equivalence
  with `ODE.IsNthOrderLinearSolOn` (`isVariationalSol_iff_isNthOrderLinearSolOn`).
- The multipoint-integral boundary conditions (`SatisfiesBoundaryConds`).

## Main declarations

- `Papers.arxiv_2209_08164.jetVec`, `Papers.arxiv_2209_08164.IsNthOrderODESol`,
  `Papers.arxiv_2209_08164.companionField`
- `Papers.arxiv_2209_08164.partialDerivF`, `Papers.arxiv_2209_08164.SatisfiesCondI`,
  `Papers.arxiv_2209_08164.SatisfiesCondII`, `Papers.arxiv_2209_08164.SatisfiesCondIII`,
  `Papers.arxiv_2209_08164.contDiff_apply_of_satisfiesCondII`
- `Papers.arxiv_2209_08164.variationalCoeff`, `Papers.arxiv_2209_08164.IsVariationalSol`,
  `Papers.arxiv_2209_08164.isVariationalSol_iff_isNthOrderLinearSolOn`
- `Papers.arxiv_2209_08164.BoundaryVec`, `Papers.arxiv_2209_08164.SatisfiesBoundaryConds`,
  `Papers.arxiv_2209_08164.SatisfiesCondIV`, `Papers.arxiv_2209_08164.SatisfiesCondV`

## Source correspondence

- `main.tex` (`arXiv:2209.08164`):
  - Equation `(1.1)` (`main.tex:83-85`): `IsNthOrderODESol`, `jetVec`, `companionField`.
  - Boundary conditions `(1.2)` (`main.tex:88-94`): `BoundaryVec`, `SatisfiesBoundaryConds`.
  - Conditions `(i)`–`(iii)` (`main.tex:110-113`): `SatisfiesCondI`, `SatisfiesCondII`,
    `SatisfiesCondIII`, `partialDerivF`.
  - Variational equation `(2.1)` (`main.tex:120-127`): `variationalCoeff`, `IsVariationalSol`,
    `isVariationalSol_iff_isNthOrderLinearSolOn`.
  - Conditions `(iv)`–`(v)` (`main.tex:157-173`): `SatisfiesCondIV`, `SatisfiesCondV`.

## Formalization Notes

- In `main.tex:72` (abstract) and `main.tex:90-91`, the derivative order upper
  bounds at $x_j$ and $x_k$ are printed as $0 \le i \le m_j$ and $0 \le i \le m_k$ instead of
  $0 \le i \le m_j - 1$ and $0 \le i \le m_k - 1$ (which yield $\sum_{j=1}^k m_j = n$ scalar
  conditions, matching `(iv)`, `(v)`, Theorem 2.2, and Theorem 3.1).
  `SatisfiesBoundaryConds` uses `i : Fin (m j)` ($0 \le i \le m_j - 1$).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology

namespace Papers.arxiv_2209_08164

/-! ### 1. nth-Order ODE, Jet Vector, and Companion System -/

section ODEBasics

/-- The $n$-jet vector `(y(x), y'(x), ..., y^{(n-1)}(x)) : Fin n → ℝ` of `y : ℝ → ℝ` at `x`. -/
@[expose] noncomputable def jetVec (n : ℕ) (y : ℝ → ℝ) (x : ℝ) : Fin n → ℝ :=
  fun (i : Fin n) ↦ iteratedDeriv (i : ℕ) y x

/-- Defining equality for `jetVec`. -/
theorem jetVec_def (n : ℕ) (y : ℝ → ℝ) (x : ℝ) :
    jetVec n y x = fun (i : Fin n) ↦ iteratedDeriv (i : ℕ) y x := rfl

@[simp, grind =]
theorem jetVec_apply (n : ℕ) (y : ℝ → ℝ) (x : ℝ) (i : Fin n) :
    jetVec n y x i = iteratedDeriv (i : ℕ) y x := rfl

/-- `y : ℝ → ℝ` is a classical $C^n$ solution on `(a, b)` of the $n$-th order differential
equation `y^{(n)}(x) = f(x, y(x), y'(x), ..., y^{(n-1)}(x))`. -/
@[expose] def IsNthOrderODESol (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n y (Ioo a b) ∧ ∀ x ∈ Ioo a b, iteratedDeriv n y x = f x (jetVec n y x)

/-- Defining equality for `IsNthOrderODESol`. -/
theorem isNthOrderODESol_def (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) (y : ℝ → ℝ) :
    IsNthOrderODESol n f a b y =
      (ContDiffOn ℝ n y (Ioo a b) ∧ ∀ x ∈ Ioo a b, iteratedDeriv n y x = f x (jetVec n y x)) := rfl

@[simp, grind =]
theorem isNthOrderODESol_iff (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) (y : ℝ → ℝ) :
    IsNthOrderODESol n f a b y ↔
      ContDiffOn ℝ n y (Ioo a b) ∧ ∀ x ∈ Ioo a b, iteratedDeriv n y x = f x (jetVec n y x) :=
  Iff.rfl

/-- First-order companion vector field on `Fin n → ℝ` corresponding to
`y^{(n)} = f(x, y, y', ..., y^{(n-1)})`. -/
@[expose] def companionField (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (x : ℝ) (v : Fin n → ℝ) :
    Fin n → ℝ :=
  fun (i : Fin n) ↦ if h : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, h⟩ else f x v

/-- Defining equality for `companionField`. -/
theorem companionField_def (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (x : ℝ) (v : Fin n → ℝ) :
    companionField n f x v =
      fun (i : Fin n) ↦ if h : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, h⟩ else f x v := rfl

@[simp, grind =]
theorem companionField_apply (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (x : ℝ) (v : Fin n → ℝ)
    (i : Fin n) :
    companionField n f x v i =
      if h : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, h⟩ else f x v := rfl

end ODEBasics

/-! ### 2. Standing Conditions (i)–(iii) and Partial Derivative Calculus -/

section RegularityConditions

/-- Partial derivative `∂f/∂v_i (x, v)` of `f : ℝ → (Fin n → ℝ) → ℝ` with respect to the
`i`-th state coordinate (`0 ≤ i ≤ n - 1`). -/
@[expose] noncomputable def partialDerivF (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (i : Fin n) (x : ℝ)
    (v : Fin n → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ f x (Function.update v i s)) (v i)

/-- Defining equality for `partialDerivF`. -/
theorem partialDerivF_def (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (i : Fin n) (x : ℝ)
    (v : Fin n → ℝ) :
    partialDerivF n f i x v = deriv (fun s : ℝ ↦ f x (Function.update v i s)) (v i) := rfl

/-- **Condition (i)**: `f : (a, b) × ℝ^n → ℝ` is jointly continuous on `(a, b) × ℝ^n`. -/
@[expose] def SatisfiesCondI (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn (uncurry f) (Ioo a b ×ˢ univ)

/-- Defining equality for `SatisfiesCondI`. -/
theorem satisfiesCondI_def (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) :
    SatisfiesCondI n f a b = ContinuousOn (uncurry f) (Ioo a b ×ˢ univ) := rfl

@[simp, grind =]
theorem satisfiesCondI_iff (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) :
    SatisfiesCondI n f a b ↔ ContinuousOn (uncurry f) (Ioo a b ×ˢ univ) := Iff.rfl

/-- **Condition (ii)**: each coordinate partial derivative `∂f/∂y_{i+1} : (a, b) × ℝ^n → ℝ`
(`0 ≤ i ≤ n - 1`) exists everywhere and is jointly continuous on `(a, b) × ℝ^n`. -/
@[expose] def SatisfiesCondII (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) : Prop :=
  ∃ df : Fin n → ℝ → (Fin n → ℝ) → ℝ,
    (∀ i : Fin n, ContinuousOn (uncurry (df i)) (Ioo a b ×ˢ univ)) ∧
      ∀ i : Fin n, ∀ x ∈ Ioo a b, ∀ v : Fin n → ℝ,
        HasDerivAt (fun s : ℝ ↦ f x (Function.update v i s)) (df i x v) (v i)

/-- Defining equality for `SatisfiesCondII`. -/
theorem satisfiesCondII_def (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) :
    SatisfiesCondII n f a b =
      (∃ df : Fin n → ℝ → (Fin n → ℝ) → ℝ,
        (∀ i : Fin n, ContinuousOn (uncurry (df i)) (Ioo a b ×ˢ univ)) ∧
          ∀ i : Fin n, ∀ x ∈ Ioo a b, ∀ v : Fin n → ℝ,
            HasDerivAt (fun s : ℝ ↦ f x (Function.update v i s)) (df i x v) (v i)) := rfl

/-- Under `SatisfiesCondII`, `partialDerivF n f i x v` is the exact derivative of
`s ↦ f x (Function.update v i s)` at `v i`. -/
theorem hasDerivAt_update_partialDerivF {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hII : SatisfiesCondII n f a b) (i : Fin n) {x : ℝ} (hx : x ∈ Ioo a b) (v : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ ↦ f x (Function.update v i s)) (partialDerivF n f i x v) (v i) := by
  obtain ⟨df, _, hderiv⟩ := hII
  have hd := hderiv i x hx v
  rwa [partialDerivF_def, hd.deriv]

/-- Under `SatisfiesCondII`, `partialDerivF n f i` is jointly continuous on `(a, b) × ℝ^n`. -/
theorem continuousOn_partialDerivF {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hII : SatisfiesCondII n f a b) (i : Fin n) :
    ContinuousOn (uncurry (partialDerivF n f i)) (Ioo a b ×ˢ univ) := by
  obtain ⟨df, hcont, hderiv⟩ := hII
  refine (hcont i).congr fun p hp ↦ ?_
  have hd := hderiv i p.1 hp.1 p.2
  simp [uncurry, partialDerivF_def, hd.deriv]

/-- **Condition (iii)**: solutions of initial value problems for `(1.1)` at any `x₀ ∈ (a, b)`
with any initial jet `c : Fin n → ℝ` extend to all of `(a, b)`. -/
@[expose] def SatisfiesCondIII (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) : Prop :=
  ∀ x₀ ∈ Ioo a b, ∀ c : Fin n → ℝ, ∃ y : ℝ → ℝ, IsNthOrderODESol n f a b y ∧ jetVec n y x₀ = c

/-- Defining equality for `SatisfiesCondIII`. -/
theorem satisfiesCondIII_def (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) :
    SatisfiesCondIII n f a b =
      (∀ x₀ ∈ Ioo a b, ∀ c : Fin n → ℝ,
        ∃ y : ℝ → ℝ, IsNthOrderODESol n f a b y ∧ jetVec n y x₀ = c) := rfl

@[simp, grind =]
theorem satisfiesCondIII_iff (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) :
    SatisfiesCondIII n f a b ↔
      ∀ x₀ ∈ Ioo a b, ∀ c : Fin n → ℝ,
        ∃ y : ℝ → ℝ, IsNthOrderODESol n f a b y ∧ jetVec n y x₀ = c := Iff.rfl

/-- Total Fréchet derivative linear map `h ↦ ∑ i, ∂_i f(x, v) * h i` on `Fin n → ℝ`. -/
@[expose] noncomputable def fderivFLinear (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (x : ℝ)
    (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, partialDerivF n f i x v • ContinuousLinearMap.proj (R := ℝ) i

/-- Defining equality for `fderivFLinear`. -/
theorem fderivFLinear_def (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (x : ℝ) (v : Fin n → ℝ) :
    fderivFLinear n f x v =
      ∑ i : Fin n, partialDerivF n f i x v • ContinuousLinearMap.proj (R := ℝ) i := rfl

@[simp, grind =]
theorem fderivFLinear_apply (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (x : ℝ) (v h : Fin n → ℝ) :
    fderivFLinear n f x v h = ∑ i : Fin n, partialDerivF n f i x v * h i := by
  simp [fderivFLinear_def]

/-- Telescoping prefix-replacement vector agreeing with `w` on `< m` and with `v` on `≥ m`. -/
private def prefixMix {n : ℕ} (v w : Fin n → ℝ) (m : ℕ) : Fin n → ℝ :=
  fun (j : Fin n) ↦ if (j : ℕ) < m then w j else v j

private lemma prefixMix_zero {n : ℕ} (v w : Fin n → ℝ) : prefixMix v w 0 = v := by
  ext j; simp [prefixMix]

private lemma prefixMix_self {n : ℕ} (v w : Fin n → ℝ) : prefixMix v w n = w := by
  ext j; simp [prefixMix, j.isLt]

private lemma prefixMix_succ {n : ℕ} (v w : Fin n → ℝ) (k : Fin n) :
    prefixMix v w ((k : ℕ) + 1) = Function.update (prefixMix v w k) k (w k) := by
  ext j
  simp only [prefixMix, Function.update_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
    simp only [hjk, ↓reduceIte]
    by_cases hlt : (j : ℕ) < (k : ℕ)
    · have hlt' : (j : ℕ) < (k : ℕ) + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt']
    · have hlt' : ¬ ((j : ℕ) < (k : ℕ) + 1) := by omega
      simp [hlt, hlt']

private lemma update_prefixMix_dist_le {n : ℕ} (v w : Fin n → ℝ) (k : Fin n) {s : ℝ}
    (hs : s ∈ uIcc (v k) (w k)) :
    dist (Function.update (prefixMix v w k) k s) v ≤ dist w v := by
  rw [dist_pi_le_iff dist_nonneg]
  intro j
  simp only [Function.update_apply, prefixMix]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Real.dist_eq]
    rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have habs : |s - v j| ≤ |w j - v j| := by
        rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
        linarith
      exact habs.trans (by simpa [Real.dist_eq] using dist_le_pi_dist w v j)
    · have habs : |s - v j| ≤ |w j - v j| := by
        rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
        linarith
      exact habs.trans (by simpa [Real.dist_eq] using dist_le_pi_dist w v j)
  · simp only [hjk, ↓reduceIte]
    split_ifs
    · exact dist_le_pi_dist w v j
    · simp

/-- Continuous coordinate partial derivatives on `(a, b) × ℝ^n` imply total Fréchet
differentiability of `f x` at every `v : Fin n → ℝ` with derivative `fderivFLinear n f x v`. -/
theorem hasFDerivAt_of_satisfiesCondII {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hII : SatisfiesCondII n f a b) {x : ℝ} (hx : x ∈ Ioo a b) (v : Fin n → ℝ) :
    HasFDerivAt (f x) (fderivFLinear n f x v) v := by
  by_cases hn : n = 0
  · subst hn
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ Filter.Eventually.of_forall fun h ↦ ?_
    have hv0 : v = 0 := Subsingleton.elim v 0
    have hh0 : h = 0 := Subsingleton.elim h 0
    subst hv0 hh0
    simp only [fderivFLinear_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero, sub_self,
      norm_zero, mul_zero, le_rfl]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hc_pos : 0 < c / (n : ℝ) := div_pos hc (Nat.cast_pos.mpr hn_pos)
  have hcont_i : ∀ i : Fin n, ContinuousAt (fun u : Fin n → ℝ ↦ partialDerivF n f i x u) v :=
    fun i ↦ ((continuousOn_partialDerivF hII i).comp (continuousOn_const.prodMk continuousOn_id)
      fun u _ ↦ ⟨hx, mem_univ _⟩).continuousAt (IsOpen.mem_nhds isOpen_univ (mem_univ v))
  have hex_δ : ∀ i : Fin n, ∃ δ > 0, ∀ u : Fin n → ℝ,
      dist u v < δ → ‖partialDerivF n f i x u - partialDerivF n f i x v‖ ≤ c / (n : ℝ) := by
    intro i
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont_i i) (c / (n : ℝ)) hc_pos
    exact ⟨δ, hδ, fun u hu ↦ (hball hu).le⟩
  choose δ hδ_pos hδ_bound using hex_δ
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_pos i
  filter_upwards [Metric.ball_mem_nhds v hδ₀_pos] with w hw
  rw [Metric.mem_ball] at hw
  have htel : f x w - f x v =
      ∑ k : Fin n, (f x (prefixMix v w ((k : ℕ) + 1)) - f x (prefixMix v w k)) := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ f x (prefixMix v w (m + 1)) - f x (prefixMix v w m)),
      Finset.sum_range_sub (fun m ↦ f x (prefixMix v w m)), prefixMix_self, prefixMix_zero]
  have hsum_lin : fderivFLinear n f x v (w - v) =
      ∑ k : Fin n, partialDerivF n f k x v * (w k - v k) := by
    simp [fderivFLinear_apply]
  rw [htel, hsum_lin, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k : Fin n,
      ‖(f x (prefixMix v w ((k : ℕ) + 1)) - f x (prefixMix v w k)) -
        partialDerivF n f k x v * (w k - v k)‖ ≤ (c / (n : ℝ)) * ‖w - v‖ := by
    intro k
    let g : ℝ → ℝ := fun s ↦ f x (Function.update (prefixMix v w k) k s) -
      partialDerivF n f k x v * s
    have hg_deriv : ∀ s ∈ uIcc (v k) (w k),
        HasDerivWithinAt g (partialDerivF n f k x (Function.update (prefixMix v w k) k s) -
          partialDerivF n f k x v) (uIcc (v k) (w k)) s := by
      intro s _
      have hu_eq : Function.update (Function.update (prefixMix v w k) k s) k =
          Function.update (prefixMix v w k) k := by
        ext j t
        by_cases htk : t = k <;> simp [htk]
      have hd1 : HasDerivAt (fun t : ℝ ↦ f x (Function.update (prefixMix v w k) k t))
          (partialDerivF n f k x (Function.update (prefixMix v w k) k s)) s := by
        have hraw :=
          hasDerivAt_update_partialDerivF hII k hx (Function.update (prefixMix v w k) k s)
        simpa only [Function.update_self, hu_eq] using hraw
      have hd2 : HasDerivAt (fun t : ℝ ↦ partialDerivF n f k x v * t)
          (partialDerivF n f k x v) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (partialDerivF n f k x v)
      exact (hd1.sub hd2).hasDerivWithinAt
    have hg_bound : ∀ s ∈ uIcc (v k) (w k),
        ‖partialDerivF n f k x (Function.update (prefixMix v w k) k s) -
          partialDerivF n f k x v‖ ≤ c / (n : ℝ) := by
      intro s hs
      refine hδ_bound k _ (lt_of_le_of_lt (update_prefixMix_dist_le v w k hs) ?_)
      exact lt_of_lt_of_le hw (Finset.inf'_le _ (Finset.mem_univ k))
    have hmvt := (convex_uIcc (v k) (w k)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg_deriv hg_bound left_mem_uIcc right_mem_uIcc
    have hwk : g (w k) - g (v k) =
        (f x (prefixMix v w ((k : ℕ) + 1)) - f x (prefixMix v w k)) -
          partialDerivF n f k x v * (w k - v k) := by
      simp only [g, prefixMix_succ]
      have hvk : Function.update (prefixMix v w k) k (v k) = prefixMix v w k := by
        ext j
        simp only [Function.update_apply, prefixMix]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk]
      rw [hvk]
      ring
    rw [hwk] at hmvt
    refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ hc_pos.le)
    simpa only [Real.norm_eq_abs, ← Real.dist_eq, ← dist_eq_norm] using dist_le_pi_dist w v k
  calc ∑ k : Fin n,
        ‖(f x (prefixMix v w ((k : ℕ) + 1)) - f x (prefixMix v w k)) -
          partialDerivF n f k x v * (w k - v k)‖
    _ ≤ ∑ _k : Fin n, (c / (n : ℝ)) * ‖w - v‖ := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (n : ℝ) * ((c / (n : ℝ)) * ‖w - v‖) := by simp
    _ = c * ‖w - v‖ := by
        have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        field_simp

/-- Under `SatisfiesCondII`, `f x` is `C^1` (`ContDiff ℝ 1`) for every `x ∈ (a, b)`. -/
theorem contDiff_apply_of_satisfiesCondII {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hII : SatisfiesCondII n f a b) {x : ℝ} (hx : x ∈ Ioo a b) :
    ContDiff ℝ 1 (f x) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun v ↦ (hasFDerivAt_of_satisfiesCondII hII hx v).differentiableAt, ?_⟩
  have hfeq : fderiv ℝ (f x) = fderivFLinear n f x :=
    funext fun v ↦ (hasFDerivAt_of_satisfiesCondII hII hx v).fderiv
  rw [hfeq]
  have hci : ∀ i : Fin n, Continuous fun v : Fin n → ℝ ↦ partialDerivF n f i x v := fun i ↦
    continuousOn_univ.mp ((continuousOn_partialDerivF hII i).comp
      (continuousOn_const.prodMk continuousOn_id) fun v _ ↦ ⟨hx, mem_univ _⟩)
  unfold fderivFLinear
  fun_prop

/-- Joint continuity of `(x, v) ↦ fderiv ℝ (f x) v` on `(a, b) × ℝ^n` under `SatisfiesCondII`. -/
theorem continuousOn_fderiv_of_satisfiesCondII {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hII : SatisfiesCondII n f a b) :
    ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ (f p.1) p.2) (Ioo a b ×ˢ univ) := by
  have heq : EqOn (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ (f p.1) p.2)
      (fun p : ℝ × (Fin n → ℝ) ↦ fderivFLinear n f p.1 p.2) (Ioo a b ×ˢ univ) :=
    fun p hp ↦ (hasFDerivAt_of_satisfiesCondII hII hp.1 p.2).fderiv
  refine ContinuousOn.congr ?_ heq
  have hci : ∀ i : Fin n, ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ partialDerivF n f i p.1 p.2)
      (Ioo a b ×ˢ univ) := fun i ↦ continuousOn_partialDerivF hII i
  unfold fderivFLinear
  fun_prop

end RegularityConditions

/-! ### 3. Variational Equation and Boundary Conditions -/

section VariationalAndBoundary

/-- Linear differential operator coefficients for the variational equation `(2.1)` along `y`:
`z^{(n)} - ∑_{i=0}^{n-1} (∂f/∂y_{i+1})(x, y, ..., y^{(n-1)}) z^{(i)} = 0`. -/
@[expose] noncomputable def variationalCoeff (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (y : ℝ → ℝ) :
    Fin (n + 1) → ℝ → ℝ :=
  fun (k : Fin (n + 1)) x ↦
    if hk : (k : ℕ) < n then -partialDerivF n f ⟨k, hk⟩ x (jetVec n y x) else 1

/-- Defining equality for `variationalCoeff`. -/
theorem variationalCoeff_def (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (y : ℝ → ℝ) :
    variationalCoeff n f y =
      fun (k : Fin (n + 1)) x ↦
        if hk : (k : ℕ) < n then -partialDerivF n f ⟨k, hk⟩ x (jetVec n y x) else 1 := rfl

/-- `z : ℝ → ℝ` solves the variational equation `(2.1)` along `y` on `(a, b)`
(`main.tex:120-127`). -/
@[expose] def IsVariationalSol (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) (y z : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n z (Ioo a b) ∧
    ∀ x ∈ Ioo a b,
      iteratedDeriv n z x = ∑ i : Fin n, partialDerivF n f i x (jetVec n y x) * iteratedDeriv i z x

/-- Defining equality for `IsVariationalSol`. -/
theorem isVariationalSol_def (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) (y z : ℝ → ℝ) :
    IsVariationalSol n f a b y z =
      (ContDiffOn ℝ n z (Ioo a b) ∧
        ∀ x ∈ Ioo a b,
          iteratedDeriv n z x =
            ∑ i : Fin n, partialDerivF n f i x (jetVec n y x) * iteratedDeriv i z x) := rfl

@[simp, grind =]
theorem isVariationalSol_iff (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) (y z : ℝ → ℝ) :
    IsVariationalSol n f a b y z ↔
      ContDiffOn ℝ n z (Ioo a b) ∧
        ∀ x ∈ Ioo a b,
          iteratedDeriv n z x =
            ∑ i : Fin n, partialDerivF n f i x (jetVec n y x) * iteratedDeriv i z x := Iff.rfl

/-- Equivalence between `IsVariationalSol` and the canonical `ODE.IsNthOrderLinearSolOn`
predicate from `PaperLib.Analysis.ODE.LinearScalar`. -/
theorem isVariationalSol_iff_isNthOrderLinearSolOn (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ)
    (y z : ℝ → ℝ) :
    IsVariationalSol n f a b y z ↔
      ODE.IsNthOrderLinearSolOn n (variationalCoeff n f y) 0 (Ioo a b) z := by
  rw [isVariationalSol_iff, ODE.isNthOrderLinearSolOn_iff, isOpen_Ioo.contDiffOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [ODE.nthOrderLinearOp_apply, Fin.sum_univ_castSucc, Pi.zero_apply]
  simp only [variationalCoeff_def, Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta, Fin.val_last,
    lt_self_iff_false, one_mul, neg_mul, Finset.sum_neg_distrib]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Zero function is a solution of the variational equation. -/
theorem isVariationalSol_zero (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) (y : ℝ → ℝ) :
    IsVariationalSol n f a b y 0 :=
  (isVariationalSol_iff_isNthOrderLinearSolOn n f a b y 0).mpr
    (ODE.isNthOrderLinearSolOn_zero n (variationalCoeff n f y) (Ioo a b))

/-- Additivity of variational solutions. -/
theorem IsVariationalSol.add {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ} {y z₁ z₂ : ℝ → ℝ}
    (h₁ : IsVariationalSol n f a b y z₁) (h₂ : IsVariationalSol n f a b y z₂) :
    IsVariationalSol n f a b y (z₁ + z₂) := by
  rw [isVariationalSol_iff_isNthOrderLinearSolOn] at h₁ h₂ ⊢
  simpa only [add_zero] using h₁.add h₂

/-- Scalar homogeneity of variational solutions. -/
theorem IsVariationalSol.smul {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ} {y z : ℝ → ℝ}
    (h : IsVariationalSol n f a b y z) (r : ℝ) :
    IsVariationalSol n f a b y (r • z) := by
  rw [isVariationalSol_iff_isNthOrderLinearSolOn] at h ⊢
  simpa only [smul_zero] using h.smul r

/-- Finite-sum superposition of variational solutions. -/
theorem IsVariationalSol.sum {ι : Type*} {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    {y : ℝ → ℝ} {zs : ι → ℝ → ℝ} (I : Finset ι)
    (h : ∀ i ∈ I, IsVariationalSol n f a b y (zs i)) :
    IsVariationalSol n f a b y (∑ i ∈ I, zs i) := by
  rw [isVariationalSol_iff_isNthOrderLinearSolOn]
  simpa only [Finset.sum_const_zero] using
    ODE.IsNthOrderLinearSolOn.sum I fun i hi ↦
      (isVariationalSol_iff_isNthOrderLinearSolOn n f a b y (zs i)).mp (h i hi)

/-- Dependent tuple of boundary values `(y_{ij})` indexed by `j : Fin k` and `i : Fin (m j)`. -/
abbrev BoundaryVec (k : ℕ) (m : Fin k → ℕ) : Type :=
  (j : Fin k) → Fin (m j) → ℝ

/-- Multipoint-integral boundary conditions `(1.2)` (`main.tex:88-93`):
`y^{(i)}(x_j) = y_{ij}` for `1 ≤ j ≤ k - 1`, `0 ≤ i ≤ m_j - 1`, and
`y^{(i)}(x_k) + ∫_c^d p y(t) dt = y_{ik}` for `0 ≤ i ≤ m_k - 1`. -/
@[expose] def SatisfiesBoundaryConds (k : ℕ) (hk : 2 ≤ k) (m : Fin k → ℕ) (x : Fin k → ℝ)
    (c d p : ℝ) (y_bc : BoundaryVec k m) (y : ℝ → ℝ) : Prop :=
  (∀ j : Fin k, (j : ℕ) < k - 1 → ∀ i : Fin (m j), iteratedDeriv (i : ℕ) y (x j) = y_bc j i) ∧
    ∀ i : Fin (m ⟨k - 1, by omega⟩),
      iteratedDeriv (i : ℕ) y (x ⟨k - 1, by omega⟩) + ∫ t in c..d, p * y t =
        y_bc ⟨k - 1, by omega⟩ i

/-- Defining equality for `SatisfiesBoundaryConds`. -/
theorem satisfiesBoundaryConds_def (k : ℕ) (hk : 2 ≤ k) (m : Fin k → ℕ) (x : Fin k → ℝ)
    (c d p : ℝ) (y_bc : BoundaryVec k m) (y : ℝ → ℝ) :
    SatisfiesBoundaryConds k hk m x c d p y_bc y =
      ((∀ j : Fin k, (j : ℕ) < k - 1 → ∀ i : Fin (m j), iteratedDeriv (i : ℕ) y (x j) = y_bc j i) ∧
        ∀ i : Fin (m ⟨k - 1, by omega⟩),
          iteratedDeriv (i : ℕ) y (x ⟨k - 1, by omega⟩) + ∫ t in c..d, p * y t =
            y_bc ⟨k - 1, by omega⟩ i) := rfl

@[simp, grind =]
theorem satisfiesBoundaryConds_iff (k : ℕ) (hk : 2 ≤ k) (m : Fin k → ℕ) (x : Fin k → ℝ)
    (c d p : ℝ) (y_bc : BoundaryVec k m) (y : ℝ → ℝ) :
    SatisfiesBoundaryConds k hk m x c d p y_bc y ↔
      (∀ j : Fin k, (j : ℕ) < k - 1 → ∀ i : Fin (m j), iteratedDeriv (i : ℕ) y (x j) = y_bc j i) ∧
        ∀ i : Fin (m ⟨k - 1, by omega⟩),
          iteratedDeriv (i : ℕ) y (x ⟨k - 1, by omega⟩) + ∫ t in c..d, p * y t =
            y_bc ⟨k - 1, by omega⟩ i := Iff.rfl

/-- **Condition (iv)** (`main.tex:157-162`): uniqueness of solutions to the nonlocal BVP
`(1.1)`–`(1.2)` at `(x, c, d, p)`. -/
@[expose] def SatisfiesCondIV (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (x : Fin k → ℝ) (c d p : ℝ) : Prop :=
  ∀ y z : ℝ → ℝ,
    IsNthOrderODESol n f a b y → IsNthOrderODESol n f a b z →
    (∀ j : Fin k, (j : ℕ) < k - 1 → ∀ i : Fin (m j),
      iteratedDeriv (i : ℕ) y (x j) = iteratedDeriv (i : ℕ) z (x j)) →
    (∀ i : Fin (m ⟨k - 1, by omega⟩),
      iteratedDeriv (i : ℕ) y (x ⟨k - 1, by omega⟩) + ∫ t in c..d, p * y t =
        iteratedDeriv (i : ℕ) z (x ⟨k - 1, by omega⟩) + ∫ t in c..d, p * z t) →
    EqOn y z (Ioo a b)

/-- Defining equality for `SatisfiesCondIV`. -/
theorem satisfiesCondIV_def (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (x : Fin k → ℝ) (c d p : ℝ) :
    SatisfiesCondIV n f a b k hk m x c d p =
      (∀ y z : ℝ → ℝ,
        IsNthOrderODESol n f a b y → IsNthOrderODESol n f a b z →
        (∀ j : Fin k, (j : ℕ) < k - 1 → ∀ i : Fin (m j),
          iteratedDeriv (i : ℕ) y (x j) = iteratedDeriv (i : ℕ) z (x j)) →
        (∀ i : Fin (m ⟨k - 1, by omega⟩),
          iteratedDeriv (i : ℕ) y (x ⟨k - 1, by omega⟩) + ∫ t in c..d, p * y t =
            iteratedDeriv (i : ℕ) z (x ⟨k - 1, by omega⟩) + ∫ t in c..d, p * z t) →
        EqOn y z (Ioo a b)) := rfl

/-- **Condition (v)** (`main.tex:167-173`): uniqueness of the trivial solution to the homogeneous
nonlocal variational BVP along any solution `y` of `(1.1)`. -/
@[expose] def SatisfiesCondV (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (x : Fin k → ℝ) (c d p : ℝ) : Prop :=
  ∀ y u : ℝ → ℝ,
    IsNthOrderODESol n f a b y → IsVariationalSol n f a b y u →
    SatisfiesBoundaryConds k hk m x c d p 0 u →
    EqOn u 0 (Ioo a b)

/-- Defining equality for `SatisfiesCondV`. -/
theorem satisfiesCondV_def (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (x : Fin k → ℝ) (c d p : ℝ) :
    SatisfiesCondV n f a b k hk m x c d p =
      (∀ y u : ℝ → ℝ,
        IsNthOrderODESol n f a b y → IsVariationalSol n f a b y u →
        SatisfiesBoundaryConds k hk m x c d p 0 u →
        EqOn u 0 (Ioo a b)) := rfl

end VariationalAndBoundary

end Papers.arxiv_2209_08164
