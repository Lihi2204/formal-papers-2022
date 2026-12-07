module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinying Li, Yun Shang, "Improvement of
   quantum walk-based search algorithms in single marked vertex graphs", arXiv:2209.04162v1,
   https://arxiv.org/abs/2209.04162. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Probability.MarkovChain.Spectral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Logic.Relation

import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Generalized Quantum Interpolated Walks

This module formalizes the foundational objects from Sections 2.1, 2.2, and 3.3 of
Xinying Li and Yun Shang, *Improvement of quantum walk-based search algorithms in single
marked vertex graphs* (`arXiv:2209.04162v1`):

* Absorbing Markov chain `P'` for a marked vertex set `M`, interpolated Markov chain
  `P(s) = (1 - s) P + s P'` for `s ∈ [0, 1]`, and the generalized interpolated walk framework
  `(P, M, S, Q)` (Definition 1, `main.tex:226-229`) together with its three special cases
  (Krovi, Ambainis, and sequential walks; Table 1 & Remark 2, `main.tex:239-269`).
* Irreducibility (`IsIrreducible`) and positive semidefiniteness (`IsPositiveSemidefinite`,
  the lazy-walk eigenvalue condition of `main.tex:138-140`), together with the fact that
  `P.lazy` preserves irreducibility and reversibility and is always positive semidefinite.
* Interpolated stationary distribution `π(s)` (`main.tex:598`), Krovi et al. Proposition 11
  (reversibility, stationarity, uniqueness for `s < 1`, and preservation of positive
  semidefiniteness for all `s ∈ [0, 1]`).
* Discriminant matrix `D(P) = √(P ∘ Pᵀ)` (`main.tex:133`), quantum stationary state `|π⟩`,
  unmarked stationary state `|π̄⟩` (`main.tex:322`), interpolated `1`-eigenvector `|v₀(s)⟩`
  (Eq. (2), `main.tex:167`), its exact angular decomposition `cos θ(s) |π̄⟩ + sin θ(s) |g⟩`
  (`main.tex:616`), and the inverse parameter map `s(θ) = (1 - π_g / sin² θ) / (1 - π_g)`
  (`main.tex:619`) on the valid range `θ ∈ [arcsin √π_g, π/2]`.
-/

public section

namespace Papers.arxiv_2209_04162

open Cslib.Probability Cslib.Probability.MarkovChain Cslib.Quantum Matrix
open Finset BigOperators
open scoped ENNReal NNReal

section MarkovDefinitions

variable {V : Type*}

/-- A Markov chain `P` on `V` is **irreducible** if every vertex can reach every other vertex
in finitely many steps of positive transition probability (`main.tex:136`). -/
def IsIrreducible (P : MarkovChain V) : Prop :=
  ∀ x y : V, Relation.ReflTransGen (fun a b ↦ P a b ≠ 0) x y

/-- Reachability elimination for an irreducible Markov chain. -/
theorem IsIrreducible.reachable {P : MarkovChain V} (hirr : IsIrreducible P) (x y : V) :
    Relation.ReflTransGen (fun a b ↦ P a b ≠ 0) x y :=
  hirr x y

/-- Constructor for `IsIrreducible` from reachability of all pairs. -/
theorem isIrreducible_of_reachable {P : MarkovChain V}
    (h : ∀ x y : V, Relation.ReflTransGen (fun a b ↦ P a b ≠ 0) x y) :
    IsIrreducible P :=
  h

/-- A Markov chain `P` on a finite state space `V` with stationary distribution `π` is
**positive semidefinite** (all eigenvalues of `P` lie in `[0, 1]`, as guaranteed by passing to
lazy walks; `main.tex:138-140`) if the quadratic form `⟨f, Pf⟩_π` is nonnegative for every
`f : V → ℝ`. -/
def IsPositiveSemidefinite [Fintype V] (P : MarkovChain V) (π : PMF V) : Prop :=
  ∀ f : V → ℝ, 0 ≤ ∑ x : V, (π x).toReal * f x * P.stepOp f x

/-- Nonnegativity of the quadratic form `⟨f, Pf⟩_π` for a positive semidefinite chain. -/
theorem IsPositiveSemidefinite.nonneg [Fintype V] {P : MarkovChain V} {π : PMF V}
    (hpsd : IsPositiveSemidefinite P π) (f : V → ℝ) :
    0 ≤ ∑ x : V, (π x).toReal * f x * P.stepOp f x :=
  hpsd f

/-- Constructor for `IsPositiveSemidefinite` from nonnegativity of the quadratic form. -/
theorem isPositiveSemidefinite_of_nonneg [Fintype V] {P : MarkovChain V} {π : PMF V}
    (h : ∀ f : V → ℝ, 0 ≤ ∑ x : V, (π x).toReal * f x * P.stepOp f x) :
    IsPositiveSemidefinite P π :=
  h

/-- Passing to the lazy chain `P.lazy = (I + P) / 2` always produces a positive semidefinite
Markov chain (`main.tex:138-140`). -/
theorem isPositiveSemidefinite_lazy [Fintype V] {P : MarkovChain V} {π : PMF V}
    (hπ : P.IsStationary π) : IsPositiveSemidefinite P.lazy π :=
  fun f ↦ hπ.sum_mul_stepOp_lazy_nonneg f

/-- Irreducibility is preserved by passing to the lazy chain `P.lazy`. -/
theorem IsIrreducible.lazy {P : MarkovChain V} (hirr : IsIrreducible P) :
    IsIrreducible P.lazy := by
  intro x y
  induction hirr x y with
  | refl => exact .refl
  | tail _ hab ih =>
    refine ih.tail ?_
    rw [lazy_apply_eq]
    intro hzero
    have h1 : (2⁻¹ : ℝ≥0∞) * P _ _ = 0 := (add_eq_zero.mp hzero).1
    rcases mul_eq_zero.mp h1 with h2 | h3
    · exact ENNReal.inv_ne_zero.mpr (by norm_num) h2
    · exact hab h3

/-- For an irreducible chain `P` with stationary distribution `π`, every vertex has strictly
positive stationary probability (`main.tex:136`). -/
theorem IsIrreducible.stationary_pos [Finite V] {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hstat : P.IsStationary π) (x : V) : 0 < (π x).toReal := by
  let := Fintype.ofFinite V
  have hne : π x ≠ 0 := by
    have ⟨y, hy⟩ : ∃ y : V, π y ≠ 0 := by
      by_contra h
      push Not at h
      have hsum : ∑ z : V, π z = 0 := Finset.sum_eq_zero fun z _ ↦ h z
      have h1 : ∑ z : V, π z = 1 := by
        rw [← tsum_fintype (L := SummationFilter.unconditional _)]
        exact π.tsum_coe
      rw [hsum] at h1
      exact zero_ne_one h1
    have hstep : ∀ a b : V, π a ≠ 0 → P a b ≠ 0 → π b ≠ 0 := by
      intro a b ha hab hb
      have hbind : (π.bind P) b = π b := congrArg (fun μ : PMF V ↦ μ b) hstat
      rw [PMF.bind_apply, tsum_fintype, hb] at hbind
      have h0 : π a * P a b = 0 :=
        (Finset.sum_eq_zero_iff.mp hbind) a (Finset.mem_univ a)
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact ha h1
      · exact hab h2
    induction hirr y x with
    | refl => exact hy
    | tail _ hab ih => exact hstep _ _ ih hab
  exact ENNReal.toReal_pos hne (π.apply_ne_top x)

/-- Uniqueness of the stationary distribution of an irreducible finite Markov chain
(`main.tex:136`): any two stationary distributions coincide. -/
theorem IsIrreducible.stationary_unique [Finite V] [Nonempty V] {P : MarkovChain V}
    {π μ : PMF V} (hirr : IsIrreducible P) (hπ : P.IsStationary π) (hμ : P.IsStationary μ) :
    μ = π := by
  let := Fintype.ofFinite V
  classical
  let r : V → ℝ := fun x ↦ (μ x).toReal / (π x).toReal
  have hπpos : ∀ x, 0 < (π x).toReal := hirr.stationary_pos hπ
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  have hmax_step : ∀ a b : V, r a = r x₀ → P b a ≠ 0 → r b = r x₀ := by
    intro a b ha hba
    have hstat_μ : ∑ z : V, (μ z).toReal * (P z a).toReal = (μ a).toReal := by
      have h := congrArg (fun ν : PMF V ↦ (ν a).toReal) hμ
      rwa [Cslib.Probability.PMF.bind_apply_toReal] at h
    have hstat_π : ∑ z : V, (π z).toReal * (P z a).toReal = (π a).toReal := by
      have h := congrArg (fun ν : PMF V ↦ (ν a).toReal) hπ
      rwa [Cslib.Probability.PMF.bind_apply_toReal] at h
    have hdiff : ∑ z : V, (π z).toReal * (P z a).toReal * (r x₀ - r z) = 0 := by
      have hterm : ∀ z : V, (π z).toReal * (P z a).toReal * (r x₀ - r z) =
          r x₀ * ((π z).toReal * (P z a).toReal) - (μ z).toReal * (P z a).toReal := by
        intro z
        have hz : (π z).toReal ≠ 0 := (hπpos z).ne'
        dsimp [r]
        field_simp [hz]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hstat_π, hstat_μ]
      have ha' : (μ a).toReal = r x₀ * (π a).toReal := by
        have hpa : (π a).toReal ≠ 0 := (hπpos a).ne'
        have ha1 : (μ a).toReal / (π a).toReal = r x₀ := ha
        rw [← ha1]
        field_simp [hpa]
      linarith
    have hnonneg : ∀ z ∈ (Finset.univ : Finset V),
        0 ≤ (π z).toReal * (P z a).toReal * (r x₀ - r z) := by
      intro z _
      have h1 : 0 ≤ (π z).toReal := (hπpos z).le
      have h2 : 0 ≤ (P z a).toReal := ENNReal.toReal_nonneg
      have h3 : 0 ≤ r x₀ - r z := sub_nonneg.mpr (hx₀ z (Finset.mem_univ z))
      positivity
    have hb0 : (π b).toReal * (P b a).toReal * (r x₀ - r b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff b (Finset.mem_univ b)
    have hPpos : 0 < (P b a).toReal := ENNReal.toReal_pos hba ((P b).apply_ne_top a)
    have hmul : (π b).toReal * (P b a).toReal ≠ 0 := mul_ne_zero (hπpos b).ne' hPpos.ne'
    have hsub : r x₀ - r b = 0 := (mul_eq_zero.mp hb0).resolve_left hmul
    linarith
  have hall : ∀ y : V, r y = r x₀ := by
    intro y
    refine (hirr y x₀).head_induction_on rfl fun hstep _ ih ↦ hmax_step _ _ ih hstep
  have hr1 : r x₀ = 1 := by
    have hsum : ∑ y : V, (μ y).toReal = r x₀ * ∑ y : V, (π y).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hpy : (π y).toReal ≠ 0 := (hπpos y).ne'
      have hy : (μ y).toReal / (π y).toReal = r x₀ := hall y
      rw [← hy]
      field_simp [hpy]
    rw [Cslib.Probability.PMF.sum_toReal μ, Cslib.Probability.PMF.sum_toReal π, mul_one] at hsum
    exact hsum.symm
  ext y
  have hy : (μ y).toReal / (π y).toReal = 1 := by
    change r y = 1
    rw [hall y, hr1]
  have hpy : (π y).toReal ≠ 0 := (hπpos y).ne'
  have hreal : (μ y).toReal = (π y).toReal := (div_eq_one_iff_eq hpy).mp hy
  exact (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top y) (π.apply_ne_top y)).mp hreal

/-- The **absorbing Markov chain** `P'` obtained from `P` by replacing all outgoing transitions
from marked vertices `x ∈ M` with self-loops (`main.tex:159`). -/
noncomputable def absorbingChain [DecidableEq V] (P : MarkovChain V) (M : Finset V) :
    MarkovChain V where
  step x := if x ∈ M then PMF.pure x else P x

/-- Evaluation of `absorbingChain` at a marked vertex. -/
@[simp]
theorem absorbingChain_apply_of_mem [DecidableEq V] (P : MarkovChain V) {M : Finset V} {x : V}
    (hx : x ∈ M) : absorbingChain P M x = PMF.pure x := by
  change (if x ∈ M then PMF.pure x else P x) = PMF.pure x
  simp [hx]

/-- Evaluation of `absorbingChain` at an unmarked vertex. -/
@[simp]
theorem absorbingChain_apply_of_not_mem [DecidableEq V] (P : MarkovChain V) {M : Finset V}
    {x : V} (hx : x ∉ M) : absorbingChain P M x = P x := by
  change (if x ∈ M then PMF.pure x else P x) = P x
  simp [hx]

/-- The **interpolated Markov chain** `P(s) = (1 - s) P + s P'` for `s ∈ [0, 1]`
(`main.tex:162`, Krovi et al. 2015). -/
noncomputable def interpolatedChain [DecidableEq V] (P : MarkovChain V) (M : Finset V)
    (s : Set.Icc (0 : ℝ) 1) : MarkovChain V where
  step x :=
    ⟨fun y ↦ ENNReal.ofReal (1 - s.1) * P x y + ENNReal.ofReal s.1 * absorbingChain P M x y,
      by
        have htsum : ∑' y : V, (ENNReal.ofReal (1 - s.1) * P x y +
            ENNReal.ofReal s.1 * absorbingChain P M x y) = 1 := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            (P x).tsum_coe, (absorbingChain P M x).tsum_coe, mul_one, mul_one,
            ← ENNReal.ofReal_add (sub_nonneg.mpr s.2.2) s.2.1, sub_add_cancel,
            ENNReal.ofReal_one]
        rw [← htsum]
        exact CompleteLattice.summable.hasSum⟩

/-- Pointwise `ℝ≥0∞` transition probability of `interpolatedChain`. -/
theorem interpolatedChain_apply [DecidableEq V] (P : MarkovChain V) (M : Finset V)
    (s : Set.Icc (0 : ℝ) 1) (x y : V) :
    interpolatedChain P M s x y =
      ENNReal.ofReal (1 - s.1) * P x y + ENNReal.ofReal s.1 * absorbingChain P M x y := by
  rfl

/-- Pointwise real transition probability of `interpolatedChain`. -/
theorem interpolatedChain_apply_toReal [DecidableEq V] (P : MarkovChain V) (M : Finset V)
    (s : Set.Icc (0 : ℝ) 1) (x y : V) :
    (interpolatedChain P M s x y).toReal =
      (1 - s.1) * (P x y).toReal + s.1 * (absorbingChain P M x y).toReal := by
  rw [interpolatedChain_apply, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((P x).apply_ne_top y))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((absorbingChain P M x).apply_ne_top y)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr s.2.2), ENNReal.toReal_ofReal s.2.1]

/-- For unmarked `x ∉ M`, `P(s)` agrees with `P` at `x`. -/
theorem interpolatedChain_apply_of_not_mem [DecidableEq V] (P : MarkovChain V) {M : Finset V}
    (s : Set.Icc (0 : ℝ) 1) {x : V} (hx : x ∉ M) (y : V) :
    interpolatedChain P M s x y = P x y := by
  rw [interpolatedChain_apply, absorbingChain_apply_of_not_mem P hx, ← add_mul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr s.2.2) s.2.1, sub_add_cancel, ENNReal.ofReal_one,
    one_mul]

/-- At `s = 0`, the interpolated chain equals `P`. -/
theorem interpolatedChain_zero [DecidableEq V] (P : MarkovChain V) (M : Finset V) :
    interpolatedChain P M ⟨0, le_rfl, zero_le_one⟩ = P := by
  ext x y
  rw [interpolatedChain_apply]
  simp

/-- At `s = 1`, the interpolated chain equals the absorbing chain `P'`. -/
theorem interpolatedChain_one [DecidableEq V] (P : MarkovChain V) (M : Finset V) :
    interpolatedChain P M ⟨1, zero_le_one, le_rfl⟩ = absorbingChain P M := by
  ext x y
  rw [interpolatedChain_apply]
  simp

/-- **Definition 1 (Generalized quantum interpolated walks, `main.tex:226-229`)**:
A Markov chain `P` on `V` with marked subset `M`, a finite parameter family
`S = {s₁, ..., sᵣ} ⊆ [0, 1]`, and an independent Markov chain `Q` on `Fin r` governing
transitions between the interpolation parameters. -/
@[ext]
structure GeneralizedInterpolatedWalk (V : Type*) (r : ℕ) where
  /-- The underlying classical Markov chain `P`. -/
  baseChain : MarkovChain V
  /-- The set of marked vertices `M ⊆ V`. -/
  marked : Finset V
  /-- The finite family of interpolation parameters `s_i ∈ [0, 1]`. -/
  params : Fin r → Set.Icc (0 : ℝ) 1
  /-- The independent parameter-transition Markov chain `Q` on `Fin r`. -/
  paramChain : MarkovChain (Fin r)

/-- The `i`-th interpolated Markov chain `P(s_i)` in a generalized interpolated walk
(`main.tex:228`). -/
noncomputable def GeneralizedInterpolatedWalk.chainAt [DecidableEq V] {r : ℕ}
    (W : GeneralizedInterpolatedWalk V r) (i : Fin r) : MarkovChain V :=
  interpolatedChain W.baseChain W.marked (W.params i)

/-- **Table 1 & Remark 2 (`main.tex:250, 260`)**: Krovi's interpolated walk is the `r = 1`
special case of a generalized interpolated walk. -/
noncomputable def kroviWalk (P : MarkovChain V) (M : Finset V) (s : Set.Icc (0 : ℝ) 1) :
    GeneralizedInterpolatedWalk V 1 where
  baseChain := P
  marked := M
  params := fun _ ↦ s
  paramChain := 1

/-- **Table 1 & Remark 2 (`main.tex:251, 263-264`)**: Ambainis's interpolated walk uses the
complete-graph parameter chain `Q` with `q_{i,j} = 1 / r` (uniform distribution on `Fin r`). -/
noncomputable def ambainisWalk {r : ℕ} [NeZero r] (P : MarkovChain V) (M : Finset V)
    (params : Fin r → Set.Icc (0 : ℝ) 1) : GeneralizedInterpolatedWalk V r where
  baseChain := P
  marked := M
  params := params
  paramChain := ⟨fun _ ↦ PMF.uniformOfFintype (Fin r)⟩

/-- The uniform distribution on `Fin r` is stationary for Ambainis's parameter chain
(`main.tex:264`). -/
theorem ambainisWalk_paramChain_isStationary {r : ℕ} [NeZero r] (P : MarkovChain V)
    (M : Finset V) (params : Fin r → Set.Icc (0 : ℝ) 1) :
    (ambainisWalk P M params).paramChain.IsStationary (PMF.uniformOfFintype (Fin r)) := by
  change (PMF.uniformOfFintype (Fin r)).bind (fun _ ↦ PMF.uniformOfFintype (Fin r)) =
    PMF.uniformOfFintype (Fin r)
  exact PMF.bind_const _ _

/-- **Table 1, Remark 2 & Section 3.3 (`main.tex:252, 266, 589-592`)**: The sequential
parameter chain `Q` with `q_{i, i+1} = 1` for `i + 1 < r` (and staying at `r - 1` at the
last index), producing the ordered sequence `P(s_0), P(s_1), ..., P(s_{r-1})`. -/
noncomputable def sequentialWalk {r : ℕ} (P : MarkovChain V) (M : Finset V)
    (params : Fin r → Set.Icc (0 : ℝ) 1) : GeneralizedInterpolatedWalk V r where
  baseChain := P
  marked := M
  params := params
  paramChain := ⟨fun i ↦ PMF.pure (if h : i.1 + 1 < r then ⟨i.1 + 1, h⟩ else i)⟩

/-- Transition rule of the sequential parameter chain `Q`: `q_{i, i+1} = 1` when `i + 1 < r`
(`main.tex:252, 589-592`). -/
theorem sequentialWalk_paramChain_step {r : ℕ} (P : MarkovChain V) (M : Finset V)
    (params : Fin r → Set.Icc (0 : ℝ) 1) (i : Fin r) (hi : i.1 + 1 < r) :
    (sequentialWalk P M params).paramChain i ⟨i.1 + 1, hi⟩ = 1 := by
  change PMF.pure (if h : i.1 + 1 < r then ⟨i.1 + 1, h⟩ else i) ⟨i.1 + 1, hi⟩ = 1
  simp [hi]

/-- For `s < 1`, irreducibility of `P` is preserved by `P(s)`. -/
theorem IsIrreducible.interpolatedChain [DecidableEq V] {P : MarkovChain V}
    (hirr : IsIrreducible P) (M : Finset V) {s : Set.Icc (0 : ℝ) 1} (hs : s.1 < 1) :
    IsIrreducible (interpolatedChain P M s) := by
  intro x y
  induction hirr x y with
  | refl => exact .refl
  | tail _ hab ih =>
    refine ih.tail ?_
    rw [interpolatedChain_apply]
    intro hzero
    have h1 := (add_eq_zero.mp hzero).1
    rcases mul_eq_zero.mp h1 with h2 | h3
    · have hpos : 0 < 1 - s.1 := sub_pos.mpr hs
      exact (ENNReal.ofReal_pos.mpr hpos).ne' h2
    · exact hab h3

end MarkovDefinitions

section InterpolatedStationary

variable {V : Type*}

/-- Total stationary weight `π_M = ∑_{x ∈ M} π_x` on the marked set `M` (`main.tex:167`). -/
noncomputable def markedWeight (π : PMF V) (M : Finset V) : ℝ :=
  ∑ x ∈ M, (π x).toReal

/-- `markedWeight` is nonnegative and at most `1`. -/
theorem markedWeight_mem_Icc [Finite V] (π : PMF V) (M : Finset V) :
    markedWeight π M ∈ Set.Icc (0 : ℝ) 1 := by
  let := Fintype.ofFinite V
  constructor
  · exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  · calc markedWeight π M = ∑ x ∈ M, (π x).toReal := rfl
      _ ≤ ∑ x : V, (π x).toReal :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
      _ = 1 := Cslib.Probability.PMF.sum_toReal π

/-- Normalization denominator `Z(s) = 1 - s + s · π_M` of `π(s)` (`main.tex:167, 598`). -/
noncomputable def interpNorm (π : PMF V) (M : Finset V) (s : Set.Icc (0 : ℝ) 1) : ℝ :=
  1 - s.1 + s.1 * markedWeight π M

/-- Positivity of `interpNorm` whenever `s < 1` or `0 < markedWeight π M`. -/
theorem interpNorm_pos [Finite V] {π : PMF V} {M : Finset V} {s : Set.Icc (0 : ℝ) 1}
    (h : s.1 < 1 ∨ 0 < markedWeight π M) : 0 < interpNorm π M s := by
  unfold interpNorm
  have hM : 0 ≤ markedWeight π M := (markedWeight_mem_Icc π M).1
  rcases h with hs | hMpos
  · have : 0 < 1 - s.1 := sub_pos.mpr hs
    have : 0 ≤ s.1 * markedWeight π M := mul_nonneg s.2.1 hM
    linarith
  · by_cases hs0 : s.1 = 0
    · simp [hs0]
    · have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
      have : 0 ≤ 1 - s.1 := sub_nonneg.mpr s.2.2
      have : 0 < s.1 * markedWeight π M := mul_pos hspos hMpos
      linarith

/-- The **interpolated stationary distribution** `π(s) = ((1 - s) π + s π') / (1 - s + s π_M)`
(`main.tex:167, 598`), where `π'` restricts `π` to `M`. -/
noncomputable def interpolatedStationary [Fintype V] [DecidableEq V] (π : PMF V) (M : Finset V)
    (s : Set.Icc (0 : ℝ) 1) (hpos : 0 < interpNorm π M s) : PMF V :=
  PMF.ofFintype
    (fun x ↦ ENNReal.ofReal
      (((1 - s.1) * (π x).toReal + s.1 * (if x ∈ M then (π x).toReal else 0)) /
        interpNorm π M s))
    (by
      have hnonneg : ∀ x : V,
          0 ≤ ((1 - s.1) * (π x).toReal + s.1 * (if x ∈ M then (π x).toReal else 0)) /
            interpNorm π M s := by
        intro x
        apply div_nonneg _ hpos.le
        have h1 : 0 ≤ 1 - s.1 := sub_nonneg.mpr s.2.2
        have h2 : 0 ≤ (π x).toReal := ENNReal.toReal_nonneg
        have h3 : 0 ≤ (if x ∈ M then (π x).toReal else 0) := by split_ifs <;> positivity
        nlinarith [s.2.1]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnonneg x), ← Finset.sum_div,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Cslib.Probability.PMF.sum_toReal π, mul_one, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun x ↦ x ∈ M) = M := by
        ext x; simp
      rw [hfilt]
      change ENNReal.ofReal (interpNorm π M s / interpNorm π M s) = 1
      rw [div_self hpos.ne', ENNReal.ofReal_one])

/-- Real-valued probability mass of `interpolatedStationary` at a vertex `x`. -/
theorem interpolatedStationary_apply_toReal [Fintype V] [DecidableEq V] (π : PMF V)
    (M : Finset V) (s : Set.Icc (0 : ℝ) 1) (hpos : 0 < interpNorm π M s) (x : V) :
    (interpolatedStationary π M s hpos x).toReal =
      ((1 - s.1) * (π x).toReal + s.1 * (if x ∈ M then (π x).toReal else 0)) /
        interpNorm π M s := by
  unfold interpolatedStationary
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  apply div_nonneg _ hpos.le
  have h1 : 0 ≤ 1 - s.1 := sub_nonneg.mpr s.2.2
  have h2 : 0 ≤ (π x).toReal := ENNReal.toReal_nonneg
  have h3 : 0 ≤ (if x ∈ M then (π x).toReal else 0) := by split_ifs <;> positivity
  nlinarith [s.2.1]

/-- For marked `x ∈ M`, `π(s)_x = π_x / (1 - s + s π_M)`. -/
theorem interpolatedStationary_apply_of_mem [Fintype V] [DecidableEq V] (π : PMF V)
    {M : Finset V} (s : Set.Icc (0 : ℝ) 1) (hpos : 0 < interpNorm π M s) {x : V}
    (hx : x ∈ M) :
    (interpolatedStationary π M s hpos x).toReal = (π x).toReal / interpNorm π M s := by
  rw [interpolatedStationary_apply_toReal]
  simp only [hx, ↓reduceIte]
  ring

/-- For unmarked `x ∉ M`, `π(s)_x = (1 - s) π_x / (1 - s + s π_M)`. -/
theorem interpolatedStationary_apply_of_not_mem [Fintype V] [DecidableEq V] (π : PMF V)
    {M : Finset V} (s : Set.Icc (0 : ℝ) 1) (hpos : 0 < interpNorm π M s) {x : V}
    (hx : x ∉ M) :
    (interpolatedStationary π M s hpos x).toReal =
      (1 - s.1) * (π x).toReal / interpNorm π M s := by
  rw [interpolatedStationary_apply_toReal]
  simp only [hx, ↓reduceIte]
  ring

/-- **Krovi et al. Proposition 11 (Reversibility, `main.tex:599`)**: For any reversible Markov
chain `P` with stationary distribution `π` and any `s ∈ [0, 1]` with `interpNorm π M s > 0`,
the interpolated chain `P(s)` is reversible with respect to `π(s)`. -/
theorem isReversible_interpolatedChain [Fintype V] [DecidableEq V] {P : MarkovChain V}
    {π : PMF V} (hrev : P.IsReversible π) (M : Finset V) (s : Set.Icc (0 : ℝ) 1)
    (hpos : 0 < interpNorm π M s) :
    (interpolatedChain P M s).IsReversible (interpolatedStationary π M s hpos) := by
  intro x y
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · refine (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top ((interpolatedStationary π M s hpos).apply_ne_top x)
        ((interpolatedChain P M s x).apply_ne_top y))
      (ENNReal.mul_ne_top ((interpolatedStationary π M s hpos).apply_ne_top y)
        ((interpolatedChain P M s y).apply_ne_top x))).mp ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hbal := hrev.toReal_mul_eq x y
    by_cases hx : x ∈ M <;> by_cases hy : y ∈ M
    · rw [interpolatedStationary_apply_of_mem π s hpos hx,
        interpolatedStationary_apply_of_mem π s hpos hy,
        interpolatedChain_apply_toReal, interpolatedChain_apply_toReal,
        absorbingChain_apply_of_mem P hx, absorbingChain_apply_of_mem P hy,
        PMF.pure_apply_of_ne _ _ hxy.symm, PMF.pure_apply_of_ne _ _ hxy,
        ENNReal.toReal_zero]
      have hleft : (π x).toReal / interpNorm π M s * ((1 - s.1) * (P x y).toReal + s.1 * 0) =
          (1 - s.1) / interpNorm π M s * ((π x).toReal * (P x y).toReal) := by ring
      have hright : (π y).toReal / interpNorm π M s * ((1 - s.1) * (P y x).toReal + s.1 * 0) =
          (1 - s.1) / interpNorm π M s * ((π y).toReal * (P y x).toReal) := by ring
      rw [hleft, hright, hbal]
    · rw [interpolatedStationary_apply_of_mem π s hpos hx,
        interpolatedStationary_apply_of_not_mem π s hpos hy,
        interpolatedChain_apply_toReal, interpolatedChain_apply_of_not_mem P s hy,
        absorbingChain_apply_of_mem P hx, PMF.pure_apply_of_ne _ _ hxy.symm,
        ENNReal.toReal_zero]
      have hleft : (π x).toReal / interpNorm π M s * ((1 - s.1) * (P x y).toReal + s.1 * 0) =
          (1 - s.1) / interpNorm π M s * ((π x).toReal * (P x y).toReal) := by ring
      rw [hleft, hbal]
      ring
    · rw [interpolatedStationary_apply_of_not_mem π s hpos hx,
        interpolatedStationary_apply_of_mem π s hpos hy,
        interpolatedChain_apply_of_not_mem P s hx, interpolatedChain_apply_toReal,
        absorbingChain_apply_of_mem P hy, PMF.pure_apply_of_ne _ _ hxy,
        ENNReal.toReal_zero]
      have hleft : (1 - s.1) * (π x).toReal / interpNorm π M s * (P x y).toReal =
          (1 - s.1) / interpNorm π M s * ((π x).toReal * (P x y).toReal) := by ring
      rw [hleft, hbal]
      ring
    · rw [interpolatedStationary_apply_of_not_mem π s hpos hx,
        interpolatedStationary_apply_of_not_mem π s hpos hy,
        interpolatedChain_apply_of_not_mem P s hx, interpolatedChain_apply_of_not_mem P s hy]
      have hleft : (1 - s.1) * (π x).toReal / interpNorm π M s * (P x y).toReal =
          (1 - s.1) / interpNorm π M s * ((π x).toReal * (P x y).toReal) := by ring
      rw [hleft, hbal]
      ring

/-- **Krovi et al. Proposition 11 (Stationarity, `main.tex:599`)**: `π(s)` is stationary for
`P(s)`. -/
theorem isStationary_interpolatedChain [Fintype V] [DecidableEq V] {P : MarkovChain V}
    {π : PMF V} (hrev : P.IsReversible π) (M : Finset V) (s : Set.Icc (0 : ℝ) 1)
    (hpos : 0 < interpNorm π M s) :
    (interpolatedChain P M s).IsStationary (interpolatedStationary π M s hpos) :=
  (isReversible_interpolatedChain hrev M s hpos).isStationary

/-- **Krovi et al. Proposition 11 (Uniqueness, `main.tex:599`)**: For an irreducible reversible
Markov chain `P` and every `s ∈ [0, 1)`, `π(s)` is the unique stationary distribution of
`P(s)`. -/
theorem isStationary_unique_interpolatedChain [Fintype V] [DecidableEq V] [Nonempty V]
    {P : MarkovChain V} {π μ : PMF V} (hirr : IsIrreducible P) (hrev : P.IsReversible π)
    (M : Finset V) {s : Set.Icc (0 : ℝ) 1} (hs : s.1 < 1)
    (hμ : (interpolatedChain P M s).IsStationary μ) :
    μ = interpolatedStationary π M s (interpNorm_pos (Or.inl hs)) :=
  (hirr.interpolatedChain M hs).stationary_unique
    (isStationary_interpolatedChain hrev M s (interpNorm_pos (Or.inl hs))) hμ

/-- Exact edge-weight scaling identity for `P(s)`: for `x ≠ y`,
`π(s)_x P(s)_{x,y} = ((1 - s) / Z(s)) π_x P_{x,y}`. -/
theorem interpolatedStationary_mul_chain_of_ne [Fintype V] [DecidableEq V] (P : MarkovChain V)
    (π : PMF V) (M : Finset V) (s : Set.Icc (0 : ℝ) 1) (hpos : 0 < interpNorm π M s)
    {x y : V} (hxy : x ≠ y) :
    (interpolatedStationary π M s hpos x).toReal * (interpolatedChain P M s x y).toReal =
      (1 - s.1) / interpNorm π M s * ((π x).toReal * (P x y).toReal) := by
  by_cases hx : x ∈ M
  · rw [interpolatedStationary_apply_of_mem π s hpos hx, interpolatedChain_apply_toReal,
      absorbingChain_apply_of_mem P hx, PMF.pure_apply_of_ne _ _ hxy.symm, ENNReal.toReal_zero]
    ring
  · rw [interpolatedStationary_apply_of_not_mem π s hpos hx,
      interpolatedChain_apply_of_not_mem P s hx]
    ring

/-- Diagonal weight identity for `P(s)`:
`π(s)_x P(s)_{x,x} = ((1 - s) / Z(s)) π_x P_{x,x} + (s / Z(s)) 1_{x ∈ M} π_x`. -/
theorem interpolatedStationary_mul_chain_self [Fintype V] [DecidableEq V] (P : MarkovChain V)
    (π : PMF V) (M : Finset V) (s : Set.Icc (0 : ℝ) 1) (hpos : 0 < interpNorm π M s)
    (x : V) :
    (interpolatedStationary π M s hpos x).toReal * (interpolatedChain P M s x x).toReal =
      (1 - s.1) / interpNorm π M s * ((π x).toReal * (P x x).toReal) +
        (if x ∈ M then s.1 / interpNorm π M s * (π x).toReal else 0) := by
  by_cases hx : x ∈ M
  · rw [interpolatedStationary_apply_of_mem π s hpos hx, interpolatedChain_apply_toReal,
      absorbingChain_apply_of_mem P hx, PMF.pure_apply_self, ENNReal.toReal_one]
    simp only [hx, ↓reduceIte]
    ring
  · rw [interpolatedStationary_apply_of_not_mem π s hpos hx,
      interpolatedChain_apply_of_not_mem P s hx]
    simp only [hx, ↓reduceIte]
    ring

/-- Positive semidefiniteness (all eigenvalues in `[0, 1]`) is preserved by interpolation `P(s)`
for every `s ∈ [0, 1]` with `interpNorm π M s > 0`. -/
theorem isPositiveSemidefinite_interpolatedChain [Fintype V] [DecidableEq V]
    {P : MarkovChain V} {π : PMF V} (hpsd : IsPositiveSemidefinite P π) (M : Finset V)
    (s : Set.Icc (0 : ℝ) 1) (hpos : 0 < interpNorm π M s) :
    IsPositiveSemidefinite (interpolatedChain P M s) (interpolatedStationary π M s hpos) := by
  intro f
  have hsum :
      ∑ x : V, (interpolatedStationary π M s hpos x).toReal * f x *
          (interpolatedChain P M s).stepOp f x =
        (1 - s.1) / interpNorm π M s * (∑ x : V, (π x).toReal * f x * P.stepOp f x) +
          s.1 / interpNorm π M s * ∑ x ∈ M, (π x).toReal * f x ^ 2 := by
    simp only [stepOp_apply, Finset.mul_sum]
    have hsplit : ∀ x : V,
        ∑ y : V, (interpolatedStationary π M s hpos x).toReal * f x *
            ((interpolatedChain P M s x y).toReal * f y) =
          (1 - s.1) / interpNorm π M s *
            (∑ y : V, (π x).toReal * f x * ((P x y).toReal * f y)) +
            (if x ∈ M then s.1 / interpNorm π M s * ((π x).toReal * f x ^ 2) else 0) := by
      intro x
      rw [Finset.mul_sum]
      have hterm : ∀ y : V,
          (interpolatedStationary π M s hpos x).toReal * f x *
              ((interpolatedChain P M s x y).toReal * f y) =
            (1 - s.1) / interpNorm π M s * ((π x).toReal * f x * ((P x y).toReal * f y)) +
              (if y = x then
                (if x ∈ M then s.1 / interpNorm π M s * ((π x).toReal * f x ^ 2) else 0)
              else 0) := by
        intro y
        by_cases hyx : y = x
        · subst hyx
          have hdiag := interpolatedStationary_mul_chain_self P π M s hpos y
          have hmul :
              (interpolatedStationary π M s hpos y).toReal * f y *
                ((interpolatedChain P M s y y).toReal * f y) =
              ((interpolatedStationary π M s hpos y).toReal *
                (interpolatedChain P M s y y).toReal) * f y ^ 2 := by ring
          rw [hmul, hdiag]
          simp only [↓reduceIte]
          split_ifs <;> ring
        · have hne := interpolatedStationary_mul_chain_of_ne P π M s hpos (Ne.symm hyx)
          have hmul :
              (interpolatedStationary π M s hpos x).toReal * f x *
                ((interpolatedChain P M s x y).toReal * f y) =
              ((interpolatedStationary π M s hpos x).toReal *
                (interpolatedChain P M s x y).toReal) * (f x * f y) := by ring
          rw [hmul, hne]
          simp only [hyx, ↓reduceIte]
          ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
    · rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun x ↦ x ∈ M) = M := by ext x; simp
      rw [hfilt]
  rw [hsum]
  have h1 : 0 ≤ (1 - s.1) / interpNorm π M s := div_nonneg (sub_nonneg.mpr s.2.2) hpos.le
  have h2 : 0 ≤ ∑ x : V, (π x).toReal * f x * P.stepOp f x := hpsd f
  have h3 : 0 ≤ s.1 / interpNorm π M s := div_nonneg s.2.1 hpos.le
  have h4 : 0 ≤ ∑ x ∈ M, (π x).toReal * f x ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  positivity

end InterpolatedStationary

section DiscriminantAndStates

variable {V : Type*}

/-- The **discriminant matrix** `D(P) = √(P ∘ Pᵀ)` of a Markov chain `P` (`main.tex:133`),
with entries `D(P)_{x,y} = √(P(x, y) · P(y, x))`. -/
noncomputable def discriminantMatrix (P : MarkovChain V) : Matrix V V ℝ :=
  Matrix.of fun x y ↦ Real.sqrt ((P x y).toReal * (P y x).toReal)

/-- Entrywise formula for `discriminantMatrix`. -/
@[simp]
theorem discriminantMatrix_apply (P : MarkovChain V) (x y : V) :
    discriminantMatrix P x y = Real.sqrt ((P x y).toReal * (P y x).toReal) := by
  rfl

/-- The discriminant matrix is real symmetric (`Matrix.IsHermitian`). -/
theorem discriminantMatrix_isHermitian (P : MarkovChain V) :
    (discriminantMatrix P).IsHermitian := by
  ext x y
  simp [discriminantMatrix, mul_comm]

/-- For a reversible Markov chain `P` with stationary distribution `π`,
`D(P)_{x,y} · √π_y = √π_x · P(x, y)` (similarity `D(P) = diag(√π) P diag(√π)⁻¹`). -/
theorem discriminantMatrix_mul_sqrt_eq [Finite V] {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (x y : V) :
    discriminantMatrix P x y * Real.sqrt (π y).toReal =
      Real.sqrt (π x).toReal * (P x y).toReal := by
  let := Fintype.ofFinite V
  rw [discriminantMatrix_apply, ← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg)]
  have hbal := hrev.toReal_mul_eq x y
  have h1 : (P x y).toReal * (P y x).toReal * (π y).toReal =
      (π x).toReal * (P x y).toReal ^ 2 := by
    calc (P x y).toReal * (P y x).toReal * (π y).toReal
        = (P x y).toReal * ((π y).toReal * (P y x).toReal) := by ring
      _ = (P x y).toReal * ((π x).toReal * (P x y).toReal) := by rw [← hbal]
      _ = (π x).toReal * (P x y).toReal ^ 2 := by ring
  rw [h1, Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq ENNReal.toReal_nonneg]

/-- The **quantum stationary state** `|π⟩ = ∑_x √π_x |x⟩ ∈ ℂ^V` (`main.tex:176`). -/
noncomputable def quantumStationary (π : PMF V) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 fun x ↦ (Real.sqrt (π x).toReal : ℂ)

/-- Coordinate value of `quantumStationary`. -/
@[simp]
theorem quantumStationary_apply (π : PMF V) (x : V) :
    (quantumStationary π).ofLp x = (Real.sqrt (π x).toReal : ℂ) := by
  rfl

/-- `|π⟩` is a unit vector in `EuclideanSpace ℂ V`. -/
theorem norm_quantumStationary [Fintype V] (π : PMF V) : ‖quantumStationary π‖ = 1 := by
  have hsq : ‖quantumStationary π‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [quantumStationary_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg]
    exact Cslib.Probability.PMF.sum_toReal π
  nlinarith [norm_nonneg (quantumStationary π)]

/-- The real vector `x ↦ √π_x` is a `1`-eigenvector of `D(P)` (`main.tex:136, 170`). -/
theorem discriminantMatrix_mulVec_sqrt [Fintype V] {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) :
    discriminantMatrix P *ᵥ (fun x ↦ Real.sqrt (π x).toReal) =
      fun x ↦ Real.sqrt (π x).toReal := by
  ext x
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [discriminantMatrix_mul_sqrt_eq hrev x]
  rw [← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal (P x), mul_one]

/-- The complex discriminant matrix `(D(P)).map (↑)` fixes `|π⟩`: `D(P) |π⟩ = |π⟩`
(`main.tex:136, 170`). -/
theorem discriminantMatrix_complex_mulVec_quantumStationary [Fintype V] {P : MarkovChain V}
    {π : PMF V} (hrev : P.IsReversible π) :
    (discriminantMatrix P).map Complex.ofReal *ᵥ (quantumStationary π).ofLp =
      (quantumStationary π).ofLp := by
  ext x
  have h := congrFun (discriminantMatrix_mulVec_sqrt hrev) x
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, quantumStationary_apply] at h ⊢
  exact_mod_cast h

/-- The **unmarked stationary state** `|π̄⟩ = (1 / √(1 - π_g)) ∑_{x ≠ g} √π_x |x⟩` for a
single marked vertex `g` (`main.tex:322`). -/
noncomputable def unmarkedStationary [DecidableEq V] (π : PMF V) (g : V) :
    EuclideanSpace ℂ V :=
  WithLp.toLp 2 fun x ↦
    if x = g then 0 else (Real.sqrt ((π x).toReal / (1 - (π g).toReal)) : ℂ)

/-- Coordinate value of `unmarkedStationary`. -/
@[simp]
theorem unmarkedStationary_apply [DecidableEq V] (π : PMF V) (g x : V) :
    (unmarkedStationary π g).ofLp x =
      if x = g then 0 else (Real.sqrt ((π x).toReal / (1 - (π g).toReal)) : ℂ) := by
  rfl

/-- `|π̄⟩` is orthogonal to `|g⟩` (`main.tex:627`). -/
theorem inner_unmarkedStationary_ket [Fintype V] [DecidableEq V] (π : PMF V) (g : V) :
    inner ℂ (unmarkedStationary π g) (ket g) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hxg : x = g
  · subst hxg; simp
  · simp [ket_apply, hxg]

/-- `|π̄⟩` is a unit vector whenever `π_g < 1`. -/
theorem norm_unmarkedStationary [Fintype V] [DecidableEq V] {π : PMF V} {g : V}
    (hg : (π g).toReal < 1) : ‖unmarkedStationary π g‖ = 1 := by
  have hpos : 0 < 1 - (π g).toReal := sub_pos.mpr hg
  have hsq : ‖unmarkedStationary π g‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : V, ‖(unmarkedStationary π g).ofLp x‖ ^ 2 =
        if x = g then 0 else (π x).toReal / (1 - (π g).toReal) := by
      intro x
      rw [unmarkedStationary_apply]
      split_ifs
      · simp
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg hpos.le)]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.sum_div]
    have hsum : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬x = g), (π x).toReal = 1 - (π g).toReal := by
      have htot := Cslib.Probability.PMF.sum_toReal π
      have hsplit := Finset.add_sum_erase Finset.univ (fun x ↦ (π x).toReal) (Finset.mem_univ g)
      have hfilt : Finset.univ.filter (fun x ↦ ¬x = g) = Finset.univ.erase g := by
        ext x; simp
      rw [hfilt]
      linarith
    rw [hsum, div_self hpos.ne']
  nlinarith [norm_nonneg (unmarkedStationary π g)]

/-- The **interpolation angle** `θ(s) = arcsin √(π_g / (1 - s (1 - π_g)))` for single marked
vertex `g` (`main.tex:616, 619`). -/
noncomputable def interpAngle (π : PMF V) (g : V) (s : Set.Icc (0 : ℝ) 1) : ℝ :=
  Real.arcsin (Real.sqrt ((π g).toReal / (1 - s.1 * (1 - (π g).toReal))))

/-- Normalization denominator for single marked vertex `{g}` equals `1 - s (1 - π_g)`. -/
theorem interpNorm_singleton (π : PMF V) (g : V) (s : Set.Icc (0 : ℝ) 1) :
    interpNorm π {g} s = 1 - s.1 * (1 - (π g).toReal) := by
  unfold interpNorm markedWeight
  simp only [Finset.sum_singleton]
  ring

/-- `sin (interpAngle π g s) = √(π_g / (1 - s (1 - π_g)))`. -/
theorem sin_interpAngle {π : PMF V} {g : V} (hgpos : 0 < (π g).toReal)
    (s : Set.Icc (0 : ℝ) 1) :
    Real.sin (interpAngle π g s) =
      Real.sqrt ((π g).toReal / (1 - s.1 * (1 - (π g).toReal))) := by
  unfold interpAngle
  have hle1 : (π g).toReal ≤ 1 := Cslib.Probability.PMF.toReal_apply_le_one π g
  have hden : 0 < 1 - s.1 * (1 - (π g).toReal) := by
    have h1 : s.1 * (1 - (π g).toReal) ≤ 1 - (π g).toReal :=
      mul_le_of_le_one_left (sub_nonneg.mpr hle1) s.2.2
    linarith
  have hratio_le : (π g).toReal / (1 - s.1 * (1 - (π g).toReal)) ≤ 1 := by
    rw [div_le_one hden]
    have h1 : s.1 * (1 - (π g).toReal) ≤ 1 - (π g).toReal :=
      mul_le_of_le_one_left (sub_nonneg.mpr hle1) s.2.2
    linarith
  have hsqrt_le : Real.sqrt ((π g).toReal / (1 - s.1 * (1 - (π g).toReal))) ≤ 1 :=
    Real.sqrt_le_one.mpr hratio_le
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((π g).toReal / (1 - s.1 * (1 - (π g).toReal))) :=
    Real.sqrt_nonneg _
  exact Real.sin_arcsin (by linarith) hsqrt_le

/-- `cos (interpAngle π g s) = √((1 - s)(1 - π_g) / (1 - s (1 - π_g)))`. -/
theorem cos_interpAngle {π : PMF V} {g : V} (hgpos : 0 < (π g).toReal)
    (s : Set.Icc (0 : ℝ) 1) :
    Real.cos (interpAngle π g s) =
      Real.sqrt ((1 - s.1) * (1 - (π g).toReal) / (1 - s.1 * (1 - (π g).toReal))) := by
  unfold interpAngle
  rw [Real.cos_arcsin]
  have hle1 : (π g).toReal ≤ 1 := Cslib.Probability.PMF.toReal_apply_le_one π g
  have hden : 0 < 1 - s.1 * (1 - (π g).toReal) := by
    have h1 : s.1 * (1 - (π g).toReal) ≤ 1 - (π g).toReal :=
      mul_le_of_le_one_left (sub_nonneg.mpr hle1) s.2.2
    linarith
  rw [Real.sq_sqrt (div_nonneg hgpos.le hden.le)]
  congr 1
  field_simp [hden.ne']
  ring

/-- `interpAngle π g s` lies in `[arcsin √π_g, π / 2]`. -/
theorem interpAngle_mem_Icc {π : PMF V} {g : V} (hgpos : 0 < (π g).toReal)
    (s : Set.Icc (0 : ℝ) 1) :
    interpAngle π g s ∈ Set.Icc (Real.arcsin (Real.sqrt (π g).toReal)) (Real.pi / 2) := by
  have hle1 : (π g).toReal ≤ 1 := Cslib.Probability.PMF.toReal_apply_le_one π g
  have hden_pos : 0 < 1 - s.1 * (1 - (π g).toReal) := by
    have h1 : s.1 * (1 - (π g).toReal) ≤ 1 - (π g).toReal :=
      mul_le_of_le_one_left (sub_nonneg.mpr hle1) s.2.2
    linarith
  have hden_le : 1 - s.1 * (1 - (π g).toReal) ≤ 1 := by
    have : 0 ≤ s.1 * (1 - (π g).toReal) := mul_nonneg s.2.1 (sub_nonneg.mpr hle1)
    linarith
  constructor
  · apply Real.arcsin_le_arcsin
    apply Real.sqrt_le_sqrt
    exact le_div_self hgpos.le hden_pos hden_le
  · exact Real.arcsin_le_pi_div_two _

/-- **Exact angular decomposition of `|v₀(s)⟩ = |π(s)⟩`** (Eq. (2), `main.tex:167, 616`):
`|π(s)⟩ = cos(θ(s)) |π̄⟩ + sin(θ(s)) |g⟩`. -/
theorem quantumStationary_interpolated_eq_cos_sin [Fintype V] [DecidableEq V] {π : PMF V} {g : V}
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1)
    (s : Set.Icc (0 : ℝ) 1) (hpos : 0 < interpNorm π {g} s) :
    quantumStationary (interpolatedStationary π {g} s hpos) =
      (Real.cos (interpAngle π g s) : ℂ) • unmarkedStationary π g +
        (Real.sin (interpAngle π g s) : ℂ) • ket g := by
  ext x
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, quantumStationary_apply,
    unmarkedStationary_apply, ket_apply, cos_interpAngle hgpos s, sin_interpAngle hgpos s]
  by_cases hxg : x = g
  · subst hxg
    simp only [↓reduceIte, mul_zero, zero_add, mul_one]
    rw [interpolatedStationary_apply_of_mem π s hpos (Finset.mem_singleton_self x),
      interpNorm_singleton]
  · simp only [hxg, ↓reduceIte, mul_zero, add_zero]
    rw [interpolatedStationary_apply_of_not_mem π s hpos (by simp [hxg]),
      interpNorm_singleton, ← Complex.ofReal_mul]
    congr 1
    have h1g : 0 < 1 - (π g).toReal := sub_pos.mpr hglt
    have hden : 0 < 1 - s.1 * (1 - (π g).toReal) := by
      rw [← interpNorm_singleton]; exact hpos
    rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) h1g.le) hden.le)]
    congr 1
    field_simp [h1g.ne', hden.ne']

/-- Decomposition of `|π⟩ = cos θ₀ |π̄⟩ + sin θ₀ |g⟩` with `θ₀ = arcsin √π_g`. -/
theorem quantumStationary_eq_cos_sin [Finite V] [DecidableEq V] {π : PMF V} {g : V}
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1) :
    quantumStationary π =
      (Real.cos (Real.arcsin (Real.sqrt (π g).toReal)) : ℂ) • unmarkedStationary π g +
        (Real.sin (Real.arcsin (Real.sqrt (π g).toReal)) : ℂ) • ket g := by
  let := Fintype.ofFinite V
  let s0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hpos : 0 < interpNorm π {g} s0 := by
    rw [interpNorm_singleton]; norm_num
  have hEq : interpolatedStationary π {g} s0 hpos = π := by
    ext x
    refine (ENNReal.toReal_eq_toReal_iff'
      ((interpolatedStationary π {g} s0 hpos).apply_ne_top x) (π.apply_ne_top x)).mp ?_
    rw [interpolatedStationary_apply_toReal, interpNorm_singleton]
    simp [s0]
  have hth : interpAngle π g s0 = Real.arcsin (Real.sqrt (π g).toReal) := by
    unfold interpAngle
    simp [s0]
  have hmain := quantumStationary_interpolated_eq_cos_sin hgpos hglt s0 hpos
  rwa [hEq, hth] at hmain

/-- Inverse formula `s(θ) = (1 - π_g / sin² θ) / (1 - π_g)` (`main.tex:619`) mapping any
target angle `θ ∈ [arcsin √π_g, π / 2]` to an interpolation parameter `s(θ) ∈ [0, 1]`. -/
noncomputable def interpParamOfAngle (π : PMF V) (g : V) (θ : ℝ) : ℝ :=
  (1 - (π g).toReal / Real.sin θ ^ 2) / (1 - (π g).toReal)

/-- For every `θ ∈ [arcsin √π_g, π / 2]` (when `0 < π_g < 1`), the inverse formula produces
a valid interpolation parameter `s(θ) ∈ [0, 1]`. -/
theorem interpParamOfAngle_mem_Icc {π : PMF V} {g : V} (hgpos : 0 < (π g).toReal)
    (hglt : (π g).toReal < 1) {θ : ℝ}
    (hθlo : Real.arcsin (Real.sqrt (π g).toReal) ≤ θ) (hθhi : θ ≤ Real.pi / 2) :
    interpParamOfAngle π g θ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold interpParamOfAngle
  have h1g : 0 < 1 - (π g).toReal := sub_pos.mpr hglt
  have hsin_lo : Real.sqrt (π g).toReal ≤ Real.sin θ := by
    have h0 : -(Real.pi / 2) ≤ Real.arcsin (Real.sqrt (π g).toReal) :=
      Real.neg_pi_div_two_le_arcsin _
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two h0 hθhi hθlo
    rwa [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (π g).toReal])
      (Real.sqrt_le_one.mpr hglt.le)] at hmono
  have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le (Real.sqrt_pos.mpr hgpos) hsin_lo
  have hsq_lo : (π g).toReal ≤ Real.sin θ ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg _) hsin_lo
    rwa [Real.mul_self_sqrt hgpos.le, ← sq] at this
  have hsq_le : Real.sin θ ^ 2 ≤ 1 := by
    have hle := Real.sin_le_one θ
    nlinarith
  constructor
  · apply div_nonneg _ h1g.le
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hsin_pos)]
    exact hsq_lo
  · rw [div_le_one h1g]
    have hge : (π g).toReal ≤ (π g).toReal / Real.sin θ ^ 2 :=
      le_div_self hgpos.le (sq_pos_of_pos hsin_pos) hsq_le
    linarith

/-- Strict upper bound `s(θ) < 1` whenever `θ < π / 2`. -/
theorem interpParamOfAngle_lt_one {π : PMF V} {g : V} (hgpos : 0 < (π g).toReal)
    (hglt : (π g).toReal < 1) {θ : ℝ}
    (hθlo : Real.arcsin (Real.sqrt (π g).toReal) ≤ θ) (hθhi : θ < Real.pi / 2) :
    interpParamOfAngle π g θ < 1 := by
  unfold interpParamOfAngle
  have h1g : 0 < 1 - (π g).toReal := sub_pos.mpr hglt
  have hsin_lo : Real.sqrt (π g).toReal ≤ Real.sin θ := by
    have h0 : -(Real.pi / 2) ≤ Real.arcsin (Real.sqrt (π g).toReal) :=
      Real.neg_pi_div_two_le_arcsin _
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two h0 hθhi.le hθlo
    rwa [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (π g).toReal])
      (Real.sqrt_le_one.mpr hglt.le)] at hmono
  have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le (Real.sqrt_pos.mpr hgpos) hsin_lo
  have hsin_lt : Real.sin θ < 1 := by
    have h0 : -(Real.pi / 2) ≤ θ := le_trans (Real.neg_pi_div_two_le_arcsin _) hθlo
    have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two h0 le_rfl hθhi
    rwa [Real.sin_pi_div_two] at hlt
  have hsq_lt : Real.sin θ ^ 2 < 1 := by nlinarith
  rw [div_lt_one h1g]
  have hgt : (π g).toReal < (π g).toReal / Real.sin θ ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hsin_pos)]
    nlinarith
  linarith

/-- Round-trip identity `interpAngle π g ⟨s(θ), ...⟩ = θ` for `θ ∈ [arcsin √π_g, π / 2]`
(`main.tex:619-622`). -/
theorem interpAngle_interpParamOfAngle {π : PMF V} {g : V} (hgpos : 0 < (π g).toReal)
    (hglt : (π g).toReal < 1) {θ : ℝ}
    (hθlo : Real.arcsin (Real.sqrt (π g).toReal) ≤ θ) (hθhi : θ ≤ Real.pi / 2) :
    interpAngle π g ⟨interpParamOfAngle π g θ,
      interpParamOfAngle_mem_Icc hgpos hglt hθlo hθhi⟩ = θ := by
  unfold interpAngle interpParamOfAngle
  have h1g : 0 < 1 - (π g).toReal := sub_pos.mpr hglt
  have hsin_lo : Real.sqrt (π g).toReal ≤ Real.sin θ := by
    have h0 : -(Real.pi / 2) ≤ Real.arcsin (Real.sqrt (π g).toReal) :=
      Real.neg_pi_div_two_le_arcsin _
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two h0 hθhi hθlo
    rwa [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (π g).toReal])
      (Real.sqrt_le_one.mpr hglt.le)] at hmono
  have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le (Real.sqrt_pos.mpr hgpos) hsin_lo
  have hden : 1 - (1 - (π g).toReal / Real.sin θ ^ 2) / (1 - (π g).toReal) *
      (1 - (π g).toReal) = (π g).toReal / Real.sin θ ^ 2 := by
    field_simp [h1g.ne', hsin_pos.ne']
    ring
  rw [hden]
  have hval : (π g).toReal / ((π g).toReal / Real.sin θ ^ 2) = Real.sin θ ^ 2 := by
    field_simp [hgpos.ne', hsin_pos.ne']
  rw [hval, Real.sqrt_sq hsin_pos.le]
  exact Real.arcsin_sin (le_trans (Real.neg_pi_div_two_le_arcsin _) hθlo) hθhi

end DiscriminantAndStates

end Papers.arxiv_2209_04162
