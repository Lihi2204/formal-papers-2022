module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasa Krejic, Natasa Krklec Jerinkic,
   Tijana Ostojic, "Spectral Projected Subgradient Method for Nonsmooth Convex Optimization
   Problems", arXiv:2203.12681, https://arxiv.org/abs/2203.12681. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.FirstOrder.BregmanIteration

import Mathlib.Analysis.PSeries

/-!
# Problem Formulation and Spectral Projected Subgradient (SPS) Algorithm

Formalization of Sections 1 and 2 of Krejic, Krklec Jerinkic, and Ostojic,
*Spectral Projected Subgradient Method for Nonsmooth Convex Optimization Problems*
(`arXiv:2203.12681v2`, August 8, 2022):

1. **Stochastic optimization problem and Sample Average Approximation (SAA)**:
   - Expected-value objective `expectedObj` (`\eqref{prob1}`), optimal value `optVal`, and
     solution set `solSet`, together with convexity, compactness, and solution-existence results.
   - Finset and prefix SAA objectives `finsetSaaObj` and `saaObj` (`\eqref{SAA}`), with convexity
     and continuity preservation.
2. **Algorithm 1: SPS (, Steps S0–S6)**:
   - Safeguarded Barzilai–Borwein spectral coefficient `spectralCoeff`, search direction `spsDir`,
     and the trajectory predicate `IsSPSTraj` capturing Steps S0–S6, with feasibility, spectral
     safeguard bounds, and step-size positivity.
3. **Step-size schedule and one-step Lyapunov inequalities**:
   - Step-size convergence `tendsto_sps_alpha_zero`, square-summability `summable_sps_alpha_sq`,
     and non-summability `not_summable_sps_alpha` (`\eqref{ss_rule}`).
   - Deterministic one-step projected subgradient quadratic inequalities `sps_one_step_sq_le_saa`
     and `sps_one_step_sq_le` (`\eqref{dod1}`, `\eqref{dod2}`), plus telescoping multi-step
     progress bounds and a concrete 2D $L_2$-regularized Hinge Loss trajectory witness.

## Main declarations

- `Papers.arxiv_2203_12681.Euc`, `Papers.arxiv_2203_12681.expectedObj`,
  `Papers.arxiv_2203_12681.optVal`, `Papers.arxiv_2203_12681.solSet`,
  `Papers.arxiv_2203_12681.finsetSaaObj`, `Papers.arxiv_2203_12681.saaObj`.
- `Papers.arxiv_2203_12681.convexOn_expectedObj`,
  `Papers.arxiv_2203_12681.convexOn_finsetSaaObj`,
  `Papers.arxiv_2203_12681.convexOn_saaObj`,
  `Papers.arxiv_2203_12681.solSet_nonempty_of_compact`.
- `Papers.arxiv_2203_12681.spectralCoeff`, `Papers.arxiv_2203_12681.spsDir`,
  `Papers.arxiv_2203_12681.IsSPSTraj`.
- `Papers.arxiv_2203_12681.tendsto_sps_alpha_zero`,
  `Papers.arxiv_2203_12681.summable_sps_alpha_sq`,
  `Papers.arxiv_2203_12681.not_summable_sps_alpha`,
  `Papers.arxiv_2203_12681.sps_one_step_sq_le_saa`,
  `Papers.arxiv_2203_12681.sps_one_step_sq_le`.

## Source correspondence

- Section 1 (`\eqref{prob1}`, `\eqref{SAA}`): `expectedObj`, `optVal`, `solSet`, `finsetSaaObj`,
  `saaObj`, `solSet_nonempty_of_compact`.
- Section 2 (, Steps S0–S6, `\eqref{ss_rule}`): `spectralCoeff`, `spsDir`,
  `IsSPSTraj`, `tendsto_sps_alpha_zero`, `summable_sps_alpha_sq`, `not_summable_sps_alpha`.
- Section 3 (`\eqref{dod1}`, `\eqref{dod2}` quadratic progress core): `sps_one_step_sq_le_saa`,
  `sps_one_step_sq_le`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace Topology
open Filter MeasureTheory

namespace Papers.arxiv_2203_12681

/-- Canonical `n`-dimensional real Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Constrained Stochastic Optimization Problem and Sample Average Approximation -/

section ProblemAndSAA

/-- Expected-value objective `f(x) = E(F(x, ξ))` with respect to probability law `P` on `ℝ^m`. -/
def expectedObj {n m : ℕ} (F : Euc n → Euc m → ℝ) (P : Measure (Euc m)) (x : Euc n) : ℝ :=
  ∫ ξ, F x ξ ∂P

/-- Definitional unfolding of `expectedObj`. -/
theorem expectedObj_def {n m : ℕ} (F : Euc n → Euc m → ℝ) (P : Measure (Euc m)) (x : Euc n) :
    expectedObj F P x = ∫ ξ, F x ξ ∂P := rfl

/-- Convexity of `expectedObj F P` on `s` when each sample function `x ↦ F x ξ` is convex on `s`
and `P`-integrable for all `x ∈ s`. -/
theorem convexOn_expectedObj {n m : ℕ} {s : Set (Euc n)} (hs : Convex ℝ s)
    (F : Euc n → Euc m → ℝ) (P : Measure (Euc m))
    (hF : ∀ ξ, ConvexOn ℝ s (fun x ↦ F x ξ))
    (hint : ∀ x ∈ s, Integrable (fun ξ ↦ F x ξ) P) :
    ConvexOn ℝ s (expectedObj F P) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ s := hs hx hy ha hb hab
  have hle : (fun ξ ↦ F (a • x + b • y) ξ) ≤ fun ξ ↦ a * F x ξ + b * F y ξ := fun ξ ↦ by
    simpa [smul_eq_mul] using (hF ξ).2 hx hy ha hb hab
  have hint_rhs : Integrable (fun ξ ↦ a * F x ξ + b * F y ξ) P :=
    ((hint x hx).const_mul a).add ((hint y hy).const_mul b)
  calc
    expectedObj F P (a • x + b • y) = ∫ ξ, F (a • x + b • y) ξ ∂P := rfl
    _ ≤ ∫ ξ, (a * F x ξ + b * F y ξ) ∂P := integral_mono (hint _ hxy) hint_rhs hle
    _ = (∫ ξ, a * F x ξ ∂P) + ∫ ξ, b * F y ξ ∂P :=
      integral_add ((hint x hx).const_mul a) ((hint y hy).const_mul b)
    _ = a * expectedObj F P x + b * expectedObj F P y := by
      simp only [expectedObj_def, integral_const_mul]

/-- Optimal objective value `f* = inf_{x ∈ Ω} f(x)`. -/
def optVal {n : ℕ} (Ω : Set (Euc n)) (f : Euc n → ℝ) : ℝ := sInf (f '' Ω)

/-- Definitional unfolding of `optVal`. -/
theorem optVal_def {n : ℕ} (Ω : Set (Euc n)) (f : Euc n → ℝ) :
    optVal Ω f = sInf (f '' Ω) := rfl

/-- Optimal solution set `X* = {x ∈ Ω | f x = optVal Ω f}`. -/
def solSet {n : ℕ} (Ω : Set (Euc n)) (f : Euc n → ℝ) : Set (Euc n) :=
  {x ∈ Ω | f x = optVal Ω f}

/-- Definitional unfolding of `solSet`. -/
theorem solSet_def {n : ℕ} (Ω : Set (Euc n)) (f : Euc n → ℝ) :
    solSet Ω f = {x ∈ Ω | f x = optVal Ω f} := rfl

/-- Membership characterization for `solSet`. -/
@[simp, grind =]
theorem mem_solSet_iff {n : ℕ} {Ω : Set (Euc n)} {f : Euc n → ℝ} {x : Euc n} :
    x ∈ solSet Ω f ↔ x ∈ Ω ∧ f x = optVal Ω f := Iff.rfl

/-- Every feasible point `x ∈ Ω` satisfies `optVal Ω f ≤ f x` when `f '' Ω` is bounded below. -/
theorem optVal_le_of_mem {n : ℕ} {Ω : Set (Euc n)} {f : Euc n → ℝ}
    (hbdd : BddBelow (f '' Ω)) {x : Euc n} (hx : x ∈ Ω) :
    optVal Ω f ≤ f x :=
  csInf_le hbdd (Set.mem_image_of_mem f hx)

/-- Every optimal solution `x ∈ solSet Ω f` satisfies `f x ≤ f y` for all `y ∈ Ω` when `f '' Ω`
is bounded below. -/
theorem le_of_mem_solSet {n : ℕ} {Ω : Set (Euc n)} {f : Euc n → ℝ}
    (hbdd : BddBelow (f '' Ω)) {x y : Euc n} (hx : x ∈ solSet Ω f) (hy : y ∈ Ω) :
    f x ≤ f y :=
  hx.2 ▸ optVal_le_of_mem hbdd hy

/-- Characterization of `solSet` membership via `IsMinOn` when `f '' Ω` is bounded below. -/
theorem mem_solSet_iff_isMinOn {n : ℕ} {Ω : Set (Euc n)} {f : Euc n → ℝ}
    (hbdd : BddBelow (f '' Ω)) {x : Euc n} :
    x ∈ solSet Ω f ↔ x ∈ Ω ∧ IsMinOn f Ω x := by
  refine ⟨fun ⟨hx, hfx⟩ ↦ ⟨hx, fun y hy ↦ hfx ▸ optVal_le_of_mem hbdd hy⟩,
    fun ⟨hx, hmin⟩ ↦ ⟨hx, le_antisymm
      (le_csInf ⟨f x, x, hx, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy))
      (optVal_le_of_mem hbdd hx)⟩⟩

/-- On a compact set `Ω`, the image of a function continuous on `Ω` is bounded below. -/
theorem bddBelow_image_of_compact {n : ℕ} {Ω : Set (Euc n)} {f : Euc n → ℝ}
    (hcomp : IsCompact Ω) (hcont : ContinuousOn f Ω) :
    BddBelow (f '' Ω) :=
  (hcomp.image_of_continuousOn hcont).bddBelow

/-- Every optimal solution `x ∈ solSet Ω f` minimizes `f` on `Ω` when `Ω` is compact and `f`
is continuous on `Ω`. -/
theorem le_of_mem_solSet_of_compact {n : ℕ} {Ω : Set (Euc n)} {f : Euc n → ℝ}
    (hcomp : IsCompact Ω) (hcont : ContinuousOn f Ω) {x y : Euc n}
    (hx : x ∈ solSet Ω f) (hy : y ∈ Ω) :
    f x ≤ f y :=
  le_of_mem_solSet (bddBelow_image_of_compact hcomp hcont) hx hy

/-- If `Ω` is nonempty and compact and `f` is continuous on `Ω`, then `solSet Ω f` is
nonempty. -/
theorem solSet_nonempty_of_compact {n : ℕ} {Ω : Set (Euc n)} {f : Euc n → ℝ}
    (hne : Ω.Nonempty) (hcomp : IsCompact Ω) (hcont : ContinuousOn f Ω) :
    (solSet Ω f).Nonempty := by
  rcases hcomp.exists_isMinOn hne hcont with ⟨x, hx, hmin⟩
  have hbdd : BddBelow (f '' Ω) := ⟨f x, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  exact ⟨x, (mem_solSet_iff_isMinOn hbdd).mpr ⟨hx, hmin⟩⟩

/-- If `Ω` is closed and `f` is continuous on `Ω`, then `solSet Ω f` is closed. -/
theorem isClosed_solSet_of_continuousOn {n : ℕ} {Ω : Set (Euc n)} {f : Euc n → ℝ}
    (hclosed : IsClosed Ω) (hcont : ContinuousOn f Ω) :
    IsClosed (solSet Ω f) := by
  have hset : solSet Ω f = Ω ∩ f ⁻¹' {optVal Ω f} := by ext x; simp
  rw [hset]
  exact hcont.preimage_isClosed_of_isClosed hclosed isClosed_singleton

/-- If `Ω` is compact and `f` is continuous on `Ω`, then `solSet Ω f` is compact. -/
theorem isCompact_solSet_of_compact {n : ℕ} {Ω : Set (Euc n)} {f : Euc n → ℝ}
    (hcomp : IsCompact Ω) (hcont : ContinuousOn f Ω) :
    IsCompact (solSet Ω f) :=
  hcomp.of_isClosed_subset
    (isClosed_solSet_of_continuousOn hcomp.isClosed hcont) (fun _ hx ↦ hx.1)

/-- Sample Average Approximation (SAA) objective indexed by a finite sample set `I : Finset ℕ`:
`f_I(x) = (|I| : ℝ)⁻¹ * ∑ i ∈ I, F x (ξ i)`. -/
def finsetSaaObj {n m : ℕ} (F : Euc n → Euc m → ℝ) (I : Finset ℕ) (ξ : ℕ → Euc m)
    (x : Euc n) : ℝ :=
  ((I.card : ℝ)⁻¹) * ∑ i ∈ I, F x (ξ i)

/-- Definitional unfolding of `finsetSaaObj`. -/
theorem finsetSaaObj_def {n m : ℕ} (F : Euc n → Euc m → ℝ) (I : Finset ℕ) (ξ : ℕ → Euc m)
    (x : Euc n) :
    finsetSaaObj F I ξ x = ((I.card : ℝ)⁻¹) * ∑ i ∈ I, F x (ξ i) := rfl

/-- Prefix Sample Average Approximation (SAA) objective over `Finset.range N`. -/
def saaObj {n m : ℕ} (F : Euc n → Euc m → ℝ) (N : ℕ) (ξ : ℕ → Euc m) (x : Euc n) : ℝ :=
  finsetSaaObj F (Finset.range N) ξ x

/-- Equivalence between `saaObj` and `finsetSaaObj` on `Finset.range N`. -/
@[simp, grind =]
theorem saaObj_eq_finsetSaaObj {n m : ℕ} (F : Euc n → Euc m → ℝ) (N : ℕ) (ξ : ℕ → Euc m)
    (x : Euc n) :
    saaObj F N ξ x = finsetSaaObj F (Finset.range N) ξ x := rfl

/-- Explicit sum formula for `saaObj`. -/
theorem saaObj_def {n m : ℕ} (F : Euc n → Euc m → ℝ) (N : ℕ) (ξ : ℕ → Euc m) (x : Euc n) :
    saaObj F N ξ x = ((N : ℝ)⁻¹) * ∑ i ∈ Finset.range N, F x (ξ i) := by
  rw [saaObj_eq_finsetSaaObj, finsetSaaObj_def, Finset.card_range]

/-- Convexity of `finsetSaaObj F I ξ` on `s` when each `x ↦ F x (ξ i)` (`i ∈ I`) is convex on
`s`. -/
theorem convexOn_finsetSaaObj {n m : ℕ} {s : Set (Euc n)} (hs : Convex ℝ s)
    (F : Euc n → Euc m → ℝ) (I : Finset ℕ) (ξ : ℕ → Euc m)
    (hF : ∀ i ∈ I, ConvexOn ℝ s (fun x ↦ F x (ξ i))) :
    ConvexOn ℝ s (finsetSaaObj F I ξ) := by
  classical
  have hsum : ConvexOn ℝ s (fun x ↦ ∑ i ∈ I, F x (ξ i)) := by
    induction I using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact convexOn_const 0 hs
    | insert a J ha ih =>
      have hhead := hF a (Finset.mem_insert_self a J)
      have htail := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
      have hadd : ConvexOn ℝ s (fun x ↦ F x (ξ a) + ∑ i ∈ J, F x (ξ i)) := hhead.add htail
      simpa only [Finset.sum_insert ha] using hadd
  exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg I.card))

/-- Convexity of `saaObj F N ξ` on `s` when each `x ↦ F x (ξ i)` (`i < N`) is convex on `s`. -/
theorem convexOn_saaObj {n m : ℕ} {s : Set (Euc n)} (hs : Convex ℝ s)
    (F : Euc n → Euc m → ℝ) (N : ℕ) (ξ : ℕ → Euc m)
    (hF : ∀ i ∈ Finset.range N, ConvexOn ℝ s (fun x ↦ F x (ξ i))) :
    ConvexOn ℝ s (saaObj F N ξ) :=
  convexOn_finsetSaaObj hs F (Finset.range N) ξ hF

/-- Continuity of `finsetSaaObj F I ξ` on `s` when each `x ↦ F x (ξ i)` (`i ∈ I`) is continuous on
`s`. -/
theorem continuousOn_finsetSaaObj {n m : ℕ} {s : Set (Euc n)}
    (F : Euc n → Euc m → ℝ) (I : Finset ℕ) (ξ : ℕ → Euc m)
    (hF : ∀ i ∈ I, ContinuousOn (fun x ↦ F x (ξ i)) s) :
    ContinuousOn (finsetSaaObj F I ξ) s := by
  classical
  have hsum : ContinuousOn (fun x ↦ ∑ i ∈ I, F x (ξ i)) s := by
    induction I using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousOn_const
    | insert a J ha ih =>
      have hhead := hF a (Finset.mem_insert_self a J)
      have htail := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
      have hadd : ContinuousOn (fun x ↦ F x (ξ a) + ∑ i ∈ J, F x (ξ i)) s := hhead.add htail
      simpa only [Finset.sum_insert ha] using hadd
  exact continuousOn_const.mul hsum

/-- Global continuity of `finsetSaaObj F I ξ` when each `x ↦ F x (ξ i)` (`i ∈ I`) is
continuous. -/
theorem continuous_finsetSaaObj {n m : ℕ}
    (F : Euc n → Euc m → ℝ) (I : Finset ℕ) (ξ : ℕ → Euc m)
    (hF : ∀ i ∈ I, Continuous (fun x ↦ F x (ξ i))) :
    Continuous (finsetSaaObj F I ξ) :=
  continuousOn_univ.mp (continuousOn_finsetSaaObj F I ξ (fun i hi ↦ (hF i hi).continuousOn))

/-- Continuity of `saaObj F N ξ` on `s` when each `x ↦ F x (ξ i)` (`i < N`) is continuous on
`s`. -/
theorem continuousOn_saaObj {n m : ℕ} {s : Set (Euc n)}
    (F : Euc n → Euc m → ℝ) (N : ℕ) (ξ : ℕ → Euc m)
    (hF : ∀ i ∈ Finset.range N, ContinuousOn (fun x ↦ F x (ξ i)) s) :
    ContinuousOn (saaObj F N ξ) s :=
  continuousOn_finsetSaaObj F (Finset.range N) ξ hF

/-- Global continuity of `saaObj F N ξ` when each `x ↦ F x (ξ i)` (`i < N`) is continuous. -/
theorem continuous_saaObj {n m : ℕ}
    (F : Euc n → Euc m → ℝ) (N : ℕ) (ξ : ℕ → Euc m)
    (hF : ∀ i ∈ Finset.range N, Continuous (fun x ↦ F x (ξ i))) :
    Continuous (saaObj F N ξ) :=
  continuous_finsetSaaObj F (Finset.range N) ξ hF

end ProblemAndSAA

/-! ### Algorithm 1: Spectral Projected Subgradient Method (SPS) -/

section SPSAlgorithm

/-- Safeguarded Barzilai–Borwein spectral coefficient:
`min zetaBar (max zetaUnder (⟪s, s⟫_ℝ / ⟪s, y⟫_ℝ))`. -/
def spectralCoeff {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (zetaUnder zetaBar : ℝ) (s y : E) : ℝ :=
  min zetaBar (max zetaUnder (⟪s, s⟫_ℝ / ⟪s, y⟫_ℝ))

/-- Definitional unfolding of `spectralCoeff`. -/
theorem spectralCoeff_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (zetaUnder zetaBar : ℝ) (s y : E) :
    spectralCoeff zetaUnder zetaBar s y =
      min zetaBar (max zetaUnder (⟪s, s⟫_ℝ / ⟪s, y⟫_ℝ)) := rfl

/-- The safeguarded spectral coefficient always lies in `[zetaUnder, zetaBar]` when
`zetaUnder ≤ zetaBar`. -/
theorem spectralCoeff_mem_Icc {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {zetaUnder zetaBar : ℝ} (hle : zetaUnder ≤ zetaBar) (s y : E) :
    spectralCoeff zetaUnder zetaBar s y ∈ Set.Icc zetaUnder zetaBar :=
  ⟨le_min hle (le_max_left _ _), min_le_left _ _⟩

/-- When the raw Barzilai–Borwein quotient `⟪s, s⟫_ℝ / ⟪s, y⟫_ℝ` already lies in
`[zetaUnder, zetaBar]`, `spectralCoeff` equals that quotient. -/
theorem spectralCoeff_eq_bb {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {zetaUnder zetaBar : ℝ} {s y : E}
    (hmem : ⟪s, s⟫_ℝ / ⟪s, y⟫_ℝ ∈ Set.Icc zetaUnder zetaBar) :
    spectralCoeff zetaUnder zetaBar s y = ⟪s, s⟫_ℝ / ⟪s, y⟫_ℝ := by
  rw [spectralCoeff_def, max_eq_right hmem.1, min_eq_right hmem.2]

/-- When `⟪s, y⟫_ℝ ≤ 0` and `0 < zetaUnder ≤ zetaBar`, `spectralCoeff` defaults to the lower
safeguard `zetaUnder`. -/
theorem spectralCoeff_eq_zetaUnder_of_nonpos {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {zetaUnder zetaBar : ℝ}
    (hpos : 0 < zetaUnder) (hle : zetaUnder ≤ zetaBar) {s y : E} (hsy : ⟪s, y⟫_ℝ ≤ 0) :
    spectralCoeff zetaUnder zetaBar s y = zetaUnder := by
  have hdiv : ⟪s, s⟫_ℝ / ⟪s, y⟫_ℝ ≤ zetaUnder :=
    (div_nonpos_of_nonneg_of_nonpos real_inner_self_nonneg hsy).trans hpos.le
  rw [spectralCoeff_def, max_eq_left hdiv, min_eq_right hle]

/-- Search direction `p_k = -zeta_k • gBar_k` in Step S1 of Algorithm SPS. -/
def spsDir {E : Type*} [AddCommGroup E] [Module ℝ E]
    (zeta : ℕ → ℝ) (gBar : ℕ → E) (k : ℕ) : E :=
  -(zeta k • gBar k)

/-- Definitional unfolding of `spsDir`. -/
theorem spsDir_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (zeta : ℕ → ℝ) (gBar : ℕ → E) (k : ℕ) :
    spsDir zeta gBar k = -(zeta k • gBar k) := rfl

/-- Trajectory predicate for Algorithm 1 (SPS), recording Steps S0–S6 on feasible set `Ω`,
stochastic integrand `F`, sample sequence `ξ`, step-size bounds `C₁, C₂`, and spectral safeguard
bounds `zetaUnder, zetaBar`. -/
structure IsSPSTraj {n m : ℕ} (Ω : Set (Euc n)) (F : Euc n → Euc m → ℝ) (ξ : ℕ → Euc m)
    (C₁ C₂ zetaUnder zetaBar : ℝ) (x : ℕ → Euc n) (alpha zeta : ℕ → ℝ)
    (gBar gNext : ℕ → Euc n) (I : ℕ → Finset ℕ) : Prop where
  omega_nonempty : Ω.Nonempty
  omega_closed : IsClosed Ω
  omega_convex : Convex ℝ Ω
  c1_pos : 0 < C₁
  c1_lt_one : C₁ < 1
  one_lt_c2 : 1 < C₂
  zetaUnder_pos : 0 < zetaUnder
  zetaUnder_le_zetaBar : zetaUnder ≤ zetaBar
  sample_nonempty : ∀ k, (I k).Nonempty
  x0_mem : x 0 ∈ Ω
  zeta0_mem : zeta 0 ∈ Set.Icc zetaUnder zetaBar
  gBar_mem : ∀ k, gBar k ∈ Optimization.hilbertSubdiff (finsetSaaObj F (I k) ξ) (x k)
  alpha_zero_nonneg : 0 ≤ alpha 0
  alpha_mem : ∀ k : ℕ, k ≥ 1 → alpha k ∈ Set.Icc (C₁ / (k : ℝ)) (C₂ / (k : ℝ))
  x_succ : ∀ k, x (k + 1) = Optimization.metricProj Ω (x k - (alpha k * zeta k) • gBar k)
  gNext_mem : ∀ k, gNext k ∈ Optimization.hilbertSubdiff (finsetSaaObj F (I k) ξ) (x (k + 1))
  zeta_succ :
    ∀ k, zeta (k + 1) = spectralCoeff zetaUnder zetaBar (x (k + 1) - x k) (gNext k - gBar k)

namespace IsSPSTraj

variable {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ} {ξ : ℕ → Euc m}
variable {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
variable {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}

/-- Step S3 written in terms of the search direction `spsDir zeta gBar k`. -/
theorem x_succ_eq_add_spsDir
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I) (k : ℕ) :
    x (k + 1) = Optimization.metricProj Ω (x k + alpha k • spsDir zeta gBar k) := by
  rw [htraj.x_succ, spsDir_def, smul_neg, ← mul_smul, ← sub_eq_add_neg]

/-- Every iterate `x k` remains in the feasible set `Ω`. -/
theorem x_mem
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I) (k : ℕ) :
    x k ∈ Ω := by
  cases k with
  | zero => exact htraj.x0_mem
  | succ k =>
    rw [htraj.x_succ]
    exact Optimization.metricProj_mem htraj.omega_nonempty htraj.omega_closed htraj.omega_convex _

/-- Every spectral coefficient `zeta k` lies in `[zetaUnder, zetaBar]`. -/
theorem zeta_mem
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I) (k : ℕ) :
    zeta k ∈ Set.Icc zetaUnder zetaBar := by
  cases k with
  | zero => exact htraj.zeta0_mem
  | succ k =>
    rw [htraj.zeta_succ]
    exact spectralCoeff_mem_Icc htraj.zetaUnder_le_zetaBar _ _

/-- Every spectral coefficient `zeta k` is strictly positive. -/
theorem zeta_pos
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I) (k : ℕ) :
    0 < zeta k :=
  lt_of_lt_of_le htraj.zetaUnder_pos (htraj.zeta_mem k).1

/-- Every step size `alpha k` is nonnegative. -/
theorem alpha_nonneg
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I) (k : ℕ) :
    0 ≤ alpha k := by
  cases k with
  | zero => exact htraj.alpha_zero_nonneg
  | succ k =>
    exact le_trans (div_nonneg htraj.c1_pos.le (Nat.cast_nonneg _))
      (htraj.alpha_mem (k + 1) (Nat.succ_pos k)).1

/-- For `k ≥ 1`, every step size `alpha k` is strictly positive. -/
theorem alpha_pos
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I)
    (k : ℕ) (hk : k ≥ 1) :
    0 < alpha k :=
  lt_of_lt_of_le (div_pos htraj.c1_pos (Nat.cast_pos.mpr hk)) (htraj.alpha_mem k hk).1

end IsSPSTraj

export IsSPSTraj (x_succ_eq_add_spsDir x_mem zeta_mem zeta_pos alpha_nonneg alpha_pos)

end SPSAlgorithm

/-! ### Step-Size Rules and One-Step Lyapunov Progress Inequalities -/

section StepSizeAndProgress

variable {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ} {ξ : ℕ → Euc m}
variable {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
variable {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}

/-- The SPS step sizes converge to `0` as `k → ∞`. -/
theorem tendsto_sps_alpha_zero
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I) :
    Tendsto alpha atTop (𝓝 0) := by
  have htop : Tendsto (fun k : ℕ ↦ C₂ / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Eventually.of_forall htraj.alpha_nonneg)
    (eventually_atTop.mpr ⟨1, fun k hk ↦ (htraj.alpha_mem k hk).2⟩)

/-- The squared SPS step sizes are summable: `∑' k, alpha k ^ 2 < ∞`. -/
theorem summable_sps_alpha_sq
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I) :
    Summable (fun k ↦ alpha k ^ 2) := by
  have hbase : Summable (fun k : ℕ ↦ C₂ ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (C₂ ^ 2))
  have hshift : Summable (fun k : ℕ ↦ alpha (k + 1) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hbase
    have hle : alpha (k + 1) ≤ C₂ / ((k + 1 : ℕ) : ℝ) :=
      (htraj.alpha_mem (k + 1) (Nat.succ_pos k)).2
    have hsq : alpha (k + 1) ^ 2 ≤ (C₂ / ((k + 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (htraj.alpha_nonneg (k + 1)) hle 2
    linarith [show (C₂ / ((k + 1 : ℕ) : ℝ)) ^ 2 = C₂ ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) by ring]
  exact (summable_nat_add_iff 1).mp hshift

/-- The SPS step sizes are not summable: `∑' k, alpha k = ∞`. -/
theorem not_summable_sps_alpha
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I) :
    ¬ Summable alpha := by
  intro hsum
  have hshift : Summable (fun k : ℕ ↦ alpha (k + 1)) := (summable_nat_add_iff 1).mpr hsum
  have hlow : Summable (fun k : ℕ ↦ C₁ / ((k + 1 : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg htraj.c1_pos.le (Nat.cast_nonneg _))
      (fun k ↦ (htraj.alpha_mem (k + 1) (Nat.succ_pos k)).1) hshift
  have hharm_shift : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 1) := by
    have hmul := hlow.mul_left C₁⁻¹
    refine hmul.congr fun k ↦ ?_
    field_simp [htraj.c1_pos.ne']
  have hlt :=
    Real.summable_one_div_nat_pow.mp ((summable_nat_add_iff 1).mp hharm_shift)
  exact lt_irrefl _ hlt

/-- Core deterministic one-step quadratic inequality for projected subgradient steps in terms of the
current SAA objective `fN`:
`‖x_next - y‖^2 ≤ ‖x - y‖^2 + 2 * α * ζ * (fN y - fN x) + α^2 * ζBar^2 * G^2`. -/
theorem sps_one_step_sq_le_saa {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Set H} {x x_next y g : H} {α ζ ζBar G : ℝ} {fN : H → ℝ}
    (hx_next : x_next = Optimization.metricProj Ω (x - (α * ζ) • g)) (hy : y ∈ Ω)
    (hα : 0 ≤ α) (hζ : 0 ≤ ζ) (hζ_le : ζ ≤ ζBar)
    (hg : g ∈ Optimization.hilbertSubdiff fN x) (hg_norm : ‖g‖ ≤ G) :
    ‖x_next - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 + 2 * α * ζ * (fN y - fN x) + α ^ 2 * ζBar ^ 2 * G ^ 2 := by
  have hproj : ‖x_next - y‖ ≤ ‖(x - y) - (α * ζ) • g‖ := by
    have hlip := (Optimization.lipschitzWith_one_metricProj Ω).dist_le_mul (x - (α * ζ) • g) y
    rw [Optimization.metricProj_eq_self hy, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      ← hx_next, show x - (α * ζ) • g - y = (x - y) - (α * ζ) • g by abel] at hlip
    exact hlip
  have hsq_proj : ‖x_next - y‖ ^ 2 ≤ ‖(x - y) - (α * ζ) • g‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hproj 2
  have hexp : ‖(x - y) - (α * ζ) • g‖ ^ 2 =
      ‖x - y‖ ^ 2 + 2 * α * ζ * ⟪g, y - x⟫_ℝ + α ^ 2 * ζ ^ 2 * ‖g‖ ^ 2 := by
    have hinner : ⟪x - y, (α * ζ) • g⟫_ℝ = -(α * ζ) * ⟪g, y - x⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_comm, show x - y = -(y - x) by abel, inner_neg_right]
      ring
    rw [norm_sub_sq_real, hinner, norm_smul, Real.norm_of_nonneg (mul_nonneg hα hζ)]
    ring
  have hsub : ⟪g, y - x⟫_ℝ ≤ fN y - fN x := by
    linarith [Optimization.mem_hilbertSubdiff_iff.mp hg y]
  have hsub_mul : 2 * α * ζ * ⟪g, y - x⟫_ℝ ≤ 2 * α * ζ * (fN y - fN x) :=
    mul_le_mul_of_nonneg_left hsub (by positivity)
  have hζ_sq : ζ ^ 2 ≤ ζBar ^ 2 := pow_le_pow_left₀ hζ hζ_le 2
  have hg_sq : ‖g‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg g) hg_norm 2
  have hquad : α ^ 2 * ζ ^ 2 * ‖g‖ ^ 2 ≤ α ^ 2 * ζBar ^ 2 * G ^ 2 := by
    have h1 : ζ ^ 2 * ‖g‖ ^ 2 ≤ ζBar ^ 2 * G ^ 2 :=
      mul_le_mul hζ_sq hg_sq (sq_nonneg ‖g‖) (sq_nonneg ζBar)
    calc
      α ^ 2 * ζ ^ 2 * ‖g‖ ^ 2 = α ^ 2 * (ζ ^ 2 * ‖g‖ ^ 2) := by ring
      _ ≤ α ^ 2 * (ζBar ^ 2 * G ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg α)
      _ = α ^ 2 * ζBar ^ 2 * G ^ 2 := by ring
  linarith

/-- Core deterministic one-step Lyapunov quadratic inequality comparing `fN` against the true
objective `f` via pointwise approximation errors `|fN y - f y| ≤ errY` and `|fN x - f x| ≤ errX`:
`‖x_next - y‖^2 ≤ ‖x - y‖^2 - 2 * α * ζ * (f x - f y) + 2 * α * ζBar * (errX + errY) +
  α^2 * ζBar^2 * G^2`. -/
theorem sps_one_step_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Set H} {x x_next y g : H} {α ζ ζBar G errX errY : ℝ}
    {fN f : H → ℝ}
    (hx_next : x_next = Optimization.metricProj Ω (x - (α * ζ) • g)) (hy : y ∈ Ω)
    (hα : 0 ≤ α) (hζ : 0 ≤ ζ) (hζ_le : ζ ≤ ζBar)
    (hg : g ∈ Optimization.hilbertSubdiff fN x) (hg_norm : ‖g‖ ≤ G)
    (herrY : |fN y - f y| ≤ errY) (herrX : |fN x - f x| ≤ errX) :
    ‖x_next - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - 2 * α * ζ * (f x - f y) + 2 * α * ζBar * (errX + errY) +
        α ^ 2 * ζBar ^ 2 * G ^ 2 := by
  have hsaa := sps_one_step_sq_le_saa hx_next hy hα hζ hζ_le hg hg_norm
  have herr_diff : fN y - fN x ≤ -(f x - f y) + (errX + errY) := by
    linarith [(abs_le.mp herrY).2, (abs_le.mp herrX).1]
  have herr_nonneg : 0 ≤ errX + errY :=
    add_nonneg ((abs_nonneg _).trans herrX) ((abs_nonneg _).trans herrY)
  have hmul1 : 2 * α * ζ * (fN y - fN x) ≤
      -2 * α * ζ * (f x - f y) + 2 * α * ζ * (errX + errY) := by
    calc
      2 * α * ζ * (fN y - fN x) ≤ 2 * α * ζ * (-(f x - f y) + (errX + errY)) :=
        mul_le_mul_of_nonneg_left herr_diff (by positivity)
      _ = -2 * α * ζ * (f x - f y) + 2 * α * ζ * (errX + errY) := by ring
  have hmul2 : 2 * α * ζ * (errX + errY) ≤ 2 * α * ζBar * (errX + errY) := by
    calc
      2 * α * ζ * (errX + errY) = 2 * α * (errX + errY) * ζ := by ring
      _ ≤ 2 * α * (errX + errY) * ζBar := mul_le_mul_of_nonneg_left hζ_le (by positivity)
      _ = 2 * α * ζBar * (errX + errY) := by ring
  linarith

/-- One-step Lyapunov quadratic inequality when `f y ≤ f x` and `ζUnder ≤ ζ`, replacing `ζ` by the
lower safeguard `ζUnder` in the descent term. -/
theorem sps_one_step_sq_le_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Set H} {x x_next y g : H} {α ζUnder ζ ζBar G errX errY : ℝ}
    {fN f : H → ℝ}
    (hx_next : x_next = Optimization.metricProj Ω (x - (α * ζ) • g)) (hy : y ∈ Ω)
    (hα : 0 ≤ α) (hζUnder : 0 ≤ ζUnder) (hζ_lo : ζUnder ≤ ζ) (hζ_hi : ζ ≤ ζBar)
    (hg : g ∈ Optimization.hilbertSubdiff fN x) (hg_norm : ‖g‖ ≤ G)
    (herrY : |fN y - f y| ≤ errY) (herrX : |fN x - f x| ≤ errX) (hfy : f y ≤ f x) :
    ‖x_next - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - 2 * α * ζUnder * (f x - f y) + 2 * α * ζBar * (errX + errY) +
        α ^ 2 * ζBar ^ 2 * G ^ 2 := by
  have hbase := sps_one_step_sq_le hx_next hy hα (le_trans hζUnder hζ_lo) hζ_hi hg hg_norm
    herrY herrX
  have hdesc : 2 * α * ζUnder * (f x - f y) ≤ 2 * α * ζ * (f x - f y) := by
    have hf : 0 ≤ f x - f y := sub_nonneg.mpr hfy
    calc
      2 * α * ζUnder * (f x - f y) = 2 * α * (f x - f y) * ζUnder := by ring
      _ ≤ 2 * α * (f x - f y) * ζ := mul_le_mul_of_nonneg_left hζ_lo (by positivity)
      _ = 2 * α * ζ * (f x - f y) := by ring
  linarith

/-- Telescoping multi-step squared-norm bound from a one-step inequality
`‖x (k + 1) - y‖^2 ≤ ‖x k - y‖^2 + d k`. -/
theorem sq_norm_add_le_of_step {H : Type*} [SeminormedAddCommGroup H]
    (x : ℕ → H) (y : H) (d : ℕ → ℝ)
    (hstep : ∀ k, ‖x (k + 1) - y‖ ^ 2 ≤ ‖x k - y‖ ^ 2 + d k) (k₀ s : ℕ) :
    ‖x (k₀ + s) - y‖ ^ 2 ≤ ‖x k₀ - y‖ ^ 2 + ∑ j ∈ Finset.range s, d (k₀ + j) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, Finset.sum_range_succ]
    linarith [hstep (k₀ + s), ih]

end StepSizeAndProgress

/-! ### Concrete Non-Degenerate Witness on a 2D Hinge Loss SVM Problem -/

section ConcreteWitness

private def svmFeasible : Set (Euc 2) := Metric.closedBall 0 1

private def svmSample (i : ℕ) : Euc 2 :=
  if Even i then (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  else (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, 0]

private def svmLoss (x w : Euc 2) : ℝ := 10 * ‖x‖ ^ 2 + max 0 (1 - ⟪x, w⟫_ℝ)

private def svmSubgrad (x w : Euc 2) : Euc 2 :=
  (20 : ℝ) • x + if ⟪x, w⟫_ℝ ≤ 1 then -w else 0

private lemma svmSubgrad_mem_hilbertSubdiff (x w : Euc 2) :
    svmSubgrad x w ∈ Optimization.hilbertSubdiff (fun z ↦ svmLoss z w) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  have hquad : 10 * ‖x‖ ^ 2 + ⟪(20 : ℝ) • x, y - x⟫_ℝ ≤ 10 * ‖y‖ ^ 2 := by
    have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      have h := norm_add_sq_real x (y - x)
      rwa [add_sub_cancel] at h
    rw [real_inner_smul_left, hnorm]
    linarith [sq_nonneg ‖y - x‖]
  have hhinge :
      max 0 (1 - ⟪x, w⟫_ℝ) + ⟪if ⟪x, w⟫_ℝ ≤ 1 then -w else 0, y - x⟫_ℝ ≤
        max 0 (1 - ⟪y, w⟫_ℝ) := by
    split_ifs with hxw
    · rw [max_eq_right (sub_nonneg.mpr hxw), inner_neg_left, inner_sub_right,
        real_inner_comm y w, real_inner_comm x w]
      linarith [le_max_right (0 : ℝ) (1 - ⟪y, w⟫_ℝ)]
    · rw [max_eq_left (by linarith), inner_zero_left, add_zero]
      exact le_max_left _ _
  simp only [svmLoss, svmSubgrad, inner_add_left]
  linarith

private noncomputable def svmStepState : ℕ → Euc 2 × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    let xk := (svmStepState k).1
    let zk := (svmStepState k).2
    let gk := svmSubgrad xk (svmSample 0)
    let xnext := Optimization.metricProj svmFeasible (xk - ((1 / ((k + 1 : ℕ) : ℝ)) * zk) • gk)
    let gnext := svmSubgrad xnext (svmSample 0)
    (xnext, spectralCoeff (1 / 10000) 10000 (xnext - xk) (gnext - gk))

/-- Non-degenerate 2D witness verifying joint satisfiability of `IsSPSTraj` on the
$L_2$-regularized Hinge Loss SVM objective over the unit Euclidean ball in `ℝ²`. -/
theorem exists_nondegenerate_spsTraj :
    ∃ (Ω : Set (Euc 2)) (F : Euc 2 → Euc 2 → ℝ) (ξ : ℕ → Euc 2)
      (C₁ C₂ zetaUnder zetaBar : ℝ) (x : ℕ → Euc 2) (alpha zeta : ℕ → ℝ)
      (gBar gNext : ℕ → Euc 2) (I : ℕ → Finset ℕ),
      IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I := by
  refine ⟨svmFeasible, svmLoss, svmSample, 1 / 100, 100, 1 / 10000, 10000,
    fun k ↦ (svmStepState k).1, fun k ↦ 1 / ((k + 1 : ℕ) : ℝ), fun k ↦ (svmStepState k).2,
    fun k ↦ svmSubgrad (svmStepState k).1 (svmSample 0),
    fun k ↦ svmSubgrad (svmStepState (k + 1)).1 (svmSample 0),
    fun _ ↦ {0}, ?_⟩
  have hfin : finsetSaaObj svmLoss ({0} : Finset ℕ) svmSample =
      fun x ↦ svmLoss x (svmSample 0) := by
    ext x
    simp [finsetSaaObj_def]
  refine ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.isClosed_closedBall,
    convex_closedBall 0 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ ⟨0, Finset.mem_singleton_self 0⟩, Metric.mem_closedBall_self zero_le_one,
    ?_, ?_, by norm_num, ?_, fun _ ↦ rfl, ?_, fun _ ↦ rfl⟩
  · dsimp only [svmStepState]
    exact ⟨by norm_num, by norm_num⟩
  · intro k
    rw [hfin]
    exact svmSubgrad_mem_hilbertSubdiff _ _
  · intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    push_cast
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ hk_pos hk1_pos]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    · rw [div_le_div_iff₀ hk1_pos hk_pos]
      nlinarith
  · intro k
    rw [hfin]
    exact svmSubgrad_mem_hilbertSubdiff _ _

end ConcreteWitness

end Papers.arxiv_2203_12681
