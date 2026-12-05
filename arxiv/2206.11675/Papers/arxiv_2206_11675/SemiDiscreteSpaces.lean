module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Multiplication
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Semi-Discrete Grids, Function Spaces, Boundary Traces, and Affine Balls

This module defines the semi-discrete spatial grids, Lebesgue and Sobolev spaces, finite-difference
and weak-derivative operators, boundary traces, zero-boundary Hilbert space, and affine constraint
balls for the radiative transport coefficient inverse problem in `arXiv:2206.11675v1`.

On the prism `Ω = (-A, A)^n × (a, b)`, the horizontal variables `(x_1, ..., x_n) ∈ (-A, A)^n` are
discretized on a uniform grid of `m + 1` nodes per coordinate (`h = 2A / m`), while the vertical
variable `y ∈ (a, b)` remains continuous. Vector-valued fields with `N` Fourier-mode components are
modeled by genuine interval Sobolev classes `TauCeti.W1p` along each grid line and `L²(a, b)`
classes on interior grid lines.

## Main declarations

* `FullGridIndex`, `InteriorGridIndex`, `interiorToFullGrid`,
  `shiftGridPlus`, `shiftGridMinus`, `IsBoundaryGridIndex`,
  `rteGridStep`, `rteGridCoord`: spatial grid multi-indices and coordinates.
* `rteIntervalOpen`, `SemiDiscreteL2`, `mkSemiDiscreteL2`,
  `carlemanWeightL2`: the interior semi-discrete Hilbert space `L_N^{2,h}(Ω^h)` and
  the Carleman weight multiplier `Q ↦ Q e^{λ y}`.
* `SemiDiscreteH1`, `semiDiscreteValue`, `semiDiscreteDiffX`,
  `semiDiscreteDerivY`, `semiDiscreteH1Norm`: the semi-discrete space
  `H_N^{1,h}(Ω^h)` and its centered horizontal differences and vertical weak derivatives.
* `SemiDiscreteBoundaryTrace`, `semiDiscreteTrace`,
  `semiDiscreteBoundaryLift`: boundary data on `∂Ω^h` and its affine right-inverse lift.
* `SemiDiscreteH10`, `semiDiscreteBall`,
  `semiDiscreteClosedBall`: the zero-boundary complete real Hilbert space
  `H_{N,0}^{1,h}(Ω^h)` and the affine balls `B(R, P^h)` and `\overline{B(R, P^h)}`.

## Source correspondence

* Section 3.4, equations `(3.30)`–`(3.32)`: `FullGridIndex`, `InteriorGridIndex`,
  `IsBoundaryGridIndex`, `rteGridStep`, `rteGridCoord`.
* Section 3.4, equations `(3.400)`–`(3.41)` and Remark 3.3: `SemiDiscreteL2`, `SemiDiscreteH1`,
  `SemiDiscreteH10`, `semiDiscreteDiffX`, `semiDiscreteH1Norm`.
* Section 4, equation `(4.1)`: `semiDiscreteBall`, `semiDiscreteClosedBall`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace

namespace Papers.arxiv_2206_11675

open TauCeti

/-! ### 1. Spatial Grid Multi-Indices and Coordinates -/

/-- Multi-index `(j_1, ..., j_n) ∈ {0, ..., m}^n` indexing the full horizontal spatial grid
`Ω_1^h`. -/
abbrev FullGridIndex (n m : ℕ) : Type := Fin n → Fin (m + 1)

/-- Multi-index `(j_1, ..., j_n) ∈ {0, ..., m - 2}^n` indexing the interior horizontal spatial grid
points `{1, ..., m - 1}^n` via `interiorToFullGrid`. -/
abbrev InteriorGridIndex (n m : ℕ) : Type := Fin n → Fin (m - 1)

/-- Canonical inclusion of interior grid multi-indices into full grid multi-indices, sending each
coordinate `r ∈ {0, ..., m - 2}` to `r + 1 ∈ {1, ..., m - 1}`. -/
def interiorToFullGrid {n m : ℕ} (hm : 2 ≤ m) (j : InteriorGridIndex n m) : FullGridIndex n m :=
  fun i ↦ ⟨(j i : ℕ) + 1, by omega⟩

theorem interiorToFullGrid_def {n m : ℕ} (hm : 2 ≤ m) (j : InteriorGridIndex n m) :
    interiorToFullGrid hm j = fun i ↦ ⟨(j i : ℕ) + 1, by omega⟩ := rfl

@[simp, grind =]
theorem interiorToFullGrid_apply {n m : ℕ} (hm : 2 ≤ m) (j : InteriorGridIndex n m) (i : Fin n) :
    interiorToFullGrid hm j i = ⟨(j i : ℕ) + 1, by omega⟩ := rfl

/-- The inclusion of interior grid multi-indices into full grid multi-indices is injective. -/
theorem interiorToFullGrid_injective {n m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (interiorToFullGrid (n := n) hm) := by
  intro j₁ j₂ h
  ext i
  have hi := congrArg Fin.val (congrFun h i)
  change (j₁ i : ℕ) + 1 = (j₂ i : ℕ) + 1 at hi
  omega

/-- Forward spatial grid shift of an interior multi-index `j` in coordinate direction `k`, sending
the `k`-th full-grid coordinate `(j k) + 1` to `(j k) + 2`. -/
def shiftGridPlus {n m : ℕ} (hm : 2 ≤ m) (k : Fin n) (j : InteriorGridIndex n m) :
    FullGridIndex n m :=
  Function.update (interiorToFullGrid hm j) k ⟨(j k : ℕ) + 2, by omega⟩

theorem shiftGridPlus_def {n m : ℕ} (hm : 2 ≤ m) (k : Fin n) (j : InteriorGridIndex n m) :
    shiftGridPlus hm k j =
      Function.update (interiorToFullGrid hm j) k ⟨(j k : ℕ) + 2, by omega⟩ := rfl

@[simp, grind =]
theorem shiftGridPlus_apply_self {n m : ℕ} (hm : 2 ≤ m) (k : Fin n) (j : InteriorGridIndex n m) :
    shiftGridPlus hm k j k = ⟨(j k : ℕ) + 2, by omega⟩ := by
  simp [shiftGridPlus_def]

@[simp, grind =]
theorem shiftGridPlus_apply_of_ne {n m : ℕ} (hm : 2 ≤ m) (k : Fin n) (j : InteriorGridIndex n m)
    {i : Fin n} (hik : i ≠ k) :
    shiftGridPlus hm k j i = interiorToFullGrid hm j i := by
  simp [shiftGridPlus_def, hik]

/-- Backward spatial grid shift of an interior multi-index `j` in coordinate direction `k`, sending
the `k`-th full-grid coordinate `(j k) + 1` to `j k`. -/
def shiftGridMinus {n m : ℕ} (hm : 2 ≤ m) (k : Fin n) (j : InteriorGridIndex n m) :
    FullGridIndex n m :=
  Function.update (interiorToFullGrid hm j) k ⟨(j k : ℕ), by omega⟩

theorem shiftGridMinus_def {n m : ℕ} (hm : 2 ≤ m) (k : Fin n) (j : InteriorGridIndex n m) :
    shiftGridMinus hm k j =
      Function.update (interiorToFullGrid hm j) k ⟨(j k : ℕ), by omega⟩ := rfl

@[simp, grind =]
theorem shiftGridMinus_apply_self {n m : ℕ} (hm : 2 ≤ m) (k : Fin n) (j : InteriorGridIndex n m) :
    shiftGridMinus hm k j k = ⟨(j k : ℕ), by omega⟩ := by
  simp [shiftGridMinus_def]

@[simp, grind =]
theorem shiftGridMinus_apply_of_ne {n m : ℕ} (hm : 2 ≤ m) (k : Fin n) (j : InteriorGridIndex n m)
    {i : Fin n} (hik : i ≠ k) :
    shiftGridMinus hm k j i = interiorToFullGrid hm j i := by
  simp [shiftGridMinus_def, hik]

/-- Predicate characterizing lateral boundary multi-indices of `Ω_1^h`, namely those with at least
one coordinate equal to `0` or `m`. -/
def IsBoundaryGridIndex {n m : ℕ} (j : FullGridIndex n m) : Prop :=
  ∃ i : Fin n, (j i : ℕ) = 0 ∨ (j i : ℕ) = m

theorem isBoundaryGridIndex_def {n m : ℕ} (j : FullGridIndex n m) :
    IsBoundaryGridIndex j = (∃ i : Fin n, (j i : ℕ) = 0 ∨ (j i : ℕ) = m) := rfl

@[grind =]
theorem isBoundaryGridIndex_iff {n m : ℕ} (j : FullGridIndex n m) :
    IsBoundaryGridIndex j ↔ ∃ i : Fin n, (j i : ℕ) = 0 ∨ (j i : ℕ) = m := Iff.rfl

/-- Decidability of lateral boundary membership on the finite spatial grid. -/
instance instDecidableIsBoundaryGridIndex {n m : ℕ} (j : FullGridIndex n m) :
    Decidable (IsBoundaryGridIndex j) :=
  inferInstanceAs (Decidable (∃ i : Fin n, (j i : ℕ) = 0 ∨ (j i : ℕ) = m))

@[simp]
theorem not_isBoundaryGridIndex_interiorToFullGrid {n m : ℕ} (hm : 2 ≤ m)
    (j : InteriorGridIndex n m) :
    ¬ IsBoundaryGridIndex (interiorToFullGrid hm j) := by
  rw [isBoundaryGridIndex_iff]
  rintro ⟨i, hi | hi⟩ <;> simp only [interiorToFullGrid_apply] at hi <;> omega

/-- A full-grid multi-index is non-boundary if and only if it lies in the image of
`interiorToFullGrid`. -/
theorem not_isBoundaryGridIndex_iff {n m : ℕ} (hm : 2 ≤ m) (j : FullGridIndex n m) :
    ¬ IsBoundaryGridIndex j ↔ ∃ j₀ : InteriorGridIndex n m, j = interiorToFullGrid hm j₀ := by
  constructor
  · intro hj
    rw [isBoundaryGridIndex_iff] at hj
    push Not at hj
    refine ⟨fun i ↦ ⟨(j i : ℕ) - 1, ?_⟩, ?_⟩
    · have := (j i).isLt
      have := hj i
      omega
    · ext i
      have := (j i).isLt
      have := hj i
      simp only [interiorToFullGrid_apply]
      omega
  · rintro ⟨j₀, rfl⟩
    exact not_isBoundaryGridIndex_interiorToFullGrid hm j₀

/-- Uniform grid step size `h = 2A / m` on `[-A, A]`. -/
def rteGridStep (A : ℝ) (m : ℕ) : ℝ := 2 * A / m

theorem rteGridStep_def (A : ℝ) (m : ℕ) : rteGridStep A m = 2 * A / m := rfl

/-- Uniform grid node `x_r = -A + r h` on `[-A, A]` for `r ∈ {0, ..., m}`. -/
def rteGridCoord (A : ℝ) (m : ℕ) (r : Fin (m + 1)) : ℝ :=
  -A + (r : ℕ) * rteGridStep A m

theorem rteGridCoord_def (A : ℝ) (m : ℕ) (r : Fin (m + 1)) :
    rteGridCoord A m r = -A + (r : ℕ) * rteGridStep A m := rfl

/-- The initial grid node `r = 0` sits at `-A`. -/
@[simp, grind =]
theorem rteGridCoord_zero (A : ℝ) (m : ℕ) : rteGridCoord A m 0 = -A := by
  simp [rteGridCoord_def]

/-- For `1 ≤ m`, the final grid node `r = m` sits at `A`. -/
@[simp, grind =]
theorem rteGridCoord_last (A : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    rteGridCoord A m ⟨m, Nat.lt_succ_self m⟩ = A := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rteGridCoord_def, rteGridStep_def]
  field_simp [hm0]
  ring

/-- Consecutive grid nodes are separated by `rteGridStep A m`. -/
@[simp, grind =]
theorem rteGridCoord_succ_sub (A : ℝ) (m : ℕ) (r : Fin m) :
    rteGridCoord A m r.succ - rteGridCoord A m r.castSucc = rteGridStep A m := by
  simp only [rteGridCoord_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- Strictly interior grid nodes `0 < r < m` lie strictly inside `(-A, A)`. -/
theorem rteGridCoord_mem_Ioo {A : ℝ} {m : ℕ} (hA : 0 < A) (hm : 2 ≤ m) (r : Fin (m + 1))
    (hr0 : 0 < (r : ℕ)) (hrm : (r : ℕ) < m) :
    rteGridCoord A m r ∈ Ioo (-A) A := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℕ) := Nat.cast_pos.mpr hr0
  have hr_lt : ((r : ℕ) : ℝ) < m := Nat.cast_lt.mpr hrm
  have hstep_pos : 0 < rteGridStep A m := by
    rw [rteGridStep_def]
    positivity
  rw [mem_Ioo, rteGridCoord_def]
  constructor
  · linarith [mul_pos hr_pos hstep_pos]
  · have hmul : ((r : ℕ) : ℝ) * rteGridStep A m < (m : ℝ) * rteGridStep A m :=
      mul_lt_mul_of_pos_right hr_lt hstep_pos
    have hfull : (m : ℝ) * rteGridStep A m = 2 * A := by
      rw [rteGridStep_def, mul_div_cancel₀ _ hm_pos.ne']
    linarith

/-! ### 2. Canonical Semi-Discrete Lebesgue and Sobolev Spaces -/

/-- Open vertical interval `(a, b)` as a `TopologicalSpace.Opens ℝ`. -/
abbrev rteIntervalOpen (a b : ℝ) : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩

theorem rteIntervalOpen_def (a b : ℝ) : rteIntervalOpen a b = ⟨Ioo a b, isOpen_Ioo⟩ := rfl

@[simp, grind =]
theorem coe_rteIntervalOpen (a b : ℝ) : ((rteIntervalOpen a b : Opens ℝ) : Set ℝ) = Ioo a b := rfl

local instance instIsFiniteMeasureRteInterval (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((rteIntervalOpen a b : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-- The interior semi-discrete Hilbert space `L_N^{2,h}(Ω^h)` of `N`-component `L²(a, b)`
vector fields indexed by `InteriorGridIndex n m`, equipped with the `ℓ²` Hilbert norm across
grid points and vector components. -/
abbrev SemiDiscreteL2 (N n m : ℕ) (a b : ℝ) : Type :=
  WithLp 2 (InteriorGridIndex n m → WithLp 2 (Fin N → Lp ℝ 2 (volume.restrict (Ioo a b))))

/-- Construct an element of `SemiDiscreteL2 N n m a b` from an `L²(Ioo a b)`-integrable family of
functions `f j s : ℝ → ℝ`. -/
def mkSemiDiscreteL2 {N n m : ℕ} {a b : ℝ} (f : InteriorGridIndex n m → Fin N → ℝ → ℝ)
    (hf : ∀ j s, MemLp (f j s) 2 (volume.restrict (Ioo a b))) :
    SemiDiscreteL2 N n m a b :=
  WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun s ↦ (hf j s).toLp (f j s)

theorem mkSemiDiscreteL2_def {N n m : ℕ} {a b : ℝ}
    (f : InteriorGridIndex n m → Fin N → ℝ → ℝ)
    (hf : ∀ j s, MemLp (f j s) 2 (volume.restrict (Ioo a b))) :
    mkSemiDiscreteL2 f hf =
      WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun s ↦ (hf j s).toLp (f j s) := rfl

@[simp, grind =]
theorem mkSemiDiscreteL2_apply {N n m : ℕ} {a b : ℝ}
    (f : InteriorGridIndex n m → Fin N → ℝ → ℝ)
    (hf : ∀ j s, MemLp (f j s) 2 (volume.restrict (Ioo a b)))
    (j : InteriorGridIndex n m) (s : Fin N) :
    mkSemiDiscreteL2 f hf j s = (hf j s).toLp (f j s) := rfl

/-- Almost-everywhere evaluation of `mkSemiDiscreteL2`. -/
theorem mkSemiDiscreteL2_apply_ae {N n m : ℕ} {a b : ℝ}
    (f : InteriorGridIndex n m → Fin N → ℝ → ℝ)
    (hf : ∀ j s, MemLp (f j s) 2 (volume.restrict (Ioo a b)))
    (j : InteriorGridIndex n m) (s : Fin N) :
    (mkSemiDiscreteL2 f hf j s : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f j s :=
  (hf j s).coeFn_toLp

/-- Squared Hilbert norm expansion on `SemiDiscreteL2 N n m a b`. -/
theorem norm_sq_eq_sum {N n m : ℕ} {a b : ℝ} (Q : SemiDiscreteL2 N n m a b) :
    ‖Q‖ ^ 2 = ∑ j : InteriorGridIndex n m, ∑ s : Fin N, ‖Q j s‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]

/-- Integral expansion of the squared Hilbert norm on `SemiDiscreteL2 N n m a b`. -/
theorem norm_sq_eq_sum_integral {N n m : ℕ} {a b : ℝ} (Q : SemiDiscreteL2 N n m a b) :
    ‖Q‖ ^ 2 = ∑ j : InteriorGridIndex n m, ∑ s : Fin N, ∫ y in Ioo a b, (Q j s y) ^ 2 := by
  rw [norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq (Q j s)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [Real.norm_eq_abs, sq_abs]

/-- `L²` integrability of `y ↦ exp (lam * y) * u y` on `(a, b)` for `u ∈ L²(a, b)`. -/
theorem memLp_exp_mul (a b lam : ℝ) (u : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    MemLp (fun y ↦ Real.exp (lam * y) * u y) 2 (volume.restrict (Ioo a b)) := by
  refine MemLp.of_le ((Lp.memLp u).const_mul (max (Real.exp (lam * a)) (Real.exp (lam * b))))
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (lt_max_of_lt_left (Real.exp_pos _))]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rcases le_or_gt 0 lam with hlam | hlam
  · exact le_max_of_le_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2.le hlam))
  · exact le_max_of_le_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy.1.le hlam.le))

/-- The Carleman weight multiplier `Q ↦ (y ↦ e^{λ y} Q(y))` as a bounded linear operator on
`SemiDiscreteL2 N n m a b`. -/
def carlemanWeightL2 {N n m : ℕ} (a b lam : ℝ) :
    SemiDiscreteL2 N n m a b →L[ℝ] SemiDiscreteL2 N n m a b :=
  let M : ℝ := max (Real.exp (lam * a)) (Real.exp (lam * b))
  LinearMap.mkContinuous
    { toFun := fun Q ↦ WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun s ↦
        (memLp_exp_mul a b lam (Q j s)).toLp (fun y ↦ Real.exp (lam * y) * Q j s y)
      map_add' := fun Q₁ Q₂ ↦ by
        apply PiLp.ext; intro j; apply PiLp.ext; intro s; apply Lp.ext
        filter_upwards [(memLp_exp_mul a b lam ((Q₁ + Q₂) j s)).coeFn_toLp,
          Lp.coeFn_add ((memLp_exp_mul a b lam (Q₁ j s)).toLp _)
            ((memLp_exp_mul a b lam (Q₂ j s)).toLp _),
          (memLp_exp_mul a b lam (Q₁ j s)).coeFn_toLp,
          (memLp_exp_mul a b lam (Q₂ j s)).coeFn_toLp,
          Lp.coeFn_add (Q₁ j s) (Q₂ j s)] with y h12 hadd h1 h2 hq
        change ((memLp_exp_mul a b lam ((Q₁ + Q₂) j s)).toLp _) y =
          ((memLp_exp_mul a b lam (Q₁ j s)).toLp _ +
            (memLp_exp_mul a b lam (Q₂ j s)).toLp _) y
        rw [h12, hadd, Pi.add_apply, h1, h2]
        have hq' : ((Q₁ + Q₂) j s) y = Q₁ j s y + Q₂ j s y := hq
        rw [hq']
        ring
      map_smul' := fun c Q ↦ by
        apply PiLp.ext; intro j; apply PiLp.ext; intro s; apply Lp.ext
        filter_upwards [(memLp_exp_mul a b lam ((c • Q) j s)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_exp_mul a b lam (Q j s)).toLp _),
          (memLp_exp_mul a b lam (Q j s)).coeFn_toLp,
          Lp.coeFn_smul c (Q j s)] with y hcq hsm hq hc
        change ((memLp_exp_mul a b lam ((c • Q) j s)).toLp _) y =
          (c • (memLp_exp_mul a b lam (Q j s)).toLp _) y
        have hsm' : (c • (memLp_exp_mul a b lam (Q j s)).toLp _) y =
            c * (memLp_exp_mul a b lam (Q j s)).toLp _ y := hsm
        have hc' : ((c • Q) j s) y = c * Q j s y := hc
        rw [hcq, hsm', hq, hc']
        ring }
    M fun Q ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg (le_max_of_le_left (Real.exp_pos _).le) (norm_nonneg Q))
      rw [mul_pow, norm_sq_eq_sum_integral, norm_sq_eq_sum_integral, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        (((Lp.memLp (Q j s)).integrable_sq).const_mul _) ?_
      filter_upwards [(memLp_exp_mul a b lam (Q j s)).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with y hy hyI
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      rw [hy, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hexp : Real.exp (lam * y) ≤ M := by
        rcases le_or_gt 0 lam with hlam | hlam
        · exact le_max_of_le_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyI.2.le hlam))
        · exact le_max_of_le_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hyI.1.le hlam.le))
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp 2

theorem carlemanWeightL2_def {N n m : ℕ} (a b lam : ℝ) (Q : SemiDiscreteL2 N n m a b) :
    carlemanWeightL2 a b lam Q =
      WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun s ↦
        (memLp_exp_mul a b lam (Q j s)).toLp (fun y ↦ Real.exp (lam * y) * Q j s y) := rfl

/-- Almost everywhere on `(a, b)`, `carlemanWeightL2 a b lam Q j s` multiplies `Q j s` by
`exp (lam * y)`. -/
theorem carlemanWeightL2_apply_ae {N n m : ℕ} (a b lam : ℝ) (Q : SemiDiscreteL2 N n m a b)
    (j : InteriorGridIndex n m) (s : Fin N) :
    (carlemanWeightL2 a b lam Q j s : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun y ↦ Real.exp (lam * y) * Q j s y :=
  (memLp_exp_mul a b lam (Q j s)).coeFn_toLp

/-- Lower Carleman weight bound on `(a, b)` for `0 ≤ lam`:
`exp (2 * lam * a) * ‖Q‖ ^ 2 ≤ ‖carlemanWeightL2 a b lam Q‖ ^ 2`. -/
theorem norm_sq_carlemanWeightL2_ge_exp_mul {N n m : ℕ} {a b lam : ℝ} (hlam : 0 ≤ lam)
    (Q : SemiDiscreteL2 N n m a b) :
    Real.exp (2 * lam * a) * ‖Q‖ ^ 2 ≤ ‖carlemanWeightL2 a b lam Q‖ ^ 2 := by
  rw [norm_sq_eq_sum_integral, norm_sq_eq_sum_integral, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    ((Lp.memLp _).integrable_sq) ?_
  filter_upwards [carlemanWeightL2_apply_ae a b lam Q j s,
    ae_restrict_mem measurableSet_Ioo] with y hy hyI
  rw [hy, mul_pow, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  have hay : lam * a ≤ lam * y := mul_le_mul_of_nonneg_left hyI.1.le hlam
  push_cast
  linarith

/-- Upper Carleman weight bound on `(a, b)` for `0 ≤ lam`:
`‖carlemanWeightL2 a b lam Q‖ ^ 2 ≤ exp (2 * lam * b) * ‖Q‖ ^ 2`. -/
theorem norm_sq_carlemanWeightL2_le_exp_mul {N n m : ℕ} {a b lam : ℝ} (hlam : 0 ≤ lam)
    (Q : SemiDiscreteL2 N n m a b) :
    ‖carlemanWeightL2 a b lam Q‖ ^ 2 ≤ Real.exp (2 * lam * b) * ‖Q‖ ^ 2 := by
  rw [norm_sq_eq_sum_integral, norm_sq_eq_sum_integral, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    (((Lp.memLp (Q j s)).integrable_sq).const_mul _) ?_
  filter_upwards [carlemanWeightL2_apply_ae a b lam Q j s,
    ae_restrict_mem measurableSet_Ioo] with y hy hyI
  rw [hy, mul_pow, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  have hyb : lam * y ≤ lam * b := mul_le_mul_of_nonneg_left hyI.2.le hlam
  push_cast
  linarith

/-- The semi-discrete Sobolev space `H_N^{1,h}(Ω^h)` of `N`-component `W^{1,2}(a, b)` functions
indexed by the full spatial grid `FullGridIndex n m`. -/
abbrev SemiDiscreteH1 (N n m : ℕ) (a b : ℝ) : Type :=
  FullGridIndex n m → Fin N → W1p volume (rteIntervalOpen a b) 2

/-- Interior restriction and `L²`-value projection `SemiDiscreteH1 N n m a b →ₗ[ℝ] SemiDiscreteL2`.
-/
def semiDiscreteValue {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) :
    SemiDiscreteH1 N n m a b →ₗ[ℝ] SemiDiscreteL2 N n m a b where
  toFun Q := WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun s ↦
    W1p.value (Q (interiorToFullGrid hm j) s)
  map_add' Q₁ Q₂ := by
    ext j s
    simp only [Pi.add_apply, PiLp.add_apply, ← W1p.valueL_apply, map_add]
    rfl
  map_smul' c Q := by
    ext j s
    simp only [Pi.smul_apply, PiLp.smul_apply, RingHom.id_apply, ← W1p.valueL_apply, map_smul]
    rfl

theorem semiDiscreteValue_def {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (Q : SemiDiscreteH1 N n m a b) :
    semiDiscreteValue hm Q =
      WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun s ↦ W1p.value (Q (interiorToFullGrid hm j) s) := rfl

@[simp, grind =]
theorem semiDiscreteValue_apply {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m)
    (Q : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (s : Fin N) :
    semiDiscreteValue hm Q j s = W1p.value (Q (interiorToFullGrid hm j) s) := rfl

/-- Centered finite-difference operator in the `k`-th spatial coordinate on interior grid
lines: `((Q (j + e_k) - Q (j - e_k)) / (2h))`. -/
def semiDiscreteDiffX {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ) (k : Fin n) :
    SemiDiscreteH1 N n m a b →ₗ[ℝ] SemiDiscreteL2 N n m a b where
  toFun Q := (2 * h)⁻¹ • WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun s ↦
    W1p.value (Q (shiftGridPlus hm k j) s) - W1p.value (Q (shiftGridMinus hm k j) s)
  map_add' Q₁ Q₂ := by
    apply PiLp.ext; intro j; apply PiLp.ext; intro s
    change (2 * h)⁻¹ • (W1p.value ((Q₁ + Q₂) (shiftGridPlus hm k j) s) -
        W1p.value ((Q₁ + Q₂) (shiftGridMinus hm k j) s)) =
      (2 * h)⁻¹ • (W1p.value (Q₁ (shiftGridPlus hm k j) s) -
        W1p.value (Q₁ (shiftGridMinus hm k j) s)) +
      (2 * h)⁻¹ • (W1p.value (Q₂ (shiftGridPlus hm k j) s) -
        W1p.value (Q₂ (shiftGridMinus hm k j) s))
    simp only [Pi.add_apply, ← W1p.valueL_apply, map_add, smul_sub, smul_add]
    abel
  map_smul' c Q := by
    apply PiLp.ext; intro j; apply PiLp.ext; intro s
    change (2 * h)⁻¹ • (W1p.value ((c • Q) (shiftGridPlus hm k j) s) -
        W1p.value ((c • Q) (shiftGridMinus hm k j) s)) =
      c • ((2 * h)⁻¹ • (W1p.value (Q (shiftGridPlus hm k j) s) -
        W1p.value (Q (shiftGridMinus hm k j) s)))
    simp only [Pi.smul_apply, ← W1p.valueL_apply, map_smul, smul_sub]
    rw [smul_comm c (2 * h)⁻¹, smul_comm c (2 * h)⁻¹]

theorem semiDiscreteDiffX_def {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ) (k : Fin n)
    (Q : SemiDiscreteH1 N n m a b) :
    semiDiscreteDiffX hm h k Q =
      (2 * h)⁻¹ • WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun s ↦
        W1p.value (Q (shiftGridPlus hm k j) s) - W1p.value (Q (shiftGridMinus hm k j) s) := rfl

@[simp, grind =]
theorem semiDiscreteDiffX_apply {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ) (k : Fin n)
    (Q : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (s : Fin N) :
    semiDiscreteDiffX hm h k Q j s =
      (2 * h)⁻¹ • (W1p.value (Q (shiftGridPlus hm k j) s) -
        W1p.value (Q (shiftGridMinus hm k j) s)) := rfl

/-- Interior vertical weak-derivative operator `Q ↦ ∂_y Q` on `SemiDiscreteH1 N n m a b`. -/
def semiDiscreteDerivY {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) :
    SemiDiscreteH1 N n m a b →ₗ[ℝ] SemiDiscreteL2 N n m a b where
  toFun Q := WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun s ↦
    W1p.gradient (Q (interiorToFullGrid hm j) s)
  map_add' Q₁ Q₂ := by
    ext j s
    simp only [Pi.add_apply, PiLp.add_apply, ← W1p.gradientL_apply, map_add]
    rfl
  map_smul' c Q := by
    ext j s
    simp only [Pi.smul_apply, PiLp.smul_apply, RingHom.id_apply, ← W1p.gradientL_apply, map_smul]
    rfl

theorem semiDiscreteDerivY_def {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m)
    (Q : SemiDiscreteH1 N n m a b) :
    semiDiscreteDerivY hm Q =
      WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun s ↦
        W1p.gradient (Q (interiorToFullGrid hm j) s) := rfl

@[simp, grind =]
theorem semiDiscreteDerivY_apply {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m)
    (Q : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (s : Fin N) :
    semiDiscreteDerivY hm Q j s = W1p.gradient (Q (interiorToFullGrid hm j) s) := rfl

/-- Squared semi-discrete `H_N^{1,h}(Ω^h)` norm on `SemiDiscreteH1 N n m a b`. -/
def semiDiscreteH1NormSq {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ)
    (Q : SemiDiscreteH1 N n m a b) : ℝ :=
  ‖semiDiscreteValue hm Q‖ ^ 2 + (∑ k : Fin n, ‖semiDiscreteDiffX hm h k Q‖ ^ 2) +
    ‖semiDiscreteDerivY hm Q‖ ^ 2

theorem semiDiscreteH1NormSq_def {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ)
    (Q : SemiDiscreteH1 N n m a b) :
    semiDiscreteH1NormSq hm h Q =
      ‖semiDiscreteValue hm Q‖ ^ 2 + (∑ k : Fin n, ‖semiDiscreteDiffX hm h k Q‖ ^ 2) +
        ‖semiDiscreteDerivY hm Q‖ ^ 2 := rfl

/-- The semi-discrete `H_N^{1,h}(Ω^h)` norm `‖Q‖_{H_N^{1,h}}`. -/
def semiDiscreteH1Norm {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ)
    (Q : SemiDiscreteH1 N n m a b) : ℝ :=
  Real.sqrt (semiDiscreteH1NormSq hm h Q)

theorem semiDiscreteH1Norm_def {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ)
    (Q : SemiDiscreteH1 N n m a b) :
    semiDiscreteH1Norm hm h Q = Real.sqrt (semiDiscreteH1NormSq hm h Q) := rfl

theorem semiDiscreteH1NormSq_nonneg {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ)
    (Q : SemiDiscreteH1 N n m a b) :
    0 ≤ semiDiscreteH1NormSq hm h Q := by
  rw [semiDiscreteH1NormSq_def]
  positivity

theorem semiDiscreteH1Norm_nonneg {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ)
    (Q : SemiDiscreteH1 N n m a b) :
    0 ≤ semiDiscreteH1Norm hm h Q :=
  Real.sqrt_nonneg _

@[simp]
theorem semiDiscreteH1Norm_sq {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ)
    (Q : SemiDiscreteH1 N n m a b) :
    semiDiscreteH1Norm hm h Q ^ 2 = semiDiscreteH1NormSq hm h Q :=
  Real.sq_sqrt (semiDiscreteH1NormSq_nonneg hm h Q)

@[simp]
theorem semiDiscreteH1Norm_zero {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ) :
    semiDiscreteH1Norm hm h (0 : SemiDiscreteH1 N n m a b) = 0 := by
  simp [semiDiscreteH1Norm_def, semiDiscreteH1NormSq_def]

@[simp]
theorem semiDiscreteH1Norm_neg {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ)
    (Q : SemiDiscreteH1 N n m a b) :
    semiDiscreteH1Norm hm h (-Q) = semiDiscreteH1Norm hm h Q := by
  simp [semiDiscreteH1Norm_def, semiDiscreteH1NormSq_def]

theorem semiDiscreteH1Norm_smul {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ) (c : ℝ)
    (Q : SemiDiscreteH1 N n m a b) :
    semiDiscreteH1Norm hm h (c • Q) = |c| * semiDiscreteH1Norm hm h Q := by
  rw [semiDiscreteH1Norm_def, semiDiscreteH1NormSq_def, map_smul, map_smul]
  have hdx : ∑ k : Fin n, ‖semiDiscreteDiffX hm h k (c • Q)‖ ^ 2 =
      |c| ^ 2 * ∑ k : Fin n, ‖semiDiscreteDiffX hm h k Q‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow]
  rw [hdx, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow]
  have hsq : |c| ^ 2 * ‖semiDiscreteValue hm Q‖ ^ 2 +
        |c| ^ 2 * ∑ k : Fin n, ‖semiDiscreteDiffX hm h k Q‖ ^ 2 +
        |c| ^ 2 * ‖semiDiscreteDerivY hm Q‖ ^ 2 =
      |c| ^ 2 * semiDiscreteH1NormSq hm h Q := by
    rw [semiDiscreteH1NormSq_def]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _), ← semiDiscreteH1Norm_def]

/-- Triangle inequality for the semi-discrete `H_N^{1,h}(Ω^h)` norm. -/
theorem semiDiscreteH1Norm_add_le {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ)
    (Q₁ Q₂ : SemiDiscreteH1 N n m a b) :
    semiDiscreteH1Norm hm h (Q₁ + Q₂) ≤
      semiDiscreteH1Norm hm h Q₁ + semiDiscreteH1Norm hm h Q₂ := by
  let pack : SemiDiscreteH1 N n m a b →ₗ[ℝ]
      WithLp 2 (SemiDiscreteL2 N n m a b ×
        WithLp 2 (WithLp 2 (Fin n → SemiDiscreteL2 N n m a b) × SemiDiscreteL2 N n m a b)) :=
    { toFun := fun Q ↦ WithLp.toLp 2
        (semiDiscreteValue hm Q,
          WithLp.toLp 2 (WithLp.toLp 2 (fun k ↦ semiDiscreteDiffX hm h k Q),
            semiDiscreteDerivY hm Q))
      map_add' := fun Q₁ Q₂ ↦ by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · exact map_add (semiDiscreteValue hm) Q₁ Q₂
        · apply WithLp.ofLp_injective 2
          apply Prod.ext
          · apply PiLp.ext; intro k
            exact map_add (semiDiscreteDiffX hm h k) Q₁ Q₂
          · exact map_add (semiDiscreteDerivY hm) Q₁ Q₂
      map_smul' := fun c Q ↦ by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · exact map_smul (semiDiscreteValue hm) c Q
        · apply WithLp.ofLp_injective 2
          apply Prod.ext
          · apply PiLp.ext; intro k
            exact map_smul (semiDiscreteDiffX hm h k) c Q
          · exact map_smul (semiDiscreteDerivY hm) c Q }
  have hnorm : ∀ Q, ‖pack Q‖ = semiDiscreteH1Norm hm h Q := by
    intro Q
    rw [semiDiscreteH1Norm_def, ← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    have h1 : ‖(pack Q).fst‖ ^ 2 = ‖semiDiscreteValue hm Q‖ ^ 2 := rfl
    have h2 : ‖(pack Q).snd.fst‖ ^ 2 = ∑ k : Fin n, ‖semiDiscreteDiffX hm h k Q‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 _ _
    have h3 : ‖(pack Q).snd.snd‖ ^ 2 = ‖semiDiscreteDerivY hm Q‖ ^ 2 := rfl
    rw [h1, h2, h3, semiDiscreteH1NormSq_def, add_assoc]
  have htri := norm_add_le (pack Q₁) (pack Q₂)
  rw [← map_add, hnorm, hnorm, hnorm] at htri
  exact htri

end Papers.arxiv_2206_11675
