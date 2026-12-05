module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinícius S. Borges, Marcio Eisencraft, "A
   filtered H\'enon map", arXiv:2211.16964, https://arxiv.org/abs/2211.16964, DOI:
   https://doi.org/10.1016/j.chaos.2022.112865. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Hénon Map, FIR Feedback Filters, and the Filtered Hénon System

Formalization of Sections 1 and 2 (`lines 64–131`, `\label{ch::introducao}` and
`\label{ch::filtered_henon}`) of Vinícius S. Borges and Marcio Eisencraft,
*A filtered Hénon map* (`CSF-Vinicius-Marcio-Final.tex`,
`arXiv:2211.16964`):

1. **Euclidean planar and spatial coordinate carriers**: `planeVec`, `planeDiag`, `space3Vec`,
   coordinate projections, extensionality (`planeVec_ext`, `space3Vec_ext`), algebraic operations,
   and norm estimates (`norm_sq_planeVec`, `abs_apply_le_norm`, `norm_planeVec_le`).
2. **Benchmark parameters and classical Hénon map**: `paperAlpha` ($\alpha = 7/5$), `paperBeta`
   ($\beta = 3/10$), and `henonMap` (`\eqref{eq:henon}`) with $C^\omega$ smoothness
   (`contDiff_henonMap`).
3. **General $N_S$-tap FIR filter and BIBO stability**: `firFilter` (`\eqref{eq:FIR}`), linearity,
   finite-window and uniform $L^\infty$ bounds (`abs_firFilter_le_of_window`, `abs_firFilter_le`),
   and BIBO boundedness (`bddAbove_range_abs_firFilter`, `not_bddAbove_range_abs_of_firFilter`).
4. **Coupled $N_S$-tap filtered Hénon recurrence and shift-register representation**:
   `IsFilteredHenonRecurrence` (`\eqref{eq:henon_FIR}`), reduction to the scalar delay equation
   (`isFilteredHenonRecurrence_delay_eq`, `isFilteredHenonRecurrence_of_delay`,
   `isFilteredHenonRecurrence_iff_delay`), and equivalence with the $(N+2)$-tap shift-register
   map `filteredHenonDelayMap`.
5. **Two-coefficient 3D and reduced 2D filtered Hénon maps**: `filteredHenon3DMap`
   (`\eqref{eq:henon_FIR_2d}`), `filteredHenonMap` (`\eqref{eq:henon_FIR_2}`), $C^\omega$
   smoothness, 3D-to-2D invariant-graph reduction (`filteredHenon3DMap_two_eq_of_pos`,
   `iterate_filteredHenon3DMap_proj`, `iterate_filteredHenon3DMap_proj_of_pos`), specializations
   at $(1,0)$ and $(0,0)$, sign symmetry, and quadratic scaling semiconjugacies
   (`semiconj_sq_smul_filteredHenonMap`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2211_16964`:

* `planeVec`, `planeVec_ext`, `norm_sq_planeVec`, `abs_apply_le_norm`, `norm_planeVec_le`,
  `planeDiag`, `space3Vec`, `space3Vec_ext`.
* `paperAlpha`, `paperBeta`, `henonMap`, `contDiff_henonMap`.
* `firFilter`, `abs_firFilter_le_of_window`, `abs_firFilter_le`, `bddAbove_range_abs_firFilter`,
  `not_bddAbove_range_abs_of_firFilter`.
* `IsFilteredHenonRecurrence`, `isFilteredHenonRecurrence_delay_eq`,
  `isFilteredHenonRecurrence_of_delay`, `isFilteredHenonRecurrence_iff_delay`, `delayWindow`,
  `filteredHenonDelayMap`, `contDiff_filteredHenonDelayMap`, `filteredHenonDelayMap_delayWindow`,
  `iterate_filteredHenonDelayMap_delayWindow`, `isFilteredHenonRecurrence_of_delayMap_orbit`,
  `filteredHenonDelayMap_two`.
* `filteredHenon3DMap`, `contDiff_filteredHenon3DMap`,
  `isFilteredHenonRecurrence_two_iff_filteredHenon3DMap`, `filteredHenonMap`,
  `contDiff_filteredHenonMap`, `continuous_filteredHenonMap`, `filteredHenon3DMap_two_eq_of_pos`,
  `iterate_filteredHenon3DMap_proj`, `iterate_filteredHenon3DMap_proj_of_pos`,
  `filteredHenonMap_one_zero`, `filteredHenonMap_zero_zero`, `filteredHenonMap_neg`,
  `semiconj_sq_smul_filteredHenonMap`, `semiconj_inv_sq_smul_filteredHenonMap`,
  `semiconj_sq_smul_filteredHenonMap_div`, `semiconj_sq_smul_filteredHenonMap_zero`,
  `semiconj_inv_sq_smul_filteredHenonMap_zero`, `iterate_filteredHenonMap_zero_eq`.

## Source correspondence

* `CSF-Vinicius-Marcio-Final.tex`, Section 1
  (`\label{ch::introducao}`, `lines 64–75`):
  - Line 73 (BIBO stability of non-recursive FIR filters):
    `abs_firFilter_le_of_window`, `abs_firFilter_le`, `bddAbove_range_abs_firFilter`,
    `not_bddAbove_range_abs_of_firFilter`.
* `CSF-Vinicius-Marcio-Final.tex`, Section 2
  (`\label{ch::filtered_henon}`, `lines 77–131`):
  - `\eqref{eq:henon}` (`lines 80–88`): `henonMap`, `contDiff_henonMap`.
  - `\eqref{eq:FIR}` (`lines 90–95`): `firFilter`.
  - `\eqref{eq:henon_FIR}` (`lines 97–105`): `IsFilteredHenonRecurrence`,
    `isFilteredHenonRecurrence_delay_eq`, `isFilteredHenonRecurrence_of_delay`,
    `filteredHenonDelayMap`.
  - `\eqref{eq:henon_FIR_2d}` (`lines 109–121`): `filteredHenon3DMap`,
    `isFilteredHenonRecurrence_two_iff_filteredHenon3DMap`.
  - `\eqref{eq:henon_FIR_2}` (`lines 122–130`): `filteredHenonMap`,
    `filteredHenon3DMap_two_eq_of_pos`, `iterate_filteredHenon3DMap_proj`,
    `filteredHenonMap_one_zero`, `paperAlpha`, `paperBeta`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_16964

open scoped ContDiff

/-! ### 1. Euclidean Plane and 3-Space Coordinate API -/

section EuclideanVectors

/-- Construct a planar Euclidean vector from Cartesian coordinates `(x₁, x₂)`. -/
def planeVec (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₁, x₂]

/-- Definitional unfolding of `planeVec`. -/
lemma planeVec_def (x₁ x₂ : ℝ) :
    planeVec x₁ x₂ = WithLp.toLp 2 ![x₁, x₂] := rfl

@[simp, grind =] lemma planeVec_zero (x₁ x₂ : ℝ) : planeVec x₁ x₂ 0 = x₁ := rfl

@[simp, grind =] lemma planeVec_one (x₁ x₂ : ℝ) : planeVec x₁ x₂ 1 = x₂ := rfl

lemma planeVec_ext (x y : EuclideanSpace ℝ (Fin 2)) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> assumption

@[simp, grind =] lemma planeVec_add (x₁ x₂ y₁ y₂ : ℝ) :
    planeVec x₁ x₂ + planeVec y₁ y₂ = planeVec (x₁ + y₁) (x₂ + y₂) := by
  rw [planeVec_ext]; simp

@[simp, grind =] lemma planeVec_sub (x₁ x₂ y₁ y₂ : ℝ) :
    planeVec x₁ x₂ - planeVec y₁ y₂ = planeVec (x₁ - y₁) (x₂ - y₂) := by
  rw [planeVec_ext]; simp

@[simp, grind =] lemma planeVec_smul (c x₁ x₂ : ℝ) :
    c • planeVec x₁ x₂ = planeVec (c * x₁) (c * x₂) := by
  rw [planeVec_ext]; simp

@[simp, grind =] lemma planeVec_neg (x₁ x₂ : ℝ) :
    -planeVec x₁ x₂ = planeVec (-x₁) (-x₂) := by
  rw [planeVec_ext]; simp

@[simp, grind =] lemma planeVec_zero_zero : planeVec 0 0 = 0 := by
  rw [planeVec_ext]; simp

@[simp] lemma planeVec_eta (x : EuclideanSpace ℝ (Fin 2)) :
    planeVec (x 0) (x 1) = x := by
  rw [planeVec_ext]
  simp

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)` in Cartesian coordinates. -/
lemma norm_sq_planeVec (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Each coordinate of a finite-dimensional real Euclidean vector is bounded by its norm. -/
lemma abs_apply_le_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (i : ι) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- Triangle-inequality upper bound on the Euclidean norm of `planeVec x₁ x₂`. -/
lemma norm_planeVec_le (x₁ x₂ : ℝ) :
    ‖planeVec x₁ x₂‖ ≤ |x₁| + |x₂| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_planeVec, planeVec_zero, planeVec_one]
  have hcross : 0 ≤ 2 * |x₁| * |x₂| := by positivity
  nlinarith [sq_abs x₁, sq_abs x₂]

/-- Diagonal point `(p, p)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planeDiag (p : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec p p

/-- Definitional unfolding of `planeDiag`. -/
lemma planeDiag_def (p : ℝ) : planeDiag p = planeVec p p := rfl

@[simp, grind =] lemma planeDiag_zero (p : ℝ) : planeDiag p 0 = p := rfl

@[simp, grind =] lemma planeDiag_one (p : ℝ) : planeDiag p 1 = p := rfl

/-- Construct a 3-dimensional Euclidean vector from Cartesian coordinates `(x₁, x₂, x₃)`. -/
def space3Vec (x₁ x₂ x₃ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x₁, x₂, x₃]

/-- Definitional unfolding of `space3Vec`. -/
lemma space3Vec_def (x₁ x₂ x₃ : ℝ) :
    space3Vec x₁ x₂ x₃ = WithLp.toLp 2 ![x₁, x₂, x₃] := rfl

@[simp, grind =] lemma space3Vec_zero (x₁ x₂ x₃ : ℝ) : space3Vec x₁ x₂ x₃ 0 = x₁ := rfl

@[simp, grind =] lemma space3Vec_one (x₁ x₂ x₃ : ℝ) : space3Vec x₁ x₂ x₃ 1 = x₂ := rfl

@[simp, grind =] lemma space3Vec_two (x₁ x₂ x₃ : ℝ) : space3Vec x₁ x₂ x₃ 2 = x₃ := rfl

lemma space3Vec_ext (x y : EuclideanSpace ℝ (Fin 3)) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i <;> assumption

private lemma contDiff_planeVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {f₁ f₂ : E → ℝ} (hf₁ : ContDiff ℝ n f₁) (hf₂ : ContDiff ℝ n f₂) :
    ContDiff ℝ n (fun x ↦ planeVec (f₁ x) (f₂ x)) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i <;> simpa [planeVec]

private lemma contDiff_space3Vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {f₁ f₂ f₃ : E → ℝ} (hf₁ : ContDiff ℝ n f₁) (hf₂ : ContDiff ℝ n f₂)
    (hf₃ : ContDiff ℝ n f₃) :
    ContDiff ℝ n (fun x ↦ space3Vec (f₁ x) (f₂ x) (f₃ x)) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i <;> simpa [space3Vec]

end EuclideanVectors

/-! ### 2. Benchmark Parameters and the Classical Hénon Map -/

section ClassicalHenon

/-- Standard Hénon nonlinearity parameter `α = 1.4 = 7 / 5`. -/
noncomputable def paperAlpha : ℝ := 7 / 5

/-- Definitional unfolding of `paperAlpha`. -/
lemma paperAlpha_def : paperAlpha = 7 / 5 := rfl

/-- Standard Hénon dissipation parameter `β = 0.3 = 3 / 10`. -/
noncomputable def paperBeta : ℝ := 3 / 10

/-- Definitional unfolding of `paperBeta`. -/
lemma paperBeta_def : paperBeta = 3 / 10 := rfl

/-- Classical two-dimensional Hénon map `(x₁, x₂) ↦ (α - x₁² + β x₂, x₁)`. -/
def henonMap (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (α - (x 0) ^ 2 + β * x 1) (x 0)

/-- Definitional unfolding of `henonMap`. -/
lemma henonMap_def (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    henonMap α β x = planeVec (α - (x 0) ^ 2 + β * x 1) (x 0) := rfl

@[simp, grind =] lemma henonMap_zero (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    henonMap α β x 0 = α - (x 0) ^ 2 + β * x 1 := rfl

@[simp, grind =] lemma henonMap_one (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    henonMap α β x 1 = x 0 := rfl

/-- The classical Hénon map is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_henonMap (α β : ℝ) : ContDiff ℝ ⊤ (henonMap α β) := by
  refine contDiff_planeVec ?_ (by fun_prop)
  fun_prop

/-- The classical Hénon map is continuous. -/
theorem continuous_henonMap (α β : ℝ) : Continuous (henonMap α β) :=
  (contDiff_henonMap α β).continuous

end ClassicalHenon

/-! ### 3. General FIR Filter and BIBO Stability -/

section FIRFilter

/-- Non-recursive `N`-tap finite impulse response (FIR) filter
`x ↦ (n ↦ ∑ j : Fin N, c j * x (n - j))`. -/
def firFilter {N : ℕ} (c : Fin N → ℝ) (x : ℤ → ℝ) (n : ℤ) : ℝ :=
  ∑ j : Fin N, c j * x (n - j)

/-- Definitional unfolding of `firFilter`. -/
lemma firFilter_def {N : ℕ} (c : Fin N → ℝ) (x : ℤ → ℝ) (n : ℤ) :
    firFilter c x n = ∑ j : Fin N, c j * x (n - j) := rfl

@[simp] lemma firFilter_zero {N : ℕ} (c : Fin N → ℝ) (n : ℤ) :
    firFilter c 0 n = 0 := by
  simp [firFilter_def]

@[simp] lemma firFilter_add {N : ℕ} (c : Fin N → ℝ) (x y : ℤ → ℝ) (n : ℤ) :
    firFilter c (x + y) n = firFilter c x n + firFilter c y n := by
  simp only [firFilter_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp] lemma firFilter_sub {N : ℕ} (c : Fin N → ℝ) (x y : ℤ → ℝ) (n : ℤ) :
    firFilter c (x - y) n = firFilter c x n - firFilter c y n := by
  simp only [firFilter_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

@[simp] lemma firFilter_neg {N : ℕ} (c : Fin N → ℝ) (x : ℤ → ℝ) (n : ℤ) :
    firFilter c (-x) n = -firFilter c x n := by
  simp only [firFilter_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

@[simp] lemma firFilter_smul {N : ℕ} (c : Fin N → ℝ) (a : ℝ) (x : ℤ → ℝ) (n : ℤ) :
    firFilter c (a • x) n = a * firFilter c x n := by
  simp only [firFilter_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Two-tap expansion of `firFilter`. -/
lemma firFilter_two (c : Fin 2 → ℝ) (x : ℤ → ℝ) (n : ℤ) :
    firFilter c x n = c 0 * x n + c 1 * x (n - 1) := by
  simp [firFilter_def, Fin.sum_univ_two]

/-- Finite-window BIBO bound for `firFilter`: an `ℓ^∞` bound `M` on the `N` inputs
`x (n - j)` yields `|firFilter c x n| ≤ (∑ j, |c j|) * M`. -/
theorem abs_firFilter_le_of_window {N : ℕ} (c : Fin N → ℝ) {x : ℤ → ℝ} {n : ℤ} {M : ℝ}
    (hx : ∀ j : Fin N, |x (n - j)| ≤ M) :
    |firFilter c x n| ≤ (∑ j : Fin N, |c j|) * M := by
  rw [firFilter_def]
  calc
    |∑ j : Fin N, c j * x (n - j)|
      ≤ ∑ j : Fin N, |c j * x (n - j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, |c j| * |x (n - j)| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin N, |c j| * M :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx j) (abs_nonneg (c j))
    _ = (∑ j : Fin N, |c j|) * M := (Finset.sum_mul _ _ _).symm

/-- Global `ℓ^∞` BIBO bound for `firFilter`: if `|x k| ≤ M` for all `k : ℤ`, then
`|firFilter c x n| ≤ (∑ j, |c j|) * M` for all `n : ℤ`. -/
theorem abs_firFilter_le {N : ℕ} (c : Fin N → ℝ) {x : ℤ → ℝ} {M : ℝ}
    (hx : ∀ k : ℤ, |x k| ≤ M) :
    ∀ n : ℤ, |firFilter c x n| ≤ (∑ j : Fin N, |c j|) * M :=
  fun n ↦ abs_firFilter_le_of_window c fun j ↦ hx (n - j)

/-- Bounded-input bounded-output (BIBO) stability of any non-recursive FIR filter: boundedness of
`fun k ↦ |x k|` implies boundedness of `fun n ↦ |firFilter c x n|`. -/
theorem bddAbove_range_abs_firFilter {N : ℕ} (c : Fin N → ℝ) {x : ℤ → ℝ}
    (hx : BddAbove (Set.range (fun k ↦ |x k|))) :
    BddAbove (Set.range (fun n ↦ |firFilter c x n|)) := by
  obtain ⟨M, hM⟩ := hx
  refine ⟨(∑ j : Fin N, |c j|) * M, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact abs_firFilter_le c (fun k ↦ hM ⟨k, rfl⟩) n

/-- Contrapositive of BIBO stability: if the FIR output sequence is unbounded, then the input
sequence `x` must be unbounded. -/
theorem not_bddAbove_range_abs_of_firFilter {N : ℕ} (c : Fin N → ℝ) {x : ℤ → ℝ}
    (h : ¬ BddAbove (Set.range (fun n ↦ |firFilter c x n|))) :
    ¬ BddAbove (Set.range (fun k ↦ |x k|)) :=
  mt (bddAbove_range_abs_firFilter c) h

end FIRFilter

/-! ### 4. Coupled `N`-Tap Filtered Hénon Recurrence and Shift-Register Map -/

section CoupledRecurrence

/-- Coupled three-variable recurrence for the Hénon map with an `N`-tap FIR filter `c` in its
feedback loop over `n : ℤ`. -/
def IsFilteredHenonRecurrence (α β : ℝ) {N : ℕ} (c : Fin N → ℝ)
    (x₁ x₂ x₃ : ℤ → ℝ) : Prop :=
  ∀ n : ℤ,
    x₁ (n + 1) = α - (x₃ n) ^ 2 + β * x₂ n ∧
    x₂ (n + 1) = x₁ n ∧
    x₃ (n + 1) = ∑ j : Fin N, c j * x₁ (n + 1 - j)

/-- Definitional unfolding of `IsFilteredHenonRecurrence`. -/
lemma isFilteredHenonRecurrence_def (α β : ℝ) {N : ℕ} (c : Fin N → ℝ)
    (x₁ x₂ x₃ : ℤ → ℝ) :
    IsFilteredHenonRecurrence α β c x₁ x₂ x₃ ↔
      ∀ n : ℤ,
        x₁ (n + 1) = α - (x₃ n) ^ 2 + β * x₂ n ∧
        x₂ (n + 1) = x₁ n ∧
        x₃ (n + 1) = ∑ j : Fin N, c j * x₁ (n + 1 - j) := Iff.rfl

@[simp, grind =] lemma isFilteredHenonRecurrence_iff (α β : ℝ) {N : ℕ} (c : Fin N → ℝ)
    (x₁ x₂ x₃ : ℤ → ℝ) :
    IsFilteredHenonRecurrence α β c x₁ x₂ x₃ ↔
      ∀ n : ℤ,
        x₁ (n + 1) = α - (x₃ n) ^ 2 + β * x₂ n ∧
        x₂ (n + 1) = x₁ n ∧
        x₃ (n + 1) = firFilter c x₁ (n + 1) := Iff.rfl

/-- Reduction of any coupled filtered Hénon recurrence to the scalar delay recurrence on `x₁`. -/
theorem isFilteredHenonRecurrence_delay_eq {α β : ℝ} {N : ℕ} {c : Fin N → ℝ}
    {x₁ x₂ x₃ : ℤ → ℝ} (h : IsFilteredHenonRecurrence α β c x₁ x₂ x₃) (n : ℤ) :
    x₃ n = firFilter c x₁ n ∧
    x₂ (n + 1) = x₁ n ∧
    x₁ (n + 1) = α - (firFilter c x₁ n) ^ 2 + β * x₁ (n - 1) := by
  have hprev := (isFilteredHenonRecurrence_def α β c x₁ x₂ x₃).1 h (n - 1)
  have hcur := (isFilteredHenonRecurrence_def α β c x₁ x₂ x₃).1 h n
  have hx₃ : x₃ n = firFilter c x₁ n := by
    have h3 := hprev.2.2
    rw [sub_add_cancel] at h3
    exact h3
  have hx₂ : x₂ n = x₁ (n - 1) := by
    have h2 := hprev.2.1
    rw [sub_add_cancel] at h2
    exact h2
  refine ⟨hx₃, hcur.2.1, ?_⟩
  rw [hcur.1, hx₃, hx₂]

/-- Reconstruction of a coupled filtered Hénon recurrence from any scalar delay solution `x₁`. -/
theorem isFilteredHenonRecurrence_of_delay {α β : ℝ} {N : ℕ} {c : Fin N → ℝ}
    {x₁ : ℤ → ℝ}
    (hx₁ : ∀ n : ℤ, x₁ (n + 1) = α - (firFilter c x₁ n) ^ 2 + β * x₁ (n - 1)) :
    IsFilteredHenonRecurrence α β c x₁ (fun n ↦ x₁ (n - 1)) (firFilter c x₁) := by
  intro n
  refine ⟨hx₁ n, ?_, rfl⟩
  simp [add_sub_cancel_right]

/-- Full equivalence between a coupled filtered Hénon recurrence `(x₁, x₂, x₃)` and the scalar
delay equation for `x₁` together with the explicit delay formulas for `x₂` and `x₃`. -/
theorem isFilteredHenonRecurrence_iff_delay {α β : ℝ} {N : ℕ} {c : Fin N → ℝ}
    {x₁ x₂ x₃ : ℤ → ℝ} :
    IsFilteredHenonRecurrence α β c x₁ x₂ x₃ ↔
      (∀ n : ℤ, x₁ (n + 1) = α - (firFilter c x₁ n) ^ 2 + β * x₁ (n - 1)) ∧
      (∀ n : ℤ, x₂ n = x₁ (n - 1)) ∧
      (∀ n : ℤ, x₃ n = firFilter c x₁ n) := by
  constructor
  · intro h
    refine ⟨fun n ↦ (isFilteredHenonRecurrence_delay_eq h n).2.2, fun n ↦ ?_,
      fun n ↦ (isFilteredHenonRecurrence_delay_eq h n).1⟩
    simpa [sub_add_cancel] using (isFilteredHenonRecurrence_delay_eq h (n - 1)).2.1
  · rintro ⟨h₁, h₂, h₃⟩ n
    refine ⟨?_, ?_, ?_⟩
    · rw [h₃ n, h₂ n, h₁ n]
    · simp [h₂ (n + 1)]
    · exact h₃ (n + 1)

/-- Delay window `(x₁ n, x₁ (n - 1), ..., x₁ (n - (N + 1)))` of length `N + 2` at time `n : ℤ`. -/
def delayWindow (N : ℕ) (x₁ : ℤ → ℝ) (n : ℤ) : Fin (N + 2) → ℝ :=
  fun j ↦ x₁ (n - j)

/-- Definitional unfolding of `delayWindow`. -/
lemma delayWindow_def (N : ℕ) (x₁ : ℤ → ℝ) (n : ℤ) :
    delayWindow N x₁ n = fun j : Fin (N + 2) ↦ x₁ (n - j) := rfl

@[simp, grind =] lemma delayWindow_apply (N : ℕ) (x₁ : ℤ → ℝ) (n : ℤ) (j : Fin (N + 2)) :
    delayWindow N x₁ n j = x₁ (n - j) := rfl

/-- Finite-dimensional `(N + 2)`-tap shift-register map realizing the filtered Hénon delay
equation on `Fin (N + 2) → ℝ`. -/
def filteredHenonDelayMap (α β : ℝ) {N : ℕ} (c : Fin (N + 2) → ℝ)
    (v : Fin (N + 2) → ℝ) : Fin (N + 2) → ℝ :=
  Fin.cases (α - (∑ k : Fin (N + 2), c k * v k) ^ 2 + β * v 1)
    (fun i ↦ v (Fin.castSucc i))

/-- Definitional unfolding of `filteredHenonDelayMap`. -/
lemma filteredHenonDelayMap_def (α β : ℝ) {N : ℕ} (c : Fin (N + 2) → ℝ)
    (v : Fin (N + 2) → ℝ) :
    filteredHenonDelayMap α β c v =
      Fin.cases (α - (∑ k : Fin (N + 2), c k * v k) ^ 2 + β * v 1)
        (fun i ↦ v (Fin.castSucc i)) := rfl

@[simp, grind =] lemma filteredHenonDelayMap_zero (α β : ℝ) {N : ℕ} (c : Fin (N + 2) → ℝ)
    (v : Fin (N + 2) → ℝ) :
    filteredHenonDelayMap α β c v 0 =
      α - (∑ k : Fin (N + 2), c k * v k) ^ 2 + β * v 1 := rfl

@[simp, grind =] lemma filteredHenonDelayMap_succ (α β : ℝ) {N : ℕ} (c : Fin (N + 2) → ℝ)
    (v : Fin (N + 2) → ℝ) (i : Fin (N + 1)) :
    filteredHenonDelayMap α β c v i.succ = v (Fin.castSucc i) :=
  Fin.cases_succ i

/-- One step of `filteredHenonDelayMap` advances the delay window of a coupled recurrence. -/
theorem filteredHenonDelayMap_delayWindow {α β : ℝ} {N : ℕ} {c : Fin (N + 2) → ℝ}
    {x₁ x₂ x₃ : ℤ → ℝ} (h : IsFilteredHenonRecurrence α β c x₁ x₂ x₃) (n : ℤ) :
    filteredHenonDelayMap α β c (delayWindow N x₁ n) = delayWindow N x₁ (n + 1) := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp only [filteredHenonDelayMap_zero, delayWindow_apply, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, Nat.cast_zero, sub_zero]
    simpa [firFilter_def] using (isFilteredHenonRecurrence_delay_eq h n).2.2.symm
  · simp only [filteredHenonDelayMap_succ, delayWindow_apply, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]
    ring_nf

/-- Iterates of `filteredHenonDelayMap` track forward shifts of `delayWindow` along any coupled
filtered Hénon recurrence. -/
theorem iterate_filteredHenonDelayMap_delayWindow {α β : ℝ} {N : ℕ} {c : Fin (N + 2) → ℝ}
    {x₁ x₂ x₃ : ℤ → ℝ} (h : IsFilteredHenonRecurrence α β c x₁ x₂ x₃) (n : ℤ) :
    ∀ m : ℕ, (filteredHenonDelayMap α β c)^[m] (delayWindow N x₁ n) =
      delayWindow N x₁ (n + m)
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterate_filteredHenonDelayMap_delayWindow h n m,
      filteredHenonDelayMap_delayWindow h (n + m)]
    simp [add_assoc]

/-- Every bi-infinite orbit `v : ℤ → Fin (N + 2) → ℝ` of `filteredHenonDelayMap` defines a
coupled filtered Hénon recurrence `(x₁, x₂, x₃)` whose delay windows recover `v`. -/
theorem isFilteredHenonRecurrence_of_delayMap_orbit {α β : ℝ} {N : ℕ} {c : Fin (N + 2) → ℝ}
    {v : ℤ → Fin (N + 2) → ℝ}
    (hv : ∀ n : ℤ, v (n + 1) = filteredHenonDelayMap α β c (v n)) :
    IsFilteredHenonRecurrence α β c (fun n ↦ v n 0) (fun n ↦ v (n - 1) 0)
      (firFilter c (fun n ↦ v n 0)) ∧
    ∀ n : ℤ, v n = delayWindow N (fun m ↦ v m 0) n := by
  have hwin : ∀ (k : ℕ) (hk : k < N + 2) (n : ℤ),
      v n ⟨k, hk⟩ = v (n - k) 0 := by
    intro k
    induction k with
    | zero =>
      intro hk n
      simp
    | succ k ih =>
      intro hk n
      have hk' : k < N + 1 := Nat.lt_of_succ_lt_succ hk
      have hstep := congrFun (hv (n - 1)) ⟨k + 1, hk⟩
      have hcast : (⟨k + 1, hk⟩ : Fin (N + 2)) = (⟨k, hk'⟩ : Fin (N + 1)).succ := rfl
      rw [sub_add_cancel] at hstep
      rw [hcast] at hstep ⊢
      rw [filteredHenonDelayMap_succ] at hstep
      rw [hstep]
      have hcastSucc : (⟨k, hk'⟩ : Fin (N + 1)).castSucc =
          ⟨k, Nat.lt_trans hk' (Nat.lt_succ_self _)⟩ := rfl
      rw [hcastSucc, ih (Nat.lt_trans hk' (Nat.lt_succ_self _)) (n - 1)]
      congr 1
      push_cast
      ring
  have hdelay_eq : ∀ n : ℤ, v n = delayWindow N (fun m ↦ v m 0) n := by
    intro n
    ext j
    rcases j with ⟨k, hk⟩
    exact hwin k hk n
  refine ⟨isFilteredHenonRecurrence_of_delay fun n ↦ ?_, hdelay_eq⟩
  have h0 := congrFun (hv n) 0
  rw [filteredHenonDelayMap_zero] at h0
  rw [h0]
  have hv1 : v n 1 = v (n - 1) 0 := by
    have h1 := hwin 1 (by omega) n
    simpa using h1
  have hsum : ∑ k : Fin (N + 2), c k * v n k = firFilter c (fun m ↦ v m 0) n := by
    rw [firFilter_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hdelay_eq n, delayWindow_apply]
  rw [hv1, hsum]

/-- The `(N + 2)`-tap shift-register map is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_filteredHenonDelayMap (α β : ℝ) {N : ℕ} (c : Fin (N + 2) → ℝ) :
    ContDiff ℝ ⊤ (filteredHenonDelayMap α β c) := by
  refine contDiff_pi' fun j ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp only [filteredHenonDelayMap_zero]
    fun_prop
  · simp only [filteredHenonDelayMap_succ]
    fun_prop

end CoupledRecurrence

/-! ### 5. Two-Coefficient 3D and Reduced 2D Filtered Hénon Maps -/

section TwoTapMaps

/-- Three-dimensional two-coefficient filtered Hénon map in `EuclideanSpace ℝ (Fin 3)`
corresponding to the coupled 3D two-tap recurrence. -/
def filteredHenon3DMap (α β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  space3Vec (α - (x 2) ^ 2 + β * x 1) (x 0)
    (c₀ * (α - (x 2) ^ 2 + β * x 1) + c₁ * x 0)

/-- Definitional unfolding of `filteredHenon3DMap`. -/
lemma filteredHenon3DMap_def (α β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    filteredHenon3DMap α β c₀ c₁ x =
      space3Vec (α - (x 2) ^ 2 + β * x 1) (x 0)
        (c₀ * (α - (x 2) ^ 2 + β * x 1) + c₁ * x 0) := rfl

@[simp, grind =] lemma filteredHenon3DMap_zero (α β c₀ c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    filteredHenon3DMap α β c₀ c₁ x 0 = α - (x 2) ^ 2 + β * x 1 := rfl

@[simp, grind =] lemma filteredHenon3DMap_one (α β c₀ c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    filteredHenon3DMap α β c₀ c₁ x 1 = x 0 := rfl

@[simp, grind =] lemma filteredHenon3DMap_two (α β c₀ c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    filteredHenon3DMap α β c₀ c₁ x 2 =
      c₀ * (α - (x 2) ^ 2 + β * x 1) + c₁ * x 0 := rfl

/-- The 3D two-coefficient filtered Hénon map is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_filteredHenon3DMap (α β c₀ c₁ : ℝ) :
    ContDiff ℝ ⊤ (filteredHenon3DMap α β c₀ c₁) := by
  refine contDiff_space3Vec ?_ (by fun_prop) ?_ <;> fun_prop

/-- For `N = 2`, a coupled recurrence `IsFilteredHenonRecurrence α β c x₁ x₂ x₃` is equivalent to
iteration of `filteredHenon3DMap α β (c 0) (c 1)` on `(x₁ n, x₂ n, x₃ n)`. -/
theorem isFilteredHenonRecurrence_two_iff_filteredHenon3DMap (α β : ℝ) (c : Fin 2 → ℝ)
    (x₁ x₂ x₃ : ℤ → ℝ) :
    IsFilteredHenonRecurrence α β c x₁ x₂ x₃ ↔
      ∀ n : ℤ, space3Vec (x₁ (n + 1)) (x₂ (n + 1)) (x₃ (n + 1)) =
        filteredHenon3DMap α β (c 0) (c 1) (space3Vec (x₁ n) (x₂ n) (x₃ n)) := by
  constructor
  · intro h n
    have hcur := (isFilteredHenonRecurrence_def α β c x₁ x₂ x₃).1 h n
    have hsum : (∑ j : Fin 2, c j * x₁ (n + 1 - j)) = c 0 * x₁ (n + 1) + c 1 * x₁ n := by
      simp [Fin.sum_univ_two]
    rw [space3Vec_ext]
    refine ⟨?_, ?_, ?_⟩
    · simp [hcur.1]
    · simp [hcur.2.1]
    · simp [hcur.2.2, hsum, hcur.1]
  · intro h n
    have hn := (space3Vec_ext _ _).1 (h n)
    simp only [space3Vec_zero, space3Vec_one, space3Vec_two, filteredHenon3DMap_zero,
      filteredHenon3DMap_one, filteredHenon3DMap_two] at hn
    refine ⟨hn.1, hn.2.1, ?_⟩
    simp [Fin.sum_univ_two, hn.1, hn.2.2]

/-- Reduced two-dimensional filtered Hénon map
`(x₁, x₂) ↦ (α - (c₀ x₁ + c₁ x₂)² + β x₂, x₁)`. -/
def filteredHenonMap (α β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planeVec (α - (c₀ * x 0 + c₁ * x 1) ^ 2 + β * x 1) (x 0)

/-- Definitional unfolding of `filteredHenonMap`. -/
lemma filteredHenonMap_def (α β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    filteredHenonMap α β c₀ c₁ x =
      planeVec (α - (c₀ * x 0 + c₁ * x 1) ^ 2 + β * x 1) (x 0) := rfl

@[simp, grind =] lemma filteredHenonMap_zero (α β c₀ c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    filteredHenonMap α β c₀ c₁ x 0 = α - (c₀ * x 0 + c₁ * x 1) ^ 2 + β * x 1 := rfl

@[simp, grind =] lemma filteredHenonMap_one (α β c₀ c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    filteredHenonMap α β c₀ c₁ x 1 = x 0 := rfl

/-- The reduced 2D filtered Hénon map is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_filteredHenonMap (α β c₀ c₁ : ℝ) :
    ContDiff ℝ ⊤ (filteredHenonMap α β c₀ c₁) := by
  refine contDiff_planeVec ?_ (by fun_prop)
  fun_prop

/-- The reduced 2D filtered Hénon map is continuous. -/
theorem continuous_filteredHenonMap (α β c₀ c₁ : ℝ) :
    Continuous (filteredHenonMap α β c₀ c₁) :=
  (contDiff_filteredHenonMap α β c₀ c₁).continuous

/-- One application of `filteredHenon3DMap` always lands on the invariant plane
`x₂ = c₀ x₀ + c₁ x₁`. -/
lemma filteredHenon3DMap_two_eq (α β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    filteredHenon3DMap α β c₀ c₁ x 2 =
      c₀ * filteredHenon3DMap α β c₀ c₁ x 0 +
        c₁ * filteredHenon3DMap α β c₀ c₁ x 1 := by
  simp

/-- Every positive iterate `n ≥ 1` of `filteredHenon3DMap` lies on the invariant plane
`y 2 = c₀ * y 0 + c₁ * y 1`. -/
theorem filteredHenon3DMap_two_eq_of_pos (α β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    {n : ℕ} (hn : 1 ≤ n) :
    ((filteredHenon3DMap α β c₀ c₁)^[n] x) 2 =
      c₀ * ((filteredHenon3DMap α β c₀ c₁)^[n] x) 0 +
        c₁ * ((filteredHenon3DMap α β c₀ c₁)^[n] x) 1 := by
  rcases n with _ | m
  · omega
  · rw [Function.iterate_succ_apply']
    exact filteredHenon3DMap_two_eq α β c₀ c₁ _

/-- On the invariant plane `x 2 = c₀ * x 0 + c₁ * x 1`, projecting one step of
`filteredHenon3DMap` to the first two coordinates agrees with `filteredHenonMap`. -/
lemma filteredHenon3DMap_proj_of_mem (α β c₀ c₁ : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 2 = c₀ * x 0 + c₁ * x 1) :
    planeVec (filteredHenon3DMap α β c₀ c₁ x 0) (filteredHenon3DMap α β c₀ c₁ x 1) =
      filteredHenonMap α β c₀ c₁ (planeVec (x 0) (x 1)) := by
  rw [planeVec_ext]
  simp [hx]

/-- On the invariant plane `x 2 = c₀ * x 0 + c₁ * x 1`, every iterate of `filteredHenon3DMap`
projects onto the corresponding iterate of `filteredHenonMap`. -/
theorem iterate_filteredHenon3DMap_proj (α β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hx : x 2 = c₀ * x 0 + c₁ * x 1) (n : ℕ) :
    planeVec (((filteredHenon3DMap α β c₀ c₁)^[n] x) 0)
        (((filteredHenon3DMap α β c₀ c₁)^[n] x) 1) =
      (filteredHenonMap α β c₀ c₁)^[n] (planeVec (x 0) (x 1)) := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih (filteredHenon3DMap α β c₀ c₁ x) (filteredHenon3DMap_two_eq α β c₀ c₁ x),
      filteredHenon3DMap_proj_of_mem α β c₀ c₁ hx]

/-- For an arbitrary initial point `x : EuclideanSpace ℝ (Fin 3)` and any `n ≥ 1`, the first two
coordinates of `(filteredHenon3DMap α β c₀ c₁)^[n] x` match the `(n - 1)`-th iterate of
`filteredHenonMap α β c₀ c₁` starting from the first step. -/
theorem iterate_filteredHenon3DMap_proj_of_pos (α β c₀ c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) {n : ℕ} (hn : 1 ≤ n) :
    planeVec (((filteredHenon3DMap α β c₀ c₁)^[n] x) 0)
        (((filteredHenon3DMap α β c₀ c₁)^[n] x) 1) =
      (filteredHenonMap α β c₀ c₁)^[n - 1]
        (planeVec (α - (x 2) ^ 2 + β * x 1) (x 0)) := by
  rcases n with _ | m
  · omega
  · rw [Nat.succ_sub_one, Function.iterate_succ_apply]
    simpa [filteredHenon3DMap_zero, filteredHenon3DMap_one] using
      iterate_filteredHenon3DMap_proj α β c₀ c₁ (filteredHenon3DMap α β c₀ c₁ x)
        (filteredHenon3DMap_two_eq α β c₀ c₁ x) m

/-- For `c₀ = 1` and `c₁ = 0`, the filtered Hénon map reduces to the classical Hénon map. -/
theorem filteredHenonMap_one_zero (α β : ℝ) :
    filteredHenonMap α β 1 0 = henonMap α β := by
  funext x
  rw [planeVec_ext]
  simp [filteredHenonMap_zero, filteredHenonMap_one, henonMap_zero, henonMap_one]

/-- For `c₀ = 0` and `c₁ = 0`, the filtered Hénon map reduces to the affine linear map
`(x₁, x₂) ↦ (α + β x₂, x₁)`. -/
theorem filteredHenonMap_zero_zero (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    filteredHenonMap α β 0 0 x = planeVec (α + β * x 1) (x 0) := by
  rw [planeVec_ext]
  simp [filteredHenonMap_zero, filteredHenonMap_one]

/-- Negating both filter coefficients leaves `filteredHenonMap` unchanged. -/
theorem filteredHenonMap_neg (α β c₀ c₁ : ℝ) :
    filteredHenonMap α β (-c₀) (-c₁) = filteredHenonMap α β c₀ c₁ := by
  funext x
  rw [planeVec_ext]
  simp only [filteredHenonMap_zero, filteredHenonMap_one, and_true]
  ring

/-- For `N = 0` (`2` taps), `filteredHenonDelayMap` coincides with `filteredHenonMap` under the
`WithLp.toLp 2` identification. -/
theorem filteredHenonDelayMap_two (α β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 (filteredHenonDelayMap α β ![c₀, c₁] x.ofLp) =
      filteredHenonMap α β c₀ c₁ x := by
  rw [planeVec_ext]
  constructor
  · change filteredHenonDelayMap α β ![c₀, c₁] x.ofLp 0 = _
    rw [filteredHenonDelayMap_zero, Fin.sum_univ_two, filteredHenonMap_zero]
    rfl
  · change filteredHenonDelayMap α β ![c₀, c₁] x.ofLp (0 : Fin 1).succ = _
    rw [filteredHenonDelayMap_succ, filteredHenonMap_one]
    rfl

/-- Quadratic scaling semiconjugacy: `x ↦ (k ^ 2) • x` semiconjugates
`filteredHenonMap α β (k * c₀) (k * c₁)` to `filteredHenonMap (k ^ 2 * α) β c₀ c₁`. -/
theorem semiconj_sq_smul_filteredHenonMap (α β c₀ c₁ k : ℝ) :
    Function.Semiconj (fun x ↦ (k ^ 2) • x)
      (filteredHenonMap α β (k * c₀) (k * c₁))
      (filteredHenonMap (k ^ 2 * α) β c₀ c₁) := by
  intro x
  rw [planeVec_ext]
  simp only [Fin.isValue, PiLp.smul_apply, filteredHenonMap_zero, smul_eq_mul,
    filteredHenonMap_one, and_true]
  ring

/-- Inverse quadratic scaling semiconjugacy for `k ≠ 0`. -/
theorem semiconj_inv_sq_smul_filteredHenonMap (α β c₀ c₁ : ℝ) {k : ℝ} (hk : k ≠ 0) :
    Function.Semiconj (fun x ↦ (k ^ 2)⁻¹ • x)
      (filteredHenonMap (k ^ 2 * α) β c₀ c₁)
      (filteredHenonMap α β (k * c₀) (k * c₁)) := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  refine (semiconj_sq_smul_filteredHenonMap α β c₀ c₁ k).inverse_left ?_ ?_
  · intro x
    simp [smul_smul, hk2]
  · intro x
    simp [smul_smul, hk2]

/-- General scaling semiconjugacy for `k ≠ 0` dividing the filter coefficients by `k`. -/
theorem semiconj_sq_smul_filteredHenonMap_div (α β c₀ c₁ : ℝ) {k : ℝ} (hk : k ≠ 0) :
    Function.Semiconj (fun x ↦ (k ^ 2) • x)
      (filteredHenonMap α β c₀ c₁)
      (filteredHenonMap (k ^ 2 * α) β (c₀ / k) (c₁ / k)) := by
  simpa [mul_div_cancel₀ _ hk] using semiconj_sq_smul_filteredHenonMap α β (c₀ / k) (c₁ / k) k

/-- Rescaling semiconjugacy reducing `filteredHenonMap α β c₀ 0` to `henonMap (c₀ ^ 2 * α) β`. -/
theorem semiconj_sq_smul_filteredHenonMap_zero (α β c₀ : ℝ) :
    Function.Semiconj (fun x ↦ (c₀ ^ 2) • x)
      (filteredHenonMap α β c₀ 0)
      (henonMap (c₀ ^ 2 * α) β) := by
  simpa [filteredHenonMap_one_zero] using semiconj_sq_smul_filteredHenonMap α β 1 0 c₀

/-- For `c₀ ≠ 0`, `filteredHenonMap α β c₀ 0` is linearly conjugate via `x ↦ (c₀ ^ 2) • x` to
the classical Hénon map `henonMap (c₀ ^ 2 * α) β`. -/
theorem semiconj_inv_sq_smul_filteredHenonMap_zero (α β : ℝ) {c₀ : ℝ} (hc₀ : c₀ ≠ 0) :
    Function.Semiconj (fun x ↦ (c₀ ^ 2)⁻¹ • x)
      (henonMap (c₀ ^ 2 * α) β)
      (filteredHenonMap α β c₀ 0) := by
  simpa [filteredHenonMap_one_zero] using semiconj_inv_sq_smul_filteredHenonMap α β 1 0 hc₀

/-- For `c₀ ≠ 0`, iterates of `filteredHenonMap α β c₀ 0` are linearly conjugate to iterates of
the classical Hénon map `henonMap (c₀ ^ 2 * α) β`. -/
theorem iterate_filteredHenonMap_zero_eq (α β : ℝ) {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (filteredHenonMap α β c₀ 0)^[n] x =
      (c₀ ^ 2)⁻¹ • (henonMap (c₀ ^ 2 * α) β)^[n] ((c₀ ^ 2) • x) := by
  have hc2 : c₀ ^ 2 ≠ 0 := pow_ne_zero 2 hc₀
  have h := (semiconj_sq_smul_filteredHenonMap_zero α β c₀).iterate_right n x
  rw [← h, smul_smul, inv_mul_cancel₀ hc2, one_smul]

end TwoTapMaps

end Papers.arxiv_2211_16964
