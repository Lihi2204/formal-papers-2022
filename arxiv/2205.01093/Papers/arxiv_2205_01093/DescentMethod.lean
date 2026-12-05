module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "The Subdifferential
   Descent Method in a Nonsmooth Variational Problem", arXiv:2205.01093,
   https://arxiv.org/abs/2205.01093. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01093.IntegralSubdiff
public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Subdifferential Steepest Descent Method and Piecewise Linear Approximation (`Lemma 1`)

Formalization of Section 5 (eqs. `\label{18}`, and
`Lemma 1`, lines 441–518) of A. V. Fominyh, *The Subdifferential Descent Method in a Nonsmooth
Variational Problem* (`arXiv:2205.01093`):

1. **Minimum-norm subgradient (`\label{19}`, lines 461–466)**: `exists_unique_minNormSubgrad`,
   `minNormSubgrad`, `minNormSubgrad_mem`, `inner_minNormSubgrad_le_self`, and weak-compactness
   closedness/boundedness bridges (`isClosed_of_isCompact_toWeakSpace`,
   `isBounded_of_isCompact_toWeakSpace`).
2. **Steepest descent direction & strict decrease (`\label{18}`, lines 466–473)**:
   `steepestDescentDirection`, `dirDerivRight_steepestDescent_eq_neg_norm`,
   `strict_descent_along_direction`, and the approximate steepest descent theorem
   `strict_descent_approx_direction`.
3. **Pointwise minimum-norm reduction (`\label{20}`, lines 474–499)**: `pointwiseMinNormSq` and
   `pointwise_minNorm_reduction`, proving that the measurable minimum-norm selector $\overline{v}$
   attains $\int_0^T \min_{v(t) \in \underline{\partial} I(x(t), z(t), t)} \|v(t)\|^2\,dt =
   \min_{v \in \underline{\partial} I(x, z)} \int_0^T \|v(t)\|^2\,dt$.
4. **`Lemma 1` ($L_2$-convergence of uniform piecewise linear interpolation, lines 507–514)**:
   `lemma_one_piecewiseLinear_L2_convergence`.

## Main declarations

* `Papers.arxiv_2205_01093.exists_unique_minNormSubgrad`,
  `Papers.arxiv_2205_01093.minNormSubgrad`, `Papers.arxiv_2205_01093.minNormSubgrad_def`,
  `Papers.arxiv_2205_01093.minNormSubgrad_mem`,
  `Papers.arxiv_2205_01093.minNormSubgrad_norm_sq_le`,
  `Papers.arxiv_2205_01093.inner_minNormSubgrad_le_self`.
* `Papers.arxiv_2205_01093.steepestDescentDirection`,
  `Papers.arxiv_2205_01093.steepestDescentDirection_def`,
  `Papers.arxiv_2205_01093.dirDerivRight_steepestDescent_eq_neg_norm`,
  `Papers.arxiv_2205_01093.strict_descent_along_direction`,
  `Papers.arxiv_2205_01093.strict_descent_approx_direction_of_bound`,
  `Papers.arxiv_2205_01093.strict_descent_approx_direction`.
* `Papers.arxiv_2205_01093.pointwiseMinNormSq`,
  `Papers.arxiv_2205_01093.pointwiseMinNormSq_def`,
  `Papers.arxiv_2205_01093.pointwise_minNorm_reduction`,
  `Papers.arxiv_2205_01093.pointwise_minNorm_eq_minNormSubgrad_sq`.
* `Papers.arxiv_2205_01093.lemma_one_piecewiseLinear_L2_convergence`.

## Source correspondence

* `nonsmooth_variational_problem.tex` (`arXiv:2205.01093`):
  - Section 5, eqs. `\label{18}`, `\label{19}` (lines 445–473):
    `exists_unique_minNormSubgrad`, `minNormSubgrad`, `steepestDescentDirection`,
    `dirDerivRight_steepestDescent_eq_neg_norm`, `strict_descent_along_direction`.
  - Section 5, eq. `\label{20}` (lines 474–499): `pointwiseMinNormSq`,
    `pointwise_minNorm_reduction`.
  - Section 5, `Lemma 1` (lines 507–514): `lemma_one_piecewiseLinear_L2_convergence`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2205_01093

/-! ### Weak compactness bridges and minimum-norm subgradient -/

/-- A convex subset of a real Hilbert space whose image in the weak topology is compact is
norm-closed. -/
theorem isClosed_of_isCompact_toWeakSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} (hconv : Convex ℝ D)
    (hw : IsCompact (toWeakSpace ℝ E '' D)) : IsClosed D := by
  have hcl : closure (toWeakSpace ℝ E '' D) = toWeakSpace ℝ E '' D := hw.isClosed.closure_eq
  have himg : (toWeakSpace ℝ E) '' closure D = (toWeakSpace ℝ E) '' D := by
    rw [hconv.toWeakSpace_closure (𝕜 := ℝ), hcl]
  rw [← closure_eq_iff_isClosed]
  exact Set.image_injective.mpr (toWeakSpace ℝ E).injective himg

/-- A subset of a real normed space whose image in the weak topology is compact is
norm-bounded. -/
theorem isBounded_of_isCompact_toWeakSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} (hw : IsCompact (toWeakSpace ℝ E '' D)) :
    Bornology.IsBounded D := by
  have hpre : (toWeakSpace ℝ E) ⁻¹' ((toWeakSpace ℝ E) '' D) = D :=
    Set.preimage_image_eq D (toWeakSpace ℝ E).injective
  rw [← hpre]
  exact hw.isBounded_toWeakSpace_preimage

/-- **Existence, uniqueness, and variational characterization of the minimum-norm subgradient
(`\label{19}`, lines 461–466)**: on any nonempty, norm-closed, convex subset
$D \subseteq L_2^{2n}[0, T]$, there exists a unique $\overline{v} \in D$ minimizing $\|v\|^2$ on
$D$, characterized by $\langle \overline{v}, w - \overline{v} \rangle_{L_2} \ge 0$ for all
$w \in D$. -/
theorem exists_unique_minNormSubgrad {n : ℕ} {T : ℝ} {D : Set (L2Space n T)}
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D) :
    ∃! v_bar : L2Space n T, v_bar ∈ D ∧
      (∀ w ∈ D, ‖v_bar‖ ^ 2 ≤ ‖w‖ ^ 2) ∧
      (∀ w ∈ D, 0 ≤ ⟪v_bar, w - v_bar⟫_ℝ) := by
  obtain ⟨v₀, hv₀_mem, hv₀_inf⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv (0 : L2Space n T)
  have hv₀_inner : ∀ w ∈ D, 0 ≤ ⟪v₀, w - v₀⟫_ℝ := by
    have hle0 := (norm_eq_iInf_iff_real_inner_le_zero hconv hv₀_mem).mp hv₀_inf
    intro w hw
    have h := hle0 w hw
    rw [zero_sub, inner_neg_left, neg_nonpos] at h
    exact h
  have hv₀_min : ∀ w ∈ D, ‖v₀‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    intro w hw
    have h1 := hv₀_inner w hw
    rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_nonneg] at h1
    have h2 : ‖v₀‖ * ‖v₀‖ ≤ ‖v₀‖ * ‖w‖ := by
      calc
        ‖v₀‖ * ‖v₀‖ = ‖v₀‖ ^ 2 := (sq ‖v₀‖).symm
        _ ≤ ⟪v₀, w⟫_ℝ := h1
        _ ≤ ‖v₀‖ * ‖w‖ := real_inner_le_norm v₀ w
    by_cases hv0 : ‖v₀‖ = 0
    · simp [hv0]
    · have hpos : 0 < ‖v₀‖ := lt_of_le_of_ne (norm_nonneg v₀) (Ne.symm hv0)
      have hle_norm : ‖v₀‖ ≤ ‖w‖ := le_of_mul_le_mul_left h2 hpos
      exact pow_le_pow_left₀ (norm_nonneg v₀) hle_norm 2
  refine ⟨v₀, ⟨hv₀_mem, hv₀_min, hv₀_inner⟩, ?_⟩
  rintro v₁ ⟨hv₁_mem, _, hv₁_inner⟩
  have h01 : 0 ≤ ⟪v₀, v₁ - v₀⟫_ℝ := hv₀_inner v₁ hv₁_mem
  have h10 : 0 ≤ ⟪v₁, v₀ - v₁⟫_ℝ := hv₁_inner v₀ hv₀_mem
  have hdiff : ⟪v₁ - v₀, v₁ - v₀⟫_ℝ ≤ 0 := by
    have heq : ⟪v₁ - v₀, v₁ - v₀⟫_ℝ = -(⟪v₀, v₁ - v₀⟫_ℝ + ⟪v₁, v₀ - v₁⟫_ℝ) := by
      have hneg : v₀ - v₁ = -(v₁ - v₀) := (neg_sub v₁ v₀).symm
      rw [hneg, inner_neg_right, inner_sub_left]
      ring
    linarith
  rw [real_inner_self_eq_norm_sq] at hdiff
  have hnorm0 : ‖v₁ - v₀‖ = 0 := by
    nlinarith [norm_nonneg (v₁ - v₀)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- The unique minimum-norm element $\overline{v} = \arg\min_{v \in D} \|v\|^2$ of a nonempty,
closed, convex subset $D \subseteq L_2^{2n}[0, T]$ (eq. `\label{19}`; `0` outside that domain). -/
noncomputable def minNormSubgrad {n : ℕ} {T : ℝ} (D : Set (L2Space n T)) : L2Space n T :=
  @dite (L2Space n T) (D.Nonempty ∧ IsClosed D ∧ Convex ℝ D) (Classical.propDecidable _)
    (fun h ↦ (exists_unique_minNormSubgrad h.1 h.2.1 h.2.2).choose)
    (fun _ ↦ 0)

/-- Definitional characterization of `minNormSubgrad`. -/
lemma minNormSubgrad_def {n : ℕ} {T : ℝ} (D : Set (L2Space n T)) :
    minNormSubgrad D =
      @dite (L2Space n T) (D.Nonempty ∧ IsClosed D ∧ Convex ℝ D) (Classical.propDecidable _)
        (fun h ↦ (exists_unique_minNormSubgrad h.1 h.2.1 h.2.2).choose)
        (fun _ ↦ 0) := by
  unfold minNormSubgrad
  rfl

/-- Membership `minNormSubgrad D ∈ D` for nonempty closed convex `D`. -/
lemma minNormSubgrad_mem {n : ℕ} {T : ℝ} {D : Set (L2Space n T)}
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D) :
    minNormSubgrad D ∈ D := by
  classical
  have h : D.Nonempty ∧ IsClosed D ∧ Convex ℝ D := ⟨hne, hclosed, hconv⟩
  rw [minNormSubgrad_def, dite_eq_left h]
  exact (exists_unique_minNormSubgrad hne hclosed hconv).choose_spec.1.1

/-- Norm-squared minimality `‖minNormSubgrad D‖ ^ 2 ≤ ‖w‖ ^ 2` for all `w ∈ D`. -/
lemma minNormSubgrad_norm_sq_le {n : ℕ} {T : ℝ} {D : Set (L2Space n T)}
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D) {w : L2Space n T}
    (hw : w ∈ D) :
    ‖minNormSubgrad D‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  classical
  have h : D.Nonempty ∧ IsClosed D ∧ Convex ℝ D := ⟨hne, hclosed, hconv⟩
  rw [minNormSubgrad_def, dite_eq_left h]
  exact (exists_unique_minNormSubgrad hne hclosed hconv).choose_spec.1.2.1 w hw

/-- Variational inequality `0 ≤ ⟪minNormSubgrad D, w - minNormSubgrad D⟫_ℝ` for all `w ∈ D`. -/
lemma inner_minNormSubgrad_sub_nonneg {n : ℕ} {T : ℝ} {D : Set (L2Space n T)}
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D) {w : L2Space n T}
    (hw : w ∈ D) :
    0 ≤ ⟪minNormSubgrad D, w - minNormSubgrad D⟫_ℝ := by
  classical
  have h : D.Nonempty ∧ IsClosed D ∧ Convex ℝ D := ⟨hne, hclosed, hconv⟩
  rw [minNormSubgrad_def, dite_eq_left h]
  exact (exists_unique_minNormSubgrad hne hclosed hconv).choose_spec.1.2.2 w hw

/-- Supporting hyperplane inequality `‖minNormSubgrad D‖ ^ 2 ≤ ⟪w, minNormSubgrad D⟫_ℝ` for all
`w ∈ D` (line 471). -/
lemma inner_minNormSubgrad_le_self {n : ℕ} {T : ℝ} {D : Set (L2Space n T)}
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D) {w : L2Space n T}
    (hw : w ∈ D) :
    ‖minNormSubgrad D‖ ^ 2 ≤ ⟪w, minNormSubgrad D⟫_ℝ := by
  have h1 := inner_minNormSubgrad_sub_nonneg hne hclosed hconv hw
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at h1
  linarith

/-- Uniqueness characterization: any `v ∈ D` satisfying `∀ w ∈ D, 0 ≤ ⟪v, w - v⟫_ℝ` equals
`minNormSubgrad D`. -/
lemma minNormSubgrad_eq_of_mem {n : ℕ} {T : ℝ} {D : Set (L2Space n T)}
    (hclosed : IsClosed D) (hconv : Convex ℝ D) {v : L2Space n T} (hv : v ∈ D)
    (hinner : ∀ w ∈ D, 0 ≤ ⟪v, w - v⟫_ℝ) :
    minNormSubgrad D = v := by
  classical
  have hne : D.Nonempty := ⟨v, hv⟩
  have h : D.Nonempty ∧ IsClosed D ∧ Convex ℝ D := ⟨hne, hclosed, hconv⟩
  rw [minNormSubgrad_def, dite_eq_left h]
  refine (exists_unique_minNormSubgrad hne hclosed hconv).unique
    (exists_unique_minNormSubgrad hne hclosed hconv).choose_spec.1 ⟨hv, fun w hw ↦ ?_, hinner⟩
  have h1 := hinner w hw
  rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_nonneg] at h1
  have h2 : ‖v‖ * ‖v‖ ≤ ‖v‖ * ‖w‖ := by
    calc
      ‖v‖ * ‖v‖ = ‖v‖ ^ 2 := (sq ‖v‖).symm
      _ ≤ ⟪v, w⟫_ℝ := h1
      _ ≤ ‖v‖ * ‖w‖ := real_inner_le_norm v w
  by_cases hv0 : ‖v‖ = 0
  · simp [hv0]
  · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    exact pow_le_pow_left₀ (norm_nonneg v) (le_of_mul_le_mul_left h2 hpos) 2

/-- When `0 ∉ D`, the minimum-norm element `minNormSubgrad D` is nonzero (line 466). -/
lemma minNormSubgrad_ne_zero_of_zero_notMem {n : ℕ} {T : ℝ} {D : Set (L2Space n T)}
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D)
    (h0 : (0 : L2Space n T) ∉ D) :
    minNormSubgrad D ≠ 0 := by
  intro heq
  apply h0
  rw [← heq]
  exact minNormSubgrad_mem hne hclosed hconv

/-! ### Steepest descent direction and strict decrease -/

/-- The normalized subdifferential steepest descent direction
$G = -\overline{v} / \|\overline{v}\|_{L_2^{2n}[0, T]}$ when $\overline{v} \ne 0$, and $0$
otherwise (line 466). -/
noncomputable def steepestDescentDirection {n : ℕ} {T : ℝ} (D : Set (L2Space n T)) :
    L2Space n T :=
  @ite (L2Space n T) (minNormSubgrad D ≠ 0) (Classical.propDecidable _)
    (-(‖minNormSubgrad D‖⁻¹) • minNormSubgrad D)
    0

/-- Definitional characterization of `steepestDescentDirection`. -/
lemma steepestDescentDirection_def {n : ℕ} {T : ℝ} (D : Set (L2Space n T)) :
    steepestDescentDirection D =
      @ite (L2Space n T) (minNormSubgrad D ≠ 0) (Classical.propDecidable _)
        (-(‖minNormSubgrad D‖⁻¹) • minNormSubgrad D)
        0 := by
  unfold steepestDescentDirection
  rfl

/-- Unfolding `steepestDescentDirection` when `minNormSubgrad D ≠ 0`. -/
lemma steepestDescentDirection_of_ne_zero {n : ℕ} {T : ℝ} {D : Set (L2Space n T)}
    (hne : minNormSubgrad D ≠ 0) :
    steepestDescentDirection D = -(‖minNormSubgrad D‖⁻¹) • minNormSubgrad D := by
  rw [steepestDescentDirection_def, ite_eq_left hne]

/-- **Directional derivative along the steepest descent direction (lines 469–471)**: when
`IsFuncSubdiffAt T I ξ D`, `0 ∉ D`, and $g \in C_n[0, T] \times P_n[0, T]$ represents
`steepestDescentDirection D` in $L_2^{2n}[0, T]$, the right-hand directional derivative of $I$ at
$\xi$ along $g$ equals $-\|\overline{v}\|_{L_2^{2n}[0, T]} < 0$. -/
theorem dirDerivRight_steepestDescent_eq_neg_norm {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {I : (ℝ → StateDeriv n) → ℝ} {ξ g : ℝ → StateDeriv n} {D : Set (L2Space n T)}
    (hsub : IsFuncSubdiffAt T I ξ D) (h0 : (0 : L2Space n T) ∉ D)
    (hgx : TauCeti.IsPiecewiseC1On (fun t ↦ statePart (g t)) 0 T)
    (hgz : IsPiecewiseContinuousOn T (fun t ↦ derivPart (g t)))
    (hg_rep : toLpProd (memLp_of_parts hgx hgz) = steepestDescentDirection D) :
    HasDirDerivRight I ξ g (-‖minNormSubgrad D‖) ∧ -‖minNormSubgrad D‖ < 0 := by
  have hg_mem := memLp_of_parts hgx hgz
  obtain ⟨hne, hconv, hw, hdir⟩ := hsub
  have hclosed : IsClosed D := isClosed_of_isCompact_toWeakSpace hconv hw
  set v_bar : L2Space n T := minNormSubgrad D
  have hv_bar_mem : v_bar ∈ D := minNormSubgrad_mem hne hclosed hconv
  have hv_bar_ne : v_bar ≠ 0 := minNormSubgrad_ne_zero_of_zero_notMem hne hclosed hconv h0
  have hv_bar_norm_pos : 0 < ‖v_bar‖ := norm_pos_iff.mpr hv_bar_ne
  have h_inner_eq : ∀ v : L2Space n T,
      l2InnerProd T v g = -(‖v_bar‖⁻¹) * ⟪v, v_bar⟫_ℝ := by
    intro v
    have hv : MemLp (v : ℝ → StateDeriv n) 2 (intervalMeasure T) := Lp.memLp v
    have hv_to : toLpProd hv = v := Lp.toLp_coeFn v hv
    rw [← inner_toLpProd_eq_l2InnerProd hT hv hg_mem, hv_to, hg_rep,
      steepestDescentDirection_of_ne_zero hv_bar_ne, inner_smul_right]
  have h_sup_eq :
      sSup ((fun v : L2Space n T ↦ l2InnerProd T v g) '' D) = -‖v_bar‖ := by
    apply le_antisymm
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [h_inner_eq v]
      have h_le : ‖v_bar‖ ^ 2 ≤ ⟪v, v_bar⟫_ℝ :=
        inner_minNormSubgrad_le_self hne hclosed hconv hv
      have h_inv_nonneg : 0 ≤ ‖v_bar‖⁻¹ := inv_nonneg.mpr hv_bar_norm_pos.le
      calc
        -(‖v_bar‖⁻¹) * ⟪v, v_bar⟫_ℝ = -(‖v_bar‖⁻¹ * ⟪v, v_bar⟫_ℝ) := by ring
        _ ≤ -(‖v_bar‖⁻¹ * ‖v_bar‖ ^ 2) :=
          neg_le_neg (mul_le_mul_of_nonneg_left h_le h_inv_nonneg)
        _ = -‖v_bar‖ := by
          congr 1
          field_simp [hv_bar_norm_pos.ne']
    · have hb : BddAbove ((fun v : L2Space n T ↦ l2InnerProd T v g) '' D) := by
        refine ⟨-‖v_bar‖, ?_⟩
        rintro _ ⟨v, hv, rfl⟩
        dsimp only
        rw [h_inner_eq v]
        have h_le : ‖v_bar‖ ^ 2 ≤ ⟪v, v_bar⟫_ℝ :=
          inner_minNormSubgrad_le_self hne hclosed hconv hv
        have h_inv_nonneg : 0 ≤ ‖v_bar‖⁻¹ := inv_nonneg.mpr hv_bar_norm_pos.le
        calc
          -(‖v_bar‖⁻¹) * ⟪v, v_bar⟫_ℝ = -(‖v_bar‖⁻¹ * ⟪v, v_bar⟫_ℝ) := by ring
          _ ≤ -(‖v_bar‖⁻¹ * ‖v_bar‖ ^ 2) :=
            neg_le_neg (mul_le_mul_of_nonneg_left h_le h_inv_nonneg)
          _ = -‖v_bar‖ := by
            congr 1
            field_simp [hv_bar_norm_pos.ne']
      have h_val : l2InnerProd T v_bar g = -‖v_bar‖ := by
        rw [h_inner_eq v_bar, real_inner_self_eq_norm_sq]
        field_simp [hv_bar_norm_pos.ne']
      rw [← h_val]
      exact le_csSup hb ⟨v_bar, hv_bar_mem, rfl⟩
  refine ⟨?_, neg_lt_zero.mpr hv_bar_norm_pos⟩
  have h0_dir := hdir g hgx hgz
  rwa [h_sup_eq] at h0_dir

/-- **Strict decrease along any descent direction (`\label{18'}`, line 472)**: if $I$ has negative
right-hand directional derivative $d < 0$ at $\xi$ along $g$, then there exists $\gamma_0 > 0$ such
that $I(\xi + \gamma g) < I(\xi)$ for all $\gamma \in (0, \gamma_0)$. -/
theorem strict_descent_along_direction {E : Type*} [AddCommGroup E] [Module ℝ E]
    {I : E → ℝ} {ξ g : E} {d : ℝ} (hdir : HasDirDerivRight I ξ g d) (hd : d < 0) :
    ∃ γ₀ > 0, ∀ γ ∈ Set.Ioo (0 : ℝ) γ₀, I (ξ + γ • g) < I ξ := by
  have hlim := Metric.tendsto_nhdsWithin_nhds.mp ((hasDirDerivRight_def I ξ g d).mp hdir)
    (-d / 2) (by linarith)
  obtain ⟨γ₀, hγ₀_pos, hγ₀_spec⟩ := hlim
  refine ⟨γ₀, hγ₀_pos, fun γ hγ ↦ ?_⟩
  have hdist : dist γ 0 < γ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hγ.1]
    exact hγ.2
  have hq := hγ₀_spec hγ.1 hdist
  rw [Real.dist_eq, abs_lt] at hq
  have hquot_neg : (I (ξ + γ • g) - I ξ) / γ < 0 := by linarith [hq.2]
  have hsub_neg : I (ξ + γ • g) - I ξ < 0 * γ := (div_lt_iff₀ hγ.1).mp hquot_neg
  linarith

/-- **Approximate steepest descent with explicit subdifferential radius bound**: if
`IsFuncSubdiffAt T I ξ D`, `0 ∉ D`, $\sup_{v \in D} \|v\| \le R_D$, and $g \in C_n[0, T] \times
P_n[0, T]$ approximates `steepestDescentDirection D` within
$\|\overline{v}\| / (2 (R_D + 1))$, then $I(\xi + \gamma g) < I(\xi)$ for all sufficiently
small $\gamma > 0$ (and in particular for some $\gamma > 0$). -/
theorem strict_descent_approx_direction_of_bound {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {I : (ℝ → StateDeriv n) → ℝ} {ξ g : ℝ → StateDeriv n} {D : Set (L2Space n T)} {R_D : ℝ}
    (hsub : IsFuncSubdiffAt T I ξ D) (h0 : (0 : L2Space n T) ∉ D)
    (hR : ∀ v ∈ D, ‖v‖ ≤ R_D)
    (hgx : TauCeti.IsPiecewiseC1On (fun t ↦ statePart (g t)) 0 T)
    (hgz : IsPiecewiseContinuousOn T (fun t ↦ derivPart (g t)))
    (happrox : ‖toLpProd (memLp_of_parts hgx hgz) - steepestDescentDirection D‖ <
      ‖minNormSubgrad D‖ / (2 * (R_D + 1))) :
    ∃ γ > (0 : ℝ), I (ξ + γ • g) < I ξ := by
  have hg_mem := memLp_of_parts hgx hgz
  obtain ⟨hne, hconv, hw, hdir⟩ := hsub
  have hclosed : IsClosed D := isClosed_of_isCompact_toWeakSpace hconv hw
  set v_bar : L2Space n T := minNormSubgrad D
  have hv_bar_mem : v_bar ∈ D := minNormSubgrad_mem hne hclosed hconv
  have hv_bar_ne : v_bar ≠ 0 := minNormSubgrad_ne_zero_of_zero_notMem hne hclosed hconv h0
  have hv_bar_pos : 0 < ‖v_bar‖ := norm_pos_iff.mpr hv_bar_ne
  have hR_nonneg : 0 ≤ R_D := (norm_nonneg v_bar).trans (hR v_bar hv_bar_mem)
  have h_each : ∀ v ∈ D, l2InnerProd T v g ≤ -‖v_bar‖ / 2 := by
    intro v hv
    have hv_lp : MemLp (v : ℝ → StateDeriv n) 2 (intervalMeasure T) := Lp.memLp v
    have hv_to : toLpProd hv_lp = v := Lp.toLp_coeFn v hv_lp
    have hsplit : l2InnerProd T v g =
        ⟪v, steepestDescentDirection D⟫_ℝ +
          ⟪v, toLpProd hg_mem - steepestDescentDirection D⟫_ℝ := by
      rw [← inner_toLpProd_eq_l2InnerProd hT hv_lp hg_mem, hv_to, ← inner_add_right,
        add_sub_cancel]
    have h1 : ⟪v, steepestDescentDirection D⟫_ℝ ≤ -‖v_bar‖ := by
      rw [steepestDescentDirection_of_ne_zero hv_bar_ne, inner_smul_right]
      have h_le : ‖v_bar‖ ^ 2 ≤ ⟪v, v_bar⟫_ℝ :=
        inner_minNormSubgrad_le_self hne hclosed hconv hv
      calc
        -(‖v_bar‖⁻¹) * ⟪v, v_bar⟫_ℝ = -(‖v_bar‖⁻¹ * ⟪v, v_bar⟫_ℝ) := by ring
        _ ≤ -(‖v_bar‖⁻¹ * ‖v_bar‖ ^ 2) :=
          neg_le_neg (mul_le_mul_of_nonneg_left h_le (inv_nonneg.mpr hv_bar_pos.le))
        _ = -‖v_bar‖ := by
          congr 1
          field_simp [hv_bar_pos.ne']
    have h2 : ⟪v, toLpProd hg_mem - steepestDescentDirection D⟫_ℝ ≤ ‖v_bar‖ / 2 := by
      have hcs : ⟪v, toLpProd hg_mem - steepestDescentDirection D⟫_ℝ ≤
          ‖v‖ * ‖toLpProd hg_mem - steepestDescentDirection D‖ :=
        real_inner_le_norm _ _
      have hmul : ‖v‖ * ‖toLpProd hg_mem - steepestDescentDirection D‖ ≤
          R_D * (‖v_bar‖ / (2 * (R_D + 1))) :=
        mul_le_mul (hR v hv) happrox.le (norm_nonneg _) hR_nonneg
      have hfrac : R_D * (‖v_bar‖ / (2 * (R_D + 1))) ≤ ‖v_bar‖ / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith
      linarith
    linarith
  have hsup_le : sSup ((fun v : L2Space n T ↦ l2InnerProd T v g) '' D) ≤ -‖v_bar‖ / 2 := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact h_each v hv
  have hd_neg : sSup ((fun v : L2Space n T ↦ l2InnerProd T v g) '' D) < 0 := by linarith
  obtain ⟨γ₀, hγ₀_pos, hγ₀_spec⟩ := strict_descent_along_direction (hdir g hgx hgz) hd_neg
  exact ⟨γ₀ / 2, half_pos hγ₀_pos, hγ₀_spec (γ₀ / 2) ⟨half_pos hγ₀_pos, half_lt_self hγ₀_pos⟩⟩

/-- **Approximate steepest descent**: if `IsFuncSubdiffAt T I ξ D` and `0 ∉ D`, then there exists
$\eta > 0$ such that every direction $g \in C_n[0, T] \times P_n[0, T]$ with
$\|g - G\|_{L_2^{2n}[0, T]} < \eta$ is a strict descent direction ($I(\xi + \gamma g) < I(\xi)$ for
some $\gamma > 0$). -/
theorem strict_descent_approx_direction {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {I : (ℝ → StateDeriv n) → ℝ} {ξ : ℝ → StateDeriv n} {D : Set (L2Space n T)}
    (hsub : IsFuncSubdiffAt T I ξ D) (h0 : (0 : L2Space n T) ∉ D) :
    ∃ η > 0, ∀ g : ℝ → StateDeriv n,
      ∀ (hgx : TauCeti.IsPiecewiseC1On (fun t ↦ statePart (g t)) 0 T)
        (hgz : IsPiecewiseContinuousOn T (fun t ↦ derivPart (g t))),
        ‖toLpProd (memLp_of_parts hgx hgz) - steepestDescentDirection D‖ < η →
        ∃ γ > (0 : ℝ), I (ξ + γ • g) < I ξ := by
  have hne : D.Nonempty := hsub.1
  have hconv : Convex ℝ D := hsub.2.1
  have hw : IsCompact (toWeakSpace ℝ (L2Space n T) '' D) := hsub.2.2.1
  have hclosed : IsClosed D := isClosed_of_isCompact_toWeakSpace hconv hw
  have hbdd : Bornology.IsBounded D := isBounded_of_isCompact_toWeakSpace hw
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : L2Space n T)
  set R_D : ℝ := max R 0
  have hR_bound : ∀ v ∈ D, ‖v‖ ≤ R_D := fun v hv ↦ by
    have hv' := Metric.mem_closedBall.mp (hR hv)
    rw [dist_zero_right] at hv'
    exact hv'.trans (le_max_left R 0)
  have hv_bar_ne : minNormSubgrad D ≠ 0 :=
    minNormSubgrad_ne_zero_of_zero_notMem hne hclosed hconv h0
  have hv_bar_pos : 0 < ‖minNormSubgrad D‖ := norm_pos_iff.mpr hv_bar_ne
  refine ⟨‖minNormSubgrad D‖ / (2 * (R_D + 1)), div_pos hv_bar_pos (by positivity),
    fun g hgx hgz happrox ↦ ?_⟩
  exact strict_descent_approx_direction_of_bound hT hsub h0 hR_bound hgx hgz happrox

/-! ### Pointwise minimum-norm reduction (`\label{20}`, lines 474–499) -/

/-- Pointwise minimum squared Euclidean norm $\min_{v \in D(t)} \|v\|^2$ at time $t$
(eq. `\label{20}`). -/
noncomputable def pointwiseMinNormSq {n : ℕ} (D_pt : ℝ → Set (StateDeriv n)) (t : ℝ) : ℝ :=
  sInf ((fun w : StateDeriv n ↦ ‖w‖ ^ 2) '' D_pt t)

/-- Definitional characterization of `pointwiseMinNormSq`. -/
lemma pointwiseMinNormSq_def {n : ℕ} (D_pt : ℝ → Set (StateDeriv n)) (t : ℝ) :
    pointwiseMinNormSq D_pt t = sInf ((fun w : StateDeriv n ↦ ‖w‖ ^ 2) '' D_pt t) := by
  unfold pointwiseMinNormSq
  rfl

private lemma sSup_neg_image_eq_neg_sInf {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) :
    sSup ((- ·) '' S) = -sInf S := by
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (csInf_le hbdd hx)
  · rw [neg_le]
    refine le_csInf hne fun x hx ↦ ?_
    rw [neg_le]
    have hb_up : BddAbove ((- ·) '' S) := by
      obtain ⟨m, hm⟩ := hbdd
      refine ⟨-m, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact neg_le_neg (hm hy)
    exact le_csSup hb_up ⟨x, hx, rfl⟩

private lemma uniform_bound_of_upperHemicontinuous_compact {n : ℕ} {T : ℝ}
    {D_pt : ℝ → Set (StateDeriv n)}
    (hD_comp : ∀ t ∈ Set.Icc 0 T, IsCompact (D_pt t))
    (hD_uhc : UpperHemicontinuous (fun t : Set.Icc 0 T ↦ D_pt t.1)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Set.Icc 0 T, ∀ v ∈ D_pt t, ‖v‖ ≤ R := by
  let Γ : Set.Icc 0 T → Set (StateDeriv n) := fun t ↦ D_pt t.1
  have h_ball_each : ∀ t : Set.Icc 0 T, ∃ R_t : ℝ, 0 < R_t ∧ Γ t ⊆ Metric.ball 0 R_t := by
    intro t
    obtain ⟨R₀, hR₀⟩ := (hD_comp t.1 t.2).isBounded.subset_closedBall 0
    refine ⟨max R₀ 0 + 1, by linarith [le_max_right R₀ 0], fun v hv ↦ ?_⟩
    have hv_le : dist v 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hv)
    rw [Metric.mem_ball]
    linarith [le_max_left R₀ 0]
  choose R_fn hR_pos hR_sub using h_ball_each
  let U : Set.Icc 0 T → Set (Set.Icc 0 T) :=
    fun t ↦ {s : Set.Icc 0 T | Γ s ⊆ Metric.ball 0 (R_fn t)}
  have hU_nhds : ∀ t : Set.Icc 0 T, U t ∈ 𝓝 t := fun t ↦
    (hD_uhc.isOpen_subset_of_isOpen Metric.isOpen_ball).mem_nhds (hR_sub t)
  have : CompactSpace (Set.Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨F, hF_cover⟩ := CompactSpace.elim_nhds_subcover U hU_nhds
  let R : ℝ := if hF : F.Nonempty then F.sup' hF R_fn else 1
  have hR_nonneg : 0 ≤ R := by
    dsimp only [R]
    split_ifs with hF
    · obtain ⟨t₀, ht₀⟩ := hF
      exact (hR_pos t₀).le.trans (Finset.le_sup' R_fn ht₀)
    · exact zero_le_one
  refine ⟨R, hR_nonneg, fun t ht v hv ↦ ?_⟩
  have ht_mem : (⟨t, ht⟩ : Set.Icc 0 T) ∈ ⋃ i ∈ F, U i := by
    rw [hF_cover]
    exact Set.mem_univ _
  rw [Set.mem_iUnion₂] at ht_mem
  obtain ⟨t₀, ht₀_F, ht_U⟩ := ht_mem
  have hv_ball : v ∈ Metric.ball (0 : StateDeriv n) (R_fn t₀) := ht_U hv
  rw [Metric.mem_ball, dist_zero_right] at hv_ball
  have hF_ne : F.Nonempty := ⟨t₀, ht₀_F⟩
  have hR_eq : R = F.sup' hF_ne R_fn := dite_eq_left_of_eq_true (eq_true hF_ne)
  have hle_R : R_fn t₀ ≤ R := by
    rw [hR_eq]
    exact Finset.le_sup' R_fn ht₀_F
  exact hv_ball.le.trans hle_R

private lemma exists_measurable_minNorm_selector {n : ℕ} {T : ℝ}
    {D_pt : ℝ → Set (StateDeriv n)}
    (hD : ∀ t ∈ Set.Icc 0 T, (D_pt t).Nonempty ∧ IsCompact (D_pt t))
    (hD_uhc : UpperHemicontinuous (fun t : Set.Icc 0 T ↦ D_pt t.1)) :
    ∃ v_bar : ℝ → StateDeriv n,
      AEStronglyMeasurable v_bar (intervalMeasure T) ∧
      (∀ t ∈ Set.Icc 0 T, v_bar t ∈ D_pt t) ∧
      (∀ t ∈ Set.Icc 0 T, ‖v_bar t‖ ^ 2 = pointwiseMinNormSq D_pt t) := by
  let _ : MeasurableSpace (StateDeriv n) := borel (StateDeriv n)
  have : BorelSpace (StateDeriv n) := ⟨rfl⟩
  let Γ : Set.Icc 0 T → Set (StateDeriv n) := fun t ↦ D_pt t.1
  let F : Set.Icc 0 T → StateDeriv n → ℝ := fun _ w ↦ -(‖w‖ ^ 2)
  have hF_usc : UpperSemicontinuous (Function.uncurry F) :=
    ((continuous_snd.norm.pow 2).neg).upperSemicontinuous
  obtain ⟨σ, hσ_meas, _, hσ_mem, hσ_val⟩ :=
    MeasureTheory.exists_measurable_mem_argmaxCorrespondence_of_upperSemicontinuous
      (fun t ↦ (hD t.1 t.2).1) (fun t ↦ (hD t.1 t.2).2) hD_uhc hF_usc
  let v_bar : ℝ → StateDeriv n := fun t ↦
    if ht : t ∈ Set.Icc 0 T then σ ⟨t, ht⟩ else 0
  have hσ_sub_meas : Measurable (fun x : Set.Icc (0 : ℝ) T ↦ σ x) := hσ_meas
  have hv_bar_meas : Measurable v_bar :=
    Measurable.dite hσ_sub_meas measurable_const measurableSet_Icc
  have hv_bar_sub : ∀ t ∈ Set.Icc 0 T, v_bar t ∈ D_pt t := fun t ht ↦ by
    dsimp only [v_bar]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact hσ_mem ⟨t, ht⟩
  have hv_bar_pt : ∀ t ∈ Set.Icc 0 T, ‖v_bar t‖ ^ 2 = pointwiseMinNormSq D_pt t := by
    intro t ht
    have hv_eq : v_bar t = σ ⟨t, ht⟩ := by
      dsimp only [v_bar]
      rw [dite_eq_left_of_eq_true (eq_true ht)]
    rw [hv_eq]
    have hval := hσ_val ⟨t, ht⟩
    rw [MeasureTheory.correspondenceSup_apply] at hval
    have himg : F ⟨t, ht⟩ '' Γ ⟨t, ht⟩ =
        (- ·) '' ((fun w : StateDeriv n ↦ ‖w‖ ^ 2) '' D_pt t) := by
      ext r
      simp [F, Γ, neg_eq_iff_eq_neg]
    rw [himg] at hval
    have hne_sq : ((fun w : StateDeriv n ↦ ‖w‖ ^ 2) '' D_pt t).Nonempty :=
      (hD t ht).1.image _
    have hbdd_sq : BddBelow ((fun w : StateDeriv n ↦ ‖w‖ ^ 2) '' D_pt t) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨w, _, rfl⟩
      exact sq_nonneg ‖w‖
    rw [sSup_neg_image_eq_neg_sInf hne_sq hbdd_sq] at hval
    dsimp only [F] at hval
    rw [pointwiseMinNormSq_def]
    linarith
  exact ⟨v_bar, hv_bar_meas.aestronglyMeasurable, hv_bar_sub, hv_bar_pt⟩

/-- **Pointwise minimum-norm reduction (`\label{20}`, lines 474–499)**: for $0 \le T$ and an upper
hemicontinuous compact-valued multifunction $t \mapsto D_{\mathrm{pt}}(t)$ on $[0, T]$, there
exists a measurable, uniformly bounded selector $\overline{v} \in
\mathrm{integralSubdiffFuncs}\,T\,(\lambda \_ \, t \mapsto D_{\mathrm{pt}}(t))\,0$ minimizing
$\|v(t)\|^2$ pointwise for every $t \in [0, T]$ and realizing
$$\int_0^T \min_{v \in D_{\mathrm{pt}}(t)} \|v\|^2\,dt =
  \inf_{v} \int_0^T \|v(t)\|^2\,dt.$$ -/
theorem pointwise_minNorm_reduction {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {D_pt : ℝ → Set (StateDeriv n)}
    (hD : ∀ t ∈ Set.Icc 0 T, (D_pt t).Nonempty ∧ IsCompact (D_pt t))
    (hD_uhc : UpperHemicontinuous (fun t : Set.Icc 0 T ↦ D_pt t.1)) :
    ∃ v_bar : ℝ → StateDeriv n,
      AEStronglyMeasurable v_bar (intervalMeasure T) ∧
      v_bar ∈ integralSubdiffFuncs T (fun _ t ↦ D_pt t) 0 ∧
      (∀ t ∈ Set.Icc 0 T, ‖v_bar t‖ ^ 2 = pointwiseMinNormSq D_pt t) ∧
      IntervalIntegrable (pointwiseMinNormSq D_pt) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, pointwiseMinNormSq D_pt t) =
        sInf ((fun v : ℝ → StateDeriv n ↦ ∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2) ''
          integralSubdiffFuncs T (fun _ t ↦ D_pt t) 0) := by
  obtain ⟨R, _, hR_bound⟩ :=
    uniform_bound_of_upperHemicontinuous_compact (fun t ht ↦ (hD t ht).2) hD_uhc
  obtain ⟨v_bar, hv_bar_aemeas, hv_bar_sub, hv_bar_pt⟩ :=
    exists_measurable_minNorm_selector hD hD_uhc
  have hv_bar_props : v_bar ∈ integralSubdiffFuncs T (fun _ t ↦ D_pt t) 0 :=
    ⟨hv_bar_aemeas,
      ⟨R, fun t ht ↦ hR_bound t ht (v_bar t) (hv_bar_sub t ht)⟩, hv_bar_sub⟩
  have hint_v_sq : ∀ v ∈ integralSubdiffFuncs T (fun _ t ↦ D_pt t) 0,
      IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume 0 T := by
    rintro v ⟨hv_aemeas, ⟨M_v, hv_b⟩, _⟩
    have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hint_Icc : IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Set.Icc 0 T) volume := by
      refine Integrable.of_bound (hv_aemeas.norm.pow 2) (max M_v 0 ^ 2) ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hv_b t ht).trans (le_max_left _ _)) 2
    exact hint_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_vbar : IntervalIntegrable (fun t ↦ ‖v_bar t‖ ^ 2) volume 0 T :=
    hint_v_sq v_bar hv_bar_props
  have hint_min : IntervalIntegrable (pointwiseMinNormSq D_pt) volume 0 T := by
    refine hint_vbar.congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le hT] at ht
    exact hv_bar_pt t (Set.Ioc_subset_Icc_self ht)
  have h_int_eq_vbar : (∫ t in (0 : ℝ)..T, pointwiseMinNormSq D_pt t) =
      ∫ t in (0 : ℝ)..T, ‖v_bar t‖ ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_iff, Set.uIoc_of_le hT]
    refine measure_mono_null (fun t ht ↦ ?_) measure_empty
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at ht
    exfalso
    exact ht.2 (hv_bar_pt t (Set.Ioc_subset_Icc_self ht.1)).symm
  have h_le_each : ∀ v ∈ integralSubdiffFuncs T (fun _ t ↦ D_pt t) 0,
      (∫ t in (0 : ℝ)..T, pointwiseMinNormSq D_pt t) ≤ ∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2 := by
    rintro v ⟨hv_aemeas, hv_bdd, hv_mem⟩
    refine intervalIntegral.integral_mono_on hT hint_min
      (hint_v_sq v ⟨hv_aemeas, hv_bdd, hv_mem⟩) fun t ht ↦ ?_
    rw [pointwiseMinNormSq_def]
    have hbdd_sq : BddBelow ((fun w : StateDeriv n ↦ ‖w‖ ^ 2) '' D_pt t) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨w, _, rfl⟩
      exact sq_nonneg ‖w‖
    exact csInf_le hbdd_sq ⟨v t, hv_mem t ht, rfl⟩
  refine ⟨v_bar, hv_bar_aemeas, hv_bar_props, hv_bar_pt, hint_min, ?_⟩
  apply le_antisymm
  · refine le_csInf ⟨∫ t in (0 : ℝ)..T, ‖v_bar t‖ ^ 2, v_bar, hv_bar_props, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact h_le_each v hv
  · have hbdd_int : BddBelow ((fun v : ℝ → StateDeriv n ↦ ∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2) ''
        integralSubdiffFuncs T (fun _ t ↦ D_pt t) 0) := by
      refine ⟨∫ t in (0 : ℝ)..T, pointwiseMinNormSq D_pt t, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact h_le_each v hv
    rw [h_int_eq_vbar]
    exact csInf_le hbdd_int ⟨v_bar, hv_bar_props, rfl⟩

/-- Equality between the integrated pointwise minimum norm squared and the infimum of $\|V\|^2$
over $V \in \underline{\partial} J(\xi) \subseteq L_2^{2n}[0, T]$ (eq. `\label{20}`, line 498). -/
theorem pointwise_minNorm_eq_minNormSubgrad_sq {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {D_pt : ℝ → Set (StateDeriv n)}
    (hD : ∀ t ∈ Set.Icc 0 T, (D_pt t).Nonempty ∧ IsCompact (D_pt t))
    (hD_uhc : UpperHemicontinuous (fun t : Set.Icc 0 T ↦ D_pt t.1)) :
    (∫ t in (0 : ℝ)..T, pointwiseMinNormSq D_pt t) =
      sInf ((fun V : L2Space n T ↦ ‖V‖ ^ 2) '' integralSubdiff T (fun _ t ↦ D_pt t) 0) := by
  have himg : ((fun V : L2Space n T ↦ ‖V‖ ^ 2) '' integralSubdiff T (fun _ t ↦ D_pt t) 0) =
      ((fun v : ℝ → StateDeriv n ↦ ∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2) ''
        integralSubdiffFuncs T (fun _ t ↦ D_pt t) 0) := by
    ext r
    simp only [Set.mem_image, integralSubdiff_def, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨v, hv, ?_⟩
      rw [norm_sq_toLpProd_eq_l2NormSq hT (memLp_of_integralSubdiffFuncs hv), l2NormSq_def]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨toLpProd (memLp_of_integralSubdiffFuncs hv), ⟨v, hv, rfl⟩, ?_⟩
      rw [norm_sq_toLpProd_eq_l2NormSq hT (memLp_of_integralSubdiffFuncs hv), l2NormSq_def]
  rw [himg]
  obtain ⟨_, _, _, _, _, h_eq⟩ := pointwise_minNorm_reduction hT hD hD_uhc
  exact h_eq

/-! ### `Lemma 1`: $L_2$-convergence of uniform piecewise linear interpolation (lines 507–514) -/

private lemma volume_iUnion_fin_Ioo_le {r : ℕ} (a b : Fin r → ℝ) (hab : ∀ k : Fin r, a k ≤ b k) :
    volume (⋃ k : Fin r, Set.Ioo (a k) (b k)) ≤ ENNReal.ofReal (∑ k : Fin r, (b k - a k)) := by
  calc
    volume (⋃ k : Fin r, Set.Ioo (a k) (b k)) ≤ ∑ k : Fin r, volume (Set.Ioo (a k) (b k)) :=
      measure_iUnion_fintype_le _ _
    _ = ∑ k : Fin r, ENNReal.ofReal (b k - a k) := by
      refine Finset.sum_congr rfl fun k _ ↦ Real.volume_Ioo
    _ = ENNReal.ofReal (∑ k : Fin r, (b k - a k)) :=
      (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sub_nonneg.mpr (hab k)).symm

private lemma volume_iUnion_fin_ball_le {r : ℕ} (c : Fin r → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (⋃ k : Fin r, Set.Ioo (c k - ρ) (c k + ρ)) ≤
      ENNReal.ofReal ((r : ℝ) * (2 * ρ)) := by
  have hle : ∀ k : Fin r, c k - ρ ≤ c k + ρ := fun k ↦ by linarith
  calc
    volume (⋃ k : Fin r, Set.Ioo (c k - ρ) (c k + ρ)) ≤
        ENNReal.ofReal (∑ k : Fin r, ((c k + ρ) - (c k - ρ))) :=
      volume_iUnion_fin_Ioo_le _ _ hle
    _ = ENNReal.ofReal ((r : ℝ) * (2 * ρ)) := by
      congr 1
      simp only [add_sub_sub_cancel, ← two_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]

private lemma volume_biUnion_finset_ball_le (S : Finset ℝ) (ρ : ℝ) :
    volume (⋃ s ∈ S, Set.Ioo (s - ρ) (s + ρ)) ≤ ENNReal.ofReal ((S.card : ℝ) * (2 * ρ)) := by
  calc
    volume (⋃ s ∈ S, Set.Ioo (s - ρ) (s + ρ)) ≤
        ∑ s ∈ S, volume (Set.Ioo (s - ρ) (s + ρ)) :=
      measure_biUnion_finset_le _ _
    _ = ∑ _s ∈ S, ENNReal.ofReal (2 * ρ) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Real.volume_Ioo]
      congr 1
      ring
    _ = ENNReal.ofReal ((S.card : ℝ) * (2 * ρ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp

/-- **`Lemma 1` (lines 507–514)**: let $p \in L_\infty^1[0, T]$ ($T > 0$) be measurable on $[0, T]$
and satisfy the condition that for every $\overline{\delta} > 0$, $p$ is piecewise continuous on
$[0, T]$ outside finitely many open intervals $(\overline{t}_{1,k}, \overline{t}_{2,k})$ of total
length at most $\overline{\delta}$. Let $L_N$ be the uniform piecewise linear interpolant of $p$ on
the uniform partition of $[0, T]$ into $N$ subintervals. Then for every $\varepsilon > 0$ there
exists $\overline{N}(\varepsilon) \in \mathbb{N}$ such that $\|L_N - p\|_{L_2^1[0, T]}^2 \le
\varepsilon$ for all $N > \overline{N}(\varepsilon)$. -/
theorem lemma_one_piecewiseLinear_L2_convergence {T : ℝ} (hT : 0 < T) {p : ℝ → ℝ}
    (hbound : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, |p t| ≤ M)
    (hmeas : AEStronglyMeasurable p (intervalMeasure T))
    (hpc : ∀ δ_bar > 0, ∃ (r : ℕ) (a b : Fin r → ℝ),
      (∀ k : Fin r, 0 ≤ a k ∧ a k ≤ b k ∧ b k ≤ T) ∧
      (∑ k : Fin r, (b k - a k)) ≤ δ_bar ∧
      ∃ S : Finset ℝ, ContinuousOn p
        (Set.Icc 0 T \ ((⋃ k : Fin r, Set.Ioo (a k) (b k)) ∪ (S : Set ℝ)))) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) (hN : 0 < N), N₀ < N →
      ∫ t in (0 : ℝ)..T,
        ((IntervalSubdivision.uniform hT.le N hN).piecewiseLinear p t - p t) ^ 2 ≤ ε := by
  obtain ⟨M, hM⟩ := hbound
  set M₀ : ℝ := max M 1
  have hM₀_ge1 : 1 ≤ M₀ := le_max_right M 1
  have hM₀_pos : 0 < M₀ := by linarith
  have hp_M₀ : ∀ t ∈ Set.Icc 0 T, |p t| ≤ M₀ := fun t ht ↦ (hM t ht).trans (le_max_left M 1)
  have hp_maps : Set.MapsTo p (Set.Icc 0 T) (Set.Icc (-M₀) M₀) := fun t ht ↦
    abs_le.mp (hp_M₀ t ht)
  set C_sq : ℝ := (2 * M₀) ^ 2
  have hC_pos : 0 < C_sq := by positivity
  intro ε hε
  set δ_bar : ℝ := ε / (4 * (C_sq + 1))
  have hδ_bar_pos : 0 < δ_bar := div_pos hε (by positivity)
  obtain ⟨r, a, b, hab, hsum, S, hp_cont⟩ := hpc δ_bar hδ_bar_pos
  set denom : ℝ := 2 * (r : ℝ) + 2 * (S.card : ℝ) + 1
  have hdenom_pos : 0 < denom := by positivity
  set η : ℝ := δ_bar / (4 * denom)
  have hη_pos : 0 < η := div_pos hδ_bar_pos (by positivity)
  let U_inner : Set ℝ :=
    (⋃ k : Fin r, Set.Ioo (a k) (b k)) ∪ (⋃ s ∈ S, Set.Ioo (s - η) (s + η))
  let U_outer : Set ℝ :=
    U_inner ∪ (⋃ k : Fin r, Set.Ioo (a k - η) (a k + η)) ∪
      (⋃ k : Fin r, Set.Ioo (b k - η) (b k + η)) ∪
      (⋃ s ∈ S, Set.Ioo (s - 2 * η) (s + 2 * η))
  have hU_inner_open : IsOpen U_inner :=
    (isOpen_iUnion fun _ ↦ isOpen_Ioo).union (isOpen_biUnion fun _ _ ↦ isOpen_Ioo)
  have hU_outer_open : IsOpen U_outer :=
    (((hU_inner_open.union (isOpen_iUnion fun _ ↦ isOpen_Ioo)).union
      (isOpen_iUnion fun _ ↦ isOpen_Ioo)).union
      (isOpen_biUnion fun _ _ ↦ isOpen_Ioo))
  let K_inner : Set ℝ := Set.Icc 0 T \ U_inner
  let K_outer : Set ℝ := Set.Icc 0 T \ U_outer
  have hK_inner_comp : IsCompact K_inner := isCompact_Icc.diff hU_inner_open
  have hK_inner_sub :
      K_inner ⊆ Set.Icc 0 T \ ((⋃ k : Fin r, Set.Ioo (a k) (b k)) ∪ (S : Set ℝ)) := by
    intro t ht
    refine ⟨ht.1, fun hmem ↦ ht.2 ?_⟩
    rcases hmem with hmem | hmem
    · exact Or.inl hmem
    · refine Or.inr ?_
      rw [Set.mem_iUnion₂]
      exact ⟨t, hmem, by constructor <;> linarith⟩
  have hp_unif : UniformContinuousOn p K_inner :=
    hK_inner_comp.uniformContinuousOn_of_continuous (hp_cont.mono hK_inner_sub)
  set ε_unif : ℝ := Real.sqrt (ε / (2 * T))
  have hε_unif_pos : 0 < ε_unif := Real.sqrt_pos.mpr (div_pos hε (by positivity))
  obtain ⟨δ_unif, hδ_unif_pos, hδ_unif_spec⟩ :=
    Metric.uniformContinuousOn_iff.mp hp_unif ε_unif hε_unif_pos
  set step_max : ℝ := min η δ_unif
  have hstep_pos : 0 < step_max := lt_min hη_pos hδ_unif_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / step_max)
  have hvol_outer : volume U_outer ≤ ENNReal.ofReal (2 * δ_bar) := by
    have h1 := volume_iUnion_fin_Ioo_le a b (fun k ↦ (hab k).2.1)
    have h2 := volume_biUnion_finset_ball_le S η
    have h3 := volume_iUnion_fin_ball_le a hη_pos.le
    have h4 := volume_iUnion_fin_ball_le b hη_pos.le
    have h5 := volume_biUnion_finset_ball_le S (2 * η)
    have h_u1 : volume U_inner ≤
        volume (⋃ k : Fin r, Set.Ioo (a k) (b k)) +
          volume (⋃ s ∈ S, Set.Ioo (s - η) (s + η)) :=
      measure_union_le _ _
    have h_u2 : volume (U_inner ∪ (⋃ k : Fin r, Set.Ioo (a k - η) (a k + η))) ≤
        volume U_inner + volume (⋃ k : Fin r, Set.Ioo (a k - η) (a k + η)) :=
      measure_union_le _ _
    have h_u3 : volume (U_inner ∪ (⋃ k : Fin r, Set.Ioo (a k - η) (a k + η)) ∪
          (⋃ k : Fin r, Set.Ioo (b k - η) (b k + η))) ≤
        volume (U_inner ∪ (⋃ k : Fin r, Set.Ioo (a k - η) (a k + η))) +
          volume (⋃ k : Fin r, Set.Ioo (b k - η) (b k + η)) :=
      measure_union_le _ _
    have h_u4 : volume U_outer ≤
        volume (U_inner ∪ (⋃ k : Fin r, Set.Ioo (a k - η) (a k + η)) ∪
          (⋃ k : Fin r, Set.Ioo (b k - η) (b k + η))) +
          volume (⋃ s ∈ S, Set.Ioo (s - 2 * η) (s + 2 * η)) :=
      measure_union_le _ _
    have h_union : volume U_outer ≤
        volume (⋃ k : Fin r, Set.Ioo (a k) (b k)) +
        volume (⋃ s ∈ S, Set.Ioo (s - η) (s + η)) +
        volume (⋃ k : Fin r, Set.Ioo (a k - η) (a k + η)) +
        volume (⋃ k : Fin r, Set.Ioo (b k - η) (b k + η)) +
        volume (⋃ s ∈ S, Set.Ioo (s - 2 * η) (s + 2 * η)) := by
      calc
        volume U_outer ≤
            volume (U_inner ∪ (⋃ k : Fin r, Set.Ioo (a k - η) (a k + η)) ∪
              (⋃ k : Fin r, Set.Ioo (b k - η) (b k + η))) +
              volume (⋃ s ∈ S, Set.Ioo (s - 2 * η) (s + 2 * η)) := h_u4
        _ ≤ volume (U_inner ∪ (⋃ k : Fin r, Set.Ioo (a k - η) (a k + η))) +
              volume (⋃ k : Fin r, Set.Ioo (b k - η) (b k + η)) +
              volume (⋃ s ∈ S, Set.Ioo (s - 2 * η) (s + 2 * η)) :=
          add_le_add h_u3 le_rfl
        _ ≤ volume U_inner +
              volume (⋃ k : Fin r, Set.Ioo (a k - η) (a k + η)) +
              volume (⋃ k : Fin r, Set.Ioo (b k - η) (b k + η)) +
              volume (⋃ s ∈ S, Set.Ioo (s - 2 * η) (s + 2 * η)) :=
          add_le_add (add_le_add h_u2 le_rfl) le_rfl
        _ ≤ volume (⋃ k : Fin r, Set.Ioo (a k) (b k)) +
              volume (⋃ s ∈ S, Set.Ioo (s - η) (s + η)) +
              volume (⋃ k : Fin r, Set.Ioo (a k - η) (a k + η)) +
              volume (⋃ k : Fin r, Set.Ioo (b k - η) (b k + η)) +
              volume (⋃ s ∈ S, Set.Ioo (s - 2 * η) (s + 2 * η)) :=
          add_le_add (add_le_add (add_le_add h_u1 le_rfl) le_rfl) le_rfl
    have hsum_nn : 0 ≤ ∑ k : Fin r, (b k - a k) :=
      Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (hab k).2.1
    have h_algebra : (∑ k : Fin r, (b k - a k)) +
        (S.card : ℝ) * (2 * η) + (r : ℝ) * (2 * η) +
        (r : ℝ) * (2 * η) + (S.card : ℝ) * (2 * (2 * η)) ≤ 2 * δ_bar := by
      have h_eta_sum : (S.card : ℝ) * (2 * η) + (r : ℝ) * (2 * η) +
          (r : ℝ) * (2 * η) + (S.card : ℝ) * (2 * (2 * η)) ≤
          4 * denom * η := by
        dsimp only [denom]
        nlinarith [show (0 : ℝ) ≤ (r : ℝ) by positivity,
          show (0 : ℝ) ≤ (S.card : ℝ) by positivity, hη_pos.le]
      have h_eta_eq : 4 * denom * η = δ_bar := by
        dsimp only [η]
        field_simp [hdenom_pos.ne']
      linarith
    have h_sum_enn :
        ENNReal.ofReal (∑ k : Fin r, (b k - a k)) +
          ENNReal.ofReal ((S.card : ℝ) * (2 * η)) +
          ENNReal.ofReal ((r : ℝ) * (2 * η)) +
          ENNReal.ofReal ((r : ℝ) * (2 * η)) +
          ENNReal.ofReal ((S.card : ℝ) * (2 * (2 * η))) =
        ENNReal.ofReal ((∑ k : Fin r, (b k - a k)) +
          (S.card : ℝ) * (2 * η) + (r : ℝ) * (2 * η) +
          (r : ℝ) * (2 * η) + (S.card : ℝ) * (2 * (2 * η))) := by
      rw [← ENNReal.ofReal_add hsum_nn (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have h_le5 : volume U_outer ≤
        ENNReal.ofReal (∑ k : Fin r, (b k - a k)) +
        ENNReal.ofReal ((S.card : ℝ) * (2 * η)) +
        ENNReal.ofReal ((r : ℝ) * (2 * η)) +
        ENNReal.ofReal ((r : ℝ) * (2 * η)) +
        ENNReal.ofReal ((S.card : ℝ) * (2 * (2 * η))) :=
      h_union.trans (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5)
    rw [h_sum_enn] at h_le5
    exact h_le5.trans (ENNReal.ofReal_le_ofReal h_algebra)
  refine ⟨N₀, fun N hN hN_gt ↦ ?_⟩
  let P : IntervalSubdivision 0 T := IntervalSubdivision.uniform hT.le N hN
  let L_N : ℝ → ℝ := P.piecewiseLinear p
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep_lt : T / (N : ℝ) < step_max := by
    have hlt1 : T / step_max < (N : ℝ) := hN₀.trans (Nat.cast_lt.mpr hN_gt)
    rw [div_lt_iff₀ hstep_pos] at hlt1
    rw [div_lt_iff₀ hN_pos]
    linarith
  have hLN_maps : Set.MapsTo L_N (Set.Icc 0 T) (Set.Icc (-M₀) M₀) :=
    P.mapsTo_piecewiseLinear_of_convex (convex_Icc (-M₀) M₀) hp_maps
  have herr_bound : ∀ t ∈ Set.Icc 0 T, 0 ≤ (L_N t - p t) ^ 2 ∧ (L_N t - p t) ^ 2 ≤ C_sq := by
    intro t ht
    refine ⟨sq_nonneg _, ?_⟩
    have hL_abs : |L_N t| ≤ M₀ := abs_le.mpr (hLN_maps ht)
    have hdiff_abs : |L_N t - p t| ≤ 2 * M₀ := by
      calc
        |L_N t - p t| ≤ |L_N t| + |p t| := abs_sub _ _
        _ ≤ M₀ + M₀ := add_le_add hL_abs (hp_M₀ t ht)
        _ = 2 * M₀ := by ring
    have hsq : |L_N t - p t| ^ 2 ≤ (2 * M₀) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
    simpa [sq_abs, C_sq] using hsq
  have hnear_K_inner : ∀ {t w : ℝ}, t ∈ K_outer → w ∈ Set.Icc 0 T → |w - t| < η →
      w ∈ K_inner := by
    intro t w ht hw hdist
    refine ⟨hw, fun hw_in ↦ ht.2 ?_⟩
    rcases hw_in with hw_in | hw_in
    · rw [Set.mem_iUnion] at hw_in
      obtain ⟨k, hwk⟩ := hw_in
      have ht_not : t ∉ Set.Ioo (a k) (b k) := fun htk ↦
        ht.2 (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, htk⟩)))))
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht_not
      rcases ht_not with hta | htb
      · refine Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩)))
        rw [abs_lt] at hdist
        constructor <;> linarith [hwk.1, hwk.2]
      · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩))
        rw [abs_lt] at hdist
        constructor <;> linarith [hwk.1, hwk.2]
    · rw [Set.mem_iUnion₂] at hw_in
      obtain ⟨s, hsS, hws⟩ := hw_in
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨s, hsS, ?_⟩)
      rw [abs_lt] at hdist
      constructor <;> linarith [hws.1, hws.2]
  have herr_K_outer : ∀ t ∈ K_outer, (L_N t - p t) ^ 2 ≤ ε / (2 * T) := by
    intro t ht
    obtain ⟨i, hi_cell⟩ := P.exists_mem_Icc ht.1
    set u₀ : ℝ := P.pts i.castSucc
    set u₁ : ℝ := P.pts i.succ
    have hu₀_Icc : u₀ ∈ Set.Icc 0 T := P.pts_mem_Icc i.castSucc
    have hu₁_Icc : u₁ ∈ Set.Icc 0 T := P.pts_mem_Icc i.succ
    have hcell_len : u₁ - u₀ ≤ T / (N : ℝ) := by
      calc
        u₁ - u₀ ≤ P.mesh := P.sub_le_mesh i
        _ = (T - 0) / (N : ℝ) := IntervalSubdivision.mesh_uniform hT.le N hN
        _ = T / (N : ℝ) := by ring
    have hu₀_dist : |u₀ - t| < η :=
      abs_lt.mpr ⟨by linarith [hi_cell.1, hi_cell.2, hstep_lt.trans_le (min_le_left η δ_unif)],
        by linarith [hi_cell.1, hi_cell.2, hstep_lt.trans_le (min_le_left η δ_unif)]⟩
    have hu₁_dist : |u₁ - t| < η :=
      abs_lt.mpr ⟨by linarith [hi_cell.1, hi_cell.2, hstep_lt.trans_le (min_le_left η δ_unif)],
        by linarith [hi_cell.1, hi_cell.2, hstep_lt.trans_le (min_le_left η δ_unif)]⟩
    have hu₀_dist_unif : |u₀ - t| < δ_unif :=
      abs_lt.mpr ⟨by linarith [hi_cell.1, hi_cell.2, hstep_lt.trans_le (min_le_right η δ_unif)],
        by linarith [hi_cell.1, hi_cell.2, hstep_lt.trans_le (min_le_right η δ_unif)]⟩
    have hu₁_dist_unif : |u₁ - t| < δ_unif :=
      abs_lt.mpr ⟨by linarith [hi_cell.1, hi_cell.2, hstep_lt.trans_le (min_le_right η δ_unif)],
        by linarith [hi_cell.1, hi_cell.2, hstep_lt.trans_le (min_le_right η δ_unif)]⟩
    have ht_inner : t ∈ K_inner := hnear_K_inner ht ht.1 (by simpa using hη_pos)
    have hu₀_inner : u₀ ∈ K_inner := hnear_K_inner ht hu₀_Icc hu₀_dist
    have hu₁_inner : u₁ ∈ K_inner := hnear_K_inner ht hu₁_Icc hu₁_dist
    have hpu₀ : |p u₀ - p t| < ε_unif := by
      rw [← Real.dist_eq]
      exact hδ_unif_spec u₀ hu₀_inner t ht_inner (by rwa [Real.dist_eq])
    have hpu₁ : |p u₁ - p t| < ε_unif := by
      rw [← Real.dist_eq]
      exact hδ_unif_spec u₁ hu₁_inner t ht_inner (by rwa [Real.dist_eq])
    set θ : ℝ := (t - u₀) / (u₁ - u₀)
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := P.subintervalRatio_mem_Icc i hi_cell
    have hLN_eq : L_N t = (1 - θ) * p u₀ + θ * p u₁ := by
      dsimp only [L_N, u₀, u₁, θ]
      rw [P.piecewiseLinear_eq_lineMap p i hi_cell, AffineMap.lineMap_apply_module, smul_eq_mul,
        smul_eq_mul]
    have hdiff_le : |L_N t - p t| ≤ ε_unif := by
      have hdecomp : L_N t - p t = (1 - θ) * (p u₀ - p t) + θ * (p u₁ - p t) := by
        rw [hLN_eq]
        ring
      rw [hdecomp]
      calc
        |(1 - θ) * (p u₀ - p t) + θ * (p u₁ - p t)| ≤
            |(1 - θ) * (p u₀ - p t)| + |θ * (p u₁ - p t)| := abs_add_le _ _
        _ = (1 - θ) * |p u₀ - p t| + θ * |p u₁ - p t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ_mem.2), abs_of_nonneg hθ_mem.1]
        _ ≤ (1 - θ) * ε_unif + θ * ε_unif :=
          add_le_add (mul_le_mul_of_nonneg_left hpu₀.le (sub_nonneg.mpr hθ_mem.2))
            (mul_le_mul_of_nonneg_left hpu₁.le hθ_mem.1)
        _ = ε_unif := by ring
    have hsq : |L_N t - p t| ^ 2 ≤ ε_unif ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
    rw [sq_abs] at hsq
    calc
      (L_N t - p t) ^ 2 ≤ ε_unif ^ 2 := hsq
      _ = ε / (2 * T) := Real.sq_sqrt (by positivity)
  let f_err : ℝ → ℝ := fun t ↦ (L_N t - p t) ^ 2
  have hLN_aemeas : AEStronglyMeasurable L_N (intervalMeasure T) :=
    (P.continuousOn_piecewiseLinear p).aestronglyMeasurable measurableSet_Icc
  have hf_aemeas : AEStronglyMeasurable f_err (intervalMeasure T) :=
    (hLN_aemeas.sub hmeas).pow 2
  have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
  have hf_int : Integrable f_err (intervalMeasure T) := by
    refine Integrable.of_bound hf_aemeas C_sq ?_
    rw [intervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (herr_bound t ht).1]
    exact (herr_bound t ht).2
  have hK_outer_meas : MeasurableSet K_outer :=
    measurableSet_Icc.diff hU_outer_open.measurableSet
  have h_int_split :
      ∫ t in (0 : ℝ)..T, f_err t =
        (∫ t in K_outer, f_err t ∂(intervalMeasure T)) +
          ∫ t in K_outerᶜ, f_err t ∂(intervalMeasure T) := by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc,
      ← intervalMeasure_def]
    exact (MeasureTheory.integral_add_compl hK_outer_meas hf_int).symm
  have h_part1 : ∫ t in K_outer, f_err t ∂(intervalMeasure T) ≤ ε / 2 := by
    have h_fin_K : (intervalMeasure T) K_outer < ⊤ := by
      have hle_univ : (intervalMeasure T) K_outer ≤ (intervalMeasure T) Set.univ :=
        measure_mono (Set.subset_univ _)
      refine lt_of_le_of_lt hle_univ ?_
      rw [intervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
      exact ENNReal.ofReal_lt_top
    have h_norm1 : ‖∫ t in K_outer, f_err t ∂(intervalMeasure T)‖ ≤
        (ε / (2 * T)) * (intervalMeasure T).real K_outer := by
      refine MeasureTheory.norm_setIntegral_le_of_norm_le_const h_fin_K fun t ht ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (herr_bound t ht.1).1]
      exact herr_K_outer t ht
    have h_meas_real : (intervalMeasure T).real K_outer ≤ T := by
      have hle_univ : (intervalMeasure T) K_outer ≤ (intervalMeasure T) Set.univ :=
        measure_mono (Set.subset_univ _)
      have huniv_eq : (intervalMeasure T).real Set.univ = T := by
        rw [Measure.real, intervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc,
          sub_zero, ENNReal.toReal_ofReal hT.le]
      exact (ENNReal.toReal_mono (measure_ne_top (intervalMeasure T) Set.univ) hle_univ).trans_eq
        huniv_eq
    calc
      ∫ t in K_outer, f_err t ∂(intervalMeasure T) ≤
          ‖∫ t in K_outer, f_err t ∂(intervalMeasure T)‖ := Real.le_norm_self _
      _ ≤ (ε / (2 * T)) * (intervalMeasure T).real K_outer := h_norm1
      _ ≤ (ε / (2 * T)) * T := mul_le_mul_of_nonneg_left h_meas_real (by positivity)
      _ = ε / 2 := by field_simp [hT.ne']
  have h_part2 : ∫ t in K_outerᶜ, f_err t ∂(intervalMeasure T) ≤ ε / 2 := by
    have h_restr_eq :
        (intervalMeasure T).restrict K_outerᶜ = volume.restrict (K_outerᶜ ∩ Set.Icc 0 T) := by
      rw [intervalMeasure_def, Measure.restrict_restrict hK_outer_meas.compl]
    have h_sub_U : K_outerᶜ ∩ Set.Icc 0 T ⊆ U_outer := by
      intro t ht
      by_contra hnot
      exact ht.1 ⟨ht.2, hnot⟩
    have h_vol_le : volume (K_outerᶜ ∩ Set.Icc 0 T) ≤ ENNReal.ofReal (2 * δ_bar) :=
      (measure_mono h_sub_U).trans hvol_outer
    have h_fin_U : volume (K_outerᶜ ∩ Set.Icc 0 T) < ⊤ :=
      lt_of_le_of_lt h_vol_le ENNReal.ofReal_lt_top
    have h_real_le : volume.real (K_outerᶜ ∩ Set.Icc 0 T) ≤ 2 * δ_bar := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_vol_le
      rw [ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    have h_norm2 : ‖∫ t in K_outerᶜ ∩ Set.Icc 0 T, f_err t‖ ≤
        C_sq * volume.real (K_outerᶜ ∩ Set.Icc 0 T) := by
      refine MeasureTheory.norm_setIntegral_le_of_norm_le_const h_fin_U fun t ht ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (herr_bound t ht.2).1]
      exact (herr_bound t ht.2).2
    have h_alg2 : C_sq * (2 * δ_bar) ≤ ε / 2 := by
      dsimp only [δ_bar]
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith
    calc
      ∫ t in K_outerᶜ, f_err t ∂(intervalMeasure T) =
          ∫ t in K_outerᶜ ∩ Set.Icc 0 T, f_err t := by rw [h_restr_eq]
      _ ≤ ‖∫ t in K_outerᶜ ∩ Set.Icc 0 T, f_err t‖ := Real.le_norm_self _
      _ ≤ C_sq * volume.real (K_outerᶜ ∩ Set.Icc 0 T) := h_norm2
      _ ≤ C_sq * (2 * δ_bar) := mul_le_mul_of_nonneg_left h_real_le hC_pos.le
      _ ≤ ε / 2 := h_alg2
  dsimp only [f_err] at h_int_split
  linarith

end Papers.arxiv_2205_01093
