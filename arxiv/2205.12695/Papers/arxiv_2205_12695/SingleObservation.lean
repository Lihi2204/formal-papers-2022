module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Dave Zachariah, Thomas
   B. Schön, "Surprises in adversarially-trained linear regression", arXiv:2205.12695 (v1),
   https://arxiv.org/abs/2205.12695. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12695.Interpolators

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Observation Trichotomy, Perpendicular-Slice Geometry, and Row-Space Projection

Formalization under standard Lean axioms of the exact single-observation ($n = 1$) phase transition
(including the piecewise-linear and perpendicular-slice geometry of Figure 6) and the orthonormal
row-space projection reduction for $\ell_2$-adversarial training from Section 3 of Antônio H.
Ribeiro, Dave Zachariah, and Thomas B. Schön, *Surprises in adversarially-trained linear
regression* (`arXiv:2205.12695v1`).

## Main declarations

* `Papers.«arxiv-2205.12695».isMinOn_empiricalAdvRisk_iff_of_lt`,
  `Papers.«arxiv-2205.12695».empiricalAdvRisk_single_lt_of_not_mulVec_eq`,
  `Papers.«arxiv-2205.12695».isMinOn_empiricalAdvRisk_single_iff`,
  `Papers.«arxiv-2205.12695».isMinOn_empiricalAdvRisk_l2_single_iff_eq`,
  `Papers.«arxiv-2205.12695».minimizer_lp_attacks_single`.
* `Papers.«arxiv-2205.12695».advComponentL2_single_piecewise_linear`,
  `Papers.«arxiv-2205.12695».advComponentL2_single_eq_abs_on_segment`,
  `Papers.«arxiv-2205.12695».empiricalAdvRisk_single_zero_lt_of_lt`,
  `Papers.«arxiv-2205.12695».advComponentL2_orth_slice_eq`,
  `Papers.«arxiv-2205.12695».advComponentL2_orth_slice_lt`.
* `Papers.«arxiv-2205.12695».exists_mul_eq_iff_mul_transpose_mul_eq`,
  `Papers.«arxiv-2205.12695».empiricalAdvRisk_l2_orth_decomp`,
  `Papers.«arxiv-2205.12695».empiricalAdvRisk_l2_orth_decomp_lt`,
  `Papers.«arxiv-2205.12695».orth_proj_eq_self_of_isMinOn_empiricalAdvRisk_l2`,
  `Papers.«arxiv-2205.12695».isMinOn_empiricalAdvRisk_l2_iff_reduced`,
  `Papers.«arxiv-2205.12695».minimizer_l2_attacks_single`.

## Source correspondence

From `main.tex` (`arXiv:2205.12695v1`, Section 3):

* Section 3 (`sec:minimizer-lp-attacks` and `sec:minimizer-l2-attacks` at $n = 1$,
  `main.tex` line 386): `minimizer_lp_attacks_single`, `minimizer_l2_attacks_single`,
  `exists_mul_eq_iff_mul_transpose_mul_eq`.
* Section 3.3 (`main.tex` lines 407–440) and Figure 6 (`fig:fi_plot`):
  `isMinOn_empiricalAdvRisk_single_iff`, `isMinOn_empiricalAdvRisk_l2_single_iff_eq`,
  `advComponentL2_single_piecewise_linear`, `advComponentL2_single_eq_abs_on_segment`,
  `empiricalAdvRisk_single_zero_lt_of_lt`, `advComponentL2_orth_slice_eq`,
  `advComponentL2_orth_slice_lt`, `empiricalAdvRisk_l2_orth_decomp`,
  `empiricalAdvRisk_l2_orth_decomp_lt`, `isMinOn_empiricalAdvRisk_l2_iff_reduced`.

## Formalization notes

In `arXiv:2205.12695v1`, `sec:minimizer-lp-attacks` and `sec:minimizer-l2-attacks` hold
unconditionally in the single-observation regime $n = 1$ (`minimizer_lp_attacks_single`,
`minimizer_l2_attacks_single`), whereas their $n \ge 2$ extensions fail under entrywise
$\gamma_{\min}$ and are repaired via right-inverse column-norm thresholds in
`Papers.«arxiv-2205.12695».Overparameterized` and `Papers.«arxiv-2205.12695».Counterexamples`.
-/

public section

noncomputable section

open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2205_12695

/-! ### 1. Single-Observation ($n = 1$) Proof, Figure 6 Trichotomy, and Perpendicular Slice -/

section SingleObservation

/-- General criterion equating global minimization of `ProbabilityTheory.empiricalAdvRisk` for
$\delta > 0$ with `IsMinNormInterpolator` whenever non-interpolators are strictly suboptimal. -/
theorem isMinOn_empiricalAdvRisk_iff_of_lt {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n m : ℕ} [NeZero n] {X : Matrix (Fin n) (Fin m) ℝ}
    {y : Fin n → ℝ} {δ : ℝ} (hδpos : 0 < δ)
    (hex : ∃ βStar : Fin m → ℝ, IsMinNormInterpolator q X y βStar)
    (hlt : ∀ {βStar β : Fin m → ℝ}, IsMinNormInterpolator q X y βStar → X *ᵥ β ≠ y →
      ProbabilityTheory.empiricalAdvRisk p X y δ βStar <
        ProbabilityTheory.empiricalAdvRisk p X y δ β)
    (β : Fin m → ℝ) :
    IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y δ) Set.univ β ↔
      IsMinNormInterpolator q X y β := by
  rw [isMinOn_iff]
  constructor
  · intro hmin
    have hxy : X *ᵥ β = y := by
      by_contra hneq
      obtain ⟨βStar, hStar⟩ := hex
      exact (hlt hStar hneq).not_ge (hmin βStar (Set.mem_univ βStar))
    refine (isMinNormInterpolator_iff q X y β).mpr ⟨hxy, fun β' hβ' ↦ ?_⟩
    have hrisk : ProbabilityTheory.empiricalAdvRisk p X y δ β ≤
        ProbabilityTheory.empiricalAdvRisk p X y δ β' :=
      hmin β' (Set.mem_univ β')
    rw [empiricalAdvRisk_eq_sq_of_mulVec_eq hpq hxy hδpos.le,
      empiricalAdvRisk_eq_sq_of_mulVec_eq hpq hβ' hδpos.le] at hrisk
    have hsq : ‖WithLp.toLp q β‖ ^ 2 ≤ ‖WithLp.toLp q β'‖ ^ 2 := by
      nlinarith [sq_pos_of_pos hδpos]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  · intro hStar β' _
    by_cases hβ' : X *ᵥ β' = y
    · rw [empiricalAdvRisk_eq_sq_of_mulVec_eq hpq hStar.mulVec_eq hδpos.le,
        empiricalAdvRisk_eq_sq_of_mulVec_eq hpq hβ' hδpos.le]
      have hnorm : ‖WithLp.toLp q β‖ ≤ ‖WithLp.toLp q β'‖ := hStar.norm_le hβ'
      gcongr
    · exact (hlt hStar hβ').le

/-- In the single-observation regime ($n = 1$) with $0 < \delta < \|x_1\|_p$, any non-interpolating
vector $\beta$ ($X\beta \ne y$) has strictly larger empirical $\ell_p$-adversarial risk than any
minimum-$\ell_q$-norm interpolator $\beta^\star$. -/
theorem empiricalAdvRisk_single_lt_of_not_mulVec_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {m : ℕ} {X : Matrix (Fin 1) (Fin m) ℝ} {y : Fin 1 → ℝ} {δ : ℝ}
    (hδpos : 0 < δ) (hδlt : δ < ‖WithLp.toLp p (X 0)‖) {βStar β : Fin m → ℝ}
    (hStar : IsMinNormInterpolator q X y βStar) (hneq : X *ᵥ β ≠ y) :
    ProbabilityTheory.empiricalAdvRisk p X y δ βStar <
      ProbabilityTheory.empiricalAdvRisk p X y δ β := by
  have hx_pos : 0 < ‖WithLp.toLp p (X 0)‖ := lt_trans hδpos hδlt
  have hx_ne : WithLp.toLp p (X 0) ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
  obtain ⟨u, hu_norm, hux⟩ :=
    ProbabilityTheory.exists_norm_eq_one_and_dotProduct_eq
      (ENNReal.isConjExponent_comm.mp hpq) hx_ne
  let r : ℝ := y 0 - (X *ᵥ β) 0
  have hr_ne : r ≠ 0 := by
    intro hr0
    apply hneq
    ext i
    rw [Fin.eq_zero i]
    exact (sub_eq_zero.mp hr0).symm
  have hr_pos : 0 < |r| := abs_pos.mpr hr_ne
  let βTilde : Fin m → ℝ := β + (r / ‖WithLp.toLp p (X 0)‖) • u.ofLp
  have hβTilde : X *ᵥ βTilde = y := by
    ext i
    rw [Fin.eq_zero i]
    change dotProduct (X 0) (β + (r / ‖WithLp.toLp p (X 0)‖) • u.ofLp) = y 0
    rw [dotProduct_add, dotProduct_smul, dotProduct_comm (X 0) u.ofLp, hux,
      smul_eq_mul, div_mul_cancel₀ _ hx_pos.ne']
    change (X *ᵥ β) 0 + (y 0 - (X *ᵥ β) 0) = y 0
    ring
  have hnorm_tilde :
      ‖WithLp.toLp q βTilde‖ ≤ ‖WithLp.toLp q β‖ + |r| / ‖WithLp.toLp p (X 0)‖ := by
    have hvec : WithLp.toLp q βTilde =
        WithLp.toLp q β + (r / ‖WithLp.toLp p (X 0)‖) • u := rfl
    rw [hvec]
    calc
      ‖WithLp.toLp q β + (r / ‖WithLp.toLp p (X 0)‖) • u‖
          ≤ ‖WithLp.toLp q β‖ + ‖(r / ‖WithLp.toLp p (X 0)‖) • u‖ := norm_add_le _ _
      _ = ‖WithLp.toLp q β‖ + |r / ‖WithLp.toLp p (X 0)‖| * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ = ‖WithLp.toLp q β‖ + |r| / ‖WithLp.toLp p (X 0)‖ := by
        rw [hu_norm, mul_one, abs_div, abs_of_pos hx_pos]
  have hnorm_star :
      ‖WithLp.toLp q βStar‖ ≤ ‖WithLp.toLp q β‖ + |r| / ‖WithLp.toLp p (X 0)‖ :=
    le_trans (hStar.norm_le hβTilde) hnorm_tilde
  have hratio_lt : δ / ‖WithLp.toLp p (X 0)‖ < 1 := (div_lt_one hx_pos).mpr hδlt
  have hlin_lt : δ * ‖WithLp.toLp q βStar‖ < |r| + δ * ‖WithLp.toLp q β‖ := by
    calc
      δ * ‖WithLp.toLp q βStar‖
          ≤ δ * (‖WithLp.toLp q β‖ + |r| / ‖WithLp.toLp p (X 0)‖) := by gcongr
      _ = (δ / ‖WithLp.toLp p (X 0)‖) * |r| + δ * ‖WithLp.toLp q β‖ := by ring
      _ < 1 * |r| + δ * ‖WithLp.toLp q β‖ := by gcongr
      _ = |r| + δ * ‖WithLp.toLp q β‖ := by ring
  have hsq_lt : (δ * ‖WithLp.toLp q βStar‖) ^ 2 < (|r| + δ * ‖WithLp.toLp q β‖) ^ 2 :=
    pow_lt_pow_left₀ hlin_lt (by positivity) (by norm_num)
  rw [mul_pow] at hsq_lt
  rw [empiricalAdvRisk_eq_sq_of_mulVec_eq hpq hStar.mulVec_eq hδpos.le,
    dualFormulationAdversarialRisk hpq X y hδpos.le β, Fin.sum_univ_one, Nat.cast_one, div_one]
  exact hsq_lt

/-- Exact single-observation ($n = 1$) threshold characterization: for $0 < \delta < \|x_1\|_p$,
$\beta$ globally minimizes `ProbabilityTheory.empiricalAdvRisk` if and only if $\beta$ is a
minimum-$\ell_q$-norm linear interpolator of $(X, y)$. -/
theorem isMinOn_empiricalAdvRisk_single_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {m : ℕ} {X : Matrix (Fin 1) (Fin m) ℝ} {y : Fin 1 → ℝ} {δ : ℝ}
    (hδpos : 0 < δ) (hδlt : δ < ‖WithLp.toLp p (X 0)‖) (β : Fin m → ℝ) :
    IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y δ) Set.univ β ↔
      IsMinNormInterpolator q X y β := by
  have hx_pos : 0 < ‖WithLp.toLp p (X 0)‖ := lt_trans hδpos hδlt
  have hx_ne : WithLp.toLp p (X 0) ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
  obtain ⟨u, _, hux⟩ :=
    ProbabilityTheory.exists_norm_eq_one_and_dotProduct_eq
      (ENNReal.isConjExponent_comm.mp hpq) hx_ne
  have hy_mem : y ∈ LinearMap.range X.mulVecLin := by
    refine ⟨(y 0 / ‖WithLp.toLp p (X 0)‖) • u.ofLp, ?_⟩
    ext i
    rw [Fin.eq_zero i]
    change dotProduct (X 0) ((y 0 / ‖WithLp.toLp p (X 0)‖) • u.ofLp) = y 0
    rw [dotProduct_smul, dotProduct_comm (X 0) u.ofLp, hux, smul_eq_mul,
      div_mul_cancel₀ _ hx_pos.ne']
  exact isMinOn_empiricalAdvRisk_iff_of_lt hpq hδpos
    (exists_isMinNormInterpolator_of_mem_range q hy_mem)
    (fun hStar hneq ↦ empiricalAdvRisk_single_lt_of_not_mulVec_eq hpq hδpos hδlt hStar hneq) β

/-- Explicit closed-form global minimizer in the single-observation $\ell_2$ setting: for
$0 < \delta < \|x_1\|_2$, $\beta$ globally minimizes $R_2^{\mathrm{adv}}(\cdot; \delta)$ if and
only if $\beta = (y_1 / \|x_1\|_2^2) x_1$. -/
theorem isMinOn_empiricalAdvRisk_l2_single_iff_eq {m : ℕ} {X : Matrix (Fin 1) (Fin m) ℝ}
    (y : Fin 1 → ℝ) {δ : ℝ} (hδpos : 0 < δ) (hδlt : δ < ‖WithLp.toLp 2 (X 0)‖)
    (β : Fin m → ℝ) :
    IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ β ↔
      β = (y 0 / ‖WithLp.toLp 2 (X 0)‖ ^ 2) • X 0 := by
  have hx_pos : 0 < ‖WithLp.toLp 2 (X 0)‖ := lt_trans hδpos hδlt
  have hsq_pos : 0 < ‖WithLp.toLp 2 (X 0)‖ ^ 2 := sq_pos_of_pos hx_pos
  have hpq : (2 : ℝ≥0∞).HolderConjugate 2 := inferInstance
  let βHat : Fin m → ℝ := (y 0 / ‖WithLp.toLp 2 (X 0)‖ ^ 2) • X 0
  have hdot_self : dotProduct (X 0) (X 0) = ‖WithLp.toLp 2 (X 0)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin m ↦ ℝ), dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  have hHat_interp : X *ᵥ βHat = y := by
    ext i
    rw [Fin.eq_zero i]
    change dotProduct (X 0) ((y 0 / ‖WithLp.toLp 2 (X 0)‖ ^ 2) • X 0) = y 0
    rw [dotProduct_smul, hdot_self, smul_eq_mul, div_mul_cancel₀ _ hsq_pos.ne']
  have hHat_min : IsMinNormInterpolator 2 X y βHat := by
    refine (isMinNormInterpolator_iff 2 X y βHat).mpr ⟨hHat_interp, fun β' hβ' ↦ ?_⟩
    have hy0 : dotProduct (X 0) β' = y 0 := congrFun hβ' 0
    have hcs := ProbabilityTheory.abs_dotProduct_le_lp_mul_lq hpq
      (WithLp.toLp 2 (X 0)) (WithLp.toLp 2 β')
    rw [hy0] at hcs
    have hHat_norm : ‖WithLp.toLp 2 βHat‖ = |y 0| / ‖WithLp.toLp 2 (X 0)‖ := by
      have hlp : WithLp.toLp 2 βHat =
          (y 0 / ‖WithLp.toLp 2 (X 0)‖ ^ 2) • WithLp.toLp 2 (X 0) := rfl
      rw [hlp, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hsq_pos]
      field_simp
    rw [hHat_norm, div_le_iff₀ hx_pos, mul_comm]
    exact hcs
  rw [isMinOn_empiricalAdvRisk_single_iff hpq hδpos hδlt]
  exact ⟨fun h ↦ unique_isMinNormInterpolator_l2 h hHat_min, fun h ↦ h ▸ hHat_min⟩

/-- Single-observation ($n = 1$) exact interpolation guarantee for $\ell_p$-adversarial training:
whenever $0 < \delta < \gamma_{\min}(X)$, every global minimizer $\beta$ of
`ProbabilityTheory.empiricalAdvRisk` satisfies $X\beta = y$. -/
theorem minimizer_lp_attacks_single {m : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Matrix (Fin 1) (Fin m) ℝ} (y : Fin 1 → ℝ) {δ : ℝ} (hδpos : 0 < δ)
    (hδlt : δ < gammaMin X) {β : Fin m → ℝ}
    (hmin : IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y δ) Set.univ β) :
    X *ᵥ β = y := by
  have hX : X ≠ 0 := by
    intro h0
    have hgamma0 : gammaMin X = 0 := by
      rw [h0, gammaMin_def]
      simp
    linarith
  have hex : ∃ j : Fin m, X 0 j ≠ 0 := by
    by_contra h
    push Not at h
    apply hX
    ext i j
    rw [Fin.eq_zero i]
    exact h j
  obtain ⟨j₀, hj₀⟩ := hex
  have hδlt' : δ < ‖WithLp.toLp p (X 0)‖ :=
    lt_of_lt_of_le (lt_of_lt_of_le hδlt (gammaMin_le_abs_of_ne_zero hj₀))
      (PiLp.norm_apply_le (WithLp.toLp p (X 0)) j₀)
  let q := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq : Fact (1 ≤ q) := ⟨(ENNReal.isConjExponent_comm.mp hpq).one_le⟩
  exact ((isMinOn_empiricalAdvRisk_single_iff hpq hδpos hδlt' β).mp hmin).mulVec_eq

private lemma unitDir_props {m : ℕ} {X : Matrix (Fin 1) (Fin m) ℝ} (hx : X 0 ≠ 0) (y : Fin 1 → ℝ) :
    let s : ℝ := if 0 ≤ y 0 then 1 else -1
    let q₁ : Fin m → ℝ := (s / ‖WithLp.toLp 2 (X 0)‖) • X 0
    0 < ‖WithLp.toLp 2 (X 0)‖ ∧ |s| = 1 ∧ s * |y 0| = y 0 ∧
      ‖WithLp.toLp 2 q₁‖ = 1 ∧ dotProduct (X 0) q₁ = s * ‖WithLp.toLp 2 (X 0)‖ := by
  intro s q₁
  have hx_lp : WithLp.toLp 2 (X 0) ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  have hx_pos : 0 < ‖WithLp.toLp 2 (X 0)‖ := norm_pos_iff.mpr hx_lp
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_mul : s * |y 0| = y 0 := by
    dsimp [s]
    split_ifs with hy
    · rw [abs_of_nonneg hy, one_mul]
    · rw [abs_of_neg (not_le.mp hy), neg_one_mul, neg_neg]
  have hdot_self : dotProduct (X 0) (X 0) = ‖WithLp.toLp 2 (X 0)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin m ↦ ℝ), dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  have hq₁_norm : ‖WithLp.toLp 2 q₁‖ = 1 := by
    have hlp : WithLp.toLp 2 q₁ = (s / ‖WithLp.toLp 2 (X 0)‖) • WithLp.toLp 2 (X 0) := rfl
    rw [hlp, norm_smul, Real.norm_eq_abs, abs_div, hs_abs, abs_of_pos hx_pos,
      div_mul_cancel₀ _ hx_pos.ne']
  have hdot_xq : dotProduct (X 0) q₁ = s * ‖WithLp.toLp 2 (X 0)‖ := by
    change dotProduct (X 0) ((s / ‖WithLp.toLp 2 (X 0)‖) • X 0) = _
    rw [dotProduct_smul, hdot_self, smul_eq_mul]
    field_simp
  exact ⟨hx_pos, hs_abs, hs_mul, hq₁_norm, hdot_xq⟩

/-- Figure 6(a) (`fig:fi_plot`) piecewise-linear identity: along the unit direction
$q_1 = \mathrm{sign}(y_1) \|x_1\|_2^{-1} x_1$, the $\ell_2$ dual component
$f_1(\alpha q_1) = ||y_1| - \alpha \|x_1\|_2| + \delta |\alpha|$ is piecewise linear across
$(-\infty, 0]$, $[0, |y_1| / \|x_1\|_2]$, and $[|y_1| / \|x_1\|_2, \infty)$. -/
theorem advComponentL2_single_piecewise_linear {m : ℕ} {X : Matrix (Fin 1) (Fin m) ℝ}
    (hx : X 0 ≠ 0) (y : Fin 1 → ℝ) (δ α : ℝ) :
    let s : ℝ := if 0 ≤ y 0 then 1 else -1
    let q₁ : Fin m → ℝ := (s / ‖WithLp.toLp 2 (X 0)‖) • X 0
    advComponentL2 X y δ 0 (α • q₁) = |(|y 0| - α * ‖WithLp.toLp 2 (X 0)‖)| + δ * |α| ∧
      (α ≤ 0 →
        advComponentL2 X y δ 0 (α • q₁) = |y 0| - (‖WithLp.toLp 2 (X 0)‖ + δ) * α) ∧
      (0 ≤ α → α ≤ |y 0| / ‖WithLp.toLp 2 (X 0)‖ →
        advComponentL2 X y δ 0 (α • q₁) = |y 0| + (δ - ‖WithLp.toLp 2 (X 0)‖) * α) ∧
      (|y 0| / ‖WithLp.toLp 2 (X 0)‖ ≤ α →
        advComponentL2 X y δ 0 (α • q₁) = (‖WithLp.toLp 2 (X 0)‖ + δ) * α - |y 0|) := by
  intro s q₁
  obtain ⟨hx_pos, hs_abs, hs_mul, hq₁_norm, hdot_xq⟩ := unitDir_props hx y
  have hmul : (X *ᵥ (α • q₁)) 0 = s * (α * ‖WithLp.toLp 2 (X 0)‖) := by
    change dotProduct (X 0) (α • q₁) = _
    rw [dotProduct_smul, hdot_xq, smul_eq_mul]
    ring
  have hres : |y 0 - (X *ᵥ (α • q₁)) 0| = |(|y 0| - α * ‖WithLp.toLp 2 (X 0)‖)| := by
    rw [hmul]
    conv_lhs => rw [← hs_mul]
    rw [← mul_sub, abs_mul, hs_abs, one_mul]
  have hnorm : ‖WithLp.toLp 2 (α • q₁)‖ = |α| := by
    have hlp : WithLp.toLp 2 (α • q₁) = α • WithLp.toLp 2 q₁ := rfl
    rw [hlp, norm_smul, hq₁_norm, mul_one, Real.norm_eq_abs]
  have hmain :
      advComponentL2 X y δ 0 (α • q₁) = |(|y 0| - α * ‖WithLp.toLp 2 (X 0)‖)| + δ * |α| := by
    rw [advComponentL2_def, hres, hnorm]
  refine ⟨hmain, fun hα0 ↦ ?_, fun hα0 hα1 ↦ ?_, fun hα1 ↦ ?_⟩
  · have hnonneg : 0 ≤ |y 0| - α * ‖WithLp.toLp 2 (X 0)‖ := by
      nlinarith [abs_nonneg (y 0)]
    rw [hmain, abs_of_nonneg hnonneg, abs_of_nonpos hα0]
    ring
  · have hle : α * ‖WithLp.toLp 2 (X 0)‖ ≤ |y 0| := (le_div_iff₀ hx_pos).mp hα1
    rw [hmain, abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hα0]
    ring
  · have hα0 : 0 ≤ α := le_trans (div_nonneg (abs_nonneg _) hx_pos.le) hα1
    have hge : |y 0| ≤ α * ‖WithLp.toLp 2 (X 0)‖ := (div_le_iff₀ hx_pos).mp hα1
    rw [hmain, abs_of_nonpos (sub_nonpos.mpr hge), abs_of_nonneg hα0]
    ring

/-- Critical boundary $\delta = \|x_1\|_2$: along the unit direction
$q_1 = \mathrm{sign}(y_1) \|x_1\|_2^{-1} x_1$, the component function $f_1(\alpha q_1)$ equals
$|y_1|$ constantly across the segment $\alpha \in [0, |y_1| / \|x_1\|_2]$, and every point on this
segment globally minimizes $f_1$. -/
theorem advComponentL2_single_eq_abs_on_segment {m : ℕ} {X : Matrix (Fin 1) (Fin m) ℝ}
    (hx : X 0 ≠ 0) (y : Fin 1 → ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ |y 0| / ‖WithLp.toLp 2 (X 0)‖) :
    let s : ℝ := if 0 ≤ y 0 then 1 else -1
    let q₁ : Fin m → ℝ := (s / ‖WithLp.toLp 2 (X 0)‖) • X 0
    advComponentL2 X y ‖WithLp.toLp 2 (X 0)‖ 0 (α • q₁) = |y 0| ∧
      IsMinOn (advComponentL2 X y ‖WithLp.toLp 2 (X 0)‖ 0) Set.univ (α • q₁) := by
  intro s q₁
  obtain ⟨hx_pos, hs_abs, hs_mul, hq₁_norm, hdot_xq⟩ := unitDir_props hx y
  have hmul : (X *ᵥ (α • q₁)) 0 = s * (α * ‖WithLp.toLp 2 (X 0)‖) := by
    change dotProduct (X 0) (α • q₁) = _
    rw [dotProduct_smul, hdot_xq, smul_eq_mul]
    ring
  have hle_y : α * ‖WithLp.toLp 2 (X 0)‖ ≤ |y 0| := (le_div_iff₀ hx_pos).mp hα1
  have hval : advComponentL2 X y ‖WithLp.toLp 2 (X 0)‖ 0 (α • q₁) = |y 0| := by
    rw [advComponentL2_def, hmul]
    have hdiff : |y 0 - s * (α * ‖WithLp.toLp 2 (X 0)‖)| =
        |y 0| - α * ‖WithLp.toLp 2 (X 0)‖ := by
      conv_lhs => rw [← hs_mul]
      rw [← mul_sub, abs_mul, hs_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hle_y)]
    have hnorm_α : ‖WithLp.toLp 2 (α • q₁)‖ = α := by
      have hlp : WithLp.toLp 2 (α • q₁) = α • WithLp.toLp 2 q₁ := rfl
      rw [hlp, norm_smul, hq₁_norm, mul_one, Real.norm_of_nonneg hα0]
    rw [hdiff, hnorm_α]
    ring
  refine ⟨hval, ?_⟩
  rw [isMinOn_iff]
  intro β _
  rw [hval, advComponentL2_def]
  have hpq : (2 : ℝ≥0∞).HolderConjugate 2 := inferInstance
  have hcs : |(X *ᵥ β) 0| ≤ ‖WithLp.toLp 2 (X 0)‖ * ‖WithLp.toLp 2 β‖ :=
    ProbabilityTheory.abs_dotProduct_le_lp_mul_lq hpq (WithLp.toLp 2 (X 0)) (WithLp.toLp 2 β)
  have htri : |y 0| - |(X *ᵥ β) 0| ≤ |y 0 - (X *ᵥ β) 0| :=
    abs_sub_abs_le_abs_sub (y 0) ((X *ᵥ β) 0)
  linarith

/-- Supercritical single-observation regime $\delta > \|x_1\|_p$: when $\delta > \|x_1\|_p$, the
origin $\beta = 0$ achieves strictly smaller empirical $\ell_p$-adversarial risk than every nonzero
parameter vector $\beta \ne 0$. -/
theorem empiricalAdvRisk_single_zero_lt_of_lt {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {m : ℕ} {X : Matrix (Fin 1) (Fin m) ℝ} (y : Fin 1 → ℝ) {δ : ℝ}
    (hδgt : ‖WithLp.toLp p (X 0)‖ < δ) {β : Fin m → ℝ} (hβ : β ≠ 0) :
    ProbabilityTheory.empiricalAdvRisk p X y δ 0 <
      ProbabilityTheory.empiricalAdvRisk p X y δ β := by
  have hδpos : 0 < δ := lt_of_le_of_lt (norm_nonneg _) hδgt
  have hβ_pos : 0 < ‖WithLp.toLp q β‖ :=
    norm_pos_iff.mpr (fun h ↦ hβ (congrArg WithLp.ofLp h))
  have hholder : |(X *ᵥ β) 0| ≤ ‖WithLp.toLp p (X 0)‖ * ‖WithLp.toLp q β‖ :=
    ProbabilityTheory.abs_dotProduct_le_lp_mul_lq hpq (WithLp.toLp p (X 0)) (WithLp.toLp q β)
  have htri : |y 0| - |(X *ᵥ β) 0| ≤ |y 0 - (X *ᵥ β) 0| :=
    abs_sub_abs_le_abs_sub (y 0) ((X *ᵥ β) 0)
  have hgap : 0 < (δ - ‖WithLp.toLp p (X 0)‖) * ‖WithLp.toLp q β‖ :=
    mul_pos (sub_pos.mpr hδgt) hβ_pos
  have hlin : |y 0| < |y 0 - (X *ᵥ β) 0| + δ * ‖WithLp.toLp q β‖ := by linarith
  have hsq : |y 0| ^ 2 < (|y 0 - (X *ᵥ β) 0| + δ * ‖WithLp.toLp q β‖) ^ 2 :=
    pow_lt_pow_left₀ hlin (abs_nonneg _) (by norm_num)
  rw [sq_abs] at hsq
  rw [ProbabilityTheory.empiricalAdvRisk_zero_param p X y hδpos.le,
    dualFormulationAdversarialRisk hpq X y hδpos.le β, Fin.sum_univ_one, Fin.sum_univ_one,
    Fintype.card_fin, Nat.cast_one, div_one, div_one]
  exact hsq

/-- Figure 6(b) (`fig:fi_plot`, `main.tex` line 426) perpendicular-slice identity: for any
perpendicular vector $\beta_\perp$ satisfying $x_1^\top \beta_\perp = 0$,
$f_1(\alpha q_1 + \beta_\perp) = |y_1 - \alpha x_1^\top q_1| + \delta \sqrt{\alpha^2 +
\|\beta_\perp\|_2^2}$. -/
theorem advComponentL2_orth_slice_eq {m : ℕ} {X : Matrix (Fin 1) (Fin m) ℝ}
    (hx : X 0 ≠ 0) (y : Fin 1 → ℝ) {βPerp : Fin m → ℝ} (hperp : dotProduct (X 0) βPerp = 0)
    (δ α : ℝ) :
    let s : ℝ := if 0 ≤ y 0 then 1 else -1
    let q₁ : Fin m → ℝ := (s / ‖WithLp.toLp 2 (X 0)‖) • X 0
    advComponentL2 X y δ 0 (α • q₁ + βPerp) =
      |y 0 - α * dotProduct (X 0) q₁| + δ * Real.sqrt (α ^ 2 + ‖WithLp.toLp 2 βPerp‖ ^ 2) := by
  intro s q₁
  obtain ⟨_, _, _, hq₁_norm, _⟩ := unitDir_props hx y
  have hmul : (X *ᵥ (α • q₁ + βPerp)) 0 = α * dotProduct (X 0) q₁ := by
    change dotProduct (X 0) (α • q₁ + βPerp) = _
    rw [dotProduct_add, hperp, add_zero, dotProduct_smul, smul_eq_mul]
  have hdot_orth : dotProduct (α • q₁) βPerp = 0 := by
    dsimp [q₁]
    rw [smul_smul, smul_dotProduct, hperp, smul_zero]
  have hinner : inner ℝ (WithLp.toLp 2 (α • q₁)) (WithLp.toLp 2 βPerp) = 0 := by
    rw [PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial]
    have hcomm : (∑ j : Fin m, βPerp j * (α • q₁) j) = dotProduct (α • q₁) βPerp := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hcomm, hdot_orth]
  have hsum : WithLp.toLp 2 (α • q₁ + βPerp) = WithLp.toLp 2 (α • q₁) + WithLp.toLp 2 βPerp := by
    ext j
    simp
  have hnorm_α : ‖WithLp.toLp 2 (α • q₁)‖ = |α| := by
    have hlp : WithLp.toLp 2 (α • q₁) = α • WithLp.toLp 2 q₁ := rfl
    rw [hlp, norm_smul, hq₁_norm, mul_one, Real.norm_eq_abs]
  have hnorm_sq : ‖WithLp.toLp 2 (α • q₁ + βPerp)‖ ^ 2 = α ^ 2 + ‖WithLp.toLp 2 βPerp‖ ^ 2 := by
    rw [hsum]
    have hpyth : ‖WithLp.toLp 2 (α • q₁) + WithLp.toLp 2 βPerp‖ ^ 2 =
        ‖WithLp.toLp 2 (α • q₁)‖ ^ 2 + ‖WithLp.toLp 2 βPerp‖ ^ 2 := by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner
    rw [hpyth, hnorm_α, sq_abs]
  have hnorm : ‖WithLp.toLp 2 (α • q₁ + βPerp)‖ =
      Real.sqrt (α ^ 2 + ‖WithLp.toLp 2 βPerp‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (α • q₁ + βPerp))), hnorm_sq]
  rw [advComponentL2_def, hmul, hnorm]

/-- Perpendicular-slice minimization: for any perpendicular vector $\beta_\perp$ satisfying
$x_1^\top \beta_\perp = 0$ and any $0 \le \delta < \|x_1\|_2$, along the affine line
$\alpha \mapsto \alpha q_1 + \beta_\perp$, the component function $f_1$ achieves its strict unique
minimum at $\alpha^\star = |y_1| / \|x_1\|_2$. -/
theorem advComponentL2_orth_slice_lt {m : ℕ} {X : Matrix (Fin 1) (Fin m) ℝ} (hx : X 0 ≠ 0)
    (y : Fin 1 → ℝ) {βPerp : Fin m → ℝ} (hperp : dotProduct (X 0) βPerp = 0) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδlt : δ < ‖WithLp.toLp 2 (X 0)‖) {α : ℝ}
    (hα : α ≠ |y 0| / ‖WithLp.toLp 2 (X 0)‖) :
    let s : ℝ := if 0 ≤ y 0 then 1 else -1
    let q₁ : Fin m → ℝ := (s / ‖WithLp.toLp 2 (X 0)‖) • X 0
    let αStar : ℝ := |y 0| / ‖WithLp.toLp 2 (X 0)‖
    advComponentL2 X y δ 0 (αStar • q₁ + βPerp) <
      advComponentL2 X y δ 0 (α • q₁ + βPerp) := by
  intro s q₁ αStar
  obtain ⟨hx_pos, hs_abs, hs_mul, hq₁_norm, hdot_xq⟩ := unitDir_props hx y
  have hmul_slice : ∀ t : ℝ, (X *ᵥ (t • q₁ + βPerp)) 0 = s * (t * ‖WithLp.toLp 2 (X 0)‖) := by
    intro t
    change dotProduct (X 0) (t • q₁ + βPerp) = _
    rw [dotProduct_add, hperp, add_zero, dotProduct_smul, hdot_xq, smul_eq_mul]
    ring
  have hres_star : y 0 - (X *ᵥ (αStar • q₁ + βPerp)) 0 = 0 := by
    rw [hmul_slice αStar]
    dsimp [αStar]
    rw [div_mul_cancel₀ _ hx_pos.ne', hs_mul, sub_self]
  have hres_α : |y 0 - (X *ᵥ (α • q₁ + βPerp)) 0| = |α - αStar| * ‖WithLp.toLp 2 (X 0)‖ := by
    rw [hmul_slice α, ← hs_mul]
    have hα_mul : |y 0| = αStar * ‖WithLp.toLp 2 (X 0)‖ := by
      dsimp [αStar]
      exact (div_mul_cancel₀ _ hx_pos.ne').symm
    rw [hα_mul, ← mul_sub, ← sub_mul, abs_mul, hs_abs, one_mul, abs_mul, abs_sub_comm,
      abs_of_pos hx_pos]
  have hnorm_diff :
      ‖WithLp.toLp 2 (αStar • q₁ + βPerp)‖ ≤
        ‖WithLp.toLp 2 (α • q₁ + βPerp)‖ + |α - αStar| := by
    have hsplit : WithLp.toLp 2 (αStar • q₁ + βPerp) =
        WithLp.toLp 2 (α • q₁ + βPerp) + (αStar - α) • WithLp.toLp 2 q₁ := by
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsplit]
    calc
      ‖WithLp.toLp 2 (α • q₁ + βPerp) + (αStar - α) • WithLp.toLp 2 q₁‖
          ≤ ‖WithLp.toLp 2 (α • q₁ + βPerp)‖ + ‖(αStar - α) • WithLp.toLp 2 q₁‖ :=
        norm_add_le _ _
      _ = ‖WithLp.toLp 2 (α • q₁ + βPerp)‖ + |α - αStar| := by
        rw [norm_smul, hq₁_norm, mul_one, Real.norm_eq_abs, abs_sub_comm]
  have hdiff_pos : 0 < |α - αStar| := abs_pos.mpr (sub_ne_zero.mpr hα)
  have hstrict_gap : δ * |α - αStar| < |α - αStar| * ‖WithLp.toLp 2 (X 0)‖ := by
    nlinarith
  rw [advComponentL2_def, advComponentL2_def, hres_star, abs_zero, zero_add, hres_α]
  nlinarith

end SingleObservation

/-! ### 2. Orthonormal Row-Space Projection Reduction for $p = 2$ -/

section OrthonormalProjection

/-- Row-space spanning characterization (`main.tex` line 386): when $Q \in \mathbb{R}^{n \times m}$
has orthonormal rows ($Q Q^\top = I_n$), the rows of $Q$ span the rows of
$X \in \mathbb{R}^{n \times m}$ ($\exists R \in \mathbb{R}^{n \times n},\, R Q = X$) if and only
if $(X Q^\top) Q = X$. -/
theorem exists_mul_eq_iff_mul_transpose_mul_eq {n m : ℕ} {X Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Q * Qᵀ = 1) :
    (∃ R : Matrix (Fin n) (Fin n) ℝ, R * Q = X) ↔ (X * Qᵀ) * Q = X := by
  constructor
  · rintro ⟨R, rfl⟩
    rw [Matrix.mul_assoc R Q Qᵀ, hQ, Matrix.mul_one]
  · intro hXQ
    exact ⟨X * Qᵀ, hXQ⟩

private lemma mulVec_orth_proj_eq {n m : ℕ} {X Q : Matrix (Fin n) (Fin m) ℝ}
    (hXQ : (X * Qᵀ) * Q = X) (β : Fin m → ℝ) :
    X *ᵥ (Qᵀ *ᵥ (Q *ᵥ β)) = X *ᵥ β := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hXQ]

private lemma norm_sq_orth_decomp {n m : ℕ} {Q : Matrix (Fin n) (Fin m) ℝ} (hQ : Q * Qᵀ = 1)
    (β : Fin m → ℝ) :
    ‖WithLp.toLp 2 β‖ ^ 2 =
      ‖WithLp.toLp 2 (Qᵀ *ᵥ (Q *ᵥ β))‖ ^ 2 + ‖WithLp.toLp 2 (β - Qᵀ *ᵥ (Q *ᵥ β))‖ ^ 2 := by
  let βProj : Fin m → ℝ := Qᵀ *ᵥ (Q *ᵥ β)
  let βPerp : Fin m → ℝ := β - βProj
  have hQperp : Q *ᵥ βPerp = 0 := by
    dsimp [βPerp, βProj]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, sub_self]
  have hdot : dotProduct βProj βPerp = 0 := by
    dsimp [βProj]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hQperp, dotProduct]
    simp
  have hinner : inner ℝ (WithLp.toLp 2 βProj) (WithLp.toLp 2 βPerp) = 0 := by
    rw [PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial]
    have hcomm : (∑ j : Fin m, βPerp j * βProj j) = dotProduct βProj βPerp := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hcomm, hdot]
  have hsum : WithLp.toLp 2 β = WithLp.toLp 2 βProj + WithLp.toLp 2 βPerp := by
    ext j
    simp [βPerp]
  rw [hsum]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner

/-- Orthogonal projection $P = Q^\top Q$ onto a subspace spanning the rows of $X$ never increases
the empirical $\ell_2$-adversarial risk for any $\delta \ge 0$. -/
theorem empiricalAdvRisk_l2_orth_decomp {n m : ℕ} {X Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Q * Qᵀ = 1) (hXQ : (X * Qᵀ) * Q = X) (y : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (β : Fin m → ℝ) :
    ProbabilityTheory.empiricalAdvRisk 2 X y δ (Qᵀ *ᵥ (Q *ᵥ β)) ≤
      ProbabilityTheory.empiricalAdvRisk 2 X y δ β := by
  have hpq : (2 : ℝ≥0∞).HolderConjugate 2 := inferInstance
  rw [dualFormulationAdversarialRisk hpq X y hδ _, dualFormulationAdversarialRisk hpq X y hδ β,
    mulVec_orth_proj_eq hXQ β]
  have hsq : ‖WithLp.toLp 2 (Qᵀ *ᵥ (Q *ᵥ β))‖ ^ 2 ≤ ‖WithLp.toLp 2 β‖ ^ 2 := by
    linarith [norm_sq_orth_decomp hQ β, sq_nonneg ‖WithLp.toLp 2 (β - Qᵀ *ᵥ (Q *ᵥ β))‖]
  have hnorm : ‖WithLp.toLp 2 (Qᵀ *ᵥ (Q *ᵥ β))‖ ≤ ‖WithLp.toLp 2 β‖ :=
    le_of_sq_le_sq hsq (norm_nonneg _)
  gcongr

/-- Strict descent under orthogonal row-space projection $P = Q^\top Q$ when $n \ge 1$,
$\delta > 0$, and $\beta_\perp = \beta - Q^\top Q \beta \ne 0$. -/
theorem empiricalAdvRisk_l2_orth_decomp_lt {n m : ℕ} [NeZero n] {X Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Q * Qᵀ = 1) (hXQ : (X * Qᵀ) * Q = X) (y : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {β : Fin m → ℝ} (hperp : β - Qᵀ *ᵥ (Q *ᵥ β) ≠ 0) :
    ProbabilityTheory.empiricalAdvRisk 2 X y δ (Qᵀ *ᵥ (Q *ᵥ β)) <
      ProbabilityTheory.empiricalAdvRisk 2 X y δ β := by
  have hpq : (2 : ℝ≥0∞).HolderConjugate 2 := inferInstance
  rw [dualFormulationAdversarialRisk hpq X y hδ.le _,
    dualFormulationAdversarialRisk hpq X y hδ.le β, mulVec_orth_proj_eq hXQ β]
  have hperp_lp : WithLp.toLp 2 (β - Qᵀ *ᵥ (Q *ᵥ β)) ≠ 0 :=
    fun h ↦ hperp (congrArg WithLp.ofLp h)
  have hperp_sq_pos : 0 < ‖WithLp.toLp 2 (β - Qᵀ *ᵥ (Q *ᵥ β))‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hperp_lp)
  have hsq : ‖WithLp.toLp 2 (Qᵀ *ᵥ (Q *ᵥ β))‖ ^ 2 < ‖WithLp.toLp 2 β‖ ^ 2 := by
    linarith [norm_sq_orth_decomp hQ β]
  have hnorm : ‖WithLp.toLp 2 (Qᵀ *ᵥ (Q *ᵥ β))‖ < ‖WithLp.toLp 2 β‖ := by
    by_contra hle
    have hle' : ‖WithLp.toLp 2 β‖ ≤ ‖WithLp.toLp 2 (Qᵀ *ᵥ (Q *ᵥ β))‖ := not_lt.mp hle
    have hsq' : ‖WithLp.toLp 2 β‖ ^ 2 ≤ ‖WithLp.toLp 2 (Qᵀ *ᵥ (Q *ᵥ β))‖ ^ 2 := by gcongr
    exact hsq.not_ge hsq'
  have hterm : ∀ i : Fin n,
      (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp 2 (Qᵀ *ᵥ (Q *ᵥ β))‖) ^ 2 <
        (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp 2 β‖) ^ 2 := fun i ↦ by
    have hlin : |y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp 2 (Qᵀ *ᵥ (Q *ᵥ β))‖ <
        |y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp 2 β‖ := by gcongr
    exact pow_lt_pow_left₀ hlin (by positivity) (by norm_num)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  exact div_lt_div_of_pos_right
    (Finset.sum_lt_sum (fun i _ ↦ (hterm i).le) ⟨⟨0, hn_pos⟩, Finset.mem_univ _, hterm _⟩) hn

/-- Every global minimizer $\beta$ of $R_2^{\mathrm{adv}}(\cdot; \delta)$ for $\delta > 0$ lies in
the row space $\mathrm{im}(Q^\top)$, i.e., satisfies $Q^\top (Q\beta) = \beta$. -/
theorem orth_proj_eq_self_of_isMinOn_empiricalAdvRisk_l2 {n m : ℕ} [NeZero n]
    {X Q : Matrix (Fin n) (Fin m) ℝ} (hQ : Q * Qᵀ = 1) (hXQ : (X * Qᵀ) * Q = X)
    {y : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) {β : Fin m → ℝ}
    (hmin : IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ β) :
    Qᵀ *ᵥ (Q *ᵥ β) = β := by
  by_contra hneq
  have hperp : β - Qᵀ *ᵥ (Q *ᵥ β) ≠ 0 := sub_ne_zero.mpr (Ne.symm hneq)
  exact (empiricalAdvRisk_l2_orth_decomp_lt hQ hXQ y hδ hperp).not_ge (hmin (Set.mem_univ _))

private lemma empiricalAdvRisk_l2_comp_transpose {n m : ℕ} {X Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Q * Qᵀ = 1) (y : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (α : Fin n → ℝ) :
    ProbabilityTheory.empiricalAdvRisk 2 X y δ (Qᵀ *ᵥ α) =
      ProbabilityTheory.empiricalAdvRisk 2 (X * Qᵀ) y δ α := by
  have hpq : (2 : ℝ≥0∞).HolderConjugate 2 := inferInstance
  rw [dualFormulationAdversarialRisk hpq X y hδ _,
    dualFormulationAdversarialRisk hpq (X * Qᵀ) y hδ α, Matrix.mulVec_mulVec]
  have hnorm_sq : ‖WithLp.toLp 2 (Qᵀ *ᵥ α)‖ ^ 2 = ‖WithLp.toLp 2 α‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin m ↦ ℝ),
      PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin n ↦ ℝ)]
    simp_rw [Real.norm_eq_abs, sq_abs]
    have hdot1 : (∑ j : Fin m, (Qᵀ *ᵥ α) j ^ 2) = dotProduct (Qᵀ *ᵥ α) (Qᵀ *ᵥ α) := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ sq _
    have hdot2 : (∑ i : Fin n, α i ^ 2) = dotProduct α α := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ sq _
    rw [hdot1, hdot2, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec]
  have hnorm : ‖WithLp.toLp 2 (Qᵀ *ᵥ α)‖ = ‖WithLp.toLp 2 α‖ :=
    le_antisymm (le_of_sq_le_sq hnorm_sq.le (norm_nonneg _))
      (le_of_sq_le_sq hnorm_sq.symm.le (norm_nonneg _))
  rw [hnorm]

/-- Reduction of global $\ell_2$-adversarial risk minimization for $\delta > 0$ to the
$n$-dimensional square problem with projected design matrix $X Q^\top$. -/
theorem isMinOn_empiricalAdvRisk_l2_iff_reduced {n m : ℕ} [NeZero n]
    {X Q : Matrix (Fin n) (Fin m) ℝ} (hQ : Q * Qᵀ = 1) (hXQ : (X * Qᵀ) * Q = X) (y : Fin n → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (β : Fin m → ℝ) :
    IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ β ↔
      Qᵀ *ᵥ (Q *ᵥ β) = β ∧
        IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 (X * Qᵀ) y δ) Set.univ (Q *ᵥ β) := by
  constructor
  · intro hmin
    have hproj := orth_proj_eq_self_of_isMinOn_empiricalAdvRisk_l2 hQ hXQ hδ hmin
    refine ⟨hproj, ?_⟩
    rw [isMinOn_iff]
    intro α _
    rw [← empiricalAdvRisk_l2_comp_transpose hQ y hδ.le (Q *ᵥ β), hproj,
      ← empiricalAdvRisk_l2_comp_transpose hQ y hδ.le α]
    exact hmin (Set.mem_univ (Qᵀ *ᵥ α))
  · rintro ⟨hproj, hred⟩ β' _
    have hstep1 := empiricalAdvRisk_l2_orth_decomp hQ hXQ y hδ.le β'
    have hstep2 : ProbabilityTheory.empiricalAdvRisk 2 (X * Qᵀ) y δ (Q *ᵥ β) ≤
        ProbabilityTheory.empiricalAdvRisk 2 (X * Qᵀ) y δ (Q *ᵥ β') :=
      hred (Set.mem_univ (Q *ᵥ β'))
    rw [← empiricalAdvRisk_l2_comp_transpose hQ y hδ.le (Q *ᵥ β), hproj,
      ← empiricalAdvRisk_l2_comp_transpose hQ y hδ.le (Q *ᵥ β')] at hstep2
    exact le_trans hstep2 hstep1

/-- Single-observation ($n = 1$) exact interpolation guarantee for $\ell_2$-adversarial training
under orthonormal row-space projection $Q$. -/
theorem minimizer_l2_attacks_single {m : ℕ} {X Q : Matrix (Fin 1) (Fin m) ℝ}
    (hQ : Q * Qᵀ = 1) (hXQ : (X * Qᵀ) * Q = X) (y : Fin 1 → ℝ) {δ : ℝ} (hδpos : 0 < δ)
    (hδlt : δ < gammaMin (X * Qᵀ)) {β : Fin m → ℝ}
    (hmin : IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ β) :
    X *ᵥ β = y := by
  have hred : IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 (X * Qᵀ) y δ) Set.univ (Q *ᵥ β) :=
    ((isMinOn_empiricalAdvRisk_l2_iff_reduced hQ hXQ y hδpos β).mp hmin).2
  have hmul : (X * Qᵀ) *ᵥ (Q *ᵥ β) = y :=
    minimizer_lp_attacks_single 2 y hδpos hδlt hred
  rwa [Matrix.mulVec_mulVec, hXQ] at hmul

end OrthonormalProjection

end Papers.arxiv_2205_12695

end
