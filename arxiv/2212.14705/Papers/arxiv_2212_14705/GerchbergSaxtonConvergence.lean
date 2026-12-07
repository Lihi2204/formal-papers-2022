module

public import Papers.arxiv_2212_14705.NearFieldModel
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Convergence Analysis of the Gerchberg-Saxton Near-Field Codeword Algorithm

This module formalizes Section III-B, Section III-C, Algorithm 1, Lemma 1, and Appendix A of
*Hierarchical Beam Training for Extremely Large-Scale MIMO: From Far-Field to Near-Field*
(`arXiv:2212.14705v2`), establishing the unit-phase operator, coordinatewise amplitude projection,
codeword normalization, Algorithm 1 iteration dynamics, least-squares orthogonal projection
Pythagoras identity, far-field DFT submatrix energy lower bound, the repaired non-strict Lemma 1
and sharpness characterization, the unitary convergence chain, and an explicit overcomplete
counterexample.

## Main declarations

- `unitPhase`, `projectAmplitude`, `normalizeCodeword`: Unit-modulus phase extraction
  (`norm_unitPhase_eq_one`, `mul_conj_unitPhase`), coordinatewise amplitude projection
  (`projectAmplitude_nearest_point`), and unit-norm codeword projection
  (`norm_normalizeCodeword_eq_one`).
- `norm_sub_sq_sub_normalize_eq`, `lemma1_unit_sphere_projection_le`,
  `lemma1_unit_sphere_projection_lt_iff`, `lemma1_strict_counterexample_at_fixed_point`: Exact
  spherical projection squared-distance identity (Appendix A), repaired non-strict Lemma 1, strict
  improvement characterization, and stationary-point counterexample to strict inequality.
- `leastSquaresCodeword`, `GSIterate`, `gsIterate`, `beamPlaneError`, `codewordPlaneError`:
  Moore-Penrose right pseudoinverse codeword update (`v2`), recursive Algorithm 1 state evolution
  (`G0`, `v1`, `G`, `v2`, `v_nor`), and squared error metrics $E_{(s)}$ and $E_{(s)}^0$.
- `beamPlaneError_succ_eq_theoreticalCodewordObj`, `leastSquares_theoreticalCodewordObj_le`,
  `leastSquares_pythagoras_error`, `blockColumns`, `farField_dft_frame_lower_bound`,
  `gs_codewordPlaneError_le_beamPlaneError`, `gs_beamPlaneError_next_le_cross`,
  `gs_monotone_chain_unitary`, `gs_overcomplete_counterexample`: Bridge to `(P1)` objective
  `theoreticalCodewordObj`, orthogonal projection decomposition, far-field DFT submatrix Parseval
  lower bound, monotone error chain in the unitary regime, and an explicit $N = 1, S = 2$
  counterexample showing $E_{(1)}^0 = 1/4 < 1 = E_{(2)}$ when ${\bf A}_2 \ne {\bf 0}$.

## Source correspondence

- Gerchberg-Saxton near-field codeword algorithm (`Algorithm 1`, `G0`, `v1`, `G`, `v2`, `v_nor`),
  Section III-B.
- Beam-pattern and codeword-plane error metrics (`proof1`, `E0`), block-matrix Parseval lower
  bound (`proof9`, `proof8`), Lemma 1 (`eq2`, `eq10`, `eq3`, `conc`), Section III-C.
- Proof of Lemma 1 (`proof5`, `proof4`, `proof6`, `proof7`), Appendix A.

## Formalization Notes

1. Lemma 1 (Section III-C and `proof7` in Appendix A) writes strict inequality
   $\|\hat{\bf v}_{(s)} - \hat{\bf v}'_{(s)}\|_2^2 >
   \|\hat{\bf v}_{(s+1)} - \hat{\bf v}'_{(s)}\|_2^2$, which becomes an equality when
   $\hat{\bf v}_{(s)} = \hat{\bf v}_{(s+1)}$ (stationary point) or $\hat{\bf v}'_{(s)} = {\bf 0}$;
   `lemma1_unit_sphere_projection_le` proves the sharp non-strict bound and
   `lemma1_unit_sphere_projection_lt_iff` characterizes strict decrease.
2. In Section III-C (`eq5`), writing
   ${\bf A}^{\dagger} = [({\bf A}^H)^{-1}, {\bf 0}_{(S-N)\times N}]$ and equating $E_{(s)}^0$ to
   $\|{\bf g}_{(s+1)} - {\bf g}'_{(s)}\|_2^2$ holds in the square unitary regime
   (`gs_monotone_chain_unitary`), but can fail when ${\bf A}_2 \ne {\bf 0}$
   (`gs_overcomplete_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2212_14705

open scoped BigOperators ComplexConjugate

/-! ### Unit Phase, Amplitude Projection, and Codeword Normalization -/

/-- Unit-modulus phase factor $z / |z|$ for $z \ne 0$, and $1$ for $z = 0$. -/
noncomputable def unitPhase (z : ℂ) : ℂ :=
  if z ≠ 0 then z / (‖z‖ : ℂ) else 1

theorem unitPhase_def (z : ℂ) :
    unitPhase z = if z ≠ 0 then z / (‖z‖ : ℂ) else 1 := rfl

@[simp]
theorem unitPhase_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    unitPhase z = z / (‖z‖ : ℂ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

@[simp]
theorem unitPhase_zero :
    unitPhase 0 = 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd rfl h

/-- The unit phase factor always has modulus $1$. -/
theorem norm_unitPhase_eq_one (z : ℂ) :
    ‖unitPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [unitPhase_of_ne_zero hz, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)

/-- Multiplying $z$ by the conjugate of its unit phase yields $|z|$. -/
theorem mul_conj_unitPhase (z : ℂ) :
    z * star (unitPhase z) = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [unitPhase_of_ne_zero hz, star_div₀, Complex.star_def, Complex.conj_ofReal,
      ← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    push_cast
    rw [sq, mul_div_cancel_right₀ _ hnorm]

/-- Coordinatewise amplitude projection (`eq. G`): assigns nonnegative amplitude
$\max(|g_{\bf v}|_m, 0)$ while preserving the phase of each entry $g_m$. -/
noncomputable def projectAmplitude {S : ℕ} (targetAmp : Fin S → ℝ)
    (g : EuclideanSpace ℂ (Fin S)) : EuclideanSpace ℂ (Fin S) :=
  WithLp.toLp 2 fun m : Fin S ↦ ((max (targetAmp m) 0 : ℝ) : ℂ) * unitPhase (g m)

theorem projectAmplitude_def {S : ℕ} (targetAmp : Fin S → ℝ)
    (g : EuclideanSpace ℂ (Fin S)) :
    projectAmplitude targetAmp g =
      WithLp.toLp 2 fun m : Fin S ↦ ((max (targetAmp m) 0 : ℝ) : ℂ) * unitPhase (g m) := rfl

@[simp]
theorem projectAmplitude_apply {S : ℕ} (targetAmp : Fin S → ℝ)
    (g : EuclideanSpace ℂ (Fin S)) (m : Fin S) :
    projectAmplitude targetAmp g m = ((max (targetAmp m) 0 : ℝ) : ℂ) * unitPhase (g m) := rfl

/-- Each coordinate of `projectAmplitude targetAmp g` has modulus
$\max(\mathrm{targetAmp}_m, 0)$. -/
theorem norm_projectAmplitude_apply {S : ℕ} (targetAmp : Fin S → ℝ)
    (g : EuclideanSpace ℂ (Fin S)) (m : Fin S) :
    ‖projectAmplitude targetAmp g m‖ = max (targetAmp m) 0 := by
  rw [projectAmplitude_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (le_max_right _ _), norm_unitPhase_eq_one, mul_one]

private lemma norm_sub_sq_complex (z u : ℂ) :
    ‖z - u‖ ^ 2 = ‖z‖ ^ 2 + ‖u‖ ^ 2 - 2 * (z * star u).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, Complex.star_def]

/-- Nearest-point optimality of coordinatewise amplitude projection (`eq. eq10`): among all
vectors ${\bf w}$ with entrywise moduli $\max(\mathrm{targetAmp}_m, 0)$, `projectAmplitude`
minimizes $\|{\bf g} - {\bf w}\|_2^2$. -/
theorem projectAmplitude_nearest_point {S : ℕ} (targetAmp : Fin S → ℝ)
    (g w : EuclideanSpace ℂ (Fin S))
    (hw : ∀ m : Fin S, ‖w m‖ = max (targetAmp m) 0) :
    ‖g - projectAmplitude targetAmp g‖ ^ 2 ≤ ‖g - w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  set r : ℝ := max (targetAmp m) 0
  have hproj_norm : ‖(projectAmplitude targetAmp g).ofLp m‖ = r :=
    norm_projectAmplitude_apply targetAmp g m
  have hproj_coord :
      (projectAmplitude targetAmp g).ofLp m = (r : ℂ) * unitPhase (g.ofLp m) := rfl
  have hproj_re :
      (g.ofLp m * star ((projectAmplitude targetAmp g).ofLp m)).re = r * ‖g.ofLp m‖ := by
    rw [hproj_coord, star_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, ← mul_assoc, mul_conj_unitPhase, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]
  have hw_re : (g.ofLp m * star (w.ofLp m)).re ≤ r * ‖g.ofLp m‖ := by
    calc
      (g.ofLp m * star (w.ofLp m)).re ≤ ‖g.ofLp m * star (w.ofLp m)‖ := Complex.re_le_norm _
      _ = ‖g.ofLp m‖ * ‖w.ofLp m‖ := by rw [norm_mul, norm_star]
      _ = r * ‖g.ofLp m‖ := by rw [hw m, mul_comm]
  change ‖g.ofLp m - (projectAmplitude targetAmp g).ofLp m‖ ^ 2 ≤ ‖g.ofLp m - w.ofLp m‖ ^ 2
  rw [norm_sub_sq_complex, norm_sub_sq_complex, hproj_norm, hw m, hproj_re]
  linarith

/-- Euclidean unit-sphere normalization (`eq. v_nor`): returns ${\bf v} / \|{\bf v}\|_2$ when
${\bf v} \ne {\bf 0}$, and `fallback` otherwise. -/
noncomputable def normalizeCodeword {N : ℕ}
    (v fallback : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  if v ≠ 0 then (‖v‖⁻¹ : ℝ) • v else fallback

theorem normalizeCodeword_def {N : ℕ}
    (v fallback : EuclideanSpace ℂ (Fin N)) :
    normalizeCodeword v fallback = if v ≠ 0 then (‖v‖⁻¹ : ℝ) • v else fallback := rfl

@[simp]
theorem normalizeCodeword_of_ne_zero {N : ℕ}
    {v fallback : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0) :
    normalizeCodeword v fallback = (‖v‖⁻¹ : ℝ) • v :=
  ite_eq_left_iff.mpr fun h ↦ absurd hv h

@[simp]
theorem normalizeCodeword_zero {N : ℕ}
    (fallback : EuclideanSpace ℂ (Fin N)) :
    normalizeCodeword 0 fallback = fallback :=
  ite_eq_right_iff.mpr fun h ↦ absurd rfl h

/-- Normalizing any vector with a unit-norm fallback yields a unit-norm codeword. -/
theorem norm_normalizeCodeword_eq_one {N : ℕ}
    {v fallback : EuclideanSpace ℂ (Fin N)} (hfb : ‖fallback‖ = 1) :
    ‖normalizeCodeword v fallback‖ = 1 := by
  by_cases hv : v = 0
  · simp [hv, hfb]
  · rw [normalizeCodeword_of_ne_zero hv, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Scaling `normalizeCodeword v fallback` by $\|{\bf v}\|_2$ always recovers ${\bf v}$. -/
theorem smul_normalizeCodeword_eq_self {N : ℕ}
    (v fallback : EuclideanSpace ℂ (Fin N)) :
    (‖v‖ : ℝ) • normalizeCodeword v fallback = v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [normalizeCodeword_of_ne_zero hv, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

/-! ### Lemma 1 and Appendix A: Unit-Sphere Projection Geometry -/

private lemma inner_real_eq_re_inner_complex {N : ℕ}
    (u v : EuclideanSpace ℂ (Fin N)) :
    inner ℝ u v = RCLike.re (inner ℂ u v) := by
  simp only [PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.mul_re]

/-- Exact squared-distance difference identity (`proof5`, `proof4`, `proof6` in Appendix A): for
unit vectors ${\bf u}, {\bf u}'$ with ${\bf w} = \|{\bf w}\|_2 {\bf u}'$,
$$\|{\bf u} - {\bf w}\|_2^2 - \|{\bf u}' - {\bf w}\|_2^2 =
2 \|{\bf w}\|_2 (1 - \mathrm{Re}\langle {\bf u}, {\bf u}'\rangle).$$ -/
theorem norm_sub_sq_sub_normalize_eq {N : ℕ}
    {u u' w : EuclideanSpace ℂ (Fin N)}
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hw : w = (‖w‖ : ℝ) • u') :
    ‖u - w‖ ^ 2 - ‖u' - w‖ ^ 2 = 2 * ‖w‖ * (1 - RCLike.re (inner ℂ u u')) := by
  have h1 : ‖u - w‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u w + ‖w‖ ^ 2 :=
    norm_sub_sq_real u w
  have h2 : ‖u' - w‖ ^ 2 = ‖u'‖ ^ 2 - 2 * inner ℝ u' w + ‖w‖ ^ 2 :=
    norm_sub_sq_real u' w
  have hi1 : inner ℝ u w = ‖w‖ * inner ℝ u u' := by
    conv_lhs => rw [hw]
    exact inner_smul_right u u' ‖w‖
  have hi2 : inner ℝ u' w = ‖w‖ := by
    conv_lhs => rw [hw]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hu']
    ring
  rw [h1, h2, hu, hu', hi1, hi2, inner_real_eq_re_inner_complex]
  ring

/-- Repaired non-strict Lemma 1: projecting ${\bf w}$ onto the unit sphere yields a point ${\bf u}'$
no farther from ${\bf w}$ than any unit vector ${\bf u}$. -/
theorem lemma1_unit_sphere_projection_le {N : ℕ}
    {u u' w : EuclideanSpace ℂ (Fin N)}
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hw : w = (‖w‖ : ℝ) • u') :
    ‖u' - w‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by
  have hdiff := norm_sub_sq_sub_normalize_eq hu hu' hw
  have hre_le : RCLike.re (inner ℂ u u') ≤ 1 := by
    calc
      RCLike.re (inner ℂ u u') ≤ ‖inner ℂ u u'‖ := RCLike.re_le_norm _
      _ ≤ ‖u‖ * ‖u'‖ := norm_inner_le_norm u u'
      _ = 1 := by rw [hu, hu', mul_one]
  have hnonneg : 0 ≤ 2 * ‖w‖ * (1 - RCLike.re (inner ℂ u u')) :=
    mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg w)) (sub_nonneg.mpr hre_le)
  linarith

/-- Strict decrease characterization for Lemma 1:
$\|{\bf u}' - {\bf w}\|_2^2 < \|{\bf u} - {\bf w}\|_2^2$ holds if and only if
${\bf w} \ne {\bf 0}$ and ${\bf u} \ne {\bf u}'$. -/
theorem lemma1_unit_sphere_projection_lt_iff {N : ℕ}
    {u u' w : EuclideanSpace ℂ (Fin N)}
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hw : w = (‖w‖ : ℝ) • u') :
    ‖u' - w‖ ^ 2 < ‖u - w‖ ^ 2 ↔ w ≠ 0 ∧ u ≠ u' := by
  have hdiff := norm_sub_sq_sub_normalize_eq hu hu' hw
  have hdist : ‖u - u'‖ ^ 2 = 2 * (1 - RCLike.re (inner ℂ u u')) := by
    rw [norm_sub_sq_real u u', hu, hu', inner_real_eq_re_inner_complex]
    ring
  have hprod : 2 * ‖w‖ * (1 - RCLike.re (inner ℂ u u')) = ‖w‖ * ‖u - u'‖ ^ 2 := by
    calc
      2 * ‖w‖ * (1 - RCLike.re (inner ℂ u u'))
        = ‖w‖ * (2 * (1 - RCLike.re (inner ℂ u u'))) := by ring
      _ = ‖w‖ * ‖u - u'‖ ^ 2 := by rw [← hdist]
  rw [← sub_pos, hdiff, hprod]
  constructor
  · intro hpos
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0, norm_zero, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    have hu_ne : u ≠ u' := by
      intro hu_eq
      rw [hu_eq, sub_self, norm_zero, sq, mul_zero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨hw_ne, hu_ne⟩
  · rintro ⟨hw_ne, hu_ne⟩
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hsub_pos : 0 < ‖u - u'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne)
    exact mul_pos hw_pos (sq_pos_of_pos hsub_pos)

/-- Explicit counterexample showing strict inequality in Lemma 1 (`proof7`) fails at a
stationary point ${\bf u} = {\bf u}'$. -/
theorem lemma1_strict_counterexample_at_fixed_point :
    ∃ (u u' w : EuclideanSpace ℂ (Fin 1)),
      ‖u‖ = 1 ∧ ‖u'‖ = 1 ∧ w = (‖w‖ : ℝ) • u' ∧ ¬(‖u' - w‖ ^ 2 < ‖u - w‖ ^ 2) := by
  let u : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u]
    nlinarith [norm_nonneg u]
  refine ⟨u, u, u, hu, hu, ?_, ?_⟩
  · rw [hu, one_smul]
  · exact lt_irrefl _

/-! ### Algorithm 1 Iterates and Section III-C Convergence Chain -/

/-- Moore-Penrose right pseudoinverse action $({\bf A} {\bf A}^H)^{-1} {\bf A} {\bf g}$ (`v2`). -/
noncomputable def leastSquaresCodeword {N S : ℕ}
    (A : Matrix (Fin N) (Fin S) ℂ)
    (g : EuclideanSpace ℂ (Fin S)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 ((A * A.conjTranspose)⁻¹.mulVec (A.mulVec g.ofLp))

theorem leastSquaresCodeword_def {N S : ℕ}
    (A : Matrix (Fin N) (Fin S) ℂ) (g : EuclideanSpace ℂ (Fin S)) :
    leastSquaresCodeword A g =
      WithLp.toLp 2 ((A * A.conjTranspose)⁻¹.mulVec (A.mulVec g.ofLp)) := rfl

@[simp]
theorem leastSquaresCodeword_apply {N S : ℕ}
    (A : Matrix (Fin N) (Fin S) ℂ) (g : EuclideanSpace ℂ (Fin S)) (i : Fin N) :
    leastSquaresCodeword A g i = ((A * A.conjTranspose)⁻¹.mulVec (A.mulVec g.ofLp)) i := rfl

/-- Iteration state $(\hat{\bf v}_{(s)}, {\bf g}_{(s)}, {\bf g}'_{(s)}, \hat{\bf v}'_{(s)})$ of
Algorithm 1 for near-field codeword design. -/
structure GSIterate (N S : ℕ) where
  /-- Current unit-norm codeword $\hat{\bf v}_{(s)} \in \mathbb{C}^N$. -/
  codeword : EuclideanSpace ℂ (Fin N)
  /-- Realized beam pattern ${\bf g}_{(s)} \in \mathbb{C}^S$. -/
  beamPattern : EuclideanSpace ℂ (Fin S)
  /-- Amplitude-projected beam pattern ${\bf g}'_{(s)} \in \mathbb{C}^S$. -/
  projectedBeam : EuclideanSpace ℂ (Fin S)
  /-- Unnormalized least-squares codeword $\hat{\bf v}'_{(s)} \in \mathbb{C}^N$. -/
  rawCodeword : EuclideanSpace ℂ (Fin N)

/-- Recursive state sequence of Algorithm 1: index $0$ captures the initial beam pattern
${\bf g}_{(0)}$ (`G0`) and initial least-squares codeword $\hat{\bf v}'_{(0)}$, while index
$s + 1$ normalizes $\hat{\bf v}'_{(s)}$ (`v_nor`), propagates
${\bf g}_{(s+1)} = {\bf A}^H \hat{\bf v}_{(s+1)}$ (`v1`), projects amplitudes to
${\bf g}'_{(s+1)}$ (`G`), and computes $\hat{\bf v}'_{(s+1)}$ (`v2`). -/
noncomputable def gsIterate {N S : ℕ} (A : Matrix (Fin N) (Fin S) ℂ)
    (targetAmp : Fin S → ℝ) (initPhase : EuclideanSpace ℂ (Fin S))
    (fallback : EuclideanSpace ℂ (Fin N)) : ℕ → GSIterate N S
  | 0 =>
      let g0 := projectAmplitude targetAmp initPhase
      { codeword := fallback
        beamPattern := g0
        projectedBeam := g0
        rawCodeword := leastSquaresCodeword A g0 }
  | s + 1 =>
      let prev := gsIterate A targetAmp initPhase fallback s
      let vNext := normalizeCodeword prev.rawCodeword fallback
      let gNext := WithLp.toLp 2 (A.conjTranspose.mulVec vNext.ofLp)
      let gProjNext := projectAmplitude targetAmp gNext
      let vRawNext := leastSquaresCodeword A gProjNext
      { codeword := vNext
        beamPattern := gNext
        projectedBeam := gProjNext
        rawCodeword := vRawNext }

@[simp]
theorem gsIterate_zero {N S : ℕ} (A : Matrix (Fin N) (Fin S) ℂ)
    (targetAmp : Fin S → ℝ) (initPhase : EuclideanSpace ℂ (Fin S))
    (fallback : EuclideanSpace ℂ (Fin N)) :
    gsIterate A targetAmp initPhase fallback 0 =
      { codeword := fallback
        beamPattern := projectAmplitude targetAmp initPhase
        projectedBeam := projectAmplitude targetAmp initPhase
        rawCodeword := leastSquaresCodeword A (projectAmplitude targetAmp initPhase) } :=
  gsIterate.eq_1 A targetAmp initPhase fallback

@[simp]
theorem gsIterate_succ {N S : ℕ} (A : Matrix (Fin N) (Fin S) ℂ)
    (targetAmp : Fin S → ℝ) (initPhase : EuclideanSpace ℂ (Fin S))
    (fallback : EuclideanSpace ℂ (Fin N)) (s : ℕ) :
    gsIterate A targetAmp initPhase fallback (s + 1) =
      let prev := gsIterate A targetAmp initPhase fallback s
      let vNext := normalizeCodeword prev.rawCodeword fallback
      let gNext := WithLp.toLp 2 (A.conjTranspose.mulVec vNext.ofLp)
      let gProjNext := projectAmplitude targetAmp gNext
      let vRawNext := leastSquaresCodeword A gProjNext
      { codeword := vNext
        beamPattern := gNext
        projectedBeam := gProjNext
        rawCodeword := vRawNext } :=
  gsIterate.eq_2 A targetAmp initPhase fallback s

/-- Squared error in the beam-pattern plane $E_{(s)} = \|{\bf g}_{(s)} - {\bf g}'_{(s)}\|_2^2$
(`proof1`). -/
noncomputable def beamPlaneError {N S : ℕ} (it : GSIterate N S) : ℝ :=
  ‖it.beamPattern - it.projectedBeam‖ ^ 2

theorem beamPlaneError_def {N S : ℕ} (it : GSIterate N S) :
    beamPlaneError it = ‖it.beamPattern - it.projectedBeam‖ ^ 2 := rfl

/-- Squared error in the codeword plane
$E_{(s)}^0 = \|\hat{\bf v}_{(s+1)} - \hat{\bf v}'_{(s)}\|_2^2$ (`E0`). -/
noncomputable def codewordPlaneError {N S : ℕ} (cur next : GSIterate N S) : ℝ :=
  ‖next.codeword - cur.rawCodeword‖ ^ 2

theorem codewordPlaneError_def {N S : ℕ} (cur next : GSIterate N S) :
    codewordPlaneError cur next = ‖next.codeword - cur.rawCodeword‖ ^ 2 := rfl

/-- Every iterate codeword $\hat{\bf v}_{(s)}$ produced by Algorithm 1 has unit $\ell_2$-norm
whenever `fallback` has unit norm. -/
theorem norm_gsIterate_eq_one {N S : ℕ} (A : Matrix (Fin N) (Fin S) ℂ)
    (targetAmp : Fin S → ℝ) (initPhase : EuclideanSpace ℂ (Fin S))
    {fallback : EuclideanSpace ℂ (Fin N)} (hfb : ‖fallback‖ = 1) (s : ℕ) :
    ‖(gsIterate A targetAmp initPhase fallback s).codeword‖ = 1 := by
  cases s with
  | zero =>
      rw [gsIterate_zero]
      exact hfb
  | succ k =>
      rw [gsIterate_succ]
      exact norm_normalizeCodeword_eq_one hfb

private lemma inner_conjTranspose_mulVec_eq_zero {N S : ℕ}
    (A : Matrix (Fin N) (Fin S) ℂ) (u : Fin N → ℂ) (r : Fin S → ℂ)
    (hr : A.mulVec r = 0) :
    inner ℂ (WithLp.toLp 2 (A.conjTranspose.mulVec u)) (WithLp.toLp 2 r) = 0 := by
  rw [PiLp.inner_apply]
  have hsum :
      (∑ m : Fin S, inner ℂ ((A.conjTranspose.mulVec u) m) (r m)) =
        ∑ i : Fin N, star (u i) * (A.mulVec r) i := by
    simp only [RCLike.inner_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hsum, hr]
  simp

private lemma matrix_mul_inv_of_isUnit {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : IsUnit M) :
    M * M⁻¹ = 1 := by
  obtain ⟨u, rfl⟩ := hM
  have hinv : (u : Matrix (Fin N) (Fin N) ℂ)⁻¹ = ((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : _) :=
    Matrix.inv_eq_right_inv u.mul_inv
  rw [hinv]
  exact u.mul_inv

/-- Least-squares orthogonal projection Pythagoras identity: when ${\bf A} {\bf A}^H$ is
invertible and $\hat{\bf v}' = ({\bf A} {\bf A}^H)^{-1} {\bf A} {\bf g}'$, the residual
${\bf A}^H \hat{\bf v}' - {\bf g}'$ satisfies
${\bf A}({\bf A}^H \hat{\bf v}' - {\bf g}') = {\bf 0}$, so
$$\|{\bf A}^H {\bf v} - {\bf g}'\|_2^2 = \|{\bf A}^H ({\bf v} - \hat{\bf v}')\|_2^2 +
\|{\bf A}^H \hat{\bf v}' - {\bf g}'\|_2^2 \ge \|{\bf A}^H ({\bf v} - \hat{\bf v}')\|_2^2.$$ -/
theorem leastSquares_pythagoras_error {N S : ℕ} {A : Matrix (Fin N) (Fin S) ℂ}
    (hA : IsUnit (A * A.conjTranspose))
    (v : EuclideanSpace ℂ (Fin N)) (g' : EuclideanSpace ℂ (Fin S)) :
    let v' := leastSquaresCodeword A g'
    A.mulVec (A.conjTranspose.mulVec v'.ofLp - g'.ofLp) = 0 ∧
      ‖WithLp.toLp 2 (A.conjTranspose.mulVec v.ofLp) - g'‖ ^ 2 =
        ‖WithLp.toLp 2 (A.conjTranspose.mulVec (v - v').ofLp)‖ ^ 2 +
          ‖WithLp.toLp 2 (A.conjTranspose.mulVec v'.ofLp) - g'‖ ^ 2 ∧
      ‖WithLp.toLp 2 (A.conjTranspose.mulVec (v - v').ofLp)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (A.conjTranspose.mulVec v.ofLp) - g'‖ ^ 2 := by
  dsimp only
  set v' : EuclideanSpace ℂ (Fin N) := leastSquaresCodeword A g'
  have hinv : (A * A.conjTranspose) * (A * A.conjTranspose)⁻¹ = 1 :=
    matrix_mul_inv_of_isUnit hA
  have hv'_ofLp : v'.ofLp = (A * A.conjTranspose)⁻¹.mulVec (A.mulVec g'.ofLp) := rfl
  have horth_vec : A.mulVec (A.conjTranspose.mulVec v'.ofLp - g'.ofLp) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hv'_ofLp,
      Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, sub_self]
  set x : EuclideanSpace ℂ (Fin S) := WithLp.toLp 2 (A.conjTranspose.mulVec (v - v').ofLp)
  set y : EuclideanSpace ℂ (Fin S) := WithLp.toLp 2 (A.conjTranspose.mulVec v'.ofLp) - g'
  have hy_eq : y = WithLp.toLp 2 (A.conjTranspose.mulVec v'.ofLp - g'.ofLp) := by
    ext m
    rfl
  have hxy_sum : x + y = WithLp.toLp 2 (A.conjTranspose.mulVec v.ofLp) - g' := by
    ext m
    simp [x, y, Matrix.mulVec_sub]
  have hinner : inner ℂ x y = 0 := by
    rw [hy_eq]
    exact inner_conjTranspose_mulVec_eq_zero A (v - v').ofLp _ horth_vec
  have hpyth : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, inner_real_eq_re_inner_complex, hinner]
    simp
  rw [hxy_sum] at hpyth
  exact ⟨horth_vec, hpyth, by linarith [sq_nonneg ‖y‖]⟩

/-- For every iteration $k + 1$ of Algorithm 1, the beam-pattern plane error $E_{(k+1)}$ equals
the theoretical codeword objective (`P1`) evaluated at $\hat{\bf v}_{(k+1)}$ and
${\bf g}'_{(k+1)}$. -/
theorem beamPlaneError_succ_eq_theoreticalCodewordObj {N S : ℕ}
    (A : Matrix (Fin N) (Fin S) ℂ) (targetAmp : Fin S → ℝ)
    (initPhase : EuclideanSpace ℂ (Fin S)) (fallback : EuclideanSpace ℂ (Fin N)) (k : ℕ) :
    let it := gsIterate A targetAmp initPhase fallback (k + 1)
    beamPlaneError it = theoreticalCodewordObj A it.codeword it.projectedBeam := rfl

/-- When ${\bf A} {\bf A}^H$ is invertible, the least-squares update $\hat{\bf v}'$ (`v2`)
achieves at most the `(P1)` objective `theoreticalCodewordObj` of any codeword ${\bf v}$. -/
theorem leastSquares_theoreticalCodewordObj_le {N S : ℕ} {A : Matrix (Fin N) (Fin S) ℂ}
    (hA : IsUnit (A * A.conjTranspose)) (v : EuclideanSpace ℂ (Fin N))
    (g' : EuclideanSpace ℂ (Fin S)) :
    theoreticalCodewordObj A (leastSquaresCodeword A g') g' ≤
      theoreticalCodewordObj A v g' := by
  have hpyth := (leastSquares_pythagoras_error hA v g').2.1
  rw [theoreticalCodewordObj_def, theoreticalCodewordObj_def]
  linarith [sq_nonneg
    ‖WithLp.toLp 2 (A.conjTranspose.mulVec (v - leastSquaresCodeword A g').ofLp)‖]

private lemma norm_sq_conjTranspose_unitary {N : ℕ}
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : U.conjTranspose * U = 1)
    (x : EuclideanSpace ℂ (Fin N)) :
    ‖WithLp.toLp 2 (U.conjTranspose.mulVec x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  have hinner :
      inner ℂ (WithLp.toLp 2 (U.conjTranspose.mulVec x.ofLp))
        (WithLp.toLp 2 (U.conjTranspose.mulVec x.ofLp)) = inner ℂ x x := by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    have hsum :
        (∑ m : Fin N,
          (U.conjTranspose.mulVec x.ofLp) m * star ((U.conjTranspose.mulVec x.ofLp) m)) =
          ∑ i : Fin N, x.ofLp i * star (x.ofLp i) := by
      have h1 :
          (∑ m : Fin N,
            (U.conjTranspose.mulVec x.ofLp) m * star ((U.conjTranspose.mulVec x.ofLp) m)) =
            ∑ i : Fin N, star (x.ofLp i) * ((U * U.conjTranspose).mulVec x.ofLp) i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.mul_apply,
          RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [h1, hU', Matrix.one_mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    exact_mod_cast hsum
  have hself1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 (U.conjTranspose.mulVec x.ofLp))
  have hself2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
  rw [hinner, hself2] at hself1
  exact_mod_cast hself1.symm

/-- Horizontal block concatenation $[{\bf A}_1, {\bf A}_2] \in \mathbb{C}^{N \times (N + K)}$
for decomposing the polar-domain codebook matrix into far-field and near-field blocks. -/
def blockColumns {N K : ℕ} (A₁ : Matrix (Fin N) (Fin N) ℂ)
    (A₂ : Matrix (Fin N) (Fin K) ℂ) : Matrix (Fin N) (Fin (N + K)) ℂ :=
  Matrix.of fun i m ↦ Sum.elim (A₁ i) (A₂ i) (finSumFinEquiv.symm m)

/-- Far-field DFT submatrix energy lower bound (`proof9`, `proof8`): when
${\bf A} = [{\bf A}_1, {\bf A}_2]$ has a unitary far-field block
${\bf A}_1 \in \mathbb{C}^{N \times N}$ (${\bf A}_1^H {\bf A}_1 = {\bf I}_N$),
$$\|{\bf A}^H {\bf x}\|_2^2 = \|{\bf x}\|_2^2 + \|{\bf A}_2^H {\bf x}\|_2^2 \ge
\|{\bf x}\|_2^2.$$ -/
theorem farField_dft_frame_lower_bound {N K : ℕ}
    (A₁ : Matrix (Fin N) (Fin N) ℂ) (A₂ : Matrix (Fin N) (Fin K) ℂ)
    (hA₁ : A₁.conjTranspose * A₁ = 1) (x : EuclideanSpace ℂ (Fin N)) :
    let A := blockColumns A₁ A₂
    ‖WithLp.toLp 2 (A.conjTranspose.mulVec x.ofLp)‖ ^ 2 =
      ‖x‖ ^ 2 + ‖WithLp.toLp 2 (A₂.conjTranspose.mulVec x.ofLp)‖ ^ 2 ∧
    ‖x‖ ^ 2 ≤ ‖WithLp.toLp 2 (A.conjTranspose.mulVec x.ofLp)‖ ^ 2 := by
  dsimp only
  set A := blockColumns A₁ A₂
  have hsplit :
      ‖WithLp.toLp 2 (A.conjTranspose.mulVec x.ofLp)‖ ^ 2 =
        ‖WithLp.toLp 2 (A₁.conjTranspose.mulVec x.ofLp)‖ ^ 2 +
          ‖WithLp.toLp 2 (A₂.conjTranspose.mulVec x.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrow :
          (A.conjTranspose.mulVec x.ofLp) (finSumFinEquiv (Sum.inl i)) =
            (A₁.conjTranspose.mulVec x.ofLp) i := by
        simp [A, blockColumns, Matrix.mulVec, dotProduct]
      change ‖(A.conjTranspose.mulVec x.ofLp) (finSumFinEquiv (Sum.inl i))‖ ^ 2 =
        ‖(A₁.conjTranspose.mulVec x.ofLp) i‖ ^ 2
      rw [hrow]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrow :
          (A.conjTranspose.mulVec x.ofLp) (finSumFinEquiv (Sum.inr j)) =
            (A₂.conjTranspose.mulVec x.ofLp) j := by
        simp [A, blockColumns, Matrix.mulVec, dotProduct]
      change ‖(A.conjTranspose.mulVec x.ofLp) (finSumFinEquiv (Sum.inr j))‖ ^ 2 =
        ‖(A₂.conjTranspose.mulVec x.ofLp) j‖ ^ 2
      rw [hrow]
  rw [norm_sq_conjTranspose_unitary A₁ hA₁ x] at hsplit
  exact ⟨hsplit, by linarith [sq_nonneg ‖WithLp.toLp 2 (A₂.conjTranspose.mulVec x.ofLp)‖]⟩

/-- First half of the Section III-C convergence chain (`eq2`): for any iteration $s \ge 1$ of
Algorithm 1 with a far-field unitary block ${\bf A}_1$ and nonsingular ${\bf A} {\bf A}^H$,
$$E_{(s)}^0 \le E_{(s)}.$$ -/
theorem gs_codewordPlaneError_le_beamPlaneError {N K : ℕ}
    (A₁ : Matrix (Fin N) (Fin N) ℂ) (A₂ : Matrix (Fin N) (Fin K) ℂ)
    (hA₁ : A₁.conjTranspose * A₁ = 1)
    (hA : IsUnit (blockColumns A₁ A₂ * (blockColumns A₁ A₂).conjTranspose))
    (targetAmp : Fin (N + K) → ℝ)
    (initPhase : EuclideanSpace ℂ (Fin (N + K)))
    {fallback : EuclideanSpace ℂ (Fin N)} (hfb : ‖fallback‖ = 1)
    {s : ℕ} (hs : 1 ≤ s) :
    codewordPlaneError (gsIterate (blockColumns A₁ A₂) targetAmp initPhase fallback s)
        (gsIterate (blockColumns A₁ A₂) targetAmp initPhase fallback (s + 1)) ≤
      beamPlaneError (gsIterate (blockColumns A₁ A₂) targetAmp initPhase fallback s) := by
  set A := blockColumns A₁ A₂
  set cur := gsIterate A targetAmp initPhase fallback s
  set next := gsIterate A targetAmp initPhase fallback (s + 1)
  have hnext_code : next.codeword = normalizeCodeword cur.rawCodeword fallback := by
    simp [next, cur]
  have hcur_norm : ‖cur.codeword‖ = 1 :=
    norm_gsIterate_eq_one A targetAmp initPhase hfb s
  have hnext_norm : ‖next.codeword‖ = 1 :=
    norm_gsIterate_eq_one A targetAmp initPhase hfb (s + 1)
  have hraw_eq : cur.rawCodeword = (‖cur.rawCodeword‖ : ℝ) • next.codeword := by
    rw [hnext_code, smul_normalizeCodeword_eq_self]
  have hlem1 : codewordPlaneError cur next ≤ ‖cur.codeword - cur.rawCodeword‖ ^ 2 :=
    lemma1_unit_sphere_projection_le hcur_norm hnext_norm hraw_eq
  have hframe :
      ‖cur.codeword - cur.rawCodeword‖ ^ 2 ≤
        ‖WithLp.toLp 2 (A.conjTranspose.mulVec (cur.codeword - cur.rawCodeword).ofLp)‖ ^ 2 :=
    (farField_dft_frame_lower_bound A₁ A₂ hA₁ (cur.codeword - cur.rawCodeword)).2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hcur_beam :
      cur.beamPattern = WithLp.toLp 2 (A.conjTranspose.mulVec cur.codeword.ofLp) := by
    simp [cur]
  have hcur_raw : cur.rawCodeword = leastSquaresCodeword A cur.projectedBeam := by
    simp [cur]
  have hpyth :
      ‖WithLp.toLp 2 (A.conjTranspose.mulVec (cur.codeword - cur.rawCodeword).ofLp)‖ ^ 2 ≤
        beamPlaneError cur := by
    rw [beamPlaneError_def, hcur_beam, hcur_raw]
    exact (leastSquares_pythagoras_error hA cur.codeword cur.projectedBeam).2.2
  exact le_trans hlem1 (le_trans hframe hpyth)

/-- Amplitude-projection step inequality (`eq10`): for all $s \in \mathbb{N}$,
$$E_{(s+1)} \le \|{\bf g}_{(s+1)} - {\bf g}'_{(s)}\|_2^2.$$ -/
theorem gs_beamPlaneError_next_le_cross {N S : ℕ}
    (A : Matrix (Fin N) (Fin S) ℂ)
    (targetAmp : Fin S → ℝ) (initPhase : EuclideanSpace ℂ (Fin S))
    (fallback : EuclideanSpace ℂ (Fin N)) (s : ℕ) :
    beamPlaneError (gsIterate A targetAmp initPhase fallback (s + 1)) ≤
      ‖(gsIterate A targetAmp initPhase fallback (s + 1)).beamPattern -
        (gsIterate A targetAmp initPhase fallback s).projectedBeam‖ ^ 2 := by
  have hw :
      ∀ m : Fin S,
        ‖(gsIterate A targetAmp initPhase fallback s).projectedBeam m‖ =
          max (targetAmp m) 0 := by
    cases s with
    | zero =>
        intro m
        rw [gsIterate_zero]
        exact norm_projectAmplitude_apply targetAmp initPhase m
    | succ k =>
        intro m
        rw [gsIterate_succ]
        exact norm_projectAmplitude_apply targetAmp _ m
  rw [beamPlaneError_def, gsIterate_succ]
  exact projectAmplitude_nearest_point targetAmp _ _ hw

/-- Full monotone convergence chain (`conc`) in the square unitary regime
(${\bf A}^H {\bf A} = {\bf I}_N$ and ${\bf A} {\bf A}^H = {\bf I}_N$): for every iteration
$s \ge 1$,
$$E_{(s+1)} \le E_{(s)}^0 \le E_{(s)}.$$ -/
theorem gs_monotone_chain_unitary {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ)
    (hA₁ : A.conjTranspose * A = 1) (hA₂ : A * A.conjTranspose = 1)
    (targetAmp : Fin N → ℝ) (initPhase : EuclideanSpace ℂ (Fin N))
    {fallback : EuclideanSpace ℂ (Fin N)} (hfb : ‖fallback‖ = 1)
    {s : ℕ} (hs : 1 ≤ s) :
    beamPlaneError (gsIterate A targetAmp initPhase fallback (s + 1)) ≤
        codewordPlaneError (gsIterate A targetAmp initPhase fallback s)
          (gsIterate A targetAmp initPhase fallback (s + 1)) ∧
      codewordPlaneError (gsIterate A targetAmp initPhase fallback s)
          (gsIterate A targetAmp initPhase fallback (s + 1)) ≤
        beamPlaneError (gsIterate A targetAmp initPhase fallback s) := by
  set cur := gsIterate A targetAmp initPhase fallback s
  set next := gsIterate A targetAmp initPhase fallback (s + 1)
  have hA_unit : IsUnit (A * A.conjTranspose) := by
    rw [hA₂]
    exact isUnit_one
  have hcur_norm : ‖cur.codeword‖ = 1 :=
    norm_gsIterate_eq_one A targetAmp initPhase hfb s
  have hnext_norm : ‖next.codeword‖ = 1 :=
    norm_gsIterate_eq_one A targetAmp initPhase hfb (s + 1)
  have hraw_eq : cur.rawCodeword = (‖cur.rawCodeword‖ : ℝ) • next.codeword := by
    have hnext_code : next.codeword = normalizeCodeword cur.rawCodeword fallback := by
      simp [next, cur]
    rw [hnext_code, smul_normalizeCodeword_eq_self]
  have hlem1 : codewordPlaneError cur next ≤ ‖cur.codeword - cur.rawCodeword‖ ^ 2 :=
    lemma1_unit_sphere_projection_le hcur_norm hnext_norm hraw_eq
  have hnorm_cur :
      ‖cur.codeword - cur.rawCodeword‖ ^ 2 =
        ‖WithLp.toLp 2 (A.conjTranspose.mulVec (cur.codeword - cur.rawCodeword).ofLp)‖ ^ 2 :=
    (norm_sq_conjTranspose_unitary A hA₁ (cur.codeword - cur.rawCodeword)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hcur_beam :
      cur.beamPattern = WithLp.toLp 2 (A.conjTranspose.mulVec cur.codeword.ofLp) := by
    simp [cur]
  have hcur_raw : cur.rawCodeword = leastSquaresCodeword A cur.projectedBeam := by
    simp [cur]
  have hright : codewordPlaneError cur next ≤ beamPlaneError cur := by
    calc
      codewordPlaneError cur next ≤ ‖cur.codeword - cur.rawCodeword‖ ^ 2 := hlem1
      _ = ‖WithLp.toLp 2 (A.conjTranspose.mulVec (cur.codeword - cur.rawCodeword).ofLp)‖ ^ 2 :=
        hnorm_cur
      _ ≤ beamPlaneError cur := by
        rw [beamPlaneError_def, hcur_beam, hcur_raw]
        exact (leastSquares_pythagoras_error hA_unit cur.codeword cur.projectedBeam).2.2
  have hproj_lift :
      cur.projectedBeam = WithLp.toLp 2 (A.conjTranspose.mulVec cur.rawCodeword.ofLp) := by
    ext i
    rw [hcur_raw, leastSquaresCodeword_def, hA₂, inv_one, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, hA₁, Matrix.one_mulVec]
  have hcross_eq :
      ‖next.beamPattern - cur.projectedBeam‖ ^ 2 = codewordPlaneError cur next := by
    have hnext_beam :
        next.beamPattern = WithLp.toLp 2 (A.conjTranspose.mulVec next.codeword.ofLp) := by
      simp [next]
    have hvec :
        next.beamPattern - cur.projectedBeam =
          WithLp.toLp 2 (A.conjTranspose.mulVec (next.codeword - cur.rawCodeword).ofLp) := by
      rw [hnext_beam, hproj_lift]
      ext i
      simp [Matrix.mulVec_sub]
    rw [hvec, norm_sq_conjTranspose_unitary A hA₁, codewordPlaneError_def]
  have hleft : beamPlaneError next ≤ codewordPlaneError cur next := by
    rw [← hcross_eq]
    exact gs_beamPlaneError_next_le_cross A targetAmp initPhase fallback (k + 1)
  exact ⟨hleft, hright⟩

/-! ### Explicit Overcomplete Counterexample (`N = 1, S = 2`) -/

/-- Explicit $N = 1, S = 2$ counterexample with ${\bf A} = [1, 1]$ (${\bf A}_1 = [1]$ unitary and
${\bf A}_2 = [1] \ne {\bf 0}$), $|{\bf g}_{\bf v}| = [1, 0]^T$, ${\bf f}_{(0)} = [1, 1]^T$, and
fallback $[1]$, showing $E_{(1)}^0 = 1/4 < 1 = E_{(2)}$ and refuting the unguarded equality
(`eq5`) in the overcomplete regime. -/
theorem gs_overcomplete_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℂ := !![(1 : ℂ), (1 : ℂ)]
    let targetAmp : Fin 2 → ℝ := ![1, 0]
    let initPhase : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let fallback : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
    IsUnit (A * A.conjTranspose) ∧
      ‖fallback‖ = 1 ∧
      codewordPlaneError (gsIterate A targetAmp initPhase fallback 1)
        (gsIterate A targetAmp initPhase fallback 2) = 1 / 4 ∧
      beamPlaneError (gsIterate A targetAmp initPhase fallback 2) = 1 ∧
      codewordPlaneError (gsIterate A targetAmp initPhase fallback 1)
        (gsIterate A targetAmp initPhase fallback 2) <
        beamPlaneError (gsIterate A targetAmp initPhase fallback 2) := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 2) ℂ := !![(1 : ℂ), (1 : ℂ)]
  set targetAmp : Fin 2 → ℝ := ![1, 0]
  set initPhase : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set fallback : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  have hAAH : A * A.conjTranspose = !![(2 : ℂ)] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  set invMat : Matrix (Fin 1) (Fin 1) ℂ := !![((1 / 2 : ℝ) : ℂ)]
  have hmul_r : A * A.conjTranspose * invMat = 1 := by
    rw [hAAH]
    ext i j
    fin_cases i
    fin_cases j
    simp [invMat, Matrix.mul_apply]
  have hmul_l : invMat * (A * A.conjTranspose) = 1 := by
    rw [hAAH]
    ext i j
    fin_cases i
    fin_cases j
    simp [invMat, Matrix.mul_apply]
  have hA_unit : IsUnit (A * A.conjTranspose) :=
    ⟨⟨A * A.conjTranspose, invMat, hmul_r, hmul_l⟩, rfl⟩
  have hfb : ‖fallback‖ = 1 := by
    have hsq : ‖fallback‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [fallback]
    nlinarith [norm_nonneg fallback]
  have hinv : (A * A.conjTranspose)⁻¹ = invMat :=
    Matrix.inv_eq_right_inv hmul_r
  have hg0 : projectAmplitude targetAmp initPhase = WithLp.toLp 2 ![1, 0] := by
    ext m
    fin_cases m <;> simp [projectAmplitude, targetAmp, initPhase, unitPhase]
  have hls10 :
      leastSquaresCodeword A (WithLp.toLp 2 ![1, 0]) =
        WithLp.toLp 2 ![((1 / 2 : ℝ) : ℂ)] := by
    ext i
    fin_cases i
    rw [leastSquaresCodeword_apply, hinv]
    simp [A, invMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv_norm : normalizeCodeword (WithLp.toLp 2 ![((1 / 2 : ℝ) : ℂ)]) fallback =
      WithLp.toLp 2 ![1] := by
    have hne : (WithLp.toLp 2 ![((1 / 2 : ℝ) : ℂ)] : EuclideanSpace ℂ (Fin 1)) ≠ 0 := by
      intro h0
      have := congr_fun (congr_arg WithLp.ofLp h0) 0
      simp at this
    have hnorm_half :
        ‖(WithLp.toLp 2 ![((1 / 2 : ℝ) : ℂ)] : EuclideanSpace ℂ (Fin 1))‖ = 1 / 2 := by
      have hsq :
          ‖(WithLp.toLp 2 ![((1 / 2 : ℝ) : ℂ)] : EuclideanSpace ℂ (Fin 1))‖ ^ 2 = (1 / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![((1 / 2 : ℝ) : ℂ)] : EuclideanSpace ℂ (Fin 1))]
    rw [normalizeCodeword_of_ne_zero hne, hnorm_half]
    ext i
    fin_cases i
    simp [Complex.real_smul]
  have hAH1 :
      WithLp.toLp 2 (A.conjTranspose.mulVec (WithLp.toLp 2 ![1] : EuclideanSpace ℂ (Fin 1)).ofLp) =
        WithLp.toLp 2 ![1, 1] := by
    ext m
    fin_cases m <;> simp [A, Matrix.mulVec, dotProduct]
  have hit1 :
      gsIterate A targetAmp initPhase fallback 1 =
        { codeword := WithLp.toLp 2 ![1]
          beamPattern := WithLp.toLp 2 ![1, 1]
          projectedBeam := WithLp.toLp 2 ![1, 0]
          rawCodeword := WithLp.toLp 2 ![((1 / 2 : ℝ) : ℂ)] } := by
    rw [gsIterate_succ, gsIterate_zero]
    dsimp only
    rw [hg0, hls10, hv_norm, hAH1, hg0, hls10]
  have hit2 :
      gsIterate A targetAmp initPhase fallback 2 =
        { codeword := WithLp.toLp 2 ![1]
          beamPattern := WithLp.toLp 2 ![1, 1]
          projectedBeam := WithLp.toLp 2 ![1, 0]
          rawCodeword := WithLp.toLp 2 ![((1 / 2 : ℝ) : ℂ)] } := by
    rw [gsIterate_succ, hit1]
    dsimp only
    rw [hv_norm, hAH1, hg0, hls10]
  have hE0 :
      codewordPlaneError (gsIterate A targetAmp initPhase fallback 1)
        (gsIterate A targetAmp initPhase fallback 2) = 1 / 4 := by
    rw [codewordPlaneError_def, hit1, hit2]
    dsimp only
    rw [EuclideanSpace.norm_sq_eq]
    simp
    norm_num
  have hE2 : beamPlaneError (gsIterate A targetAmp initPhase fallback 2) = 1 := by
    rw [beamPlaneError_def, hit2]
    dsimp only
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  refine ⟨hA_unit, hfb, hE0, hE2, ?_⟩
  linarith

end Papers.arxiv_2212_14705

end
