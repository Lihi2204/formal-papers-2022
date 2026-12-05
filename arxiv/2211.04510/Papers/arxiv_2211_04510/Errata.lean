module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.PolarStokes
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Formalization Notes Counterexamples for arXiv:2211.04510v1

Formalizes genuine-carrier counterexamples on `GappedProjector` and `SlowVaryingFn` verifying
typographical omissions in `main.tex` (`arXiv:2211.04510v1`) under
standard Lean axioms.

## Main declarations

- `trivialProjector`: the zero gapped projector $P = 0$ on
  $\ell^2(\mathbb{Z}^2 \times \sigma, \mathbb{C})$.
- `eq_2_12_missing_chern_counterexample`: verifies that Section 2.2 Eq. (2.12) omits the
  topological factor $\nu(P)$ on its right-hand side.
- `patchTrace`: finite-patch diagonal trace $\mathrm{Tr}_{\mathrm{patch}}(\cdot)$
  (Appendix B, line 857).
- `unitConstSlowVarying`, `patchCoordXSlowVarying`, `patchCoordYSlowVarying`: genuine $C^2$
  slow-varying functions agreeing with $(1, x, y)$ on the patch $[0, 1] \times [0, 1]$.
- `eq_b6_missing_prefactor_counterexample`: verifies that Appendix B Eq. (B.6) third line
  (line 910) omits the topological factor $\nu(P) / (2\pi i)$ on its right-hand side.

## Source correspondence

`main.tex`:
- Section 2.2, Eq. (2.12), line 424: `eq_2_12_missing_chern_counterexample`.
- Appendix B, Eq. (B.6), line 910: `eq_b6_missing_prefactor_counterexample`.

## Formalization Notes

1. Section 2.2, Eq. (2.12): prints
   $2\pi i \, \mathrm{Tr}[(PAP)^m, (PBP)^n] = m! n! / (m + n)!$, omitting $\nu(P)$ (which is
   included in Appendix B, Eq. B.10).
2. Appendix B, Eq. (B.6), third line (line 910): prints
   $2\pi i \, \mathrm{Tr}_{\mathrm{patch}}(P f_0 P [P f_1 P, P f_2 P]) =
   2\pi i \int_{\mathrm{patch}} f_0\, df_1 \wedge df_2$, omitting the prefactor $\nu(P)/(2\pi i)$
   on the right-hand side (which is restored in Eq. B.3).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory
open scoped ENNReal NNReal InnerProductSpace lp Topology

namespace Papers.arxiv_2211_04510

/-- The trivial zero projector $P = 0$ on $\ell^2(\mathbb{Z}^2 \times \sigma, \mathbb{C})$,
satisfying all axioms of `GappedProjector σ` with vanishing Chern number $\nu(0) = 0$. -/
def trivialProjector (σ : Type*) [Fintype σ] : GappedProjector σ where
  op := 0
  isIdempotent := by simp
  isSelfAdjoint := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ by simp
  decayConst := 1
  corrLength := 1
  decayConst_pos := zero_lt_one
  corrLength_pos := zero_lt_one
  decay j k := by
    simp only [zero_apply, inner_zero_right, norm_zero, one_mul]
    exact Real.exp_nonneg _

/-- **Erratum counterexample for Section 2.2, Eq. (2.12)**:
In `arXiv:2211.04510v1`, Eq. (2.12) writes
$2\pi i \, \mathrm{Tr}[(P A P)^m, (P B P)^n] = m! n! / (m + n)!$, omitting the topological factor
$\nu(P)$ (which is restored in Appendix B, Eq. B.10). For the trivial projector $P = 0$, the
left-hand side vanishes while $m! n! / (m + n)! > 0$ for all $m, n \ge 1$. -/
theorem eq_2_12_missing_chern_counterexample (σ : Type*) [Fintype σ]
    (S : SectorPartition) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let P := trivialProjector σ
    (2 * Real.pi * Complex.I) *
        ((P.op * spatialProj S.A * P.op) ^ m * (P.op * spatialProj S.B * P.op) ^ n -
          (P.op * spatialProj S.B * P.op) ^ n * (P.op * spatialProj S.A * P.op) ^ m).operatorTrace ≠
      ((m.factorial : ℝ) * (n.factorial : ℝ) / ((m + n).factorial : ℝ) : ℂ) := by
  intro P
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hlhs : (2 * Real.pi * Complex.I) *
      ((P.op * spatialProj S.A * P.op) ^ m * (P.op * spatialProj S.B * P.op) ^ n -
        (P.op * spatialProj S.B * P.op) ^ n * (P.op * spatialProj S.A * P.op) ^ m).operatorTrace =
        0 := by
    simp [P, trivialProjector, zero_pow hm0, zero_pow hn0, ContinuousLinearMap.operatorTrace_zero]
  rw [hlhs]
  have hrhs_pos : (0 : ℝ) < (m.factorial : ℝ) * (n.factorial : ℝ) / ((m + n).factorial : ℝ) := by
    positivity
  exact_mod_cast hrhs_pos.ne

/-! ### Patch trace and Appendix B Eq. (B.6) counterexample -/

/-- Finite-patch trace $\mathrm{Tr}_{\mathrm{patch}}(T) := \sum_{j \in \mathrm{patch}}
\langle j | T | j \rangle$ over a finite set of lattice sites (Appendix B, line 857). -/
def patchTrace {σ : Type*} (patch : Finset (LatticeSite σ))
    (T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) : ℂ :=
  ∑ j ∈ patch, ⟪siteBasis j, T (siteBasis j)⟫_ℂ

theorem patchTrace_def {σ : Type*} (patch : Finset (LatticeSite σ))
    (T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) :
    patchTrace patch T = ∑ j ∈ patch, ⟪siteBasis j, T (siteBasis j)⟫_ℂ := by
  rw [patchTrace]

@[simp]
theorem patchTrace_zero {σ : Type*} (patch : Finset (LatticeSite σ)) :
    patchTrace patch (0 : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) = 0 := by
  simp [patchTrace_def]

/-- Constant unit slow-varying function $f_0(x, y) = 1$ at scale $L = 1$. -/
def unitConstSlowVarying : SlowVaryingFn 1 where
  toFun _ := 1
  scale_pos := zero_lt_one
  contDiff := contDiff_const
  bound₀ := 1
  bound₁ := 0
  bound₂ := 0
  bound₀_nonneg := zero_le_one
  bound₁_nonneg := le_rfl
  bound₂_nonneg := le_rfl
  norm_le _ := by norm_num
  partialX_le _ := by simp [partialX_def]
  partialY_le _ := by simp [partialY_def]
  partialXX_le _ := by simp [partialX_def]
  partialXY_le _ := by simp [partialX_def, partialY_def]
  partialYY_le _ := by simp [partialY_def]

@[simp]
theorem unitConstSlowVarying_apply (p : ℝ × ℝ) : unitConstSlowVarying.toFun p = 1 := by
  rw [unitConstSlowVarying]

private def patchBump : ContDiffBump (0 : ℝ) where
  rIn := 2
  rOut := 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def compactCoord (x : ℝ) : ℝ := patchBump x * x

private lemma compactCoord_contDiff : ContDiff ℝ 2 compactCoord :=
  (patchBump.contDiff (n := 2)).mul contDiff_id

private lemma compactCoord_eq_self {x : ℝ} (hx : |x| ≤ 2) : compactCoord x = x := by
  have hmem : x ∈ Metric.closedBall (0 : ℝ) patchBump.rIn := by
    simpa [patchBump, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hx
  rw [compactCoord, patchBump.one_of_mem_closedBall hmem, one_mul]

private lemma compactCoord_eq_zero_of_gt {x : ℝ} (hx : 3 < |x|) : compactCoord x = 0 := by
  have hdist : patchBump.rOut ≤ dist x 0 := by
    simpa [patchBump, dist_zero_right, Real.norm_eq_abs] using hx.le
  rw [compactCoord, patchBump.zero_of_le_dist hdist, zero_mul]

private lemma compactCoord_deriv_eq_zero_of_gt {x : ℝ} (hx : 3 < |x|) :
    deriv compactCoord x = 0 := by
  have hopen : IsOpen {y : ℝ | 3 < |y|} := isOpen_lt continuous_const continuous_abs
  have hd : HasDerivWithinAt compactCoord 0 {y : ℝ | 3 < |y|} x :=
    (hasDerivWithinAt_const x {y : ℝ | 3 < |y|} (0 : ℝ)).congr
      (fun _ hy ↦ compactCoord_eq_zero_of_gt hy) (compactCoord_eq_zero_of_gt hx)
  exact (hd.hasDerivAt (hopen.mem_nhds hx)).deriv

private lemma compactCoord_deriv2_eq_zero_of_gt {x : ℝ} (hx : 3 < |x|) :
    deriv (deriv compactCoord) x = 0 := by
  have hopen : IsOpen {y : ℝ | 3 < |y|} := isOpen_lt continuous_const continuous_abs
  have hd : HasDerivWithinAt (deriv compactCoord) 0 {y : ℝ | 3 < |y|} x :=
    (hasDerivWithinAt_const x {y : ℝ | 3 < |y|} (0 : ℝ)).congr
      (fun _ hy ↦ compactCoord_deriv_eq_zero_of_gt hy) (compactCoord_deriv_eq_zero_of_gt hx)
  exact (hd.hasDerivAt (hopen.mem_nhds hx)).deriv

private lemma compactly_supported_abs_bound {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : ∀ x : ℝ, 3 < |x| → g x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |g x| ≤ M := by
  have hcomp : IsCompact (Set.Icc (-4 : ℝ) 4) := isCompact_Icc
  have hne : (Set.Icc (-4 : ℝ) 4).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨m, _, hm⟩ := hcomp.exists_isMaxOn hne (continuous_abs.comp hg).continuousOn
  refine ⟨|g m|, abs_nonneg _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc (-4 : ℝ) 4
  · exact hm hx
  · have hgt : 3 < |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [hsupp x hgt, abs_zero]
    exact abs_nonneg _

private def compactCoordBound₀ : ℝ :=
  (compactly_supported_abs_bound compactCoord_contDiff.continuous
    fun _ hx ↦ compactCoord_eq_zero_of_gt hx).choose

private lemma compactCoordBound₀_spec :
    0 ≤ compactCoordBound₀ ∧ ∀ x : ℝ, |compactCoord x| ≤ compactCoordBound₀ :=
  (compactly_supported_abs_bound compactCoord_contDiff.continuous
    fun _ hx ↦ compactCoord_eq_zero_of_gt hx).choose_spec

private def compactCoordBound₁ : ℝ :=
  (compactly_supported_abs_bound (compactCoord_contDiff.continuous_deriv (by decide))
    fun _ hx ↦ compactCoord_deriv_eq_zero_of_gt hx).choose

private lemma compactCoordBound₁_spec :
    0 ≤ compactCoordBound₁ ∧ ∀ x : ℝ, |deriv compactCoord x| ≤ compactCoordBound₁ :=
  (compactly_supported_abs_bound (compactCoord_contDiff.continuous_deriv (by decide))
    fun _ hx ↦ compactCoord_deriv_eq_zero_of_gt hx).choose_spec

private lemma compactCoord_deriv_contDiff : ContDiff ℝ 1 (deriv compactCoord) :=
  (contDiff_succ_iff_deriv.mp compactCoord_contDiff).2.2

private def compactCoordBound₂ : ℝ :=
  (compactly_supported_abs_bound (compactCoord_deriv_contDiff.continuous_deriv le_rfl)
    fun _ hx ↦ compactCoord_deriv2_eq_zero_of_gt hx).choose

private lemma compactCoordBound₂_spec :
    0 ≤ compactCoordBound₂ ∧ ∀ x : ℝ, |deriv (deriv compactCoord) x| ≤ compactCoordBound₂ :=
  (compactly_supported_abs_bound (compactCoord_deriv_contDiff.continuous_deriv le_rfl)
    fun _ hx ↦ compactCoord_deriv2_eq_zero_of_gt hx).choose_spec

/-- Genuine $C^2$ slow-varying function $f_1(x, y)$ at scale $L = 1$ agreeing with the
coordinate projection $(x, y) \mapsto x$ on $[-2, 2] \times \mathbb{R}$ (and in particular on
the patch $[0, 1] \times [0, 1]$). -/
def patchCoordXSlowVarying : SlowVaryingFn 1 where
  toFun p := compactCoord p.1
  scale_pos := zero_lt_one
  contDiff := compactCoord_contDiff.comp contDiff_fst
  bound₀ := compactCoordBound₀
  bound₁ := compactCoordBound₁
  bound₂ := compactCoordBound₂
  bound₀_nonneg := compactCoordBound₀_spec.1
  bound₁_nonneg := compactCoordBound₁_spec.1
  bound₂_nonneg := compactCoordBound₂_spec.1
  norm_le p := compactCoordBound₀_spec.2 p.1
  partialX_le p := by
    rw [partialX_def, div_one]
    exact compactCoordBound₁_spec.2 p.1
  partialY_le p := by
    rw [partialY_def]
    dsimp only
    rw [deriv_const, abs_zero, div_one]
    exact compactCoordBound₁_spec.1
  partialXX_le p := by
    have hfx : partialX (fun q : ℝ × ℝ ↦ compactCoord q.1) = fun q ↦ deriv compactCoord q.1 := by
      ext q; rw [partialX_def]
    rw [hfx, partialX_def, one_pow, div_one]
    exact compactCoordBound₂_spec.2 p.1
  partialXY_le p := by
    have hfy : partialY (fun q : ℝ × ℝ ↦ compactCoord q.1) = fun _ ↦ 0 := by
      ext q; rw [partialY_def]; dsimp only; rw [deriv_const]
    rw [hfy, partialX_def, deriv_const, abs_zero, one_pow, div_one]
    exact compactCoordBound₂_spec.1
  partialYY_le p := by
    have hfy : partialY (fun q : ℝ × ℝ ↦ compactCoord q.1) = fun _ ↦ 0 := by
      ext q; rw [partialY_def]; dsimp only; rw [deriv_const]
    rw [hfy, partialY_def, deriv_const, abs_zero, one_pow, div_one]
    exact compactCoordBound₂_spec.1

private lemma patchCoordXSlowVarying_apply_eq (p : ℝ × ℝ) :
    patchCoordXSlowVarying.toFun p = compactCoord p.1 := by
  rw [patchCoordXSlowVarying]

/-- On $[-2, 2] \times \mathbb{R}$, `patchCoordXSlowVarying` equals $(x, y) \mapsto x$. -/
theorem patchCoordXSlowVarying_eq_of_abs_le {p : ℝ × ℝ} (hx : |p.1| ≤ 2) :
    patchCoordXSlowVarying.toFun p = p.1 := by
  rw [patchCoordXSlowVarying_apply_eq, compactCoord_eq_self hx]

/-- Genuine $C^2$ slow-varying function $f_2(x, y)$ at scale $L = 1$ agreeing with the
coordinate projection $(x, y) \mapsto y$ on $\mathbb{R} \times [-2, 2]$ (and in particular on
the patch $[0, 1] \times [0, 1]$). -/
def patchCoordYSlowVarying : SlowVaryingFn 1 where
  toFun p := compactCoord p.2
  scale_pos := zero_lt_one
  contDiff := compactCoord_contDiff.comp contDiff_snd
  bound₀ := compactCoordBound₀
  bound₁ := compactCoordBound₁
  bound₂ := compactCoordBound₂
  bound₀_nonneg := compactCoordBound₀_spec.1
  bound₁_nonneg := compactCoordBound₁_spec.1
  bound₂_nonneg := compactCoordBound₂_spec.1
  norm_le p := compactCoordBound₀_spec.2 p.2
  partialX_le p := by
    rw [partialX_def]
    dsimp only
    rw [deriv_const, abs_zero, div_one]
    exact compactCoordBound₁_spec.1
  partialY_le p := by
    rw [partialY_def, div_one]
    exact compactCoordBound₁_spec.2 p.2
  partialXX_le p := by
    have hfx : partialX (fun q : ℝ × ℝ ↦ compactCoord q.2) = fun _ ↦ 0 := by
      ext q; rw [partialX_def]; dsimp only; rw [deriv_const]
    rw [hfx, partialX_def, deriv_const, abs_zero, one_pow, div_one]
    exact compactCoordBound₂_spec.1
  partialXY_le p := by
    have hfy : partialY (fun q : ℝ × ℝ ↦ compactCoord q.2) = fun q ↦ deriv compactCoord q.2 := by
      ext q; rw [partialY_def]
    rw [hfy, partialX_def]
    dsimp only
    rw [deriv_const, abs_zero, one_pow, div_one]
    exact compactCoordBound₂_spec.1
  partialYY_le p := by
    have hfy : partialY (fun q : ℝ × ℝ ↦ compactCoord q.2) = fun q ↦ deriv compactCoord q.2 := by
      ext q; rw [partialY_def]
    rw [hfy, partialY_def, one_pow, div_one]
    exact compactCoordBound₂_spec.2 p.2

private lemma patchCoordYSlowVarying_apply_eq (p : ℝ × ℝ) :
    patchCoordYSlowVarying.toFun p = compactCoord p.2 := by
  rw [patchCoordYSlowVarying]

/-- On $\mathbb{R} \times [-2, 2]$, `patchCoordYSlowVarying` equals $(x, y) \mapsto y$. -/
theorem patchCoordYSlowVarying_eq_of_abs_le {p : ℝ × ℝ} (hy : |p.2| ≤ 2) :
    patchCoordYSlowVarying.toFun p = p.2 := by
  rw [patchCoordYSlowVarying_apply_eq, compactCoord_eq_self hy]

private lemma jacobianForm_coord_eq_one (p : ℝ × ℝ) :
    jacobianForm (fun _ ↦ 1) Prod.fst Prod.snd 1 1 p = 1 := by
  have hx1 : partialX Prod.fst p = 1 := by
    rw [partialX_def]
    exact deriv_id p.1
  have hx2 : partialY Prod.fst p = 0 := by
    rw [partialY_def]
    exact deriv_const p.2 p.1
  have hy1 : partialX Prod.snd p = 0 := by
    rw [partialX_def]
    exact deriv_const p.1 p.2
  have hy2 : partialY Prod.snd p = 1 := by
    rw [partialY_def]
    exact deriv_id p.2
  rw [jacobianForm_def, hx1, hx2, hy1, hy2]
  norm_num

private lemma patchCoord_jacobian_eq_one {p : ℝ × ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :
    jacobianForm unitConstSlowVarying.toFun patchCoordXSlowVarying.toFun
      patchCoordYSlowVarying.toFun 1 1 p = 1 := by
  have hx_abs : |p.1| < 2 := by
    rw [abs_lt]
    exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hy_abs : |p.2| < 2 := by
    rw [abs_lt]
    exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hderiv_id : ∀ t : ℝ, |t| < 2 → deriv compactCoord t = 1 := fun t ht ↦ by
    have hmem : t ∈ Metric.ball (0 : ℝ) patchBump.rIn := by
      simpa [patchBump, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    have hfeq : compactCoord =ᶠ[𝓝 t] id := by
      refine mem_of_superset (Metric.isOpen_ball.mem_nhds hmem) fun y hy ↦ ?_
      have hy_le : |y| ≤ 2 := by
        have := Metric.mem_ball.mp hy
        rw [dist_zero_right, Real.norm_eq_abs] at this
        exact this.le
      exact compactCoord_eq_self hy_le
    rw [hfeq.deriv_eq, deriv_id]
  have hfx_fun : patchCoordXSlowVarying.toFun = fun q ↦ compactCoord q.1 :=
    funext patchCoordXSlowVarying_apply_eq
  have hfy_fun : patchCoordYSlowVarying.toFun = fun q ↦ compactCoord q.2 :=
    funext patchCoordYSlowVarying_apply_eq
  have hx1 : partialX patchCoordXSlowVarying.toFun p = 1 := by
    rw [hfx_fun, partialX_def]
    exact hderiv_id p.1 hx_abs
  have hx2 : partialY patchCoordXSlowVarying.toFun p = 0 := by
    rw [hfx_fun, partialY_def]
    dsimp only
    exact deriv_const p.2 _
  have hy1 : partialX patchCoordYSlowVarying.toFun p = 0 := by
    rw [hfy_fun, partialX_def]
    dsimp only
    exact deriv_const p.1 _
  have hy2 : partialY patchCoordYSlowVarying.toFun p = 1 := by
    rw [hfy_fun, partialY_def]
    exact hderiv_id p.2 hy_abs
  rw [jacobianForm_def, unitConstSlowVarying_apply, hx1, hx2, hy1, hy2]
  norm_num

private lemma unitSquare_volume_real :
    volume.real (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
  rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal zero_le_one, mul_one]

private lemma restrict_unitSquare_Icc_eq_Ioo :
    (volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) : Measure (ℝ × ℝ)) =
      volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
    ← MeasureTheory.Measure.prod_restrict,
    MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc]

/-- Exact evaluation of the Jacobian bulk integral over the unit patch $[0, 1] \times [0, 1]$
for $(f_0, f_1, f_2) = (1, x, y)$ (and for the genuine compactly supported slow-varying carriers
agreeing with them on the patch). -/
theorem eq_b6_patch_jacobian_integral :
    (2 * Real.pi * Complex.I) *
        ((∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          jacobianForm (fun _ ↦ 1) Prod.fst Prod.snd 1 1 p : ℝ) : ℂ) =
      2 * Real.pi * Complex.I := by
  have hint : (∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      jacobianForm (fun _ ↦ 1) Prod.fst Prod.snd 1 1 p) = 1 := by
    have hcongr : (∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        jacobianForm (fun _ ↦ 1) Prod.fst Prod.snd 1 1 p) =
        ∫ _ in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, (1 : ℝ) :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
        fun p _ ↦ jacobianForm_coord_eq_one p
    rw [hcongr, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, unitSquare_volume_real]
  rw [hint, Complex.ofReal_one, mul_one]

/-- **Erratum counterexample for Appendix B, Eq. (B.6), third line (line 910)**:
In `arXiv:2211.04510v1`, Eq. (B.6) prints
$2\pi i \, \mathrm{Tr}_{\mathrm{patch}}(P f_0 P [P f_1 P, P f_2 P]) =
2\pi i \int_{\mathrm{patch}} f_0\, df_1 \wedge df_2$,
omitting the topological factor $\nu(P) / (2\pi i)$ on the right-hand side. On the trivial
gapped projector $P = 0$ (`trivialProjector σ`) and genuine $C^2$ slow-varying functions
$(f_0, f_1, f_2)$ agreeing with $(1, x, y)$ on the patch $[0, 1] \times [0, 1]$, the left-hand
side patch trace vanishes for every finite site patch while the right-hand side evaluates to
$2\pi i \ne 0$. -/
theorem eq_b6_missing_prefactor_counterexample (σ : Type*) [Fintype σ]
    (patch : Finset (LatticeSite σ)) :
    let P := trivialProjector σ
    let f₀ := unitConstSlowVarying
    let f₁ := patchCoordXSlowVarying
    let f₂ := patchCoordYSlowVarying
    let lhs := (2 * Real.pi * Complex.I) * patchTrace patch
      (P.op * diagMulOp f₀.toFun * P.op *
        ((P.op * diagMulOp f₁.toFun * P.op) * (P.op * diagMulOp f₂.toFun * P.op) -
          (P.op * diagMulOp f₂.toFun * P.op) * (P.op * diagMulOp f₁.toFun * P.op)))
    let rhsSlow := (2 * Real.pi * Complex.I) *
      ((∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        jacobianForm f₀.toFun f₁.toFun f₂.toFun 1 1 p : ℝ) : ℂ)
    let rhsCoord := (2 * Real.pi * Complex.I) *
      ((∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        jacobianForm (fun _ ↦ 1) Prod.fst Prod.snd 1 1 p : ℝ) : ℂ)
    lhs = 0 ∧ rhsSlow = 2 * Real.pi * Complex.I ∧ rhsCoord = 2 * Real.pi * Complex.I ∧
      lhs ≠ rhsSlow ∧ lhs ≠ rhsCoord := by
  intro P f₀ f₁ f₂ lhs rhsSlow rhsCoord
  have hlhs : lhs = 0 := by
    simp [lhs, P, trivialProjector]
  have hrhs_coord : rhsCoord = 2 * Real.pi * Complex.I := eq_b6_patch_jacobian_integral
  have hint_slow : (∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      jacobianForm f₀.toFun f₁.toFun f₂.toFun 1 1 p) = 1 := by
    rw [restrict_unitSquare_Icc_eq_Ioo]
    have hcongr : (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        jacobianForm f₀.toFun f₁.toFun f₂.toFun 1 1 p) =
        ∫ _ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, (1 : ℝ) :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        fun p hp ↦ patchCoord_jacobian_eq_one hp
    rw [hcongr, ← restrict_unitSquare_Icc_eq_Ioo, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, unitSquare_volume_real]
  have hrhs_slow : rhsSlow = 2 * Real.pi * Complex.I := by
    dsimp only [rhsSlow]
    rw [hint_slow, Complex.ofReal_one, mul_one]
  have hne : (0 : ℂ) ≠ 2 * Real.pi * Complex.I := by
    intro h
    have h' : (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 0 := h.symm
    rcases mul_eq_zero.mp h' with h2pi | hI
    · rcases mul_eq_zero.mp h2pi with h2 | hpi
      · norm_num at h2
      · exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hpi)
    · exact Complex.I_ne_zero hI
  refine ⟨hlhs, hrhs_slow, hrhs_coord, ?_, ?_⟩
  · rw [hlhs, hrhs_slow]; exact hne
  · rw [hlhs, hrhs_coord]; exact hne

end Papers.arxiv_2211_04510
