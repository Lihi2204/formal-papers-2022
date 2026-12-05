module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Linero Bas, Daniel Nieves Roldán,
   "On the relationship between Lozi maps and max-type difference equations", arXiv:2209.03582
   (v1), https://arxiv.org/abs/2209.03582, DOI: https://doi.org/10.1080/10236198.2022.2120393.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03582.Defs
public import Papers.arxiv_2209_03582.HalfGeometry
public import Papers.arxiv_2209_03582.Transformation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Dynamics for the Boundary Lozi Map ($a = 1/2$) and Its Max-Type Equation

Formalization of Corollary 3 and the second half of Subsection 4.1 (Proposition 6, Lemmas A–F,
Proposition 7, Theorem 2, and Corollary 4, together with source discrepancy counterexamples and
repaired statements) of Antonio Linero Bas and Daniel Nieves Roldán, *On the relationship between
Lozi maps and max-type difference equations* (`arXiv:2209.03582v1`).

## Main declarations

- `emax_isFixedPt_iff`, `emax_isPeriodicPt_two_iff`, `emax_minimalPeriod_two_iff`: fixed points
  and 2-periodic orbits of $x_{n+1} = (x_n x_{n-1})^{1/2} \max\{x_n^{-1}, A\}$ ($0 < A < 1$).
- `loziHalfMap_mapsTo_gridRegion_one`, `loziHalfMap_iterate_eigenRay1`,
  `eigenRay1_not_mem_gridSquare_zero`, `eigenRay1_asymptoticallyTwoPeriodic`,
  `eigenRay2_asymptoticallyTwoPeriodic`, `counterexample_prop_inicio`,
  `loziHalfMap_iter10_lower_gridRegion_one`, `loziHalfMap_of_forall_upperHalfPlane`,
  `prop_inicio_repaired`, `prop_inicio_asymptoticallyTwoPeriodic`: dynamics on $R_1$, eigenray
  counterexample, and repaired Proposition 6.
- `loziHalfMap_image_gridSquare_upper`, `loziHalfMap_image_gridSquare_lower`, `lemmaA_a`,
  `lemmaA_b`, `lemmaAB`, `lemmaB_repaired`, `counterexample_lemmaB`, `lemmaC`, `lemmaD`,
  `lemmaE_repaired`, `counterexample_lemmaE`, `cornerTri`, `lemmaF_subset`, `lemmaF_a`–`lemmaF_d`,
  `lemmaF_d_subset`: grid-square evolution on boundary shells $m \ge 2$.
- `prop_shell_descent`, `loziHalfMap_eventually_mem_gridRegion_one`,
  `loziHalfMap_all_asymptoticallyTwoPeriodic`, `theorem_loziHalf_dynamics`,
  `corollary_emax_dynamics`: shell descent and global dynamics for `loziHalfMap` and `EMax`.
-/

namespace Papers.arxiv_2209_03582

open Filter Function Set Topology

public section

/-! ### Corollary 3: Equilibria and 2-periodic orbits of the max-type equation -/

private lemma logb_add_one_eq_one_iff {A u : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (hu : 0 < u) :
    Real.logb A u + 1 = 1 ↔ u = 1 := by
  have hlogA : Real.log A ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hA0 hA1.ne
  rw [add_eq_right, Real.logb, div_eq_zero_iff]
  simp only [hlogA, or_false, Real.log_eq_zero, hu.ne', false_or]
  exact ⟨fun h ↦ h.resolve_right (by linarith), Or.inl⟩

private lemma logb_add_one_bounds_iff {A u : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (hu : 0 < u) :
    (0 ≤ Real.logb A u + 1 ∧ Real.logb A u + 1 ≤ 2) ↔ A ≤ u ∧ u ≤ A⁻¹ := by
  have hlogA : Real.log A < 0 := Real.log_neg hA0 hA1
  have h1 : 0 ≤ Real.logb A u + 1 ↔ u ≤ A⁻¹ := by
    have hsub : 0 ≤ Real.logb A u + 1 ↔ -1 ≤ Real.log u / Real.log A := by
      rw [Real.logb]; constructor <;> intro h <;> linarith
    rw [hsub, le_div_iff_of_neg hlogA, neg_one_mul, ← Real.log_inv]
    exact Real.log_le_log_iff hu (inv_pos.mpr hA0)
  have h2 : Real.logb A u + 1 ≤ 2 ↔ A ≤ u := by
    have hsub : Real.logb A u + 1 ≤ 2 ↔ Real.log u / Real.log A ≤ 1 := by
      rw [Real.logb]; constructor <;> intro h <;> linarith
    rw [hsub, div_le_iff_of_neg hlogA, one_mul]
    exact Real.log_le_log_iff hA0 hu
  rw [h1, h2, and_comm]

private lemma logb_add_one_sum_two_iff {A u v : ℝ} (hA0 : 0 < A) (hA1 : A < 1)
    (hu : 0 < u) (hv : 0 < v) :
    (Real.logb A u + 1) + (Real.logb A v + 1) = 2 ↔ u * v = 1 := by
  have hlogA : Real.log A ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hA0 hA1.ne
  have h1 : (Real.logb A u + 1) + (Real.logb A v + 1) = 2 ↔
      Real.log (u * v) / Real.log A = 0 := by
    have hsum : Real.logb A u + Real.logb A v = Real.log (u * v) / Real.log A := by
      rw [Real.logb, Real.logb, ← add_div, ← Real.log_mul hu.ne' hv.ne']
    constructor <;> intro h <;> linarith
  rw [h1, div_eq_zero_iff]
  simp only [hlogA, or_false, Real.log_eq_zero, (mul_pos hu hv).ne', false_or]
  exact ⟨fun h ↦ h.resolve_right (by linarith [mul_pos hu hv]), Or.inl⟩

/-- The unique fixed point of the max-type equation associated to `a = 1/2` is `(1, 1)`. -/
theorem emax_isFixedPt_iff {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1)
    {p : Ioi (0 : ℝ) × Ioi (0 : ℝ)} :
    IsFixedPt (maxTypeMap (-1) (-(1 / 2)) (-(1 / 2)) A 1 hA0 zero_lt_one) p ↔
      p.1.1 = 1 ∧ p.2.1 = 1 := by
  rw [(loziHalf_isTopologicalConjugacy_emax hA0 hA1).isFixedPt_iff, loziHalfMap_isFixedPt_iff]
  rcases p with ⟨u, v⟩
  simp only [logAffineHomeomorph_apply, Real.rpow_one, Prod.mk.injEq]
  rw [logb_add_one_eq_one_iff hA0 hA1 u.2, logb_add_one_eq_one_iff hA0 hA1 v.2]

/-- A positive pair `(x, y)` has period dividing `2` under the max-type equation for `a = 1/2`
if and only if `x, y ∈ [A, A⁻¹]` and `x * y = 1`. -/
theorem emax_isPeriodicPt_two_iff {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1)
    {p : Ioi (0 : ℝ) × Ioi (0 : ℝ)} :
    IsPeriodicPt (maxTypeMap (-1) (-(1 / 2)) (-(1 / 2)) A 1 hA0 zero_lt_one) 2 p ↔
      A ≤ p.1.1 ∧ p.1.1 ≤ A⁻¹ ∧ A ≤ p.2.1 ∧ p.2.1 ≤ A⁻¹ ∧ p.1.1 * p.2.1 = 1 := by
  rw [(loziHalf_isTopologicalConjugacy_emax hA0 hA1).isPeriodicPt_iff,
    loziHalfMap_isPeriodicPt_two_iff]
  rcases p with ⟨u, v⟩
  simp only [logAffineHomeomorph_fst, logAffineHomeomorph_snd, Real.rpow_one]
  have hu := logb_add_one_bounds_iff hA0 hA1 u.2
  have hv := logb_add_one_bounds_iff hA0 hA1 v.2
  have hsum := logb_add_one_sum_two_iff hA0 hA1 u.2 v.2
  tauto

/-- A positive pair `(x, y)` has minimal period `2` under the max-type equation for `a = 1/2` if
and only if `x, y ∈ [A, A⁻¹]`, `x * y = 1`, and `x ≠ y`. -/
theorem emax_minimalPeriod_two_iff {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1)
    {p : Ioi (0 : ℝ) × Ioi (0 : ℝ)} :
    minimalPeriod (maxTypeMap (-1) (-(1 / 2)) (-(1 / 2)) A 1 hA0 zero_lt_one) p = 2 ↔
      A ≤ p.1.1 ∧ p.1.1 ≤ A⁻¹ ∧ A ≤ p.2.1 ∧ p.2.1 ≤ A⁻¹ ∧ p.1.1 * p.2.1 = 1 ∧
        p.1.1 ≠ p.2.1 := by
  rw [← (loziHalf_isTopologicalConjugacy_emax hA0 hA1).minimalPeriod_eq,
    loziHalfMap_minimalPeriod_two_iff]
  rcases p with ⟨u, v⟩
  have hlogA : Real.log A ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hA0 hA1.ne
  have hne : Real.logb A u.1 + 1 ≠ Real.logb A v.1 + 1 ↔ u.1 ≠ v.1 := by
    rw [ne_eq, add_right_cancel_iff, Real.logb, Real.logb, div_left_inj₀ hlogA,
      Real.log_injOn_pos.eq_iff u.2 v.2]
  simp only [logAffineHomeomorph_fst, logAffineHomeomorph_snd, Real.rpow_one]
  have hu := logb_add_one_bounds_iff hA0 hA1 u.2
  have hv := logb_add_one_bounds_iff hA0 hA1 v.2
  have hsum := logb_add_one_sum_two_iff hA0 hA1 u.2 v.2
  tauto

/-! ### Dynamics on `R₁`, eigenray counterexample, and repaired Proposition 6 -/

/-- The region $R_1 = [-2, 4]^2$ is forward-invariant under `loziHalfMap`. -/
theorem loziHalfMap_mapsTo_gridRegion_one : MapsTo loziHalfMap (gridRegion 1) (gridRegion 1) := by
  rintro ⟨x, y⟩ hp
  simp only [mem_gridRegion_iff, Nat.cast_one, mul_one] at hp ⊢
  rw [loziHalfMap_apply]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; exact ⟨hp.2.2.1, hp.2.2.2, by linarith, by linarith⟩
  · rw [abs_of_nonpos hy]; exact ⟨hp.2.2.1, hp.2.2.2, by linarith, by linarith⟩

/-- Explicit even and odd iterates along the non-entering eigenray
$E_1 = \{(2 + 2t, t) : t > 0\}$. -/
theorem loziHalfMap_iterate_eigenRay1 {t : ℝ} (ht : 0 < t) (k : ℕ) :
    loziHalfMap^[2 * k] (2 + 2 * t, t) = (2 + 2 * t / 4 ^ k, t / 4 ^ k) ∧
      loziHalfMap^[2 * k + 1] (2 + 2 * t, t) = (t / 4 ^ k, 2 + t / (2 * 4 ^ k)) := by
  induction k with
  | zero =>
    constructor
    · simp
    · simp only [mul_zero, zero_add, iterate_one, pow_zero, div_one, mul_one,
        loziHalfMap_apply, abs_of_pos ht]
      exact Prod.ext rfl (by ring)
  | succ k ih =>
    have h4 : (0 : ℝ) < 4 ^ k := by positivity
    have heven : loziHalfMap^[2 * (k + 1)] (2 + 2 * t, t) =
        (2 + 2 * t / 4 ^ (k + 1), t / 4 ^ (k + 1)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, iterate_succ_apply', ih.2,
        loziHalfMap_apply, abs_of_pos (by positivity : (0 : ℝ) < 2 + t / (2 * 4 ^ k))]
      refine Prod.ext ?_ ?_ <;> (rw [pow_succ]; field_simp [h4.ne']; ring)
    refine ⟨heven, ?_⟩
    rw [iterate_succ_apply', heven, loziHalfMap_apply,
      abs_of_pos (by positivity : (0 : ℝ) < t / 4 ^ (k + 1))]
    refine Prod.ext rfl ?_
    field_simp [(by positivity : (0 : ℝ) < 4 ^ (k + 1)).ne']; ring

/-- No forward iterate of a point on $E_1$ ever enters $C_{0,0}$. -/
theorem eigenRay1_not_mem_gridSquare_zero {t : ℝ} (ht : 0 < t) (n : ℕ) :
    loziHalfMap^[n] (2 + 2 * t, t) ∉ gridSquare 0 0 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, (loziHalfMap_iterate_eigenRay1 ht k).1]
    simp only [mem_gridSquare_iff, Int.cast_zero, mul_zero, zero_add, not_and]
    intro _ hle; linarith [show (0 : ℝ) < 2 * t / 4 ^ k by positivity]
  · rw [(loziHalfMap_iterate_eigenRay1 ht k).2]
    simp only [mem_gridSquare_iff, Int.cast_zero, mul_zero, zero_add, not_and]
    intro _ _ _ hle; linarith [show (0 : ℝ) < t / (2 * 4 ^ k) by positivity]

/-- Every point on the eigenray $E_1$ is asymptotically 2-periodic to `(2, 0)`. -/
theorem eigenRay1_asymptoticallyTwoPeriodic {t : ℝ} (ht : 0 < t) :
    IsAsymptoticallyTwoPeriodic loziHalfMap (2 + 2 * t, t) (2, 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / 4) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdiv : ∀ c : ℝ, Tendsto (fun k : ℕ ↦ c / (4 : ℝ) ^ k) atTop (𝓝 0) := fun c ↦ by
    have hEq : (fun k : ℕ ↦ c / (4 : ℝ) ^ k) = fun k ↦ c * ((1 : ℝ) / 4) ^ k :=
      funext fun k ↦ by rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hEq]; simpa using hpow.const_mul c
  rw [isAsymptoticallyTwoPeriodic_iff]
  refine ⟨loziHalfMap_isPeriodicPt_two_iff.mpr (by norm_num), ?_, ?_⟩
  · have hEq : (fun k ↦ loziHalfMap^[2 * k] (2 + 2 * t, t)) =
        fun k ↦ (2 + (2 * t) / (4 : ℝ) ^ k, t / (4 : ℝ) ^ k) :=
      funext fun k ↦ (loziHalfMap_iterate_eigenRay1 ht k).1
    rw [hEq]
    exact Tendsto.prodMk_nhds
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).add (hdiv (2 * t))) (hdiv t)
  · rw [show loziHalfMap (2, 0) = (0, 2) by rw [loziHalfMap_apply]; norm_num]
    have hEq : (fun k ↦ loziHalfMap^[2 * k + 1] (2 + 2 * t, t)) =
        fun k ↦ (t / (4 : ℝ) ^ k, 2 + (t / 2) / (4 : ℝ) ^ k) :=
      funext fun k ↦ by rw [(loziHalfMap_iterate_eigenRay1 ht k).2]; exact Prod.ext rfl (by ring)
    rw [hEq]
    exact Tendsto.prodMk_nhds (hdiv t)
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).add (hdiv (t / 2)))

/-- Every point on the eigenray $E_2$ is asymptotically 2-periodic to `(0, 2)`. -/
theorem eigenRay2_asymptoticallyTwoPeriodic {t : ℝ} (ht : 0 < t) :
    IsAsymptoticallyTwoPeriodic loziHalfMap (t, 2 + t / 2) (0, 2) := by
  have hstep : loziHalfMap (t, 2 + t / 2) = (2 + 2 * (t / 4), t / 4) := by
    rw [loziHalfMap_apply, abs_of_pos (by linarith : (0 : ℝ) < 2 + t / 2)]
    exact Prod.ext (by ring) (by ring)
  have h1 := eigenRay1_asymptoticallyTwoPeriodic (t := t / 4) (by linarith)
  rw [← hstep] at h1
  have h20 : loziHalfMap (2, 0) = (0, 2) := by rw [loziHalfMap_apply]; norm_num
  simpa [h20] using isAsymptoticallyTwoPeriodic_of_step h1

/-- Explicit counterexample in $R_1$ (and in the boundary shell of level $1$) whose orbit under
`loziHalfMap` never enters $C_{0,0}$: `(3, 1 / 2) ∈ E₁`. -/
theorem counterexample_prop_inicio :
    ((3 : ℝ), (1 : ℝ) / 2) ∈ gridRegion 1 ∧ ((3 : ℝ), (1 : ℝ) / 2) ∈ gridShell 1 ∧
      ∀ n : ℕ, loziHalfMap^[n] (3, (1 : ℝ) / 2) ∉ gridSquare 0 0 := by
  refine ⟨by rw [mem_gridRegion_iff]; norm_num, ?_, ?_⟩
  · rw [mem_gridShell_iff]
    exact ⟨0, by omega, by omega, Or.inr (Or.inl (by rw [mem_gridSquare_iff]; norm_num))⟩
  · intro n
    rw [show ((3 : ℝ), (1 : ℝ) / 2) = (2 + 2 * ((1 : ℝ) / 2), (1 : ℝ) / 2) by norm_num]
    exact eigenRay1_not_mem_gridSquare_zero (by norm_num) n

private lemma mem_gridSquare_zero_of_iter_le {p : ℝ × ℝ} {k n : ℕ} (hkn : k ≤ n)
    (hk : loziHalfMap^[k] p ∈ gridSquare 0 0) : loziHalfMap^[n] p ∈ gridSquare 0 0 := by
  rw [show n = (n - k) + k by omega, iterate_add_apply]
  exact loziHalfMap_mapsTo_gridSquare_zero.iterate (n - k) hk

private lemma lozi_step_u {x y : ℝ} (hy : 0 ≤ y) :
    loziHalfMap (x, y) = (y, 1 - 1 / 2 * y + 1 / 2 * x) := by
  rw [loziHalfMap_apply, abs_of_nonneg hy]

private lemma lozi_step_l {x y : ℝ} (hy : y ≤ 0) :
    loziHalfMap (x, y) = (y, 1 + 1 / 2 * y + 1 / 2 * x) := by
  rw [loziHalfMap_apply, abs_of_nonpos hy]; exact Prod.ext rfl (by ring)

private lemma iter_step_u {p : ℝ × ℝ} {k : ℕ} {x y : ℝ} (hk : loziHalfMap^[k] p = (x, y))
    (hy : 0 ≤ y) : ∃ z, z = 1 - 1 / 2 * y + 1 / 2 * x ∧ loziHalfMap^[k + 1] p = (y, z) :=
  ⟨_, rfl, by rw [iterate_succ_apply', hk, lozi_step_u hy]⟩

private lemma iter_step_l {p : ℝ × ℝ} {k : ℕ} {x y : ℝ} (hk : loziHalfMap^[k] p = (x, y))
    (hy : y ≤ 0) : ∃ z, z = 1 + 1 / 2 * y + 1 / 2 * x ∧ loziHalfMap^[k + 1] p = (y, z) :=
  ⟨_, rfl, by rw [iterate_succ_apply', hk, lozi_step_l hy]⟩

private lemma finish_u {p : ℝ × ℝ} {k : ℕ} {x y : ℝ} (hk : loziHalfMap^[k] p = (x, y))
    (hle : k + 1 ≤ 10) (h1 : 0 ≤ y) (h2 : y ≤ 2)
    (h3 : 0 ≤ 1 - 1 / 2 * y + 1 / 2 * x) (h4 : 1 - 1 / 2 * y + 1 / 2 * x ≤ 2) :
    loziHalfMap^[10] p ∈ gridSquare 0 0 := by
  refine mem_gridSquare_zero_of_iter_le hle ?_
  rw [iterate_succ_apply', hk, lozi_step_u h1, mem_gridSquare_iff]
  simp only [Int.cast_zero, mul_zero, zero_add]
  exact ⟨h1, h2, h3, h4⟩

/-- Every point of the lower half `[-2, 4] × [-2, 0]` of $R_1$ enters $C_{0,0}$ within 10 steps. -/
theorem loziHalfMap_iter10_lower_gridRegion_one {p : ℝ × ℝ} (hp : p ∈ gridRegion 1)
    (hy : p.2 ≤ 0) : loziHalfMap^[10] p ∈ gridSquare 0 0 := by
  rcases p with ⟨x, y⟩
  simp only [mem_gridRegion_iff, Nat.cast_one, mul_one] at hp
  rcases hp with ⟨hx1, hx2, hy1, _⟩
  change y ≤ 0 at hy
  rcases iter_step_l (k := 0) rfl hy with ⟨y1, hy1e, hp1⟩
  rcases le_total 0 y1 with hy1p | hy1n
  · rcases iter_step_u hp1 hy1p with ⟨y2, hy2e, hp2⟩
    rcases le_total 0 y2 with hy2p | hy2n
    · exact finish_u hp2 (by omega) hy2p (by linarith) (by linarith) (by linarith)
    · rcases iter_step_l hp2 hy2n with ⟨y3, hy3e, hp3⟩
      rcases iter_step_u hp3 (by linarith : 0 ≤ y3) with ⟨y4, hy4e, hp4⟩
      rcases le_total 0 y4 with hy4p | hy4n
      · exact finish_u hp4 (by omega) hy4p (by linarith) (by linarith) (by linarith)
      · rcases iter_step_l hp4 hy4n with ⟨y5, hy5e, hp5⟩
        rcases iter_step_u hp5 (by linarith : 0 ≤ y5) with ⟨y6, hy6e, hp6⟩
        rcases le_total 0 y6 with hy6p | hy6n
        · exact finish_u hp6 (by omega) hy6p (by linarith) (by linarith) (by linarith)
        · rcases iter_step_l hp6 hy6n with ⟨y7, hy7e, hp7⟩
          rcases iter_step_u hp7 (by linarith : 0 ≤ y7) with ⟨y8, hy8e, hp8⟩
          rcases le_total 0 y8 with hy8p | hy8n
          · exact finish_u hp8 (by omega) hy8p (by linarith) (by linarith) (by linarith)
          · rcases iter_step_l hp8 hy8n with ⟨y9, hy9e, hp9⟩
            exact finish_u hp9 (by omega) (by linarith) (by linarith) (by linarith) (by linarith)
  · rcases iter_step_l hp1 hy1n with ⟨y2, hy2e, hp2⟩
    rcases le_total 0 y2 with hy2p | hy2n
    · exact finish_u hp2 (by omega) hy2p (by linarith) (by linarith) (by linarith)
    · rcases iter_step_l hp2 hy2n with ⟨y3, hy3e, hp3⟩
      exact finish_u hp3 (by omega) (by linarith) (by linarith) (by linarith) (by linarith)

/-- Any orbit staying forever in the closed upper half-plane either enters $C_{0,0}$ or starts on
one of the two eigenrays $E_1 \cup E_2$. -/
theorem loziHalfMap_of_forall_upperHalfPlane {p : ℝ × ℝ}
    (hup : ∀ n : ℕ, loziHalfMap^[n] p ∈ upperHalfPlane) :
    (∃ N : ℕ, loziHalfMap^[N] p ∈ gridSquare 0 0) ∨ p ∈ eigenRay1 ∪ eigenRay2 := by
  rcases p with ⟨x, y⟩
  have hiter : ∀ n : ℕ, loziHalfMap^[n] (x, y) = loziHalfUpperAffine^[n] (x, y) := fun n ↦
    loziHalfMap_iterate_eq_upperAffine fun k _ ↦ hup k
  let c : ℝ := x - 2 * y + 1
  let s : ℝ := x + y - 2
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |2 * (1 / 2 : ℝ) ^ n * s / 3| < ε := by
    intro ε hε
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have htend : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n * s / 3) atTop (𝓝 0) := by
      simpa using ((h0.const_mul 2).mul_const s).div_const 3
    rcases (Metric.tendsto_atTop.mp htend) ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ by have h := hN n hn; rwa [Real.dist_eq, sub_zero] at h⟩
  rcases lt_trichotomy c 3 with hlt3 | heq3 | hgt3
  · rcases lt_trichotomy c (-3) with hltm3 | heqm3 | hgtm3
    · exfalso
      rcases hsmall ((-c - 3) / 3) (by linarith) with ⟨N, hN⟩
      have h1 := hup (2 * N + 1)
      rw [hiter (2 * N + 1), loziHalfUpperAffine_iterate, mem_upperHalfPlane_iff] at h1
      have hpow : (-1 : ℝ) ^ (2 * N + 1) = -1 := by simp [pow_succ, pow_mul]
      dsimp only at h1; rw [hpow] at h1
      have hbd := abs_lt.mp (hN (2 * N + 1) (by omega))
      dsimp only [c, s] at hbd hltm3; linarith
    · have hy_eq : y = 2 + x / 2 := by dsimp only [c] at heqm3; linarith
      have h0 : 0 ≤ y := by simpa [mem_upperHalfPlane_iff] using hup 0
      have h1 := hup 1
      rw [iterate_one, lozi_step_u h0, mem_upperHalfPlane_iff] at h1
      have hx0 : 0 ≤ x := by dsimp only at h1; linarith
      rcases hx0.eq_or_lt with rfl | hxpos
      · left; exact ⟨0, by rw [iterate_zero_apply, mem_gridSquare_iff]; norm_num [hy_eq]⟩
      · right; exact Or.inr (by rw [mem_eigenRay2_iff]; exact ⟨hxpos, hy_eq⟩)
    · left
      have hcab : |c| < 3 := abs_lt.mpr ⟨hgtm3, hlt3⟩
      rcases hsmall ((3 - |c|) / 3) (by linarith) with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      rw [hiter N, loziHalfUpperAffine_iterate, mem_gridSquare_iff]
      simp only [Int.cast_zero, mul_zero, zero_add]
      have hbd := abs_lt.mp (hN N le_rfl)
      have hcb : -|c| ≤ c ∧ c ≤ |c| := ⟨neg_abs_le c, le_abs_self c⟩
      rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hp : (-1 : ℝ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
        simp only [hp]; dsimp only [c, s] at hbd hcb ⊢
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · have hp : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        simp only [hp]; dsimp only [c, s] at hbd hcb ⊢
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hx_eq : x = 2 + 2 * y := by dsimp only [c] at heq3; linarith
    have hy0 : 0 ≤ y := by simpa [mem_upperHalfPlane_iff] using hup 0
    rcases hy0.eq_or_lt with rfl | hypos
    · left; exact ⟨0, by rw [iterate_zero_apply, mem_gridSquare_iff]; norm_num [hx_eq]⟩
    · right; exact Or.inl (by rw [mem_eigenRay1_iff]; exact ⟨hypos, hx_eq⟩)
  · exfalso
    rcases hsmall ((c - 3) / 3) (by linarith) with ⟨N, hN⟩
    have h1 := hup (2 * N)
    rw [hiter (2 * N), loziHalfUpperAffine_iterate, mem_upperHalfPlane_iff] at h1
    have hpow : (-1 : ℝ) ^ (2 * N) = 1 := by simp [pow_mul]
    dsimp only at h1; rw [hpow] at h1
    have hbd := abs_lt.mp (hN (2 * N) (by omega))
    dsimp only [c, s] at hbd hgt3; linarith

/-- Repaired dynamics on $R_1$: every point in $R_1$ either eventually enters $C_{0,0}$ or lies on
one of the two non-entering eigenrays $E_1 \cup E_2$. -/
theorem prop_inicio_repaired {p : ℝ × ℝ} (hp : p ∈ gridRegion 1) :
    (∃ N : ℕ, loziHalfMap^[N] p ∈ gridSquare 0 0) ∨ p ∈ eigenRay1 ∪ eigenRay2 := by
  by_cases hup : ∀ n : ℕ, loziHalfMap^[n] p ∈ upperHalfPlane
  · exact loziHalfMap_of_forall_upperHalfPlane hup
  · push Not at hup
    rcases hup with ⟨n, hn⟩
    rw [mem_upperHalfPlane_iff, not_le] at hn
    exact Or.inl ⟨10 + n, by
      rw [iterate_add_apply]
      exact loziHalfMap_iter10_lower_gridRegion_one
        (loziHalfMap_mapsTo_gridRegion_one.iterate n hp) hn.le⟩

/-- Every point of $R_1$ is asymptotically 2-periodic to a 2-periodic point in $C_{0,0}$. -/
theorem prop_inicio_asymptoticallyTwoPeriodic {p : ℝ × ℝ} (hp : p ∈ gridRegion 1) :
    ∃ q ∈ gridSquare 0 0, q.1 + q.2 = 2 ∧ IsAsymptoticallyTwoPeriodic loziHalfMap p q := by
  rcases prop_inicio_repaired hp with ⟨N, hN⟩ | (hE1 | hE2)
  · rw [← lowerTri_union_upperTri] at hN
    rcases prop_triangles_asymptoticallyTwoPeriodic_exists hN with ⟨q, hq0, hqsum, hqper, hasymp⟩
    rcases isAsymptoticallyTwoPeriodic_of_iterate hasymp with h | h
    · exact ⟨q, hq0, hqsum, h⟩
    · refine ⟨loziHalfMap q, loziHalfMap_mapsTo_gridSquare_zero hq0, ?_, h⟩
      rw [loziHalfMap_eq_swap_of_isPeriodicPt_two hqper]; linarith
  · rcases p with ⟨x, y⟩; simp only [mem_eigenRay1_iff] at hE1; rcases hE1 with ⟨hy, rfl⟩
    exact ⟨(2, 0), by simp [mem_gridSquare_iff], by norm_num,
      eigenRay1_asymptoticallyTwoPeriodic hy⟩
  · rcases p with ⟨x, y⟩; simp only [mem_eigenRay2_iff] at hE2; rcases hE2 with ⟨hx, rfl⟩
    exact ⟨(0, 2), by simp [mem_gridSquare_iff], by norm_num,
      eigenRay2_asymptoticallyTwoPeriodic hx⟩

/-! ### Grid-square evolution on boundary shells (`LemmaA`–`LemmaF`) -/

private lemma int_div_two_cast {k : ℤ} (h : 2 * (k / 2) = k) :
    ((k / 2 : ℤ) : ℝ) = (k : ℝ) / 2 := by
  have hcast : (2 : ℝ) * ((k / 2 : ℤ) : ℝ) = (k : ℝ) := by exact_mod_cast h
  linarith

/-- Universal 1-step containment for a grid square $C_{a, b}$ in the upper half-plane
($b \ge 0$). -/
theorem loziHalfMap_image_gridSquare_upper {a b : ℤ} (hb : 0 ≤ b) :
    (Even (a - b) → loziHalfMap '' gridSquare a b ⊆ gridSquare b ((a - b) / 2)) ∧
    (¬ Even (a - b) → loziHalfMap '' gridSquare a b ⊆
      gridSquare b ((a - b - 1) / 2) ∪ gridSquare b ((a - b + 1) / 2)) := by
  have hb' : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  constructor
  · rintro ⟨r, hr⟩ _ ⟨⟨x, y⟩, hp, rfl⟩
    simp only [mem_gridSquare_iff] at hp ⊢
    rw [lozi_step_u (by linarith : 0 ≤ y), int_div_two_cast (by omega)]
    push_cast; exact ⟨hp.2.2.1, hp.2.2.2, by linarith, by linarith⟩
  · rintro hodd _ ⟨⟨x, y⟩, hp, rfl⟩
    rcases Int.not_even_iff_odd.mp hodd with ⟨r, hr⟩
    simp only [mem_gridSquare_iff] at hp
    rw [lozi_step_u (by linarith : 0 ≤ y)]
    have hd1 : (((a - b - 1) / 2 : ℤ) : ℝ) = ((a : ℝ) - (b : ℝ) - 1) / 2 := by
      rw [int_div_two_cast (by omega)]; push_cast; ring
    have hd2 : (((a - b + 1) / 2 : ℤ) : ℝ) = ((a : ℝ) - (b : ℝ) + 1) / 2 := by
      rw [int_div_two_cast (by omega)]; push_cast; ring
    rcases le_total (1 - 1 / 2 * y + 1 / 2 * x) ((a : ℝ) - (b : ℝ) + 1) with hv | hv
    · left; rw [mem_gridSquare_iff]; exact ⟨hp.2.2.1, hp.2.2.2, by linarith, by linarith⟩
    · right; rw [mem_gridSquare_iff]; exact ⟨hp.2.2.1, hp.2.2.2, by linarith, by linarith⟩

/-- Universal 1-step containment for a grid square $C_{a, b}$ in the lower half-plane
($b \le -1$). -/
theorem loziHalfMap_image_gridSquare_lower {a b : ℤ} (hb : b ≤ -1) :
    (Odd (a + b) → loziHalfMap '' gridSquare a b ⊆ gridSquare b ((a + b + 1) / 2)) ∧
    (¬ Odd (a + b) → loziHalfMap '' gridSquare a b ⊆
      gridSquare b ((a + b) / 2) ∪ gridSquare b ((a + b + 2) / 2)) := by
  have hb' : (b : ℝ) ≤ -1 := by exact_mod_cast hb
  constructor
  · rintro ⟨r, hr⟩ _ ⟨⟨x, y⟩, hp, rfl⟩
    simp only [mem_gridSquare_iff] at hp ⊢
    rw [lozi_step_l (by linarith : y ≤ 0), int_div_two_cast (by omega)]
    push_cast; exact ⟨hp.2.2.1, hp.2.2.2, by linarith, by linarith⟩
  · rintro heven _ ⟨⟨x, y⟩, hp, rfl⟩
    rcases Int.not_odd_iff_even.mp heven with ⟨r, hr⟩
    simp only [mem_gridSquare_iff] at hp
    rw [lozi_step_l (by linarith : y ≤ 0)]
    have hd1 : (((a + b) / 2 : ℤ) : ℝ) = ((a : ℝ) + (b : ℝ)) / 2 := by
      rw [int_div_two_cast (by omega)]; push_cast; ring
    have hd2 : (((a + b + 2) / 2 : ℤ) : ℝ) = ((a : ℝ) + (b : ℝ) + 2) / 2 := by
      rw [int_div_two_cast (by omega)]; push_cast; ring
    rcases le_total (1 + 1 / 2 * y + 1 / 2 * x) ((a : ℝ) + (b : ℝ) + 2) with hv | hv
    · left; rw [mem_gridSquare_iff]; exact ⟨hp.2.2.1, hp.2.2.2, by linarith, by linarith⟩
    · right; rw [mem_gridSquare_iff]; exact ⟨hp.2.2.1, hp.2.2.2, by linarith, by linarith⟩

/-- One-step image of $C_{m - j, m}$ for $m \ge 0$. -/
theorem lemmaA_a {m j : ℤ} (hm : 0 ≤ m) :
    (Even j → loziHalfMap '' gridSquare (m - j) m ⊆ gridSquare m (-j / 2)) ∧
    (¬ Even j → loziHalfMap '' gridSquare (m - j) m ⊆
      gridSquare m ((-j - 1) / 2) ∪ gridSquare m ((-j + 1) / 2)) := by
  simpa [sub_sub_cancel_left, even_neg] using loziHalfMap_image_gridSquare_upper (a := m - j) hm

/-- One-step image of $C_{m, j}$ for $j \ge 0$. -/
theorem lemmaA_b {m j : ℤ} (hj0 : 0 ≤ j) :
    (Even (m - j) → loziHalfMap '' gridSquare m j ⊆ gridSquare j ((m - j) / 2)) ∧
    (¬ Even (m - j) → loziHalfMap '' gridSquare m j ⊆
      gridSquare j ((m - j - 1) / 2) ∪ gridSquare j ((m - j + 1) / 2)) :=
  loziHalfMap_image_gridSquare_upper hj0

/-- One-step image of $C_{-j, m}$ for $m \ge 0$. -/
theorem lemmaAB {m j : ℤ} (hm : 0 ≤ m) :
    (Even (m + j) → loziHalfMap '' gridSquare (-j) m ⊆ gridSquare m ((-m - j) / 2)) ∧
    (¬ Even (m + j) → loziHalfMap '' gridSquare (-j) m ⊆
      gridSquare m ((-m - j - 1) / 2) ∪ gridSquare m ((-m - j + 1) / 2)) := by
  have hev : Even (-m - j) ↔ Even (m + j) := by rw [show -m - j = -(m + j) by ring, even_neg]
  simpa [show -j - m = -m - j by ring, hev] using loziHalfMap_image_gridSquare_upper (a := -j) hm

/-- Repaired one-step image of $C_{m, -j}$, valid for $j \ge 1$. -/
theorem lemmaB_repaired {m j : ℤ} (hj1 : 1 ≤ j) :
    (Odd (m - j) → loziHalfMap '' gridSquare m (-j) ⊆ gridSquare (-j) ((m - j + 1) / 2)) ∧
    (¬ Odd (m - j) → loziHalfMap '' gridSquare m (-j) ⊆
      gridSquare (-j) ((m - j) / 2) ∪ gridSquare (-j) ((m - j + 2) / 2)) := by
  simpa [← sub_eq_add_neg] using loziHalfMap_image_gridSquare_lower (a := m) (b := -j) (by omega)

/-- Counterexample showing `j = 0` fails in the unconditioned lower-half-plane formula for
$C_{m, -j}$ at `m = 3, j = 0`: `(6, 2) ∈ C_{3, 0}` maps to `(2, 3) ∉ C_{0, 2}`. -/
theorem counterexample_lemmaB :
    ((6 : ℝ), (2 : ℝ)) ∈ gridSquare 3 0 ∧ loziHalfMap (6, 2) ∉ gridSquare 0 2 :=
  ⟨by rw [mem_gridSquare_iff]; norm_num, by rw [loziHalfMap_apply, mem_gridSquare_iff]; norm_num⟩

/-- One-step image of $C_{j, -m}$ for $m \ge 1$. -/
theorem lemmaC {m j : ℤ} (hm : 1 ≤ m) :
    (Odd (m - j) → loziHalfMap '' gridSquare j (-m) ⊆ gridSquare (-m) ((-m + j + 1) / 2)) ∧
    (¬ Odd (m - j) → loziHalfMap '' gridSquare j (-m) ⊆
      gridSquare (-m) ((-m + j) / 2) ∪ gridSquare (-m) ((-m + j + 2) / 2)) := by
  have hodd : Odd (-m + j) ↔ Odd (m - j) :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨-k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨-k - 1, by omega⟩⟩
  simpa [show j + -m = -m + j by ring, hodd] using
    loziHalfMap_image_gridSquare_lower (a := j) (b := -m) (by omega)

/-- One-step image of $C_{-m, j}$ for $j \ge 0$. -/
theorem lemmaD {m j : ℤ} (hj0 : 0 ≤ j) :
    (Even (m + j) → loziHalfMap '' gridSquare (-m) j ⊆ gridSquare j ((-m - j) / 2)) ∧
    (¬ Even (m + j) → loziHalfMap '' gridSquare (-m) j ⊆
      gridSquare j ((-m - j - 1) / 2) ∪ gridSquare j ((-m - j + 1) / 2)) := by
  have hev : Even (-m - j) ↔ Even (m + j) := by rw [show -m - j = -(m + j) by ring, even_neg]
  simpa [hev] using loziHalfMap_image_gridSquare_upper (a := -m) hj0

/-- Repaired one-step image of $C_{-m, -j}$, valid for $j \ge 1$. -/
theorem lemmaE_repaired {m j : ℤ} (hj1 : 1 ≤ j) :
    (Odd (m + j) → loziHalfMap '' gridSquare (-m) (-j) ⊆ gridSquare (-j) ((-m - j + 1) / 2)) ∧
    (¬ Odd (m + j) → loziHalfMap '' gridSquare (-m) (-j) ⊆
      gridSquare (-j) ((-m - j) / 2) ∪ gridSquare (-j) ((-m - j + 2) / 2)) := by
  have hodd : Odd (-m - j) ↔ Odd (m + j) :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨-k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨-k - 1, by omega⟩⟩
  simpa [show -m + -j = -m - j by ring, hodd] using
    loziHalfMap_image_gridSquare_lower (a := -m) (b := -j) (by omega)

/-- Counterexample showing `j = 0` fails in the unconditioned lower-half-plane formula for
$C_{-m, -j}$ at `m = 3, j = 0`: `(-6, 2) ∈ C_{-3, 0}` maps to `(2, -3) ∉ C_{0, -1}`. -/
theorem counterexample_lemmaE :
    ((-6 : ℝ), (2 : ℝ)) ∈ gridSquare (-3) 0 ∧ loziHalfMap (-6, 2) ∉ gridSquare 0 (-1) :=
  ⟨by rw [mem_gridSquare_iff]; norm_num, by rw [loziHalfMap_apply, mem_gridSquare_iff]; norm_num⟩

/-- Corner triangle $T_m = \mathrm{conv}\{(-2m + 1, -2m + 3/2), (-2m + 2, -2m + 2),
(-2m + 2, -2m + 3)\}$ inside $C_{-m, -m} \cup C_{-m, -m + 1}$. -/
noncomputable def cornerTri (m : ℤ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(-2 * (m : ℝ) + 1, -2 * (m : ℝ) + 3 / 2),
    (-2 * (m : ℝ) + 2, -2 * (m : ℝ) + 2), (-2 * (m : ℝ) + 2, -2 * (m : ℝ) + 3)}

theorem cornerTri_def (m : ℤ) :
    cornerTri m = convexHull ℝ {(-2 * (m : ℝ) + 1, -2 * (m : ℝ) + 3 / 2),
      (-2 * (m : ℝ) + 2, -2 * (m : ℝ) + 2), (-2 * (m : ℝ) + 2, -2 * (m : ℝ) + 3)} := by rfl

/-- The corner triangle $T_m$ is contained in $C_{-m, -m} \cup C_{-m, -m + 1}$. -/
theorem cornerTri_subset (m : ℤ) :
    cornerTri m ⊆ gridSquare (-m) (-m) ∪ gridSquare (-m) (-m + 1) := by
  have hrect : cornerTri m ⊆
      Icc (-2 * (m : ℝ)) (-2 * (m : ℝ) + 2) ×ˢ Icc (-2 * (m : ℝ)) (-2 * (m : ℝ) + 4) := by
    rw [cornerTri_def]
    refine convexHull_min ?_ ((convex_Icc _ _).prod (convex_Icc _ _))
    rintro p (rfl | rfl | rfl) <;> simp only [mem_prod, mem_Icc] <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine hrect.trans ?_
  rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  rcases le_total y (-2 * (m : ℝ) + 2) with hy | hy
  · left; simp only [mem_gridSquare_iff, Int.cast_neg]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · right; simp only [mem_gridSquare_iff, Int.cast_add, Int.cast_neg, Int.cast_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- For $m \ge 1$, the first iterate of $C_{-m, -m}$ lies in $C_{-m, -m} \cup C_{-m, -m + 1}$. -/
theorem lemmaF_subset {m : ℤ} (hm : 1 ≤ m) :
    loziHalfMap '' gridSquare (-m) (-m) ⊆ gridSquare (-m) (-m) ∪ gridSquare (-m) (-m + 1) := by
  have h := (lemmaC (j := -m) hm).2 (by
    rw [show m - -m = 2 * m by ring, Int.not_odd_iff_even]; exact ⟨m, by omega⟩)
  simpa [show (-m + -m) / 2 = -m by omega, show (-m + -m + 2) / 2 = -m + 1 by omega] using h

/-- Explicit vertex description of $F(C_{-m, -m})$ for $m \ge 1$. -/
theorem lemmaF_a {m : ℤ} (hm : 1 ≤ m) :
    loziHalfMap '' gridSquare (-m) (-m) = convexHull ℝ
      {(-2 * (m : ℝ) + 2, -2 * (m : ℝ) + 3), (-2 * (m : ℝ) + 2, -2 * (m : ℝ) + 2),
       (-2 * (m : ℝ), -2 * (m : ℝ) + 1), (-2 * (m : ℝ), -2 * (m : ℝ) + 2)} := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [loziHalfMap_image_gridSquare_eq_convexHull, gridSquareVertices_def]
  congr 1
  simp only [image_insert_eq, image_singleton, Int.cast_neg,
    lozi_step_l (by linarith : 2 * -(m : ℝ) ≤ 0),
    lozi_step_l (by linarith : 2 * -(m : ℝ) + 2 ≤ 0)]
  ext ⟨u, v⟩; simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  rw [show 2 * -(m : ℝ) = -2 * (m : ℝ) by ring,
    show 1 + 1 / 2 * (-2 * (m : ℝ)) + 1 / 2 * (-2 * (m : ℝ)) = -2 * (m : ℝ) + 1 by ring,
    show 1 + 1 / 2 * (-2 * (m : ℝ)) + 1 / 2 * (-2 * (m : ℝ) + 2) = -2 * (m : ℝ) + 2 by ring,
    show 1 + 1 / 2 * (-2 * (m : ℝ) + 2) + 1 / 2 * (-2 * (m : ℝ)) = -2 * (m : ℝ) + 2 by ring,
    show 1 + 1 / 2 * (-2 * (m : ℝ) + 2) + 1 / 2 * (-2 * (m : ℝ) + 2) = -2 * (m : ℝ) + 3 by ring]
  tauto

/-- Explicit vertex description of $F^2(C_{-m, -m})$ for $m \ge 2$. -/
theorem lemmaF_b {m : ℤ} (hm : 2 ≤ m) :
    loziHalfMap^[2] '' gridSquare (-m) (-m) = convexHull ℝ
      {(-2 * (m : ℝ) + 1, -2 * (m : ℝ) + 3 / 2), (-2 * (m : ℝ) + 2, -2 * (m : ℝ) + 2),
       (-2 * (m : ℝ) + 3, -2 * (m : ℝ) + 7 / 2), (-2 * (m : ℝ) + 2, -2 * (m : ℝ) + 3)} := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2 : loziHalfMap^[2] '' gridSquare (-m) (-m) =
      loziHalfMap '' (loziHalfMap '' gridSquare (-m) (-m)) := by
    rw [iterate_succ', iterate_one, image_comp]
  rw [h2, lemmaF_a (by omega)]
  have hsub : convexHull ℝ
      {(-2 * (m : ℝ) + 2, -2 * (m : ℝ) + 3), (-2 * (m : ℝ) + 2, -2 * (m : ℝ) + 2),
       (-2 * (m : ℝ), -2 * (m : ℝ) + 1), (-2 * (m : ℝ), -2 * (m : ℝ) + 2)} ⊆ lowerHalfPlane :=
    convexHull_min (by rintro p (rfl | rfl | rfl | rfl) <;>
      (rw [mem_lowerHalfPlane_iff]; dsimp only; linarith)) convex_lowerHalfPlane
  rw [loziHalfMap_image_convexHull_of_subset_lower hsub]
  congr 1
  simp only [image_insert_eq, image_singleton,
    lozi_step_l (by linarith : -2 * (m : ℝ) + 3 ≤ 0),
    lozi_step_l (by linarith : -2 * (m : ℝ) + 2 ≤ 0),
    lozi_step_l (by linarith : -2 * (m : ℝ) + 1 ≤ 0)]
  ext ⟨u, v⟩; simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  rw [show 1 + 1 / 2 * (-2 * (m : ℝ) + 3) + 1 / 2 * (-2 * (m : ℝ) + 2) =
        -2 * (m : ℝ) + 7 / 2 by ring,
    show 1 + 1 / 2 * (-2 * (m : ℝ) + 2) + 1 / 2 * (-2 * (m : ℝ) + 2) = -2 * (m : ℝ) + 3 by ring,
    show 1 + 1 / 2 * (-2 * (m : ℝ) + 1) + 1 / 2 * (-2 * (m : ℝ)) = -2 * (m : ℝ) + 3 / 2 by ring,
    show 1 + 1 / 2 * (-2 * (m : ℝ) + 2) + 1 / 2 * (-2 * (m : ℝ)) = -2 * (m : ℝ) + 2 by ring]
  tauto

private lemma mem_convexHull_triple_dyn {p a b c : ℝ × ℝ} {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1)
    (hp : α • a + β • b + γ • c = p) : p ∈ convexHull ℝ {a, b, c} := by
  have hcvx : Convex ℝ (convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))) := convex_convexHull ℝ _
  have hc : c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
  rcases (add_nonneg hα hβ).eq_or_lt with h0 | hpos
  · rw [← hp, show α = 0 by linarith, show β = 0 by linarith, show γ = 1 by linarith]
    simpa using hc
  · have hd := hcvx (subset_convexHull ℝ _ (by simp : a ∈ ({a, b, c} : Set (ℝ × ℝ))))
      (subset_convexHull ℝ _ (by simp : b ∈ ({a, b, c} : Set (ℝ × ℝ))))
      (div_nonneg hα hpos.le) (div_nonneg hβ hpos.le) (by rw [← add_div, div_self hpos.ne'])
    have hmem := hcvx hd hc hpos.le hγ (by linarith)
    rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
      mul_div_cancel₀ _ hpos.ne', hp] at hmem

/-- Decomposition of $F^2(C_{-m, -m})$ into the corner triangle $T_m$ and $C_{-m + 1, -m + 1}$. -/
theorem lemmaF_c {m : ℤ} (hm : 2 ≤ m) :
    loziHalfMap^[2] '' gridSquare (-m) (-m) ⊆ cornerTri m ∪ gridSquare (-m + 1) (-m + 1) := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rintro _ ⟨⟨x, y⟩, hp, rfl⟩
  simp only [mem_gridSquare_iff, Int.cast_neg] at hp
  rcases hp with ⟨hx1, hx2, hy1, hy2⟩
  let z : ℝ := 1 + 1 / 2 * y + 1 / 2 * x
  let w : ℝ := 1 + 1 / 2 * z + 1 / 2 * y
  have hf2 : loziHalfMap^[2] (x, y) = (z, w) := by
    rw [iterate_succ_apply', iterate_one, lozi_step_l (by linarith : y ≤ 0),
      lozi_step_l (by dsimp only [z]; linarith : z ≤ 0)]
  rw [hf2]
  rcases le_total z (-2 * (m : ℝ) + 2) with hz | hz
  · left; rw [cornerTri_def]
    refine mem_convexHull_triple_dyn
      (α := -2 * (m : ℝ) + 2 - z) (β := (x + 2 * (m : ℝ)) / 2) (γ := (y + 2 * (m : ℝ)) / 2)
      (by linarith) (by linarith) (by linarith) (by dsimp only [z]; ring) ?_
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; dsimp only [z]; ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; dsimp only [w, z]; ring
  · right; simp only [mem_gridSquare_iff, Int.cast_add, Int.cast_neg, Int.cast_one]
    dsimp only [w, z] at hz ⊢; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Containment $F^2(C_{-m, -m}) \subseteq C_{-m, -m} \cup C_{-m, -m + 1} \cup C_{-m + 1, -m + 1}$
for $m \ge 2$. -/
theorem lemmaF_c_subset {m : ℤ} (hm : 2 ≤ m) :
    loziHalfMap^[2] '' gridSquare (-m) (-m) ⊆
      gridSquare (-m) (-m) ∪ gridSquare (-m) (-m + 1) ∪ gridSquare (-m + 1) (-m + 1) :=
  (lemmaF_c hm).trans (union_subset_union_left _ (cornerTri_subset m))

/-- Exact intersection of $F^2(C_{-m, -m})$ with $C_{-m, -m} \cup C_{-m, -m + 1}$ equals $T_m$. -/
theorem lemmaF_c_inter {m : ℤ} (hm : 2 ≤ m) :
    (loziHalfMap^[2] '' gridSquare (-m) (-m)) ∩
        (gridSquare (-m) (-m) ∪ gridSquare (-m) (-m + 1)) = cornerTri m := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  apply Subset.antisymm
  · rintro _ ⟨⟨⟨x, y⟩, hp, rfl⟩, hmem⟩
    simp only [mem_gridSquare_iff, Int.cast_neg] at hp
    rcases hp with ⟨hx1, hx2, hy1, hy2⟩
    let z : ℝ := 1 + 1 / 2 * y + 1 / 2 * x
    let w : ℝ := 1 + 1 / 2 * z + 1 / 2 * y
    have hf2 : loziHalfMap^[2] (x, y) = (z, w) := by
      rw [iterate_succ_apply', iterate_one, lozi_step_l (by linarith : y ≤ 0),
        lozi_step_l (by dsimp only [z]; linarith : z ≤ 0)]
    rw [hf2] at hmem ⊢
    have hz : z ≤ -2 * (m : ℝ) + 2 := by
      rcases hmem with h1 | h2
      · simp only [mem_gridSquare_iff, Int.cast_neg] at h1; linarith
      · simp only [mem_gridSquare_iff, Int.cast_neg] at h2; linarith
    rw [cornerTri_def]
    refine mem_convexHull_triple_dyn
      (α := -2 * (m : ℝ) + 2 - z) (β := (x + 2 * (m : ℝ)) / 2) (γ := (y + 2 * (m : ℝ)) / 2)
      (by linarith) (by linarith) (by linarith) (by dsimp only [z]; ring) ?_
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; dsimp only [z]; ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; dsimp only [w, z]; ring
  · refine subset_inter ?_ (cornerTri_subset m)
    rw [lemmaF_b hm, cornerTri_def]
    exact convexHull_mono (by rintro p (rfl | rfl | rfl) <;> simp)

/-- Explicit vertex description of $F(T_m)$ for $m \ge 2$. -/
theorem lemmaF_d {m : ℤ} (hm : 2 ≤ m) :
    loziHalfMap '' cornerTri m = convexHull ℝ
      {(-2 * (m : ℝ) + 3 / 2, -2 * (m : ℝ) + 9 / 4),
       (-2 * (m : ℝ) + 2, -2 * (m : ℝ) + 3),
       (-2 * (m : ℝ) + 3, -2 * (m : ℝ) + 7 / 2)} := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [cornerTri_def]
  have hsub : convexHull ℝ {(-2 * (m : ℝ) + 1, -2 * (m : ℝ) + 3 / 2),
      (-2 * (m : ℝ) + 2, -2 * (m : ℝ) + 2), (-2 * (m : ℝ) + 2, -2 * (m : ℝ) + 3)} ⊆
      lowerHalfPlane :=
    convexHull_min (by rintro p (rfl | rfl | rfl) <;>
      (rw [mem_lowerHalfPlane_iff]; dsimp only; linarith)) convex_lowerHalfPlane
  rw [loziHalfMap_image_convexHull_of_subset_lower hsub]
  congr 1
  simp only [image_insert_eq, image_singleton,
    lozi_step_l (by linarith : -2 * (m : ℝ) + 3 / 2 ≤ 0),
    lozi_step_l (by linarith : -2 * (m : ℝ) + 2 ≤ 0),
    lozi_step_l (by linarith : -2 * (m : ℝ) + 3 ≤ 0)]
  ext ⟨u, v⟩; simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  rw [show 1 + 1 / 2 * (-2 * (m : ℝ) + 3 / 2) + 1 / 2 * (-2 * (m : ℝ) + 1) =
        -2 * (m : ℝ) + 9 / 4 by ring,
    show 1 + 1 / 2 * (-2 * (m : ℝ) + 2) + 1 / 2 * (-2 * (m : ℝ) + 2) = -2 * (m : ℝ) + 3 by ring,
    show 1 + 1 / 2 * (-2 * (m : ℝ) + 3) + 1 / 2 * (-2 * (m : ℝ) + 2) =
        -2 * (m : ℝ) + 7 / 2 by ring]

/-- For $m \ge 2$, the image $F(T_m)$ lies in $C_{-m, -m + 1} \cup R_{m - 1}$. -/
theorem lemmaF_d_subset {m : ℕ} (hm : 2 ≤ m) :
    loziHalfMap '' cornerTri (m : ℤ) ⊆
      gridSquare (-(m : ℤ)) (-(m : ℤ) + 1) ∪ gridRegion (m - 1) := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [lemmaF_d (by omega : (2 : ℤ) ≤ (m : ℤ))]
  have hrect : convexHull ℝ
      {(-2 * ((m : ℤ) : ℝ) + 3 / 2, -2 * ((m : ℤ) : ℝ) + 9 / 4),
       (-2 * ((m : ℤ) : ℝ) + 2, -2 * ((m : ℤ) : ℝ) + 3),
       (-2 * ((m : ℤ) : ℝ) + 3, -2 * ((m : ℤ) : ℝ) + 7 / 2)} ⊆
      Icc (-2 * (m : ℝ)) (2 * (m : ℝ)) ×ˢ Icc (-2 * (m : ℝ) + 2) (-2 * (m : ℝ) + 4) :=
    convexHull_min (by
      rintro p (rfl | rfl | rfl) <;> simp only [mem_prod, mem_Icc, Int.cast_natCast] <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
      ((convex_Icc _ _).prod (convex_Icc _ _))
  refine hrect.trans ?_
  rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  rcases le_total u (-2 * (m : ℝ) + 2) with hu | hu
  · left; simp only [mem_gridSquare_iff, Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · right; simp only [mem_gridRegion_iff, hm1]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Proposition 7, global descent, Theorem 2, and Corollary 4 -/

private lemma enter_one_upper {m : ℕ} {a b : ℤ} (hb : 0 ≤ b)
    (hb1 : -((m - 1 : ℕ) : ℤ) ≤ b) (hb2 : b ≤ ((m - 1 : ℕ) : ℤ))
    (hk1 : -2 * ((m - 1 : ℕ) : ℤ) ≤ a - b) (hk2 : a - b ≤ 2 * ((m - 1 : ℕ) : ℤ))
    {q : ℝ × ℝ} (hq : q ∈ gridSquare a b) :
    ∃ N : ℕ, 0 < N ∧ loziHalfMap^[N] q ∈ gridRegion (m - 1) := by
  refine ⟨1, by omega, ?_⟩
  rcases q with ⟨x, y⟩; simp only [mem_gridSquare_iff] at hq
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h1 : -(((m - 1 : ℕ) : ℝ)) ≤ (b : ℝ) := by exact_mod_cast hb1
  have h2 : (b : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hb2
  have h3 : -2 * ((m - 1 : ℕ) : ℝ) ≤ (a : ℝ) - (b : ℝ) := by exact_mod_cast hk1
  have h4 : (a : ℝ) - (b : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hk2
  rw [iterate_one, lozi_step_u (by linarith : 0 ≤ y), mem_gridRegion_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma enter_one_lower {m : ℕ} {a b : ℤ} (hb : b ≤ -1)
    (hb1 : -((m - 1 : ℕ) : ℤ) ≤ b) (hb2 : b ≤ ((m - 1 : ℕ) : ℤ))
    (hk1 : -2 * ((m - 1 : ℕ) : ℤ) - 1 ≤ a + b) (hk2 : a + b ≤ 2 * ((m - 1 : ℕ) : ℤ) - 1)
    {q : ℝ × ℝ} (hq : q ∈ gridSquare a b) :
    ∃ N : ℕ, 0 < N ∧ loziHalfMap^[N] q ∈ gridRegion (m - 1) := by
  refine ⟨1, by omega, ?_⟩
  rcases q with ⟨x, y⟩; simp only [mem_gridSquare_iff] at hq
  have hb0 : (b : ℝ) ≤ -1 := by exact_mod_cast hb
  have h1 : -(((m - 1 : ℕ) : ℝ)) ≤ (b : ℝ) := by exact_mod_cast hb1
  have h2 : (b : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hb2
  have h3 : -2 * ((m - 1 : ℕ) : ℝ) - 1 ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hk1
  have h4 : (a : ℝ) + (b : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) - 1 := by exact_mod_cast hk2
  rw [iterate_one, lozi_step_l (by linarith : y ≤ 0), mem_gridRegion_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma step_descent {m : ℕ} {q : ℝ × ℝ}
    (h : ∃ N : ℕ, 0 < N ∧ loziHalfMap^[N] (loziHalfMap q) ∈ gridRegion (m - 1)) :
    ∃ N : ℕ, 0 < N ∧ loziHalfMap^[N] q ∈ gridRegion (m - 1) :=
  let ⟨N, _, hN⟩ := h; ⟨N + 1, by omega, by rwa [iterate_succ_apply]⟩

/-- Shell descent (repaired to $m \ge 2$): every point on the boundary shell of level $m \ge 2$
enters the inner region $R_{m - 1}$ in finitely many positive steps. -/
theorem prop_shell_descent {m : ℕ} (hm : 2 ≤ m) {p : ℝ × ℝ} (hp : p ∈ gridShell m) :
    ∃ N : ℕ, 0 < N ∧ loziHalfMap^[N] p ∈ gridRegion (m - 1) := by
  set M : ℤ := (m : ℤ)
  have hM : 2 ≤ M := by omega
  have hR_in : ∀ {j : ℤ}, -(M - 1) ≤ j → j ≤ M - 1 → ∀ q ∈ gridSquare M j,
      ∃ N : ℕ, 0 < N ∧ loziHalfMap^[N] q ∈ gridRegion (m - 1) := by
    intro j hj1 hj2 q hq
    rcases le_or_gt 0 j with hj0 | hjneg
    · exact enter_one_upper hj0 (by omega) (by omega) (by omega) (by omega) hq
    · exact enter_one_lower (by omega) (by omega) (by omega) (by omega) (by omega) hq
  have hL_in : ∀ {j : ℤ}, -(M - 1) ≤ j → j ≤ M - 2 → ∀ q ∈ gridSquare (-M) j,
      ∃ N : ℕ, 0 < N ∧ loziHalfMap^[N] q ∈ gridRegion (m - 1) := by
    intro j hj1 hj2 q hq
    rcases le_or_gt 0 j with hj0 | hjneg
    · exact enter_one_upper hj0 (by omega) (by omega) (by omega) (by omega) hq
    · exact enter_one_lower (by omega) (by omega) (by omega) (by omega) (by omega) hq
  have hL_all : ∀ {j : ℤ}, -(M - 1) ≤ j → j ≤ M - 1 → ∀ q ∈ gridSquare (-M) j,
      ∃ N : ℕ, 0 < N ∧ loziHalfMap^[N] q ∈ gridRegion (m - 1) := by
    intro j hj1 hj2 q hq
    rcases (show j ≤ M - 2 ∨ j = M - 1 by omega) with h | rfl
    · exact hL_in hj1 h q hq
    · have hnot : ¬ Even (M + (M - 1)) := by rw [Int.not_even_iff_odd]; exact ⟨M - 1, by omega⟩
      rcases (lemmaD (by omega : 0 ≤ M - 1)).2 hnot ⟨q, hq, rfl⟩ with h1 | h2
      · have h1' : loziHalfMap q ∈ gridSquare (M - 1) (-M) := by
          simpa [show (-M - (M - 1) - 1) / 2 = -M by omega] using h1
        have h2' : loziHalfMap (loziHalfMap q) ∈ gridSquare (-M) 0 := by
          simpa [show (-M + (M - 1) + 1) / 2 = 0 by omega] using
            (lemmaC (j := M - 1) (by omega)).1 ⟨0, by omega⟩ ⟨_, h1', rfl⟩
        exact step_descent (step_descent (hL_in (by omega) (by omega) _ h2'))
      · exact ⟨1, by omega, by
          rw [iterate_one]
          exact gridSquare_subset_gridRegion ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h2⟩
  have hBot : ∀ {j : ℤ}, -M ≤ j → j ≤ M → ∀ q ∈ gridSquare j (-M),
      ∃ N : ℕ, 0 < N ∧ loziHalfMap^[N] q ∈ gridRegion (m - 1) := by
    intro j hj1 hj2 q hq
    rcases (show j = -M ∨ -(M - 1) ≤ j by omega) with rfl | hjgt
    · rcases lemmaF_c hM ⟨q, hq, rfl⟩ with htri | hsq
      · rcases lemmaF_d_subset hm ⟨_, htri, rfl⟩ with hsq1 | hreg
        · rcases hL_in (by omega) (by omega) _ hsq1 with ⟨N, _, hmem⟩
          exact ⟨N + 3, by omega, by
            rw [show N + 3 = N + 1 + 2 by omega, iterate_add_apply, iterate_succ_apply]; exact hmem⟩
        · exact ⟨3, by omega, by
            rw [show (3 : ℕ) = 1 + 2 by omega, iterate_add_apply, iterate_one]; exact hreg⟩
      · exact ⟨2, by omega,
          gridSquare_subset_gridRegion ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hsq⟩
    · by_cases hodd : Odd (M - j)
      · exact step_descent (hL_all (by omega) (by omega) _
          ((lemmaC (by omega)).1 hodd ⟨q, hq, rfl⟩))
      · rcases Int.not_odd_iff_even.mp hodd with ⟨r, hr⟩
        rcases (lemmaC (j := j) (by omega)).2 hodd ⟨q, hq, rfl⟩ with h1 | h2
        · exact step_descent (hL_all (by omega) (by omega) _ h1)
        · exact step_descent (hL_all (by omega) (by omega) _ h2)
  have hR_all : ∀ {j : ℤ}, -M ≤ j → j ≤ M → ∀ q ∈ gridSquare M j,
      ∃ N : ℕ, 0 < N ∧ loziHalfMap^[N] q ∈ gridRegion (m - 1) := by
    intro j hj1 hj2 q hq
    rcases (show j = -M ∨ j = M ∨ (-(M - 1) ≤ j ∧ j ≤ M - 1) by omega) with rfl | rfl | ⟨h1, h2⟩
    · rcases (lemmaB_repaired (m := M) (j := M) (by omega)).2 (by simp) ⟨q, hq, rfl⟩ with h1 | h2
      · exact step_descent (hL_all (j := 0) (by omega) (by omega) _ (by simpa using h1))
      · exact step_descent (hL_all (j := 1) (by omega) (by omega) _
          (by simpa [show (M - M + 2) / 2 = 1 by omega] using h2))
    · have h1 : loziHalfMap q ∈ gridSquare M 0 := by
        simpa using (lemmaA_a (m := M) (j := 0) (by omega)).1 ⟨0, rfl⟩ ⟨q, by simpa using hq, rfl⟩
      exact step_descent (hR_in (by omega) (by omega) _ h1)
    · exact hR_in h1 h2 q hq
  have hTop : ∀ {j : ℤ}, -M ≤ j → j ≤ M → ∀ q ∈ gridSquare j M,
      ∃ N : ℕ, 0 < N ∧ loziHalfMap^[N] q ∈ gridRegion (m - 1) := by
    intro j hj1 hj2 q hq
    by_cases hev : Even (j - M)
    · exact step_descent (hR_all (by omega) (by omega) _
        ((loziHalfMap_image_gridSquare_upper (a := j) (by omega)).1 hev ⟨q, hq, rfl⟩))
    · rcases Int.not_even_iff_odd.mp hev with ⟨r, hr⟩
      rcases (loziHalfMap_image_gridSquare_upper (a := j) (by omega)).2 hev ⟨q, hq, rfl⟩ with
        h1 | h2
      · exact step_descent (hR_all (by omega) (by omega) _ h1)
      · exact step_descent (hR_all (by omega) (by omega) _ h2)
  rw [mem_gridShell_iff] at hp
  rcases hp with ⟨j, hj1, hj2, h | h | h | h⟩
  · exact hTop hj1 hj2 p h
  · exact hR_all hj1 hj2 p h
  · exact hBot hj1 hj2 p h
  · rcases (show j = -M ∨ j = M ∨ (-(M - 1) ≤ j ∧ j ≤ M - 1) by omega) with rfl | rfl | ⟨h1, h2⟩
    · exact hBot (by omega) (by omega) p h
    · exact hTop (by omega) (by omega) p h
    · exact hL_all h1 h2 p h

private lemma exists_grid_idx {t : ℕ} {z : ℝ} (hz1 : -(2 * (t : ℝ)) ≤ z)
    (hz2 : z ≤ 2 * (t : ℝ) + 2) :
    ∃ k : ℤ, -(t : ℤ) ≤ k ∧ k ≤ (t : ℤ) ∧ 2 * (k : ℝ) ≤ z ∧ z ≤ 2 * (k : ℝ) + 2 := by
  by_cases htop : z = 2 * (t : ℝ) + 2
  · exact ⟨(t : ℤ), by omega, le_rfl, by push_cast; linarith, by push_cast; linarith⟩
  · refine ⟨⌊z / 2⌋, Int.le_floor.mpr (by push_cast; linarith), ?_,
      by linarith [Int.floor_le (z / 2)], by linarith [Int.lt_floor_add_one (z / 2)]⟩
    have hlt : ⌊z / 2⌋ < (t : ℤ) + 1 := by
      rw [Int.floor_lt]; push_cast; linarith [lt_of_le_of_ne hz2 htop]
    omega

private lemma mem_gridShell_of_diff {m : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ gridRegion (m + 1)) (hnot : p ∉ gridRegion m) : p ∈ gridShell (m + 1) := by
  rcases mem_gridRegion_iff.mp hp with ⟨hx1, hx2, hy1, hy2⟩
  rcases exists_grid_idx hx1 hx2 with ⟨i, hi1, hi2, hix1, hix2⟩
  rcases exists_grid_idx hy1 hy2 with ⟨j, hj1, hj2, hjy1, hjy2⟩
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hx1 hx2 hy1 hy2
  rw [mem_gridShell_iff]
  by_cases h1 : p.1 < -(2 * (m : ℝ))
  · exact ⟨j, hj1, hj2, Or.inr (Or.inr (Or.inr (by
      rw [mem_gridSquare_iff]; push_cast; exact ⟨by linarith, by linarith, hjy1, hjy2⟩)))⟩
  · by_cases h2 : 2 * (m : ℝ) + 2 < p.1
    · exact ⟨j, hj1, hj2, Or.inr (Or.inl (by
        rw [mem_gridSquare_iff]; push_cast; exact ⟨by linarith, by linarith, hjy1, hjy2⟩))⟩
    · by_cases h3 : p.2 < -(2 * (m : ℝ))
      · exact ⟨i, hi1, hi2, Or.inr (Or.inr (Or.inl (by
          rw [mem_gridSquare_iff]; push_cast; exact ⟨hix1, hix2, by linarith, by linarith⟩)))⟩
      · have h4 : 2 * (m : ℝ) + 2 < p.2 := by
          by_contra h
          exact hnot (mem_gridRegion_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩)
        exact ⟨i, hi1, hi2, Or.inl (by
          rw [mem_gridSquare_iff]; push_cast; exact ⟨hix1, hix2, by linarith, by linarith⟩)⟩

/-- Every point of $\mathbb{R}^2$ eventually enters the invariant region $R_1$ under
`loziHalfMap`. -/
theorem loziHalfMap_eventually_mem_gridRegion_one (p : ℝ × ℝ) :
    ∃ N : ℕ, loziHalfMap^[N] p ∈ gridRegion 1 := by
  have hind : ∀ m : ℕ, 1 ≤ m → ∀ q ∈ gridRegion m,
      ∃ N : ℕ, loziHalfMap^[N] q ∈ gridRegion 1 := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ k ih =>
      intro _ q hq
      rcases eq_or_ne k 0 with rfl | hk
      · exact ⟨0, hq⟩
      · by_cases hqk : q ∈ gridRegion k
        · exact ih (by omega) q hqk
        · rcases prop_shell_descent (m := k + 1) (by omega) (mem_gridShell_of_diff hq hqk) with
            ⟨N₁, _, hN₁⟩
          rcases ih (by omega) _ (by simpa using hN₁) with ⟨N₂, hN₂⟩
          exact ⟨N₂ + N₁, by rwa [iterate_add_apply]⟩
  let m : ℕ := max 1 (Nat.ceil (max |p.1| |p.2|))
  have hm : (max |p.1| |p.2| : ℝ) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have h1 := abs_le.mp (le_trans (le_max_left _ _) hm)
  have h2 := abs_le.mp (le_trans (le_max_right _ _) hm)
  exact hind m (le_max_left 1 _) p
    (mem_gridRegion_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩)

/-- Every point of $\mathbb{R}^2$ is asymptotically 2-periodic under `loziHalfMap` to a 2-periodic
point in $C_{0,0}$ with coordinates summing to `2`. -/
theorem loziHalfMap_all_asymptoticallyTwoPeriodic (p : ℝ × ℝ) :
    ∃ q : ℝ × ℝ, 0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ 2 ∧ q.1 + q.2 = 2 ∧
      IsAsymptoticallyTwoPeriodic loziHalfMap p q := by
  rcases loziHalfMap_eventually_mem_gridRegion_one p with ⟨N, hN⟩
  rcases prop_inicio_asymptoticallyTwoPeriodic hN with ⟨q, hq0, hqsum, hasymp⟩
  have hqbox : 0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ 2 := by simpa [mem_gridSquare_iff] using hq0
  rcases isAsymptoticallyTwoPeriodic_of_iterate hasymp with h | h
  · exact ⟨q, hqbox.1, hqbox.2.1, hqbox.2.2.1, hqbox.2.2.2, hqsum, h⟩
  · have hqper : IsPeriodicPt loziHalfMap 2 q :=
      loziHalfMap_isPeriodicPt_two_iff.mpr ⟨hqbox.1, hqbox.2.1, hqbox.2.2.1, hqbox.2.2.2, hqsum⟩
    refine ⟨loziHalfMap q, ?_, ?_, ?_, ?_, ?_, h⟩ <;>
      (rw [loziHalfMap_eq_swap_of_isPeriodicPt_two hqper]; dsimp only; linarith)

/-- Global dynamics of the boundary Lozi map $F(x, y) = (y, 1 - \frac{1}{2}|y| + \frac{1}{2}x)$:
unique equilibrium `(1, 1)`, continuum of 2-periodic orbits on `x + y = 2` (`0 ≤ x, y ≤ 2`), and
asymptotic 2-periodicity of every orbit. -/
theorem theorem_loziHalf_dynamics :
    (∀ p : ℝ × ℝ, IsFixedPt loziHalfMap p ↔ p = (1, 1)) ∧
    (∀ p : ℝ × ℝ, IsPeriodicPt loziHalfMap 2 p ↔
      0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 ∧ p.1 + p.2 = 2) ∧
    (∀ p : ℝ × ℝ, ∃ q : ℝ × ℝ, 0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ 2 ∧ q.1 + q.2 = 2 ∧
      IsAsymptoticallyTwoPeriodic loziHalfMap p q) :=
  ⟨fun _ ↦ loziHalfMap_isFixedPt_iff, fun _ ↦ loziHalfMap_isPeriodicPt_two_iff,
   loziHalfMap_all_asymptoticallyTwoPeriodic⟩

/-- Global dynamics of the associated max-type difference equation
$x_{n+1} = (x_n x_{n-1})^{1/2} \max\{x_n^{-1}, A\}$ on $(0, \infty)^2$ for every $0 < A < 1$. -/
theorem corollary_emax_dynamics {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) :
    (∀ p : Ioi (0 : ℝ) × Ioi (0 : ℝ),
      IsFixedPt (maxTypeMap (-1) (-(1 / 2)) (-(1 / 2)) A 1 hA0 zero_lt_one) p ↔
        p.1.1 = 1 ∧ p.2.1 = 1) ∧
    (∀ p : Ioi (0 : ℝ) × Ioi (0 : ℝ),
      IsPeriodicPt (maxTypeMap (-1) (-(1 / 2)) (-(1 / 2)) A 1 hA0 zero_lt_one) 2 p ↔
        A ≤ p.1.1 ∧ p.1.1 ≤ A⁻¹ ∧ A ≤ p.2.1 ∧ p.2.1 ≤ A⁻¹ ∧ p.1.1 * p.2.1 = 1) ∧
    (∀ p : Ioi (0 : ℝ) × Ioi (0 : ℝ), ∃ q : Ioi (0 : ℝ) × Ioi (0 : ℝ),
      A ≤ q.1.1 ∧ q.1.1 ≤ A⁻¹ ∧ q.2.1 = q.1.1⁻¹ ∧
        IsAsymptoticallyTwoPeriodic
          (maxTypeMap (-1) (-(1 / 2)) (-(1 / 2)) A 1 hA0 zero_lt_one) p q) := by
  refine ⟨fun _ ↦ emax_isFixedPt_iff hA0 hA1, fun _ ↦ emax_isPeriodicPt_two_iff hA0 hA1, ?_⟩
  intro p
  let h := logAffineHomeomorph (p := (1 : ℝ)) hA0 hA1.ne one_ne_zero
  have hh := loziHalf_isTopologicalConjugacy_emax hA0 hA1
  rcases loziHalfMap_all_asymptoticallyTwoPeriodic (h p) with ⟨q', h1, h2, h3, h4, hsum, hasymp⟩
  have hqper := (emax_isPeriodicPt_two_iff hA0 hA1).mp
    ((hh.symm.isPeriodicPt_iff (n := 2)).mp
      (loziHalfMap_isPeriodicPt_two_iff.mpr ⟨h1, h2, h3, h4, hsum⟩))
  exact ⟨h.symm q', hqper.1, hqper.2.1, eq_inv_of_mul_eq_one_right hqper.2.2.2.2,
    by simpa [h] using isAsymptoticallyTwoPeriodic_of_conjugacy hh.symm hasymp⟩

end

end Papers.arxiv_2209_03582
