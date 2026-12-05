module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Richard Montgomery, "Dropping Bodies",
arXiv:2207.02582 (v1), https://arxiv.org/abs/2207.02582. Original paper copyright (c) 2022
Richard Montgomery, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2207_02582.Defs

/-!
# Lagrange Equilateral and Euler Collinear Dropped Collapse

Formalization of the classical three-body dropped central-configuration results in the Introduction
and Section 1 ("History") of Richard Montgomery, *Dropping Bodies* (`arXiv:2207.02582v1`,
`Try4.tex`):

- **Lagrange's dropped equilateral triangle**: for arbitrary (possibly unequal) strictly positive
  three-body masses $m_0, m_1, m_2 > 0$, gravitational constant $G > 0$, and side length $L > 0$,
  releasing an equilateral triangle from rest yields a genuine gravitational dropped solution on
  $(-T_c, T_c)$ that remains equilateral of positive side length $r(t) L$ at every instant until
  triple collision at the barycenter as $t \to T_c^-$
  (`Papers.arxiv_2207_02582.lagrangeCollapseTime`,
  `Papers.arxiv_2207_02582.lagrangeDroppedOrbit`,
  `Papers.arxiv_2207_02582.lagrange_dropped_equilateral_collapse`), together with
  an explicit unequal-mass planar witness
  (`Papers.arxiv_2207_02582.lagrange_dropped_equilateral_unequal_masses_witness`).
- **Euler's dropped collinear configurations**: both the equal-mass midpoint configuration
  $![c - u, c, c + u]$, where the center of mass sits at the midpoint $c$ and the outer two bodies
  collapse symmetrically onto $c$ (`Papers.arxiv_2207_02582.eulerEqualMassOrbit`,
  `Papers.arxiv_2207_02582.euler_dropped_equal_mass_midpoint`), and the general unequal-mass
  collinear central configuration $![c, c + u, c + (1 + \rho) u]$ determined by the unique
  positive root $\rho = \mathrm{eulerCollinearRatio}\, m\, hm > 0$ of Euler's quintic polynomial,
  which maintains $q_2(t) - q_1(t) = \rho (q_1(t) - q_0(t))$ until triple collision at the
  barycenter (`Papers.arxiv_2207_02582.eulerCollinearRatio`,
  `Papers.arxiv_2207_02582.isCentralConfig_smul_collinear_triple_iff_eq_eulerCollinearRatio`,
  `Papers.arxiv_2207_02582.euler_dropped_unequal_mass_collinear_collapse`).

## Main declarations

- `Papers.arxiv_2207_02582.lagrangeCollapseTime`,
  `Papers.arxiv_2207_02582.lagrangeDroppedOrbit`,
  `Papers.arxiv_2207_02582.lagrange_dropped_equilateral_collapse`,
  `Papers.arxiv_2207_02582.lagrange_dropped_equilateral_unequal_masses_witness`.
- `Papers.arxiv_2207_02582.eulerEqualMassCollapseTime`,
  `Papers.arxiv_2207_02582.eulerEqualMassOrbit`,
  `Papers.arxiv_2207_02582.euler_dropped_equal_mass_midpoint`.
- `Papers.arxiv_2207_02582.eulerCollinearRatio`,
  `Papers.arxiv_2207_02582.eulerCollinearRatio_spec`,
  `Papers.arxiv_2207_02582.eq_eulerCollinearRatio_iff`,
  `Papers.arxiv_2207_02582.isCentralConfig_smul_collinear_triple_iff_eq_eulerCollinearRatio`,
  `Papers.arxiv_2207_02582.eulerCollinearMultiplier`,
  `Papers.arxiv_2207_02582.eulerCollinearCollapseTime`,
  `Papers.arxiv_2207_02582.eulerCollinearDroppedOrbit`,
  `Papers.arxiv_2207_02582.euler_dropped_unequal_mass_collinear_collapse`.

## Source correspondence

From `Try4.tex` (`arXiv:2207.02582v1`):
- Introduction, `\label{figLagrange}` (`lines 121–126`) and Section 1 (`lines 189–191`): Lagrange's
  dropped equilateral triangle shrinking homothetically to triple collision for equal or unequal
  positive masses — `Papers.arxiv_2207_02582.lagrangeCollapseTime`,
  `Papers.arxiv_2207_02582.lagrangeDroppedOrbit`,
  `Papers.arxiv_2207_02582.lagrange_dropped_equilateral_collapse`,
  `Papers.arxiv_2207_02582.lagrange_dropped_equilateral_unequal_masses_witness`.
- Section 1 (`lines 191–196`): Euler's equal-mass midpoint collinear collapse and general
  unequal-mass quintic collinear placement — `Papers.arxiv_2207_02582.eulerEqualMassOrbit`,
  `Papers.arxiv_2207_02582.euler_dropped_equal_mass_midpoint`,
  `Papers.arxiv_2207_02582.eulerCollinearRatio`,
  `Papers.arxiv_2207_02582.isCentralConfig_smul_collinear_triple_iff_eq_eulerCollinearRatio`,
  `Papers.arxiv_2207_02582.euler_dropped_unequal_mass_collinear_collapse`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_02582

open Dynamics

open scoped Matrix Topology

/-! ### Section 1 — Lagrange's dropped equilateral triangle -/

section LagrangeEquilateralCollapse

/-- Triple-collision time $T_c = \frac{\pi}{2 \sqrt{2 G M / L^3}}$ for a three-body equilateral
triangle of side length $L$ and mass vector $m : \mathrm{Fin}\, 3 \to \mathbb{R}$ dropped from rest
under gravitational constant $G$. -/
noncomputable def lagrangeCollapseTime (G : ℝ) (m : Fin 3 → ℝ) (L : ℝ) : ℝ :=
  freeFallCollisionTime (G * totalMass m / L ^ 3)

lemma lagrangeCollapseTime_def (G : ℝ) (m : Fin 3 → ℝ) (L : ℝ) :
    lagrangeCollapseTime G m L = freeFallCollisionTime (G * totalMass m / L ^ 3) := by rfl

/-- For $G > 0$, $L > 0$, and strictly positive masses $m$,
`Papers.arxiv_2207_02582.lagrangeCollapseTime G m L`
is strictly positive. -/
theorem lagrangeCollapseTime_pos {G L : ℝ} (hG : 0 < G) (hL : 0 < L) {m : Fin 3 → ℝ}
    (hm : ∀ a : Fin 3, 0 < m a) : 0 < lagrangeCollapseTime G m L := by
  rw [lagrangeCollapseTime_def]
  exact freeFallCollisionTime_pos
    (div_pos (mul_pos hG (totalMass_pos (by decide) hm)) (pow_pos hL 3))

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lagrange's homothetic dropped trajectory releasing a three-body configuration
$q_0 : \mathrm{Fin}\, 3 \to E$ of initial side length $L$ from rest at $t = 0$ under gravitational
constant $G$ and masses $m$. -/
noncomputable def lagrangeDroppedOrbit (G : ℝ) (m : Fin 3 → ℝ) (q₀ : Fin 3 → E) (L : ℝ) :
    ℝ → Fin 3 → E :=
  freeFallOrbit (G • m) q₀ (G * totalMass m / L ^ 3)

lemma lagrangeDroppedOrbit_def (G : ℝ) (m : Fin 3 → ℝ) (q₀ : Fin 3 → E) (L : ℝ) :
    lagrangeDroppedOrbit G m q₀ L = freeFallOrbit (G • m) q₀ (G * totalMass m / L ^ 3) := by rfl

@[simp, grind =]
lemma lagrangeDroppedOrbit_apply (G : ℝ) (m : Fin 3 → ℝ) (q₀ : Fin 3 → E) (L t : ℝ) (a : Fin 3) :
    lagrangeDroppedOrbit G m q₀ L t a =
      barycenter (G • m) q₀ +
        freeFallScale (G * totalMass m / L ^ 3) t • (q₀ a - barycenter (G • m) q₀) := by
  rw [lagrangeDroppedOrbit_def, freeFallOrbit_apply]

lemma lagrangeDroppedOrbit_apply_of_ne_zero {G : ℝ} (hG : G ≠ 0) (m : Fin 3 → ℝ) (q₀ : Fin 3 → E)
    (L t : ℝ) (a : Fin 3) :
    lagrangeDroppedOrbit G m q₀ L t a =
      barycenter m q₀ +
        freeFallScale (G * totalMass m / L ^ 3) t • (q₀ a - barycenter m q₀) := by
  rw [lagrangeDroppedOrbit_apply, barycenter_smul_mass hG]

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lagrange's dropped equilateral collapse theorem**: in any real inner-product space $E$, for
arbitrary (possibly unequal) strictly positive masses $m_0, m_1, m_2 > 0$, gravitational constant
$G > 0$, side length $L > 0$, and any equilateral configuration $q_0 : \mathrm{Fin}\, 3 \to E$ of
common pairwise distance $L$, the homothetic trajectory
$q = \mathrm{lagrangeDroppedOrbit}\, G\, m\, q_0\, L$ satisfies $q(0) = q_0$, solves the
gravitational dropped three-body problem on $(-T_c, T_c)$ with
$T_c = \mathrm{lagrangeCollapseTime}\, G\, m\, L > 0$, remains an equilateral triangle of positive
side length $r(t) L$ at every $t \in (-T_c, T_c)$, and collapses to triple collision at
`Dynamics.barycenter m q₀` as $t \to T_c^-$. -/
theorem lagrange_dropped_equilateral_collapse {G L : ℝ} (hG : 0 < G) (hL : 0 < L)
    {m : Fin 3 → ℝ} (hm : ∀ a : Fin 3, 0 < m a) {q₀ : Fin 3 → E}
    (hq₀ : ∀ a b : Fin 3, a ≠ b → ‖q₀ a - q₀ b‖ = L) :
    let T_c := lagrangeCollapseTime G m L
    let q := lagrangeDroppedOrbit G m q₀ L
    0 < T_c ∧ q 0 = q₀ ∧ IsGravitationalDroppedOn G m q (Set.Ioo (-T_c) T_c) ∧
      (∀ t ∈ Set.Ioo (-T_c) T_c,
        0 < freeFallScale (G * totalMass m / L ^ 3) t * L ∧
          ∀ a b : Fin 3, a ≠ b →
            ‖q t a - q t b‖ = freeFallScale (G * totalMass m / L ^ 3) t * L) ∧
      ∀ a : Fin 3, Filter.Tendsto (fun t ↦ q t a)
        (nhdsWithin T_c (Set.Iio T_c)) (nhds (barycenter m q₀)) := by
  dsimp only
  have hmG : ∀ a : Fin 3, 0 < (G • m) a := fun a ↦ mul_pos hG (hm a)
  have hlam : 0 < G * totalMass m / L ^ 3 :=
    div_pos (mul_pos hG (totalMass_pos (by decide) hm)) (pow_pos hL 3)
  have hTc : 0 < lagrangeCollapseTime G m L := lagrangeCollapseTime_pos hG hL hm
  have hcc : IsCentralConfigWith (G • m) q₀ (G * totalMass m / L ^ 3) := by
    simpa [totalMass_smul] using isCentralConfigWith_of_equilateral (by decide) hmG hL hq₀
  refine ⟨hTc, ?_, ?_, ?_, ?_⟩
  · rw [lagrangeDroppedOrbit_def]
    exact freeFallOrbit_zero hlam
  · rw [isGravitationalDroppedOn_iff, lagrangeDroppedOrbit_def, lagrangeCollapseTime_def,
      isGravitationalSolOn_iff_isNewtonianSolutionOn]
    exact ⟨isNewtonianSolutionOn_freeFallOrbit hcc hlam,
      ⟨neg_lt_zero.mpr (freeFallCollisionTime_pos hlam), freeFallCollisionTime_pos hlam⟩,
      fun a ↦ deriv_freeFallOrbit_zero hlam a⟩
  · intro t ht
    rw [lagrangeCollapseTime_def] at ht
    refine ⟨mul_pos (freeFallScale_pos hlam ht) hL, fun a b hab ↦ ?_⟩
    rw [lagrangeDroppedOrbit_def, norm_sub_freeFallOrbit hlam ht a b, hq₀ a b hab]
  · intro a
    rw [lagrangeDroppedOrbit_def, lagrangeCollapseTime_def, ← barycenter_smul_mass hG.ne' m q₀]
    exact tendsto_freeFallOrbit_collisionTime hlam a

end InnerProductSpace

/-- **Planar unequal-mass Lagrange equilateral witness**: with pairwise distinct positive masses
$m = (1, 2, 3)$, $G = 1$, $L = 1$, and $q_0 = \mathrm{equilateralTriangle2D}\, 1$ in
$\mathbb{R}^2$, `Papers.arxiv_2207_02582.lagrangeDroppedOrbit` yields a dropped planar three-body
solution that
stays equilateral until triple collision at the barycenter. -/
theorem lagrange_dropped_equilateral_unequal_masses_witness :
    let m : Fin 3 → ℝ := ![1, 2, 3]
    let q₀ := equilateralTriangle2D 1
    let T_c := lagrangeCollapseTime 1 m 1
    let q := lagrangeDroppedOrbit 1 m q₀ 1
    Function.Injective m ∧ 0 < T_c ∧ q 0 = q₀ ∧
      IsGravitationalDroppedOn 1 m q (Set.Ioo (-T_c) T_c) ∧
      (∀ t ∈ Set.Ioo (-T_c) T_c,
        0 < freeFallScale (1 * totalMass m / 1 ^ 3) t * 1 ∧
          ∀ a b : Fin 3, a ≠ b →
            ‖q t a - q t b‖ = freeFallScale (1 * totalMass m / 1 ^ 3) t * 1) ∧
      ∀ a : Fin 3, Filter.Tendsto (fun t ↦ q t a)
        (nhdsWithin T_c (Set.Iio T_c)) (nhds (barycenter m q₀)) := by
  dsimp only
  have hinj : Function.Injective (![1, 2, 3] : Fin 3 → ℝ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hm : ∀ a : Fin 3, 0 < (![1, 2, 3] : Fin 3 → ℝ) a := fun a ↦ by
    fin_cases a <;> norm_num
  have hq₀ : ∀ a b : Fin 3, a ≠ b →
      ‖equilateralTriangle2D 1 a - equilateralTriangle2D 1 b‖ = 1 :=
    fun _ _ hab ↦ norm_sub_equilateralTriangle2D zero_lt_one hab
  exact ⟨hinj, lagrange_dropped_equilateral_collapse zero_lt_one zero_lt_one hm hq₀⟩

end LagrangeEquilateralCollapse

/-! ### Section 1 — Euler's dropped collinear configurations -/

section EulerCollinearCollapse

section EqualMassMidpointTime

variable {E : Type*} [NormedAddCommGroup E]

/-- Triple-collision time $T_c = \frac{\pi}{2 \sqrt{5 G m_0 / (2 \|u\|^3)}}$ for Euler's equal-mass
midpoint collinear configuration $![c - u, c, c + u]$ with common mass $m_0$ and gravitational
constant $G$. -/
noncomputable def eulerEqualMassCollapseTime (G m₀ : ℝ) (u : E) : ℝ :=
  freeFallCollisionTime (5 * G * m₀ / (4 * ‖u‖ ^ 3))

lemma eulerEqualMassCollapseTime_def (G m₀ : ℝ) (u : E) :
    eulerEqualMassCollapseTime G m₀ u =
      freeFallCollisionTime (5 * G * m₀ / (4 * ‖u‖ ^ 3)) := by rfl

/-- Strict positivity of `Papers.arxiv_2207_02582.eulerEqualMassCollapseTime` for $G > 0$, $m_0 >
0$, and
$u \ne 0$. -/
theorem eulerEqualMassCollapseTime_pos {G m₀ : ℝ} (hG : 0 < G) (hm₀ : 0 < m₀) {u : E}
    (hu : u ≠ 0) : 0 < eulerEqualMassCollapseTime G m₀ u := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [eulerEqualMassCollapseTime_def]
  exact freeFallCollisionTime_pos (div_pos (by positivity) (by positivity))

end EqualMassMidpointTime

section EqualMassMidpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Euler's equal-mass collinear dropped trajectory releasing $![c - u, c, c + u]$ from rest with
three equal masses $m_0$ under gravitational constant $G$. -/
noncomputable def eulerEqualMassOrbit (G m₀ : ℝ) (c u : E) : ℝ → Fin 3 → E :=
  freeFallOrbit (G • fun _ : Fin 3 ↦ m₀) ![c - u, c, c + u] (5 * G * m₀ / (4 * ‖u‖ ^ 3))

lemma eulerEqualMassOrbit_def (G m₀ : ℝ) (c u : E) :
    eulerEqualMassOrbit G m₀ c u =
      freeFallOrbit (G • fun _ : Fin 3 ↦ m₀) ![c - u, c, c + u] (5 * G * m₀ / (4 * ‖u‖ ^ 3)) := by
  rfl

@[simp, grind =]
lemma eulerEqualMassOrbit_apply (G m₀ : ℝ) (c u : E) (t : ℝ) (a : Fin 3) :
    eulerEqualMassOrbit G m₀ c u t a =
      barycenter (G • fun _ : Fin 3 ↦ m₀) ![c - u, c, c + u] +
        freeFallScale (5 * G * m₀ / (4 * ‖u‖ ^ 3)) t •
          ((![c - u, c, c + u] : Fin 3 → E) a -
            barycenter (G • fun _ : Fin 3 ↦ m₀) ![c - u, c, c + u]) := by
  rw [eulerEqualMassOrbit_def, freeFallOrbit_apply]

/-- **Euler's dropped equal-mass midpoint theorem**: for $G > 0$, common mass $m_0 > 0$, center
$c \in E$, and nonzero offset $u \in E \setminus \{0\}$, the symmetric collinear triple
$q_0 = ![c - u, c, c + u]$ with equal masses $m = (m_0, m_0, m_0)$ has barycenter $c$, and
dropping it from rest produces a gravitational dropped solution
$q = \mathrm{eulerEqualMassOrbit}\, G\, m_0\, c\, u$ on $(-T_c, T_c)$ along which the middle body
remains fixed at the midpoint $q_1(t) = c = \frac{1}{2}(q_0(t) + q_2(t))$ while the two extremal
bodies satisfy $q_0(t) - c = -(q_2(t) - c)$ and collapse symmetrically onto $c$ as $t \to T_c^-$.
-/
theorem euler_dropped_equal_mass_midpoint {G m₀ : ℝ} (hG : 0 < G) (hm₀ : 0 < m₀) (c : E)
    {u : E} (hu : u ≠ 0) :
    let m : Fin 3 → ℝ := fun _ ↦ m₀
    let T_c := eulerEqualMassCollapseTime G m₀ u
    let q := eulerEqualMassOrbit G m₀ c u
    0 < T_c ∧ barycenter m ![c - u, c, c + u] = c ∧ q 0 = ![c - u, c, c + u] ∧
      IsGravitationalDroppedOn G m q (Set.Ioo (-T_c) T_c) ∧
      (∀ t ∈ Set.Ioo (-T_c) T_c,
        q t 1 = c ∧ c = (1 / 2 : ℝ) • (q t 0 + q t 2) ∧ q t 0 - c = -(q t 2 - c)) ∧
      ∀ a : Fin 3, Filter.Tendsto (fun t ↦ q t a) (nhdsWithin T_c (Set.Iio T_c)) (nhds c) := by
  dsimp only
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hlam : 0 < 5 * G * m₀ / (4 * ‖u‖ ^ 3) := div_pos (by positivity) (by positivity)
  have hTc : 0 < eulerEqualMassCollapseTime G m₀ u := eulerEqualMassCollapseTime_pos hG hm₀ hu
  have hbary : barycenter (fun _ : Fin 3 ↦ m₀) ![c - u, c, c + u] = c :=
    barycenter_collinear_midpoint_equal_mass hm₀ c u
  have hbaryG : barycenter (G • fun _ : Fin 3 ↦ m₀) ![c - u, c, c + u] = c := by
    rw [barycenter_smul_mass hG.ne', hbary]
  have hcc : IsCentralConfigWith (G • fun _ : Fin 3 ↦ m₀) ![c - u, c, c + u]
      (5 * G * m₀ / (4 * ‖u‖ ^ 3)) := by
    have hsmul : (G • fun _ : Fin 3 ↦ m₀) = fun _ : Fin 3 ↦ G * m₀ := rfl
    rw [hsmul, show 5 * G * m₀ = 5 * (G * m₀) by ring]
    exact isCentralConfigWith_collinear_midpoint_equal_mass (mul_pos hG hm₀) c hu
  refine ⟨hTc, hbary, ?_, ?_, ?_, ?_⟩
  · rw [eulerEqualMassOrbit_def]
    exact freeFallOrbit_zero hlam
  · rw [isGravitationalDroppedOn_iff, eulerEqualMassOrbit_def, eulerEqualMassCollapseTime_def,
      isGravitationalSolOn_iff_isNewtonianSolutionOn]
    exact ⟨isNewtonianSolutionOn_freeFallOrbit hcc hlam,
      ⟨neg_lt_zero.mpr (freeFallCollisionTime_pos hlam), freeFallCollisionTime_pos hlam⟩,
      fun a ↦ deriv_freeFallOrbit_zero hlam a⟩
  · intro t _
    have hq0 : eulerEqualMassOrbit G m₀ c u t 0 =
        c - freeFallScale (5 * G * m₀ / (4 * ‖u‖ ^ 3)) t • u := by
      rw [eulerEqualMassOrbit_apply, hbaryG]
      simp [sub_eq_add_neg]
    have hq1 : eulerEqualMassOrbit G m₀ c u t 1 = c := by
      rw [eulerEqualMassOrbit_apply, hbaryG]
      simp
    have hq2 : eulerEqualMassOrbit G m₀ c u t 2 =
        c + freeFallScale (5 * G * m₀ / (4 * ‖u‖ ^ 3)) t • u := by
      rw [eulerEqualMassOrbit_apply, hbaryG]
      simp
    refine ⟨hq1, ?_, ?_⟩
    · rw [hq0, hq2]
      module
    · rw [hq0, hq2]
      abel
  · intro a
    rw [eulerEqualMassOrbit_def, eulerEqualMassCollapseTime_def]
    simpa [hbaryG] using
      tendsto_freeFallOrbit_collisionTime (m := G • fun _ : Fin 3 ↦ m₀)
        (q₀ := ![c - u, c, c + u]) hlam a

end EqualMassMidpoint

section UnequalMassQuintic

/-- Unique positive distance ratio $\rho = \|q_2 - q_1\| / \|q_1 - q_0\| > 0$ solving Euler's
quintic polynomial `Dynamics.eulerQuinticEval m ρ = 0` for three strictly positive masses
$m : \mathrm{Fin}\, 3 \to \mathbb{R}$. -/
noncomputable def eulerCollinearRatio (m : Fin 3 → ℝ) (hm : ∀ a, 0 < m a) : ℝ :=
  (existsUnique_pos_eulerQuinticEval_eq_zero hm).choose

lemma eulerCollinearRatio_def (m : Fin 3 → ℝ) (hm : ∀ a, 0 < m a) :
    eulerCollinearRatio m hm = (existsUnique_pos_eulerQuinticEval_eq_zero hm).choose := by rfl

/-- Defining positivity and root property of `Papers.arxiv_2207_02582.eulerCollinearRatio`. -/
theorem eulerCollinearRatio_spec {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a) :
    0 < eulerCollinearRatio m hm ∧ eulerQuinticEval m (eulerCollinearRatio m hm) = 0 :=
  (existsUnique_pos_eulerQuinticEval_eq_zero hm).choose_spec.1

/-- Strict positivity of `Papers.arxiv_2207_02582.eulerCollinearRatio`. -/
theorem eulerCollinearRatio_pos {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a) :
    0 < eulerCollinearRatio m hm :=
  (eulerCollinearRatio_spec hm).1

@[simp, grind =]
lemma eulerQuinticEval_eulerCollinearRatio {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a) :
    eulerQuinticEval m (eulerCollinearRatio m hm) = 0 :=
  (eulerCollinearRatio_spec hm).2

/-- Uniqueness of `Papers.arxiv_2207_02582.eulerCollinearRatio` among strictly positive roots of
Euler's quintic. -/
theorem eulerCollinearRatio_eq_of_pos {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a) {ρ : ℝ} (hρ : 0 < ρ)
    (heval : eulerQuinticEval m ρ = 0) : ρ = eulerCollinearRatio m hm :=
  (existsUnique_pos_eulerQuinticEval_eq_zero hm).choose_spec.2 ρ ⟨hρ, heval⟩

/-- Exact characterization of `Papers.arxiv_2207_02582.eulerCollinearRatio` as the unique positive
root of `Dynamics.eulerQuinticEval m`. -/
theorem eq_eulerCollinearRatio_iff {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a) {ρ : ℝ} :
    ρ = eulerCollinearRatio m hm ↔ 0 < ρ ∧ eulerQuinticEval m ρ = 0 :=
  ⟨fun h ↦ h ▸ eulerCollinearRatio_spec hm, fun ⟨hρ, heval⟩ ↦
    eulerCollinearRatio_eq_of_pos hm hρ heval⟩

/-- For three equal positive masses $m_0 > 0$, Euler's collinear ratio equals $1$ (midpoint
placement). -/
@[simp, grind =]
theorem eulerCollinearRatio_const {m₀ : ℝ} (hm : ∀ _ : Fin 3, 0 < m₀) :
    eulerCollinearRatio (fun _ ↦ m₀) hm = 1 :=
  (eulerCollinearRatio_eq_of_pos hm zero_lt_one (by rw [eulerQuinticEval_def]; ring)).symm

section CollinearMultiplier

variable {E : Type*} [NormedAddCommGroup E]

/-- Central-configuration multiplier
$\lambda = \frac{G M (m_1 + m_2 / (1 + \rho)^2)}{(m_1 + m_2 (1 + \rho)) \|u\|^3}$ for Euler's
unequal-mass collinear configuration $![c, c + u, c + (1 + \rho) u]$ with
$\rho = \mathrm{eulerCollinearRatio}\, m\, hm$. -/
noncomputable def eulerCollinearMultiplier (G : ℝ) (m : Fin 3 → ℝ) (hm : ∀ a : Fin 3, 0 < m a)
    (u : E) : ℝ :=
  let ρ := eulerCollinearRatio m hm
  G * totalMass m * (m 1 + m 2 / (1 + ρ) ^ 2) / ((m 1 + m 2 * (1 + ρ)) * ‖u‖ ^ 3)

lemma eulerCollinearMultiplier_def (G : ℝ) (m : Fin 3 → ℝ) (hm : ∀ a : Fin 3, 0 < m a) (u : E) :
    eulerCollinearMultiplier G m hm u =
      G * totalMass m * (m 1 + m 2 / (1 + eulerCollinearRatio m hm) ^ 2) /
        ((m 1 + m 2 * (1 + eulerCollinearRatio m hm)) * ‖u‖ ^ 3) := by rfl

/-- Strict positivity of `Papers.arxiv_2207_02582.eulerCollinearMultiplier` for $G > 0$, positive
masses $m$, and $u \ne 0$. -/
theorem eulerCollinearMultiplier_pos {G : ℝ} (hG : 0 < G) {m : Fin 3 → ℝ}
    (hm : ∀ a : Fin 3, 0 < m a) {u : E} (hu : u ≠ 0) :
    0 < eulerCollinearMultiplier G m hm u := by
  have hM : 0 < totalMass m := totalMass_pos (by decide) hm
  have hm1 : 0 < m 1 := hm 1
  have hm2 : 0 < m 2 := hm 2
  have hρ : 0 < eulerCollinearRatio m hm := eulerCollinearRatio_pos hm
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [eulerCollinearMultiplier_def]
  positivity

/-- Triple-collision time $T_c = \mathrm{freeFallCollisionTime}(\mathrm{eulerCollinearMultiplier}\,
G\, m\, hm\, u)$ for Euler's unequal-mass collinear dropped trajectory. -/
noncomputable def eulerCollinearCollapseTime (G : ℝ) (m : Fin 3 → ℝ) (hm : ∀ a : Fin 3, 0 < m a)
    (u : E) : ℝ :=
  freeFallCollisionTime (eulerCollinearMultiplier G m hm u)

lemma eulerCollinearCollapseTime_def (G : ℝ) (m : Fin 3 → ℝ) (hm : ∀ a : Fin 3, 0 < m a) (u : E) :
    eulerCollinearCollapseTime G m hm u =
      freeFallCollisionTime (eulerCollinearMultiplier G m hm u) := by rfl

/-- Strict positivity of `Papers.arxiv_2207_02582.eulerCollinearCollapseTime` for $G > 0$,
positive masses $m$, and $u \ne 0$. -/
theorem eulerCollinearCollapseTime_pos {G : ℝ} (hG : 0 < G) {m : Fin 3 → ℝ}
    (hm : ∀ a : Fin 3, 0 < m a) {u : E} (hu : u ≠ 0) :
    0 < eulerCollinearCollapseTime G m hm u :=
  freeFallCollisionTime_pos (eulerCollinearMultiplier_pos hG hm hu)

end CollinearMultiplier

section CollinearOrbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordered collinear three-body configuration $![c, c + u, c + (1 + \rho) u]$ ($u \ne 0$,
$\rho > 0$) is a central configuration for positive masses $m$ iff
$\rho = \mathrm{eulerCollinearRatio}\, m\, hm$. -/
theorem isCentralConfig_collinear_triple_iff_eq_eulerCollinearRatio {m : Fin 3 → ℝ}
    (hm : ∀ a : Fin 3, 0 < m a) (c : E) {u : E} (hu : u ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    IsCentralConfig m ![c, c + u, c + (1 + ρ) • u] ↔ ρ = eulerCollinearRatio m hm := by
  rw [isCentralConfig_collinear_triple_iff_eulerQuinticEval hm c hu hρ,
    eq_eulerCollinearRatio_iff hm, and_iff_right hρ]

/-- **Euler's unequal-mass collinear central-configuration characterization**: for $G > 0$,
strictly positive masses $m : \mathrm{Fin}\, 3 \to \mathbb{R}$, $c \in E$, $u \ne 0$, and
$\rho > 0$, the ordered collinear configuration $![c, c + u, c + (1 + \rho) u]$ is a central
configuration for $G \cdot m$ if and only if $\rho = \mathrm{eulerCollinearRatio}\, m\, hm$. -/
theorem isCentralConfig_smul_collinear_triple_iff_eq_eulerCollinearRatio {G : ℝ} (hG : 0 < G)
    {m : Fin 3 → ℝ} (hm : ∀ a : Fin 3, 0 < m a) (c : E) {u : E} (hu : u ≠ 0) {ρ : ℝ}
    (hρ : 0 < ρ) :
    IsCentralConfig (G • m) ![c, c + u, c + (1 + ρ) • u] ↔ ρ = eulerCollinearRatio m hm := by
  rw [isCentralConfig_smul_mass_iff hG.ne',
    isCentralConfig_collinear_triple_iff_eq_eulerCollinearRatio hm c hu hρ]

/-- Euler's collinear configuration $![c, c + u, c + (1 + \rho) u]$ with
$\rho = \mathrm{eulerCollinearRatio}\, m\, hm$ satisfies `Dynamics.IsCentralConfigWith` for
$G \cdot m$ with multiplier `Papers.arxiv_2207_02582.eulerCollinearMultiplier G m hm u`. -/
theorem isCentralConfigWith_smul_collinear_triple {G : ℝ} (hG : 0 < G) {m : Fin 3 → ℝ}
    (hm : ∀ a : Fin 3, 0 < m a) (c : E) {u : E} (hu : u ≠ 0) :
    let ρ := eulerCollinearRatio m hm
    IsCentralConfigWith (G • m) ![c, c + u, c + (1 + ρ) • u]
      (eulerCollinearMultiplier G m hm u) := by
  dsimp only
  set ρ := eulerCollinearRatio m hm
  set q₀ : Fin 3 → E := ![c, c + u, c + (1 + ρ) • u]
  have hρ : 0 < ρ := eulerCollinearRatio_pos hm
  have h1ρ : 0 < 1 + ρ := by linarith
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hM_pos : 0 < totalMass m := totalMass_pos (by decide) hm
  obtain ⟨lam, hcc⟩ := isCentralConfig_iff.mp
    ((isCentralConfig_smul_collinear_triple_iff_eq_eulerCollinearRatio hG hm c hu hρ).mpr rfl)
  suffices hlam_eq : lam = eulerCollinearMultiplier G m hm u by
    rwa [← hlam_eq]
  have hbary : barycenter (G • m) q₀ = c + ((m 1 + m 2 * (1 + ρ)) / totalMass m) • u := by
    have hM_sum : totalMass m = m 0 + m 1 + m 2 := by rw [totalMass_def, Fin.sum_univ_three]
    rw [barycenter_smul_mass hG.ne', barycenter_def, Fin.sum_univ_three]
    have hsum : m 0 • q₀ 0 + m 1 • q₀ 1 + m 2 • q₀ 2 =
        totalMass m • c + (m 1 + m 2 * (1 + ρ)) • u := by
      rw [hM_sum]; dsimp [q₀]; module
    change (totalMass m)⁻¹ • (m 0 • q₀ 0 + m 1 • q₀ 1 + m 2 • q₀ 2) = _
    rw [hsum, smul_add, inv_smul_smul₀ hM_pos.ne', smul_smul, div_eq_inv_mul]
  have h01 : ‖q₀ 0 - q₀ 1‖ = ‖u‖ := by
    rw [show q₀ 0 - q₀ 1 = -u by dsimp [q₀]; abel, norm_neg]
  have h02 : ‖q₀ 0 - q₀ 2‖ = (1 + ρ) * ‖u‖ := by
    rw [show q₀ 0 - q₀ 2 = -((1 + ρ) • u) by dsimp [q₀]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg h1ρ.le]
  have hgrad0 : newtonianGrad (G • m) q₀ 0 =
      (G * (m 1 + m 2 / (1 + ρ) ^ 2) / ‖u‖ ^ 3) • u := by
    rw [newtonianGrad_smul_mass, Pi.smul_apply, newtonianGrad_apply_eq_sum_univ,
      Fin.sum_univ_three, sub_self, smul_zero, zero_add, h01, h02]
    have hsub1 : q₀ 1 - q₀ 0 = u := by dsimp [q₀]; abel
    have hsub2 : q₀ 2 - q₀ 0 = (1 + ρ) • u := by dsimp [q₀]; abel
    rw [hsub1, hsub2]
    have hcoef : G * (m 1 / ‖u‖ ^ 3 + m 2 / ((1 + ρ) * ‖u‖) ^ 3 * (1 + ρ)) =
        G * (m 1 + m 2 / (1 + ρ) ^ 2) / ‖u‖ ^ 3 := by
      field_simp [hu_pos.ne', h1ρ.ne']
    calc G • ((m 1 / ‖u‖ ^ 3) • u + (m 2 / ((1 + ρ) * ‖u‖) ^ 3) • (1 + ρ) • u)
        = (G * (m 1 / ‖u‖ ^ 3 + m 2 / ((1 + ρ) * ‖u‖) ^ 3 * (1 + ρ))) • u := by module
      _ = (G * (m 1 + m 2 / (1 + ρ) ^ 2) / ‖u‖ ^ 3) • u := by rw [hcoef]
  have heq0 := hcc.eq_zero 0
  rw [hgrad0, hbary, show q₀ 0 - (c + ((m 1 + m 2 * (1 + ρ)) / totalMass m) • u) =
      -(((m 1 + m 2 * (1 + ρ)) / totalMass m) • u) by dsimp [q₀]; abel] at heq0
  have hcomb :
      (G * (m 1 + m 2 / (1 + ρ) ^ 2) / ‖u‖ ^ 3 -
        lam * ((m 1 + m 2 * (1 + ρ)) / totalMass m)) • u = 0 := by
    rw [← heq0]; module
  have hscalar := sub_eq_zero.mp ((smul_eq_zero.mp hcomb).resolve_right hu)
  have hden : 0 < m 1 + m 2 * (1 + ρ) := by have := hm 1; have := hm 2; positivity
  rw [eulerCollinearMultiplier_def]
  change lam = G * totalMass m * (m 1 + m 2 / (1 + ρ) ^ 2) / ((m 1 + m 2 * (1 + ρ)) * ‖u‖ ^ 3)
  exact eq_div_of_mul_eq (mul_pos hden (pow_pos hu_pos 3)).ne' (by
    field_simp [hM_pos.ne', hu_pos.ne', h1ρ.ne'] at hscalar ⊢
    linarith)

/-- Euler's unequal-mass collinear dropped trajectory releasing
$q_0 = ![c, c + u, c + (1 + \rho) u]$ ($\rho = \mathrm{eulerCollinearRatio}\, m\, hm$) from rest
under gravitational constant $G$. -/
noncomputable def eulerCollinearDroppedOrbit (G : ℝ) (m : Fin 3 → ℝ) (hm : ∀ a : Fin 3, 0 < m a)
    (c u : E) : ℝ → Fin 3 → E :=
  let ρ := eulerCollinearRatio m hm
  freeFallOrbit (G • m) ![c, c + u, c + (1 + ρ) • u] (eulerCollinearMultiplier G m hm u)

lemma eulerCollinearDroppedOrbit_def (G : ℝ) (m : Fin 3 → ℝ) (hm : ∀ a : Fin 3, 0 < m a)
    (c u : E) :
    eulerCollinearDroppedOrbit G m hm c u =
      freeFallOrbit (G • m) ![c, c + u, c + (1 + eulerCollinearRatio m hm) • u]
        (eulerCollinearMultiplier G m hm u) := by rfl

@[simp, grind =]
lemma eulerCollinearDroppedOrbit_apply (G : ℝ) (m : Fin 3 → ℝ) (hm : ∀ a : Fin 3, 0 < m a)
    (c u : E) (t : ℝ) (a : Fin 3) :
    eulerCollinearDroppedOrbit G m hm c u t a =
      let q₀ : Fin 3 → E := ![c, c + u, c + (1 + eulerCollinearRatio m hm) • u]
      barycenter (G • m) q₀ +
        freeFallScale (eulerCollinearMultiplier G m hm u) t • (q₀ a - barycenter (G • m) q₀) := by
  rw [eulerCollinearDroppedOrbit_def, freeFallOrbit_apply]

/-- **Euler's unequal-mass dropped collinear collapse theorem**: for $G > 0$, arbitrary strictly
positive masses $m : \mathrm{Fin}\, 3 \to \mathbb{R}$, $c \in E$, and $u \ne 0$, setting
$\rho = \mathrm{eulerCollinearRatio}\, m\, hm$ and $q_0 = ![c, c + u, c + (1 + \rho) u]$, the
trajectory $q = \mathrm{eulerCollinearDroppedOrbit}\, G\, m\, hm\, c\, u$ satisfies $q(0) = q_0$,
solves the gravitational dropped three-body problem on $(-T_c, T_c)$ with
$T_c = \mathrm{eulerCollinearCollapseTime}\, G\, m\, hm\, u > 0$, maintains the exact collinear
ratio $q_2(t) - q_1(t) = \rho (q_1(t) - q_0(t))$ with $q_1(t) - q_0(t) \ne 0$ at every
$t \in (-T_c, T_c)$, and collapses to triple collision at `Dynamics.barycenter m q₀` as
$t \to T_c^-$. -/
theorem euler_dropped_unequal_mass_collinear_collapse {G : ℝ} (hG : 0 < G) {m : Fin 3 → ℝ}
    (hm : ∀ a : Fin 3, 0 < m a) (c : E) {u : E} (hu : u ≠ 0) :
    let ρ := eulerCollinearRatio m hm
    let q₀ : Fin 3 → E := ![c, c + u, c + (1 + ρ) • u]
    let T_c := eulerCollinearCollapseTime G m hm u
    let q := eulerCollinearDroppedOrbit G m hm c u
    0 < T_c ∧ q 0 = q₀ ∧ IsGravitationalDroppedOn G m q (Set.Ioo (-T_c) T_c) ∧
      (∀ t ∈ Set.Ioo (-T_c) T_c,
        q t 1 - q t 0 ≠ 0 ∧ q t 2 - q t 1 = ρ • (q t 1 - q t 0)) ∧
      ∀ a : Fin 3, Filter.Tendsto (fun t ↦ q t a)
        (nhdsWithin T_c (Set.Iio T_c)) (nhds (barycenter m q₀)) := by
  dsimp only
  have hlam : 0 < eulerCollinearMultiplier G m hm u := eulerCollinearMultiplier_pos hG hm hu
  have hTc : 0 < eulerCollinearCollapseTime G m hm u := eulerCollinearCollapseTime_pos hG hm hu
  have hcc := isCentralConfigWith_smul_collinear_triple hG hm c hu
  refine ⟨hTc, ?_, ?_, ?_, ?_⟩
  · rw [eulerCollinearDroppedOrbit_def]
    exact freeFallOrbit_zero hlam
  · rw [isGravitationalDroppedOn_iff, eulerCollinearDroppedOrbit_def,
      eulerCollinearCollapseTime_def, isGravitationalSolOn_iff_isNewtonianSolutionOn]
    exact ⟨isNewtonianSolutionOn_freeFallOrbit hcc hlam,
      ⟨neg_lt_zero.mpr (freeFallCollisionTime_pos hlam), freeFallCollisionTime_pos hlam⟩,
      fun a ↦ deriv_freeFallOrbit_zero hlam a⟩
  · intro t ht
    rw [eulerCollinearCollapseTime_def] at ht
    have hr_pos : 0 < freeFallScale (eulerCollinearMultiplier G m hm u) t :=
      freeFallScale_pos hlam ht
    have hsub10 : eulerCollinearDroppedOrbit G m hm c u t 1 -
        eulerCollinearDroppedOrbit G m hm c u t 0 =
        freeFallScale (eulerCollinearMultiplier G m hm u) t • u := by
      rw [eulerCollinearDroppedOrbit_def, freeFallOrbit_def, homotheticMotion_apply_sub]
      simp
    have hsub21 : eulerCollinearDroppedOrbit G m hm c u t 2 -
        eulerCollinearDroppedOrbit G m hm c u t 1 =
        freeFallScale (eulerCollinearMultiplier G m hm u) t • (eulerCollinearRatio m hm • u) := by
      rw [eulerCollinearDroppedOrbit_def, freeFallOrbit_def, homotheticMotion_apply_sub]
      congr 1
      dsimp only [Matrix.cons_val]
      module
    refine ⟨?_, ?_⟩
    · rw [hsub10]
      exact smul_ne_zero hr_pos.ne' hu
    · rw [hsub21, hsub10, smul_comm]
  · intro a
    rw [eulerCollinearDroppedOrbit_def, eulerCollinearCollapseTime_def,
      ← barycenter_smul_mass hG.ne' m]
    exact tendsto_freeFallOrbit_collisionTime hlam a

end CollinearOrbit

end UnequalMassQuintic

end EulerCollinearCollapse

end Papers.arxiv_2207_02582
