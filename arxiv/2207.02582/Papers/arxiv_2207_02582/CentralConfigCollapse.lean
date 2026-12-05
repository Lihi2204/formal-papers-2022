module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Richard Montgomery, "Dropping Bodies",
arXiv:2207.02582 (v1), https://arxiv.org/abs/2207.02582. Original paper copyright (c) 2022
Richard Montgomery, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Dynamics.NBody.ShapeSpace
public import Papers.arxiv_2207_02582.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Dynamical Central-Configuration Characterization and Similarity Invariance

Formalization of the general $N$-body central-configuration discussion in Section 1 ("History",
`lines 246–250`) of Richard Montgomery, *Dropping Bodies* (`arXiv:2207.02582v1`,
`Try4.tex`):

- **Similarity invariance of central configurations**: invariance of
  `Dynamics.IsCentralConfig` under affine isometric equivalences
  (`Papers.arxiv_2207_02582.isCentralConfig_comp_affineIsometryEquiv_iff`), nonzero scalings
  (`Papers.arxiv_2207_02582.isCentralConfig_smul_ne_zero_iff`), and general Euclidean
  similarities (`Papers.arxiv_2207_02582.isCentralConfig_similarity_iff`).
- **Dynamical dropped-collapse characterizations**: forward free-fall collapse of any $N$-body
  central configuration (`Papers.arxiv_2207_02582.dropped_centralConfig_collapse`), converse
  homothetic collapse characterization
  (`Papers.arxiv_2207_02582.isCentralConfig_of_homothetic_isGravitationalDroppedOn`,
  `Papers.arxiv_2207_02582.isCentralConfig_iff_exists_dropped_homothetic_collapse`), and converse
  and bidirectional planar shape-space collapse characterization
  (`Papers.arxiv_2207_02582.isCentralConfig_of_toShapeSpace_smul_isGravitationalDroppedOn`,
  `Papers.arxiv_2207_02582.isCentralConfig_iff_exists_dropped_shape_collapse`).

## Main declarations

- `Papers.arxiv_2207_02582.isCentralConfig_comp_affineIsometryEquiv_iff`,
  `Papers.arxiv_2207_02582.isCentralConfig_smul_ne_zero_iff`,
  `Papers.arxiv_2207_02582.isCentralConfig_similarity_iff`,
  `Papers.arxiv_2207_02582.dropped_centralConfig_collapse`,
  `Papers.arxiv_2207_02582.isCentralConfig_of_homothetic_isGravitationalDroppedOn`,
  `Papers.arxiv_2207_02582.isCentralConfig_iff_exists_dropped_homothetic_collapse`,
  `Papers.arxiv_2207_02582.isCentralConfig_of_toShapeSpace_smul_isGravitationalDroppedOn`,
  `Papers.arxiv_2207_02582.isCentralConfig_iff_exists_dropped_shape_collapse`.

## Source correspondence

From `Try4.tex` (`arXiv:2207.02582v1`):
- Section 1 (`lines 246–250`): dynamical definition and characterization of $N$-body central
  configurations via shape-preserving dropped total-collision collapse, and invariance under
  isometries, nonzero scaling, and similarities —
  `Papers.arxiv_2207_02582.dropped_centralConfig_collapse`,
  `Papers.arxiv_2207_02582.isCentralConfig_of_homothetic_isGravitationalDroppedOn`,
  `Papers.arxiv_2207_02582.isCentralConfig_iff_exists_dropped_homothetic_collapse`,
  `Papers.arxiv_2207_02582.isCentralConfig_of_toShapeSpace_smul_isGravitationalDroppedOn`,
  `Papers.arxiv_2207_02582.isCentralConfig_iff_exists_dropped_shape_collapse`,
  `Papers.arxiv_2207_02582.isCentralConfig_comp_affineIsometryEquiv_iff`,
  `Papers.arxiv_2207_02582.isCentralConfig_smul_ne_zero_iff`,
  `Papers.arxiv_2207_02582.isCentralConfig_similarity_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_02582

open Dynamics

open scoped InnerProductSpace Topology

/-! ### Section 1 — General $N$-body central configurations, dynamical characterizations,
and similarity invariance -/

section GeneralCentralConfigCollapse

/-- **Affine-isometry invariance of central configurations**: for nonzero total mass, applying any
affine isometric equivalence $R : E \simeq_{\mathrm{ai}} F$ preserves `Dynamics.IsCentralConfig`.
-/
theorem isCentralConfig_comp_affineIsometryEquiv_iff {N : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (R : E ≃ᵃⁱ[ℝ] F) {q : Fin N → E} :
    IsCentralConfig m (fun a ↦ R (q a)) ↔ IsCentralConfig m q := by
  rw [show (fun a ↦ R (q a)) = fun a ↦ (R.linearIsometryEquiv.toLinearIsometry ∘ q) a + R 0 from
    funext fun a ↦ by simpa [vadd_eq_add] using R.map_vadd (0 : E) (q a),
    isCentralConfig_add_const_iff hm (R 0),
    isCentralConfig_comp_linearIsometry_iff R.linearIsometryEquiv.toLinearIsometry]

/-- **Nonzero scaling invariance of central configurations**: scaling every body position by a
nonzero factor $r \ne 0$ preserves `Dynamics.IsCentralConfig`. -/
theorem isCentralConfig_smul_ne_zero_iff {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : Fin N → ℝ} {r : ℝ} (hr : r ≠ 0) {q : Fin N → E} :
    IsCentralConfig m (r • q) ↔ IsCentralConfig m q :=
  isCentralConfig_smul_iff hr

/-- **Similarity invariance of central configurations**: for nonzero total mass, applying any
affine isometric equivalence $R : E \simeq_{\mathrm{ai}} F$ followed by a nonzero scaling
$r \ne 0$ preserves `Dynamics.IsCentralConfig`. -/
theorem isCentralConfig_similarity_iff {N : ℕ} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {m : Fin N → ℝ}
    (hm : totalMass m ≠ 0) {r : ℝ} (hr : r ≠ 0) (R : E ≃ᵃⁱ[ℝ] F) {q : Fin N → E} :
    IsCentralConfig m (fun a ↦ r • R (q a)) ↔ IsCentralConfig m q := by
  rw [show (fun a ↦ r • R (q a)) = r • fun a ↦ R (q a) from rfl,
    isCentralConfig_smul_iff hr, isCentralConfig_comp_affineIsometryEquiv_iff hm R]

/-- **$N$-body dropped central-configuration collapse**: in any real inner-product space $E$, for
$G > 0$, $N \ge 2$ strictly positive masses $m$, and any central configuration $q_0$ for $m$,
releasing $q_0$ from rest produces a gravitational dropped solution on $(-T_c, T_c)$ ($T_c > 0$)
whose pairwise distances scale homothetically by a single positive factor $r(t) > 0$ until total
collision at `Dynamics.barycenter m q₀` as $t \to T_c^-$. -/
theorem dropped_centralConfig_collapse {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : ℝ} (hG : 0 < G) (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ a : Fin N, 0 < m a) {q₀ : Fin N → E} (hq₀ : IsCentralConfig m q₀) :
    ∃ (T_c : ℝ) (r : ℝ → ℝ) (q : ℝ → Fin N → E),
      0 < T_c ∧ q 0 = q₀ ∧ IsGravitationalDroppedOn G m q (Set.Ioo (-T_c) T_c) ∧
        (∀ t ∈ Set.Ioo (-T_c) T_c, 0 < r t ∧ ∀ a b : Fin N, ‖q t a - q t b‖ = r t * ‖q₀ a - q₀ b‖) ∧
        ∀ a : Fin N, Filter.Tendsto (fun t ↦ q t a)
          (nhdsWithin T_c (Set.Iio T_c)) (nhds (barycenter m q₀)) := by
  obtain ⟨lam, hcc⟩ := isCentralConfig_iff.mp ((isCentralConfig_smul_mass_iff hG.ne').mpr hq₀)
  have hmG : ∀ a : Fin N, 0 < (G • m) a := fun a ↦ mul_pos hG (hm a)
  have hlam : 0 < lam := hcc.lam_pos hmG hN
  have hTc : 0 < freeFallCollisionTime lam := freeFallCollisionTime_pos hlam
  refine ⟨freeFallCollisionTime lam, freeFallScale lam, freeFallOrbit (G • m) q₀ lam, hTc,
    freeFallOrbit_zero hlam, ?_, ?_, ?_⟩
  · rw [isGravitationalDroppedOn_iff, isGravitationalSolOn_iff_isNewtonianSolutionOn]
    exact ⟨isNewtonianSolutionOn_freeFallOrbit hcc hlam, ⟨neg_lt_zero.mpr hTc, hTc⟩,
      fun a ↦ deriv_freeFallOrbit_zero hlam a⟩
  · exact fun t ht ↦ ⟨freeFallScale_pos hlam ht, fun a b ↦ norm_sub_freeFallOrbit hlam ht a b⟩
  · intro a
    rw [← barycenter_smul_mass hG.ne' m q₀]
    exact tendsto_freeFallOrbit_collisionTime hlam a

private lemma isNewtonianSolutionOn_congr_open {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : Fin N → ℝ} {q₁ q₂ : ℝ → Fin N → E} {I : Set ℝ} (hI : IsOpen I)
    (hq₁ : IsNewtonianSolutionOn m q₁ I) (heq : ∀ t ∈ I, q₁ t = q₂ t) :
    IsNewtonianSolutionOn m q₂ I := by
  rw [isNewtonianSolutionOn_iff]
  intro t ht
  refine ⟨heq t ht ▸ hq₁.isCollisionFree ht, fun a ↦ ?_⟩
  have hev_pos : (fun s ↦ q₂ s a) =ᶠ[𝓝 t] fun s ↦ q₁ s a := by
    filter_upwards [hI.mem_nhds ht] with s hs using congr_fun (heq s hs).symm a
  have hev_vel : (fun s ↦ deriv (fun u ↦ q₂ u a) s) =ᶠ[𝓝 t]
      fun s ↦ deriv (fun u ↦ q₁ u a) s := by
    filter_upwards [hI.mem_nhds ht] with s hs
    have hev_s : (fun u ↦ q₂ u a) =ᶠ[𝓝 s] fun u ↦ q₁ u a := by
      filter_upwards [hI.mem_nhds hs] with u hu using congr_fun (heq u hu).symm a
    exact (((hq₁.differentiableAt hs a).hasDerivAt).congr_of_eventuallyEq hev_s).deriv
  exact ⟨(((hq₁.differentiableAt ht a).hasDerivAt).congr_of_eventuallyEq hev_pos).differentiableAt,
    heq t ht ▸ (hq₁.hasDerivAt_deriv ht a).congr_of_eventuallyEq hev_vel⟩

/-- **Converse homothetic dropped-solution theorem**: in any real inner-product space $E$, if
$G > 0$, $N \ge 2$ masses are strictly positive, $I \subseteq \mathbb{R}$ is open and
preconnected, and a gravitational dropped solution $q$ on $I$ starting from $q(0) = q_0$ evolves
by positive pairwise homotheties $q_a(t) - q_b(t) = r(t)(q_{0,a} - q_{0,b})$ ($r(t) > 0$) on $I$,
then $q_0$ is a central configuration for $m$. -/
theorem isCentralConfig_of_homothetic_isGravitationalDroppedOn {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ} (hG : 0 < G) (hN : 2 ≤ N)
    {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a) {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {q : ℝ → Fin N → E} {q₀ : Fin N → E} (hq0 : q 0 = q₀)
    (hq : IsGravitationalDroppedOn G m q I)
    (hhom : ∀ t ∈ I, ∃ r : ℝ, 0 < r ∧ ∀ a b : Fin N, q t a - q t b = r • (q₀ a - q₀ b)) :
    IsCentralConfig m q₀ := by
  have h0 : (0 : ℝ) ∈ I := hq.zero_mem
  have hq₀_cf : IsCollisionFree q₀ := hq0 ▸ hq.isGravitationalSolOn.isCollisionFree h0
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm
  let a₀ : Fin N := ⟨0, by omega⟩
  let b₀ : Fin N := ⟨1, by omega⟩
  let d₀ : E := q₀ a₀ - q₀ b₀
  have hd₀ : d₀ ≠ 0 := sub_ne_zero.mpr (hq₀_cf.ne (by simp [a₀, b₀, Fin.ext_iff]))
  let L : E →L[ℝ] ℝ := (‖d₀‖ ^ 2)⁻¹ • innerSL ℝ d₀
  have hLd₀ : L d₀ = 1 := by
    simp [L, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd₀))]
  let φ : ℝ → ℝ := fun t ↦ L (q t a₀ - q t b₀)
  have hφ_spec : ∀ t ∈ I, 0 < φ t ∧ ∀ a b : Fin N, q t a - q t b = φ t • (q₀ a - q₀ b) := by
    intro t ht
    obtain ⟨r, hr_pos, hr_sub⟩ := hhom t ht
    have hφ_eq : φ t = r := by
      dsimp only [φ]; rw [hr_sub a₀ b₀, map_smul, smul_eq_mul, hLd₀, mul_one]
    exact ⟨hφ_eq ▸ hr_pos, fun a b ↦ hφ_eq.symm ▸ hr_sub a b⟩
  have hφ_diff : ∀ t ∈ I, DifferentiableAt ℝ φ t := fun t ht ↦
    (L.hasFDerivAt.comp_hasDerivAt t
      (((hq.isGravitationalSolOn.differentiableAt ht a₀).hasDerivAt).sub
        ((hq.isGravitationalSolOn.differentiableAt ht b₀).hasDerivAt))).differentiableAt
  have hq_eq : ∀ t ∈ I, q t = homotheticMotion (barycenter (G • m) q₀) q₀ φ t := by
    intro t ht
    have hbar : barycenter m (q t) = barycenter m q₀ := by
      have hbG := barycenter_congr_of_isNewtonianSolutionOn_of_isBrakeAt hI_open hI_conn
        hq.isGravitationalSolOn.isNewtonianSolutionOn h0 hq.isBrakeAt_zero ht h0
      rwa [barycenter_smul_mass hG.ne', barycenter_smul_mass hG.ne', hq0] at hbG
    ext a
    rw [homotheticMotion_apply, barycenter_smul_mass hG.ne']
    have hsum : totalMass m • (q t a - barycenter m q₀) =
        totalMass m • (φ t • (q₀ a - barycenter m q₀)) := by
      calc totalMass m • (q t a - barycenter m q₀)
          = ∑ j, m j • (q t a - q t j) := by rw [← hbar, totalMass_smul_sub_barycenter hM]
        _ = ∑ j, φ t • (m j • (q₀ a - q₀ j)) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [(hφ_spec t ht).2 a j, smul_comm]
        _ = φ t • (totalMass m • (q₀ a - barycenter m q₀)) := by
            rw [← Finset.smul_sum, ← totalMass_smul_sub_barycenter hM]
        _ = totalMass m • (φ t • (q₀ a - barycenter m q₀)) := smul_comm _ _ _
    have hsub : q t a - barycenter m q₀ = φ t • (q₀ a - barycenter m q₀) := by
      simpa [inv_smul_smul₀ hM] using congr_arg ((totalMass m)⁻¹ • ·) hsum
    rw [← hsub]; abel
  have hsol_hom : IsNewtonianSolutionOn (G • m)
      (homotheticMotion (barycenter (G • m) q₀) q₀ φ) I :=
    isNewtonianSolutionOn_congr_open hI_open hq.isGravitationalSolOn.isNewtonianSolutionOn hq_eq
  obtain ⟨lam, hcc, _⟩ :=
    exists_isCentralConfigWith_and_kepler_of_isNewtonianSolutionOn_homotheticMotion hN hq₀_cf
      ⟨0, h0⟩ hI_open (fun t ht ↦ (hφ_spec t ht).1) hφ_diff hsol_hom
  exact (isCentralConfig_smul_mass_iff hG.ne').mp hcc.isCentralConfig

/-- **Dynamical homothetic-collapse characterization of central configurations**: in any real
inner-product space $E$ with $G > 0$ and $N \ge 2$ strictly positive masses $m$, a configuration
$q_0$ is a central configuration for $m$ if and only if releasing $q_0$ from rest produces a
gravitational dropped solution on $(-T_c, T_c)$ ($T_c > 0$) that scales homothetically by a
positive factor $r(t) > 0$ and collapses to total collision at `Dynamics.barycenter m q₀` as
$t \to T_c^-$. -/
theorem isCentralConfig_iff_exists_dropped_homothetic_collapse {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ} (hG : 0 < G) (hN : 2 ≤ N)
    {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a) {q₀ : Fin N → E} :
    IsCentralConfig m q₀ ↔
      ∃ (T_c : ℝ) (r : ℝ → ℝ) (q : ℝ → Fin N → E),
        0 < T_c ∧ q 0 = q₀ ∧ IsGravitationalDroppedOn G m q (Set.Ioo (-T_c) T_c) ∧
          (∀ t ∈ Set.Ioo (-T_c) T_c, 0 < r t ∧ ∀ a b : Fin N, q t a - q t b = r t • (q₀ a - q₀ b)) ∧
          ∀ a : Fin N, Filter.Tendsto (fun t ↦ q t a)
            (nhdsWithin T_c (Set.Iio T_c)) (nhds (barycenter m q₀)) := by
  constructor
  · intro hq₀
    obtain ⟨lam, hcc⟩ := isCentralConfig_iff.mp ((isCentralConfig_smul_mass_iff hG.ne').mpr hq₀)
    have hmG : ∀ a : Fin N, 0 < (G • m) a := fun a ↦ mul_pos hG (hm a)
    have hlam : 0 < lam := hcc.lam_pos hmG hN
    have hTc : 0 < freeFallCollisionTime lam := freeFallCollisionTime_pos hlam
    refine ⟨freeFallCollisionTime lam, freeFallScale lam, freeFallOrbit (G • m) q₀ lam, hTc,
      freeFallOrbit_zero hlam, ?_, ?_, ?_⟩
    · rw [isGravitationalDroppedOn_iff, isGravitationalSolOn_iff_isNewtonianSolutionOn]
      exact ⟨isNewtonianSolutionOn_freeFallOrbit hcc hlam, ⟨neg_lt_zero.mpr hTc, hTc⟩,
        fun a ↦ deriv_freeFallOrbit_zero hlam a⟩
    · refine fun t ht ↦ ⟨freeFallScale_pos hlam ht, fun a b ↦ ?_⟩
      rw [freeFallOrbit_def, homotheticMotion_apply_sub]
    · intro a
      rw [← barycenter_smul_mass hG.ne' m q₀]
      exact tendsto_freeFallOrbit_collisionTime hlam a
  · rintro ⟨T_c, r, q, _, hq0, hq, hhom, _⟩
    exact isCentralConfig_of_homothetic_isGravitationalDroppedOn hG hN hm isOpen_Ioo
      isPreconnected_Ioo hq0 hq fun t ht ↦ ⟨r t, (hhom t ht).1, (hhom t ht).2⟩

/-- **Converse planar shape-preserving dropped-solution theorem**: on any oriented
two-dimensional real inner-product space $(E, o)$, if $G > 0$, $N \ge 2$ masses are strictly
positive, $I \subseteq \mathbb{R}$ is open and preconnected, and a gravitational dropped solution
$q$ on $I$ starting from $q(0) = q_0$ maintains the planar shape of $q_0$ up to positive scaling
(`toShapeSpace o (q t) = toShapeSpace o (r • q₀)` with $r > 0$) throughout $I$, then $q_0$ is a
central configuration for $m$. -/
theorem isCentralConfig_of_toShapeSpace_smul_isGravitationalDroppedOn {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) {G : ℝ} (hG : 0 < G) (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ a : Fin N, 0 < m a) {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    {q : ℝ → Fin N → E} {q₀ : Fin N → E} (hq0 : q 0 = q₀)
    (hq : IsGravitationalDroppedOn G m q I)
    (hshape : ∀ t ∈ I, ∃ r : ℝ, 0 < r ∧ toShapeSpace o (q t) = toShapeSpace o (r • q₀)) :
    IsCentralConfig m q₀ := by
  have h0 : (0 : ℝ) ∈ I := hq.zero_mem
  have hq₀_cf : IsCollisionFree q₀ := hq0 ▸ hq.isGravitationalSolOn.isCollisionFree h0
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm
  let c₀ : E := barycenter m q₀
  let q0' : Fin N → E := fun a ↦ q₀ a - c₀
  let J : E ≃ₗᵢ[ℝ] E := o.rightAngleRotation
  have hex_k₀ : ∃ k₀ : Fin N, q0' k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hq₀_cf.ne (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩)
      ((sub_eq_zero.mp (hall ⟨0, by omega⟩)).trans (sub_eq_zero.mp (hall ⟨1, by omega⟩)).symm)
  obtain ⟨k₀, hk₀⟩ := hex_k₀
  let w₀ : E := q0' k₀
  have hw₀_sq : ‖w₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk₀)
  let L₁ : E →L[ℝ] ℝ := (‖w₀‖ ^ 2)⁻¹ • innerSL ℝ w₀
  let L₂ : E →L[ℝ] ℝ := (‖w₀‖ ^ 2)⁻¹ • innerSL ℝ (J w₀)
  have hL₁_w : L₁ w₀ = 1 := by simp [L₁, inv_mul_cancel₀ hw₀_sq]
  have hL₁_Jw : L₁ (J w₀) = 0 := by simp [L₁, J, o.inner_rightAngleRotation_right]
  have hL₂_w : L₂ w₀ = 0 := by simp [L₂, J, o.inner_rightAngleRotation_self]
  have hL₂_Jw : L₂ (J w₀) = 1 := by
    simp [L₂, J, inv_mul_cancel₀ hw₀_sq]
  let α : ℝ → ℝ := fun t ↦ L₁ (q t k₀ - c₀)
  let β : ℝ → ℝ := fun t ↦ L₂ (q t k₀ - c₀)
  have hα0 : α 0 = 1 := by dsimp only [α]; rw [hq0]; exact hL₁_w
  have hβ0 : β 0 = 0 := by dsimp only [β]; rw [hq0]; exact hL₂_w
  have hpolar : ∀ t ∈ I, 0 < α t * α t + β t * β t ∧
      ∀ a : Fin N, q t a = c₀ + α t • q0' a + β t • J (q0' a) := by
    intro t ht
    have hbar : barycenter m (q t) = c₀ := by
      have hbG := barycenter_congr_of_isNewtonianSolutionOn_of_isBrakeAt hI_open hI_conn
        hq.isGravitationalSolOn.isNewtonianSolutionOn h0 hq.isBrakeAt_zero ht h0
      rwa [barycenter_smul_mass hG.ne', barycenter_smul_mass hG.ne', hq0] at hbG
    obtain ⟨r, hr_pos, hts⟩ := hshape t ht
    obtain ⟨θ, hrot⟩ := (orientedCongruent_iff_exists_rotation_sub_barycenter hM).mp
      (toShapeSpace_eq_iff.mp hts.symm)
    have hsub : ∀ a : Fin N,
        q t a - c₀ = (r * Real.Angle.cos θ) • q0' a + (r * Real.Angle.sin θ) • J (q0' a) := by
      intro a
      have ha := hrot a
      rw [hbar, barycenter_smul, Pi.smul_apply, ← smul_sub, map_smul, o.rotation_apply,
        smul_add, smul_smul, smul_smul] at ha
      rw [ha]; abel
    have hα_eq : α t = r * Real.Angle.cos θ := by
      dsimp only [α]; rw [hsub k₀, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hL₁_w, hL₁_Jw, mul_one, mul_zero, add_zero]
    have hβ_eq : β t = r * Real.Angle.sin θ := by
      dsimp only [β]; rw [hsub k₀, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hL₂_w, hL₂_Jw, mul_zero, mul_one, zero_add]
    refine ⟨?_, fun a ↦ ?_⟩
    · have hsq : α t * α t + β t * β t = r ^ 2 * (Real.Angle.cos θ ^ 2 + Real.Angle.sin θ ^ 2) := by
        rw [hα_eq, hβ_eq]; ring
      rw [hsq, Real.Angle.cos_sq_add_sin_sq, mul_one]
      exact pow_pos hr_pos 2
    · have ha := hsub a
      rw [← hα_eq, ← hβ_eq] at ha
      rw [show q t a = c₀ + (q t a - c₀) by abel, ha]; abel
  have hα_diff : ∀ t ∈ I, DifferentiableAt ℝ α t := fun t ht ↦
    (L₁.hasFDerivAt.comp_hasDerivAt t
      (((hq.isGravitationalSolOn.differentiableAt ht k₀).hasDerivAt).sub_const c₀)).differentiableAt
  have hβ_diff : ∀ t ∈ I, DifferentiableAt ℝ β t := fun t ht ↦
    (L₂.hasFDerivAt.comp_hasDerivAt t
      (((hq.isGravitationalSolOn.differentiableAt ht k₀).hasDerivAt).sub_const c₀)).differentiableAt
  have hW : ∀ t ∈ I, α t * deriv β t - β t * deriv α t = 0 := by
    intro t ht
    have hvel : deriv q t = deriv α t • q0' + deriv β t • (J ∘ q0') := by
      ext a
      rw [hq.isGravitationalSolOn.deriv_apply ht a]
      have hev : (fun s ↦ q s a) =ᶠ[𝓝 t] fun s ↦ c₀ + (α s • q0' a + β s • J (q0' a)) := by
        filter_upwards [hI_open.mem_nhds ht] with s hs
        rw [(hpolar s hs).2 a, add_assoc]
      have hd : HasDerivAt (fun s ↦ c₀ + (α s • q0' a + β s • J (q0' a)))
          (deriv α t • q0' a + deriv β t • J (q0' a)) t := by
        simpa using (hasDerivAt_const t c₀).fun_add
          ((((hα_diff t ht).hasDerivAt).smul_const (q0' a)).fun_add
            (((hβ_diff t ht).hasDerivAt).smul_const (J (q0' a))))
      exact (hd.congr_of_eventuallyEq hev).deriv
    have hlinG := sum_smul_deriv_eq_zero_of_isNewtonianSolutionOn_of_isBrakeAt hI_open hI_conn h0
      hq.isGravitationalSolOn.isNewtonianSolutionOn hq.isBrakeAt_zero ht
    have hlin_smul : (∑ a, (G • m) a • deriv q t a) = G • ∑ a, m a • deriv q t a := by
      simp [Finset.smul_sum, mul_smul]
    have hlin : ∑ a, m a • deriv q t a = 0 :=
      (smul_eq_zero.mp (hlin_smul ▸ hlinG)).resolve_left hG.ne'
    have hpamG := planarAngularMomentum_eq_zero_of_isNewtonianSolutionOn_of_isBrakeAt o hI_open
      hI_conn h0 hq.isGravitationalSolOn.isNewtonianSolutionOn hq.isBrakeAt_zero ht
    have hpam_smul : planarAngularMomentum o (G • m) (q t) (deriv q t) =
        G * planarAngularMomentum o m (q t) (deriv q t) := by
      simp [planarAngularMomentum_def, Finset.mul_sum, mul_assoc]
    have hpam : planarAngularMomentum o m (q t) (deriv q t) = 0 :=
      (mul_eq_zero.mp (hpam_smul ▸ hpamG)).resolve_left hG.ne'
    have hpam_c₀ : planarAngularMomentum o m (fun _ ↦ c₀) (deriv q t) = 0 := by
      rw [planarAngularMomentum_eq_massInner, massInner_def]
      have hsum : (∑ a, m a * ⟪J c₀, deriv q t a⟫_ℝ) = ⟪J c₀, ∑ a, m a • deriv q t a⟫_ℝ := by
        rw [inner_sum]
        exact Finset.sum_congr rfl fun a _ ↦ (real_inner_smul_right (J c₀) (deriv q t a) (m a)).symm
      rw [Function.comp_def, hsum, hlin, inner_zero_right]
    have hqt_split : q t = (fun _ ↦ c₀) + (α t • q0' + β t • (J ∘ q0')) := by
      ext a; simp [(hpolar t ht).2 a, add_assoc]
    rw [hqt_split, planarAngularMomentum_add_left, hpam_c₀, zero_add, hvel] at hpam
    simp only [planarAngularMomentum_add_left, planarAngularMomentum_add_right,
      planarAngularMomentum_smul_left, planarAngularMomentum_smul_right,
      planarAngularMomentum_self, mul_zero, add_zero, zero_add] at hpam
    have hpam_uv : planarAngularMomentum o m q0' (J ∘ q0') = massNormSq m q0' := by
      rw [planarAngularMomentum_eq_massInner, ← massNormSq_def, massNormSq_eq_sum,
        massNormSq_eq_sum]
      simp
    have hpam_vu : planarAngularMomentum o m (J ∘ q0') q0' = -massNormSq m q0' := by
      rw [planarAngularMomentum_eq_massInner,
        show o.rightAngleRotation ∘ (J ∘ q0') = -q0' from
          funext fun a ↦ o.rightAngleRotation_rightAngleRotation (q0' a),
        massInner_neg_left, ← massNormSq_def]
    rw [hpam_uv, hpam_vu] at hpam
    have hmul : (α t * deriv β t - β t * deriv α t) * massNormSq m q0' = 0 := by
      linear_combination hpam
    exact (mul_eq_zero.mp hmul).resolve_right (massNormSq_recenter_pos hm hN hq₀_cf).ne'
  let S : ℝ → ℝ := fun t ↦ α t * α t + β t * β t
  have hd_quot : ∀ t ∈ I, HasDerivAt (fun s ↦ β s * β s / S s) 0 t := by
    intro t ht
    have hα := (hα_diff t ht).hasDerivAt
    have hβ := (hβ_diff t ht).hasDerivAt
    refine ((hβ.fun_mul hβ).fun_div ((hα.fun_mul hα).fun_add (hβ.fun_mul hβ))
      (hpolar t ht).1.ne').congr_deriv ?_
    rw [div_eq_zero_iff]
    exact Or.inl (by linear_combination 2 * α t * β t * hW t ht)
  have hβ_zero : ∀ t ∈ I, β t = 0 := by
    intro t ht
    have hconst := hI_open.is_const_of_deriv_eq_zero hI_conn
      (fun τ hτ ↦ (hd_quot τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hd_quot τ hτ).deriv) ht h0
    rw [hβ0, zero_mul, zero_div] at hconst
    exact mul_self_eq_zero.mp ((div_eq_zero_iff.mp hconst).resolve_right (hpolar t ht).1.ne')
  have hα_ne : ∀ t ∈ I, α t ≠ 0 := fun t ht hα_z ↦
    (hpolar t ht).1.ne' (by simp [hα_z, hβ_zero t ht])
  have hα_cont : ContinuousOn α I := fun t ht ↦ (hα_diff t ht).continuousAt.continuousWithinAt
  have hα_pos : ∀ t ∈ I, 0 < α t := by
    intro t ht
    by_contra hle
    push Not at hle
    have hmem : (0 : ℝ) ∈ α '' I :=
      hI_conn.intermediate_value ht h0 hα_cont ⟨hle, by rw [hα0]; norm_num⟩
    rcases hmem with ⟨s, hs, hs0⟩
    exact hα_ne s hs hs0
  refine isCentralConfig_of_homothetic_isGravitationalDroppedOn hG hN hm hI_open hI_conn hq0 hq
    fun t ht ↦ ⟨α t, hα_pos t ht, fun a b ↦ ?_⟩
  rw [(hpolar t ht).2 a, (hpolar t ht).2 b, hβ_zero t ht]
  simp only [zero_smul, add_zero]
  rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]

/-- **Dynamical planar shape-collapse characterization of central configurations**: on any oriented
two-dimensional real inner-product space $(E, o)$ with $G > 0$ and $N \ge 2$ strictly positive
masses $m$, a configuration $q_0$ is a central configuration for $m$ if and only if releasing $q_0$
from rest produces a gravitational dropped solution on $(-T_c, T_c)$ ($T_c > 0$) that maintains the
planar shape of $q_0$ up to positive scaling (`toShapeSpace o (q t) = toShapeSpace o (r • q₀)` with
$r > 0$) at every instant and collapses to total collision at `Dynamics.barycenter m q₀` as
$t \to T_c^-$. -/
theorem isCentralConfig_iff_exists_dropped_shape_collapse {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) {G : ℝ} (hG : 0 < G) (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ a : Fin N, 0 < m a) {q₀ : Fin N → E} :
    IsCentralConfig m q₀ ↔
      ∃ (T_c : ℝ) (q : ℝ → Fin N → E),
        0 < T_c ∧ q 0 = q₀ ∧ IsGravitationalDroppedOn G m q (Set.Ioo (-T_c) T_c) ∧
          (∀ t ∈ Set.Ioo (-T_c) T_c, ∃ r : ℝ, 0 < r ∧
            toShapeSpace o (q t) = toShapeSpace o (r • q₀)) ∧
          ∀ a : Fin N, Filter.Tendsto (fun t ↦ q t a)
            (nhdsWithin T_c (Set.Iio T_c)) (nhds (barycenter m q₀)) := by
  constructor
  · intro hq₀
    obtain ⟨T_c, r, q, hTc, hq0, hq, hhom, htend⟩ :=
      (isCentralConfig_iff_exists_dropped_homothetic_collapse hG hN hm).mp hq₀
    refine ⟨T_c, q, hTc, hq0, hq, fun t ht ↦ ⟨r t, (hhom t ht).1, ?_⟩, htend⟩
    let b₀ : Fin N := ⟨0, by omega⟩
    refine (toShapeSpace_eq_iff.mpr (orientedCongruent_iff.mpr
      ⟨0, q t b₀ - r t • q₀ b₀, fun a ↦ ?_⟩)).symm
    have hsub := (hhom t ht).2 a b₀
    rw [smul_sub] at hsub
    simp only [o.rotation_zero, LinearIsometryEquiv.coe_refl, id_eq, Pi.smul_apply]
    rw [show q t a = q t b₀ + (q t a - q t b₀) by abel, hsub]
    abel
  · rintro ⟨T_c, q, _, hq0, hq, hshape, _⟩
    exact isCentralConfig_of_toShapeSpace_smul_isGravitationalDroppedOn o hG hN hm isOpen_Ioo
      isPreconnected_Ioo hq0 hq hshape

end GeneralCentralConfigCollapse

end Papers.arxiv_2207_02582
