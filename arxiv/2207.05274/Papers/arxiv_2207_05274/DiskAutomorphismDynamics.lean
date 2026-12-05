module

public import Papers.arxiv_2207_05274.DiskAutomorphismMultiplier

import Papers.arxiv_2207_05274.LinearFractionalOrbits
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Dynamical Classification of Unit Disc Automorphisms (`arXiv:2207.05274v2`, Section 2)

This module proves **Proposition 2.4 (i)–(iv)** of Zhen Rong, *Hypercyclic and mixing composition
operators on $H^p$* (`arXiv:2207.05274v2`, Section 2), together with matrix-representative
invariance of the dynamical classification, the boundary fixed-point and orbit-limit corollary used
in the proof of Theorem 1.1 `(3) ⇒ (2)`, and concrete non-vacuity witnesses for the elliptic,
hyperbolic, and parabolic classes, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2207_05274.unitDiscAut_classification`:
  **Proposition 2.4 (i)–(iv)** classifying non-identity automorphisms `φ : TauCeti.unitDiscAut`
  into parabolic (unique fixed point on `𝕋`, forward and backward orbits converging to it),
  elliptic (at least one fixed point in `𝔻`), hyperbolic (two distinct fixed points on `𝕋` with
  north-south orbit dynamics), and excluding the loxodromic case.
* `Papers.arxiv_2207_05274.unitDiscAut_classification_invariant_of_eqOn_unitDisc`:
  invariance of the four dynamical classes across any `GL₂(ℂ)` matrix whose Möbius action agrees
  with `φ : TauCeti.unitDiscAut` on `Complex.UnitDisc`.
* `Papers.arxiv_2207_05274.exists_boundary_fixedPts_and_orbit_limits_of_no_disc_fixedPt`:
  if `φ : TauCeti.unitDiscAut` has no fixed point in `Complex.UnitDisc`, then `φ` has boundary
  fixed points `w₀, w₁ ∈ 𝕋` (possibly equal) such that
  `(TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n] z → w₀` on `𝕋 \ {w₁}` and
  `(TauCeti.unitDiscAut.unitDiscAutFormula φ⁻¹)^[n] z → w₁` on `𝕋 \ {w₀}`.
* `Papers.arxiv_2207_05274.exists_nonId_elliptic_unitDiscAut`,
  `Papers.arxiv_2207_05274.exists_nonId_hyperbolic_unitDiscAut`,
  `Papers.arxiv_2207_05274.exists_nonId_parabolic_unitDiscAut`:
  concrete non-vacuity witnesses showing non-identity `φ : TauCeti.unitDiscAut` exist in each of
  the three admissible dynamical classes.

## Source correspondence

In `main.tex` (Section 2):
* Proposition 2.4: `unitDiscAut_classification`.
* Boundary fixed points and orbit limits under `(3)` in the proof of Theorem 1.1:
  `exists_boundary_fixedPts_and_orbit_limits_of_no_disc_fixedPt`.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2207_05274

section Proposition2_11

/-- If `φ : TauCeti.unitDiscAut` fixes no point in `Complex.UnitDisc`, then every fixed point of
`(unitDiscAutMatrix φ) • ·` in `OnePoint ℂ` lies on the unit circle `‖w‖ = 1`. -/
lemma fixedPt_on_circle_of_no_disc_fixedPt {φ : TauCeti.unitDiscAut}
    (hno_disc : ∀ a : Complex.UnitDisc, (φ : Equiv.Perm Complex.UnitDisc) a ≠ a)
    {p : OnePoint ℂ} (hp : (unitDiscAutMatrix φ) • p = p) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ p = (w : ℂ) := by
  have hnot_ball : ∀ z : ℂ, ‖z‖ < 1 →
      (unitDiscAutMatrix φ) • (z : OnePoint ℂ) ≠ (z : ℂ) := by
    intro z hz hfix
    let a : Complex.UnitDisc := ⟨z, by simpa using hz⟩
    have ha_fix : (φ : Equiv.Perm Complex.UnitDisc) a = a := by
      have hm := smul_coe_unitDiscAutMatrix φ (le_of_lt hz)
      rw [hfix, OnePoint.coe_eq_coe] at hm
      have ha_eq := TauCeti.unitDiscAut.unitDiscAutFormula_eqOn_unitDisc φ a
      exact Subtype.ext (ha_eq.symm.trans hm.symm)
    exact hno_disc a ha_fix
  cases p with
  | infty =>
      exfalso
      have h0_fix : (unitDiscAutMatrix φ) • ((0 : ℂ) : OnePoint ℂ) =
          ((0 : ℂ) : OnePoint ℂ) := by
        have h := congrArg OnePoint.unitCircleInversion hp
        rw [← unitDiscAutMatrix_smul_unitCircleInversion,
          OnePoint.unitCircleInversion_infty] at h
        exact h
      exact hnot_ball 0 (by norm_num) h0_fix
  | coe w =>
      have hge1 : 1 ≤ ‖w‖ := by
        by_contra hlt; push Not at hlt; exact hnot_ball w hlt hp
      have hle1 : ‖w‖ ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hmem :
            OnePoint.unitCircleInversion (OnePoint.unitCircleInversion (w : OnePoint ℂ)) =
              OnePoint.infty ∨
            ∃ w' : ℂ, 1 < ‖w'‖ ∧
              OnePoint.unitCircleInversion (OnePoint.unitCircleInversion (w : OnePoint ℂ)) =
                (w' : ℂ) := by
          rw [OnePoint.unitCircleInversion_unitCircleInversion]
          exact Or.inr ⟨w, hgt, rfl⟩
        rcases (unitCircleInversion_mem_ball_iff
          (OnePoint.unitCircleInversion (w : OnePoint ℂ))).mpr hmem with
          ⟨z, hz, hrho_eq⟩
        have hrho_fix : (unitDiscAutMatrix φ) • (z : OnePoint ℂ) = (z : ℂ) := by
          rw [← hrho_eq, unitDiscAutMatrix_smul_unitCircleInversion, hp]
        exact hnot_ball z hz hrho_fix
      exact ⟨w, le_antisymm hle1 hge1, rfl⟩

/-- **Proposition 2.4** (Section 2 of `arXiv:2207.05274v2`): dynamical classification of a
non-identity automorphism `φ : TauCeti.unitDiscAut`. -/
theorem unitDiscAut_classification {φ : TauCeti.unitDiscAut} (hφ : φ ≠ 1) :
    (IsParabolicLFT (unitDiscAutMatrix φ) →
      ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
        (unitDiscAutMatrix φ) • (z₀ : OnePoint ℂ) = (z₀ : ℂ) ∧
        (∀ w : OnePoint ℂ, (unitDiscAutMatrix φ) • w = w → w = (z₀ : ℂ)) ∧
        (∀ x : OnePoint ℂ,
          Tendsto (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ (unitDiscAutMatrix φ) • y)^[n] x)
            atTop (𝓝 (z₀ : ℂ))) ∧
        (∀ x : OnePoint ℂ,
          Tendsto (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ (unitDiscAutMatrix φ)⁻¹ • y)^[n] x)
            atTop (𝓝 (z₀ : ℂ)))) ∧
    (IsEllipticLFT (unitDiscAutMatrix φ) →
      ∃ a : Complex.UnitDisc, (φ : Equiv.Perm Complex.UnitDisc) a = a) ∧
    (IsHyperbolicLFT (unitDiscAutMatrix φ) →
      ∃ z₀ z₁ : ℂ, ‖z₀‖ = 1 ∧ ‖z₁‖ = 1 ∧ z₀ ≠ z₁ ∧
        (unitDiscAutMatrix φ) • (z₀ : OnePoint ℂ) = (z₀ : ℂ) ∧
        (unitDiscAutMatrix φ) • (z₁ : OnePoint ℂ) = (z₁ : ℂ) ∧
        (∀ x : OnePoint ℂ, x ≠ (z₁ : ℂ) →
          Tendsto (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ (unitDiscAutMatrix φ) • y)^[n] x)
            atTop (𝓝 (z₀ : ℂ))) ∧
        (∀ x : OnePoint ℂ, x ≠ (z₀ : ℂ) →
          Tendsto (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ (unitDiscAutMatrix φ)⁻¹ • y)^[n] x)
            atTop (𝓝 (z₁ : ℂ)))) ∧
    ¬ IsLoxodromicLFT (unitDiscAutMatrix φ) := by
  have hnid : ¬ IsIdMobius (unitDiscAutMatrix φ) :=
    mt (isIdMobius_unitDiscAutMatrix_iff φ).mp hφ
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (i) Parabolic case
    intro hpar
    obtain ⟨p₀, hp₀, huniq, hfwd, hbwd⟩ := parabolic_orbit_tendsto hpar
    have hrho_fix :
        (unitDiscAutMatrix φ) • (OnePoint.unitCircleInversion p₀) =
          OnePoint.unitCircleInversion p₀ := by
      rw [unitDiscAutMatrix_smul_unitCircleInversion, hp₀]
    obtain ⟨z₀, hz₀_norm, hp₀_eq⟩ :=
      (OnePoint.unitCircleInversion_eq_self_iff p₀).mp (huniq _ hrho_fix)
    subst hp₀_eq
    exact ⟨z₀, hz₀_norm, hp₀, huniq, hfwd, hbwd⟩
  · -- (ii) Elliptic case
    intro hell
    rw [isEllipticLFT_def] at hell
    rcases hell with ⟨_, lam, hmult, hnorm1⟩
    by_contra hno_disc
    push Not at hno_disc
    have hmult_cp := hmult
    rw [hasLFTMultiplier_def] at hmult_cp
    rcases hmult_cp with ⟨p₀, p₁, S, hp_ne, hp₀, hp₁, hSp₀, hSp₁, hconj⟩
    obtain ⟨w₀, hw₀_norm, hp₀_eq⟩ := fixedPt_on_circle_of_no_disc_fixedPt hno_disc hp₀
    obtain ⟨w₁, hw₁_norm, hp₁_eq⟩ := fixedPt_on_circle_of_no_disc_fixedPt hno_disc hp₁
    subst hp₀_eq; subst hp₁_eq
    have hw_ne : w₀ ≠ w₁ := fun h ↦ hp_ne (by simp [h])
    obtain ⟨μ, hmult', hre', him'⟩ :=
      two_boundary_fixedPts_implies_positive_multiplier hw₀_norm hw₁_norm hw_ne hp₀ hp₁
    have hμ_or := hasLFTMultiplier_eq_or_inv hmult hmult'
    have hμ_norm1 : ‖μ‖ = 1 := by
      rcases hμ_or with rfl | rfl
      · exact hnorm1
      · rw [norm_inv, hnorm1, inv_one]
    have hμ_re1 : μ.re = 1 := by
      have heq : μ = (μ.re : ℂ) := Complex.ext rfl him'
      have habs : |μ.re| = 1 := by
        rw [heq, Complex.norm_real, Real.norm_eq_abs] at hμ_norm1; exact hμ_norm1
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with hpos | hneg
      · exact hpos
      · linarith
    have hμ1 : μ = 1 := Complex.ext hμ_re1 him'
    rw [hasLFTMultiplier_def] at hmult'
    rcases hmult' with ⟨q₀, q₁, S', _, _, hq₁, _, hS'q₁, hconj'⟩
    apply hnid
    rw [isIdMobius_def]
    ext x
    have hx : (S' * unitDiscAutMatrix φ * S'⁻¹) • (S' • x) =
        S' • ((unitDiscAutMatrix φ) • x) := by
      simp only [mul_smul, inv_smul_smul]
    have hfix' : (S' * unitDiscAutMatrix φ * S'⁻¹) • (S' • x) = S' • x := by
      cases hSx : S' • x with
      | infty =>
          rw [← hS'q₁, mul_smul, mul_smul, inv_smul_smul, hq₁]
      | coe z => rw [hconj' z, hμ1, one_mul]
    rw [hfix'] at hx
    exact (Homeomorph.smul S').injective hx.symm
  · -- (iii) Hyperbolic case
    intro hhyp
    obtain ⟨p₀, p₁, hp_ne, hp₀, hp₁, hfwd, hbwd⟩ := hyperbolic_orbit_tendsto hhyp
    rw [isHyperbolicLFT_def] at hhyp
    rcases hhyp with ⟨_, lam, hmult, hre, him⟩
    have hlam_ne1 : lam ≠ 1 := by
      intro h1; subst h1
      have hmult_cp := hmult
      rw [hasLFTMultiplier_def] at hmult_cp
      rcases hmult_cp with ⟨q₀, q₁, S', _, _, hq₁, _, hS'q₁, hconj'⟩
      apply hnid
      rw [isIdMobius_def]
      ext x
      have hx : (S' * unitDiscAutMatrix φ * S'⁻¹) • (S' • x) =
          S' • ((unitDiscAutMatrix φ) • x) := by
        simp only [mul_smul, inv_smul_smul]
      have hfix' : (S' * unitDiscAutMatrix φ * S'⁻¹) • (S' • x) = S' • x := by
        cases hSx : S' • x with
        | infty =>
            rw [← hS'q₁, mul_smul, mul_smul, inv_smul_smul, hq₁]
        | coe z => rw [hconj' z, one_mul]
      rw [hfix'] at hx
      exact (Homeomorph.smul S').injective hx.symm
    have hnorm_ne1 : ‖lam‖ ≠ 1 := by
      intro hnorm
      have heq : lam = (lam.re : ℂ) := Complex.ext rfl him
      have habs : |lam.re| = 1 := by
        rw [heq, Complex.norm_real, Real.norm_eq_abs] at hnorm; exact hnorm
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with hpos | hneg
      · exact hlam_ne1 (Complex.ext hpos him)
      · linarith
    have hno_disc := no_disc_fixedPt_of_norm_multiplier_ne_one hmult hnorm_ne1
    obtain ⟨w₀, hw₀_norm, hp₀_eq⟩ := fixedPt_on_circle_of_no_disc_fixedPt hno_disc hp₀
    obtain ⟨w₁, hw₁_norm, hp₁_eq⟩ := fixedPt_on_circle_of_no_disc_fixedPt hno_disc hp₁
    subst hp₀_eq; subst hp₁_eq
    exact ⟨w₀, w₁, hw₀_norm, hw₁_norm, fun h ↦ hp_ne (by simp [h]), hp₀, hp₁, hfwd, hbwd⟩
  · -- (iv) Loxodromic case is impossible
    intro hlox
    rw [isLoxodromicLFT_def] at hlox
    rcases hlox with ⟨_, ⟨p₀, p₁, hp_ne, hp₀, hp₁⟩, hnot_ell, hnot_hyp⟩
    rcases eq_id_or_isParabolicLFT_or_two_fixedPts (unitDiscAutMatrix φ) with
      hid | hpar | ⟨lam, hmult⟩
    · exact hnid hid
    · rw [isParabolicLFT_def] at hpar
      rcases hpar with ⟨_, _, _, huniq⟩
      exact hp_ne ((huniq p₀ hp₀).trans (huniq p₁ hp₁).symm)
    · by_cases hnorm1 : ‖lam‖ = 1
      · exact hnot_ell ((isEllipticLFT_def _).mpr ⟨hnid, lam, hmult, hnorm1⟩)
      · have hno_disc := no_disc_fixedPt_of_norm_multiplier_ne_one hmult hnorm1
        obtain ⟨w₀, hw₀_norm, hp₀_eq⟩ := fixedPt_on_circle_of_no_disc_fixedPt hno_disc hp₀
        obtain ⟨w₁, hw₁_norm, hp₁_eq⟩ := fixedPt_on_circle_of_no_disc_fixedPt hno_disc hp₁
        subst hp₀_eq; subst hp₁_eq
        have hw_ne : w₀ ≠ w₁ := fun h ↦ hp_ne (by simp [h])
        obtain ⟨μ, hmult', hre', him'⟩ :=
          two_boundary_fixedPts_implies_positive_multiplier hw₀_norm hw₁_norm hw_ne hp₀ hp₁
        exact hnot_hyp ((isHyperbolicLFT_def _).mpr ⟨hnid, μ, hmult', hre', him'⟩)

/-- Any `M : Matrix.GeneralLinearGroup (Fin 2) ℂ` whose Möbius action agrees with
`φ : TauCeti.unitDiscAut` on `Complex.UnitDisc` has the exact same dynamical classification
(parabolic, elliptic, hyperbolic, loxodromic) as `unitDiscAutMatrix φ`. -/
theorem unitDiscAut_classification_invariant_of_eqOn_unitDisc
    {M : Matrix.GeneralLinearGroup (Fin 2) ℂ} {φ : TauCeti.unitDiscAut}
    (h : ∀ z : Complex.UnitDisc,
      M • ((z : ℂ) : OnePoint ℂ) =
        (((φ : Equiv.Perm Complex.UnitDisc) z : Complex.UnitDisc) : ℂ)) :
    (IsParabolicLFT M ↔ IsParabolicLFT (unitDiscAutMatrix φ)) ∧
    (IsEllipticLFT M ↔ IsEllipticLFT (unitDiscAutMatrix φ)) ∧
    (IsHyperbolicLFT M ↔ IsHyperbolicLFT (unitDiscAutMatrix φ)) ∧
    (IsLoxodromicLFT M ↔ IsLoxodromicLFT (unitDiscAutMatrix φ)) := by
  have hmob : ∀ x : OnePoint ℂ, M • x = (unitDiscAutMatrix φ) • x := by
    refine smul_eq_of_eqOn_ball fun z hz ↦ ?_
    let w : Complex.UnitDisc := ⟨z, by simpa using hz⟩
    have hcoe : (w : ℂ) = z := rfl
    rw [← hcoe, h w, smul_coe_unitDiscAutMatrix φ (le_of_lt w.norm_lt_one),
      TauCeti.unitDiscAut.unitDiscAutFormula_eqOn_unitDisc φ w]
  exact ⟨isParabolicLFT_congr hmob, isEllipticLFT_congr hmob,
    isHyperbolicLFT_congr hmob, isLoxodromicLFT_congr hmob⟩

/-- **Boundary fixed points and orbit limits under Theorem 1.1 (3)** (Section 2 of
`arXiv:2207.05274v2`): if `φ : TauCeti.unitDiscAut` has no fixed point in `Complex.UnitDisc`, then
`φ` admits fixed points `w₀, w₁ : ℂ` on the unit circle `‖w₀‖ = ‖w₁‖ = 1` (possibly equal) such
that `(TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n] z → w₀` for all `‖z‖ = 1, z ≠ w₁` and
`(TauCeti.unitDiscAut.unitDiscAutFormula φ⁻¹)^[n] z → w₁` for all `‖z‖ = 1, z ≠ w₀`. -/
theorem exists_boundary_fixedPts_and_orbit_limits_of_no_disc_fixedPt {φ : TauCeti.unitDiscAut}
    (hno_fix : ∀ a : Complex.UnitDisc, (φ : Equiv.Perm Complex.UnitDisc) a ≠ a) :
    ∃ w₀ w₁ : ℂ,
      ‖w₀‖ = 1 ∧ ‖w₁‖ = 1 ∧
      TauCeti.unitDiscAut.unitDiscAutFormula φ w₀ = w₀ ∧
      TauCeti.unitDiscAut.unitDiscAutFormula φ w₁ = w₁ ∧
      (∀ z : ℂ, ‖z‖ = 1 → z ≠ w₁ →
        Tendsto (fun n : ℕ ↦ (TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n] z) atTop (𝓝 w₀)) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z ≠ w₀ →
        Tendsto (fun n : ℕ ↦ (TauCeti.unitDiscAut.unitDiscAutFormula φ⁻¹)^[n] z)
          atTop (𝓝 w₁)) := by
  have hφ_ne1 : φ ≠ 1 := fun h1 ↦ hno_fix 0 (by simp [h1])
  have hnid : ¬ IsIdMobius (unitDiscAutMatrix φ) :=
    mt (isIdMobius_unitDiscAutMatrix_iff φ).mp hφ_ne1
  obtain ⟨hpar_imp, hell_imp, hhyp_imp, _⟩ := unitDiscAut_classification hφ_ne1
  have h_extract : ∀ (w z : ℂ), ‖w‖ = 1 → ‖z‖ = 1 →
      Tendsto (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ (unitDiscAutMatrix φ) • y)^[n] (z : ℂ))
        atTop (𝓝 (w : ℂ)) →
      Tendsto (fun n : ℕ ↦ (TauCeti.unitDiscAut.unitDiscAutFormula φ)^[n] z) atTop (𝓝 w) := by
    intro w z _ hz hlim
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hopen : IsOpen (OnePoint.some '' Metric.ball w ε) :=
      OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball
    have hmem0 : (w : OnePoint ℂ) ∈ OnePoint.some '' Metric.ball w ε :=
      ⟨w, Metric.mem_ball_self hε, rfl⟩
    filter_upwards [hlim.eventually (hopen.mem_nhds hmem0)] with n hn
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using hz.le
    rw [← smul_unitDiscAutMatrix_pow,
      smul_coe_unitDiscAutMatrix (φ ^ n) hz.le,
      TauCeti.unitDiscAut.unitDiscAutFormula_pow φ n hz_cl] at hn
    rcases hn with ⟨u, hu, hueq⟩
    rwa [OnePoint.coe_eq_coe.mp hueq] at hu
  have h_extract_inv : ∀ (w z : ℂ), ‖w‖ = 1 → ‖z‖ = 1 →
      Tendsto (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ (unitDiscAutMatrix φ)⁻¹ • y)^[n] (z : ℂ))
        atTop (𝓝 (w : ℂ)) →
      Tendsto (fun n : ℕ ↦ (TauCeti.unitDiscAut.unitDiscAutFormula φ⁻¹)^[n] z) atTop (𝓝 w) := by
    intro w z _ hz hlim
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hopen : IsOpen (OnePoint.some '' Metric.ball w ε) :=
      OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball
    have hmem0 : (w : OnePoint ℂ) ∈ OnePoint.some '' Metric.ball w ε :=
      ⟨w, Metric.mem_ball_self hε, rfl⟩
    filter_upwards [hlim.eventually (hopen.mem_nhds hmem0)] with n hn
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using hz.le
    have h_iter_eq :
        ∀ m : ℕ, (fun y : OnePoint ℂ ↦ (unitDiscAutMatrix φ)⁻¹ • y)^[m] (z : OnePoint ℂ) =
          (fun y : OnePoint ℂ ↦ (unitDiscAutMatrix φ⁻¹) • y)^[m] (z : OnePoint ℂ) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
            smul_unitDiscAutMatrix_inv]
    rw [h_iter_eq n, ← smul_unitDiscAutMatrix_pow,
      smul_coe_unitDiscAutMatrix (φ⁻¹ ^ n) hz.le,
      TauCeti.unitDiscAut.unitDiscAutFormula_pow φ⁻¹ n hz_cl] at hn
    rcases hn with ⟨u, hu, hueq⟩
    rwa [OnePoint.coe_eq_coe.mp hueq] at hu
  rcases eq_id_or_isParabolicLFT_or_two_fixedPts (unitDiscAutMatrix φ) with
    hid | hpar | ⟨lam, hmult⟩
  · exact absurd hid hnid
  · obtain ⟨w₀, hw₀_norm, hfix₀, _, hfwd, hbwd⟩ := hpar_imp hpar
    have hfw₀ : TauCeti.unitDiscAut.unitDiscAutFormula φ w₀ = w₀ := by
      rw [smul_coe_unitDiscAutMatrix φ hw₀_norm.le, OnePoint.coe_eq_coe] at hfix₀
      exact hfix₀
    refine ⟨w₀, w₀, hw₀_norm, hw₀_norm, hfw₀, hfw₀, ?_, ?_⟩
    · intro z hz _; exact h_extract w₀ z hw₀_norm hz (hfwd (z : ℂ))
    · intro z hz _; exact h_extract_inv w₀ z hw₀_norm hz (hbwd (z : ℂ))
  · by_cases hnorm1 : ‖lam‖ = 1
    · obtain ⟨a, ha⟩ := hell_imp ((isEllipticLFT_def _).mpr ⟨hnid, lam, hmult, hnorm1⟩)
      exact absurd ha (hno_fix a)
    · have hmult_cp := hmult
      rw [hasLFTMultiplier_def] at hmult_cp
      rcases hmult_cp with ⟨p₀, p₁, S, hp_ne, hp₀, hp₁, hSp₀, hSp₁, hconj⟩
      obtain ⟨w₀, hw₀_norm, hp₀_eq⟩ := fixedPt_on_circle_of_no_disc_fixedPt hno_fix hp₀
      obtain ⟨w₁, hw₁_norm, hp₁_eq⟩ := fixedPt_on_circle_of_no_disc_fixedPt hno_fix hp₁
      subst hp₀_eq; subst hp₁_eq
      have hw_ne : w₀ ≠ w₁ := fun h ↦ hp_ne (by simp [h])
      obtain ⟨μ, hmult', hre', him'⟩ :=
        two_boundary_fixedPts_implies_positive_multiplier hw₀_norm hw₁_norm hw_ne hp₀ hp₁
      obtain ⟨u₀, u₁, hu₀_norm, hu₁_norm, hu_ne, hufix₀, hufix₁, hfwd, hbwd⟩ :=
        hhyp_imp ((isHyperbolicLFT_def _).mpr ⟨hnid, μ, hmult', hre', him'⟩)
      have hfu₀ : TauCeti.unitDiscAut.unitDiscAutFormula φ u₀ = u₀ := by
        rw [smul_coe_unitDiscAutMatrix φ hu₀_norm.le, OnePoint.coe_eq_coe] at hufix₀
        exact hufix₀
      have hfu₁ : TauCeti.unitDiscAut.unitDiscAutFormula φ u₁ = u₁ := by
        rw [smul_coe_unitDiscAutMatrix φ hu₁_norm.le, OnePoint.coe_eq_coe] at hufix₁
        exact hufix₁
      refine ⟨u₀, u₁, hu₀_norm, hu₁_norm, hfu₀, hfu₁, ?_, ?_⟩
      · intro z hz hzu₁
        exact h_extract u₀ z hu₀_norm hz
          (hfwd (z : ℂ) (fun h ↦ hzu₁ (OnePoint.coe_eq_coe.mp h)))
      · intro z hz hzu₀
        exact h_extract_inv u₁ z hu₁_norm hz
          (hbwd (z : ℂ) (fun h ↦ hzu₀ (OnePoint.coe_eq_coe.mp h)))

end Proposition2_11

section NonVacuityWitnesses

/-- Non-vacuity witness: there exists a non-identity elliptic automorphism
`φ : TauCeti.unitDiscAut` (given by rotation by `-1 : Circle`). -/
theorem exists_nonId_elliptic_unitDiscAut :
    ∃ φ : TauCeti.unitDiscAut, φ ≠ 1 ∧ IsEllipticLFT (unitDiscAutMatrix φ) := by
  let φ : TauCeti.unitDiscAut := TauCeti.unitDiscAutEquivProd.symm (-1, 0)
  have hprod : TauCeti.unitDiscAutEquivProd φ = (-1, 0) := Equiv.apply_symm_apply _ _
  have hφ_ne1 : φ ≠ 1 := by
    intro h
    have hp := congrArg TauCeti.unitDiscAutEquivProd h
    rw [hprod, TauCeti.unitDiscAut.unitDiscAutEquivProd_one, Prod.mk.injEq] at hp
    exact Circle.neg_ne_self 1 hp.1
  have hnid : ¬ IsIdMobius (unitDiscAutMatrix φ) :=
    mt (isIdMobius_unitDiscAutMatrix_iff φ).mp hφ_ne1
  have hact : ∀ z : ℂ, (unitDiscAutMatrix φ) • (z : OnePoint ℂ) = ↑((-1 : ℂ) * z) := by
    intro z
    rw [unitDiscAutMatrix_def, hprod]
    simp [OnePoint.smul_some_eq_ite]
  have h0 : (unitDiscAutMatrix φ) • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [hact 0, mul_zero]
  have hinf : (unitDiscAutMatrix φ) • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
    rw [unitDiscAutMatrix_def, hprod]
    simp [OnePoint.smul_infty_eq_ite]
  have hmult : HasLFTMultiplier (unitDiscAutMatrix φ) (-1) :=
    (hasLFTMultiplier_def _ _).mpr ⟨((0 : ℂ) : OnePoint ℂ), OnePoint.infty, 1,
      OnePoint.coe_ne_infty 0, h0, hinf, by simp, by simp, fun z ↦ by simpa using hact z⟩
  exact ⟨φ, hφ_ne1, (isEllipticLFT_def _).mpr ⟨hnid, -1, hmult, by norm_num⟩⟩

/-- Non-vacuity witness: there exists a non-identity hyperbolic automorphism
`φ : TauCeti.unitDiscAut` (given by real dilation with `a = 1 / 2`). -/
theorem exists_nonId_hyperbolic_unitDiscAut :
    ∃ φ : TauCeti.unitDiscAut, φ ≠ 1 ∧ IsHyperbolicLFT (unitDiscAutMatrix φ) := by
  let a : Complex.UnitDisc := Complex.UnitDisc.mk (1 / 2) (by norm_num)
  let φ : TauCeti.unitDiscAut := TauCeti.unitDiscAutEquivProd.symm (1, a)
  have hprod : TauCeti.unitDiscAutEquivProd φ = (1, a) := Equiv.apply_symm_apply _ _
  have hφ_ne1 : φ ≠ 1 := by
    intro h
    have hp := congrArg TauCeti.unitDiscAutEquivProd h
    rw [hprod, TauCeti.unitDiscAut.unitDiscAutEquivProd_one, Prod.mk.injEq] at hp
    have ha0 : (a : ℂ) = 0 := congrArg Subtype.val hp.2
    rw [Complex.UnitDisc.coe_mk] at ha0
    norm_num at ha0
  have hnid : ¬ IsIdMobius (unitDiscAutMatrix φ) :=
    mt (isIdMobius_unitDiscAutMatrix_iff φ).mp hφ_ne1
  have hca_coe : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hform : ∀ z : ℂ, ‖z‖ ≤ 1 →
      (unitDiscAutMatrix φ) • (z : OnePoint ℂ) = ↑((z - 1 / 2) / (1 - (1 / 2) * z)) := by
    intro z hz
    rw [smul_coe_unitDiscAutMatrix φ hz,
      TauCeti.unitDiscAut.unitDiscAutFormula_apply, hprod, Circle.coe_one, one_mul,
      Complex.UnitDisc.coe_mk, hca_coe]
  have hfix1 : (unitDiscAutMatrix φ) • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    rw [hform 1 norm_one.le]
    norm_num
  have hfix_neg1 :
      (unitDiscAutMatrix φ) • ((-1 : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) := by
    rw [hform (-1) (by norm_num)]
    norm_num
  obtain ⟨lam, hmult, hre, him⟩ := two_boundary_fixedPts_implies_positive_multiplier
    norm_one (by norm_num) (by norm_num : (1 : ℂ) ≠ -1) hfix1 hfix_neg1
  exact ⟨φ, hφ_ne1, (isHyperbolicLFT_def _).mpr ⟨hnid, lam, hmult, hre, him⟩⟩

/-- Non-vacuity witness: there exists a non-identity parabolic automorphism
`φ : TauCeti.unitDiscAut` (given by Cayley shear `(I, (1 + I) / 2)` fixing `1`). -/
theorem exists_nonId_parabolic_unitDiscAut :
    ∃ φ : TauCeti.unitDiscAut, φ ≠ 1 ∧ IsParabolicLFT (unitDiscAutMatrix φ) := by
  have hu_mem : Complex.I ∈ Metric.sphere (0 : ℂ) 1 := by simp
  let u : Circle := Circle.homeomorphSphere.symm ⟨Complex.I, hu_mem⟩
  have ha_mem : ‖(1 + Complex.I) / 2‖ < 1 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  let a : Complex.UnitDisc := Complex.UnitDisc.mk ((1 + Complex.I) / 2) ha_mem
  let φ : TauCeti.unitDiscAut := TauCeti.unitDiscAutEquivProd.symm (u, a)
  have hprod : TauCeti.unitDiscAutEquivProd φ = (u, a) := Equiv.apply_symm_apply _ _
  have hφ_ne1 : φ ≠ 1 := by
    intro h
    have hp := congrArg TauCeti.unitDiscAutEquivProd h
    rw [hprod, TauCeti.unitDiscAut.unitDiscAutEquivProd_one, Prod.mk.injEq] at hp
    have hu1 : (u : ℂ) = 1 := congrArg Subtype.val hp.1
    rw [Circle.coe_homeomorphSphere_symm_apply] at hu1
    have him := congrArg Complex.im hu1
    norm_num at him
  have hnid : ¬ IsIdMobius (unitDiscAutMatrix φ) :=
    mt (isIdMobius_unitDiscAutMatrix_iff φ).mp hφ_ne1
  have hu_val : (u : ℂ) = Complex.I := Circle.coe_homeomorphSphere_symm_apply _
  have ha_val : (a : ℂ) = (1 + Complex.I) / 2 := Complex.UnitDisc.coe_mk _ _
  have hca_val : starRingEnd ℂ (a : ℂ) = (1 - Complex.I) / 2 := by
    rw [ha_val]
    simp only [map_div₀, map_add, map_one, Complex.conj_I, Complex.conj_ofNat]
    ring
  have hnum_prod : -(u : ℂ) * (a : ℂ) = (1 - Complex.I) / 2 := by
    rw [hu_val, ha_val]
    calc -Complex.I * ((1 + Complex.I) / 2)
        = (-Complex.I - Complex.I ^ 2) / 2 := by ring
      _ = (-Complex.I + 1) / 2 := by rw [Complex.I_sq]; ring
      _ = (1 - Complex.I) / 2 := by ring
  have hden_neg : -starRingEnd ℂ (a : ℂ) = (Complex.I - 1) / 2 := by
    rw [hca_val]
    ring
  have hform : ∀ z : ℂ,
      (unitDiscAutMatrix φ) • (z : OnePoint ℂ) =
        if ((Complex.I - 1) / 2) * z + 1 = 0 then OnePoint.infty
        else ↑((Complex.I * z + (1 - Complex.I) / 2) / (((Complex.I - 1) / 2) * z + 1)) := by
    intro z
    rw [unitDiscAutMatrix_def, hprod]
    change (standardDiscAutGL2 u a) • (z : OnePoint ℂ) = _
    rw [OnePoint.smul_some_eq_ite, coe_standardDiscAutGL2]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hden_neg]
    rw [hnum_prod, hu_val]
  have hfix1 : (unitDiscAutMatrix φ) • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    rw [hform 1]
    have hd : ((Complex.I - 1) / 2 : ℂ) * 1 + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd), OnePoint.coe_eq_coe, div_eq_iff hd]
    ring
  have huniq : ∀ w : OnePoint ℂ, (unitDiscAutMatrix φ) • w = w → w = ((1 : ℂ) : OnePoint ℂ) := by
    intro w hw
    cases w with
    | infty =>
        exfalso
        have h0 : (unitDiscAutMatrix φ) • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
          have h := congrArg OnePoint.unitCircleInversion hw
          rw [← unitDiscAutMatrix_smul_unitCircleInversion,
            OnePoint.unitCircleInversion_infty] at h
          exact h
        rw [hform 0] at h0
        have hd0 : ((Complex.I - 1) / 2 : ℂ) * 0 + 1 ≠ 0 := by norm_num
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd0), OnePoint.coe_eq_coe] at h0
        have hre := congrArg Complex.re h0
        norm_num at hre
    | coe z =>
        rw [hform z] at hw
        by_cases hd : ((Complex.I - 1) / 2) * z + 1 = 0
        · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hd hne)] at hw
          exact absurd hw.symm (OnePoint.coe_ne_infty z)
        · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hd), OnePoint.coe_eq_coe,
            div_eq_iff hd] at hw
          have hsq : ((Complex.I - 1) / 2) * (z - 1) ^ 2 = 0 := by
            calc ((Complex.I - 1) / 2) * (z - 1) ^ 2
                = z * (((Complex.I - 1) / 2) * z + 1) -
                    (Complex.I * z + (1 - Complex.I) / 2) := by ring
              _ = 0 := by rw [hw, sub_self]
          rcases mul_eq_zero.mp hsq with h4 | hz1
          · have him := congrArg Complex.im h4
            norm_num at him
          · have hz_sub : z - 1 = 0 := sq_eq_zero_iff.mp hz1
            rw [OnePoint.coe_eq_coe, sub_eq_zero.mp hz_sub]
  exact ⟨φ, hφ_ne1, (isParabolicLFT_def _).mpr ⟨hnid, ((1 : ℂ) : OnePoint ℂ), hfix1, huniq⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2207_05274
