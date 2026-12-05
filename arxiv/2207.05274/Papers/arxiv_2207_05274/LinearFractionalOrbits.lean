module

public import Papers.arxiv_2207_05274.LinearFractionalClassification

import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Iterated Orbit Limits for Parabolic and Hyperbolic Möbius Maps (`arXiv:2207.05274`, Section 2)

This module proves the forward and backward iterated orbit convergence on `OnePoint ℂ` under the
canonical `Matrix.GeneralLinearGroup (Fin 2) ℂ` action (`OnePoint.instGLAction`) for parabolic and
hyperbolic linear fractional transformations used in Proposition 2.11(i),(iii) of Zhen Rong,
*Hypercyclic and mixing composition operators on $H^p$* (`arXiv:2207.05274`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `Papers.arxiv_2207_05274.parabolic_orbit_tendsto`:
  if `IsParabolicLFT M` with unique fixed point `z₀`, then `(fun y : OnePoint ℂ ↦ M • y)^[n] x →
  z₀` and `(fun y : OnePoint ℂ ↦ M⁻¹ • y)^[n] x → z₀` for every `x : OnePoint ℂ`.
* `Papers.arxiv_2207_05274.exists_pow_gt_of_one_lt`:
  Bernoulli-based power divergence `B < r ^ N` for `1 < r`.
* `Papers.arxiv_2207_05274.diagonal_hyperbolic_orbit_tendsto`:
  orbit limits for a diagonalized hyperbolic transformation `z ↦ lam * z` with `0 < lam.re` and
  `‖lam‖ < 1`.
* `Papers.arxiv_2207_05274.hyperbolic_orbit_tendsto`:
  if `IsHyperbolicLFT M`, then `M` has distinct fixed points `z₀ ≠ z₁` in `OnePoint ℂ` such that
  `(fun y : OnePoint ℂ ↦ M • y)^[n] x → z₀` for all `x ≠ z₁` and
  `(fun y : OnePoint ℂ ↦ M⁻¹ • y)^[n] x → z₁` for all `x ≠ z₀`.

## Source correspondence

In `main.tex`:
* Proposition 2.11(i) orbit limits (line 553): `parabolic_orbit_tendsto`.
* Proposition 2.11(iii) orbit limits (line 557): `hyperbolic_orbit_tendsto`.
-/

public section

open Complex Filter Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2207_05274

section OrbitLimits

/-- Forward and backward orbit convergence for parabolic linear fractional transformations
(Proposition 2.11(i), line 553 of `arXiv:2207.05274`). -/
theorem parabolic_orbit_tendsto {M : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hpar : IsParabolicLFT M) :
    ∃ z₀ : OnePoint ℂ,
      M • z₀ = z₀ ∧
      (∀ w, M • w = w → w = z₀) ∧
      (∀ x : OnePoint ℂ,
        Tendsto (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ M • y)^[n] x) atTop (𝓝 z₀)) ∧
      (∀ x : OnePoint ℂ,
        Tendsto (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ M⁻¹ • y)^[n] x) atTop (𝓝 z₀)) := by
  obtain ⟨z₀, S, β, hz₀, huniq, hSz₀, hβ, htrans⟩ := parabolic_normal_form hpar
  let M' := S * M * S⁻¹
  have htrans_pow : ∀ (n : ℕ) (z : ℂ),
      (fun y : OnePoint ℂ ↦ M' • y)^[n] (z : OnePoint ℂ) = ↑(z + (n : ℂ) * β) := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
        intro z
        rw [Function.iterate_succ_apply', ih z, htrans, OnePoint.coe_eq_coe]
        push_cast; ring
  have htrans_inv : ∀ z : ℂ, M'⁻¹ • (z : OnePoint ℂ) = ↑(z + (-β)) := fun z ↦ by
    apply MulAction.injective M'; dsimp only
    rw [smul_inv_smul, htrans (z + (-β)), OnePoint.coe_eq_coe]
    ring
  have htrans_inv_pow : ∀ (n : ℕ) (z : ℂ),
      (fun y : OnePoint ℂ ↦ M'⁻¹ • y)^[n] (z : OnePoint ℂ) = ↑(z + (n : ℂ) * (-β)) := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
        intro z
        rw [Function.iterate_succ_apply', ih z, htrans_inv, OnePoint.coe_eq_coe]
        push_cast; ring
  have htendsto_shift : ∀ (γ : ℂ), γ ≠ 0 → ∀ (y : OnePoint ℂ) (f : ℕ → OnePoint ℂ),
      (y = OnePoint.infty → ∀ n, f n = OnePoint.infty) →
      (∀ z : ℂ, y = (z : OnePoint ℂ) → ∀ n, f n = ↑(z + (n : ℂ) * γ)) →
      Tendsto f atTop (𝓝 OnePoint.infty) := by
    intro γ hγ y f hfinf hfcoe
    cases y with
    | infty =>
        have hfeq : f = fun _ ↦ OnePoint.infty := funext (hfinf rfl)
        rw [hfeq]; exact tendsto_const_nhds
    | coe z =>
        rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
        rintro K ⟨_, (hK : IsCompact K)⟩
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
        have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
        obtain ⟨N, hN⟩ := exists_nat_gt ((max R 0 + ‖z‖) / ‖γ‖)
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [hfcoe z rfl n, mem_union, mem_image]
        left
        refine ⟨z + (n : ℂ) * γ, ?_, rfl⟩
        intro hmemK
        have hleR : ‖z + (n : ℂ) * γ‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hmemK
        have hn_gt : (max R 0 + ‖z‖) / ‖γ‖ < (n : ℝ) :=
          lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
        have hn_mul : max R 0 + ‖z‖ < (n : ℝ) * ‖γ‖ := (div_lt_iff₀ hγ_pos).mp hn_gt
        have htri : ‖(n : ℂ) * γ‖ ≤ ‖z + (n : ℂ) * γ‖ + ‖z‖ := by
          calc ‖(n : ℂ) * γ‖ = ‖(z + (n : ℂ) * γ) - z‖ := by ring_nf
            _ ≤ ‖z + (n : ℂ) * γ‖ + ‖z‖ := norm_sub_le _ _
        rw [norm_mul, Complex.norm_natCast] at htri
        have : R ≤ max R 0 := le_max_left R 0
        linarith
  have hconj_iter : ∀ (n : ℕ) (x : OnePoint ℂ),
      (fun y : OnePoint ℂ ↦ M • y)^[n] x =
        S⁻¹ • ((fun y : OnePoint ℂ ↦ M' • y)^[n] (S • x)) := by
    intro n x
    have hpow : M ^ n = S⁻¹ * M' ^ n * S := by
      dsimp only [M']; rw [conj_pow]; group
    calc (fun y : OnePoint ℂ ↦ M • y)^[n] x
        = (M ^ n) • x := (pow_smul_onePoint M n x).symm
      _ = (S⁻¹ * M' ^ n * S) • x := by rw [hpow]
      _ = S⁻¹ • ((M' ^ n) • (S • x)) := by rw [mul_smul, mul_smul]
      _ = S⁻¹ • ((fun y : OnePoint ℂ ↦ M' • y)^[n] (S • x)) := by rw [pow_smul_onePoint]
  have hconj_inv_iter : ∀ (n : ℕ) (x : OnePoint ℂ),
      (fun y : OnePoint ℂ ↦ M⁻¹ • y)^[n] x =
        S⁻¹ • ((fun y : OnePoint ℂ ↦ M'⁻¹ • y)^[n] (S • x)) := by
    intro n x
    have hpow : (M⁻¹) ^ n = S⁻¹ * (M'⁻¹) ^ n * S := by
      have hMinv : M'⁻¹ = S * M⁻¹ * S⁻¹ := by
        dsimp only [M']; rw [mul_inv_rev, mul_inv_rev, inv_inv]; group
      rw [hMinv, conj_pow]; group
    calc (fun y : OnePoint ℂ ↦ M⁻¹ • y)^[n] x
        = ((M⁻¹) ^ n) • x := (pow_smul_onePoint M⁻¹ n x).symm
      _ = (S⁻¹ * (M'⁻¹) ^ n * S) • x := by rw [hpow]
      _ = S⁻¹ • (((M'⁻¹) ^ n) • (S • x)) := by rw [mul_smul, mul_smul]
      _ = S⁻¹ • ((fun y : OnePoint ℂ ↦ M'⁻¹ • y)^[n] (S • x)) := by rw [pow_smul_onePoint]
  have hM'inf : M' • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
    dsimp only [M']; rw [← hSz₀, mul_smul, mul_smul, inv_smul_smul, hz₀]
  have hSinv_inf : S⁻¹ • (OnePoint.infty : OnePoint ℂ) = z₀ := by
    rw [← hSz₀, inv_smul_smul]
  refine ⟨z₀, hz₀, huniq, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hlim' : Tendsto (fun n ↦ (fun y : OnePoint ℂ ↦ M' • y)^[n] (S • x))
        atTop (𝓝 OnePoint.infty) :=
      htendsto_shift β hβ (S • x) _
        (fun hinf n ↦ by
          rw [hinf]
          induction n with
          | zero => simp
          | succ n ih => rw [Function.iterate_succ_apply', ih, hM'inf])
        (fun z hz n ↦ by rw [hz, htrans_pow])
    have hcomp :=
      ((continuous_const_smul S⁻¹ : Continuous fun y : OnePoint ℂ ↦ S⁻¹ • y).tendsto
        OnePoint.infty).comp hlim'
    rw [hSinv_inf] at hcomp
    simp_rw [hconj_iter]
    exact hcomp
  · have hlim' : Tendsto (fun n ↦ (fun y : OnePoint ℂ ↦ M'⁻¹ • y)^[n] (S • x))
        atTop (𝓝 OnePoint.infty) :=
      htendsto_shift (-β) (neg_ne_zero.mpr hβ) (S • x) _
        (fun hinf n ↦ by
          rw [hinf]
          have hM'inv_inf : M'⁻¹ • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
            apply MulAction.injective M'; dsimp only
            rw [smul_inv_smul, hM'inf]
          induction n with
          | zero => simp
          | succ n ih => rw [Function.iterate_succ_apply', ih, hM'inv_inf])
        (fun z hz n ↦ by rw [hz, htrans_inv_pow])
    have hcomp :=
      ((continuous_const_smul S⁻¹ : Continuous fun y : OnePoint ℂ ↦ S⁻¹ • y).tendsto
        OnePoint.infty).comp hlim'
    rw [hSinv_inf] at hcomp
    simp_rw [hconj_inv_iter]
    exact hcomp

/-- Bernoulli bound `1 + n * (r - 1) ≤ r ^ n` yielding arbitrarily large powers for `1 < r`. -/
lemma exists_pow_gt_of_one_lt {r : ℝ} (hr : 1 < r) (B : ℝ) : ∃ N : ℕ, B < r ^ N := by
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hstep : (1 + (n : ℝ) * (r - 1)) * r ≤ r ^ (n + 1) := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
        have hdiff : 0 ≤ (n : ℝ) * (r - 1) ^ 2 := by positivity
        push_cast
        linarith
  have hpos : 0 < r - 1 := sub_pos.mpr hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((max B 1 - 1) / (r - 1))
  refine ⟨N, ?_⟩
  have h1 : max B 1 - 1 < (N : ℝ) * (r - 1) := (div_lt_iff₀ hpos).mp hN
  have h2 := hbern N
  have h3 : B ≤ max B 1 := le_max_left B 1
  linarith

/-- Helper for diagonal multiplier `lam` with `0 < lam.re` and `‖lam‖ < 1`: forward iterates
`z ↦ lam ^ n * z` converge to `0` on `ℂ` and backward iterates diverge to `OnePoint.infty`
on `OnePoint ℂ \ {0}`. -/
lemma diagonal_hyperbolic_orbit_tendsto {M' : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    {lam : ℂ} (hlam_re : 0 < lam.re) (hlam_lt : ‖lam‖ < 1)
    (hconj : ∀ z : ℂ, M' • (z : OnePoint ℂ) = ↑(lam * z)) :
    (∀ x : OnePoint ℂ, x ≠ OnePoint.infty →
      Tendsto (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ M' • y)^[n] x)
        atTop (𝓝 ((0 : ℂ) : OnePoint ℂ))) ∧
    (∀ x : OnePoint ℂ, x ≠ ((0 : ℂ) : OnePoint ℂ) →
      Tendsto (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ M'⁻¹ • y)^[n] x)
        atTop (𝓝 OnePoint.infty)) := by
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hlam_re
  have hM'_pow : ∀ (n : ℕ) (z : ℂ),
      (fun y : OnePoint ℂ ↦ M' • y)^[n] (z : OnePoint ℂ) = ↑(lam ^ n * z) := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
        intro z
        rw [Function.iterate_succ_apply', ih z, hconj, OnePoint.coe_eq_coe]
        ring
  have hM'inf : M' • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
    rw [OnePoint.smul_infty_eq_self_iff]
    by_contra hc
    let p : ℂ :=
      -(M' : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (M' : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    have hp : (M' : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * p +
        (M' : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
      dsimp only [p]; field_simp [hc]; ring
    have hpinf : M' • (p : OnePoint ℂ) = OnePoint.infty := by
      simp [OnePoint.smul_some_eq_ite, hp]
    rw [hconj p] at hpinf
    exact OnePoint.coe_ne_infty _ hpinf
  have hM'_inv : ∀ z : ℂ, M'⁻¹ • (z : OnePoint ℂ) = ↑(lam⁻¹ * z) := fun z ↦ by
    apply MulAction.injective M'; dsimp only
    rw [smul_inv_smul, hconj (lam⁻¹ * z), OnePoint.coe_eq_coe, mul_inv_cancel_left₀ hlam_ne]
  have hM'_inv_pow : ∀ (n : ℕ) (z : ℂ),
      (fun y : OnePoint ℂ ↦ M'⁻¹ • y)^[n] (z : OnePoint ℂ) = ↑((lam⁻¹) ^ n * z) := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
        intro z
        rw [Function.iterate_succ_apply', ih z, hM'_inv, OnePoint.coe_eq_coe]
        ring
  have hinv_gt : 1 < ‖lam⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hlam_ne)).mpr hlam_lt
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx
    simp_rw [hM'_pow]
    refine (OnePoint.continuous_coe.tendsto 0).comp ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_gt_of_one_lt hinv_gt (‖z‖ / ε)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [dist_zero_right, norm_mul, norm_pow]
    have hpow_le : ‖lam⁻¹‖ ^ N ≤ ‖lam⁻¹‖ ^ n := pow_le_pow_right₀ hinv_gt.le hn
    have hlt_n : ‖z‖ / ε < ‖lam⁻¹‖ ^ n := lt_of_lt_of_le hN hpow_le
    have hlt_mul : ‖z‖ < ‖lam⁻¹‖ ^ n * ε := (div_lt_iff₀ hε).mp hlt_n
    have hinv_pow : ‖lam‖ ^ n * ‖lam⁻¹‖ ^ n = 1 := by
      rw [norm_inv, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hlam_ne), one_pow]
    have hlam_pos : 0 < ‖lam‖ ^ n := pow_pos (norm_pos_iff.mpr hlam_ne) n
    calc ‖lam‖ ^ n * ‖z‖ < ‖lam‖ ^ n * (‖lam⁻¹‖ ^ n * ε) := mul_lt_mul_of_pos_left hlt_mul hlam_pos
      _ = (‖lam‖ ^ n * ‖lam⁻¹‖ ^ n) * ε := by ring
      _ = ε := by rw [hinv_pow, one_mul]
  · cases x with
    | infty =>
        have hM'inv_inf : M'⁻¹ • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
          apply MulAction.injective M'; dsimp only
          rw [smul_inv_smul, hM'inf]
        have heq : (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ M'⁻¹ • y)^[n] OnePoint.infty) =
            fun _ ↦ OnePoint.infty := by
          ext n
          induction n with
          | zero => simp
          | succ n ih => rw [Function.iterate_succ_apply', ih, hM'inv_inf]
        rw [heq]; exact tendsto_const_nhds
    | coe z =>
        have hz0 : z ≠ 0 := fun hz ↦ hx (by simp [hz])
        simp_rw [hM'_inv_pow]
        rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
        rintro K ⟨_, (hK : IsCompact K)⟩
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
        have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        obtain ⟨N, hN⟩ := exists_pow_gt_of_one_lt hinv_gt (max R 0 / ‖z‖)
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [mem_union, mem_image]
        left
        refine ⟨(lam⁻¹) ^ n * z, ?_, rfl⟩
        intro hmemK
        have hleR : ‖(lam⁻¹) ^ n * z‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hmemK
        rw [norm_mul, norm_pow] at hleR
        have hpow_le : ‖lam⁻¹‖ ^ N ≤ ‖lam⁻¹‖ ^ n := pow_le_pow_right₀ hinv_gt.le hn
        have hlt_n : max R 0 / ‖z‖ < ‖lam⁻¹‖ ^ n := lt_of_lt_of_le hN hpow_le
        have hmul : max R 0 < ‖lam⁻¹‖ ^ n * ‖z‖ := (div_lt_iff₀ hz_pos).mp hlt_n
        have : R ≤ max R 0 := le_max_left R 0
        linarith

/-- Forward and backward orbit convergence for hyperbolic linear fractional transformations
(Proposition 2.11(iii), line 557 of `arXiv:2207.05274`). -/
theorem hyperbolic_orbit_tendsto {M : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hhyp : IsHyperbolicLFT M) :
    ∃ z₀ z₁ : OnePoint ℂ,
      z₀ ≠ z₁ ∧
      M • z₀ = z₀ ∧
      M • z₁ = z₁ ∧
      (∀ x : OnePoint ℂ, x ≠ z₁ →
        Tendsto (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ M • y)^[n] x) atTop (𝓝 z₀)) ∧
      (∀ x : OnePoint ℂ, x ≠ z₀ →
        Tendsto (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ M⁻¹ • y)^[n] x) atTop (𝓝 z₁)) := by
  rw [isHyperbolicLFT_def] at hhyp
  rcases hhyp with ⟨hnid, lam, hmult, hre, him⟩
  have hlam_ne1 : lam ≠ 1 := by
    intro h1; subst h1
    rw [hasLFTMultiplier_def] at hmult
    rcases hmult with ⟨z₀, z₁, S, _, hz₀, hz₁, hSz₀, hSz₁, hconj⟩
    apply hnid
    rw [isIdMobius_def]
    ext x
    apply MulAction.injective S; dsimp only
    have hx : (S * M * S⁻¹) • (S • x) = S • (M • x) := by
      simp only [mul_smul, inv_smul_smul]
    have hfix' : (S * M * S⁻¹) • (S • x) = S • x := by
      cases hSx : S • x with
      | infty => rw [← hSz₁, mul_smul, mul_smul, inv_smul_smul, hz₁]
      | coe z => rw [hconj z, one_mul]
    rw [hfix'] at hx
    exact hx.symm
  have hnorm_ne1 : ‖lam‖ ≠ 1 := by
    intro hnorm
    have heq : lam = (lam.re : ℂ) := Complex.ext rfl him
    have habs : |lam.re| = 1 := by
      rw [heq, Complex.norm_real, Real.norm_eq_abs] at hnorm
      exact hnorm
    have hre1 : lam.re = 1 := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with hpos | hneg
      · exact hpos
      · linarith
    exact hlam_ne1 (Complex.ext hre1 him)
  suffices hlt_case : ∀ (μ : ℂ), HasLFTMultiplier M μ → 0 < μ.re → μ.im = 0 → ‖μ‖ < 1 →
      ∃ z₀ z₁ : OnePoint ℂ, z₀ ≠ z₁ ∧ M • z₀ = z₀ ∧ M • z₁ = z₁ ∧
        (∀ x : OnePoint ℂ, x ≠ z₁ →
          Tendsto (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ M • y)^[n] x) atTop (𝓝 z₀)) ∧
        (∀ x : OnePoint ℂ, x ≠ z₀ →
          Tendsto (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ M⁻¹ • y)^[n] x) atTop (𝓝 z₁)) by
    rcases lt_or_gt_of_ne hnorm_ne1 with hlt | hgt
    · exact hlt_case lam hmult hre him hlt
    · refine hlt_case lam⁻¹ (hasLFTMultiplier_inv hmult) ?_ ?_ ?_
      · rw [Complex.inv_re]
        exact div_pos hre (Complex.normSq_pos.mpr (hasLFTMultiplier_ne_zero hmult))
      · rw [Complex.inv_im, him]; simp
      · rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ hgt
  intro μ hmult' hre' him' hlt'
  rw [hasLFTMultiplier_def] at hmult'
  rcases hmult' with ⟨z₀, z₁, S, hne, hz₀, hz₁, hSz₀, hSz₁, hconj⟩
  let M' := S * M * S⁻¹
  obtain ⟨hfwd, hbwd⟩ := diagonal_hyperbolic_orbit_tendsto hre' hlt' hconj
  have hconj_iter : ∀ (n : ℕ) (x : OnePoint ℂ),
      (fun y : OnePoint ℂ ↦ M • y)^[n] x =
        S⁻¹ • ((fun y : OnePoint ℂ ↦ M' • y)^[n] (S • x)) := by
    intro n x
    have hpow : M ^ n = S⁻¹ * M' ^ n * S := by dsimp only [M']; rw [conj_pow]; group
    calc (fun y : OnePoint ℂ ↦ M • y)^[n] x
        = (M ^ n) • x := (pow_smul_onePoint M n x).symm
      _ = (S⁻¹ * M' ^ n * S) • x := by rw [hpow]
      _ = S⁻¹ • ((M' ^ n) • (S • x)) := by rw [mul_smul, mul_smul]
      _ = S⁻¹ • ((fun y : OnePoint ℂ ↦ M' • y)^[n] (S • x)) := by rw [pow_smul_onePoint]
  have hconj_inv_iter : ∀ (n : ℕ) (x : OnePoint ℂ),
      (fun y : OnePoint ℂ ↦ M⁻¹ • y)^[n] x =
        S⁻¹ • ((fun y : OnePoint ℂ ↦ M'⁻¹ • y)^[n] (S • x)) := by
    intro n x
    have hpow : (M⁻¹) ^ n = S⁻¹ * (M'⁻¹) ^ n * S := by
      have hMinv : M'⁻¹ = S * M⁻¹ * S⁻¹ := by
        dsimp only [M']; rw [mul_inv_rev, mul_inv_rev, inv_inv]; group
      rw [hMinv, conj_pow]; group
    calc (fun y : OnePoint ℂ ↦ M⁻¹ • y)^[n] x
        = ((M⁻¹) ^ n) • x := (pow_smul_onePoint M⁻¹ n x).symm
      _ = (S⁻¹ * (M'⁻¹) ^ n * S) • x := by rw [hpow]
      _ = S⁻¹ • (((M'⁻¹) ^ n) • (S • x)) := by rw [mul_smul, mul_smul]
      _ = S⁻¹ • ((fun y : OnePoint ℂ ↦ M'⁻¹ • y)^[n] (S • x)) := by rw [pow_smul_onePoint]
  have hSinv_0 : S⁻¹ • ((0 : ℂ) : OnePoint ℂ) = z₀ := by
    rw [← hSz₀, inv_smul_smul]
  have hSinv_inf : S⁻¹ • (OnePoint.infty : OnePoint ℂ) = z₁ := by
    rw [← hSz₁, inv_smul_smul]
  refine ⟨z₀, z₁, hne, hz₀, hz₁, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hSx_ne : S • x ≠ OnePoint.infty := by
      intro hinf; exact hx ((Homeomorph.smul S).injective (hinf.trans hSz₁.symm))
    have hcomp :=
      ((continuous_const_smul S⁻¹ : Continuous fun y : OnePoint ℂ ↦ S⁻¹ • y).tendsto
        ((0 : ℂ) : OnePoint ℂ)).comp (hfwd (S • x) hSx_ne)
    rw [hSinv_0] at hcomp
    simp_rw [hconj_iter]
    exact hcomp
  · have hSx_ne : S • x ≠ ((0 : ℂ) : OnePoint ℂ) := by
      intro h0; exact hx ((Homeomorph.smul S).injective (h0.trans hSz₀.symm))
    have hcomp :=
      ((continuous_const_smul S⁻¹ : Continuous fun y : OnePoint ℂ ↦ S⁻¹ • y).tendsto
        OnePoint.infty).comp (hbwd (S • x) hSx_ne)
    rw [hSinv_inf] at hcomp
    simp_rw [hconj_inv_iter]
    exact hcomp

end OrbitLimits

end Papers.arxiv_2207_05274
