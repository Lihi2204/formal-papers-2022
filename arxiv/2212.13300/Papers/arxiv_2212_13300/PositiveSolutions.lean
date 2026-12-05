module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elves Alves de Barros e Silva, Sergio H.
   Monari Soares, "Semilinear elliptic problems in $\mathbb{R}^N$: the interplay between the
   potential and the nonlinear term", arXiv:2212.13300v2, https://arxiv.org/abs/2212.13300.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13300.Estimates
public import Papers.arxiv_2212_13300.Variational

/-!
# Existence of Positive and Negative Solutions

Formalizes the main positive-solution theorems of `arXiv:2212.13300v2` (Sections 1 and 4):
Theorem 1.1, Theorem 4.1, Theorem 1.2,
Theorem 4.2, and the positive/negative pair remark (`main.tex` line 255).

## Main declarations

* `Papers.arxiv_2212_13300.satisfiesV1With_of_eqOn_ball`: transfers `(V_1)` parameters across
  potentials agreeing on `Metric.ball 0 R`.
* `Papers.arxiv_2212_13300.exists_pos_solution_of_satisfiesV1With_satisfiesV2`,
  `Papers.arxiv_2212_13300.exists_pos_solution_of_satisfiesV1_satisfiesV2`: Theorem 1.1.
* `Papers.arxiv_2212_13300.exists_pos_solution_of_satisfiesV1With_satisfiesV3`,
  `Papers.arxiv_2212_13300.exists_pos_solution_of_satisfiesV1_satisfiesV3`: Theorem 4.1
  (`\label{resultalso}`, `S₀ = 0` with `R`-independent threshold using the sharp penalization
  factor `k = 2θ / (θ - 2)`).
* `Papers.arxiv_2212_13300.exists_pos_solution_of_satisfiesV1With_satisfiesV4`,
  `Papers.arxiv_2212_13300.exists_pos_solution_of_satisfiesV1_satisfiesV4`: Theorem 1.2.
* `Papers.arxiv_2212_13300.exists_pos_solution_of_satisfiesV1With_satisfiesV6`,
  `Papers.arxiv_2212_13300.exists_pos_solution_of_satisfiesV1_satisfiesV6`: Theorem 4.2
  (`\label{thm4.2}`, `S₀ = 0` with `R`-independent thresholds).
* `Papers.arxiv_2212_13300.exists_pos_and_neg_solutions_of_satisfiesV1With_satisfiesV2`,
  `Papers.arxiv_2212_13300.exists_pos_and_neg_solutions_of_satisfiesV1_satisfiesV2`,
  `Papers.arxiv_2212_13300.exists_pos_and_neg_solutions_of_satisfiesV1With_satisfiesV4`,
  `Papers.arxiv_2212_13300.exists_pos_and_neg_solutions_of_satisfiesV1_satisfiesV4`:
  simultaneous positive and negative solutions (`main.tex` line 255).

## Source correspondence

* `main.tex` (`arXiv:2212.13300v2`):
  Theorem 1.1, Theorem 4.1, Theorem 1.2,
  Theorem 4.2, `(4.1)`--`(4.4)`, and line 255.

## Implementation notes

* In `arXiv:2212.13300v2`, `SatisfiesV3` formalizes the normalized `(V_2)` bound
  `\widetilde{\Lambda}(R) ≥ \widetilde{\Lambda}^*` (`main.tex:188`), `SatisfiesV4` formalizes
  `v2` `(V_3)` (`main.tex:221`), and `SatisfiesV6` formalizes `v2` `(V_5)`/`(V_6)`
  (`main.tex:1101, 1111`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13300

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Interval NNReal Topology

section AuxPositiveSolutions

private theorem ball_subset_ball_zero_of_lt {N : ℕ} {x₀ : RN N} {r₀ R : ℝ} (hR : ‖x₀‖ + r₀ < R) :
    ball x₀ r₀ ⊆ ball (0 : RN N) R := fun x hx ↦ by
  rw [mem_ball_zero_iff]
  have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa only [sub_add_cancel] using norm_add_le (x - x₀) x₀
  have hdx : ‖x - x₀‖ < r₀ := by simpa only [dist_eq_norm] using mem_ball.mp hx
  linarith

/-- Transfers `(V_1)` parameters `(x₀, r₀, V_inf, α, volBd)` from a baseline potential `V₀` to
every continuous potential `V` agreeing with `V₀` on `ball 0 r_in` and nonnegative outside. -/
theorem satisfiesV1With_of_eqOn_ball {N : ℕ} (hN : 3 ≤ N) {V₀ : RN N → ℝ}
    (hV₀ : SatisfiesV1 N V₀) {r_in : ℝ} (hneg : negPotSet V₀ ⊆ ball (0 : RN N) r_in)
    (hloc : (∀ x, 0 ≤ V₀ x) →
      ∃ x₀ r₀ V_inf, HasLocalPotBound V₀ x₀ r₀ V_inf ∧ ‖x₀‖ + r₀ < r_in) :
    ∃ x₀ r₀ V_inf α volBd, 0 < r₀ ∧ 0 ≤ V_inf ∧ 0 ≤ α ∧ 0 ≤ volBd ∧
      α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N ∧ ‖x₀‖ + r₀ < r_in ∧
      ∀ {V : RN N → ℝ}, Continuous V → EqOn V V₀ (ball (0 : RN N) r_in) →
        (∀ x, r_in ≤ ‖x‖ → 0 ≤ V x) → SatisfiesV1With N V x₀ r₀ V_inf α volBd := by
  by_cases hne : (negPotSet V₀).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_norm : ‖x₀‖ < r_in := mem_ball_zero_iff.mp (hneg hx₀)
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp (isOpen_negPotSet hV₀.continuous) x₀ hx₀
    let r₀ : ℝ := min r₁ ((r_in - ‖x₀‖) / 2)
    have hr₀ : 0 < r₀ := lt_min hr₁ (half_pos (sub_pos.mpr hx₀_norm))
    have hrad : ‖x₀‖ + r₀ < r_in := by linarith [min_le_right r₁ ((r_in - ‖x₀‖) / 2)]
    have hball_sub : ball x₀ r₀ ⊆ negPotSet V₀ :=
      (ball_subset_ball (min_le_left _ _)).trans hball₁
    obtain ⟨α, hα, hneg_lb, hsmall, _, _⟩ := hV₀.exists_alpha hN
    have hbdd₀ : Bornology.IsBounded (negPotSet V₀) := by
      rcases hV₀.2 with ⟨hnn, _⟩ | ⟨_, hbdd, _⟩
      · exact (not_lt_of_ge (hnn x₀) (mem_negPotSet_iff.mp hx₀)).elim
      · exact hbdd
    refine ⟨x₀, r₀, 0, α, volume.real (negPotSet V₀), hr₀, le_rfl, hα,
      ENNReal.toReal_nonneg, hsmall, hrad, fun {V} hVc hEq hnn_ext ↦ ?_⟩
    have hneg_eq : negPotSet V = negPotSet V₀ := by
      ext x; simp only [mem_negPotSet_iff]; constructor
      · intro hx
        have hxr : x ∈ ball (0 : RN N) r_in := mem_ball_zero_iff.mpr (by
          by_contra hge; exact hx.not_ge (hnn_ext x (not_lt.mp hge)))
        rwa [← hEq hxr]
      · intro hx; rwa [hEq (hneg hx)]
    refine ⟨hVc, hr₀, le_rfl, fun x hx ↦ ?_, hα, ENNReal.toReal_nonneg,
      hneg_eq ▸ hbdd₀, by rw [hneg_eq], fun x hx ↦ ?_, hsmall⟩
    · have hx_neg : x ∈ negPotSet V₀ := hball_sub hx
      rw [hEq (hneg hx_neg)]; exact (mem_negPotSet_iff.mp hx_neg).le
    · have hx_neg : x ∈ negPotSet V₀ := hneg_eq ▸ mem_negPotSet_iff.mpr hx
      rw [hEq (hneg hx_neg)]; exact hneg_lb x (mem_negPotSet_iff.mp hx_neg)
  · have hnn : ∀ x, 0 ≤ V₀ x :=
      negPotSet_eq_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hne)
    obtain ⟨x₀, r₀, V_inf, ⟨hVinf, hr₀, hbd⟩, hrad⟩ := hloc hnn
    refine ⟨x₀, r₀, V_inf, 0, 0, hr₀, hVinf.le, le_rfl, le_rfl,
      by simpa only [zero_mul] using bestSobolevConst_pos hN, hrad, fun {V} hVc hEq hnn_ext ↦ ?_⟩
    have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ by
      by_cases hx : ‖x‖ < r_in
      · rw [hEq (mem_ball_zero_iff.mpr hx)]; exact hnn x
      · exact hnn_ext x (not_lt.mp hx)
    have hneg_empty : negPotSet V = ∅ := negPotSet_eq_empty_iff.mpr hV_nn
    refine ⟨hVc, hr₀, hVinf.le, fun x hx ↦ ?_, le_rfl, le_rfl,
      by rw [hneg_empty]; exact Bornology.isBounded_empty, by rw [hneg_empty]; simp,
      fun x hx ↦ (not_lt_of_ge (hV_nn x) hx).elim,
      by simpa only [zero_mul] using bestSobolevConst_pos hN⟩
    rw [hEq (ball_subset_ball_zero_of_lt hrad hx)]; exact hbd x hx

private theorem abs_le_of_continuous_of_ae_abs_le {N : ℕ} {u_raw u_cont : RN N → ℝ}
    (hcont : Continuous u_cont) (hu_ae : u_raw =ᵐ[volume] u_cont) {M : ℝ}
    (h_ae : ∀ᵐ x : RN N, |u_raw x| ≤ M) (x : RN N) : |u_cont x| ≤ M := by
  by_contra hlt; push Not at hlt
  have hpos : 0 < volume {y : RN N | M < |u_cont y|} :=
    (isOpen_lt continuous_const (continuous_abs.comp hcont)).measure_pos volume ⟨x, hlt⟩
  refine hpos.ne' (measure_mono_null (t := {y : RN N | ¬ (|u_raw y| ≤ M ∧ u_raw y = u_cont y)})
    (fun y hy ⟨h1, h2⟩ ↦ not_lt_of_ge (h2 ▸ h1) hy) ?_)
  exact ae_iff.mp (h_ae.and hu_ae)

private theorem abs_rpow_sub_one_le_mul_rpow {q M t s : ℝ} (hq : 2 < q) (hM : 0 ≤ M)
    (ht : 0 ≤ t) (hs : |s| ≤ M * t) : |s| ^ (q - 1) ≤ M ^ (q - 2) * t ^ (q - 2) * |s| := by
  by_cases hs0 : s = 0
  · subst hs0; simp [Real.zero_rpow (by linarith : q - 1 ≠ 0)]
  · have hs_pos : 0 < |s| := abs_pos.mpr hs0
    have hq2 : 0 < q - 2 := sub_pos.mpr hq
    calc |s| ^ (q - 1)
        = |s| ^ (q - 2) * |s| := by
            rw [← Real.rpow_add_one hs_pos.ne']; congr 1; ring
      _ ≤ (M * t) ^ (q - 2) * |s| :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg s) hs hq2.le) hs_pos.le
      _ = M ^ (q - 2) * t ^ (q - 2) * |s| := by rw [Real.mul_rpow hM ht]

private theorem rpow_nat_sub_two_le_one (N : ℕ) {R r : ℝ} (hR : 0 < R) (hr : R ≤ r) :
    (R / r) ^ (N - 2) ≤ 1 :=
  pow_le_one₀ (div_nonneg hR.le (hR.trans_le hr).le) ((div_le_one (hR.trans_le hr)).mpr hr)

private theorem pot_lower_of_satisfiesV2_rpow {N : ℕ} (hN : 3 ≤ N) {V : RN N → ℝ}
    {q R Λ Λ_tilde : ℝ} (hV2 : SatisfiesV2 N V q R Λ)
    (hΛ_le : Λ_tilde * R ^ (((N : ℝ) - 2) * (q - 2)) ≤ Λ) {x : RN N} (hx : R < ‖x‖) :
    Λ_tilde * ((R / ‖x‖) ^ (N - 2)) ^ (q - 2) ≤ V x := by
  have hR : 0 < R := hV2.2.1
  have hx_pos : 0 < ‖x‖ := hR.trans hx
  have hx_pow_pos : 0 < ‖x‖ ^ (((N : ℝ) - 2) * (q - 2)) := Real.rpow_pos_of_pos hx_pos _
  have heq : ((R / ‖x‖) ^ (N - 2)) ^ (q - 2) =
      R ^ (((N : ℝ) - 2) * (q - 2)) / ‖x‖ ^ (((N : ℝ) - 2) * (q - 2)) := by
    rw [← Real.rpow_natCast (R / ‖x‖) (N - 2), ← Real.rpow_mul (div_nonneg hR.le hx_pos.le),
      Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat, Real.div_rpow hR.le hx_pos.le _]
  rw [heq, mul_div_assoc', div_le_iff₀ hx_pow_pos, mul_comm (V x)]
  exact hΛ_le.trans (hV2.2.2 x hx.le)

private theorem exp_neg_div_rpow_le_of_decay {N : ℕ} (hN : 3 ≤ N) {R r q â M₁ s : ℝ}
    (hR : 0 < R) (hr : R < r) (hq : 0 < q) (hâ : 0 < â) (hM₁ : 0 < M₁) (hs0 : 0 < s)
    (hs_le : s ≤ M₁ * (R / r) ^ (N - 2)) :
    Real.exp (-â / s ^ q) ≤ Real.exp (-(â / M₁ ^ q) * (r / R) ^ (((N : ℝ) - 2) * q)) := by
  have hr_pos : 0 < r := hR.trans hr
  have hpow_le : s ^ q ≤ M₁ ^ q * (R / r) ^ (((N : ℝ) - 2) * q) := by
    calc s ^ q
        ≤ (M₁ * (R / r) ^ (N - 2)) ^ q := Real.rpow_le_rpow hs0.le hs_le hq.le
      _ = M₁ ^ q * ((R / r) ^ (N - 2)) ^ q := Real.mul_rpow hM₁.le (by positivity)
      _ = M₁ ^ q * (R / r) ^ (((N : ℝ) - 2) * q) := by
            rw [← Real.rpow_natCast (R / r) (N - 2), ← Real.rpow_mul (by positivity),
              Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]
  have hinv_eq : (R / r) ^ (((N : ℝ) - 2) * q) = ((r / R) ^ (((N : ℝ) - 2) * q))⁻¹ := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  have hbig_pos : 0 < (r / R) ^ (((N : ℝ) - 2) * q) := Real.rpow_pos_of_pos (div_pos hr_pos hR) _
  have hsq_le : s ^ q ≤ M₁ ^ q / (r / R) ^ (((N : ℝ) - 2) * q) := by
    rwa [hinv_eq, ← div_eq_mul_inv] at hpow_le
  have hdiv_le : (â / M₁ ^ q) * (r / R) ^ (((N : ℝ) - 2) * q) ≤ â / s ^ q := by
    have heq : (â / M₁ ^ q) * (r / R) ^ (((N : ℝ) - 2) * q) =
        â / (M₁ ^ q / (r / R) ^ (((N : ℝ) - 2) * q)) := by
      field_simp [(Real.rpow_pos_of_pos hM₁ q).ne', hbig_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_left hâ.le (Real.rpow_pos_of_pos hs0 q) hsq_le
  rw [Real.exp_le_exp]; linarith [show -â / s ^ q = -(â / s ^ q) by ring]

private theorem exists_penG_pos_sol_with_uniform_decay {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) {f : RN N → ℝ → ℝ}
    {q a₁ a₂ p θ S₀ : ℝ} (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ (M_unif : ℝ) (M_of_R : ℝ → ℝ), 0 < M_unif ∧ (∀ R, 0 < M_of_R R) ∧
      (S₀ = 0 → ∀ R, M_of_R R = M_unif) ∧
      ∀ {R : ℝ}, ‖x₀‖ + r₀ < R →
        ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
          (∀ x, R ≤ ‖x‖ → 0 < V x) →
            ∃ (u : WeightedD12 N V (hVW.isAdmissiblePot hN)) (u_cont : RN N → ℝ),
              u ≠ 0 ∧ IsWeakSol V (penG V f R (penK θ)) u ∧
              Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧
              (∀ x, 0 < u_cont x) ∧ (∀ x, |u_cont x| ≤ M_of_R R) ∧
              (∀ x, R ≤ ‖x‖ → |u_cont x| ≤ M_of_R R * (R / ‖x‖) ^ (N - 2)) := by
  obtain ⟨K_unif, hK_pos, d_mp, hd_pos, C_ar, hC_ar, hC_zero, hmp⟩ :=
    exists_uniform_mountainPass_bounds_and_sol hN x₀ hr₀ hV_inf hα hvol hsmall hf1 hf2 hf3
  obtain ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, -, hmoser⟩ :=
    exists_moser_linfty_constants hN hf2.1 hf2.2.1.le hf2.2.2.1 hf2.2.2.2.1 hα hvol
      (one_lt_penK hf3.1)
  let s_star : ℝ := TauCeti.sobolevConjugate N 2
  have hsub_pos : 0 < bestSobolevConst N - α * volBd ^ ((2 : ℝ) / (N : ℝ)) :=
    sub_pos.mpr hsmall
  let C_of_R : ℝ → ℝ := fun R ↦ Real.sqrt (K_unif⁻¹ *
    (bestSobolevConst N - α * volBd ^ ((2 : ℝ) / (N : ℝ)))⁻¹ *
    (d_mp + C_ar * volume.real (ball (0 : RN N) R)))
  let M_of_R : ℝ → ℝ := fun R ↦ max ((C₁ * (C_of_R R) ^ (p - 2) +
    C₂ * (C_of_R R) ^ (p - 1) + C₃) ^ (1 / (s_star - p)) * (1 + C_of_R R)) 1
  let C_unif : ℝ := Real.sqrt (K_unif⁻¹ *
    (bestSobolevConst N - α * volBd ^ ((2 : ℝ) / (N : ℝ)))⁻¹ * d_mp)
  let M_unif : ℝ := max ((C₁ * C_unif ^ (p - 2) + C₂ * C_unif ^ (p - 1) + C₃) ^
    (1 / (s_star - p)) * (1 + C_unif)) 1
  have hM_unif_pos : 0 < M_unif := zero_lt_one.trans_le (le_max_right _ _)
  have hM_R_pos : ∀ R, 0 < M_of_R R := fun _ ↦ zero_lt_one.trans_le (le_max_right _ _)
  have hM_eq_unif : S₀ = 0 → ∀ R, M_of_R R = M_unif := fun hS0 R ↦ by
    have hCeq : C_of_R R = C_unif := by dsimp [C_of_R, C_unif]; rw [hC_zero hS0, zero_mul, add_zero]
    dsimp [M_of_R, M_unif]; rw [hCeq]
  refine ⟨M_unif, M_of_R, hM_unif_pos, hM_R_pos, hM_eq_unif, fun {R} hR_gt {V} hVW hV_pos ↦ ?_⟩
  let hV : IsAdmissiblePot N V := hVW.isAdmissiblePot hN
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  have hR_pos : 0 < R := by linarith [norm_nonneg x₀]
  have hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x := fun x hx ↦ (hV_pos x hx.le).le
  obtain ⟨u, hu_ne, hu_nn, hu_sol, -, hu_norm, -⟩ := hmp hR_gt hVW hV_pos
  have hL_le : ‖WeightedD12.toL2StarL u‖ ≤ C_of_R R := by
    have hsob := WeightedD12.norm_toL2Star_sq_le_of_satisfiesV1With hVW u
    have hsq : ‖WeightedD12.toL2StarL u‖ ^ 2 ≤ (C_of_R R) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have h1 : ‖WeightedD12.toL2StarL u‖ ^ 2 ≤
          (bestSobolevConst N - α * volBd ^ ((2 : ℝ) / (N : ℝ)))⁻¹ * ‖u‖ ^ 2 :=
        (le_inv_mul_iff₀ hsub_pos).mpr hsob
      exact h1.trans ((mul_le_mul_of_nonneg_left hu_norm (inv_nonneg.mpr hsub_pos.le)).trans_eq
        (by ring))
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have hg1 := satisfiesG1_penG (f := f) hR_pos (one_lt_penK hf3.1) hV_ext
  have hg2 := satisfiesG2_penG (penK_pos hf3.1) hV_ext hf2
  obtain ⟨hu_top, hu_abs_L, -⟩ := hmoser hR_pos hV hVW.2.2.2.2.2.2.2.2.1
    (by simpa only [negPotSet_def] using hVW.2.2.2.2.2.2.2.1) hg1 hg2 hu_sol
  have hML_le : (C₁ * ‖WeightedD12.toL2StarL u‖ ^ (p - 2) +
      C₂ * ‖WeightedD12.toL2StarL u‖ ^ (p - 1) + C₃) ^ (1 / (s_star - p)) *
      (1 + ‖WeightedD12.toL2StarL u‖) ≤ M_of_R R := by
    have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hf2.2.2.1.le
    have hp1 : 0 ≤ p - 1 := by linarith [hf2.2.2.1]
    have hsp : 0 ≤ 1 / (s_star - p) := div_nonneg zero_le_one (sub_pos.mpr hf2.2.2.2.1).le
    have hL_nn : 0 ≤ ‖WeightedD12.toL2StarL u‖ := norm_nonneg _
    have hbase : C₁ * ‖WeightedD12.toL2StarL u‖ ^ (p - 2) +
        C₂ * ‖WeightedD12.toL2StarL u‖ ^ (p - 1) + C₃ ≤
        C₁ * (C_of_R R) ^ (p - 2) + C₂ * (C_of_R R) ^ (p - 1) + C₃ :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL_nn hL_le hp2) hC₁)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL_nn hL_le hp1) hC₂)) le_rfl
    have hpow := Real.rpow_le_rpow (by positivity) hbase hsp
    exact (mul_le_mul hpow (by linarith) (by positivity) (by positivity)).trans (le_max_left _ _)
  have hu_abs_M : ∀ᵐ x : RN N, |u.val x| ≤ M_of_R R :=
    hu_abs_L.mono fun _ hx ↦ hx.trans hML_le
  obtain ⟨u_cont, ⟨hcont, hu_ae⟩, -⟩ := weakSol_exists_continuous_ae_eq hg2 hu_sol hu_top
  have hdec := weakSol_exterior_decay_cont_of_ae_le hg1 hu_sol (hM_R_pos R).le hu_abs_M hcont hu_ae
  have hu_pos : ∀ x : RN N, 0 < u_cont x := by
    let M_top : ℝ := (eLpNorm u.val ⊤ volume).toReal
    obtain ⟨C_f, hC_f, hf_bd⟩ := exists_abs_f_le_rpow_of_le hf1 hf2 M_top
    refine weakSol_pos_everywhere_of_nonneg_ne_zero hu_sol hu_ne hu_nn hu_top hcont hu_ae
      fun _ _ _ ↦ ⟨C_f * M_top ^ (q - 2), mul_nonneg hC_f.le
        (Real.rpow_nonneg ENNReal.toReal_nonneg _), .of_forall fun x _ s hs0 hs_le ↦ ?_⟩
    have hpen_le : |penG V f R (penK θ) x s| ≤ |f x s| := by
      by_cases hx : ‖x‖ ≤ R
      · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · rw [penG_eq_zero_of_nonpos V f R (penK θ) x le_rfl, hf1.map_zero x]
        · rw [penG_eq_f_of_le_of_pos V f (penK θ) hx hs_pos]
      · exact abs_penG_le_abs_f (penK_pos hf3.1) (fun hxR ↦ (hV_pos x hxR.le).le) s
    have hpow : s ^ (q - 1) ≤ M_top ^ (q - 2) * s := by
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simp [Real.zero_rpow (by linarith [hf1.2.1] : q - 1 ≠ 0)]
      · calc s ^ (q - 1)
            = s ^ (q - 2) * s := by
                rw [← Real.rpow_add_one hs_pos.ne']; congr 1; ring
          _ ≤ M_top ^ (q - 2) * s :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hs0 hs_le (sub_pos.mpr hf1.2.1).le) hs0
    have habs_s : |s| ≤ M_top := by rwa [abs_of_nonneg hs0]
    have htot : |penG V f R (penK θ) x s| ≤ C_f * M_top ^ (q - 2) * s := by
      calc |penG V f R (penK θ) x s|
          ≤ |f x s| := hpen_le
        _ ≤ C_f * |s| ^ (q - 1) := hf_bd x s habs_s
        _ = C_f * s ^ (q - 1) := by rw [abs_of_nonneg hs0]
        _ ≤ C_f * (M_top ^ (q - 2) * s) := mul_le_mul_of_nonneg_left hpow hC_f.le
        _ = C_f * M_top ^ (q - 2) * s := by ring
    linarith [(abs_le.mp htot).1]
  exact ⟨u, u_cont, hu_ne, hu_sol, hcont, hu_ae, hu_pos,
    abs_le_of_continuous_of_ae_abs_le hcont hu_ae hu_abs_M, hdec⟩

private theorem isWeakSol_of_penG_ae {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {f : RN N → ℝ → ℝ} {R θ : ℝ} {u : WeightedD12 N V hV}
    (hu_sol : IsWeakSol V (penG V f R (penK θ)) u)
    (heq : ∀ᵐ x : RN N, penG V f R (penK θ) x (u.val x) = f x (u.val x)) :
    IsWeakSol V f u := fun v ↦ by
  obtain ⟨hint, hid⟩ := hu_sol v
  have hae : (fun x ↦ penG V f R (penK θ) x (u.val x) * v.val x) =ᵐ[volume]
      fun x ↦ f x (u.val x) * v.val x := heq.mono fun _ hx ↦ by dsimp only; rw [hx]
  exact ⟨hint.congr hae, hid.trans (integral_congr_ae hae)⟩

end AuxPositiveSolutions

/-! ### 1. Power-type regime: Theorems 1.1 and 4.1 -/

/-- **Theorem 1.1 and Theorem 4.1, uniform family form**:
given `(V_1)` parameters `(x₀, r₀, V_inf, α, volBd)` with `α * volBd ^ (2/N) < S` and
`(f_1)`--`(f_3)`, there exists `Λ_tilde_star > 0` (independent of `R > ‖x₀‖ + r₀` when `S₀ = 0`,
yielding `Λ_star R := Λ_tilde_star * R ^ ((N - 2) * (q - 2))`) such that for every `V` with those
`(V_1)` parameters satisfying `(V_2)` with `Λ ≥ Λ_star R` (or `(V_3)` with `Λ ≥ Λ_tilde_star` when
`S₀ = 0`), `-\Delta u + V(x)u = f(x, u)` admits a nontrivial positive weak and distributional
solution `u` with continuous representative `u_cont > 0` everywhere on `ℝ^N`. -/
theorem exists_pos_solution_of_satisfiesV1With_rpow {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) {f : RN N → ℝ → ℝ}
    {q a₁ a₂ p θ S₀ : ℝ} (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ (Λ_tilde_unif : ℝ) (Λ_tilde_of_R : ℝ → ℝ),
      0 < Λ_tilde_unif ∧ (∀ R, 0 < Λ_tilde_of_R R) ∧
      (S₀ = 0 → ∀ R, Λ_tilde_of_R R = Λ_tilde_unif) ∧
      ∀ {R Λ : ℝ}, ‖x₀‖ + r₀ < R →
        Λ_tilde_of_R R * R ^ (((N : ℝ) - 2) * (q - 2)) ≤ Λ →
        ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
          SatisfiesV2 N V q R Λ →
            ∃ (u : WeightedD12 N V (hVW.isAdmissiblePot hN)) (u_cont : RN N → ℝ),
              u ≠ 0 ∧ IsWeakSol V f u ∧ IsDistributionalSol hN V f u.toD12 ∧
              Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x) := by
  obtain ⟨M_unif, M_of_R, hM_unif, hM_R, hM_eq, hcore⟩ :=
    exists_penG_pos_sol_with_uniform_decay hN x₀ hr₀ hV_inf hα hvol hsmall hf1 hf2 hf3
  choose C_of_M hC_of_M hf_of_M using fun M : ℝ ↦ exists_abs_f_le_rpow_of_le hf1 hf2 M
  let Λ_tilde_unif : ℝ := penK θ * C_of_M M_unif * M_unif ^ (q - 2)
  let Λ_tilde_of_R : ℝ → ℝ := fun R ↦ penK θ * C_of_M (M_of_R R) * (M_of_R R) ^ (q - 2)
  have hk_pos : 0 < penK θ := penK_pos hf3.1
  refine ⟨Λ_tilde_unif, Λ_tilde_of_R,
    mul_pos (mul_pos hk_pos (hC_of_M M_unif)) (Real.rpow_pos_of_pos hM_unif _),
    fun R ↦ mul_pos (mul_pos hk_pos (hC_of_M (M_of_R R))) (Real.rpow_pos_of_pos (hM_R R) _),
    fun hS0 R ↦ by dsimp [Λ_tilde_of_R, Λ_tilde_unif]; rw [hM_eq hS0 R],
    fun {R Λ} hR_gt hΛ_le {V} hVW hV2 ↦ ?_⟩
  have hR_pos : 0 < R := hV2.2.1
  obtain ⟨u, u_cont, hu_ne, hu_sol, hcont, hu_ae, hu_pos, -, hdec⟩ :=
    hcore hR_gt hVW (fun _ hx ↦ hV2.pot_pos_of_le_norm hx)
  have hpen_eq : ∀ᵐ x : RN N, penG V f R (penK θ) x (u.val x) = f x (u.val x) := by
    filter_upwards [hu_ae] with x hux
    have hu_nn_x : 0 ≤ u.val x := hux ▸ (hu_pos x).le
    refine penG_eq_f_of_nonneg_of_bound hu_nn_x (hf1.map_zero x) fun hxR ↦ ?_
    have hux_le : u.val x ≤ M_of_R R * (R / ‖x‖) ^ (N - 2) := by
      rw [hux]; exact (le_abs_self _).trans (hdec x hxR.le)
    have hux_M : |u.val x| ≤ M_of_R R := by
      rw [abs_of_nonneg hu_nn_x]
      exact hux_le.trans (mul_le_of_le_one_right (hM_R R).le
        (rpow_nat_sub_two_le_one N hR_pos hxR.le))
    have hV_lb : Λ_tilde_of_R R * ((R / ‖x‖) ^ (N - 2)) ^ (q - 2) ≤ V x :=
      pot_lower_of_satisfiesV2_rpow hN hV2 hΛ_le hxR
    calc |f x (u.val x)|
        ≤ C_of_M (M_of_R R) * |u.val x| ^ (q - 1) := hf_of_M (M_of_R R) x (u.val x) hux_M
      _ ≤ C_of_M (M_of_R R) * ((M_of_R R) ^ (q - 2) * ((R / ‖x‖) ^ (N - 2)) ^ (q - 2) *
            |u.val x|) :=
          mul_le_mul_of_nonneg_left (abs_rpow_sub_one_le_mul_rpow hf1.2.1 (hM_R R).le
            (pow_nonneg (by positivity) _) (by rwa [abs_of_nonneg hu_nn_x]))
            (hC_of_M (M_of_R R)).le
      _ = (1 / penK θ) * (Λ_tilde_of_R R * ((R / ‖x‖) ^ (N - 2)) ^ (q - 2)) * u.val x := by
          rw [abs_of_nonneg hu_nn_x]; dsimp [Λ_tilde_of_R]; field_simp [hk_pos.ne']
      _ ≤ (1 / penK θ) * V x * u.val x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hV_lb (one_div_pos.mpr hk_pos).le) hu_nn_x
  have hws : IsWeakSol V f u := isWeakSol_of_penG_ae hu_sol hpen_eq
  exact ⟨u, u_cont, hu_ne, hws, hws.isDistributionalSol, hcont, hu_ae, hu_pos⟩

/-- **Theorem 1.1**: under `(V_1)`--`(V_2)` and `(f_1)`--`(f_3)`, there exists
`Λ_star > 0` such that for every `Λ ≥ Λ_star` and every potential `V` with `(V_1)` parameters
`(x₀, r₀, V_inf, α, volBd)` satisfying `(V_2)`, `-\Delta u + V(x)u = f(x, u)` admits a positive
solution. -/
theorem exists_pos_solution_of_satisfiesV1With_satisfiesV2 {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd R : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) (hR : ‖x₀‖ + r₀ < R)
    {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ S₀ : ℝ}
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ Λ_star > 0, ∀ {Λ : ℝ}, Λ_star ≤ Λ →
      ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
        SatisfiesV2 N V q R Λ →
          ∃ (u : WeightedD12 N V (hVW.isAdmissiblePot hN)) (u_cont : RN N → ℝ),
            u ≠ 0 ∧ IsWeakSol V f u ∧ IsDistributionalSol hN V f u.toD12 ∧
            Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x) := by
  obtain ⟨_, Λ_tilde_of_R, _, hΛ_pos, -, hmain⟩ :=
    exists_pos_solution_of_satisfiesV1With_rpow hN x₀ hr₀ hV_inf hα hvol hsmall hf1 hf2 hf3
  have hR_pos : 0 < R := by linarith [norm_nonneg x₀]
  exact ⟨Λ_tilde_of_R R * R ^ (((N : ℝ) - 2) * (q - 2)),
    mul_pos (hΛ_pos R) (Real.rpow_pos_of_pos hR_pos _),
    fun {Λ} hΛ {V} hVW hV2 ↦ hmain hR hΛ hVW hV2⟩

/-- **Theorem 1.1, baseline-potential form**: starting from a baseline potential
`V₀` satisfying `(V_1)` with `negPotSet V₀ ⊆ ball 0 r_in` (and `‖x₀‖ + r₀ < r_in` when `V₀ ≥ 0`)
and any `R > r_in`, there is `Λ_star > 0` such that any continuous `V` agreeing with `V₀` on
`ball 0 r_in`, nonnegative outside `ball 0 r_in`, and satisfying `(V_2)` with `Λ ≥ Λ_star` admits
a positive solution. -/
theorem exists_pos_solution_of_satisfiesV1_satisfiesV2 {N : ℕ} (hN : 3 ≤ N) {V₀ : RN N → ℝ}
    (hV₀ : SatisfiesV1 N V₀) {r_in R : ℝ} (hr_lt : r_in < R)
    (hneg : negPotSet V₀ ⊆ ball (0 : RN N) r_in)
    (hloc : (∀ x, 0 ≤ V₀ x) →
      ∃ x₀ r₀ V_inf, HasLocalPotBound V₀ x₀ r₀ V_inf ∧ ‖x₀‖ + r₀ < r_in)
    {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ S₀ : ℝ}
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ Λ_star > 0, ∀ {Λ : ℝ}, Λ_star ≤ Λ →
      ∀ {V : RN N → ℝ}, Continuous V → EqOn V V₀ (ball (0 : RN N) r_in) →
        (∀ x, r_in ≤ ‖x‖ → 0 ≤ V x) → SatisfiesV2 N V q R Λ →
          ∃ hA : IsAdmissiblePot N V,
            ∃ (u : WeightedD12 N V hA) (u_cont : RN N → ℝ),
              u ≠ 0 ∧ IsWeakSol V f u ∧ IsDistributionalSol hN V f u.toD12 ∧
              Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x) := by
  obtain ⟨x₀, r₀, V_inf, α, volBd, hr₀, hV_inf, hα, hvol, hsmall, hrad, htrans⟩ :=
    satisfiesV1With_of_eqOn_ball hN hV₀ hneg hloc
  obtain ⟨Λ_star, hΛ_pos, hmain⟩ :=
    exists_pos_solution_of_satisfiesV1With_satisfiesV2 hN x₀ hr₀ hV_inf hα hvol hsmall
      (hrad.trans hr_lt) hf1 hf2 hf3
  refine ⟨Λ_star, hΛ_pos, fun {Λ} hΛ {V} hVc hEq hnn_ext hV2 ↦ ?_⟩
  have hVW := htrans hVc hEq hnn_ext
  exact ⟨hVW.isAdmissiblePot hN, hmain hΛ hVW hV2⟩

/-- **Theorem 4.1**: when `S₀ = 0` in `(f_3)`, there exists
`Λ_tilde_star > 0` **independent of `R`** such that for every `R > ‖x₀‖ + r₀`, every
`Λ ≥ Λ_tilde_star`, and every `V` with `(V_1)` parameters `(x₀, r₀, V_inf, α, volBd)` satisfying
`(V_3)`, `-\Delta u + V(x)u = f(x, u)` admits a positive solution. -/
theorem exists_pos_solution_of_satisfiesV1With_satisfiesV3 {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) {f : RN N → ℝ → ℝ}
    {q a₁ a₂ p θ : ℝ} (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ 0) :
    ∃ Λ_tilde_star > 0, ∀ {R Λ : ℝ}, ‖x₀‖ + r₀ < R → Λ_tilde_star ≤ Λ →
      ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
        SatisfiesV3 N V q R Λ →
          ∃ (u : WeightedD12 N V (hVW.isAdmissiblePot hN)) (u_cont : RN N → ℝ),
            u ≠ 0 ∧ IsWeakSol V f u ∧ IsDistributionalSol hN V f u.toD12 ∧
            Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x) := by
  obtain ⟨Λ_tilde_unif, Λ_tilde_of_R, hΛ_pos, _, hΛ_eq, hmain⟩ :=
    exists_pos_solution_of_satisfiesV1With_rpow hN x₀ hr₀ hV_inf hα hvol hsmall hf1 hf2 hf3
  refine ⟨Λ_tilde_unif, hΛ_pos, fun {R Λ} hR_gt hΛ_le {V} hVW hV3 ↦ ?_⟩
  rw [← hΛ_eq rfl R] at hΛ_le
  exact hmain hR_gt
    (mul_le_mul_of_nonneg_right hΛ_le (Real.rpow_nonneg hV3.2.1.le _)) hVW hV3.satisfiesV2

/-- **Theorem 4.1, baseline-potential form**: under `(V_1)`, `(V_3)`,
`(f_1)`--`(f_2)`, and `(f_3)` with `S₀ = 0`, yields `Λ_tilde_star > 0` **independent of `R`**
giving a positive solution for every `R > r_in` and `Λ ≥ Λ_tilde_star`. -/
theorem exists_pos_solution_of_satisfiesV1_satisfiesV3 {N : ℕ} (hN : 3 ≤ N) {V₀ : RN N → ℝ}
    (hV₀ : SatisfiesV1 N V₀) {r_in : ℝ} (hneg : negPotSet V₀ ⊆ ball (0 : RN N) r_in)
    (hloc : (∀ x, 0 ≤ V₀ x) →
      ∃ x₀ r₀ V_inf, HasLocalPotBound V₀ x₀ r₀ V_inf ∧ ‖x₀‖ + r₀ < r_in)
    {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ : ℝ}
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ 0) :
    ∃ Λ_tilde_star > 0, ∀ {R Λ : ℝ}, r_in < R → Λ_tilde_star ≤ Λ →
      ∀ {V : RN N → ℝ}, Continuous V → EqOn V V₀ (ball (0 : RN N) r_in) →
        (∀ x, r_in ≤ ‖x‖ → 0 ≤ V x) → SatisfiesV3 N V q R Λ →
          ∃ hA : IsAdmissiblePot N V,
            ∃ (u : WeightedD12 N V hA) (u_cont : RN N → ℝ),
              u ≠ 0 ∧ IsWeakSol V f u ∧ IsDistributionalSol hN V f u.toD12 ∧
              Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x) := by
  obtain ⟨x₀, r₀, V_inf, α, volBd, hr₀, hV_inf, hα, hvol, hsmall, hrad, htrans⟩ :=
    satisfiesV1With_of_eqOn_ball hN hV₀ hneg hloc
  obtain ⟨Λ_star, hΛ_pos, hmain⟩ :=
    exists_pos_solution_of_satisfiesV1With_satisfiesV3 hN x₀ hr₀ hV_inf hα hvol hsmall hf1 hf2 hf3
  refine ⟨Λ_star, hΛ_pos, fun {R Λ} hR_gt hΛ {V} hVc hEq hnn_ext hV3 ↦ ?_⟩
  have hVW := htrans hVc hEq hnn_ext
  exact ⟨hVW.isAdmissiblePot hN, hmain (hrad.trans hR_gt) hΛ hVW hV3⟩

/-! ### 2. Exponential-flatness regime: Theorems 1.2 and 4.2 -/

/-- **Theorem 1.2 and Theorem 4.2, uniform family form**:
under `(V_1)` parameters `(x₀, r₀, V_inf, α, volBd)` and `(\widehat{f_1})`, `(f_2)`, `(f_3)`, there
exist `Λ_unif, μ_hat_unif > 0` (`S₀ = 0`, independent of `R`) and `Λ_of_R, μ_hat_of_R : ℝ → ℝ`
such that for all `R > ‖x₀‖ + r₀`, `Λ ≥ Λ_of_R R`, and `0 < μ ≤ μ_hat_of_R R / R ^ ((N - 2) * q)`
under `(V_4)` (or `0 < μ ≤ μ_hat_unif` under `(V_6)` when `S₀ = 0`), `-\Delta u + V(x)u = f(x, u)`
admits a nontrivial positive weak and distributional solution. -/
theorem exists_pos_solution_of_satisfiesV1With_exp {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) {f : RN N → ℝ → ℝ}
    {q a a₁ a₂ p θ S₀ : ℝ} (hf1h : SatisfiesF1Hat N f q a) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ (Λ_unif μ_hat_unif : ℝ) (Λ_of_R μ_hat_of_R : ℝ → ℝ),
      0 < Λ_unif ∧ 0 < μ_hat_unif ∧ (∀ R, 0 < Λ_of_R R) ∧ (∀ R, 0 < μ_hat_of_R R) ∧
      (S₀ = 0 → ∀ R, Λ_of_R R = Λ_unif ∧ μ_hat_of_R R = μ_hat_unif) ∧
      ∀ {R Λ μ : ℝ}, ‖x₀‖ + r₀ < R → Λ_of_R R ≤ Λ → 0 < μ →
        μ ≤ μ_hat_of_R R / R ^ (((N : ℝ) - 2) * q) →
        ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
          SatisfiesV4 N V q R Λ μ →
            ∃ (u : WeightedD12 N V (hVW.isAdmissiblePot hN)) (u_cont : RN N → ℝ),
              u ≠ 0 ∧ IsWeakSol V f u ∧ IsDistributionalSol hN V f u.toD12 ∧
              Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x) := by
  have hf1_aux : SatisfiesF1 N f 3 := hf1h.satisfiesF1 (q' := 3) (by norm_num)
  obtain ⟨M_unif, M_of_R, hM_unif, hM_R, hM_eq, hcore⟩ :=
    exists_penG_pos_sol_with_uniform_decay hN x₀ hr₀ hV_inf hα hvol hsmall hf1_aux hf2 hf3
  have hq : 0 < q := hf1h.2.1
  have ha : 0 < a := hf1h.2.2.1
  let â : ℝ := a / 2
  have hâ₀ : 0 < â := half_pos ha
  have hâ_lt : â < a := half_lt_self ha
  choose C_of_M hC_of_M hf_of_M using fun M : ℝ ↦
    exists_abs_f_le_exp_mul_of_le hf1h hf2 M hâ₀ hâ_lt
  have hk_pos : 0 < penK θ := penK_pos hf3.1
  let Λ_unif : ℝ := penK θ * C_of_M M_unif
  let Λ_of_R : ℝ → ℝ := fun R ↦ penK θ * C_of_M (M_of_R R)
  let μ_hat_unif : ℝ := â / M_unif ^ q
  let μ_hat_of_R : ℝ → ℝ := fun R ↦ â / (M_of_R R) ^ q
  refine ⟨Λ_unif, μ_hat_unif, Λ_of_R, μ_hat_of_R,
    mul_pos hk_pos (hC_of_M M_unif), div_pos hâ₀ (Real.rpow_pos_of_pos hM_unif q),
    fun R ↦ mul_pos hk_pos (hC_of_M (M_of_R R)),
    fun R ↦ div_pos hâ₀ (Real.rpow_pos_of_pos (hM_R R) q),
    fun hS0 R ↦ by
      dsimp [Λ_of_R, Λ_unif, μ_hat_of_R, μ_hat_unif]; rw [hM_eq hS0 R]; exact ⟨rfl, rfl⟩,
    fun {R Λ μ} hR_gt hΛ_le hμ_pos hμ_le {V} hVW hV4 ↦ ?_⟩
  have hR_pos : 0 < R := hV4.2.2.1
  obtain ⟨u, u_cont, hu_ne, hu_sol, hcont, hu_ae, hu_pos, -, hdec⟩ :=
    hcore hR_gt hVW (fun _ hx ↦ hV4.pot_pos_of_le_norm hx)
  have hpen_eq : ∀ᵐ x : RN N, penG V f R (penK θ) x (u.val x) = f x (u.val x) := by
    filter_upwards [hu_ae] with x hux
    have hu_nn_x : 0 ≤ u.val x := hux ▸ (hu_pos x).le
    refine penG_eq_f_of_nonneg_of_bound hu_nn_x (hf1h.map_zero x) fun hxR ↦ ?_
    have hu_pos_x : 0 < u.val x := hux ▸ hu_pos x
    have hux_le : u.val x ≤ M_of_R R * (R / ‖x‖) ^ (N - 2) := by
      rw [hux]; exact (le_abs_self _).trans (hdec x hxR.le)
    have hux_M : |u.val x| ≤ M_of_R R := by
      rw [abs_of_pos hu_pos_x]
      exact hux_le.trans (mul_le_of_le_one_right (hM_R R).le
        (rpow_nat_sub_two_le_one N hR_pos hxR.le))
    have hexp_le : Real.exp (-â / |u.val x| ^ q) ≤
        Real.exp (-μ * ‖x‖ ^ (((N : ℝ) - 2) * q)) := by
      rw [abs_of_pos hu_pos_x]
      refine (exp_neg_div_rpow_le_of_decay hN hR_pos hxR hq hâ₀ (hM_R R) hu_pos_x hux_le).trans ?_
      rw [Real.exp_le_exp]
      have hx_pos : 0 < ‖x‖ := hR_pos.trans hxR
      have hdiv_rpow : (‖x‖ / R) ^ (((N : ℝ) - 2) * q) =
          ‖x‖ ^ (((N : ℝ) - 2) * q) / R ^ (((N : ℝ) - 2) * q) :=
        Real.div_rpow hx_pos.le hR_pos.le _
      have hmul : μ * ‖x‖ ^ (((N : ℝ) - 2) * q) ≤
          (μ_hat_of_R R / R ^ (((N : ℝ) - 2) * q)) * ‖x‖ ^ (((N : ℝ) - 2) * q) :=
        mul_le_mul_of_nonneg_right hμ_le (Real.rpow_nonneg hx_pos.le _)
      have hrew : (μ_hat_of_R R / R ^ (((N : ℝ) - 2) * q)) * ‖x‖ ^ (((N : ℝ) - 2) * q) =
          (â / (M_of_R R) ^ q) * (‖x‖ / R) ^ (((N : ℝ) - 2) * q) := by
        dsimp [μ_hat_of_R]; rw [hdiv_rpow]; ring
      linarith
    have hV_lb : Λ_of_R R * Real.exp (-μ * ‖x‖ ^ (((N : ℝ) - 2) * q)) ≤ V x := by
      have h1 : Λ_of_R R ≤ Real.exp (μ * ‖x‖ ^ (((N : ℝ) - 2) * q)) * V x :=
        hΛ_le.trans (hV4.2.2.2 x hxR.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(μ * ‖x‖ ^ (((N : ℝ) - 2) * q)))).le
      have hexp1 : Real.exp (-(μ * ‖x‖ ^ (((N : ℝ) - 2) * q))) *
          Real.exp (μ * ‖x‖ ^ (((N : ℝ) - 2) * q)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hrhs : Real.exp (-(μ * ‖x‖ ^ (((N : ℝ) - 2) * q))) *
          (Real.exp (μ * ‖x‖ ^ (((N : ℝ) - 2) * q)) * V x) = V x := by
        rw [← mul_assoc, hexp1, one_mul]
      rw [hrhs, mul_comm, ← neg_mul] at h2
      exact h2
    calc |f x (u.val x)|
        ≤ C_of_M (M_of_R R) * Real.exp (-â / |u.val x| ^ q) * |u.val x| :=
          hf_of_M (M_of_R R) x (u.val x) hux_M hu_pos_x.ne'
      _ ≤ C_of_M (M_of_R R) * Real.exp (-μ * ‖x‖ ^ (((N : ℝ) - 2) * q)) * |u.val x| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (hC_of_M (M_of_R R)).le) (abs_nonneg _)
      _ = (1 / penK θ) * (Λ_of_R R * Real.exp (-μ * ‖x‖ ^ (((N : ℝ) - 2) * q))) * u.val x := by
          rw [abs_of_pos hu_pos_x]; dsimp [Λ_of_R]; field_simp [hk_pos.ne']
      _ ≤ (1 / penK θ) * V x * u.val x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hV_lb (one_div_pos.mpr hk_pos).le) hu_nn_x
  have hws : IsWeakSol V f u := isWeakSol_of_penG_ae hu_sol hpen_eq
  exact ⟨u, u_cont, hu_ne, hws, hws.isDistributionalSol, hcont, hu_ae, hu_pos⟩

/-- **Theorem 1.2**: under `(V_1)`, `(V_4)`, `(\widehat{f_1})`, `(f_2)`, and
`(f_3)`, there exist `Λ_star, μ_star > 0` such that `-\Delta u + V(x)u = f(x, u)` admits a positive
solution for every `Λ ≥ Λ_star` and `0 < μ ≤ μ_star`. -/
theorem exists_pos_solution_of_satisfiesV1With_satisfiesV4 {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd R : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) (hR : ‖x₀‖ + r₀ < R)
    {f : RN N → ℝ → ℝ} {q a a₁ a₂ p θ S₀ : ℝ}
    (hf1h : SatisfiesF1Hat N f q a) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ Λ_star > 0, ∃ μ_star > 0, ∀ {Λ μ : ℝ}, Λ_star ≤ Λ → 0 < μ → μ ≤ μ_star →
      ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
        SatisfiesV4 N V q R Λ μ →
          ∃ (u : WeightedD12 N V (hVW.isAdmissiblePot hN)) (u_cont : RN N → ℝ),
            u ≠ 0 ∧ IsWeakSol V f u ∧ IsDistributionalSol hN V f u.toD12 ∧
            Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x) := by
  obtain ⟨_, _, Λ_of_R, μ_hat_of_R, _, _, hΛ_pos, hμ_pos, -, hmain⟩ :=
    exists_pos_solution_of_satisfiesV1With_exp hN x₀ hr₀ hV_inf hα hvol hsmall hf1h hf2 hf3
  have hR_pos : 0 < R := by linarith [norm_nonneg x₀]
  exact ⟨Λ_of_R R, hΛ_pos R, μ_hat_of_R R / R ^ (((N : ℝ) - 2) * q),
    div_pos (hμ_pos R) (Real.rpow_pos_of_pos hR_pos _),
    fun {Λ μ} hΛ hμ0 hμ {V} hVW hV4 ↦ hmain hR hΛ hμ0 hμ hVW hV4⟩

/-- **Theorem 1.2, baseline-potential form**: starting from `V₀` satisfying `(V_1)`
with `negPotSet V₀ ⊆ ball 0 r_in` and any `R > r_in`, yields `Λ_star, μ_star > 0` for all `V`
agreeing with `V₀` on `ball 0 r_in`, nonnegative outside, and satisfying `(V_4)`. -/
theorem exists_pos_solution_of_satisfiesV1_satisfiesV4 {N : ℕ} (hN : 3 ≤ N) {V₀ : RN N → ℝ}
    (hV₀ : SatisfiesV1 N V₀) {r_in R : ℝ} (hr_lt : r_in < R)
    (hneg : negPotSet V₀ ⊆ ball (0 : RN N) r_in)
    (hloc : (∀ x, 0 ≤ V₀ x) →
      ∃ x₀ r₀ V_inf, HasLocalPotBound V₀ x₀ r₀ V_inf ∧ ‖x₀‖ + r₀ < r_in)
    {f : RN N → ℝ → ℝ} {q a a₁ a₂ p θ S₀ : ℝ}
    (hf1h : SatisfiesF1Hat N f q a) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ Λ_star > 0, ∃ μ_star > 0, ∀ {Λ μ : ℝ}, Λ_star ≤ Λ → 0 < μ → μ ≤ μ_star →
      ∀ {V : RN N → ℝ}, Continuous V → EqOn V V₀ (ball (0 : RN N) r_in) →
        (∀ x, r_in ≤ ‖x‖ → 0 ≤ V x) → SatisfiesV4 N V q R Λ μ →
          ∃ hA : IsAdmissiblePot N V,
            ∃ (u : WeightedD12 N V hA) (u_cont : RN N → ℝ),
              u ≠ 0 ∧ IsWeakSol V f u ∧ IsDistributionalSol hN V f u.toD12 ∧
              Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x) := by
  obtain ⟨x₀, r₀, V_inf, α, volBd, hr₀, hV_inf, hα, hvol, hsmall, hrad, htrans⟩ :=
    satisfiesV1With_of_eqOn_ball hN hV₀ hneg hloc
  obtain ⟨Λ_star, hΛ_pos, μ_star, hμ_pos, hmain⟩ :=
    exists_pos_solution_of_satisfiesV1With_satisfiesV4 hN x₀ hr₀ hV_inf hα hvol hsmall
      (hrad.trans hr_lt) hf1h hf2 hf3
  refine ⟨Λ_star, hΛ_pos, μ_star, hμ_pos, fun {Λ μ} hΛ hμ0 hμ {V} hVc hEq hnn_ext hV4 ↦ ?_⟩
  have hVW := htrans hVc hEq hnn_ext
  exact ⟨hVW.isAdmissiblePot hN, hmain hΛ hμ0 hμ hVW hV4⟩

/-- **Theorem 4.2**: when `S₀ = 0` in `(f_3)`, there exist
`Λ_hat_star, μ_hat_star > 0` **independent of `R`** such that for every `R > ‖x₀‖ + r₀`, every
`Λ ≥ Λ_hat_star`, every `0 < μ ≤ μ_hat_star`, and every `V` with `(V_1)` parameters
`(x₀, r₀, V_inf, α, volBd)` satisfying `(V_6)`, `-\Delta u + V(x)u = f(x, u)` admits a positive
solution. -/
theorem exists_pos_solution_of_satisfiesV1With_satisfiesV6 {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) {f : RN N → ℝ → ℝ}
    {q a a₁ a₂ p θ : ℝ} (hf1h : SatisfiesF1Hat N f q a) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ 0) :
    ∃ Λ_hat_star > 0, ∃ μ_hat_star > 0,
      ∀ {R Λ μ : ℝ}, ‖x₀‖ + r₀ < R → Λ_hat_star ≤ Λ → 0 < μ → μ ≤ μ_hat_star →
        ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
          SatisfiesV6 N V q R Λ μ →
            ∃ (u : WeightedD12 N V (hVW.isAdmissiblePot hN)) (u_cont : RN N → ℝ),
              u ≠ 0 ∧ IsWeakSol V f u ∧ IsDistributionalSol hN V f u.toD12 ∧
              Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x) := by
  obtain ⟨Λ_unif, μ_hat_unif, Λ_of_R, μ_hat_of_R, hΛ_pos, hμ_pos, _, _, heq, hmain⟩ :=
    exists_pos_solution_of_satisfiesV1With_exp hN x₀ hr₀ hV_inf hα hvol hsmall hf1h hf2 hf3
  refine ⟨Λ_unif, hΛ_pos, μ_hat_unif, hμ_pos, fun {R Λ μ} hR_gt hΛ_le hμ0 hμ_le {V} hVW hV6 ↦ ?_⟩
  obtain ⟨hΛ_eq, hμ_eq⟩ := heq rfl R
  have hR_pos : 0 < R := hV6.2.2.1
  have hrpow_pos : 0 < R ^ (((N : ℝ) - 2) * q) := Real.rpow_pos_of_pos hR_pos _
  exact hmain hR_gt (hΛ_eq.symm ▸ hΛ_le) (div_pos hμ0 hrpow_pos)
    (by rw [hμ_eq]; exact div_le_div_of_nonneg_right hμ_le hrpow_pos.le) hVW hV6.satisfiesV4

/-- **Theorem 4.2, baseline-potential form**: under `(V_1)`, `(V_6)`,
`(\widehat{f_1})`, `(f_2)`, and `(f_3)` with `S₀ = 0`, yields `Λ_hat_star, μ_hat_star > 0`
**independent of `R`** for all `R > r_in`, `Λ ≥ Λ_hat_star`, and `0 < μ ≤ μ_hat_star`. -/
theorem exists_pos_solution_of_satisfiesV1_satisfiesV6 {N : ℕ} (hN : 3 ≤ N) {V₀ : RN N → ℝ}
    (hV₀ : SatisfiesV1 N V₀) {r_in : ℝ} (hneg : negPotSet V₀ ⊆ ball (0 : RN N) r_in)
    (hloc : (∀ x, 0 ≤ V₀ x) →
      ∃ x₀ r₀ V_inf, HasLocalPotBound V₀ x₀ r₀ V_inf ∧ ‖x₀‖ + r₀ < r_in)
    {f : RN N → ℝ → ℝ} {q a a₁ a₂ p θ : ℝ}
    (hf1h : SatisfiesF1Hat N f q a) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ 0) :
    ∃ Λ_hat_star > 0, ∃ μ_hat_star > 0,
      ∀ {R Λ μ : ℝ}, r_in < R → Λ_hat_star ≤ Λ → 0 < μ → μ ≤ μ_hat_star →
        ∀ {V : RN N → ℝ}, Continuous V → EqOn V V₀ (ball (0 : RN N) r_in) →
          (∀ x, r_in ≤ ‖x‖ → 0 ≤ V x) → SatisfiesV6 N V q R Λ μ →
            ∃ hA : IsAdmissiblePot N V,
              ∃ (u : WeightedD12 N V hA) (u_cont : RN N → ℝ),
                u ≠ 0 ∧ IsWeakSol V f u ∧ IsDistributionalSol hN V f u.toD12 ∧
                Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x) := by
  obtain ⟨x₀, r₀, V_inf, α, volBd, hr₀, hV_inf, hα, hvol, hsmall, hrad, htrans⟩ :=
    satisfiesV1With_of_eqOn_ball hN hV₀ hneg hloc
  obtain ⟨Λ_star, hΛ_pos, μ_star, hμ_pos, hmain⟩ :=
    exists_pos_solution_of_satisfiesV1With_satisfiesV6 hN x₀ hr₀ hV_inf hα hvol hsmall
      hf1h hf2 hf3
  refine ⟨Λ_star, hΛ_pos, μ_star, hμ_pos,
    fun {R Λ μ} hR_gt hΛ hμ0 hμ {V} hVc hEq hnn_ext hV6 ↦ ?_⟩
  have hVW := htrans hVc hEq hnn_ext
  exact ⟨hVW.isAdmissiblePot hN, hmain (hrad.trans hR_gt) hΛ hμ0 hμ hVW hV6⟩

/-! ### 3. Simultaneous positive and negative solutions (`main.tex` line 255) -/

section ReflectedNonlinearity

private theorem intervalIntegral_zero_neg_aux (g : ℝ → ℝ) (s : ℝ) :
    ∫ t in (0 : ℝ)..s, g t = -∫ t in (0 : ℝ)..(-s), g (-t) := by
  have hc := intervalIntegral.integral_comp_neg (a := 0) (b := -s) g
  rw [neg_zero, neg_neg] at hc
  have hsym := intervalIntegral.integral_symm (μ := volume) 0 s (f := g)
  linarith

private theorem satisfiesF1_neg_refl {N : ℕ} {f : RN N → ℝ → ℝ} {q : ℝ}
    (hf1 : SatisfiesF1 N f q) : SatisfiesF1 N (fun x s ↦ -f x (-s)) q := by
  rcases hf1 with ⟨hcont, hq, C, hC, δ, hδ, hbd⟩
  refine ⟨continuous_neg.comp
    (hcont.comp (continuous_fst.prodMk (continuous_neg.comp continuous_snd))),
    hq, C, hC, δ, hδ, fun x s hs ↦ ?_⟩
  have h1 := hbd x (-s) (by simpa only [abs_neg] using hs)
  simpa only [mul_neg, neg_mul, neg_neg, abs_neg] using h1

private theorem satisfiesF1Hat_neg_refl {N : ℕ} {f : RN N → ℝ → ℝ} {q a : ℝ}
    (hf1h : SatisfiesF1Hat N f q a) : SatisfiesF1Hat N (fun x s ↦ -f x (-s)) q a := by
  rcases hf1h with ⟨hcont, hq, ha, C, hC, δ, hδ, hbd⟩
  refine ⟨continuous_neg.comp
    (hcont.comp (continuous_fst.prodMk (continuous_neg.comp continuous_snd))),
    hq, ha, C, hC, δ, hδ, fun x s hs0 hs ↦ ?_⟩
  have h1 := hbd x (-s) (neg_ne_zero.mpr hs0) (by simpa only [abs_neg] using hs)
  simpa only [abs_neg] using h1

private theorem satisfiesF2_neg_refl {N : ℕ} {f : RN N → ℝ → ℝ} {a₁ a₂ p : ℝ}
    (hf2 : SatisfiesF2 N f a₁ a₂ p) : SatisfiesF2 N (fun x s ↦ -f x (-s)) a₁ a₂ p := by
  rcases hf2 with ⟨ha₁, ha₂, hp2, hpN, hbd⟩
  refine ⟨ha₁, ha₂, hp2, hpN, fun x s ↦ ?_⟩
  simpa only [abs_neg] using hbd x (-s)

private theorem satisfiesF3_neg_refl {N : ℕ} {f : RN N → ℝ → ℝ} {θ S₀ : ℝ}
    (hf3 : SatisfiesF3 N f θ S₀) : SatisfiesF3 N (fun x s ↦ -f x (-s)) θ S₀ := by
  rcases hf3 with ⟨hθ, hS₀, hbd⟩
  refine ⟨hθ, hS₀, fun x s hs hs0 ↦ ?_⟩
  have hprim : primitive (fun y t ↦ -f y (-t)) x s = primitive f x (-s) := by
    rw [primitive_def, primitive_def, intervalIntegral_zero_neg_aux (fun r ↦ -f x (-r)) s]
    simp [intervalIntegral.integral_neg]
  have h3 := hbd x (-s) (by simpa only [abs_neg] using hs) (neg_ne_zero.mpr hs0)
  rw [hprim]
  exact ⟨h3.1, by convert h3.2 using 1; ring⟩

end ReflectedNonlinearity

/-- **Positive and negative solutions remark (`main.tex` line 255, Theorem 1.1 setting)**:
under `(V_1)`--`(V_2)` and `(f_1)`--`(f_3)`, there exists `Λ_star > 0` such that for all
`Λ ≥ Λ_star`, `-\Delta u + V(x)u = f(x, u)` admits both a strictly positive solution `u⁺`
(`u⁺_cont > 0`) and a strictly negative solution `u⁻` (`u⁻_cont < 0`) in `ℝ^N`. -/
theorem exists_pos_and_neg_solutions_of_satisfiesV1With_satisfiesV2 {N : ℕ} (hN : 3 ≤ N)
    (x₀ : RN N) {r₀ V_inf α volBd R : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α)
    (hvol : 0 ≤ volBd) (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N)
    (hR : ‖x₀‖ + r₀ < R) {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ S₀ : ℝ}
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ Λ_star > 0, ∀ {Λ : ℝ}, Λ_star ≤ Λ →
      ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
        SatisfiesV2 N V q R Λ →
          ∃ (u_pos u_neg : WeightedD12 N V (hVW.isAdmissiblePot hN))
            (u_pos_cont u_neg_cont : RN N → ℝ),
            u_pos ≠ 0 ∧ IsWeakSol V f u_pos ∧ IsDistributionalSol hN V f u_pos.toD12 ∧
            Continuous u_pos_cont ∧ u_pos.val =ᵐ[volume] u_pos_cont ∧ (∀ x, 0 < u_pos_cont x) ∧
            u_neg ≠ 0 ∧ IsWeakSol V f u_neg ∧ IsDistributionalSol hN V f u_neg.toD12 ∧
            Continuous u_neg_cont ∧ u_neg.val =ᵐ[volume] u_neg_cont ∧ (∀ x, u_neg_cont x < 0) := by
  obtain ⟨Λ₁, hΛ₁, hpos⟩ :=
    exists_pos_solution_of_satisfiesV1With_satisfiesV2 hN x₀ hr₀ hV_inf hα hvol hsmall hR
      hf1 hf2 hf3
  obtain ⟨Λ₂, hΛ₂, hneg⟩ :=
    exists_pos_solution_of_satisfiesV1With_satisfiesV2 hN x₀ hr₀ hV_inf hα hvol hsmall hR
      (satisfiesF1_neg_refl hf1) (satisfiesF2_neg_refl hf2) (satisfiesF3_neg_refl hf3)
  refine ⟨max Λ₁ Λ₂, lt_of_lt_of_le hΛ₁ (le_max_left _ _), fun {Λ} hΛ {V} hVW hV2 ↦ ?_⟩
  obtain ⟨u₁, c₁, hu₁_ne, hu₁_ws, hu₁_dist, hc₁, hae₁, hpos₁⟩ :=
    hpos ((le_max_left Λ₁ Λ₂).trans hΛ) hVW hV2
  obtain ⟨w₂, c₂, hw₂_ne, hw₂_ws, _, hc₂, hae₂, hpos₂⟩ :=
    hneg ((le_max_right Λ₁ Λ₂).trans hΛ) hVW hV2
  have hu₂_ws : IsWeakSol V f (-w₂) := by
    simpa only [neg_neg] using hw₂_ws.neg
  refine ⟨u₁, -w₂, c₁, fun x ↦ -c₂ x, hu₁_ne, hu₁_ws, hu₁_dist, hc₁, hae₁, hpos₁,
    neg_ne_zero.mpr hw₂_ne, hu₂_ws, hu₂_ws.isDistributionalSol, hc₂.neg, ?_,
    fun x ↦ neg_lt_zero.mpr (hpos₂ x)⟩
  filter_upwards [WeightedD12.val_neg_ae w₂, hae₂] with x h1 h2
  rw [h1, h2]

/-- **Positive and negative solutions remark (`main.tex` line 255, Theorem 1.2 setting)**:
under `(V_1)`, `(V_4)`, `(\widehat{f_1})`, `(f_2)`, and `(f_3)`, there exist `Λ_star, μ_star > 0`
such that for all `Λ ≥ Λ_star` and `0 < μ ≤ μ_star`, `-\Delta u + V(x)u = f(x, u)` admits both
a strictly positive solution `u⁺` (`u⁺_cont > 0`) and a strictly negative solution `u⁻`
(`u⁻_cont < 0`) in `ℝ^N`. -/
theorem exists_pos_and_neg_solutions_of_satisfiesV1With_satisfiesV4 {N : ℕ} (hN : 3 ≤ N)
    (x₀ : RN N) {r₀ V_inf α volBd R : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α)
    (hvol : 0 ≤ volBd) (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N)
    (hR : ‖x₀‖ + r₀ < R) {f : RN N → ℝ → ℝ} {q a a₁ a₂ p θ S₀ : ℝ}
    (hf1h : SatisfiesF1Hat N f q a) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ Λ_star > 0, ∃ μ_star > 0, ∀ {Λ μ : ℝ}, Λ_star ≤ Λ → 0 < μ → μ ≤ μ_star →
      ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
        SatisfiesV4 N V q R Λ μ →
          ∃ (u_pos u_neg : WeightedD12 N V (hVW.isAdmissiblePot hN))
            (u_pos_cont u_neg_cont : RN N → ℝ),
            u_pos ≠ 0 ∧ IsWeakSol V f u_pos ∧ IsDistributionalSol hN V f u_pos.toD12 ∧
            Continuous u_pos_cont ∧ u_pos.val =ᵐ[volume] u_pos_cont ∧ (∀ x, 0 < u_pos_cont x) ∧
            u_neg ≠ 0 ∧ IsWeakSol V f u_neg ∧ IsDistributionalSol hN V f u_neg.toD12 ∧
            Continuous u_neg_cont ∧ u_neg.val =ᵐ[volume] u_neg_cont ∧ (∀ x, u_neg_cont x < 0) := by
  obtain ⟨Λ₁, hΛ₁, μ₁, hμ₁, hpos⟩ :=
    exists_pos_solution_of_satisfiesV1With_satisfiesV4 hN x₀ hr₀ hV_inf hα hvol hsmall hR
      hf1h hf2 hf3
  obtain ⟨Λ₂, hΛ₂, μ₂, hμ₂, hneg⟩ :=
    exists_pos_solution_of_satisfiesV1With_satisfiesV4 hN x₀ hr₀ hV_inf hα hvol hsmall hR
      (satisfiesF1Hat_neg_refl hf1h) (satisfiesF2_neg_refl hf2) (satisfiesF3_neg_refl hf3)
  refine ⟨max Λ₁ Λ₂, lt_of_lt_of_le hΛ₁ (le_max_left _ _),
    min μ₁ μ₂, lt_min hμ₁ hμ₂, fun {Λ μ} hΛ hμ0 hμ {V} hVW hV4 ↦ ?_⟩
  obtain ⟨u₁, c₁, hu₁_ne, hu₁_ws, hu₁_dist, hc₁, hae₁, hpos₁⟩ :=
    hpos ((le_max_left Λ₁ Λ₂).trans hΛ) hμ0 (hμ.trans (min_le_left _ _)) hVW hV4
  obtain ⟨w₂, c₂, hw₂_ne, hw₂_ws, _, hc₂, hae₂, hpos₂⟩ :=
    hneg ((le_max_right Λ₁ Λ₂).trans hΛ) hμ0 (hμ.trans (min_le_right _ _)) hVW hV4
  have hu₂_ws : IsWeakSol V f (-w₂) := by
    simpa only [neg_neg] using hw₂_ws.neg
  refine ⟨u₁, -w₂, c₁, fun x ↦ -c₂ x, hu₁_ne, hu₁_ws, hu₁_dist, hc₁, hae₁, hpos₁,
    neg_ne_zero.mpr hw₂_ne, hu₂_ws, hu₂_ws.isDistributionalSol, hc₂.neg, ?_,
    fun x ↦ neg_lt_zero.mpr (hpos₂ x)⟩
  filter_upwards [WeightedD12.val_neg_ae w₂, hae₂] with x h1 h2
  rw [h1, h2]

/-- **Positive and negative solutions remark (`main.tex` line 255, Theorem 1.1 baseline-potential
setting)**: starting from `V₀` satisfying `(V_1)` with `negPotSet V₀ ⊆ ball 0 r_in` and any
`R > r_in`, yields `Λ_star > 0` such that for all `Λ ≥ Λ_star` and all continuous `V` agreeing
with `V₀` on `ball 0 r_in`, nonnegative outside `ball 0 r_in`, and satisfying `(V_2)`,
`-\Delta u + V(x)u = f(x, u)` admits both a strictly positive solution and a strictly negative
solution in `ℝ^N`. -/
theorem exists_pos_and_neg_solutions_of_satisfiesV1_satisfiesV2 {N : ℕ} (hN : 3 ≤ N)
    {V₀ : RN N → ℝ} (hV₀ : SatisfiesV1 N V₀) {r_in R : ℝ} (hr_lt : r_in < R)
    (hneg : negPotSet V₀ ⊆ ball (0 : RN N) r_in)
    (hloc : (∀ x, 0 ≤ V₀ x) →
      ∃ x₀ r₀ V_inf, HasLocalPotBound V₀ x₀ r₀ V_inf ∧ ‖x₀‖ + r₀ < r_in)
    {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ S₀ : ℝ}
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ Λ_star > 0, ∀ {Λ : ℝ}, Λ_star ≤ Λ →
      ∀ {V : RN N → ℝ}, Continuous V → EqOn V V₀ (ball (0 : RN N) r_in) →
        (∀ x, r_in ≤ ‖x‖ → 0 ≤ V x) → SatisfiesV2 N V q R Λ →
          ∃ hA : IsAdmissiblePot N V,
            ∃ (u_pos u_neg : WeightedD12 N V hA)
              (u_pos_cont u_neg_cont : RN N → ℝ),
              u_pos ≠ 0 ∧ IsWeakSol V f u_pos ∧ IsDistributionalSol hN V f u_pos.toD12 ∧
              Continuous u_pos_cont ∧ u_pos.val =ᵐ[volume] u_pos_cont ∧
              (∀ x, 0 < u_pos_cont x) ∧
              u_neg ≠ 0 ∧ IsWeakSol V f u_neg ∧ IsDistributionalSol hN V f u_neg.toD12 ∧
              Continuous u_neg_cont ∧ u_neg.val =ᵐ[volume] u_neg_cont ∧
              (∀ x, u_neg_cont x < 0) := by
  obtain ⟨x₀, r₀, V_inf, α, volBd, hr₀, hV_inf, hα, hvol, hsmall, hrad, htrans⟩ :=
    satisfiesV1With_of_eqOn_ball hN hV₀ hneg hloc
  obtain ⟨Λ_star, hΛ_pos, hmain⟩ :=
    exists_pos_and_neg_solutions_of_satisfiesV1With_satisfiesV2 hN x₀ hr₀ hV_inf hα hvol hsmall
      (hrad.trans hr_lt) hf1 hf2 hf3
  refine ⟨Λ_star, hΛ_pos, fun {Λ} hΛ {V} hVc hEq hnn_ext hV2 ↦ ?_⟩
  have hVW := htrans hVc hEq hnn_ext
  exact ⟨hVW.isAdmissiblePot hN, hmain hΛ hVW hV2⟩

/-- **Positive and negative solutions remark (`main.tex` line 255, Theorem 1.2 baseline-potential
setting)**: starting from `V₀` satisfying `(V_1)` with `negPotSet V₀ ⊆ ball 0 r_in` and any
`R > r_in`, yields `Λ_star, μ_star > 0` such that for all `Λ ≥ Λ_star`, `0 < μ ≤ μ_star`, and all
continuous `V` agreeing with `V₀` on `ball 0 r_in`, nonnegative outside `ball 0 r_in`, and
satisfying `(V_4)`, `-\Delta u + V(x)u = f(x, u)` admits both a strictly positive solution and a
strictly negative solution in `ℝ^N`. -/
theorem exists_pos_and_neg_solutions_of_satisfiesV1_satisfiesV4 {N : ℕ} (hN : 3 ≤ N)
    {V₀ : RN N → ℝ} (hV₀ : SatisfiesV1 N V₀) {r_in R : ℝ} (hr_lt : r_in < R)
    (hneg : negPotSet V₀ ⊆ ball (0 : RN N) r_in)
    (hloc : (∀ x, 0 ≤ V₀ x) →
      ∃ x₀ r₀ V_inf, HasLocalPotBound V₀ x₀ r₀ V_inf ∧ ‖x₀‖ + r₀ < r_in)
    {f : RN N → ℝ → ℝ} {q a a₁ a₂ p θ S₀ : ℝ}
    (hf1h : SatisfiesF1Hat N f q a) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ Λ_star > 0, ∃ μ_star > 0, ∀ {Λ μ : ℝ}, Λ_star ≤ Λ → 0 < μ → μ ≤ μ_star →
      ∀ {V : RN N → ℝ}, Continuous V → EqOn V V₀ (ball (0 : RN N) r_in) →
        (∀ x, r_in ≤ ‖x‖ → 0 ≤ V x) → SatisfiesV4 N V q R Λ μ →
          ∃ hA : IsAdmissiblePot N V,
            ∃ (u_pos u_neg : WeightedD12 N V hA)
              (u_pos_cont u_neg_cont : RN N → ℝ),
              u_pos ≠ 0 ∧ IsWeakSol V f u_pos ∧ IsDistributionalSol hN V f u_pos.toD12 ∧
              Continuous u_pos_cont ∧ u_pos.val =ᵐ[volume] u_pos_cont ∧
              (∀ x, 0 < u_pos_cont x) ∧
              u_neg ≠ 0 ∧ IsWeakSol V f u_neg ∧ IsDistributionalSol hN V f u_neg.toD12 ∧
              Continuous u_neg_cont ∧ u_neg.val =ᵐ[volume] u_neg_cont ∧
              (∀ x, u_neg_cont x < 0) := by
  obtain ⟨x₀, r₀, V_inf, α, volBd, hr₀, hV_inf, hα, hvol, hsmall, hrad, htrans⟩ :=
    satisfiesV1With_of_eqOn_ball hN hV₀ hneg hloc
  obtain ⟨Λ_star, hΛ_pos, μ_star, hμ_pos, hmain⟩ :=
    exists_pos_and_neg_solutions_of_satisfiesV1With_satisfiesV4 hN x₀ hr₀ hV_inf hα hvol hsmall
      (hrad.trans hr_lt) hf1h hf2 hf3
  refine ⟨Λ_star, hΛ_pos, μ_star, hμ_pos, fun {Λ μ} hΛ hμ0 hμ {V} hVc hEq hnn_ext hV4 ↦ ?_⟩
  have hVW := htrans hVc hEq hnn_ext
  exact ⟨hVW.isAdmissiblePot hN, hmain hΛ hμ0 hμ hVW hV4⟩

end Papers.arxiv_2212_13300

end
