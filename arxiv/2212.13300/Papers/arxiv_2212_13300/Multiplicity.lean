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

public import Papers.arxiv_2212_13300.PositiveSolutions

/-!
# Symmetric Multiplicity and Infinitely Many Solutions

Formalizes the multiplicity and infinitely-many-solutions results of `arXiv:2212.13300v2`
(Sections 1 and 5): Theorem 1.3, Proposition 1.4, Proposition 5.3, Theorem 5.4, and
Remark 5.5.

## Main declarations

* `Papers.arxiv_2212_13300.exists_multiplicity_of_satisfiesV1With_satisfiesV2`,
  `Papers.arxiv_2212_13300.exists_multiplicity_of_satisfiesV1_satisfiesV2`: Theorem 1.3.
* `Papers.arxiv_2212_13300.exists_multiplicity_of_satisfiesV1With_satisfiesV3`: `S₀ = 0`
  `R`-independent multiplicity under normalized `(V_2)` (`SatisfiesV3`).
* `Papers.arxiv_2212_13300.limsup_div_rpow_eq_top_iff`,
  `Papers.arxiv_2212_13300.exists_infinitely_many_solutions_of_satisfiesV5`,
  `Papers.arxiv_2212_13300.exists_infinitely_many_solutions_of_satisfiesV5_limsup`:
  Proposition 1.4.
* `Papers.arxiv_2212_13300.exists_seq_threshold_of_satisfiesV1With_satisfiesV5`,
  `Papers.arxiv_2212_13300.exists_seq_threshold_of_satisfiesV5`: Proposition 5.3.
* `Papers.arxiv_2212_13300.exists_multiplicity_of_satisfiesV1With_satisfiesV4`,
  `Papers.arxiv_2212_13300.exists_multiplicity_of_satisfiesV1_satisfiesV4`,
  `exists_multiplicity_of_satisfiesV1With_satisfiesV6`: Theorem 5.4 and its `S₀ = 0`
  `(V_5)`/`(V_6)` (`SatisfiesV6`) counterpart.
* `Papers.arxiv_2212_13300.exists_infinitely_many_solutions_exp_zero_S0`,
  `Papers.arxiv_2212_13300.exists_infinitely_many_solutions_exp_general_S0_of_satisfiesV1With`,
  `Papers.arxiv_2212_13300.exists_infinitely_many_solutions_exp_general_S0`: Remark 5.5.

## Source correspondence

* `main.tex` (`arXiv:2212.13300v2`):
  Theorem 1.3 (`\label{thm3}`, lines 262--266), Proposition 1.4 (`\label{prop4}`, lines 278--286;
  `\label{condprop4}`, line 282), `(5.4)` (`\label{estimateui}`, lines 1196--1197), Proposition 5.3
  (`\label{prop5.3}`, lines 1209--1212), Theorem 5.4 (`\label{5.4}`, lines 1218--1222), and
  Remark 5.5 (`\label{5.5}`, lines 1224--1227).

## Implementation notes

* In `arXiv:2212.13300v2`, `SatisfiesV3` corresponds to normalized `(V_2)`, `SatisfiesV4` to
  `v2` `(V_3)`, `SatisfiesV5` to `v2` `(V_4)`, and `SatisfiesV6` to `v2` `(V_5)`/`(V_6)`.
* Equation `(5.4)` (`\label{estimateui}`, `main.tex:1196-1197`) omits exponent `2` on `\|u_i\|`;
  the formalization uses the sharp squared bound `‖u i‖ ^ 2 ≤ K⁻¹ * (D_l + C * |B_R(0)|)` from
  `Variational.lean`.
* For general `S₀ ≥ 0`, Proposition 5.3 and Remark 5.5
  produce `(Λ^*_{j, l})` and `(μ^*_{j, l})` uniformly over all potentials sharing fixed `(V_1)`
  parameters (`SatisfiesV1With`) or agreeing with a baseline potential `V₀` on `ball 0 r_in` with
  `r_in < R j`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13300

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Interval NNReal Topology

section AuxMultiplicity

private theorem abs_le_cont_of_ae {N : ℕ} {u_raw u_cont : RN N → ℝ}
    (hcont : Continuous u_cont) (hu_ae : u_raw =ᵐ[volume] u_cont) {M : ℝ}
    (h_ae : ∀ᵐ x : RN N, |u_raw x| ≤ M) (x : RN N) : |u_cont x| ≤ M := by
  by_contra hlt; push Not at hlt
  have hpos : 0 < volume {y : RN N | M < |u_cont y|} :=
    (isOpen_lt continuous_const (continuous_abs.comp hcont)).measure_pos volume ⟨x, hlt⟩
  refine hpos.ne' (measure_mono_null (t := {y : RN N | ¬ (|u_raw y| ≤ M ∧ u_raw y = u_cont y)})
    (fun y hy ⟨h1, h2⟩ ↦ not_lt_of_ge (h2 ▸ h1) hy) ?_)
  exact ae_iff.mp (h_ae.and hu_ae)

private theorem abs_rpow_sub_one_le_mul {q M t s : ℝ} (hq : 2 < q) (hM : 0 ≤ M)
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

private theorem rpow_sub_two_le_one (N : ℕ) {R r : ℝ} (hR : 0 < R) (hr : R ≤ r) :
    (R / r) ^ (N - 2) ≤ 1 :=
  pow_le_one₀ (div_nonneg hR.le (hR.trans_le hr).le) ((div_le_one (hR.trans_le hr)).mpr hr)

private theorem pot_lower_of_v2_rpow {N : ℕ} (hN : 3 ≤ N) {V : RN N → ℝ}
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

private theorem exp_neg_div_le_of_decay {N : ℕ} (hN : 3 ≤ N) {R r q â M₁ s : ℝ}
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

private theorem isWeakSol_of_penGOdd_ae {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {f : RN N → ℝ → ℝ} {R θ : ℝ} {u : WeightedD12 N V hV}
    (hu_sol : IsWeakSol V (penGOdd V f R (penK θ)) u)
    (heq : ∀ᵐ x : RN N, penGOdd V f R (penK θ) x (u.val x) = f x (u.val x)) :
    IsWeakSol V f u := fun v ↦ by
  obtain ⟨hint, hid⟩ := hu_sol v
  have hae : (fun x ↦ penGOdd V f R (penK θ) x (u.val x) * v.val x) =ᵐ[volume]
      fun x ↦ f x (u.val x) * v.val x := heq.mono fun _ hx ↦ by dsimp only; rw [hx]
  exact ⟨hint.congr hae, hid.trans (integral_congr_ae hae)⟩

private theorem exists_penGOdd_multiplicity_with_uniform_decay {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) {f : RN N → ℝ → ℝ}
    {q a₁ a₂ p θ S₀ : ℝ} (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ S₀) (hf4 : SatisfiesF4 N f) (l : ℕ) :
    ∃ (M_unif : ℝ) (M_of_R : ℝ → ℝ), 0 < M_unif ∧ (∀ R, 0 < M_of_R R) ∧
      (S₀ = 0 → ∀ R, M_of_R R = M_unif) ∧
      ∀ {R : ℝ}, ‖x₀‖ + r₀ < R →
        ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
          (∀ x, R ≤ ‖x‖ → 0 < V x) →
            ∃ (u : Fin l → WeightedD12 N V (hVW.isAdmissiblePot hN)) (u_cont : Fin l → RN N → ℝ),
              (∀ i, u i ≠ 0) ∧ (∀ i, IsWeakSol V (penGOdd V f R (penK θ)) (u i)) ∧
              (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) ∧
              (∀ i, Continuous (u_cont i) ∧ (u i).val =ᵐ[volume] u_cont i) ∧
              (∀ i x, |u_cont i x| ≤ M_of_R R) ∧
              (∀ i x, R ≤ ‖x‖ → |u_cont i x| ≤ M_of_R R * (R / ‖x‖) ^ (N - 2)) := by
  obtain ⟨K_unif, hK_pos, D_l, hD_pos, C_ar, hC_ar, hC_zero, hmult⟩ :=
    exists_uniform_penOdd_multiplicity hN x₀ hr₀ hV_inf hα hvol hsmall hf1 hf2 hf3 hf4 l
  obtain ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, -, hmoser⟩ :=
    exists_moser_linfty_constants hN hf2.1 hf2.2.1.le hf2.2.2.1 hf2.2.2.2.1 hα hvol
      (one_lt_penK hf3.1)
  let s_star : ℝ := TauCeti.sobolevConjugate N 2
  have hsub_pos : 0 < bestSobolevConst N - α * volBd ^ ((2 : ℝ) / (N : ℝ)) :=
    sub_pos.mpr hsmall
  let C_of_R : ℝ → ℝ := fun R ↦ Real.sqrt (K_unif⁻¹ *
    (bestSobolevConst N - α * volBd ^ ((2 : ℝ) / (N : ℝ)))⁻¹ *
    (D_l + C_ar * volume.real (ball (0 : RN N) R)))
  let M_of_R : ℝ → ℝ := fun R ↦ max ((C₁ * (C_of_R R) ^ (p - 2) +
    C₂ * (C_of_R R) ^ (p - 1) + C₃) ^ (1 / (s_star - p)) * (1 + C_of_R R)) 1
  let C_unif : ℝ := Real.sqrt (K_unif⁻¹ *
    (bestSobolevConst N - α * volBd ^ ((2 : ℝ) / (N : ℝ)))⁻¹ * D_l)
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
  obtain ⟨u, hu_ne, hu_sol, hu_dist, hu_norm, -⟩ := hmult hR_gt hVW hV_pos
  have hg1 := satisfiesG1_penGOdd (f := f) hR_pos (one_lt_penK hf3.1) hV_ext
  have hg2 := satisfiesG2_penGOdd (penK_pos hf3.1) hV_ext hf2
  have h_each : ∀ i : Fin l, ∃ uc : RN N → ℝ, Continuous uc ∧ (u i).val =ᵐ[volume] uc ∧
      (∀ x, |uc x| ≤ M_of_R R) ∧ (∀ x, R ≤ ‖x‖ → |uc x| ≤ M_of_R R * (R / ‖x‖) ^ (N - 2)) := by
    intro i
    have hL_le : ‖WeightedD12.toL2StarL (u i)‖ ≤ C_of_R R := by
      have hsob := WeightedD12.norm_toL2Star_sq_le_of_satisfiesV1With hVW (u i)
      have hsq : ‖WeightedD12.toL2StarL (u i)‖ ^ 2 ≤ (C_of_R R) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have h1 : ‖WeightedD12.toL2StarL (u i)‖ ^ 2 ≤
            (bestSobolevConst N - α * volBd ^ ((2 : ℝ) / (N : ℝ)))⁻¹ * ‖u i‖ ^ 2 :=
          (le_inv_mul_iff₀ hsub_pos).mpr hsob
        exact h1.trans ((mul_le_mul_of_nonneg_left (hu_norm i)
          (inv_nonneg.mpr hsub_pos.le)).trans_eq (by ring))
      exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    obtain ⟨hu_top, hu_abs_L, -⟩ := hmoser hR_pos hV hVW.2.2.2.2.2.2.2.2.1
      (by simpa only [negPotSet_def] using hVW.2.2.2.2.2.2.2.1) hg1 hg2 (hu_sol i)
    have hML_le : (C₁ * ‖WeightedD12.toL2StarL (u i)‖ ^ (p - 2) +
        C₂ * ‖WeightedD12.toL2StarL (u i)‖ ^ (p - 1) + C₃) ^ (1 / (s_star - p)) *
        (1 + ‖WeightedD12.toL2StarL (u i)‖) ≤ M_of_R R := by
      have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hf2.2.2.1.le
      have hp1 : 0 ≤ p - 1 := by linarith [hf2.2.2.1]
      have hsp : 0 ≤ 1 / (s_star - p) := div_nonneg zero_le_one (sub_pos.mpr hf2.2.2.2.1).le
      have hL_nn : 0 ≤ ‖WeightedD12.toL2StarL (u i)‖ := norm_nonneg _
      have hbase : C₁ * ‖WeightedD12.toL2StarL (u i)‖ ^ (p - 2) +
          C₂ * ‖WeightedD12.toL2StarL (u i)‖ ^ (p - 1) + C₃ ≤
          C₁ * (C_of_R R) ^ (p - 2) + C₂ * (C_of_R R) ^ (p - 1) + C₃ :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL_nn hL_le hp2) hC₁)
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL_nn hL_le hp1) hC₂)) le_rfl
      have hpow := Real.rpow_le_rpow (by positivity) hbase hsp
      exact (mul_le_mul hpow (by linarith) (by positivity) (by positivity)).trans (le_max_left _ _)
    have hu_abs_M : ∀ᵐ x : RN N, |(u i).val x| ≤ M_of_R R :=
      hu_abs_L.mono fun _ hx ↦ hx.trans hML_le
    obtain ⟨uc, ⟨hcont, hu_ae⟩, -⟩ := weakSol_exists_continuous_ae_eq hg2 (hu_sol i) hu_top
    exact ⟨uc, hcont, hu_ae, abs_le_cont_of_ae hcont hu_ae hu_abs_M,
      weakSol_exterior_decay_cont_of_ae_le hg1 (hu_sol i) (hM_R_pos R).le hu_abs_M hcont hu_ae⟩
  choose u_cont hcont hu_ae hM_bd hdec using h_each
  exact ⟨u, u_cont, hu_ne, hu_sol, hu_dist, fun i ↦ ⟨hcont i, hu_ae i⟩, hM_bd, hdec⟩

private theorem exists_satisfiesV1With_global {N : ℕ} (hN : 3 ≤ N) {V : RN N → ℝ}
    (hV1 : SatisfiesV1 N V) :
    ∃ x₀ r₀ V_inf α volBd, 0 < r₀ ∧ 0 ≤ V_inf ∧ 0 ≤ α ∧ 0 ≤ volBd ∧
      α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N ∧
      SatisfiesV1With N V x₀ r₀ V_inf α volBd := by
  by_cases hne : (negPotSet V).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (isOpen_negPotSet hV1.continuous) x₀ hx₀
    obtain ⟨α, hα, hneg_lb, hsmall, _, _⟩ := hV1.exists_alpha hN
    have hbdd : Bornology.IsBounded (negPotSet V) := by
      rcases hV1.2 with ⟨hnn, _⟩ | ⟨_, hbdd, _⟩
      · exact (not_lt_of_ge (hnn x₀) (mem_negPotSet_iff.mp hx₀)).elim
      · exact hbdd
    refine ⟨x₀, r₀, 0, α, volume.real (negPotSet V), hr₀, le_rfl, hα,
      ENNReal.toReal_nonneg, hsmall, hV1.continuous, hr₀, le_rfl,
      fun x hx ↦ (mem_negPotSet_iff.mp (hball hx)).le, hα, ENNReal.toReal_nonneg,
      hbdd, le_rfl, hneg_lb, hsmall⟩
  · have hnn : ∀ x, 0 ≤ V x :=
      negPotSet_eq_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hne)
    obtain ⟨x₀, r₀, V_inf, hVinf, hr₀, hbd⟩ :
        ∃ x₀ r₀ V_inf, HasLocalPotBound V x₀ r₀ V_inf := by
      rcases hV1.2 with ⟨_, h⟩ | ⟨hne', _, _⟩
      · exact h
      · exact (hne hne').elim
    have hneg_empty : negPotSet V = ∅ := negPotSet_eq_empty_iff.mpr hnn
    refine ⟨x₀, r₀, V_inf, 0, 0, hr₀, hVinf.le, le_rfl, le_rfl,
      by simpa only [zero_mul] using bestSobolevConst_pos hN,
      hV1.continuous, hr₀, hVinf.le, hbd, le_rfl, le_rfl,
      by rw [hneg_empty]; exact Bornology.isBounded_empty, by rw [hneg_empty]; simp,
      fun x hx ↦ (not_lt_of_ge (hnn x) hx).elim,
      by simpa only [zero_mul] using bestSobolevConst_pos hN⟩

/-- Diagonalizes arbitrary finite tuples of pairwise distinct, non-opposite elements in `K` into
an infinite sequence `u : ℕ → X` (and proves `K.Infinite`). -/
theorem exists_seq_distinct_non_opposite_of_forall_fin {X : Type*} [AddCommGroup X]
    {K : Set X}
    (hfin : ∀ l : ℕ, ∃ v : Fin l → X, (∀ i, v i ∈ K) ∧
      (∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ -v j)) :
    K.Infinite ∧ ∃ u : ℕ → X, (∀ n, u n ∈ K) ∧
      (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -u j) := by
  classical
  have hK_inf : K.Infinite := fun hK_fin ↦ by
    obtain ⟨v, hvK, hv_dist⟩ := hfin (hK_fin.toFinset.card + 1)
    have hsub : Finset.univ.image v ⊆ hK_fin.toFinset := by
      intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hK_fin.mem_toFinset.mpr (hvK i)
    have hcard : (Finset.univ.image v).card = hK_fin.toFinset.card + 1 := by
      rw [Finset.card_image_of_injective _ fun i j hij ↦
        by_contra fun hne ↦ (hv_dist i j hne).1 hij, Finset.card_fin]
    have := Finset.card_le_card hsub; omega
  let GoodFin : ℕ → Type _ := fun n ↦
    { v : Fin n → X // (∀ i, v i ∈ K) ∧ (∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ -v j) }
  let step : ∀ n : ℕ, GoodFin n := Nat.rec
    ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    fun n ih ↦ by
      let v_all := Classical.choose (hfin (2 * n + 1))
      have hv_all := Classical.choose_spec (hfin (2 * n + 1))
      let A : Finset X := Finset.univ.image v_all
      let B : Finset X := Finset.univ.image ih.1 ∪ Finset.univ.image (fun k ↦ -ih.1 k)
      have hA_card : A.card = 2 * n + 1 := by
        rw [Finset.card_image_of_injective _ fun i j hij ↦
          by_contra fun hne ↦ (hv_all.2 i j hne).1 hij, Finset.card_fin]
      have hB_card : B.card ≤ 2 * n := by
        have h1 : (Finset.univ.image ih.1).card ≤ n :=
          (Finset.card_image_le).trans (Finset.card_fin n).le
        have h2 : (Finset.univ.image (fun k ↦ -ih.1 k)).card ≤ n :=
          (Finset.card_image_le).trans (Finset.card_fin n).le
        exact (Finset.card_union_le _ _).trans (by omega)
      have hdiff : (A \ B).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦ by
        have := Finset.card_le_card hsub; omega
      let w : X := hdiff.choose
      have hw : w ∈ A ∧ w ∉ B := Finset.mem_sdiff.mp hdiff.choose_spec
      refine ⟨Fin.snoc ih.1 w, ?_, ?_⟩
      · intro i; refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · rw [Fin.snoc_last]; obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hw.1
          exact hi₀ ▸ hv_all.1 i₀
        · rw [Fin.snoc_castSucc]; exact ih.2.1 k
      · intro i j hij
        revert j hij
        refine Fin.lastCases ?_ (fun ki ↦ ?_) i
        · intro j hij; revert hij
          refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun kj _ ↦ ?_) j
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact ⟨fun h ↦ hw.2 (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨kj, Finset.mem_univ kj, h.symm⟩)),
            fun h ↦ hw.2 (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨kj, Finset.mem_univ kj, h.symm⟩))⟩
        · intro j hij; revert hij
          refine Fin.lastCases (fun _ ↦ ?_) (fun kj hij' ↦ ?_) j
          · rw [Fin.snoc_castSucc, Fin.snoc_last]
            exact ⟨fun h ↦ hw.2 (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨ki, Finset.mem_univ ki, h⟩)),
              fun h ↦ hw.2 (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨ki, Finset.mem_univ ki, by rw [h, neg_neg]⟩))⟩
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact ih.2.2 ki kj (fun h ↦ hij' (congrArg Fin.castSucc h))
  let u : ℕ → X := fun n ↦ (step (n + 1)).1 (Fin.last n)
  have hstep_lt : ∀ {m i : ℕ} (hi : i < m), (step m).1 ⟨i, hi⟩ = u i := by
    intro m; induction m with
    | zero => intro _ hi; omega
    | succ m ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
      · have hcast : (⟨i, hi⟩ : Fin (m + 1)) = Fin.castSucc ⟨i, hilt⟩ := rfl
        rw [hcast]; dsimp only [step]; rw [Fin.snoc_castSucc]; exact ih hilt
      · rfl
  refine ⟨hK_inf, u, fun n ↦ (step (n + 1)).2.1 (Fin.last n), fun i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hi_lt : i < j + 1 := by omega
    rw [← hstep_lt hi_lt]
    exact (step (j + 1)).2.2 ⟨i, hi_lt⟩ (Fin.last j) (fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega)
  · have hj_lt : j < i + 1 := by omega
    rw [← hstep_lt hj_lt]
    have hsym := (step (i + 1)).2.2 (Fin.last i) ⟨j, hj_lt⟩ (fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega)
    exact ⟨hsym.1, fun h ↦ hsym.2 h⟩

private theorem exists_infinitely_many_of_hVW_fin {N : ℕ} (hN : 3 ≤ N) {V : RN N → ℝ}
    {x₀ : RN N} {r₀ V_inf α volBd : ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd)
    {f : RN N → ℝ → ℝ}
    (hfin : ∀ l : ℕ, ∃ v : Fin l → WeightedD12 N V (hVW.isAdmissiblePot hN), (∀ i, v i ≠ 0) ∧
      (∀ i, IsWeakSol V f (v i)) ∧ (∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ -(v j))) :
    ∃ hA : IsAdmissiblePot N V,
      {u : WeightedD12 N V hA | u ≠ 0 ∧ IsWeakSol V f u}.Infinite ∧
      ∃ u : ℕ → WeightedD12 N V hA, (∀ n, u n ≠ 0) ∧
        (∀ n, IsWeakSol V f (u n)) ∧ (∀ n, IsDistributionalSol hN V f (u n).toD12) ∧
        (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  let hV : IsAdmissiblePot N V := hVW.isAdmissiblePot hN
  obtain ⟨hK_inf, u, hu_mem, hu_dist⟩ :=
    exists_seq_distinct_non_opposite_of_forall_fin
      (K := {w : WeightedD12 N V hV | w ≠ 0 ∧ IsWeakSol V f w})
      fun l ↦ by
        obtain ⟨v, hv1, hv2, hv3⟩ := hfin l
        exact ⟨v, fun i ↦ ⟨hv1 i, hv2 i⟩, hv3⟩
  exact ⟨hV, hK_inf, u, fun n ↦ (hu_mem n).1, fun n ↦ (hu_mem n).2,
    fun n ↦ (hu_mem n).2.isDistributionalSol, hu_dist⟩

private theorem exists_infinitely_many_of_satisfiesV1_fin {N : ℕ} (hN : 3 ≤ N) {V : RN N → ℝ}
    (hV1 : SatisfiesV1 N V) {f : RN N → ℝ → ℝ}
    (hfin : ∀ {x₀ : RN N} {r₀ V_inf α volBd : ℝ}, 0 < r₀ → 0 ≤ V_inf → 0 ≤ α → 0 ≤ volBd →
      α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N →
      ∀ (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
        ∀ l : ℕ, ∃ v : Fin l → WeightedD12 N V (hVW.isAdmissiblePot hN), (∀ i, v i ≠ 0) ∧
          (∀ i, IsWeakSol V f (v i)) ∧ (∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ -(v j))) :
    ∃ hA : IsAdmissiblePot N V,
      {u : WeightedD12 N V hA | u ≠ 0 ∧ IsWeakSol V f u}.Infinite ∧
      ∃ u : ℕ → WeightedD12 N V hA, (∀ n, u n ≠ 0) ∧
        (∀ n, IsWeakSol V f (u n)) ∧ (∀ n, IsDistributionalSol hN V f (u n).toD12) ∧
        (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  obtain ⟨x₀, r₀, V_inf, α, volBd, hr₀, hV_inf, hα, hvol, hsmall, hVW⟩ :=
    exists_satisfiesV1With_global hN hV1
  exact exists_infinitely_many_of_hVW_fin hN hVW (hfin hr₀ hV_inf hα hvol hsmall hVW)

end AuxMultiplicity

/-! ### 1. Theorem 1.3: `l` pairs of nontrivial solutions -/

/-- **Theorem 1.3, uniform family form**: given `(V_1)` parameters
`(x₀, r₀, V_inf, α, volBd)`, `(f_1)`--`(f_4)`, and `l : ℕ`, there exists `Λ_tilde_l > 0`
(independent of `R > ‖x₀‖ + r₀` when `S₀ = 0`, yielding
`Λ_l_star R := Λ_tilde_l * R ^ ((N - 2)(q - 2))`)
such that for every `V` with those `(V_1)` parameters satisfying `(V_2)` with `Λ ≥ Λ_l_star R`
(or `(V_3)` with `Λ ≥ Λ_tilde_l` when `S₀ = 0`), `-\Delta u + V(x)u = f(x, u)` admits `l` pairs of
nontrivial weak and distributional solutions. -/
theorem exists_multiplicity_of_satisfiesV1With_rpow {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) {f : RN N → ℝ → ℝ}
    {q a₁ a₂ p θ S₀ : ℝ} (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ S₀) (hf4 : SatisfiesF4 N f) (l : ℕ) :
    ∃ (Λ_tilde_unif : ℝ) (Λ_tilde_of_R : ℝ → ℝ),
      0 < Λ_tilde_unif ∧ (∀ R, 0 < Λ_tilde_of_R R) ∧
      (S₀ = 0 → ∀ R, Λ_tilde_of_R R = Λ_tilde_unif) ∧
      ∀ {R Λ : ℝ}, ‖x₀‖ + r₀ < R →
        Λ_tilde_of_R R * R ^ (((N : ℝ) - 2) * (q - 2)) ≤ Λ →
        ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
          SatisfiesV2 N V q R Λ →
            ∃ u : Fin l → WeightedD12 N V (hVW.isAdmissiblePot hN), (∀ i, u i ≠ 0) ∧
              (∀ i, IsWeakSol V f (u i)) ∧ (∀ i, IsDistributionalSol hN V f (u i).toD12) ∧
              (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  obtain ⟨M_unif, M_of_R, hM_unif, hM_R, hM_eq, hcore⟩ :=
    exists_penGOdd_multiplicity_with_uniform_decay hN x₀ hr₀ hV_inf hα hvol hsmall
      hf1 hf2 hf3 hf4 l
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
  obtain ⟨u, u_cont, hu_ne, hu_sol, hu_dist, hu_ae, -, hdec⟩ :=
    hcore hR_gt hVW (fun _ hx ↦ hV2.pot_pos_of_le_norm hx)
  have hws : ∀ i : Fin l, IsWeakSol V f (u i) := fun i ↦ by
    refine isWeakSol_of_penGOdd_ae (hu_sol i) ?_
    filter_upwards [(hu_ae i).2] with x hux
    refine penGOdd_eq_f_of_bound fun hxR ↦ ?_
    have hux_le : |(u i).val x| ≤ M_of_R R * (R / ‖x‖) ^ (N - 2) := by
      rw [hux]; exact hdec i x hxR.le
    have hux_M : |(u i).val x| ≤ M_of_R R :=
      hux_le.trans (mul_le_of_le_one_right (hM_R R).le (rpow_sub_two_le_one N hR_pos hxR.le))
    have hV_lb : Λ_tilde_of_R R * ((R / ‖x‖) ^ (N - 2)) ^ (q - 2) ≤ V x :=
      pot_lower_of_v2_rpow hN hV2 hΛ_le hxR
    calc |f x ((u i).val x)|
        ≤ C_of_M (M_of_R R) * |(u i).val x| ^ (q - 1) := hf_of_M (M_of_R R) x _ hux_M
      _ ≤ C_of_M (M_of_R R) * ((M_of_R R) ^ (q - 2) * ((R / ‖x‖) ^ (N - 2)) ^ (q - 2) *
            |(u i).val x|) :=
          mul_le_mul_of_nonneg_left (abs_rpow_sub_one_le_mul hf1.2.1 (hM_R R).le
            (pow_nonneg (by positivity) _) hux_le) (hC_of_M (M_of_R R)).le
      _ = (1 / penK θ) * (Λ_tilde_of_R R * ((R / ‖x‖) ^ (N - 2)) ^ (q - 2)) * |(u i).val x| := by
          dsimp [Λ_tilde_of_R]; field_simp [hk_pos.ne']
      _ ≤ (1 / penK θ) * V x * |(u i).val x| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hV_lb (one_div_pos.mpr hk_pos).le) (abs_nonneg _)
  exact ⟨u, hu_ne, hws, fun i ↦ (hws i).isDistributionalSol, hu_dist⟩

/-- **Theorem 1.3**: under `(V_1)`--`(V_2)` and `(f_1)`--`(f_4)`, given `l : ℕ`,
there exists `Λ_l_star > 0` such that `-\Delta u + V(x)u = f(x, u)` possesses `l` pairs of
nontrivial solutions for every `Λ ≥ Λ_l_star`. -/
theorem exists_multiplicity_of_satisfiesV1With_satisfiesV2 {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd R : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) (hR : ‖x₀‖ + r₀ < R)
    {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ S₀ : ℝ}
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀)
    (hf4 : SatisfiesF4 N f) (l : ℕ) :
    ∃ Λ_l_star > 0, ∀ {Λ : ℝ}, Λ_l_star ≤ Λ →
      ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
        SatisfiesV2 N V q R Λ →
          ∃ u : Fin l → WeightedD12 N V (hVW.isAdmissiblePot hN), (∀ i, u i ≠ 0) ∧
            (∀ i, IsWeakSol V f (u i)) ∧ (∀ i, IsDistributionalSol hN V f (u i).toD12) ∧
            (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  obtain ⟨_, Λ_tilde_of_R, _, hΛ_pos, -, hmain⟩ :=
    exists_multiplicity_of_satisfiesV1With_rpow hN x₀ hr₀ hV_inf hα hvol hsmall
      hf1 hf2 hf3 hf4 l
  have hR_pos : 0 < R := by linarith [norm_nonneg x₀]
  exact ⟨Λ_tilde_of_R R * R ^ (((N : ℝ) - 2) * (q - 2)),
    mul_pos (hΛ_pos R) (Real.rpow_pos_of_pos hR_pos _),
    fun {Λ} hΛ {V} hVW hV2 ↦ hmain hR hΛ hVW hV2⟩

/-- **Theorem 1.3, baseline-potential form**: starting from `V₀` satisfying `(V_1)`
with `negPotSet V₀ ⊆ ball 0 r_in` and `r_in < R`, yields `Λ_l_star > 0` for all `V` agreeing with
`V₀` on `ball 0 r_in`, nonnegative outside, and satisfying `(V_2)`. -/
theorem exists_multiplicity_of_satisfiesV1_satisfiesV2 {N : ℕ} (hN : 3 ≤ N) {V₀ : RN N → ℝ}
    (hV₀ : SatisfiesV1 N V₀) {r_in R : ℝ} (hr_lt : r_in < R)
    (hneg : negPotSet V₀ ⊆ ball (0 : RN N) r_in)
    (hloc : (∀ x, 0 ≤ V₀ x) →
      ∃ x₀ r₀ V_inf, HasLocalPotBound V₀ x₀ r₀ V_inf ∧ ‖x₀‖ + r₀ < r_in)
    {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ S₀ : ℝ}
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀)
    (hf4 : SatisfiesF4 N f) (l : ℕ) :
    ∃ Λ_l_star > 0, ∀ {Λ : ℝ}, Λ_l_star ≤ Λ →
      ∀ {V : RN N → ℝ}, Continuous V → EqOn V V₀ (ball (0 : RN N) r_in) →
        (∀ x, r_in ≤ ‖x‖ → 0 ≤ V x) → SatisfiesV2 N V q R Λ →
          ∃ hA : IsAdmissiblePot N V,
            ∃ u : Fin l → WeightedD12 N V hA, (∀ i, u i ≠ 0) ∧
              (∀ i, IsWeakSol V f (u i)) ∧ (∀ i, IsDistributionalSol hN V f (u i).toD12) ∧
              (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  obtain ⟨x₀, r₀, V_inf, α, volBd, hr₀, hV_inf, hα, hvol, hsmall, hrad, htrans⟩ :=
    satisfiesV1With_of_eqOn_ball hN hV₀ hneg hloc
  obtain ⟨Λ_star, hΛ_pos, hmain⟩ :=
    exists_multiplicity_of_satisfiesV1With_satisfiesV2 hN x₀ hr₀ hV_inf hα hvol hsmall
      (hrad.trans hr_lt) hf1 hf2 hf3 hf4 l
  refine ⟨Λ_star, hΛ_pos, fun {Λ} hΛ {V} hVc hEq hnn_ext hV2 ↦ ?_⟩
  have hVW := htrans hVc hEq hnn_ext
  exact ⟨hVW.isAdmissiblePot hN, hmain hΛ hVW hV2⟩

/-- **Theorem 1.3, `S₀ = 0` `R`-independent form**: when `S₀ = 0`, produces
`Λ_tilde_l > 0` independent of `R` for `(V_3)`. -/
theorem exists_multiplicity_of_satisfiesV1With_satisfiesV3 {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) {f : RN N → ℝ → ℝ}
    {q a₁ a₂ p θ : ℝ} (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ 0) (hf4 : SatisfiesF4 N f) (l : ℕ) :
    ∃ Λ_tilde_l > 0, ∀ {R Λ : ℝ}, ‖x₀‖ + r₀ < R → Λ_tilde_l ≤ Λ →
      ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
        SatisfiesV3 N V q R Λ →
          ∃ u : Fin l → WeightedD12 N V (hVW.isAdmissiblePot hN), (∀ i, u i ≠ 0) ∧
            (∀ i, IsWeakSol V f (u i)) ∧ (∀ i, IsDistributionalSol hN V f (u i).toD12) ∧
            (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  obtain ⟨Λ_tilde_unif, Λ_tilde_of_R, hΛ_pos, _, hΛ_eq, hmain⟩ :=
    exists_multiplicity_of_satisfiesV1With_rpow hN x₀ hr₀ hV_inf hα hvol hsmall
      hf1 hf2 hf3 hf4 l
  refine ⟨Λ_tilde_unif, hΛ_pos, fun {R Λ} hR_gt hΛ_le {V} hVW hV3 ↦ ?_⟩
  rw [← hΛ_eq rfl R] at hΛ_le
  exact hmain hR_gt
    (mul_le_mul_of_nonneg_right hΛ_le (Real.rpow_nonneg hV3.2.1.le _)) hVW hV3.satisfiesV2

/-! ### 2. Proposition 1.4 and
Proposition 5.3 -/

/-- Equivalence between `limsup_{j → ∞} Λ_j / R_j^{(N-2)(q-2)} = ∞` in `ℝ≥0∞`
and unboundedness from above of `(Λ_j / R_j^{(N-2)(q-2)})`. -/
theorem limsup_div_rpow_eq_top_iff {N : ℕ} {q : ℝ} {R Λ : ℕ → ℝ} :
    Filter.limsup (fun j : ℕ ↦ ENNReal.ofReal (Λ j / (R j) ^ (((N : ℝ) - 2) * (q - 2))))
        Filter.atTop = ⊤ ↔
      ∀ M : ℝ, ∃ j : ℕ, M ≤ Λ j / (R j) ^ (((N : ℝ) - 2) * (q - 2)) := by
  constructor
  · intro htop M
    by_contra! hlt
    have hle : Filter.limsup
        (fun j : ℕ ↦ ENNReal.ofReal (Λ j / (R j) ^ (((N : ℝ) - 2) * (q - 2)))) Filter.atTop ≤
        ENNReal.ofReal (max M 0) :=
      Filter.limsup_le_of_le (by isBoundedDefault) (.of_forall fun j ↦
        ENNReal.ofReal_le_ofReal ((hlt j).le.trans (le_max_left M 0)))
    rw [htop] at hle
    exact not_lt_of_ge hle ENNReal.ofReal_lt_top
  · intro hunb
    by_contra! hne
    set L := Filter.limsup (fun j : ℕ ↦
      ENNReal.ofReal (Λ j / (R j) ^ (((N : ℝ) - 2) * (q - 2)))) Filter.atTop
    have hL_lt : L < ENNReal.ofReal (L.toReal + 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    have hfreq : ∃ᶠ j in Filter.atTop, ENNReal.ofReal (L.toReal + 1) ≤
        ENNReal.ofReal (Λ j / (R j) ^ (((N : ℝ) - 2) * (q - 2))) := by
      rw [Filter.frequently_atTop]
      intro N₀
      let B : ℝ := Finset.sum (Finset.range N₀) fun i ↦
        max (Λ i / (R i) ^ (((N : ℝ) - 2) * (q - 2))) 0
      obtain ⟨j, hj⟩ := hunb (max (L.toReal + 1) (B + 1))
      refine ⟨j, ?_, ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hj)⟩
      by_contra! hjlt
      have hle_B : Λ j / (R j) ^ (((N : ℝ) - 2) * (q - 2)) ≤ B := by
        dsimp only [B]
        exact (le_max_left _ 0).trans (Finset.single_le_sum
          (f := fun i ↦ max (Λ i / (R i) ^ (((N : ℝ) - 2) * (q - 2))) 0)
          (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.mpr hjlt))
      linarith [(le_max_right (L.toReal + 1) (B + 1)).trans hj]
    exact hL_lt.not_ge (Filter.le_limsup_of_frequently_le' hfreq)

/-- **Proposition 1.4**: if `V` satisfies `(V_1)` and `(V_4)` (`SatisfiesV5`)
with `limsup_{j → ∞} Λ_j / R_j^{(N-2)(q-2)} = ∞`, and `f` satisfies `(f_1)`, `(f_2)`, `(f_4)`,
and `(f_3)` with `S₀ = 0`, then `-\Delta u + V(x)u = f(x, u)` possesses infinitely many pairs of
nontrivial weak and distributional solutions. -/
theorem exists_infinitely_many_solutions_of_satisfiesV5 {N : ℕ} (hN : 3 ≤ N) {V : RN N → ℝ}
    (hV1 : SatisfiesV1 N V) {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ : ℝ} {R Λ : ℕ → ℝ}
    (hV5 : SatisfiesV5 N V q R Λ) (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ 0) (hf4 : SatisfiesF4 N f)
    (hunb : ∀ M : ℝ, ∃ j : ℕ, M ≤ Λ j / (R j) ^ (((N : ℝ) - 2) * (q - 2))) :
    ∃ hA : IsAdmissiblePot N V,
      {u : WeightedD12 N V hA | u ≠ 0 ∧ IsWeakSol V f u}.Infinite ∧
      ∃ u : ℕ → WeightedD12 N V hA, (∀ n, u n ≠ 0) ∧
        (∀ n, IsWeakSol V f (u n)) ∧ (∀ n, IsDistributionalSol hN V f (u n).toD12) ∧
        (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  refine exists_infinitely_many_of_satisfiesV1_fin hN hV1
    fun {x₀ r₀ V_inf α volBd} hr₀ hV_inf hα hvol hsmall hVW l ↦ ?_
  let e₁ : RN N := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  obtain ⟨Λ_tilde_unif, Λ_tilde_of_R, _, _, hΛ_eq, hmult⟩ :=
    exists_multiplicity_of_satisfiesV1With_rpow hN x₀ hr₀ hV_inf hα hvol hsmall
      hf1 hf2 hf3 hf4 l
  let R₀ : ℝ := max (‖x₀‖ + r₀) 1
  obtain ⟨B_V, hB_V⟩ := (isCompact_closedBall (0 : RN N) R₀).exists_bound_of_continuousOn
    hV1.continuous.continuousOn
  obtain ⟨j, hj⟩ := hunb (max Λ_tilde_unif (|B_V| + 1))
  have hRj_gt : R₀ < R j := by
    by_contra! hle
    have hRj_pos : 0 < R j := (hV5 j).1
    let xj : RN N := (R j) • e₁
    have hxj_norm : ‖xj‖ = R j := by
      rw [norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg hRj_pos.le]
    have hV_lb : Λ j / (R j) ^ (((N : ℝ) - 2) * (q - 2)) ≤ V xj := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hRj_pos _), mul_comm (V xj), ← hxj_norm]
      exact (hV5 j).2.2 xj hxj_norm.ge
    have hV_ub : V xj ≤ |B_V| := (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ hB_V xj (mem_closedBall_zero_iff.mpr (hxj_norm.trans_le hle))).trans
        (le_abs_self B_V))
    linarith [(le_max_right Λ_tilde_unif (|B_V| + 1)).trans hj]
  have hRj_pos : 0 < R j := (hV5 j).1
  have hΛ_ge : Λ_tilde_of_R (R j) * (R j) ^ (((N : ℝ) - 2) * (q - 2)) ≤ Λ j := by
    rw [hΛ_eq rfl (R j)]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hRj_pos _)).mp
      ((le_max_left Λ_tilde_unif (|B_V| + 1)).trans hj)
  obtain ⟨v, hv_ne, hv_ws, -, hv_dist⟩ :=
    hmult ((le_max_left _ _).trans_lt hRj_gt) hΛ_ge hVW (hV5.satisfiesV2 j)
  exact ⟨v, hv_ne, hv_ws, hv_dist⟩

/-- **Proposition 1.4, `limsup` form**: directly takes `(\ref{condprop4})`. -/
theorem exists_infinitely_many_solutions_of_satisfiesV5_limsup {N : ℕ} (hN : 3 ≤ N)
    {V : RN N → ℝ} (hV1 : SatisfiesV1 N V) {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ : ℝ} {R Λ : ℕ → ℝ}
    (hV5 : SatisfiesV5 N V q R Λ) (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ 0) (hf4 : SatisfiesF4 N f)
    (hlim : Filter.limsup (fun j : ℕ ↦
      ENNReal.ofReal (Λ j / (R j) ^ (((N : ℝ) - 2) * (q - 2)))) Filter.atTop = ⊤) :
    ∃ hA : IsAdmissiblePot N V,
      {u : WeightedD12 N V hA | u ≠ 0 ∧ IsWeakSol V f u}.Infinite ∧
      ∃ u : ℕ → WeightedD12 N V hA, (∀ n, u n ≠ 0) ∧
        (∀ n, IsWeakSol V f (u n)) ∧ (∀ n, IsDistributionalSol hN V f (u n).toD12) ∧
        (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) :=
  exists_infinitely_many_solutions_of_satisfiesV5 hN hV1 hV5 hf1 hf2 hf3 hf4
    (limsup_div_rpow_eq_top_iff.mp hlim)

/-- **Proposition 5.3, uniform family form**: for general `S₀ ≥ 0`, given
`(V_1)` parameters `(x₀, r₀, V_inf, α, volBd)`, radii `R j > ‖x₀‖ + r₀`, and `(f_1)`--`(f_4)`,
there exists a double sequence `(Λ^*_{j, l}) ⊂ (0, ∞)` such that `-\Delta u + V(x)u = f(x, u)`
admits infinitely many pairs of nontrivial solutions for every `V` sharing those `(V_1)` parameters
whenever `(V_4)` (`SatisfiesV5`) holds and a subsequence `(Λ_{j_i})` satisfies
`Λ_{j_i} ≥ Λ^*_{j_i, l_i}` with `l_i → ∞`. -/
theorem exists_seq_threshold_of_satisfiesV1With_satisfiesV5 {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α)
    (hvol : 0 ≤ volBd) (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N)
    {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ S₀ : ℝ} {R : ℕ → ℝ}
    (hR_gt : ∀ j, ‖x₀‖ + r₀ < R j) (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ S₀) (hf4 : SatisfiesF4 N f) :
    ∃ Λ_star : ℕ → ℕ → ℝ, (∀ j l, 0 < Λ_star j l) ∧
      ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd)
        {Λ : ℕ → ℝ}, SatisfiesV5 N V q R Λ →
          ∀ {φ l_seq : ℕ → ℕ}, Tendsto l_seq atTop atTop →
            (∀ i, Λ_star (φ i) (l_seq i) ≤ Λ (φ i)) →
              {u : WeightedD12 N V (hVW.isAdmissiblePot hN) | u ≠ 0 ∧ IsWeakSol V f u}.Infinite ∧
              ∃ u : ℕ → WeightedD12 N V (hVW.isAdmissiblePot hN), (∀ n, u n ≠ 0) ∧
                (∀ n, IsWeakSol V f (u n)) ∧
                (∀ n, IsDistributionalSol hN V f (u n).toD12) ∧
                (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  choose _ Λ_of_R _ hΛ_of_R_pos _ hmult using fun l : ℕ ↦
    exists_multiplicity_of_satisfiesV1With_rpow hN x₀ hr₀ hV_inf hα hvol hsmall
      hf1 hf2 hf3 hf4 l
  have hR_pos : ∀ j, 0 < R j := fun j ↦ by linarith [norm_nonneg x₀, hR_gt j]
  let Λ_star : ℕ → ℕ → ℝ := fun j l ↦ Λ_of_R l (R j) * (R j) ^ (((N : ℝ) - 2) * (q - 2))
  refine ⟨Λ_star,
    fun j l ↦ mul_pos (hΛ_of_R_pos l (R j)) (Real.rpow_pos_of_pos (hR_pos j) _),
    fun {V} hVW {Λ} hV5 {φ l_seq} hl_tend hsub ↦ ?_⟩
  obtain ⟨hK_inf, u, hu_mem, hu_dist⟩ :=
    exists_seq_distinct_non_opposite_of_forall_fin
      (K := {w : WeightedD12 N V (hVW.isAdmissiblePot hN) | w ≠ 0 ∧ IsWeakSol V f w})
      fun L ↦ by
        obtain ⟨i, hi_ge⟩ := (hl_tend.eventually (eventually_ge_atTop L)).exists
        let j : ℕ := φ i
        have hΛ_ge : Λ_of_R (l_seq i) (R j) * (R j) ^ (((N : ℝ) - 2) * (q - 2)) ≤ Λ j := hsub i
        obtain ⟨v_big, hv1, hv2, -, hv3⟩ :=
          hmult (l_seq i) (hR_gt j) hΛ_ge hVW (hV5.satisfiesV2 j)
        let emb : Fin L ↪ Fin (l_seq i) := ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 hi_ge⟩,
          fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
        exact ⟨fun k ↦ v_big (emb k), fun k ↦ ⟨hv1 _, hv2 _⟩,
          fun a b hab ↦ hv3 _ _ (emb.injective.ne hab)⟩
  exact ⟨hK_inf, u, fun n ↦ (hu_mem n).1, fun n ↦ (hu_mem n).2,
    fun n ↦ (hu_mem n).2.isDistributionalSol, hu_dist⟩

/-- **Proposition 5.3, baseline-potential form**: for general `S₀ ≥ 0`, starting
from `V₀` satisfying `(V_1)` with `negPotSet V₀ ⊆ ball 0 r_in` and `r_in < R j`, yields a double
sequence `(Λ^*_{j, l}) ⊂ (0, ∞)` such that `-\Delta u + V(x)u = f(x, u)` admits infinitely many
pairs of nontrivial solutions for every `V` agreeing with `V₀` on `ball 0 r_in`, nonnegative
outside, and satisfying `(V_4)` (`SatisfiesV5`) with `Λ_{j_i} ≥ Λ^*_{j_i, l_i}` and
`l_i → ∞`. -/
theorem exists_seq_threshold_of_satisfiesV5 {N : ℕ} (hN : 3 ≤ N) {V₀ : RN N → ℝ}
    (hV₀ : SatisfiesV1 N V₀) {r_in : ℝ} (hneg : negPotSet V₀ ⊆ ball (0 : RN N) r_in)
    (hloc : (∀ x, 0 ≤ V₀ x) →
      ∃ x₀ r₀ V_inf, HasLocalPotBound V₀ x₀ r₀ V_inf ∧ ‖x₀‖ + r₀ < r_in)
    {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ S₀ : ℝ} {R : ℕ → ℝ}
    (hR_gt : ∀ j, r_in < R j)
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ S₀) (hf4 : SatisfiesF4 N f) :
    ∃ Λ_star : ℕ → ℕ → ℝ, (∀ j l, 0 < Λ_star j l) ∧
      ∀ {V : RN N → ℝ}, Continuous V → EqOn V V₀ (ball (0 : RN N) r_in) →
        (∀ x, r_in ≤ ‖x‖ → 0 ≤ V x) →
        ∀ {Λ : ℕ → ℝ}, SatisfiesV5 N V q R Λ →
          ∀ {φ l_seq : ℕ → ℕ}, Tendsto l_seq atTop atTop →
            (∀ i, Λ_star (φ i) (l_seq i) ≤ Λ (φ i)) →
              ∃ hA : IsAdmissiblePot N V,
                {u : WeightedD12 N V hA | u ≠ 0 ∧ IsWeakSol V f u}.Infinite ∧
                ∃ u : ℕ → WeightedD12 N V hA, (∀ n, u n ≠ 0) ∧
                  (∀ n, IsWeakSol V f (u n)) ∧
                  (∀ n, IsDistributionalSol hN V f (u n).toD12) ∧
                  (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  obtain ⟨x₀, r₀, V_inf, α, volBd, hr₀, hV_inf, hα, hvol, hsmall, hrad, htrans⟩ :=
    satisfiesV1With_of_eqOn_ball hN hV₀ hneg hloc
  obtain ⟨Λ_star, hΛ_pos, hmain⟩ :=
    exists_seq_threshold_of_satisfiesV1With_satisfiesV5 hN x₀ hr₀ hV_inf hα hvol hsmall
      (fun j ↦ hrad.trans (hR_gt j)) hf1 hf2 hf3 hf4
  refine ⟨Λ_star, hΛ_pos, fun {V} hVc hEq hnn_ext {Λ} hV5 {φ l_seq} hl_tend hsub ↦ ?_⟩
  have hVW := htrans hVc hEq hnn_ext
  exact ⟨hVW.isAdmissiblePot hN, hmain hVW hV5 hl_tend hsub⟩

/-! ### 3. Theorem 5.4 and Remark 5.5:
exponential-flatness multiplicity -/

/-- **Theorem 5.4, uniform family form**: under `(V_1)` parameters
`(x₀, r₀, V_inf, α, volBd)`, `(\widehat{f_1})`, `(f_2)`--`(f_4)`, and `l : ℕ`, yields `Λ_l, μ_l > 0`
(with `R`-independent constants when `S₀ = 0`) giving `l` pairs of nontrivial solutions. -/
theorem exists_multiplicity_of_satisfiesV1With_exp {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) {f : RN N → ℝ → ℝ}
    {q a a₁ a₂ p θ S₀ : ℝ} (hf1h : SatisfiesF1Hat N f q a) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ S₀) (hf4 : SatisfiesF4 N f) (l : ℕ) :
    ∃ (Λ_unif μ_hat_unif : ℝ) (Λ_of_R μ_hat_of_R : ℝ → ℝ),
      0 < Λ_unif ∧ 0 < μ_hat_unif ∧ (∀ R, 0 < Λ_of_R R) ∧ (∀ R, 0 < μ_hat_of_R R) ∧
      (S₀ = 0 → ∀ R, Λ_of_R R = Λ_unif ∧ μ_hat_of_R R = μ_hat_unif) ∧
      ∀ {R Λ μ : ℝ}, ‖x₀‖ + r₀ < R → Λ_of_R R ≤ Λ → 0 < μ →
        μ ≤ μ_hat_of_R R / R ^ (((N : ℝ) - 2) * q) →
        ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
          SatisfiesV4 N V q R Λ μ →
            ∃ u : Fin l → WeightedD12 N V (hVW.isAdmissiblePot hN), (∀ i, u i ≠ 0) ∧
              (∀ i, IsWeakSol V f (u i)) ∧ (∀ i, IsDistributionalSol hN V f (u i).toD12) ∧
              (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  have hf1_aux : SatisfiesF1 N f 3 := hf1h.satisfiesF1 (q' := 3) (by norm_num)
  obtain ⟨M_unif, M_of_R, hM_unif, hM_R, hM_eq, hcore⟩ :=
    exists_penGOdd_multiplicity_with_uniform_decay hN x₀ hr₀ hV_inf hα hvol hsmall
      hf1_aux hf2 hf3 hf4 l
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
  obtain ⟨u, u_cont, hu_ne, hu_sol, hu_dist, hu_ae, -, hdec⟩ :=
    hcore hR_gt hVW (fun _ hx ↦ hV4.pot_pos_of_le_norm hx)
  have hws : ∀ i : Fin l, IsWeakSol V f (u i) := fun i ↦ by
    refine isWeakSol_of_penGOdd_ae (hu_sol i) ?_
    filter_upwards [(hu_ae i).2] with x hux
    refine penGOdd_eq_f_of_bound fun hxR ↦ ?_
    rcases eq_or_ne ((u i).val x) 0 with hs0 | hs_ne
    · simp [hs0, hf1h.map_zero x]
    · have hs_pos : 0 < |(u i).val x| := abs_pos.mpr hs_ne
      have hux_le : |(u i).val x| ≤ M_of_R R * (R / ‖x‖) ^ (N - 2) := by
        rw [hux]; exact hdec i x hxR.le
      have hux_M : |(u i).val x| ≤ M_of_R R :=
        hux_le.trans (mul_le_of_le_one_right (hM_R R).le (rpow_sub_two_le_one N hR_pos hxR.le))
      have hexp_le : Real.exp (-â / |(u i).val x| ^ q) ≤
          Real.exp (-μ * ‖x‖ ^ (((N : ℝ) - 2) * q)) := by
        refine (exp_neg_div_le_of_decay hN hR_pos hxR hq hâ₀ (hM_R R) hs_pos hux_le).trans ?_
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
      calc |f x ((u i).val x)|
          ≤ C_of_M (M_of_R R) * Real.exp (-â / |(u i).val x| ^ q) * |(u i).val x| :=
            hf_of_M (M_of_R R) x _ hux_M hs_ne
        _ ≤ C_of_M (M_of_R R) * Real.exp (-μ * ‖x‖ ^ (((N : ℝ) - 2) * q)) * |(u i).val x| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (hC_of_M (M_of_R R)).le) (abs_nonneg _)
        _ = (1 / penK θ) * (Λ_of_R R * Real.exp (-μ * ‖x‖ ^ (((N : ℝ) - 2) * q))) *
              |(u i).val x| := by
            dsimp [Λ_of_R]; field_simp [hk_pos.ne']
        _ ≤ (1 / penK θ) * V x * |(u i).val x| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hV_lb (one_div_pos.mpr hk_pos).le) (abs_nonneg _)
  exact ⟨u, hu_ne, hws, fun i ↦ (hws i).isDistributionalSol, hu_dist⟩

/-- **Theorem 5.4**: under `(V_1)`, `(V_4)`, `(\widehat{f_1})`, and
`(f_2)`--`(f_4)`, given `l : ℕ`, there exist `Λ^*_l, μ^*_l > 0` such that
`-\Delta u + V(x)u = f(x, u)` admits `l` pairs of nontrivial solutions for every `Λ ≥ Λ^*_l` and
`0 < μ ≤ μ^*_l`. -/
theorem exists_multiplicity_of_satisfiesV1With_satisfiesV4 {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd R : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) (hR : ‖x₀‖ + r₀ < R)
    {f : RN N → ℝ → ℝ} {q a a₁ a₂ p θ S₀ : ℝ}
    (hf1h : SatisfiesF1Hat N f q a) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀)
    (hf4 : SatisfiesF4 N f) (l : ℕ) :
    ∃ Λ_l_star > 0, ∃ μ_l_star > 0, ∀ {Λ μ : ℝ}, Λ_l_star ≤ Λ → 0 < μ → μ ≤ μ_l_star →
      ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
        SatisfiesV4 N V q R Λ μ →
          ∃ u : Fin l → WeightedD12 N V (hVW.isAdmissiblePot hN), (∀ i, u i ≠ 0) ∧
            (∀ i, IsWeakSol V f (u i)) ∧ (∀ i, IsDistributionalSol hN V f (u i).toD12) ∧
            (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  obtain ⟨_, _, Λ_of_R, μ_hat_of_R, _, _, hΛ_pos, hμ_pos, -, hmain⟩ :=
    exists_multiplicity_of_satisfiesV1With_exp hN x₀ hr₀ hV_inf hα hvol hsmall
      hf1h hf2 hf3 hf4 l
  have hR_pos : 0 < R := by linarith [norm_nonneg x₀]
  exact ⟨Λ_of_R R, hΛ_pos R, μ_hat_of_R R / R ^ (((N : ℝ) - 2) * q),
    div_pos (hμ_pos R) (Real.rpow_pos_of_pos hR_pos _),
    fun {Λ μ} hΛ hμ0 hμ {V} hVW hV4 ↦ hmain hR hΛ hμ0 hμ hVW hV4⟩

/-- **Theorem 5.4, baseline-potential form**: starting from `V₀` satisfying `(V_1)`
with `negPotSet V₀ ⊆ ball 0 r_in` and `r_in < R`, yields `Λ^*_l, μ^*_l > 0` for all `V` agreeing
with `V₀` on `ball 0 r_in`, nonnegative outside, and satisfying `(V_4)`. -/
theorem exists_multiplicity_of_satisfiesV1_satisfiesV4 {N : ℕ} (hN : 3 ≤ N) {V₀ : RN N → ℝ}
    (hV₀ : SatisfiesV1 N V₀) {r_in R : ℝ} (hr_lt : r_in < R)
    (hneg : negPotSet V₀ ⊆ ball (0 : RN N) r_in)
    (hloc : (∀ x, 0 ≤ V₀ x) →
      ∃ x₀ r₀ V_inf, HasLocalPotBound V₀ x₀ r₀ V_inf ∧ ‖x₀‖ + r₀ < r_in)
    {f : RN N → ℝ → ℝ} {q a a₁ a₂ p θ S₀ : ℝ}
    (hf1h : SatisfiesF1Hat N f q a) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀)
    (hf4 : SatisfiesF4 N f) (l : ℕ) :
    ∃ Λ_l_star > 0, ∃ μ_l_star > 0, ∀ {Λ μ : ℝ}, Λ_l_star ≤ Λ → 0 < μ → μ ≤ μ_l_star →
      ∀ {V : RN N → ℝ}, Continuous V → EqOn V V₀ (ball (0 : RN N) r_in) →
        (∀ x, r_in ≤ ‖x‖ → 0 ≤ V x) → SatisfiesV4 N V q R Λ μ →
          ∃ hA : IsAdmissiblePot N V,
            ∃ u : Fin l → WeightedD12 N V hA, (∀ i, u i ≠ 0) ∧
              (∀ i, IsWeakSol V f (u i)) ∧ (∀ i, IsDistributionalSol hN V f (u i).toD12) ∧
              (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  obtain ⟨x₀, r₀, V_inf, α, volBd, hr₀, hV_inf, hα, hvol, hsmall, hrad, htrans⟩ :=
    satisfiesV1With_of_eqOn_ball hN hV₀ hneg hloc
  obtain ⟨Λ_star, hΛ_pos, μ_star, hμ_pos, hmain⟩ :=
    exists_multiplicity_of_satisfiesV1With_satisfiesV4 hN x₀ hr₀ hV_inf hα hvol hsmall
      (hrad.trans hr_lt) hf1h hf2 hf3 hf4 l
  refine ⟨Λ_star, hΛ_pos, μ_star, hμ_pos, fun {Λ μ} hΛ hμ0 hμ {V} hVc hEq hnn_ext hV4 ↦ ?_⟩
  have hVW := htrans hVc hEq hnn_ext
  exact ⟨hVW.isAdmissiblePot hN, hmain hΛ hμ0 hμ hVW hV4⟩

/-- **Theorem 5.4, `S₀ = 0` `(V_6)` form**: produces `R`-independent thresholds
`Λ_hat_l, μ_hat_l > 0` for `l` pairs of nontrivial solutions under `(V_6)`. -/
theorem exists_multiplicity_of_satisfiesV1With_satisfiesV6 {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) {f : RN N → ℝ → ℝ}
    {q a a₁ a₂ p θ : ℝ} (hf1h : SatisfiesF1Hat N f q a) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ 0) (hf4 : SatisfiesF4 N f) (l : ℕ) :
    ∃ Λ_hat_l > 0, ∃ μ_hat_l > 0,
      ∀ {R Λ μ : ℝ}, ‖x₀‖ + r₀ < R → Λ_hat_l ≤ Λ → 0 < μ → μ ≤ μ_hat_l →
        ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
          SatisfiesV6 N V q R Λ μ →
            ∃ u : Fin l → WeightedD12 N V (hVW.isAdmissiblePot hN), (∀ i, u i ≠ 0) ∧
              (∀ i, IsWeakSol V f (u i)) ∧ (∀ i, IsDistributionalSol hN V f (u i).toD12) ∧
              (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  obtain ⟨Λ_unif, μ_hat_unif, Λ_of_R, μ_hat_of_R, hΛ_pos, hμ_pos, _, _, heq, hmain⟩ :=
    exists_multiplicity_of_satisfiesV1With_exp hN x₀ hr₀ hV_inf hα hvol hsmall
      hf1h hf2 hf3 hf4 l
  refine ⟨Λ_unif, hΛ_pos, μ_hat_unif, hμ_pos, fun {R Λ μ} hR_gt hΛ_le hμ0 hμ_le {V} hVW hV6 ↦ ?_⟩
  obtain ⟨hΛ_eq, hμ_eq⟩ := heq rfl R
  have hR_pos : 0 < R := hV6.2.2.1
  have hrpow_pos : 0 < R ^ (((N : ℝ) - 2) * q) := Real.rpow_pos_of_pos hR_pos _
  exact hmain hR_gt (hΛ_eq.symm ▸ hΛ_le) (div_pos hμ0 hrpow_pos)
    (by rw [hμ_eq]; exact div_le_div_of_nonneg_right hμ_le hrpow_pos.le) hVW hV6.satisfiesV4

/-- **Remark 5.5, `S₀ = 0` exponential version of Proposition 1.4**: under `(V_1)`,
`(\widehat{f_1})`, `(f_2)`, `(f_4)`, and `(f_3)` with `S₀ = 0`, if `V` satisfies the sequence
version of `(V_6)` with `r_min ≤ R_j` and arbitrarily large `Λ_j` alongside arbitrarily small
`μ_j`, then `-\Delta u + V(x)u = f(x, u)` possesses infinitely many pairs of nontrivial
solutions. -/
theorem exists_infinitely_many_solutions_exp_zero_S0 {N : ℕ} (hN : 3 ≤ N) {V : RN N → ℝ}
    (hV1 : SatisfiesV1 N V) {f : RN N → ℝ → ℝ} {q a a₁ a₂ p θ : ℝ} {R Λ μ : ℕ → ℝ} {r_min : ℝ}
    (hr_min : 0 < r_min) (hR_lb : ∀ j, r_min ≤ R j)
    (hV6_seq : ∀ j, 0 < Λ j ∧ 0 < μ j ∧
      ∀ x, R j ≤ ‖x‖ → Λ j ≤ Real.exp (μ j * (‖x‖ / R j) ^ (((N : ℝ) - 2) * q)) * V x)
    (hf1h : SatisfiesF1Hat N f q a) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ 0) (hf4 : SatisfiesF4 N f)
    (hunb : ∀ M ε : ℝ, 0 < ε → ∃ j : ℕ, M ≤ Λ j ∧ μ j ≤ ε) :
    ∃ hA : IsAdmissiblePot N V,
      {u : WeightedD12 N V hA | u ≠ 0 ∧ IsWeakSol V f u}.Infinite ∧
      ∃ u : ℕ → WeightedD12 N V hA, (∀ n, u n ≠ 0) ∧
        (∀ n, IsWeakSol V f (u n)) ∧ (∀ n, IsDistributionalSol hN V f (u n).toD12) ∧
        (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  refine exists_infinitely_many_of_satisfiesV1_fin hN hV1
    fun {x₀ r₀ V_inf α volBd} hr₀ hV_inf hα hvol hsmall hVW l ↦ ?_
  let e₁ : RN N := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  obtain ⟨Λ_hat_l, _, μ_hat_l, hμ_pos, hmult⟩ :=
    exists_multiplicity_of_satisfiesV1With_satisfiesV6 hN x₀ hr₀ hV_inf hα hvol hsmall
      hf1h hf2 hf3 hf4 l
  let R₀ : ℝ := max (‖x₀‖ + r₀) r_min
  obtain ⟨B_V, hB_V⟩ := (isCompact_closedBall (0 : RN N) R₀).exists_bound_of_continuousOn
    hV1.continuous.continuousOn
  obtain ⟨j, hjΛ, hjμ⟩ := hunb (max Λ_hat_l (Real.exp 1 * |B_V| + 1)) (min μ_hat_l 1)
    (lt_min hμ_pos zero_lt_one)
  have hRj_pos : 0 < R j := hr_min.trans_le (hR_lb j)
  have hRj_gt : ‖x₀‖ + r₀ < R j := by
    refine (le_max_left (‖x₀‖ + r₀) r_min).trans_lt ?_
    by_contra! hle
    let xj : RN N := (R j) • e₁
    have hxj_norm : ‖xj‖ = R j := by
      rw [norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg hRj_pos.le]
    have hV_lb : Λ j ≤ Real.exp (μ j) * V xj := by
      have h1 := (hV6_seq j).2.2 xj hxj_norm.ge
      rw [hxj_norm, div_self hRj_pos.ne', Real.one_rpow, mul_one] at h1
      exact h1
    have hV_ub : V xj ≤ |B_V| := (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ hB_V xj (mem_closedBall_zero_iff.mpr (hxj_norm.trans_le hle))).trans
        (le_abs_self B_V))
    have hexp_le : Real.exp (μ j) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (hjμ.trans (min_le_right _ _))
    have hV_nn : 0 ≤ V xj :=
      (pos_of_mul_pos_right ((hV6_seq j).1.trans_le hV_lb) (Real.exp_pos _).le).le
    have hprod : Real.exp (μ j) * V xj ≤ Real.exp 1 * |B_V| :=
      mul_le_mul hexp_le hV_ub hV_nn (Real.exp_pos 1).le
    linarith [(le_max_right Λ_hat_l (Real.exp 1 * |B_V| + 1)).trans hjΛ]
  have hV6_j : SatisfiesV6 N V q (R j) (Λ j) (μ j) :=
    ⟨(hV6_seq j).1, (hV6_seq j).2.1, hRj_pos, (hV6_seq j).2.2⟩
  obtain ⟨v, hv1, hv2, -, hv3⟩ := hmult hRj_gt ((le_max_left _ _).trans hjΛ)
    (hV6_seq j).2.1 (hjμ.trans (min_le_left _ _)) hVW hV6_j
  exact ⟨v, hv1, hv2, hv3⟩

/-- **Remark 5.5, general `S₀ ≥ 0` uniform family form**: given `(V_1)` parameters
`(x₀, r₀, V_inf, α, volBd)`, radii `R j > ‖x₀‖ + r₀`, `(\widehat{f_1})`, and `(f_2)`--`(f_4)`,
there exist double sequences `(Λ^*_{j, l}), (μ^*_{j, l}) ⊂ (0, ∞)` such that
`-\Delta u + V(x)u = f(x, u)` admits infinitely many pairs of nontrivial solutions for every `V`
sharing those `(V_1)` parameters whenever the sequence `(V_4)` condition holds with
`Λ_{j_i} ≥ Λ^*_{j_i, l_i}` and `0 < μ_{j_i} ≤ μ^*_{j_i, l_i}` (`l_i → ∞`). -/
theorem exists_infinitely_many_solutions_exp_general_S0_of_satisfiesV1With {N : ℕ} (hN : 3 ≤ N)
    (x₀ : RN N) {r₀ V_inf α volBd : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α)
    (hvol : 0 ≤ volBd) (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N)
    {f : RN N → ℝ → ℝ} {q a a₁ a₂ p θ S₀ : ℝ} {R : ℕ → ℝ}
    (hR_gt : ∀ j, ‖x₀‖ + r₀ < R j) (hf1h : SatisfiesF1Hat N f q a)
    (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) (hf4 : SatisfiesF4 N f) :
    ∃ (Λ_star μ_star : ℕ → ℕ → ℝ),
      (∀ j l, 0 < Λ_star j l) ∧ (∀ j l, 0 < μ_star j l) ∧
      ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd)
        {Λ μ : ℕ → ℝ},
        (∀ j, 0 < Λ j ∧ 0 < μ j ∧
          ∀ x, R j ≤ ‖x‖ → Λ j ≤ Real.exp (μ j * ‖x‖ ^ (((N : ℝ) - 2) * q)) * V x) →
        ∀ {φ l_seq : ℕ → ℕ}, Tendsto l_seq atTop atTop →
          (∀ i, Λ_star (φ i) (l_seq i) ≤ Λ (φ i) ∧ μ (φ i) ≤ μ_star (φ i) (l_seq i)) →
            {u : WeightedD12 N V (hVW.isAdmissiblePot hN) | u ≠ 0 ∧ IsWeakSol V f u}.Infinite ∧
            ∃ u : ℕ → WeightedD12 N V (hVW.isAdmissiblePot hN), (∀ n, u n ≠ 0) ∧
              (∀ n, IsWeakSol V f (u n)) ∧
              (∀ n, IsDistributionalSol hN V f (u n).toD12) ∧
              (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  choose _ _ Λ_of_R μ_hat_of_R _ _ hΛ_pos hμ_pos _ hmult using fun l : ℕ ↦
    exists_multiplicity_of_satisfiesV1With_exp hN x₀ hr₀ hV_inf hα hvol hsmall
      hf1h hf2 hf3 hf4 l
  have hR_pos : ∀ j, 0 < R j := fun j ↦ by linarith [norm_nonneg x₀, hR_gt j]
  let Λ_star : ℕ → ℕ → ℝ := fun j l ↦ Λ_of_R l (R j)
  let μ_star : ℕ → ℕ → ℝ := fun j l ↦ μ_hat_of_R l (R j) / (R j) ^ (((N : ℝ) - 2) * q)
  refine ⟨Λ_star, μ_star, fun j l ↦ hΛ_pos l (R j),
    fun j l ↦ div_pos (hμ_pos l (R j)) (Real.rpow_pos_of_pos (hR_pos j) _),
    fun {V} hVW {Λ μ} hV4_seq {φ l_seq} hl_tend hsub ↦ ?_⟩
  obtain ⟨hK_inf, u, hu_mem, hu_dist⟩ :=
    exists_seq_distinct_non_opposite_of_forall_fin
      (K := {w : WeightedD12 N V (hVW.isAdmissiblePot hN) | w ≠ 0 ∧ IsWeakSol V f w})
      fun L ↦ by
        obtain ⟨i, hi_ge⟩ := (hl_tend.eventually (eventually_ge_atTop L)).exists
        let j : ℕ := φ i
        obtain ⟨hΛ_ge, hμ_le⟩ := hsub i
        have hV4_j : SatisfiesV4 N V q (R j) (Λ j) (μ j) :=
          ⟨(hV4_seq j).1, (hV4_seq j).2.1, hR_pos j, (hV4_seq j).2.2⟩
        obtain ⟨v_big, hv1, hv2, -, hv3⟩ :=
          hmult (l_seq i) (hR_gt j) hΛ_ge (hV4_seq j).2.1 hμ_le hVW hV4_j
        let emb : Fin L ↪ Fin (l_seq i) := ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 hi_ge⟩,
          fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
        exact ⟨fun k ↦ v_big (emb k), fun k ↦ ⟨hv1 _, hv2 _⟩,
          fun a b hab ↦ hv3 _ _ (emb.injective.ne hab)⟩
  exact ⟨hK_inf, u, fun n ↦ (hu_mem n).1, fun n ↦ (hu_mem n).2,
    fun n ↦ (hu_mem n).2.isDistributionalSol, hu_dist⟩

/-- **Remark 5.5, general `S₀ ≥ 0` baseline-potential form**: starting from `V₀`
satisfying `(V_1)` with `negPotSet V₀ ⊆ ball 0 r_in` and `r_in < R j`, yields double sequences
`(Λ^*_{j, l}), (μ^*_{j, l}) ⊂ (0, ∞)` such that `-\Delta u + V(x)u = f(x, u)` admits infinitely
many pairs of nontrivial solutions for every `V` agreeing with `V₀` on `ball 0 r_in`, nonnegative
outside, and satisfying the sequence `(V_4)` condition with `Λ_{j_i} ≥ Λ^*_{j_i, l_i}` and
`0 < μ_{j_i} ≤ μ^*_{j_i, l_i}` (`l_i → ∞`). -/
theorem exists_infinitely_many_solutions_exp_general_S0 {N : ℕ} (hN : 3 ≤ N) {V₀ : RN N → ℝ}
    (hV₀ : SatisfiesV1 N V₀) {r_in : ℝ} (hneg : negPotSet V₀ ⊆ ball (0 : RN N) r_in)
    (hloc : (∀ x, 0 ≤ V₀ x) →
      ∃ x₀ r₀ V_inf, HasLocalPotBound V₀ x₀ r₀ V_inf ∧ ‖x₀‖ + r₀ < r_in)
    {f : RN N → ℝ → ℝ} {q a a₁ a₂ p θ S₀ : ℝ} {R : ℕ → ℝ}
    (hR_gt : ∀ j, r_in < R j) (hf1h : SatisfiesF1Hat N f q a)
    (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) (hf4 : SatisfiesF4 N f) :
    ∃ (Λ_star μ_star : ℕ → ℕ → ℝ),
      (∀ j l, 0 < Λ_star j l) ∧ (∀ j l, 0 < μ_star j l) ∧
      ∀ {V : RN N → ℝ}, Continuous V → EqOn V V₀ (ball (0 : RN N) r_in) →
        (∀ x, r_in ≤ ‖x‖ → 0 ≤ V x) →
        ∀ {Λ μ : ℕ → ℝ},
          (∀ j, 0 < Λ j ∧ 0 < μ j ∧
            ∀ x, R j ≤ ‖x‖ → Λ j ≤ Real.exp (μ j * ‖x‖ ^ (((N : ℝ) - 2) * q)) * V x) →
          ∀ {φ l_seq : ℕ → ℕ}, Tendsto l_seq atTop atTop →
            (∀ i, Λ_star (φ i) (l_seq i) ≤ Λ (φ i) ∧ μ (φ i) ≤ μ_star (φ i) (l_seq i)) →
              ∃ hA : IsAdmissiblePot N V,
                {u : WeightedD12 N V hA | u ≠ 0 ∧ IsWeakSol V f u}.Infinite ∧
                ∃ u : ℕ → WeightedD12 N V hA, (∀ n, u n ≠ 0) ∧
                  (∀ n, IsWeakSol V f (u n)) ∧
                  (∀ n, IsDistributionalSol hN V f (u n).toD12) ∧
                  (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  obtain ⟨x₀, r₀, V_inf, α, volBd, hr₀, hV_inf, hα, hvol, hsmall, hrad, htrans⟩ :=
    satisfiesV1With_of_eqOn_ball hN hV₀ hneg hloc
  obtain ⟨Λ_star, μ_star, hΛ_pos, hμ_pos, hmain⟩ :=
    exists_infinitely_many_solutions_exp_general_S0_of_satisfiesV1With hN x₀ hr₀ hV_inf hα hvol
      hsmall (fun j ↦ hrad.trans (hR_gt j)) hf1h hf2 hf3 hf4
  refine ⟨Λ_star, μ_star, hΛ_pos, hμ_pos,
    fun {V} hVc hEq hnn_ext {Λ μ} hV4_seq {φ l_seq} hl_tend hsub ↦ ?_⟩
  have hVW := htrans hVc hEq hnn_ext
  exact ⟨hVW.isAdmissiblePot hN, hmain hVW hV4_seq hl_tend hsub⟩

end Papers.arxiv_2212_13300

end
