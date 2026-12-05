module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina,
   "Stabilizing multiple equilibria and cycles with noisy prediction-based control",
   arXiv:2208.08980 (v1), https://arxiv.org/abs/2208.08980, DOI:
   https://doi.org/10.3934/dcdsb.2021281. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08980.RickerCubedEquilibria

/-!
# Analytical Analysis of the Third Iterate of the Ricker Map ($r = 3.5$)

This module formalizes Example `\label{ex:Ricker3}` (`r = 7 / 2`) from Section 4 of Elena
Braverman and Alexandra Rodkina, *Stabilizing multiple equilibria and cycles with noisy
prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean
axioms:

1. **Equilibrium grid and `IsArbEquilibriaMap`**: Packages the eight ordered equilibria
   $0 = K_0 < K_1 < K_2 < K_3 < K_4 < K_5 = 1 < K_6 < K_7 < K_8 = \infty$ of $(f_{7/2})^3$ into
   `ricker35K` and verifies `IsArbEquilibriaMap (rickerMap (7 / 2))^[3] 8 ricker35K ⊤`.
2. **One-sided Lipschitz bounds**: Proves right-hand one-sided Lipschitz constant $125 / 8 =
   15.625$ at all four odd equilibria $K_1, K_3, 1, K_7$ and sharp left-hand one-sided Lipschitz
   constant $455 / 100 = 4.55$ at $K_7$.
3. **Sharp circulation-block structure and deterministic stabilization**: Establishes
   `IsCirculationBlock` with $m = 2, r = 2$, exact combined constant $\bar{L} = 125 / 8$, exact
   thresholds $\beta_0 = \beta_1 = 125 / 133 < 94 / 100$, and global convergence for variable
   controls in $[\alpha_*, \alpha^*] \subset [94 / 100, 1)$.
4. **Uniform upper-bound $\tilde{\mathcal{V}}$ setup**: Verifies the all-$I^+$ admissibility
   classification (`numCircBlocks = 0`, $\bar{L} = 125 / 8$) matching the paper's uniform
   upper-bound remark, together with monotone convergence on each right basin $(K_{2i+1},
   K_{2i+2})$.
5. **Analytical lower bound $L_1^- > 300$ and source discrepancy disproofs**: Proves $L_1^- >
300$ at
   $c_1 \in (0, K_1)$, and refutes two printed statements in `\label{ex:Ricker3}`: the exact
   derivative satisfies $|(f_{7/2}^3)'(1)| = 125 / 8 > 1562 / 100$ (so $1562 / 100$ is not a valid
   right Lipschitz bound at $K_5 = 1$), and $L_7^+ > 465 / 100 > 455 / 100 \ge L_7^-$ forces
   $3 \in I^-$ (not $I^+$) for any sharp one-sided Lipschitz assignment.

## Main declarations

* `Papers.«arxiv-2208.08980».ricker35K`,
  `Papers.«arxiv-2208.08980».isArbEquilibriaMap_ricker35Cube`.
* `Papers.«arxiv-2208.08980».ricker35Cube_rightLip_K1`,
  `Papers.«arxiv-2208.08980».ricker35Cube_rightLip_K3`,
  `Papers.«arxiv-2208.08980».ricker35Cube_rightLip_one`,
  `Papers.«arxiv-2208.08980».ricker35Cube_rightLip_K7`,
  `Papers.«arxiv-2208.08980».ricker35Cube_leftLip_K7`.
* `Papers.«arxiv-2208.08980».ricker35Lminus`, `Papers.«arxiv-2208.08980».ricker35Lplus`,
  `Papers.«arxiv-2208.08980».isAdmissibleArbEquilibria_ricker35Cube`,
  `Papers.«arxiv-2208.08980».isCirculationBlock_ricker35Cube`,
  `Papers.«arxiv-2208.08980».ricker35Cube_barL_eq`,
  `Papers.«arxiv-2208.08980».ricker35Cube_blockBetaZero_eq`,
  `Papers.«arxiv-2208.08980».ricker35Cube_blockBetaOne_eq`,
  `Papers.«arxiv-2208.08980».ricker35Cube_tendsto_of_ge_94_100`.
* `Papers.«arxiv-2208.08980».isAdmissibleArbEquilibria_ricker35Cube_uniform`,
  `Papers.«arxiv-2208.08980».ricker35Cube_tendsto_odd_of_mem_rightBasin`.
* `Papers.«arxiv-2208.08980».ricker35Cube_leftLip_K1_gt_300`,
  `Papers.«arxiv-2208.08980».ricker35Cube_deriv_one`,
  `Papers.«arxiv-2208.08980».ricker35Cube_not_rightLip_one_le_1562_100`,
  `Papers.«arxiv-2208.08980».ricker35Cube_rightLip_K7_gt_465_100`,
  `Papers.«arxiv-2208.08980».ricker35Cube_errata_false_claims`.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\label{ex:Ricker3}` (lines 742--757): all public declarations in this module.

## Formalization notes

* In `\label{ex:Ricker3}` (lines 744--750) of `arXiv:2208.08980v1`:
  1. The printed bound $|g'(K_{2i+1})| \le 15.62$ and $L_{2i+1}^+ \le 15.62$ truncates the exact
     derivative $g'(1) = (-5 / 2)^3 = -125 / 8 = -15.625$, whose magnitude exceeds $1562 / 100$
     (`ricker35Cube_deriv_one`, `ricker35Cube_not_rightLip_one_le_1562_100`).
  2. Under sharp one-sided Lipschitz constants, $L_7^- \le 455 / 100 < 465 / 100 < L_7^+$
     (`ricker35Cube_leftLip_K7`, `ricker35Cube_rightLip_K7_gt_465_100`), forcing $3 \in I^-$ and a
     single circulation block ($m = 2, r = 2$) rather than membership of all segments in
     $\tilde{\mathcal{V}}$ (`ricker35Cube_errata_false_claims`). Using the uniform upper bound
     $L^- \equiv \infty, L^+ \equiv 125 / 8$ recovers the $\tilde{\mathcal{V}}$ classification
     with the same threshold $125 / 133 < 94 / 100$
     (`isAdmissibleArbEquilibria_ricker35Cube_uniform`).
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Equilibrium Grid and `IsArbEquilibriaMap` -/

/-- Ordered equilibrium grid $0 = K_0 < K_1 < K_2 < K_3 < K_4 < 1 < K_6 < K_7$ for
`(rickerMap (7 / 2))^[3]` (with default `0` for indices $\ge 8$). -/
noncomputable def ricker35K : ℕ → ℝ
  | 0 => 0
  | 1 => ricker35K1
  | 2 => ricker35K2
  | 3 => ricker35K3
  | 4 => ricker35K4
  | 5 => 1
  | 6 => ricker35K6
  | 7 => ricker35K7
  | _ => 0

/-- Unapplied definitional unfolding of `ricker35K`. -/
lemma ricker35K_def :
    ricker35K = fun n ↦
      match n with
      | 0 => 0
      | 1 => ricker35K1
      | 2 => ricker35K2
      | 3 => ricker35K3
      | 4 => ricker35K4
      | 5 => 1
      | 6 => ricker35K6
      | 7 => ricker35K7
      | _ => 0 := by rfl

@[simp, grind =]
lemma ricker35K_zero : ricker35K 0 = 0 := by rfl

@[simp, grind =]
lemma ricker35K_one : ricker35K 1 = ricker35K1 := by rfl

@[simp, grind =]
lemma ricker35K_two : ricker35K 2 = ricker35K2 := by rfl

@[simp, grind =]
lemma ricker35K_three : ricker35K 3 = ricker35K3 := by rfl

@[simp, grind =]
lemma ricker35K_four : ricker35K 4 = ricker35K4 := by rfl

@[simp, grind =]
lemma ricker35K_five : ricker35K 5 = 1 := by rfl

@[simp, grind =]
lemma ricker35K_six : ricker35K 6 = ricker35K6 := by rfl

@[simp, grind =]
lemma ricker35K_seven : ricker35K 7 = ricker35K7 := by rfl

private lemma ricker35Cube_zero : (rickerMap (7 / 2))^[3] 0 = 0 := by
  simp [Function.iterate_succ_apply']

private lemma ricker35Cube_one : (rickerMap (7 / 2))^[3] 1 = 1 := by
  simp [Function.iterate_succ_apply']

/-- `(rickerMap (7 / 2))^[3]` satisfies `IsArbEquilibriaMap` on the 8-segment grid `ricker35K`
with upper endpoint `K_8 = ⊤`. -/
theorem isArbEquilibriaMap_ricker35Cube :
    IsArbEquilibriaMap (rickerMap (7 / 2))^[3] 8 ricker35K ⊤ := by
  have hK := ricker35K_order
  rw [isArbEquilibriaMap_iff]
  refine ⟨by omega, continuous_ricker35Cube, ⟨?_, WithTop.coe_lt_top _⟩,
    ⟨?_, fun k hk ↦ absurd hk (WithTop.top_ne_coe)⟩, ?_, ?_⟩
  · intro j hj
    match j with
    | 0 => simpa using hK.1
    | 1 => simpa using hK.2.1
    | 2 => simpa using hK.2.2.1
    | 3 => simpa using hK.2.2.2.1
    | 4 => simpa using hK.2.2.2.2.1
    | 5 => simpa using hK.2.2.2.2.2.1
    | 6 => simpa using hK.2.2.2.2.2.2
    | _ + 7 => omega
  · intro j hj
    match j with
    | 0 => exact ricker35Cube_zero
    | 1 => exact ricker35K1_spec.2.eq
    | 2 => exact ricker35K2_spec.2.eq
    | 3 => exact ricker35K3_spec.2.eq
    | 4 => exact ricker35K4_spec.2.eq
    | 5 => exact ricker35Cube_one
    | 6 => exact ricker35K6_spec.2.eq
    | 7 => exact ricker35K7_spec.2.eq
    | _ + 8 => omega
  · intro p hp
    match p with
    | 0 =>
      refine ⟨fun _ x hx ↦ ?_, fun ho ↦ absurd ho (by decide)⟩
      rw [segIoo_of_add_one_lt (by omega), ricker35K_zero, ricker35K_one] at hx
      linarith [ricker35Cube_gt_on_Ioo_0_K1 hx]
    | 1 =>
      refine ⟨fun he ↦ absurd he (by decide), fun _ x hx ↦ ?_⟩
      rw [segIoo_of_add_one_lt (by omega), ricker35K_one, ricker35K_two] at hx
      linarith [ricker35Cube_lt_on_Ioo_K1_K2 hx]
    | 2 =>
      refine ⟨fun _ x hx ↦ ?_, fun ho ↦ absurd ho (by decide)⟩
      rw [segIoo_of_add_one_lt (by omega), ricker35K_two, ricker35K_three] at hx
      linarith [ricker35Cube_gt_on_Ioo_K2_K3 hx]
    | 3 =>
      refine ⟨fun he ↦ absurd he (by decide), fun _ x hx ↦ ?_⟩
      rw [segIoo_of_add_one_lt (by omega), ricker35K_three, ricker35K_four] at hx
      linarith [ricker35Cube_lt_on_Ioo_K3_K4 hx]
    | 4 =>
      refine ⟨fun _ x hx ↦ ?_, fun ho ↦ absurd ho (by decide)⟩
      rw [segIoo_of_add_one_lt (by omega), ricker35K_four, ricker35K_five] at hx
      linarith [ricker35Cube_gt_on_Ioo_K4_one hx]
    | 5 =>
      refine ⟨fun he ↦ absurd he (by decide), fun _ x hx ↦ ?_⟩
      rw [segIoo_of_add_one_lt (by omega), ricker35K_five, ricker35K_six] at hx
      linarith [ricker35Cube_lt_on_Ioo_one_K6 hx]
    | 6 =>
      refine ⟨fun _ x hx ↦ ?_, fun ho ↦ absurd ho (by decide)⟩
      rw [segIoo_of_add_one_lt (by omega), ricker35K_six, ricker35K_seven] at hx
      linarith [ricker35Cube_gt_on_Ioo_K6_K7 hx]
    | 7 =>
      refine ⟨fun he ↦ absurd he (by decide), fun _ x hx ↦ ?_⟩
      rw [segIoo_of_le_add_one (by omega), ricker35K_seven, upperIoo_top] at hx
      linarith [ricker35Cube_lt_on_Ioi_K7 hx]
    | _ + 8 => omega
  · intro _
    refine ⟨⟨4, rfl⟩, 0, fun x hx ↦ ?_⟩
    rw [ricker35K_seven] at hx
    exact ⟨ricker35Cube_nonneg (by linarith [ricker35K7_bounds.1]),
      (ricker35Cube_lt_on_Ioi_K7 hx).le⟩

/-! ### 2. One-Sided Lipschitz Bounds at the Odd Equilibria -/

private lemma ricker35Cube_deriv_ge_Icc_K1_c2 {t : ℝ} (ht : t ∈ Set.Icc ricker35K1 ricker35C2) :
    -(125 / 8) ≤ ricker35Deriv ((rickerMap (7 / 2))^[2] t) *
      ricker35Deriv (rickerMap (7 / 2) t) * ricker35Deriv t := by
  have hc2 := ricker35C2_spec
  have hK1 := ricker35K1_spec
  have hK1b := ricker35K1_bounds
  have hK3b := ricker35K3_bounds
  have hK7b := ricker35K7_bounds
  have ht_pos : 0 < t := lt_of_lt_of_le (by linarith [hK1b.1]) ht.1
  have ht_le_27 : t ≤ 2 / 7 := by linarith [ht.2, hc2.1.2]
  have hgt_le : (rickerMap (7 / 2))^[3] t ≤ ricker35K1 := by
    have h := strictAntiOn_ricker35Cube_Icc_c1_c2.antitoneOn
      ⟨hK1.1.1.le, hK1.1.2.le⟩ ⟨le_trans hK1.1.1.le ht.1, ht.2⟩ ht.1
    rwa [hK1.2.eq] at h
  have hdiv_le : (rickerMap (7 / 2))^[3] t / t ≤ 1 :=
    (div_le_one ht_pos).mpr (le_trans hgt_le ht.1)
  have hdiv_nn : 0 ≤ (rickerMap (7 / 2))^[3] t / t :=
    div_nonneg (ricker35Cube_nonneg ht_pos.le) ht_pos.le
  have hft_ge : ricker35K3 ≤ rickerMap (7 / 2) t := by
    have h := strictMonoOn_ricker35.monotoneOn
      (Set.mem_Iic.mpr (le_trans ht.1 ht_le_27)) (Set.mem_Iic.mpr ht_le_27) ht.1
    rwa [ricker35_K1_eq_K3] at h
  have hft_le : rickerMap (7 / 2) t ≤ 2 / 7 := by
    have h := strictMonoOn_ricker35.monotoneOn
      (Set.mem_Iic.mpr ht_le_27) (Set.mem_Iic.mpr (by linarith [hc2.1.2])) ht.2
    rwa [hc2.2] at h
  have hf2_ge : ricker35K7 ≤ (rickerMap (7 / 2))^[2] t := by
    change ricker35K7 ≤ rickerMap (7 / 2) (rickerMap (7 / 2) t)
    have h := strictMonoOn_ricker35.monotoneOn
      (Set.mem_Iic.mpr (le_trans hft_ge hft_le)) (Set.mem_Iic.mpr hft_le) hft_ge
    rwa [ricker35_K3_eq_K7] at h
  have hf2_le : (rickerMap (7 / 2))^[2] t ≤ 3481 / 1000 :=
    ricker35_le_max (rickerMap (7 / 2) t)
  have ha0 : 0 ≤ 7 / 2 * (rickerMap (7 / 2))^[2] t - 1 := by linarith [hf2_ge, hK7b.1]
  have ha1 : 7 / 2 * (rickerMap (7 / 2))^[2] t - 1 ≤ 112 / 10 := by linarith [hf2_le]
  have hb0 : 0 ≤ 1 - 7 / 2 * rickerMap (7 / 2) t := by linarith [hft_le]
  have hb1 : 1 - 7 / 2 * rickerMap (7 / 2) t ≤ 51 / 100 := by linarith [hft_ge, hK3b.1]
  have hc0 : 0 ≤ 1 - 7 / 2 * t := by linarith [ht_le_27]
  have hc1 : 1 - 7 / 2 * t ≤ 1 := by linarith [ht_pos]
  have hprod : (7 / 2 * (rickerMap (7 / 2))^[2] t - 1) * (1 - 7 / 2 * rickerMap (7 / 2) t) *
      (1 - 7 / 2 * t) * ((rickerMap (7 / 2))^[3] t / t) ≤ (112 / 10) * (51 / 100) * 1 * 1 := by
    exact mul_le_mul (mul_le_mul (mul_le_mul ha1 hb1 hb0 (by norm_num)) hc1 hc0 (by norm_num))
      hdiv_le hdiv_nn (by norm_num)
  rw [ricker35Cube_deriv_eq_mul_div ht_pos]
  linarith

/-- Right-hand one-sided Lipschitz bound with constant `125 / 8` at `K₁` on `(K₁, K₂)`. -/
theorem ricker35Cube_rightLip_K1 :
    ∀ x ∈ Set.Ioo ricker35K1 ricker35K2,
      ricker35K1 - (rickerMap (7 / 2))^[3] x ≤ (125 / 8) * (x - ricker35K1) := by
  intro x hx
  have hK1 := ricker35K1_spec
  have hK2 := ricker35K2_spec
  rcases le_or_gt x ricker35C2 with hle | hgt
  · have hmvt := ricker35Cube_sub_le_mul_of_deriv_ge (a := ricker35K1) (b := ricker35C2)
      (L := 125 / 8) (fun t ht ↦ ricker35Cube_deriv_ge_Icc_K1_c2 ht)
      ⟨le_rfl, hK1.1.2.le⟩ ⟨hx.1.le, hle⟩ hx.1
    rwa [hK1.2.eq] at hmvt
  · have hmvt := ricker35Cube_sub_le_mul_of_deriv_ge (a := ricker35K1) (b := ricker35C2)
      (L := 125 / 8) (fun t ht ↦ ricker35Cube_deriv_ge_Icc_K1_c2 ht)
      ⟨le_rfl, hK1.1.2.le⟩ ⟨hK1.1.2.le, le_rfl⟩ hK1.1.2
    rw [hK1.2.eq] at hmvt
    have hmono := strictMonoOn_ricker35Cube_Icc_c2_c3.monotoneOn
      ⟨le_rfl, ricker35C_order.2.2.1.le⟩ ⟨hgt.le, le_trans hx.2.le hK2.1.2.le⟩ hgt.le
    linarith

private lemma ricker35Cube_deriv_ge_Icc_K3_c4 {t : ℝ} (ht : t ∈ Set.Icc ricker35K3 (2 / 7)) :
    -(125 / 8) ≤ ricker35Deriv ((rickerMap (7 / 2))^[2] t) *
      ricker35Deriv (rickerMap (7 / 2) t) * ricker35Deriv t := by
  have hK1b := ricker35K1_bounds
  have hK3 := ricker35K3_spec
  have hK3b := ricker35K3_bounds
  have hK7b := ricker35K7_bounds
  have ht_pos : 0 < t := by linarith [ht.1, hK3b.1]
  have hgt_le : (rickerMap (7 / 2))^[3] t ≤ ricker35K3 := by
    have h := strictAntiOn_ricker35Cube_Icc_c3_c4.antitoneOn
      ⟨hK3.1.1.le, hK3.1.2.le⟩ ⟨le_trans hK3.1.1.le ht.1, ht.2⟩ ht.1
    rwa [hK3.2.eq] at h
  have hdiv_le : (rickerMap (7 / 2))^[3] t / t ≤ 1 :=
    (div_le_one ht_pos).mpr (le_trans hgt_le ht.1)
  have hdiv_nn : 0 ≤ (rickerMap (7 / 2))^[3] t / t :=
    div_nonneg (ricker35Cube_nonneg ht_pos.le) ht_pos.le
  have hft_ge : ricker35K7 ≤ rickerMap (7 / 2) t := by
    have h := strictMonoOn_ricker35.monotoneOn
      (Set.mem_Iic.mpr (le_trans ht.1 ht.2)) (Set.mem_Iic.mpr ht.2) ht.1
    rwa [ricker35_K3_eq_K7] at h
  have hft_le : rickerMap (7 / 2) t ≤ 3481 / 1000 := ricker35_le_max t
  have hf2_pos : 0 < (rickerMap (7 / 2))^[2] t := by
    simpa [Function.iterate_succ_apply'] using
      rickerMap_pos (7 / 2) (rickerMap_pos (7 / 2) ht_pos)
  have hf2_le : (rickerMap (7 / 2))^[2] t ≤ ricker35K1 := by
    change rickerMap (7 / 2) (rickerMap (7 / 2) t) ≤ ricker35K1
    have h := strictAntiOn_ricker35.antitoneOn
      (Set.mem_Ici.mpr (by linarith [hK7b.1]))
      (Set.mem_Ici.mpr (by linarith [hft_ge, hK7b.1])) hft_ge
    rwa [ricker35_K7_eq_K1] at h
  have ha0 : 0 ≤ 1 - 7 / 2 * (rickerMap (7 / 2))^[2] t := by linarith [hf2_le, hK1b.2]
  have ha1 : 1 - 7 / 2 * (rickerMap (7 / 2))^[2] t ≤ 1 := by linarith [hf2_pos]
  have hb0 : 0 ≤ 7 / 2 * rickerMap (7 / 2) t - 1 := by linarith [hft_ge, hK7b.1]
  have hb1 : 7 / 2 * rickerMap (7 / 2) t - 1 ≤ 112 / 10 := by linarith [hft_le]
  have hc0 : 0 ≤ 1 - 7 / 2 * t := by linarith [ht.2]
  have hc1 : 1 - 7 / 2 * t ≤ 51 / 100 := by linarith [ht.1, hK3b.1]
  have hprod : (1 - 7 / 2 * (rickerMap (7 / 2))^[2] t) * (7 / 2 * rickerMap (7 / 2) t - 1) *
      (1 - 7 / 2 * t) * ((rickerMap (7 / 2))^[3] t / t) ≤ 1 * (112 / 10) * (51 / 100) * 1 := by
    exact mul_le_mul (mul_le_mul (mul_le_mul ha1 hb1 hb0 (by norm_num)) hc1 hc0 (by norm_num))
      hdiv_le hdiv_nn (by norm_num)
  rw [ricker35Cube_deriv_eq_mul_div ht_pos]
  linarith

/-- Right-hand one-sided Lipschitz bound with constant `125 / 8` at `K₃` on `(K₃, K₄)`. -/
theorem ricker35Cube_rightLip_K3 :
    ∀ x ∈ Set.Ioo ricker35K3 ricker35K4,
      ricker35K3 - (rickerMap (7 / 2))^[3] x ≤ (125 / 8) * (x - ricker35K3) := by
  intro x hx
  have hK3 := ricker35K3_spec
  have hK4 := ricker35K4_spec
  rcases le_or_gt x (2 / 7) with hle | hgt
  · have hmvt := ricker35Cube_sub_le_mul_of_deriv_ge (a := ricker35K3) (b := 2 / 7)
      (L := 125 / 8) (fun t ht ↦ ricker35Cube_deriv_ge_Icc_K3_c4 ht)
      ⟨le_rfl, hK3.1.2.le⟩ ⟨hx.1.le, hle⟩ hx.1
    rwa [hK3.2.eq] at hmvt
  · have hmvt := ricker35Cube_sub_le_mul_of_deriv_ge (a := ricker35K3) (b := 2 / 7)
      (L := 125 / 8) (fun t ht ↦ ricker35Cube_deriv_ge_Icc_K3_c4 ht)
      ⟨le_rfl, hK3.1.2.le⟩ ⟨hK3.1.2.le, le_rfl⟩ hK3.1.2
    rw [hK3.2.eq] at hmvt
    have hmono := strictMonoOn_ricker35Cube_Icc_c4_c5.monotoneOn
      ⟨le_rfl, ricker35C_order.2.2.2.2.1.le⟩ ⟨hgt.le, le_trans hx.2.le hK4.1.2.le⟩ hgt.le
    linarith

/-- Right-hand one-sided Lipschitz bound with constant `125 / 8` at `1` on `(1, K₆)`. -/
theorem ricker35Cube_rightLip_one :
    ∀ x ∈ Set.Ioo (1 : ℝ) ricker35K6,
      1 - (rickerMap (7 / 2))^[3] x ≤ (125 / 8) * (x - 1) := by
  intro x hx
  rcases le_or_gt x (107 / 100) with hle | hgt
  · have hmvt := ricker35Cube_sub_le_mul_of_deriv_ge (a := 1) (b := 107 / 100)
      (L := 125 / 8) (fun t ht ↦ by linarith [ricker35Cube_deriv_ge_on_one_107 ht])
      ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hle⟩ hx.1
    rwa [ricker35Cube_one] at hmvt
  · have hnn := ricker35Cube_nonneg (by linarith [hx.1] : 0 ≤ x)
    linarith

private lemma ricker35Cube_deriv_ge_Icc_K7_31_10 {t : ℝ} (ht : t ∈ Set.Icc ricker35K7 (31 / 10)) :
    -(125 / 8) ≤ ricker35Deriv ((rickerMap (7 / 2))^[2] t) *
      ricker35Deriv (rickerMap (7 / 2) t) * ricker35Deriv t := by
  have hK1b := ricker35K1_bounds
  have hK3b := ricker35K3_bounds
  have hK7 := ricker35K7_spec
  have hK7b := ricker35K7_bounds
  have ht_pos : 0 < t := by linarith [ht.1, hK7b.1]
  have hgt_le : (rickerMap (7 / 2))^[3] t ≤ ricker35K7 := by
    have h := strictAntiOn_ricker35Cube_Ici_c7.antitoneOn
      (Set.mem_Ici.mpr hK7.1.1.le) (Set.mem_Ici.mpr (le_trans hK7.1.1.le ht.1)) ht.1
    rwa [hK7.2.eq] at h
  have hdiv_le : (rickerMap (7 / 2))^[3] t / t ≤ 1 :=
    (div_le_one ht_pos).mpr (le_trans hgt_le ht.1)
  have hdiv_nn : 0 ≤ (rickerMap (7 / 2))^[3] t / t :=
    div_nonneg (ricker35Cube_nonneg ht_pos.le) ht_pos.le
  have hft_pos : 0 < rickerMap (7 / 2) t := rickerMap_pos (7 / 2) ht_pos
  have hft_le : rickerMap (7 / 2) t ≤ ricker35K1 := by
    have h := strictAntiOn_ricker35.antitoneOn
      (Set.mem_Ici.mpr (by linarith [hK7b.1]))
      (Set.mem_Ici.mpr (by linarith [ht.1, hK7b.1])) ht.1
    rwa [ricker35_K7_eq_K1] at h
  have hf2_pos : 0 < (rickerMap (7 / 2))^[2] t := by
    simpa [Function.iterate_succ_apply'] using rickerMap_pos (7 / 2) hft_pos
  have hf2_le : (rickerMap (7 / 2))^[2] t ≤ ricker35K3 := by
    change rickerMap (7 / 2) (rickerMap (7 / 2) t) ≤ ricker35K3
    have h := strictMonoOn_ricker35.monotoneOn
      (Set.mem_Iic.mpr (by linarith [hft_le, hK1b.2]))
      (Set.mem_Iic.mpr (by linarith [hK1b.2])) hft_le
    rwa [ricker35_K1_eq_K3] at h
  have ha0 : 0 ≤ 1 - 7 / 2 * (rickerMap (7 / 2))^[2] t := by linarith [hf2_le, hK3b.2]
  have ha1 : 1 - 7 / 2 * (rickerMap (7 / 2))^[2] t ≤ 1 := by linarith [hf2_pos]
  have hb0 : 0 ≤ 1 - 7 / 2 * rickerMap (7 / 2) t := by linarith [hft_le, hK1b.2]
  have hb1 : 1 - 7 / 2 * rickerMap (7 / 2) t ≤ 1 := by linarith [hft_pos]
  have hc0 : 0 ≤ 7 / 2 * t - 1 := by linarith [ht.1, hK7b.1]
  have hc1 : 7 / 2 * t - 1 ≤ 985 / 100 := by linarith [ht.2]
  have hprod : (1 - 7 / 2 * (rickerMap (7 / 2))^[2] t) * (1 - 7 / 2 * rickerMap (7 / 2) t) *
      (7 / 2 * t - 1) * ((rickerMap (7 / 2))^[3] t / t) ≤ 1 * 1 * (985 / 100) * 1 := by
    exact mul_le_mul (mul_le_mul (mul_le_mul ha1 hb1 hb0 (by norm_num)) hc1 hc0 (by norm_num))
      hdiv_le hdiv_nn (by norm_num)
  rw [ricker35Cube_deriv_eq_mul_div ht_pos]
  linarith

/-- Right-hand one-sided Lipschitz bound with constant `125 / 8` at `K₇` on `(K₇, ∞)`. -/
theorem ricker35Cube_rightLip_K7 :
    ∀ x ∈ Set.Ioi ricker35K7,
      ricker35K7 - (rickerMap (7 / 2))^[3] x ≤ (125 / 8) * (x - ricker35K7) := by
  intro x hx
  have hK7 := ricker35K7_spec
  have hK7b := ricker35K7_bounds
  rcases le_or_gt x (31 / 10) with hle | hgt
  · have hmvt := ricker35Cube_sub_le_mul_of_deriv_ge (a := ricker35K7) (b := 31 / 10)
      (L := 125 / 8) (fun t ht ↦ ricker35Cube_deriv_ge_Icc_K7_31_10 ht)
      ⟨le_rfl, by linarith [hK7b.2]⟩ ⟨hx.le, hle⟩ hx
    rwa [hK7.2.eq] at hmvt
  · have hnn := ricker35Cube_nonneg (by linarith [hK7b.1, hx] : 0 ≤ x)
    linarith [hK7b.2]

private lemma ricker35Cube_deriv_ge_Icc_c7_K7 {t : ℝ} (ht : t ∈ Set.Icc ricker35C7 ricker35K7) :
    -(455 / 100) ≤ ricker35Deriv ((rickerMap (7 / 2))^[2] t) *
      ricker35Deriv (rickerMap (7 / 2) t) * ricker35Deriv t := by
  have hc := ricker35C_order
  have hc2 := ricker35C2_spec
  have hK1b := ricker35K1_bounds
  have hK3b := ricker35K3_bounds
  have hK7b := ricker35K7_bounds
  have hc7_gt_1 : 1 < ricker35C7 := lt_trans hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1
  have ht_pos : 0 < t := by linarith [ht.1, hc7_gt_1]
  have hK7_pos : 0 < ricker35K7 := by linarith [hK7b.1]
  have hft_ge : ricker35K1 ≤ rickerMap (7 / 2) t := by
    have h := strictAntiOn_ricker35.antitoneOn
      (Set.mem_Ici.mpr (by linarith [ht.1, hc7_gt_1]))
      (Set.mem_Ici.mpr (by linarith [hK7b.1])) ht.2
    rwa [ricker35_K7_eq_K1] at h
  have hft_le : rickerMap (7 / 2) t ≤ ricker35C2 := by
    have h := strictAntiOn_ricker35.antitoneOn
      (Set.mem_Ici.mpr (by linarith [hc7_gt_1]))
      (Set.mem_Ici.mpr (by linarith [ht.1, hc7_gt_1])) ht.1
    rwa [ricker35C7_spec.2] at h
  have hf2_ge : ricker35K3 ≤ (rickerMap (7 / 2))^[2] t := by
    change ricker35K3 ≤ rickerMap (7 / 2) (rickerMap (7 / 2) t)
    have h := strictMonoOn_ricker35.monotoneOn
      (Set.mem_Iic.mpr (by linarith [hK1b.2]))
      (Set.mem_Iic.mpr (by linarith [hft_le, hc2.1.2])) hft_ge
    rwa [ricker35_K1_eq_K3] at h
  have hf2_le : (rickerMap (7 / 2))^[2] t ≤ 2 / 7 := by
    change rickerMap (7 / 2) (rickerMap (7 / 2) t) ≤ 2 / 7
    have h := strictMonoOn_ricker35.monotoneOn
      (Set.mem_Iic.mpr (by linarith [hft_le, hc2.1.2]))
      (Set.mem_Iic.mpr (by linarith [hc2.1.2])) hft_le
    rwa [hc2.2] at h
  have hfactor1 : (1 - 7 / 2 * (rickerMap (7 / 2))^[2] t) * (rickerMap (7 / 2))^[3] t ≤
      (1 - 7 / 2 * ricker35K3) * ricker35K7 := by
    have h := strictAntiOn_ricker35_one_sub_mul.antitoneOn
      ⟨by linarith [hK3b.1], by linarith [hK3b.2]⟩
      ⟨by linarith [hf2_ge, hK3b.1], hf2_le⟩ hf2_ge
    rw [ricker35_K3_eq_K7] at h
    simpa [Function.iterate_succ_apply'] using h
  have hfactor1_nn : 0 ≤ (1 - 7 / 2 * (rickerMap (7 / 2))^[2] t) * (rickerMap (7 / 2))^[3] t :=
    mul_nonneg (by linarith [hf2_le]) (ricker35Cube_nonneg ht_pos.le)
  have hfactor2_le : 1 - 7 / 2 * rickerMap (7 / 2) t ≤ 1 - 7 / 2 * ricker35K1 := by
    linarith [hft_ge]
  have hfactor2_nn : 0 ≤ 1 - 7 / 2 * rickerMap (7 / 2) t := by linarith [hft_le, hc2.1.2]
  have hfactor3_le : (7 / 2 * t - 1) / t ≤ (7 / 2 * ricker35K7 - 1) / ricker35K7 := by
    have h1 : (7 / 2 * t - 1) / t = 7 / 2 - 1 / t := by field_simp [ht_pos.ne']
    have h2 : (7 / 2 * ricker35K7 - 1) / ricker35K7 = 7 / 2 - 1 / ricker35K7 := by
      field_simp [hK7_pos.ne']
    rw [h1, h2]
    have hinv : 1 / ricker35K7 ≤ 1 / t := one_div_le_one_div_of_le ht_pos ht.2
    linarith
  have hfactor3_nn : 0 ≤ (7 / 2 * t - 1) / t :=
    div_nonneg (by linarith [ht.1, hc7_gt_1]) ht_pos.le
  have h12 : ((1 - 7 / 2 * (rickerMap (7 / 2))^[2] t) * (rickerMap (7 / 2))^[3] t) *
      (1 - 7 / 2 * rickerMap (7 / 2) t) ≤
      ((1 - 7 / 2 * ricker35K3) * ricker35K7) * (1 - 7 / 2 * ricker35K1) :=
    mul_le_mul hfactor1 hfactor2_le hfactor2_nn
      (mul_nonneg (by linarith [hK3b.2]) hK7_pos.le)
  have h123 : (((1 - 7 / 2 * (rickerMap (7 / 2))^[2] t) * (rickerMap (7 / 2))^[3] t) *
      (1 - 7 / 2 * rickerMap (7 / 2) t)) * ((7 / 2 * t - 1) / t) ≤
      (((1 - 7 / 2 * ricker35K3) * ricker35K7) * (1 - 7 / 2 * ricker35K1)) *
        ((7 / 2 * ricker35K7 - 1) / ricker35K7) :=
    mul_le_mul h12 hfactor3_le hfactor3_nn
      (mul_nonneg (mul_nonneg (by linarith [hK3b.2]) hK7_pos.le) (by linarith [hK1b.2]))
  have hcancel : (((1 - 7 / 2 * ricker35K3) * ricker35K7) * (1 - 7 / 2 * ricker35K1)) *
      ((7 / 2 * ricker35K7 - 1) / ricker35K7) =
      (1 - 7 / 2 * ricker35K3) * (1 - 7 / 2 * ricker35K1) * (7 / 2 * ricker35K7 - 1) := by
    field_simp [hK7_pos.ne']
  have hnum : (1 - 7 / 2 * ricker35K3) * (1 - 7 / 2 * ricker35K1) * (7 / 2 * ricker35K7 - 1) ≤
      (5065 / 10000) * (986 / 1000) * (901 / 100) := by
    have hp1 : (1 - 7 / 2 * ricker35K3) * (1 - 7 / 2 * ricker35K1) ≤
        (5065 / 10000) * (986 / 1000) :=
      mul_le_mul (by linarith [hK3b.1]) (by linarith [hK1b.1]) (by linarith [hK1b.2])
        (by norm_num)
    exact mul_le_mul hp1 (by linarith [hK7b.2]) (by linarith [hK7b.1]) (by norm_num)
  have hrearr : -((1 - 7 / 2 * (rickerMap (7 / 2))^[2] t) * (1 - 7 / 2 * rickerMap (7 / 2) t) *
      (1 - 7 / 2 * t) * ((rickerMap (7 / 2))^[3] t / t)) =
      (((1 - 7 / 2 * (rickerMap (7 / 2))^[2] t) * (rickerMap (7 / 2))^[3] t) *
        (1 - 7 / 2 * rickerMap (7 / 2) t)) * ((7 / 2 * t - 1) / t) := by
    field_simp [ht_pos.ne']
    ring
  rw [ricker35Cube_deriv_eq_mul_div ht_pos]
  linarith [hcancel ▸ h123]

/-- Sharp left-hand one-sided Lipschitz bound with constant `455 / 100` at `K₇` on `(K₆, K₇)`. -/
theorem ricker35Cube_leftLip_K7 :
    ∀ x ∈ Set.Ioo ricker35K6 ricker35K7,
      (rickerMap (7 / 2))^[3] x - ricker35K7 ≤ (455 / 100) * (ricker35K7 - x) := by
  intro x hx
  have hK6 := ricker35K6_spec
  have hK7 := ricker35K7_spec
  rcases le_or_gt ricker35C7 x with hge | hlt
  · have hmvt := ricker35Cube_sub_le_mul_of_deriv_ge (a := ricker35C7) (b := ricker35K7)
      (L := 455 / 100) (fun t ht ↦ ricker35Cube_deriv_ge_Icc_c7_K7 ht)
      ⟨hge, hx.2.le⟩ ⟨hK7.1.1.le, le_rfl⟩ hx.2
    rwa [hK7.2.eq] at hmvt
  · have hmvt := ricker35Cube_sub_le_mul_of_deriv_ge (a := ricker35C7) (b := ricker35K7)
      (L := 455 / 100) (fun t ht ↦ ricker35Cube_deriv_ge_Icc_c7_K7 ht)
      ⟨le_rfl, hK7.1.1.le⟩ ⟨hK7.1.1.le, le_rfl⟩ hK7.1.1
    rw [hK7.2.eq] at hmvt
    have hmono := strictMonoOn_ricker35Cube_Icc_c6_c7.monotoneOn
      ⟨le_trans hK6.1.1.le hx.1.le, hlt.le⟩ ⟨ricker35C_order.2.2.2.2.2.2.2.1.le, le_rfl⟩ hlt.le
    linarith

/-! ### 3. Sharp Circulation Block (`m = 2, r = 2`), Exact Thresholds, and Stabilization -/

/-- Sharp left-hand Lipschitz constants for `(rickerMap (7 / 2))^[3]`: `455 / 100` at index `3`
($K_7$) and `⊤` elsewhere. -/
noncomputable def ricker35Lminus (i : ℕ) : WithTop ℝ :=
  if i = 3 then ((455 / 100 : ℝ) : WithTop ℝ) else ⊤

/-- Unapplied definitional unfolding of `ricker35Lminus`. -/
lemma ricker35Lminus_def :
    ricker35Lminus = fun i ↦ if i = 3 then ((455 / 100 : ℝ) : WithTop ℝ) else ⊤ := by rfl

@[simp, grind =]
lemma ricker35Lminus_apply (i : ℕ) :
    ricker35Lminus i = if i = 3 then ((455 / 100 : ℝ) : WithTop ℝ) else ⊤ := by rfl

/-- Uniform right-hand Lipschitz constants `125 / 8` for `(rickerMap (7 / 2))^[3]` at every odd
equilibrium. -/
noncomputable def ricker35Lplus (_ : ℕ) : WithTop ℝ := ((125 / 8 : ℝ) : WithTop ℝ)

/-- Unapplied definitional unfolding of `ricker35Lplus`. -/
lemma ricker35Lplus_def :
    ricker35Lplus = fun _ ↦ ((125 / 8 : ℝ) : WithTop ℝ) := by rfl

@[simp, grind =]
lemma ricker35Lplus_apply (i : ℕ) :
    ricker35Lplus i = ((125 / 8 : ℝ) : WithTop ℝ) := by rfl

private lemma ricker35Cube_rightLip_all :
    ∀ i < 8 / 2, (0 : WithTop ℝ) < ricker35Lplus i ∧
      ∀ L : ℝ, ricker35Lplus i = (L : WithTop ℝ) →
        ∀ x ∈ segIoo ricker35K 8 ⊤ (2 * i + 1),
          ricker35K (2 * i + 1) - (rickerMap (7 / 2))^[3] x ≤
            L * (x - ricker35K (2 * i + 1)) := by
  intro i hi
  refine ⟨by rw [ricker35Lplus_apply]; exact WithTop.coe_lt_coe.mpr (by norm_num),
    fun L hL x hx ↦ ?_⟩
  rw [ricker35Lplus_apply, WithTop.coe_inj] at hL
  subst hL
  match i with
  | 0 =>
    rw [segIoo_of_add_one_lt (by omega)] at hx
    simpa using ricker35Cube_rightLip_K1 x hx
  | 1 =>
    rw [segIoo_of_add_one_lt (by omega)] at hx
    simpa using ricker35Cube_rightLip_K3 x hx
  | 2 =>
    rw [segIoo_of_add_one_lt (by omega)] at hx
    simpa using ricker35Cube_rightLip_one x hx
  | 3 =>
    rw [segIoo_of_le_add_one (by omega), upperIoo_top] at hx
    simpa using ricker35Cube_rightLip_K7 x hx
  | _ + 4 => omega

/-- Admissibility of `(rickerMap (7 / 2))^[3]` under the sharp Lipschitz assignment
`(ricker35Lminus, ricker35Lplus)`. -/
theorem isAdmissibleArbEquilibria_ricker35Cube :
    IsAdmissibleArbEquilibria (rickerMap (7 / 2))^[3] 8 ricker35K ⊤
      ricker35Lminus ricker35Lplus := by
  rw [isAdmissibleArbEquilibria_iff]
  refine ⟨isArbEquilibriaMap_ricker35Cube, ?_, ?_, Or.inl ⟨4, rfl⟩⟩
  · rw [isArbOneSidedLip_iff]
    refine ⟨ricker35Cube_rightLip_all, fun i hi ↦ ?_⟩
    by_cases h3 : i = 3
    · subst h3
      refine ⟨by rw [ricker35Lminus_apply]; exact WithTop.coe_lt_coe.mpr (by norm_num),
        fun L k hL hk x hx ↦ ?_⟩
      rw [ricker35Lminus_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, WithTop.coe_inj] at hL
      rw [equilAt_of_lt (by omega), ricker35K_seven, WithTop.coe_inj] at hk
      subst hL; subst hk
      simpa using ricker35Cube_leftLip_K7 x hx
    · refine ⟨?_, fun L k hL _ _ _ ↦ ?_⟩
      · rw [ricker35Lminus_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h3]
        exact WithTop.coe_lt_top 0
      · rw [ricker35Lminus_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h3] at hL
        exact absurd hL WithTop.top_ne_coe
  · intro i _
    exact lt_of_le_of_lt (min_le_right _ _)
      (by rw [ricker35Lplus_apply]; exact WithTop.coe_lt_top _)

/-- Under `(ricker35Lminus, ricker35Lplus)`, `(rickerMap (7 / 2))^[3]` forms a single circulation
block with $m = 2, r = 2$ ($I^+ = \{0, 1, 2\}, I^- = \{3\}$). -/
theorem isCirculationBlock_ricker35Cube :
    IsCirculationBlock (rickerMap (7 / 2))^[3] 2 2 ricker35K ⊤ ricker35Lminus ricker35Lplus := by
  rw [isCirculationBlock_iff]
  refine ⟨le_rfl, isAdmissibleArbEquilibria_ricker35Cube, ?_, ?_⟩
  · intro i hi
    rw [mem_iPlusSet]
    refine ⟨by omega, ?_⟩
    rw [ricker35Lplus_apply, ricker35Lminus_apply,
      ite_eq_right_iff.mpr fun h ↦ by omega]
    exact le_top
  · intro i hi1 hi2
    have h3 : i = 3 := by omega
    subst h3
    rw [mem_iMinusSet]
    refine ⟨by omega, ?_⟩
    rw [ricker35Lminus_apply, ricker35Lplus_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact WithTop.coe_lt_coe.mpr (by norm_num)

private lemma leftBoundLip_ricker35Cube_eq_one :
    leftBoundLip (rickerMap (7 / 2))^[3] 0 ⊤ = 1 := by
  rw [leftBoundLip_apply]
  have hne :
      ((fun x ↦ (0 - (rickerMap (7 / 2))^[3] x) / (x - 0)) '' upperIoo (0 : ℝ) ⊤).Nonempty :=
    ⟨(0 - (rickerMap (7 / 2))^[3] 1) / (1 - 0), 1, by rw [upperIoo_top]; norm_num, rfl⟩
  have hsup : sSup ((fun x ↦ (0 - (rickerMap (7 / 2))^[3] x) / (x - 0)) '' upperIoo (0 : ℝ) ⊤) ≤
      0 := by
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [upperIoo_top] at hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hpos := ricker35Cube_pos hx_pos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left (le_trans hsup zero_le_one)

/-- Exact combined Lipschitz constant `barL = 125 / 8` for `(rickerMap (7 / 2))^[3]` under the
sharp assignment `(ricker35Lminus, ricker35Lplus)`. -/
theorem ricker35Cube_barL_eq :
    barL (rickerMap (7 / 2))^[3] 8 ricker35K ⊤ ricker35Lminus ricker35Lplus = 125 / 8 := by
  rw [barL_def, ricker35K_zero, leftBoundLip_ricker35Cube_eq_one, rightBoundLip_top]
  refine le_antisymm ?_ ?_
  · rw [Finset.max'_le_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · norm_num
    · rcases Finset.mem_insert.mp hy1 with rfl | hy2
      · norm_num
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy2
        rw [minLip_apply, ricker35Lminus_apply, ricker35Lplus_apply]
        split_ifs with h3
        · have hmin : min ((455 / 100 : ℝ) : WithTop ℝ) ((125 / 8 : ℝ) : WithTop ℝ) =
              ((455 / 100 : ℝ) : WithTop ℝ) :=
            min_eq_left (WithTop.coe_le_coe.mpr (by norm_num))
          rw [hmin]
          norm_num
        · rw [min_eq_right le_top]
          norm_num
  · refine Finset.le_max' _ (125 / 8) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
    refine Finset.mem_image.mpr ⟨0, mem_oddPairIdxSet.mpr (by omega), ?_⟩
    rw [minLip_apply, ricker35Lminus_apply, ricker35Lplus_apply,
      ite_eq_right_iff.mpr fun h ↦ by omega, min_eq_right le_top]
    rfl

/-- Exact invariance threshold `blockBetaZero = 125 / 133` on the sharp circulation block of
`(rickerMap (7 / 2))^[3]`. -/
theorem ricker35Cube_blockBetaZero_eq :
    blockBetaZero (rickerMap (7 / 2))^[3] 2 2 ricker35K ⊤ ricker35Lminus ricker35Lplus =
      125 / 133 := by
  rw [isCirculationBlock_ricker35Cube.blockBetaZero_eq]
  have hlen : 2 * (2 + 2) = 8 := by norm_num
  rw [hlen, ricker35Cube_barL_eq]
  norm_num

/-- Exact circulation-elimination threshold `blockBetaOne = 125 / 133` on the sharp circulation
block of `(rickerMap (7 / 2))^[3]`. -/
theorem ricker35Cube_blockBetaOne_eq :
    blockBetaOne (rickerMap (7 / 2))^[3] 2 2 ricker35K ⊤ ricker35Lminus ricker35Lplus =
      125 / 133 := by
  have hset : blockBetaOneSet (rickerMap (7 / 2))^[3] 2 2 ricker35K ⊤
      ricker35Lminus ricker35Lplus = Set.Ioo (125 / 133 : ℝ) 1 := by
    ext β
    rw [mem_blockBetaOneSet, ricker35Cube_blockBetaZero_eq]
    refine ⟨fun h ↦ h.1, fun hβ ↦ ⟨hβ, Or.inl ?_⟩⟩
    have hK7_le : ricker35K7 ≤ blockCLim (rickerMap (7 / 2))^[3] 2 ricker35K ⊤ β := by
      have h :=
        (blockDCSeq_monotone_and_tendsto isCirculationBlock_ricker35Cube β).2.2.2.2.2.2.2.1
      simpa using h
    have hsup_le : sSup (pbcMap (rickerMap (7 / 2))^[3] β ''
        Set.Icc (ricker35K 0) (ricker35K (2 * 2 + 1))) ≤ 2 := by
      rw [ricker35K_zero, show 2 * 2 + 1 = 5 by norm_num, ricker35K_five]
      refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [pbcMap_apply]
      have hg_le := ricker35Cube_le_max x
      have hg_nn := ricker35Cube_nonneg hx.1
      have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ.2
      have h1β_lt : 1 - β < 8 / 133 := by linarith [hβ.1]
      have hterm1 : (1 - β) * (rickerMap (7 / 2))^[3] x ≤ (8 / 133) * (3481 / 1000) :=
        mul_le_mul h1β_lt.le hg_le hg_nn (by norm_num)
      have hterm2 : β * x ≤ 1 := by nlinarith [hx.1, hx.2, hβ.1, hβ.2]
      linarith
    linarith [ricker35K7_bounds.1]
  rw [blockBetaOne_def, hset]
  exact csInf_Ioo (by norm_num)

private lemma not_isFixedPt_ricker35Cube_of_mem_segIoo {p : ℕ} (hp : p < 8) {x : ℝ}
    (hx : x ∈ segIoo ricker35K 8 ⊤ p) : ¬ Function.IsFixedPt (rickerMap (7 / 2))^[3] x := by
  intro hfix
  match p with
  | 0 =>
    rw [segIoo_of_add_one_lt (by omega), ricker35K_zero, ricker35K_one] at hx
    linarith [ricker35Cube_gt_on_Ioo_0_K1 hx, hfix.eq]
  | 1 =>
    rw [segIoo_of_add_one_lt (by omega), ricker35K_one, ricker35K_two] at hx
    linarith [ricker35Cube_lt_on_Ioo_K1_K2 hx, hfix.eq]
  | 2 =>
    rw [segIoo_of_add_one_lt (by omega), ricker35K_two, ricker35K_three] at hx
    linarith [ricker35Cube_gt_on_Ioo_K2_K3 hx, hfix.eq]
  | 3 =>
    rw [segIoo_of_add_one_lt (by omega), ricker35K_three, ricker35K_four] at hx
    linarith [ricker35Cube_lt_on_Ioo_K3_K4 hx, hfix.eq]
  | 4 =>
    rw [segIoo_of_add_one_lt (by omega), ricker35K_four, ricker35K_five] at hx
    linarith [ricker35Cube_gt_on_Ioo_K4_one hx, hfix.eq]
  | 5 =>
    rw [segIoo_of_add_one_lt (by omega), ricker35K_five, ricker35K_six] at hx
    linarith [ricker35Cube_lt_on_Ioo_one_K6 hx, hfix.eq]
  | 6 =>
    rw [segIoo_of_add_one_lt (by omega), ricker35K_six, ricker35K_seven] at hx
    linarith [ricker35Cube_gt_on_Ioo_K6_K7 hx, hfix.eq]
  | 7 =>
    rw [segIoo_of_le_add_one (by omega), ricker35K_seven, upperIoo_top] at hx
    linarith [ricker35Cube_lt_on_Ioi_K7 hx, hfix.eq]
  | _ + 8 => omega

/-- Global deterministic stabilization of `(rickerMap (7 / 2))^[3]` for variable controls
$\alpha_n \in [\alpha_*, \alpha^*] \subset [94 / 100, 1)$ and any $x_0 > 0$: every trajectory
converges to a positive fixed point, specifically either to an attracting odd equilibrium in
$\{K_1, K_3, 1, K_7\}$ or via a finite-time hit on an even equilibrium in $\{K_2, K_4, K_6\}$. -/
theorem ricker35Cube_tendsto_of_ge_94_100 {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ico (94 / 100 : ℝ) 1) (hαTop : αTop ∈ Set.Ico αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution (rickerMap (7 / 2))^[3] αSeq x) (hx0 : 0 < x 0) :
    (∃ xLim ∈ Set.Ioi (0 : ℝ),
      Function.IsFixedPt (rickerMap (7 / 2))^[3] xLim ∧
      Filter.Tendsto x Filter.atTop (nhds xLim)) ∧
    ((∃ xLim ∈ ({ricker35K1, ricker35K3, (1 : ℝ), ricker35K7} : Set ℝ),
        Filter.Tendsto x Filter.atTop (nhds xLim)) ∨
      (∃ xLim ∈ ({ricker35K2, ricker35K4, ricker35K6} : Set ℝ),
        (∃ N : ℕ, x N = xLim) ∧ Filter.Tendsto x Filter.atTop (nhds xLim))) := by
  have hα_gt : αStar ∈ Set.Ioo (blockBetaOne (rickerMap (7 / 2))^[3] 2 2 ricker35K ⊤
      ricker35Lminus ricker35Lplus) 1 := by
    rw [ricker35Cube_blockBetaOne_eq]
    exact ⟨lt_of_lt_of_le (by norm_num) hαStar.1, hαStar.2⟩
  have hx0_upp : x 0 ∈ upperIoo (ricker35K 0) ⊤ := by
    rw [ricker35K_zero, upperIoo_top]; exact hx0
  obtain ⟨⟨xLim, hxLim_upp, hxLim_fix, hxLim_t⟩, hclass⟩ :=
    tendsto_of_gt_blockBetaOne_Ico isCirculationBlock_ricker35Cube hα_gt hαTop hαSeq hx hx0_upp
  rw [ricker35K_zero, upperIoo_top] at hxLim_upp
  refine ⟨⟨xLim, hxLim_upp, hxLim_fix, hxLim_t⟩, ?_⟩
  rcases hclass with ⟨i, hi, hlim⟩ | ⟨p, hp, z, hz_seg, hz_fix, _⟩ | ⟨j, hj1, hj2, N, hxN, hlim⟩
  · left
    rw [mem_oddPairIdxSet] at hi
    refine ⟨ricker35K (2 * i + 1), ?_, hlim⟩
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | _ + 4 => omega
  · exfalso
    exact not_isFixedPt_ricker35Cube_of_mem_segIoo (by omega) hz_seg hz_fix
  · right
    refine ⟨ricker35K (2 * j), ?_, ⟨N, hxN⟩, hlim⟩
    match j with
    | 0 => omega
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | _ + 4 => omega

/-! ### 4. Uniform Upper-Bound $\tilde{\mathcal{V}}$ Setup and Right-Basin Monotone Convergence -/

/-- Uniform upper-bound setup matching the paper's $\tilde{\mathcal{V}}$ remark: taking
$L^- \equiv \infty$ and $L^+ \equiv 125 / 8$ yields an admissible system with
$I^+ = \{0, 1, 2, 3\}$, $I^- = \emptyset$, zero circulation blocks, and the same combined
constant $\bar{L} = 125 / 8$. -/
theorem isAdmissibleArbEquilibria_ricker35Cube_uniform :
    IsAdmissibleArbEquilibria (rickerMap (7 / 2))^[3] 8 ricker35K ⊤ (fun _ ↦ ⊤) ricker35Lplus ∧
    iPlusSet 8 (fun _ ↦ ⊤) ricker35Lplus = {0, 1, 2, 3} ∧
    iMinusSet 8 (fun _ ↦ ⊤) ricker35Lplus = ∅ ∧
    numCircBlocks 8 (fun _ ↦ ⊤) ricker35Lplus = 0 ∧
    barL (rickerMap (7 / 2))^[3] 8 ricker35K ⊤ (fun _ ↦ ⊤) ricker35Lplus = 125 / 8 := by
  have hiPlus : iPlusSet 8 (fun _ ↦ ⊤) ricker35Lplus = {0, 1, 2, 3} := by
    ext i
    simp only [mem_iPlusSet, ricker35Lplus_apply, le_top, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  have hiMinus : iMinusSet 8 (fun _ ↦ ⊤) ricker35Lplus = ∅ := by
    ext i
    simp [mem_iMinusSet, ricker35Lplus_apply]
  refine ⟨?_, hiPlus, hiMinus, ?_, ?_⟩
  · rw [isAdmissibleArbEquilibria_iff]
    refine ⟨isArbEquilibriaMap_ricker35Cube, ?_, ?_, Or.inl ⟨4, rfl⟩⟩
    · rw [isArbOneSidedLip_iff]
      exact ⟨ricker35Cube_rightLip_all, fun _ _ ↦
        ⟨WithTop.coe_lt_top 0, fun _ _ hL _ _ _ ↦ absurd hL WithTop.top_ne_coe⟩⟩
    · intro i _
      exact lt_of_le_of_lt (min_le_right _ _)
        (by rw [ricker35Lplus_apply]; exact WithTop.coe_lt_top _)
  · rw [numCircBlocks_def, Nat.find_eq_zero]
    have h0 : blockBound 8 (fun _ ↦ ⊤) ricker35Lplus 0 = 0 := by
      rw [blockBound_zero, hiMinus]
      simp
    rw [show 2 * 0 + 1 = 1 by norm_num, blockBound_succ, h0]
    simp [nextMinusIdx_apply, hiMinus]
  · rw [barL_def, ricker35K_zero, leftBoundLip_ricker35Cube_eq_one, rightBoundLip_top]
    refine le_antisymm ?_ ?_
    · rw [Finset.max'_le_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · norm_num
      · rcases Finset.mem_insert.mp hy1 with rfl | hy2
        · norm_num
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy2
          rw [minLip_apply, ricker35Lplus_apply, min_eq_right le_top]
          norm_num
    · refine Finset.le_max' _ (125 / 8) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
      refine Finset.mem_image.mpr ⟨0, mem_oddPairIdxSet.mpr (by omega), ?_⟩
      rw [minLip_apply, ricker35Lplus_apply, min_eq_right le_top]
      rfl

/-- For every odd equilibrium $K_{2i+1}$ ($i < 4$) and controls in $[\alpha_*, \alpha^*] \subset
[94 / 100, 1)$, any PBC trajectory starting in the right basin $(K_{2i+1}, K_{2i+2})$ decreases
monotonically to $K_{2i+1}$. -/
theorem ricker35Cube_tendsto_odd_of_mem_rightBasin {i : ℕ} (hi : i < 4)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ico (94 / 100 : ℝ) 1) (hαTop : αTop ∈ Set.Ico αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution (rickerMap (7 / 2))^[3] αSeq x)
    (hx0 : x 0 ∈ segIoo ricker35K 8 ⊤ (2 * i + 1)) :
    Antitone x ∧ Filter.Tendsto x Filter.atTop (nhds (ricker35K (2 * i + 1))) := by
  have hunif := isAdmissibleArbEquilibria_ricker35Cube_uniform
  have hi_plus : i ∈ iPlusSet 8 (fun _ ↦ ⊤) ricker35Lplus := by
    rw [mem_iPlusSet, ricker35Lplus_apply]
    exact ⟨by omega, le_top⟩
  have hα_gt : barL (rickerMap (7 / 2))^[3] 8 ricker35K ⊤ (fun _ ↦ ⊤) ricker35Lplus /
      (barL (rickerMap (7 / 2))^[3] 8 ricker35K ⊤ (fun _ ↦ ⊤) ricker35Lplus + 1) < αStar := by
    rw [hunif.2.2.2.2]
    linarith [hαStar.1]
  obtain ⟨hanti, xLim, hlim, hfix, hloc⟩ :=
    tendsto_segIoo_of_mem_iPlusSet hunif.1 hi_plus hα_gt hαTop.2 hαSeq hx hx0
  rcases hloc with rfl | hseg
  · exact ⟨hanti, hlim⟩
  · exact absurd hfix (not_isFixedPt_ricker35Cube_of_mem_segIoo (by omega) hseg)

/-! ### 5. Analytical Lower Bound $L_1^- > 300$ and Source Discrepancy Disproofs -/

/-- Analytical confirmation of the paper's claim $L_1^- > 300$, witnessed at the critical point
$c_1 \in (0, K_1)$. -/
theorem ricker35Cube_leftLip_K1_gt_300 :
    ∃ x ∈ Set.Ioo (0 : ℝ) ricker35K1,
      (300 : ℝ) < ((rickerMap (7 / 2))^[3] x - ricker35K1) / (ricker35K1 - x) := by
  have hc := ricker35C_order
  have hK1 := ricker35K1_spec
  have hK1b := ricker35K1_bounds
  have hpeak := ricker35_two_div_seven_gt_three
  refine ⟨ricker35C1, ⟨hc.1, hK1.1.1⟩, ?_⟩
  rw [ricker35Cube_c1_eq, lt_div_iff₀ (sub_pos.mpr hK1.1.1)]
  linarith [hc.1, hK1b.2]

/-- Exact derivative `(f_{7/2}^3)'(1) = -125 / 8`, whose magnitude `15.625` strictly exceeds the
printed bound `15.62 = 1562 / 100`. -/
theorem ricker35Cube_deriv_one :
    HasDerivAt (rickerMap (7 / 2))^[3] (-125 / 8) 1 ∧ (1562 / 100 : ℝ) < |-125 / 8| := by
  refine ⟨?_, by norm_num⟩
  have h := hasDerivAt_ricker35Cube 1
  have hf1 : rickerMap (7 / 2) 1 = 1 := rickerMap_one (7 / 2)
  have hf2 : (rickerMap (7 / 2))^[2] 1 = 1 := by
    change rickerMap (7 / 2) (rickerMap (7 / 2) 1) = 1
    rw [hf1, hf1]
  have hd1 : ricker35Deriv 1 = -5 / 2 := by
    rw [ricker35Deriv_apply]
    norm_num
  rw [hf2, hf1, hd1] at h
  convert h using 1
  norm_num

/-- Refutation of the printed right-hand Lipschitz bound $L_5^+ \le 15.62$ at $K_5 = 1$. -/
theorem ricker35Cube_not_rightLip_one_le_1562_100 :
    ¬ ∀ x ∈ Set.Ioo (1 : ℝ) ricker35K6,
      1 - (rickerMap (7 / 2))^[3] x ≤ (1562 / 100) * (x - 1) := by
  intro hlip
  have hder := ricker35Cube_deriv_one.1
  have htend := hasDerivAt_iff_tendsto_slope_zero.mp hder
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ_pos, hδ⟩ := htend (1 / 400) (by norm_num)
  have hK6_gt : 1 < ricker35K6 := ricker35K_order.2.2.2.2.2.1
  set t : ℝ := min (δ / 2) ((ricker35K6 - 1) / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have ht_lt_δ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hball := hδ (Set.mem_compl_singleton_iff.mpr ht_ne) ht_lt_δ
  rw [Real.dist_eq, smul_eq_mul, ricker35Cube_one] at hball
  have ht_le : t ≤ (ricker35K6 - 1) / 2 := min_le_right _ _
  have hx_mem : 1 + t ∈ Set.Ioo (1 : ℝ) ricker35K6 := ⟨by linarith, by linarith⟩
  have hbd := hlip (1 + t) hx_mem
  have hquot : (1 - (rickerMap (7 / 2))^[3] (1 + t)) / t ≤ 1562 / 100 := by
    rw [div_le_iff₀ ht_pos]
    linarith
  have habs := abs_lt.mp hball
  have hneg : t⁻¹ * ((rickerMap (7 / 2))^[3] (1 + t) - 1) =
      -((1 - (rickerMap (7 / 2))^[3] (1 + t)) / t) := by
    field_simp [ht_ne]
    ring
  rw [hneg] at habs
  linarith

private lemma ptOrbit_three :
    Ricker35PtOrbit 3 (4559 / 5000000) (9119 / 10000000)
      (13677 / 5000000) (27357 / 10000000) (32799 / 1000) (32801 / 1000)
      (8971 / 100000) (4487 / 50000) (1209 / 50) (121 / 5) :=
  mk_ricker35PtOrbit
    (ricker35_exp_iv_neg 28 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (ricker35_exp_iv_pos 13 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (ricker35_exp_iv_pos 12 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num)

/-- Lower bound `L_7^+ > 465 / 100` on the right-hand one-sided Lipschitz constant at `K_7`,
witnessed at $x = 3 \in (K_7, \infty)$. -/
theorem ricker35Cube_rightLip_K7_gt_465_100 :
    (3 : ℝ) ∈ Set.Ioi ricker35K7 ∧
    (465 / 100 : ℝ) * (3 - ricker35K7) < ricker35K7 - (rickerMap (7 / 2))^[3] 3 := by
  have hK7b := ricker35K7_bounds
  have hm := f3_mem_of_ricker35PtOrbit ptOrbit_three (by norm_num) (by norm_num)
  refine ⟨Set.mem_Ioi.mpr (by linarith [hK7b.2]), ?_⟩
  linarith [hK7b.1, hm.2]

/-- Summary of source discrepancy disproofs for Example `\label{ex:Ricker3}` (`arXiv:2208.08980v1`,
lines 744--750):
1. `|(f_{7/2}^3)'(1)| = 125 / 8 > 1562 / 100` and `1562 / 100` fails as a right-hand one-sided
   Lipschitz bound at `K_5 = 1`.
2. For any valid one-sided Lipschitz bounds `(Lminus, Lplus)` with sharp `Lminus 3 ≤ 455 / 100`,
   the index `3` ($K_7$) belongs to $I^-$ and not to $I^+$. -/
theorem ricker35Cube_errata_false_claims :
    (HasDerivAt (rickerMap (7 / 2))^[3] (-125 / 8) 1 ∧ (1562 / 100 : ℝ) < |-125 / 8| ∧
      ¬ ∀ x ∈ Set.Ioo (1 : ℝ) ricker35K6,
        1 - (rickerMap (7 / 2))^[3] x ≤ (1562 / 100) * (x - 1)) ∧
    ∀ Lminus Lplus : ℕ → WithTop ℝ,
      IsArbOneSidedLip (rickerMap (7 / 2))^[3] 8 ricker35K ⊤ Lminus Lplus →
      Lminus 3 ≤ ((455 / 100 : ℝ) : WithTop ℝ) →
      3 ∈ iMinusSet 8 Lminus Lplus ∧ 3 ∉ iPlusSet 8 Lminus Lplus := by
  refine ⟨⟨ricker35Cube_deriv_one.1, ricker35Cube_deriv_one.2,
    ricker35Cube_not_rightLip_one_le_1562_100⟩, ?_⟩
  intro Lminus Lplus hlip hL3
  have hlt : Lminus 3 < Lplus 3 := by
    cases hLp : Lplus 3 with
    | top =>
      exact lt_of_le_of_lt hL3 (WithTop.coe_lt_top _)
    | coe L =>
      have hspec := (isArbOneSidedLip_iff.mp hlip).1 3 (by omega)
      have h3 := ricker35Cube_rightLip_K7_gt_465_100
      have hseg : (3 : ℝ) ∈ segIoo ricker35K 8 ⊤ (2 * 3 + 1) := by
        rw [segIoo_of_le_add_one (by omega), ricker35K_seven, upperIoo_top]
        exact h3.1
      have hbd := hspec.2 L hLp 3 hseg
      rw [show 2 * 3 + 1 = 7 by norm_num, ricker35K_seven] at hbd
      have hLgt : (465 / 100 : ℝ) < L := by
        have hpos : 0 < 3 - ricker35K7 := sub_pos.mpr h3.1
        nlinarith [h3.2, hbd]
      exact lt_of_le_of_lt hL3 (WithTop.coe_lt_coe.mpr (by linarith))
  refine ⟨mem_iMinusSet.mpr ⟨by omega, hlt⟩, ?_⟩
  rw [mem_iPlusSet]
  rintro ⟨_, hle⟩
  exact not_lt_of_ge hle hlt

end Papers.arxiv_2208_08980
