module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Perfect partitions of a
   random set of integers", arXiv:2210.00656, https://arxiv.org/abs/2210.00656, DOI:
   https://doi.org/10.1017/jpr.2026.10086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00656.CylinderGeometry
public import Papers.arxiv_2210_00656.CharFunBounds

/-!
# First-Moment Central Region Characterization and Gaussian Asymptotics

This module establishes under standard Lean axioms the reduced-coordinate characterization of the
first-moment central union `centralUnion`, the per-cylinder Gaussian asymptotic for admissible even
zero-sum tuples, the boundary-touching cylinder remainder bound, and the exact central-union
first-moment asymptotic in Boris Pittel, *Perfect partitions of a random set of integers*
(`arXiv:2210.00656`).

## Main declarations

* `subset_centralUnion_of_sum_sq_reducedCoord_lt`, `centralUnion_eq_reducedCoord_sublevel`,
  `fourierCube_sdiff_centralUnion_subset`: reduced-coordinate characterization of `centralUnion` and
  its complement inside `fourierCube ν`.
* `tendsto_shiftCylinder_admissible_of_eventually_one_le`, `tendsto_shiftCylinder_admissible`:
  exact Gaussian asymptotic on each admissible thin cylinder.
* `tendsto_shiftCylinder_not_admissible_zero_of_eventually_one_le`,
  `tendsto_shiftCylinder_not_admissible_zero`: negligibility of boundary-touching cylinders.
* `tendsto_centralUnion_div_firstMomentAsymptotic_of_eventually_one_le`,
  `tendsto_centralUnion_div_firstMomentAsymptotic`, `tendsto_centralUnion_witness_three`:
  first-moment central-union asymptotic and concrete `ν = 3` witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.00656`), Section 3 Part (III)
lines 813–968 (`\eqref{new3.71}`, `\eqref{new3.715}`, `\eqref{new3.716}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2210_00656

/-! ### Central-region characterization in reduced coordinates -/

private lemma sq_sum_le_card_mul_sum_sq_fin {ν : ℕ} (f : Fin ν → ℝ) :
    (∑ a : Fin ν, f a) ^ 2 ≤ (ν : ℝ) * ∑ a : Fin ν, (f a) ^ 2 := by
  have hnn : 0 ≤ ∑ a : Fin ν, ∑ b : Fin ν, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ a : Fin ν, ∑ b : Fin ν, (f a - f b) ^ 2 =
      2 * ((ν : ℝ) * ∑ a : Fin ν, (f a) ^ 2) - 2 * (∑ a : Fin ν, f a) ^ 2 := by
    have h1 : ∀ a b : Fin ν, (f a - f b) ^ 2 = (f a) ^ 2 - 2 * (f a * f b) + (f b) ^ 2 :=
      fun _ _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  linarith

/-- Every point of `fourierCube ν` whose rescaled reduced-coordinate Euclidean norm squared is
strictly below `(log n)^2 / n` lies in `centralUnion ν n M` whenever
`ν * ((log n)^2 / n) < 4 * π^2 * M^2`. -/
theorem subset_centralUnion_of_sum_sq_reducedCoord_lt {ν n M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M)
    (hsmall : (ν : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) < 4 * Real.pi ^ 2 * (M : ℝ) ^ 2) :
    {x ∈ fourierCube ν |
        ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2 <
          (Real.log (n : ℝ)) ^ 2 / (n : ℝ)} ⊆
      centralUnion ν n M := by
  rintro x ⟨hx_cube, hx_lt⟩
  have hsum_nn : 0 ≤ ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlog_pos : 0 < (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := lt_of_le_of_lt hsum_nn hx_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hlog_pos
    · exact Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let k : Fin ν → ℤ := fun a ↦ nearestEvenPiMultiple (partDiffCoord ν x a)
  have hk_even : ∀ a, Even (k a) := fun a ↦ even_nearestEvenPiMultiple (partDiffCoord ν x a)
  have hk_abs : ∀ a, |k a| ≤ 2 * ((ν - 1 : ℕ) : ℤ) := fun a ↦ by
    have h1 := abs_nearestEvenPiMultiple_partDiffCoord_le hν hx_cube a
    rwa [show ((ν : ℤ) - 1) = ((ν - 1 : ℕ) : ℤ) by omega] at h1
  have hk_sum : ∑ a : Fin ν, k a = 0 := by
    by_contra hne
    have hdvd : (2 : ℤ) ∣ ∑ a : Fin ν, k a :=
      Finset.dvd_sum fun a _ ↦ even_iff_two_dvd.mp (hk_even a)
    obtain ⟨m, hm⟩ := hdvd
    have hm_ne : m ≠ 0 := fun h0 ↦ hne (by omega)
    have habs2 : (2 : ℤ) ≤ |∑ a : Fin ν, k a| := by
      cases abs_cases (∑ a : Fin ν, k a) <;> omega
    have habsR : (2 : ℝ) ≤ |∑ a : Fin ν, (k a : ℝ)| := by
      rw [← Int.cast_sum]; exact_mod_cast habs2
    have hsq4 : (4 : ℝ) ≤ (∑ a : Fin ν, (k a : ℝ)) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) habsR 2
      rw [sq_abs] at h; linarith
    have hsum_z : (∑ a : Fin ν, reducedCoord (partDiffCoord ν x a)) ^ 2 =
        Real.pi ^ 2 * (∑ a : Fin ν, (k a : ℝ)) ^ 2 := by
      rw [sum_reducedCoord_partDiffCoord]; ring
    have hcs : (∑ a : Fin ν, reducedCoord (partDiffCoord ν x a)) ^ 2 ≤
        (ν : ℝ) * ∑ a : Fin ν, (reducedCoord (partDiffCoord ν x a)) ^ 2 :=
      sq_sum_le_card_mul_sum_sq_fin _
    have h4pi : 4 * Real.pi ^ 2 ≤
        (ν : ℝ) * ∑ a : Fin ν, (reducedCoord (partDiffCoord ν x a)) ^ 2 := by
      nlinarith [sq_nonneg Real.pi]
    have hmulM : 4 * Real.pi ^ 2 * (M : ℝ) ^ 2 ≤
        (ν : ℝ) * ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right h4pi (sq_nonneg (M : ℝ))
      refine h.trans_eq ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hlt_nu : (ν : ℝ) * ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2 <
        (ν : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) :=
      mul_lt_mul_of_pos_left hx_lt (Nat.cast_pos.mpr hν)
    linarith
  have hk_box : k ∈ evenZeroSumBox ν := mem_evenZeroSumBox_iff.mpr ⟨hk_abs, hk_even, hk_sum⟩
  rw [centralUnion_def]
  refine Set.mem_biUnion hk_box ⟨hx_cube, ?_⟩
  have hrad : ∑ a : Fin ν, (partDiffCoord ν x a - (k a : ℝ) * Real.pi) ^ 2 =
      (∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2) / (M : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← reducedCoord_def, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hM_pos.ne')]
  have hr_sq : (Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ))) ^ 2 =
      ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) / (M : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
  rw [hrad, hr_sq]
  exact div_lt_div_of_pos_right hx_lt (pow_pos hM_pos 2)

/-- Exact identification of `centralUnion ν n M` with the sublevel set of rescaled reduced
coordinates when `1 ≤ ν`, `1 ≤ n`, `1 ≤ M`, and `ν * ((log n)^2 / n) < 4 * π^2 * M^2`. -/
theorem centralUnion_eq_reducedCoord_sublevel {ν n M : ℕ} (hν : 1 ≤ ν) (hn : 1 ≤ n)
    (hM : 1 ≤ M)
    (hsmall : (ν : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) < 4 * Real.pi ^ 2 * (M : ℝ) ^ 2) :
    centralUnion ν n M =
      {x ∈ fourierCube ν |
        ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2 <
          (Real.log (n : ℝ)) ^ 2 / (n : ℝ)} := by
  refine Set.Subset.antisymm ?_ (subset_centralUnion_of_sum_sq_reducedCoord_lt hν hM hsmall)
  intro x hx
  rw [centralUnion_def] at hx
  obtain ⟨k, hk_box, hx_cube, hx_cyl⟩ := Set.mem_iUnion₂.mp hx
  have hk_even := (mem_evenZeroSumBox_iff.mp hk_box).2.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine ⟨hx_cube, ?_⟩
  have hle_sum : ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2 ≤
      (M : ℝ) ^ 2 * ∑ a : Fin ν, (partDiffCoord ν x a - (k a : ℝ) * Real.pi) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have habs := abs_reducedCoord_le_abs_sub_even_pi (y := partDiffCoord ν x a) (hk_even a)
    have hsq : (reducedCoord (partDiffCoord ν x a)) ^ 2 ≤
        (partDiffCoord ν x a - (k a : ℝ) * Real.pi) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, sq_abs] at h
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hlt := hle_sum.trans_lt (mul_lt_mul_of_pos_left hx_cyl (pow_pos hM_pos 2))
  refine hlt.trans_eq ?_
  rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
  field_simp [hM_pos.ne', hn_pos.ne']

/-- Outside `centralUnion ν n M` inside `fourierCube ν`, the squared rescaled reduced-coordinate
norm is at least `(log n)^2 / n` whenever `ν * ((log n)^2 / n) < 4 * π^2 * M^2`. -/
theorem fourierCube_sdiff_centralUnion_subset {ν n M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M)
    (hsmall : (ν : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) < 4 * Real.pi ^ 2 * (M : ℝ) ^ 2) :
    fourierCube ν \ centralUnion ν n M ⊆
      {x ∈ fourierCube ν |
        (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤
          ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2} := by
  rintro x ⟨hx_cube, hx_not⟩
  refine ⟨hx_cube, not_lt.mp fun hlt ↦ hx_not ?_⟩
  exact subset_centralUnion_of_sum_sq_reducedCoord_lt hν hM hsmall ⟨hx_cube, hlt⟩

/-! ### First-moment Gaussian integral approximation and central asymptotics -/

private lemma centralRadius_nonneg (n M : ℕ) :
    0 ≤ Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ)) := by
  rw [show Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ)) =
    (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) / (M : ℝ) by ring]
  exact div_nonneg (log_div_sqrt_nonneg n) (Nat.cast_nonneg M)

private lemma tendsto_centralRadius {M : ℕ → ℕ} (hM : ∀ᶠ n in atTop, 1 ≤ M n) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ centralRadius_nonneg n (M n)) ?_
    tendsto_log_div_sqrt_nat
  filter_upwards [hM] with n hnM
  rw [show Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ)) =
    (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) / (M n : ℝ) by ring]
  exact div_le_self (log_div_sqrt_nonneg n) (Nat.one_le_cast.mpr hnM)

private lemma norm_setIntegral_firstMoment_sub_gaussian_le {ν n M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M)
    {k : Fin ν → ℤ} (heven : ∀ a, Even (k a)) (hsum : ∑ a, k a = 0) {S : Set (Fin ν → ℝ)}
    (hS_meas : MeasurableSet S)
    (hS : S ⊆ shiftCylinderClosed ν (fun a ↦ (k a : ℝ) * Real.pi)
      (Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ))))
    (hρ_half : Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 2) :
    ‖(∫ x in S, (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M) ^ n) -
        (((ν : ℝ) ^ n * ∫ x in S, Real.exp (-(secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 /
          (2 * (ν : ℝ))) * ∑ a, (partDiffCoord ν x a - (k a : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ)‖ ≤
      (2 * (1 / 6 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) *
          Real.exp (2 * (1 / 6 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)))) *
        ((ν : ℝ) ^ n * ∫ x in S, Real.exp (-(secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 /
          (2 * (ν : ℝ))) * ∑ a, (partDiffCoord ν x a - (k a : ℝ) * Real.pi) ^ 2)) := by
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let ρ : ℝ := Real.log (n : ℝ) / Real.sqrt (n : ℝ)
  have hρ0 : 0 ≤ ρ := log_div_sqrt_nonneg n
  let α : ℝ := secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (ν : ℝ))
  let F : (Fin ν → ℝ) → ℂ := fun x ↦ (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M) ^ n
  let G : (Fin ν → ℝ) → ℝ := fun x ↦
    (ν : ℝ) ^ n * Real.exp (-α * ∑ a, (partDiffCoord ν x a - (k a : ℝ) * Real.pi) ^ 2)
  let δ : ℝ := 2 * (1 / 6 + 1 / 4) * ((n : ℝ) * ρ ^ 3) *
    Real.exp (2 * (1 / 6 + 1 / 4) * ((n : ℝ) * ρ ^ 3))
  have hS_cube : S ⊆ fourierCube ν := hS.trans (shiftCylinderClosed_subset_fourierCube _ _ _)
  have hF_int : IntegrableOn F S volume :=
    (integrableOn_fourierCube_of_continuous
      ((continuous_integral_perfectCharKernel ν M).pow n)).mono_set hS_cube
  have hG_int : IntegrableOn G S volume := by
    refine (integrableOn_fourierCube_of_continuous ?_).mono_set hS_cube
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun a _ ↦
        ((continuous_partDiffCoord ν a).sub continuous_const).pow 2)))
  have hG_intC : IntegrableOn (fun x ↦ (G x : ℂ)) S volume := hG_int.ofReal
  have hpt : ∀ x ∈ S, ‖F x - (G x : ℂ)‖ ≤ δ * G x := fun x hx ↦ by
    let ξ : Fin ν → ℝ := fun a ↦ (M : ℝ) * (partDiffCoord ν x a - (k a : ℝ) * Real.pi)
    have hξ_sum : ∑ a : Fin ν, ξ a = 0 := by
      have hkR : ∑ a : Fin ν, (k a : ℝ) = 0 := by exact_mod_cast hsum
      simp only [ξ, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_partDiffCoord, ← Finset.sum_mul,
        hkR, zero_mul, sub_zero, mul_zero]
    have hξ_sq : ∑ a : Fin ν, (ξ a) ^ 2 ≤ ρ ^ 2 := by
      have h1 : ∑ a : Fin ν, (ξ a) ^ 2 =
          (M : ℝ) ^ 2 * ∑ a, (partDiffCoord ν x a - (k a : ℝ) * Real.pi) ^ 2 := by
        simp only [ξ, mul_pow, ← Finset.mul_sum]
      have h2 := mul_le_mul_of_nonneg_left (hS hx).2 (sq_nonneg (M : ℝ))
      have h3 : (M : ℝ) ^ 2 * (Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ))) ^ 2 = ρ ^ 2 := by
        simp only [ρ]; field_simp [hM_pos.ne']
      linarith
    let W : ℂ := ((ν : ℂ))⁻¹ * ∑ a : Fin ν, uniformIccCharFun M (ξ a / (M : ℝ))
    let u : ℝ := secondMomentCoeff M / (2 * (ν : ℝ)) * ∑ a : Fin ν, (ξ a) ^ 2
    have hu0 : 0 ≤ u := mul_nonneg (div_nonneg (secondMomentCoeff_pos hM).le (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hν1 : (1 : ℝ) ≤ ν := Nat.one_le_cast.mpr hν
    have hu_le : u ≤ ρ ^ 2 := by
      have hc1 : secondMomentCoeff M / (2 * (ν : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [secondMomentCoeff_le_one hM]
      nlinarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ sq_nonneg (ξ a)]
    have hW_err : ‖W - ((1 - u : ℝ) : ℂ)‖ ≤ (1 / 6) * ρ ^ 3 := by
      have hsub : W - ((1 - u : ℝ) : ℂ) = ((ν : ℂ))⁻¹ *
          ((∑ a : Fin ν, uniformIccCharFun M (ξ a / (M : ℝ))) -
            ((ν : ℂ) - ((secondMomentCoeff M / 2 : ℝ) : ℂ) * ∑ a : Fin ν, (ξ a : ℂ) ^ 2)) := by
        have hνC : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [W, u]; push_cast; field_simp [hνC]
      rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
      have hrem := (norm_sum_uniformIccCharFun_div_sub_le ν hM hξ_sum).trans
        (div_le_div_of_nonneg_right (sum_abs_cube_le_of_sum_sq_le hρ0 hξ_sq) (by positivity))
      calc
        (ν : ℝ)⁻¹ * ‖(∑ a, uniformIccCharFun M (ξ a / (M : ℝ))) - _‖
            ≤ 1 * (ρ ^ 3 / 6) := mul_le_mul (inv_le_one_of_one_le₀ hν1) hrem (norm_nonneg _)
              zero_le_one
        _ = (1 / 6) * ρ ^ 3 := by ring
    have hF_eq : F x = (ν : ℂ) ^ n * W ^ n := by
      simp only [F, W, integral_perfectCharKernel_uniformIccMeasure, mul_pow, ← mul_assoc]
      have hper : ∀ a : Fin ν, uniformIccCharFun M (partDiffCoord ν x a) =
          uniformIccCharFun M (ξ a / (M : ℝ)) := fun a ↦ by
        have hy : partDiffCoord ν x a = (k a : ℝ) * Real.pi + ξ a / (M : ℝ) := by
          simp only [ξ]; field_simp [hM_pos.ne']; ring
        rw [hy, uniformIccCharFun_add_even_pi M _ (heven a)]
      simp_rw [hper]
      have hνC : (ν : ℂ) ^ n * ((ν : ℂ)⁻¹ ^ n) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_pow]
      rw [hνC, one_mul]
    have hG_eq : G x = (ν : ℝ) ^ n * Real.exp (-(n : ℝ) * u) := by
      simp only [G, α, u, ξ, mul_pow, ← Finset.mul_sum]; congr 2; ring
    rw [hF_eq, hG_eq, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, ← mul_sub,
      norm_mul, norm_pow, Complex.norm_natCast, mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left
      (norm_pow_sub_exp_pow_le hu0 hu_le hρ0 hρ_half (by norm_num) hW_err n) (by positivity)
  have hcast_int : ∫ x in S, (G x : ℂ) = (((ν : ℝ) ^ n * ∫ x in S, Real.exp (-α * ∑ a,
      (partDiffCoord ν x a - (k a : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) := by
    simp only [G]; rw [integral_complex_ofReal, integral_const_mul]
  change ‖(∫ x in S, F x) - _‖ ≤ _
  rw [← hcast_int, ← integral_sub hF_int hG_intC]
  calc
    ‖∫ x in S, (F x - (G x : ℂ))‖ ≤ ∫ x in S, ‖F x - (G x : ℂ)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x in S, δ * G x :=
      setIntegral_mono_on (hF_int.sub hG_intC).norm (hG_int.const_mul δ) hS_meas hpt
    _ = (2 * (1 / 6 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) *
          Real.exp (2 * (1 / 6 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)))) *
        ((ν : ℝ) ^ n * ∫ x in S, Real.exp (-α * ∑ a,
          (partDiffCoord ν x a - (k a : ℝ) * Real.pi) ^ 2)) := by
      simp only [δ, G, ρ, nat_mul_log_div_sqrt_cube, integral_const_mul]

/-- Per-cylinder central Gaussian asymptotic for admissible even zero-sum tuples when `2 ≤ ν` and
`1 ≤ M n` eventually. -/
theorem tendsto_shiftCylinder_admissible_of_eventually_one_le {ν : ℕ} (hν : 2 ≤ ν) {M : ℕ → ℕ}
    (hM : ∀ᶠ n in atTop, 1 ≤ M n) {k : Fin ν → ℤ} (hk : k ∈ admissibleEvenTuples ν) :
    Tendsto (fun n : ℕ ↦
      (((2 * Real.pi) ^ ν)⁻¹ *
        (∫ x in shiftCylinder ν (fun a ↦ (k a : ℝ) * Real.pi)
          (Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ))),
          (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)) ^ n).re) /
        (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) *
          (admissibleLineLength ν k /
            (2 * Real.pi *
              (2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n) * (n : ℝ)) ^
                (((ν : ℝ) - 1) / 2))))) atTop (𝓝 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, ν = d + 1 := ⟨ν - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hd1 : 1 ≤ d := by omega
  have hk' := mem_admissibleEvenTuples_iff.mp hk
  have hL_pos : 0 < admissibleLineLength (d + 1) k :=
    admissibleLineLength_pos_of_isAdmissibleEvenTuple hk'
  let v : Fin (d + 1) → ℝ := fun a ↦ (k a : ℝ) * Real.pi
  have hv_sum : ∑ a : Fin (d + 1), v a = 0 := by
    have hkR : ∑ a : Fin (d + 1), (k a : ℝ) = 0 := by exact_mod_cast hk'.sum_eq_zero
    simp only [v, ← Finset.sum_mul, hkR, zero_mul]
  have hgap_v : gapReal v = Real.pi * (firstMomentGap (d + 1) k : ℝ) := by
    have hv_comm : v = fun a ↦ Real.pi * (k a : ℝ) := funext fun a ↦ mul_comm _ _
    rw [hv_comm, gapReal_mul_eq d Real.pi_pos, firstMomentGap_def]
    push_cast; ring
  have hgap_pos : 0 < gapReal v := by
    rw [hgap_v]; exact mul_pos Real.pi_pos (Int.cast_pos.mpr hk'.firstMomentGap_pos)
  have hL_eq : gapReal v / Real.sqrt (d + 1 : ℝ) = admissibleLineLength (d + 1) k := by
    rw [hgap_v, admissibleLineLength_def]; push_cast; rfl
  let r : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ))
  let δ : ℕ → ℝ := fun n ↦
    2 * (1 / 6 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) *
      Real.exp (2 * (1 / 6 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)))
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 := tendsto_log_pow_three_div_sqrt_nat.const_mul (2 * (1 / 6 + 1 / 4 : ℝ))
    rw [mul_zero] at h1
    simpa [δ] using h1.mul ((Real.continuous_exp.tendsto 0).comp h1)
  have hr_lim : Tendsto r atTop (𝓝 0) := tendsto_centralRadius hM
  let R : ℕ → ℝ := fun n ↦
    Real.sqrt (secondMomentCoeff (M n) * (n : ℝ) * (M n : ℝ) ^ 2 /
      (2 * (d + 1 : ℝ)) / (d : ℝ)) * r n
  have hR_atTop : Tendsto R atTop atTop := by
    have hlog_atTop : Tendsto (fun n : ℕ ↦
        Real.sqrt (1 / (6 * (d + 1 : ℝ) * (d : ℝ))) * Real.log (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by positivity))
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono' atTop ?_ hlog_atTop
    filter_upwards [hM, eventually_ge_atTop 2] with n hnM hn2
    have hM_pos : (0 : ℝ) < M n := Nat.cast_pos.mpr hnM
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hR_simp : R n = Real.sqrt (secondMomentCoeff (M n) / (2 * (d + 1 : ℝ) * (d : ℝ))) *
        Real.log (n : ℝ) := by
      simp only [R, r]
      have h_in : secondMomentCoeff (M n) * (n : ℝ) * (M n : ℝ) ^ 2 /
          (2 * (d + 1 : ℝ)) / (d : ℝ) =
          (secondMomentCoeff (M n) / (2 * (d + 1 : ℝ) * (d : ℝ))) *
            ((M n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [div_div, mul_pow, Real.sq_sqrt hn_pos.le]; ring
      rw [h_in, Real.sqrt_mul (by have := secondMomentCoeff_pos hnM; positivity),
        Real.sqrt_sq (by positivity)]
      field_simp [hM_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    rw [hR_simp]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_)
      (Real.log_nonneg (Nat.one_le_cast.mpr (by omega)))
    have hc3 := one_third_le_secondMomentCoeff hnM
    exact (by field_simp [(Nat.cast_pos (α := ℝ).mpr hd1).ne']; ring :
      1 / (6 * (d + 1 : ℝ) * (d : ℝ)) =
      (1 / 3) / (2 * (d + 1 : ℝ) * (d : ℝ))).trans_le
      (div_le_div_of_nonneg_right hc3 (by positivity))
  let Φ : ℕ → ℝ := fun n ↦
    ((Real.sqrt Real.pi)⁻¹ * ∫ s in Set.Ioo (-R n) (R n), Real.exp (-s ^ 2)) ^ d
  have hΦ_lim : Tendsto Φ atTop (𝓝 1) := by
    have h1 := (tendsto_Ioo_exp_neg_sq.comp hR_atTop).const_mul (Real.sqrt Real.pi)⁻¹
    rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne'] at h1
    simpa [Φ] using h1.pow d
  let lo_fn : ℕ → ℝ := fun n ↦ (1 - δ n) * (1 - 2 * r n / gapReal v) * Φ n
  let hi_fn : ℕ → ℝ := fun n ↦ (1 + δ n) * (1 + 2 * r n / gapReal v)
  have hlo_lim : Tendsto lo_fn atTop (𝓝 1) := by
    have h_sub1 : Tendsto (fun n ↦ 1 - δ n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hδ_lim
    have h_sub2 : Tendsto (fun n ↦ 1 - 2 * r n / gapReal v) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((hr_lim.const_mul 2).div_const (gapReal v))
    simpa only [lo_fn, mul_one] using (h_sub1.mul h_sub2).mul hΦ_lim
  have hhi_lim : Tendsto hi_fn atTop (𝓝 1) := by
    have h_add1 : Tendsto (fun n ↦ 1 + δ n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hδ_lim
    have h_add2 : Tendsto (fun n ↦ 1 + 2 * r n / gapReal v) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((hr_lim.const_mul 2).div_const (gapReal v))
    simpa only [hi_fn, mul_one] using h_add1.mul h_add2
  have h2r_lim : Tendsto (fun n ↦ 2 * r n) atTop (𝓝 0) := by simpa using hr_lim.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hM, eventually_ge_atTop 2,
      tendsto_log_div_sqrt_nat.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hδ_lim.eventually (ge_mem_nhds one_pos),
      h2r_lim.eventually (ge_mem_nhds hgap_pos)] with n hnM hn2 hρ_half hδ1 hr_gap
    have hn1 : 1 ≤ n := by omega
    have hr_pos : 0 < r n := div_pos (Real.log_pos (by exact_mod_cast hn2))
      (mul_pos (Nat.cast_pos.mpr hnM) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)))
    let α : ℝ := secondMomentCoeff (M n) * (n : ℝ) * (M n : ℝ) ^ 2 / (2 * (d + 1 : ℝ))
    have hα_pos : 0 < α := by have := secondMomentCoeff_pos hnM; positivity
    have hdiff := norm_setIntegral_firstMoment_sub_gaussian_le (by omega : 1 ≤ d + 1) hnM hk'.even
      hk'.sum_eq_zero (measurableSet_shiftCylinder _ _ _)
      (shiftCylinder_subset_shiftCylinderClosed _ _ _) hρ_half
    have hcast : (↑(d + 1) : ℝ) = (d + 1 : ℝ) := by push_cast; rfl
    have hre_ge : (1 - δ n) * (((d + 1 : ℝ) ^ n) *
        ∫ x in shiftCylinder (d + 1) v (r n),
          Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v a) ^ 2)) ≤
        (∫ x in shiftCylinder (d + 1) v (r n),
          (∫ η, perfectCharKernel (d + 1) x η ∂uniformIccMeasure (M n)) ^ n).re := by
      have habs := (Complex.abs_re_le_norm _).trans hdiff
      rw [Complex.sub_re, Complex.ofReal_re] at habs
      simp only [α, v, r, δ, hcast] at habs ⊢
      linarith [(abs_sub_le_iff.mp habs).2]
    have hgauss_lo := le_setIntegral_shiftCylinder_exp hd1 hv_sum hα_pos hr_pos hr_gap
    have hscale := gaussian_scale_eq_cylAsymptoticTerm hd1 hn1 hnM (gapReal v - 2 * r n)
    have hA_pos : 0 < cylAsymptoticTerm (d + 1) n (M n) (admissibleLineLength (d + 1) k) := by
      rw [cylAsymptoticTerm_def]
      have := secondMomentCoeff_pos hnM; have := Nat.cast_pos (α := ℝ).mpr hnM
      have := Nat.cast_pos (α := ℝ).mpr hn1; positivity
    have hnum_ge : lo_fn n * cylAsymptoticTerm (d + 1) n (M n) (admissibleLineLength (d + 1) k) ≤
        ((2 * Real.pi) ^ (d + 1))⁻¹ * (∫ x in shiftCylinder (d + 1) v (r n),
          (∫ η, perfectCharKernel (d + 1) x η ∂uniformIccMeasure (M n)) ^ n).re := by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hgauss_lo (by positivity : (0 : ℝ) ≤ (d + 1 : ℝ) ^ n))
        (sub_nonneg.mpr hδ1)
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hre_ge)
        (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ (d + 1))⁻¹)
      refine le_trans ?_ h2
      have hΦ_eq : ((Real.sqrt Real.pi)⁻¹ *
          ∫ s in Set.Ioo (-Real.sqrt (α / (d : ℝ)) * r n) (Real.sqrt (α / (d : ℝ)) * r n),
            Real.exp (-s ^ 2)) ^ d = Φ n := by
        simp only [Φ, R, α, neg_mul]
      have h_lhs : ((2 * Real.pi) ^ (d + 1))⁻¹ *
          ((1 - δ n) * ((d + 1 : ℝ) ^ n *
            (((d + 1 : ℝ) ^ (d + 1))⁻¹ * (Real.sqrt (d + 1 : ℝ) * (gapReal v - 2 * r n)) *
              (Φ n * (Real.sqrt (Real.pi / α)) ^ d)))) =
          (1 - δ n) * Φ n *
            cylAsymptoticTerm (d + 1) n (M n) ((gapReal v - 2 * r n) / Real.sqrt (d + 1 : ℝ)) := by
        rw [← hscale]; simp only [α]; ring
      rw [hΦ_eq, h_lhs]
      have h_lin : cylAsymptoticTerm (d + 1) n (M n)
          ((gapReal v - 2 * r n) / Real.sqrt (d + 1 : ℝ)) =
          (1 - 2 * r n / gapReal v) *
            cylAsymptoticTerm (d + 1) n (M n) (admissibleLineLength (d + 1) k) := by
        rw [← hL_eq]; simp only [cylAsymptoticTerm_def]
        field_simp [hgap_pos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < d + 1)).ne']
      rw [h_lin]; simp only [lo_fn]; ring_nf; exact le_rfl
    simpa only [cylAsymptoticTerm_def] using (le_div_iff₀ hA_pos).mpr hnum_ge
  · filter_upwards [hM, eventually_ge_atTop 2,
      tendsto_log_div_sqrt_nat.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hnM hn2 hρ_half
    have hn1 : 1 ≤ n := by omega
    have hr0 : 0 ≤ r n := centralRadius_nonneg n (M n)
    let α : ℝ := secondMomentCoeff (M n) * (n : ℝ) * (M n : ℝ) ^ 2 / (2 * (d + 1 : ℝ))
    have hα_pos : 0 < α := by have := secondMomentCoeff_pos hnM; positivity
    have hdiff := norm_setIntegral_firstMoment_sub_gaussian_le (by omega : 1 ≤ d + 1) hnM hk'.even
      hk'.sum_eq_zero (measurableSet_shiftCylinder _ _ _)
      (shiftCylinder_subset_shiftCylinderClosed _ _ _) hρ_half
    have hcast : (↑(d + 1) : ℝ) = (d + 1 : ℝ) := by push_cast; rfl
    have hre_le : (∫ x in shiftCylinder (d + 1) v (r n),
          (∫ η, perfectCharKernel (d + 1) x η ∂uniformIccMeasure (M n)) ^ n).re ≤
        (1 + δ n) * (((d + 1 : ℝ) ^ n) *
          ∫ x in shiftCylinderClosed (d + 1) v (r n),
            Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v a) ^ 2)) := by
      have habs := (Complex.abs_re_le_norm _).trans hdiff
      rw [Complex.sub_re, Complex.ofReal_re] at habs
      have hopen_le : (∫ x in shiftCylinder (d + 1) v (r n),
            (∫ η, perfectCharKernel (d + 1) x η ∂uniformIccMeasure (M n)) ^ n).re ≤
          (1 + δ n) * (((d + 1 : ℝ) ^ n) *
            ∫ x in shiftCylinder (d + 1) v (r n),
              Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v a) ^ 2)) := by
        simp only [α, v, r, δ, hcast] at habs ⊢
        linarith [(abs_sub_le_iff.mp habs).1]
      have hmono_cl : ∫ x in shiftCylinder (d + 1) v (r n),
            Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v a) ^ 2) ≤
          ∫ x in shiftCylinderClosed (d + 1) v (r n),
            Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v a) ^ 2) := by
        refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ ↦ by positivity)
          (Filter.Eventually.of_forall (shiftCylinder_subset_shiftCylinderClosed _ _ _))
        exact (integrableOn_fourierCube_of_continuous (Real.continuous_exp.comp
          (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
            ((continuous_partDiffCoord _ a).sub continuous_const).pow 2)))).mono_set
          (shiftCylinderClosed_subset_fourierCube _ _ _)
      exact hopen_le.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmono_cl (by positivity)) (by positivity))
    have hgauss_hi := setIntegral_shiftCylinderClosed_exp_le d hv_sum hα_pos hr0
    rw [max_eq_left (by linarith : 0 ≤ gapReal v + 2 * r n)] at hgauss_hi
    have hscale := gaussian_scale_eq_cylAsymptoticTerm hd1 hn1 hnM (gapReal v + 2 * r n)
    have hA_pos : 0 < cylAsymptoticTerm (d + 1) n (M n) (admissibleLineLength (d + 1) k) := by
      rw [cylAsymptoticTerm_def]
      have := secondMomentCoeff_pos hnM; have := Nat.cast_pos (α := ℝ).mpr hnM
      have := Nat.cast_pos (α := ℝ).mpr hn1; positivity
    have hnum_le : ((2 * Real.pi) ^ (d + 1))⁻¹ * (∫ x in shiftCylinder (d + 1) v (r n),
          (∫ η, perfectCharKernel (d + 1) x η ∂uniformIccMeasure (M n)) ^ n).re ≤
        hi_fn n * cylAsymptoticTerm (d + 1) n (M n) (admissibleLineLength (d + 1) k) := by
      have h1 := mul_le_mul_of_nonneg_left
        (hre_le.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgauss_hi (by positivity))
          (by positivity : 0 ≤ 1 + δ n)))
        (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ (d + 1))⁻¹)
      refine h1.trans ?_
      have h_rhs : ((2 * Real.pi) ^ (d + 1))⁻¹ *
          ((1 + δ n) * ((d + 1 : ℝ) ^ n *
            (((d + 1 : ℝ) ^ (d + 1))⁻¹ * (Real.sqrt (d + 1 : ℝ) * (gapReal v + 2 * r n)) *
              (Real.sqrt (Real.pi / α)) ^ d))) =
          (1 + δ n) *
            cylAsymptoticTerm (d + 1) n (M n) ((gapReal v + 2 * r n) / Real.sqrt (d + 1 : ℝ)) := by
        rw [← hscale]; simp only [α]; ring
      rw [h_rhs]
      have h_lin : cylAsymptoticTerm (d + 1) n (M n)
          ((gapReal v + 2 * r n) / Real.sqrt (d + 1 : ℝ)) =
          (1 + 2 * r n / gapReal v) *
            cylAsymptoticTerm (d + 1) n (M n) (admissibleLineLength (d + 1) k) := by
        rw [← hL_eq]; simp only [cylAsymptoticTerm_def]
        field_simp [hgap_pos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < d + 1)).ne']
      rw [h_lin]; simp only [hi_fn]; ring_nf; exact le_rfl
    simpa only [cylAsymptoticTerm_def] using (div_le_iff₀ hA_pos).mpr hnum_le

/-- Per-cylinder central Gaussian asymptotic for admissible even zero-sum tuples when `2 ≤ ν` and
`M n → ∞`. -/
theorem tendsto_shiftCylinder_admissible {ν : ℕ} (hν : 2 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {k : Fin ν → ℤ} (hk : k ∈ admissibleEvenTuples ν) :
    Tendsto (fun n : ℕ ↦
      (((2 * Real.pi) ^ ν)⁻¹ *
        (∫ x in shiftCylinder ν (fun a ↦ (k a : ℝ) * Real.pi)
          (Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ))),
          (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)) ^ n).re) /
        (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) *
          (admissibleLineLength ν k /
            (2 * Real.pi *
              (2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n) * (n : ℝ)) ^
                (((ν : ℝ) - 1) / 2))))) atTop (𝓝 1) :=
  tendsto_shiftCylinder_admissible_of_eventually_one_le hν (hM.eventually_ge_atTop 1) hk

/-- Boundary-touching / non-admissible even zero-sum cylinders contribute `o(ν^n M^{-(ν - 1)}
n^{-(ν - 1)/2})` whenever `2 ≤ ν` and `1 ≤ M n` eventually. -/
theorem tendsto_shiftCylinder_not_admissible_zero_of_eventually_one_le {ν : ℕ} (hν : 2 ≤ ν)
    {M : ℕ → ℕ} (hM : ∀ᶠ n in atTop, 1 ≤ M n) {k : Fin ν → ℤ} (heven : ∀ a, Even (k a))
    (hsum : ∑ a, k a = 0) (hk : k ∉ admissibleEvenTuples ν) :
    Tendsto (fun n : ℕ ↦
      ‖∫ x in shiftCylinder ν (fun a ↦ (k a : ℝ) * Real.pi)
          (Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ))),
          (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)) ^ n‖ /
        (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) / (n : ℝ) ^ (((ν : ℝ) - 1) / 2)))
      atTop (𝓝 0) := by
  obtain ⟨d, rfl⟩ : ∃ d, ν = d + 1 := ⟨ν - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hd1 : 1 ≤ d := by omega
  have hgap_le : firstMomentGap (d + 1) k ≤ 0 := by
    by_contra hpos; push Not at hpos
    exact hk (mem_admissibleEvenTuples_iff.mpr ⟨heven, hsum, hpos⟩)
  let v : Fin (d + 1) → ℝ := fun a ↦ (k a : ℝ) * Real.pi
  have hv_sum : ∑ a : Fin (d + 1), v a = 0 := by
    have hkR : ∑ a : Fin (d + 1), (k a : ℝ) = 0 := by exact_mod_cast hsum
    simp only [v, ← Finset.sum_mul, hkR, zero_mul]
  have hgap_v_le : gapReal v ≤ 0 := by
    have hv_comm : v = fun a ↦ Real.pi * (k a : ℝ) := funext fun a ↦ mul_comm _ _
    rw [hv_comm, gapReal_mul_eq d Real.pi_pos]
    have hgapR : (firstMomentGap (d + 1) k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hgap_le
    rw [firstMomentGap_def] at hgapR; push_cast at hgapR; nlinarith [Real.pi_pos]
  let r : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ))
  let δ : ℕ → ℝ := fun n ↦
    2 * (1 / 6 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) *
      Real.exp (2 * (1 / 6 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)))
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 := tendsto_log_pow_three_div_sqrt_nat.const_mul (2 * (1 / 6 + 1 / 4 : ℝ))
    rw [mul_zero] at h1
    simpa [δ] using h1.mul ((Real.continuous_exp.tendsto 0).comp h1)
  have hr_lim : Tendsto r atTop (𝓝 0) := tendsto_centralRadius hM
  let C_const : ℝ := (2 * Real.pi) ^ d /
    (Real.sqrt (d + 1 : ℝ) * (2 * Real.pi * (d + 1 : ℝ) * (1 / 3)) ^ (((d + 1 : ℝ) - 1) / 2))
  have hup_lim : Tendsto (fun n : ℕ ↦ (1 + δ n) * (2 * r n) * C_const) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 1 + δ n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hδ_lim
    simpa using (h1.mul (hr_lim.const_mul 2)).mul_const C_const
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ ?_) ?_ hup_lim
  · exact div_nonneg (norm_nonneg _)
      (div_nonneg (div_nonneg (by positivity) (by positivity)) (by positivity))
  · filter_upwards [hM, eventually_ge_atTop 2,
      tendsto_log_div_sqrt_nat.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hnM hn2 hρ_half
    have hn1 : 1 ≤ n := by omega
    have hr0 : 0 ≤ r n := centralRadius_nonneg n (M n)
    let α : ℝ := secondMomentCoeff (M n) * (n : ℝ) * (M n : ℝ) ^ 2 / (2 * (d + 1 : ℝ))
    have hα_pos : 0 < α := by have := secondMomentCoeff_pos hnM; positivity
    have hdiff := norm_setIntegral_firstMoment_sub_gaussian_le (by omega : 1 ≤ d + 1) hnM heven
      hsum (measurableSet_shiftCylinder _ _ _)
      (shiftCylinder_subset_shiftCylinderClosed _ _ _) hρ_half
    have hcast : (↑(d + 1) : ℝ) = (d + 1 : ℝ) := by push_cast; rfl
    have hnorm_le : ‖∫ x in shiftCylinder (d + 1) v (r n),
          (∫ η, perfectCharKernel (d + 1) x η ∂uniformIccMeasure (M n)) ^ n‖ ≤
        (1 + δ n) * (((d + 1 : ℝ) ^ n) *
          ∫ x in shiftCylinderClosed (d + 1) v (r n),
            Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v a) ^ 2)) := by
      let G_open := (d + 1 : ℝ) ^ n * ∫ x in shiftCylinder (d + 1) v (r n),
        Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v a) ^ 2)
      have hG0 : 0 ≤ G_open := mul_nonneg (by positivity)
        (setIntegral_nonneg (measurableSet_shiftCylinder _ _ _) fun _ _ ↦ by positivity)
      have htri : ‖∫ x in shiftCylinder (d + 1) v (r n),
            (∫ η, perfectCharKernel (d + 1) x η ∂uniformIccMeasure (M n)) ^ n‖ ≤
          (1 + δ n) * G_open := by
        have h2 := norm_sub_norm_le
          (∫ x in shiftCylinder (d + 1) v (r n),
            (∫ η, perfectCharKernel (d + 1) x η ∂uniformIccMeasure (M n)) ^ n) (G_open : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg hG0] at h2
        simp only [G_open, α, v, r, δ, hcast] at hdiff h2 ⊢
        linarith
      refine htri.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity))
      refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ ↦ by positivity)
        (Filter.Eventually.of_forall (shiftCylinder_subset_shiftCylinderClosed _ _ _))
      exact (integrableOn_fourierCube_of_continuous (Real.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
          ((continuous_partDiffCoord _ a).sub continuous_const).pow 2)))).mono_set
        (shiftCylinderClosed_subset_fourierCube _ _ _)
    have hgauss_hi := setIntegral_shiftCylinderClosed_exp_le d hv_sum hα_pos hr0
    have hmax_le : max (gapReal v + 2 * r n) 0 ≤ 2 * r n :=
      max_le (by linarith) (by linarith)
    have hgauss_2r : ∫ x in shiftCylinderClosed (d + 1) v (r n),
          Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v a) ^ 2) ≤
        ((d + 1 : ℝ) ^ (d + 1))⁻¹ * (Real.sqrt (d + 1 : ℝ) * (2 * r n)) *
          (Real.sqrt (Real.pi / α)) ^ d :=
      hgauss_hi.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax_le (Real.sqrt_nonneg _))
          (by positivity)) (by positivity))
    have hscale := gaussian_scale_eq_cylAsymptoticTerm hd1 hn1 hnM (2 * r n)
    have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ (d + 1) := by positivity
    have hprod_le : ‖∫ x in shiftCylinder (d + 1) v (r n),
          (∫ η, perfectCharKernel (d + 1) x η ∂uniformIccMeasure (M n)) ^ n‖ ≤
        (2 * Real.pi) ^ (d + 1) * ((1 + δ n) *
          cylAsymptoticTerm (d + 1) n (M n) (2 * r n / Real.sqrt (d + 1 : ℝ))) := by
      have h1 := hnorm_le.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hgauss_2r (by positivity)) (by positivity : 0 ≤ 1 + δ n))
      refine h1.trans_eq ?_
      have h2 := congrArg ((2 * Real.pi) ^ (d + 1) * ·) hscale
      simp only [α] at h2 ⊢
      rw [← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul] at h2
      rw [h2]; ring
    let S_scale : ℝ := (((d + 1 : ℝ) ^ n / (M n : ℝ) ^ d) / (n : ℝ) ^ (((d + 1 : ℝ) - 1) / 2))
    have hS_pos : 0 < S_scale := by
      have := Nat.cast_pos (α := ℝ).mpr hnM; have := Nat.cast_pos (α := ℝ).mpr hn1
      positivity
    rw [show (((↑(d + 1) : ℝ) ^ n / (M n : ℝ) ^ (d + 1 - 1)) /
        (n : ℝ) ^ (((↑(d + 1) : ℝ) - 1) / 2)) = S_scale by
      simp only [S_scale, hcast, Nat.add_sub_cancel], div_le_iff₀ hS_pos]
    refine hprod_le.trans ?_
    have hc3 := one_third_le_secondMomentCoeff hnM
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hd_pos : (0 : ℝ) < d + 1 := by positivity
    have hexp_nn : 0 ≤ ((d + 1 : ℝ) - 1) / 2 := by
      have : (1 : ℝ) ≤ d + 1 := by exact_mod_cast (by omega : 1 ≤ d + 1)
      linarith
    have hrpow_ge : (2 * Real.pi * (d + 1 : ℝ) * (1 / 3)) ^ (((d + 1 : ℝ) - 1) / 2) *
          (n : ℝ) ^ (((d + 1 : ℝ) - 1) / 2) ≤
        (2 * Real.pi * (d + 1 : ℝ) * secondMomentCoeff (M n) * (n : ℝ)) ^
          (((d + 1 : ℝ) - 1) / 2) := by
      rw [← Real.mul_rpow (by positivity) hn_pos.le]
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc3 (by positivity)) hn_pos.le)
        hexp_nn
    have hcyl_le : (2 * Real.pi) ^ (d + 1) *
          cylAsymptoticTerm (d + 1) n (M n) (2 * r n / Real.sqrt (d + 1 : ℝ)) ≤
        (2 * r n) * C_const * S_scale := by
      rw [cylAsymptoticTerm_def, Nat.add_sub_cancel]
      simp only [hcast, C_const, S_scale, pow_succ (2 * Real.pi) d]
      have hden1 : (0 : ℝ) < (2 * Real.pi * (d + 1 : ℝ) * (1 / 3)) ^ (((d + 1 : ℝ) - 1) / 2) :=
        Real.rpow_pos_of_pos (by positivity) _
      have hden2 : (0 : ℝ) < (n : ℝ) ^ (((d + 1 : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hn_pos _
      have h_inv : (2 * Real.pi * (d + 1 : ℝ) * secondMomentCoeff (M n) * (n : ℝ))⁻¹ ^
            (((d + 1 : ℝ) - 1) / 2) ≤
          ((2 * Real.pi * (d + 1 : ℝ) * (1 / 3)) ^ (((d + 1 : ℝ) - 1) / 2) *
            (n : ℝ) ^ (((d + 1 : ℝ) - 1) / 2))⁻¹ := by
        rw [Real.inv_rpow (by have := secondMomentCoeff_pos hnM; positivity)]
        exact inv_anti₀ (mul_pos hden1 hden2) hrpow_ge
      calc
        ((2 * Real.pi) ^ d * (2 * Real.pi)) * (((d + 1 : ℝ) ^ n / (M n : ℝ) ^ d) *
            ((2 * r n / Real.sqrt (d + 1 : ℝ)) /
              (2 * Real.pi * (2 * Real.pi * (d + 1 : ℝ) * secondMomentCoeff (M n) * (n : ℝ)) ^
                (((d + 1 : ℝ) - 1) / 2))))
            = ((2 * r n) * ((2 * Real.pi) ^ d / Real.sqrt (d + 1 : ℝ)) *
                ((d + 1 : ℝ) ^ n / (M n : ℝ) ^ d)) *
              ((2 * Real.pi * (d + 1 : ℝ) * secondMomentCoeff (M n) * (n : ℝ)) ^
                (((d + 1 : ℝ) - 1) / 2))⁻¹ := by
              field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne']
        _ ≤ ((2 * r n) * ((2 * Real.pi) ^ d / Real.sqrt (d + 1 : ℝ)) *
              ((d + 1 : ℝ) ^ n / (M n : ℝ) ^ d)) *
            ((2 * Real.pi * (d + 1 : ℝ) * (1 / 3)) ^ (((d + 1 : ℝ) - 1) / 2) *
              (n : ℝ) ^ (((d + 1 : ℝ) - 1) / 2))⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rwa [Real.inv_rpow (by have := secondMomentCoeff_pos hnM; positivity)] at h_inv
        _ = (2 * r n) * ((2 * Real.pi) ^ d / (Real.sqrt (d + 1 : ℝ) *
              (2 * Real.pi * (d + 1 : ℝ) * (1 / 3)) ^ (((d + 1 : ℝ) - 1) / 2))) *
            (((d + 1 : ℝ) ^ n / (M n : ℝ) ^ d) / (n : ℝ) ^ (((d + 1 : ℝ) - 1) / 2)) := by
          field_simp [hden1.ne', hden2.ne', (Real.sqrt_pos.mpr hd_pos).ne']
    nlinarith [show 0 ≤ 1 + δ n by positivity]

/-- Boundary-touching / non-admissible even zero-sum cylinders contribute `o(ν^n M^{-(ν - 1)}
n^{-(ν - 1)/2})` whenever `2 ≤ ν` and `M n → ∞`. -/
theorem tendsto_shiftCylinder_not_admissible_zero {ν : ℕ} (hν : 2 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {k : Fin ν → ℤ} (heven : ∀ a, Even (k a))
    (hsum : ∑ a, k a = 0) (hk : k ∉ admissibleEvenTuples ν) :
    Tendsto (fun n : ℕ ↦
      ‖∫ x in shiftCylinder ν (fun a ↦ (k a : ℝ) * Real.pi)
          (Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ))),
          (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)) ^ n‖ /
        (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) / (n : ℝ) ^ (((ν : ℝ) - 1) / 2)))
      atTop (𝓝 0) :=
  tendsto_shiftCylinder_not_admissible_zero_of_eventually_one_le hν (hM.eventually_ge_atTop 1)
    heven hsum hk

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Central-union first-moment Gaussian asymptotic over `centralUnion ν n (M n)` when `2 ≤ ν` and
`1 ≤ M n` eventually. -/
theorem tendsto_centralUnion_div_firstMomentAsymptotic_of_eventually_one_le {ν : ℕ} (hν : 2 ≤ ν)
    {M : ℕ → ℕ} (hM : ∀ᶠ n in atTop, 1 ≤ M n) :
    Tendsto (fun n : ℕ ↦
      (((2 * Real.pi) ^ ν)⁻¹ *
        (∫ x in centralUnion ν n (M n),
          (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)) ^ n).re) /
        firstMomentAsymptotic ν n (M n)) atTop (𝓝 1) := by
  classical
  have hL_tot_pos : 0 < 2 * Real.pi * (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) := by
    have := Nat.cast_pos (α := ℝ).mpr (by omega : 0 < ν); positivity
  let term : (Fin ν → ℤ) → ℕ → ℝ := fun k n ↦
    (((2 * Real.pi) ^ ν)⁻¹ *
      (∫ x in shiftCylinder ν (fun a ↦ (k a : ℝ) * Real.pi)
        (Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ))),
        (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)) ^ n).re) /
      firstMomentAsymptotic ν n (M n)
  have hsum_lim : Tendsto (fun n ↦ ∑ k ∈ evenZeroSumBox ν, term k n) atTop (𝓝 1) := by
    have h_each : ∀ k ∈ evenZeroSumBox ν, Tendsto (term k) atTop
        (𝓝 (if k ∈ admissibleEvenTuples ν then
          admissibleLineLength ν k / (2 * Real.pi * (ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) else 0)) := by
      intro k hk_box
      split_ifs with hk_adm
      · have hadm := tendsto_shiftCylinder_admissible_of_eventually_one_le hν hM hk_adm
        have hconst := hadm.const_mul
          (admissibleLineLength ν k / (2 * Real.pi * (ν : ℝ) ^ ((ν : ℝ) - 3 / 2)))
        rw [mul_one] at hconst
        refine hconst.congr' ?_
        filter_upwards [hM, eventually_ge_atTop 1] with n hnM hn1
        simp only [term, firstMomentAsymptotic_def]
        have hν0 : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
        have hM0 : (0 : ℝ) < M n := Nat.cast_pos.mpr hnM
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hc0 : 0 < secondMomentCoeff (M n) := secondMomentCoeff_pos hnM
        have hL0 : 0 < admissibleLineLength ν k :=
          admissibleLineLength_pos_of_isAdmissibleEvenTuple (mem_admissibleEvenTuples_iff.mp hk_adm)
        field_simp [Real.pi_pos.ne', hν0.ne', hM0.ne', hL0.ne',
          (Real.rpow_pos_of_pos hν0 _).ne', (Real.rpow_pos_of_pos (by positivity) _).ne']
      · have hk_prop := mem_evenZeroSumBox_iff.mp hk_box
        have htouch := tendsto_shiftCylinder_not_admissible_zero_of_eventually_one_le hν hM
          hk_prop.2.1 hk_prop.2.2 hk_adm
        let K_const : ℝ := ((2 * Real.pi) ^ ν)⁻¹ *
          ((2 * Real.pi * (ν : ℝ) * 1) ^ (((ν : ℝ) - 1) / 2) / (ν : ℝ) ^ ((ν : ℝ) - 3 / 2))
        have htouch_K : Tendsto (fun n : ℕ ↦ K_const *
            (‖∫ x in shiftCylinder ν (fun a ↦ (k a : ℝ) * Real.pi)
                (Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ))),
                (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)) ^ n‖ /
              (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) / (n : ℝ) ^ (((ν : ℝ) - 1) / 2))))
            atTop (𝓝 0) := by
          simpa using htouch.const_mul K_const
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htouch_K)
        filter_upwards [hM, eventually_ge_atTop 1] with n hnM hn1
        have hA_pos := firstMomentAsymptotic_pos (ν := ν) (by omega) hn1 hnM
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hA_pos, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < ((2 * Real.pi) ^ ν)⁻¹)]
        have hre_le : |(∫ x in shiftCylinder ν (fun a ↦ (k a : ℝ) * Real.pi)
              (Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ))),
              (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)) ^ n).re| ≤
            ‖∫ x in shiftCylinder ν (fun a ↦ (k a : ℝ) * Real.pi)
              (Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ))),
              (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)) ^ n‖ :=
          Complex.abs_re_le_norm _
        have hν0 : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
        have hM0 : (0 : ℝ) < M n := Nat.cast_pos.mpr hnM
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hc_le : secondMomentCoeff (M n) ≤ 1 := secondMomentCoeff_le_one hnM
        have hexp_nn : 0 ≤ ((ν : ℝ) - 1) / 2 := by
          have : (1 : ℝ) ≤ ν := Nat.one_le_cast.mpr (by omega); linarith
        have hrpow_le : (2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n) * (n : ℝ)) ^
              (((ν : ℝ) - 1) / 2) ≤
            (2 * Real.pi * (ν : ℝ) * 1) ^ (((ν : ℝ) - 1) / 2) *
              (n : ℝ) ^ (((ν : ℝ) - 1) / 2) := by
          rw [← Real.mul_rpow (by positivity) hn0.le]
          exact Real.rpow_le_rpow (by have := secondMomentCoeff_pos hnM; positivity)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hc_le (by positivity)) hn0.le) hexp_nn
        have hinv_le : (firstMomentAsymptotic ν n (M n))⁻¹ ≤
            ((2 * Real.pi * (ν : ℝ) * 1) ^ (((ν : ℝ) - 1) / 2) /
                (ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) /
              (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) / (n : ℝ) ^ (((ν : ℝ) - 1) / 2)) := by
          rw [firstMomentAsymptotic_def]
          have hq_pos : 0 < (2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n) * (n : ℝ)) ^
              (((ν : ℝ) - 1) / 2) :=
            Real.rpow_pos_of_pos (by have := secondMomentCoeff_pos hnM; positivity) _
          have hν_rpow : 0 < (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) := Real.rpow_pos_of_pos hν0 _
          have hn_rpow : 0 < (n : ℝ) ^ (((ν : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hn0 _
          have h1 : (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) *
              ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2) /
                (2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n) * (n : ℝ)) ^
                  (((ν : ℝ) - 1) / 2)))⁻¹ =
              (2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n) * (n : ℝ)) ^
                  (((ν : ℝ) - 1) / 2) /
                (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) * (ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) := by
            field_simp [hν0.ne', hM0.ne', hq_pos.ne', hν_rpow.ne']
          have h2 : ((2 * Real.pi * (ν : ℝ) * 1) ^ (((ν : ℝ) - 1) / 2) /
                (ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) /
              (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) / (n : ℝ) ^ (((ν : ℝ) - 1) / 2)) =
              ((2 * Real.pi * (ν : ℝ) * 1) ^ (((ν : ℝ) - 1) / 2) *
                (n : ℝ) ^ (((ν : ℝ) - 1) / 2)) /
                (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) * (ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) := by
            field_simp [hν0.ne', hM0.ne', hν_rpow.ne', hn_rpow.ne']
          rw [h1, h2]
          exact div_le_div_of_nonneg_right hrpow_le (by positivity)
        rw [div_eq_mul_inv]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hre_le (by positivity)) hinv_le
          (inv_nonneg.mpr hA_pos.le) (by positivity)).trans_eq
          (by simp only [K_const]; ring)
    have ht := tendsto_sum_finset (evenZeroSumBox ν) h_each
    have hsum_val : ∑ k ∈ evenZeroSumBox ν,
        (if k ∈ admissibleEvenTuples ν then
          admissibleLineLength ν k / (2 * Real.pi * (ν : ℝ) ^ ((ν : ℝ) - 3 / 2))
        else 0) = 1 := by
      rw [← Finset.sum_filter,
        Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (admissibleEvenTuples_subset_evenZeroSumBox ν),
        ← Finset.sum_div, sum_admissibleLineLength (by omega), div_self hL_tot_pos.ne']
    rwa [hsum_val] at ht
  refine hsum_lim.congr' ?_
  have hr_lim := tendsto_centralRadius hM
  filter_upwards [hM, hr_lim.eventually (gt_mem_nhds Real.pi_pos)] with n hnM hr_pi
  have hr0 : 0 ≤ Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ)) :=
    centralRadius_nonneg n (M n)
  have hdisj : Set.PairwiseDisjoint (evenZeroSumBox ν : Set (Fin ν → ℤ))
      (fun k ↦ shiftCylinder ν (fun a ↦ (k a : ℝ) * Real.pi)
        (Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ)))) := by
    intro k₁ hk₁ k₂ hk₂ hne
    exact disjoint_shiftCylinder_even_mul_pi hne (mem_evenZeroSumBox_iff.mp hk₁).2.1
      (mem_evenZeroSumBox_iff.mp hk₂).2.1 hr0 hr_pi
  have hint : ∀ k ∈ evenZeroSumBox ν, IntegrableOn
      (fun x ↦ (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)) ^ n)
      (shiftCylinder ν (fun a ↦ (k a : ℝ) * Real.pi)
        (Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ)))) volume := fun k _ ↦
    (integrableOn_fourierCube_of_continuous
      ((continuous_integral_perfectCharKernel ν (M n)).pow n)).mono_set
      (shiftCylinder_subset_fourierCube _ _ _)
  rw [centralUnion_def, integral_biUnion_finset (evenZeroSumBox ν)
    (fun _ _ ↦ measurableSet_shiftCylinder _ _ _) hdisj hint,
    Complex.re_sum, Finset.mul_sum, Finset.sum_div]

/-- Central-union first-moment Gaussian asymptotic over `centralUnion ν n (M n)` when `2 ≤ ν` and
`M n → ∞`. -/
theorem tendsto_centralUnion_div_firstMomentAsymptotic {ν : ℕ} (hν : 2 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (((2 * Real.pi) ^ ν)⁻¹ *
        (∫ x in centralUnion ν n (M n),
          (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)) ^ n).re) /
        firstMomentAsymptotic ν n (M n)) atTop (𝓝 1) :=
  tendsto_centralUnion_div_firstMomentAsymptotic_of_eventually_one_le hν
    (hM.eventually_ge_atTop 1)

/-- Concrete witness at `ν = 3` and `M n = n + 1` showing that the normalized central-union
first-moment integral is asymptotic to `firstMomentAsymptotic 3 n (n + 1)`. -/
theorem tendsto_centralUnion_witness_three :
    Tendsto (fun n : ℕ ↦
      (((2 * Real.pi) ^ 3)⁻¹ *
        (∫ x in centralUnion 3 n (n + 1),
          (∫ η, perfectCharKernel 3 x η ∂uniformIccMeasure (n + 1)) ^ n).re) /
        firstMomentAsymptotic 3 n (n + 1)) atTop (𝓝 1) :=
  tendsto_centralUnion_div_firstMomentAsymptotic (by decide : 2 ≤ 3)
    (tendsto_add_atTop_nat 1)

end Papers.arxiv_2210_00656
