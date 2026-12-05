module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. V. Dovbush, "Schottky's theorem in
   $\mathbb{C}^n$", arXiv:2212.14579 (v1), https://arxiv.org/abs/2212.14579v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2212_14579.Defs
public import Papers.arxiv_2212_14579.UnitDiscSchottky

/-!
# Picard's Little Theorem, Liouville's Theorem, and the Fundamental Theorem of Algebra

Formalization of Theorem 0.6, Corollary 0.7, the range of `Complex.exp`,
and the deduction of the Fundamental Theorem of Algebra from Liouville's Theorem in
P. V. Dovbush, *"Schottky's theorem in $\mathbb{C}^n$"* (`arXiv:2212.14579v1`, lines 176–218):

1. `dyadic_sphericalDeriv_bound`: dyadic rescaled spherical-derivative estimate
   `‖deriv g z‖ / (1 + ‖g z‖ ^ 2) ≤ 2 ^ k * martySchottkyConst / (2 ^ (2 * k) - ‖z‖ ^ 2)`
   for entire functions `g : ℂ → ℂ` omitting `0` and `1` and `‖z‖ < 2 ^ k`.
2. `picard_little`, `picard_little_of_not_const`: Theorem 0.6, proving
   `(Set.range f)ᶜ.Subsingleton` for every non-constant entire function `f : ℂ → ℂ` by letting
   `k → ∞` in the dyadic spherical-derivative estimate.
3. `liouville_bounded_entire`: Corollary 0.7, deducing that every bounded entire function on `ℂ`
   is constant directly from `picard_little_of_not_const`.
4. `compl_range_exp_eq_singleton_zero`: `(Set.range Complex.exp)ᶜ = {0}`.
5. `exists_root_of_natDegree_pos_of_liouville`: the Fundamental Theorem of Algebra deduced from
   `liouville_bounded_entire`.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2212_14579

/-! ### Picard's Little Theorem and Liouville's Theorem via dyadic disc rescaling -/

section PicardAndLiouville

/-- **Dyadic Rescaled Spherical-Derivative Bound**: for any entire function `g : ℂ → ℂ` omitting
`0` and `1` everywhere on `ℂ`, any `z : ℂ`, and any `k : ℕ` with `‖z‖ < 2 ^ k`,
`‖deriv g z‖ / (1 + ‖g z‖ ^ 2) ≤ 2 ^ k * martySchottkyConst / (2 ^ (2 * k) - ‖z‖ ^ 2)`. -/
theorem dyadic_sphericalDeriv_bound {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (homit : ∀ w : ℂ, g w ≠ 0 ∧ g w ≠ 1) {z : ℂ} {k : ℕ} (hz : ‖z‖ < (2 : ℝ) ^ k) :
    ‖deriv g z‖ / (1 + ‖g z‖ ^ 2) ≤
      (2 : ℝ) ^ k * martySchottkyConst / ((2 : ℝ) ^ (2 * k) - ‖z‖ ^ 2) := by
  let R : ℝ := (2 : ℝ) ^ k
  have hR_pos : 0 < R := by positivity
  have hRc_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  let h : ℂ → ℂ := fun w ↦ g ((R : ℂ) * w)
  have hh_diff : DifferentiableOn ℂ h Complex.unitDisc :=
    (hg.comp (differentiable_id.const_mul (R : ℂ))).differentiableOn
  have hh_omit : ∀ w ∈ Complex.unitDisc, h w ≠ 0 ∧ h w ≠ 1 :=
    fun w _ ↦ homit ((R : ℂ) * w)
  let u : ℂ := z / (R : ℂ)
  have hu_norm : ‖u‖ = ‖z‖ / R := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
  have hu_mem : u ∈ Complex.unitDisc := by
    rw [Complex.mem_unitDisc_iff, hu_norm, div_lt_one hR_pos]
    exact hz
  have hmp := marty_poincare_unitDisc hh_diff hh_omit hu_mem
  have hhu : h u = g z := by
    dsimp [h, u]
    rw [mul_div_cancel₀ z hRc_ne]
  have hderiv_h : deriv h u = deriv g z * (R : ℂ) := by
    have hmul_der : HasDerivAt (fun w : ℂ ↦ (R : ℂ) * w) (R : ℂ) u := by
      simpa using (hasDerivAt_id u).const_mul (R : ℂ)
    have hg_der : HasDerivAt g (deriv g z) ((R : ℂ) * u) := by
      rw [mul_div_cancel₀ z hRc_ne]
      exact hg.differentiableAt.hasDerivAt
    exact (hg_der.comp u hmul_der).deriv
  have hnorm_deriv_h : ‖deriv h u‖ = R * ‖deriv g z‖ := by
    rw [hderiv_h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, mul_comm]
  have hR2_eq : (2 : ℝ) ^ (2 * k) = R ^ 2 := by
    dsimp [R]
    rw [mul_comm 2 k, pow_mul]
  have hdiff_pos : 0 < R ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [hhu, hnorm_deriv_h, hu_norm] at hmp
  rw [hR2_eq]
  have hlhs : R * ‖deriv g z‖ * (1 - (‖z‖ / R) ^ 2) / (1 + ‖g z‖ ^ 2) =
      (‖deriv g z‖ / (1 + ‖g z‖ ^ 2)) * ((R ^ 2 - ‖z‖ ^ 2) / R) := by
    field_simp [hR_pos.ne']
  rw [hlhs] at hmp
  rw [le_div_iff₀ hdiff_pos]
  have h := mul_le_mul_of_nonneg_right hmp hR_pos.le
  have hcancel : (R ^ 2 - ‖z‖ ^ 2) / R * R = R ^ 2 - ‖z‖ ^ 2 :=
    div_mul_cancel₀ _ hR_pos.ne'
  calc ‖deriv g z‖ / (1 + ‖g z‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2)
      = ‖deriv g z‖ / (1 + ‖g z‖ ^ 2) * ((R ^ 2 - ‖z‖ ^ 2) / R) * R := by
        rw [mul_assoc, hcancel]
    _ ≤ martySchottkyConst * R := h
    _ = R * martySchottkyConst := mul_comm _ _

/-- **Picard's Little Theorem (via dyadic unit-disc rescaling)**: the range of any non-constant
entire function `f : ℂ → ℂ` omits at most one complex number. -/
theorem picard_little {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z w : ℂ, f z ≠ f w) :
    (Set.range f)ᶜ.Subsingleton := by
  intro w₀ hw₀ w₁ hw₁
  by_contra hw_ne
  have hsub_ne : w₁ - w₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hw_ne)
  let g : ℂ → ℂ := fun z ↦ (f z - w₀) / (w₁ - w₀)
  have hg : Differentiable ℂ g := (hf.sub_const w₀).div_const (w₁ - w₀)
  have homit : ∀ z : ℂ, g z ≠ 0 ∧ g z ≠ 1 := by
    intro z
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · rw [div_eq_zero_iff, or_iff_left hsub_ne, sub_eq_zero] at h0
      exact hw₀ ⟨z, h0⟩
    · rw [div_eq_one_iff_eq hsub_ne, sub_left_inj] at h1
      exact hw₁ ⟨z, h1⟩
  have hfderiv_zero : ∀ z : ℂ, fderiv ℂ g z = 0 := by
    intro z
    rw [← norm_eq_zero, ← norm_deriv_eq_norm_fderiv]
    by_contra hder_ne
    have hder_pos : 0 < ‖deriv g z‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hder_ne)
    let s : ℝ := ‖deriv g z‖ / (1 + ‖g z‖ ^ 2)
    have hs_pos : 0 < s := by dsimp [s]; positivity
    let B : ℝ := max (2 * ‖z‖) (2 * martySchottkyConst / s)
    let k : ℕ := Nat.ceil B + 1
    let R : ℝ := (2 : ℝ) ^ k
    have hk_gt_B : B < (k : ℝ) := by
      calc B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
        _ < (k : ℝ) := by dsimp [k]; push_cast; linarith
    have hk_lt_R : (k : ℝ) < R := by
      dsimp [R]
      exact_mod_cast k.lt_two_pow_self
    have hB_lt_R : B < R := hk_gt_B.trans hk_lt_R
    have h2z_lt_R : 2 * ‖z‖ < R := (le_max_left _ _).trans_lt hB_lt_R
    have h2Ls_lt_R : 2 * martySchottkyConst / s < R := (le_max_right _ _).trans_lt hB_lt_R
    have hR_pos : 0 < R := by linarith [norm_nonneg z]
    have hz_lt_R : ‖z‖ < R := by linarith [norm_nonneg z]
    have hdyadic := dyadic_sphericalDeriv_bound hg homit hz_lt_R
    have hR2_eq : (2 : ℝ) ^ (2 * k) = R ^ 2 := by
      dsimp [R]
      rw [mul_comm 2 k, pow_mul]
    rw [hR2_eq] at hdyadic
    have hdenom_gt : R ^ 2 / 2 < R ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hbound1 : R * martySchottkyConst / (R ^ 2 - ‖z‖ ^ 2) ≤ 2 * martySchottkyConst / R := by
      have h1 : R * martySchottkyConst / (R ^ 2 - ‖z‖ ^ 2) ≤
          R * martySchottkyConst / (R ^ 2 / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hR_pos.le martySchottkyConst_nonneg)
          (by positivity) hdenom_gt.le
      have h2 : R * martySchottkyConst / (R ^ 2 / 2) = 2 * martySchottkyConst / R := by
        field_simp [hR_pos.ne']
      exact h1.trans_eq h2
    have hbound2 : 2 * martySchottkyConst / R < s := by
      rw [div_lt_iff₀ hR_pos]
      have h := (div_lt_iff₀ hs_pos).mp h2Ls_lt_R
      linarith
    have hs_le : s ≤ R * martySchottkyConst / (R ^ 2 - ‖z‖ ^ 2) := hdyadic
    linarith
  obtain ⟨z₁, z₂, hfz⟩ := hnc
  have hg_eq : g z₁ = g z₂ := is_const_of_fderiv_eq_zero hg hfderiv_zero z₁ z₂
  dsimp [g] at hg_eq
  rw [div_left_inj₀ hsub_ne, sub_left_inj] at hg_eq
  exact hfz hg_eq

/-- Variant of `picard_little` phrased with `¬ ∃ c : ℂ, ∀ z : ℂ, f z = c`. -/
theorem picard_little_of_not_const {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ¬ ∃ c : ℂ, ∀ z : ℂ, f z = c) :
    (Set.range f)ᶜ.Subsingleton := by
  refine picard_little hf ?_
  by_contra hall
  push Not at hall
  exact hnc ⟨f 0, fun z ↦ hall z 0⟩

/-- **Liouville's Theorem (as an immediate corollary of Picard's Little Theorem)**: every bounded
entire function `f : ℂ → ℂ` is constant. -/
theorem liouville_bounded_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hbdd : Bornology.IsBounded (Set.range f)) :
    ∃ c : ℂ, ∀ z : ℂ, f z = c := by
  by_contra hnc
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  let w₀ : ℂ := (M : ℂ)
  let w₁ : ℂ := ((M + 1 : ℝ) : ℂ)
  have hw₀ : w₀ ∈ (Set.range f)ᶜ := by
    rintro ⟨z, hz⟩
    have hle : ‖w₀‖ ≤ R := hR w₀ ⟨z, hz⟩
    have hnorm : ‖w₀‖ = M := by
      dsimp [w₀]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]
    dsimp [M] at hnorm
    linarith [le_max_left R 0]
  have hw₁ : w₁ ∈ (Set.range f)ᶜ := by
    rintro ⟨z, hz⟩
    have hle : ‖w₁‖ ≤ R := hR w₁ ⟨z, hz⟩
    have hnorm : ‖w₁‖ = M + 1 := by
      dsimp [w₁]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    dsimp [M] at hnorm
    linarith [le_max_left R 0]
  have heq : w₀ = w₁ := picard_little_of_not_const hf hnc hw₀ hw₁
  have hre : w₀.re = w₁.re := congrArg Complex.re heq
  simp [w₀, w₁] at hre

/-- The complex exponential `Complex.exp` omits unique complex value `0`:
`(Set.range Complex.exp)ᶜ = {0}`. -/
theorem compl_range_exp_eq_singleton_zero :
    (Set.range Complex.exp)ᶜ = {0} := by
  ext w
  simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_singleton_iff]
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · by_contra hw
    exact hnot ⟨Complex.log w, Complex.exp_log hw⟩
  · rintro rfl ⟨z, hz⟩
    exact Complex.exp_ne_zero z hz

private lemma differentiable_polynomial_eval (p : Polynomial ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ p.eval z) := by
  refine Polynomial.induction_on' p (fun p q hp hq ↦ ?_) (fun n a ↦ ?_)
  · convert hp.add hq using 1
    ext z
    exact Polynomial.eval_add
  · convert (differentiable_id.pow n).const_mul a using 1
    ext z
    exact Polynomial.eval_monomial

private lemma exists_radius_one_le_norm_eval {p : Polynomial ℂ} (hp : 0 < p.natDegree) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → 1 ≤ ‖p.eval z‖ := by
  have hp_ne : p ≠ 0 := by rintro rfl; simp at hp
  set d : ℕ := p.natDegree
  have hlc_pos : 0 < ‖p.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  let S : ℝ := ∑ i ∈ Finset.range d, ‖p.coeff i‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let R : ℝ := max 1 ((S + 1) / ‖p.leadingCoeff‖)
  refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hS_le : (S + 1) ≤ ‖p.leadingCoeff‖ * ‖z‖ := by
    have hmul := (div_le_iff₀ hlc_pos).mp ((le_max_right _ _).trans hz)
    linarith [mul_comm ‖z‖ ‖p.leadingCoeff‖]
  have heval_split : p.eval z =
      p.leadingCoeff * z ^ d + ∑ i ∈ Finset.range d, p.coeff i * z ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree, add_comm]
  have htail_le : ‖∑ i ∈ Finset.range d, p.coeff i * z ^ i‖ ≤ S * ‖z‖ ^ (d - 1) := by
    calc ‖∑ i ∈ Finset.range d, p.coeff i * z ^ i‖
        ≤ ∑ i ∈ Finset.range d, ‖p.coeff i * z ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range d, ‖p.coeff i‖ * ‖z‖ ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hz1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))) (norm_nonneg _)
      _ = S * ‖z‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  have hlead_eq : ‖p.leadingCoeff * z ^ d‖ = (‖p.leadingCoeff‖ * ‖z‖) * ‖z‖ ^ (d - 1) := by
    rw [norm_mul, norm_pow, mul_assoc, ← pow_succ', Nat.sub_add_cancel hp]
  have hpow_ge_one : 1 ≤ ‖z‖ ^ (d - 1) := one_le_pow₀ hz1
  have hmul_ge : (S + 1) * ‖z‖ ^ (d - 1) ≤ (‖p.leadingCoeff‖ * ‖z‖) * ‖z‖ ^ (d - 1) :=
    mul_le_mul_of_nonneg_right hS_le (by positivity)
  have htri : ‖p.leadingCoeff * z ^ d‖ ≤
      ‖p.eval z‖ + ‖∑ i ∈ Finset.range d, p.coeff i * z ^ i‖ := by
    have hsub : p.leadingCoeff * z ^ d =
        p.eval z - ∑ i ∈ Finset.range d, p.coeff i * z ^ i := by
      rw [heval_split, add_sub_cancel_right]
    rw [hsub]
    exact norm_sub_le _ _
  linarith

/-- **Fundamental Theorem of Algebra (via Liouville's Theorem)**: every non-constant complex
polynomial `p : Polynomial ℂ` (`0 < p.natDegree`) has a root in `ℂ`. -/
theorem exists_root_of_natDegree_pos_of_liouville {p : Polynomial ℂ} (hp : 0 < p.natDegree) :
    ∃ z : ℂ, p.IsRoot z := by
  by_contra hnoroot
  push Not at hnoroot
  have hne : ∀ z : ℂ, p.eval z ≠ 0 := fun z hz ↦ hnoroot z hz
  let f : ℂ → ℂ := fun z ↦ (p.eval z)⁻¹
  have hf_diff : Differentiable ℂ f := (differentiable_polynomial_eval p).inv hne
  obtain ⟨R, _, hR⟩ := exists_radius_one_le_norm_eval hp
  have hbdd_ball : Bornology.IsBounded (f '' Metric.closedBall (0 : ℂ) R) :=
    ((isCompact_closedBall (0 : ℂ) R).image hf_diff.continuous).isBounded
  have hbdd_range : Bornology.IsBounded (Set.range f) := by
    refine (hbdd_ball.union (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1))).subset ?_
    rintro _ ⟨z, rfl⟩
    by_cases hz : ‖z‖ ≤ R
    · exact Or.inl ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz, rfl⟩
    · refine Or.inr ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [f]
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (hR z (le_of_not_ge hz))
  obtain ⟨c, hc⟩ := liouville_bounded_entire hf_diff hbdd_range
  have hc_ne : c ≠ 0 := by
    rw [← hc 0]
    exact inv_ne_zero (hne 0)
  have heval_const : ∀ z : ℂ, p.eval z = c⁻¹ := fun z ↦ by
    have hcz : (p.eval z)⁻¹ = c := hc z
    rw [← hcz, inv_inv]
  have hq_zero : p - Polynomial.C c⁻¹ = 0 := by
    refine Polynomial.funext fun z ↦ ?_
    simp [Polynomial.eval_sub, Polynomial.eval_C, heval_const z]
  have hp_eq : p = Polynomial.C c⁻¹ := sub_eq_zero.mp hq_zero
  have hdeg : p.natDegree = 0 := by rw [hp_eq, Polynomial.natDegree_C]
  omega

/-- Every non-constant complex polynomial `p : Polynomial ℂ` (`0 < p.natDegree`) has full range
`Set.range (fun z : ℂ ↦ p.eval z) = Set.univ` (`arXiv:2212.14579v1`, line 214). -/
theorem range_polynomial_eval_eq_univ_of_natDegree_pos {p : Polynomial ℂ} (hp : 0 < p.natDegree) :
    Set.range (fun z : ℂ ↦ p.eval z) = Set.univ := by
  refine Set.eq_univ_of_forall fun w ↦ ?_
  have hdeg : 0 < (p - Polynomial.C w).natDegree := by
    have hlt : (Polynomial.C w).natDegree < p.natDegree := by
      simpa [Polynomial.natDegree_C] using hp
    rwa [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt]
  obtain ⟨z, hz⟩ := exists_root_of_natDegree_pos_of_liouville hdeg
  exact ⟨z, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hz)⟩

end PicardAndLiouville

end Papers.arxiv_2212_14579
