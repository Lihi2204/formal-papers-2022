module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Bisecting horn angles",
   arXiv:2206.09499 (v1), https://arxiv.org/abs/2206.09499, DOI:
   https://doi.org/10.1080/07468342.2020.1700745. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09499.ConformalBisection.SchwarzReflection

/-!
# Uniqueness of Conformal Bisectors and Conformal `n`-Section

This module formalizes geometric uniqueness of conformal bisectors among all affine lines and
Euclidean circles, together with conformal `n`-section of horn angles, from Section 3 (,
lines 218–220) of Sergiy Koshkin's *Bisecting horn angles* (`arXiv:2206.09499`) on
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms:

- **Geometric uniqueness**: bidirectional characterization among all affine lines
  (`lineReflection_maps_genCircle_iff_eq`) and among all Euclidean circles
  (`inversion_maps_genCircle_iff_eq`).
- **Conformal `n`-section**: `conformalNSectionCurvature`, `conformalNSection_isConformalBisector`,
  and rational radius/curvature formulas (`conformalNSection_lineCircle_radius`,
  `conformalNSection_sameSide_radius`, `conformalNSection_oppSide_radius`,
  `conformalNSectionCurvature_two_eq`, `conformalTrisection_radii`).

## Source correspondence

- `main.tex` (`arXiv:2206.09499`), Section 3:
  - Geometric uniqueness of conformal bisectors (, lines 218–219):
    `lineReflection_maps_genCircle_iff_eq`, `inversion_maps_genCircle_iff_eq`.
  - Conformal `n`-section (`main.tex` line 220): `conformalNSectionCurvature`,
    `conformalNSection_isConformalBisector`, `conformalNSection_lineCircle_radius`,
    `conformalNSection_sameSide_radius`, `conformalNSection_oppSide_radius`,
    `conformalNSectionCurvature_two_eq`, `conformalTrisection_radii`.
-/

public section

namespace Papers.arxiv_2206_09499

open AffineSubspace EuclideanGeometry Set
open scoped Real InnerProductSpace EuclideanSpace

private lemma inner_rot90_self_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ⟪rot90 u, rot90 u⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow]

private lemma coord_frame_props {V u P : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (x y : ℝ)
    (hP : P - V = x • u + y • rot90 u) :
    ⟪P - V, u⟫_ℝ = x ∧ ⟪P - V, rot90 u⟫_ℝ = y ∧ ‖P - V‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hn2 : ⟪rot90 u, rot90 u⟫_ℝ = 1 := inner_rot90_self_of_norm_eq_one hu
  have hx : ⟪P - V, u⟫_ℝ = x := by
    rw [hP, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu2, inner_rot90_self]
    ring
  have hy : ⟪P - V, rot90 u⟫_ℝ = y := by
    rw [hP, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_rot90, hn2]
    ring
  exact ⟨hx, hy, by rw [norm_sq_eq_inner_sq_add_inner_rot90_sq hu, hx, hy]⟩

private noncomputable def genCircleRatParam (V u : EuclideanSpace ℝ (Fin 2)) (κ t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  V + (2 * t / (1 + κ ^ 2 * t ^ 2)) • u + (2 * κ * t ^ 2 / (1 + κ ^ 2 * t ^ 2)) • rot90 u

private lemma genCircleRatParam_props {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (κ t : ℝ) :
    let d := 1 + κ ^ 2 * t ^ 2
    ⟪genCircleRatParam V u κ t - V, u⟫_ℝ = 2 * t / d ∧
      ⟪genCircleRatParam V u κ t - V, rot90 u⟫_ℝ = 2 * κ * t ^ 2 / d ∧
      ‖genCircleRatParam V u κ t - V‖ ^ 2 = 4 * t ^ 2 / d ∧
      genCircleRatParam V u κ t ∈ genCircle V u κ := by
  intro d; have hd : d ≠ 0 := by positivity
  obtain ⟨hPu, hPn, hnorm_raw⟩ :=
    coord_frame_props (P := genCircleRatParam V u κ t) hu (2 * t / d) (2 * κ * t ^ 2 / d)
      (by simp only [genCircleRatParam, d]; module)
  have hnorm : ‖genCircleRatParam V u κ t - V‖ ^ 2 = 4 * t ^ 2 / d := by
    rw [hnorm_raw]; dsimp only [d] at hd ⊢; field_simp [hd]; ring
  refine ⟨hPu, hPn, hnorm, ?_⟩
  rw [mem_genCircle_iff, hnorm, hPn]; dsimp only [d] at hd ⊢; field_simp [hd]; ring

private lemma genCircle_inter_eq_singleton {V u P : EuclideanSpace ℝ (Fin 2)} {κ₁ κ₂ : ℝ}
    (hκ : κ₁ ≠ κ₂) (h1 : P ∈ genCircle V u κ₁) (h2 : P ∈ genCircle V u κ₂) : P = V := by
  rw [mem_genCircle_iff] at h1 h2
  have hnorm : ‖P - V‖ = 0 := eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp (by linarith : (κ₁ - κ₂) * ‖P - V‖ ^ 2 = 0)).resolve_left (sub_ne_zero.mpr hκ))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private lemma exists_two_ratParam_ne {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (κ : ℝ) (O' : EuclideanSpace ℝ (Fin 2)) :
    ∃ t₁ t₂ : ℝ, t₁ ≠ 0 ∧ t₂ ≠ 0 ∧ t₁ ≠ t₂ ∧
      genCircleRatParam V u κ t₁ ≠ O' ∧ genCircleRatParam V u κ t₂ ≠ O' := by
  have hinj : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
      genCircleRatParam V u κ a = genCircleRatParam V u κ b → a = b := fun a b ha hb hEq ↦ by
    obtain ⟨hPa, _, hna, _⟩ := genCircleRatParam_props hu κ a
    obtain ⟨hPb, _, hnb, _⟩ := genCircleRatParam_props hu κ b
    have hd1 : 1 + κ ^ 2 * a ^ 2 ≠ 0 := by positivity
    have hd2 : 1 + κ ^ 2 * b ^ 2 ≠ 0 := by positivity
    have h1 := (div_eq_div_iff hd1 hd2).mp (by rw [← hna, ← hnb, hEq])
    have h2 := (div_eq_div_iff hd1 hd2).mp (by rw [← hPa, ← hPb, hEq])
    have h3 : 4 * b * (1 + κ ^ 2 * a ^ 2) * (a - b) = 0 := by
      have hmul := congrArg (2 * a * ·) h2; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (by positivity))
  by_cases h1 : genCircleRatParam V u κ 1 = O'
  · refine ⟨2, 3, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro h2; have := hinj 2 1 (by norm_num) one_ne_zero (h2.trans h1.symm); norm_num at this
    · intro h3; have := hinj 3 1 (by norm_num) one_ne_zero (h3.trans h1.symm); norm_num at this
  · by_cases h2 : genCircleRatParam V u κ 2 = O'
    · refine ⟨1, 3, one_ne_zero, by norm_num, by norm_num, h1, ?_⟩
      intro h3; have := hinj 3 2 (by norm_num) (by norm_num) (h3.trans h2.symm); norm_num at this
    · exact ⟨1, 2, one_ne_zero, by norm_num, by norm_num, h1, h2⟩

private lemma inversion_genCircle_algebra {κ₂ R' a b x y d_sq : ℝ}
    (hab : a ^ 2 + b ^ 2 = R' ^ 2) (hd_sq : d_sq = (x - a) ^ 2 + (y - b) ^ 2)
    (h1 : κ₂ * (d_sq * a + R' ^ 2 * (x - a)) ^ 2 -
      2 * d_sq * (d_sq * b + R' ^ 2 * (y - b)) +
      κ₂ * (d_sq * b + R' ^ 2 * (y - b)) ^ 2 = 0) :
    d_sq * (κ₂ * R' ^ 2 * (x ^ 2 + y ^ 2) -
      2 * (b * (x ^ 2 + y ^ 2) - 2 * a * b * x + (R' ^ 2 - 2 * b ^ 2) * y)) = 0 := by
  rw [hd_sq, ← hab] at h1 ⊢; linear_combination h1

private lemma inversion_center_ne_vertex {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {R' κ₁ κ₂ : ℝ} (hR' : 0 < R') (hκ : κ₁ ≠ κ₂)
    (h : ∀ P, P ≠ V →
      (P ∈ genCircle V u κ₁ ↔ EuclideanGeometry.inversion V R' P ∈ genCircle V u κ₂)) :
    False := by
  have hrat_zero : ∀ t : ℝ, t ≠ 0 →
      κ₂ * R' ^ 2 * (1 + κ₁ ^ 2 * t ^ 2) - 4 * κ₁ * t ^ 2 = 0 := fun t ht ↦ by
    set P := genCircleRatParam V u κ₁ t
    obtain ⟨hPu, hPn, hPnorm, hPmem⟩ := genCircleRatParam_props hu κ₁ t
    set d : ℝ := 1 + κ₁ ^ 2 * t ^ 2
    have hd : d ≠ 0 := by positivity
    have hPV : P ≠ V := fun hEq ↦ by
      have hinner := congrArg (fun Q ↦ ⟪Q - V, u⟫_ℝ) hEq
      rw [hPu, sub_self, inner_zero_left] at hinner
      exact (div_ne_zero (mul_ne_zero two_ne_zero ht) hd) hinner
    have hP'2 : EuclideanGeometry.inversion V R' P ∈ genCircle V u κ₂ := (h P hPV).mp hPmem
    have hdist_sq : dist P V ^ 2 = 4 * t ^ 2 / d := by rw [dist_eq_norm, hPnorm]
    set α : ℝ := (R' / dist P V) ^ 2
    have hα_val : α = R' ^ 2 * d / (4 * t ^ 2) := by
      simp only [α, div_pow, hdist_sq]; field_simp [hd, ht]
    have hinv_sub : EuclideanGeometry.inversion V R' P - V = α • (P - V) := by
      simp only [EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add, α]; module
    rw [mem_genCircle_iff, hinv_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, hPnorm, hPn, hα_val] at hP'2
    have hmul := congrArg (fun z ↦ (4 * t ^ 2 * d) * z) hP'2
    dsimp only [d] at hd hmul ⊢; field_simp [hd, pow_ne_zero 2 ht] at hmul
    exact (mul_eq_zero.mp (by linear_combination hmul :
      R' ^ 2 * (κ₂ * R' ^ 2 * (1 + κ₁ ^ 2 * t ^ 2) - 4 * κ₁ * t ^ 2) = 0)).resolve_left
      (pow_ne_zero 2 hR'.ne')
  have heq1 := hrat_zero 1 one_ne_zero
  have heq2 := hrat_zero 2 (by norm_num)
  have hκ₂ : κ₂ = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp (by linarith : (-3) * κ₂ * R' ^ 2 = 0)).resolve_right
      (pow_ne_zero 2 hR'.ne'))).resolve_left (by norm_num)
  rw [hκ₂] at heq1; apply hκ; linarith

/-- **Geometric uniqueness of line conformal bisectors (`main.tex` line 218)**: among all
affine lines in `EuclideanSpace ℝ (Fin 2)`, orthogonal reflection across `affineLine P₀ w`
maps `genCircle V u κ₁` onto `genCircle V u κ₂` (`κ₁ ≠ κ₂`) if and only if
`affineLine P₀ w = affineLine V u` and `κ₁ + κ₂ = 0`. -/
theorem lineReflection_maps_genCircle_iff_eq {V u P₀ w : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {κ₁ κ₂ : ℝ} (hκ : κ₁ ≠ κ₂) :
    (∀ P, P ∈ genCircle V u κ₁ ↔ lineReflection P₀ w P ∈ genCircle V u κ₂) ↔
      affineLine P₀ w = affineLine V u ∧ κ₁ + κ₂ = 0 := by
  constructor
  · intro h
    set m := rot90 w
    set n := rot90 u
    have hm : ⟪m, m⟫_ℝ = 1 := inner_rot90_self_of_norm_eq_one hw
    have hV_aff : V ∈ affineLine P₀ w := by
      set V' := lineReflection P₀ w V
      have hV'2 : V' ∈ genCircle V u κ₂ := (h V).mp (self_mem_genCircle V u κ₁)
      have hV'1 : V' ∈ genCircle V u κ₁ := (h V').mpr (by
        dsimp only [V']; rw [lineReflection_involutive hw V]; exact self_mem_genCircle V u κ₂)
      have hV'V : V' = V := genCircle_inter_eq_singleton hκ hV'1 hV'2
      rw [mem_affineLine_iff_inner_rot90 hw]
      have hsub : (2 * ⟪V - P₀, m⟫_ℝ) • m = 0 := by
        have h1 : V - (2 * ⟪V - P₀, m⟫_ℝ) • m = V :=
          (lineReflection_eq_sub_rot90 hw V).symm.trans hV'V
        rw [show (2 * ⟪V - P₀, m⟫_ℝ) • m = V - (V - (2 * ⟪V - P₀, m⟫_ℝ) • m) by abel, h1, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | hm0
      · linarith
      · exfalso; have : ⟪m, m⟫_ℝ = 0 := by rw [hm0, inner_zero_left]
        linarith
    have hinner_P₀ : ∀ P, ⟪P - P₀, m⟫_ℝ = ⟪P - V, m⟫_ℝ := fun P ↦ by
      have hVP₀ : ⟪V - P₀, m⟫_ℝ = 0 := (mem_affineLine_iff_inner_rot90 hw).mp hV_aff
      rw [show P - P₀ = (P - V) + (V - P₀) by abel, inner_add_left, hVP₀, add_zero]
    set c : ℝ := ⟪m, u⟫_ℝ
    set s : ℝ := ⟪m, n⟫_ℝ
    have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
      have h1 := norm_sq_eq_inner_sq_add_inner_rot90_sq hu m
      rw [norm_rot90, hw, one_pow] at h1; exact h1.symm
    have hlin : ∀ t : ℝ, t ≠ 0 → ((κ₂ - κ₁) + 2 * s ^ 2 * κ₁) * t + 2 * c * s = 0 := fun t ht ↦ by
      set P := genCircleRatParam V u κ₁ t
      obtain ⟨hPu, hPn, hPnorm, hPmem⟩ := genCircleRatParam_props hu κ₁ t
      have hP2 : lineReflection V w P ∈ genCircle V u κ₂ := by
        have hrefl : lineReflection P₀ w P = lineReflection V w P := by
          rw [lineReflection_eq_sub_rot90 hw, lineReflection_eq_sub_rot90 hw, hinner_P₀ P]
        rw [← hrefl]; exact (h P).mp hPmem
      set d : ℝ := 1 + κ₁ ^ 2 * t ^ 2
      have hd : d ≠ 0 := by positivity
      have hPm : ⟪P - V, m⟫_ℝ = c * (2 * t / d) + s * (2 * κ₁ * t ^ 2 / d) := by
        have hm_eq := (eq_inner_smul_add_rot90_of_norm_eq_one hu (rot90 w)).symm
        dsimp only [m]; conv_lhs => rw [← hm_eq]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hPu, hPn]
      have hP'norm : ‖lineReflection V w P - V‖ ^ 2 = 4 * t ^ 2 / d := by
        have hVfix := lineReflection_of_mem_affineLine hw (self_mem_affineLine V w)
        have hdist := dist_lineReflection (V := V) hw P V
        rw [hVfix, dist_eq_norm, dist_eq_norm] at hdist; rw [hdist, hPnorm]
      have hP'n : ⟪lineReflection V w P - V, n⟫_ℝ =
          2 * κ₁ * t ^ 2 / d - 2 * s * (c * (2 * t / d) + s * (2 * κ₁ * t ^ 2 / d)) := by
        rw [lineReflection_eq_sub_rot90 hw,
          show P - (2 * ⟪P - V, m⟫_ℝ) • m - V = (P - V) - (2 * ⟪P - V, m⟫_ℝ) • m by abel,
          inner_sub_left, real_inner_smul_left, hPn, hPm, show ⟪m, n⟫_ℝ = s from rfl]; ring
      rw [mem_genCircle_iff, hP'norm, hP'n] at hP2
      have hmul := congrArg (fun z ↦ d * z) hP2
      dsimp only [d] at hd hmul; field_simp [hd] at hmul
      exact (mul_eq_zero.mp (by linear_combination hmul :
        4 * t * (((κ₂ - κ₁) + 2 * s ^ 2 * κ₁) * t + 2 * c * s) = 0)).resolve_left
        (mul_ne_zero (by norm_num) ht)
    have heq1 := hlin 1 one_ne_zero
    have heq2 := hlin 2 (by norm_num)
    have h2cs : 2 * c * s = 0 := by linarith
    have hslope : (κ₂ - κ₁) + 2 * s ^ 2 * κ₁ = 0 := by linarith
    have hs_ne : s ≠ 0 := fun hs0 ↦ hκ (by rw [hs0] at hslope; linarith)
    have hc0 : c = 0 := (mul_eq_zero.mp (by linarith : c * s = 0)).resolve_right hs_ne
    have hs_sq : s ^ 2 = 1 := by rw [hc0] at hcs_sq; linarith
    refine ⟨?_, by rw [hs_sq] at hslope; linarith⟩
    ext P
    rw [mem_affineLine_iff_inner_rot90 hw, mem_affineLine_iff_inner_rot90 hu]
    change ⟪P - P₀, m⟫_ℝ = 0 ↔ ⟪P - V, n⟫_ℝ = 0
    rw [hinner_P₀ P]
    have hm_eq := (eq_inner_smul_add_rot90_of_norm_eq_one hu (rot90 w)).symm
    dsimp only [m]; conv_lhs => rw [← hm_eq]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      show ⟪rot90 w, u⟫_ℝ = c from rfl, show ⟪rot90 w, rot90 u⟫_ℝ = s from rfl,
      hc0, zero_mul, zero_add]
    exact mul_eq_zero_iff_left hs_ne
  · rintro ⟨haff, hsum⟩
    have hP₀_mem : P₀ ∈ affineLine V u := haff ▸ self_mem_affineLine P₀ w
    have hP₀w_mem : P₀ + w ∈ affineLine V u :=
      haff ▸ mem_affineLine_iff_exists_smul.mpr ⟨1, by simp⟩
    have hP₀V : ⟪P₀ - V, rot90 u⟫_ℝ = 0 := (mem_affineLine_iff_inner_rot90 hu).mp hP₀_mem
    have hw_rot : ⟪w, rot90 u⟫_ℝ = 0 := by
      have h1 := (mem_affineLine_iff_inner_rot90 hu).mp hP₀w_mem
      rw [show P₀ + w - V = w + (P₀ - V) by abel, inner_add_left, hP₀V, add_zero] at h1
      exact h1
    set c : ℝ := ⟪w, u⟫_ℝ
    have hw_eq : w = c • u := by
      have h1 := eq_inner_smul_add_rot90_of_norm_eq_one hu w
      rw [hw_rot, zero_smul, add_zero] at h1; exact h1
    have hc_sq : c ^ 2 = 1 := by
      have h1 : ‖c • u‖ ^ 2 = 1 ^ 2 := by rw [← hw_eq, hw]
      rw [norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs] at h1; linarith
    have hrot_w : rot90 w = c • rot90 u := by rw [hw_eq, rot90_smul]
    intro P
    have hrefl_eq : lineReflection P₀ w P = lineReflection V u P := by
      rw [lineReflection_eq_sub_rot90 hw, lineReflection_eq_sub_rot90 hu, hrot_w]
      have hinner : ⟪P - P₀, c • rot90 u⟫_ℝ = c * ⟪P - V, rot90 u⟫_ℝ := by
        rw [show P - P₀ = (P - V) - (P₀ - V) by abel, inner_sub_left,
          real_inner_smul_right, real_inner_smul_right, hP₀V]; ring
      rw [hinner, smul_smul, show 2 * (c * ⟪P - V, rot90 u⟫_ℝ) * c =
        c ^ 2 * (2 * ⟪P - V, rot90 u⟫_ℝ) by ring, hc_sq, one_mul]
    rw [hrefl_eq, show κ₂ = 2 * 0 - κ₁ by linarith]
    have hmap := genCircleReflection_maps_genCircle_iff (V := V) hu 0 κ₁ P (fun h ↦ (h rfl).elim)
    rw [genCircleReflection_zero] at hmap
    exact hmap.symm

/-- **Geometric uniqueness of circle conformal bisectors (`main.tex` line 218)**: among all
circles `Sphere.mk O' R'` (`0 < R'`) in `EuclideanSpace ℝ (Fin 2)`, circle inversion across
`Sphere.mk O' R'` maps `genCircle V u κ₁` onto `genCircle V u κ₂` (`κ₁ ≠ κ₂`) if and only if
`Sphere.mk O' R'` passes through `V`, is tangent to `affineLine V u` at `V`, `κ₁ + κ₂ ≠ 0`,
center `O' = V + ((κ₁ + κ₂) / 2)⁻¹ • rot90 u`, and radius `R' = |((κ₁ + κ₂) / 2)⁻¹|`. -/
theorem inversion_maps_genCircle_iff_eq {V u O' : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {R' κ₁ κ₂ : ℝ} (hR' : 0 < R') (hκ : κ₁ ≠ κ₂) :
    (∀ P, P ≠ O' →
      (P ∈ genCircle V u κ₁ ↔ EuclideanGeometry.inversion O' R' P ∈ genCircle V u κ₂)) ↔
      V ∈ Sphere.mk O' R' ∧
        (Sphere.mk O' R').IsTangentAt V (affineLine V u) ∧
        κ₁ + κ₂ ≠ 0 ∧
        O' = V + ((κ₁ + κ₂) / 2)⁻¹ • rot90 u ∧
        R' = |((κ₁ + κ₂) / 2)⁻¹| := by
  constructor
  · intro h
    set n := rot90 u
    have hO'V : O' ≠ V := fun hEq ↦ inversion_center_ne_vertex hu hR' hκ (hEq ▸ h)
    have hV_sph : V ∈ Sphere.mk O' R' := by
      set V' := EuclideanGeometry.inversion O' R' V
      have hV'2 : V' ∈ genCircle V u κ₂ := (h V hO'V.symm).mp (self_mem_genCircle V u κ₁)
      have hV'O' : V' ≠ O' := by
        dsimp only [V']; rw [ne_eq, EuclideanGeometry.inversion_eq_center hR'.ne']; exact hO'V.symm
      have hV'1 : V' ∈ genCircle V u κ₁ := (h V' hV'O').mpr (by
        dsimp only [V']; rw [EuclideanGeometry.inversion_involutive O' hR'.ne' V]
        exact self_mem_genCircle V u κ₂)
      have hV'V : V' = V := genCircle_inter_eq_singleton hκ hV'1 hV'2
      have hscal_smul : ((R' / dist V O') ^ 2 - 1) • (V - O') = 0 := by
        have h1 : (R' / dist V O') ^ 2 • (V - O') = V - O' := eq_sub_of_add_eq hV'V
        rw [sub_smul, one_smul, h1, sub_self]
      have hratio : (R' / dist V O') ^ 2 = 1 :=
        sub_eq_zero.mp ((smul_eq_zero.mp hscal_smul).resolve_right (sub_ne_zero.mpr hO'V.symm))
      rw [div_pow] at hratio
      rw [EuclideanGeometry.mem_sphere]
      exact (sq_eq_sq₀ dist_nonneg hR'.le).mp
        ((div_eq_one_iff_eq (pow_ne_zero 2 (dist_ne_zero.mpr hO'V.symm))).mp hratio).symm
    set a : ℝ := ⟪O' - V, u⟫_ℝ
    set b : ℝ := ⟪O' - V, n⟫_ℝ
    have hO'V_eq : O' - V = a • u + b • n := eq_inner_smul_add_rot90_of_norm_eq_one hu (O' - V)
    have hab_sq : a ^ 2 + b ^ 2 = R' ^ 2 := by
      have h1 := norm_sq_eq_inner_sq_add_inner_rot90_sq hu (O' - V)
      have hdist : dist V O' = R' := EuclideanGeometry.mem_sphere.mp hV_sph
      rw [dist_comm, dist_eq_norm] at hdist; rw [hdist] at h1; exact h1.symm
    have hlin : ∀ t : ℝ, t ≠ 0 → genCircleRatParam V u κ₁ t ≠ O' →
        ((κ₂ - κ₁) * R' ^ 2 - 2 * b + 2 * b ^ 2 * κ₁) * t + 2 * a * b = 0 := fun t ht hPtO' ↦ by
      set P := genCircleRatParam V u κ₁ t
      obtain ⟨_, _, _, hPmem⟩ := genCircleRatParam_props hu κ₁ t
      have hP'2 : EuclideanGeometry.inversion O' R' P ∈ genCircle V u κ₂ := (h P hPtO').mp hPmem
      set d : ℝ := 1 + κ₁ ^ 2 * t ^ 2
      have hd : d ≠ 0 := by positivity
      set x : ℝ := 2 * t / d
      set y : ℝ := 2 * κ₁ * t ^ 2 / d
      have hPO'_decomp : P - O' = (x - a) • u + (y - b) • rot90 u := by
        rw [show P - O' = (P - V) - (O' - V) by abel, hO'V_eq]
        simp only [P, genCircleRatParam, x, y, d, n]; module
      obtain ⟨_, _, hPO'norm⟩ := coord_frame_props (V := O') hu (x - a) (y - b) hPO'_decomp
      set d_sq : ℝ := dist P O' ^ 2
      have hd_sq_val : d_sq = (x - a) ^ 2 + (y - b) ^ 2 := by
        dsimp only [d_sq]; rw [dist_eq_norm, hPO'norm]
      have hd_sq_pos : 0 < d_sq := sq_pos_of_pos (dist_pos.mpr hPtO')
      set α : ℝ := R' ^ 2 / d_sq
      have hP'V_decomp : EuclideanGeometry.inversion O' R' P - V =
          (a + α * (x - a)) • u + (b + α * (y - b)) • rot90 u := by
        simp only [EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add]
        rw [show (R' / dist P O') ^ 2 • (P - O') + O' - V =
            (R' / dist P O') ^ 2 • (P - O') + (O' - V) by abel,
          div_pow, hPO'_decomp, hO'V_eq]; dsimp only [α, n]; module
      obtain ⟨_, hP'n, hP'norm⟩ :=
        coord_frame_props (V := V) hu (a + α * (x - a)) (b + α * (y - b)) hP'V_decomp
      rw [mem_genCircle_iff, hP'norm, hP'n] at hP'2
      have hcleared1 : κ₂ * (d_sq * a + R' ^ 2 * (x - a)) ^ 2 -
          2 * d_sq * (d_sq * b + R' ^ 2 * (y - b)) +
          κ₂ * (d_sq * b + R' ^ 2 * (y - b)) ^ 2 = 0 := by
        have hmul := congrArg (fun z ↦ d_sq ^ 2 * z) hP'2
        dsimp only [α] at hmul; field_simp [hd_sq_pos.ne'] at hmul; linarith
      have hxy_eq := (mul_eq_zero.mp
        (inversion_genCircle_algebra hab_sq hd_sq_val hcleared1)).resolve_left hd_sq_pos.ne'
      rw [show x ^ 2 + y ^ 2 = 4 * t ^ 2 / d by
        dsimp only [x, y, d] at hd ⊢; field_simp [hd]; ring] at hxy_eq
      dsimp only [x, y] at hxy_eq
      have hmul := congrArg (fun z ↦ d * z) hxy_eq
      dsimp only [d] at hd hmul; field_simp [hd] at hmul
      exact (mul_eq_zero.mp (by linear_combination hmul :
        4 * t * (((κ₂ - κ₁) * R' ^ 2 - 2 * b + 2 * b ^ 2 * κ₁) * t + 2 * a * b) = 0)).resolve_left
        (mul_ne_zero (by norm_num) ht)
    obtain ⟨t₁, t₂, ht₁, ht₂, ht₁₂, hP₁O', hP₂O'⟩ := exists_two_ratParam_ne hu κ₁ O'
    have heq1 := hlin t₁ ht₁ hP₁O'
    have heq2 := hlin t₂ ht₂ hP₂O'
    have hslope : (κ₂ - κ₁) * R' ^ 2 - 2 * b + 2 * b ^ 2 * κ₁ = 0 :=
      (mul_eq_zero.mp (by linarith :
        ((κ₂ - κ₁) * R' ^ 2 - 2 * b + 2 * b ^ 2 * κ₁) * (t₁ - t₂) = 0)).resolve_right
        (sub_ne_zero.mpr ht₁₂)
    have h2ab : 2 * a * b = 0 := by linear_combination heq1 - t₁ * hslope
    have hb_ne : b ≠ 0 := fun hb0 ↦ by
      rw [hb0] at hslope
      exact hκ (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right
        (pow_ne_zero 2 hR'.ne'))).symm
    have ha0 : a = 0 := (mul_eq_zero.mp (by linarith : a * b = 0)).resolve_right hb_ne
    have hRb_sq : R' ^ 2 = b ^ 2 := by rw [ha0] at hab_sq; linarith
    have hκb : (κ₁ + κ₂) * b = 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by rw [hRb_sq] at hslope; linarith :
        b * ((κ₁ + κ₂) * b - 2) = 0)).resolve_left hb_ne)
    have hκ_sum_ne : κ₁ + κ₂ ≠ 0 := fun hsum0 ↦ by rw [hsum0, zero_mul] at hκb; norm_num at hκb
    have hb_val : b = ((κ₁ + κ₂) / 2)⁻¹ := by field_simp [hκ_sum_ne]; linarith
    have hO'_eq : O' = V + ((κ₁ + κ₂) / 2)⁻¹ • rot90 u := by
      rw [show O' = V + (O' - V) by abel, hO'V_eq, ha0, zero_smul, zero_add, hb_val]
    have hR'_abs : R' = |b| := (sq_eq_sq₀ hR'.le (abs_nonneg b)).mp (by rw [hRb_sq, sq_abs])
    have hR'_val : R' = |((κ₁ + κ₂) / 2)⁻¹| := by rw [hR'_abs, hb_val]
    refine ⟨hV_sph, ?_, hκ_sum_ne, hO'_eq, hR'_val⟩
    rw [isTangentAt_affineLine_iff hu hR']
    rcases abs_cases b with ⟨_, habs⟩ | ⟨_, habs⟩
    · left; rw [hO'_eq, ← hb_val, show b = R' by linarith]
    · right; rw [hO'_eq, ← hb_val, show b = -R' by linarith, neg_smul, ← sub_eq_add_neg]
  · rintro ⟨_, _, hκ_sum_ne, hO'_eq, hR'_val⟩ P hPO'
    set κ' : ℝ := (κ₁ + κ₂) / 2
    have hκ' : κ' ≠ 0 := div_ne_zero hκ_sum_ne two_ne_zero
    have hP_ne : κ' ≠ 0 → P ≠ V + κ'⁻¹ • rot90 u := fun _ ↦ by rwa [← hO'_eq]
    have hmap := genCircleReflection_maps_genCircle_iff hu κ' κ₁ P hP_ne
    have hR'_eq : |κ'|⁻¹ = R' := by rw [← abs_inv, ← hR'_val]
    rw [genCircleReflection_of_ne_zero V u hκ', show V + κ'⁻¹ • rot90 u = O' from hO'_eq.symm,
      hR'_eq, show 2 * κ' - κ₁ = κ₂ by dsimp only [κ']; ring] at hmap
    exact hmap.symm

/-! ### Conformal `n`-Section (`main.tex` line 220) -/

/-- Signed curvature of the `j`-th conformal `n`-sector between generalized circles of signed
curvatures `κ₁` and `κ₂`: `κ₁ + (j / n) * (κ₂ - κ₁)`. -/
@[expose] noncomputable def conformalNSectionCurvature (κ₁ κ₂ : ℝ) (n j : ℕ) : ℝ :=
  κ₁ + (j : ℝ) / (n : ℝ) * (κ₂ - κ₁)

/-- Definitional unfolding of `conformalNSectionCurvature`. -/
theorem conformalNSectionCurvature_def (κ₁ κ₂ : ℝ) (n j : ℕ) :
    conformalNSectionCurvature κ₁ κ₂ n j = κ₁ + (j : ℝ) / (n : ℝ) * (κ₂ - κ₁) := rfl

/-- At `j = 0`, `conformalNSectionCurvature` equals the initial curvature `κ₁`. -/
@[simp] theorem conformalNSectionCurvature_zero (κ₁ κ₂ : ℝ) (n : ℕ) :
    conformalNSectionCurvature κ₁ κ₂ n 0 = κ₁ := by simp [conformalNSectionCurvature]

/-- At `j = n` with `0 < n`, `conformalNSectionCurvature` equals the terminal curvature `κ₂`. -/
@[simp] theorem conformalNSectionCurvature_self (κ₁ κ₂ : ℝ) {n : ℕ} (hn : 0 < n) :
    conformalNSectionCurvature κ₁ κ₂ n n = κ₂ := by
  simp [conformalNSectionCurvature, Nat.cast_ne_zero.mpr hn.ne']

/-- **Conformal `n`-section property (`main.tex` line 220)**: for `‖u‖ = 1` and `0 < n`, each
intermediate `n`-sector (index `j + 1`) is the conformal bisector of its neighbors (indices `j`
and `j + 2`). -/
theorem conformalNSection_isConformalBisector {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (κ₁ κ₂ : ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    IsConformalBisector V u
      (conformalNSectionCurvature κ₁ κ₂ n j)
      (conformalNSectionCurvature κ₁ κ₂ n (j + 2))
      (conformalNSectionCurvature κ₁ κ₂ n (j + 1)) := by
  rw [theorem3_conformalBisector_iff hu]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [conformalNSectionCurvature]; push_cast; field_simp [hn']; ring

/-- **Line-circle conformal `n`-section rational radius (`main.tex` line 220)**: for `0 < R`,
`0 < n`, and `0 < j`, the `j`-th conformal `n`-sector between a line (`κ₁ = 0`) and a tangent
circle of radius `R` (`κ₂ = R⁻¹`) has radius `(n : ℝ) * R / (j : ℝ)`. -/
theorem conformalNSection_lineCircle_radius {R : ℝ} (hR : 0 < R) {n j : ℕ} (hn : 0 < n)
    (hj : 0 < j) :
    conformalNSectionCurvature 0 R⁻¹ n j = ((n : ℝ) * R / (j : ℝ))⁻¹ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  simp only [conformalNSectionCurvature]
  field_simp [hR.ne', hn', hj']; ring

/-- **Same-side circle-circle conformal `n`-section rational radius (`main.tex` line 220)**: for
`0 < R₁`, `0 < R₂`, `0 < n`, and `j ≤ n`, the `j`-th conformal `n`-sector between two same-side
tangent circles of radii `R₁, R₂` has positive rational radius
`R' = (n : ℝ) * R₁ * R₂ / (((n - j : ℕ) : ℝ) * R₂ + (j : ℝ) * R₁)`. -/
theorem conformalNSection_sameSide_radius {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    let R' : ℝ := (n : ℝ) * R₁ * R₂ / (((n - j : ℕ) : ℝ) * R₂ + (j : ℝ) * R₁)
    0 < R' ∧ conformalNSectionCurvature R₁⁻¹ R₂⁻¹ n j = R'⁻¹ := by
  intro R'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub_cast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hj
  have hden_pos : 0 < ((n - j : ℕ) : ℝ) * R₂ + (j : ℝ) * R₁ := by
    have hmin : 0 < min R₁ R₂ := lt_min hR₁ hR₂
    have h1 : (0 : ℝ) ≤ ((n - j : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hsum_cast : ((n - j : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by linarith
    have hbound : (n : ℝ) * min R₁ R₂ ≤ ((n - j : ℕ) : ℝ) * R₂ + (j : ℝ) * R₁ := by
      nlinarith [min_le_left R₁ R₂, min_le_right R₁ R₂]
    linarith [mul_pos hn_pos hmin]
  refine ⟨div_pos (by positivity) hden_pos, ?_⟩
  simp only [conformalNSectionCurvature, R', hsub_cast]
  rw [hsub_cast] at hden_pos
  field_simp [hR₁.ne', hR₂.ne', hn_pos.ne', hden_pos.ne']; ring

/-- **Opposite-side circle-circle conformal `n`-section rational curvature (`main.tex` line 220)**:
for `0 < R₁`, `0 < R₂`, and `0 < n`, the `j`-th conformal `n`-sector between opposite-side tangent
circles of curvatures `R₁⁻¹` and `-R₂⁻¹` has rational signed curvature
`(((n : ℝ) - (j : ℝ)) * R₂ - (j : ℝ) * R₁) / ((n : ℝ) * R₁ * R₂)`. -/
theorem conformalNSection_oppSide_radius {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    {n : ℕ} (hn : 0 < n) (j : ℕ) :
    conformalNSectionCurvature R₁⁻¹ (-R₂⁻¹) n j =
      (((n : ℝ) - (j : ℝ)) * R₂ - (j : ℝ) * R₁) / ((n : ℝ) * R₁ * R₂) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [conformalNSectionCurvature]
  field_simp [hR₁.ne', hR₂.ne', hn']; ring

/-- **Bisection specialization (`n = 2`, `j = 1`)**: `conformalNSectionCurvature κ₁ κ₂ 2 1`
recovers the arithmetic mean `(κ₁ + κ₂) / 2` from Theorem 3. -/
theorem conformalNSectionCurvature_two_eq (κ₁ κ₂ : ℝ) :
    conformalNSectionCurvature κ₁ κ₂ 2 1 = (κ₁ + κ₂) / 2 := by
  simp only [conformalNSectionCurvature]; norm_num; ring

/-- **Conformal trisection rational radii (`main.tex` line 220)**: for `‖u‖ = 1`, `0 < R`, and
`0 < R₁, 0 < R₂`, the `n = 3` conformal trisectors (`j = 1, 2`) have rational curvatures/radii
`(3 * R)⁻¹` and `(3 * R / 2)⁻¹` in the line-circle case, and
`3 * R₁ * R₂ / (2 * R₂ + R₁)` and `3 * R₁ * R₂ / (R₂ + 2 * R₁)` in the same-side
circle-circle case, satisfying the conformal bisector chain `IsConformalBisector` at every
adjacent triple. -/
theorem conformalTrisection_radii {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {R R₁ R₂ : ℝ} (hR : 0 < R) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    let kL₁ := conformalNSectionCurvature 0 R⁻¹ 3 1
    let kL₂ := conformalNSectionCurvature 0 R⁻¹ 3 2
    let R_ss₁ := 3 * R₁ * R₂ / (2 * R₂ + R₁)
    let R_ss₂ := 3 * R₁ * R₂ / (R₂ + 2 * R₁)
    kL₁ = (3 * R)⁻¹ ∧ kL₂ = (3 * R / 2)⁻¹ ∧
      IsConformalBisector V u 0 kL₂ kL₁ ∧
      IsConformalBisector V u kL₁ R⁻¹ kL₂ ∧
      0 < R_ss₁ ∧ 0 < R_ss₂ ∧
      conformalNSectionCurvature R₁⁻¹ R₂⁻¹ 3 1 = R_ss₁⁻¹ ∧
      conformalNSectionCurvature R₁⁻¹ R₂⁻¹ 3 2 = R_ss₂⁻¹ ∧
      IsConformalBisector V u R₁⁻¹ R_ss₂⁻¹ R_ss₁⁻¹ ∧
      IsConformalBisector V u R_ss₁⁻¹ R₂⁻¹ R_ss₂⁻¹ := by
  intro kL₁ kL₂ R_ss₁ R_ss₂
  have hkL₁ : kL₁ = (3 * R)⁻¹ := by
    simpa [kL₁] using conformalNSection_lineCircle_radius (n := 3) (j := 1) hR
      (by norm_num) (by norm_num)
  have hkL₂ : kL₂ = (3 * R / 2)⁻¹ := by
    simpa [kL₂] using conformalNSection_lineCircle_radius (n := 3) (j := 2) hR
      (by norm_num) (by norm_num)
  have hbisL₁ : IsConformalBisector V u 0 kL₂ kL₁ := by
    simpa [kL₁, kL₂] using
      conformalNSection_isConformalBisector (V := V) hu 0 R⁻¹ (n := 3) (by norm_num) 0
  have hbisL₂ : IsConformalBisector V u kL₁ R⁻¹ kL₂ := by
    have h := conformalNSection_isConformalBisector (V := V) hu 0 R⁻¹ (n := 3) (by norm_num) 1
    rwa [show (1 + 2 : ℕ) = 3 by norm_num, conformalNSectionCurvature_self 0 R⁻¹ (by norm_num)]
      at h
  have hss1 := conformalNSection_sameSide_radius hR₁ hR₂ (n := 3) (j := 1)
    (by norm_num) (by norm_num)
  have hss2 := conformalNSection_sameSide_radius hR₁ hR₂ (n := 3) (j := 2)
    (by norm_num) (by norm_num)
  have hR_ss₁ : R_ss₁ = 3 * R₁ * R₂ / (((3 - 1 : ℕ) : ℝ) * R₂ + (1 : ℕ) * R₁) := by
    simp only [R_ss₁]; norm_num
  have hR_ss₂ : R_ss₂ = 3 * R₁ * R₂ / (((3 - 2 : ℕ) : ℝ) * R₂ + (2 : ℕ) * R₁) := by
    simp only [R_ss₂]; norm_num
  have hss1_pos : 0 < R_ss₁ := by rw [hR_ss₁]; exact hss1.1
  have hss2_pos : 0 < R_ss₂ := by rw [hR_ss₂]; exact hss2.1
  have hk_ss1 : conformalNSectionCurvature R₁⁻¹ R₂⁻¹ 3 1 = R_ss₁⁻¹ := by
    rw [hR_ss₁]; exact hss1.2
  have hk_ss2 : conformalNSectionCurvature R₁⁻¹ R₂⁻¹ 3 2 = R_ss₂⁻¹ := by
    rw [hR_ss₂]; exact hss2.2
  have hbisS₁ : IsConformalBisector V u R₁⁻¹ R_ss₂⁻¹ R_ss₁⁻¹ := by
    have h := conformalNSection_isConformalBisector (V := V) hu R₁⁻¹ R₂⁻¹ (n := 3) (by norm_num) 0
    rwa [conformalNSectionCurvature_zero, hk_ss1, hk_ss2] at h
  have hbisS₂ : IsConformalBisector V u R_ss₁⁻¹ R₂⁻¹ R_ss₂⁻¹ := by
    have h := conformalNSection_isConformalBisector (V := V) hu R₁⁻¹ R₂⁻¹ (n := 3) (by norm_num) 1
    rwa [show (1 + 2 : ℕ) = 3 by norm_num,
      conformalNSectionCurvature_self R₁⁻¹ R₂⁻¹ (by norm_num), hk_ss1, hk_ss2] at h
  exact ⟨hkL₁, hkL₂, hbisL₁, hbisL₂, hss1_pos, hss2_pos, hk_ss1, hk_ss2, hbisS₁, hbisS₂⟩

end Papers.arxiv_2206_09499
