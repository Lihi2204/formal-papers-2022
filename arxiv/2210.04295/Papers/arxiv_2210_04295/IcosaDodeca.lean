module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of Certain Regular Spherical Configurations", arXiv:2210.04295,
   https://arxiv.org/abs/2210.04295, DOI: https://doi.org/10.1016/j.jat.2023.105930. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04295.DesignCriterion
public import Papers.arxiv_2210_04295.IcosaDodecaRaw

/-!
# Dot-Product Spectra, Antipodality, and Table 1 Indexes of Icosahedron and Dodecahedron

Normalizes the $\mathbb{R}^3$ raw dot-product characterizations (`IcosaDodecaRaw`) to $S^2$ for the
regular icosahedron $\overline{\omega}_{12}$ and dodecahedron $\overline{\omega}_{20}$, proves
Borodachov Lemmas 5.2 (`icosahdr`) and 6.2 (`ddcd`), establishes antipodality, candidate sets,
universal dot-product summation identities, node sum-of-squares bounds (`4/3 < 28/15`), and
verifies Table 1 (`main.tex:298-299`) spherical design strengths ($5$, sharp at $6$) and
non-trivial Gegenbauer indexes ($8, 14$).

## Source correspondence

* `main.tex` (`arXiv:2210.04295v1`):
  - `main.tex:229-231, 298-299`: $\overline{\omega}_{12}, \overline{\omega}_{20}$, Table 1
    design strengths ($5$) and non-trivial indexes ($8, 14$).
  - `main.tex:598-615, 659-673`: Lemmas 5.2 (`icosahdr`) and 6.2 (`ddcd`), and node
    sum-of-squares verification (`4/3 < 28/15`).
-/

public section

noncomputable section

open Finset Quadrature
open scoped RealInnerProductSpace

namespace Papers.arxiv_2210_04295

/-! ### 1. Dot-Product Nodes and Sum-of-Squares Condition `\eqref{sumsq}` -/

/-- Candidate dot-product nodes $t_1 < t_2 < t_3 < t_4$ between dual regular icosahedron and
dodecahedron configurations on $S^2$. -/
def icoDodecaDotNodes : Fin 4 → ℝ :=
  ![-(phi + 1) / Real.sqrt (3 * phi + 6), (-phi + 1) / Real.sqrt (3 * phi + 6),
    (phi - 1) / Real.sqrt (3 * phi + 6), (phi + 1) / Real.sqrt (3 * phi + 6)]

/-- Definitional unfolding of `icoDodecaDotNodes`. -/
theorem icoDodecaDotNodes_def : icoDodecaDotNodes =
    ![-(phi + 1) / Real.sqrt (3 * phi + 6), (-phi + 1) / Real.sqrt (3 * phi + 6),
      (phi - 1) / Real.sqrt (3 * phi + 6), (phi + 1) / Real.sqrt (3 * phi + 6)] := by rfl

@[simp] theorem icoDodecaDotNodes_zero :
    icoDodecaDotNodes 0 = -(phi + 1) / Real.sqrt (3 * phi + 6) := by rfl

@[simp] theorem icoDodecaDotNodes_one :
    icoDodecaDotNodes 1 = (-phi + 1) / Real.sqrt (3 * phi + 6) := by rfl

@[simp] theorem icoDodecaDotNodes_two :
    icoDodecaDotNodes 2 = (phi - 1) / Real.sqrt (3 * phi + 6) := by rfl

@[simp] theorem icoDodecaDotNodes_three :
    icoDodecaDotNodes 3 = (phi + 1) / Real.sqrt (3 * phi + 6) := by rfl

/-- Explicit set form of `Set.range icoDodecaDotNodes`. -/
theorem range_icoDodecaDotNodes : Set.range icoDodecaDotNodes =
    {-(phi + 1) / Real.sqrt (3 * phi + 6), (-phi + 1) / Real.sqrt (3 * phi + 6),
      (phi - 1) / Real.sqrt (3 * phi + 6), (phi + 1) / Real.sqrt (3 * phi + 6)} := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

/-- Strict monotonicity $t_1 < t_2 < t_3 < t_4$ of `icoDodecaDotNodes`. -/
theorem icoDodecaDotNodes_strictMono : StrictMono icoDodecaDotNodes := by
  intro i j hij
  have hs : 0 < Real.sqrt (3 * phi + 6) :=
    Real.sqrt_pos.mpr (by linarith [Real.goldenRatio_pos])
  have hp := Real.one_lt_goldenRatio
  rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq j with rfl | rfl | rfl | rfl <;> (try exact absurd hij (by decide)) <;>
    simp only [icoDodecaDotNodes_zero, icoDodecaDotNodes_one,
      icoDodecaDotNodes_two, icoDodecaDotNodes_three] <;>
    exact div_lt_div_of_pos_right (by linarith) hs

/-- All four nodes `icoDodecaDotNodes j` lie strictly inside $(-1, 1)$. -/
theorem icoDodecaDotNodes_mem_Ioo : ∀ j : Fin 4, icoDodecaDotNodes j ∈ Set.Ioo (-1 : ℝ) 1 := by
  intro j
  have hs : 0 < Real.sqrt (3 * phi + 6) :=
    Real.sqrt_pos.mpr (by linarith [Real.goldenRatio_pos])
  rcases fin4_eq j with rfl | rfl | rfl | rfl <;>
    simp only [Set.mem_Ioo, icoDodecaDotNodes_zero, icoDodecaDotNodes_one,
      icoDodecaDotNodes_two, icoDodecaDotNodes_three, lt_div_iff₀ hs, div_lt_iff₀ hs] <;>
    exact ⟨by linarith [Real.goldenRatio_pos, phi_add_one_lt_sqrt],
      by linarith [Real.goldenRatio_pos, phi_add_one_lt_sqrt]⟩

/-- Symmetry cancellation $\sum_{i=1}^4 t_i = 0$ for `icoDodecaDotNodes`. -/
theorem sum_icoDodecaDotNodes_eq_zero : ∑ i : Fin 4, icoDodecaDotNodes i = 0 := by
  rw [Fin.sum_univ_four, icoDodecaDotNodes_zero, icoDodecaDotNodes_one,
    icoDodecaDotNodes_two, icoDodecaDotNodes_three]; ring

/-- First node condition $\sum_{i=1}^4 t_i < t_4 / 2$ of `\eqref{sumsq}`. -/
theorem sum_icoDodecaDotNodes_lt :
    (∑ i : Fin 4, icoDodecaDotNodes i) < icoDodecaDotNodes 3 / 2 := by
  rw [sum_icoDodecaDotNodes_eq_zero, icoDodecaDotNodes_three]
  have hs : 0 < Real.sqrt (3 * phi + 6) :=
    Real.sqrt_pos.mpr (by linarith [Real.goldenRatio_pos])
  have hp : 0 < phi + 1 := by linarith [Real.goldenRatio_pos]
  positivity

/-- Exact node sum of squares $\sum_{i=1}^4 t_i^2 = 4/3$ (`main.tex:614, 672`). -/
theorem sum_icoDodecaDotNodes_sumsq : ∑ i : Fin 4, icoDodecaDotNodes i ^ 2 = 4 / 3 := by
  rw [Fin.sum_univ_four, icoDodecaDotNodes_zero, icoDodecaDotNodes_one,
    icoDodecaDotNodes_two, icoDodecaDotNodes_three]
  have hp : 0 < 3 * phi + 6 := by linarith [Real.goldenRatio_pos]
  have hsq : phi ^ 2 = phi + 1 := Real.goldenRatio_sq
  simp only [div_pow, Real.sq_sqrt hp.le, ← add_div]
  rw [div_eq_div_iff hp.ne' (by norm_num)]; linear_combination 12 * hsq

/-- Second node condition of `\eqref{sumsq}` for $m = 4, d = 2$ ($4/3 < 28/15$). -/
theorem sum_icoDodecaDotNodes_sumsq_lt :
    (∑ i : Fin 4, icoDodecaDotNodes i ^ 2) - 2 * (∑ i : Fin 4, icoDodecaDotNodes i) ^ 2 <
      ((4 : ℝ) * (2 * (4 : ℝ) - 1)) / (4 * (4 : ℝ) + (2 : ℝ) - 3) := by
  rw [sum_icoDodecaDotNodes_sumsq, sum_icoDodecaDotNodes_eq_zero]; norm_num

/-! ### 2. Normalized Sphere Dot-Product Spectra: Lemmas 5.2 & 6.2 -/

private def unitSign (u : UnitSphere 2) : Fin 3 → Bool := fun i ↦ decide (u.1 i < 0)
private def unitAbsVec (u : UnitSphere 2) : EuclideanSpace ℝ (Fin 3) :=
  euclid3 |u.1 0| |u.1 1| |u.1 2|
private def unitMax (u : UnitSphere 2) : ℝ := max |u.1 0| (max |u.1 1| |u.1 2|)
private def unitNorm (u : UnitSphere 2) : EuclideanSpace ℝ (Fin 3) :=
  (1 / unitMax u) • unitAbsVec u

private lemma flipVec_unitSign (u : UnitSphere 2) : flipVec (unitSign u) (unitAbsVec u) = u.1 := by
  rw [unitAbsVec, flipVec_euclid3]
  simp only [unitSign, icoSgn_decide_mul_abs]; exact (euclid3_eq_coords _).symm

private lemma unitAbsVec_norm_sq (u : UnitSphere 2) : ‖unitAbsVec u‖ ^ 2 = 1 := by
  have hu : ‖u.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hu ⊢
  simp only [Real.norm_eq_abs, sq_abs, unitAbsVec, euclid3_zero, euclid3_one, euclid3_two] at hu ⊢
  exact hu

private lemma unitMax_pos (u : UnitSphere 2) : 0 < unitMax u := by
  refine lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) fun h ↦ ?_
  have hz {x : ℝ} (hx : |x| ≤ 0) : x = 0 := abs_eq_zero.mp (le_antisymm hx (abs_nonneg _))
  have h0 := hz ((le_max_left _ _).trans h.symm.le)
  have h1 := hz (((le_max_left _ _).trans (le_max_right _ _)).trans h.symm.le)
  have h2 := hz (((le_max_right _ _).trans (le_max_right _ _)).trans h.symm.le)
  have hu := unitAbsVec_norm_sq u
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hu
  simp only [unitAbsVec, euclid3_zero, euclid3_one, euclid3_two, h0, h1, h2, abs_zero, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hu
  norm_num at hu

private lemma unitNorm_nonneg (u : UnitSphere 2) (i : Fin 3) : 0 ≤ unitNorm u i := by
  have hnn := one_div_nonneg.mpr (unitMax_pos u).le
  rw [unitNorm, unitAbsVec, smul_euclid3]
  rcases fin3_eq i with rfl | rfl | rfl <;>
    (simp only [euclid3_zero, euclid3_one, euclid3_two]; exact mul_nonneg hnn (abs_nonneg _))

private lemma unitNorm_max (u : UnitSphere 2) :
    max (unitNorm u 0) (max (unitNorm u 1) (unitNorm u 2)) = 1 := by
  have hnn := one_div_nonneg.mpr (unitMax_pos u).le
  rw [unitNorm, unitAbsVec, smul_euclid3, euclid3_zero, euclid3_one, euclid3_two]
  rw [← mul_max_of_nonneg _ _ hnn, ← mul_max_of_nonneg _ _ hnn]
  exact one_div_mul_cancel (unitMax_pos u).ne'

private lemma unitAbsVec_eq_smul_unitNorm (u : UnitSphere 2) :
    unitAbsVec u = unitMax u • unitNorm u := by
  rw [unitNorm, smul_smul, mul_one_div_cancel (unitMax_pos u).ne', one_smul]

private lemma coe_image_dot (u : UnitSphere 2) (S : Finset (UnitSphere 2)) :
    (↑(S.image fun y ↦ ⟪(u : EuclideanSpace ℝ (Fin 3)), y.1⟫) : Set ℝ) =
      dotProductSetFinset u S := by
  ext t; simp [dotProductSetFinset_def]

private lemma raw_dot_image_scale {S_raw : Finset (EuclideanSpace ℝ (Fin 3))}
    (hflip : ∀ s, S_raw.image (flipVec s) = S_raw) (c : ℝ) (u : UnitSphere 2) :
    (S_raw.image fun y ↦ ⟪u.1, c • y⟫) =
      (S_raw.image fun y ↦ ⟪unitNorm u, y⟫).image (fun t ↦ (c * unitMax u) * t) := by
  have h1 : (S_raw.image fun y ↦ ⟪u.1, c • y⟫) =
      (S_raw.image fun y ↦ ⟪u.1, y⟫).image (c * ·) := by
    rw [image_image]; exact image_congr fun y _ ↦ inner_smul_right _ _ _
  have hu : u.1 = flipVec (unitSign u) (unitMax u • unitNorm u) := by
    rw [← unitAbsVec_eq_smul_unitNorm, flipVec_unitSign]
  rw [h1, hu, dot_iso_eq (hflip (unitSign u)) (inner_flipVec_iso _), image_image, image_image]
  exact image_congr fun y _ ↦ by dsimp only [Function.comp_apply]; rw [real_inner_smul_left]; ring

private lemma ico_dot_image_eq (u : UnitSphere 2) :
    (icosahedronSet.image fun y ↦ ⟪(u : EuclideanSpace ℝ (Fin 3)), y.1⟫) =
      (icosahedronRawSet.image fun y ↦ ⟪unitNorm u, y⟫).image
        (fun t ↦ ((1 / Real.sqrt (phi + 2)) * unitMax u) * t) := by
  rw [← raw_dot_image_scale icosaRaw_image_flip, icosahedronSet_def, icosahedronRawSet_def,
    image_image, image_image]
  exact image_congr fun p _ ↦ by dsimp only [Function.comp_apply]; rw [icosahedronPoint_coe]

private lemma dod_dot_image_eq (u : UnitSphere 2) :
    (dodecahedronSet.image fun y ↦ ⟪(u : EuclideanSpace ℝ (Fin 3)), y.1⟫) =
      (dodecahedronRawSet.image fun y ↦ ⟪unitNorm u, y⟫).image
        (fun t ↦ ((1 / Real.sqrt 3) * unitMax u) * t) := by
  rw [← raw_dot_image_scale dodecaRaw_image_flip, dodecahedronSet_def, dodecahedronRawSet_def,
    image_image, image_image]
  exact image_congr fun p _ ↦ by dsimp only [Function.comp_apply]; rw [dodecahedronPoint_coe]

private lemma pos_eq_inv_sqrt {r D : ℝ} (hr : 0 < r) (hD : 0 < D) (h : r ^ 2 * D = 1) :
    r = 1 / Real.sqrt D := by
  have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hmul : (r * Real.sqrt D) ^ 2 = 1 := by rw [mul_pow, Real.sq_sqrt hD.le]; exact h
  exact (eq_div_iff hs.ne').mpr (by nlinarith [mul_pos hr hs])

private lemma mem_ico_of_unitAbsVec (u : UnitSphere 2) (k : Fin 3) {r : ℝ} (hr : 0 < r)
    (huv : unitAbsVec u = r • icosahedronRawVec k false false) : u ∈ icosahedronSet := by
  have hn : ‖icosahedronRawVec k false false‖ ^ 2 = phi + 2 := by
    rcases fin3_eq k with rfl | rfl | rfl <;>
      (rw [icosahedronRawVec_eq_euclid3, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
       simp only [Real.norm_eq_abs, sq_abs, euclid3_zero, euclid3_one, euclid3_two, icoSgn_false]
       nlinarith [Real.goldenRatio_sq])
  have h1 := unitAbsVec_norm_sq u
  rw [huv, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, hn] at h1
  have hu : u = icosahedronPoint (flipIcoIdx (unitSign u) (k, false, false)) := by
    ext1
    rw [← flipVec_unitSign u, huv, flipVec_smul,
      pos_eq_inv_sqrt hr (by linarith [Real.goldenRatio_pos]) h1, icosahedronPoint_coe]
    congr 1; exact flipVec_icosahedronRawVec (unitSign u) (k, false, false)
  exact hu ▸ icosahedronSet_def ▸ mem_image_of_mem _ (mem_univ _)

private lemma mem_dod_of_unitAbsVec (u : UnitSphere 2)
    (p : (Bool × Bool × Bool) ⊕ (Fin 3 × Bool × Bool)) {r : ℝ} (hr : 0 < r)
    (huv : unitAbsVec u = r • dodecahedronRawVec p) : u ∈ dodecahedronSet := by
  have hn : ‖dodecahedronRawVec p‖ ^ 2 = 3 := by
    have hmsq (x : Bool) : (icoSgn x * phi) ^ 2 = phi ^ 2 := by rw [mul_pow, icoSgn_sq, one_mul]
    have hdsq (x : Bool) : (icoSgn x / phi) ^ 2 = (1 / phi) ^ 2 := by
      rw [div_pow, icoSgn_sq, one_div_pow]
    rcases p with ⟨a, b, c⟩ | ⟨k, a, b⟩
    · rw [dodecahedronRawVec_inl_eq_euclid3, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, euclid3_zero, euclid3_one, euclid3_two]
      rw [icoSgn_sq, icoSgn_sq, icoSgn_sq]; norm_num
    · rcases fin3_eq k with rfl | rfl | rfl <;>
        (rw [dodecahedronRawVec_inr_eq_euclid3, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
         simp only [Real.norm_eq_abs, sq_abs, euclid3_zero, euclid3_one, euclid3_two]
         rw [hmsq, hdsq]; linarith [phi_sq_add_inv_phi_sq])
  have h1 := unitAbsVec_norm_sq u
  rw [huv, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, hn] at h1
  have hu : u = dodecahedronPoint (flipDodIdx (unitSign u) p) := by
    ext1
    rw [← flipVec_unitSign u, huv, flipVec_smul, pos_eq_inv_sqrt hr (by norm_num) h1,
      flipVec_dodecahedronRawVec, dodecahedronPoint_coe]
  exact hu ▸ dodecahedronSet_def ▸ mem_image_of_mem _ (mem_univ _)

private lemma ico_unitMax_and_norm {u : UnitSphere 2} (hu : u ∈ icosahedronSet) :
    unitMax u = phi / Real.sqrt (phi + 2) ∧ unitNorm u ∈ icosaSpecialA1 := by
  rcases mem_image.mp (icosahedronSet_def ▸ hu) with ⟨⟨k, a, b⟩, -, rfl⟩
  have hpos : 0 < phi + 2 := by linarith [Real.goldenRatio_pos]
  have hc : 0 < 1 / Real.sqrt (phi + 2) := one_div_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hcp : 1 / Real.sqrt (phi + 2) ≤ phi / Real.sqrt (phi + 2) :=
    div_le_div_of_nonneg_right Real.one_lt_goldenRatio.le (Real.sqrt_nonneg _)
  have hmul : (1 / Real.sqrt (phi + 2)) * phi = phi / Real.sqrt (phi + 2) := by ring
  have hinv : (1 / (phi / Real.sqrt (phi + 2))) * (1 / Real.sqrt (phi + 2)) = 1 / phi := by
    field_simp
  have h1 : (1 / (phi / Real.sqrt (phi + 2))) * (phi / Real.sqrt (phi + 2)) = 1 :=
    one_div_mul_cancel (div_pos Real.goldenRatio_pos (Real.sqrt_pos.mpr hpos)).ne'
  have hm : unitMax (icosahedronPoint (k, a, b)) = phi / Real.sqrt (phi + 2) := by
    rcases fin3_eq k with rfl | rfl | rfl <;>
      (simp only [unitMax, icosahedronPoint_coe, icosahedronRawVec_eq_euclid3, smul_euclid3,
        euclid3_zero, euclid3_one, euclid3_two, mul_zero, abs_zero, abs_mul, abs_of_pos hc,
        abs_icoSgn, abs_icoSgn_mul b Real.goldenRatio_pos.le, mul_one, hmul, max_def]
       split_ifs <;> linarith)
  refine ⟨hm, ?_⟩; rw [mem_icosaSpecialA1_iff, unitNorm, unitAbsVec, hm]
  rcases fin3_eq k with rfl | rfl | rfl <;>
    (simp only [icosahedronPoint_coe, icosahedronRawVec_eq_euclid3, smul_euclid3, euclid3_zero,
      euclid3_one, euclid3_two, mul_zero, abs_zero, abs_mul, abs_of_pos hc, abs_icoSgn,
      abs_icoSgn_mul b Real.goldenRatio_pos.le, hmul, mul_one, hinv, h1]; tauto)

private lemma dod_unitMax_and_norm {u : UnitSphere 2} (hu : u ∈ dodecahedronSet) :
    (unitMax u = 1 / Real.sqrt 3 ∧ unitNorm u = euclid3 1 1 1) ∨
      (unitMax u = phi / Real.sqrt 3 ∧ unitNorm u ∈ icosaSpecialA2) := by
  rcases mem_image.mp (dodecahedronSet_def ▸ hu) with ⟨⟨a, b, c⟩ | ⟨k, a, b⟩, -, rfl⟩
  · left; have hc : 0 < 1 / Real.sqrt 3 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have hm : unitMax (dodecahedronPoint (.inl (a, b, c))) = 1 / Real.sqrt 3 := by
      simp only [unitMax, dodecahedronPoint_coe, dodecahedronRawVec_inl_eq_euclid3, smul_euclid3,
        euclid3_zero, euclid3_one, euclid3_two, abs_mul, abs_of_pos hc, abs_icoSgn, mul_one,
        max_self]
    refine ⟨hm, ?_⟩; rw [unitNorm, unitAbsVec, hm]
    simp only [dodecahedronPoint_coe, dodecahedronRawVec_inl_eq_euclid3, smul_euclid3,
      euclid3_zero, euclid3_one, euclid3_two, abs_mul, abs_of_pos hc, abs_icoSgn, mul_one,
      one_div_mul_cancel hc.ne']
  · right; have hc : 0 < 1 / Real.sqrt 3 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have hp : 0 < phi := Real.goldenRatio_pos
    have hinv_le : (1 / Real.sqrt 3) * (1 / phi) ≤ (1 / Real.sqrt 3) * phi :=
      mul_le_mul_of_nonneg_left (by rw [inv_phi_eq]; linarith [Real.one_lt_goldenRatio]) hc.le
    have hmul : (1 / Real.sqrt 3) * phi = phi / Real.sqrt 3 := by ring
    have h1 : (1 / (phi / Real.sqrt 3)) * (phi / Real.sqrt 3) = 1 :=
      one_div_mul_cancel (div_pos hp (Real.sqrt_pos.mpr (by norm_num))).ne'
    have h2 : (1 / (phi / Real.sqrt 3)) * ((1 / Real.sqrt 3) * (1 / phi)) = 1 / phi ^ 2 := by
      have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num); field_simp
    have hdiv_nn : 0 ≤ (1 / Real.sqrt 3) * (1 / phi) :=
      mul_nonneg hc.le (one_div_nonneg.mpr hp.le)
    have hm : unitMax (dodecahedronPoint (.inr (k, a, b))) = phi / Real.sqrt 3 := by
      rcases fin3_eq k with rfl | rfl | rfl <;>
        (simp only [unitMax, dodecahedronPoint_coe, dodecahedronRawVec_inr_eq_euclid3, smul_euclid3,
          euclid3_zero, euclid3_one, euclid3_two, mul_zero, abs_zero, abs_mul, abs_div,
          abs_of_pos hc, abs_of_pos hp, abs_icoSgn, abs_icoSgn_mul a hp.le, hmul, max_def]
         split_ifs <;> linarith)
    refine ⟨hm, ?_⟩; rw [mem_icosaSpecialA2_iff, unitNorm, unitAbsVec, hm]
    rcases fin3_eq k with rfl | rfl | rfl <;>
      (simp only [dodecahedronPoint_coe, dodecahedronRawVec_inr_eq_euclid3, smul_euclid3,
        euclid3_zero, euclid3_one, euclid3_two, mul_zero, abs_zero, abs_mul, abs_div,
        abs_of_pos hc, abs_of_pos hp, abs_icoSgn, abs_icoSgn_mul a hp.le, hmul, h1, h2]; tauto)

private lemma unitNorm_mem_A1_iff (u : UnitSphere 2) :
    unitNorm u ∈ icosaSpecialA1 ↔ u ∈ icosahedronSet := by
  refine ⟨fun hx ↦ ?_, fun hu ↦ (ico_unitMax_and_norm hu).2⟩
  have hm := unitMax_pos u; have hp := Real.goldenRatio_pos
  have hφ : (unitMax u / phi) * phi = unitMax u := div_mul_cancel₀ _ hp.ne'
  rcases (mem_icosaSpecialA1_iff _).mp hx with h | h | h <;>
    [refine mem_ico_of_unitAbsVec u 0 (div_pos hm hp) ?_;
     refine mem_ico_of_unitAbsVec u 1 (div_pos hm hp) ?_;
     refine mem_ico_of_unitAbsVec u 2 (div_pos hm hp) ?_] <;>
    (rw [unitAbsVec_eq_smul_unitNorm, h, icosahedronRawVec_eq_euclid3, smul_euclid3, smul_euclid3]
     simp only [icoSgn_false]
     refine euclid3_inj ?_ ?_ ?_ <;> simp only [mul_zero, mul_one, one_mul, mul_one_div, hφ])

private lemma unitNorm_mem_A2_or_one_iff (u : UnitSphere 2) :
    unitNorm u ∈ icosaSpecialA2 ∪ {euclid3 1 1 1} ↔ u ∈ dodecahedronSet := by
  refine ⟨fun hx ↦ ?_, fun hu ↦ ?_⟩
  · have hm := unitMax_pos u; have hp := Real.goldenRatio_pos
    rcases mem_union.mp hx with hx2 | hx1
    · rcases (mem_icosaSpecialA2_iff _).mp hx2 with h | h | h <;>
        [refine mem_dod_of_unitAbsVec u (.inr (0, false, false)) (div_pos hm hp) ?_;
         refine mem_dod_of_unitAbsVec u (.inr (2, false, false)) (div_pos hm hp) ?_;
         refine mem_dod_of_unitAbsVec u (.inr (1, false, false)) (div_pos hm hp) ?_] <;>
        (rw [unitAbsVec_eq_smul_unitNorm, h, dodecahedronRawVec_inr_eq_euclid3, smul_euclid3,
           smul_euclid3]
         simp only [icoSgn_false]
         refine euclid3_inj ?_ ?_ ?_ <;>
           (try simp only [mul_zero, mul_one, one_mul]) <;>
           field_simp [hp.ne'])
    · refine mem_dod_of_unitAbsVec u (.inl (false, false, false)) hm ?_
      rw [unitAbsVec_eq_smul_unitNorm, mem_singleton.mp hx1, dodecahedronRawVec_inl_eq_euclid3,
        smul_euclid3, smul_euclid3]
      simp only [icoSgn_false, mul_one]
  · rcases dod_unitMax_and_norm hu with ⟨_, h⟩ | ⟨_, h⟩
    · exact mem_union_right _ (mem_singleton.mpr h)
    · exact mem_union_left _ h

private lemma ncard_range_icoDodecaDotNodes_le : (Set.range icoDodecaDotNodes).ncard ≤ 4 := by
  simpa using (Set.ncard_image_le (f := icoDodecaDotNodes) (Set.toFinite Set.univ))

private lemma ico_scale_ne (u : UnitSphere 2) : ((1 / Real.sqrt (phi + 2)) * unitMax u) ≠ 0 :=
  (mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith [Real.goldenRatio_pos])))
    (unitMax_pos u)).ne'

private lemma dod_scale_ne (u : UnitSphere 2) : ((1 / Real.sqrt 3) * unitMax u) ≠ 0 :=
  (mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) (unitMax_pos u)).ne'

/-- **Lemma 5.2** (`\label{icosahdr}`, lower bound): every $u \in S^2$ has at least four distinct
dot products with $\overline{\omega}_{12}$. -/
theorem icosahedron_dotProductSet_card_ge (u : UnitSphere 2) :
    4 ≤ (icosahedronSet.image fun y ↦ ⟪(u : EuclideanSpace ℝ (Fin 3)), y.1⟫).card := by
  rw [ico_dot_image_eq, card_image_of_injective _ (mul_right_injective₀ (ico_scale_ne u))]
  exact (icosahedron_nonneg_dot_products (unitNorm_nonneg u) (unitNorm_max u)).1

/-- **Lemma 5.2** (`\label{icosahdr}`, `Set.ncard` lower bound): every $u \in S^2$ satisfies
$4 \le \mathrm{ncard}(D(u, \overline{\omega}_{12}))$. -/
theorem icosahedron_dotProductSet_ncard_ge (u : UnitSphere 2) :
    4 ≤ (dotProductSetFinset u icosahedronSet).ncard := by
  rw [← coe_image_dot, Set.ncard_coe_finset]; exact icosahedron_dotProductSet_card_ge u

/-- **Lemma 5.2** (`\label{icosahdr}`, equality iff): $u \in S^2$ attains four dot products with
$\overline{\omega}_{12}$ iff $u \in \overline{\omega}_{20} \cup \overline{\omega}_{12}$. -/
theorem icosahedron_dotProductSet_card_eq_four_iff (u : UnitSphere 2) :
    (icosahedronSet.image fun y ↦ ⟪(u : EuclideanSpace ℝ (Fin 3)), y.1⟫).card = 4 ↔
      u ∈ dodecahedronSet ∪ icosahedronSet := by
  rw [ico_dot_image_eq, card_image_of_injective _ (mul_right_injective₀ (ico_scale_ne u)),
    (icosahedron_nonneg_dot_products (unitNorm_nonneg u) (unitNorm_max u)).2, mem_union,
    mem_union, or_assoc,
    ← mem_union (s := icosaSpecialA2) (t := {euclid3 1 1 1}) (a := unitNorm u),
    unitNorm_mem_A1_iff, unitNorm_mem_A2_or_one_iff, or_comm, ← mem_union]

/-- **Lemma 5.2** (`\label{icosahdr}`, `Set.ncard` equality iff). -/
theorem icosahedron_dotProductSet_ncard_eq_four_iff (u : UnitSphere 2) :
    (dotProductSetFinset u icosahedronSet).ncard = 4 ↔ u ∈ dodecahedronSet ∪ icosahedronSet := by
  rw [← coe_image_dot, Set.ncard_coe_finset]; exact icosahedron_dotProductSet_card_eq_four_iff u

/-- Explicit dot-product set $D(u, \overline{\omega}_{12})$ for $u \in \overline{\omega}_{20}$. -/
theorem dotProductSetFinset_icosahedronSet_of_mem_dodecahedronSet {u : UnitSphere 2}
    (hu : u ∈ dodecahedronSet) :
    dotProductSetFinset u icosahedronSet =
      {-(phi + 1) / Real.sqrt (3 * phi + 6), (-phi + 1) / Real.sqrt (3 * phi + 6),
        (phi - 1) / Real.sqrt (3 * phi + 6), (phi + 1) / Real.sqrt (3 * phi + 6)} := by
  rw [← coe_image_dot, ico_dot_image_eq]
  have hmul : Real.sqrt (phi + 2) * Real.sqrt 3 = Real.sqrt (3 * phi + 6) := by
    rw [mul_comm, sqrt3_mul_sqrt_phi2]
  rcases dod_unitMax_and_norm hu with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · rw [hm, hn, icosahedronRawSet_dotProducts_one]
    simp only [image_insert, image_singleton, coe_insert, coe_singleton]
    have hs (x : ℝ) : (1 / Real.sqrt (phi + 2) * (1 / Real.sqrt 3)) * x =
        x / Real.sqrt (3 * phi + 6) := by rw [← hmul]; ring
    simp only [hs]
    refine congrArg₂ insert (by ring)
      (congrArg₂ insert (by ring) (congrArg₂ insert (by ring) (congrArg singleton (by ring))))
  · rw [hm, icosahedronRawSet_dotProducts_of_mem_A2 hn]
    simp only [image_insert, image_singleton, coe_insert, coe_singleton]
    have hp := phi_mul_inv_phi
    have hs (x : ℝ) : (1 / Real.sqrt (phi + 2) * (phi / Real.sqrt 3)) * x =
        (phi * x) / Real.sqrt (3 * phi + 6) := by rw [← hmul]; ring
    simp only [hs]
    refine congrArg₂ insert
      (by rw [show phi * (-1 - 1 / phi) = -(phi + 1) by linear_combination -hp])
      (congrArg₂ insert
        (by rw [show phi * -(1 - 1 / phi) = -phi + 1 by linear_combination hp])
        (congrArg₂ insert
          (by rw [show phi * (1 - 1 / phi) = phi - 1 by linear_combination -hp])
          (congrArg singleton
            (by rw [show phi * (1 + 1 / phi) = phi + 1 by linear_combination hp]))))

/-- Explicit dot-product set $D(u, \overline{\omega}_{12})$ for $u \in \overline{\omega}_{12}$. -/
theorem dotProductSetFinset_icosahedronSet_of_mem_icosahedronSet {u : UnitSphere 2}
    (hu : u ∈ icosahedronSet) :
    dotProductSetFinset u icosahedronSet = {-1, -1 / Real.sqrt 5, 1 / Real.sqrt 5, 1} := by
  rw [← coe_image_dot, ico_dot_image_eq]
  rcases ico_unitMax_and_norm hu with ⟨hm, hn⟩
  rw [hm, icosahedronRawSet_dotProducts_of_mem_A1 hn]
  have hs : (1 / Real.sqrt (phi + 2)) * (phi / Real.sqrt (phi + 2)) = 1 / Real.sqrt 5 := by
    rw [show (1 / Real.sqrt (phi + 2)) * (phi / Real.sqrt (phi + 2)) =
        phi / (Real.sqrt (phi + 2) * Real.sqrt (phi + 2)) by ring,
      Real.mul_self_sqrt (by linarith [Real.goldenRatio_pos]), inv_sqrt_five_eq_phi_div]
  have hinv5 : (1 / Real.sqrt 5) * Real.sqrt 5 = 1 :=
    one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [hs]; simp only [image_insert, image_singleton, coe_insert, coe_singleton, mul_neg, mul_one,
    hinv5, neg_div]

/-- Exact characterization of the candidate minimizer set $\mathcal{D} = \overline{\omega}_{20}$
for the icosahedron potential. -/
theorem dotProductSetFinset_icosahedronSet_subset_iff (u : UnitSphere 2) :
    dotProductSetFinset u icosahedronSet ⊆ Set.range icoDodecaDotNodes ↔ u ∈ dodecahedronSet := by
  refine ⟨fun hsub ↦ ?_, fun hu ↦ ?_⟩
  · have hle : (dotProductSetFinset u icosahedronSet).ncard ≤ 4 :=
      (Set.ncard_le_ncard hsub (Set.finite_range _)).trans ncard_range_icoDodecaDotNodes_le
    have h4 : (dotProductSetFinset u icosahedronSet).ncard = 4 :=
      le_antisymm hle (icosahedron_dotProductSet_ncard_ge u)
    rcases mem_union.mp ((icosahedron_dotProductSet_ncard_eq_four_iff u).mp h4) with hd | hi
    · exact hd
    · have h1 : (1 : ℝ) ∈ dotProductSetFinset u icosahedronSet := by
        rw [dotProductSetFinset_icosahedronSet_of_mem_icosahedronSet hi]; simp
      rcases hsub h1 with ⟨i, hi_eq⟩; linarith [(icoDodecaDotNodes_mem_Ioo i).2]
  · rw [dotProductSetFinset_icosahedronSet_of_mem_dodecahedronSet hu, range_icoDodecaDotNodes]

/-- **Lemma 6.2** (`\label{ddcd}`, lower bound): every $u \in S^2$ has at least four distinct dot
products with $\overline{\omega}_{20}$. -/
theorem dodecahedron_dotProductSet_card_ge (u : UnitSphere 2) :
    4 ≤ (dodecahedronSet.image fun y ↦ ⟪(u : EuclideanSpace ℝ (Fin 3)), y.1⟫).card := by
  rw [dod_dot_image_eq, card_image_of_injective _ (mul_right_injective₀ (dod_scale_ne u))]
  exact (dodecahedron_nonneg_dot_products (unitNorm_nonneg u) (unitNorm_max u)).1

/-- **Lemma 6.2** (`\label{ddcd}`, `Set.ncard` lower bound). -/
theorem dodecahedron_dotProductSet_ncard_ge (u : UnitSphere 2) :
    4 ≤ (dotProductSetFinset u dodecahedronSet).ncard := by
  rw [← coe_image_dot, Set.ncard_coe_finset]; exact dodecahedron_dotProductSet_card_ge u

/-- **Lemma 6.2** (`\label{ddcd}`, equality iff): $u \in S^2$ attains four dot products with
$\overline{\omega}_{20}$ iff $u \in \overline{\omega}_{12}$. -/
theorem dodecahedron_dotProductSet_card_eq_four_iff (u : UnitSphere 2) :
    (dodecahedronSet.image fun y ↦ ⟪(u : EuclideanSpace ℝ (Fin 3)), y.1⟫).card = 4 ↔
      u ∈ icosahedronSet := by
  rw [dod_dot_image_eq, card_image_of_injective _ (mul_right_injective₀ (dod_scale_ne u)),
    (dodecahedron_nonneg_dot_products (unitNorm_nonneg u) (unitNorm_max u)).2,
    unitNorm_mem_A1_iff]

/-- **Lemma 6.2** (`\label{ddcd}`, `Set.ncard` equality iff). -/
theorem dodecahedron_dotProductSet_ncard_eq_four_iff (u : UnitSphere 2) :
    (dotProductSetFinset u dodecahedronSet).ncard = 4 ↔ u ∈ icosahedronSet := by
  rw [← coe_image_dot, Set.ncard_coe_finset]; exact dodecahedron_dotProductSet_card_eq_four_iff u

/-- Explicit dot-product set $D(u, \overline{\omega}_{20})$ for $u \in \overline{\omega}_{12}$. -/
theorem dotProductSetFinset_dodecahedronSet_of_mem_icosahedronSet {u : UnitSphere 2}
    (hu : u ∈ icosahedronSet) :
    dotProductSetFinset u dodecahedronSet =
      {-(phi + 1) / Real.sqrt (3 * phi + 6), (-phi + 1) / Real.sqrt (3 * phi + 6),
        (phi - 1) / Real.sqrt (3 * phi + 6), (phi + 1) / Real.sqrt (3 * phi + 6)} := by
  rw [← coe_image_dot, dod_dot_image_eq]
  rcases ico_unitMax_and_norm hu with ⟨hm, hn⟩
  rw [hm, dodecahedronRawSet_dotProducts_of_mem_A1 hn]
  simp only [image_insert, image_singleton, coe_insert, coe_singleton]
  have hs (x : ℝ) : (1 / Real.sqrt 3 * (phi / Real.sqrt (phi + 2))) * x =
      (phi * x) / Real.sqrt (3 * phi + 6) := by rw [← sqrt3_mul_sqrt_phi2]; ring
  have hsq : phi * phi = phi + 1 := by rw [← sq]; exact Real.goldenRatio_sq
  have hmul : phi * (1 / phi ^ 2) = phi - 1 := by rw [phi_mul_inv_phi_sq, inv_phi_eq]
  have hmul' : phi * (-1 / phi ^ 2) = -(phi - 1) := by
    rw [neg_div, mul_neg, phi_mul_inv_phi_sq, inv_phi_eq]
  simp only [hs, mul_neg, hsq, hmul, hmul']
  refine congrArg₂ insert (by ring)
    (congrArg₂ insert (by ring) (congrArg₂ insert (by ring) (congrArg singleton (by ring))))

/-- Exact characterization of the candidate minimizer set $\mathcal{D} = \overline{\omega}_{12}$
for the dodecahedron potential. -/
theorem dotProductSetFinset_dodecahedronSet_subset_iff (u : UnitSphere 2) :
    dotProductSetFinset u dodecahedronSet ⊆ Set.range icoDodecaDotNodes ↔ u ∈ icosahedronSet := by
  refine ⟨fun hsub ↦ ?_, fun hu ↦ ?_⟩
  · have hle : (dotProductSetFinset u dodecahedronSet).ncard ≤ 4 :=
      (Set.ncard_le_ncard hsub (Set.finite_range _)).trans ncard_range_icoDodecaDotNodes_le
    exact (dodecahedron_dotProductSet_ncard_eq_four_iff u).mp
      (le_antisymm hle (dodecahedron_dotProductSet_ncard_ge u))
  · rw [dotProductSetFinset_dodecahedronSet_of_mem_icosahedronSet hu, range_icoDodecaDotNodes]

/-! ### 3. Antipodality, Candidate Sets, and Universal Potential Sums -/

/-- The regular icosahedron $\overline{\omega}_{12}$ is non-empty. -/
theorem icosahedronSet_nonempty : icosahedronSet.Nonempty :=
  ⟨icosahedronPoint (0, false, false), icosahedronSet_def ▸ mem_image_of_mem _ (mem_univ _)⟩

/-- The regular dodecahedron $\overline{\omega}_{20}$ is non-empty. -/
theorem dodecahedronSet_nonempty : dodecahedronSet.Nonempty :=
  ⟨dodecahedronPoint (.inl (false, false, false)),
    dodecahedronSet_def ▸ mem_image_of_mem _ (mem_univ _)⟩

private lemma flipVec_true (v : EuclideanSpace ℝ (Fin 3)) : flipVec (fun _ ↦ true) v = -v := by
  rw [euclid3_eq_coords v, flipVec_euclid3]
  ext i; fin_cases i <;> simp

/-- The regular icosahedron $\overline{\omega}_{12}$ is closed under negation. -/
theorem icosahedronSet_antipodal : ∀ u ∈ icosahedronSet,
    ∃ v ∈ icosahedronSet, (v : EuclideanSpace ℝ (Fin 3)) = -(u : EuclideanSpace ℝ (Fin 3)) := by
  rintro u hu; rcases mem_image.mp (icosahedronSet_def ▸ hu) with ⟨p, -, rfl⟩
  refine ⟨icosahedronPoint (flipIcoIdx (fun _ ↦ true) p),
    icosahedronSet_def ▸ mem_image_of_mem _ (mem_univ _), ?_⟩
  rw [icosahedronPoint_coe, icosahedronPoint_coe, ← flipVec_icosahedronRawVec, ← flipVec_smul,
    flipVec_true]

/-- Any indexing of $\overline{\omega}_{12}$ is antipodal (`IsAntipodal`). -/
theorem icosahedron_isAntipodal {N : ℕ} (e : Fin N ≃ icosahedronSet) :
    IsAntipodal (fun i ↦ (e i).1) := by
  rw [isAntipodal_iff]; intro i; obtain ⟨v, hv, heq⟩ := icosahedronSet_antipodal _ (e i).2
  exact ⟨e.symm ⟨v, hv⟩, by simpa using heq⟩

/-- The regular dodecahedron $\overline{\omega}_{20}$ is closed under negation. -/
theorem dodecahedronSet_antipodal : ∀ u ∈ dodecahedronSet,
    ∃ v ∈ dodecahedronSet, (v : EuclideanSpace ℝ (Fin 3)) = -(u : EuclideanSpace ℝ (Fin 3)) := by
  rintro u hu; rcases mem_image.mp (dodecahedronSet_def ▸ hu) with ⟨p, -, rfl⟩
  refine ⟨dodecahedronPoint (flipDodIdx (fun _ ↦ true) p),
    dodecahedronSet_def ▸ mem_image_of_mem _ (mem_univ _), ?_⟩
  rw [dodecahedronPoint_coe, dodecahedronPoint_coe, ← flipVec_dodecahedronRawVec, ← flipVec_smul,
    flipVec_true]

/-- Any indexing of $\overline{\omega}_{20}$ is antipodal (`IsAntipodal`). -/
theorem dodecahedron_isAntipodal {N : ℕ} (e : Fin N ≃ dodecahedronSet) :
    IsAntipodal (fun i ↦ (e i).1) := by
  rw [isAntipodal_iff]; intro i; obtain ⟨v, hv, heq⟩ := dodecahedronSet_antipodal _ (e i).2
  exact ⟨e.symm ⟨v, hv⟩, by simpa using heq⟩

private lemma dotProductSet_eq_dotProductSetFinset {S : Finset (UnitSphere 2)} {N : ℕ}
    (e : Fin N ≃ S) (u : UnitSphere 2) :
    dotProductSet u (fun i ↦ (e i).1) = dotProductSetFinset u S := by
  ext t; simp only [mem_dotProductSet_iff, mem_dotProductSetFinset_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨(e i).1, (e i).2, hi⟩,
    fun ⟨y, hy, hy'⟩ ↦ ⟨e.symm ⟨y, hy⟩, by simpa using hy'⟩⟩

/-- Membership characterization for `minPotentialSet` of $\overline{\omega}_{12}$. -/
theorem mem_minPotentialSet_icosahedron_iff {N : ℕ} (e : Fin N ≃ icosahedronSet)
    (u : UnitSphere 2) :
    u ∈ minPotentialSet icoDodecaDotNodes (fun i ↦ (e i).1) ↔ u ∈ dodecahedronSet := by
  rw [mem_minPotentialSet_iff, dotProductSet_eq_dotProductSetFinset,
    dotProductSetFinset_icosahedronSet_subset_iff]

/-- Set equality $\mathcal{D} = \overline{\omega}_{20}$ for `minPotentialSet` of
$\overline{\omega}_{12}$. -/
theorem minPotentialSet_icosahedron_eq {N : ℕ} (e : Fin N ≃ icosahedronSet) :
    minPotentialSet icoDodecaDotNodes (fun i ↦ (e i).1) =
      (dodecahedronSet : Set (UnitSphere 2)) := by
  ext u; exact mem_minPotentialSet_icosahedron_iff e u

/-- Inclusion $\overline{\omega}_{20} \subseteq \mathcal{D}$ for `minPotentialSet` of
$\overline{\omega}_{12}$. -/
theorem dodecahedronSet_subset_minPotentialSet_icosahedron {N : ℕ} (e : Fin N ≃ icosahedronSet) :
    (dodecahedronSet : Set (UnitSphere 2)) ⊆
      minPotentialSet icoDodecaDotNodes (fun i ↦ (e i).1) :=
  (minPotentialSet_icosahedron_eq e).superset

/-- Membership characterization for `minPotentialSet` of $\overline{\omega}_{20}$. -/
theorem mem_minPotentialSet_dodecahedron_iff {N : ℕ} (e : Fin N ≃ dodecahedronSet)
    (u : UnitSphere 2) :
    u ∈ minPotentialSet icoDodecaDotNodes (fun i ↦ (e i).1) ↔ u ∈ icosahedronSet := by
  rw [mem_minPotentialSet_iff, dotProductSet_eq_dotProductSetFinset,
    dotProductSetFinset_dodecahedronSet_subset_iff]

/-- Set equality $\mathcal{D} = \overline{\omega}_{12}$ for `minPotentialSet` of
$\overline{\omega}_{20}$. -/
theorem minPotentialSet_dodecahedron_eq {N : ℕ} (e : Fin N ≃ dodecahedronSet) :
    minPotentialSet icoDodecaDotNodes (fun i ↦ (e i).1) =
      (icosahedronSet : Set (UnitSphere 2)) := by
  ext u; exact mem_minPotentialSet_dodecahedron_iff e u

/-- Inclusion $\overline{\omega}_{12} \subseteq \mathcal{D}$ for `minPotentialSet` of
$\overline{\omega}_{20}$. -/
theorem icosahedronSet_subset_minPotentialSet_dodecahedron {N : ℕ} (e : Fin N ≃ dodecahedronSet) :
    (icosahedronSet : Set (UnitSphere 2)) ⊆
      minPotentialSet icoDodecaDotNodes (fun i ↦ (e i).1) :=
  (minPotentialSet_dodecahedron_eq e).superset

private def cycIcoEquiv : Equiv.Perm (Fin 3 × Bool × Bool) :=
  ⟨fun p ↦ (p.1 + 1, p.2.1, p.2.2), fun p ↦ (p.1 - 1, p.2.1, p.2.2),
    fun (_, _, _) ↦ by simp, fun (_, _, _) ↦ by simp⟩

private def cycDodEquiv : Equiv.Perm ((Bool × Bool × Bool) ⊕ (Fin 3 × Bool × Bool)) :=
  ⟨fun q ↦ match q with
    | .inl (a, b, c) => .inl (b, c, a)
    | .inr (k, a, b) => .inr (k + 1, a, b),
   fun q ↦ match q with
    | .inl (a, b, c) => .inl (c, a, b)
    | .inr (k, a, b) => .inr (k - 1, a, b),
   fun q ↦ match q with | .inl (_, _, _) => rfl | .inr (_, _, _) => by simp,
   fun q ↦ match q with | .inl (_, _, _) => rfl | .inr (_, _, _) => by simp⟩

private def flipIcoEquiv (s : Fin 3 → Bool) : Equiv.Perm (Fin 3 × Bool × Bool) :=
  ⟨flipIcoIdx s, flipIcoIdx s, flipIcoIdx_invol s, flipIcoIdx_invol s⟩

private def flipDodEquiv (s : Fin 3 → Bool) :
    Equiv.Perm ((Bool × Bool × Bool) ⊕ (Fin 3 × Bool × Bool)) :=
  ⟨flipDodIdx s, flipDodIdx s, flipDodIdx_invol s, flipDodIdx_invol s⟩

private lemma iPt_cyc (q : Fin 3 × Bool × Bool) :
    (icosahedronPoint (cycIcoEquiv q)).1 = cycR (icosahedronPoint q).1 := by
  rw [icosahedronPoint_coe, icosahedronPoint_coe, cycR_smul, cycR_icosahedronRawVec]; rfl

private lemma iPt_flip (s : Fin 3 → Bool) (q : Fin 3 × Bool × Bool) :
    (icosahedronPoint (flipIcoEquiv s q)).1 = flipVec s (icosahedronPoint q).1 := by
  change (icosahedronPoint (flipIcoIdx s q)).1 = _
  rw [icosahedronPoint_coe, icosahedronPoint_coe, flipVec_smul, flipVec_icosahedronRawVec]

private lemma dPt_cyc (q : (Bool × Bool × Bool) ⊕ (Fin 3 × Bool × Bool)) :
    (dodecahedronPoint (cycDodEquiv q)).1 = cycR (dodecahedronPoint q).1 := by
  rcases q with ⟨a, b, c⟩ | ⟨k, a, b⟩
  · rw [dodecahedronPoint_coe, dodecahedronPoint_coe, cycR_smul, cycR_dodecahedronRawVec_inl]; rfl
  · rw [dodecahedronPoint_coe, dodecahedronPoint_coe, cycR_smul, cycR_dodecahedronRawVec_inr]; rfl

private lemma dPt_flip (s : Fin 3 → Bool) (q : (Bool × Bool × Bool) ⊕ (Fin 3 × Bool × Bool)) :
    (dodecahedronPoint (flipDodEquiv s q)).1 = flipVec s (dodecahedronPoint q).1 := by
  change (dodecahedronPoint (flipDodIdx s q)).1 = _
  rw [dodecahedronPoint_coe, dodecahedronPoint_coe, flipVec_smul, flipVec_dodecahedronRawVec]

private lemma sum_orbit_eq {α : Type*} [Fintype α] (e : Equiv.Perm α) (pt : α → UnitSphere 2)
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hT : ∀ u v, ⟪T u, T v⟫ = ⟪u, v⟫) (hpt : ∀ q, (pt (e q)).1 = T (pt q).1)
    (f : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ∑ q, f ⟪T v, (pt q).1⟫ = ∑ q, f ⟪v, (pt q).1⟫ :=
  (Equiv.sum_comp e fun q ↦ f ⟪T v, (pt q).1⟫).symm.trans <|
    Fintype.sum_congr _ _ fun q ↦ by change f ⟪T v, (pt (e q)).1⟫ = _; rw [hpt, hT]

private def icoSign (k : Fin 3) (a b : Bool) : Fin 3 → Bool :=
  match k with | 0 => ![false, a, b] | 1 => ![a, b, false] | 2 => ![b, false, a]

private lemma ico_orbit_const (F : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hcyc : ∀ v, F (cycR v) = F v) (hflip : ∀ s v, F (flipVec s v) = F v)
    {u : UnitSphere 2} (hu : u ∈ icosahedronSet) :
    F u.1 = F (icosahedronPoint (0, false, false)).1 := by
  rcases mem_image.mp (icosahedronSet_def ▸ hu) with ⟨⟨k, a, b⟩, -, rfl⟩
  have hf : (icosahedronPoint (k, a, b) : EuclideanSpace ℝ (Fin 3)) =
      flipVec (icoSign k a b) (icosahedronPoint (k, false, false)).1 := by
    rw [← iPt_flip]; congr 1
    rcases fin3_eq k with rfl | rfl | rfl <;> simp [flipIcoEquiv, icoSign]
  rw [hf, hflip]; rcases fin3_eq k with rfl | rfl | rfl
  · rfl
  · rw [show ((1 : Fin 3), false, false) = cycIcoEquiv (0, false, false) by rfl, iPt_cyc, hcyc]
  · rw [show ((2 : Fin 3), false, false) = cycIcoEquiv (cycIcoEquiv (0, false, false)) by rfl,
      iPt_cyc, iPt_cyc, hcyc, hcyc]

private lemma dod_orbit_const (F : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hcyc : ∀ v, F (cycR v) = F v) (hflip : ∀ s v, F (flipVec s v) = F v)
    {u : UnitSphere 2} (hu : u ∈ dodecahedronSet) :
    F u.1 = F (dodecahedronPoint (.inl (false, false, false))).1 ∨
      F u.1 = F (dodecahedronPoint (.inr (0, false, false))).1 := by
  rcases mem_image.mp (dodecahedronSet_def ▸ hu) with ⟨⟨a, b, c⟩ | ⟨k, a, b⟩, -, rfl⟩
  · left
    have hf : (dodecahedronPoint (.inl (a, b, c)) : EuclideanSpace ℝ (Fin 3)) =
        flipVec ![a, b, c] (dodecahedronPoint (.inl (false, false, false))).1 := by
      rw [← dPt_flip]; simp [flipDodEquiv]
    rw [hf, hflip]
  · right
    have hf : (dodecahedronPoint (.inr (k, a, b)) : EuclideanSpace ℝ (Fin 3)) =
        flipVec (icoSign k a b) (dodecahedronPoint (.inr (k, false, false))).1 := by
      rw [← dPt_flip]; congr 1
      rcases fin3_eq k with rfl | rfl | rfl <;> simp [flipDodEquiv, icoSign]
    rw [hf, hflip]; rcases fin3_eq k with rfl | rfl | rfl
    · rfl
    · rw [show Sum.inr ((1 : Fin 3), false, false) = cycDodEquiv (.inr (0, false, false)) by rfl,
        dPt_cyc, hcyc]
    · rw [show Sum.inr ((2 : Fin 3), false, false) =
          cycDodEquiv (cycDodEquiv (.inr (0, false, false))) by rfl, dPt_cyc, dPt_cyc, hcyc, hcyc]

private lemma sum_ico_eq (g : UnitSphere 2 → ℝ) :
    ∑ y ∈ icosahedronSet, g y = ∑ q : Fin 3 × Bool × Bool, g (icosahedronPoint q) :=
  icosahedronSet_def ▸ Finset.sum_image (fun _ _ _ _ h ↦ icosahedronPoint_injective h)

private lemma sum_dod_eq (g : UnitSphere 2 → ℝ) :
    ∑ y ∈ dodecahedronSet, g y =
      ∑ q : (Bool × Bool × Bool) ⊕ (Fin 3 × Bool × Bool), g (dodecahedronPoint q) :=
  dodecahedronSet_def ▸ Finset.sum_image (fun _ _ _ _ h ↦ dodecahedronPoint_injective h)

/-- Universal dot-product summation over $\overline{\omega}_{12}$ from any
$u \in \overline{\omega}_{12}$. -/
theorem sum_icosahedronSet_of_mem_icosahedronSet (f : ℝ → ℝ) {u : UnitSphere 2}
    (hu : u ∈ icosahedronSet) :
    ∑ y ∈ icosahedronSet, f ⟪(u : EuclideanSpace ℝ (Fin 3)), y.1⟫ =
      f 1 + f (-1) + 5 * f (1 / Real.sqrt 5) + 5 * f (-1 / Real.sqrt 5) := by
  rw [sum_ico_eq]
  rw [ico_orbit_const (fun v ↦ ∑ q : Fin 3 × Bool × Bool, f ⟪v, (icosahedronPoint q).1⟫)
    (sum_orbit_eq cycIcoEquiv _ inner_cycR iPt_cyc f)
    (fun s ↦ sum_orbit_eq (flipIcoEquiv s) _ (inner_flipVec_iso s) (iPt_flip s) f) hu]
  have hc : (1 / Real.sqrt (phi + 2)) * (1 / Real.sqrt (phi + 2)) = 1 / (phi + 2) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by linarith [Real.goldenRatio_pos])]
  have hsq : phi ^ 2 = phi + 1 := Real.goldenRatio_sq
  have hp2 : phi + 2 ≠ 0 := by linarith [Real.goldenRatio_pos]
  have h2 : phi / (phi + 2) = 1 / Real.sqrt 5 := inv_sqrt_five_eq_phi_div
  have hbase : icosahedronRawVec 0 false false = euclid3 0 1 phi := by
    rw [icosahedronRawVec_eq_euclid3]; simp
  have hp_one : (1 / (phi + 2)) * (1 + phi * phi) = 1 := by
    rw [one_div, inv_mul_eq_iff_eq_mul₀ hp2]; linear_combination hsq
  have hm_one : (1 / (phi + 2)) * (-1 + (-phi) * phi) = -1 := by
    rw [one_div, inv_mul_eq_iff_eq_mul₀ hp2]; linear_combination -hsq
  have hp_phi : (1 / (phi + 2)) * (-1 + phi * phi) = 1 / Real.sqrt 5 := by
    rw [← h2, show -1 + phi * phi = phi by linear_combination hsq]; ring
  have hm_phi : (1 / (phi + 2)) * (1 + (-phi) * phi) = -1 / Real.sqrt 5 := by
    rw [neg_div, ← h2, show 1 + (-phi) * phi = -phi by linear_combination -hsq]; ring
  have hin (k : Fin 3) (a b : Bool) :
      ⟪(icosahedronPoint (0, false, false)).1, (icosahedronPoint (k, a, b)).1⟫ =
        match k, a, b with
        | 0, false, false => 1 | 0, true, true => -1
        | 0, true, false => 1 / Real.sqrt 5 | 0, false, true => -1 / Real.sqrt 5
        | 1, _, false => 1 / Real.sqrt 5 | 1, _, true => -1 / Real.sqrt 5
        | 2, false, _ => 1 / Real.sqrt 5 | 2, true, _ => -1 / Real.sqrt 5 := by
    rw [icosahedronPoint_coe, icosahedronPoint_coe, hbase, real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, hc, inner_euclid3_icosahedronRawVec]
    rcases fin3_eq k with rfl | rfl | rfl <;> cases a <;> cases b <;>
      simp only [icoSgn_true, icoSgn_false, mul_zero, zero_add, one_mul, mul_one, neg_one_mul]
    · exact hp_one
    · exact hm_phi
    · exact hp_phi
    · exact hm_one
    · rw [← h2]; ring
    · rw [neg_div, ← h2]; ring
    · rw [← h2]; ring
    · rw [neg_div, ← h2]; ring
    · rw [← h2]; ring
    · rw [← h2]; ring
    · rw [neg_div, ← h2]; ring
    · rw [neg_div, ← h2]; ring
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, hin]; ring

/-- Universal dot-product summation over $\overline{\omega}_{20}$ from any
$u \in \overline{\omega}_{20}$. -/
theorem sum_dodecahedronSet_of_mem_dodecahedronSet (f : ℝ → ℝ) {u : UnitSphere 2}
    (hu : u ∈ dodecahedronSet) :
    ∑ y ∈ dodecahedronSet, f ⟪(u : EuclideanSpace ℝ (Fin 3)), y.1⟫ =
      f 1 + f (-1) + 6 * f (1 / 3) + 6 * f (-1 / 3) +
        3 * f (Real.sqrt 5 / 3) + 3 * f (-Real.sqrt 5 / 3) := by
  rw [sum_dod_eq]
  have hc : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (1 / 3 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hp1 := phi_add_inv_phi; have hp2 := phi_sub_inv_phi
  have hp3 := phi_sq_add_inv_phi_sq; have hp4 := phi_sq_sub_inv_phi_sq; have hp5 := phi_mul_inv_phi
  rcases dod_orbit_const (fun v ↦ ∑ q, f ⟪v, (dodecahedronPoint q).1⟫)
    (sum_orbit_eq cycDodEquiv _ inner_cycR dPt_cyc f)
    (fun s ↦ sum_orbit_eq (flipDodEquiv s) _ (inner_flipVec_iso s) (dPt_flip s) f) hu with h | h <;>
    rw [h]
  · have hbase : dodecahedronRawVec (.inl (false, false, false)) = euclid3 1 1 1 := by
      rw [dodecahedronRawVec_inl_eq_euclid3]; simp
    have hinl (a b c : Bool) :
        ⟪(dodecahedronPoint (.inl (false, false, false))).1,
          (dodecahedronPoint (.inl (a, b, c))).1⟫ =
          (1 / 3) * (icoSgn a + icoSgn b + icoSgn c) := by
      rw [dodecahedronPoint_coe, dodecahedronPoint_coe, hbase, real_inner_smul_left,
        real_inner_smul_right, ← mul_assoc, hc, inner_euclid3_dodecahedronRawVec_inl]
      ring
    have hinr (k : Fin 3) (a b : Bool) :
        ⟪(dodecahedronPoint (.inl (false, false, false))).1,
          (dodecahedronPoint (.inr (k, a, b))).1⟫ = match a, b with
            | false, false => Real.sqrt 5 / 3 | false, true => 1 / 3
            | true, false => -1 / 3 | true, true => -Real.sqrt 5 / 3 := by
      rw [dodecahedronPoint_coe, dodecahedronPoint_coe, hbase, real_inner_smul_left,
        real_inner_smul_right, ← mul_assoc, hc, inner_euclid3_dodecahedronRawVec_inr]
      rcases fin3_eq k with rfl | rfl | rfl <;> cases a <;> cases b <;>
        simp only [icoSgn_true, icoSgn_false, one_mul, mul_one, neg_mul] <;>
        (try rw [neg_div]) <;> linarith
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fintype.sum_bool, hinl, hinr, icoSgn_true, icoSgn_false]
    norm_num; ring
  · have hbase : dodecahedronRawVec (.inr (0, false, false)) = euclid3 0 phi (1 / phi) := by
      rw [dodecahedronRawVec_inr_eq_euclid3]; simp
    have hinl (a b c : Bool) :
        ⟪(dodecahedronPoint (.inr (0, false, false))).1,
          (dodecahedronPoint (.inl (a, b, c))).1⟫ = match b, c with
            | false, false => Real.sqrt 5 / 3 | false, true => 1 / 3
            | true, false => -1 / 3 | true, true => -Real.sqrt 5 / 3 := by
      rw [dodecahedronPoint_coe, dodecahedronPoint_coe, hbase, real_inner_smul_left,
        real_inner_smul_right, ← mul_assoc, hc, inner_euclid3_dodecahedronRawVec_inl]
      cases b <;> cases c <;>
        simp only [icoSgn_true, icoSgn_false, mul_zero, zero_add, one_mul, neg_one_mul] <;>
        (try rw [neg_div]) <;> linarith
    have hinr (k : Fin 3) (a b : Bool) :
        ⟪(dodecahedronPoint (.inr (0, false, false))).1,
          (dodecahedronPoint (.inr (k, a, b))).1⟫ = match k, a, b with
            | 0, false, false => 1 | 0, true, false => -Real.sqrt 5 / 3
            | 0, false, true => Real.sqrt 5 / 3 | 0, true, true => -1
            | 1, _, false => 1 / 3 | 1, _, true => -1 / 3
            | 2, false, _ => 1 / 3 | 2, true, _ => -1 / 3 := by
      rw [dodecahedronPoint_coe, dodecahedronPoint_coe, hbase, real_inner_smul_left,
        real_inner_smul_right, ← mul_assoc, hc, inner_euclid3_dodecahedronRawVec_inr]
      rcases fin3_eq k with rfl | rfl | rfl <;> cases a <;> cases b <;>
        simp only [icoSgn_true, icoSgn_false]
      · linarith [show 1 * phi * phi + 1 / phi * (1 / phi) = phi ^ 2 + (1 / phi) ^ 2 by ring]
      · linarith [show 1 * phi * phi + -1 / phi * (1 / phi) = phi ^ 2 - (1 / phi) ^ 2 by ring]
      · rw [neg_div]
        linarith [show -1 * phi * phi + 1 / phi * (1 / phi) = -(phi ^ 2 - (1 / phi) ^ 2) by ring]
      · linarith [show -1 * phi * phi + -1 / phi * (1 / phi) = -(phi ^ 2 + (1 / phi) ^ 2) by ring]
      all_goals
        simp only [mul_zero, zero_add, one_mul, neg_div, neg_mul,
          div_mul_cancel₀ _ Real.goldenRatio_ne_zero, hp5]
        ring
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fintype.sum_bool, hinl, hinr]; ring

/-- Universal dot-product summation over $\overline{\omega}_{12}$ from any
$u \in \overline{\omega}_{20}$. -/
theorem sum_icosahedronSet_of_mem_dodecahedronSet (f : ℝ → ℝ) {u : UnitSphere 2}
    (hu : u ∈ dodecahedronSet) :
    ∑ y ∈ icosahedronSet, f ⟪(u : EuclideanSpace ℝ (Fin 3)), y.1⟫ =
      3 * (f (icoDodecaDotNodes 0) + f (icoDodecaDotNodes 1) +
        f (icoDodecaDotNodes 2) + f (icoDodecaDotNodes 3)) := by
  rw [sum_ico_eq]
  have hc : (1 / Real.sqrt 3) * (1 / Real.sqrt (phi + 2)) = 1 / Real.sqrt (3 * phi + 6) := by
    rw [div_mul_div_comm, one_mul, sqrt3_mul_sqrt_phi2]
  have hinv := inv_phi_eq
  rcases dod_orbit_const (fun v ↦ ∑ q : Fin 3 × Bool × Bool, f ⟪v, (icosahedronPoint q).1⟫)
    (sum_orbit_eq cycIcoEquiv _ inner_cycR iPt_cyc f)
    (fun s ↦ sum_orbit_eq (flipIcoEquiv s) _ (inner_flipVec_iso s) (iPt_flip s) f) hu with h | h <;>
    rw [h]
  · have hbase : dodecahedronRawVec (.inl (false, false, false)) = euclid3 1 1 1 := by
      rw [dodecahedronRawVec_inl_eq_euclid3]; simp
    have hin (k : Fin 3) (a b : Bool) :
        ⟪(dodecahedronPoint (.inl (false, false, false))).1, (icosahedronPoint (k, a, b)).1⟫ =
          match a, b with
          | false, false => icoDodecaDotNodes 3 | true, false => icoDodecaDotNodes 2
          | false, true => icoDodecaDotNodes 1 | true, true => icoDodecaDotNodes 0 := by
      rw [dodecahedronPoint_coe, icosahedronPoint_coe, hbase, real_inner_smul_left,
        real_inner_smul_right, ← mul_assoc, hc, inner_euclid3_icosahedronRawVec]
      rcases fin3_eq k with rfl | rfl | rfl <;> cases a <;> cases b <;>
        simp only [icoSgn_true, icoSgn_false, icoDodecaDotNodes_zero, icoDodecaDotNodes_one,
          icoDodecaDotNodes_two, icoDodecaDotNodes_three] <;> ring
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, hin]; ring
  · have hbase : dodecahedronRawVec (.inr (0, false, false)) = euclid3 0 phi (1 / phi) := by
      rw [dodecahedronRawVec_inr_eq_euclid3]; simp
    have hin (k : Fin 3) (a b : Bool) :
        ⟪(dodecahedronPoint (.inr (0, false, false))).1, (icosahedronPoint (k, a, b)).1⟫ =
          match k, a, b with
          | 0, false, false => icoDodecaDotNodes 3 | 0, true, false => icoDodecaDotNodes 1
          | 0, false, true => icoDodecaDotNodes 2 | 0, true, true => icoDodecaDotNodes 0
          | 1, _, false => icoDodecaDotNodes 3 | 1, _, true => icoDodecaDotNodes 0
          | 2, false, _ => icoDodecaDotNodes 2 | 2, true, _ => icoDodecaDotNodes 1 := by
      have hs : Real.sqrt (3 * phi + 6) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (by linarith [Real.goldenRatio_pos])
      rw [dodecahedronPoint_coe, icosahedronPoint_coe, hbase, real_inner_smul_left,
        real_inner_smul_right, ← mul_assoc, hc, inner_euclid3_icosahedronRawVec]
      rcases fin3_eq k with rfl | rfl | rfl <;> cases a <;> cases b <;>
        (simp only [icoSgn_true, icoSgn_false, hinv, icoDodecaDotNodes_zero,
           icoDodecaDotNodes_one, icoDodecaDotNodes_two, icoDodecaDotNodes_three]
         field_simp [hs]
         first
         | ring1
         | (ring_nf; simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring1))
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, hin]; ring

/-- Universal dot-product summation over $\overline{\omega}_{20}$ from any
$u \in \overline{\omega}_{12}$. -/
theorem sum_dodecahedronSet_of_mem_icosahedronSet (f : ℝ → ℝ) {u : UnitSphere 2}
    (hu : u ∈ icosahedronSet) :
    ∑ y ∈ dodecahedronSet, f ⟪(u : EuclideanSpace ℝ (Fin 3)), y.1⟫ =
      5 * (f (icoDodecaDotNodes 0) + f (icoDodecaDotNodes 1) +
        f (icoDodecaDotNodes 2) + f (icoDodecaDotNodes 3)) := by
  rw [sum_dod_eq]
  rw [ico_orbit_const (fun v ↦ ∑ q, f ⟪v, (dodecahedronPoint q).1⟫)
    (sum_orbit_eq cycDodEquiv _ inner_cycR dPt_cyc f)
    (fun s ↦ sum_orbit_eq (flipDodEquiv s) _ (inner_flipVec_iso s) (dPt_flip s) f) hu]
  have hc : (1 / Real.sqrt (phi + 2)) * (1 / Real.sqrt 3) = 1 / Real.sqrt (3 * phi + 6) := by
    rw [div_mul_div_comm, one_mul, mul_comm (Real.sqrt (phi + 2)), sqrt3_mul_sqrt_phi2]
  have hinv := inv_phi_eq
  have hbase : icosahedronRawVec 0 false false = euclid3 0 1 phi := by
    rw [icosahedronRawVec_eq_euclid3]; simp
  have hinl (a b c : Bool) :
      ⟪(icosahedronPoint (0, false, false)).1, (dodecahedronPoint (.inl (a, b, c))).1⟫ =
        match b, c with
        | false, false => icoDodecaDotNodes 3 | true, false => icoDodecaDotNodes 2
        | false, true => icoDodecaDotNodes 1 | true, true => icoDodecaDotNodes 0 := by
    rw [icosahedronPoint_coe, dodecahedronPoint_coe, hbase, real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, hc, inner_euclid3_dodecahedronRawVec_inl]
    cases b <;> cases c <;>
      simp only [icoSgn_true, icoSgn_false, icoDodecaDotNodes_zero, icoDodecaDotNodes_one,
        icoDodecaDotNodes_two, icoDodecaDotNodes_three] <;> ring
  have hinr (k : Fin 3) (a b : Bool) :
      ⟪(icosahedronPoint (0, false, false)).1, (dodecahedronPoint (.inr (k, a, b))).1⟫ =
        match k, a, b with
        | 0, false, false => icoDodecaDotNodes 3 | 0, true, false => icoDodecaDotNodes 1
        | 0, false, true => icoDodecaDotNodes 2 | 0, true, true => icoDodecaDotNodes 0
        | 1, _, false => icoDodecaDotNodes 2 | 1, _, true => icoDodecaDotNodes 1
        | 2, false, _ => icoDodecaDotNodes 3 | 2, true, _ => icoDodecaDotNodes 0 := by
    have hs : Real.sqrt (3 * phi + 6) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by linarith [Real.goldenRatio_pos])
    have hneg_inv : (-1 : ℝ) / phi = -(phi - 1) := by rw [neg_div, hinv]
    rw [icosahedronPoint_coe, dodecahedronPoint_coe, hbase, real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, hc, inner_euclid3_dodecahedronRawVec_inr]
    rcases fin3_eq k with rfl | rfl | rfl <;> cases a <;> cases b <;>
      (simp only [icoSgn_true, icoSgn_false, hinv, hneg_inv, icoDodecaDotNodes_zero,
         icoDodecaDotNodes_one, icoDodecaDotNodes_two, icoDodecaDotNodes_three]
       field_simp [hs]
       first
       | ring1
       | (ring_nf; simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring1))
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fintype.sum_bool, hinl, hinr]; ring

/-! ### 4. Table 1 Index Sets and Spherical Design Strengths -/

/-- All positive odd integers belong to $\mathcal{I}_2(\overline{\omega}_{12})$. -/
theorem icosahedronSet_odd_mem_indexSetFinset {n : ℕ} (hodd : Odd n) :
    n ∈ indexSetFinset 2 icosahedronSet :=
  odd_mem_indexSetFinset_of_isAntipodal icosahedronSet_antipodal hodd

/-- All positive odd integers belong to $\mathcal{I}_2(\overline{\omega}_{20})$. -/
theorem dodecahedronSet_odd_mem_indexSetFinset {n : ℕ} (hodd : Odd n) :
    n ∈ indexSetFinset 2 dodecahedronSet :=
  odd_mem_indexSetFinset_of_isAntipodal dodecahedronSet_antipodal hodd

private def legStep (s : ℚ) (j : ℕ) (p : ℚ × ℚ) : ℚ × ℚ :=
  let a' := ((4 * j + 3 : ℚ) / (2 * j + 2)) * s * p.2 - ((2 * j + 1 : ℚ) / (2 * j + 2)) * p.1
  (a', ((4 * j + 5 : ℚ) / (2 * j + 3)) * a' - ((2 * j + 2 : ℚ) / (2 * j + 3)) * p.2)

private def legPair (s : ℚ) : ℕ → ℚ × ℚ | 0 => (1, 1) | j + 1 => legStep s j (legPair s j)

private lemma eval_gegenbauer2_step (n : ℕ) (t : ℝ) :
    (gegenbauerPoly 2 (n + 2)).eval t =
      ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) * t * (gegenbauerPoly 2 (n + 1)).eval t -
        (((n : ℝ) + 1) / ((n : ℝ) + 2)) * (gegenbauerPoly 2 n).eval t := by
  rw [gegenbauerPoly_def, Polynomial.sphericalGegenbauerPoly_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, ← gegenbauerPoly_def]
  have h1 : (2 * (n : ℝ) + ((2 + 1 : ℕ) : ℝ)) = 2 * (n : ℝ) + 3 := by push_cast; ring
  have h2 : ((n : ℝ) + ((2 + 1 : ℕ) : ℝ) - 1) = (n : ℝ) + 2 := by push_cast; ring
  rw [h1, h2]

private lemma eval_gegenbauer2_legPair (s : ℚ) {t : ℝ} (ht : t ^ 2 = (s : ℝ)) (j : ℕ) :
    (gegenbauerPoly 2 (2 * j)).eval t = ((legPair s j).1 : ℝ) ∧
      (gegenbauerPoly 2 (2 * j + 1)).eval t = ((legPair s j).2 : ℝ) * t := by
  induction j with
  | zero => simp [legPair]
  | succ j ih =>
    rcases ih with ⟨ihE, ihO⟩
    have heven : (gegenbauerPoly 2 (2 * (j + 1))).eval t = ((legPair s (j + 1)).1 : ℝ) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, eval_gegenbauer2_step, ihE, ihO]
      have hsq : t * (((legPair s j).2 : ℝ) * t) = ((legPair s j).2 : ℝ) * t ^ 2 := by ring
      rw [mul_assoc _ t, hsq, ht]; dsimp only [legPair, legStep]; push_cast; ring
    refine ⟨heven, ?_⟩
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, eval_gegenbauer2_step, ihO,
      show 2 * j + 1 + 1 = 2 * (j + 1) by omega, heven]
    dsimp only [legPair, legStep]; push_cast; ring

private lemma eval_gegenbauer2_neg_even (j : ℕ) (t : ℝ) :
    (gegenbauerPoly 2 (2 * j)).eval (-t) = (gegenbauerPoly 2 (2 * j)).eval t := by
  simp [gegenbauerPoly_eval_neg]

private lemma sum_icosahedronSet_gegenbauer2_even (j : ℕ) {x : UnitSphere 2}
    (hx : x ∈ icosahedronSet) :
    ∑ y ∈ icosahedronSet, (gegenbauerPoly 2 (2 * j)).eval ⟪x.1, y.1⟫ =
      2 * ((1 + 5 * (legPair (1 / 5) j).1 : ℚ) : ℝ) := by
  rw [sum_icosahedronSet_of_mem_icosahedronSet (fun t ↦ (gegenbauerPoly 2 (2 * j)).eval t) hx]
  have h1 : (gegenbauerPoly 2 (2 * j)).eval 1 = 1 := gegenbauerPoly_eval_one (by norm_num) _
  have hm1 : (gegenbauerPoly 2 (2 * j)).eval (-1) = 1 := by rw [eval_gegenbauer2_neg_even, h1]
  have ht : (1 / Real.sqrt 5) ^ 2 = ((1 / 5 : ℚ) : ℝ) := by
    rw [one_div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h1, hm1, neg_div, eval_gegenbauer2_neg_even, (eval_gegenbauer2_legPair (1 / 5) ht j).1]
  push_cast; ring

private lemma sum_dodecahedronSet_gegenbauer2_even (j : ℕ) {x : UnitSphere 2}
    (hx : x ∈ dodecahedronSet) :
    ∑ y ∈ dodecahedronSet, (gegenbauerPoly 2 (2 * j)).eval ⟪x.1, y.1⟫ =
      2 * ((1 + 6 * (legPair (1 / 9) j).1 + 3 * (legPair (5 / 9) j).1 : ℚ) : ℝ) := by
  rw [sum_dodecahedronSet_of_mem_dodecahedronSet (fun t ↦ (gegenbauerPoly 2 (2 * j)).eval t) hx]
  have h1 : (gegenbauerPoly 2 (2 * j)).eval 1 = 1 := gegenbauerPoly_eval_one (by norm_num) _
  have hm1 : (gegenbauerPoly 2 (2 * j)).eval (-1) = 1 := by rw [eval_gegenbauer2_neg_even, h1]
  have ht1 : (1 / 3 : ℝ) ^ 2 = ((1 / 9 : ℚ) : ℝ) := by norm_num
  have ht5 : (Real.sqrt 5 / 3) ^ 2 = ((5 / 9 : ℚ) : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h1, hm1, neg_div, eval_gegenbauer2_neg_even, neg_div, eval_gegenbauer2_neg_even,
    (eval_gegenbauer2_legPair (1 / 9) ht1 j).1, (eval_gegenbauer2_legPair (5 / 9) ht5 j).1]
  push_cast; ring

private lemma icosahedronSet_even_mem_indexSetFinset {j : ℕ} (hj : 1 ≤ j)
    (h0 : 1 + 5 * (legPair (1 / 5) j).1 = 0) :
    2 * j ∈ indexSetFinset 2 icosahedronSet := by
  refine (mem_indexSetFinset_iff _ _ _).mpr ⟨by omega, Finset.sum_eq_zero fun x hx ↦ ?_⟩
  rw [sum_icosahedronSet_gegenbauer2_even j hx, h0, Rat.cast_zero, mul_zero]

private lemma dodecahedronSet_even_mem_indexSetFinset {j : ℕ} (hj : 1 ≤ j)
    (h0 : 1 + 6 * (legPair (1 / 9) j).1 + 3 * (legPair (5 / 9) j).1 = 0) :
    2 * j ∈ indexSetFinset 2 dodecahedronSet := by
  refine (mem_indexSetFinset_iff _ _ _).mpr ⟨by omega, Finset.sum_eq_zero fun x hx ↦ ?_⟩
  rw [sum_dodecahedronSet_gegenbauer2_even j hx, h0, Rat.cast_zero, mul_zero]

/-- **Table 1** (`main.tex:298`): $\{1, 2, 3, 4, 5, 7, 8, 14\} \subseteq
\mathcal{I}_2(\overline{\omega}_{12})$ (strength $5$ spherical design with non-trivial indexes
$8$ and $14$). -/
theorem icosahedronSet_table1_indexSetFinset :
    ({1, 2, 3, 4, 5, 7, 8, 14} : Set ℕ) ⊆ indexSetFinset 2 icosahedronSet := by
  intro n hn; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact icosahedronSet_odd_mem_indexSetFinset (by decide)
    | exact icosahedronSet_even_mem_indexSetFinset (j := 1) (by omega)
        (by norm_num [legPair, legStep])
    | exact icosahedronSet_even_mem_indexSetFinset (j := 2) (by omega)
        (by norm_num [legPair, legStep])
    | exact icosahedronSet_even_mem_indexSetFinset (j := 4) (by omega)
        (by norm_num [legPair, legStep])
    | exact icosahedronSet_even_mem_indexSetFinset (j := 7) (by omega)
        (by norm_num [legPair, legStep])

/-- **Table 1** (`main.tex:299`): $\{1, 2, 3, 4, 5, 7, 8, 14\} \subseteq
\mathcal{I}_2(\overline{\omega}_{20})$ (strength $5$ spherical design with non-trivial indexes
$8$ and $14$). -/
theorem dodecahedronSet_table1_indexSetFinset :
    ({1, 2, 3, 4, 5, 7, 8, 14} : Set ℕ) ⊆ indexSetFinset 2 dodecahedronSet := by
  intro n hn; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact dodecahedronSet_odd_mem_indexSetFinset (by decide)
    | exact dodecahedronSet_even_mem_indexSetFinset (j := 1) (by omega)
        (by norm_num [legPair, legStep])
    | exact dodecahedronSet_even_mem_indexSetFinset (j := 2) (by omega)
        (by norm_num [legPair, legStep])
    | exact dodecahedronSet_even_mem_indexSetFinset (j := 4) (by omega)
        (by norm_num [legPair, legStep])
    | exact dodecahedronSet_even_mem_indexSetFinset (j := 7) (by omega)
        (by norm_num [legPair, legStep])

/-- Index-set condition `1 ≤ n ≤ 8, n ≠ 6` for $\overline{\omega}_{12}$ ($m = 4$). -/
theorem icosahedronSet_indexSetFinset_of_le_eight {n : ℕ} (h1 : 1 ≤ n) (h8 : n ≤ 8)
    (h6 : n ≠ 6) : n ∈ indexSetFinset 2 icosahedronSet :=
  icosahedronSet_table1_indexSetFinset (by interval_cases n <;> simp_all)

/-- Index-set condition `1 ≤ n ≤ 8, n ≠ 6` for $\overline{\omega}_{20}$ ($m = 4$). -/
theorem dodecahedronSet_indexSetFinset_of_le_eight {n : ℕ} (h1 : 1 ≤ n) (h8 : n ≤ 8)
    (h6 : n ≠ 6) : n ∈ indexSetFinset 2 dodecahedronSet :=
  dodecahedronSet_table1_indexSetFinset (by interval_cases n <;> simp_all)

/-- **Table 1** (`main.tex:298`, sharpness): $6 \notin \mathcal{I}_2(\overline{\omega}_{12})$. -/
theorem six_not_mem_indexSetFinset_icosahedronSet : 6 ∉ indexSetFinset 2 icosahedronSet := by
  rw [mem_indexSetFinset_iff]; rintro ⟨-, hsum⟩
  have hterm : ∀ x ∈ icosahedronSet,
      ∑ y ∈ icosahedronSet, (gegenbauerPoly 2 6).eval ⟪x.1, y.1⟫ =
        2 * ((1 + 5 * (legPair (1 / 5) 3).1 : ℚ) : ℝ) := fun x hx ↦
    sum_icosahedronSet_gegenbauer2_even 3 hx
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_icosahedronSet, nsmul_eq_mul] at hsum
  have hq : 1 + 5 * (legPair (1 / 5) 3).1 ≠ 0 := by norm_num [legPair, legStep]
  have hr : ((1 + 5 * (legPair (1 / 5) 3).1 : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
  exact hr (by nlinarith)

/-- **Table 1** (`main.tex:299`, sharpness): $6 \notin \mathcal{I}_2(\overline{\omega}_{20})$. -/
theorem six_not_mem_indexSetFinset_dodecahedronSet : 6 ∉ indexSetFinset 2 dodecahedronSet := by
  rw [mem_indexSetFinset_iff]; rintro ⟨-, hsum⟩
  have hterm : ∀ x ∈ dodecahedronSet,
      ∑ y ∈ dodecahedronSet, (gegenbauerPoly 2 6).eval ⟪x.1, y.1⟫ =
        2 * ((1 + 6 * (legPair (1 / 9) 3).1 + 3 * (legPair (5 / 9) 3).1 : ℚ) : ℝ) := fun x hx ↦
    sum_dodecahedronSet_gegenbauer2_even 3 hx
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_dodecahedronSet, nsmul_eq_mul] at hsum
  have hq : 1 + 6 * (legPair (1 / 9) 3).1 + 3 * (legPair (5 / 9) 3).1 ≠ 0 := by
    norm_num [legPair, legStep]
  have hr : ((1 + 6 * (legPair (1 / 9) 3).1 + 3 * (legPair (5 / 9) 3).1 : ℚ) : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr hq
  exact hr (by nlinarith)

/-- **Table 1** (`main.tex:298`): $\overline{\omega}_{12}$ is a spherical $5$-design and not a
spherical $6$-design. -/
theorem icosahedronSet_isSphericalDesign_five {N : ℕ} (e : Fin N ≃ icosahedronSet) :
    IsSphericalDesign 2 5 (fun i ↦ (e i).1) ∧ ¬ IsSphericalDesign 2 6 (fun i ↦ (e i).1) := by
  have hN : N = 12 := by simpa using Fintype.card_congr e
  subst hN
  rw [isSphericalDesign_iff_Icc_subset_indexSet (by omega) (by omega),
    isSphericalDesign_iff_Icc_subset_indexSet (by omega) (by omega),
    ← indexSetFinset_eq_indexSet icosahedronSet e]
  refine ⟨fun n ⟨h1, h5⟩ ↦ icosahedronSet_table1_indexSetFinset (by interval_cases n <;> simp),
    fun hsub ↦ six_not_mem_indexSetFinset_icosahedronSet (hsub ⟨by omega, by omega⟩)⟩

/-- **Table 1** (`main.tex:299`): $\overline{\omega}_{20}$ is a spherical $5$-design and not a
spherical $6$-design. -/
theorem dodecahedronSet_isSphericalDesign_five {N : ℕ} (e : Fin N ≃ dodecahedronSet) :
    IsSphericalDesign 2 5 (fun i ↦ (e i).1) ∧ ¬ IsSphericalDesign 2 6 (fun i ↦ (e i).1) := by
  have hN : N = 20 := by simpa using Fintype.card_congr e
  subst hN
  rw [isSphericalDesign_iff_Icc_subset_indexSet (by omega) (by omega),
    isSphericalDesign_iff_Icc_subset_indexSet (by omega) (by omega),
    ← indexSetFinset_eq_indexSet dodecahedronSet e]
  refine ⟨fun n ⟨h1, h5⟩ ↦ dodecahedronSet_table1_indexSetFinset (by interval_cases n <;> simp),
    fun hsub ↦ six_not_mem_indexSetFinset_dodecahedronSet (hsub ⟨by omega, by omega⟩)⟩

end Papers.arxiv_2210_04295
