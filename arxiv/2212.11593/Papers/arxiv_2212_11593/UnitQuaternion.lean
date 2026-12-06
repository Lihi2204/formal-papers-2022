module

/- Source paper attribution (adapted work):
   Adapted from: Liqun Qi, "Motion, Unit Dual Quaternion and Motion Optimization",
   arXiv:2212.11593 (v1), https://arxiv.org/abs/2212.11593. Copyright (c) 2022 Liqun Qi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2212_11593.Defs

/-!
# Unit Quaternions, Rotation Operators, and Basic Rotation Vectors

This module formalizes the real unit quaternion theory from Section 2 (lines 113–163) of
Liqun Qi, *Motion, Unit Dual Quaternion and Motion Optimization* (`arXiv:2212.11593v1`), building
on the shared definitions in `Papers.arxiv_2212_11593.Defs`:

1. **Quaternion inner product and unit quaternions**: algebraic properties of `quatInner`,
   polarization identity `p * star q + q * star p = (quatInner p q : ℍ[ℝ])`, orthogonality
   criterion, coordinate magnitude `norm_quaternion_eq`, nonzero quaternion inverse
   `inv_quaternion_eq`, norm-one characterization `mem_unitary_iff_norm_eq_one` of
   `unitary ℍ[ℝ]`, conjugation inverse laws `inv_coe_unitary` and `coe_inv_unitary`, and
   distinction `negOneUnitary ≠ 1`.
2. **UQ operator, rotation operator, and axis-angle representation**: properties of `uqOpRaw`,
   `uqOp`, and `rotOp`, signed axis-angle bridge `uqOpRaw_smul_of_norm_eq_one`, domain guards on
   `Real.arccos` and `Real.sqrt`, norm identity `‖rotOp q‖ = 2 * Real.arccos (q : ℍ[ℝ]).re`,
   strict `2π` bound `‖rotOp q‖ < 2 * Real.pi`, and existence of an axis-angle representation
   `rotOp q = θ • l` (`‖l‖ = 1`, `0 ≤ θ < 2π`) for every `q : unitary ℍ[ℝ]`.
3. **Basic rotation vectors, mutual inverses, surjectivity, and squaring laws**: coordinate norm
   `norm_euclideanSpace_fin_three`, norm and coordinate characterizations
   `mem_basicRotationSet_iff_norm_lt` and `mem_basicRotationSet_iff_coords` of
   `basicRotationSet`, mutual inverse bijection `basicRotationEquiv` between
   `{q : unitary ℍ[ℝ] // q ≠ negOneUnitary}` and `basicRotationSet`, global surjectivity
   `uqOp_surjective` (reaching `negOneUnitary` at angle `2π`), exceptional behavior at `-1`, and
   squaring formulas for unit and pure unit quaternions.
-/

public section

namespace Papers.arxiv_2212_11593

open DualNumber TrivSqZeroExt
open scoped Quaternion RealInnerProductSpace

/-! ### 1. Quaternion inner product and unit quaternions -/

section QuatInnerAndUnitary

/-- Symmetry of `quatInner`. -/
theorem quatInner_comm (p q : ℍ[ℝ]) :
    quatInner p q = quatInner q p := by
  rw [quatInner_def, quatInner_def, add_comm]

@[simp, grind =] theorem quatInner_zero_left (q : ℍ[ℝ]) : quatInner 0 q = 0 := by
  simp [quatInner_def]

@[simp, grind =] theorem quatInner_zero_right (p : ℍ[ℝ]) : quatInner p 0 = 0 := by
  simp [quatInner_def]

/-- `quatInner p q` equals twice the standard Euclidean inner product `inner ℝ p q`. -/
theorem quatInner_eq_two_inner (p q : ℍ[ℝ]) :
    quatInner p q = 2 * inner ℝ p q := by
  have hstar : q * star p = star (p * star q) := by simp
  rw [quatInner_def, hstar, Quaternion.re_add, Quaternion.re_star, Quaternion.inner_def, two_mul]

/-- The imaginary quaternion part of `p * star q + q * star p` vanishes identically. -/
theorem im_mul_star_add_mul_star (p q : ℍ[ℝ]) :
    (p * star q + q * star p).im = 0 := by
  have hstar : q * star p = star (p * star q) := by simp
  rw [hstar, Quaternion.self_add_star', Quaternion.im_coe]

/-- The three-dimensional Euclidean vector part of `p * star q + q * star p` vanishes. -/
theorem vecPart_mul_star_add_mul_star (p q : ℍ[ℝ]) :
    (p * star q + q * star p).vecPart = 0 := by
  have hstar : q * star p = star (p * star q) := by simp
  rw [hstar, Quaternion.self_add_star']
  ext i; fin_cases i <;> simp [Quaternion.vecPart_def]

/-- Polarization identity `p * star q + q * star p = (quatInner p q : ℍ[ℝ])` in `ℍ[ℝ]`. -/
theorem mul_star_add_mul_star_eq_coe_quatInner (p q : ℍ[ℝ]) :
    p * star q + q * star p = (quatInner p q : ℍ[ℝ]) := by
  conv_lhs => rw [← Quaternion.re_add_im (p * star q + q * star p)]
  rw [im_mul_star_add_mul_star, add_zero, quatInner_def]

/-- Two real quaternions have vanishing `quatInner` if and only if `p * star q + q * star p = 0`. -/
theorem quatInner_eq_zero_iff {p q : ℍ[ℝ]} :
    quatInner p q = 0 ↔ p * star q + q * star p = 0 := by
  rw [mul_star_add_mul_star_eq_coe_quatInner, ← Quaternion.coe_zero, Quaternion.coe_inj]

/-- A real quaternion belongs to `unitary ℍ[ℝ]` if and only if its Euclidean norm is `1`. -/
theorem mem_unitary_iff_norm_eq_one (q : ℍ[ℝ]) :
    q ∈ unitary ℍ[ℝ] ↔ ‖q‖ = 1 := by
  rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_eq_norm_mul_self]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_one]⟩
  nlinarith [norm_nonneg q]

/-- Every unit quaternion `q : unitary ℍ[ℝ]` has Euclidean norm `1`. -/
theorem norm_coe_unitary (q : unitary ℍ[ℝ]) :
    ‖(q : ℍ[ℝ])‖ = 1 :=
  (mem_unitary_iff_norm_eq_one (q : ℍ[ℝ])).mp q.2

/-- Every unit quaternion `q : unitary ℍ[ℝ]` has reduced norm `normSq (q : ℍ[ℝ]) = 1`. -/
theorem normSq_coe_unitary (q : unitary ℍ[ℝ]) :
    Quaternion.normSq (q : ℍ[ℝ]) = 1 :=
  (Quaternion.mem_unitary_iff_normSq_eq_one _).mp q.2

/-- For a unit quaternion `q : unitary ℍ[ℝ]`, the multiplicative inverse in `ℍ[ℝ]` equals the
conjugate `star (q : ℍ[ℝ])`. -/
theorem inv_coe_unitary (q : unitary ℍ[ℝ]) :
    (q : ℍ[ℝ])⁻¹ = star (q : ℍ[ℝ]) := by
  rw [Quaternion.inv_def, normSq_coe_unitary, inv_one, one_smul]

/-- Coercing the group inverse `q⁻¹ : unitary ℍ[ℝ]` to `ℍ[ℝ]` yields `star (q : ℍ[ℝ])`. -/
theorem coe_inv_unitary (q : unitary ℍ[ℝ]) :
    ((q⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) = star (q : ℍ[ℝ]) := by
  rfl

/-- Magnitude of a real quaternion `q : ℍ[ℝ]` in coordinates:
`‖q‖ = Real.sqrt (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)`. -/
theorem norm_quaternion_eq (q : ℍ[ℝ]) :
    ‖q‖ = Real.sqrt (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := by
  rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, ← sq,
    Real.sqrt_sq (norm_nonneg q)]

/-- Multiplicative inverse of a nonzero real quaternion `q : ℍ[ℝ]`:
`q⁻¹ = (‖q‖ ^ 2)⁻¹ • star q`. -/
theorem inv_quaternion_eq {q : ℍ[ℝ]} (hq : q ≠ 0) :
    q⁻¹ = (‖q‖ ^ 2)⁻¹ • star q := by
  have hnorm_sq : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  apply inv_eq_of_mul_eq_one_right
  rw [mul_smul_comm, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
    Quaternion.smul_coe, inv_mul_cancel₀ hnorm_sq, Quaternion.coe_one]

/-- `negOneUnitary` is distinct from `1 : unitary ℍ[ℝ]`. -/
theorem negOneUnitary_ne_one : negOneUnitary ≠ 1 := by
  intro h
  have hre : (negOneUnitary : ℍ[ℝ]).re = ((1 : unitary ℍ[ℝ]) : ℍ[ℝ]).re :=
    congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).re) h
  norm_num [coe_negOneUnitary] at hre

end QuatInnerAndUnitary

/-! ### 2. UQ operator, rotation operator, and axis-angle representation -/

section UQAndRotationOperators

@[simp, grind =]
theorem uqOpRaw_zero : uqOpRaw 0 = 1 := by
  simp [uqOpRaw_def]

/-- Formula for `uqOpRaw` on a nonzero rotation vector `r ≠ 0`. -/
theorem uqOpRaw_of_ne_zero {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    uqOpRaw r = Quaternion.mkVec (Real.cos (‖r‖ / 2)) (Real.sin (‖r‖ / 2) • (‖r‖⁻¹ • r)) := by
  simp [uqOpRaw_def, hr]

@[simp, grind =]
theorem uqOp_zero : uqOp 0 = 1 := by
  apply Subtype.ext
  rw [coe_uqOp, uqOpRaw_zero, OneMemClass.coe_one]

/-- Axis-angle bridge for `uqOpRaw`: for any unit axis `‖l‖ = 1` and any real angle
`θ : ℝ` (positive, zero, or negative), `uqOpRaw (θ • l) = Quaternion.axisAngleQuat l (θ / 2)`. -/
theorem uqOpRaw_smul_of_norm_eq_one {l : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1) (θ : ℝ) :
    uqOpRaw (θ • l) = Quaternion.axisAngleQuat l (θ / 2) := by
  rcases lt_trichotomy θ 0 with hneg | rfl | hpos
  · have hl0 : l ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hl; norm_num at hl
    have hsmul0 : θ • l ≠ 0 := smul_ne_zero hneg.ne hl0
    have hnorm : ‖θ • l‖ = -θ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg hneg, hl, mul_one]
    rw [uqOpRaw_of_ne_zero hsmul0, hnorm, Quaternion.axisAngleQuat_def,
      show (-θ) / 2 = -(θ / 2) by ring, Real.cos_neg, Real.sin_neg,
      smul_smul, smul_smul]
    congr 2
    have hθ : θ ≠ 0 := hneg.ne
    field_simp [hθ]
  · rw [zero_smul, uqOpRaw_zero, zero_div, Quaternion.axisAngleQuat_zero]
  · have hl0 : l ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hl; norm_num at hl
    have hsmul0 : θ • l ≠ 0 := smul_ne_zero hpos.ne' hl0
    have hnorm : ‖θ • l‖ = θ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hl, mul_one]
    rw [uqOpRaw_of_ne_zero hsmul0, hnorm, Quaternion.axisAngleQuat_def, smul_smul, smul_smul]
    congr 2
    field_simp [hpos.ne']

/-- Axis-angle bridge for `uqOp`: for any unit axis `‖l‖ = 1` and any signed angle
`θ : ℝ`, `(uqOp (θ • l) : ℍ[ℝ]) = Quaternion.axisAngleQuat l (θ / 2)`. -/
theorem coe_uqOp_smul_of_norm_eq_one {l : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1) (θ : ℝ) :
    ((uqOp (θ • l) : unitary ℍ[ℝ]) : ℍ[ℝ]) = Quaternion.axisAngleQuat l (θ / 2) := by
  rw [coe_uqOp, uqOpRaw_smul_of_norm_eq_one hl θ]

/-- Formula for `rotOp` when `(q : ℍ[ℝ]).re ^ 2 ≠ 1`. -/
theorem rotOp_of_re_sq_ne_one {q : unitary ℍ[ℝ]} (hq : (q : ℍ[ℝ]).re ^ 2 ≠ 1) :
    rotOp q =
      ((2 * Real.arccos (q : ℍ[ℝ]).re) /
        Real.sqrt ((q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 + (q : ℍ[ℝ]).imK ^ 2)) •
        (q : ℍ[ℝ]).vecPart := by
  simp [rotOp_def, hq]

/-- Formula for `rotOp` when `(q : ℍ[ℝ]).re ^ 2 = 1`. -/
theorem rotOp_of_re_sq_eq_one {q : unitary ℍ[ℝ]} (hq : (q : ℍ[ℝ]).re ^ 2 = 1) :
    rotOp q = 0 := by
  simp [rotOp_def, hq]

@[simp, grind =]
theorem rotOp_one : rotOp 1 = 0 :=
  rotOp_of_re_sq_eq_one (by simp)

@[simp, grind =]
theorem rotOp_negOneUnitary : rotOp negOneUnitary = 0 :=
  rotOp_of_re_sq_eq_one (by simp [coe_negOneUnitary])

/-- Sum of squares of the imaginary coordinates of `q : ℍ[ℝ]` equals `‖q.vecPart‖ ^ 2`. -/
theorem sum_im_sq_eq_norm_vecPart_sq (q : ℍ[ℝ]) :
    q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = ‖q.vecPart‖ ^ 2 := by
  have h1 : Quaternion.normSq q = q.re ^ 2 + ‖q.vecPart‖ ^ 2 := by
    conv_lhs => rw [← Quaternion.mkVec_re_vecPart q]
    rw [Quaternion.normSq_mkVec]
  have h2 : Quaternion.normSq q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 :=
    Quaternion.normSq_def' q
  linarith

/-- Domain guard for `Real.sqrt` and division in `rotOp`: when `(q : ℍ[ℝ]).re ^ 2 ≠ 1`,
the imaginary coordinate sum of squares is strictly positive. -/
theorem sum_im_sq_pos_of_re_sq_ne_one {q : unitary ℍ[ℝ]} (hq : (q : ℍ[ℝ]).re ^ 2 ≠ 1) :
    0 < (q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 + (q : ℍ[ℝ]).imK ^ 2 := by
  have hns : (q : ℍ[ℝ]).re ^ 2 +
      ((q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 + (q : ℍ[ℝ]).imK ^ 2) = 1 := by
    have h := normSq_coe_unitary q
    rw [Quaternion.normSq_def'] at h
    linarith
  have hnonneg : 0 ≤ (q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 + (q : ℍ[ℝ]).imK ^ 2 := by
    positivity
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · exfalso; apply hq; linarith
  · exact hpos

/-- Domain guard for `Real.arccos` in `rotOp`: when `(q : ℍ[ℝ]).re ^ 2 ≠ 1`,
`|(q : ℍ[ℝ]).re| < 1` (so `(q : ℍ[ℝ]).re ∈ (-1, 1)`). -/
theorem abs_re_lt_one_of_re_sq_ne_one {q : unitary ℍ[ℝ]} (hq : (q : ℍ[ℝ]).re ^ 2 ≠ 1) :
    |(q : ℍ[ℝ]).re| < 1 := by
  have hpos := sum_im_sq_pos_of_re_sq_ne_one hq
  have hns : (q : ℍ[ℝ]).re ^ 2 +
      ((q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 + (q : ℍ[ℝ]).imK ^ 2) = 1 := by
    have h := normSq_coe_unitary q
    rw [Quaternion.normSq_def'] at h
    linarith
  have hlt : |(q : ℍ[ℝ]).re| ^ 2 < 1 ^ 2 := by rw [sq_abs]; linarith
  nlinarith [abs_nonneg (q : ℍ[ℝ]).re]

/-- A unit quaternion satisfies `(q : ℍ[ℝ]).re ^ 2 = 1` if and only if `q = 1` or
`q = negOneUnitary`. -/
theorem re_sq_eq_one_iff (q : unitary ℍ[ℝ]) :
    (q : ℍ[ℝ]).re ^ 2 = 1 ↔ q = 1 ∨ q = negOneUnitary := by
  refine ⟨fun hre ↦ ?_, ?_⟩
  · have hns := normSq_coe_unitary q
    rw [Quaternion.normSq_def'] at hns
    have hI2 : (q : ℍ[ℝ]).imI ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (q : ℍ[ℝ]).imJ, sq_nonneg (q : ℍ[ℝ]).imK]
    have hJ2 : (q : ℍ[ℝ]).imJ ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (q : ℍ[ℝ]).imI, sq_nonneg (q : ℍ[ℝ]).imK]
    have hK2 : (q : ℍ[ℝ]).imK ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (q : ℍ[ℝ]).imI, sq_nonneg (q : ℍ[ℝ]).imJ]
    have hI : (q : ℍ[ℝ]).imI = 0 := by nlinarith [sq_nonneg (q : ℍ[ℝ]).imI]
    have hJ : (q : ℍ[ℝ]).imJ = 0 := by nlinarith [sq_nonneg (q : ℍ[ℝ]).imJ]
    have hK : (q : ℍ[ℝ]).imK = 0 := by nlinarith [sq_nonneg (q : ℍ[ℝ]).imK]
    rcases sq_eq_one_iff.mp hre with h1 | hneg1
    · left; apply Subtype.ext; ext <;> simp [h1, hI, hJ, hK]
    · right; apply Subtype.ext; ext <;> simp [hneg1, hI, hJ, hK]
  · rintro (rfl | rfl) <;> simp

/-- Norm of `rotOp q` when `(q : ℍ[ℝ]).re ^ 2 ≠ 1`:
`‖rotOp q‖ = 2 * Real.arccos (q : ℍ[ℝ]).re`. -/
theorem norm_rotOp_of_re_sq_ne_one {q : unitary ℍ[ℝ]} (hq : (q : ℍ[ℝ]).re ^ 2 ≠ 1) :
    ‖rotOp q‖ = 2 * Real.arccos (q : ℍ[ℝ]).re := by
  have hvpos : 0 < ‖(q : ℍ[ℝ]).vecPart‖ ^ 2 := by
    rw [← sum_im_sq_eq_norm_vecPart_sq]; exact sum_im_sq_pos_of_re_sq_ne_one hq
  have hv : 0 < ‖(q : ℍ[ℝ]).vecPart‖ := by nlinarith [norm_nonneg (q : ℍ[ℝ]).vecPart]
  have hac : 0 ≤ Real.arccos (q : ℍ[ℝ]).re := Real.arccos_nonneg (q : ℍ[ℝ]).re
  rw [rotOp_of_re_sq_ne_one hq, sum_im_sq_eq_norm_vecPart_sq,
    Real.sqrt_sq (norm_nonneg _), norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hv.ne']

/-- `rotOp q` vanishes if and only if `q = 1` or `q = negOneUnitary`. -/
theorem rotOp_eq_zero_iff (q : unitary ℍ[ℝ]) :
    rotOp q = 0 ↔ q = 1 ∨ q = negOneUnitary := by
  by_cases hq : (q : ℍ[ℝ]).re ^ 2 = 1
  · rw [rotOp_of_re_sq_eq_one hq, eq_self, true_iff]
    exact (re_sq_eq_one_iff q).mp hq
  · refine ⟨fun h0 ↦ ?_, fun hor ↦ absurd ((re_sq_eq_one_iff q).mpr hor) hq⟩
    exfalso
    have hnorm := norm_rotOp_of_re_sq_ne_one hq
    rw [h0, norm_zero] at hnorm
    have habs := abs_lt.mp (abs_re_lt_one_of_re_sq_ne_one hq)
    have hac_pos : 0 < Real.arccos (q : ℍ[ℝ]).re :=
      calc (0 : ℝ) = Real.arccos 1 := Real.arccos_one.symm
        _ < Real.arccos (q : ℍ[ℝ]).re :=
          Real.strictAntiOn_arccos ⟨habs.1.le, habs.2.le⟩ ⟨by norm_num, le_rfl⟩ habs.2
    linarith

/-- For every unit quaternion `q : unitary ℍ[ℝ]`, the Euclidean norm of `rotOp q` is strictly less
than `2 * Real.pi`. -/
theorem norm_rotOp_lt_two_pi (q : unitary ℍ[ℝ]) :
    ‖rotOp q‖ < 2 * Real.pi := by
  by_cases hq : (q : ℍ[ℝ]).re ^ 2 = 1
  · rw [rotOp_of_re_sq_eq_one hq, norm_zero]
    positivity
  · rw [norm_rotOp_of_re_sq_ne_one hq]
    have habs := abs_lt.mp (abs_re_lt_one_of_re_sq_ne_one hq)
    have hac_lt : Real.arccos (q : ℍ[ℝ]).re < Real.pi :=
      calc Real.arccos (q : ℍ[ℝ]).re < Real.arccos (-1) :=
            Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨habs.1.le, habs.2.le⟩ habs.1
        _ = Real.pi := Real.arccos_neg_one
    linarith

private lemma norm_stdAxis0 :
    ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))]

/-- Existence of a unit-axis and angle representation `rotOp q = θ • l` (`‖l‖ = 1`, `0 ≤ θ < 2π`)
for every unit quaternion `q : unitary ℍ[ℝ]`. -/
theorem exists_axis_angle_rotOp (q : unitary ℍ[ℝ]) :
    ∃ (l : EuclideanSpace ℝ (Fin 3)) (θ : ℝ),
      ‖l‖ = 1 ∧ 0 ≤ θ ∧ θ < 2 * Real.pi ∧ rotOp q = θ • l := by
  by_cases hre : (q : ℍ[ℝ]).re ^ 2 = 1
  · refine ⟨WithLp.toLp 2 ![1, 0, 0], 0, norm_stdAxis0, le_rfl, by positivity, ?_⟩
    rw [rotOp_of_re_sq_eq_one hre, zero_smul]
  · set v := (q : ℍ[ℝ]).vecPart
    set θ := 2 * Real.arccos (q : ℍ[ℝ]).re
    have hvpos : 0 < ‖v‖ ^ 2 := by
      rw [← sum_im_sq_eq_norm_vecPart_sq]; exact sum_im_sq_pos_of_re_sq_ne_one hre
    have hv : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
    set l := ‖v‖⁻¹ • v
    have hl : ‖l‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne']
    have hrot : rotOp q = θ • l := by
      rw [rotOp_of_re_sq_ne_one hre, sum_im_sq_eq_norm_vecPart_sq,
        Real.sqrt_sq (norm_nonneg v), div_eq_mul_inv, mul_smul]
    have hθ_nonneg : 0 ≤ θ := mul_nonneg (by norm_num) (Real.arccos_nonneg _)
    have hθ_lt : θ < 2 * Real.pi := by
      dsimp [θ]
      rw [← norm_rotOp_of_re_sq_ne_one hre]
      exact norm_rotOp_lt_two_pi q
    exact ⟨l, θ, hl, hθ_nonneg, hθ_lt, hrot⟩

end UQAndRotationOperators

/-! ### 3. Basic rotation vectors, mutual inverses, surjectivity, and squaring -/

section BasicRotations

/-- Euclidean norm of a vector `v : EuclideanSpace ℝ (Fin 3)` in coordinates:
`‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)`. -/
theorem norm_euclideanSpace_fin_three (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  have hsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg v)]

/-- Membership in `basicRotationSet` is equivalent to `‖r‖ < 2 * Real.pi`. -/
theorem mem_basicRotationSet_iff_norm_lt {r : EuclideanSpace ℝ (Fin 3)} :
    r ∈ basicRotationSet ↔ ‖r‖ < 2 * Real.pi := by
  rw [mem_basicRotationSet_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · nlinarith [norm_nonneg r, Real.pi_pos]
  · have h2pi : (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 := by ring
    rw [← h2pi]
    exact pow_lt_pow_left₀ h (norm_nonneg r) two_ne_zero

/-- Coordinate characterization of `basicRotationSet`:
`r ∈ basicRotationSet ↔ r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 < 4 * Real.pi ^ 2`. -/
theorem mem_basicRotationSet_iff_coords {r : EuclideanSpace ℝ (Fin 3)} :
    r ∈ basicRotationSet ↔ r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 < 4 * Real.pi ^ 2 := by
  rw [mem_basicRotationSet_iff, norm_euclideanSpace_fin_three, Real.sq_sqrt (by positivity)]

/-- The zero rotation vector lies in `basicRotationSet`. -/
theorem zero_mem_basicRotationSet :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ basicRotationSet :=
  mem_basicRotationSet_iff_norm_lt.mpr (by rw [norm_zero]; positivity)

/-- For every unit quaternion `q : unitary ℍ[ℝ]`, `rotOp q` is a basic rotation vector. -/
theorem rotOp_mem_basicRotationSet (q : unitary ℍ[ℝ]) :
    rotOp q ∈ basicRotationSet :=
  mem_basicRotationSet_iff_norm_lt.mpr (norm_rotOp_lt_two_pi q)

/-- Right-inverse property on non-exceptional unit quaternions: for every `q : unitary ℍ[ℝ]` with
`q ≠ negOneUnitary`, `uqOp (rotOp q) = q`. -/
theorem uqOp_rotOp {q : unitary ℍ[ℝ]} (hq : q ≠ negOneUnitary) :
    uqOp (rotOp q) = q := by
  by_cases hre : (q : ℍ[ℝ]).re ^ 2 = 1
  · rcases (re_sq_eq_one_iff q).mp hre with rfl | hneg
    · rw [rotOp_one, uqOp_zero]
    · exact absurd hneg hq
  · set v := (q : ℍ[ℝ]).vecPart
    set θ := 2 * Real.arccos (q : ℍ[ℝ]).re
    have hvpos : 0 < ‖v‖ ^ 2 := by
      rw [← sum_im_sq_eq_norm_vecPart_sq]; exact sum_im_sq_pos_of_re_sq_ne_one hre
    have hv : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
    set l := ‖v‖⁻¹ • v
    have hl : ‖l‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne']
    have hrot : rotOp q = θ • l := by
      rw [rotOp_of_re_sq_ne_one hre, sum_im_sq_eq_norm_vecPart_sq,
        Real.sqrt_sq (norm_nonneg v), div_eq_mul_inv, mul_smul]
    have habs := abs_lt.mp (abs_re_lt_one_of_re_sq_ne_one hre)
    have hnorm_v : Real.sqrt (1 - (q : ℍ[ℝ]).re ^ 2) = ‖v‖ := by
      have h1 : 1 - (q : ℍ[ℝ]).re ^ 2 = ‖v‖ ^ 2 := by
        have hns := normSq_coe_unitary q
        have hmv : Quaternion.normSq (q : ℍ[ℝ]) = (q : ℍ[ℝ]).re ^ 2 + ‖v‖ ^ 2 := by
          conv_lhs => rw [← Quaternion.mkVec_re_vecPart (q : ℍ[ℝ])]
          rw [Quaternion.normSq_mkVec]
        linarith
      rw [h1, Real.sqrt_sq (norm_nonneg v)]
    apply Subtype.ext
    rw [hrot, coe_uqOp_smul_of_norm_eq_one hl θ, Quaternion.axisAngleQuat_def,
      show θ / 2 = Real.arccos (q : ℍ[ℝ]).re by dsimp [θ]; ring,
      Real.cos_arccos habs.1.le habs.2.le, Real.sin_arccos, hnorm_v,
      show l = ‖v‖⁻¹ • v from rfl, smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
    exact Quaternion.mkVec_re_vecPart (q : ℍ[ℝ])

/-- Left-inverse property on basic rotation vectors: for every `r ∈ basicRotationSet`,
`rotOp (uqOp r) = r`. -/
theorem rotOp_uqOp {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ basicRotationSet) :
    rotOp (uqOp r) = r := by
  by_cases hr0 : r = 0
  · rw [hr0, uqOp_zero, rotOp_one]
  · have hnorm_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    have hnorm_lt : ‖r‖ < 2 * Real.pi := mem_basicRotationSet_iff_norm_lt.mp hr
    set φ := ‖r‖ / 2
    have hφ_pos : 0 < φ := by dsimp [φ]; linarith
    have hφ_lt : φ < Real.pi := by dsimp [φ]; linarith
    have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
    have hunit : ‖‖r‖⁻¹ • r‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hre : ((uqOp r : unitary ℍ[ℝ]) : ℍ[ℝ]).re = Real.cos φ := by
      rw [coe_uqOp, uqOpRaw_of_ne_zero hr0, Quaternion.re_mkVec]
    have hvec : ((uqOp r : unitary ℍ[ℝ]) : ℍ[ℝ]).vecPart = Real.sin φ • (‖r‖⁻¹ • r) := by
      rw [coe_uqOp, uqOpRaw_of_ne_zero hr0, Quaternion.vecPart_mkVec]
    have hre_ne : ((uqOp r : unitary ℍ[ℝ]) : ℍ[ℝ]).re ^ 2 ≠ 1 := by
      rw [hre]
      have hcs := Real.cos_sq_add_sin_sq φ
      intro h1
      nlinarith
    have hsqrt :
        Real.sqrt (((uqOp r : unitary ℍ[ℝ]) : ℍ[ℝ]).imI ^ 2 +
          ((uqOp r : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ ^ 2 +
          ((uqOp r : unitary ℍ[ℝ]) : ℍ[ℝ]).imK ^ 2) = Real.sin φ := by
      rw [sum_im_sq_eq_norm_vecPart_sq, Real.sqrt_sq (norm_nonneg _), hvec,
        norm_smul, Real.norm_of_nonneg hsin_pos.le, hunit, mul_one]
    rw [rotOp_of_re_sq_ne_one hre_ne, hre, hvec, hsqrt,
      Real.arccos_cos hφ_pos.le hφ_lt.le, smul_smul, smul_smul]
    have hcoeff : (2 * φ / Real.sin φ) * Real.sin φ * ‖r‖⁻¹ = 1 := by
      rw [div_mul_cancel₀ _ hsin_pos.ne']
      dsimp [φ]
      field_simp [hnorm_pos.ne']
    rw [hcoeff, one_smul]

/-- Combined mutual inverse statement for `uqOp` and `rotOp` between non-exceptional unit
quaternions `{q : unitary ℍ[ℝ] | q ≠ negOneUnitary}` and `basicRotationSet`. -/
theorem uqOp_rotOp_and_rotOp_uqOp :
    (∀ q : unitary ℍ[ℝ], q ≠ negOneUnitary → uqOp (rotOp q) = q) ∧
      (∀ r ∈ basicRotationSet, rotOp (uqOp r) = r) :=
  ⟨fun _ hq ↦ uqOp_rotOp hq, fun _ hr ↦ rotOp_uqOp hr⟩

/-- For every basic rotation vector `r ∈ basicRotationSet`, `uqOp r ≠ negOneUnitary`. -/
theorem uqOp_ne_negOneUnitary_of_mem_basicRotationSet {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ basicRotationSet) : uqOp r ≠ negOneUnitary := by
  intro h
  have hr0 : r = 0 := by
    calc r = rotOp (uqOp r) := (rotOp_uqOp hr).symm
      _ = rotOp negOneUnitary := by rw [h]
      _ = 0 := rotOp_negOneUnitary
  rw [hr0, uqOp_zero] at h
  exact negOneUnitary_ne_one h.symm

/-- Explicit equivalence between non-exceptional unit quaternions
`{q : unitary ℍ[ℝ] // q ≠ negOneUnitary}` and basic rotation vectors `basicRotationSet`. -/
@[nolint defsWithUnderscore]
noncomputable def basicRotationEquiv :
    {q : unitary ℍ[ℝ] // q ≠ negOneUnitary} ≃ basicRotationSet where
  toFun q := ⟨rotOp q.1, rotOp_mem_basicRotationSet q.1⟩
  invFun r := ⟨uqOp r.1, uqOp_ne_negOneUnitary_of_mem_basicRotationSet r.2⟩
  left_inv q := Subtype.ext (uqOp_rotOp q.2)
  right_inv r := Subtype.ext (rotOp_uqOp r.2)

@[simp, grind =]
theorem basicRotationEquiv_apply (q : {q : unitary ℍ[ℝ] // q ≠ negOneUnitary}) :
    (basicRotationEquiv q : EuclideanSpace ℝ (Fin 3)) = rotOp q.1 := by
  rfl

@[simp, grind =]
theorem basicRotationEquiv_symm_apply (r : basicRotationSet) :
    (basicRotationEquiv.symm r : unitary ℍ[ℝ]) = uqOp r.1 := by
  rfl

/-- Exceptional behavior at `-1`: `uqOp (rotOp negOneUnitary) = 1 ≠ negOneUnitary`. -/
theorem uqOp_rotOp_negOneUnitary :
    uqOp (rotOp negOneUnitary) = 1 ∧ uqOp (rotOp negOneUnitary) ≠ negOneUnitary := by
  rw [rotOp_negOneUnitary, uqOp_zero]
  exact ⟨rfl, negOneUnitary_ne_one.symm⟩

/-- Surjectivity of `uqOp : EuclideanSpace ℝ (Fin 3) → unitary ℍ[ℝ]`: every non-exceptional unit
quaternion is hit by `rotOp q`, and `negOneUnitary` is hit at angle `2π` along `[1, 0, 0]`. -/
theorem uqOp_surjective : Function.Surjective uqOp := by
  intro q
  by_cases hq : q = negOneUnitary
  · subst hq
    refine ⟨(2 * Real.pi) • WithLp.toLp 2 ![1, 0, 0], Subtype.ext ?_⟩
    rw [coe_uqOp_smul_of_norm_eq_one norm_stdAxis0 (2 * Real.pi),
      show (2 * Real.pi) / 2 = Real.pi by ring, Quaternion.axisAngleQuat_def,
      Real.cos_pi, Real.sin_pi, zero_smul, coe_negOneUnitary]
    ext <;> simp
  · exact ⟨rotOp q, uqOp_rotOp hq⟩

/-- Coordinate formula for the square of any unit quaternion `q : unitary ℍ[ℝ]`:
`((q ^ 2 : unitary ℍ[ℝ]) : ℍ[ℝ]) = ⟨2 * q.re ^ 2 - 1, 2 * q.re * q.imI, 2 * q.re * q.imJ,
2 * q.re * q.imK⟩`. -/
theorem sq_coe_unitary_eq (q : unitary ℍ[ℝ]) :
    ((q ^ 2 : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      ⟨2 * (q : ℍ[ℝ]).re ^ 2 - 1, 2 * (q : ℍ[ℝ]).re * (q : ℍ[ℝ]).imI,
        2 * (q : ℍ[ℝ]).re * (q : ℍ[ℝ]).imJ, 2 * (q : ℍ[ℝ]).re * (q : ℍ[ℝ]).imK⟩ := by
  have hns := normSq_coe_unitary q
  rw [Quaternion.normSq_def'] at hns
  have hpow : ((q ^ 2 : unitary ℍ[ℝ]) : ℍ[ℝ]) = (q : ℍ[ℝ]) * (q : ℍ[ℝ]) := by
    rw [SubmonoidClass.coe_pow, sq]
  rw [hpow]
  ext
  · simp only [Quaternion.re_mul]; linarith
  · simp only [Quaternion.imI_mul]; ring
  · simp only [Quaternion.imJ_mul]; ring
  · simp only [Quaternion.imK_mul]; ring

/-- Coerced square of a pure unit quaternion in `ℍ[ℝ]` equals `-1`. -/
theorem sq_coe_unitary_of_isPure {q : unitary ℍ[ℝ]} (hq : (q : ℍ[ℝ]).IsPure) :
    ((q ^ 2 : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 := by
  rw [sq_coe_unitary_eq q, hq.re_eq_zero]
  ext <;> norm_num

/-- Every pure unit quaternion squares to `negOneUnitary` in `unitary ℍ[ℝ]`. -/
theorem sq_unitary_of_isPure {q : unitary ℍ[ℝ]} (hq : (q : ℍ[ℝ]).IsPure) :
    q ^ 2 = negOneUnitary := by
  apply Subtype.ext
  rw [sq_coe_unitary_of_isPure hq, coe_negOneUnitary]

end BasicRotations

end Papers.arxiv_2212_11593
