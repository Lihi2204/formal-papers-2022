module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Boily, Dominic Rochon, "On the
   Algebraic Foundation of the Mandelbulb", arXiv:2206.06332 (v1),
   https://arxiv.org/abs/2206.06332, DOI: https://doi.org/10.1142/S0218348X23500627. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06332.Preliminaries

/-!
# The Spherical Product on Pure Quaternions

Section 2 of Boily and Rochon, *On the Algebraic Foundation of the Mandelbulb*
(`arXiv:2206.06332v1`), defining the spherical product $\times_s$ on $\mathrm{Im}\,\mathbb{H}$
(`PureQuat`), proving that $(\mathrm{Im}\,\mathbb{H}, \times_s)$ is a commutative unital magma
with identity $k$, classifying invertible elements as $c k$ for $c \in \mathbb{R}^*$, and
giving the explicit non-associativity counterexample.

## Main declarations

* `Papers.arxiv_2206_06332.sphericalMul`, `Papers.arxiv_2206_06332.sphericalMul_def`:
  the spherical product $q_1 \times_s q_2$ on `PureQuat` and its definitional unfolding.
* `Papers.arxiv_2206_06332.sphericalMul_comm`,
  `Papers.arxiv_2206_06332.sphericalMul_pureK`,
  `Papers.arxiv_2206_06332.pureK_sphericalMul`: commutative unital magma properties
  (Section 2, Theorem 3).
* `Papers.arxiv_2206_06332.hasInverse_sphericalMul_iff`,
  `Papers.arxiv_2206_06332.sphericalMul_eq_pureK_iff`: characterization of invertible
  elements as $c k$ ($c \neq 0$) with unique inverse $c^{-1} k$ (Section 2, Theorem 4).
* `Papers.arxiv_2206_06332.nonassocWitness₁`,
  `Papers.arxiv_2206_06332.nonassocWitness₂`,
  `Papers.arxiv_2206_06332.sphericalMul_not_assoc`: explicit proof that $\times_s$ is not
  associative.

## Source correspondence

* `Article_Final_05.tex` (`\label{sec:spherical}`):
  - Definition 1: `sphericalMul`.
  - Theorem 3: `sphericalMul_comm`, `sphericalMul_pureK`, `pureK_sphericalMul`,
    `isCommutativeUnitalMagma_sphericalMul`.
  - Theorem 4: `sphericalMul_inv_self`, `sphericalMul_eq_pureK_iff`, `hasInverse_sphericalMul_iff`.
  - Non-associativity example: `nonassocWitness₁`, `nonassocWitness₂`, `sphericalMul_not_assoc`.
-/

public section

namespace Papers.arxiv_2206_06332

open scoped Quaternion

/-! ### 1. Definition and Magma Properties of the Spherical Product -/

/-- Spherical product `q₁ ×ₛ q₂` of two pure quaternions in spherical representation:
`ρ₁ ρ₂ (i sin(φ₁+φ₂) cos(θ₁+θ₂) + j sin(φ₁+φ₂) sin(θ₁+θ₂) + k cos(φ₁+φ₂))`. -/
noncomputable def sphericalMul (q₁ q₂ : PureQuat) : PureQuat :=
  fromSpherical (sphericalRho q₁ * sphericalRho q₂) (sphericalTheta q₁ + sphericalTheta q₂)
    (sphericalPhi q₁ + sphericalPhi q₂)

/-- Scoped infix notation `×ₛ` for `sphericalMul` inside `Papers.arxiv_2206_06332`. -/
scoped infixl:70 " ×ₛ " => sphericalMul

/-- Definitional unfolding of `sphericalMul`. -/
theorem sphericalMul_def (q₁ q₂ : PureQuat) :
    q₁ ×ₛ q₂ =
      fromSpherical (sphericalRho q₁ * sphericalRho q₂) (sphericalTheta q₁ + sphericalTheta q₂)
        (sphericalPhi q₁ + sphericalPhi q₂) := by
  rfl

/-- Norm multiplicativity of the spherical product: `‖q₁ ×ₛ q₂‖ = ‖q₁‖ * ‖q₂‖`. -/
theorem norm_sphericalMul (q₁ q₂ : PureQuat) :
    ‖(q₁ ×ₛ q₂ : ℍ)‖ = ‖(q₁ : ℍ)‖ * ‖(q₂ : ℍ)‖ := by
  rw [sphericalMul_def, norm_fromSpherical_of_nonneg
    (mul_nonneg (sphericalRho_nonneg q₁) (sphericalRho_nonneg q₂)),
    sphericalRho_def, sphericalRho_def]

/-- Zero absorbs under the spherical product on the left. -/
@[simp]
theorem zero_sphericalMul (q : PureQuat) : 0 ×ₛ q = 0 := by
  simp [sphericalMul_def]

/-- Zero absorbs under the spherical product on the right. -/
@[simp]
theorem sphericalMul_zero (q : PureQuat) : q ×ₛ 0 = 0 := by
  simp [sphericalMul_def]

/-- Commutativity of the spherical product on `PureQuat`. -/
theorem sphericalMul_comm (q₁ q₂ : PureQuat) : q₁ ×ₛ q₂ = q₂ ×ₛ q₁ := by
  simp only [sphericalMul_def, mul_comm (sphericalRho q₁), add_comm (sphericalTheta q₁),
    add_comm (sphericalPhi q₁)]

/-- `pureK` is a right identity for `sphericalMul`. -/
@[simp]
theorem sphericalMul_pureK (q : PureQuat) : q ×ₛ pureK = q := by
  rw [sphericalMul_def, sphericalRho_pureK, sphericalTheta_pureK, sphericalPhi_pureK,
    mul_one, add_zero, add_zero, fromSpherical_toSpherical]

/-- `pureK` is a left identity for `sphericalMul`. -/
@[simp]
theorem pureK_sphericalMul (q : PureQuat) : pureK ×ₛ q = q := by
  rw [sphericalMul_comm, sphericalMul_pureK]

/-- Bundled statement of Section 2, Theorem 3: `(PureQuat, ×ₛ)` is closed (by codomain and
`isPure_coe`), commutative, and has two-sided identity `pureK`. -/
theorem isCommutativeUnitalMagma_sphericalMul :
    (∀ q₁ q₂ : PureQuat, Quaternion.IsPure (q₁ ×ₛ q₂ : ℍ)) ∧
    (∀ q₁ q₂ : PureQuat, q₁ ×ₛ q₂ = q₂ ×ₛ q₁) ∧
    (∃ e : PureQuat, ∀ q : PureQuat, q ×ₛ e = q ∧ e ×ₛ q = q) :=
  ⟨fun q₁ q₂ ↦ isPure_coe (q₁ ×ₛ q₂), sphericalMul_comm,
    ⟨pureK, fun q ↦ ⟨sphericalMul_pureK q, pureK_sphericalMul q⟩⟩⟩

/-! ### 2. Classification of Invertible Elements -/

/-- Explicit inverse law for nonzero multiples of `k`: `(c • pureK) ×ₛ (c⁻¹ • pureK) = pureK`
for `c ≠ 0`. -/
theorem sphericalMul_inv_self {c : ℝ} (hc : c ≠ 0) :
    (c • pureK) ×ₛ (c⁻¹ • pureK) = pureK := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hinv_neg : c⁻¹ < 0 := inv_lt_zero.mpr hc_neg
    obtain ⟨hρ1, hθ1, hφ1⟩ := toSpherical_smul_pureK_neg hc_neg
    obtain ⟨hρ2, hθ2, hφ2⟩ := toSpherical_smul_pureK_neg hinv_neg
    rw [sphericalMul_def, hρ1, hρ2, hθ1, hθ2, hφ1, hφ2, add_zero, ← two_mul,
      ← abs_mul, mul_inv_cancel₀ hc, abs_one]
    ext <;> simp
  · have hinv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
    obtain ⟨hρ1, hθ1, hφ1⟩ := toSpherical_smul_pureK_pos hc_pos
    obtain ⟨hρ2, hθ2, hφ2⟩ := toSpherical_smul_pureK_pos hinv_pos
    rw [sphericalMul_def, hρ1, hρ2, hθ1, hθ2, hφ1, hφ2, add_zero, mul_inv_cancel₀ hc]
    ext <;> simp

/-- Exact characterization of when `q₁ ×ₛ q₂ = pureK`: iff `q₁ = c • pureK` and `q₂ = c⁻¹ • pureK`
for some `c ≠ 0`. -/
theorem sphericalMul_eq_pureK_iff (q₁ q₂ : PureQuat) :
    q₁ ×ₛ q₂ = pureK ↔ ∃ c : ℝ, c ≠ 0 ∧ q₁ = c • pureK ∧ q₂ = c⁻¹ • pureK := by
  constructor
  · intro h
    have hnorm := congrArg (fun q : PureQuat ↦ ‖(q : ℍ)‖) h
    rw [norm_sphericalMul, coe_pureK, norm_qK] at hnorm
    have hρ1_ne : sphericalRho q₁ ≠ 0 := fun h0 ↦ by
      rw [sphericalRho_def] at h0
      rw [h0, zero_mul] at hnorm
      exact zero_ne_one hnorm
    have hρ2_ne : sphericalRho q₂ ≠ 0 := fun h0 ↦ by
      rw [sphericalRho_def] at h0
      rw [h0, mul_zero] at hnorm
      exact zero_ne_one hnorm
    have hρ_mul : sphericalRho q₁ * sphericalRho q₂ = 1 := by
      simpa [sphericalRho_def] using hnorm
    have hk := congrArg (fun q : PureQuat ↦ (q : ℍ).imK) h
    simp only [sphericalMul_def, imK_fromSpherical, hρ_mul, one_mul, coe_pureK, imK_qK] at hk
    have hφ1 := sphericalPhi_mem_Icc q₁
    have hφ2 := sphericalPhi_mem_Icc q₂
    have hsum_lo : 0 ≤ sphericalPhi q₁ + sphericalPhi q₂ := add_nonneg hφ1.1 hφ2.1
    have hsum_hi : sphericalPhi q₁ + sphericalPhi q₂ ≤ 2 * Real.pi := by linarith [hφ1.2, hφ2.2]
    have hcos_cases : sphericalPhi q₁ + sphericalPhi q₂ = 0 ∨
        sphericalPhi q₁ + sphericalPhi q₂ = 2 * Real.pi := by
      obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hk
      have hm_ge : (0 : ℝ) ≤ m := by
        have : 0 ≤ (m : ℝ) * (2 * Real.pi) := hm.symm ▸ hsum_lo
        exact nonneg_of_mul_nonneg_left this (by positivity)
      have hm_le : (m : ℝ) ≤ 1 := by
        have : (m : ℝ) * (2 * Real.pi) ≤ 1 * (2 * Real.pi) := by linarith [hm, hsum_hi]
        exact le_of_mul_le_mul_right this (by positivity)
      have hm_int : m = 0 ∨ m = 1 := by
        have h0 : 0 ≤ m := by exact_mod_cast hm_ge
        have h1 : m ≤ 1 := by exact_mod_cast hm_le
        omega
      rcases hm_int with rfl | rfl
      · left; simpa using hm.symm
      · right; simpa using hm.symm
    rcases hcos_cases with hzero | htwopi
    · have hφ1_0 : sphericalPhi q₁ = 0 := by linarith [hφ1.1, hφ2.1]
      have hφ2_0 : sphericalPhi q₂ = 0 := by linarith [hφ1.1, hφ2.1]
      have hq1_eq : q₁ = sphericalRho q₁ • pureK := by
        calc q₁ = fromSpherical (sphericalRho q₁) (sphericalTheta q₁) (sphericalPhi q₁) :=
              (fromSpherical_toSpherical q₁).symm
          _ = sphericalRho q₁ • pureK := by ext <;> simp [hφ1_0]
      have hq2_eq : q₂ = (sphericalRho q₁)⁻¹ • pureK := by
        have hρ2_inv : sphericalRho q₂ = (sphericalRho q₁)⁻¹ := by
          field_simp [hρ1_ne]
          linarith [hρ_mul]
        calc q₂ = fromSpherical (sphericalRho q₂) (sphericalTheta q₂) (sphericalPhi q₂) :=
              (fromSpherical_toSpherical q₂).symm
          _ = (sphericalRho q₁)⁻¹ • pureK := by ext <;> simp [hφ2_0, hρ2_inv]
      exact ⟨sphericalRho q₁, hρ1_ne, hq1_eq, hq2_eq⟩
    · have hφ1_pi : sphericalPhi q₁ = Real.pi := by linarith [hφ1.2, hφ2.2]
      have hφ2_pi : sphericalPhi q₂ = Real.pi := by linarith [hφ1.2, hφ2.2]
      have hq1_eq : q₁ = (-sphericalRho q₁) • pureK := by
        calc q₁ = fromSpherical (sphericalRho q₁) (sphericalTheta q₁) (sphericalPhi q₁) :=
              (fromSpherical_toSpherical q₁).symm
          _ = (-sphericalRho q₁) • pureK := by ext <;> simp [hφ1_pi]
      have hq2_eq : q₂ = (-sphericalRho q₁)⁻¹ • pureK := by
        have hρ2_inv : sphericalRho q₂ = (sphericalRho q₁)⁻¹ := by
          field_simp [hρ1_ne]
          linarith [hρ_mul]
        calc q₂ = fromSpherical (sphericalRho q₂) (sphericalTheta q₂) (sphericalPhi q₂) :=
              (fromSpherical_toSpherical q₂).symm
          _ = (-sphericalRho q₁)⁻¹ • pureK := by ext <;> simp [hφ2_pi, hρ2_inv]
      exact ⟨-sphericalRho q₁, neg_ne_zero.mpr hρ1_ne, hq1_eq, hq2_eq⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    exact sphericalMul_inv_self hc

/-- Theorem 4 (`\label{sec:spherical}`): the only elements in `(PureQuat, ×ₛ)` having an inverse
are `c • pureK` with `c ≠ 0`. -/
theorem hasInverse_sphericalMul_iff (q : PureQuat) :
    (∃ r : PureQuat, q ×ₛ r = pureK ∧ r ×ₛ q = pureK) ↔ ∃ c : ℝ, c ≠ 0 ∧ q = c • pureK := by
  constructor
  · rintro ⟨r, hqr, _⟩
    obtain ⟨c, hc, hq, _⟩ := (sphericalMul_eq_pureK_iff q r).mp hqr
    exact ⟨c, hc, hq⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c⁻¹ • pureK, sphericalMul_inv_self hc, ?_⟩
    rw [sphericalMul_comm]
    exact sphericalMul_inv_self hc

/-! ### 3. Failure of Associativity -/

/-- First witness for non-associativity of `sphericalMul`: `q₁ = (√2 / 2) • pureJ - (√2 / 2) •
pureK`. -/
noncomputable def nonassocWitness₁ : PureQuat :=
  (Real.sqrt 2 / 2) • pureJ - (Real.sqrt 2 / 2) • pureK

/-- Second witness for non-associativity of `sphericalMul`: `q₂ = pureJ`. -/
def nonassocWitness₂ : PureQuat := pureJ

private lemma nonassocWitness₁_eq_fromSpherical :
    nonassocWitness₁ = fromSpherical 1 (Real.pi / 2) (3 * Real.pi / 4) := by
  have hcos34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have h : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have h : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_four]
  ext <;> simp [nonassocWitness₁, hcos34, hsin34]

private lemma pureJ_eq_fromSpherical :
    pureJ = fromSpherical 1 (Real.pi / 2) (Real.pi / 2) := by
  ext <;> simp

private lemma toSpherical_nonassocWitness₁ :
    sphericalRho nonassocWitness₁ = 1 ∧ sphericalTheta nonassocWitness₁ = Real.pi / 2 ∧
      sphericalPhi nonassocWitness₁ = 3 * Real.pi / 4 := by
  refine (eq_toSpherical_of_fromSpherical zero_le_one
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    (fun h ↦ by norm_num at h)
    (fun h ↦ by rcases h with h | h <;> linarith [Real.pi_pos])
    nonassocWitness₁_eq_fromSpherical).imp Eq.symm fun h ↦ ⟨h.1.symm, h.2.symm⟩

private lemma toSpherical_pureJ :
    sphericalRho pureJ = 1 ∧ sphericalTheta pureJ = Real.pi / 2 ∧
      sphericalPhi pureJ = Real.pi / 2 := by
  refine (eq_toSpherical_of_fromSpherical zero_le_one
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    (fun h ↦ by norm_num at h)
    (fun h ↦ by rcases h with h | h <;> linarith [Real.pi_pos])
    pureJ_eq_fromSpherical).imp Eq.symm fun h ↦ ⟨h.1.symm, h.2.symm⟩

private lemma toSpherical_pureI :
    sphericalRho pureI = 1 ∧ sphericalTheta pureI = 0 ∧
      sphericalPhi pureI = Real.pi / 2 := by
  have heq : pureI = fromSpherical 1 0 (Real.pi / 2) := by ext <;> simp
  refine (eq_toSpherical_of_fromSpherical zero_le_one
    ⟨le_rfl, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    (fun h ↦ by norm_num at h)
    (fun _ ↦ rfl)
    heq).imp Eq.symm fun h ↦ ⟨h.1.symm, h.2.symm⟩

/-- Computation of `q₂ ×ₛ (q₁ ×ₛ q₁) = -pureK` for the non-associativity counterexample. -/
theorem nonassoc_right_assoc_eq :
    nonassocWitness₂ ×ₛ (nonassocWitness₁ ×ₛ nonassocWitness₁) = -pureK := by
  obtain ⟨hρ1, hθ1, hφ1⟩ := toSpherical_nonassocWitness₁
  have hsq : nonassocWitness₁ ×ₛ nonassocWitness₁ = pureI := by
    rw [sphericalMul_def, hρ1, hθ1, hφ1, mul_one]
    have hθ : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
    have hφ : 3 * Real.pi / 4 + 3 * Real.pi / 4 = 3 * Real.pi / 2 := by ring
    rw [hθ, hφ]
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add, Real.sin_pi,
        Real.cos_pi, Real.sin_pi_div_two]
      ring
    have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add, Real.cos_pi,
        Real.cos_pi_div_two, Real.sin_pi]
      ring
    ext <;> simp [hsin, hcos]
  obtain ⟨hρ2, hθ2, hφ2⟩ := toSpherical_pureJ
  obtain ⟨hρi, hθi, hφi⟩ := toSpherical_pureI
  rw [hsq, sphericalMul_def, nonassocWitness₂, hρ2, hρi, hθ2, hθi, hφ2, hφi, mul_one, add_zero,
    add_halves]
  ext <;> simp

/-- Computation of `(q₂ ×ₛ q₁) ×ₛ q₁ = -pureJ` for the non-associativity counterexample. -/
theorem nonassoc_left_assoc_eq :
    (nonassocWitness₂ ×ₛ nonassocWitness₁) ×ₛ nonassocWitness₁ = -pureJ := by
  obtain ⟨hρ1, hθ1, hφ1⟩ := toSpherical_nonassocWitness₁
  obtain ⟨hρ2, hθ2, hφ2⟩ := toSpherical_pureJ
  have hmid_eq : nonassocWitness₂ ×ₛ nonassocWitness₁ =
      fromSpherical 1 0 (3 * Real.pi / 4) := by
    rw [nonassocWitness₂, sphericalMul_def, hρ2, hρ1, hθ2, hθ1, hφ2, hφ1, mul_one]
    have hθ : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
    have hφ : Real.pi / 2 + 3 * Real.pi / 4 = Real.pi + Real.pi / 4 := by ring
    rw [hθ, hφ]
    have hsin_m : Real.sin (Real.pi + Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_four]; ring
    have hcos_m : Real.cos (Real.pi + Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [Real.cos_add, Real.cos_pi, Real.cos_pi_div_four, Real.sin_pi]; ring
    have hsin_34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]
    have hcos_34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
    ext <;> simp [hsin_m, hcos_m, hsin_34, hcos_34]
  obtain ⟨hρm, hθm, hφm⟩ := eq_toSpherical_of_fromSpherical zero_le_one
    ⟨le_rfl, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    (fun h ↦ by norm_num at h)
    (fun _ ↦ rfl)
    hmid_eq
  rw [sphericalMul_def, ← hρm, ← hθm, ← hφm, hρ1, hθ1, hφ1, mul_one, zero_add]
  have hφ_tot : 3 * Real.pi / 4 + 3 * Real.pi / 4 = 3 * Real.pi / 2 := by ring
  rw [hφ_tot]
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add, Real.sin_pi,
      Real.cos_pi, Real.sin_pi_div_two]
    ring
  have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add, Real.cos_pi,
      Real.cos_pi_div_two, Real.sin_pi]
    ring
  ext <;> simp [hsin, hcos]

/-- Explicit failure of associativity: `(q₂ ×ₛ q₁) ×ₛ q₁ ≠ q₂ ×ₛ (q₁ ×ₛ q₁)`, so
`(PureQuat, ×ₛ)` is not a monoid or group. -/
theorem sphericalMul_not_assoc :
    ¬ ∀ a b c : PureQuat, (a ×ₛ b) ×ₛ c = a ×ₛ (b ×ₛ c) := by
  intro hassoc
  have heq := hassoc nonassocWitness₂ nonassocWitness₁ nonassocWitness₁
  rw [nonassoc_left_assoc_eq, nonassoc_right_assoc_eq] at heq
  have hj := congrArg (fun q : PureQuat ↦ (q : ℍ).imJ) heq
  simp at hj

end Papers.arxiv_2206_06332
