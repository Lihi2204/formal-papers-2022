module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
U. A. Rozikov, M. V. Velasco, and B. A. Narkuziev,
"Classification in a rotational flow of two-dimensional algebras", arXiv:2204.13910v3 (2024-01-18),
https://arxiv.org/abs/2204.13910. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.TwoDimAlgebra.ClassificationReal
public import Papers.arxiv_2204_13910.Classification

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real Classification (Bekbaev) and Comparison with the Rotational Flow

Formalizes Section 1.2 (Theorem 1 and the following non-isomorphism remark), the
complete time-dependent associativity characterization from the remark after Theorem 3, and
Section 3 (Theorem 4 comparing every algebra in the rotational flow with Bekbaev's fifteen real
canonical classes `TwoDimAlgebra.StructMatrix.CanonicalFormReal`).

## Main declarations

- `bekbaev_classification`, `bekbaev_isNormalized_algEquiv_iff`,
  `bekbaev_parametric_non_isomorphic`: Section 1.2 Theorem 1 and Remark 1
- `RotationalFlow.not_isCommutative_matA1`,
  `RotationalFlow.isAssociative_rotCubicMatrix_iff_of_nonneg`: complete associativity and
  non-commutativity characterization across `t ≥ 0`
- `RotationalFlow.matA1_algEquiv_canonicalFormReal_a5`,
  `RotationalFlow.matA0Pos_algEquiv_canonicalFormReal_a8`,
  `RotationalFlow.matA2_algEquiv_canonicalFormReal_a3`,
  `RotationalFlow.matACosPos_algEquiv_canonicalFormReal_a2`,
  `RotationalFlow.matACosPos_cos_algEquiv_canonicalFormReal_a2`,
  `RotationalFlow.matACosNeg_algEquiv_canonicalFormReal_a3`,
  `RotationalFlow.matACosNeg_cos_algEquiv_canonicalFormReal_a3`,
  `RotationalFlow.rotCubicMatrix_canonicalFormReal_classification`,
  `RotationalFlow.not_algEquiv_rotCubicMatrix_two_pi_div_three_a3_sin_div_cos`: Section 3 Theorem 4

## Source correspondence

- `RVN_Class_flow.tex` (`arXiv:2204.13910v3`):
  Section 1.2 Theorem 1 and Remark 1; Section 2 remark after Theorem 3;
  Section 3 Theorem 4 and `\eqref{3.1}`–`\eqref{3.5}`.
-/

public section

namespace Papers.arxiv_2204_13910

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

/-! ### Section 1.2: Bekbaev's fifteen-class real classification and parametric non-isomorphism -/

/-- Every nontrivial two-dimensional real non-associative algebra is isomorphic to
`c.toStructMatrix.Alg` for a unique normalized real canonical form `c : CanonicalFormReal ℝ`. -/
theorem bekbaev_classification {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (hdim : Module.finrank ℝ A = 2)
    (hA : NonAssocAlgebra.IsNonZeroMul A) :
    ∃! c : CanonicalFormReal ℝ, c.IsNormalized ∧ Nonempty (A ≃ₙₐ[ℝ] c.toStructMatrix.Alg) :=
  TwoDimAlgebra.existsUnique_canonicalFormReal_real hdim hA

/-- Two normalized real canonical forms over `ℝ` give isomorphic algebras iff they are equal. -/
theorem bekbaev_isNormalized_algEquiv_iff {c₁ c₂ : CanonicalFormReal ℝ}
    (h₁ : c₁.IsNormalized) (h₂ : c₂.IsNormalized) :
    Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[ℝ] c₂.toStructMatrix.Alg) ↔ c₁ = c₂ :=
  CanonicalFormReal.nonempty_algEquiv_iff_eq_of_isNormalized h₁ h₂

/-- Distinct normalized real canonical forms yield non-isomorphic two-dimensional real algebras
(in particular, distinct normalized parameter tuples within each parametric family `a1`–`a10` are
non-isomorphic). -/
theorem bekbaev_parametric_non_isomorphic {c₁ c₂ : CanonicalFormReal ℝ}
    (h₁ : c₁.IsNormalized) (h₂ : c₂.IsNormalized) (hne : c₁ ≠ c₂) :
    ¬ Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[ℝ] c₂.toStructMatrix.Alg) :=
  fun h ↦ hne ((bekbaev_isNormalized_algEquiv_iff h₁ h₂).mp h)

/-- Concrete illustration that unnormalized parameters in a family can be isomorphic (`a2` at
`±1`) whereas distinct normalized parameters are not (`a2` at `0` vs `1`). -/
theorem bekbaev_parametric_example :
    Nonempty ((CanonicalFormReal.a2 (0 : ℝ) 1 0).toStructMatrix.Alg ≃ₙₐ[ℝ]
      (CanonicalFormReal.a2 (0 : ℝ) (-1) 0).toStructMatrix.Alg) ∧
    ¬ Nonempty ((CanonicalFormReal.a2 (0 : ℝ) 0 0).toStructMatrix.Alg ≃ₙₐ[ℝ]
      (CanonicalFormReal.a2 (0 : ℝ) 1 0).toStructMatrix.Alg) := by
  refine ⟨CanonicalFormReal.algEquiv_of_sameClass (CanonicalFormReal.sameClass_a2_neg 0 1 0), ?_⟩
  exact bekbaev_parametric_non_isomorphic (by simp) (by simp) (by simp)

namespace RotationalFlow

/-! ### Complete associativity and non-commutativity characterization across `t ≥ 0` -/

/-- `matA1.Alg` is not commutative. -/
theorem not_isCommutative_matA1 : ¬ (∀ u v : matA1.Alg, u * v = v * u) := by
  rw [CubicMatrix.isCommutative_alg_iff]
  intro h
  have h01 := h 0 1 0
  simp at h01

private lemma isAssociative_congr {A B : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]
    [NonUnitalNonAssocRing B] [Module ℝ B] (e : A ≃ₙₐ[ℝ] B) :
    (∀ u v w : A, (u * v) * w = u * (v * w)) ↔ ∀ u v w : B, (u * v) * w = u * (v * w) := by
  constructor
  · intro h u v w
    apply e.symm.injective
    rw [map_mul, map_mul, map_mul, map_mul]
    exact h (e.symm u) (e.symm v) (e.symm w)
  · intro h u v w
    apply e.injective
    rw [map_mul, map_mul, map_mul, map_mul]
    exact h (e u) (e v) (e w)

/-- Among the algebras `(rotCubicMatrix t).Alg` (`t ≥ 0`), associativity holds iff
`t = π * k` (the `matA1` branch) or `t = 3π / 4 + π * k` (the `matA2` branch). -/
theorem isAssociative_rotCubicMatrix_iff_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    (∀ u v w : (rotCubicMatrix t).Alg, (u * v) * w = u * (v * w)) ↔
      (∃ k : ℕ, t = Real.pi * k) ∨ (∃ k : ℕ, t = 3 * Real.pi / 4 + Real.pi * k) := by
  constructor
  · intro hassoc
    rcases rotCubicMatrix_time_classification ht with
      ⟨hk, _⟩ | ⟨_, ⟨e⟩⟩ | ⟨hk, _⟩ | ⟨_, hm, ⟨e⟩⟩ | ⟨⟨k, hmem, hne⟩, hm, ⟨e⟩⟩
    · exact Or.inl hk
    · exact ((isAssociative_congr e).mp hassoc |> not_isAssociative_matA0Pos).elim
    · exact Or.inr hk
    · exact ((isAssociative_congr e).mp hassoc |> not_isAssociative_matACosPos hm).elim
    · have hcos_ne : |Real.cos t| ≠ Real.sqrt 2 / 2 := by
        set u := t - Real.pi * k
        have hu0 : 0 ≤ u := by linarith [hmem.1, Real.pi_pos]
        have hu1 : Real.pi / 2 < u := by linarith [hmem.1]
        have hu2 : u < Real.pi := by linarith [hmem.2]
        have hcos_neg : Real.cos u < 0 := by
          have hlt := Real.strictAntiOn_cos ⟨Real.pi_div_two_pos.le, by linarith [Real.pi_pos]⟩
            ⟨hu0, hu2.le⟩ hu1
          simpa using hlt
        have habs : |Real.cos t| = -Real.cos u := by
          rw [show t = u + Real.pi * k by ring, mul_comm Real.pi (k : ℝ),
            Real.cos_add_nat_mul_pi]
          rcases neg_one_pow_eq_or ℝ k with h1 | h1 <;> rw [h1]
          · simpa using abs_of_neg hcos_neg
          · simpa [abs_neg] using abs_of_pos (neg_pos.mpr hcos_neg)
        intro hbad
        rw [habs] at hbad
        have hcos_eq : Real.cos u = Real.cos (3 * Real.pi / 4) := by
          have h34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
            rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
              Real.cos_pi_div_four]
          linarith
        have h34_mem : 3 * Real.pi / 4 ∈ Set.Icc 0 Real.pi :=
          ⟨by positivity, by linarith [Real.pi_pos]⟩
        have hu_eq : u = 3 * Real.pi / 4 := Real.injOn_cos ⟨hu0, hu2.le⟩ h34_mem hcos_eq
        exact hne (by linarith)
      exact ((isAssociative_congr e).mp hassoc |> not_isAssociative_matACosNeg hm hcos_ne).elim
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · obtain ⟨e⟩ := rotCubicMatrix_algEquiv_matA1_of_pi_mul k
      exact (isAssociative_congr e).mpr isAssociative_matA1
    · obtain ⟨e⟩ := rotCubicMatrix_algEquiv_matA2_of_three_pi_div_four_add k
      exact (isAssociative_congr e).mpr isAssociative_matA2

/-! ### Section 3 (Theorem 4): Comparison with Bekbaev's real canonical classes -/

private lemma nonempty_algEquiv_canonicalFormReal_of_changeBasis {Q : CubicMatrix ℝ 2}
    {c : CanonicalFormReal ℝ} (g : GL (Fin 2) ℝ)
    (hg : Q.toStructMatrix.changeBasis g = c.toStructMatrix) :
    Nonempty (Q.Alg ≃ₙₐ[ℝ] c.toStructMatrix.Alg) := by
  have he : Nonempty (Q.toStructMatrix.Alg ≃ₙₐ[ℝ] c.toStructMatrix.Alg) :=
    (StructMatrix.nonempty_algEquiv_iff_exists_changeBasis _ _).mpr ⟨g, hg⟩
  obtain ⟨e⟩ := he
  exact ⟨Q.toStructMatrixAlgEquiv.trans e⟩

/-- `matA1.Alg` is isomorphic to `CanonicalFormReal.a5 (1 / 2) 0`. -/
theorem matA1_algEquiv_canonicalFormReal_a5 :
    Nonempty (matA1.Alg ≃ₙₐ[ℝ] (CanonicalFormReal.a5 (1 / 2 : ℝ) 0).toStructMatrix.Alg) := by
  refine nonempty_algEquiv_canonicalFormReal_of_changeBasis
    (gl2Mk (1 / 2) (-1) 0 1 (by norm_num)) ?_
  ext <;> simp [changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_α₂, changeBasis_gl2Mk_α₃,
    changeBasis_gl2Mk_α₄, changeBasis_gl2Mk_β₁, changeBasis_gl2Mk_β₂, changeBasis_gl2Mk_β₃,
    changeBasis_gl2Mk_β₄]; norm_num

/-- `matA0Pos.Alg` is isomorphic to `CanonicalFormReal.a8 0 0`. -/
theorem matA0Pos_algEquiv_canonicalFormReal_a8 :
    Nonempty (matA0Pos.Alg ≃ₙₐ[ℝ] (CanonicalFormReal.a8 (0 : ℝ) 0).toStructMatrix.Alg) := by
  refine nonempty_algEquiv_canonicalFormReal_of_changeBasis
    (gl2Mk (-(1 / 2)) (1 / 2) (-(1 / 2)) (-(1 / 2)) (by norm_num)) ?_
  ext <;> simp [changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_α₂, changeBasis_gl2Mk_α₃,
    changeBasis_gl2Mk_α₄, changeBasis_gl2Mk_β₁, changeBasis_gl2Mk_β₂, changeBasis_gl2Mk_β₃,
    changeBasis_gl2Mk_β₄] <;> norm_num

private lemma rotChangeBasis_matACos_helper {c : ℝ} (hc : c ∈ Set.Ioo 0 1) :
    let s := Real.sqrt (1 - c ^ 2)
    let p := 1 / (4 * c)
    let q := 1 / (2 * Real.sqrt (2 * c * s))
    p * (-q) - q * p ≠ 0 ∧ p ≠ 0 ∧ q ≠ 0 ∧ c ≠ 0 ∧ s ≠ 0 ∧
      q ^ 2 = (8 * c * s)⁻¹ := by
  have hc0 : 0 < c := hc.1
  have hs2_pos : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hs_pos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr hs2_pos
  have h2cs_pos : 0 < 2 * c * Real.sqrt (1 - c ^ 2) := by positivity
  have hp_pos : 0 < 1 / (4 * c) := by positivity
  have hq_pos : 0 < 1 / (2 * Real.sqrt (2 * c * Real.sqrt (1 - c ^ 2))) := by positivity
  have hq_sq : (1 / (2 * Real.sqrt (2 * c * Real.sqrt (1 - c ^ 2)))) ^ 2 =
      (8 * c * Real.sqrt (1 - c ^ 2))⁻¹ := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt h2cs_pos.le, ← one_div]
    ring
  exact ⟨by nlinarith, hp_pos.ne', hq_pos.ne', hc0.ne', hs_pos.ne', hq_sq⟩

private lemma changeBasis_matACos_pq (c s p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hdet : p * (-q) - q * p ≠ 0) :
    ({ α₁ := c, α₂ := c, α₃ := -s, α₄ := s, β₁ := s, β₂ := -s, β₃ := c, β₄ := c } :
        StructMatrix ℝ).changeBasis (gl2Mk p q p (-q) hdet) =
      ⟨2 * c * p, 0, 0, 2 * s * q ^ 2 / p, 0, -(2 * s * p), 2 * c * p, 0⟩ := by
  have hdet2 : p * (-q) - q * p = -(2 * p * q) := by ring
  ext <;> simp only [changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_α₂, changeBasis_gl2Mk_α₃,
    changeBasis_gl2Mk_α₄, changeBasis_gl2Mk_β₁, changeBasis_gl2Mk_β₂, changeBasis_gl2Mk_β₃,
    changeBasis_gl2Mk_β₄] <;>
    · rw [hdet2]
      field_simp [hp, hq]
      ring

/-- For every `c ∈ (0, 1)`, `(matACosPos c).Alg` is isomorphic to
`CanonicalFormReal.a2 (1 / 2) 0 (-Real.sqrt (1 - c ^ 2) / (2 * c))`. -/
theorem matACosPos_algEquiv_canonicalFormReal_a2 {c : ℝ} (hc : c ∈ Set.Ioo 0 1) :
    Nonempty ((matACosPos c).Alg ≃ₙₐ[ℝ] (CanonicalFormReal.a2 (1 / 2 : ℝ) 0
      (-Real.sqrt (1 - c ^ 2) / (2 * c))).toStructMatrix.Alg) := by
  set s := Real.sqrt (1 - c ^ 2)
  set p := 1 / (4 * c)
  set q := 1 / (2 * Real.sqrt (2 * c * s))
  obtain ⟨hdet, hp0, hq0, hc0, hs0, hq_sq⟩ := rotChangeBasis_matACos_helper hc
  refine nonempty_algEquiv_canonicalFormReal_of_changeBasis (gl2Mk p q p (-q) hdet) ?_
  have hcb := changeBasis_matACos_pq c s p q hp0 hq0 hdet
  have hmat : (matACosPos c).toStructMatrix =
      ({ α₁ := c, α₂ := c, α₃ := -s, α₄ := s, β₁ := s, β₂ := -s, β₃ := c, β₄ := c } :
        StructMatrix ℝ) := by
    ext <;> simp [s]
  rw [hmat, hcb]
  ext <;> simp only [CanonicalFormReal.toStructMatrix_a2, mscA2_α₁, mscA2_α₂, mscA2_α₃, mscA2_α₄,
    mscA2_β₁, mscA2_β₂, mscA2_β₃, mscA2_β₄]
  · change 2 * c * (1 / (4 * c)) = 1 / 2
    field_simp [hc0]
    ring
  · change 2 * s * q ^ 2 / (1 / (4 * c)) = 1
    rw [hq_sq]
    field_simp [hc0, hs0]
    ring
  · change -(2 * s * (1 / (4 * c))) = -s / (2 * c)
    field_simp [hc0]
    ring
  · change 2 * c * (1 / (4 * c)) = 1 - 1 / 2
    field_simp [hc0]
    ring

/-- Trigonometric form for `(matACosPos (cos t)).Alg` when `sin t, cos t ∈ (0, 1)`:
isomorphic to `CanonicalFormReal.a2 (1 / 2) 0 (-sin t / (2 * cos t))`. -/
theorem matACosPos_cos_algEquiv_canonicalFormReal_a2 {t : ℝ}
    (hcos : Real.cos t ∈ Set.Ioo 0 1) (hsin : Real.sin t ∈ Set.Ioo 0 1) :
    Nonempty ((matACosPos (Real.cos t)).Alg ≃ₙₐ[ℝ] (CanonicalFormReal.a2 (1 / 2 : ℝ) 0
      (-Real.sin t / (2 * Real.cos t))).toStructMatrix.Alg) := by
  have hs : -Real.sqrt (1 - Real.cos t ^ 2) / (2 * Real.cos t) =
      -Real.sin t / (2 * Real.cos t) := by
    rw [show 1 - Real.cos t ^ 2 = Real.sin t ^ 2 by linarith [Real.cos_sq_add_sin_sq t],
      Real.sqrt_sq hsin.1.le]
  have he := matACosPos_algEquiv_canonicalFormReal_a2 hcos
  rwa [hs] at he

/-- For every `c ∈ (0, 1)`, `(matACosNeg c).Alg` is isomorphic to
`CanonicalFormReal.a3 (1 / 2) 0 (Real.sqrt (1 - c ^ 2) / (2 * c))`. -/
theorem matACosNeg_algEquiv_canonicalFormReal_a3 {c : ℝ} (hc : c ∈ Set.Ioo 0 1) :
    Nonempty ((matACosNeg c).Alg ≃ₙₐ[ℝ] (CanonicalFormReal.a3 (1 / 2 : ℝ) 0
      (Real.sqrt (1 - c ^ 2) / (2 * c))).toStructMatrix.Alg) := by
  set s := Real.sqrt (1 - c ^ 2)
  set p := 1 / (4 * c)
  set q := 1 / (2 * Real.sqrt (2 * c * s))
  obtain ⟨hdet, hp0, hq0, hc0, hs0, hq_sq⟩ := rotChangeBasis_matACos_helper hc
  refine nonempty_algEquiv_canonicalFormReal_of_changeBasis (gl2Mk p q p (-q) hdet) ?_
  have hcb := changeBasis_matACos_pq c (-s) p q hp0 hq0 hdet
  have hmat : (matACosNeg c).toStructMatrix =
      ({ α₁ := c, α₂ := c, α₃ := -(-s), α₄ := -s, β₁ := -s, β₂ := -(-s), β₃ := c, β₄ := c } :
        StructMatrix ℝ) := by
    ext <;> simp [s]
  rw [hmat, hcb]
  ext <;> simp only [CanonicalFormReal.toStructMatrix_a3, mscA2Neg_α₁, mscA2Neg_α₂, mscA2Neg_α₃,
    mscA2Neg_α₄, mscA2Neg_β₁, mscA2Neg_β₂, mscA2Neg_β₃, mscA2Neg_β₄]
  · change 2 * c * (1 / (4 * c)) = 1 / 2
    field_simp [hc0]
    ring
  · change 2 * (-s) * q ^ 2 / (1 / (4 * c)) = -1
    rw [hq_sq]
    field_simp [hc0, hs0]
    ring
  · change -(2 * (-s) * (1 / (4 * c))) = s / (2 * c)
    field_simp [hc0]
    ring
  · change 2 * c * (1 / (4 * c)) = 1 - 1 / 2
    field_simp [hc0]
    ring

/-- Trigonometric form for `(matACosNeg (cos t)).Alg` when `sin t, cos t ∈ (0, 1)`:
isomorphic to `CanonicalFormReal.a3 (1 / 2) 0 (sin t / (2 * cos t))`. -/
theorem matACosNeg_cos_algEquiv_canonicalFormReal_a3 {t : ℝ}
    (hcos : Real.cos t ∈ Set.Ioo 0 1) (hsin : Real.sin t ∈ Set.Ioo 0 1) :
    Nonempty ((matACosNeg (Real.cos t)).Alg ≃ₙₐ[ℝ]
      (CanonicalFormReal.a3 (1 / 2 : ℝ) 0 (Real.sin t / (2 * Real.cos t))).toStructMatrix.Alg) := by
  have hs : Real.sqrt (1 - Real.cos t ^ 2) / (2 * Real.cos t) =
      Real.sin t / (2 * Real.cos t) := by
    rw [show 1 - Real.cos t ^ 2 = Real.sin t ^ 2 by linarith [Real.cos_sq_add_sin_sq t],
      Real.sqrt_sq hsin.1.le]
  have he := matACosNeg_algEquiv_canonicalFormReal_a3 hcos
  rwa [hs] at he

/-- `matA2.Alg` is isomorphic to `CanonicalFormReal.a3 (1 / 2) 0 (1 / 2)`. -/
theorem matA2_algEquiv_canonicalFormReal_a3 :
    Nonempty (matA2.Alg ≃ₙₐ[ℝ]
      (CanonicalFormReal.a3 (1 / 2 : ℝ) 0 (1 / 2)).toStructMatrix.Alg) := by
  have hmem : Real.sqrt 2 / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have hlt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    linarith
  have hsqrt : Real.sqrt (1 - (Real.sqrt 2 / 2) ^ 2) / (2 * (Real.sqrt 2 / 2)) = 1 / 2 := by
    have h1 : Real.sqrt (1 - (Real.sqrt 2 / 2) ^ 2) = Real.sqrt 2 / 2 := by
      have hsq : 1 - (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt zero_le_two]
        ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    rw [h1]
    have hne : (Real.sqrt 2 / 2 : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have he := matACosNeg_algEquiv_canonicalFormReal_a3 hmem
  rwa [matACosNeg_sqrt_two_div_two, hsqrt] at he

private lemma sqrt_one_sub_abs_cos_div_of_Ioo_pos {t : ℝ} (k : ℕ)
    (ht : t ∈ Set.Ioo (Real.pi * k) (Real.pi / 2 + Real.pi * k)) :
    Real.sqrt (1 - |Real.cos t| ^ 2) / (2 * |Real.cos t|) = Real.sin t / (2 * Real.cos t) := by
  set u := t - Real.pi * k
  have hu : u ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcos_pos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
  have hsin_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
  have ht_eq : t = u + Real.pi * k := by ring
  have hc_abs : |Real.cos t| = Real.cos u := by
    rw [ht_eq, mul_comm Real.pi (k : ℝ), Real.cos_add_nat_mul_pi]
    rcases neg_one_pow_eq_or ℝ k with h1 | h1 <;> rw [h1]
    · simpa using abs_of_pos hcos_pos
    · simpa using abs_of_neg (neg_lt_zero.mpr hcos_pos)
  have hquot : Real.sin t / (2 * Real.cos t) = Real.sin u / (2 * Real.cos u) := by
    rw [ht_eq, mul_comm Real.pi (k : ℝ), Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi]
    rcases neg_one_pow_eq_or ℝ k with h1 | h1 <;> rw [h1] <;> ring
  have hsq : 1 - Real.cos u ^ 2 = Real.sin u ^ 2 := by linarith [Real.cos_sq_add_sin_sq u]
  rw [hc_abs, hquot, hsq, Real.sqrt_sq hsin_pos.le]

private lemma sqrt_one_sub_abs_cos_div_of_Ioo_neg {t : ℝ} (k : ℕ)
    (ht : t ∈ Set.Ioo (Real.pi / 2 + Real.pi * k) (Real.pi + Real.pi * k)) :
    Real.sqrt (1 - |Real.cos t| ^ 2) / (2 * |Real.cos t|) = -Real.sin t / (2 * Real.cos t) := by
  set u := t - Real.pi * k
  have hu : u ∈ Set.Ioo (Real.pi / 2) Real.pi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcos_neg : Real.cos u < 0 := by
    have hlt := Real.strictAntiOn_cos ⟨Real.pi_div_two_pos.le, by linarith [Real.pi_pos]⟩
      ⟨by linarith [hu.1, Real.pi_pos], hu.2.le⟩ hu.1
    simpa using hlt
  have hsin_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1, Real.pi_pos]) hu.2
  have ht_eq : t = u + Real.pi * k := by ring
  have hc_abs : |Real.cos t| = -Real.cos u := by
    rw [ht_eq, mul_comm Real.pi (k : ℝ), Real.cos_add_nat_mul_pi]
    rcases neg_one_pow_eq_or ℝ k with h1 | h1 <;> rw [h1]
    · simpa using abs_of_neg hcos_neg
    · simpa [abs_neg] using abs_of_pos (neg_pos.mpr hcos_neg)
  have hquot : -Real.sin t / (2 * Real.cos t) = Real.sin u / (2 * (-Real.cos u)) := by
    rw [ht_eq, mul_comm Real.pi (k : ℝ), Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi]
    rcases neg_one_pow_eq_or ℝ k with h1 | h1 <;> rw [h1] <;> ring
  rw [hc_abs, hquot,
    show 1 - (-Real.cos u) ^ 2 = Real.sin u ^ 2 by linarith [Real.cos_sq_add_sin_sq u],
    Real.sqrt_sq hsin_pos.le]

/-- Complete classification of `(rotCubicMatrix t).Alg` (`t ≥ 0`) in Bekbaev's canonical forms
`CanonicalFormReal ℝ`: every time regime maps explicitly to its normalized class in `a1`–`a15`. -/
theorem rotCubicMatrix_canonicalFormReal_classification {t : ℝ} (ht : 0 ≤ t) :
    ((∃ k : ℕ, t = Real.pi * k) ∧ Nonempty ((rotCubicMatrix t).Alg ≃ₙₐ[ℝ]
      (CanonicalFormReal.a5 (1 / 2 : ℝ) 0).toStructMatrix.Alg)) ∨
    ((∃ k : ℕ, t = Real.pi / 2 + Real.pi * k) ∧ Nonempty ((rotCubicMatrix t).Alg ≃ₙₐ[ℝ]
      (CanonicalFormReal.a8 (0 : ℝ) 0).toStructMatrix.Alg)) ∨
    ((∃ k : ℕ, t = 3 * Real.pi / 4 + Real.pi * k) ∧ Nonempty ((rotCubicMatrix t).Alg ≃ₙₐ[ℝ]
      (CanonicalFormReal.a3 (1 / 2 : ℝ) 0 (1 / 2)).toStructMatrix.Alg)) ∨
    ((∃ k : ℕ, t ∈ Set.Ioo (Real.pi * k) (Real.pi / 2 + Real.pi * k)) ∧
      Nonempty ((rotCubicMatrix t).Alg ≃ₙₐ[ℝ] (CanonicalFormReal.a2 (1 / 2 : ℝ) 0
        (-Real.sin t / (2 * Real.cos t))).toStructMatrix.Alg)) ∨
    ((∃ k : ℕ, t ∈ Set.Ioo (Real.pi / 2 + Real.pi * k) (Real.pi + Real.pi * k) ∧
        t ≠ 3 * Real.pi / 4 + Real.pi * k) ∧
      Nonempty ((rotCubicMatrix t).Alg ≃ₙₐ[ℝ] (CanonicalFormReal.a3 (1 / 2 : ℝ) 0
        (-Real.sin t / (2 * Real.cos t))).toStructMatrix.Alg)) := by
  rcases rotCubicMatrix_time_classification ht with
    ⟨hk, ⟨e⟩⟩ | ⟨hk, ⟨e⟩⟩ | ⟨hk, ⟨e⟩⟩ | ⟨⟨k, hmem⟩, hm, ⟨e⟩⟩ | ⟨⟨k, hmem, hne⟩, hm, ⟨e⟩⟩
  · obtain ⟨e'⟩ := matA1_algEquiv_canonicalFormReal_a5
    exact Or.inl ⟨hk, ⟨e.trans e'⟩⟩
  · obtain ⟨e'⟩ := matA0Pos_algEquiv_canonicalFormReal_a8
    exact Or.inr (Or.inl ⟨hk, ⟨e.trans e'⟩⟩)
  · obtain ⟨e'⟩ := matA2_algEquiv_canonicalFormReal_a3
    exact Or.inr (Or.inr (Or.inl ⟨hk, ⟨e.trans e'⟩⟩))
  · obtain ⟨e'⟩ := matACosPos_algEquiv_canonicalFormReal_a2 hm
    have hq := sqrt_one_sub_abs_cos_div_of_Ioo_pos k hmem
    have hneg : -Real.sqrt (1 - |Real.cos t| ^ 2) / (2 * |Real.cos t|) =
        -Real.sin t / (2 * Real.cos t) := by
      have h' := congrArg Neg.neg hq
      simpa [neg_div] using h'
    rw [hneg] at e'
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨k, hmem⟩, ⟨e.trans e'⟩⟩)))
  · obtain ⟨e'⟩ := matACosNeg_algEquiv_canonicalFormReal_a3 hm
    rw [sqrt_one_sub_abs_cos_div_of_Ioo_neg k hmem] at e'
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨k, hmem, hne⟩, ⟨e.trans e'⟩⟩)))

/-- Sign-sharpness witness on the negative-cosine time branch: at `t = 2π / 3 ∈ (π / 2, π)`,
`(rotCubicMatrix (2π / 3)).Alg` is isomorphic to `CanonicalFormReal.a3 (1 / 2) 0 (√3 / 2)`
(`= a3 (1 / 2) 0 (-sin (2π / 3) / (2 cos (2π / 3)))`) and not to
`CanonicalFormReal.a3 (1 / 2) 0 (sin (2π / 3) / (2 cos (2π / 3)))`. -/
theorem not_algEquiv_rotCubicMatrix_two_pi_div_three_a3_sin_div_cos :
    (2 * Real.pi / 3 ∈ Set.Ioo (Real.pi / 2) Real.pi ∧ 2 * Real.pi / 3 ≠ 3 * Real.pi / 4) ∧
      Nonempty ((rotCubicMatrix (2 * Real.pi / 3)).Alg ≃ₙₐ[ℝ]
        (CanonicalFormReal.a3 (1 / 2 : ℝ) 0
          (-Real.sin (2 * Real.pi / 3) / (2 * Real.cos (2 * Real.pi / 3)))).toStructMatrix.Alg) ∧
      ¬ Nonempty ((rotCubicMatrix (2 * Real.pi / 3)).Alg ≃ₙₐ[ℝ]
        (CanonicalFormReal.a3 (1 / 2 : ℝ) 0
          (Real.sin (2 * Real.pi / 3) / (2 * Real.cos (2 * Real.pi / 3)))).toStructMatrix.Alg) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmem : 2 * Real.pi / 3 ∈ Set.Ioo (Real.pi / 2) Real.pi := ⟨by linarith, by linarith⟩
  have hne : 2 * Real.pi / 3 ≠ 3 * Real.pi / 4 := by linarith
  have hmem0 : 2 * Real.pi / 3 ∈ Set.Ioo (Real.pi / 2 + Real.pi * (0 : ℕ))
      (Real.pi + Real.pi * (0 : ℕ)) := by
    simpa using hmem
  obtain ⟨hm, ⟨e0⟩⟩ := rotCubicMatrix_algEquiv_matACosNeg_of_Ioo 0 hmem0
  obtain ⟨e1⟩ := matACosNeg_algEquiv_canonicalFormReal_a3 hm
  rw [sqrt_one_sub_abs_cos_div_of_Ioo_neg 0 hmem0] at e1
  refine ⟨⟨hmem, hne⟩, ⟨e0.trans e1⟩, ?_⟩
  rintro ⟨eBad⟩
  have hiso :=
    (bekbaev_isNormalized_algEquiv_iff
      (c₁ := CanonicalFormReal.a3 (1 / 2 : ℝ) 0
        (-Real.sin (2 * Real.pi / 3) / (2 * Real.cos (2 * Real.pi / 3))))
      (c₂ := CanonicalFormReal.a3 (1 / 2 : ℝ) 0
        (Real.sin (2 * Real.pi / 3) / (2 * Real.cos (2 * Real.pi / 3))))
      (by simp) (by simp)).mp ⟨(e0.trans e1).symm.trans eBad⟩
  injection hiso with _ _ heq
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hcos, hsin] at heq
  field_simp at heq
  have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  linarith

end RotationalFlow

end Papers.arxiv_2204_13910
