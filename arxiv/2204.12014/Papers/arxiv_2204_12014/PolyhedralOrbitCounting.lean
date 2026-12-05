module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Bender, Debraj Chakrabarti,
   "Polarization identities", arXiv:2204.12014, https://arxiv.org/abs/2204.12014, DOI:
   https://doi.org/10.1016/j.laa.2023.02.006. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12014.QuaternionInfinite
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Orbit–Stabilizer Pole Counting on `S²` for Finite Subgroups of `Sp(1)`

This module sets up the `SO(3)` spatial rotation action of `unitary ℍ[ℝ]` (`Sp(1)`) on the unit
sphere `S²` and establishes the classical orbit–stabilizer pole-counting signature needed for the
finite subgroup classification in Section 5.1.3 (Proposition 5.2) of
Chase Bender and Debraj Chakrabarti, *Polarization identities* (`arXiv:2204.12014`):

1. **Table group orders (`TableOrders`)**:
   exact cardinalities of `paperBinaryTetrahedral` (`24`), `paperBinaryOctahedral` (`48`),
   `paperBinaryIcosahedral` (`120`), and `paperBinaryDihedral n` (`4 * n` for `[NeZero n]`).
2. **Sphere action, stabilizers, and `Iso⁺(V)` (`SphereAction`)**:
   the double-cover homomorphism `permOfU : unitary ℍ[ℝ] →* Equiv.Perm Sphere2` with kernel `{±1}`,
   fixed-axis characterization (`exists_axis_fixedBy_iff`), stabilizer complex rotation coordinate
   `rotComplex`, frame conjugation (`exists_conj_pair`), and the `Iso⁺(V)` injectivity bound
   (`card_isoPlus_le`).
3. **Burnside pole counting (`PoleCounting`)**:
   classification of the pole-orbit signature `(n₁, n₂, n₃)` for any finite nonabelian subgroup
   `G ≤ unitary ℍ[ℝ]` into `(2, 2, m)` (`m ≥ 2`), `(2, 3, 3)`, `(2, 3, 4)`, or `(2, 3, 5)`
   (`classify_pole_signature`), plus `-1 ∈ G` (`neg_one_mem_of_even_range`) and order/lifting
   lemmas across `permOfU`.

## Main declarations

* `Papers.arxiv_2204_12014.natCard_paperBinaryTetrahedral`,
  `Papers.arxiv_2204_12014.natCard_paperBinaryOctahedral`,
  `Papers.arxiv_2204_12014.natCard_paperBinaryIcosahedral`,
  `Papers.arxiv_2204_12014.natCard_paperBinaryDihedral`.
* `Papers.arxiv_2204_12014.Sphere2`, `Papers.arxiv_2204_12014.actU`,
  `Papers.arxiv_2204_12014.permOfU`, `Papers.arxiv_2204_12014.rotComplex`,
  `Papers.arxiv_2204_12014.exists_conj_pair`, `Papers.arxiv_2204_12014.isoPlus`,
  `Papers.arxiv_2204_12014.card_isoPlus_le`.
* `Papers.arxiv_2204_12014.classify_pole_signature`,
  `Papers.arxiv_2204_12014.neg_one_mem_of_even_range`,
  `Papers.arxiv_2204_12014.eq_of_map_permOfU_eq`,
  `Papers.arxiv_2204_12014.natCard_eq_two_mul_map_permOfU`.

## Source correspondence

* `polarization.tex` (`arXiv:2204.12014`):
  - Proposition 5.2 (`\label{prop-quaternions}`, lines 1380–1445) and table (lines 1400–1414).

## Formalization Notes

None.
-/

public section

open scoped Matrix Quaternion RealInnerProductSpace

namespace Papers.arxiv_2204_12014

/-! ### 1. Orders of the Proposition 5.2 table groups -/

section TableOrders

/-- Order of the binary tetrahedral group `paperBinaryTetrahedral` (`|2A₄| = 24`). -/
theorem natCard_paperBinaryTetrahedral : Nat.card paperBinaryTetrahedral = 24 := by
  rw [paperBinaryTetrahedral_eq_binaryTetrahedralSubgroup,
    Quaternion.natCard_binaryTetrahedralSubgroup]

/-- Order of the binary octahedral group `paperBinaryOctahedral` (`|2S₄| = 48`). -/
theorem natCard_paperBinaryOctahedral : Nat.card paperBinaryOctahedral = 48 := by
  rw [paperBinaryOctahedral_eq_binaryOctahedralSubgroup,
    Quaternion.natCard_binaryOctahedralSubgroup]

/-- Order of the binary icosahedral group `paperBinaryIcosahedral` (`|2A₅| = 120`). -/
theorem natCard_paperBinaryIcosahedral : Nat.card paperBinaryIcosahedral = 120 := by
  obtain ⟨c, hc⟩ := paperBinaryIcosahedral_eq_conj_binaryIcosahedralSubgroup
  rw [hc, Nat.card_congr (Quaternion.binaryIcosahedralSubgroup.equivMapOfInjective
    (MulAut.conj c).toMonoidHom (MulAut.conj c).injective).toEquiv.symm,
    Quaternion.natCard_binaryIcosahedralSubgroup]

/-- Order of the binary dihedral group `paperBinaryDihedral n` (`|2D₂ₙ| = 4n` for `n ≠ 0`). -/
theorem natCard_paperBinaryDihedral (n : ℕ) [NeZero n] :
    Nat.card (paperBinaryDihedral n) = 4 * n := by
  rw [paperBinaryDihedral_eq_binaryDihedralUnitarySubgroup,
    Quaternion.natCard_binaryDihedralUnitarySubgroup]

end TableOrders

/-! ### 2. Unit-quaternion action on `S²`, stabilizers, and frame conjugation -/

section SphereAction

/-- The unit sphere `S²` in `EuclideanSpace ℝ (Fin 3)`. -/
abbrev Sphere2 := {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1}

/-- Antipodal map `v ↦ -v` on `Sphere2`. -/
noncomputable def negS (v : Sphere2) : Sphere2 := ⟨-v.1, by simp [v.2]⟩

@[simp]
theorem coe_negS (v : Sphere2) : (negS v).1 = -v.1 := by rfl

theorem negS_ne_self (v : Sphere2) : negS v ≠ v := fun h ↦ by
  have hv : -v.1 = v.1 := congrArg Subtype.val h
  have h2 : (2 : ℝ) • v.1 = 0 := by rw [two_smul]; nth_rw 2 [← hv]; exact add_neg_cancel v.1
  have h0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h1 := v.2; rw [h0, norm_zero] at h1; norm_num at h1

@[simp]
theorem negS_invol (v : Sphere2) : negS (negS v) = v := Subtype.ext (neg_neg v.1)

/-- Spatial rotation action of `unitary ℍ[ℝ]` on `Sphere2`. -/
noncomputable def actU (q : unitary ℍ[ℝ]) (v : Sphere2) : Sphere2 :=
  ⟨Quaternion.rotateVec (q : ℍ[ℝ]) v.1, by
    rw [Quaternion.norm_rotateVec (Quaternion.normSq_coe_unitary_eq_one q), v.2]⟩

@[simp]
theorem coe_actU (q : unitary ℍ[ℝ]) (v : Sphere2) :
    (actU q v).1 = Quaternion.rotateVec (q : ℍ[ℝ]) v.1 := by rfl

theorem actU_one (v : Sphere2) : actU 1 v = v :=
  Subtype.ext (Quaternion.rotateVec_one v.1)

theorem actU_mul (q₁ q₂ : unitary ℍ[ℝ]) (v : Sphere2) :
    actU (q₁ * q₂) v = actU q₁ (actU q₂ v) :=
  Subtype.ext (Quaternion.rotateVec_mul (q₁ : ℍ[ℝ]) (q₂ : ℍ[ℝ]) v.1)

theorem actU_neg_left (q : unitary ℍ[ℝ]) (v : Sphere2) : actU (-q) v = actU q v :=
  Subtype.ext (by simp only [coe_actU, Unitary.coe_neg]; exact Quaternion.rotateVec_neg _ _)

theorem actU_negS (q : unitary ℍ[ℝ]) (v : Sphere2) : actU q (negS v) = negS (actU q v) :=
  Subtype.ext (by
    rw [coe_actU, coe_negS, coe_negS, coe_actU]
    rw [show (-v.1 : EuclideanSpace ℝ (Fin 3)) = (-1 : ℝ) • v.1 by simp,
      Quaternion.rotateVec_smul, neg_one_smul])

theorem inner_actU (q : unitary ℍ[ℝ]) (u v : Sphere2) :
    ⟪(actU q u).1, (actU q v).1⟫ = ⟪u.1, v.1⟫ :=
  Quaternion.inner_rotateVec (Quaternion.normSq_coe_unitary_eq_one q) u.1 v.1

theorem actU_eq_iff (q : unitary ℍ[ℝ]) (u v : Sphere2) :
    actU q u = v ↔
      (q : ℍ[ℝ]) * Quaternion.ofVec u.1 = Quaternion.ofVec v.1 * (q : ℍ[ℝ]) := by
  constructor
  · intro h
    have hof := congrArg Quaternion.ofVec (congrArg Subtype.val h)
    rw [coe_actU, Quaternion.ofVec_rotateVec] at hof
    calc (q : ℍ[ℝ]) * Quaternion.ofVec u.1
        = ((q : ℍ[ℝ]) * Quaternion.ofVec u.1 * star (q : ℍ[ℝ])) * (q : ℍ[ℝ]) := by
            simp only [mul_assoc, (Unitary.mem_iff.mp q.2).1, mul_one]
      _ = Quaternion.ofVec v.1 * (q : ℍ[ℝ]) := by rw [hof]
  · intro hcomm; apply Subtype.ext; rw [coe_actU]; apply Quaternion.ofVec_inj.mp
    rw [Quaternion.ofVec_rotateVec, hcomm, mul_assoc, (Unitary.mem_iff.mp q.2).2, mul_one]

/-- Double-cover homomorphism `unitary ℍ[ℝ] →* Equiv.Perm Sphere2` (`Sp(1) → SO(3)`). -/
noncomputable def permOfU : unitary ℍ[ℝ] →* Equiv.Perm Sphere2 where
  toFun q :=
    { toFun := actU q
      invFun := actU q⁻¹
      left_inv := fun v ↦ by rw [← actU_mul, inv_mul_cancel, actU_one]
      right_inv := fun v ↦ by rw [← actU_mul, mul_inv_cancel, actU_one] }
  map_one' := Equiv.Perm.ext actU_one
  map_mul' q₁ q₂ := Equiv.Perm.ext (actU_mul q₁ q₂)

theorem permOfU_apply (q : unitary ℍ[ℝ]) (v : Sphere2) : permOfU q v = actU q v := by rfl

theorem permOfU_eq_one_iff (q : unitary ℍ[ℝ]) : permOfU q = 1 ↔ q = 1 ∨ q = -1 := by
  constructor
  · intro h
    have hid : ∀ v : EuclideanSpace ℝ (Fin 3), Quaternion.rotateVec (q : ℍ[ℝ]) v = v :=
      fun v ↦ by
        by_cases hv : v = 0
        · subst hv; simp [Quaternion.rotateVec_def]
        · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
          let u : Sphere2 := ⟨‖v‖⁻¹ • v, by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
              inv_mul_cancel₀ hnv]⟩
          have hu1 : Quaternion.rotateVec (q : ℍ[ℝ]) u.1 = u.1 := congrArg Subtype.val <| by
            simpa [permOfU_apply] using congrFun (congrArg DFunLike.coe h) u
          calc Quaternion.rotateVec (q : ℍ[ℝ]) v
              = Quaternion.rotateVec (q : ℍ[ℝ]) (‖v‖ • u.1) := by
                  congr 1; dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hnv, one_smul]
            _ = ‖v‖ • u.1 := by rw [Quaternion.rotateVec_smul, hu1]
            _ = v := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hnv, one_smul]
    rcases (Quaternion.rotateVec_eq_id_iff_of_normSq_one
        (Quaternion.normSq_coe_unitary_eq_one q)).mp hid with h1 | hneg1
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext (by rw [Unitary.coe_neg]; exact hneg1))
  · rintro (rfl | rfl)
    · exact map_one permOfU
    · exact Equiv.Perm.ext (fun v ↦ (actU_neg_left 1 v).trans (actU_one v))

theorem inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

private lemma norm_sq_cross_eq' (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  have hc : (WithLp.ofLp u ⨯₃ WithLp.ofLp v) 0 = u 1 * v 2 - u 2 * v 1 ∧
      (WithLp.ofLp u ⨯₃ WithLp.ofLp v) 1 = u 2 * v 0 - u 0 * v 2 ∧
      (WithLp.ofLp u ⨯₃ WithLp.ofLp v) 2 = u 0 * v 1 - u 1 * v 0 := by simp [cross_apply]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_fin3, inner_fin3, inner_fin3, inner_fin3]
  change (WithLp.ofLp u ⨯₃ WithLp.ofLp v) 0 * (WithLp.ofLp u ⨯₃ WithLp.ofLp v) 0 +
      (WithLp.ofLp u ⨯₃ WithLp.ofLp v) 1 * (WithLp.ofLp u ⨯₃ WithLp.ofLp v) 1 +
      (WithLp.ofLp u ⨯₃ WithLp.ofLp v) 2 * (WithLp.ofLp u ⨯₃ WithLp.ofLp v) 2 = _
  rw [hc.1, hc.2.1, hc.2.2]; ring

private lemma eq_inner_smul_of_cross_zero {v : EuclideanSpace ℝ (Fin 3)} {p : Sphere2}
    (h : WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp p.1) = 0) : v = ⟪v, p.1⟫ • p.1 := by
  have hcc : WithLp.toLp 2 ((WithLp.ofLp v ⨯₃ WithLp.ofLp p.1) ⨯₃ WithLp.ofLp p.1) = 0 := by
    rw [show WithLp.ofLp v ⨯₃ WithLp.ofLp p.1 = 0 from congrArg WithLp.ofLp h,
      LinearMap.map_zero₂ crossProduct, WithLp.toLp_zero]
  have htri : WithLp.toLp 2 ((WithLp.ofLp v ⨯₃ WithLp.ofLp p.1) ⨯₃ WithLp.ofLp p.1) =
      ⟪v, p.1⟫ • p.1 - v := by
    ext i
    change ((WithLp.ofLp v ⨯₃ WithLp.ofLp p.1) ⨯₃ WithLp.ofLp p.1) i = (⟪v, p.1⟫ • p.1 - v) i
    have hdot : ∀ a b : EuclideanSpace ℝ (Fin 3), WithLp.ofLp a ⬝ᵥ WithLp.ofLp b = ⟪a, b⟫ :=
      fun a b ↦ by rw [inner_fin3, dotProduct, Fin.sum_univ_three]
    have hpp : WithLp.ofLp p.1 ⬝ᵥ WithLp.ofLp p.1 = 1 := by
      rw [hdot, real_inner_self_eq_norm_sq, p.2, one_pow]
    rw [cross_cross_eq_smul_sub_smul, hdot, hpp]; simp
  rw [htri] at hcc; exact (sub_eq_zero.mp hcc).symm

private lemma actU_eq_self_iff_cross_zero (q : unitary ℍ[ℝ]) (v : Sphere2) :
    actU q v = v ↔
      WithLp.toLp 2 (WithLp.ofLp (q : ℍ[ℝ]).vecPart ⨯₃ WithLp.ofLp v.1) = 0 := by
  rw [actU_eq_iff]
  have hq := (Quaternion.mkVec_re_vecPart (q : ℍ[ℝ])).symm
  have hL : (q : ℍ[ℝ]) * Quaternion.ofVec v.1 =
      Quaternion.mkVec (-⟪(q : ℍ[ℝ]).vecPart, v.1⟫) ((q : ℍ[ℝ]).re • v.1 +
        WithLp.toLp 2 (WithLp.ofLp (q : ℍ[ℝ]).vecPart ⨯₃ WithLp.ofLp v.1)) := by
    conv_lhs => rw [hq, Quaternion.ofVec_def, Quaternion.mkVec_mul_mkVec]; simp
  have hR : Quaternion.ofVec v.1 * (q : ℍ[ℝ]) =
      Quaternion.mkVec (-⟪v.1, (q : ℍ[ℝ]).vecPart⟫) ((q : ℍ[ℝ]).re • v.1 -
        WithLp.toLp 2 (WithLp.ofLp (q : ℍ[ℝ]).vecPart ⨯₃ WithLp.ofLp v.1)) := by
    conv_lhs => rw [hq, Quaternion.ofVec_def, Quaternion.mkVec_mul_mkVec]
    rw [zero_mul, zero_sub, zero_smul, zero_add,
      show WithLp.toLp 2 (WithLp.ofLp v.1 ⨯₃ WithLp.ofLp (q : ℍ[ℝ]).vecPart) =
        -WithLp.toLp 2 (WithLp.ofLp (q : ℍ[ℝ]).vecPart ⨯₃ WithLp.ofLp v.1) by
          rw [← WithLp.toLp_neg, cross_anticomm], ← sub_eq_add_neg]
  rw [hL, hR, Quaternion.mkVec_inj, real_inner_comm]
  refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun hz ↦ ⟨rfl, by rw [hz, add_zero, sub_zero]⟩⟩
  have h2 : (2 : ℝ) • WithLp.toLp 2
      (WithLp.ofLp (q : ℍ[ℝ]).vecPart ⨯₃ WithLp.ofLp v.1) = 0 := by
    rw [two_smul]; have hsub := sub_eq_zero.mpr hv; abel_nf at hsub ⊢; exact hsub
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem exists_axis_fixedBy_iff (q : unitary ℍ[ℝ]) (hq : permOfU q ≠ 1) :
    ∃ u : Sphere2, ∀ v : Sphere2, actU q v = v ↔ v = u ∨ v = negS u := by
  have hne : q ≠ 1 ∧ q ≠ -1 := by simpa [not_or] using (permOfU_eq_one_iff q).not.mp hq
  set w := (q : ℍ[ℝ]).vecPart
  have hw : w ≠ 0 := fun hw0 ↦ by
    have hns : (q : ℍ[ℝ]).re ^ 2 = 1 := by
      have h := (Quaternion.normSq_mkVec (q : ℍ[ℝ]).re w).symm
      rw [Quaternion.mkVec_re_vecPart, Quaternion.normSq_coe_unitary_eq_one, hw0, norm_zero] at h
      linarith
    rcases sq_eq_one_iff.mp hns with hr | hr
    · exact hne.1 (Subtype.ext <| by
        rw [← Quaternion.mkVec_re_vecPart (q : ℍ[ℝ]), hr, show (q : ℍ[ℝ]).vecPart = 0 from hw0]
        ext <;> simp [Quaternion.mkVec_def])
    · exact hne.2 (Subtype.ext <| by
        rw [← Quaternion.mkVec_re_vecPart (q : ℍ[ℝ]), hr, show (q : ℍ[ℝ]).vecPart = 0 from hw0,
          Unitary.coe_neg]
        ext <;> simp [Quaternion.mkVec_def])
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let u : Sphere2 := ⟨‖w‖⁻¹ • w, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ hnw]⟩
  refine ⟨u, fun v ↦ ?_⟩
  rw [actU_eq_self_iff_cross_zero]
  have hcross_scale : WithLp.toLp 2 (WithLp.ofLp w ⨯₃ WithLp.ofLp v.1) =
      ‖w‖ • WithLp.toLp 2 (WithLp.ofLp u.1 ⨯₃ WithLp.ofLp v.1) := by
    have hw_eq : w = ‖w‖ • u.1 := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hnw, one_smul]
    conv_lhs => rw [hw_eq]
    change WithLp.toLp 2 ((‖w‖ • WithLp.ofLp u.1) ⨯₃ WithLp.ofLp v.1) = _
    rw [LinearMap.map_smul₂, WithLp.toLp_smul]
  rw [hcross_scale, smul_eq_zero, or_iff_right hnw, ← norm_eq_zero,
    ← sq_eq_zero_iff, norm_sq_cross_eq', u.2, v.2, one_pow, mul_one,
    sub_eq_zero, eq_comm, sq_eq_one_iff]
  constructor
  · rintro (hin | hin)
    · left; apply Subtype.ext
      have hsq : ‖v.1 - u.1‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, u.2, v.2]
        rw [real_inner_comm u.1 v.1, hin]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · right; apply Subtype.ext
      have hsq : ‖v.1 + u.1‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, u.2, v.2]
        rw [real_inner_comm u.1 v.1, hin]; ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro (rfl | rfl)
    · left; rw [real_inner_self_eq_norm_sq, u.2, one_pow]
    · right; rw [coe_negS, inner_neg_right, real_inner_self_eq_norm_sq, u.2]; norm_num

private lemma vecPart_eq_inner_smul_of_actU_eq {q : unitary ℍ[ℝ]} {p : Sphere2}
    (h : actU q p = p) : (q : ℍ[ℝ]).vecPart = ⟪(q : ℍ[ℝ]).vecPart, p.1⟫ • p.1 :=
  eq_inner_smul_of_cross_zero ((actU_eq_self_iff_cross_zero q p).mp h)

private lemma comm_of_actU_eq {q₁ q₂ : unitary ℍ[ℝ]} {p : Sphere2}
    (h₁ : actU q₁ p = p) (h₂ : actU q₂ p = p) : q₁ * q₂ = q₂ * q₁ := by
  apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul]
  have hv₁ : (q₁ : ℍ[ℝ]) = Quaternion.mkVec (q₁ : ℍ[ℝ]).re
      (⟪(q₁ : ℍ[ℝ]).vecPart, p.1⟫ • p.1) := by
    rw [← vecPart_eq_inner_smul_of_actU_eq h₁, Quaternion.mkVec_re_vecPart]
  have hv₂ : (q₂ : ℍ[ℝ]) = Quaternion.mkVec (q₂ : ℍ[ℝ]).re
      (⟪(q₂ : ℍ[ℝ]).vecPart, p.1⟫ • p.1) := by
    rw [← vecPart_eq_inner_smul_of_actU_eq h₂, Quaternion.mkVec_re_vecPart]
  rw [hv₁, hv₂, Quaternion.mkVec_mul_mkVec, Quaternion.mkVec_mul_mkVec]
  have hc0 : ∀ a b : ℝ,
      WithLp.toLp 2 (WithLp.ofLp (a • p.1) ⨯₃ WithLp.ofLp (b • p.1)) = 0 := fun a b ↦ by
    apply congrArg (WithLp.toLp 2)
    change (a • WithLp.ofLp p.1) ⨯₃ (b • WithLp.ofLp p.1) = 0
    rw [LinearMap.map_smul₂, map_smul, cross_self, smul_zero, smul_zero]
  rw [hc0, hc0, real_inner_comm (⟪(q₂ : ℍ[ℝ]).vecPart, p.1⟫ • p.1)]
  congr 1
  · ring
  · rw [add_zero, add_zero, smul_smul, smul_smul]; exact add_comm _ _

/-- Complex rotation coordinate `(q.re) + i ⟪q.vecPart, p⟫` for `q` fixing axis `p`. -/
noncomputable def rotComplex (p : Sphere2) (q : ℍ[ℝ]) : ℂ := ⟨q.re, ⟪q.vecPart, p.1⟫⟩

theorem rotComplex_def (p : Sphere2) (q : ℍ[ℝ]) :
    rotComplex p q = ⟨q.re, ⟪q.vecPart, p.1⟫⟩ := by rfl

@[simp]
theorem re_rotComplex (p : Sphere2) (q : ℍ[ℝ]) : (rotComplex p q).re = q.re := by
  rw [rotComplex_def]

@[simp]
theorem im_rotComplex (p : Sphere2) (q : ℍ[ℝ]) : (rotComplex p q).im = ⟪q.vecPart, p.1⟫ := by
  rw [rotComplex_def]

theorem normSq_rotComplex {q : unitary ℍ[ℝ]} {p : Sphere2} (h : actU q p = p) :
    Complex.normSq (rotComplex p (q : ℍ[ℝ])) = 1 := by
  have hnorm : ‖(q : ℍ[ℝ]).vecPart‖ ^ 2 = ⟪(q : ℍ[ℝ]).vecPart, p.1⟫ ^ 2 := by
    conv_lhs => rw [vecPart_eq_inner_smul_of_actU_eq h]
    rw [norm_smul, p.2, mul_one, Real.norm_eq_abs, sq_abs]
  have hns := (Quaternion.normSq_mkVec (q : ℍ[ℝ]).re (q : ℍ[ℝ]).vecPart).symm
  rw [Quaternion.mkVec_re_vecPart, Quaternion.normSq_coe_unitary_eq_one] at hns
  rw [Complex.normSq_apply, re_rotComplex, im_rotComplex]; linarith

theorem rotComplex_mul {q₁ q₂ : unitary ℍ[ℝ]} {p : Sphere2}
    (h₁ : actU q₁ p = p) (h₂ : actU q₂ p = p) :
    rotComplex p ((q₁ * q₂ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      rotComplex p (q₁ : ℍ[ℝ]) * rotComplex p (q₂ : ℍ[ℝ]) := by
  have hv₁ : (q₁ : ℍ[ℝ]) = Quaternion.mkVec (q₁ : ℍ[ℝ]).re
      (⟪(q₁ : ℍ[ℝ]).vecPart, p.1⟫ • p.1) := by
    rw [← vecPart_eq_inner_smul_of_actU_eq h₁, Quaternion.mkVec_re_vecPart]
  have hv₂ : (q₂ : ℍ[ℝ]) = Quaternion.mkVec (q₂ : ℍ[ℝ]).re
      (⟪(q₂ : ℍ[ℝ]).vecPart, p.1⟫ • p.1) := by
    rw [← vecPart_eq_inner_smul_of_actU_eq h₂, Quaternion.mkVec_re_vecPart]
  have hpp : ⟪p.1, p.1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, p.2, one_pow]
  have hm : ((q₁ * q₂ : unitary ℍ[ℝ]) : ℍ[ℝ]) = Quaternion.mkVec
      ((q₁ : ℍ[ℝ]).re * (q₂ : ℍ[ℝ]).re - ⟪(q₁ : ℍ[ℝ]).vecPart, p.1⟫ * ⟪(q₂ : ℍ[ℝ]).vecPart, p.1⟫)
      (((q₁ : ℍ[ℝ]).re * ⟪(q₂ : ℍ[ℝ]).vecPart, p.1⟫ +
        (q₂ : ℍ[ℝ]).re * ⟪(q₁ : ℍ[ℝ]).vecPart, p.1⟫) • p.1) := by
    rw [Submonoid.coe_mul]; conv_lhs => rw [hv₁, hv₂, Quaternion.mkVec_mul_mkVec]
    have hc0 : (WithLp.ofLp (⟪(q₁ : ℍ[ℝ]).vecPart, p.1⟫ • p.1) ⨯₃
        WithLp.ofLp (⟪(q₂ : ℍ[ℝ]).vecPart, p.1⟫ • p.1)) = 0 := by
      change (⟪(q₁ : ℍ[ℝ]).vecPart, p.1⟫ • WithLp.ofLp p.1) ⨯₃
        (⟪(q₂ : ℍ[ℝ]).vecPart, p.1⟫ • WithLp.ofLp p.1) = 0
      rw [LinearMap.map_smul₂, map_smul, cross_self, smul_zero, smul_zero]
    rw [hc0, WithLp.toLp_zero, add_zero, real_inner_smul_left, real_inner_smul_right, hpp, mul_one,
      smul_smul, smul_smul, ← add_smul]
  apply Complex.ext
  · simp [hm]
  · simp [hm, real_inner_smul_left, p.2]; ring

theorem rotComplex_inv {q : unitary ℍ[ℝ]} {p : Sphere2} (h : actU q p = p) :
    rotComplex p ((q⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) = (rotComplex p (q : ℍ[ℝ]))⁻¹ := by
  have hinv : actU q⁻¹ p = p := by
    calc actU q⁻¹ p = actU q⁻¹ (actU q p) := by rw [h]
      _ = p := by rw [← actU_mul, inv_mul_cancel, actU_one]
  have hnz : rotComplex p (q : ℍ[ℝ]) ≠ 0 := fun hz ↦ by
    have hns := normSq_rotComplex h; rw [hz, map_zero] at hns; norm_num at hns
  apply mul_left_cancel₀ hnz
  rw [← rotComplex_mul h hinv, mul_inv_cancel, OneMemClass.coe_one, mul_inv_cancel₀ hnz]
  apply Complex.ext <;> simp

theorem rotComplex_inj_of_actU_eq {q₁ q₂ : unitary ℍ[ℝ]} {p : Sphere2}
    (h₁ : actU q₁ p = p) (h₂ : actU q₂ p = p)
    (hz : rotComplex p (q₁ : ℍ[ℝ]) = rotComplex p (q₂ : ℍ[ℝ])) : q₁ = q₂ := by
  have hre : (q₁ : ℍ[ℝ]).re = (q₂ : ℍ[ℝ]).re := by
    simpa [re_rotComplex] using congrArg Complex.re hz
  have him : ⟪(q₁ : ℍ[ℝ]).vecPart, p.1⟫ = ⟪(q₂ : ℍ[ℝ]).vecPart, p.1⟫ := by
    simpa [im_rotComplex] using congrArg Complex.im hz
  apply Subtype.ext
  rw [← Quaternion.mkVec_re_vecPart (q₁ : ℍ[ℝ]), ← Quaternion.mkVec_re_vecPart (q₂ : ℍ[ℝ]),
    vecPart_eq_inner_smul_of_actU_eq h₁, vecPart_eq_inner_smul_of_actU_eq h₂, hre, him]

theorem rotComplex_sq_eq_iff {q₁ q₂ : unitary ℍ[ℝ]} {p : Sphere2}
    (h₁ : actU q₁ p = p) (h₂ : actU q₂ p = p) :
    (rotComplex p (q₁ : ℍ[ℝ])) ^ 2 = (rotComplex p (q₂ : ℍ[ℝ])) ^ 2 ↔
      permOfU q₁ = permOfU q₂ := by
  have h2_inv : actU q₂⁻¹ p = p := by
    calc actU q₂⁻¹ p = actU q₂⁻¹ (actU q₂ p) := by rw [h₂]
      _ = p := by rw [← actU_mul, inv_mul_cancel, actU_one]
  have h12 : actU (q₁ * q₂⁻¹) p = p := by rw [actU_mul, h2_inv, h₁]
  have hz12 : rotComplex p ((q₁ * q₂⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      rotComplex p (q₁ : ℍ[ℝ]) * (rotComplex p (q₂ : ℍ[ℝ]))⁻¹ := by
    rw [rotComplex_mul h₁ h2_inv, rotComplex_inv h₂]
  have hnz2 : rotComplex p (q₂ : ℍ[ℝ]) ≠ 0 := fun hz ↦ by
    have hns := normSq_rotComplex h₂; rw [hz, map_zero] at hns; norm_num at hns
  have hone : rotComplex p (1 : ℍ[ℝ]) = 1 := by apply Complex.ext <;> simp
  have hneg1 : rotComplex p (-1 : ℍ[ℝ]) = -1 := by apply Complex.ext <;> simp
  constructor
  · intro hsq
    have hdiv : (rotComplex p (q₁ : ℍ[ℝ]) * (rotComplex p (q₂ : ℍ[ℝ]))⁻¹) ^ 2 = 1 := by
      rw [mul_pow, inv_pow, hsq, mul_inv_cancel₀ (pow_ne_zero 2 hnz2)]
    rw [← hz12] at hdiv
    rcases sq_eq_one_iff.mp hdiv with hpos | hneg
    · exact congrArg permOfU <| mul_inv_eq_one.mp <|
        rotComplex_inj_of_actU_eq h12 (actU_one p) (hpos.trans hone.symm)
    · have hq : q₁ * q₂⁻¹ = -1 := rotComplex_inj_of_actU_eq h12
        ((actU_neg_left 1 p).trans (actU_one p)) (by simpa [Unitary.coe_neg, hneg1] using hneg)
      have hp := (permOfU_eq_one_iff _).mpr (Or.inr hq)
      rwa [map_mul, map_inv, mul_inv_eq_one] at hp
  · intro hperm
    have hp12 : permOfU (q₁ * q₂⁻¹) = 1 := by rw [map_mul, map_inv, hperm, mul_inv_cancel]
    rcases (permOfU_eq_one_iff _).mp hp12 with hq | hq
    · rw [mul_inv_eq_one.mp hq]
    · have hzq : rotComplex p ((q₁ * q₂⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 := by
        simpa [hq, Unitary.coe_neg] using hneg1
      rw [hzq] at hz12
      have hq1 : rotComplex p (q₁ : ℍ[ℝ]) = -rotComplex p (q₂ : ℍ[ℝ]) := by
        calc rotComplex p (q₁ : ℍ[ℝ])
            = (rotComplex p (q₁ : ℍ[ℝ]) * (rotComplex p (q₂ : ℍ[ℝ]))⁻¹) *
                rotComplex p (q₂ : ℍ[ℝ]) := by rw [mul_assoc, inv_mul_cancel₀ hnz2, mul_one]
          _ = -rotComplex p (q₂ : ℍ[ℝ]) := by rw [← hz12, neg_one_mul]
      rw [hq1, neg_sq]

private lemma exists_cos_sin_of_sq_add_sq_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, x = Real.cos θ ∧ y = Real.sin θ := by
  have hx1 : -1 ≤ x := by nlinarith
  have hx2 : x ≤ 1 := by nlinarith
  have hy_abs : |y| = Real.sqrt (1 - x ^ 2) := by rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
  by_cases hy : 0 ≤ y
  · exact ⟨Real.arccos x, (Real.cos_arccos hx1 hx2).symm,
      by rw [Real.sin_arccos, ← hy_abs, abs_of_nonneg hy]⟩
  · exact ⟨-Real.arccos x, by rw [Real.cos_neg, Real.cos_arccos hx1 hx2],
      by rw [Real.sin_neg, Real.sin_arccos, ← hy_abs, abs_of_neg (not_le.mp hy), neg_neg]⟩

theorem rotateVec_eq_of_actU_eq {q : unitary ℍ[ℝ]} {p : Sphere2} (h : actU q p = p)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.rotateVec (q : ℍ[ℝ]) v =
      ((rotComplex p (q : ℍ[ℝ]) ^ 2).re) • v +
        ((rotComplex p (q : ℍ[ℝ]) ^ 2).im) •
          WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp v) +
        (1 - (rotComplex p (q : ℍ[ℝ]) ^ 2).re) • (⟪p.1, v⟫ • p.1) := by
  have hsq : (q : ℍ[ℝ]).re ^ 2 + ⟪(q : ℍ[ℝ]).vecPart, p.1⟫ ^ 2 = 1 := by
    have hns := normSq_rotComplex h
    rw [Complex.normSq_apply, re_rotComplex, im_rotComplex] at hns
    linarith
  obtain ⟨θ, hr, hs⟩ := exists_cos_sin_of_sq_add_sq_eq_one hsq
  have hq : q = axisAngleUnit p.1 p.2 θ := by
    apply Subtype.ext
    rw [coe_axisAngleUnit, Quaternion.axisAngleQuat_def, ← hr, ← hs,
      ← vecPart_eq_inner_smul_of_actU_eq h, Quaternion.mkVec_re_vecPart]
  nth_rw 1 [hq]
  rw [coe_axisAngleUnit, Quaternion.rotateVec_axisAngleQuat p.2 θ v]
  have hre : Real.cos (2 * θ) = (rotComplex p (q : ℍ[ℝ]) ^ 2).re := by
    rw [sq (rotComplex p (q : ℍ[ℝ])), Complex.mul_re, re_rotComplex, im_rotComplex,
      Real.cos_two_mul', ← hr, ← hs]; ring
  have him : Real.sin (2 * θ) = (rotComplex p (q : ℍ[ℝ]) ^ 2).im := by
    rw [sq (rotComplex p (q : ℍ[ℝ])), Complex.mul_im, re_rotComplex, im_rotComplex,
      Real.sin_two_mul, ← hr, ← hs]; ring
  rw [hre, him]

private lemma sq_eq_neg_one_of_permOfU_sq_eq_one {q : unitary ℍ[ℝ]}
    (hne : permOfU q ≠ 1) (hsq : permOfU q ^ 2 = 1) : q ^ 2 = -1 := by
  rcases (permOfU_eq_one_iff (q ^ 2)).mp (by rw [map_pow]; exact hsq) with h1 | hneg1
  · exfalso
    have hq_sq : (q : ℍ[ℝ]) ^ 2 = 1 := by
      simpa [sq, Submonoid.coe_mul] using congrArg Subtype.val h1
    set r := (q : ℍ[ℝ]).re; set w := (q : ℍ[ℝ]).vecPart
    have hns := (Quaternion.normSq_mkVec r w).symm
    rw [Quaternion.mkVec_re_vecPart, Quaternion.normSq_coe_unitary_eq_one] at hns
    have hprod : Quaternion.mkVec r w * Quaternion.mkVec r w = Quaternion.mkVec 1 0 := by
      rw [Quaternion.mkVec_re_vecPart, show Quaternion.mkVec 1 (0 : EuclideanSpace ℝ (Fin 3)) = 1
        from by ext <;> simp [Quaternion.mkVec_def], ← sq]
      exact hq_sq
    rw [Quaternion.mkVec_mul_mkVec, Quaternion.mkVec_inj, real_inner_self_eq_norm_sq] at hprod
    have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [hprod.1]))
    rcases sq_eq_one_iff.mp (by linarith : r ^ 2 = 1) with hr | hr
    · exact hne ((permOfU_eq_one_iff q).mpr (Or.inl (Subtype.ext <| by
        rw [← Quaternion.mkVec_re_vecPart (q : ℍ[ℝ]), show (q : ℍ[ℝ]).re = 1 from hr,
          show (q : ℍ[ℝ]).vecPart = 0 from hw0]
        ext <;> simp [Quaternion.mkVec_def])))
    · exact hne ((permOfU_eq_one_iff q).mpr (Or.inr (Subtype.ext <| by
        rw [← Quaternion.mkVec_re_vecPart (q : ℍ[ℝ]), show (q : ℍ[ℝ]).re = -1 from hr,
          show (q : ℍ[ℝ]).vecPart = 0 from hw0, Unitary.coe_neg]
        ext <;> simp [Quaternion.mkVec_def])))
  · exact hneg1

theorem neg_one_mem_of_even_range (G : Subgroup (unitary ℍ[ℝ])) [Finite G]
    (heven : 2 ∣ Nat.card (G.map permOfU)) : (-1 : unitary ℍ[ℝ]) ∈ G := by
  have _ : Finite (G.map permOfU) :=
    Finite.of_surjective (permOfU.subgroupMap G) (permOfU.subgroupMap_surjective G)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' 2 heven
  have hkne : k ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hk; norm_num at hk
  have hksq : k ^ 2 = 1 := by rw [← hk, pow_orderOf_eq_one]
  rcases k.2 with ⟨g, hg, hgk⟩
  exact (sq_eq_neg_one_of_permOfU_sq_eq_one (fun h ↦ hkne (Subtype.ext (hgk.symm.trans h)))
    (by simpa [← hgk] using congrArg Subtype.val hksq)) ▸ G.pow_mem hg 2

private lemma exists_orth_unit (p : Sphere2) : ∃ w : Sphere2, ⟪p.1, w.1⟫ = 0 := by
  let v₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-p.1 1, p.1 0, 0]
  let v₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -p.1 2, p.1 1]
  have h1 : ⟪p.1, v₁⟫ = 0 := by rw [inner_fin3]; simp [v₁]; ring
  have h2 : ⟪p.1, v₂⟫ = 0 := by rw [inner_fin3]; simp [v₂]; ring
  have hsum : ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = (p.1 0) ^ 2 + 2 * (p.1 1) ^ 2 + (p.1 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_fin3, inner_fin3]
    simp [v₁, v₂]; ring
  have hp2 : (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 2) ^ 2 = 1 := by
    have hnp := congrArg (· ^ 2) p.2
    rw [← real_inner_self_eq_norm_sq, inner_fin3, one_pow] at hnp; linarith
  have hpos : 0 < ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by nlinarith [sq_nonneg (p.1 1)]
  by_cases hv₁ : v₁ = 0
  · have hv₂ : ‖v₂‖ ≠ 0 := fun h0 ↦ by rw [hv₁, norm_zero, h0] at hpos; norm_num at hpos
    refine ⟨⟨‖v₂‖⁻¹ • v₂, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hv₂]⟩, by rw [real_inner_smul_right, h2, mul_zero]⟩
  · have hv₁' : ‖v₁‖ ≠ 0 := norm_ne_zero_iff.mpr hv₁
    refine ⟨⟨‖v₁‖⁻¹ • v₁, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hv₁']⟩, by rw [real_inner_smul_right, h1, mul_zero]⟩

theorem exists_conj_pair (p₁ q₁ p₂ q₂ : Sphere2)
    (hin : ⟪p₁.1, q₁.1⟫ = ⟪p₂.1, q₂.1⟫) (hgt : -1 < ⟪p₁.1, q₁.1⟫) (hlt : ⟪p₁.1, q₁.1⟫ < 1) :
    ∃ c : unitary ℍ[ℝ], actU c p₁ = p₂ ∧ actU c q₁ = q₂ := by
  have hc1_ex : ∃ c₁ : unitary ℍ[ℝ], actU c₁ p₁ = p₂ := by
    by_cases hanti : ⟪p₁.1, p₂.1⟫ = -1
    · obtain ⟨w, hw⟩ := exists_orth_unit p₁
      have hp_eq : p₂ = negS p₁ := Subtype.ext <| eq_neg_of_add_eq_zero_left <| norm_eq_zero.mp <|
        sq_eq_zero_iff.mp <| by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, p₁.2, p₂.2]
          rw [real_inner_comm p₁.1 p₂.1, hanti]; ring
      refine ⟨axisAngleUnit w.1 w.2 (Real.pi / 2), Subtype.ext ?_⟩
      rw [coe_actU, rotateVec_axisAngleUnit, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi,
        Real.sin_pi, zero_smul, add_zero, real_inner_comm p₁.1 w.1, hw, zero_smul, smul_zero,
        add_zero, neg_one_smul, hp_eq, coe_negS]
    · exact ⟨⟨Quaternion.arcQuat p₁.1 p₂.1, (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr
        (Quaternion.normSq_arcQuat p₁.2 p₂.2 hanti)⟩,
        Subtype.ext (Quaternion.rotateVec_arcQuat p₁.2 p₂.2 hanti)⟩
  obtain ⟨c₁, hc1⟩ := hc1_ex
  let q₁' := actU c₁ q₁
  have hq1'_in : ⟪p₂.1, q₁'.1⟫ = ⟪p₂.1, q₂.1⟫ := by
    dsimp [q₁']; nth_rw 1 [← hc1]; rw [inner_actU, hin]
  set d := ⟪p₂.1, q₂.1⟫
  have h1d : 0 < 1 - d ^ 2 := by nlinarith [hin ▸ hgt, hin ▸ hlt]
  set r := Real.sqrt (1 - d ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1d
  have hr_sq : r ^ 2 = 1 - d ^ 2 := Real.sq_sqrt h1d.le
  let mkUnitOrth (v : Sphere2) (hv : ⟪p₂.1, v.1⟫ = d) : Sphere2 := ⟨r⁻¹ • (v.1 - d • p₂.1), by
    have hsq : ‖v.1 - d • p₂.1‖ ^ 2 = r ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, v.2, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, p₂.2]
      rw [real_inner_comm p₂.1 v.1, hv]; linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    have hn : ‖v.1 - d • p₂.1‖ = r := by nlinarith [norm_nonneg (v.1 - d • p₂.1)]
    rw [hn, inv_mul_cancel₀ hr_pos.ne']⟩
  let u₁ := mkUnitOrth q₁' hq1'_in
  let u₂ := mkUnitOrth q₂ rfl
  have hpu1 : ⟪p₂.1, u₁.1⟫ = 0 := by
    dsimp [u₁, mkUnitOrth]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      p₂.2, hq1'_in]; simp [d]
  have hpu2 : ⟪p₂.1, u₂.1⟫ = 0 := by
    dsimp [u₂, mkUnitOrth]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      p₂.2]; simp [d]
  let w : Sphere2 := ⟨WithLp.toLp 2 (WithLp.ofLp p₂.1 ⨯₃ WithLp.ofLp u₁.1), by
    have hsq : ‖WithLp.toLp 2 (WithLp.ofLp p₂.1 ⨯₃ WithLp.ofLp u₁.1)‖ ^ 2 = 1 := by
      rw [norm_sq_cross_eq', p₂.2, u₁.2, hpu1]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (WithLp.ofLp p₂.1 ⨯₃ WithLp.ofLp u₁.1))]⟩
  have hu1w : ⟪u₁.1, w.1⟫ = 0 := by rw [inner_fin3]; simp [w, cross_apply]; ring
  have hcross_u12 : WithLp.toLp 2 (WithLp.ofLp u₁.1 ⨯₃ WithLp.ofLp u₂.1) = ⟪w.1, u₂.1⟫ • p₂.1 := by
    have hcz : WithLp.toLp 2
        (WithLp.ofLp (WithLp.toLp 2 (WithLp.ofLp u₁.1 ⨯₃ WithLp.ofLp u₂.1)) ⨯₃
          WithLp.ofLp p₂.1) = 0 := by
      ext i; change ((WithLp.ofLp u₁.1 ⨯₃ WithLp.ofLp u₂.1) ⨯₃ WithLp.ofLp p₂.1) i = 0
      have hdot : ∀ a b : EuclideanSpace ℝ (Fin 3), WithLp.ofLp a ⬝ᵥ WithLp.ofLp b = ⟪a, b⟫ :=
        fun a b ↦ by rw [inner_fin3, dotProduct, Fin.sum_univ_three]
      rw [cross_cross_eq_smul_sub_smul, hdot, hdot]
      rw [real_inner_comm p₂.1 u₁.1, hpu1, real_inner_comm p₂.1 u₂.1, hpu2]; simp
    have heq := eq_inner_smul_of_cross_zero hcz
    have htrip : ⟪WithLp.toLp 2 (WithLp.ofLp u₁.1 ⨯₃ WithLp.ofLp u₂.1), p₂.1⟫ = ⟪w.1, u₂.1⟫ := by
      rw [inner_fin3, inner_fin3]; simp [w, cross_apply]; ring
    rwa [htrip] at heq
  have hsq_sum : ⟪u₂.1, u₁.1⟫ ^ 2 + ⟪u₂.1, w.1⟫ ^ 2 = 1 := by
    have hnorm := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) hcross_u12
    rw [norm_sq_cross_eq', u₁.2, u₂.2, norm_smul, p₂.2, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_comm u₂.1 u₁.1, real_inner_comm u₂.1 w.1] at hnorm
    linarith
  have hu2_eq : u₂.1 = ⟪u₂.1, u₁.1⟫ • u₁.1 + ⟪u₂.1, w.1⟫ • w.1 := by
    apply eq_of_sub_eq_zero; apply norm_eq_zero.mp; apply sq_eq_zero_iff.mp
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      u₁.2, w.2, u₂.2]
    rw [real_inner_comm u₁.1 w.1, hu1w, real_inner_comm u₂.1 u₁.1, real_inner_comm u₂.1 w.1]
    linarith
  obtain ⟨φ, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq_eq_one hsq_sum
  let c₂ : unitary ℍ[ℝ] := axisAngleUnit p₂.1 p₂.2 (φ / 2)
  refine ⟨c₂ * c₁, ?_, ?_⟩
  · rw [actU_mul, hc1]
    exact Subtype.ext (by
      rw [coe_actU, coe_axisAngleUnit, Quaternion.rotateVec_axisAngleQuat_self p₂.2])
  · rw [actU_mul]; apply Subtype.ext
    change Quaternion.rotateVec (c₂ : ℍ[ℝ]) q₁'.1 = q₂.1
    have hq1'_eq : q₁'.1 = d • p₂.1 + r • u₁.1 := by
      dsimp [u₁, mkUnitOrth]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]; abel
    have hq2_eq : q₂.1 = d • p₂.1 + r • u₂.1 := by
      dsimp [u₂, mkUnitOrth]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]; abel
    have hc2_p : Quaternion.rotateVec (c₂ : ℍ[ℝ]) p₂.1 = p₂.1 := by
      dsimp [c₂]; rw [coe_axisAngleUnit, Quaternion.rotateVec_axisAngleQuat_self p₂.2]
    have hc2_u1 : Quaternion.rotateVec (c₂ : ℍ[ℝ]) u₁.1 = u₂.1 := by
      dsimp [c₂]
      rw [rotateVec_axisAngleUnit p₂.1 p₂.2 (φ / 2) u₁.1, hpu1, zero_smul, smul_zero, add_zero,
        show 2 * (φ / 2) = φ by ring, ← hcos, ← hsin, show WithLp.toLp 2
          (WithLp.ofLp p₂.1 ⨯₃ WithLp.ofLp u₁.1) = w.1 from rfl, ← hu2_eq]
    rw [hq1'_eq, Quaternion.rotateVec_add, Quaternion.rotateVec_smul, Quaternion.rotateVec_smul,
      hc2_p, hc2_u1, ← hq2_eq]

/-- Orientation-preserving rotational symmetry subgroup `Iso⁺(V)` preserving a finite subset
`V ⊆ S²`. -/
noncomputable def isoPlus (V : Finset Sphere2) : Subgroup (Equiv.Perm Sphere2) where
  carrier := {f | f ∈ permOfU.range ∧ ∀ v ∈ V, f v ∈ V}
  one_mem' := ⟨one_mem _, fun _ hv ↦ hv⟩
  mul_mem' {f g} hf hg := ⟨mul_mem hf.1 hg.1, fun v hv ↦ hf.2 _ (hg.2 v hv)⟩
  inv_mem' {f} hf := by
    classical
    refine ⟨inv_mem hf.1, fun v hv ↦ ?_⟩
    have himg : V.image f = V := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr hf.2) (by rw [Finset.card_image_of_injective V f.injective])
    rw [← himg] at hv
    rcases Finset.mem_image.mp hv with ⟨w, hwV, hfw⟩
    rwa [← hfw, show f⁻¹ (f w) = w by simp [Equiv.Perm.inv_def]]

theorem mem_isoPlus_iff {V : Finset Sphere2} {f : Equiv.Perm Sphere2} :
    f ∈ isoPlus V ↔ f ∈ permOfU.range ∧ ∀ v ∈ V, f v ∈ V := Iff.rfl

private def pairEmb (x : Sphere2) : Sphere2 ↪ Sphere2 × Sphere2 :=
  ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩

theorem card_isoPlus_le (V : Finset Sphere2) {K₀ : Subgroup (Equiv.Perm Sphere2)}
    (hKle : K₀ ≤ isoPlus V) (p₀ q₀ : Sphere2) (hp₀ : p₀ ∈ V) (hq₀ : q₀ ∈ V)
    (hgt : -1 < ⟪p₀.1, q₀.1⟫) (hlt : ⟪p₀.1, q₀.1⟫ < 1)
    (htrans : ∀ x ∈ V, ∃ k ∈ K₀, k p₀ = x) :
    Finite (isoPlus V) ∧
      Nat.card (isoPlus V) ≤
        V.card * (let _ := Classical.propDecidable;
          (V.filter (fun y ↦ ⟪p₀.1, y.1⟫ = ⟪p₀.1, q₀.1⟫)).card) := by
  classical
  set d := ⟪p₀.1, q₀.1⟫
  let S : Finset (Sphere2 × Sphere2) := (V ×ˢ V).filter (fun xy ↦ ⟪xy.1.1, xy.2.1⟫ = d)
  let emb : isoPlus V → S := fun f ↦ ⟨(f.1 p₀, f.1 q₀), by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨f.2.2 p₀ hp₀, f.2.2 q₀ hq₀⟩, ?_⟩
    rcases f.2.1 with ⟨u, hu⟩; rw [← hu]; exact inner_actU u p₀ q₀⟩
  have hemb_inj : Function.Injective emb := by
    intro f₁ f₂ h
    have hp : (f₁.1⁻¹ * f₂.1) p₀ = p₀ := by
      have hp' := congrArg (fun x : S ↦ x.1.1) h
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]; exact f₁.1.symm_apply_eq.mpr hp'.symm
    have hq : (f₁.1⁻¹ * f₂.1) q₀ = q₀ := by
      have hq' := congrArg (fun x : S ↦ x.1.2) h
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]; exact f₁.1.symm_apply_eq.mpr hq'.symm
    rcases (mul_mem (inv_mem f₁.2) f₂.2).1 with ⟨u, hu⟩
    have hu1 : permOfU u = 1 := by
      by_contra hune
      obtain ⟨w, hw⟩ := exists_axis_fixedBy_iff u hune
      have hwp : p₀ = w ∨ p₀ = negS w := (hw p₀).mp (by rw [← permOfU_apply, hu]; exact hp)
      have hwq : q₀ = w ∨ q₀ = negS w := (hw q₀).mp (by rw [← permOfU_apply, hu]; exact hq)
      have hgt' : -1 < ⟪p₀.1, q₀.1⟫ := hgt; have hlt' : ⟪p₀.1, q₀.1⟫ < 1 := hlt
      rcases hwp with rfl | rfl <;> rcases hwq with hqw | hqw
      · rw [hqw, real_inner_self_eq_norm_sq, p₀.2] at hlt'; norm_num at hlt'
      · rw [hqw] at hgt'; change -1 < ⟪p₀.1, -p₀.1⟫ at hgt'
        rw [inner_neg_right, real_inner_self_eq_norm_sq, p₀.2] at hgt'; norm_num at hgt'
      · rw [hqw] at hgt'; change -1 < ⟪-w.1, w.1⟫ at hgt'
        rw [inner_neg_left, real_inner_self_eq_norm_sq, w.2] at hgt'; norm_num at hgt'
      · rw [hqw, real_inner_self_eq_norm_sq, (negS w).2] at hlt'; norm_num at hlt'
    exact Subtype.ext (eq_of_inv_mul_eq_one (hu.symm.trans hu1))
  have hfin : Finite (isoPlus V) := Finite.of_injective emb hemb_inj
  refine ⟨hfin, ?_⟩
  let _ : Fintype (isoPlus V) := Fintype.ofFinite (isoPlus V)
  rw [Nat.card_eq_fintype_card]
  have hle_S : Fintype.card (isoPlus V) ≤ S.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective emb hemb_inj
  have hS_eq : S.card = V.card * (V.filter (fun y ↦ ⟪p₀.1, y.1⟫ = d)).card := by
    let N (x : Sphere2) : Finset Sphere2 := V.filter (fun y ↦ ⟪x.1, y.1⟫ = d)
    have hS_bi : S = V.biUnion (fun x ↦ (N x).map (pairEmb x)) := by
      ext ⟨x, y⟩
      simp only [S, N, pairEmb, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map, Prod.ext_iff]
      exact ⟨fun ⟨⟨hx, hy⟩, hin⟩ ↦ ⟨x, hx, y, ⟨hy, hin⟩, rfl, rfl⟩,
        fun ⟨x', hx', y', ⟨hy', hin⟩, h1, h2⟩ ↦ ⟨⟨h1 ▸ hx', h2 ▸ hy'⟩, h1 ▸ h2 ▸ hin⟩⟩
    have hdisj : Set.PairwiseDisjoint (V : Set Sphere2) (fun x ↦ (N x).map (pairEmb x)) := by
      intro x₁ _ x₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ ha hb
      simp only [pairEmb, Finset.mem_map, Prod.ext_iff] at ha hb
      rcases ha with ⟨_, _, rfl, _⟩; rcases hb with ⟨_, _, hx12, _⟩; exact hne hx12.symm
    have hN_card : ∀ x ∈ V, (N x).card = (N p₀).card := fun x hx ↦ by
      obtain ⟨k, hkK, hkx⟩ := htrans x hx
      have hk_iso := hKle hkK
      rcases hk_iso.1 with ⟨u, hu⟩
      refine Finset.card_bij (fun y _ ↦ k⁻¹ y) (fun y hy ↦ ?_)
        (fun _ _ _ _ h ↦ k⁻¹.injective h) (fun y hy ↦ ?_)
      · rw [Finset.mem_filter] at hy ⊢
        refine ⟨(inv_mem hk_iso).2 y hy.1, ?_⟩
        calc ⟪p₀.1, (k⁻¹ y).1⟫ = ⟪(actU u p₀).1, (actU u (k⁻¹ y)).1⟫ := (inner_actU u _ _).symm
          _ = ⟪(k p₀).1, (k (k⁻¹ y)).1⟫ := by simp [← permOfU_apply, hu]
          _ = ⟪x.1, y.1⟫ := by rw [hkx, show k (k⁻¹ y) = y by simp [Equiv.Perm.inv_def]]
          _ = d := hy.2
      · rw [Finset.mem_filter] at hy
        refine ⟨k y, Finset.mem_filter.mpr ⟨hk_iso.2 y hy.1, ?_⟩,
          by simp [Equiv.Perm.inv_def]⟩
        calc ⟪x.1, (k y).1⟫ = ⟪(k p₀).1, (k y).1⟫ := by rw [hkx]
          _ = ⟪(actU u p₀).1, (actU u y).1⟫ := by simp [← permOfU_apply, hu]
          _ = d := (inner_actU u p₀ y).trans hy.2
    rw [hS_bi, Finset.card_biUnion hdisj]
    calc ∑ x ∈ V, ((N x).map (pairEmb x)).card
        = ∑ x ∈ V, (N x).card := Finset.sum_congr rfl fun x _ ↦ Finset.card_map _
      _ = ∑ _x ∈ V, (N p₀).card := Finset.sum_congr rfl hN_card
      _ = V.card * (N p₀).card := Finset.sum_const _
  exact hle_S.trans hS_eq.le

/-- Construct a unit vector in `Sphere2` from coordinates satisfying `x² + y² + z² = 1`. -/
noncomputable def unitVec (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : Sphere2 :=
  ⟨WithLp.toLp 2 ![x, y, z], by
    have hsq : ‖WithLp.toLp 2 ![x, y, z]‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_fin3]; simpa [sq] using h
    nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))]⟩

@[simp]
theorem coe_unitVec (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (unitVec x y z h).1 = WithLp.toLp 2 ![x, y, z] := by rfl

theorem inner_unitVec (x₁ y₁ z₁ : ℝ) (h₁ : x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 = 1)
    (x₂ y₂ z₂ : ℝ) (h₂ : x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 = 1) :
    ⟪(unitVec x₁ y₁ z₁ h₁).1, (unitVec x₂ y₂ z₂ h₂).1⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_fin3, coe_unitVec, coe_unitVec]; simp

/-- Standard basis vector `(1, 0, 0)` on `Sphere2`. -/
noncomputable def stdE0 : Sphere2 := unitVec 1 0 0 (by norm_num)
/-- Standard basis vector `(0, 1, 0)` on `Sphere2`. -/
noncomputable def stdE1 : Sphere2 := unitVec 0 1 0 (by norm_num)
/-- Standard basis vector `(0, 0, 1)` on `Sphere2`. -/
noncomputable def stdE2 : Sphere2 := unitVec 0 0 1 (by norm_num)

theorem coe_stdE0 : stdE0.1 = WithLp.toLp 2 ![1, 0, 0] := by rfl
theorem coe_stdE1 : stdE1.1 = WithLp.toLp 2 ![0, 1, 0] := by rfl
theorem coe_stdE2 : stdE2.1 = WithLp.toLp 2 ![0, 0, 1] := by rfl

end SphereAction

/-! ### 3. Pole double counting and orbit-stabilizer signature `(n₁, n₂, n₃)` -/

section PoleCounting

theorem K_ne_bot_of_not_isMulCommutative (G : Subgroup (unitary ℍ[ℝ]))
    (hnoncomm : ¬ IsMulCommutative G) : G.map permOfU ≠ ⊥ := fun hbot ↦ hnoncomm ⟨⟨fun a b ↦ by
  apply Subtype.ext
  have ha := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem permOfU a.2)
  have hb := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem permOfU b.2)
  rcases (permOfU_eq_one_iff a.1).mp ha with ha1 | ha1 <;>
    rcases (permOfU_eq_one_iff b.1).mp hb with hb1 | hb1 <;> simp [ha1, hb1]⟩⟩

theorem stabilizer_ne_top_of_not_isMulCommutative (G : Subgroup (unitary ℍ[ℝ]))
    (hnoncomm : ¬ IsMulCommutative G) (p : Sphere2) :
    MulAction.stabilizer (G.map permOfU) p ≠ ⊤ := fun htop ↦ by
  have hfix : ∀ a : G, actU a.1 p = p := fun a ↦ by
    have hmem : (⟨permOfU a.1, Subgroup.mem_map_of_mem permOfU a.2⟩ : G.map permOfU) ∈
        MulAction.stabilizer (G.map permOfU) p := by rw [htop]; trivial
    exact MulAction.mem_stabilizer_iff.mp hmem
  exact hnoncomm ⟨⟨fun a b ↦ Subtype.ext (comm_of_actU_eq (hfix a) (hfix b))⟩⟩

theorem sum_orbit_eq_zero_of_invariant (G : Subgroup (unitary ℍ[ℝ]))
    (hnoncomm : ¬ IsMulCommutative G) (S : Finset Sphere2)
    (hinv : ∀ k ∈ G.map permOfU, ∀ x ∈ S, k x ∈ S) : ∑ x ∈ S, x.1 = 0 := by
  set s := ∑ x ∈ S, x.1
  by_contra hs0
  have hns : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
  let p : Sphere2 := ⟨‖s‖⁻¹ • s, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg s)),
      inv_mul_cancel₀ hns]⟩
  have hstab : MulAction.stabilizer (G.map permOfU) p = ⊤ := by
    rw [eq_top_iff]; rintro ⟨k, g, hg, rfl⟩ _; change actU g p = p; apply Subtype.ext
    have hrot_s : Quaternion.rotateVec (g : ℍ[ℝ]) s = s := by
      have hlin : ∀ T : Finset Sphere2, Quaternion.rotateVec (g : ℍ[ℝ]) (∑ x ∈ T, x.1) =
          ∑ x ∈ T, Quaternion.rotateVec (g : ℍ[ℝ]) x.1 := fun T ↦ by
        classical
        induction T using Finset.induction_on with
        | empty => simp [Quaternion.rotateVec_def]
        | @insert a T ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Quaternion.rotateVec_add, ih]
      calc Quaternion.rotateVec (g : ℍ[ℝ]) s = ∑ x ∈ S, (actU g x).1 := hlin S
        _ = ∑ x ∈ S, x.1 := Finset.sum_bij (fun x _ ↦ actU g x)
            (fun x hx ↦ hinv (permOfU g) (Subgroup.mem_map_of_mem permOfU hg) x hx)
            (fun _ _ _ _ h ↦ (permOfU g).injective h) (fun y hy ↦
              ⟨actU g⁻¹ y, hinv _ (Subgroup.mem_map_of_mem permOfU (G.inv_mem hg)) y hy,
                by rw [← actU_mul, mul_inv_cancel, actU_one]⟩) (fun _ _ ↦ rfl)
    dsimp [actU, p]; rw [Quaternion.rotateVec_smul, hrot_s]
  exact stabilizer_ne_top_of_not_isMulCommutative G hnoncomm p hstab

/-- Two subgroups of `unitary ℍ[ℝ]` containing `-1` with equal `SO(3)` images coincide. -/
theorem eq_of_map_permOfU_eq {G₁ G₂ : Subgroup (unitary ℍ[ℝ])}
    (h1 : (-1 : unitary ℍ[ℝ]) ∈ G₁) (h2 : (-1 : unitary ℍ[ℝ]) ∈ G₂)
    (hmap : G₁.map permOfU = G₂.map permOfU) : G₁ = G₂ := by
  have hsub : ∀ {A B : Subgroup (unitary ℍ[ℝ])}, (-1 : unitary ℍ[ℝ]) ∈ B →
      A.map permOfU ≤ B.map permOfU → A ≤ B := by
    intro A B hB hle g hg
    rcases hle (Subgroup.mem_map_of_mem permOfU hg) with ⟨b, hbB, hbg⟩
    have hp : permOfU (g * b⁻¹) = 1 := by rw [map_mul, map_inv, hbg, mul_inv_cancel]
    rcases (permOfU_eq_one_iff (g * b⁻¹)).mp hp with h | h
    · exact (mul_inv_eq_one.mp h) ▸ hbB
    · have hgb : g = (-1 : unitary ℍ[ℝ]) * b := by
        calc g = (g * b⁻¹) * b := by group
          _ = (-1 : unitary ℍ[ℝ]) * b := by rw [h]
      exact hgb ▸ B.mul_mem hB hbB
  exact le_antisymm (hsub h2 hmap.le) (hsub h1 hmap.symm.le)

/-- Index-2 lift cardinality: when `-1 ∈ G`, `|G| = 2 * |G.map permOfU|`. -/
theorem natCard_eq_two_mul_map_permOfU (G : Subgroup (unitary ℍ[ℝ]))
    (hneg : (-1 : unitary ℍ[ℝ]) ∈ G) : Nat.card G = 2 * Nat.card (G.map permOfU) := by
  classical
  let φ : G →* Equiv.Perm Sphere2 := permOfU.comp G.subtype
  have hrange : φ.range = G.map permOfU := by
    ext k; simp [φ, Subgroup.mem_map]
  let eker : Bool ≃ φ.ker :=
    { toFun := fun b ↦ if b then 1 else ⟨⟨-1, hneg⟩, by
        rw [MonoidHom.mem_ker]; exact (permOfU_eq_one_iff (-1)).mpr (Or.inr rfl)⟩
      invFun := fun g ↦ if g.1.1 = 1 then true else false
      left_inv := fun b ↦ by
        cases b <;> simp only [↓reduceIte, OneMemClass.coe_one]
        have hne : (-1 : unitary ℍ[ℝ]) ≠ 1 := fun h ↦ by
          have := congrArg (fun x : unitary ℍ[ℝ] ↦ (x : ℍ[ℝ]).re) h
          simp [Unitary.coe_neg] at this; norm_num at this
        simp [hne]
      right_inv := fun g ↦ by
        have hg := (permOfU_eq_one_iff g.1.1).mp (MonoidHom.mem_ker.mp g.2)
        rcases hg with hg1 | hg1
        · simp only [hg1, ↓reduceIte]; exact Subtype.ext (Subtype.ext hg1.symm)
        · have hne : g.1.1 ≠ 1 := fun h ↦ by
            have := congrArg (fun x : unitary ℍ[ℝ] ↦ (x : ℍ[ℝ]).re) (h.symm.trans hg1)
            simp [Unitary.coe_neg] at this; norm_num at this
          simp only [hne, ↓reduceIte]; exact Subtype.ext (Subtype.ext hg1.symm) }
  have hker_card : Nat.card φ.ker = 2 := by
    rw [← Nat.card_congr eker, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hq : Nat.card (G ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have htot := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [hq, hrange, hker_card, mul_comm] at htot
  exact htot

private lemma poleSet_finite (G : Subgroup (unitary ℍ[ℝ])) [Finite G] :
    {p : Sphere2 | ∃ k ∈ G.map permOfU, k ≠ 1 ∧ k p = p}.Finite := by
  let K := G.map permOfU
  have _ : Finite K :=
    Finite.of_surjective (permOfU.subgroupMap G) (permOfU.subgroupMap_surjective G)
  have hsub : {p : Sphere2 | ∃ k ∈ K, k ≠ 1 ∧ k p = p} ⊆
      ⋃ k : {k : K // k ≠ 1}, {p : Sphere2 | k.1.1 p = p} := by
    rintro p ⟨k, hkK, hkne, hkp⟩
    exact Set.mem_iUnion.mpr ⟨⟨⟨k, hkK⟩, fun h1 ↦ hkne (congrArg Subtype.val h1)⟩, hkp⟩
  refine (Set.finite_iUnion fun k : {k : K // k ≠ 1} ↦ ?_).subset hsub
  rcases k.1.2 with ⟨g, -, hgk⟩
  obtain ⟨u, hu⟩ := exists_axis_fixedBy_iff g (fun h1 ↦ k.2 (Subtype.ext (hgk.symm.trans h1)))
  rw [show {p : Sphere2 | k.1.1 p = p} = ({u, negS u} : Set Sphere2) from by
    ext p; simpa [← hgk, permOfU_apply] using hu p]
  exact Set.toFinite _

private lemma fin3_perm_identities (n : Fin 3 → ℕ) {i j l : Fin 3}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    n 0 * n 1 * n 2 = n i * n j * n l ∧
      n 1 * n 2 + n 0 * n 2 + n 0 * n 1 = n j * n l + n i * n l + n i * n j := by
  have heq : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  rcases heq i with rfl | rfl | rfl <;> rcases heq j with rfl | rfl | rfl <;>
    rcases heq l with rfl | rfl | rfl <;>
    first | exact absurd rfl hij | exact absurd rfl hil | exact absurd rfl hjl |
      exact ⟨by ring, by ring⟩

private lemma pole_arith {K : ℕ} {n o : Fin 3 → ℕ} (ho_sum : o 0 + o 1 + o 2 = K + 2)
    (hon : ∀ i, o i * n i = K) (hn_ge2 : ∀ i, 2 ≤ n i) (ho_ge2 : ∀ i, 2 ≤ o i) :
    (∃ i : Fin 3, K = 2 * n i ∧ o i = 2) ∨
      (K = 12 ∧ ∃ i : Fin 3, o i = 4 ∧ n i = 3) ∨
      (K = 24 ∧ ∃ i : Fin 3, o i = 6 ∧ n i = 4) ∨
      (K = 60 ∧ ∃ i : Fin 3, o i = 12 ∧ n i = 5) := by
  have hpoly : K * (n 1 * n 2 + n 0 * n 2 + n 0 * n 1) = (K + 2) * (n 0 * n 1 * n 2) := by
    calc K * (n 1 * n 2 + n 0 * n 2 + n 0 * n 1)
        = (o 0 * n 0) * (n 1 * n 2) + (o 1 * n 1) * (n 0 * n 2) +
            (o 2 * n 2) * (n 0 * n 1) := by rw [mul_add, mul_add, hon 0, hon 1, hon 2]
      _ = (o 0 + o 1 + o 2) * (n 0 * n 1 * n 2) := by ring
      _ = (K + 2) * (n 0 * n 1 * n 2) := by rw [ho_sum]
  have hKpos : 0 < K := by nlinarith [hon 0, hn_ge2 0, ho_ge2 0]
  have hprod_pos : 0 < n 0 * n 1 * n 2 :=
    mul_pos (mul_pos (by have := hn_ge2 0; omega) (by have := hn_ge2 1; omega))
      (by have := hn_ge2 2; omega)
  have hlt_prod : n 0 * n 1 * n 2 < n 1 * n 2 + n 0 * n 2 + n 0 * n 1 := by
    zify at hpoly hKpos hprod_pos ⊢; nlinarith
  have h_two : n 0 = 2 ∨ n 1 = 2 ∨ n 2 = 2 := by
    by_contra! hne2
    have h0 : 3 ≤ n 0 := Nat.lt_of_le_of_ne (hn_ge2 0) hne2.1.symm
    have h1 : 3 ≤ n 1 := Nat.lt_of_le_of_ne (hn_ge2 1) hne2.2.1.symm
    have h2 : 3 ≤ n 2 := Nat.lt_of_le_of_ne (hn_ge2 2) hne2.2.2.symm
    have hA : 3 * (n 1 * n 2) ≤ n 0 * n 1 * n 2 := by nlinarith
    have hB : 3 * (n 0 * n 2) ≤ n 0 * n 1 * n 2 := by nlinarith
    have hC : 3 * (n 0 * n 1) ≤ n 0 * n 1 * n 2 := by nlinarith
    omega
  have hperm : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → n i = 2 →
      (∃ idx : Fin 3, K = 2 * n idx ∧ o idx = 2) ∨
        (K = 12 ∧ ∃ idx : Fin 3, o idx = 4 ∧ n idx = 3) ∨
        (K = 24 ∧ ∃ idx : Fin 3, o idx = 6 ∧ n idx = 4) ∨
        (K = 60 ∧ ∃ idx : Fin 3, o idx = 12 ∧ n idx = 5) := by
    intro i j l hij hil hjl hni
    obtain ⟨hprod1, hprod2⟩ := fin3_perm_identities n hij hil hjl
    have hlt_jl : n j * n l < 2 * n j + 2 * n l := by
      rw [hprod1, hprod2, hni] at hlt_prod; linarith
    have hpoly' : K * (2 * n j + 2 * n l - n j * n l) = 4 * (n j * n l) := by
      have h1 : K * (n j * n l + 2 * n l + 2 * n j) = (K + 2) * (2 * n j * n l) := by
        calc K * (n j * n l + 2 * n l + 2 * n j)
            = K * (n j * n l + n i * n l + n i * n j) := by rw [hni]
          _ = K * (n 1 * n 2 + n 0 * n 2 + n 0 * n 1) := by rw [← hprod2]
          _ = (K + 2) * (n 0 * n 1 * n 2) := hpoly
          _ = (K + 2) * (n i * n j * n l) := by rw [hprod1]
          _ = (K + 2) * (2 * n j * n l) := by rw [hni]
      zify [hlt_jl.le]; nlinarith
    by_cases hj2 : n j = 2
    · left; refine ⟨l, ?_, ?_⟩
      · rw [hj2, show 2 * 2 + 2 * n l - 2 * n l = 4 by omega] at hpoly'; omega
      · have hK2 : K = 2 * n l := by
          rw [hj2, show 2 * 2 + 2 * n l - 2 * n l = 4 by omega] at hpoly'; omega
        have := hon l; have := hn_ge2 l; nlinarith
    · by_cases hl2 : n l = 2
      · left; refine ⟨j, ?_, ?_⟩
        · rw [hl2, show 2 * n j + 2 * 2 - n j * 2 = 4 by omega] at hpoly'; omega
        · have hK2 : K = 2 * n j := by
            rw [hl2, show 2 * n j + 2 * 2 - n j * 2 = 4 by omega] at hpoly'; omega
          have := hon j; have := hn_ge2 j; nlinarith
      · have hj3 : 3 ≤ n j := Nat.lt_of_le_of_ne (hn_ge2 j) (Ne.symm hj2)
        have hl3 : 3 ≤ n l := Nat.lt_of_le_of_ne (hn_ge2 l) (Ne.symm hl2)
        have hj5 : n j ≤ 5 := by by_contra! hj6; exact absurd hlt_jl (by nlinarith)
        have hl5 : n l ≤ 5 := by by_contra! hl6; exact absurd hlt_jl (by nlinarith)
        rcases (by omega : n j = 3 ∨ n j = 4 ∨ n j = 5) with hj | hj | hj <;>
          rcases (by omega : n l = 3 ∨ n l = 4 ∨ n l = 5) with hl | hl | hl
        · right; left
          have hK12 : K = 12 := by rw [hj, hl] at hpoly'; omega
          have hoj : o j = 4 := by have := hon j; rw [hj, hK12] at this; omega
          exact ⟨hK12, ⟨j, hoj, hj⟩⟩
        · right; right; left
          have hK24 : K = 24 := by rw [hj, hl] at hpoly'; omega
          have hol : o l = 6 := by have := hon l; rw [hl, hK24] at this; omega
          exact ⟨hK24, ⟨l, hol, hl⟩⟩
        · right; right; right
          have hK60 : K = 60 := by rw [hj, hl] at hpoly'; omega
          have hol : o l = 12 := by have := hon l; rw [hl, hK60] at this; omega
          exact ⟨hK60, ⟨l, hol, hl⟩⟩
        · right; right; left
          have hK24 : K = 24 := by rw [hj, hl] at hpoly'; omega
          have hoj : o j = 6 := by have := hon j; rw [hj, hK24] at this; omega
          exact ⟨hK24, ⟨j, hoj, hj⟩⟩
        · exfalso; rw [hj, hl] at hlt_jl; omega
        · exfalso; rw [hj, hl] at hlt_jl; omega
        · right; right; right
          have hK60 : K = 60 := by rw [hj, hl] at hpoly'; omega
          have hoj : o j = 12 := by have := hon j; rw [hj, hK60] at this; omega
          exact ⟨hK60, ⟨j, hoj, hj⟩⟩
        · exfalso; rw [hj, hl] at hlt_jl; omega
        · exfalso; rw [hj, hl] at hlt_jl; omega
  rcases h_two with h0 | h1 | h2
  · exact hperm 0 1 2 (by decide) (by decide) (by decide) h0
  · exact hperm 1 0 2 (by decide) (by decide) (by decide) h1
  · exact hperm 2 0 1 (by decide) (by decide) (by decide) h2

/-- Orbit–stabilizer pole classification for any finite nonabelian subgroup `G ≤ unitary ℍ[ℝ]`. -/
theorem classify_pole_signature (G : Subgroup (unitary ℍ[ℝ])) [Finite G]
    (hnoncomm : ¬ IsMulCommutative G) :
    let K := G.map permOfU
    (∃ (m : ℕ) (p : Sphere2), 2 ≤ m ∧ Nat.card K = 2 * m ∧
        Finite (MulAction.orbit K p) ∧ Nat.card (MulAction.orbit K p) = 2 ∧
        Nat.card (MulAction.stabilizer K p) = m) ∨
    (∃ p : Sphere2, Nat.card K = 12 ∧ Finite (MulAction.orbit K p) ∧
        Nat.card (MulAction.orbit K p) = 4 ∧ Nat.card (MulAction.stabilizer K p) = 3) ∨
    (∃ p : Sphere2, Nat.card K = 24 ∧ Finite (MulAction.orbit K p) ∧
        Nat.card (MulAction.orbit K p) = 6 ∧ Nat.card (MulAction.stabilizer K p) = 4) ∨
    (∃ p : Sphere2, Nat.card K = 60 ∧ Finite (MulAction.orbit K p) ∧
        Nat.card (MulAction.orbit K p) = 12 ∧ Nat.card (MulAction.stabilizer K p) = 5) := by
  classical
  set K := G.map permOfU
  have _ : Finite K :=
    Finite.of_surjective (permOfU.subgroupMap G) (permOfU.subgroupMap_surjective G)
  let _ : Fintype K := Fintype.ofFinite K
  let P_fin : Finset Sphere2 := (poleSet_finite G).toFinset
  have hP_mem : ∀ p : Sphere2, p ∈ P_fin ↔ ∃ k ∈ K, k ≠ 1 ∧ k p = p := fun p ↦
    Set.Finite.mem_toFinset _
  let _ : MulAction K P_fin :=
    { smul := fun k p ↦ ⟨k.1 p.1, (hP_mem _).mpr <| by
        rcases (hP_mem p.1).mp p.2 with ⟨k₀, hk₀, hk₀_ne, hk₀_p⟩
        refine ⟨k.1 * k₀ * k.1⁻¹, mul_mem (mul_mem k.2 hk₀) (inv_mem k.2), ?_, ?_⟩
        · intro h1; apply hk₀_ne
          calc k₀ = k.1⁻¹ * (k.1 * k₀ * k.1⁻¹) * k.1 := by group
            _ = 1 := by rw [h1]; group
        · simp [hk₀_p]⟩
      one_smul := fun p ↦ Subtype.ext (Equiv.Perm.one_apply p.1)
      mul_smul := fun k₁ k₂ p ↦ Subtype.ext (Equiv.Perm.mul_apply k₁.1 k₂.1 p.1) }
  have hfix1 : Fintype.card (MulAction.fixedBy P_fin (1 : K)) = P_fin.card := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun p ↦ by simp)), Fintype.card_coe]
  have hfix_ne : ∀ k : K, k ≠ 1 → Fintype.card (MulAction.fixedBy P_fin k) = 2 := by
    intro k hk; rcases k.2 with ⟨g, hg, hgk⟩
    obtain ⟨u, hu⟩ := exists_axis_fixedBy_iff g (fun h1 ↦ hk (Subtype.ext (hgk.symm.trans h1)))
    have hu_mem : u ∈ P_fin := (hP_mem u).mpr
      ⟨k.1, k.2, fun h1 ↦ hk (Subtype.ext h1),
        by rw [← hgk, permOfU_apply, (hu u).mpr (Or.inl rfl)]⟩
    have hnu_mem : negS u ∈ P_fin := (hP_mem (negS u)).mpr
      ⟨k.1, k.2, fun h1 ↦ hk (Subtype.ext h1),
        by rw [← hgk, permOfU_apply, (hu (negS u)).mpr (Or.inr rfl)]⟩
    let e : Bool ≃ MulAction.fixedBy P_fin k :=
      { toFun := fun b ↦ if b then ⟨⟨u, hu_mem⟩, Subtype.ext (by
            change k.1 u = u; rw [← hgk, permOfU_apply, (hu u).mpr (Or.inl rfl)])⟩
          else ⟨⟨negS u, hnu_mem⟩, Subtype.ext (by
            change k.1 (negS u) = negS u
            rw [← hgk, permOfU_apply, (hu (negS u)).mpr (Or.inr rfl)])⟩
        invFun := fun p ↦ if p.1.1 = u then true else false
        left_inv := fun b ↦ by cases b <;> simp [negS_ne_self u]
        right_inv := fun p ↦ by
          have hp : actU g p.1.1 = p.1.1 := by
            have h1 := congrArg (fun x : P_fin ↦ x.1) p.2
            change k.1 p.1.1 = p.1.1 at h1; rwa [← hgk, permOfU_apply] at h1
          rcases (hu p.1.1).mp hp with hpu | hpu
          · simp only [hpu, ↓reduceIte]; exact Subtype.ext (Subtype.ext hpu.symm)
          · have hne : p.1.1 ≠ u := hpu ▸ negS_ne_self u
            simp only [hne, ↓reduceIte]; exact Subtype.ext (Subtype.ext hpu.symm) }
    rw [← Fintype.card_congr e, Fintype.card_bool]
  let Ω := MulAction.orbitRel.Quotient K P_fin
  have hburn : P_fin.card + 2 * (Fintype.card K - 1) = Fintype.card Ω * Fintype.card K := by
    have hsum := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := K) (X := P_fin)
    have hsplit : ∑ k : K, Fintype.card (MulAction.fixedBy P_fin k) =
        Fintype.card (MulAction.fixedBy P_fin (1 : K)) +
          ∑ k ∈ (Finset.univ : Finset K).erase (1 : K),
            Fintype.card (MulAction.fixedBy P_fin k) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : K))).symm
    have herase : ∑ k ∈ (Finset.univ : Finset K).erase (1 : K),
        Fintype.card (MulAction.fixedBy P_fin k) = 2 * (Fintype.card K - 1) := by
      rw [Finset.sum_congr rfl (fun k hk ↦ hfix_ne k (Finset.ne_of_mem_erase hk)),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (1 : K)), Finset.card_univ,
        smul_eq_mul, mul_comm]
    rwa [hsplit, hfix1, herase] at hsum
  have hk_ex : ∃ k : K, k ≠ 1 := by
    by_contra! hall; apply K_ne_bot_of_not_isMulCommutative G hnoncomm
    rw [eq_bot_iff]; intro x hx; simpa using congrArg Subtype.val (hall ⟨x, hx⟩)
  obtain ⟨k₀, hk₀⟩ := hk_ex
  have hK_ge2 : 2 ≤ Fintype.card K := by
    simpa [Finset.card_pair hk₀.symm] using Finset.card_le_univ ({(1 : K), k₀} : Finset K)
  have hP_ge2 : 2 ≤ P_fin.card := by
    have h2 : Fintype.card (MulAction.fixedBy P_fin k₀) ≤ P_fin.card := by
      simpa [Fintype.card_coe] using Fintype.card_le_of_injective
        (fun x : MulAction.fixedBy P_fin k₀ ↦ x.1) (fun _ _ h ↦ Subtype.ext h)
    rwa [hfix_ne k₀ hk₀] at h2
  have horb_sum : P_fin.card = ∑ o : Ω, Fintype.card (MulAction.orbit K o.out) := by
    let e : P_fin ≃ Σ o : Ω, MulAction.orbit K o.out :=
      (Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel K P_fin))).symm.trans
        (Equiv.sigmaCongrRight fun o ↦
          { toFun := fun ⟨p, hp⟩ ↦ ⟨p, MulAction.orbitRel_apply.mp
              (Quotient.exact (hp.trans (Quotient.out_eq o).symm))⟩
            invFun := fun ⟨p, hp⟩ ↦ ⟨p, (Quotient.sound (MulAction.orbitRel_apply.mpr hp)).trans
              (Quotient.out_eq o)⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })
    rw [← Fintype.card_coe P_fin, Fintype.card_congr e, Fintype.card_sigma]
  have hstab_ge2 : ∀ p : P_fin, 2 ≤ Fintype.card (MulAction.stabilizer K p) := fun p ↦ by
    rcases (hP_mem p.1).mp p.2 with ⟨k, hkK, hk1, hkp⟩
    let f : Bool → MulAction.stabilizer K p := fun b ↦
      if b then 1 else ⟨⟨k, hkK⟩, Subtype.ext hkp⟩
    have hinj : Function.Injective f := fun a b hab ↦ by
      cases a <;> cases b <;> simp only [f, ↓reduceIte] at hab
      · rfl
      · exact False.elim (hk1
          (congrArg (fun x : MulAction.stabilizer K p ↦ (x.1 : Equiv.Perm Sphere2)) hab))
      · exact False.elim (hk1
          (congrArg (fun x : MulAction.stabilizer K p ↦ (x.1 : Equiv.Perm Sphere2)) hab.symm))
      · rfl
    simpa using Fintype.card_le_of_injective f hinj
  have horb_stab_eq : ∀ p : P_fin,
      Fintype.card (MulAction.orbit K p) * Fintype.card (MulAction.stabilizer K p) =
        Fintype.card K := fun p ↦
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := K) (b := p)
  have horb_ge2 : ∀ p : P_fin, 2 ≤ Fintype.card (MulAction.orbit K p) := fun p ↦ by
    have hne_top : MulAction.stabilizer K p ≠ ⊤ := fun htop ↦
      stabilizer_ne_top_of_not_isMulCommutative G hnoncomm p.1 <|
        eq_top_iff.mpr fun k _ ↦ by
          have hk : k ∈ MulAction.stabilizer K p := htop ▸ Subgroup.mem_top k
          exact congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hk)
    have hlt : Fintype.card (MulAction.stabilizer K p) < Fintype.card K := by
      by_contra! hle
      have hdvd : Fintype.card (MulAction.stabilizer K p) ∣ Fintype.card K := by
        simpa [Nat.card_eq_fintype_card] using
          Subgroup.card_subgroup_dvd_card (MulAction.stabilizer K p)
      exact hne_top (Subgroup.eq_top_of_card_eq _ (by
        simpa [Nat.card_eq_fintype_card] using
          le_antisymm (Nat.le_of_dvd Fintype.card_pos hdvd) hle))
    have hmul := horb_stab_eq p; nlinarith [Fintype.card_pos (α := MulAction.stabilizer K p)]
  have hburn' : P_fin.card + 2 * Fintype.card K = Fintype.card Ω * Fintype.card K + 2 := by omega
  have hΩ_eq3 : Fintype.card Ω = 3 := by
    by_contra hne3
    rcases (by omega : Fintype.card Ω < 3 ∨ 4 ≤ Fintype.card Ω) with hlt3 | hge4
    · interval_cases hΩ : Fintype.card Ω <;> try omega
      have hP_ge4 : 2 * 2 ≤ P_fin.card := by
        rw [horb_sum]
        calc 2 * 2 = 2 * Fintype.card Ω := by rw [hΩ]
          _ = ∑ _o : Ω, 2 := by simp [mul_comm]
          _ ≤ ∑ o : Ω, Fintype.card (MulAction.orbit K o.out) :=
              Finset.sum_le_sum fun o _ ↦ horb_ge2 o.out
      omega
    · have h2P : 2 * P_fin.card ≤ Fintype.card Ω * Fintype.card K := by
        rw [horb_sum, Finset.mul_sum]
        calc ∑ o : Ω, 2 * Fintype.card (MulAction.orbit K o.out)
            = ∑ o : Ω, Fintype.card (MulAction.orbit K o.out) * 2 :=
                Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ ≤ ∑ o : Ω, Fintype.card (MulAction.orbit K o.out) *
                Fintype.card (MulAction.stabilizer K o.out) :=
                Finset.sum_le_sum fun o _ ↦ Nat.mul_le_mul_left _ (hstab_ge2 o.out)
          _ = ∑ _o : Ω, Fintype.card K := Finset.sum_congr rfl fun o _ ↦ horb_stab_eq o.out
          _ = Fintype.card Ω * Fintype.card K := by simp [Finset.sum_const]
      nlinarith
  let eΩ : Fin 3 ≃ Ω := (Fintype.equivFinOfCardEq hΩ_eq3).symm
  let p_of : Fin 3 → P_fin := fun i ↦ (eΩ i).out
  let n : Fin 3 → ℕ := fun i ↦ Fintype.card (MulAction.stabilizer K (p_of i))
  let o : Fin 3 → ℕ := fun i ↦ Fintype.card (MulAction.orbit K (p_of i))
  have horb_fin : ∀ i : Fin 3, Finite (MulAction.orbit K (p_of i).1) := fun i ↦
    Set.finite_range (fun k : K ↦ k.1 (p_of i).1)
  have horb_card : ∀ i : Fin 3, Nat.card (MulAction.orbit K (p_of i).1) = o i := fun i ↦ by
    let f : MulAction.orbit K (p_of i) → MulAction.orbit K (p_of i).1 :=
      fun x ↦ ⟨x.1.1, let ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp x.2;
        MulAction.mem_orbit_iff.mpr ⟨k, congrArg Subtype.val hk⟩⟩
    have hbij : Function.Bijective f :=
      ⟨fun _ _ hab ↦ Subtype.ext (Subtype.ext
        (congrArg (fun x : MulAction.orbit K (p_of i).1 ↦ x.1) hab)),
       fun y ↦ by
         rcases MulAction.mem_orbit_iff.mp y.2 with ⟨k, hk⟩
         exact ⟨⟨k • p_of i, ⟨k, rfl⟩⟩, Subtype.ext hk⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card]
  have hstab_card : ∀ i : Fin 3, Nat.card (MulAction.stabilizer K (p_of i).1) = n i := fun i ↦ by
    let e : MulAction.stabilizer K (p_of i) ≃ MulAction.stabilizer K (p_of i).1 :=
      { toFun := fun ⟨k, hk⟩ ↦ ⟨k, congrArg Subtype.val hk⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  have ho_sum : o 0 + o 1 + o 2 = Fintype.card K + 2 := by
    have hP_eq : P_fin.card = Fintype.card K + 2 := by rw [hΩ_eq3] at hburn; omega
    rw [← hP_eq, horb_sum, ← Equiv.sum_comp eΩ, Fin.sum_univ_three]
  rcases pole_arith ho_sum (fun i ↦ horb_stab_eq (p_of i)) (fun i ↦ hstab_ge2 (p_of i))
      (fun i ↦ horb_ge2 (p_of i)) with ⟨i, hK, hoi⟩ | ⟨hK, i, hoi, hni⟩ |
      ⟨hK, i, hoi, hni⟩ | ⟨hK, i, hoi, hni⟩
  · left; exact ⟨n i, (p_of i).1, hstab_ge2 (p_of i), by rwa [Nat.card_eq_fintype_card],
      horb_fin i, by rw [horb_card, hoi], hstab_card i⟩
  · right; left; exact ⟨(p_of i).1, by rwa [Nat.card_eq_fintype_card], horb_fin i,
      by rw [horb_card, hoi], (hstab_card i).trans hni⟩
  · right; right; left; exact ⟨(p_of i).1, by rwa [Nat.card_eq_fintype_card], horb_fin i,
      by rw [horb_card, hoi], (hstab_card i).trans hni⟩
  · right; right; right; exact ⟨(p_of i).1, by rwa [Nat.card_eq_fintype_card], horb_fin i,
      by rw [horb_card, hoi], (hstab_card i).trans hni⟩

end PoleCounting

end Papers.arxiv_2204_12014
