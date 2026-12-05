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

public import Papers.arxiv_2204_12014.PolyhedralOrbitCounting

import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Classification of Binary Dihedral and Binary Tetrahedral Subgroups of `Sp(1)`

This module establishes the `(2, 2, m)` (`2 ≤ m`) binary dihedral and `(2, 3, 3)` binary
tetrahedral cases of Proposition 5.2 in Section 5.1.3 of Chase Bender
and Debraj Chakrabarti, *Polarization identities* (`arXiv:2204.12014`), using the pole-counting
and `Iso⁺(V)` machinery from `PolyhedralOrbitCounting`.

## Main declarations

* `Papers.arxiv_2204_12014.classify_dihedral`
* `Papers.arxiv_2204_12014.classify_tetrahedral`

## Source correspondence

* `polarization.tex` (`arXiv:2204.12014`):
  - Proposition 5.2 (`\label{prop-quaternions}`, lines 1380–1445) and table (lines 1400–1414).

## Formalization Notes

None.
-/

public section

open scoped Matrix Quaternion RealInnerProductSpace

namespace Papers.arxiv_2204_12014

section DihedralAndTetrahedral

private lemma mem_orbit_finset_iff {K : Subgroup (Equiv.Perm Sphere2)} {p : Sphere2}
    [Fintype (MulAction.orbit K p)] {x : Sphere2} :
    x ∈ (MulAction.orbit K p).toFinset ↔ x ∈ MulAction.orbit K p :=
  Set.mem_toFinset

/-- Binary dihedral classification: every finite nonabelian subgroup `G ≤ unitary ℍ[ℝ]` whose
`SO(3)` image `K = G.map permOfU` has order `2 * m` (`2 ≤ m`) and admits a `2`-element pole orbit
on `S²` is conjugate in `unitary ℍ[ℝ]` to `paperBinaryDihedral m`. -/
theorem classify_dihedral (G : Subgroup (unitary ℍ[ℝ])) [Finite G]
    (hnoncomm : ¬ IsMulCommutative G) {m : ℕ} {p : Sphere2} (hm : 2 ≤ m)
    (hK : Nat.card (G.map permOfU) = 2 * m)
    (horb_fin : Finite (MulAction.orbit (G.map permOfU) p))
    (horb : Nat.card (MulAction.orbit (G.map permOfU) p) = 2) :
    ∃ c : unitary ℍ[ℝ], G.map (MulAut.conj c).toMonoidHom = paperBinaryDihedral m := by
  classical
  have hnegG : (-1 : unitary ℍ[ℝ]) ∈ G := neg_one_mem_of_even_range G ⟨m, hK⟩
  have hG_card : Nat.card G = 4 * m := by
    rw [natCard_eq_two_mul_map_permOfU G hnegG, hK]; ring
  let _ : Fintype (MulAction.orbit (G.map permOfU) p) := Fintype.ofFinite _
  let O_fin : Finset Sphere2 := (MulAction.orbit (G.map permOfU) p).toFinset
  have hO_card : O_fin.card = 2 := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact horb
  have hp_mem : p ∈ O_fin := mem_orbit_finset_iff.mpr (MulAction.mem_orbit_self p)
  have hO_inv : ∀ k ∈ G.map permOfU, ∀ x ∈ O_fin, k x ∈ O_fin := fun k hk x hx ↦ by
    rw [mem_orbit_finset_iff] at hx ⊢
    rcases hx with ⟨k₀, hk₀⟩
    exact ⟨⟨k, hk⟩ * k₀, by change k (k₀.1 p) = k x; rw [← hk₀]; rfl⟩
  have hO_sum : ∑ x ∈ O_fin, x.1 = 0 := sum_orbit_eq_zero_of_invariant G hnoncomm O_fin hO_inv
  obtain ⟨q, hqp, hO_eq⟩ : ∃ q ∈ O_fin, q ≠ p ∧ O_fin = {p, q} := by
    rcases Finset.card_eq_two.mp hO_card with ⟨a, b, hab, hOab⟩
    have hp_ab : p = a ∨ p = b := by simpa [hOab] using hp_mem
    rcases hp_ab with rfl | rfl
    · exact ⟨b, by simp [hOab], hab.symm, hOab⟩
    · exact ⟨a, by simp [hOab], hab, by rw [hOab, Finset.pair_comm]⟩
  have hq_neg : q = negS p := by
    rw [hO_eq.2, Finset.sum_pair hO_eq.1.symm] at hO_sum
    exact Subtype.ext (by rw [coe_negS]; exact eq_neg_of_add_eq_zero_right hO_sum)
  have hg₀_ex : ∃ g₀ ∈ G, actU g₀ p = negS p := by
    by_contra! hall
    apply stabilizer_ne_top_of_not_isMulCommutative G hnoncomm p
    rw [eq_top_iff]
    rintro ⟨k, g, hg, rfl⟩ _
    have hact : actU g p ∈ O_fin := mem_orbit_finset_iff.mpr
      ⟨⟨permOfU g, Subgroup.mem_map_of_mem permOfU hg⟩, permOfU_apply g p⟩
    rw [hO_eq.2, hq_neg, Finset.mem_insert, Finset.mem_singleton] at hact
    exact MulAction.mem_stabilizer_iff.mpr
      ((permOfU_apply g p).trans (hact.resolve_right (hall g hg)))
  obtain ⟨g₀, hg₀, hg₀_neg⟩ := hg₀_ex
  have hg₀_comm :
      (g₀ : ℍ[ℝ]) * Quaternion.ofVec p.1 + Quaternion.ofVec p.1 * (g₀ : ℍ[ℝ]) = 0 := by
    have h1 := (actU_eq_iff g₀ p (negS p)).mp hg₀_neg
    have hneg_of : Quaternion.ofVec (negS p).1 = -Quaternion.ofVec p.1 := by
      rw [coe_negS, show (-p.1 : EuclideanSpace ℝ (Fin 3)) = (-1 : ℝ) • p.1 by simp,
        Quaternion.ofVec_smul, neg_one_smul]
    rw [hneg_of, neg_mul] at h1
    exact eq_neg_iff_add_eq_zero.mp h1
  have hg₀_parts : (g₀ : ℍ[ℝ]).re = 0 ∧ ⟪(g₀ : ℍ[ℝ]).vecPart, p.1⟫ = 0 := by
    have hq := (Quaternion.mkVec_re_vecPart (g₀ : ℍ[ℝ])).symm
    have hsum : (g₀ : ℍ[ℝ]) * Quaternion.ofVec p.1 + Quaternion.ofVec p.1 * (g₀ : ℍ[ℝ]) =
        Quaternion.mkVec (-2 * ⟪(g₀ : ℍ[ℝ]).vecPart, p.1⟫) ((2 * (g₀ : ℍ[ℝ]).re) • p.1) := by
      conv_lhs => rw [hq, Quaternion.ofVec_def, Quaternion.mkVec_mul_mkVec,
        Quaternion.mkVec_mul_mkVec]
      simp only [zero_mul, mul_zero, zero_sub, zero_smul, add_zero, zero_add]
      rw [show WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp (g₀ : ℍ[ℝ]).vecPart) =
          -WithLp.toLp 2 (WithLp.ofLp (g₀ : ℍ[ℝ]).vecPart ⨯₃ WithLp.ofLp p.1) by
            rw [← WithLp.toLp_neg, cross_anticomm],
        Quaternion.mkVec_add, real_inner_comm (g₀ : ℍ[ℝ]).vecPart p.1]
      congr 1
      · ring
      · module
    rw [hsum, ← Quaternion.mkVec_zero, Quaternion.mkVec_inj] at hg₀_comm
    have hp_ne : p.1 ≠ 0 := fun h0 ↦ by
      have := p.2; rw [h0, norm_zero] at this; norm_num at this
    have hre2 : 2 * (g₀ : ℍ[ℝ]).re = 0 := (smul_eq_zero.mp hg₀_comm.2).resolve_right hp_ne
    exact ⟨by linarith, by linarith [hg₀_comm.1]⟩
  let v₀ : Sphere2 := ⟨(g₀ : ℍ[ℝ]).vecPart, by
    have hns := (Quaternion.normSq_mkVec (g₀ : ℍ[ℝ]).re (g₀ : ℍ[ℝ]).vecPart).symm
    rw [Quaternion.mkVec_re_vecPart, Quaternion.normSq_coe_unitary_eq_one, hg₀_parts.1] at hns
    have hsq : ‖(g₀ : ℍ[ℝ]).vecPart‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg (g₀ : ℍ[ℝ]).vecPart]⟩
  have hof_g0 : (g₀ : ℍ[ℝ]) = Quaternion.ofVec v₀.1 := by
    rw [← Quaternion.mkVec_re_vecPart (g₀ : ℍ[ℝ]), hg₀_parts.1, Quaternion.ofVec_def]
  have hin0 : ⟪p.1, v₀.1⟫ = 0 := (real_inner_comm v₀.1 p.1).trans hg₀_parts.2
  have hin_std : ⟪stdE0.1, stdE1.1⟫ = 0 := by
    rw [coe_stdE0, coe_stdE1, inner_fin3]; simp
  obtain ⟨c, hc0, hc1⟩ := exists_conj_pair p v₀ stdE0 stdE1 (hin0.trans hin_std.symm)
    (by linarith [hin0]) (by linarith [hin0])
  refine ⟨c, ?_⟩
  set G' := G.map (MulAut.conj c).toMonoidHom
  have hG'_card : Nat.card G' = 4 * m := by
    rw [← hG_card]
    exact Nat.card_congr (G.equivMapOfInjective (MulAut.conj c).toMonoidHom
      (MulAut.conj c).injective).toEquiv.symm
  have hunitJ_eq : c * g₀ * c⁻¹ = Quaternion.unitJ := by
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
      hof_g0, ← Quaternion.ofVec_rotateVec, ← coe_actU, hc1]
    ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, coe_stdE1]
  have hunitJ_mem : Quaternion.unitJ ∈ G' := ⟨g₀, hg₀, hunitJ_eq⟩
  have hstab'_mem : ∀ g ∈ G', actU g stdE0 = stdE0 ∨ actU g stdE0 = negS stdE0 := by
    rintro _ ⟨x, hx, rfl⟩
    change actU (c * x * c⁻¹) stdE0 = stdE0 ∨ actU (c * x * c⁻¹) stdE0 = negS stdE0
    have hactx : actU x p ∈ O_fin := mem_orbit_finset_iff.mpr
      ⟨⟨permOfU x, Subgroup.mem_map_of_mem permOfU hx⟩, permOfU_apply x p⟩
    rw [hO_eq.2, hq_neg, Finset.mem_insert, Finset.mem_singleton] at hactx
    have hinv_c : actU c⁻¹ stdE0 = p := by rw [← hc0, ← actU_mul, inv_mul_cancel, actU_one]
    rcases hactx with h | h
    · left; rw [actU_mul, actU_mul, hinv_c, h, hc0]
    · right; rw [actU_mul, actU_mul, hinv_c, h, actU_negS, hc0]
  let H : Subgroup (unitary ℍ[ℝ]) :=
    { carrier := {g | g ∈ G' ∧ actU g stdE0 = stdE0}
      one_mem' := ⟨G'.one_mem, actU_one stdE0⟩
      mul_mem' := fun ha hb ↦ ⟨G'.mul_mem ha.1 hb.1, by rw [actU_mul, hb.2, ha.2]⟩
      inv_mem' := fun ha ↦ ⟨G'.inv_mem ha.1, by
        calc actU _ stdE0 = actU _ (actU _ stdE0) := by rw [ha.2]
          _ = stdE0 := by rw [← actU_mul, inv_mul_cancel, actU_one]⟩ }
  have hJ_act : actU Quaternion.unitJ stdE0 = negS stdE0 := by
    rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, coe_stdE0, coe_negS]
  have hJ_nmem : Quaternion.unitJ ∉ H := fun h ↦ (negS_ne_self stdE0) (hJ_act.symm.trans h.2)
  have hcoset : ∀ g ∈ G', g ∈ H ∨ Quaternion.unitJ⁻¹ * g ∈ H := fun g hg ↦ by
    rcases hstab'_mem g hg with h | h
    · exact Or.inl ⟨hg, h⟩
    · right; refine ⟨G'.mul_mem (G'.inv_mem hunitJ_mem) hg, ?_⟩
      calc actU (Quaternion.unitJ⁻¹ * g) stdE0 = actU Quaternion.unitJ⁻¹ (negS stdE0) := by
            rw [actU_mul, h]
        _ = actU Quaternion.unitJ⁻¹ (actU Quaternion.unitJ stdE0) := by rw [hJ_act]
        _ = stdE0 := by rw [← actU_mul, inv_mul_cancel, actU_one]
  let eHB : H × Bool ≃ G' :=
    { toFun := fun (h, b) ↦ if b then ⟨h.1, h.2.1⟩ else ⟨Quaternion.unitJ * h.1,
        G'.mul_mem hunitJ_mem h.2.1⟩
      invFun := fun g ↦
        if hgH : g.1 ∈ H then (⟨g.1, hgH⟩, true)
        else (⟨Quaternion.unitJ⁻¹ * g.1, (hcoset g.1 g.2).resolve_left hgH⟩, false)
      left_inv := fun (h, b) ↦ by
        cases b
        · have hn : Quaternion.unitJ * h.1 ∉ H := fun hm ↦ hJ_nmem <|
            (show Quaternion.unitJ = (Quaternion.unitJ * h.1) * h.1⁻¹ by group) ▸
              H.mul_mem hm (H.inv_mem h.2)
          simp only [Bool.false_eq_true, ↓reduceIte, hn, ↓reduceDIte, Prod.mk.injEq, and_true]
          exact Subtype.ext (by group)
        · simp [h.2]
      right_inv := fun g ↦ by by_cases hgH : g.1 ∈ H <;> simp [hgH] }
  have hH_card : Nat.card H = 2 * m := by
    have hmul : Nat.card H * 2 = 4 * m := by
      rw [← Fintype.card_bool, ← Nat.card_eq_fintype_card, ← Nat.card_prod,
        Nat.card_congr eHB, hG'_card]
    omega
  have _ : NeZero m := ⟨by omega⟩
  have _ : Finite H := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card H)).2
  let _ : Fintype H := Fintype.ofFinite H
  have hH_le : H ≤ paperBinaryDihedral m := fun g hg ↦ by
    have hg_pow : g ^ (2 * m) = 1 := by
      have hpow : (⟨g, hg⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
      rw [← Nat.card_eq_fintype_card, hH_card] at hpow
      exact congrArg Subtype.val hpow
    have hact : actU g stdE0 = stdE0 := hg.2
    let z : ℂ := rotComplex stdE0 (g : ℍ[ℝ])
    have hz_pow : z ^ (2 * m) = 1 := by
      have hinj : ∀ k : ℕ, actU (g ^ k) stdE0 = stdE0 ∧
          rotComplex stdE0 ((g ^ k : unitary ℍ[ℝ]) : ℍ[ℝ]) = z ^ k := fun k ↦ by
        induction k with
        | zero => exact ⟨actU_one stdE0, by rw [rotComplex_def]; apply Complex.ext <;> simp⟩
        | succ k ih =>
            refine ⟨by rw [pow_succ, actU_mul, hact, ih.1], ?_⟩
            rw [pow_succ, rotComplex_mul ih.1 hact, ih.2, pow_succ]
      have h2m := (hinj (2 * m)).2
      rw [hg_pow, OneMemClass.coe_one, rotComplex_def] at h2m
      simpa [Complex.ext_iff] using h2m.symm
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 * m : ℕ) : ℂ))
    have hprim : IsPrimitiveRoot ζ (2 * m) := Complex.isPrimitiveRoot_exp (2 * m) (by omega)
    obtain ⟨k, -, hk⟩ := hprim.eq_pow_of_pow_eq_one hz_pow
    let R := Quaternion.binaryDihedralUnitaryRotation m
    have hR_act : actU R stdE0 = stdE0 := by
      rw [actU_eq_iff]; ext <;> simp [R, Quaternion.ofVec_def, Quaternion.mkVec_def, coe_stdE0]
    have hR_rot : rotComplex stdE0 (R : ℍ[ℝ]) = ζ := by
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * Real.pi * Complex.I / ((2 * m : ℕ) : ℂ) =
          ((Real.pi / m : ℝ) : ℂ) * Complex.I := by push_cast; field_simp
      have hre_e : ζ.re = Real.cos (Real.pi / m) := by
        rw [show ζ = Complex.exp (((Real.pi / m : ℝ) : ℂ) * Complex.I) from harg ▸ rfl,
          Complex.exp_ofReal_mul_I_re]
      have him_e : ζ.im = Real.sin (Real.pi / m) := by
        rw [show ζ = Complex.exp (((Real.pi / m : ℝ) : ℂ) * Complex.I) from harg ▸ rfl,
          Complex.exp_ofReal_mul_I_im]
      rw [rotComplex_def]; apply Complex.ext
      · simp [R, hre_e]
      · simp [R, Quaternion.vecPart_def, inner_fin3, coe_stdE0, him_e]
    have hRk_act : ∀ j : ℕ, actU (R ^ j) stdE0 = stdE0 ∧
        rotComplex stdE0 ((R ^ j : unitary ℍ[ℝ]) : ℍ[ℝ]) = ζ ^ j := fun j ↦ by
      induction j with
      | zero => exact ⟨actU_one stdE0, by rw [rotComplex_def]; apply Complex.ext <;> simp⟩
      | succ j ih =>
          refine ⟨by rw [pow_succ, actU_mul, hR_act, ih.1], ?_⟩
          rw [pow_succ, rotComplex_mul ih.1 hR_act, ih.2, hR_rot, pow_succ]
    have hg_eq : g = R ^ k :=
      rotComplex_inj_of_actU_eq hact (hRk_act k).1 (hk.symm.trans (hRk_act k).2.symm)
    rw [hg_eq, paperBinaryDihedral_def]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) k
  have hG'_le : G' ≤ paperBinaryDihedral m := fun g hg ↦ by
    rcases hcoset g hg with hgH | hgH
    · exact hH_le hgH
    · have hJ_mem_D : Quaternion.unitJ ∈ paperBinaryDihedral m := by
        rw [paperBinaryDihedral_def]; exact Subgroup.subset_closure (by simp)
      rw [show g = Quaternion.unitJ * (Quaternion.unitJ⁻¹ * g) by group]
      exact (paperBinaryDihedral m).mul_mem hJ_mem_D (hH_le hgH)
  have _ := finite_paperBinaryDihedral (by omega : m ≠ 0)
  exact Subgroup.eq_of_le_of_card_ge hG'_le (by rw [hG'_card, natCard_paperBinaryDihedral m])

private noncomputable def tetS3 : ℝ := (Real.sqrt 3)⁻¹

private lemma tetS3_sq : tetS3 ^ 2 = 1 / 3 := by
  dsimp [tetS3]; rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]

private lemma tetS3_norm : tetS3 ^ 2 + tetS3 ^ 2 + tetS3 ^ 2 = 1 := by linarith [tetS3_sq]

private lemma tetS3_sq_mul_sqrt : tetS3 ^ 2 * Real.sqrt 3 = tetS3 := by
  have hrt : Real.sqrt 3 * tetS3 = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  calc tetS3 ^ 2 * Real.sqrt 3 = (Real.sqrt 3 * tetS3) * tetS3 := by ring
    _ = tetS3 := by rw [hrt, one_mul]

private noncomputable def tetVert : Fin 4 → Sphere2 :=
  ![unitVec tetS3 tetS3 tetS3 tetS3_norm,
    unitVec tetS3 (-tetS3) (-tetS3) (by linarith [tetS3_norm]),
    unitVec (-tetS3) tetS3 (-tetS3) (by linarith [tetS3_norm]),
    unitVec (-tetS3) (-tetS3) tetS3 (by linarith [tetS3_norm])]

private lemma tetVert_injective : Function.Injective tetVert := fun a b hab ↦ by
  have hs3_pos : 0 < tetS3 := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hxy : (tetVert a).1 = (tetVert b).1 := congrArg Subtype.val hab
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | (have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) ↦ f 0) hxy
       have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) ↦ f 1) hxy
       have h2 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) ↦ f 2) hxy
       simp [tetVert] at h0 h1 h2
       linarith)

private noncomputable def tetFinset : Finset Sphere2 :=
  Finset.univ.map ⟨tetVert, tetVert_injective⟩

private lemma tetFinset_card : tetFinset.card = 4 := by simp [tetFinset]

private lemma tetVert_mem_tetFinset (i : Fin 4) : tetVert i ∈ tetFinset :=
  Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩

private lemma inner_tetVert_zero (i : Fin 4) (hi : i ≠ 0) :
    ⟪(tetVert 0).1, (tetVert i).1⟫ = -1 / 3 := by
  fin_cases i
  · exact absurd rfl hi
  · change ⟪(unitVec tetS3 tetS3 tetS3 _).1, (unitVec tetS3 (-tetS3) (-tetS3) _).1⟫ = -1 / 3
    rw [inner_unitVec]; linarith [tetS3_sq]
  · change ⟪(unitVec tetS3 tetS3 tetS3 _).1, (unitVec (-tetS3) tetS3 (-tetS3) _).1⟫ = -1 / 3
    rw [inner_unitVec]; linarith [tetS3_sq]
  · change ⟪(unitVec tetS3 tetS3 tetS3 _).1, (unitVec (-tetS3) (-tetS3) tetS3 _).1⟫ = -1 / 3
    rw [inner_unitVec]; linarith [tetS3_sq]

private lemma paperBinaryTetrahedral_isoPlus :
    paperBinaryTetrahedral.map permOfU ≤ isoPlus tetFinset ∧
      Finite (isoPlus tetFinset) ∧ Nat.card (isoPlus tetFinset) ≤ 12 := by
  classical
  have hω0 : actU paperOmega (tetVert 0) = tetVert 0 := by
    rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, tetVert] <;> ring
  have hω1 : actU paperOmega (tetVert 1) = tetVert 3 := by
    rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, tetVert] <;> ring
  have hω2 : actU paperOmega (tetVert 2) = tetVert 1 := by
    rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, tetVert] <;> ring
  have hω3 : actU paperOmega (tetVert 3) = tetVert 2 := by
    rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, tetVert] <;> ring
  have hI0 : actU Quaternion.unitI (tetVert 0) = tetVert 1 := by
    rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, tetVert]
  have hI1 : actU Quaternion.unitI (tetVert 1) = tetVert 0 := by
    rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, tetVert]
  have hI2 : actU Quaternion.unitI (tetVert 2) = tetVert 3 := by
    rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, tetVert]
  have hI3 : actU Quaternion.unitI (tetVert 3) = tetVert 2 := by
    rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, tetVert]
  have hKtet_le : paperBinaryTetrahedral.map permOfU ≤ isoPlus tetFinset := by
    rw [paperBinaryTetrahedral_def, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨g, (rfl | rfl), rfl⟩
    · rw [SetLike.mem_coe, mem_isoPlus_iff]
      refine ⟨⟨paperOmega, rfl⟩, fun v hv ↦ ?_⟩
      simp only [tetFinset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and] at hv ⊢
      rcases hv with ⟨i, rfl⟩; fin_cases i
      · exact ⟨0, by rw [permOfU_apply]; exact hω0.symm⟩
      · exact ⟨3, by rw [permOfU_apply]; exact hω1.symm⟩
      · exact ⟨1, by rw [permOfU_apply]; exact hω2.symm⟩
      · exact ⟨2, by rw [permOfU_apply]; exact hω3.symm⟩
    · rw [SetLike.mem_coe, mem_isoPlus_iff]
      refine ⟨⟨Quaternion.unitI, rfl⟩, fun v hv ↦ ?_⟩
      simp only [tetFinset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and] at hv ⊢
      rcases hv with ⟨i, rfl⟩; fin_cases i
      · exact ⟨1, by rw [permOfU_apply]; exact hI0.symm⟩
      · exact ⟨0, by rw [permOfU_apply]; exact hI1.symm⟩
      · exact ⟨3, by rw [permOfU_apply]; exact hI2.symm⟩
      · exact ⟨2, by rw [permOfU_apply]; exact hI3.symm⟩
  have hKtet_trans :
      ∀ x ∈ tetFinset, ∃ k ∈ paperBinaryTetrahedral.map permOfU, k (tetVert 0) = x := by
    intro x hx
    simp only [tetFinset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at hx
    rcases hx with ⟨i, rfl⟩
    have hω_mem : paperOmega ∈ paperBinaryTetrahedral := by
      rw [paperBinaryTetrahedral_def]; exact Subgroup.subset_closure (Set.mem_insert _ _)
    have hI_mem : Quaternion.unitI ∈ paperBinaryTetrahedral := by
      rw [paperBinaryTetrahedral_def]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    fin_cases i
    · exact ⟨1, one_mem _, rfl⟩
    · exact ⟨permOfU Quaternion.unitI, Subgroup.mem_map_of_mem _ hI_mem,
        by rw [permOfU_apply]; exact hI0⟩
    · exact ⟨permOfU (paperOmega * paperOmega * Quaternion.unitI),
        Subgroup.mem_map_of_mem _ (mul_mem (mul_mem hω_mem hω_mem) hI_mem), by
          rw [permOfU_apply, actU_mul, actU_mul, hI0, hω1, hω3]; rfl⟩
    · exact ⟨permOfU (paperOmega * Quaternion.unitI),
        Subgroup.mem_map_of_mem _ (mul_mem hω_mem hI_mem), by
          rw [permOfU_apply, actU_mul, hI0, hω1]; rfl⟩
  have hvt_in : ⟪(tetVert 0).1, (tetVert 1).1⟫ = -1 / 3 := inner_tetVert_zero 1 (by decide)
  have hN_card : (tetFinset.filter (fun y ↦ ⟪(tetVert 0).1, y.1⟫ = -1 / 3)).card = 3 := by
    have hin01 := inner_tetVert_zero 1 (by decide)
    have hin02 := inner_tetVert_zero 2 (by decide)
    have hin03 := inner_tetVert_zero 3 (by decide)
    have heq : (Finset.univ : Finset (Fin 4)).filter
        (fun i ↦ ⟪(tetVert 0).1, (tetVert i).1⟫ = -1 / 3) = {1, 2, 3} := by
      ext i; fin_cases i <;>
        simp [(tetVert 0).2, hin01, hin02, hin03]; norm_num
    rw [show tetFinset.filter (fun y ↦ ⟪(tetVert 0).1, y.1⟫ = -1 / 3) =
        ((Finset.univ : Finset (Fin 4)).filter
          (fun i ↦ ⟪(tetVert 0).1, (tetVert i).1⟫ = -1 / 3)).map
          ⟨tetVert, tetVert_injective⟩ from by
      ext y; simp only [tetFinset, Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and]
      exact ⟨fun ⟨⟨a, ha⟩, hy⟩ ↦ ⟨a, ha ▸ hy, ha⟩, fun ⟨a, ha, hy⟩ ↦ ⟨⟨a, hy⟩, hy ▸ ha⟩⟩]
    rw [Finset.card_map, heq]; decide
  obtain ⟨hiso_fin, hiso_le⟩ := card_isoPlus_le tetFinset hKtet_le (tetVert 0) (tetVert 1)
    (tetVert_mem_tetFinset 0) (tetVert_mem_tetFinset 1)
    (by linarith [hvt_in]) (by linarith [hvt_in]) hKtet_trans
  rw [hvt_in, tetFinset_card, hN_card] at hiso_le
  exact ⟨hKtet_le, hiso_fin, hiso_le⟩

private lemma tet_rot3_preserves_tetFinset {g : unitary ℍ[ℝ]}
    (hfix : actU g (tetVert 0) = tetVert 0)
    (hre : (rotComplex (tetVert 0) (g : ℍ[ℝ]) ^ 2).re = -1 / 2)
    (him : (rotComplex (tetVert 0) (g : ℍ[ℝ]) ^ 2).im = Real.sqrt 3 / 2 ∨
      (rotComplex (tetVert 0) (g : ℍ[ℝ]) ^ 2).im = -(Real.sqrt 3 / 2)) :
    actU g (tetVert 1) ∈ tetFinset ∧ actU g (actU g (tetVert 1)) ∈ tetFinset := by
  have h1 : actU g (tetVert 1) = tetVert 2 ∨ actU g (tetVert 1) = tetVert 3 := by
    have hrot := rotateVec_eq_of_actU_eq hfix (tetVert 1).1
    have hcross : WithLp.toLp 2 (WithLp.ofLp (tetVert 0).1 ⨯₃ WithLp.ofLp (tetVert 1).1) =
        WithLp.toLp 2 ![0, 2 * tetS3 ^ 2, -2 * tetS3 ^ 2] := by
      ext i; fin_cases i <;> simp [tetVert, cross_apply] <;> ring
    rcases him with h | h
    · left; apply Subtype.ext
      rw [coe_actU, hrot, hre, h, inner_tetVert_zero 1 (by decide), hcross]
      ext i; fin_cases i <;> simp [tetVert] <;> ring_nf <;> simp [tetS3_sq_mul_sqrt]
    · right; apply Subtype.ext
      rw [coe_actU, hrot, hre, h, inner_tetVert_zero 1 (by decide), hcross]
      ext i; fin_cases i <;> simp [tetVert] <;> ring_nf <;> simp [tetS3_sq_mul_sqrt]
  have h2 : actU g (tetVert 2) ∈ tetFinset := by
    have hrot := rotateVec_eq_of_actU_eq hfix (tetVert 2).1
    have hcross : WithLp.toLp 2 (WithLp.ofLp (tetVert 0).1 ⨯₃ WithLp.ofLp (tetVert 2).1) =
        WithLp.toLp 2 ![-2 * tetS3 ^ 2, 0, 2 * tetS3 ^ 2] := by
      ext i; fin_cases i <;> simp [tetVert, cross_apply] <;> ring
    rcases him with h | h
    · have heq : actU g (tetVert 2) = tetVert 3 := Subtype.ext <| by
        rw [coe_actU, hrot, hre, h, inner_tetVert_zero 2 (by decide), hcross]
        ext i; fin_cases i <;> simp [tetVert] <;> ring_nf <;> simp [tetS3_sq_mul_sqrt]
      rw [heq]; exact tetVert_mem_tetFinset 3
    · have heq : actU g (tetVert 2) = tetVert 1 := Subtype.ext <| by
        rw [coe_actU, hrot, hre, h, inner_tetVert_zero 2 (by decide), hcross]
        ext i; fin_cases i <;> simp [tetVert] <;> ring_nf <;> simp [tetS3_sq_mul_sqrt]
      rw [heq]; exact tetVert_mem_tetFinset 1
  have h3 : actU g (tetVert 3) ∈ tetFinset := by
    have hrot := rotateVec_eq_of_actU_eq hfix (tetVert 3).1
    have hcross : WithLp.toLp 2 (WithLp.ofLp (tetVert 0).1 ⨯₃ WithLp.ofLp (tetVert 3).1) =
        WithLp.toLp 2 ![2 * tetS3 ^ 2, -2 * tetS3 ^ 2, 0] := by
      ext i; fin_cases i <;> simp [tetVert, cross_apply] <;> ring
    rcases him with h | h
    · have heq : actU g (tetVert 3) = tetVert 1 := Subtype.ext <| by
        rw [coe_actU, hrot, hre, h, inner_tetVert_zero 3 (by decide), hcross]
        ext i; fin_cases i <;> simp [tetVert] <;> ring_nf <;> simp [tetS3_sq_mul_sqrt]
      rw [heq]; exact tetVert_mem_tetFinset 1
    · have heq : actU g (tetVert 3) = tetVert 2 := Subtype.ext <| by
        rw [coe_actU, hrot, hre, h, inner_tetVert_zero 3 (by decide), hcross]
        ext i; fin_cases i <;> simp [tetVert] <;> ring_nf <;> simp [tetS3_sq_mul_sqrt]
      rw [heq]; exact tetVert_mem_tetFinset 2
  rcases h1 with h1 | h1
  · exact ⟨h1 ▸ tetVert_mem_tetFinset 2, h1 ▸ h2⟩
  · exact ⟨h1 ▸ tetVert_mem_tetFinset 3, h1 ▸ h3⟩

/-- Binary tetrahedral classification: every finite nonabelian subgroup `G ≤ unitary ℍ[ℝ]`
whose `SO(3)` image `K = G.map permOfU` has order `12` and admits a `4`-element pole orbit with
`3`-element stabilizers on `S²` is conjugate in `unitary ℍ[ℝ]` to `paperBinaryTetrahedral`. -/
theorem classify_tetrahedral (G : Subgroup (unitary ℍ[ℝ])) [Finite G]
    (hnoncomm : ¬ IsMulCommutative G) {p : Sphere2}
    (hK : Nat.card (G.map permOfU) = 12)
    (horb_fin : Finite (MulAction.orbit (G.map permOfU) p))
    (horb : Nat.card (MulAction.orbit (G.map permOfU) p) = 4)
    (hstab : Nat.card (MulAction.stabilizer (G.map permOfU) p) = 3) :
    ∃ c : unitary ℍ[ℝ], G.map (MulAut.conj c).toMonoidHom = paperBinaryTetrahedral := by
  classical
  have hnegG : (-1 : unitary ℍ[ℝ]) ∈ G := neg_one_mem_of_even_range G ⟨6, hK⟩
  let K := G.map permOfU
  have _ : Finite K :=
    Finite.of_surjective (permOfU.subgroupMap G) (permOfU.subgroupMap_surjective G)
  have _ : Finite (MulAction.stabilizer K p) := Subgroup.instFiniteSubtypeMem _
  let _ : Fintype (MulAction.orbit K p) := Fintype.ofFinite _
  let O_fin : Finset Sphere2 := (MulAction.orbit K p).toFinset
  have hO_card : O_fin.card = 4 := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact horb
  have hp_mem : p ∈ O_fin := mem_orbit_finset_iff.mpr (MulAction.mem_orbit_self p)
  have hO_inv : ∀ k ∈ K, ∀ x ∈ O_fin, k x ∈ O_fin := fun k hk x hx ↦ by
    rw [mem_orbit_finset_iff] at hx ⊢; rcases hx with ⟨k₀, hk₀⟩
    exact ⟨⟨k, hk⟩ * k₀, by change k (k₀.1 p) = k x; rw [← hk₀]; rfl⟩
  have hO_sum : ∑ x ∈ O_fin, x.1 = 0 := sum_orbit_eq_zero_of_invariant G hnoncomm O_fin hO_inv
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨ρ, hρ_ord⟩ :=
    exists_prime_orderOf_dvd_card' (G := MulAction.stabilizer K p) 3 (by dsimp [K]; rw [hstab])
  have hρ_ne : ρ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hρ_ord; norm_num at hρ_ord
  have hρ_cube : ρ ^ 3 = 1 := by rw [← hρ_ord, pow_orderOf_eq_one]
  have hρ3_id : ρ.1.1 ^ 3 = 1 := by
    simpa using congrArg (fun k : MulAction.stabilizer K p ↦ k.1.1) hρ_cube
  have hρ_fix : ∀ x : Sphere2, ρ.1.1 x = x ↔ x = p ∨ x = negS p := fun x ↦ by
    rcases ρ.1.2 with ⟨g, -, hgk⟩
    have hgne : permOfU g ≠ 1 := fun h1 ↦ hρ_ne (Subtype.ext (Subtype.ext (hgk.symm.trans h1)))
    obtain ⟨u, hu⟩ := exists_axis_fixedBy_iff g hgne
    have hp_fix : actU g p = p := by
      have hp' := ρ.2; change ρ.1.1 p = p at hp'; rwa [← hgk, permOfU_apply] at hp'
    have hpu : p = u ∨ p = negS u := (hu p).mp hp_fix
    have hset : ∀ v, v = u ∨ v = negS u ↔ v = p ∨ v = negS p := fun v ↦ by
      rcases hpu with rfl | rfl
      · rfl
      · simp [negS_invol, or_comm]
    rw [← hgk, permOfU_apply, hu x, hset x]
  have hnp_nmem : negS p ∉ O_fin := fun hnp ↦ by
    let S := (O_fin.erase p).erase (negS p)
    have hS_card : S.card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨negS_ne_self p, hnp⟩),
        Finset.card_erase_of_mem hp_mem, hO_card]
    obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hx_ne : x ≠ p ∧ x ≠ negS p :=
      ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hxS).2).1, (Finset.mem_erase.mp hxS).1⟩
    have hρ_pres : ∀ y ∈ S, ρ.1.1 y ∈ S := fun y hy ↦ by
      have hy_O : y ∈ O_fin := Finset.erase_subset _ _ (Finset.erase_subset _ _ hy)
      have hy_ne : y ≠ p ∧ y ≠ negS p :=
        ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1, (Finset.mem_erase.mp hy).1⟩
      refine Finset.mem_erase.mpr ⟨fun h ↦ hy_ne.2 ?_,
        Finset.mem_erase.mpr ⟨fun h ↦ hy_ne.1 ?_, hO_inv ρ.1.1 ρ.1.2 y hy_O⟩⟩
      · exact ρ.1.1.injective (h.trans ((hρ_fix (negS p)).mpr (Or.inr rfl)).symm)
      · exact ρ.1.1.injective (h.trans ((hρ_fix p).mpr (Or.inl rfl)).symm)
    have h12 : ρ.1.1 x ≠ x := fun h ↦ by rcases (hρ_fix x).mp h with h | h <;> tauto
    have h23 : (ρ.1.1 ^ 2) x ≠ ρ.1.1 x := fun h ↦
      h12 (ρ.1.1.injective (by simpa [pow_succ', Equiv.Perm.mul_apply] using h))
    have h13 : (ρ.1.1 ^ 2) x ≠ x := fun h ↦ h12 <| by
      calc ρ.1.1 x = ρ.1.1 ((ρ.1.1 ^ 2) x) := by rw [h]
        _ = (ρ.1.1 ^ 3) x := by rw [← Equiv.Perm.mul_apply, ← pow_succ']
        _ = x := by rw [hρ3_id, Equiv.Perm.one_apply]
    have hsub : ({x, ρ.1.1 x, (ρ.1.1 ^ 2) x} : Finset Sphere2) ⊆ S := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hxS
      · exact hρ_pres x hxS
      · change (ρ.1.1 * ρ.1.1) x ∈ S; rw [Equiv.Perm.mul_apply]
        exact hρ_pres _ (hρ_pres x hxS)
    have h3le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [h12.symm, h13.symm]),
      Finset.card_pair h23.symm, hS_card] at h3le
    omega
  obtain ⟨q, hqS⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hp_mem, hO_card]; omega : 0 < (O_fin.erase p).card)
  have hqO : q ∈ O_fin := Finset.erase_subset _ _ hqS
  have hqp : q ≠ p := (Finset.mem_erase.mp hqS).1
  have hqn : q ≠ negS p := fun h ↦ hnp_nmem (h ▸ hqO)
  have hρq1 : ρ.1.1 q ≠ q := fun h ↦ by rcases (hρ_fix q).mp h with h | h <;> tauto
  have hρq2 : (ρ.1.1 ^ 2) q ≠ ρ.1.1 q := fun h ↦
    hρq1 (ρ.1.1.injective (by simpa [pow_succ', Equiv.Perm.mul_apply] using h))
  have hρq0 : (ρ.1.1 ^ 2) q ≠ q := fun h ↦ hρq1 <| by
    calc ρ.1.1 q = ρ.1.1 ((ρ.1.1 ^ 2) q) := by rw [h]
      _ = (ρ.1.1 ^ 3) q := by rw [← Equiv.Perm.mul_apply, ← pow_succ']
      _ = q := by rw [hρ3_id, Equiv.Perm.one_apply]
  have hρq_nep : ρ.1.1 q ≠ p :=
    fun h ↦ hqp (ρ.1.1.injective (h.trans ((hρ_fix p).mpr (Or.inl rfl)).symm))
  have hρ2q_nep : (ρ.1.1 ^ 2) q ≠ p := fun h ↦ hqp <| by
    calc q = (ρ.1.1 ^ 3) q := by rw [hρ3_id, Equiv.Perm.one_apply]
      _ = ρ.1.1 ((ρ.1.1 ^ 2) q) := by rw [pow_succ', Equiv.Perm.mul_apply]
      _ = ρ.1.1 p := by rw [h]
      _ = p := (hρ_fix p).mpr (Or.inl rfl)
  have hO_eq : O_fin = {p, q, ρ.1.1 q, (ρ.1.1 ^ 2) q} := by
    refine (Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hp_mem
      · exact hqO
      · exact hO_inv ρ.1.1 ρ.1.2 q hqO
      · change (ρ.1.1 * ρ.1.1) q ∈ O_fin; rw [Equiv.Perm.mul_apply]
        exact hO_inv _ ρ.1.2 _ (hO_inv _ ρ.1.2 q hqO)
    · rw [Finset.card_insert_of_notMem (by simp [hqp.symm, hρq_nep.symm, hρ2q_nep.symm]),
        Finset.card_insert_of_notMem (by simp [hρq1.symm, hρq0.symm]),
        Finset.card_pair hρq2.symm, hO_card]
  have hin_pq : ⟪p.1, q.1⟫ = -1 / 3 := by
    have hs := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪p.1, v⟫) hO_sum
    rw [hO_eq, Finset.sum_insert (by simp [hqp.symm, hρq_nep.symm, hρ2q_nep.symm]),
      Finset.sum_insert (by simp [hρq1.symm, hρq0.symm]),
      Finset.sum_pair hρq2.symm, inner_add_right, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, p.2, one_pow, inner_zero_right] at hs
    rcases ρ.1.2 with ⟨g, -, hgk⟩
    have hgp : actU g p = p := by
      have hp' := ρ.2; change ρ.1.1 p = p at hp'; rwa [← hgk, permOfU_apply] at hp'
    have hin1 : ⟪p.1, (ρ.1.1 q).1⟫ = ⟪p.1, q.1⟫ := by
      rw [← hgk, permOfU_apply]; nth_rw 1 [← hgp]; exact inner_actU g p q
    have hin2 : ⟪p.1, ((ρ.1.1 ^ 2) q).1⟫ = ⟪p.1, q.1⟫ := by
      change ⟪p.1, (ρ.1.1 (ρ.1.1 q)).1⟫ = ⟪p.1, q.1⟫
      simp only [← hgk, permOfU_apply]
      nth_rw 1 [← hgp]; rw [inner_actU]
      nth_rw 1 [← hgp]; exact inner_actU g p q
    linarith
  obtain ⟨hKtet_le, hiso_fin, hiso_le⟩ := paperBinaryTetrahedral_isoPlus
  have _ := hiso_fin
  have hvt_in : ⟪(tetVert 0).1, (tetVert 1).1⟫ = -1 / 3 := inner_tetVert_zero 1 (by decide)
  obtain ⟨c, hc0, hc1⟩ := exists_conj_pair p q (tetVert 0) (tetVert 1) (hin_pq.trans hvt_in.symm)
    (by linarith [hin_pq]) (by linarith [hin_pq])
  refine ⟨c, ?_⟩
  set G' := G.map (MulAut.conj c).toMonoidHom
  set K' := G'.map permOfU
  have hnegG' : (-1 : unitary ℍ[ℝ]) ∈ G' := ⟨-1, hnegG, by simp [MulAut.conj_apply]⟩
  have hK'_card : Nat.card K' = 12 := by
    have heq : K' = K.map (MulAut.conj (permOfU c)).toMonoidHom := by
      ext x; simp only [K', K, G', Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨permOfU g, ⟨g, hg, rfl⟩, by rw [map_mul, map_mul, map_inv]⟩
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨c * g * c⁻¹, ⟨g, hg, rfl⟩, by rw [map_mul, map_mul, map_inv]⟩
    rw [heq, Nat.card_congr (K.equivMapOfInjective (MulAut.conj (permOfU c)).toMonoidHom
      (MulAut.conj (permOfU c)).injective).toEquiv.symm, hK]
  have hKtet_card : Nat.card (paperBinaryTetrahedral.map permOfU) = 12 := by
    have hnegT : (-1 : unitary ℍ[ℝ]) ∈ paperBinaryTetrahedral := by
      rw [paperBinaryTetrahedral_eq_binaryTetrahedralSubgroup]
      exact Quaternion.neg_one_mem_binaryTetrahedralSubgroup
    have h24 := natCard_eq_two_mul_map_permOfU paperBinaryTetrahedral hnegT
    rw [natCard_paperBinaryTetrahedral] at h24; omega
  rcases ρ.1.2 with ⟨gρ, hgρ, hgρ_eq⟩
  let gρ' := c * gρ * c⁻¹
  have hgp_fix : actU gρ' (tetVert 0) = tetVert 0 := by
    have hp_fix : actU gρ p = p := by
      have hp' := ρ.2; change ρ.1.1 p = p at hp'; rwa [← hgρ_eq, permOfU_apply] at hp'
    rw [← hc0, actU_mul, actU_mul, ← actU_mul c⁻¹ c p, inv_mul_cancel, actU_one, hp_fix]
  have hrot1 : rotComplex (tetVert 0) (1 : ℍ[ℝ]) = 1 := by
    rw [rotComplex_def]; apply Complex.ext <;> simp
  let ζ := (rotComplex (tetVert 0) (gρ' : ℍ[ℝ])) ^ 2
  have hζ_ns : Complex.normSq ζ = 1 := by rw [map_pow, normSq_rotComplex hgp_fix, one_pow]
  have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ hρ_ne <| Subtype.ext <| Subtype.ext <| by
    have hperm : permOfU gρ' = 1 :=
      ((rotComplex_sq_eq_iff hgp_fix (actU_one (tetVert 0))).mp (by
        rw [OneMemClass.coe_one, hrot1, one_pow]; exact h1)).trans (map_one permOfU)
    have hpg : permOfU gρ = 1 := by
      have h' : permOfU c * permOfU gρ * (permOfU c)⁻¹ = 1 := by
        simpa [gρ', map_mul, map_inv] using hperm
      calc permOfU gρ = (permOfU c)⁻¹ * (permOfU c * permOfU gρ * (permOfU c)⁻¹) * permOfU c := by
            group
        _ = 1 := by rw [h']; group
    exact hgρ_eq.symm.trans hpg
  have hρ3 : permOfU gρ ^ 3 = 1 := by simpa [← hgρ_eq] using hρ3_id
  have hgρ'_cube : permOfU (gρ' ^ 3) = 1 := by
    have hconj3 : gρ' ^ 3 = c * gρ ^ 3 * c⁻¹ := by
      dsimp [gρ']; simp [pow_three, mul_assoc]
    rw [hconj3, map_mul, map_mul, map_inv, map_pow, hρ3, mul_one, mul_inv_cancel]
  have hζ_cube : ζ ^ 3 = 1 := by
    have hfix2 : actU (gρ' * gρ') (tetVert 0) = tetVert 0 := by rw [actU_mul, hgp_fix, hgp_fix]
    have hfix3 : actU (gρ' ^ 3) (tetVert 0) = tetVert 0 := by
      rw [pow_three, actU_mul, hfix2, hgp_fix]
    have hsq3 := (rotComplex_sq_eq_iff hfix3 (actU_one (tetVert 0))).mpr
      (hgρ'_cube.trans (map_one permOfU).symm)
    have hmul3 : rotComplex (tetVert 0) ((gρ' ^ 3 : unitary ℍ[ℝ]) : ℍ[ℝ]) =
        rotComplex (tetVert 0) (gρ' : ℍ[ℝ]) ^ 3 := by
      rw [pow_three, rotComplex_mul hgp_fix hfix2, rotComplex_mul hgp_fix hgp_fix]; ring
    rw [hmul3, show ((rotComplex (tetVert 0) (gρ' : ℍ[ℝ]) ^ 3) ^ 2) = ζ ^ 3 by dsimp [ζ]; ring,
      OneMemClass.coe_one, hrot1, one_pow] at hsq3
    exact hsq3
  have hζ_re : ζ.re = -1 / 2 := by
    have hpoly : ζ ^ 2 + ζ + 1 = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hζ_ne1)
      rw [mul_zero]
      calc (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hζ_cube
    have hre1 : ζ.re ^ 2 - ζ.im ^ 2 + ζ.re + 1 = 0 := by
      have := congrArg Complex.re hpoly; simpa [sq, Complex.mul_re, Complex.add_re] using this
    have him1 : (2 * ζ.re + 1) * ζ.im = 0 := by
      have := congrArg Complex.im hpoly; simp [sq, Complex.mul_im, Complex.add_im] at this; linarith
    have hns : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by rw [Complex.normSq_apply] at hζ_ns; linarith
    have him_ne : ζ.im ≠ 0 := fun him0 ↦ by
      rw [him0, zero_pow two_ne_zero, add_zero] at hns
      rcases sq_eq_one_iff.mp hns with hr | hr
      · exact hζ_ne1 (Complex.ext hr him0)
      · rw [hr, him0] at hre1; norm_num at hre1
    linarith [(mul_eq_zero.mp him1).resolve_right him_ne]
  have hζ_im : ζ.im = Real.sqrt 3 / 2 ∨ ζ.im = -(Real.sqrt 3 / 2) := by
    have hns : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by rw [Complex.normSq_apply] at hζ_ns; linarith
    rw [hζ_re] at hns
    have him2 : ζ.im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp him2
  obtain ⟨hgρ'_vt1, hgρ'_2_vt1⟩ := tet_rot3_preserves_tetFinset hgp_fix hζ_re hζ_im
  have hO'_sub : ∀ k' ∈ K', k' (tetVert 0) ∈ tetFinset := by
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have hg_mem : actU g p ∈ O_fin :=
      mem_orbit_finset_iff.mpr ⟨⟨permOfU g, Subgroup.mem_map_of_mem permOfU hg⟩, permOfU_apply g p⟩
    rw [hO_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hg_mem
    have hact : actU (c * g * c⁻¹) (tetVert 0) = actU c (actU g p) := by
      rw [← hc0, actU_mul, actU_mul, ← actU_mul c⁻¹ c p, inv_mul_cancel, actU_one]
    rw [permOfU_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hact]
    rcases hg_mem with h | h | h | h
    · rw [h, hc0]; exact tetVert_mem_tetFinset 0
    · rw [h, hc1]; exact tetVert_mem_tetFinset 1
    · rw [h, ← hgρ_eq, permOfU_apply]
      have : actU c (actU gρ q) = actU gρ' (tetVert 1) := by
        rw [← hc1, actU_mul, actU_mul, ← actU_mul c⁻¹ c q, inv_mul_cancel, actU_one]
      rw [this]; exact hgρ'_vt1
    · rw [h, sq, ← hgρ_eq, Equiv.Perm.mul_apply, permOfU_apply, permOfU_apply]
      have : actU c (actU gρ (actU gρ q)) = actU gρ' (actU gρ' (tetVert 1)) := by
        simp only [← hc1, ← actU_mul]; congr 1; dsimp [gρ']; group
      rw [this]; exact hgρ'_2_vt1
  have hK'_le : K' ≤ isoPlus tetFinset := by
    intro k hk
    rw [mem_isoPlus_iff]
    refine ⟨by rcases hk with ⟨g, -, rfl⟩; exact ⟨g, rfl⟩, fun v hv ↦ ?_⟩
    have htr : ∃ h ∈ K', h (tetVert 0) = v := by
      have hO'_card : (tetFinset.filter (fun x ↦ ∃ k' ∈ K', k' (tetVert 0) = x)).card = 4 := by
        have hsub : (O_fin.image (permOfU c)) ⊆
            tetFinset.filter (fun x ↦ ∃ k' ∈ K', k' (tetVert 0) = x) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rcases mem_orbit_finset_iff.mp hy with ⟨⟨k₀, hk₀⟩, rfl⟩
          rcases hk₀ with ⟨g₀, hg₀, rfl⟩
          have hk' : permOfU (c * g₀ * c⁻¹) ∈ K' := ⟨c * g₀ * c⁻¹, ⟨g₀, hg₀, rfl⟩, rfl⟩
          have heq : permOfU (c * g₀ * c⁻¹) (tetVert 0) =
              permOfU c ((⟨permOfU g₀, Subgroup.mem_map_of_mem _ hg₀⟩ : K) • p) := by
            change permOfU (c * g₀ * c⁻¹) (tetVert 0) = permOfU c (permOfU g₀ p)
            rw [permOfU_apply, permOfU_apply, permOfU_apply, ← hc0, actU_mul, actU_mul,
              ← actU_mul c⁻¹ c p, inv_mul_cancel, actU_one]
          exact Finset.mem_filter.mpr ⟨heq ▸ hO'_sub _ hk', _, hk', heq⟩
        have hle1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective O_fin (permOfU c).injective, hO_card] at hle1
        have hle2 : (tetFinset.filter (fun x ↦ ∃ k' ∈ K', k' (tetVert 0) = x)).card ≤ 4 :=
          (Finset.card_filter_le _ _).trans tetFinset_card.le
        omega
      have heq_f : tetFinset.filter (fun x ↦ ∃ k' ∈ K', k' (tetVert 0) = x) = tetFinset :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hO'_card, tetFinset_card])
      rw [← heq_f] at hv
      exact (Finset.mem_filter.mp hv).2
    rcases htr with ⟨h, hhK', rfl⟩
    exact hO'_sub (k * h) (K'.mul_mem hk hhK')
  have hK'_iso : K' = isoPlus tetFinset :=
    Subgroup.eq_of_le_of_card_ge hK'_le (by rw [hK'_card]; exact hiso_le)
  have hKtet_iso : paperBinaryTetrahedral.map permOfU = isoPlus tetFinset :=
    Subgroup.eq_of_le_of_card_ge hKtet_le (by rw [hKtet_card]; exact hiso_le)
  exact eq_of_map_permOfU_eq hnegG'
    (by rw [paperBinaryTetrahedral_eq_binaryTetrahedralSubgroup]
        exact Quaternion.neg_one_mem_binaryTetrahedralSubgroup)
    (hK'_iso.trans hKtet_iso.symm)

end DihedralAndTetrahedral

end Papers.arxiv_2204_12014
