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
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Classification of Binary Octahedral Subgroups of `Sp(1)`

This module establishes the `(2, 3, 4)` binary octahedral case of Proposition 5.2 in Section
5.1.3 of Chase Bender and Debraj Chakrabarti,
*Polarization identities* (`arXiv:2204.12014`), using the pole-counting, table-order, and
`Iso⁺(V)` machinery from `PolyhedralOrbitCounting`.

## Main declarations

* `Papers.arxiv_2204_12014.classify_octahedral`

## Source correspondence

* `polarization.tex` (`arXiv:2204.12014`):
  - Proposition 5.2 (`\label{prop-quaternions}`, lines 1380–1445) and table (lines 1400–1414).

## Formalization Notes

None.
-/

public section

open scoped Matrix Quaternion RealInnerProductSpace

namespace Papers.arxiv_2204_12014

section OctahedralClassification

private lemma mem_orbit_finset_iff' {K : Subgroup (Equiv.Perm Sphere2)} {p : Sphere2}
    [Fintype (MulAction.orbit K p)] {x : Sphere2} :
    x ∈ (MulAction.orbit K p).toFinset ↔ x ∈ MulAction.orbit K p :=
  Set.mem_toFinset

private noncomputable def octVert : Fin 6 → Sphere2 :=
  ![stdE0, negS stdE0, stdE1, negS stdE1, stdE2, negS stdE2]

private lemma octVert_injective : Function.Injective octVert := fun a b hab ↦ by
  have hxy : (octVert a).1 = (octVert b).1 := congrArg Subtype.val hab
  have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) ↦ f 0) hxy
  have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) ↦ f 1) hxy
  have h2 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) ↦ f 2) hxy
  fin_cases a <;> fin_cases b <;>
    simp [octVert, coe_stdE0, coe_stdE1, coe_stdE2, coe_negS] at h0 h1 h2 ⊢
  all_goals linarith

private noncomputable def octFinset : Finset Sphere2 :=
  Finset.univ.map ⟨octVert, octVert_injective⟩

private lemma octFinset_card : octFinset.card = 6 := by simp [octFinset]

private lemma octVert_mem_octFinset (i : Fin 6) : octVert i ∈ octFinset :=
  Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩

private lemma inner_stdE0_stdE1 : ⟪stdE0.1, stdE1.1⟫ = 0 := by
  rw [coe_stdE0, coe_stdE1, inner_fin3]; simp

private lemma inner_stdE0_stdE2 : ⟪stdE0.1, stdE2.1⟫ = 0 := by
  rw [coe_stdE0, coe_stdE2, inner_fin3]; simp

private lemma actU_paperOmega_stdE0 : actU paperOmega stdE0 = stdE2 := by
  rw [actU_eq_iff]
  ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, coe_stdE0, coe_stdE2] <;> ring

private lemma actU_paperOmega_stdE1 : actU paperOmega stdE1 = stdE0 := by
  rw [actU_eq_iff]
  ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, coe_stdE1, coe_stdE0] <;> ring

private lemma actU_paperOmega_stdE2 : actU paperOmega stdE2 = stdE1 := by
  rw [actU_eq_iff]
  ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, coe_stdE2, coe_stdE1] <;> ring

private lemma actU_paperOctahedralGen_stdE0 : actU paperOctahedralGen stdE0 = negS stdE0 := by
  rw [actU_eq_iff]
  ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, coe_stdE0, coe_negS]

private lemma actU_paperOctahedralGen_stdE1 : actU paperOctahedralGen stdE1 = stdE2 := by
  rw [actU_eq_iff]
  ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, coe_stdE1, coe_stdE2]

private lemma actU_paperOctahedralGen_stdE2 : actU paperOctahedralGen stdE2 = stdE1 := by
  rw [actU_eq_iff]
  ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, coe_stdE2, coe_stdE1]

private lemma paperBinaryOctahedral_isoPlus :
    paperBinaryOctahedral.map permOfU ≤ isoPlus octFinset ∧
      Finite (isoPlus octFinset) ∧ Nat.card (isoPlus octFinset) ≤ 24 := by
  classical
  have hKoct_le : paperBinaryOctahedral.map permOfU ≤ isoPlus octFinset := by
    rw [paperBinaryOctahedral_def, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨g, (rfl | rfl), rfl⟩
    · rw [SetLike.mem_coe, mem_isoPlus_iff]
      refine ⟨⟨paperOmega, rfl⟩, fun v hv ↦ ?_⟩
      simp only [octFinset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and] at hv ⊢
      rcases hv with ⟨i, rfl⟩; fin_cases i
      · exact ⟨4, by rw [permOfU_apply]; exact actU_paperOmega_stdE0.symm⟩
      · exact ⟨5, by
          rw [permOfU_apply]; change negS stdE2 = actU paperOmega (negS stdE0)
          rw [actU_negS, actU_paperOmega_stdE0]⟩
      · exact ⟨0, by rw [permOfU_apply]; exact actU_paperOmega_stdE1.symm⟩
      · exact ⟨1, by
          rw [permOfU_apply]; change negS stdE0 = actU paperOmega (negS stdE1)
          rw [actU_negS, actU_paperOmega_stdE1]⟩
      · exact ⟨2, by rw [permOfU_apply]; exact actU_paperOmega_stdE2.symm⟩
      · exact ⟨3, by
          rw [permOfU_apply]; change negS stdE1 = actU paperOmega (negS stdE2)
          rw [actU_negS, actU_paperOmega_stdE2]⟩
    · rw [SetLike.mem_coe, mem_isoPlus_iff]
      refine ⟨⟨paperOctahedralGen, rfl⟩, fun v hv ↦ ?_⟩
      simp only [octFinset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and] at hv ⊢
      rcases hv with ⟨i, rfl⟩; fin_cases i
      · exact ⟨1, by rw [permOfU_apply]; exact actU_paperOctahedralGen_stdE0.symm⟩
      · exact ⟨0, by
          rw [permOfU_apply]; change stdE0 = actU paperOctahedralGen (negS stdE0)
          rw [actU_negS, actU_paperOctahedralGen_stdE0, negS_invol]⟩
      · exact ⟨4, by rw [permOfU_apply]; exact actU_paperOctahedralGen_stdE1.symm⟩
      · exact ⟨5, by
          rw [permOfU_apply]; change negS stdE2 = actU paperOctahedralGen (negS stdE1)
          rw [actU_negS, actU_paperOctahedralGen_stdE1]⟩
      · exact ⟨2, by rw [permOfU_apply]; exact actU_paperOctahedralGen_stdE2.symm⟩
      · exact ⟨3, by
          rw [permOfU_apply]; change negS stdE1 = actU paperOctahedralGen (negS stdE2)
          rw [actU_negS, actU_paperOctahedralGen_stdE2]⟩
  have hKoct_trans :
      ∀ x ∈ octFinset, ∃ k ∈ paperBinaryOctahedral.map permOfU, k stdE0 = x := by
    intro x hx
    simp only [octFinset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at hx
    rcases hx with ⟨i, rfl⟩
    have hω_mem : paperOmega ∈ paperBinaryOctahedral := by
      rw [paperBinaryOctahedral_def]; exact Subgroup.subset_closure (Set.mem_insert _ _)
    have hs_mem : paperOctahedralGen ∈ paperBinaryOctahedral := by
      rw [paperBinaryOctahedral_def]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    fin_cases i
    · exact ⟨1, one_mem _, rfl⟩
    · exact ⟨permOfU paperOctahedralGen, Subgroup.mem_map_of_mem _ hs_mem,
        by rw [permOfU_apply]; exact actU_paperOctahedralGen_stdE0⟩
    · exact ⟨permOfU (paperOmega * paperOmega),
        Subgroup.mem_map_of_mem _ (mul_mem hω_mem hω_mem), by
          rw [permOfU_apply, actU_mul, actU_paperOmega_stdE0, actU_paperOmega_stdE2]; rfl⟩
    · exact ⟨permOfU (paperOmega * paperOmega * paperOctahedralGen),
        Subgroup.mem_map_of_mem _ (mul_mem (mul_mem hω_mem hω_mem) hs_mem), by
          rw [permOfU_apply, actU_mul, actU_mul, actU_paperOctahedralGen_stdE0, actU_negS,
            actU_paperOmega_stdE0, actU_negS, actU_paperOmega_stdE2]; rfl⟩
    · exact ⟨permOfU paperOmega, Subgroup.mem_map_of_mem _ hω_mem,
        by rw [permOfU_apply]; exact actU_paperOmega_stdE0⟩
    · exact ⟨permOfU (paperOmega * paperOctahedralGen),
        Subgroup.mem_map_of_mem _ (mul_mem hω_mem hs_mem), by
          rw [permOfU_apply, actU_mul, actU_paperOctahedralGen_stdE0, actU_negS,
            actU_paperOmega_stdE0]; rfl⟩
  have hN_card : (octFinset.filter (fun y ↦ ⟪stdE0.1, y.1⟫ = 0)).card = 4 := by
    have hne0 : stdE0.1 ≠ 0 := fun h ↦ by
      have h1 := stdE0.2; rw [h, norm_zero] at h1; norm_num at h1
    have heq : (Finset.univ : Finset (Fin 6)).filter (fun i ↦ ⟪stdE0.1, (octVert i).1⟫ = 0) =
        {2, 3, 4, 5} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases i <;>
        simp [octVert, hne0, inner_stdE0_stdE1, inner_stdE0_stdE2]
    rw [show octFinset.filter (fun y ↦ ⟪stdE0.1, y.1⟫ = 0) =
        ((Finset.univ : Finset (Fin 6)).filter (fun i ↦ ⟪stdE0.1, (octVert i).1⟫ = 0)).map
          ⟨octVert, octVert_injective⟩ from by
      ext y; simp only [octFinset, Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and]
      exact ⟨fun ⟨⟨a, ha⟩, hy⟩ ↦ ⟨a, ha ▸ hy, ha⟩, fun ⟨a, ha, hy⟩ ↦ ⟨⟨a, hy⟩, hy ▸ ha⟩⟩]
    rw [Finset.card_map, heq]; decide
  obtain ⟨hiso_fin, hiso_le⟩ := card_isoPlus_le octFinset hKoct_le stdE0 stdE1
    (octVert_mem_octFinset 0) (octVert_mem_octFinset 2)
    (by rw [inner_stdE0_stdE1]; norm_num) (by rw [inner_stdE0_stdE1]; norm_num) hKoct_trans
  rw [inner_stdE0_stdE1, octFinset_card, hN_card] at hiso_le
  exact ⟨hKoct_le, hiso_fin, hiso_le⟩

private lemma oct_rot4_preserves_octFinset {g : unitary ℍ[ℝ]}
    (hfix : actU g stdE0 = stdE0)
    (hre : (rotComplex stdE0 (g : ℍ[ℝ]) ^ 2).re = 0)
    (him : (rotComplex stdE0 (g : ℍ[ℝ]) ^ 2).im = 1 ∨
      (rotComplex stdE0 (g : ℍ[ℝ]) ^ 2).im = -1) :
    actU g stdE1 ∈ octFinset ∧ actU g (actU g stdE1) ∈ octFinset ∧
      actU g (actU g (actU g stdE1)) ∈ octFinset := by
  have hcross1 : WithLp.toLp 2 (WithLp.ofLp stdE0.1 ⨯₃ WithLp.ofLp stdE1.1) = stdE2.1 := by
    ext i; fin_cases i <;> simp [coe_stdE0, coe_stdE1, coe_stdE2, cross_apply]
  have hcross2 : WithLp.toLp 2 (WithLp.ofLp stdE0.1 ⨯₃ WithLp.ofLp stdE2.1) = -stdE1.1 := by
    ext i; fin_cases i <;> simp [coe_stdE0, coe_stdE1, coe_stdE2, cross_apply]
  rcases him with h | h
  · have h1 : actU g stdE1 = stdE2 := Subtype.ext <| by
      rw [coe_actU, rotateVec_eq_of_actU_eq hfix stdE1.1, hre, h, inner_stdE0_stdE1, hcross1]
      simp
    have h2 : actU g stdE2 = negS stdE1 := Subtype.ext <| by
      rw [coe_actU, rotateVec_eq_of_actU_eq hfix stdE2.1, hre, h, inner_stdE0_stdE2, hcross2,
        coe_negS]
      simp
    have h3 : actU g (negS stdE1) = negS stdE2 := by rw [actU_negS, h1]
    exact ⟨h1 ▸ octVert_mem_octFinset 4, by rw [h1, h2]; exact octVert_mem_octFinset 3,
      by rw [h1, h2, h3]; exact octVert_mem_octFinset 5⟩
  · have h1 : actU g stdE1 = negS stdE2 := Subtype.ext <| by
      rw [coe_actU, rotateVec_eq_of_actU_eq hfix stdE1.1, hre, h, inner_stdE0_stdE1, hcross1,
        coe_negS]
      simp
    have h2 : actU g (negS stdE2) = negS stdE1 := by
      have h2' : actU g stdE2 = stdE1 := Subtype.ext <| by
        rw [coe_actU, rotateVec_eq_of_actU_eq hfix stdE2.1, hre, h, inner_stdE0_stdE2, hcross2]
        simp
      rw [actU_negS, h2']
    have h3 : actU g (negS stdE1) = stdE2 := by rw [actU_negS, h1, negS_invol]
    exact ⟨h1 ▸ octVert_mem_octFinset 5, by rw [h1, h2]; exact octVert_mem_octFinset 3,
      by rw [h1, h2, h3]; exact octVert_mem_octFinset 4⟩

/-- Binary octahedral classification: every finite nonabelian subgroup `G ≤ unitary ℍ[ℝ]`
whose `SO(3)` image `K = G.map permOfU` has order `24` and admits a `6`-element pole orbit with
`4`-element stabilizers on `S²` is conjugate in `unitary ℍ[ℝ]` to `paperBinaryOctahedral`. -/
theorem classify_octahedral (G : Subgroup (unitary ℍ[ℝ])) [Finite G]
    (hnoncomm : ¬ IsMulCommutative G) {p : Sphere2}
    (hK : Nat.card (G.map permOfU) = 24)
    (horb_fin : Finite (MulAction.orbit (G.map permOfU) p))
    (horb : Nat.card (MulAction.orbit (G.map permOfU) p) = 6)
    (hstab : Nat.card (MulAction.stabilizer (G.map permOfU) p) = 4) :
    ∃ c : unitary ℍ[ℝ], G.map (MulAut.conj c).toMonoidHom = paperBinaryOctahedral := by
  classical
  have hnegG : (-1 : unitary ℍ[ℝ]) ∈ G := neg_one_mem_of_even_range G ⟨12, hK⟩
  let K := G.map permOfU
  have _ : Finite K :=
    Finite.of_surjective (permOfU.subgroupMap G) (permOfU.subgroupMap_surjective G)
  have _ : Finite (MulAction.stabilizer K p) := Subgroup.instFiniteSubtypeMem _
  let _ : Fintype (MulAction.stabilizer K p) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbit K p) := Fintype.ofFinite _
  let O_fin : Finset Sphere2 := (MulAction.orbit K p).toFinset
  have hO_card : O_fin.card = 6 := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact horb
  have hp_mem : p ∈ O_fin := mem_orbit_finset_iff'.mpr (MulAction.mem_orbit_self p)
  have hO_inv : ∀ k ∈ K, ∀ x ∈ O_fin, k x ∈ O_fin := fun k hk x hx ↦ by
    rw [mem_orbit_finset_iff'] at hx ⊢; rcases hx with ⟨k₀, hk₀⟩
    exact ⟨⟨k, hk⟩ * k₀, by change k (k₀.1 p) = k x; rw [← hk₀]; rfl⟩
  have hO_sum : ∑ x ∈ O_fin, x.1 = 0 := sum_orbit_eq_zero_of_invariant G hnoncomm O_fin hO_inv
  have hσ_ex : ∃ σ : MulAction.stabilizer K p, σ ^ 2 ≠ 1 := by
    by_contra! hall
    have hlift : ∀ σ : MulAction.stabilizer K p, ∃ g : unitary ℍ[ℝ],
        permOfU g = σ.1.1 ∧ actU g p = p := fun σ ↦ by
      rcases σ.1.2 with ⟨g, -, hgk⟩
      refine ⟨g, hgk, ?_⟩
      have := σ.2; change σ.1.1 p = p at this; rwa [← hgk, permOfU_apply] at this
    choose lift hlift_perm hlift_act using hlift
    let f : MulAction.stabilizer K p → Bool := fun σ ↦
      if (rotComplex p (lift σ : ℍ[ℝ])) ^ 2 = 1 then true else false
    have hsq_one : ∀ σ : MulAction.stabilizer K p,
        ((rotComplex p (lift σ : ℍ[ℝ])) ^ 2) ^ 2 = 1 := fun σ ↦ by
      have hσ2 := hall σ
      have hact2 : actU (lift σ ^ 2) p = p := by
        rw [sq, actU_mul, hlift_act, hlift_act]
      have hperm2 : permOfU (lift σ ^ 2) = 1 := by
        rw [map_pow, hlift_perm]
        exact congrArg (fun x : MulAction.stabilizer K p ↦ x.1.1) hσ2
      have hsq := (rotComplex_sq_eq_iff hact2 (actU_one p)).mpr
        (hperm2.trans (map_one permOfU).symm)
      have hmul : rotComplex p ((lift σ ^ 2 : unitary ℍ[ℝ]) : ℍ[ℝ]) =
          rotComplex p (lift σ : ℍ[ℝ]) ^ 2 := by
        rw [sq, rotComplex_mul (hlift_act σ) (hlift_act σ)]; ring
      have hrot1 : rotComplex p (1 : ℍ[ℝ]) = 1 := by
        rw [rotComplex_def]; apply Complex.ext <;> simp
      rw [hmul, OneMemClass.coe_one, hrot1, one_pow] at hsq
      exact hsq
    have hinj : Function.Injective f := fun σ₁ σ₂ h ↦ by
      have heq : (rotComplex p (lift σ₁ : ℍ[ℝ])) ^ 2 = (rotComplex p (lift σ₂ : ℍ[ℝ])) ^ 2 := by
        dsimp only [f] at h
        rcases sq_eq_one_iff.mp (hsq_one σ₁) with h1 | h1 <;>
          rcases sq_eq_one_iff.mp (hsq_one σ₂) with h2 | h2
        · rw [h1, h2]
        · rw [h1, h2] at h; norm_num at h
        · rw [h1, h2] at h; norm_num at h
        · rw [h1, h2]
      have hp := (rotComplex_sq_eq_iff (hlift_act σ₁) (hlift_act σ₂)).mp heq
      rw [hlift_perm, hlift_perm] at hp
      exact Subtype.ext (Subtype.ext hp)
    have hcard_le := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_bool, ← Nat.card_eq_fintype_card, hstab] at hcard_le
    omega
  obtain ⟨σ, hσ2⟩ := hσ_ex
  have hσ4 : σ ^ 4 = 1 := by rw [← hstab, Nat.card_eq_fintype_card]; exact pow_card_eq_one
  have hσ1 : σ ≠ 1 := fun h1 ↦ hσ2 (by rw [h1, one_pow])
  have hσ_ord : orderOf σ = 4 := by
    have hdvd : orderOf σ ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hσ4
    have hle : orderOf σ ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have h1 : orderOf σ ≠ 1 := fun h ↦ hσ1 (orderOf_eq_one_iff.mp h)
    have h2 : orderOf σ ≠ 2 := fun h ↦ hσ2 (by rw [← h, pow_orderOf_eq_one])
    have h3 : orderOf σ ≠ 3 := fun h ↦ absurd (h ▸ hdvd) (by decide)
    have hpos : 0 < orderOf σ := Nat.pos_of_ne_zero fun h ↦ by
      rw [h, zero_dvd_iff] at hdvd; omega
    omega
  have hσ_fix : ∀ k : ℕ, 0 < k → k < 4 → ∀ x : Sphere2,
      (σ.1.1 ^ k) x = x ↔ x = p ∨ x = negS p := fun k hkpos hklt x ↦ by
    have hkne : σ ^ k ≠ 1 := fun h ↦ by
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h
      rw [hσ_ord] at hdvd; have := Nat.le_of_dvd hkpos hdvd; omega
    rcases σ.1.2 with ⟨g, -, hgk⟩
    have hgne : permOfU (g ^ k) ≠ 1 := fun h1 ↦ hkne <| Subtype.ext <| Subtype.ext <| by
      simpa [← hgk, map_pow] using h1
    obtain ⟨u, hu⟩ := exists_axis_fixedBy_iff (g ^ k) hgne
    have hgp_fix : actU g p = p := by
      have hp' := σ.2; change σ.1.1 p = p at hp'; rwa [← hgk, permOfU_apply] at hp'
    have hgk_fix : actU (g ^ k) p = p := by
      clear hkpos hklt hkne hgne hu u
      induction k with
      | zero => simp [actU_one]
      | succ m ih => rw [pow_succ, actU_mul, hgp_fix, ih]
    have hpu : p = u ∨ p = negS u := (hu p).mp hgk_fix
    have hset : ∀ v, v = u ∨ v = negS u ↔ v = p ∨ v = negS p := fun v ↦ by
      rcases hpu with rfl | rfl
      · rfl
      · simp [negS_invol, or_comm]
    rw [← hgk, ← map_pow, permOfU_apply, hu x, hset x]
  have hnp_mem : negS p ∈ O_fin := by
    by_contra hnp
    let S := O_fin.erase p
    have hS_card : S.card = 5 := by rw [Finset.card_erase_of_mem hp_mem, hO_card]
    let H := Subgroup.zpowers σ
    have hH_card : Nat.card H = 4 := by rw [Nat.card_zpowers, hσ_ord]
    let _ : Fintype H := Fintype.ofFinite H
    let _ : MulAction H S :=
      { smul := fun k x ↦ ⟨k.1.1.1 x.1, by
          have hxO : x.1 ∈ O_fin := Finset.erase_subset _ _ x.2
          have hx_nep : x.1 ≠ p := (Finset.mem_erase.mp x.2).1
          refine Finset.mem_erase.mpr ⟨fun heq ↦ hx_nep ?_, hO_inv _ k.1.1.2 x.1 hxO⟩
          have hp_fix : k.1.1.1 p = p := k.1.2
          exact k.1.1.1.injective (heq.trans hp_fix.symm)⟩
        one_smul := fun _ ↦ Subtype.ext rfl
        mul_smul := fun _ _ _ ↦ Subtype.ext rfl }
    have hfix_empty : ∀ k : H, k ≠ 1 → Fintype.card (MulAction.fixedBy S k) = 0 := fun k hk ↦ by
      rw [Fintype.card_eq_zero_iff]; refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
      rcases Subgroup.mem_zpowers_iff.mp k.2 with ⟨m, hm⟩
      let r : ℕ := (m % 4).toNat
      have hr_lt : r < 4 := by
        have := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 4)
        have := Int.emod_nonneg m (by decide : (4 : ℤ) ≠ 0)
        omega
      have hr_eq : (r : ℤ) = m % 4 := Int.toNat_of_nonneg (Int.emod_nonneg m (by decide))
      have hk_pow : k.1 = σ ^ r := by
        have hdiv : m = 4 * (m / 4) + m % 4 := by omega
        rw [← hm, show σ ^ m = σ ^ (m % 4) by
          conv_lhs => rw [hdiv]
          rw [zpow_add, zpow_mul, show σ ^ (4 : ℤ) = 1 from by simpa using hσ4, one_zpow,
            one_mul], ← hr_eq, zpow_natCast]
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ hk <| Subtype.ext <| by
        simpa [hr0] using hk_pow
      have hxf : (σ.1.1 ^ r) x.1 = x.1 := by
        have hx' := congrArg (fun y : S ↦ y.1) hx
        change k.1.1.1 x.1 = x.1 at hx'
        rwa [hk_pow, show (σ ^ r).1.1 = σ.1.1 ^ r by simp] at hx'
      rcases (hσ_fix r hr_pos hr_lt x.1).mp hxf with hxp | hxp
      · exact (Finset.mem_erase.mp x.2).1 hxp
      · exact hnp (hxp ▸ Finset.erase_subset _ _ x.2)
    have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := H) (X := S)
    have hsum1 : ∑ k : H, Fintype.card (MulAction.fixedBy S k) = 5 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : H)),
        Finset.sum_eq_zero (fun k hk ↦ hfix_empty k (Finset.ne_of_mem_erase hk)), add_zero,
        Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x ↦ by simp)), Fintype.card_coe, hS_card]
    have hH_fcard : Fintype.card H = 4 := by rw [← Nat.card_eq_fintype_card]; exact hH_card
    rw [hsum1, hH_fcard] at hburn
    omega
  let S := (O_fin.erase p).erase (negS p)
  have hS_card : S.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨negS_ne_self p, hnp_mem⟩),
      Finset.card_erase_of_mem hp_mem, hO_card]
  obtain ⟨q, hqS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hqO : q ∈ O_fin := Finset.erase_subset _ _ (Finset.erase_subset _ _ hqS)
  have hqp : q ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hqS).2).1
  have hqn : q ≠ negS p := (Finset.mem_erase.mp hqS).1
  have hq_nfix : ∀ k : ℕ, 0 < k → k < 4 → (σ.1.1 ^ k) q ≠ q := fun k hk1 hk2 h ↦ by
    rcases (hσ_fix k hk1 hk2 q).mp h with h | h <;> tauto
  have h4_diff : ∀ i j : Fin 4, i ≠ j → (σ.1.1 ^ (i : ℕ)) q ≠ (σ.1.1 ^ (j : ℕ)) q := by
    intro i j hij heq
    wlog hlt : (i : ℕ) < j generalizing i j
    · exact this j i hij.symm heq.symm
        (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))
    have hfix : (σ.1.1 ^ ((j : ℕ) - i)) q = q := by
      apply (σ.1.1 ^ (i : ℕ)).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
      exact heq.symm
    exact hq_nfix ((j : ℕ) - i) (Nat.sub_pos_of_lt hlt) (by omega) hfix
  have h4_ne : ∀ k : ℕ, (σ.1.1 ^ k) q ≠ p ∧ (σ.1.1 ^ k) q ≠ negS p := fun k ↦ by
    have hfixp : (σ.1.1 ^ k) p = p := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; exact σ.2
    have hfixnp : (σ.1.1 ^ k) (negS p) = negS p := by
      clear hfixp
      rcases σ.1.2 with ⟨g, -, hgk⟩
      have h1 : actU g p = p := by
        have hp' := σ.2; change σ.1.1 p = p at hp'; rwa [← hgk, permOfU_apply] at hp'
      have h1n : σ.1.1 (negS p) = negS p := by
        rw [← hgk, permOfU_apply, actU_negS, h1]
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h1n]
    exact ⟨fun h ↦ hqp ((σ.1.1 ^ k).injective (h.trans hfixp.symm)),
      fun h ↦ hqn ((σ.1.1 ^ k).injective (h.trans hfixnp.symm))⟩
  have hσq_nep : σ.1.1 q ≠ p := by simpa using (h4_ne 1).1
  have hσq_nen : σ.1.1 q ≠ negS p := by simpa using (h4_ne 1).2
  have h23 : (σ.1.1 ^ 2) q ≠ (σ.1.1 ^ 3) q := by simpa using h4_diff 2 3 (by decide)
  have hO_eq : O_fin = {p, negS p, q, σ.1.1 q, (σ.1.1 ^ 2) q, (σ.1.1 ^ 3) q} := by
    have h4_in : ∀ k : ℕ, (σ.1.1 ^ k) q ∈ O_fin := fun k ↦ by
      induction k with
      | zero => simpa using hqO
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hO_inv σ.1.1 σ.1.2 _ ih
    refine (Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hp_mem
      · exact hnp_mem
      · exact hqO
      · simpa using h4_in 1
      · exact h4_in 2
      · exact h4_in 3
    · rw [Finset.card_insert_of_notMem (by
          simp [(negS_ne_self p).symm, hqp.symm, hσq_nep.symm, (h4_ne 2).1.symm,
            (h4_ne 3).1.symm]),
        Finset.card_insert_of_notMem (by
          simp [hqn.symm, hσq_nen.symm, (h4_ne 2).2.symm, (h4_ne 3).2.symm]),
        Finset.card_insert_of_notMem (by
          simp [show q ≠ σ.1.1 q from by simpa using h4_diff 0 1 (by decide),
            show q ≠ (σ.1.1 ^ 2) q from by simpa using h4_diff 0 2 (by decide),
            show q ≠ (σ.1.1 ^ 3) q from by simpa using h4_diff 0 3 (by decide)]),
        Finset.card_insert_of_notMem (by
          simp [show σ.1.1 q ≠ (σ.1.1 ^ 2) q from by simpa using h4_diff 1 2 (by decide),
            show σ.1.1 q ≠ (σ.1.1 ^ 3) q from by simpa using h4_diff 1 3 (by decide)]),
        Finset.card_pair h23, hO_card]
  rcases σ.1.2 with ⟨gσ, hgσ, hgσ_eq⟩
  have hgσ_fix : actU gσ p = p := by
    have hp' := σ.2; change σ.1.1 p = p at hp'; rwa [← hgσ_eq, permOfU_apply] at hp'
  have hin_pq : ⟪p.1, q.1⟫ = 0 := by
    have hs := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪p.1, v⟫) hO_sum
    rw [hO_eq,
      Finset.sum_insert (by
        simp [(negS_ne_self p).symm, hqp.symm, hσq_nep.symm, (h4_ne 2).1.symm,
          (h4_ne 3).1.symm]),
      Finset.sum_insert (by
        simp [hqn.symm, hσq_nen.symm, (h4_ne 2).2.symm, (h4_ne 3).2.symm]),
      Finset.sum_insert (by
        simp [show q ≠ σ.1.1 q from by simpa using h4_diff 0 1 (by decide),
          show q ≠ (σ.1.1 ^ 2) q from by simpa using h4_diff 0 2 (by decide),
          show q ≠ (σ.1.1 ^ 3) q from by simpa using h4_diff 0 3 (by decide)]),
      Finset.sum_insert (by
        simp [show σ.1.1 q ≠ (σ.1.1 ^ 2) q from by simpa using h4_diff 1 2 (by decide),
          show σ.1.1 q ≠ (σ.1.1 ^ 3) q from by simpa using h4_diff 1 3 (by decide)]),
      Finset.sum_pair h23,
      inner_add_right, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
      coe_negS, inner_neg_right, real_inner_self_eq_norm_sq, p.2, one_pow,
      inner_zero_right] at hs
    have hpow_in : ∀ k : ℕ, ⟪p.1, ((σ.1.1 ^ k) q).1⟫ = ⟪p.1, q.1⟫ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ← hgσ_eq, permOfU_apply]
          nth_rw 1 [← hgσ_fix]; rw [inner_actU, hgσ_eq, ih]
    have h1 : ⟪p.1, (σ.1.1 q).1⟫ = ⟪p.1, q.1⟫ := by simpa using hpow_in 1
    rw [h1, hpow_in 2, hpow_in 3] at hs
    linarith
  obtain ⟨hKoct_le, hiso_fin, hiso_le⟩ := paperBinaryOctahedral_isoPlus
  have _ := hiso_fin
  obtain ⟨c, hc0, hc1⟩ := exists_conj_pair p q stdE0 stdE1
    (hin_pq.trans inner_stdE0_stdE1.symm) (by linarith [hin_pq]) (by linarith [hin_pq])
  refine ⟨c, ?_⟩
  set G' := G.map (MulAut.conj c).toMonoidHom
  set K' := G'.map permOfU
  have hnegG' : (-1 : unitary ℍ[ℝ]) ∈ G' := ⟨-1, hnegG, by simp [MulAut.conj_apply]⟩
  have hK'_card : Nat.card K' = 24 := by
    have heq : K' = K.map (MulAut.conj (permOfU c)).toMonoidHom := by
      ext x; simp only [K', K, G', Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨permOfU g, ⟨g, hg, rfl⟩, by rw [map_mul, map_mul, map_inv]⟩
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨c * g * c⁻¹, ⟨g, hg, rfl⟩, by rw [map_mul, map_mul, map_inv]⟩
    rw [heq, Nat.card_congr (K.equivMapOfInjective (MulAut.conj (permOfU c)).toMonoidHom
      (MulAut.conj (permOfU c)).injective).toEquiv.symm, hK]
  have hKoct_card : Nat.card (paperBinaryOctahedral.map permOfU) = 24 := by
    have hnegO : (-1 : unitary ℍ[ℝ]) ∈ paperBinaryOctahedral := by
      rw [paperBinaryOctahedral_eq_binaryOctahedralSubgroup]
      exact Quaternion.neg_one_mem_binaryOctahedralSubgroup
    have h48 := natCard_eq_two_mul_map_permOfU paperBinaryOctahedral hnegO
    rw [natCard_paperBinaryOctahedral] at h48; omega
  let gσ' := c * gσ * c⁻¹
  have hgσ'_fix : actU gσ' stdE0 = stdE0 := by
    rw [← hc0, actU_mul, actU_mul, ← actU_mul c⁻¹ c p, inv_mul_cancel, actU_one, hgσ_fix]
  have hrot1 : rotComplex stdE0 (1 : ℍ[ℝ]) = 1 := by
    rw [rotComplex_def]; apply Complex.ext <;> simp
  let ζ := (rotComplex stdE0 (gσ' : ℍ[ℝ])) ^ 2
  have hζ_ns : Complex.normSq ζ = 1 := by rw [map_pow, normSq_rotComplex hgσ'_fix, one_pow]
  have hζ2_ne1 : ζ ^ 2 ≠ 1 := fun h1 ↦ hσ2 <| Subtype.ext <| Subtype.ext <| by
    have hact2 : actU (gσ' ^ 2) stdE0 = stdE0 := by rw [sq, actU_mul, hgσ'_fix, hgσ'_fix]
    have hperm2 : permOfU (gσ' ^ 2) = 1 :=
      ((rotComplex_sq_eq_iff hact2 (actU_one stdE0)).mp <| by
        have hmul : rotComplex stdE0 ((gσ' ^ 2 : unitary ℍ[ℝ]) : ℍ[ℝ]) =
            rotComplex stdE0 (gσ' : ℍ[ℝ]) ^ 2 := by
          rw [sq, rotComplex_mul hgσ'_fix hgσ'_fix]; ring
        rw [hmul, show (rotComplex stdE0 (gσ' : ℍ[ℝ]) ^ 2) ^ 2 = ζ ^ 2 by dsimp [ζ],
          OneMemClass.coe_one, hrot1, one_pow]
        exact h1).trans (map_one permOfU)
    have hconj2 : gσ' ^ 2 = c * gσ ^ 2 * c⁻¹ := by dsimp [gσ']; simp [sq, mul_assoc]
    have hp2 : permOfU (gσ ^ 2) = 1 := by
      have h' : permOfU c * permOfU (gσ ^ 2) * (permOfU c)⁻¹ = 1 := by
        simpa [hconj2, map_mul, map_inv] using hperm2
      calc permOfU (gσ ^ 2)
          = (permOfU c)⁻¹ * (permOfU c * permOfU (gσ ^ 2) * (permOfU c)⁻¹) * permOfU c := by
              group
        _ = 1 := by rw [h']; group
    simpa [← hgσ_eq, map_pow] using hp2
  have hζ4_eq1 : ζ ^ 4 = 1 := by
    have h4 : permOfU (gσ ^ 4) = 1 := by
      have := congrArg (fun x : MulAction.stabilizer K p ↦ x.1.1) hσ4
      simpa [← hgσ_eq, map_pow] using this
    have hconj4 : gσ' ^ 4 = c * gσ ^ 4 * c⁻¹ := by
      simp only [gσ', show (4 : ℕ) = 2 + 2 by decide, pow_add, sq]; group
    have h4' : permOfU (gσ' ^ 4) = 1 := by
      rw [hconj4, map_mul, map_mul, map_inv, h4, mul_one, mul_inv_cancel]
    have hfix2 : actU (gσ' ^ 2) stdE0 = stdE0 := by rw [sq, actU_mul, hgσ'_fix, hgσ'_fix]
    have hact4 : actU (gσ' ^ 4) stdE0 = stdE0 := by
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, actU_mul, hfix2, hfix2]
    have hmul4 : rotComplex stdE0 ((gσ' ^ 4 : unitary ℍ[ℝ]) : ℍ[ℝ]) =
        rotComplex stdE0 (gσ' : ℍ[ℝ]) ^ 4 := by
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, rotComplex_mul hfix2 hfix2,
        sq, rotComplex_mul hgσ'_fix hgσ'_fix]; ring
    have hsq := (rotComplex_sq_eq_iff hact4 (actU_one stdE0)).mpr
      (h4'.trans (map_one permOfU).symm)
    rw [hmul4, show (rotComplex stdE0 (gσ' : ℍ[ℝ]) ^ 4) ^ 2 = ζ ^ 4 by dsimp [ζ]; ring,
      OneMemClass.coe_one, hrot1, one_pow] at hsq
    exact hsq
  have hζ2_neg1 : ζ ^ 2 = -1 :=
    (sq_eq_one_iff.mp (by rw [← pow_mul]; exact hζ4_eq1)).resolve_left hζ2_ne1
  have hζ_re : ζ.re = 0 := by
    have hre := congrArg Complex.re hζ2_neg1
    have hns : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by rw [Complex.normSq_apply] at hζ_ns; linarith
    simp [sq, Complex.mul_re] at hre
    nlinarith
  have hζ_im : ζ.im = 1 ∨ ζ.im = -1 := by
    have hns : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by rw [Complex.normSq_apply] at hζ_ns; linarith
    rw [hζ_re] at hns; exact sq_eq_one_iff.mp (by linarith)
  obtain ⟨hgσ'_1, hgσ'_2, hgσ'_3⟩ := oct_rot4_preserves_octFinset hgσ'_fix hζ_re hζ_im
  have hO'_sub : ∀ k' ∈ K', k' stdE0 ∈ octFinset := by
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have hg_mem : actU g p ∈ O_fin :=
      mem_orbit_finset_iff'.mpr
        ⟨⟨permOfU g, Subgroup.mem_map_of_mem permOfU hg⟩, permOfU_apply g p⟩
    rw [hO_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_insert, Finset.mem_singleton] at hg_mem
    have hact : actU (c * g * c⁻¹) stdE0 = actU c (actU g p) := by
      rw [← hc0, actU_mul, actU_mul, ← actU_mul c⁻¹ c p, inv_mul_cancel, actU_one]
    rw [permOfU_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hact]
    rcases hg_mem with h | h | h | h | h | h
    · rw [h, hc0]; exact octVert_mem_octFinset 0
    · rw [h, actU_negS, hc0]; exact octVert_mem_octFinset 1
    · rw [h, hc1]; exact octVert_mem_octFinset 2
    · rw [h, ← hgσ_eq, permOfU_apply]
      have : actU c (actU gσ q) = actU gσ' stdE1 := by
        rw [← hc1, actU_mul, actU_mul, ← actU_mul c⁻¹ c q, inv_mul_cancel, actU_one]
      rw [this]; exact hgσ'_1
    · rw [h, sq, ← hgσ_eq, Equiv.Perm.mul_apply, permOfU_apply, permOfU_apply]
      have : actU c (actU gσ (actU gσ q)) = actU gσ' (actU gσ' stdE1) := by
        simp only [← hc1, ← actU_mul]; congr 1; dsimp [gσ']; group
      rw [this]; exact hgσ'_2
    · rw [h, pow_three, ← hgσ_eq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, permOfU_apply,
        permOfU_apply, permOfU_apply]
      have : actU c (actU gσ (actU gσ (actU gσ q))) =
          actU gσ' (actU gσ' (actU gσ' stdE1)) := by
        simp only [← hc1, ← actU_mul]; congr 1; dsimp [gσ']; group
      rw [this]; exact hgσ'_3
  have hK'_le : K' ≤ isoPlus octFinset := by
    intro k hk
    rw [mem_isoPlus_iff]
    refine ⟨by rcases hk with ⟨g, -, rfl⟩; exact ⟨g, rfl⟩, fun v hv ↦ ?_⟩
    have htr : ∃ h ∈ K', h stdE0 = v := by
      have hO'_card : (octFinset.filter (fun x ↦ ∃ k' ∈ K', k' stdE0 = x)).card = 6 := by
        have hsub : (O_fin.image (permOfU c)) ⊆
            octFinset.filter (fun x ↦ ∃ k' ∈ K', k' stdE0 = x) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rcases mem_orbit_finset_iff'.mp hy with ⟨⟨k₀, hk₀⟩, rfl⟩
          rcases hk₀ with ⟨g₀, hg₀, rfl⟩
          have hk' : permOfU (c * g₀ * c⁻¹) ∈ K' := ⟨c * g₀ * c⁻¹, ⟨g₀, hg₀, rfl⟩, rfl⟩
          have heq : permOfU (c * g₀ * c⁻¹) stdE0 =
              permOfU c ((⟨permOfU g₀, Subgroup.mem_map_of_mem _ hg₀⟩ : K) • p) := by
            change permOfU (c * g₀ * c⁻¹) stdE0 = permOfU c (permOfU g₀ p)
            rw [permOfU_apply, permOfU_apply, permOfU_apply, ← hc0, actU_mul, actU_mul,
              ← actU_mul c⁻¹ c p, inv_mul_cancel, actU_one]
          exact Finset.mem_filter.mpr ⟨heq ▸ hO'_sub _ hk', _, hk', heq⟩
        have hle1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective O_fin (permOfU c).injective, hO_card] at hle1
        have hle2 : (octFinset.filter (fun x ↦ ∃ k' ∈ K', k' stdE0 = x)).card ≤ 6 :=
          (Finset.card_filter_le _ _).trans octFinset_card.le
        omega
      have heq_f : octFinset.filter (fun x ↦ ∃ k' ∈ K', k' stdE0 = x) = octFinset :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hO'_card, octFinset_card])
      rw [← heq_f] at hv
      exact (Finset.mem_filter.mp hv).2
    rcases htr with ⟨h, hhK', rfl⟩
    exact hO'_sub (k * h) (K'.mul_mem hk hhK')
  have hK'_iso : K' = isoPlus octFinset :=
    Subgroup.eq_of_le_of_card_ge hK'_le (by rw [hK'_card]; exact hiso_le)
  have hKoct_iso : paperBinaryOctahedral.map permOfU = isoPlus octFinset :=
    Subgroup.eq_of_le_of_card_ge hKoct_le (by rw [hKoct_card]; exact hiso_le)
  exact eq_of_map_permOfU_eq hnegG'
    (by rw [paperBinaryOctahedral_eq_binaryOctahedralSubgroup]
        exact Quaternion.neg_one_mem_binaryOctahedralSubgroup)
    (hK'_iso.trans hKoct_iso.symm)

end OctahedralClassification

end Papers.arxiv_2204_12014
