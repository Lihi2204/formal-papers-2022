module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Il'inskaya, "Description of the class
   of probability measures on the group ${\mathbb Z}_2^3$ that have a trivial equivalence
   class", arXiv:2212.05325, https://arxiv.org/abs/2212.05325. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05325.Defs
public import Papers.arxiv_2212_05325.SignPatterns
public import Papers.arxiv_2212_05325.Subgroups

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_05325.FourierFamilies
import Papers.arxiv_2212_05325.FourierSystems
import Papers.arxiv_2212_05325.WalshFourier

/-!
# Automorphism Normalization and Coordinate Mass Bridge on $\mathbb{Z}_2^3$

This module provides the `AddEquiv` normalization lemmas on $\mathbb{Z}_2^3$, pushforward
invariance for the subgroup mass conditions (`InU`, `InV`, `InW`, `CondI1`, `CondProjX1Haar`),
and concrete 8-point coordinate characterizations used in the proof of Theorem 4.

## Main declarations

* `exists_addEquiv_H1_K1`, `exists_addEquiv_fix_H1`, `exists_addEquiv_fix_H1_K1_pair`,
  `exists_addEquiv_fix_K1`, `exists_addEquiv_K3_K2`: automorphism normalization on
  $\mathbb{Z}_2^3$.
* `inU_four_iff`, `inV_four_iff`, `inU_subgroup_iff_x0`, `condProjX1Haar_iff_half`,
  `condI1_H1_K1_iff`, `condI1_H1_iff`, `inW_pair_four_iff`: concrete coordinate characterizations.
* `exists_two_subset_x0`, `c_triv_of_two_pair`, `d_triv_of_half`, `d_triv_of_inW`:
  reusable solution-family criteria.

## Source correspondence

* `main.tex`, Sections 2 and 5 (lines 460–532, 984–1002).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

open MeasureTheory

section AddEquivNormalization

private lemma x₀_eq_zero : x₀ = 0 := by rw [x₀_def]; decide

private lemma z2Cube_add_eq_zero_iff (a b : Z2Cube) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = (a + b) + b := (z2Pow_add_cancel_right a b).symm
      _ = 0 + b := by rw [h]
      _ = b := zero_add b
  · rintro rfl; exact z2Pow_add_self a

private noncomputable def mkCubeAddEquiv (v₁ v₂ v₃ : Z2Cube) (hv₁ : v₁ ≠ 0) (hv₂0 : v₂ ≠ 0)
    (hv₂₁ : v₂ ≠ v₁) (hv₃0 : v₃ ≠ 0) (hv₃₁ : v₃ ≠ v₁) (hv₃₂ : v₃ ≠ v₂)
    (hv₃₁₂ : v₃ ≠ v₁ + v₂) : Z2Cube ≃+ Z2Cube := by
  let f : Z2Cube →+ Z2Cube :=
    { toFun := fun x i ↦ x 0 * v₁ i + x 1 * v₂ i + x 2 * v₃ i
      map_zero' := by ext i; simp
      map_add' := fun a b ↦ by ext i; simp only [Pi.add_apply]; ring }
  have hf1 : f x₁ = v₁ := by ext i; fin_cases i <;> simp [f, x₁_def]
  have hf2 : f x₂ = v₂ := by ext i; fin_cases i <;> simp [f, x₂_def]
  have hf3 : f x₃ = v₃ := by ext i; fin_cases i <;> simp [f, x₃_def]
  have hx4 : x₄ = x₁ + x₂ := by rw [x₄_def, x₁_def, x₂_def]; decide
  have hx5 : x₅ = x₁ + x₃ := by rw [x₅_def, x₁_def, x₃_def]; decide
  have hx6 : x₆ = x₂ + x₃ := by rw [x₆_def, x₂_def, x₃_def]; decide
  have hx7 : x₇ = x₁ + x₂ + x₃ := by rw [x₇_def, x₁_def, x₂_def, x₃_def]; decide
  have hf_ker : ∀ z : Z2Cube, f z = 0 → z = 0 := fun z hz ↦ by
    rcases z2Cube_cases z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact x₀_eq_zero
    · exact absurd (hf1 ▸ hz) hv₁
    · exact absurd (hf2 ▸ hz) hv₂0
    · exact absurd (hf3 ▸ hz) hv₃0
    · rw [hx4, f.map_add, hf1, hf2, z2Cube_add_eq_zero_iff] at hz; exact absurd hz.symm hv₂₁
    · rw [hx5, f.map_add, hf1, hf3, z2Cube_add_eq_zero_iff] at hz; exact absurd hz.symm hv₃₁
    · rw [hx6, f.map_add, hf2, hf3, z2Cube_add_eq_zero_iff] at hz; exact absurd hz.symm hv₃₂
    · rw [hx7, f.map_add, f.map_add, hf1, hf2, hf3, z2Cube_add_eq_zero_iff] at hz
      exact absurd hz.symm hv₃₁₂
  have hinj : Function.Injective f := fun a b hab ↦
    (z2Cube_add_eq_zero_iff a b).mp (hf_ker (a + b) (by rw [f.map_add, hab, z2Pow_add_self]))
  exact AddEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

private lemma mkCubeAddEquiv_apply_x₁ (v₁ v₂ v₃ : Z2Cube) (hv₁ : v₁ ≠ 0) (hv₂0 : v₂ ≠ 0)
    (hv₂₁ : v₂ ≠ v₁) (hv₃0 : v₃ ≠ 0) (hv₃₁ : v₃ ≠ v₁) (hv₃₂ : v₃ ≠ v₂)
    (hv₃₁₂ : v₃ ≠ v₁ + v₂) :
    mkCubeAddEquiv v₁ v₂ v₃ hv₁ hv₂0 hv₂₁ hv₃0 hv₃₁ hv₃₂ hv₃₁₂ x₁ = v₁ := by
  ext i; fin_cases i <;> simp [mkCubeAddEquiv, x₁_def]

private lemma mkCubeAddEquiv_apply_x₂ (v₁ v₂ v₃ : Z2Cube) (hv₁ : v₁ ≠ 0) (hv₂0 : v₂ ≠ 0)
    (hv₂₁ : v₂ ≠ v₁) (hv₃0 : v₃ ≠ 0) (hv₃₁ : v₃ ≠ v₁) (hv₃₂ : v₃ ≠ v₂)
    (hv₃₁₂ : v₃ ≠ v₁ + v₂) :
    mkCubeAddEquiv v₁ v₂ v₃ hv₁ hv₂0 hv₂₁ hv₃0 hv₃₁ hv₃₂ hv₃₁₂ x₂ = v₂ := by
  ext i; fin_cases i <;> simp [mkCubeAddEquiv, x₂_def]

private lemma mkCubeAddEquiv_apply_x₃ (v₁ v₂ v₃ : Z2Cube) (hv₁ : v₁ ≠ 0) (hv₂0 : v₂ ≠ 0)
    (hv₂₁ : v₂ ≠ v₁) (hv₃0 : v₃ ≠ 0) (hv₃₁ : v₃ ≠ v₁) (hv₃₂ : v₃ ≠ v₂)
    (hv₃₁₂ : v₃ ≠ v₁ + v₂) :
    mkCubeAddEquiv v₁ v₂ v₃ hv₁ hv₂0 hv₂₁ hv₃0 hv₃₁ hv₃₂ hv₃₁₂ x₃ = v₃ := by
  ext i; fin_cases i <;> simp [mkCubeAddEquiv, x₃_def]

private lemma subgroupCarrier_map_eq (e : Z2Cube ≃+ Z2Cube) (K : AddSubgroup Z2Cube) :
    subgroupCarrier (K.map e.toAddMonoidHom) = (subgroupCarrier K).map e.toEquiv.toEmbedding := by
  ext z
  simp only [mem_subgroupCarrier_iff, Finset.mem_map, Equiv.coe_toEmbedding,
    AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  rfl

private lemma cosetCompl_map_eq (e : Z2Cube ≃+ Z2Cube) (K : AddSubgroup Z2Cube) :
    cosetCompl (K.map e.toAddMonoidHom) = (cosetCompl K).map e.toEquiv.toEmbedding := by
  ext z
  simp only [mem_cosetCompl_iff, Finset.mem_map, Equiv.coe_toEmbedding,
    AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  exact ⟨fun h ↦ ⟨e.symm z, fun hm ↦ h ⟨e.symm z, hm, e.apply_symm_apply z⟩,
      e.apply_symm_apply z⟩,
    fun ⟨w, hw, hwz⟩ ⟨u, hu, huz⟩ ↦ hw (e.injective (hwz.trans huz.symm) ▸ hu)⟩

private lemma addSubgroup_eq_of_carrier_sub_card {A B : AddSubgroup Z2Cube}
    (hcardA : (subgroupCarrier A).card = (subgroupCarrier B).card)
    {S : Finset Z2Cube} (hSA : S ⊆ subgroupCarrier A) (hSB : S ⊆ subgroupCarrier B)
    (hcardS : S.card = (subgroupCarrier B).card) : A = B := by
  have heqA : S = subgroupCarrier A := Finset.eq_of_subset_of_card_le hSA (by omega)
  have heqB : S = subgroupCarrier B := Finset.eq_of_subset_of_card_le hSB (by omega)
  ext x
  have hx : x ∈ subgroupCarrier A ↔ x ∈ subgroupCarrier B := by rw [← heqA, ← heqB]
  simpa using hx

private lemma A1_map_eq_of_mem (e : Z2Cube ≃+ Z2Cube) {H X : AddSubgroup Z2Cube}
    (hH : H ∈ A1) (hX : X ∈ A1) {a : Z2Cube} (ha0 : a ≠ 0)
    (haH : a ∈ H.map e.toAddMonoidHom) (haX : a ∈ X) :
    H.map e.toAddMonoidHom = X := by
  have hcard : (subgroupCarrier (H.map e.toAddMonoidHom)).card = 2 := by
    rw [subgroupCarrier_map_eq, Finset.card_map, (mem_A1_iff_card H).mp hH]
  refine addSubgroup_eq_of_carrier_sub_card (hcard.trans ((mem_A1_iff_card X).mp hX).symm)
    (S := {0, a}) ?_ ?_ (by rw [Finset.card_pair ha0.symm, (mem_A1_iff_card X).mp hX])
  · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_subgroupCarrier_iff]
    rcases hz with rfl | rfl <;> [exact AddSubgroup.zero_mem _; exact haH]
  · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_subgroupCarrier_iff]
    rcases hz with rfl | rfl <;> [exact X.zero_mem; exact haX]

private lemma A2_eq_of_mem {K L : AddSubgroup Z2Cube} (hK : K ∈ A2) (hL : L ∈ A2) {a b : Z2Cube}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) (haK : a ∈ K) (hbK : b ∈ K)
    (haL : a ∈ L) (hbL : b ∈ L) : K = L := by
  have hab0 : 0 ≠ a + b := fun h ↦ hab ((z2Cube_add_eq_zero_iff a b).mp h.symm)
  have ha_ab : a ≠ a + b := fun h ↦ hb0 (by simpa using congrArg (fun z ↦ a + z) h.symm)
  have hb_ab : b ≠ a + b := fun h ↦ ha0 (by simpa using congrArg (fun z ↦ z + b) h.symm)
  have hScard : ({0, a, b, a + b} : Finset Z2Cube).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [ha0.symm, hb0.symm, hab0, hab, ha_ab, hb_ab]
  refine addSubgroup_eq_of_carrier_sub_card
    (((mem_A2_iff_card K).mp hK).trans ((mem_A2_iff_card L).mp hL).symm)
    (S := {0, a, b, a + b}) ?_ ?_ (hScard.trans ((mem_A2_iff_card L).mp hL).symm)
  · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_subgroupCarrier_iff]
    rcases hz with rfl | rfl | rfl | rfl
    · exact K.zero_mem
    · exact haK
    · exact hbK
    · exact K.add_mem haK hbK
  · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_subgroupCarrier_iff]
    rcases hz with rfl | rfl | rfl | rfl
    · exact L.zero_mem
    · exact haL
    · exact hbL
    · exact L.add_mem haL hbL

private lemma map_addEquiv_mem_A2' (e : Z2Cube ≃+ Z2Cube) {K : AddSubgroup Z2Cube} (hK : K ∈ A2) :
    K.map e.toAddMonoidHom ∈ A2 := by
  rw [mem_A2_iff_card, subgroupCarrier_map_eq, Finset.card_map, (mem_A2_iff_card K).mp hK]

private lemma exists_nonzero_pair_A2 {K : AddSubgroup Z2Cube} (hK : K ∈ A2) :
    ∃ v₂ ∈ K, ∃ v₃ ∈ K, v₂ ≠ 0 ∧ v₃ ≠ 0 ∧ v₃ ≠ v₂ := by
  classical
  have h0 : (0 : Z2Cube) ∈ subgroupCarrier K := (mem_subgroupCarrier_iff K 0).mpr K.zero_mem
  have hcard : 1 < ((subgroupCarrier K).erase 0).card := by
    rw [Finset.card_erase_of_mem h0, (mem_A2_iff_card K).mp hK]; omega
  obtain ⟨v₂, hv₂, v₃, hv₃, hne⟩ := Finset.one_lt_card.mp hcard
  exact ⟨v₂, (mem_subgroupCarrier_iff K v₂).mp (Finset.mem_erase.mp hv₂).2,
    v₃, (mem_subgroupCarrier_iff K v₃).mp (Finset.mem_erase.mp hv₃).2,
    (Finset.mem_erase.mp hv₂).1, (Finset.mem_erase.mp hv₃).1, hne.symm⟩

private lemma exists_nonzero_A1 {H : AddSubgroup Z2Cube} (hH : H ∈ A1) :
    ∃ v₁ ∈ H, v₁ ≠ 0 := by
  classical
  have h0 : (0 : Z2Cube) ∈ subgroupCarrier H := (mem_subgroupCarrier_iff H 0).mpr H.zero_mem
  have hpos : 0 < ((subgroupCarrier H).erase 0).card := by
    rw [Finset.card_erase_of_mem h0, (mem_A1_iff_card H).mp hH]; omega
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hpos
  exact ⟨v₁, (mem_subgroupCarrier_iff H v₁).mp (Finset.mem_erase.mp hv₁).2,
    (Finset.mem_erase.mp hv₁).1⟩

private lemma exists_addEquiv_H1_K1_aux {X₁ K : AddSubgroup Z2Cube} (hX₁ : X₁ ∈ A1) (hK : K ∈ A2)
    {v₁ v₂ v₃ : Z2Cube} (hv₁X : v₁ ∈ X₁) (hv₁0 : v₁ ≠ 0) (hv₁K : v₁ ∉ K)
    (hv₂K : v₂ ∈ K) (hv₃K : v₃ ∈ K) (hv₂0 : v₂ ≠ 0) (hv₃0 : v₃ ≠ 0) (hv₃₂ : v₃ ≠ v₂) :
    ∃ e : Z2Cube ≃+ Z2Cube,
      H₁.map e.toAddMonoidHom = X₁ ∧ K₁.map e.toAddMonoidHom = K ∧ e x₂ = v₂ := by
  have hv₂₁ : v₂ ≠ v₁ := fun h ↦ hv₁K (h ▸ hv₂K)
  have hv₃₁ : v₃ ≠ v₁ := fun h ↦ hv₁K (h ▸ hv₃K)
  have hv₃₁₂ : v₃ ≠ v₁ + v₂ := fun h ↦ hv₁K (by
    have heq : v₁ = v₂ + v₃ := by
      calc v₁ = v₁ + (v₂ + v₂) := by rw [z2Pow_add_self, add_zero]
        _ = v₂ + (v₁ + v₂) := by ac_rfl
        _ = v₂ + v₃ := by rw [← h]
    exact heq ▸ K.add_mem hv₂K hv₃K)
  let e := mkCubeAddEquiv v₁ v₂ v₃ hv₁0 hv₂0 hv₂₁ hv₃0 hv₃₁ hv₃₂ hv₃₁₂
  refine ⟨e, ?_, ?_, mkCubeAddEquiv_apply_x₂ ..⟩
  · exact A1_map_eq_of_mem e H₁_mem_A1 hX₁ hv₁0
      ⟨x₁, (mem_H₁_iff x₁).mpr (Or.inr rfl), mkCubeAddEquiv_apply_x₁ ..⟩ hv₁X
  · exact A2_eq_of_mem (map_addEquiv_mem_A2' e K₁_mem_A2) hK hv₂0 hv₃0 hv₃₂.symm
      ⟨x₂, (mem_K₁_iff x₂).mpr (Or.inr (Or.inl rfl)), mkCubeAddEquiv_apply_x₂ ..⟩
      ⟨x₃, (mem_K₁_iff x₃).mpr (Or.inr (Or.inr (Or.inl rfl))), mkCubeAddEquiv_apply_x₃ ..⟩
      hv₂K hv₃K

/-- Normalize any complementary pair `(X₁, K)` with `X₁ ∈ A1`, `K ∈ A2`, `Disjoint X₁ K` to
`(H₁, K₁)` via an automorphism of $\mathbb{Z}_2^3$. -/
theorem exists_addEquiv_H1_K1 {X₁ K : AddSubgroup Z2Cube} (hX₁ : X₁ ∈ A1) (hK : K ∈ A2)
    (hdisj : Disjoint X₁ K) :
    ∃ e : Z2Cube ≃+ Z2Cube,
      H₁.map e.toAddMonoidHom = X₁ ∧ K₁.map e.toAddMonoidHom = K := by
  obtain ⟨v₁, hv₁X, hv₁0⟩ := exists_nonzero_A1 hX₁
  have hv₁K : v₁ ∉ K := fun h ↦ hv₁0 (AddSubgroup.disjoint_def.mp hdisj hv₁X h)
  obtain ⟨v₂, hv₂K, v₃, hv₃K, hv₂0, hv₃0, hv₃₂⟩ := exists_nonzero_pair_A2 hK
  obtain ⟨e, he1, he2, _⟩ :=
    exists_addEquiv_H1_K1_aux hX₁ hK hv₁X hv₁0 hv₁K hv₂K hv₃K hv₂0 hv₃0 hv₃₂
  exact ⟨e, he1, he2⟩

/-- Fix `H₁` and map `K₁` to any `K ∈ A2` disjoint from `H₁`. -/
theorem exists_addEquiv_fix_H1 {K : AddSubgroup Z2Cube} (hK : K ∈ A2)
    (hdisj : Disjoint H₁ K) :
    ∃ e : Z2Cube ≃+ Z2Cube,
      H₁.map e.toAddMonoidHom = H₁ ∧ K₁.map e.toAddMonoidHom = K := by
  have hx₁H : x₁ ∈ H₁ := (mem_H₁_iff x₁).mpr (Or.inr rfl)
  have hx₁0 : x₁ ≠ 0 := by rw [x₁_def]; decide
  have hx₁K : x₁ ∉ K := fun h ↦ hx₁0 (AddSubgroup.disjoint_def.mp hdisj hx₁H h)
  obtain ⟨v₂, hv₂K, v₃, hv₃K, hv₂0, hv₃0, hv₃₂⟩ := exists_nonzero_pair_A2 hK
  obtain ⟨e, he1, he2, _⟩ :=
    exists_addEquiv_H1_K1_aux H₁_mem_A1 hK hx₁H hx₁0 hx₁K hv₂K hv₃K hv₂0 hv₃0 hv₃₂
  exact ⟨e, he1, he2⟩

/-- Fix `H₁` and `K₁` while mapping `x₂` to any `v ∈ {x₂, x₃, x₆}`. -/
theorem exists_addEquiv_fix_H1_K1_pair {v : Z2Cube} (hv : v = x₂ ∨ v = x₃ ∨ v = x₆) :
    ∃ e : Z2Cube ≃+ Z2Cube,
      H₁.map e.toAddMonoidHom = H₁ ∧ K₁.map e.toAddMonoidHom = K₁ ∧ e x₂ = v := by
  have hx₁H : x₁ ∈ H₁ := (mem_H₁_iff x₁).mpr (Or.inr rfl)
  have hx₁K : x₁ ∉ K₁ := by rw [mem_K₁_iff]; decide
  have hx₁0 : x₁ ≠ 0 := by rw [x₁_def]; decide
  have hv_prop : ∃ v₃ : Z2Cube, v ∈ K₁ ∧ v₃ ∈ K₁ ∧ v ≠ 0 ∧ v₃ ≠ 0 ∧ v₃ ≠ v := by
    rcases hv with rfl | rfl | rfl
    · exact ⟨x₃, (mem_K₁_iff x₂).mpr (Or.inr (Or.inl rfl)),
        (mem_K₁_iff x₃).mpr (Or.inr (Or.inr (Or.inl rfl))),
        by rw [x₂_def]; decide, by rw [x₃_def]; decide, by rw [x₂_def, x₃_def]; decide⟩
    · exact ⟨x₂, (mem_K₁_iff x₃).mpr (Or.inr (Or.inr (Or.inl rfl))),
        (mem_K₁_iff x₂).mpr (Or.inr (Or.inl rfl)),
        by rw [x₃_def]; decide, by rw [x₂_def]; decide, by rw [x₂_def, x₃_def]; decide⟩
    · exact ⟨x₃, (mem_K₁_iff x₆).mpr (Or.inr (Or.inr (Or.inr rfl))),
        (mem_K₁_iff x₃).mpr (Or.inr (Or.inr (Or.inl rfl))),
        by rw [x₆_def]; decide, by rw [x₃_def]; decide, by rw [x₃_def, x₆_def]; decide⟩
  obtain ⟨v₃, hvK, hv₃K, hv0, hv₃0, hv₃v⟩ := hv_prop
  exact exists_addEquiv_H1_K1_aux H₁_mem_A1 K₁_mem_A2 hx₁H hx₁0 hx₁K hvK hv₃K hv0 hv₃0 hv₃v

/-- Fix `K₁` and map `H₁` to any `X₁ ∈ A1` disjoint from `K₁`. -/
theorem exists_addEquiv_fix_K1 {X₁ : AddSubgroup Z2Cube} (hX₁ : X₁ ∈ A1)
    (hdisj : Disjoint X₁ K₁) :
    ∃ e : Z2Cube ≃+ Z2Cube,
      H₁.map e.toAddMonoidHom = X₁ ∧ K₁.map e.toAddMonoidHom = K₁ := by
  obtain ⟨v₁, hv₁X, hv₁0⟩ := exists_nonzero_A1 hX₁
  have hv₁K : v₁ ∉ K₁ := fun h ↦ hv₁0 (AddSubgroup.disjoint_def.mp hdisj hv₁X h)
  have hx₂K : x₂ ∈ K₁ := (mem_K₁_iff x₂).mpr (Or.inr (Or.inl rfl))
  have hx₃K : x₃ ∈ K₁ := (mem_K₁_iff x₃).mpr (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨e, he1, he2, _⟩ := exists_addEquiv_H1_K1_aux hX₁ K₁_mem_A2 hv₁X hv₁0 hv₁K
    hx₂K hx₃K (by rw [x₂_def]; decide) (by rw [x₃_def]; decide) (by rw [x₂_def, x₃_def]; decide)
  exact ⟨e, he1, he2⟩

/-- Normalize any pair of distinct subgroups `Kₐ ≠ K_b` in `A2` to `(K₃, K₂)`. -/
theorem exists_addEquiv_K3_K2 {Kₐ K_b : AddSubgroup Z2Cube} (hKₐ : Kₐ ∈ A2) (hK_b : K_b ∈ A2)
    (hne : Kₐ ≠ K_b) :
    ∃ e : Z2Cube ≃+ Z2Cube,
      K₃.map e.toAddMonoidHom = Kₐ ∧ K₂.map e.toAddMonoidHom = K_b := by
  classical
  have hinter : ∃ v₁ ∈ Kₐ, v₁ ∈ K_b ∧ v₁ ≠ 0 := by
    by_contra hno
    push Not at hno
    let f : subgroupCarrier Kₐ × subgroupCarrier K_b → Z2Cube := fun p ↦ p.1.1 + p.2.1
    have hinj : Function.Injective f := by
      rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
      dsimp only [f] at heq
      have hdiff : a₁ + a₂ = b₁ + b₂ := by
        calc a₁ + a₂ = (a₁ + a₂) + (b₁ + b₁) := by rw [z2Pow_add_self, add_zero]
          _ = (a₁ + b₁) + (a₂ + b₁) := by ac_rfl
          _ = (a₂ + b₂) + (a₂ + b₁) := by rw [heq]
          _ = (b₁ + b₂) + (a₂ + a₂) := by ac_rfl
          _ = b₁ + b₂ := by rw [z2Pow_add_self, add_zero]
      have h0 : a₁ + a₂ = 0 := hno (a₁ + a₂)
        (Kₐ.add_mem ((mem_subgroupCarrier_iff Kₐ a₁).mp ha₁)
          ((mem_subgroupCarrier_iff Kₐ a₂).mp ha₂))
        (hdiff ▸ K_b.add_mem ((mem_subgroupCarrier_iff K_b b₁).mp hb₁)
          ((mem_subgroupCarrier_iff K_b b₂).mp hb₂))
      have ha_eq : a₁ = a₂ := (z2Cube_add_eq_zero_iff a₁ a₂).mp h0
      have hb_eq : b₁ = b₂ := (z2Cube_add_eq_zero_iff b₁ b₂).mp (hdiff.symm.trans h0)
      subst ha_eq hb_eq; rfl
    have hcard_prod := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      (mem_A2_iff_card Kₐ).mp hKₐ, (mem_A2_iff_card K_b).mp hK_b] at hcard_prod
    have h8 : Fintype.card Z2Cube = 8 := by decide
    omega
  obtain ⟨v₁, hv₁A, hv₁B, hv₁0⟩ := hinter
  have hpick : ∀ {L : AddSubgroup Z2Cube}, L ∈ A2 → v₁ ∈ L →
      ∃ v ∈ L, v ≠ 0 ∧ v ≠ v₁ := fun {L} hL hvL ↦ by
    have h0 : (0 : Z2Cube) ∈ subgroupCarrier L := (mem_subgroupCarrier_iff L 0).mpr L.zero_mem
    have h1 : v₁ ∈ (subgroupCarrier L).erase 0 :=
      Finset.mem_erase.mpr ⟨hv₁0, (mem_subgroupCarrier_iff L v₁).mpr hvL⟩
    have hpos : 0 < (((subgroupCarrier L).erase 0).erase v₁).card := by
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h0, (mem_A2_iff_card L).mp hL]
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (mem_subgroupCarrier_iff L v).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1, (Finset.mem_erase.mp hv).1⟩
  obtain ⟨v₂, hv₂A, hv₂0, hv₂₁⟩ := hpick hKₐ hv₁A
  obtain ⟨v₃, hv₃B, hv₃0, hv₃₁⟩ := hpick hK_b hv₁B
  have hv₃A : v₃ ∉ Kₐ := fun hv₃A ↦
    hne (A2_eq_of_mem hK_b hKₐ hv₁0 hv₃0 hv₃₁.symm hv₁B hv₃B hv₁A hv₃A).symm
  let e := mkCubeAddEquiv v₁ v₂ v₃ hv₁0 hv₂0 hv₂₁ hv₃0 hv₃₁
    (fun h ↦ hv₃A (h ▸ hv₂A)) (fun h ↦ hv₃A (h ▸ Kₐ.add_mem hv₁A hv₂A))
  refine ⟨e, ?_, ?_⟩
  · exact A2_eq_of_mem (map_addEquiv_mem_A2' e K₃_mem_A2) hKₐ hv₁0 hv₂0 hv₂₁.symm
      ⟨x₁, (mem_K₃_iff x₁).mpr (Or.inr (Or.inl rfl)), mkCubeAddEquiv_apply_x₁ ..⟩
      ⟨x₂, (mem_K₃_iff x₂).mpr (Or.inr (Or.inr (Or.inl rfl))), mkCubeAddEquiv_apply_x₂ ..⟩
      hv₁A hv₂A
  · exact A2_eq_of_mem (map_addEquiv_mem_A2' e K₂_mem_A2) hK_b hv₁0 hv₃0 hv₃₁.symm
      ⟨x₁, (mem_K₂_iff x₁).mpr (Or.inr (Or.inl rfl)), mkCubeAddEquiv_apply_x₁ ..⟩
      ⟨x₃, (mem_K₂_iff x₃).mpr (Or.inr (Or.inr (Or.inl rfl))), mkCubeAddEquiv_apply_x₃ ..⟩
      hv₁B hv₃B

/-- Pushforward of a probability measure along an automorphism is a probability measure. -/
theorem isProbabilityMeasure_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (μ.map e) where
  measure_univ := by
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]

private lemma real_map_addEquiv_singleton (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube) (x : Z2Cube) :
    (μ.map e).real {e x} = μ.real {x} := by
  rw [Measure.real_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.real_def]
  have hpre : (⇑e : Z2Cube → Z2Cube) ⁻¹' {e x} = {x} := by ext z; simp
  rw [hpre]

/-- `maxMass` is invariant under automorphisms of $\mathbb{Z}_2^3$. -/
theorem maxMass_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube) :
    maxMass (μ.map e) = maxMass μ := by
  have hsurj : Function.Surjective cubeElem := fun x ↦ ⟨cubeIndex x, cubeElem_cubeIndex x⟩
  rw [maxMass_def, maxMass_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [mass_def, ← e.apply_symm_apply (cubeElem i), real_map_addEquiv_singleton]
    obtain ⟨j, hj⟩ := hsurj (e.symm (cubeElem i))
    rw [← hj, ← mass_def]
    exact Finset.le_sup' (fun k : Fin 8 ↦ mass μ k) (Finset.mem_univ j)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [mass_def, ← real_map_addEquiv_singleton e μ (cubeElem i)]
    obtain ⟨j, hj⟩ := hsurj (e (cubeElem i))
    rw [← hj, ← mass_def]
    exact Finset.le_sup' (fun k : Fin 8 ↦ mass (μ.map e) k) (Finset.mem_univ j)

/-- Point mass at $0$ is invariant under automorphisms of $\mathbb{Z}_2^3$. -/
theorem mass_zero_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube) :
    mass (μ.map e) 0 = mass μ 0 := by
  have hc0 : cubeElem 0 = (0 : Z2Cube) := by rw [cubeElem_def]; exact x₀_eq_zero
  rw [mass_def, mass_def, hc0]
  conv_lhs => rw [← map_zero e]
  exact real_map_addEquiv_singleton e μ 0

private lemma real_map_addEquiv_set (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (S : Set Z2Cube) :
    (μ.map e).real (⇑e '' S) = μ.real S := by
  rw [Measure.real_def, Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    Set.preimage_image_eq _ e.injective, Measure.real_def]

private lemma real_map_addEquiv_finset (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (E : Finset Z2Cube) :
    (μ.map e).real (E.map e.toEquiv.toEmbedding : Set Z2Cube) = μ.real (E : Set Z2Cube) := by
  rw [Finset.coe_map]; exact real_map_addEquiv_set e μ (E : Set Z2Cube)

private lemma setMaxMass_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (E : Finset Z2Cube) :
    setMaxMass (μ.map e) (E.map e.toEquiv.toEmbedding) = setMaxMass μ E := by
  by_cases hE : E.Nonempty
  · simp only [setMaxMass_def, Finset.map_nonempty, hE, ↓reduceDIte, Finset.sup'_map,
      Function.comp_apply, Equiv.coe_toEmbedding]
    exact Finset.sup'_congr hE rfl fun x _ ↦ real_map_addEquiv_singleton e μ x
  · simp only [setMaxMass_def, Finset.map_nonempty, hE, ↓reduceDIte]

private lemma setMinMass_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (E : Finset Z2Cube) :
    setMinMass (μ.map e) (E.map e.toEquiv.toEmbedding) = setMinMass μ E := by
  by_cases hE : E.Nonempty
  · simp only [setMinMass_def, Finset.map_nonempty, hE, ↓reduceDIte, Finset.inf'_map,
      Function.comp_apply, Equiv.coe_toEmbedding]
    exact Finset.inf'_congr hE rfl fun x _ ↦ real_map_addEquiv_singleton e μ x
  · simp only [setMinMass_def, Finset.map_nonempty, hE, ↓reduceDIte]

/-- `InU` on `subgroupCarrier K` is invariant under `(μ, K) ↦ (μ.map e, K.map e)`. -/
theorem inU_subgroup_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (K : AddSubgroup Z2Cube) :
    InU (μ.map e) (subgroupCarrier (K.map e.toAddMonoidHom)) ↔ InU μ (subgroupCarrier K) := by
  rw [inU_iff, inU_iff, subgroupCarrier_map_eq, setMaxMass_map_addEquiv, real_map_addEquiv_finset]

/-- `InU` on `cosetCompl K` is invariant under `(μ, K) ↦ (μ.map e, K.map e)`. -/
theorem inU_cosetCompl_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (K : AddSubgroup Z2Cube) :
    InU (μ.map e) (cosetCompl (K.map e.toAddMonoidHom)) ↔ InU μ (cosetCompl K) := by
  rw [inU_iff, inU_iff, cosetCompl_map_eq, setMaxMass_map_addEquiv, real_map_addEquiv_finset]

/-- `InV` on `subgroupCarrier K` is invariant under `(μ, K) ↦ (μ.map e, K.map e)`. -/
theorem inV_subgroup_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (K : AddSubgroup Z2Cube) :
    InV (μ.map e) (subgroupCarrier (K.map e.toAddMonoidHom)) ↔ InV μ (subgroupCarrier K) := by
  rw [inV_iff, inV_iff, subgroupCarrier_map_eq, setMinMass_map_addEquiv, real_map_addEquiv_finset]

/-- `InV` on `cosetCompl K` is invariant under `(μ, K) ↦ (μ.map e, K.map e)`. -/
theorem inV_cosetCompl_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (K : AddSubgroup Z2Cube) :
    InV (μ.map e) (cosetCompl (K.map e.toAddMonoidHom)) ↔ InV μ (cosetCompl K) := by
  rw [inV_iff, inV_iff, cosetCompl_map_eq, setMinMass_map_addEquiv, real_map_addEquiv_finset]

/-- `InW` is invariant under `(μ, H, K) ↦ (μ.map e, H.map e, K.map e)`. -/
theorem inW_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (H K : AddSubgroup Z2Cube) :
    InW (μ.map e) (H.map e.toAddMonoidHom) (K.map e.toAddMonoidHom) ↔ InW μ H K := by
  have himg2 : ∀ a b : Z2Cube, (⇑e '' ({a, b} : Set Z2Cube)) = {e a, e b} := fun a b ↦ by
    ext z; simp
  rw [inW_iff, inW_iff]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, hg0, hs⟩
    dsimp only [AddEquiv.coe_toAddMonoidHom] at hg0 hs
    refine ⟨g, hg, fun h ↦ hg0 (by rw [h, map_zero]), fun s hsK hs0 ↦ ?_⟩
    have h1 := hs (e s) ⟨s, hsK, rfl⟩ (fun h ↦ hs0 (e.injective (h.trans (map_zero e).symm)))
    rw [← map_add, ← map_zero e, ← himg2, ← himg2, real_map_addEquiv_set,
      real_map_addEquiv_set] at h1
    exact h1
  · rintro ⟨g, hg, hg0, hs⟩
    refine ⟨e g, ⟨g, hg, rfl⟩, fun h ↦ hg0 (e.injective (h.trans (map_zero e).symm)), ?_⟩
    rintro _ ⟨s, hsK, rfl⟩ hs0
    dsimp only [AddEquiv.coe_toAddMonoidHom]
    have h1 := hs s hsK (fun h ↦ hs0 (by rw [h, map_zero]))
    rw [← map_add, ← map_zero e, ← himg2, ← himg2, real_map_addEquiv_set, real_map_addEquiv_set]
    exact h1

/-- `CondI1` is invariant under `(μ, X₁, X₂) ↦ (μ.map e, X₁.map e, X₂.map e)`. -/
theorem condI1_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (X₁ X₂ : AddSubgroup Z2Cube) :
    CondI1 (μ.map e) (X₁.map e.toAddMonoidHom) (X₂.map e.toAddMonoidHom) ↔ CondI1 μ X₁ X₂ := by
  have hcoset : ∀ y : Z2Cube, (fun x ↦ e y + x) '' ((X₁.map e.toAddMonoidHom : AddSubgroup Z2Cube) :
      Set Z2Cube) = ⇑e '' ((fun x ↦ y + x) '' (X₁ : Set Z2Cube)) := fun y ↦ by
    ext z; simp only [Set.mem_image, SetLike.mem_coe, AddSubgroup.mem_map,
      AddEquiv.coe_toAddMonoidHom]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨y + a, ⟨a, ha, rfl⟩, by rw [map_add, h]⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨e a, ⟨a, ha, rfl⟩, by rw [← map_add, h]⟩⟩
  rw [condI1_iff, condI1_iff]
  constructor
  · intro h y hy
    have h1 := h (e y) ⟨y, hy, rfl⟩
    rwa [hcoset, real_map_addEquiv_set] at h1
  · rintro h _ ⟨y, hy, rfl⟩
    dsimp only [AddEquiv.coe_toAddMonoidHom]
    rw [hcoset, real_map_addEquiv_set]
    exact h y hy

/-- `CondProjX1Haar` is invariant under `(μ, X₁, X₂) ↦ (μ.map e, X₁.map e, X₂.map e)`. -/
theorem condProjX1Haar_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (X₁ X₂ : AddSubgroup Z2Cube) :
    CondProjX1Haar (μ.map e) (X₁.map e.toAddMonoidHom) (X₂.map e.toAddMonoidHom) ↔
      CondProjX1Haar μ X₁ X₂ := by
  have hcoset : ∀ g : Z2Cube, (fun x ↦ e g + x) '' ((X₂.map e.toAddMonoidHom : AddSubgroup Z2Cube) :
      Set Z2Cube) = ⇑e '' ((fun x ↦ g + x) '' (X₂ : Set Z2Cube)) := fun g ↦ by
    ext z; simp only [Set.mem_image, SetLike.mem_coe, AddSubgroup.mem_map,
      AddEquiv.coe_toAddMonoidHom]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨g + a, ⟨a, ha, rfl⟩, by rw [map_add, h]⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨e a, ⟨a, ha, rfl⟩, by rw [← map_add, h]⟩⟩
  rw [condProjX1Haar_iff, condProjX1Haar_iff]
  constructor
  · intro h g hg
    have h1 := h (e g) ⟨g, hg, rfl⟩
    rwa [hcoset, real_map_addEquiv_set] at h1
  · rintro h _ ⟨g, hg, rfl⟩
    dsimp only [AddEquiv.coe_toAddMonoidHom]
    rw [hcoset, real_map_addEquiv_set]
    exact h g hg

/-- Pull back a mapped subgroup equality `H.map e = X` along `e.symm`. -/
theorem symm_map_addEquiv_eq {H X : AddSubgroup Z2Cube} (e : Z2Cube ≃+ Z2Cube)
    (h : H.map e.toAddMonoidHom = X) : X.map e.symm.toAddMonoidHom = H := by
  rw [← h]; ext x; simp

/-- Every `K ∈ A2` is invariant under `∀ K ∈ A2, InU μ K ∨ InU μ (cosetCompl K)`. -/
theorem forall_inU_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube) :
    (∀ K ∈ A2, InU (μ.map e) (subgroupCarrier K) ∨ InU (μ.map e) (cosetCompl K)) ↔
      (∀ K ∈ A2, InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K)) := by
  constructor
  · intro h K hK
    have h1 := h (K.map e.toAddMonoidHom) (map_addEquiv_mem_A2' e hK)
    rwa [inU_subgroup_map_addEquiv, inU_cosetCompl_map_addEquiv] at h1
  · intro h K' hK'
    let K := K'.map e.symm.toAddMonoidHom
    have h1 := h K (map_addEquiv_mem_A2' e.symm hK')
    have hKeq : K.map e.toAddMonoidHom = K' := by ext x; simp [K]
    rw [← hKeq, inU_subgroup_map_addEquiv, inU_cosetCompl_map_addEquiv]
    exact h1

end AddEquivNormalization

section ConcreteMassBridge

/-- Real singleton bound from `maxMass μ = mass μ 0`. -/
theorem real_singleton_le_x0 {μ : Measure Z2Cube} (hmax : maxMass μ = mass μ 0) (x : Z2Cube) :
    μ.real {x} ≤ μ.real {x₀} := by
  have hx : μ.real {x} = mass μ (cubeIndex x) := by rw [mass_def, cubeElem_cubeIndex]
  have h0 : mass μ 0 = μ.real {x₀} := by rw [mass_def, cubeElem_def]
  rw [hx, ← h0, ← hmax, maxMass_def]
  exact Finset.le_sup' (fun i : Fin 8 ↦ mass μ i) (Finset.mem_univ (cubeIndex x))

/-- Total mass equation $a_0 + a_1 + \cdots + a_7 = 1$ for a probability measure on
$\mathbb{Z}_2^3$. -/
theorem real_sum_eight (μ : Measure Z2Cube) [IsProbabilityMeasure μ] :
    μ.real {x₀} + μ.real {x₁} + μ.real {x₂} + μ.real {x₃} +
      μ.real {x₄} + μ.real {x₅} + μ.real {x₆} + μ.real {x₇} = 1 := by
  have h := probReal_univ (μ := μ)
  rw [← Finset.coe_univ, ← sum_measureReal_singleton, sum_z2Cube_eq_sum_fin8,
    Fin.sum_univ_eight] at h
  simpa only [cubeElem_def] using h

/-- Coordinate characterization of `InU` on a 4-element finset. -/
theorem inU_four_iff (μ : Measure Z2Cube) [IsFiniteMeasure μ] {p q r s : Z2Cube}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    InU μ {p, q, r, s} ↔
      let S := μ.real {p} + μ.real {q} + μ.real {r} + μ.real {s}
      S < 2 * μ.real {p} ∨ S < 2 * μ.real {q} ∨ S < 2 * μ.real {r} ∨ S < 2 * μ.real {s} := by
  let E : Finset Z2Cube := {p, q, r, s}
  have hne : E.Nonempty := ⟨p, by simp [E]⟩
  have hsum : μ.real (E : Set Z2Cube) = μ.real {p} + μ.real {q} + μ.real {r} + μ.real {s} := by
    rw [← sum_measureReal_singleton, sum_finset_four _ hpq hpr hps hqr hqs hrs]
  rw [inU_iff, setMaxMass_of_nonempty μ hne, hsum, gt_iff_lt]
  have hdiv : μ.real {p} + μ.real {q} + μ.real {r} + μ.real {s} <
      2 * E.sup' hne (fun x ↦ μ.real {x}) ↔
      (μ.real {p} + μ.real {q} + μ.real {r} + μ.real {s}) / 2 <
        E.sup' hne (fun x ↦ μ.real {x}) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hdiv, Finset.lt_sup'_iff]
  constructor
  · rintro ⟨y, hy, hlt⟩
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
        exact Or.inr (Or.inr (Or.inl (by linarith))) | exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rintro (h | h | h | h)
    · exact ⟨p, by simp [E], by linarith⟩
    · exact ⟨q, by simp [E], by linarith⟩
    · exact ⟨r, by simp [E], by linarith⟩
    · exact ⟨s, by simp [E], by linarith⟩

/-- Coordinate characterization of `InV` on a 4-element finset. -/
theorem inV_four_iff (μ : Measure Z2Cube) [IsFiniteMeasure μ] {p q r s : Z2Cube}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    InV μ {p, q, r, s} ↔
      let S := μ.real {p} + μ.real {q} + μ.real {r} + μ.real {s}
      1 / 2 + 2 * μ.real {p} < S ∨ 1 / 2 + 2 * μ.real {q} < S ∨
        1 / 2 + 2 * μ.real {r} < S ∨ 1 / 2 + 2 * μ.real {s} < S := by
  let E : Finset Z2Cube := {p, q, r, s}
  have hne : E.Nonempty := ⟨p, by simp [E]⟩
  have hsum : μ.real (E : Set Z2Cube) = μ.real {p} + μ.real {q} + μ.real {r} + μ.real {s} := by
    rw [← sum_measureReal_singleton, sum_finset_four _ hpq hpr hps hqr hqs hrs]
  rw [inV_iff, setMinMass_of_nonempty μ hne, hsum]
  have hdiv : 1 / 2 + 2 * E.inf' hne (fun x ↦ μ.real {x}) <
      μ.real {p} + μ.real {q} + μ.real {r} + μ.real {s} ↔
      E.inf' hne (fun x ↦ μ.real {x}) <
        (μ.real {p} + μ.real {q} + μ.real {r} + μ.real {s} - 1 / 2) / 2 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hdiv, Finset.inf'_lt_iff]
  constructor
  · rintro ⟨y, hy, hlt⟩
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
        exact Or.inr (Or.inr (Or.inl (by linarith))) | exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rintro (h | h | h | h)
    · exact ⟨p, by simp [E], by linarith⟩
    · exact ⟨q, by simp [E], by linarith⟩
    · exact ⟨r, by simp [E], by linarith⟩
    · exact ⟨s, by simp [E], by linarith⟩

/-- Under $a_{\max} = a_0$, `InU μ (subgroupCarrier K)` simplifies to $\mu(K) < 2 a_0$. -/
theorem inU_subgroup_iff_x0 (μ : Measure Z2Cube) (hmax : maxMass μ = mass μ 0)
    {K : AddSubgroup Z2Cube} :
    InU μ (subgroupCarrier K) ↔ μ.real (subgroupCarrier K : Set Z2Cube) < 2 * μ.real {x₀} := by
  have hx₀K : x₀ ∈ subgroupCarrier K :=
    (mem_subgroupCarrier_iff K x₀).mpr (x₀_eq_zero ▸ K.zero_mem)
  have hne : (subgroupCarrier K).Nonempty := ⟨x₀, hx₀K⟩
  have hsetmax : setMaxMass μ (subgroupCarrier K) = μ.real {x₀} := by
    rw [setMaxMass_of_nonempty μ hne]
    exact le_antisymm (Finset.sup'_le hne _ fun y _ ↦ real_singleton_le_x0 hmax y)
      (Finset.le_sup' (fun x ↦ μ.real {x}) hx₀K)
  rw [inU_iff, hsetmax, gt_iff_lt]

private lemma mem_A1_pair_cases {H : AddSubgroup Z2Cube} (hH : H ∈ A1) {g₀ : Z2Cube}
    (hg₀H : g₀ ∈ H) (hg₀0 : g₀ ≠ 0) : ∀ x ∈ H, x = 0 ∨ x = g₀ := fun x hx ↦ by
  classical
  by_contra hnot
  have hsub : ({x, 0, g₀} : Finset Z2Cube) ⊆ subgroupCarrier H := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_subgroupCarrier_iff]
    rcases hw with rfl | rfl | rfl <;> [exact hx; exact H.zero_mem; exact hg₀H]
  have hcard3 : ({x, 0, g₀} : Finset Z2Cube).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hg₀0.symm]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hnot
  have hle := Finset.card_le_card hsub
  rw [hcard3, (mem_A1_iff_card H).mp hH] at hle; omega

/-- `CondProjX1Haar μ X₁ K` is equivalent to $\mu(K) = 1/2$ for any complementary pair. -/
theorem condProjX1Haar_iff_half (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    {X₁ K : AddSubgroup Z2Cube} (hX₁ : X₁ ∈ A1) (hK : K ∈ A2) (hdisj : Disjoint X₁ K) :
    CondProjX1Haar μ X₁ K ↔ μ.real (subgroupCarrier K : Set Z2Cube) = 1 / 2 := by
  obtain ⟨g₀, hg₀X, hg₀0⟩ := exists_nonzero_A1 hX₁
  have hg₀K : g₀ ∉ K := fun h ↦ hg₀0 (AddSubgroup.disjoint_def.mp hdisj hg₀X h)
  have hcarK : (K : Set Z2Cube) = (subgroupCarrier K : Set Z2Cube) := by
    ext x; simp [mem_subgroupCarrier_iff]
  have hcoset : (fun x ↦ g₀ + x) '' (K : Set Z2Cube) = (cosetCompl K : Set Z2Cube) := by
    rw [hcarK, ← Finset.coe_image, cosetCompl_eq_image hK hg₀K]
  have htot := sum_subgroupCarrier_add_cosetCompl μ K
  have hx0_img : (fun x ↦ (0 : Z2Cube) + x) '' (K : Set Z2Cube) =
      (subgroupCarrier K : Set Z2Cube) := by rw [← hcarK]; ext x; simp
  have hX₁_cases := mem_A1_pair_cases hX₁ hg₀X hg₀0
  rw [condProjX1Haar_iff]
  constructor
  · intro h; have h0 := h 0 X₁.zero_mem; rwa [hx0_img] at h0
  · intro hK_half g hg
    rcases hX₁_cases g hg with rfl | rfl <;> [rwa [hx0_img]; (rw [hcoset]; linarith)]

/-- Explicit coordinate characterization of `CondI1 μ H₁ K₁`. -/
theorem condI1_H1_K1_iff (μ : Measure Z2Cube) [IsFiniteMeasure μ] :
    CondI1 μ H₁ K₁ ↔
      μ.real {x₀} + μ.real {x₁} = 1 / 4 ∧ μ.real {x₂} + μ.real {x₄} = 1 / 4 ∧
        μ.real {x₃} + μ.real {x₅} = 1 / 4 ∧ μ.real {x₆} + μ.real {x₇} = 1 / 4 := by
  have hH1 : (H₁ : Set Z2Cube) = ({x₀, x₁} : Finset Z2Cube) := by
    ext x; rw [Finset.mem_coe, ← subgroupCarrier_H₁, mem_subgroupCarrier_iff, SetLike.mem_coe]
  have h2 : ∀ (y a b : Z2Cube), ({x₀, x₁} : Finset Z2Cube).image (fun x ↦ y + x) = {a, b} →
      a ≠ b → μ.real ((fun x ↦ y + x) '' (H₁ : Set Z2Cube)) = μ.real {a} + μ.real {b} := by
    intro y a b himg hab
    rw [hH1, ← Finset.coe_image, himg, ← sum_measureReal_singleton, sum_finset_two _ hab]
  rw [condI1_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := h x₀ ((mem_K₁_iff x₀).mpr (Or.inl rfl))
      rwa [h2 x₀ x₀ x₁ (by decide) (by decide)] at h0
    · have h0 := h x₂ ((mem_K₁_iff x₂).mpr (Or.inr (Or.inl rfl)))
      rwa [h2 x₂ x₂ x₄ (by decide) (by decide)] at h0
    · have h0 := h x₃ ((mem_K₁_iff x₃).mpr (Or.inr (Or.inr (Or.inl rfl))))
      rwa [h2 x₃ x₃ x₅ (by decide) (by decide)] at h0
    · have h0 := h x₆ ((mem_K₁_iff x₆).mpr (Or.inr (Or.inr (Or.inr rfl))))
      rwa [h2 x₆ x₆ x₇ (by decide) (by decide)] at h0
  · rintro ⟨h01, h24, h35, h67⟩ y hy
    rw [mem_K₁_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rwa [h2 x₀ x₀ x₁ (by decide) (by decide)]
    · rwa [h2 x₂ x₂ x₄ (by decide) (by decide)]
    · rwa [h2 x₃ x₃ x₅ (by decide) (by decide)]
    · rwa [h2 x₆ x₆ x₇ (by decide) (by decide)]

/-- `CondI1 μ H₁ K` agrees for every `K ∈ A2` disjoint from `H₁`. -/
theorem condI1_H1_iff (μ : Measure Z2Cube) [IsFiniteMeasure μ] {K : AddSubgroup Z2Cube}
    (hK : K ∈ A2) (hdisj : Disjoint H₁ K) : CondI1 μ H₁ K ↔ CondI1 μ H₁ K₁ := by
  have hx1_not : x₁ ∉ K := fun h ↦
    absurd (AddSubgroup.disjoint_def.mp hdisj ((mem_H₁_iff x₁).mpr (Or.inr rfl)) h) (by decide)
  have hH1 : (H₁ : Set Z2Cube) = ({x₀, x₁} : Finset Z2Cube) := by
    ext x; rw [Finset.mem_coe, ← subgroupCarrier_H₁, mem_subgroupCarrier_iff, SetLike.mem_coe]
  have h2 : ∀ (y a b : Z2Cube), ({x₀, x₁} : Finset Z2Cube).image (fun x ↦ y + x) = {a, b} →
      a ≠ b → μ.real ((fun x ↦ y + x) '' (H₁ : Set Z2Cube)) = μ.real {a} + μ.real {b} := by
    intro y a b himg hab
    rw [hH1, ← Finset.coe_image, himg, ← sum_measureReal_singleton, sum_finset_two _ hab]
  rw [condI1_H1_K1_iff]
  rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (condI1_H1_K1_iff μ)
  · exact absurd ((mem_K₂_iff x₁).mpr (Or.inr (Or.inl rfl))) hx1_not
  · exact absurd ((mem_K₃_iff x₁).mpr (Or.inr (Or.inl rfl))) hx1_not
  · exact absurd ((mem_K₄_iff x₁).mpr (Or.inr (Or.inl rfl))) hx1_not
  · rw [condI1_iff]; refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h0, h24, h35, h67⟩ y hy ↦ ?_⟩
    · have hh := h x₀ ((mem_K₅_iff x₀).mpr (Or.inl rfl))
      rwa [h2 x₀ x₀ x₁ (by decide) (by decide)] at hh
    · have hh := h x₄ ((mem_K₅_iff x₄).mpr (Or.inr (Or.inr (Or.inl rfl))))
      rw [h2 x₄ x₄ x₂ (by decide) (by decide)] at hh; linarith
    · have hh := h x₃ ((mem_K₅_iff x₃).mpr (Or.inr (Or.inl rfl)))
      rwa [h2 x₃ x₃ x₅ (by decide) (by decide)] at hh
    · have hh := h x₇ ((mem_K₅_iff x₇).mpr (Or.inr (Or.inr (Or.inr rfl))))
      rw [h2 x₇ x₇ x₆ (by decide) (by decide)] at hh; linarith
    · rw [mem_K₅_iff] at hy; rcases hy with rfl | rfl | rfl | rfl
      · rw [h2 x₀ x₀ x₁ (by decide) (by decide), h0]
      · rw [h2 x₃ x₃ x₅ (by decide) (by decide), h35]
      · rw [h2 x₄ x₄ x₂ (by decide) (by decide)]; linarith
      · rw [h2 x₇ x₇ x₆ (by decide) (by decide)]; linarith
  · rw [condI1_iff]; refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h0, h24, h35, h67⟩ y hy ↦ ?_⟩
    · have hh := h x₀ ((mem_K₆_iff x₀).mpr (Or.inl rfl))
      rwa [h2 x₀ x₀ x₁ (by decide) (by decide)] at hh
    · have hh := h x₂ ((mem_K₆_iff x₂).mpr (Or.inr (Or.inl rfl)))
      rwa [h2 x₂ x₂ x₄ (by decide) (by decide)] at hh
    · have hh := h x₅ ((mem_K₆_iff x₅).mpr (Or.inr (Or.inr (Or.inl rfl))))
      rw [h2 x₅ x₅ x₃ (by decide) (by decide)] at hh; linarith
    · have hh := h x₇ ((mem_K₆_iff x₇).mpr (Or.inr (Or.inr (Or.inr rfl))))
      rw [h2 x₇ x₇ x₆ (by decide) (by decide)] at hh; linarith
    · rw [mem_K₆_iff] at hy; rcases hy with rfl | rfl | rfl | rfl
      · rw [h2 x₀ x₀ x₁ (by decide) (by decide), h0]
      · rw [h2 x₂ x₂ x₄ (by decide) (by decide), h24]
      · rw [h2 x₅ x₅ x₃ (by decide) (by decide)]; linarith
      · rw [h2 x₇ x₇ x₆ (by decide) (by decide)]; linarith
  · rw [condI1_iff]; refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h0, h24, h35, h67⟩ y hy ↦ ?_⟩
    · have hh := h x₀ ((mem_K₇_iff x₀).mpr (Or.inl rfl))
      rwa [h2 x₀ x₀ x₁ (by decide) (by decide)] at hh
    · have hh := h x₄ ((mem_K₇_iff x₄).mpr (Or.inr (Or.inl rfl)))
      rw [h2 x₄ x₄ x₂ (by decide) (by decide)] at hh; linarith
    · have hh := h x₅ ((mem_K₇_iff x₅).mpr (Or.inr (Or.inr (Or.inl rfl))))
      rw [h2 x₅ x₅ x₃ (by decide) (by decide)] at hh; linarith
    · have hh := h x₆ ((mem_K₇_iff x₆).mpr (Or.inr (Or.inr (Or.inr rfl))))
      rwa [h2 x₆ x₆ x₇ (by decide) (by decide)] at hh
    · rw [mem_K₇_iff] at hy; rcases hy with rfl | rfl | rfl | rfl
      · rw [h2 x₀ x₀ x₁ (by decide) (by decide), h0]
      · rw [h2 x₄ x₄ x₂ (by decide) (by decide)]; linarith
      · rw [h2 x₅ x₅ x₃ (by decide) (by decide)]; linarith
      · rw [h2 x₆ x₆ x₇ (by decide) (by decide), h67]

/-- Disjointness of a two-element subgroup `{x₀, g}` from `K` when `g ∉ K`. -/
theorem disjoint_of_mem_iff_not_mem {g : Z2Cube} {H K : AddSubgroup Z2Cube}
    (hH : ∀ x : Z2Cube, x ∈ H ↔ x = x₀ ∨ x = g) (hgK : g ∉ K) : Disjoint H K := by
  rw [AddSubgroup.disjoint_def]
  intro x hxH hxK
  rcases (hH x).mp hxH with rfl | rfl <;> [exact x₀_eq_zero; exact absurd hxK hgK]

/-- For `H ∈ A1` and `K ∈ A2`, `¬(H ≤ K)` is equivalent to `Disjoint H K`. -/
theorem not_le_iff_disjoint_A1_A2 {H : AddSubgroup Z2Cube} (K : AddSubgroup Z2Cube)
    (hH : H ∈ A1) :
    ¬(H ≤ K) ↔ Disjoint H K := by
  obtain ⟨g, hgH, hg0⟩ := exists_nonzero_A1 hH
  have hsub := mem_A1_pair_cases hH hgH hg0
  constructor
  · intro hnle
    have hgK : g ∉ K := fun hgK ↦ hnle fun x hx ↦ by
      rcases hsub x hx with rfl | rfl <;> [exact K.zero_mem; exact hgK]
    rw [AddSubgroup.disjoint_def]
    intro x hxH hxK
    rcases hsub x hxH with rfl | rfl <;> [rfl; exact absurd hxK hgK]
  · intro hdisj hle
    exact hg0 (AddSubgroup.disjoint_def.mp hdisj hgH (hle hgH))

/-- Every `K ∈ A2` admits a complementary subgroup `H ∈ A1` with `Disjoint H K`. -/
theorem exists_A1_disjoint {K : AddSubgroup Z2Cube} (hK : K ∈ A2) :
    ∃ H ∈ A1, Disjoint H K := by
  rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨H₁, H₁_mem_A1, disjoint_H1_K1⟩
  · exact ⟨H₂, H₂_mem_A1, disjoint_of_mem_iff_not_mem mem_H₂_iff (by rw [mem_K₂_iff]; decide)⟩
  · exact ⟨H₃, H₃_mem_A1, disjoint_of_mem_iff_not_mem mem_H₃_iff (by rw [mem_K₃_iff]; decide)⟩
  · exact ⟨H₂, H₂_mem_A1, disjoint_of_mem_iff_not_mem mem_H₂_iff (by rw [mem_K₄_iff]; decide)⟩
  · exact ⟨H₁, H₁_mem_A1, disjoint_of_mem_iff_not_mem mem_H₁_iff (by rw [mem_K₅_iff]; decide)⟩
  · exact ⟨H₁, H₁_mem_A1, disjoint_of_mem_iff_not_mem mem_H₁_iff (by rw [mem_K₆_iff]; decide)⟩
  · exact ⟨H₁, H₁_mem_A1, disjoint_of_mem_iff_not_mem mem_H₁_iff (by rw [mem_K₇_iff]; decide)⟩

/-- Real measure of a subgroup carrier `K` from its four distinct elements. -/
theorem real_subgroupCarrier_four (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    {K : AddSubgroup Z2Cube} {a b c d : Z2Cube}
    (hcar : subgroupCarrier K = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    μ.real (subgroupCarrier K : Set Z2Cube) =
      μ.real {a} + μ.real {b} + μ.real {c} + μ.real {d} := by
  rw [← sum_measureReal_singleton, hcar, sum_finset_four _ hab hac had hbc hbd hcd]

/-- Real measure of a coset complement `cosetCompl K` from its four distinct elements. -/
theorem real_cosetCompl_four (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    {K : AddSubgroup Z2Cube} {a b c d : Z2Cube}
    (hcar : cosetCompl K = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    μ.real (cosetCompl K : Set Z2Cube) =
      μ.real {a} + μ.real {b} + μ.real {c} + μ.real {d} := by
  rw [← sum_measureReal_singleton, hcar, sum_finset_four _ hab hac had hbc hbd hcd]

/-- Coordinate characterization of `InW μ H K` for `H = {x₀, g}` and
`subgroupCarrier K = {x₀, s₁, s₂, s₃}`. -/
theorem inW_pair_four_iff (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    {g : Z2Cube} {H K : AddSubgroup Z2Cube}
    (hH : ∀ x : Z2Cube, x ∈ H ↔ x = x₀ ∨ x = g) (hg0 : g ≠ x₀) (hgK : g ∉ K)
    {s₁ s₂ s₃ : Z2Cube} (hK : subgroupCarrier K = {x₀, s₁, s₂, s₃}) :
    InW μ H K ↔
      μ.real {x₀} + μ.real {g + s₁} = μ.real {g} + μ.real {s₁} ∧
      μ.real {x₀} + μ.real {g + s₂} = μ.real {g} + μ.real {s₂} ∧
      μ.real {x₀} + μ.real {g + s₃} = μ.real {g} + μ.real {s₃} := by
  have hx0_zero : (0 : Z2Cube) = x₀ := x₀_eq_zero.symm
  have hg_ne0 : g ≠ 0 := by rwa [hx0_zero]
  have hpair : ∀ s ∈ K, s ≠ 0 → (0 : Z2Cube) ≠ g + s ∧ g ≠ s := fun s hs _ ↦
    ⟨fun h ↦ hgK ((by
      calc g = (0 : Z2Cube) + g := (zero_add g).symm
        _ = (g + s) + g := by rw [← h]
        _ = s := by rw [add_comm g s, z2Pow_add_cancel_right] : g = s) ▸ hs),
     fun h ↦ hgK (h ▸ hs)⟩
  have hK_mem : ∀ x : Z2Cube, x ∈ K ↔ x = x₀ ∨ x = s₁ ∨ x = s₂ ∨ x = s₃ := fun x ↦ by
    simpa [mem_subgroupCarrier_iff] using Finset.ext_iff.mp hK x
  have hpair_meas :
      ∀ a b : Z2Cube, a ≠ b → μ.real ({a, b} : Set Z2Cube) = μ.real {a} + μ.real {b} :=
    fun a b hab ↦ by
      have hc : (({a, b} : Finset Z2Cube) : Set Z2Cube) = {a, b} := by simp
      rw [← hc, ← sum_measureReal_singleton, sum_finset_two _ hab]
  rw [inW_iff]
  constructor
  · rintro ⟨g', hg'H, hg'0, hW⟩
    rcases ((hH g').mp hg'H).resolve_left (fun h ↦ hg'0 (h.trans hx0_zero.symm)) with rfl
    have step : ∀ s ∈ K, μ.real {x₀} + μ.real {g' + s} = μ.real {g'} + μ.real {s} := by
      intro s hsK
      by_cases hs0 : s = 0
      · rw [hs0, add_zero, hx0_zero, add_comm]
      · have h1 := hW s hsK hs0; have hp := hpair s hsK hs0
        rwa [hpair_meas _ _ hp.1, hpair_meas _ _ hp.2, hx0_zero] at h1
    exact ⟨step s₁ ((hK_mem s₁).mpr (Or.inr (Or.inl rfl))),
      step s₂ ((hK_mem s₂).mpr (Or.inr (Or.inr (Or.inl rfl)))),
      step s₃ ((hK_mem s₃).mpr (Or.inr (Or.inr (Or.inr rfl))))⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨g, (hH g).mpr (Or.inr rfl), hg_ne0, fun s hsK hs0 ↦ ?_⟩
    have hp := hpair s hsK hs0
    rw [hpair_meas _ _ hp.1, hpair_meas _ _ hp.2, hx0_zero]
    rcases (hK_mem s).mp hsK with rfl | rfl | rfl | rfl
    · exact absurd hx0_zero.symm hs0
    · exact h1
    · exact h2
    · exact h3

/-- Normalize any 2-point subset `E ⊆ K` satisfying a coset-balance condition into `{x₀, v}`
with `v ∈ K \ {x₀}`. -/
theorem exists_two_subset_x0 (μ : Measure Z2Cube) {H K : AddSubgroup Z2Cube}
    (hK_card : (subgroupCarrier K).card = 4)
    (E : Finset Z2Cube) (hEK : ∀ x ∈ E, x ∈ K) (hE_card : E.card = 2)
    (hE_eq : ∀ g ∈ H, μ.real (E.image (fun x ↦ g + x) : Set Z2Cube) =
      μ.real ((subgroupCarrier K \ E).image (fun x ↦ g + x) : Set Z2Cube)) :
    ∃ v ∈ subgroupCarrier K, v ≠ x₀ ∧
      (∀ g ∈ H, μ.real (({x₀, v} : Finset Z2Cube).image (fun x ↦ g + x) : Set Z2Cube) =
        μ.real ((subgroupCarrier K \ {x₀, v}).image (fun x ↦ g + x) : Set Z2Cube)) := by
  classical
  have hE_sub : E ⊆ subgroupCarrier K := fun x hx ↦ (mem_subgroupCarrier_iff K x).mpr (hEK x hx)
  have hx0K : x₀ ∈ subgroupCarrier K :=
    (mem_subgroupCarrier_iff K x₀).mpr (x₀_eq_zero ▸ K.zero_mem)
  let E' : Finset Z2Cube := if x₀ ∈ E then E else subgroupCarrier K \ E
  have hx0E' : x₀ ∈ E' := by
    dsimp only [E']; split_ifs with h0 <;> [exact h0; exact Finset.mem_sdiff.mpr ⟨hx0K, h0⟩]
  have hE'_card : E'.card = 2 := by
    dsimp only [E']; split_ifs
    · exact hE_card
    · rw [Finset.card_sdiff_of_subset hE_sub, hK_card, hE_card]
  have hE'_sub : E' ⊆ subgroupCarrier K := by
    dsimp only [E']; split_ifs <;> [exact hE_sub; exact Finset.sdiff_subset]
  have hE'_eq : ∀ g ∈ H, μ.real (E'.image (fun x ↦ g + x) : Set Z2Cube) =
      μ.real ((subgroupCarrier K \ E').image (fun x ↦ g + x) : Set Z2Cube) := fun g hg ↦ by
    dsimp only [E']; split_ifs
    · exact hE_eq g hg
    · rw [Finset.sdiff_sdiff_eq_self hE_sub]; exact (hE_eq g hg).symm
  rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx0E', hE'_card]) with ⟨v, hv⟩
  have hv_mem : v ∈ E'.erase x₀ := hv ▸ Finset.mem_singleton_self v
  have hpair : E' = {x₀, v} := by rw [← Finset.insert_erase hx0E', hv, Finset.insert_eq]
  rw [hpair] at hE'_eq
  exact ⟨v, hE'_sub (Finset.mem_of_mem_erase hv_mem), (Finset.mem_erase.mp hv_mem).1, hE'_eq⟩

/-- Triviality of all systems in family `C_K` from a balanced 2-element subset `{u, v} ⊂ K`. -/
theorem c_triv_of_two_pair (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    {H K : AddSubgroup Z2Cube} (hH : H ∈ A1) (hK : K ∈ A2) (hdisj : Disjoint H K)
    {g : Z2Cube} (hH_iff : ∀ x, x ∈ H ↔ x = x₀ ∨ x = g)
    {u v p q : Z2Cube} (huK : u ∈ K) (hvK : v ∈ K) (huv : u ≠ v) (hpq : p ≠ q)
    (hdiff : subgroupCarrier K \ {u, v} = {p, q})
    (heq0 : μ.real {u} + μ.real {v} = μ.real {p} + μ.real {q})
    (heqg : μ.real {g + u} + μ.real {g + v} = μ.real {g + p} + μ.real {g + q}) :
    ∀ x_j : Z2Cube, ∃ g' : Z2Cube, ∀ x : Z2Cube,
      coeffC K (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g'} := fun x_j ↦ by
  refine (familyC_trivial_iff μ hH hK hdisj x_j).mpr (Or.inl ⟨{u, v}, ?_, Finset.card_pair huv, ?_⟩)
  · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · intro y hy
    have himg : ∀ (a b : Z2Cube), a ≠ b →
        μ.real (({a, b} : Finset Z2Cube).image (fun x ↦ y + x) : Set Z2Cube) =
          μ.real {y + a} + μ.real {y + b} := fun a b hab ↦ by
      rw [← sum_measureReal_singleton, Finset.sum_image (fun _ _ _ _ he ↦ add_left_cancel he),
        sum_finset_two _ hab]
    rw [hdiff, himg u v huv, himg p q hpq]
    rcases (hH_iff y).mp hy with rfl | rfl <;> [simpa [x₀_eq_zero] using heq0; exact heqg]

/-- Triviality of all systems in family `D_K` from `μ(K) = 1 / 2`. -/
theorem d_triv_of_half (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    {H K : AddSubgroup Z2Cube} (hH : H ∈ A1) (hK : K ∈ A2) (hdisj : Disjoint H K)
    (hhalf : μ.real (subgroupCarrier K : Set Z2Cube) = 1 / 2) :
    ∀ x_j : Z2Cube, ∃ g : Z2Cube, ∀ x : Z2Cube,
      coeffD K (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g} := fun x_j ↦
  (familyD_trivial_iff μ hH hK hdisj x_j).mpr <| Or.inl <|
    (condProjX1Haar_iff_half μ hH hK hdisj).mpr hhalf

/-- Triviality of all systems in family `D_K` from `InW μ H K`. -/
theorem d_triv_of_inW (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    {H K : AddSubgroup Z2Cube} (hH : H ∈ A1) (hK : K ∈ A2) (hdisj : Disjoint H K)
    (hW : InW μ H K) :
    ∀ x_j : Z2Cube, ∃ g : Z2Cube, ∀ x : Z2Cube,
      coeffD K (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g} := fun x_j ↦
  (familyD_trivial_iff μ hH hK hdisj x_j).mpr <| Or.inr ⟨H, hH, hdisj, hW⟩

/-- Characterization of `setMaxMass μ {a, b, c, d} = μ.real {z}` from dominance bounds. -/
theorem setMaxMass_eq_of_four {μ : Measure Z2Cube} {E : Finset Z2Cube}
    {a b c d z : Z2Cube} (hE : E = {a, b, c, d}) (hz : z ∈ ({a, b, c, d} : Finset Z2Cube))
    (ha : μ.real {a} ≤ μ.real {z}) (hb : μ.real {b} ≤ μ.real {z})
    (hc : μ.real {c} ≤ μ.real {z}) (hd : μ.real {d} ≤ μ.real {z}) :
    setMaxMass μ E = μ.real {z} := by
  subst hE
  have hne : ({a, b, c, d} : Finset Z2Cube).Nonempty := ⟨z, hz⟩
  rw [setMaxMass_of_nonempty μ hne]
  refine le_antisymm (Finset.sup'_le hne _ fun w hw ↦ ?_)
    (Finset.le_sup' (fun x ↦ μ.real {x}) hz)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> assumption

/-- Any probability measure on $\mathbb{Z}_2^3$ with $a_{\max} > 5/6$ satisfies `CondII1`. -/
theorem condII1_of_gt_five_sixths (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : 5 / 6 < maxMass μ) : CondII1 μ := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin 8 ↦ mass μ i)
  let xmax := cubeElem i₀
  have hxmax : 5 / 6 < μ.real {xmax} := by
    rw [maxMass_def, hi₀, mass_def] at hmax
    exact hmax
  have hUV : ∀ E : Finset Z2Cube, xmax ∈ E → 1 < E.card → InU μ E ∧ InV μ E := by
    intro E hxE hcard
    have hE_le : μ.real (E : Set Z2Cube) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hE_gt : 5 / 6 < μ.real (E : Set Z2Cube) :=
      lt_of_lt_of_le hxmax (measureReal_mono (Set.singleton_subset_iff.mpr
        (Finset.mem_coe.mpr hxE)))
    refine ⟨inU_of_mem hxE (by linarith), ?_⟩
    obtain ⟨y, hyE, hyx⟩ := Finset.exists_mem_ne hcard xmax
    have hpair : ({xmax, y} : Finset Z2Cube) ⊆ E := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hsum : μ.real {xmax} + μ.real {y} ≤ μ.real (E : Set Z2Cube) := by
      have hdisj : Disjoint ({xmax} : Set Z2Cube) {y} := Set.disjoint_singleton.mpr hyx.symm
      rw [← measureReal_union hdisj (measurableSet_singleton y)]
      have hunion : ({xmax} ∪ {y} : Set Z2Cube) = (({xmax, y} : Finset Z2Cube) : Set Z2Cube) := by
        ext z; simp only [Set.mem_union, Set.mem_singleton_iff, Finset.coe_insert,
          Finset.coe_singleton, Set.mem_insert_iff]
      rw [hunion]
      exact measureReal_mono (Finset.coe_subset.mpr hpair)
    exact inV_of_mem hyE (by linarith)
  rw [condII1_iff]
  intro K hK
  have hKcard : (subgroupCarrier K).card = 4 := (mem_A2_iff_card K).mp hK
  have hCcard : (cosetCompl K).card = 4 := by
    have hpart := card_subgroupCarrier_add_cosetCompl K
    have h8 : Fintype.card Z2Cube = 8 := by decide
    omega
  by_cases hxK : xmax ∈ subgroupCarrier K
  · obtain ⟨hU, hV⟩ := hUV (subgroupCarrier K) hxK (by omega); exact ⟨Or.inl hU, Or.inl hV⟩
  · have hxC : xmax ∈ cosetCompl K := by
      rw [mem_cosetCompl_iff]
      intro hmem
      exact hxK ((mem_subgroupCarrier_iff K xmax).mpr hmem)
    obtain ⟨hU, hV⟩ := hUV (cosetCompl K) hxC (by omega); exact ⟨Or.inr hU, Or.inr hV⟩

/-- Any probability measure on $\mathbb{Z}_2^3$ with $a_{\max} > 5/6$ satisfies
`SatisfiesMainConditions`. -/
theorem satisfiesMainConditions_of_gt_five_sixths (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : 5 / 6 < maxMass μ) :
    SatisfiesMainConditions μ := by
  rw [satisfiesMainConditions_iff]
  exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1,
    Or.inr ⟨by linarith, Or.inl (condII1_of_gt_five_sixths μ hmax)⟩⟩

end ConcreteMassBridge

end Papers.arxiv_2212_05325
