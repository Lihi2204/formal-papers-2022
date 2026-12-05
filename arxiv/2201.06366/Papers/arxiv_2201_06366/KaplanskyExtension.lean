module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Altunbulak Aksu, İpek Tuvay, "A
   characterization of abelian group codes in terms of their parameters", arXiv:2201.06366,
   https://arxiv.org/abs/2201.06366, DOI: https://doi.org/10.55730/1300-0098.3296. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PGroup
public import Papers.arxiv_2201_06366.Defs

import PaperLib.GroupTheory.FiniteAbelian.SubgroupDuality
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Papers.arxiv_2201_06366.CocyclicCover


/-!
# Kaplansky's Height-Preserving Extension Theorem and Cocyclic $G$-Isomorphism

Formalization of Kaplansky's height-preserving extension theorem for finite abelian $p$-groups
and the resulting Pontryagin-duality proof that cocyclic subgroups of a finite abelian $p$-group
are $G$-isomorphic iff they are isomorphic.

## Main declarations

- `IsHeightPreserving`, `isHeightPreserving_def`, `isHeightPreserving_iff`: height preservation
  at prime $p$ for subgroup isomorphisms $\psi : H_1 \simeq^* H_2$ inside a commutative group $A$.
- `exists_mulAut_extends_of_isHeightPreserving`, `isGIsomorphic_of_isHeightPreserving`: extension
  of any height-preserving subgroup isomorphism in a finite abelian $p$-group to an ambient
  automorphism in $\mathrm{Aut}(A)$.
- `isGIsomorphic_of_isCyclic_quotient_mulEquiv`: $A$-isomorphism of isomorphic cyclic subgroups
  $C_1, C_2 \le A$ with isomorphic quotients $A / C_1 \simeq^* A / C_2$.
- `isGIsomorphic_iff_nonempty_mulEquiv_of_isPGroup`: Pontryagin duality proof of Proposition 1.1
  of `[AT]` for finite abelian $p$-groups.

## Source correspondence

- Proves Proposition 1.1 of `[AT]` (cited as Proposition `prop11`, lines 268–271 of
  `main.tex`) in the finite abelian $p$-group case via
  Kaplansky's height-preserving extension theorem and Pontryagin duality.
-/

public section

namespace Papers.arxiv_2201_06366

section KaplanskyExtension

/-- A subgroup isomorphism $\psi : H_1 \simeq^* H_2$ in a commutative group $A$ is
*height-preserving* at $p$ if $x \in H_1$ is a $p^k$-th power in $A$ iff $\psi(x)$ is. -/
def IsHeightPreserving (A : Type*) [CommGroup A] (p : ℕ)
    {H₁ H₂ : Subgroup A} (ψ : H₁ ≃* H₂) : Prop :=
  ∀ (x : H₁) (k : ℕ), (∃ y : A, y ^ (p ^ k) = x) ↔ (∃ y : A, y ^ (p ^ k) = ψ x)

/-- Definitional unfolding of `IsHeightPreserving`. -/
theorem isHeightPreserving_def (A : Type*) [CommGroup A] (p : ℕ)
    {H₁ H₂ : Subgroup A} (ψ : H₁ ≃* H₂) :
    IsHeightPreserving A p ψ =
      ∀ (x : H₁) (k : ℕ), (∃ y : A, y ^ (p ^ k) = x) ↔ (∃ y : A, y ^ (p ^ k) = ψ x) := (rfl)

/-- Characterization of `IsHeightPreserving`. -/
theorem isHeightPreserving_iff {A : Type*} [CommGroup A] {p : ℕ}
    {H₁ H₂ : Subgroup A} (ψ : H₁ ≃* H₂) :
    IsHeightPreserving A p ψ ↔
      ∀ (x : H₁) (k : ℕ), (∃ y : A, y ^ (p ^ k) = x) ↔ (∃ y : A, y ^ (p ^ k) = ψ x) := Iff.rfl

private lemma subgroup_card_lt_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hHK : H < K) : Nat.card H < Nat.card K :=
  Nat.lt_of_le_of_ne (Subgroup.card_le_of_le hHK.le) fun heq ↦
    hHK.ne (Subgroup.eq_of_le_of_card_ge hHK.le heq.ge)

private def powSubgroup (A : Type*) [CommGroup A] (n : ℕ) : Subgroup A := (powMonoidHom n).range

private lemma mem_powSubgroup_iff {A : Type*} [CommGroup A] {n : ℕ} {x : A} :
    x ∈ powSubgroup A n ↔ ∃ y : A, y ^ n = x := Iff.rfl

private lemma powSubgroup_antitone {A : Type*} [CommGroup A] (p : ℕ) :
    Antitone (fun k ↦ powSubgroup A (p ^ k)) := by
  rintro k l hkl x ⟨y, rfl⟩; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  exact ⟨y ^ (p ^ d), by simp only [powMonoidHom_apply, ← pow_mul, mul_comm, ← pow_add]⟩

private def socleLayer (A : Type*) [CommGroup A] (p m : ℕ) : Subgroup A :=
  powSubgroup A (p ^ m) ⊓ (powMonoidHom p).ker

private def relSocleLayer (A : Type*) [CommGroup A] (p m : ℕ) (H : Subgroup A) : Subgroup A :=
  socleLayer A p m ⊓ (H ⊔ powSubgroup A (p ^ (m + 1)))

private lemma card_sup_mul_card_inf {A : Type*} [CommGroup A] (U W : Subgroup A) :
    Nat.card (U ⊔ W : Subgroup A) * Nat.card (U ⊓ W : Subgroup A) = Nat.card U * Nat.card W := by
  have e := QuotientGroup.quotientInfEquivProdNormalQuotient U W
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (W.subgroupOf (U ⊔ W))
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup ((U ⊓ W).subgroupOf U)
  have hsub : W.subgroupOf U = (U ⊓ W).subgroupOf U := by ext ⟨x, hx⟩; simp
  have hs1 : Nat.card (W.subgroupOf (U ⊔ W)) = Nat.card W :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  have hs2 : Nat.card ((U ⊓ W).subgroupOf U) = Nat.card (U ⊓ W : Subgroup A) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  rw [← Nat.card_congr e.toEquiv, hsub, hs1] at h1; rw [hs2] at h2
  rw [h1, h2]; ring

private lemma card_inf_pow_eq_of_isHeightPreserving {A : Type*} [CommGroup A]
    {p : ℕ} {H₁ H₂ : Subgroup A} (ψ : H₁ ≃* H₂) (hψ : IsHeightPreserving A p ψ) (k : ℕ) :
    Nat.card (H₁ ⊓ powSubgroup A (p ^ k) : Subgroup A) =
      Nat.card (H₂ ⊓ powSubgroup A (p ^ k) : Subgroup A) :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨ψ ⟨x.1, x.2.1⟩, (ψ ⟨x.1, x.2.1⟩).2, (hψ ⟨x.1, x.2.1⟩ k).mp x.2.2⟩
      invFun := fun y ↦ ⟨ψ.symm ⟨y.1, y.2.1⟩, (ψ.symm ⟨y.1, y.2.1⟩).2,
        (hψ (ψ.symm ⟨y.1, y.2.1⟩) k).mpr (by rw [ψ.apply_symm_apply]; exact y.2.2)⟩
      left_inv := fun x ↦ Subtype.ext (by simp), right_inv := fun y ↦ Subtype.ext (by simp) }

private lemma card_relSocleLayer_eq {A : Type*} [CommGroup A] [Finite A] {p : ℕ}
    {H₁ H₂ : Subgroup A} (ψ : H₁ ≃* H₂) (hψ : IsHeightPreserving A p ψ) (m : ℕ) :
    Nat.card (relSocleLayer A p m H₁) = Nat.card (relSocleLayer A p m H₂) := by
  have hle : powSubgroup A (p ^ (m + 1)) ≤ powSubgroup A (p ^ m) :=
    powSubgroup_antitone p (Nat.le_succ m)
  let M (H : Subgroup A) : Subgroup A :=
    (H ⊓ powSubgroup A (p ^ m)) ⊔ powSubgroup A (p ^ (m + 1))
  have hM_eq (H : Subgroup A) :
      M H = powSubgroup A (p ^ m) ⊓ (H ⊔ powSubgroup A (p ^ (m + 1))) := by
    simp only [M]; rw [sup_comm, ← sup_inf_assoc_of_le H hle, sup_comm, inf_comm]
  have hM_card : Nat.card (M H₁) = Nat.card (M H₂) := by
    have hinf (H : Subgroup A) :
        (H ⊓ powSubgroup A (p ^ m)) ⊓ powSubgroup A (p ^ (m + 1)) =
          H ⊓ powSubgroup A (p ^ (m + 1)) := by rw [inf_assoc, inf_of_le_right hle]
    have h1 := card_sup_mul_card_inf (H₁ ⊓ powSubgroup A (p ^ m)) (powSubgroup A (p ^ (m + 1)))
    have h2 := card_sup_mul_card_inf (H₂ ⊓ powSubgroup A (p ^ m)) (powSubgroup A (p ^ (m + 1)))
    rw [hinf, card_inf_pow_eq_of_isHeightPreserving ψ hψ m,
      card_inf_pow_eq_of_isHeightPreserving ψ hψ (m + 1)] at h1
    rw [hinf] at h2; exact Nat.mul_right_cancel Nat.card_pos (h1.trans h2.symm)
  let π (H : Subgroup A) : M H →* A := (powMonoidHom p).comp (M H).subtype
  have hker_card (H : Subgroup A) : Nat.card (π H).ker = Nat.card (relSocleLayer A p m H) :=
    Nat.card_congr
      { toFun := fun ⟨⟨x, hxM⟩, hxker⟩ ↦ by rw [hM_eq] at hxM; exact ⟨x, ⟨hxM.1, hxker⟩, hxM.2⟩
        invFun := fun ⟨x, ⟨hxm, hxp⟩, hxsup⟩ ↦ ⟨⟨x, (hM_eq H).symm ▸ ⟨hxm, hxsup⟩⟩, hxp⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let U (H : Subgroup A) : Subgroup A := (H ⊓ powSubgroup A (p ^ m)).map (powMonoidHom p)
  have hrange_eq (H : Subgroup A) : (π H).range = U H ⊔ powSubgroup A (p ^ (m + 2)) := by
    have hmap_M : (π H).range = (M H).map (powMonoidHom p) := by
      ext y; simp [π, MonoidHom.mem_range, Subgroup.mem_map]
    rw [hmap_M, Subgroup.map_sup]; congr 1; ext y
    simp only [Subgroup.mem_map, powSubgroup, MonoidHom.mem_range, powMonoidHom_apply]
    exact ⟨by rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨z, by rw [← pow_mul, ← pow_succ]⟩,
      by rintro ⟨z, rfl⟩; exact ⟨z ^ (p ^ (m + 1)), ⟨z, rfl⟩, by rw [← pow_mul, ← pow_succ]⟩⟩
  have hU_le (H : Subgroup A) : U H ≤ H := by
    rintro y ⟨x, ⟨hxH, _⟩, rfl⟩; exact H.pow_mem hxH p
  have hU_mem {K₁ K₂ : Subgroup A} (e : K₁ ≃* K₂) (he : IsHeightPreserving A p e)
      (y : U K₁) : (e ⟨y.1, hU_le K₁ y.2⟩ : A) ∈ U K₂ := by
    rcases Subgroup.mem_map.mp y.2 with ⟨x, ⟨hxK, hxm⟩, hxy⟩
    refine Subgroup.mem_map.mpr ⟨e ⟨x, hxK⟩, ⟨(e ⟨x, hxK⟩).2, (he ⟨x, hxK⟩ m).mp hxm⟩, ?_⟩
    have hres := congrArg (fun z : K₁ ↦ (e z : A))
      (Subtype.ext (by rw [Subgroup.coe_pow]; exact hxy) :
        (⟨x, hxK⟩ : K₁) ^ p = ⟨y.1, hU_le K₁ y.2⟩)
    rw [map_pow, Subgroup.coe_pow] at hres; rw [powMonoidHom_apply]; exact hres
  have hψ_symm : IsHeightPreserving A p ψ.symm := fun y k ↦ by
    have h := (hψ (ψ.symm y) k).symm; rw [ψ.apply_symm_apply] at h; exact h
  let eU : U H₁ ≃* U H₂ :=
    { toFun := fun y ↦ ⟨ψ ⟨y.1, hU_le H₁ y.2⟩, hU_mem ψ hψ y⟩
      invFun := fun y ↦ ⟨ψ.symm ⟨y.1, hU_le H₂ y.2⟩, hU_mem ψ.symm hψ_symm y⟩
      left_inv := fun y ↦ Subtype.ext (by simp), right_inv := fun y ↦ Subtype.ext (by simp)
      map_mul' := fun y₁ y₂ ↦ Subtype.ext <|
        (congrArg Subtype.val (map_mul ψ ⟨y₁.1, hU_le H₁ y₁.2⟩ ⟨y₂.1, hU_le H₁ y₂.2⟩)).trans
          (Subgroup.coe_mul H₂ _ _) }
  have hrange_card : Nat.card (π H₁).range = Nat.card (π H₂).range := by
    rw [hrange_eq H₁, hrange_eq H₂]
    have hU_inf : Nat.card (U H₁ ⊓ powSubgroup A (p ^ (m + 2)) : Subgroup A) =
        Nat.card (U H₂ ⊓ powSubgroup A (p ^ (m + 2)) : Subgroup A) := Nat.card_congr
      { toFun := fun y ↦ ⟨(eU ⟨y.1, y.2.1⟩).1, (eU ⟨y.1, y.2.1⟩).2,
          (hψ ⟨y.1, hU_le H₁ y.2.1⟩ (m + 2)).mp y.2.2⟩
        invFun := fun y ↦ ⟨(eU.symm ⟨y.1, y.2.1⟩).1, (eU.symm ⟨y.1, y.2.1⟩).2,
          (hψ_symm ⟨y.1, hU_le H₂ y.2.1⟩ (m + 2)).mp y.2.2⟩
        left_inv := fun y ↦ Subtype.ext (by simp), right_inv := fun y ↦ Subtype.ext (by simp) }
    have h1 := card_sup_mul_card_inf (U H₁) (powSubgroup A (p ^ (m + 2)))
    have h2 := card_sup_mul_card_inf (U H₂) (powSubgroup A (p ^ (m + 2)))
    rw [Nat.card_congr eU.toEquiv, hU_inf] at h1
    exact Nat.mul_right_cancel Nat.card_pos (h1.trans h2.symm)
  have hq (H : Subgroup A) :
      Nat.card (M H) = Nat.card (π H).range * Nat.card (relSocleLayer A p m H) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (π H).ker
    rwa [Nat.card_congr (QuotientGroup.quotientKerEquivRange (π H)).toEquiv, hker_card] at h1
  have hmul1 := hq H₁; have hmul2 := hq H₂
  rw [hM_card, hrange_card] at hmul1
  exact Nat.mul_left_cancel Nat.card_pos (hmul1.symm.trans hmul2)

private lemma exists_notMem_pow_prime_mem {A : Type*} [CommGroup A]
    {p : ℕ} (hA : IsPGroup p A) {H : Subgroup A} (hne : H ≠ ⊤) :
    ∃ z : A, z ∉ H ∧ z ^ p ∈ H := by
  classical
  have hex : ∃ w : A, w ∉ H := by
    by_contra h; push Not at h; exact hne (eq_top_iff.mpr fun x _ ↦ h x)
  obtain ⟨w, hw⟩ := hex
  obtain ⟨n, hn⟩ := hA w
  have hn_pos : 0 < n := by
    by_contra hn0; have hnz : n = 0 := by omega
    rw [hnz, pow_zero, pow_one] at hn; exact hw (hn ▸ H.one_mem)
  let S := (Finset.range (n + 1)).filter (fun j ↦ w ^ (p ^ j) ∉ H)
  have hS : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), by simpa⟩⟩
  set j := S.max' hS
  have hj_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hj_lt : j < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem.1))
    (fun h ↦ hj_mem.2 ((h ▸ hn) ▸ H.one_mem))
  have hj1 : j + 1 ∉ S := fun h ↦ absurd (Finset.le_max' S (j + 1) h) (Nat.not_succ_le_self j)
  rw [Finset.mem_filter, Finset.mem_range, not_and, not_not] at hj1
  exact ⟨w ^ (p ^ j), hj_mem.2, by rw [← pow_mul, ← pow_succ]; exact hj1 (by omega)⟩

private noncomputable def elemHeight (A : Type*) [CommGroup A] (p N : ℕ) (x : A) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter (fun k ↦ x ∈ powSubgroup A (p ^ k))).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N), ⟨x, by simp⟩⟩⟩

private lemma elemHeight_mem_powSubgroup (A : Type*) [CommGroup A] (p N : ℕ) (x : A) :
    x ∈ powSubgroup A (p ^ elemHeight A p N x) := by
  classical
  dsimp only [elemHeight]
  exact (Finset.mem_filter.mp (Finset.max'_mem
    ((Finset.range (N + 1)).filter (fun k ↦ x ∈ powSubgroup A (p ^ k))) _)).2

private lemma le_elemHeight_of_mem_powSubgroup {A : Type*} [CommGroup A]
    {p N : ℕ} (hcard : Nat.card A = p ^ N) {x : A} (hx : x ≠ 1)
    {k : ℕ} (hk : x ∈ powSubgroup A (p ^ k)) : k ≤ elemHeight A p N x := by
  classical
  have hk_lt : k < N := by
    by_contra hge; push Not at hge; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    rcases hk with ⟨y, rfl⟩
    have h1 : (y ^ (p ^ d)) ^ (p ^ N) = 1 := hcard ▸ pow_card_eq_one'
    rw [← pow_mul, mul_comm, ← pow_add] at h1; exact hx h1
  exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩)

private lemma mem_powSubgroup_mul_zpow_iff_of_not_dvd {A : Type*} [CommGroup A]
    {p m : ℕ} (hp : p.Prime) {H : Subgroup A} {u : A}
    (hu_mem : u ∈ powSubgroup A (p ^ m)) (hup : u ^ p ∈ H)
    (hu_max : ∀ h ∈ H, u * h ∉ powSubgroup A (p ^ (m + 1)))
    (h : H) {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) (k : ℕ) :
    (h : A) * u ^ c ∈ powSubgroup A (p ^ k) ↔ k ≤ m ∧ (h : A) ∈ powSubgroup A (p ^ k) := by
  constructor
  · intro hmem
    obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hc
    have hrew : u * ((h : A) ^ b * (u ^ p) ^ (-a)) = ((h : A) * u ^ c) ^ b := by
      calc u * ((h : A) ^ b * (u ^ p) ^ (-a))
          = (h : A) ^ b * (u ^ (a * p + b * c) * u ^ (-((p : ℤ) * a))) := by
              rw [hab, zpow_one, ← zpow_natCast, ← zpow_mul, mul_neg]
              simp [mul_left_comm, mul_comm]
        _ = (h : A) ^ b * u ^ (b * c) := by rw [← zpow_add]; congr 2; ring
        _ = ((h : A) * u ^ c) ^ b := by rw [mul_zpow, ← zpow_mul, mul_comm b c]
    have hkm : k ≤ m := by
      by_contra hgt; push Not at hgt
      exact hu_max _ (H.mul_mem (H.zpow_mem h.2 b) (H.zpow_mem hup (-a)))
        (powSubgroup_antitone p hgt (hrew ▸ (powSubgroup A (p ^ k)).zpow_mem hmem b))
    refine ⟨hkm, ?_⟩
    rw [show (h : A) = ((h : A) * u ^ c) * (u ^ c)⁻¹ by group]
    exact (powSubgroup A _).mul_mem hmem ((powSubgroup A _).inv_mem
      ((powSubgroup A _).zpow_mem (powSubgroup_antitone p hkm hu_mem) c))
  · rintro ⟨hkm, hh_k⟩
    exact (powSubgroup A _).mul_mem hh_k
      ((powSubgroup A _).zpow_mem (powSubgroup_antitone p hkm hu_mem) c)

private lemma zpow_mul_eq_iff_of_isHeightPreserving {A : Type*} [CommGroup A]
    {p : ℕ} (hp : p.Prime) {H₁ H₂ : Subgroup A} (ψ : H₁ ≃* H₂)
    {u₁ u₂ : A} (hu₁_not : u₁ ∉ H₁) (hu₂_not : u₂ ∉ H₂)
    (hu₁_p : u₁ ^ p ∈ H₁) (hu₂_p : u₂ ^ p ∈ H₂)
    (hψp : (ψ ⟨u₁ ^ p, hu₁_p⟩ : A) = u₂ ^ p) (h₁ h₁' : H₁) (c₁ c₁' : ℤ) :
    (h₁ : A) * u₁ ^ c₁ = (h₁' : A) * u₁ ^ c₁' ↔
      (ψ h₁ : A) * u₂ ^ c₁ = (ψ h₁' : A) * u₂ ^ c₁' := by
  have hdir {K₁ K₂ : Subgroup A} (e : K₁ ≃* K₂) {v₁ v₂ : A} (hv₁_not : v₁ ∉ K₁)
      (hv₁_p : v₁ ^ p ∈ K₁) (hv₂_p : v₂ ^ p ∈ K₂) (hep : (e ⟨v₁ ^ p, hv₁_p⟩ : A) = v₂ ^ p)
      (k₁ k₁' : K₁) (d₁ d₁' : ℤ) (heq : (k₁ : A) * v₁ ^ d₁ = (k₁' : A) * v₁ ^ d₁') :
      (e k₁ : A) * v₂ ^ d₁ = (e k₁' : A) * v₂ ^ d₁' := by
    have hv_in : v₁ ^ (d₁ - d₁') ∈ K₁ := by
      have hrew : v₁ ^ (d₁ - d₁') = ((k₁' * k₁⁻¹ : K₁) : A) := by
        rw [zpow_sub, Subgroup.coe_mul, Subgroup.coe_inv, eq_mul_inv_iff_mul_eq,
          mul_right_comm, mul_comm (v₁ ^ d₁), heq, mul_inv_cancel_right]
      exact hrew ▸ (k₁' * k₁⁻¹).2
    have hdvd : (p : ℤ) ∣ (d₁ - d₁') := by
      by_contra hndvd
      obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd
      have hv_eq : v₁ = (v₁ ^ (d₁ - d₁')) ^ b * (v₁ ^ p) ^ a := by
        calc v₁ = v₁ ^ (a * p + b * (d₁ - d₁')) := by rw [hab, zpow_one]
          _ = (v₁ ^ (d₁ - d₁')) ^ b * (v₁ ^ p) ^ a := by
                rw [zpow_add, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm a, mul_comm b,
                  mul_comm (v₁ ^ _)]
      exact hv₁_not (hv_eq ▸ K₁.mul_mem (K₁.zpow_mem hv_in b) (K₁.zpow_mem hv₁_p a))
    obtain ⟨q, hq⟩ := hdvd
    have hk_eq : k₁ * k₁'⁻¹ = (⟨v₁ ^ p, hv₁_p⟩ : K₁) ^ (-q) := by
      ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow,
        ← zpow_natCast, ← zpow_mul]
      rw [show ((p : ℤ) * -q) = -(d₁ - d₁') by rw [hq]; ring, zpow_neg, zpow_sub,
        eq_inv_iff_mul_eq_one, mul_mul_mul_comm, heq, ← mul_inv, mul_inv_cancel]
    have he_eq := congrArg (fun x : K₂ ↦ (x : A)) (congrArg e hk_eq)
    rw [map_mul, map_inv, map_zpow, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow, hep,
      ← zpow_natCast, ← zpow_mul, show (p : ℤ) * -q = -(d₁ - d₁') by rw [hq]; ring,
      zpow_neg, zpow_sub] at he_eq
    have hmul1 := eq_inv_iff_mul_eq_one.mp he_eq
    rw [← one_mul ((e k₁' : A) * v₂ ^ d₁'), ← hmul1, mul_mul_mul_comm, inv_mul_cancel_right,
      inv_mul_cancel_right]
  have hψp' : (ψ.symm ⟨u₂ ^ p, hu₂_p⟩ : A) = u₁ ^ p :=
    congrArg Subtype.val
      (ψ.symm_apply_eq.mpr (Subtype.ext hψp.symm) : ψ.symm ⟨u₂ ^ p, hu₂_p⟩ = ⟨u₁ ^ p, hu₁_p⟩)
  exact ⟨hdir ψ hu₁_not hu₁_p hu₂_p hψp h₁ h₁' c₁ c₁',
    fun heq ↦ by simpa using hdir ψ.symm hu₂_not hu₂_p hu₁_p hψp' (ψ h₁) (ψ h₁') c₁ c₁' heq⟩

private lemma exists_step_extension_of_isHeightPreserving {A : Type*} [CommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hA : IsPGroup p A) {H₁ H₂ : Subgroup A} (ψ : H₁ ≃* H₂)
    (hψ : IsHeightPreserving A p ψ) (hne : H₁ ≠ ⊤) :
    ∃ (H₁' H₂' : Subgroup A) (ψ' : H₁' ≃* H₂') (hlt : H₁ < H₁'),
      IsHeightPreserving A p ψ' ∧ ∀ x : H₁, (ψ' ⟨x.1, hlt.le x.2⟩ : A) = (ψ x : A) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨N, hcard⟩ := (IsPGroup.iff_card (p := p) (G := A)).mp hA
  obtain ⟨z, hzH, hzp⟩ := exists_notMem_pow_prime_mem hA hne
  let _ := Fintype.ofFinite A
  let C : Finset A := (H₁ : Set A).toFinset.image (fun h ↦ z * h)
  obtain ⟨u₁, hu₁C, hu₁_max⟩ := Finset.exists_max_image C (elemHeight A p N)
    ⟨z * 1, Finset.mem_image.mpr ⟨1, (Set.mem_toFinset).mpr H₁.one_mem, rfl⟩⟩
  rcases Finset.mem_image.mp hu₁C with ⟨h₀, hh₀_mem, rfl⟩
  rw [Set.mem_toFinset, SetLike.mem_coe] at hh₀_mem
  set m := elemHeight A p N (z * h₀)
  have hu₁_mem : z * h₀ ∈ powSubgroup A (p ^ m) := elemHeight_mem_powSubgroup A p N (z * h₀)
  have hu₁_not_mem : z * h₀ ∉ H₁ := fun h ↦ hzH (by simpa using H₁.mul_mem h (H₁.inv_mem hh₀_mem))
  have hu₁_p : (z * h₀) ^ p ∈ H₁ := by rw [mul_pow]; exact H₁.mul_mem hzp (H₁.pow_mem hh₀_mem p)
  have hu₁_coset_max : ∀ h ∈ H₁, (z * h₀) * h ∉ powSubgroup A (p ^ (m + 1)) := by
    intro h hhH hmem
    have hne1 : (z * h₀) * h ≠ 1 := fun h1 ↦
      hzH ((eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using h1)) ▸
        H₁.inv_mem (H₁.mul_mem hh₀_mem hhH))
    have hle := le_elemHeight_of_mem_powSubgroup hcard hne1 hmem
    have hge := hu₁_max _ (Finset.mem_image.mpr
      ⟨h₀ * h, (Set.mem_toFinset).mpr (H₁.mul_mem hh₀_mem hhH), (mul_assoc z h₀ h).symm⟩)
    omega
  obtain ⟨w₀, hw₀⟩ := (hψ ⟨(z * h₀) ^ p, hu₁_p⟩ (m + 1)).mp
    (by rcases hu₁_mem with ⟨v₁, hv₁⟩; refine ⟨v₁, ?_⟩
        change v₁ ^ (p ^ (m + 1)) = (z * h₀) ^ p
        rw [← show v₁ ^ (p ^ m) = z * h₀ from hv₁, ← pow_mul, ← pow_succ])
  set x₀ : A := w₀ ^ (p ^ m)
  have hx₀_mem : x₀ ∈ powSubgroup A (p ^ m) := ⟨w₀, rfl⟩
  have hx₀_p : x₀ ^ p = (ψ ⟨(z * h₀) ^ p, hu₁_p⟩ : A) := by rw [← pow_mul, ← pow_succ, hw₀]
  have hex_pair : ∃ u₁' u₂ : A, u₁' ∉ H₁ ∧ u₂ ∉ H₂ ∧
      u₁' ∈ powSubgroup A (p ^ m) ∧ u₂ ∈ powSubgroup A (p ^ m) ∧
      (∃ h1p : u₁' ^ p ∈ H₁, ∃ h2p : u₂ ^ p ∈ H₂, (ψ ⟨u₁' ^ p, h1p⟩ : A) = u₂ ^ p) ∧
      (∀ h ∈ H₁, u₁' * h ∉ powSubgroup A (p ^ (m + 1))) ∧
      (∀ h ∈ H₂, u₂ * h ∉ powSubgroup A (p ^ (m + 1))) := by
    by_cases hcase : ∀ h₂ ∈ H₂, x₀ * h₂ ∉ powSubgroup A (p ^ (m + 1))
    · refine ⟨z * h₀, x₀, hu₁_not_mem, fun hx₀H ↦ hcase x₀⁻¹ (H₂.inv_mem hx₀H)
        (by simp), hu₁_mem, hx₀_mem,
        ⟨hu₁_p, hx₀_p ▸ (ψ ⟨(z * h₀) ^ p, hu₁_p⟩).2, hx₀_p.symm⟩, hu₁_coset_max, hcase⟩
    · push Not at hcase
      obtain ⟨h₂, hh₂, hz₂_pow⟩ := hcase
      set z₂ : A := x₀ * h₂
      have hh₂_m : h₂ ∈ powSubgroup A (p ^ m) := by
        rw [show h₂ = x₀⁻¹ * z₂ by simp [z₂]]
        exact (powSubgroup A _).mul_mem ((powSubgroup A _).inv_mem hx₀_mem)
          (powSubgroup_antitone p (Nat.le_succ m) hz₂_pow)
      set u₁' : A := (z * h₀) * (ψ.symm ⟨h₂, hh₂⟩ : A)
      have hu₁'_not : u₁' ∉ H₁ := fun h ↦
        hu₁_not_mem (by simpa [u₁'] using H₁.mul_mem h (H₁.inv_mem (ψ.symm ⟨h₂, hh₂⟩).2))
      have hu₁'_m : u₁' ∈ powSubgroup A (p ^ m) := (powSubgroup A _).mul_mem hu₁_mem
        ((hψ (ψ.symm ⟨h₂, hh₂⟩) m).mpr (by rw [ψ.apply_symm_apply]; exact hh₂_m))
      have hu₁'_p : u₁' ^ p ∈ H₁ := by
        dsimp only [u₁']; rw [mul_pow]; exact H₁.mul_mem hu₁_p (H₁.pow_mem (ψ.symm ⟨h₂, hh₂⟩).2 p)
      have hψ_u₁'p : (ψ ⟨u₁' ^ p, hu₁'_p⟩ : A) = z₂ ^ p := by
        have h1 :
            (⟨u₁' ^ p, hu₁'_p⟩ : H₁) = ⟨(z * h₀) ^ p, hu₁_p⟩ * (ψ.symm ⟨h₂, hh₂⟩) ^ p :=
          Subtype.ext (by simp [u₁', mul_pow])
        rw [h1, map_mul, map_pow, ψ.apply_symm_apply]; simp [z₂, hx₀_p, mul_pow]
      obtain ⟨y₁, hy₁⟩ := (hψ ⟨u₁' ^ p, hu₁'_p⟩ (m + 2)).mpr (hψ_u₁'p ▸ by
        rcases hz₂_pow with ⟨w₂, hw₂⟩; rw [powMonoidHom_apply] at hw₂
        exact ⟨w₂, by rw [← hw₂, ← pow_mul, ← pow_succ]⟩)
      set k₁ : A := u₁' * (y₁ ^ (p ^ (m + 1)))⁻¹
      have hk₁_soc : k₁ ∈ socleLayer A p m := Subgroup.mem_inf.mpr
        ⟨(powSubgroup A _).mul_mem hu₁'_m ((powSubgroup A _).inv_mem
          ⟨y₁ ^ p, by rw [powMonoidHom_apply, ← pow_mul, ← pow_succ']⟩),
          by rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, inv_pow, ← pow_mul, ← pow_succ,
            hy₁, mul_inv_cancel]⟩
      have hk₁_not_rel : k₁ ∉ relSocleLayer A p m H₁ := by
        rintro ⟨_, hsup⟩
        obtain ⟨h, hhH, w, hw, hkw⟩ := Subgroup.mem_sup.mp hsup
        have hu₁'_eq : u₁' * h⁻¹ = w * y₁ ^ (p ^ (m + 1)) := by
          have : k₁ * y₁ ^ (p ^ (m + 1)) = u₁' := by simp [k₁]
          rw [← this, ← hkw, mul_right_comm (h * w), mul_right_comm h w h⁻¹, mul_inv_cancel,
            one_mul]
        exact hu₁_coset_max ((ψ.symm ⟨h₂, hh₂⟩ : A) * h⁻¹)
          (H₁.mul_mem (ψ.symm ⟨h₂, hh₂⟩).2 (H₁.inv_mem hhH))
          (by rw [show (z * h₀) * ((ψ.symm ⟨h₂, hh₂⟩ : A) * h⁻¹) = u₁' * h⁻¹ by
                simp [u₁', mul_assoc], hu₁'_eq]
              exact (powSubgroup A _).mul_mem hw ⟨y₁, rfl⟩)
      have hcard_lt : Nat.card (relSocleLayer A p m H₂) < Nat.card (socleLayer A p m) := by
        rw [← card_relSocleLayer_eq ψ hψ m]
        exact subgroup_card_lt_of_lt
          (lt_of_le_of_ne inf_le_left fun heq ↦ hk₁_not_rel (heq ▸ hk₁_soc))
      obtain ⟨k₂, hk₂_soc, hk₂_not_rel⟩ := IsConcreteLE.exists_of_lt
        (lt_of_le_of_ne (inf_le_left : relSocleLayer A p m H₂ ≤ socleLayer A p m)
          fun heq ↦ hcard_lt.ne (congrArg (fun S : Subgroup A ↦ Nat.card S) heq))
      set u₂ : A := z₂ * k₂
      have hu₂_not_rel : ∀ h ∈ H₂, u₂ * h ∉ powSubgroup A (p ^ (m + 1)) := fun h hhH hmem ↦
        hk₂_not_rel ⟨hk₂_soc, by
          rw [show k₂ = h⁻¹ * (z₂⁻¹ * (u₂ * h)) by simp [u₂, mul_assoc, mul_left_comm, mul_comm]]
          exact Subgroup.mul_mem_sup (H₂.inv_mem hhH)
            ((powSubgroup A _).mul_mem ((powSubgroup A _).inv_mem hz₂_pow) hmem)⟩
      have hu₂_p : u₂ ^ p = z₂ ^ p := by rw [mul_pow, show k₂ ^ p = 1 from hk₂_soc.2, mul_one]
      exact ⟨u₁', u₂, hu₁'_not, fun hu₂H ↦ hu₂_not_rel u₂⁻¹ (H₂.inv_mem hu₂H) (by simp),
        hu₁'_m,
        (powSubgroup A _).mul_mem (powSubgroup_antitone p (Nat.le_succ m) hz₂_pow) hk₂_soc.1,
        ⟨hu₁'_p, (hψ_u₁'p.trans hu₂_p.symm) ▸ (ψ ⟨u₁' ^ p, hu₁'_p⟩).2, hψ_u₁'p.trans hu₂_p.symm⟩,
        fun h hhH ↦ by
          simpa [u₁', mul_assoc] using hu₁_coset_max ((ψ.symm ⟨h₂, hh₂⟩ : A) * h)
            (H₁.mul_mem (ψ.symm ⟨h₂, hh₂⟩).2 hhH), hu₂_not_rel⟩
  rcases hex_pair with
    ⟨u₁', u₂, hu₁'_not, hu₂_not, hu₁'_m, hu₂_m, ⟨hu₁'_p, hu₂_p, hψp⟩, hu₁'_max, hu₂_max⟩
  let H₁' := H₁ ⊔ Subgroup.zpowers u₁'
  let H₂' := H₂ ⊔ Subgroup.zpowers u₂
  let Φ₁ : H₁ × Multiplicative ℤ →* H₁' :=
    { toFun := fun ⟨h, c⟩ ↦ ⟨(h : A) * u₁' ^ c.toAdd,
        Subgroup.mul_mem_sup h.2 (Subgroup.zpow_mem_zpowers u₁' c.toAdd)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun ⟨h₁, c₁⟩ ⟨h₂, c₂⟩ ↦ Subtype.ext
        (by simp only [toAdd_mul, Subgroup.coe_mul, zpow_add, mul_assoc, mul_left_comm]) }
  let Φ₂ : H₁ × Multiplicative ℤ →* H₂' :=
    { toFun := fun ⟨h, c⟩ ↦ ⟨(ψ h : A) * u₂ ^ c.toAdd,
        Subgroup.mul_mem_sup (ψ h).2 (Subgroup.zpow_mem_zpowers u₂ c.toAdd)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun ⟨h₁, c₁⟩ ⟨h₂, c₂⟩ ↦ Subtype.ext (by
        simp only [toAdd_mul, map_mul, Subgroup.coe_mul, zpow_add, mul_assoc, mul_left_comm]) }
  have hsurj₁ : Function.Surjective Φ₁ := fun ⟨x, hx⟩ ↦ by
    obtain ⟨h, hhH, z, ⟨c, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hx
    exact ⟨(⟨h, hhH⟩, Multiplicative.ofAdd c), rfl⟩
  have hsurj₂ : Function.Surjective Φ₂ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨h, hhH, z, ⟨c, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hy
    exact ⟨(ψ.symm ⟨h, hhH⟩, Multiplicative.ofAdd c), Subtype.ext (by simp [Φ₂])⟩
  have hker_eq : Φ₁.ker = Φ₂.ker := by
    ext ⟨h, c⟩; rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff, Subtype.ext_iff]
    simpa [Φ₁, Φ₂] using
      zpow_mul_eq_iff_of_isHeightPreserving hp ψ hu₁'_not hu₂_not hu₁'_p hu₂_p hψp h 1 c.toAdd 0
  let ψ' : H₁' ≃* H₂' :=
    (QuotientGroup.quotientKerEquivOfSurjective Φ₁ hsurj₁).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hker_eq).trans
        (QuotientGroup.quotientKerEquivOfSurjective Φ₂ hsurj₂))
  have hψ'_apply (h : H₁) (c : Multiplicative ℤ) :
      (ψ' (Φ₁ (h, c)) : A) = (ψ h : A) * u₂ ^ c.toAdd := by
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective Φ₁ hsurj₁).symm (Φ₁ (h, c)) =
        QuotientGroup.mk (h, c) :=
      (QuotientGroup.quotientKerEquivOfSurjective Φ₁ hsurj₁).symm_apply_apply
        (QuotientGroup.mk (h, c))
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, h1]; rfl
  have hlt : H₁ < H₁' := lt_of_le_of_ne (le_sup_left : H₁ ≤ H₁') fun heq ↦
    hu₁'_not (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers u₁'))
  refine ⟨H₁', H₂', ψ', hlt, ?_, fun x ↦ ?_⟩
  · intro x k
    obtain ⟨⟨h, c⟩, rfl⟩ := hsurj₁ x
    rw [← mem_powSubgroup_iff, ← mem_powSubgroup_iff, hψ'_apply]
    change (h : A) * u₁' ^ c.toAdd ∈ powSubgroup A (p ^ k) ↔ _
    by_cases hc : (p : ℤ) ∣ c.toAdd
    · obtain ⟨q, hq⟩ := hc; rw [hq]
      have h1 :
          (h : A) * u₁' ^ ((p : ℤ) * q) = ((h * (⟨u₁' ^ p, hu₁'_p⟩ : H₁) ^ q : H₁) : A) := by
        rw [Subgroup.coe_mul, Subgroup.coe_zpow, zpow_mul, zpow_natCast]
      have h2 : (ψ h : A) * u₂ ^ ((p : ℤ) * q) =
          ((ψ (h * (⟨u₁' ^ p, hu₁'_p⟩ : H₁) ^ q) : H₂) : A) := by
        rw [map_mul, map_zpow, Subgroup.coe_mul, Subgroup.coe_zpow, hψp, ← zpow_natCast u₂ p,
          ← zpow_mul]
      rw [h1, h2]; exact hψ (h * (⟨u₁' ^ p, hu₁'_p⟩ : H₁) ^ q) k
    · rw [mem_powSubgroup_mul_zpow_iff_of_not_dvd hp hu₁'_m hu₁'_p hu₁'_max h hc k,
        mem_powSubgroup_mul_zpow_iff_of_not_dvd hp hu₂_m hu₂_p hu₂_max (ψ h) hc k]
      exact and_congr_right fun _ ↦ hψ h k
  · have hx_eq : (⟨x.1, hlt.le x.2⟩ : H₁') = Φ₁ (x, 1) := Subtype.ext (by simp [Φ₁])
    rw [hx_eq]; simpa using hψ'_apply x 1

/-- **Kaplansky's height-preserving extension theorem**: any height-preserving isomorphism
$\psi : H_1 \simeq^* H_2$ in a finite abelian $p$-group $A$ ($p$ prime) extends to
$\mathrm{Aut}(A)$. -/
theorem exists_mulAut_extends_of_isHeightPreserving {A : Type*} [CommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hA : IsPGroup p A) {H₁ H₂ : Subgroup A} (ψ : H₁ ≃* H₂)
    (hψ : IsHeightPreserving A p ψ) :
    ∃ Φ : MulAut A, ∀ x : H₁, Φ (x : A) = (ψ x : A) := by
  have hbase {K₁ K₂ : Subgroup A} (e : K₁ ≃* K₂) (h1 : K₁ = ⊤) :
      ∃ Φ : MulAut A, ∀ x : K₁, Φ (x : A) = (e x : A) := by
    subst h1
    have h2 : K₂ = ⊤ := Subgroup.eq_top_of_card_eq K₂
      ((Nat.card_congr e.toEquiv).symm.trans Subgroup.card_top)
    subst h2; exact ⟨Subgroup.topEquiv.symm.trans (e.trans Subgroup.topEquiv), fun _ ↦ rfl⟩
  suffices h : ∀ (d : ℕ) (H₁ H₂ : Subgroup A) (ψ : H₁ ≃* H₂),
      IsHeightPreserving A p ψ → Nat.card A - Nat.card H₁ ≤ d →
      ∃ Φ : MulAut A, ∀ x : H₁, Φ (x : A) = (ψ x : A) from
    h (Nat.card A - Nat.card H₁) H₁ H₂ ψ hψ le_rfl
  intro d; induction d with
  | zero =>
    intro H₁ H₂ ψ _ hd
    have hle : Nat.card H₁ ≤ Nat.card A :=
      (Subgroup.card_le_of_le (le_top : H₁ ≤ ⊤)).trans_eq Subgroup.card_top
    exact hbase ψ (Subgroup.eq_top_of_card_eq H₁ (by omega))
  | succ d ih =>
    intro H₁ H₂ ψ hψ hd
    by_cases htop : H₁ = ⊤
    · exact hbase ψ htop
    · obtain ⟨H₁', H₂', ψ', hlt, hψ', hext⟩ :=
        exists_step_extension_of_isHeightPreserving hp hA ψ hψ htop
      have hcard_lt : Nat.card H₁ < Nat.card H₁' := subgroup_card_lt_of_lt hlt
      have hcard_le : Nat.card H₁' ≤ Nat.card A :=
        (Subgroup.card_le_of_le (le_top : H₁' ≤ ⊤)).trans_eq Subgroup.card_top
      obtain ⟨Φ, hΦ⟩ := ih H₁' H₂' ψ' hψ' (by omega)
      exact ⟨Φ, fun x ↦ (hΦ ⟨x.1, hlt.le x.2⟩).trans (hext x)⟩

/-- Any two subgroups of a finite abelian $p$-group $A$ ($p$ prime) admitting a height-preserving
isomorphism are $A$-isomorphic. -/
theorem isGIsomorphic_of_isHeightPreserving {A : Type*} [CommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hA : IsPGroup p A) {H₁ H₂ : Subgroup A} (ψ : H₁ ≃* H₂)
    (hψ : IsHeightPreserving A p ψ) :
    IsGIsomorphic H₁ H₂ := by
  obtain ⟨Φ, hΦ⟩ := exists_mulAut_extends_of_isHeightPreserving hp hA ψ hψ
  refine isGIsomorphic_iff.mpr ⟨Φ, ?_⟩
  ext y; rw [Subgroup.mem_map]
  refine ⟨?_, fun hy ↦ ⟨(ψ.symm ⟨y, hy⟩ : A), (ψ.symm ⟨y, hy⟩).2, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    change Φ x ∈ H₂; rw [hΦ ⟨x, hx⟩]; exact (ψ ⟨x, hx⟩).2
  · change Φ (ψ.symm ⟨y, hy⟩ : A) = y; rw [hΦ]; simp

private lemma card_inf_powSubgroup_eq {A : Type*} [CommGroup A] [Finite A]
    {C₁ C₂ : Subgroup A} (hQ : Nonempty ((A ⧸ C₁) ≃* (A ⧸ C₂))) (n : ℕ) :
    Nat.card (C₁ ⊓ powSubgroup A n : Subgroup A) =
      Nat.card (C₂ ⊓ powSubgroup A n : Subgroup A) := by
  have hmul (C : Subgroup A) :
      Nat.card (powSubgroup A n) =
        Nat.card (powSubgroup (A ⧸ C) n) * Nat.card (C ⊓ powSubgroup A n : Subgroup A) := by
    let P := powSubgroup A n; let PQ := powSubgroup (A ⧸ C) n
    let f : P →* PQ :=
      { toFun := fun x ↦ ⟨QuotientGroup.mk x.1, by
          obtain ⟨y, hy⟩ := x.2; rw [powMonoidHom_apply] at hy
          exact ⟨QuotientGroup.mk y, by rw [powMonoidHom_apply, ← QuotientGroup.mk_pow, hy]⟩⟩
        map_one' := Subtype.ext rfl, map_mul' := fun _ _ ↦ Subtype.ext rfl }
    have hfsurj : Function.Surjective f := fun ⟨q, a, ha⟩ ↦ by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective C a
      refine ⟨⟨y ^ n, y, rfl⟩, Subtype.ext ?_⟩
      change QuotientGroup.mk (y ^ n) = q; rw [QuotientGroup.mk_pow]; exact ha
    have hfker : Nat.card f.ker = Nat.card (C ⊓ P : Subgroup A) :=
      Nat.card_congr
        { toFun := fun ⟨⟨x, hxP⟩, hxker⟩ ↦ ⟨x, (QuotientGroup.eq_one_iff x).mp
            (Subtype.ext_iff.mp (MonoidHom.mem_ker.mp hxker)), hxP⟩
          invFun := fun ⟨x, hxC, hxP⟩ ↦ ⟨⟨x, hxP⟩, MonoidHom.mem_ker.mpr
            (Subtype.ext ((QuotientGroup.eq_one_iff x).mpr hxC))⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    have hcard_f := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    rwa [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hfsurj).toEquiv, hfker]
      at hcard_f
  obtain ⟨eQ⟩ := hQ
  let ePQ : powSubgroup (A ⧸ C₁) n ≃* powSubgroup (A ⧸ C₂) n :=
    { toFun := fun x ↦ ⟨eQ x.1, by
        obtain ⟨a, ha⟩ := x.2; rw [powMonoidHom_apply] at ha
        exact ⟨eQ a, by rw [powMonoidHom_apply, ← map_pow, ha]⟩⟩
      invFun := fun x ↦ ⟨eQ.symm x.1, by
        obtain ⟨a, ha⟩ := x.2; rw [powMonoidHom_apply] at ha
        exact ⟨eQ.symm a, by rw [powMonoidHom_apply, ← map_pow, ha]⟩⟩
      left_inv := fun x ↦ Subtype.ext (eQ.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (eQ.apply_symm_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (eQ.map_mul x.1 y.1) }
  have h1 := hmul C₁; have h2 := hmul C₂
  rw [← Nat.card_congr ePQ.toEquiv, h1] at h2; exact Nat.mul_left_cancel Nat.card_pos h2

/-- If $C_1, C_2 \le A$ are isomorphic cyclic subgroups of a finite abelian $p$-group $A$
($p$ prime) with $A / C_1 \simeq^* A / C_2$, then $C_1$ and $C_2$ are $A$-isomorphic. -/
theorem isGIsomorphic_of_isCyclic_quotient_mulEquiv {A : Type*} [CommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hA : IsPGroup p A) {C₁ C₂ : Subgroup A}
    (hC₁ : IsCyclic C₁) (hC₂ : IsCyclic C₂)
    (hC : Nonempty (C₁ ≃* C₂)) (hQ : Nonempty ((A ⧸ C₁) ≃* (A ⧸ C₂))) :
    IsGIsomorphic C₁ C₂ := by
  obtain ⟨ψ⟩ := hC
  refine isGIsomorphic_of_isHeightPreserving hp hA ψ ((isHeightPreserving_iff ψ).mpr fun x k ↦ ?_)
  have hsub_card (C : Subgroup A) : Nat.card ((C ⊓ powSubgroup A (p ^ k)).subgroupOf C) =
      Nat.card (C ⊓ powSubgroup A (p ^ k) : Subgroup A) := Nat.card_congr
    { toFun := fun ⟨⟨x, hxC⟩, hx⟩ ↦ ⟨x, hxC, hx.2⟩
      invFun := fun ⟨x, hxC, hxP⟩ ↦ ⟨⟨x, hxC⟩, ⟨hxC, hxP⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hdir {D₁ D₂ : Subgroup A} [IsCyclic D₂] (e : D₁ ≃* D₂)
      (hcard : Nat.card (D₁ ⊓ powSubgroup A (p ^ k) : Subgroup A) =
        Nat.card (D₂ ⊓ powSubgroup A (p ^ k) : Subgroup A))
      (y : D₁) (hy : (y : A) ∈ powSubgroup A (p ^ k)) : (e y : A) ∈ powSubgroup A (p ^ k) := by
    have hKeq : ((D₁ ⊓ powSubgroup A (p ^ k)).subgroupOf D₁).map e.toMonoidHom =
        (D₂ ⊓ powSubgroup A (p ^ k)).subgroupOf D₂ := eq_of_card_eq_of_isCyclic <| by
      rw [Subgroup.card_map_of_injective e.injective, hsub_card D₁, hsub_card D₂, hcard]
    exact (hKeq ▸ Subgroup.mem_map_of_mem e.toMonoidHom ⟨y.2, hy⟩ :
      e y ∈ (D₂ ⊓ powSubgroup A (p ^ k)).subgroupOf D₂).2
  change (x : A) ∈ powSubgroup A (p ^ k) ↔ (ψ x : A) ∈ powSubgroup A (p ^ k)
  exact ⟨@hdir _ _ hC₂ ψ (card_inf_powSubgroup_eq hQ (p ^ k)) x, fun hx ↦ by
    simpa only [MulEquiv.symm_apply_apply] using
      @hdir _ _ hC₁ ψ.symm (card_inf_powSubgroup_eq hQ (p ^ k)).symm (ψ x) hx⟩

/-- **Proposition 1.1 of `[AT]` for finite abelian $p$-groups**: two cocyclic subgroups
$H, K \le G$ of a finite abelian $p$-group $G$ ($p$ prime) are $G$-isomorphic iff they are
isomorphic. -/
theorem isGIsomorphic_iff_nonempty_mulEquiv_of_isPGroup {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {H K : Subgroup G}
    (hH : IsCocyclic H) (hK : IsCocyclic K) :
    IsGIsomorphic H K ↔ Nonempty (H ≃* K) := by
  refine ⟨IsGIsomorphic.nonempty_mulEquiv, fun ⟨eHK⟩ ↦ ?_⟩
  let M := AlgebraicClosure ℚ
  obtain ⟨α⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G M
  obtain ⟨eQH⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (G ⧸ H) M
  obtain ⟨eQK⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (G ⧸ K) M
  let Gstar := G →* Mˣ
  have : Finite Gstar := Finite.of_equiv G α.symm.toEquiv
  let Hperp : Subgroup Gstar := (CommGroup.subgroupOrderIsoSubgroupMonoidHom G M H).ofDual
  let Kperp : Subgroup Gstar := (CommGroup.subgroupOrderIsoSubgroupMonoidHom G M K).ofDual
  let eHperp : Hperp ≃* (G ⧸ H) := (CommGroup.annihilatorMulEquivQuotientDual M H).trans eQH
  let eKperp : Kperp ≃* (G ⧸ K) := (CommGroup.annihilatorMulEquivQuotientDual M K).trans eQK
  have hcycQH : IsCyclic (G ⧸ H) := hH.isCyclic_quotient
  have hcycQK : IsCyclic (G ⧸ K) := hK.isCyclic_quotient
  have hcardQ : Nat.card (G ⧸ H) = Nat.card (G ⧸ K) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    rw [← Nat.card_congr eHK.toEquiv, h1] at h2; exact Nat.mul_right_cancel Nat.card_pos h2
  obtain ⟨Ψ, hΨ⟩ := isGIsomorphic_iff.mp <|
    isGIsomorphic_of_isCyclic_quotient_mulEquiv hp (hG.of_equiv α.symm)
      (isCyclic_of_surjective eHperp.symm eHperp.symm.surjective)
      (isCyclic_of_surjective eKperp.symm eKperp.symm.surjective)
      ⟨eHperp.trans ((mulEquivOfCyclicCardEq hcardQ).trans eKperp.symm)⟩
      ⟨(CommGroup.quotientAnnihilatorMulEquiv M H).trans
        ((eHK.dualMulEquiv M).symm.trans (CommGroup.quotientAnnihilatorMulEquiv M K).symm)⟩
  let D := CommGroup.monoidHomMonoidHomEquiv G M
  let θ : MulAut G := D.symm.trans ((Ψ.symm.dualMulEquiv M).trans D)
  have hθ_eval (g : G) (φ : Gstar) : φ (θ g) = (Ψ.symm φ) g := by
    change φ (D ((Ψ.symm.dualMulEquiv M) (D.symm g))) = (Ψ.symm φ) g
    rw [CommGroup.apply_monoidHomMonoidHomEquiv, MulEquiv.dualMulEquiv_apply,
      CommGroup.monoidHomMonoidHomEquiv_symm_apply_apply]
  have hθ_mem (g : G) : θ g ∈ K ↔ g ∈ H := by
    rw [← CommGroup.forall_monoidHom_apply_eq_one_iff M K,
      ← CommGroup.forall_monoidHom_apply_eq_one_iff M H]
    simp_rw [← CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff]
    change (∀ φ ∈ Kperp, φ (θ g) = 1) ↔ ∀ χ ∈ Hperp, χ g = 1
    simp_rw [hθ_eval]
    refine ⟨fun hK' χ hχ ↦ ?_, fun hH' φ hφ ↦ ?_⟩
    · have hΨχ : Ψ χ ∈ Kperp := hΨ ▸ Subgroup.mem_map_of_mem _ hχ
      simpa using hK' (Ψ χ) hΨχ
    · rcases Subgroup.mem_map.mp (hΨ.symm ▸ hφ : φ ∈ Hperp.map Ψ.toMonoidHom) with ⟨χ, hχ, rfl⟩
      simpa using hH' χ hχ
  refine isGIsomorphic_iff.mpr ⟨θ, ?_⟩
  ext x; rw [Subgroup.mem_map]
  exact ⟨fun ⟨g, hg, hgx⟩ ↦ hgx ▸ (hθ_mem g).mpr hg,
    fun hx ↦ ⟨θ.symm x, (hθ_mem (θ.symm x)).mp (by simpa using hx), θ.apply_symm_apply x⟩⟩

end KaplanskyExtension

end Papers.arxiv_2201_06366
