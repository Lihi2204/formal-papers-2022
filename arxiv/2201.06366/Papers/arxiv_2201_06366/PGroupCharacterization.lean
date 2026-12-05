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

public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import PaperLib.GroupTheory.Torsion.Homocyclic
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Order.Atoms
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Papers.arxiv_2201_06366.Defs
public import Papers.arxiv_2201_06366.ElementaryAbelian
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Tactic.TFAE
import Papers.arxiv_2201_06366.CharacterIdempotents
import Papers.arxiv_2201_06366.CocyclicCover
import Papers.arxiv_2201_06366.CocyclicWeight
import Papers.arxiv_2201_06366.CornerReduction
import Papers.arxiv_2201_06366.HomocyclicClassification
import Papers.arxiv_2201_06366.IdempotentAlgebra
import Papers.arxiv_2201_06366.KaplanskyExtension
import Papers.arxiv_2201_06366.MinimalIdeals
import TauCeti.RingTheory.Idempotents.Primitive.Basic


/-!
# Characterization of Abelian $p$-Group Codes by Weight, Weight Distribution, and Dimension

Formalization of Section 3 (*The case for $p$-groups*) of `arXiv:2201.06366` (*A characterization
of abelian group codes in terms of their parameters*, Fatma Altunbulak Aksu and İpek Tuvay):
equivalences between Conditions A, B, C and homocyclicity for cocyclic and minimal ideals in odd
$p$-group algebras, the $C_2$ over $\mathbb{F}_3$ and $C_3$ over $\mathbb{F}_4$ counterexamples,
the splitting-field characterization of elementary abelian $p$-groups on $\mathcal{I}_{\min}$,
and the `Multiplicative (ZMod 9)` erratum disproof for the intermediate proof step.

## Source correspondence

- `main.tex` Section 3 (lines 292–430): Theorem `main1A` (293–323),
  Example `prime2` (331–339), Corollary `qgenerator` (341–355), Theorem `dimension` (359–365),
  Corollary `qgenetarordim` (366–373), Example $C_3$ over $\mathbb{F}_4$ (377–396), Theorems on
  $\mathcal{I}_{\min}(\mathbb{F}G)$ (406–430), and the erratum disproof at line 419.
-/

public section

namespace Papers.arxiv_2201_06366

/-! ### 1. Semisimplicity and Shared Ideal-Comparison Helpers -/

/-- If `G` is a finite $p$-group ($p$ prime) and `F` is a finite field whose cardinality is
coprime to `p`, then `(Nat.card G : F) ≠ 0`. -/
theorem natCard_ne_zero_of_isPGroup_of_coprime {p : ℕ} (hp : p.Prime)
    {F G : Type*} [Field F] [Fintype F] [Group G] [Finite G]
    (hG : IsPGroup p G) (hcop : (Fintype.card F).Coprime p) :
    (Nat.card G : F) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := p) (G := G)).mp hG
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hn]
  · set pF : ℕ := ringChar F
    have _ : CharP F pF := ringChar.charP F
    obtain ⟨d, hpF, hd_card⟩ := FiniteField.card F pF
    intro hzero
    have hpF_dvd_pow : pF ∣ p ^ n := hn ▸ (ringChar.spec F (Nat.card G)).mp hzero
    have hpF_eq_p : pF = p :=
      ((hp.dvd_iff_eq hpF.ne_one).mp (hpF.dvd_of_dvd_pow hpF_dvd_pow)).symm
    have hp_dvd_cardF : p ∣ Fintype.card F := hd_card ▸ hpF_eq_p ▸ dvd_pow_self p d.ne_zero
    exact hp.ne_one (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hp_dvd_cardF dvd_rfl))

private lemma natCard_quotient_eq_of_card_eq {G : Type*} [Group G] [Finite G]
    {H₁ H₂ : Subgroup G} (hcard : Nat.card H₁ = Nat.card H₂) :
    Nat.card (G ⧸ H₁) = Nat.card (G ⧸ H₂) := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup H₁
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup H₂
  rw [hcard] at h1
  exact Nat.mul_right_cancel (Nat.card_pos (α := H₂)) (h1.symm.trans h2)

private lemma mapDomain_mulEquiv_subgroupIdem (F : Type*) {G H : Type*} [Field F]
    [Group G] [Group H] [Finite G] [Finite H] (e : G ≃* H) (L : Subgroup G) :
    MonoidAlgebra.mapDomain e (subgroupIdem F L) = subgroupIdem F (L.map e.toMonoidHom) := by
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite (L.map e.toMonoidHom)
  rw [subgroupIdem_eq_smul_sum, subgroupIdem_eq_smul_sum, MonoidAlgebra.mapDomain_smul]
  let eL : L ≃ L.map e.toMonoidHom :=
    { toFun l := ⟨e l.1, Subgroup.mem_map_of_mem _ l.2⟩
      invFun l := ⟨e.symm l.1, by rcases l.2 with ⟨x, hx, hxl⟩; simpa [← hxl] using hx⟩
      left_inv l := Subtype.ext (e.symm_apply_apply l.1)
      right_inv l := Subtype.ext (e.apply_symm_apply l.1) }
  rw [Nat.card_congr eL]
  congr 1
  change MonoidAlgebra.mapDomainRingHom F e.toMonoidHom
      (∑ t : L, MonoidAlgebra.single (t : G) 1) =
    ∑ t : L.map e.toMonoidHom, MonoidAlgebra.single (t : H) 1
  rw [map_sum]
  exact Fintype.sum_equiv eL _ _ fun l ↦ by
    change MonoidAlgebra.mapDomain e.toMonoidHom (MonoidAlgebra.single (l : G) (1 : F)) = _
    rw [MonoidAlgebra.mapDomain_single]; rfl

private lemma mapDomainRingEquiv_cocyclicIdem_bot (F : Type*) {C₁ C₂ : Type*} [Field F]
    [CommGroup C₁] [CommGroup C₂] [Fintype C₁] [Fintype C₂] (e : C₁ ≃* C₂) :
    MonoidAlgebra.mapDomainRingEquiv F e (cocyclicIdem F C₁ ⊥) = cocyclicIdem F C₂ ⊥ := by
  rw [MonoidAlgebra.mapDomainRingEquiv_eq_mapDomain, cocyclicIdem_def, cocyclicIdem_def,
    show (⊥ : Subgroup C₁).index = (⊥ : Subgroup C₂).index from by
      rw [Subgroup.index_bot, Subgroup.index_bot, Nat.card_congr e.toEquiv]]
  change MonoidAlgebra.mapDomainRingHom F e.toMonoidHom _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hlift : (cocyclicPrimeLift C₁ ⊥ S).map e.toMonoidHom = cocyclicPrimeLift C₂ ⊥ S := by
    ext y; simp only [Subgroup.mem_map_equiv, mem_cocyclicPrimeLift_iff, Subgroup.mem_bot,
      ← map_pow, map_eq_one_iff e.symm e.symm.injective]
  change MonoidAlgebra.mapDomain e
      ((-1 : F) ^ S.card • subgroupIdem F (cocyclicPrimeLift C₁ ⊥ S)) = _
  rw [MonoidAlgebra.mapDomain_smul, mapDomain_mulEquiv_subgroupIdem, hlift]

private lemma idealWeightDist_cocyclicIdeal_bot_eq_of_mulEquiv (F : Type*) {C₁ C₂ : Type*}
    [Field F] [CommGroup C₁] [CommGroup C₂] [Fintype C₁] [Fintype C₂] (e : C₁ ≃* C₂) :
    idealWeightDist (cocyclicIdeal F C₁ ⊥) = idealWeightDist (cocyclicIdeal F C₂ ⊥) := by
  classical
  ext w; rw [idealWeightDist_eq_card, idealWeightDist_eq_card]
  let Φ := MonoidAlgebra.mapDomainRingEquiv F e
  have himg : ∀ x : MonoidAlgebra F C₁,
      x ∈ cocyclicIdeal F C₁ ⊥ ↔ Φ x ∈ cocyclicIdeal F C₂ ⊥ := fun x ↦ by
    rw [cocyclicIdeal_def, cocyclicIdeal_def, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨Φ r, by rw [← mapDomainRingEquiv_cocyclicIdem_bot F e, ← map_mul, hr]⟩,
      fun ⟨r, hr⟩ ↦ ⟨Φ.symm r, by
        apply Φ.injective
        rw [map_mul, Φ.apply_symm_apply, mapDomainRingEquiv_cocyclicIdem_bot, hr]⟩⟩
  have hwt : ∀ x : MonoidAlgebra F C₁, wordWeight (Φ x) = wordWeight x := fun x ↦ by
    rw [wordWeight_eq_card_support, wordWeight_eq_card_support]
    have hsupp : (Φ x).coeff.support = x.coeff.support.map e.toEquiv.toEmbedding := by
      ext y; rw [Finset.mem_map, Finsupp.mem_support_iff, MonoidAlgebra.coeff_mapDomainRingEquiv]
      exact ⟨fun hy ↦ ⟨e.symm y, by simpa [Finsupp.equivMapDomain_apply] using hy,
          e.apply_symm_apply y⟩,
        fun ⟨a, ha, hay⟩ ↦ by subst hay; simpa [Finsupp.equivMapDomain_apply] using ha⟩
    rw [hsupp, Finset.card_map]
  exact Nat.card_congr
    { toFun x := ⟨Φ x.1, (himg x.1).mp x.2.1, (hwt x.1).trans x.2.2⟩
      invFun y := ⟨Φ.symm y.1, (himg (Φ.symm y.1)).mpr (by simpa using y.2.1), by
        have h := hwt (Φ.symm y.1); rw [Φ.apply_symm_apply] at h; exact h.symm.trans y.2.2⟩
      left_inv x := Subtype.ext (Φ.symm_apply_apply x.1)
      right_inv y := Subtype.ext (Φ.apply_symm_apply y.1) }

private lemma idealWeightDist_cocyclicIdeal_eq_of_card_eq (F G : Type*) [Field F] [CommGroup G]
    [Fintype G] {H₁ H₂ : Subgroup G} (hH₁ : IsCocyclic H₁) (hH₂ : IsCocyclic H₂)
    (hcard_eq : Nat.card H₁ = Nat.card H₂) (hG : (Nat.card G : F) ≠ 0) :
    idealWeightDist (cocyclicIdeal F G H₁) = idealWeightDist (cocyclicIdeal F G H₂) := by
  classical
  have _ := Fintype.ofFinite (G ⧸ H₁); have _ := Fintype.ofFinite (G ⧸ H₂)
  have _ : IsCyclic (G ⧸ H₁) := hH₁.isCyclic_quotient
  have _ : IsCyclic (G ⧸ H₂) := hH₂.isCyclic_quotient
  have hH₁_ne : (Nat.card H₁ : F) ≠ 0 := natCard_subgroup_ne_zero F H₁ hG
  have hH₂_ne : (Nat.card H₂ : F) ≠ 0 := natCard_subgroup_ne_zero F H₂ hG
  have hm₁ := cocyclicIdeal_mul_subgroupIdem_of_le (F := F) (G := G) le_rfl hH₁_ne
  have hm₂ := cocyclicIdeal_mul_subgroupIdem_of_le (F := F) (G := G) le_rfl hH₂_ne
  let eQ : (G ⧸ H₁) ≃* (G ⧸ H₂) :=
    mulEquivOfCyclicCardEq (natCard_quotient_eq_of_card_eq hcard_eq)
  ext m; by_cases hdvd : Nat.card H₁ ∣ m
  · obtain ⟨w, rfl⟩ := hdvd
    rw [idealWeightDist_quotientIdealOfCornerIdeal_mul F G H₁ hH₁_ne _ hm₁,
      quotientIdealOfCornerIdeal_cocyclicIdeal_self F G H₁ hH₁_ne, hcard_eq,
      idealWeightDist_quotientIdealOfCornerIdeal_mul F G H₂ hH₂_ne _ hm₂,
      quotientIdealOfCornerIdeal_cocyclicIdeal_self F G H₂ hH₂_ne]
    exact congrFun (idealWeightDist_cocyclicIdeal_bot_eq_of_mulEquiv F eQ) w
  · rw [idealWeightDist_quotientIdealOfCornerIdeal_of_not_dvd F G H₁ hH₁_ne _ hm₁ hdvd,
      idealWeightDist_quotientIdealOfCornerIdeal_of_not_dvd F G H₂ hH₂_ne _ hm₂
        (hcard_eq ▸ hdvd)]

private lemma restrictScalars_eq_span_of_idealDim_eq_one {F G : Type*} [Field F] [Monoid G]
    [Finite G] {I : Ideal (MonoidAlgebra F G)} (hdim : idealDim F I = 1)
    {e : MonoidAlgebra F G} (heI : e ∈ I) (he0 : e ≠ 0) :
    I.restrictScalars F = Submodule.span F {e} := by
  let _ := Fintype.ofFinite G
  have _ : Module.Finite F (MonoidAlgebra F G) :=
    (funCoeffLinearEquiv F G).symm.finiteDimensional
  rw [idealDim_def] at hdim
  refine (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heI)) ?_).symm
  rw [finrank_span_singleton he0]; exact hdim.symm

private lemma isAtom_of_idealDim_eq_one {F G : Type*} [Field F] [Monoid G] [Finite G]
    {I : Ideal (MonoidAlgebra F G)} (hdim : idealDim F I = 1) : IsAtom I := by
  let _ := Fintype.ofFinite G
  have _ : Module.Finite F (MonoidAlgebra F G) :=
    (funCoeffLinearEquiv F G).symm.finiteDimensional
  rw [idealDim_def] at hdim; change Module.finrank F (I.restrictScalars F) = 1 at hdim
  have hI_ne : I ≠ ⊥ := fun hbot ↦ by
    rw [show I.restrictScalars F = ⊥ from by subst hbot; rfl, finrank_bot] at hdim; omega
  refine ⟨hI_ne, fun J hJ_lt ↦ ?_⟩
  have hJ_lt' : J.restrictScalars F < I.restrictScalars F := lt_of_le_of_ne hJ_lt.le fun heq ↦
    hJ_lt.ne (SetLike.ext fun x ↦ (congrArg (x ∈ ·) heq).to_iff)
  have hJ_bot : J.restrictScalars F = ⊥ :=
    Submodule.finrank_eq_zero.mp (by have := Submodule.finrank_lt_finrank_of_lt hJ_lt'; omega)
  exact SetLike.ext fun x ↦ (congrArg (x ∈ ·) hJ_bot).to_iff

private lemma wordWeight_smul_of_ne_zero {F G : Type*} [Field F] [Fintype G]
    {c : F} (hc : c ≠ 0) (e : MonoidAlgebra F G) :
    wordWeight (c • e) = wordWeight e := by
  rw [wordWeight_eq_card_support, wordWeight_eq_card_support]
  congr 1; ext g; simp [MonoidAlgebra.coeff_smul, hc]

private lemma idealWeight_of_idealDim_eq_one {F G : Type*} [Field F] [Monoid G] [Fintype G]
    {I : Ideal (MonoidAlgebra F G)} (hdim : idealDim F I = 1)
    {e : MonoidAlgebra F G} (heI : e ∈ I) (he0 : e ≠ 0) :
    idealWeight I = wordWeight e := by
  have hspan := restrictScalars_eq_span_of_idealDim_eq_one hdim heI he0
  apply le_antisymm (idealWeight_le heI he0)
  rw [le_idealWeight_iff ((Submodule.ne_bot_iff _).mpr ⟨e, heI, he0⟩)]
  intro x hx hx0
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hx : x ∈ Submodule.span F {e})
  rw [wordWeight_smul_of_ne_zero (fun hc0 ↦ hx0 (by simp [hc0])) e]

private lemma idealWeightDist_eq_of_idealDim_eq_one {F G : Type*} [Field F] [Monoid G] [Fintype G]
    {I₁ I₂ : Ideal (MonoidAlgebra F G)} (hd₁ : idealDim F I₁ = 1) (hd₂ : idealDim F I₂ = 1)
    {e₁ e₂ : MonoidAlgebra F G} (he₁I : e₁ ∈ I₁) (he₁0 : e₁ ≠ 0)
    (he₂I : e₂ ∈ I₂) (he₂0 : e₂ ≠ 0) (hwe : wordWeight e₁ = wordWeight e₂) :
    idealWeightDist I₁ = idealWeightDist I₂ := by
  classical
  have hcard : ∀ (I : Ideal (MonoidAlgebra F G)), idealDim F I = 1 →
      ∀ (e : MonoidAlgebra F G), e ∈ I → e ≠ 0 → ∀ w : ℕ,
      idealWeightDist I w = Nat.card {c : F // (if c = 0 then 0 else wordWeight e) = w} := by
    intro I hd e heI he0 w
    have hspan := restrictScalars_eq_span_of_idealDim_eq_one hd heI he0
    have hinj : Function.Injective (fun c : F ↦ c • e) := smul_left_injective F he0
    have hmem : ∀ x : MonoidAlgebra F G, x ∈ I ↔ ∃ c : F, c • e = x := fun x ↦ by
      change x ∈ I.restrictScalars F ↔ _; rw [hspan, Submodule.mem_span_singleton]
    have hwt_c : ∀ c : F, wordWeight (c • e) = if c = 0 then 0 else wordWeight e := fun c ↦ by
      by_cases hc : c = 0 <;> simp [hc, wordWeight_smul_of_ne_zero]
    rw [idealWeightDist_eq_card]
    exact Nat.card_congr
      { toFun x := ⟨Classical.choose ((hmem x.1).mp x.2.1), by
          rw [← hwt_c, Classical.choose_spec ((hmem x.1).mp x.2.1)]; exact x.2.2⟩
        invFun c := ⟨c.1 • e, (hmem _).mpr ⟨c.1, rfl⟩, (hwt_c c.1).trans c.2⟩
        left_inv x := Subtype.ext (Classical.choose_spec ((hmem x.1).mp x.2.1))
        right_inv c := Subtype.ext <|
          hinj (Classical.choose_spec ((hmem (c.1 • e)).mp ((hmem _).mpr ⟨c.1, rfl⟩))) }
  ext w; rw [hcard I₁ hd₁ e₁ he₁I he₁0 w, hcard I₂ hd₂ e₂ he₂I he₂0 w, hwe]

private lemma idealDim_span_charIdempotent {F G : Type*} [Field F] [CommGroup G] [Fintype G]
    (hcard : (Nat.card G : F) ≠ 0) (χ : G →* Fˣ) :
    idealDim F (Ideal.span {TauCeti.charIdempotent χ}) = 1 := by
  classical
  let e := TauCeti.charIdempotent χ
  have hspan : (Ideal.span {e}).restrictScalars F = Submodule.span F {e} := by
    apply le_antisymm
    · intro y hy; change y ∈ Ideal.span {e} at hy
      rcases Ideal.mem_span_singleton.mp hy with ⟨r, rfl⟩
      have hr : r = ∑ g : G, r.coeff g • MonoidAlgebra.single g (1 : F) := by
        ext a; simp [MonoidAlgebra.coeff_sum]
      have hy_eq : e * r = (∑ g : G, r.coeff g * (χ g : F)) • e := by
        conv_lhs => rw [hr, Finset.mul_sum]
        dsimp only [e]
        simp_rw [mul_smul_comm, TauCeti.charIdempotent_mul_single, smul_smul, ← Finset.sum_smul]
      rw [hy_eq]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span rfl))
  rw [idealDim_def]; change Module.finrank F ((Ideal.span {e}).restrictScalars F) = 1
  rw [hspan, finrank_span_singleton (charIdempotent_ne_zero hcard χ)]

private lemma wordWeight_charIdempotent {F G : Type*} [Field F] [Group G] [Fintype G]
    (hcard : (Nat.card G : F) ≠ 0) (χ : G →* Fˣ) :
    wordWeight (TauCeti.charIdempotent χ) = Nat.card G := by
  rw [wordWeight_eq_card_support]
  have hsupp : (TauCeti.charIdempotent χ).coeff.support = Finset.univ := by
    ext g; simp only [Finsupp.mem_support_iff, ne_eq, Finset.mem_univ, iff_true,
      TauCeti.coeff_charIdempotent, Ring.inverse_eq_inv', mul_ne_zero_iff]
    exact ⟨inv_ne_zero hcard, Units.ne_zero _⟩
  rw [hsupp, Finset.card_univ, Nat.card_eq_fintype_card]

/-! ### 2. Homocyclicity Equivalences for Cocyclic and Minimal Ideals -/

/-- **Theorem `main1A` (`main.tex:293-323`)**: for a finite abelian $p$-group $G$ with odd prime
$p$ and a finite field $\mathbb{F}$ of order coprime to $p$, Condition A on
$\mathcal{I}_{\mathbb{F}G}$, Condition B on $\mathcal{I}_{\mathbb{F}G}$, and homocyclicity of
$G$ are equivalent. -/
theorem cocyclicIdealSet_pGroup_tfae {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (F G : Type*) [Field F] [Fintype F] (hcop : (Fintype.card F).Coprime p)
    [CommGroup G] [Fintype G] (hG : IsPGroup p G) :
    List.TFAE [
      ConditionA (cocyclicIdealSet F G),
      ConditionB (cocyclicIdealSet F G),
      IsHomocyclic G
    ] := by
  have hcard : (Nat.card G : F) ≠ 0 := natCard_ne_zero_of_isPGroup_of_coprime hp hG hcop
  have hp_odd' : Odd p := Nat.odd_iff.mpr ((hp.eq_two_or_odd).resolve_left hp_odd)
  tfae_have 1 → 2 := fun hA ↦ conditionB_of_conditionA hA
  tfae_have 2 → 3 := fun hB ↦ by
    by_contra hnot
    obtain ⟨H₁, H₂, hH₁, hH₂, hnot_iso, hcard_eq⟩ :=
      exists_not_mulEquiv_cocyclic_of_not_isHomocyclic_pGroup hp hG hnot
    have hnot_equiv : ¬ IsGEquivalent (cocyclicIdeal F G H₁) (cocyclicIdeal F G H₂) :=
      fun h ↦ hnot_iso ((isGIsomorphic_iff_nonempty_mulEquiv_of_isPGroup hp hG hH₁ hH₂).mp
        ((isGEquivalent_cocyclicIdeal_iff F G (Or.inl hH₁) (Or.inl hH₂) hcard).mp h))
    exact hnot_equiv ((conditionB_iff.mp hB _
      ((mem_cocyclicIdealSet_iff F G _).mpr ⟨H₁, Or.inl hH₁, rfl⟩) _
      ((mem_cocyclicIdealSet_iff F G _).mpr ⟨H₂, Or.inl hH₂, rfl⟩)).mpr
      (idealWeightDist_cocyclicIdeal_eq_of_card_eq F G hH₁ hH₂ hcard_eq hcard))
  tfae_have 3 → 1 := fun hhom ↦ conditionA_iff.mpr fun I₁ hI₁ I₂ hI₂ ↦ by
    refine ⟨fun h ↦ h.idealWeight_eq, fun hwt ↦ ?_⟩
    rcases (mem_cocyclicIdealSet_iff F G I₁).mp hI₁ with ⟨H₁, hH₁, rfl⟩
    rcases (mem_cocyclicIdealSet_iff F G I₂).mp hI₂ with ⟨H₂, hH₂, rfl⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := p) (G := G)).mp hG
    have hoddG : Odd (Nat.card G) := hn ▸ hp_odd'.pow
    rcases hH₁ with hcc₁ | rfl <;> rcases hH₂ with hcc₂ | rfl
    · rw [idealWeight_cocyclicIdeal_of_isPGroup p hp F G hG H₁ hcc₁ hcard,
        idealWeight_cocyclicIdeal_of_isPGroup p hp F G hG H₂ hcc₂ hcard] at hwt
      have hiso := cocyclic_homocyclic_pGroup_card_eq hp hG hhom hcc₁ hcc₂
        (Nat.mul_left_cancel (by decide) hwt)
      exact (isGEquivalent_cocyclicIdeal_iff F G (Or.inl hcc₁) (Or.inl hcc₂) hcard).mpr
        ((isGIsomorphic_iff_nonempty_mulEquiv_of_isPGroup hp hG hcc₁ hcc₂).mpr hiso)
    · rw [idealWeight_cocyclicIdeal_of_isPGroup p hp F G hG H₁ hcc₁ hcard,
        idealWeight_cocyclicIdeal_top F G hcard] at hwt
      exact absurd (hwt ▸ even_two_mul (Nat.card H₁)) (Nat.not_even_iff_odd.mpr hoddG)
    · rw [idealWeight_cocyclicIdeal_top F G hcard,
        idealWeight_cocyclicIdeal_of_isPGroup p hp F G hG H₂ hcc₂ hcard] at hwt
      exact absurd (hwt.symm ▸ even_two_mul (Nat.card H₂)) (Nat.not_even_iff_odd.mpr hoddG)
    · exact IsGEquivalent.refl _
  tfae_finish

/-- **Corollary `qgenerator` (`main.tex:341-355`)**: when $|F|$ generates
$(\mathbb{Z}/\exp(G)\mathbb{Z})^\times$, Condition A on minimal ideals, Condition B on minimal
ideals, and homocyclicity of $G$ are equivalent. -/
theorem isAtom_pGroup_tfae_of_zmod_exponent_gen {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (F G : Type*) [Field F] [Fintype F] (hcop : (Fintype.card F).Coprime p)
    [CommGroup G] [Fintype G] (hG : IsPGroup p G)
    (hq : ∀ u : (ZMod (Monoid.exponent G))ˣ, ∃ k : ℕ,
      ((Fintype.card F : ZMod (Monoid.exponent G)) ^ k : ZMod (Monoid.exponent G)) = u) :
    List.TFAE [
      ConditionA {I : Ideal (MonoidAlgebra F G) | IsAtom I},
      ConditionB {I : Ideal (MonoidAlgebra F G) | IsAtom I},
      IsHomocyclic G
    ] := by
  have hcard : (Nat.card G : F) ≠ 0 := natCard_ne_zero_of_isPGroup_of_coprime hp hG hcop
  rw [← cocyclicIdealSet_eq_setOf_isAtom p hp F G hG hcard hq]
  exact cocyclicIdealSet_pGroup_tfae hp hp_odd F G hcop hG

/-- **Theorem `dimension` (`main.tex:359-365`)**: Condition C holds on
$\mathcal{I}_{\mathbb{F}G}$ if and only if $G$ is homocyclic. -/
theorem conditionC_cocyclicIdealSet_pGroup_iff {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (F G : Type*) [Field F] [Fintype F] (hcop : (Fintype.card F).Coprime p)
    [CommGroup G] [Fintype G] (hG : IsPGroup p G) :
    ConditionC (cocyclicIdealSet F G) ↔ IsHomocyclic G := by
  have hcard : (Nat.card G : F) ≠ 0 := natCard_ne_zero_of_isPGroup_of_coprime hp hG hcop
  have hp_odd' : Odd p := Nat.odd_iff.mpr ((hp.eq_two_or_odd).resolve_left hp_odd)
  constructor
  · intro hC; by_contra hnot
    obtain ⟨H₁, H₂, hH₁, hH₂, hnot_iso, hcard_eq⟩ :=
      exists_not_mulEquiv_cocyclic_of_not_isHomocyclic_pGroup hp hG hnot
    have hnot_equiv : ¬ IsGEquivalent (cocyclicIdeal F G H₁) (cocyclicIdeal F G H₂) :=
      fun h ↦ hnot_iso ((isGIsomorphic_iff_nonempty_mulEquiv_of_isPGroup hp hG hH₁ hH₂).mp
        ((isGEquivalent_cocyclicIdeal_iff F G (Or.inl hH₁) (Or.inl hH₂) hcard).mp h))
    have hdim : idealDim F (cocyclicIdeal F G H₁) = idealDim F (cocyclicIdeal F G H₂) := by
      rw [idealDim_cocyclicIdeal F G H₁ (Or.inl hH₁) hcard,
        idealDim_cocyclicIdeal F G H₂ (Or.inl hH₂) hcard,
        Subgroup.index_eq_card, Subgroup.index_eq_card, natCard_quotient_eq_of_card_eq hcard_eq]
    exact hnot_equiv ((conditionC_iff.mp hC _
      ((mem_cocyclicIdealSet_iff F G _).mpr ⟨H₁, Or.inl hH₁, rfl⟩) _
      ((mem_cocyclicIdealSet_iff F G _).mpr ⟨H₂, Or.inl hH₂, rfl⟩)).mpr hdim)
  · intro hhom
    refine conditionC_iff.mpr fun I₁ hI₁ I₂ hI₂ ↦ ⟨fun h ↦ h.idealDim_eq, fun hdim ↦ ?_⟩
    rcases (mem_cocyclicIdealSet_iff F G I₁).mp hI₁ with ⟨H₁, hH₁, rfl⟩
    rcases (mem_cocyclicIdealSet_iff F G I₂).mp hI₂ with ⟨H₂, hH₂, rfl⟩
    have : Fact p.Prime := ⟨hp⟩
    have hdim_top : idealDim F (cocyclicIdeal F G ⊤) = 1 := by
      rw [idealDim_cocyclicIdeal F G ⊤ (Or.inr rfl) hcard, Subgroup.index_top, Nat.totient_one]
    have heven_cc : ∀ {H : Subgroup G}, IsCocyclic H →
        Even (idealDim F (cocyclicIdeal F G H)) ∧
          idealDim F (cocyclicIdeal F G H) = (p - 1) * (cocyclicCover G p H).index ∧
          H.index = p * (cocyclicCover G p H).index := fun {H} hcc ↦ by
      have hmul : H.index = p * (cocyclicCover G p H).index := by
        have h1 := Subgroup.card_mul_index H
        have h2 := Subgroup.card_mul_index (cocyclicCover G p H)
        rw [card_cocyclicCover_of_isCocyclic hp hG hcc] at h2
        exact Nat.mul_left_cancel Nat.card_pos (show Nat.card H * H.index =
          Nat.card H * (p * (cocyclicCover G p H).index) by linear_combination h1 - h2)
      have hdim_cc : idealDim F (cocyclicIdeal F G H) =
          (p - 1) * (cocyclicCover G p H).index := by
        rw [idealDim_cocyclicIdeal_of_isPGroup p hp F G hG H hcc hcard, hmul,
          Nat.sub_mul, Nat.one_mul]
      have hp_sub : Even (p - 1) := by obtain ⟨k, hk⟩ := hp_odd'; exact ⟨k, by omega⟩
      exact ⟨hdim_cc ▸ hp_sub.mul_right _, hdim_cc, hmul⟩
    rcases hH₁ with hcc₁ | rfl <;> rcases hH₂ with hcc₂ | rfl
    · obtain ⟨_, hd₁, hm₁⟩ := heven_cc hcc₁; obtain ⟨_, hd₂, hm₂⟩ := heven_cc hcc₂
      rw [hd₁, hd₂] at hdim
      have hidx : H₁.index = H₂.index := by
        rw [hm₁, hm₂, Nat.mul_left_cancel (Nat.sub_pos_of_lt hp.one_lt) hdim]
      have hcard_eq : Nat.card H₁ = Nat.card H₂ := by
        have h1 := Subgroup.card_mul_index H₁; have h2 := Subgroup.card_mul_index H₂
        rw [hidx] at h1; exact Nat.mul_right_cancel Subgroup.index_pos (h1.trans h2.symm)
      have hiso := cocyclic_homocyclic_pGroup_card_eq hp hG hhom hcc₁ hcc₂ hcard_eq
      exact (isGEquivalent_cocyclicIdeal_iff F G (Or.inl hcc₁) (Or.inl hcc₂) hcard).mpr
        ((isGIsomorphic_iff_nonempty_mulEquiv_of_isPGroup hp hG hcc₁ hcc₂).mpr hiso)
    · rw [hdim_top] at hdim; exact absurd (hdim ▸ (heven_cc hcc₁).1) (by decide)
    · rw [hdim_top] at hdim; exact absurd (hdim.symm ▸ (heven_cc hcc₂).1) (by decide)
    · exact IsGEquivalent.refl _

/-- **Corollary `qgenetarordim` (`main.tex:366-373`)**: when $|F|$ generates
$(\mathbb{Z}/\exp(G)\mathbb{Z})^\times$, Condition C holds on the set of minimal ideals of
$\mathbb{F}G$ if and only if $G$ is homocyclic. -/
theorem conditionC_isAtom_pGroup_iff_of_zmod_exponent_gen {p : ℕ} (hp : p.Prime)
    (hp_odd : p ≠ 2) (F G : Type*) [Field F] [Fintype F] (hcop : (Fintype.card F).Coprime p)
    [CommGroup G] [Finite G] (hG : IsPGroup p G)
    (hq : ∀ u : (ZMod (Monoid.exponent G))ˣ, ∃ k : ℕ,
      ((Fintype.card F : ZMod (Monoid.exponent G)) ^ k : ZMod (Monoid.exponent G)) = u) :
    ConditionC {I : Ideal (MonoidAlgebra F G) | IsAtom I} ↔ IsHomocyclic G := by
  let _ := Fintype.ofFinite G
  have hcard : (Nat.card G : F) ≠ 0 := natCard_ne_zero_of_isPGroup_of_coprime hp hG hcop
  rw [← cocyclicIdealSet_eq_setOf_isAtom p hp F G hG hcard hq]
  exact conditionC_cocyclicIdealSet_pGroup_iff hp hp_odd F G hcop hG

/-! ### 3. Counterexamples: $C_2$ over $\mathbb{F}_3$ and $C_3$ over $\mathbb{F}_4$ -/

/-- **Example `prime2` (`main.tex:331-339`)**: for $G = C_2$ and $\mathbb{F}_3$, $G$ is
homocyclic, $I_1 = I_G$ and $I_2 = I_\perp$ are generated by $2 + 2a$ and $2 + a$, both have
minimum weight $2$, dimension $1$, and identical weight distributions, yet are not $G$-equivalent,
so Conditions A, B, and C fail on $\mathcal{I}_{\mathbb{F}_3 C_2}$. -/
theorem example_c2_zmod3 :
    let F := ZMod 3
    let G := Multiplicative (ZMod 2)
    let a : G := Multiplicative.ofAdd (1 : ZMod 2)
    let I₁ : Ideal (MonoidAlgebra F G) := cocyclicIdeal F G ⊤
    let I₂ : Ideal (MonoidAlgebra F G) := cocyclicIdeal F G ⊥
    IsHomocyclic G ∧ I₁ ∈ cocyclicIdealSet F G ∧ I₂ ∈ cocyclicIdealSet F G ∧
      cocyclicIdem F G ⊤ = MonoidAlgebra.single 1 (2 : F) + MonoidAlgebra.single a (2 : F) ∧
      cocyclicIdem F G ⊥ = MonoidAlgebra.single 1 (2 : F) + MonoidAlgebra.single a (1 : F) ∧
      idealWeight I₁ = 2 ∧ idealWeight I₂ = 2 ∧
      idealWeightDist I₁ = idealWeightDist I₂ ∧
      idealDim F I₁ = 1 ∧ idealDim F I₂ = 1 ∧
      ¬ IsGEquivalent I₁ I₂ ∧ ¬ ConditionA (cocyclicIdealSet F G) ∧
      ¬ ConditionB (cocyclicIdealSet F G) ∧ ¬ ConditionC (cocyclicIdealSet F G) := by
  classical
  intro F G a I₁ I₂
  have hcard : (Nat.card G : F) ≠ 0 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide
  have hhom : IsHomocyclic G := (isHomocyclic_iff G).mpr ⟨1, 2, by decide, ⟨{
    toFun x _ := x, invFun f := f 0, left_inv _ := rfl,
    right_inv f := funext fun i ↦ by fin_cases i; rfl, map_mul' _ _ := rfl }⟩⟩
  have hbot_cc : IsCocyclic (⊥ : Subgroup G) := (isCocyclic_iff_of_comm).mpr
    ⟨fun h ↦ absurd (congrArg Multiplicative.toAdd
      (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top a))) (by decide),
     isCyclic_of_surjective (QuotientGroup.mk' ⊥) (QuotientGroup.mk'_surjective _)⟩
  have hG_cases : ∀ g : G, g = 1 ∨ g = a := fun g ↦ by
    obtain ⟨z, hz⟩ := Multiplicative.ofAdd.surjective g
    fin_cases z <;> [exact Or.inl hz.symm; exact Or.inr hz.symm]
  have ha_ne1 : a ≠ 1 := fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)
  have hcard_top : Nat.card (⊤ : Subgroup G) = 2 := by
    rw [Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have h2inv : (2 : F)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
  have he₁ : cocyclicIdem F G ⊤ =
      MonoidAlgebra.single 1 (2 : F) + MonoidAlgebra.single a (2 : F) := by
    rw [cocyclicIdem_top]; ext g
    rw [subgroupIdem_coeff, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      ite_eq_left_iff.mpr fun h ↦ absurd (Subgroup.mem_top g) h, hcard_top]
    rcases hG_cases g with rfl | rfl <;> simp [ha_ne1, ha_ne1.symm, h2inv]
  have he₂ : cocyclicIdem F G ⊥ =
      MonoidAlgebra.single 1 (2 : F) + MonoidAlgebra.single a (1 : F) := by
    have hidx : (⊥ : Subgroup G).index = 2 := by
      rw [Subgroup.index_bot, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hpow : (2 : ℕ).primeFactors.powerset = {∅, {2}} := by
      rw [Nat.Prime.primeFactors Nat.prime_two]; ext s; simp [Finset.subset_singleton_iff]
    have hcov : cocyclicPrimeLift G ⊥ {2} = ⊤ := by
      ext g; rw [mem_cocyclicPrimeLift_iff, Finset.prod_singleton, Subgroup.mem_bot]
      refine iff_of_true ?_ (Subgroup.mem_top g)
      rcases hG_cases g with rfl | rfl <;> exact Multiplicative.toAdd.injective (by decide)
    rw [cocyclicIdem_def, hidx, hpow, Finset.sum_pair (by decide : (∅ : Finset ℕ) ≠ {2}),
      Finset.card_empty, Finset.card_singleton, pow_zero, one_smul, pow_one, neg_one_smul,
      cocyclicPrimeLift_empty, hcov]
    ext g
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_neg, Finsupp.neg_apply,
      subgroupIdem_coeff, subgroupIdem_coeff, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      ite_eq_left_iff.mpr fun h ↦ absurd (Subgroup.mem_top g) h, Subgroup.mem_bot,
      Subgroup.card_bot, hcard_top]
    rcases hG_cases g with rfl | rfl
    · split_ifs with h
      · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne ha_ne1.symm, Nat.cast_one,
          inv_one, Nat.cast_ofNat, h2inv]; decide
      · exact absurd rfl h
    · split_ifs with h
      · exact absurd h ha_ne1
      · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne ha_ne1, Nat.cast_ofNat,
          h2inv]; decide
  have hw_e : ∀ (c : F), c ≠ 0 →
      wordWeight (MonoidAlgebra.single (1 : G) (2 : F) + MonoidAlgebra.single a c) = 2 := by
    intro c hc; rw [wordWeight_eq_card_support]
    have hs : (MonoidAlgebra.single (1 : G) (2 : F) + MonoidAlgebra.single a c).coeff.support =
        {1, a} := by
      ext g; rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_add, Finsupp.add_apply,
        MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finset.mem_insert,
        Finset.mem_singleton]
      rcases hG_cases g with rfl | rfl
      · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne ha_ne1.symm, add_zero]
        exact iff_of_true (by decide) (Or.inl rfl)
      · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne ha_ne1, zero_add]
        exact iff_of_true hc (Or.inr rfl)
    rw [hs, Finset.card_pair ha_ne1.symm]
  have hw₁_e : wordWeight (cocyclicIdem F G ⊤) = 2 := he₁ ▸ hw_e 2 (by decide)
  have hw₂_e : wordWeight (cocyclicIdem F G ⊥) = 2 := he₂ ▸ hw_e 1 one_ne_zero
  have hd₁ : idealDim F I₁ = 1 := by
    rw [idealDim_cocyclicIdeal F G ⊤ (Or.inr rfl) hcard, Subgroup.index_top, Nat.totient_one]
  have hd₂ : idealDim F I₂ = 1 := by
    rw [idealDim_cocyclicIdeal F G ⊥ (Or.inl hbot_cc) hcard, Subgroup.index_bot,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.totient_prime Nat.prime_two]
  have hI₁_mem : I₁ ∈ cocyclicIdealSet F G :=
    (mem_cocyclicIdealSet_iff F G _).mpr ⟨⊤, Or.inr rfl, rfl⟩
  have hI₂_mem : I₂ ∈ cocyclicIdealSet F G :=
    (mem_cocyclicIdealSet_iff F G _).mpr ⟨⊥, Or.inl hbot_cc, rfl⟩
  have hne₁ : cocyclicIdem F G ⊤ ≠ 0 := cocyclicIdem_ne_zero F G ⊤ (Or.inr rfl) hcard
  have hne₂ : cocyclicIdem F G ⊥ ≠ 0 := cocyclicIdem_ne_zero F G ⊥ (Or.inl hbot_cc) hcard
  have hmem₁ : cocyclicIdem F G ⊤ ∈ I₁ := by
    dsimp [I₁]; rw [cocyclicIdeal_def]; exact Ideal.subset_span rfl
  have hmem₂ : cocyclicIdem F G ⊥ ∈ I₂ := by
    dsimp [I₂]; rw [cocyclicIdeal_def]; exact Ideal.subset_span rfl
  have hw₁ : idealWeight I₁ = 2 := (idealWeight_of_idealDim_eq_one hd₁ hmem₁ hne₁).trans hw₁_e
  have hw₂ : idealWeight I₂ = 2 := (idealWeight_of_idealDim_eq_one hd₂ hmem₂ hne₂).trans hw₂_e
  have hdist : idealWeightDist I₁ = idealWeightDist I₂ :=
    idealWeightDist_eq_of_idealDim_eq_one hd₁ hd₂ hmem₁ hne₁ hmem₂ hne₂ (hw₁_e.trans hw₂_e.symm)
  have hnot_eq : ¬ IsGEquivalent I₁ I₂ := fun h ↦ by
    have hceq := ((isGEquivalent_cocyclicIdeal_iff F G
      (Or.inr rfl) (Or.inl hbot_cc) hcard).mp h).card_eq
    rw [hcard_top, Subgroup.card_bot] at hceq; omega
  refine ⟨hhom, hI₁_mem, hI₂_mem, he₁, he₂, hw₁, hw₂, hdist, hd₁, hd₂, hnot_eq,
    fun hA ↦ hnot_eq ((conditionA_iff.mp hA I₁ hI₁_mem I₂ hI₂_mem).mpr (hw₁.trans hw₂.symm)),
    fun hB ↦ hnot_eq ((conditionB_iff.mp hB I₁ hI₁_mem I₂ hI₂_mem).mpr hdist),
    fun hC ↦ hnot_eq ((conditionC_iff.mp hC I₁ hI₁_mem I₂ hI₂_mem).mpr (hd₁.trans hd₂.symm))⟩

/-- **Example $C_3$ over $\mathbb{F}_4$ (`main.tex:377-396`)**: over the splitting field
$\mathbb{F}_4 = \mathrm{GaloisField}\;2\;2$ of $G = C_3$, there exist minimal ideals $I_0$ and
$I_1$ with equal weight $3$, equal dimension $1$, and identical weight distributions, yet not
$G$-equivalent; hence Conditions A, B, and C fail on the minimal ideals of $\mathbb{F}_4 C_3$. -/
theorem example_c3_galoisField_2_2 :
    let F := GaloisField 2 2
    let G := Multiplicative (ZMod 3)
    let I₀ : Ideal (MonoidAlgebra F G) := Ideal.span {(TauCeti.charIdempotent (1 : G →* Fˣ))}
    ∃ χ₁ : G →* Fˣ, χ₁ ≠ 1 ∧
      let I₁ : Ideal (MonoidAlgebra F G) := Ideal.span {(TauCeti.charIdempotent χ₁)}
      IsHomocyclic G ∧ IsAtom I₀ ∧ IsAtom I₁ ∧
        idealWeight I₀ = 3 ∧ idealWeight I₁ = 3 ∧ idealDim F I₀ = 1 ∧ idealDim F I₁ = 1 ∧
        idealWeightDist I₀ = idealWeightDist I₁ ∧ ¬ IsGEquivalent I₀ I₁ ∧
        ¬ ConditionA {I : Ideal (MonoidAlgebra F G) | IsAtom I} ∧
        ¬ ConditionB {I : Ideal (MonoidAlgebra F G) | IsAtom I} ∧
        ¬ ConditionC {I : Ideal (MonoidAlgebra F G) | IsAtom I} := by
  classical
  intro F G I₀; let _ := Fintype.ofFinite F
  have hF_card : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by decide)
  have h2 : (2 : F) = 0 := (map_ofNat (algebraMap (ZMod 2) F) 2).symm.trans <| by
    rw [show (2 : ZMod 2) = 0 by decide, map_zero]
  have hG_card : Nat.card G = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcard : (Nat.card G : F) ≠ 0 := by
    rw [hG_card, show ((3 : ℕ) : F) = 2 + 1 by norm_num, h2, zero_add]; exact one_ne_zero
  have hunits_card : Fintype.card Fˣ = 3 := by
    have h := Fintype.card_units (α := F); omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card 3 (by rw [hunits_card])
  have hu_ne1 : u ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hu_ord; omega
  let χ₁ : G →* Fˣ :=
    { toFun x := u ^ x.toAdd.val, map_one' := by simp
      map_mul' x y := by
        rw [toAdd_mul, ZMod.val_add, ← pow_add]
        have h := pow_mod_orderOf u (x.toAdd.val + y.toAdd.val)
        rwa [hu_ord] at h }
  have hχ₁_ne1 : χ₁ ≠ 1 := fun h ↦ hu_ne1 <| by
    simpa [χ₁, ZMod.val_one] using DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 3))
  refine ⟨χ₁, hχ₁_ne1, ?_⟩; intro I₁
  have hhom : IsHomocyclic G := (isHomocyclic_iff G).mpr ⟨1, 3, by decide, ⟨{
    toFun x _ := x, invFun f := f 0, left_inv _ := rfl,
    right_inv f := funext fun i ↦ by fin_cases i; rfl, map_mul' _ _ := rfl }⟩⟩
  have hd₀ : idealDim F I₀ = 1 := idealDim_span_charIdempotent hcard 1
  have hd₁ : idealDim F I₁ = 1 := idealDim_span_charIdempotent hcard χ₁
  have ha₀ : IsAtom I₀ := isAtom_of_idealDim_eq_one hd₀
  have ha₁ : IsAtom I₁ := isAtom_of_idealDim_eq_one hd₁
  have he₀ : TauCeti.charIdempotent (1 : G →* Fˣ) ≠ 0 := charIdempotent_ne_zero hcard 1
  have he₁ : TauCeti.charIdempotent χ₁ ≠ 0 := charIdempotent_ne_zero hcard χ₁
  have hw₀ : idealWeight I₀ = 3 :=
    (idealWeight_of_idealDim_eq_one hd₀ (Ideal.subset_span rfl) he₀).trans
      ((wordWeight_charIdempotent hcard 1).trans hG_card)
  have hw₁ : idealWeight I₁ = 3 :=
    (idealWeight_of_idealDim_eq_one hd₁ (Ideal.subset_span rfl) he₁).trans
      ((wordWeight_charIdempotent hcard χ₁).trans hG_card)
  have hdist : idealWeightDist I₀ = idealWeightDist I₁ :=
    idealWeightDist_eq_of_idealDim_eq_one hd₀ hd₁ (Ideal.subset_span rfl) he₀
      (Ideal.subset_span rfl) he₁
      ((wordWeight_charIdempotent hcard 1).trans (wordWeight_charIdempotent hcard χ₁).symm)
  have hnot_eq : ¬ IsGEquivalent I₀ I₁ := fun h ↦ by
    rcases isGEquivalent_iff.mp h with ⟨φ, hφ⟩
    have himg : MonoidAlgebra.mapDomain φ (TauCeti.charIdempotent (1 : G →* Fˣ)) =
        TauCeti.charIdempotent (1 : G →* Fˣ) := by rw [mapDomain_mulAut_charIdempotent]; congr 1
    have hmem : TauCeti.charIdempotent (1 : G →* Fˣ) ∈ I₁ :=
      himg ▸ hφ ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
    have hmul := (TauCeti.mem_span_singleton_iff_mul_eq_self
      (TauCeti.isIdempotentElem_charIdempotent _)).mp hmem
    rw [TauCeti.charIdempotent_mul_charIdempotent_of_ne hχ₁_ne1.symm] at hmul
    exact he₀ hmul.symm
  refine ⟨hhom, ha₀, ha₁, hw₀, hw₁, hd₀, hd₁, hdist, hnot_eq,
    fun hA ↦ hnot_eq ((conditionA_iff.mp hA I₀ ha₀ I₁ ha₁).mpr (hw₀.trans hw₁.symm)),
    fun hB ↦ hnot_eq ((conditionB_iff.mp hB I₀ ha₀ I₁ ha₁).mpr hdist),
    fun hC ↦ hnot_eq ((conditionC_iff.mp hC I₀ ha₀ I₁ ha₁).mpr (hd₀.trans hd₁.symm))⟩

/-! ### 4. Splitting-Field Characterization of Elementary Abelian $p$-Groups -/

private lemma orderOf_character_eq_natCard_quotient_ker {F G : Type*} [Field F] [Finite F]
    [CommGroup G] (χ : G →* Fˣ) :
    orderOf χ = Nat.card (G ⧸ χ.ker) := by
  let _ := Fintype.ofFinite F
  have _ : IsCyclic χ.range := inferInstance
  have hexp : orderOf χ = Monoid.exponent χ.range := Nat.dvd_antisymm
    ((orderOf_dvd_iff_pow_eq_one).mpr <| MonoidHom.ext fun g ↦ congrArg Subtype.val
      (Monoid.pow_exponent_eq_one (⟨χ g, MonoidHom.mem_range.mpr ⟨g, rfl⟩⟩ : χ.range)))
    (Monoid.exponent_dvd_of_forall_pow_eq_one fun ⟨_, g, rfl⟩ ↦ Subtype.ext <| by
      rw [Subgroup.coe_pow, ← MonoidHom.pow_apply, pow_orderOf_eq_one, MonoidHom.one_apply,
        Subgroup.coe_one])
  rw [hexp, IsCyclic.exponent_eq_card]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivRange χ).symm.toEquiv

private lemma not_isGEquivalent_of_orderOf_ne {F G : Type*} [Field F] [Finite F]
    [CommGroup G] [Fintype G] [HasEnoughRootsOfUnity F (Monoid.exponent G)]
    (hcard : (Nat.card G : F) ≠ 0) {χ₁ χ₂ : G →* Fˣ} (hord : orderOf χ₁ ≠ orderOf χ₂) :
    ¬ IsGEquivalent (Ideal.span {TauCeti.charIdempotent χ₁})
      (Ideal.span {TauCeti.charIdempotent χ₂}) := fun heq ↦ by
  have hiso := (isGEquivalent_span_charIdempotent_iff F G hcard χ₁ χ₂).mp heq
  rw [orderOf_character_eq_natCard_quotient_ker χ₁,
    orderOf_character_eq_natCard_quotient_ker χ₂] at hord
  exact hord (natCard_quotient_eq_of_card_eq hiso.card_eq)

private lemma isGEquivalent_of_isElementaryAbelianPGroup {F G : Type*} [Field F]
    [CommGroup G] [Fintype G] [HasEnoughRootsOfUnity F (Monoid.exponent G)] {p : ℕ}
    (hp : p.Prime) (hEA : Group.IsElementaryAbelianPGroup p G)
    {I₁ I₂ : Ideal (MonoidAlgebra F G)}
    (hI₁ : I₁ ∈ nontrivialCharIdealSet F G) (hI₂ : I₂ ∈ nontrivialCharIdealSet F G) :
    IsGEquivalent I₁ I₂ := by
  rcases (mem_nontrivialCharIdealSet_iff F G I₁).mp hI₁ with ⟨χ₁, hχ₁, rfl⟩
  rcases (mem_nontrivialCharIdealSet_iff F G I₂).mp hI₂ with ⟨χ₂, hχ₂, rfl⟩
  obtain ⟨α, hα⟩ := exists_mulAut_apply_eq_of_isElementaryAbelianPGroup hp
    (monoidHom_units_isElementaryAbelianPGroup hEA) hχ₁ hχ₂
  let E := CommGroup.monoidHomMonoidHomEquiv G F
  let T_α : MulAut ((G →* Fˣ) →* Fˣ) :=
    { toFun f := f.comp α.toMonoidHom, invFun f := f.comp α.symm.toMonoidHom,
      left_inv _ := by ext; simp, right_inv _ := by ext; simp, map_mul' _ _ := by ext; simp }
  let φ : MulAut G := E.symm.trans (T_α.trans E)
  have hcomp : χ₁.comp φ.toMonoidHom = χ₂ := by
    ext1 g
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, φ, T_α, MulEquiv.trans_apply,
      MulEquiv.coe_mk, Equiv.coe_fn_mk]
    change χ₁ (E ((E.symm g).comp α.toMonoidHom)) = χ₂ g
    rw [CommGroup.apply_monoidHomMonoidHomEquiv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      hα, ← CommGroup.apply_monoidHomMonoidHomEquiv (φ := χ₂) (η := E.symm g),
      E.apply_symm_apply]
  refine isGEquivalent_iff.mpr ⟨φ.symm, ?_⟩
  rw [Ideal.map_span, Set.image_singleton,
    show MonoidAlgebra.mapDomainRingHom F φ.symm.toMonoidHom (TauCeti.charIdempotent χ₁) =
      TauCeti.charIdempotent (χ₁.comp φ.toMonoidHom) from
      mapDomain_mulAut_charIdempotent F G φ.symm χ₁, hcomp]

/-- **Theorem (`main.tex:406-423`)**: for a finite abelian $p$-group $G$ ($p$ prime) and a finite
splitting field $\mathbb{F}$ with $(|G| : \mathbb{F}) \ne 0$, Condition A on
$\mathcal{I}_{\min}(\mathbb{F}G)$, Condition B on $\mathcal{I}_{\min}(\mathbb{F}G)$, and
`Group.IsElementaryAbelianPGroup p G` are equivalent. -/
theorem nontrivialCharIdealSet_pGroup_tfae {p : ℕ} (hp : p.Prime)
    (F G : Type*) [Field F] [Finite F] [CommGroup G] [Fintype G]
    [HasEnoughRootsOfUnity F (Monoid.exponent G)]
    (hG : IsPGroup p G) (hcard : (Nat.card G : F) ≠ 0) :
    List.TFAE [
      ConditionA (nontrivialCharIdealSet F G),
      ConditionB (nontrivialCharIdealSet F G),
      Group.IsElementaryAbelianPGroup p G
    ] := by
  let _ := Fintype.ofFinite F
  tfae_have 1 → 2 := fun hA ↦ conditionB_of_conditionA hA
  tfae_have 2 → 3 := fun hB ↦ by
    by_contra hnot
    obtain ⟨χ₁, χ₂, hχ₁, hχ₂, hord⟩ :=
      exists_characters_different_order_of_not_isElementaryAbelianPGroup (F := F) hp hG hnot
    let I₁ := Ideal.span {TauCeti.charIdempotent χ₁}
    let I₂ := Ideal.span {TauCeti.charIdempotent χ₂}
    have hdist : idealWeightDist I₁ = idealWeightDist I₂ :=
      idealWeightDist_eq_of_idealDim_eq_one (idealDim_span_charIdempotent hcard χ₁)
        (idealDim_span_charIdempotent hcard χ₂) (Ideal.subset_span rfl)
        (charIdempotent_ne_zero hcard χ₁) (Ideal.subset_span rfl)
        (charIdempotent_ne_zero hcard χ₂)
        ((wordWeight_charIdempotent hcard χ₁).trans (wordWeight_charIdempotent hcard χ₂).symm)
    exact not_isGEquivalent_of_orderOf_ne hcard hord
      ((conditionB_iff.mp hB I₁ ((mem_nontrivialCharIdealSet_iff F G _).mpr ⟨χ₁, hχ₁, rfl⟩)
        I₂ ((mem_nontrivialCharIdealSet_iff F G _).mpr ⟨χ₂, hχ₂, rfl⟩)).mpr hdist)
  tfae_have 3 → 1 := fun hEA ↦ conditionA_iff.mpr fun I₁ hI₁ I₂ hI₂ ↦
    ⟨fun h ↦ h.idealWeight_eq,
      fun _ ↦ isGEquivalent_of_isElementaryAbelianPGroup hp hEA hI₁ hI₂⟩
  tfae_finish

/-- **Theorem (`main.tex:425-430`)**: for a finite abelian $p$-group $G$ ($p$ prime) and a finite
splitting field $\mathbb{F}$ with $(|G| : \mathbb{F}) \ne 0$, Condition C holds on
$\mathcal{I}_{\min}(\mathbb{F}G)$ if and only if $G$ is an elementary abelian $p$-group. -/
theorem conditionC_nontrivialCharIdealSet_pGroup_iff {p : ℕ} (hp : p.Prime)
    (F G : Type*) [Field F] [Finite F] [CommGroup G] [Fintype G]
    [HasEnoughRootsOfUnity F (Monoid.exponent G)]
    (hG : IsPGroup p G) (hcard : (Nat.card G : F) ≠ 0) :
    ConditionC (nontrivialCharIdealSet F G) ↔ Group.IsElementaryAbelianPGroup p G := by
  constructor
  · intro hC; by_contra hnot
    obtain ⟨χ₁, χ₂, hχ₁, hχ₂, hord⟩ :=
      exists_characters_different_order_of_not_isElementaryAbelianPGroup (F := F) hp hG hnot
    have hdim : idealDim F (Ideal.span {TauCeti.charIdempotent χ₁}) =
        idealDim F (Ideal.span {TauCeti.charIdempotent χ₂}) := by
      rw [idealDim_span_charIdempotent hcard χ₁, idealDim_span_charIdempotent hcard χ₂]
    exact not_isGEquivalent_of_orderOf_ne hcard hord
      ((conditionC_iff.mp hC _ ((mem_nontrivialCharIdealSet_iff F G _).mpr ⟨χ₁, hχ₁, rfl⟩)
        _ ((mem_nontrivialCharIdealSet_iff F G _).mpr ⟨χ₂, hχ₂, rfl⟩)).mpr hdim)
  · intro hEA; exact conditionC_iff.mpr fun I₁ hI₁ I₂ hI₂ ↦
      ⟨fun h ↦ h.idealDim_eq,
        fun _ ↦ isGEquivalent_of_isElementaryAbelianPGroup hp hEA hI₁ hI₂⟩

/-! ### 5. Erratum Disproof for `main.tex:419` on $C_9$ -/

/-- **Erratum counterexample for `main.tex:419`**:
$C_9 = \mathrm{Multiplicative}(\mathbb{Z}/9\mathbb{Z})$ is a non-elementary abelian $3$-group,
yet it contains no pair $g, h$ with $\mathrm{ord}(g) = 3^n$ ($n > 1$), $\mathrm{ord}(h) = 3$, and
$h \notin \langle g \rangle$. -/
theorem erratum_zmod9_not_exists_order_gt_and_not_mem_zpowers :
    ¬ Group.IsElementaryAbelianPGroup 3 (Multiplicative (ZMod 9)) ∧
      IsPGroup 3 (Multiplicative (ZMod 9)) ∧
      ¬ ∃ g h : Multiplicative (ZMod 9),
        ∃ n > 1, orderOf g = 3 ^ n ∧ orderOf h = 3 ∧ h ∉ Subgroup.zpowers g := by
  refine ⟨?_, ?_, ?_⟩
  · intro hEA
    have h1 := (Group.isElementaryAbelianPGroup_iff.mp hEA).2 (Multiplicative.ofAdd (1 : ZMod 9))
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)
  · exact IsPGroup.of_card (n := 2)
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; norm_num)
  · rintro ⟨g, h, n, hn, hg, _, hnot⟩
    have hle : 3 ^ n ≤ 9 := Nat.le_of_dvd (by decide) <| hg ▸ by
      simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using orderOf_dvd_card (x := g)
    have hn_eq : n = 2 := le_antisymm (Nat.le_of_not_lt fun hgt ↦ by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hgt; omega) hn
    have htop : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _ <| by
      rw [Nat.card_zpowers, hg, hn_eq, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      norm_num
    exact hnot (htop ▸ Subgroup.mem_top h)

end Papers.arxiv_2201_06366
