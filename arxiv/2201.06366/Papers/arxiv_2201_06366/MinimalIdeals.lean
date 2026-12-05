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

public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Order.Atoms
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Papers.arxiv_2201_06366.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Papers.arxiv_2201_06366.CharacterIdempotents
import Papers.arxiv_2201_06366.IdempotentAlgebra
import TauCeti.RingTheory.Idempotents.Primitive.Basic


/-!
# Group-Equivalence and Minimal Ideals in Abelian Group Algebras

Action of `MulAut G` on subgroup averaging idempotents $\widehat{L}$, cocyclic idempotents
$e_H$, and character idempotents $e_\chi$, $G$-equivalence criteria for cocyclic ideals and
character-idempotent ideals, and the identification of $\mathcal{I}_{\mathbb{F}_q G}$ with the
minimal ideals of $\mathbb{F}_q G$ when $q$ generates $(\mathbb{Z}/\exp(G)\mathbb{Z})^\times$.

## Main declarations

- `mapDomain_mulAut_subgroupIdem`, `mapDomain_mulAut_cocyclicIdem`,
  `mapDomain_mulAut_charIdempotent`: equivariance of $\widehat{L}$, $e_H$, and $e_\chi$ under
  group automorphisms.
- `isGEquivalent_cocyclicIdeal_iff`: $I_H$ and $I_K$ are $G$-equivalent if and only if $H$ and
  $K$ are $G$-isomorphic.
- `isGEquivalent_span_charIdempotent_iff`: over a splitting field, $(\mathbb{F}G)e_\chi$ and
  $(\mathbb{F}G)e_\psi$ are $G$-equivalent if and only if $\ker(\chi)$ and $\ker(\psi)$ are
  $G$-isomorphic.
- `cocyclicIdealSet_eq_setOf_isAtom`: when $G$ is a finite abelian $p$-group with $p \nmid q$ and
  $q$ generates $(\mathbb{Z}/\exp(G)\mathbb{Z})^\times$, $\mathcal{I}_{\mathbb{F}_q G}$ equals
  the set of minimal ideals of $\mathbb{F}_q G$.

## Source correspondence

- Formalizes Lemma `equivGiso` (`Sec:2`, lines 252–263), the splitting-field character-ideal
  $G$-equivalence criterion used in Section 3 (`Sec:3`, lines 419–430), and the cited Ferraz–
  Polcino Milies characterization of minimal ideals (`Sec:2`, line 224, `\cite{FM}` Theorem 4.1)
  in `main.tex` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2201_06366

section MinimalIdeals

/-- Mapping a subgroup averaging idempotent $\widehat{L}$ along a group automorphism $\varphi$
yields the averaging idempotent $\widehat{\varphi(L)}$. -/
theorem mapDomain_mulAut_subgroupIdem (F : Type*) {G : Type*} [Field F] [Group G] [Finite G]
    (φ : MulAut G) (L : Subgroup G) :
    MonoidAlgebra.mapDomain φ (subgroupIdem F L) = subgroupIdem F (L.map φ.toMonoidHom) := by
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite (L.map φ.toMonoidHom)
  rw [subgroupIdem_eq_smul_sum, subgroupIdem_eq_smul_sum, MonoidAlgebra.mapDomain_smul]
  let e : L ≃ L.map φ.toMonoidHom :=
    { toFun l := ⟨φ l.1, Subgroup.mem_map_of_mem _ l.2⟩
      invFun l := ⟨φ.symm l.1, by rcases l.2 with ⟨x, hx, hxl⟩; simpa [← hxl] using hx⟩
      left_inv l := Subtype.ext (φ.symm_apply_apply l.1)
      right_inv l := Subtype.ext (φ.apply_symm_apply l.1) }
  rw [Nat.card_congr e]
  congr 1
  change MonoidAlgebra.mapDomainRingHom F φ.toMonoidHom
      (∑ t : L, MonoidAlgebra.single (t : G) 1) =
    ∑ t : L.map φ.toMonoidHom, MonoidAlgebra.single (t : G) 1
  rw [map_sum]
  exact Fintype.sum_equiv e _ _ fun l ↦ by
    change MonoidAlgebra.mapDomain φ.toMonoidHom (MonoidAlgebra.single (l : G) (1 : F)) = _
    rw [MonoidAlgebra.mapDomain_single]
    rfl

private lemma map_cocyclicPrimeLift_mulAut {G : Type*} [CommGroup G] (φ : MulAut G)
    (H : Subgroup G) (S : Finset ℕ) :
    (cocyclicPrimeLift G H S).map φ.toMonoidHom =
      cocyclicPrimeLift G (H.map φ.toMonoidHom) S := by
  ext g
  simp only [Subgroup.mem_map_equiv, mem_cocyclicPrimeLift_iff, ← map_pow]

/-- Mapping a cocyclic idempotent $e_H$ along a group automorphism $\varphi$ yields
$e_{\varphi(H)}$. -/
theorem mapDomain_mulAut_cocyclicIdem (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (φ : MulAut G) (H : Subgroup G) :
    MonoidAlgebra.mapDomain φ (cocyclicIdem F G H) =
      cocyclicIdem F G (H.map φ.toMonoidHom) := by
  rw [cocyclicIdem_def, cocyclicIdem_def]
  have hidx : (H.map φ.toMonoidHom).index = H.index := by
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.congr H (H.map φ.toMonoidHom) φ rfl).toEquiv.symm
  rw [hidx]
  change MonoidAlgebra.mapDomainRingHom F φ.toMonoidHom _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  change MonoidAlgebra.mapDomain φ
      ((-1 : F) ^ S.card • subgroupIdem F (cocyclicPrimeLift G H S)) = _
  rw [MonoidAlgebra.mapDomain_smul, mapDomain_mulAut_subgroupIdem, map_cocyclicPrimeLift_mulAut]

/-- Two cocyclic (or whole-group) ideals $I_H$ and $I_K$ in $\mathbb{F}G$ are $G$-equivalent if
and only if $H$ and $K$ are $G$-isomorphic. -/
theorem isGEquivalent_cocyclicIdeal_iff (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    {H K : Subgroup G} (hH : IsCocyclic H ∨ H = ⊤) (hK : IsCocyclic K ∨ K = ⊤)
    (hG : (Nat.card G : F) ≠ 0) :
    IsGEquivalent (cocyclicIdeal F G H) (cocyclicIdeal F G K) ↔ IsGIsomorphic H K := by
  rw [isGEquivalent_iff, isGIsomorphic_iff]
  have himg : ∀ φ : MulAut G,
      (cocyclicIdeal F G H).map (MonoidAlgebra.mapDomainRingHom F φ.toMonoidHom) =
      cocyclicIdeal F G (H.map φ.toMonoidHom) := fun φ ↦ by
    rw [cocyclicIdeal_def, cocyclicIdeal_def, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ Ideal.span {x}) (mapDomain_mulAut_cocyclicIdem F G φ H)
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, ?_⟩
    rw [himg φ] at hφ
    have hH' : IsCocyclic (H.map φ.toMonoidHom) ∨ H.map φ.toMonoidHom = ⊤ := by
      have hiso : IsGIsomorphic H (H.map φ.toMonoidHom) := isGIsomorphic_iff.mpr ⟨φ, rfl⟩
      rcases hH with hC | rfl
      · exact Or.inl (hiso.isCocyclic_iff.mp hC)
      · exact Or.inr (Subgroup.map_top_of_surjective φ.toMonoidHom φ.surjective)
    exact (cocyclicIdeal_eq_iff F G hH' hK hG).mp hφ
  · rintro ⟨φ, rfl⟩
    exact ⟨φ, himg φ⟩

/-- Mapping a character idempotent $e_\chi$ along a group automorphism $\varphi$ yields
$e_{\chi \circ \varphi^{-1}}$. -/
theorem mapDomain_mulAut_charIdempotent (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (φ : MulAut G) (χ : G →* Fˣ) :
    MonoidAlgebra.mapDomain φ (TauCeti.charIdempotent χ) =
      TauCeti.charIdempotent (χ.comp φ.symm.toMonoidHom) := by
  rw [TauCeti.charIdempotent_eq_sum, TauCeti.charIdempotent_eq_sum, MonoidAlgebra.mapDomain_smul]
  congr 1
  change MonoidAlgebra.mapDomainRingHom F φ.toMonoidHom _ = _
  rw [map_sum]
  exact Fintype.sum_equiv φ.toEquiv _ _ fun a ↦ by
    change MonoidAlgebra.mapDomain φ (((χ a : Fˣ)⁻¹ : Fˣ).1 • MonoidAlgebra.of F G a) = _
    rw [MonoidAlgebra.mapDomain_smul, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.mapDomain_single]
    simp

private lemma isGEquivalent_span_charIdempotent_iff_exists (F G : Type*) [Field F] [CommGroup G]
    [Fintype G] (hG : (Nat.card G : F) ≠ 0) (χ ψ : G →* Fˣ) :
    IsGEquivalent (Ideal.span {TauCeti.charIdempotent χ})
        (Ideal.span {TauCeti.charIdempotent ψ}) ↔
      ∃ φ : MulAut G, χ.comp φ.toMonoidHom = ψ := by
  rw [isGEquivalent_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.symm, ?_⟩
    rw [Ideal.map_span, Set.image_singleton,
      show MonoidAlgebra.mapDomainRingHom F φ.toMonoidHom (TauCeti.charIdempotent χ) =
        TauCeti.charIdempotent (χ.comp φ.symm.toMonoidHom) from
        mapDomain_mulAut_charIdempotent F G φ χ] at hφ
    have hmul : TauCeti.charIdempotent ψ *
        TauCeti.charIdempotent (χ.comp φ.symm.toMonoidHom) = TauCeti.charIdempotent ψ :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self
        (TauCeti.isIdempotentElem_charIdempotent _)).mp
        (hφ ▸ Ideal.subset_span (Set.mem_singleton _))
    by_contra hne
    rw [TauCeti.charIdempotent_mul_charIdempotent_of_ne (Ne.symm hne)] at hmul
    exact charIdempotent_ne_zero hG ψ hmul.symm
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.symm, ?_⟩
    rw [Ideal.map_span, Set.image_singleton,
      show MonoidAlgebra.mapDomainRingHom F φ.symm.toMonoidHom (TauCeti.charIdempotent χ) =
        TauCeti.charIdempotent (χ.comp φ.toMonoidHom) from
        mapDomain_mulAut_charIdempotent F G φ.symm χ]

private lemma exists_mulAut_pow_eq_of_coprime {A : Type*} [CommGroup A] [Finite A]
    (x : A) (m : ℕ) (hm : Nat.Coprime m (orderOf x)) :
    ∃ α : MulAut A, α x = x ^ m := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨iso⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive A)
  let mulIso : A ≃* ((i : ι) → Multiplicative (ZMod (p i ^ e i))) :=
    MulEquiv.toAdditive.symm <| iso.trans <|
      (DirectSum.addEquivProd _).trans (MulEquiv.piMultiplicative _).toAdditiveRight
  have hcoord : ∀ i : ι, ∃ u : (ZMod (p i ^ e i))ˣ,
      u.1 * (mulIso x i).toAdd = (m : ZMod (p i ^ e i)) * (mulIso x i).toAdd := by
    intro i
    set d := orderOf (mulIso x i)
    have hcop_d : Nat.Coprime m d := hm.coprime_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr (by
      have hpow : (mulIso x) ^ orderOf x = 1 := by
        rw [← map_pow, pow_orderOf_eq_one, map_one]
      exact congrFun hpow i))
    by_cases hd1 : d = 1
    · refine ⟨1, ?_⟩
      have hx1 : mulIso x i = 1 := orderOf_eq_one_iff.mp hd1
      simp [hx1]
    · have hd_dvd_pe : d ∣ p i ^ e i := orderOf_dvd_iff_pow_eq_one.mpr (by
        rw [← ofAdd_toAdd (mulIso x i), ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self,
          zero_mul, ofAdd_zero])
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
      rcases (Nat.dvd_prime (hp i)).mp (hq.dvd_of_dvd_pow (hqd.trans hd_dvd_pe)) with
        h1 | hqp
      · exact False.elim (hq.ne_one h1)
      · have hp_ndvd_m : ¬ p i ∣ m := fun hpm ↦
          (hp i).ne_one (Nat.dvd_one.mp (hcop_d ▸ Nat.dvd_gcd hpm (hqp ▸ hqd)))
        refine ⟨ZMod.unitOfCoprime m
          (((hp i).coprime_iff_not_dvd.mpr hp_ndvd_m).symm.pow_right (e i)), ?_⟩
        simp [ZMod.coe_unitOfCoprime]
  choose u hu using hcoord
  let β : MulAut ((i : ι) → Multiplicative (ZMod (p i ^ e i))) :=
    { toFun f i := Multiplicative.ofAdd ((u i).1 * (f i).toAdd)
      invFun f i :=
        Multiplicative.ofAdd (((u i)⁻¹ : (ZMod (p i ^ e i))ˣ).1 * (f i).toAdd)
      left_inv f := funext fun i ↦ by simp [← mul_assoc]
      right_inv f := funext fun i ↦ by simp [← mul_assoc]
      map_mul' f₁ f₂ := funext fun i ↦ by simp [mul_add] }
  refine ⟨mulIso.trans (β.trans mulIso.symm), ?_⟩
  apply mulIso.injective
  ext i
  simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulEquiv.coe_mk,
    Equiv.coe_fn_mk, β, map_pow, Pi.pow_apply]
  have hu' := hu i
  rw [← nsmul_eq_mul] at hu'
  simpa using congrArg Multiplicative.ofAdd hu'

/-- Over a splitting field $\mathbb{F}$ with $|G| \ne 0$ in $\mathbb{F}$, two character
idempotent ideals $(\mathbb{F}G)e_\chi$ and $(\mathbb{F}G)e_\psi$ are $G$-equivalent if and
only if $\ker(\chi)$ and $\ker(\psi)$ are $G$-isomorphic. -/
theorem isGEquivalent_span_charIdempotent_iff (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    [HasEnoughRootsOfUnity F (Monoid.exponent G)] (hG : (Nat.card G : F) ≠ 0)
    (χ ψ : G →* Fˣ) :
    IsGEquivalent (Ideal.span {TauCeti.charIdempotent χ})
        (Ideal.span {TauCeti.charIdempotent ψ}) ↔
      IsGIsomorphic χ.ker ψ.ker := by
  rw [isGEquivalent_span_charIdempotent_iff_exists F G hG]
  constructor
  · rintro ⟨φ, rfl⟩; rw [isGIsomorphic_iff]; refine ⟨φ.symm, ?_⟩; ext g; simp
  · intro hiso
    rw [isGIsomorphic_iff] at hiso; obtain ⟨θ, hθ⟩ := hiso
    let χ₁ : G →* Fˣ := χ.comp θ.symm.toMonoidHom
    have hker_eq : χ₁.ker = ψ.ker := by ext g; simp [χ₁, ← hθ]
    have hzpow_eq : ∀ η : G →* Fˣ,
        Subgroup.zpowers η = (CommGroup.subgroupOrderIsoSubgroupMonoidHom G F η.ker).ofDual := by
      intro η
      refine Subgroup.eq_of_le_of_card_ge (fun ξ hξ ↦ ?_) ?_
      · rw [CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff]
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hξ
        intro g hg; simp [MonoidHom.mem_ker.mp hg]
      · rw [CommGroup.card_subgroupOrderIsoSubgroupMonoidHom, Nat.card_zpowers]
        have _ : Finite (G ⧸ η.ker) := inferInstance
        let _ := Fintype.ofFinite (G ⧸ η.ker)
        have hcyc : IsCyclic (G ⧸ η.ker) :=
          isCyclic_of_injective_ringHom ((Units.coeHom F).comp (QuotientGroup.kerLift η))
            (Units.val_injective.comp (QuotientGroup.kerLift_injective η))
        obtain ⟨q, hq⟩ := hcyc.exists_generator
        obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective η.ker q
        have hord_q : orderOf (QuotientGroup.mk' η.ker g₀) = Nat.card (G ⧸ η.ker) := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hq]
        exact Nat.le_of_dvd (orderOf_pos η) (by
          rw [← hord_q, orderOf_dvd_iff_pow_eq_one, ← map_pow, QuotientGroup.mk'_apply,
            QuotientGroup.eq_one_iff, MonoidHom.mem_ker, map_pow, ← MonoidHom.pow_apply,
            pow_orderOf_eq_one, MonoidHom.one_apply])
    have hzpow12 : Subgroup.zpowers χ₁ = Subgroup.zpowers ψ := by
      rw [hzpow_eq χ₁, hzpow_eq ψ, hker_eq]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hzpow12 ▸ Subgroup.mem_zpowers ψ)
    have hord_pos : 0 < orderOf χ₁ := orderOf_pos χ₁
    set m : ℕ := k.natMod (orderOf χ₁)
    have hχ₁_pow : χ₁ ^ m = ψ := by
      have hm_eq : (m : ℤ) = k % (orderOf χ₁ : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hord_pos.ne'))
      have hdiv : (k : ℤ) = (orderOf χ₁ : ℤ) * (k / (orderOf χ₁ : ℤ)) + (m : ℤ) := by
        rw [hm_eq]; exact (Int.mul_ediv_add_emod k (orderOf χ₁)).symm
      rw [← hk]
      conv_rhs =>
        rw [hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow,
          one_mul, zpow_natCast]
    have hord_eq : orderOf χ₁ = orderOf ψ := by
      rw [← Nat.card_zpowers, hzpow12, Nat.card_zpowers]
    have hcop : Nat.Coprime m (orderOf χ₁) := by
      have h1 : orderOf (χ₁ ^ m) = orderOf χ₁ := hχ₁_pow ▸ hord_eq.symm
      rw [orderOf_pow] at h1
      have hgcd : Nat.gcd (orderOf χ₁) m = 1 := Nat.mul_left_cancel hord_pos <| by
        calc orderOf χ₁ * Nat.gcd (orderOf χ₁) m
            = (orderOf χ₁ / Nat.gcd (orderOf χ₁) m) * Nat.gcd (orderOf χ₁) m := by rw [h1]
          _ = orderOf χ₁ * 1 := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), mul_one]
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]; exact hgcd
    obtain ⟨α, hα⟩ := exists_mulAut_pow_eq_of_coprime χ₁ m hcop
    let E := CommGroup.monoidHomMonoidHomEquiv G F
    let T_α : MulAut ((G →* Fˣ) →* Fˣ) :=
      { toFun f := f.comp α.toMonoidHom
        invFun f := f.comp α.symm.toMonoidHom
        left_inv f := by ext η; simp
        right_inv f := by ext η; simp
        map_mul' f₁ f₂ := by ext η; simp }
    let φ₁ : MulAut G := E.symm.trans (T_α.trans E)
    refine ⟨φ₁.trans θ.symm, ?_⟩; ext g
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      MulEquiv.trans_apply, φ₁, T_α, MulEquiv.coe_mk, Equiv.coe_fn_mk]
    change ((χ₁ (E ((E.symm g).comp α.toMonoidHom)) : Fˣ) : F) = ((ψ g : Fˣ) : F)
    rw [CommGroup.apply_monoidHomMonoidHomEquiv, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, hα, hχ₁_pow,
      ← CommGroup.apply_monoidHomMonoidHomEquiv (φ := ψ) (η := E.symm g), E.apply_symm_apply]

private lemma eq_of_pow_eq_of_pow_eq_one {M : Type*} [Group M] {q n : ℕ}
    (hq : Nat.Coprime q n) {x y : M} (hx : x ^ n = 1) (hy : y ^ n = 1) (h : x ^ q = y ^ q) :
    x = y := by
  have hbez : (1 : ℤ) = (q : ℤ) * Nat.gcdA q n + (n : ℤ) * Nat.gcdB q n := by
    have hb := Nat.gcd_eq_gcd_ab q n; rw [hq.gcd_eq_one, Nat.cast_one] at hb; exact hb
  have hpow : ∀ z : M, z ^ n = 1 → z = (z ^ q) ^ Nat.gcdA q n := fun z hz ↦ by
    calc z = z ^ (1 : ℤ) := (zpow_one z).symm
      _ = ((z ^ q) ^ Nat.gcdA q n) * ((z ^ n) ^ Nat.gcdB q n) := by
            rw [hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      _ = (z ^ q) ^ Nat.gcdA q n := by rw [hz, one_zpow, mul_one]
  rw [hpow x hx, hpow y hy, h]

/-- In a finite abelian $p$-group algebra $\mathbb{F}_q G$ with $p \nmid q$ where $q$ generates
$(\mathbb{Z}/\exp(G)\mathbb{Z})^\times$, the family $\mathcal{I}_{\mathbb{F}_q G}$ coincides
with the set of minimal ideals of $\mathbb{F}_q G$. -/
theorem cocyclicIdealSet_eq_setOf_isAtom (p : ℕ) (hp : p.Prime) (F G : Type*)
    [Field F] [Fintype F] [CommGroup G] [Fintype G] (hG : IsPGroup p G)
    (hcard : (Nat.card G : F) ≠ 0)
    (hq : ∀ u : (ZMod (Monoid.exponent G))ˣ, ∃ k : ℕ,
      ((Fintype.card F : ZMod (Monoid.exponent G)) ^ k : ZMod (Monoid.exponent G)) = u) :
    cocyclicIdealSet F G = {I : Ideal (MonoidAlgebra F G) | IsAtom I} := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure F; let ι : F →+* K := algebraMap F K
  let Φ : MonoidAlgebra F G →+* MonoidAlgebra K G := MonoidAlgebra.mapRingHom G ι
  have hΦ_inj : Function.Injective Φ := mapRingHom_injective_of_injective ι.injective
  have _ := neZero_exponent_of_natCard_ne_zero (G := G) hcard
  have hGK_ne : (Nat.card G : K) ≠ 0 := by simpa [map_natCast] using ι.injective.ne hcard
  set q : ℕ := Fintype.card F; have hq_gt : 1 < q := Fintype.one_lt_card
  set pF : ℕ := ringChar F; have _ : CharP F pF := ringChar.charP F
  obtain ⟨d, hpF, hd_card⟩ := FiniteField.card F pF
  have hq_eq : q = pF ^ (d : ℕ) := hd_card; have _ : Fact pF.Prime := ⟨hpF⟩
  have hcharK : CharP K pF := (RingHom.charP_iff_charP ι pF).mp (ringChar.charP F)
  let σ : K →+* K := iterateFrobenius K pF d
  have hσ_eq : ∀ a : K, σ a = a ^ q := fun a ↦ by rw [iterateFrobenius_def, hq_eq]
  have hσ_fixed : ∀ a : K, σ a = a ↔ a ∈ Set.range ι := fun a ↦ by
    refine ⟨fun ha ↦ ?_, fun ⟨c, hc⟩ ↦ by rw [← hc, hσ_eq, ← map_pow, FiniteField.pow_card]⟩
    let P : Polynomial K := Polynomial.X ^ q - Polynomial.X
    have hlt : (Polynomial.X : Polynomial K).natDegree <
        (Polynomial.X ^ q : Polynomial K).natDegree := by simpa using hq_gt
    have hP_deg : P.natDegree = q := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
    have himg_sub : Finset.univ.image ι ⊆ P.roots.toFinset := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
        FiniteField.pow_card, sub_self]
    have ha_root : a ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← hσ_eq a, ha, sub_self]
    have ha_img := (Finset.eq_of_subset_of_card_le himg_sub
      ((Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans_eq hP_deg)
        |>.trans_eq (by rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ]))) ▸
      ha_root
    rcases Finset.mem_image.mp ha_img with ⟨c, _, rfl⟩; exact ⟨c, rfl⟩
  let Ψ : MonoidAlgebra K G →+* MonoidAlgebra K G := MonoidAlgebra.mapRingHom G σ
  have hΨ_fixed : ∀ z : MonoidAlgebra K G, Ψ z = z ↔ ∃ y : MonoidAlgebra F G, Φ y = z := by
    intro z
    refine ⟨fun hz ↦ ?_, fun ⟨y, hy⟩ ↦ by
      rw [← hy]; ext g; simp [Ψ, Φ, (hσ_fixed (ι (y.coeff g))).mpr ⟨y.coeff g, rfl⟩]⟩
    choose c hc using fun g : G ↦ (hσ_fixed (z.coeff g)).mp
      (by simpa [Ψ] using congrArg (fun x : MonoidAlgebra K G ↦ x.coeff g) hz)
    refine ⟨∑ g : G, MonoidAlgebra.single g (c g), ?_⟩
    rw [map_sum]; simp_rw [Φ, MonoidAlgebra.mapRingHom_single, hc]
    ext a; simp [MonoidAlgebra.coeff_sum]
  have hcop_q_exp : Nat.Coprime q (Monoid.exponent G) := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG
    rcases eq_or_ne k 0 with rfl | hk0
    · have h1 : Fintype.card G = 1 := by rw [← Nat.card_eq_fintype_card, hk, pow_zero]
      have hexp1 : Monoid.exponent G = 1 := Nat.dvd_one.mp (h1 ▸ Group.exponent_dvd_card)
      rw [hexp1]; exact Nat.coprime_one_right q
    · have hp_ne_pF : p ≠ pF := fun heq ↦ hcard (by
        rw [hk, heq, Nat.cast_pow, (ringChar.spec F pF).mpr dvd_rfl, zero_pow hk0])
      obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp).mp
        (hk ▸ Nat.card_eq_fintype_card (α := G) ▸ Group.exponent_dvd_card (G := G))
      rw [hq_eq, he]
      exact ((Nat.coprime_primes hpF hp).mpr hp_ne_pF.symm).pow d e
  let frobChar : (G →* Kˣ) → (G →* Kˣ) := fun χ ↦ (Units.map σ.toMonoidHom).comp χ
  have hfrob_pow : ∀ (χ : G →* Kˣ) (g : G), frobChar χ g = (χ g) ^ q :=
    fun χ g ↦ Units.ext (by simp [frobChar, hσ_eq])
  have hχ_exp : ∀ (χ : G →* Kˣ) (g : G), (χ g) ^ Monoid.exponent G = 1 := fun χ g ↦ by
    rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]
  have hfrob_ker : ∀ χ : G →* Kˣ, (frobChar χ).ker = χ.ker := fun χ ↦ by
    ext g; simp only [MonoidHom.mem_ker]
    exact ⟨fun h ↦ eq_of_pow_eq_of_pow_eq_one hcop_q_exp (hχ_exp χ g) (one_pow _)
        ((hfrob_pow χ g).symm.trans (by rw [h, one_pow])),
      fun h ↦ by simp [frobChar, h]⟩
  have hfrob_inj : Function.Injective frobChar := fun χ₁ χ₂ h ↦ by
    ext1 g
    exact eq_of_pow_eq_of_pow_eq_one hcop_q_exp (hχ_exp χ₁ g) (hχ_exp χ₂ g)
      ((hfrob_pow χ₁ g).symm.trans ((DFunLike.congr_fun h g).trans (hfrob_pow χ₂ g)))
  have hΨ_idem : ∀ χ : G →* Kˣ,
      Ψ (TauCeti.charIdempotent χ) = TauCeti.charIdempotent (frobChar χ) := fun χ ↦ by
    ext a
    rw [MonoidAlgebra.coeff_mapRingHom, TauCeti.coeff_charIdempotent,
      TauCeti.coeff_charIdempotent, Ring.inverse_eq_inv', map_mul, map_inv₀, map_natCast]
    simp [frobChar]
  have htrans : ∀ (H : Subgroup G) (hH : IsCocyclic H ∨ H = ⊤) (χ₁ χ₂ : G →* Kˣ),
      χ₁.ker = H → χ₂.ker = H → ∃ t : ℕ, frobChar^[t] χ₁ = χ₂ := by
    intro H hH χ₁ χ₂ hχ₁ hχ₂
    rcases hH with hC | rfl
    · have hcyc : IsCyclic (G ⧸ H) := hC.isCyclic_quotient
      set m : ℕ := H.index
      have hm_pos : 0 < m := Subgroup.index_pos (H := H)
      have _ : NeZero m := ⟨hm_pos.ne'⟩
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG
      obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp (hk ▸ Subgroup.index_dvd_card H)
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
        rw [hr0, pow_zero] at hr; exact hC.ne_top (Subgroup.index_eq_one.mp hr)
      obtain ⟨z, hz⟩ := hcyc.exists_generator
      obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk'_surjective H z
      have hz_ord : orderOf z = m := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hz, ← Subgroup.index_eq_card]
      have hm_dvd_exp : m ∣ Monoid.exponent G := by
        rw [← hz_ord, ← hg₀, orderOf_dvd_iff_pow_eq_one, ← map_pow, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, Monoid.pow_exponent_eq_one]
        exact H.one_mem
      have hprim : ∀ χ : G →* Kˣ, χ.ker = H → IsPrimitiveRoot ((χ g₀ : Kˣ) : K) m := by
        intro χ hχ
        let qf : G ⧸ H →* Kˣ := QuotientGroup.lift H χ (le_of_eq hχ.symm)
        have hinj : Function.Injective qf := by
          rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_lift, hχ]
          ext q'; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q'
          simp [QuotientGroup.eq_one_iff]
        have hlift : qf z = χ g₀ := by
          rw [← hg₀, QuotientGroup.mk'_apply, QuotientGroup.lift_mk']
        rw [IsPrimitiveRoot.iff_orderOf, ← hlift, orderOf_units, orderOf_injective qf hinj z,
          hz_ord]
      have hprim1 : IsPrimitiveRoot ((χ₁ g₀ : Kˣ) : K) m := hprim χ₁ hχ₁
      have hprim2 : IsPrimitiveRoot ((χ₂ g₀ : Kˣ) : K) m := hprim χ₂ hχ₂
      obtain ⟨a, _, ha⟩ := hprim1.eq_pow_of_pow_eq_one hprim2.pow_eq_one
      have hcop_am : Nat.Coprime a m := (hprim1.pow_iff_coprime hm_pos a).mp (ha ▸ hprim2)
      have hp_ndvd_a : ¬ p ∣ a := fun hpa ↦ hp.ne_one (Nat.dvd_one.mp (hcop_am ▸ Nat.dvd_gcd hpa
        (show p ∣ m by rw [show m = H.index from rfl, hr]; exact dvd_pow_self p hr_pos.ne')))
      have hcop_aexp : Nat.Coprime a (Monoid.exponent G) := by
        obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp).mp
          (hk ▸ Nat.card_eq_fintype_card (α := G) ▸ Group.exponent_dvd_card (G := G))
        rw [he]; exact ((hp.coprime_iff_not_dvd.mpr hp_ndvd_a).symm).pow_right e
      obtain ⟨t, ht⟩ := hq (ZMod.unitOfCoprime a hcop_aexp)
      have hmod : (q : ZMod m) ^ t = (a : ZMod m) := by
        have h1 := congrArg (ZMod.castHom hm_dvd_exp (ZMod m)) ht
        rw [map_pow, map_natCast, ZMod.coe_unitOfCoprime, map_natCast] at h1; exact h1
      refine ⟨t, ?_⟩
      have hfrob_iter : ∀ (n : ℕ) (g : G),
          (((frobChar^[n] χ₁) g : Kˣ) : K) = ((χ₁ g : Kˣ) : K) ^ (q ^ n) := fun n g ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', hfrob_pow, Units.val_pow_eq_pow_val, ih, ← pow_mul,
            ← pow_succ]
      have hg₀_eq : frobChar^[t] χ₁ g₀ = χ₂ g₀ := Units.ext <| by
        have hord1 : orderOf ((χ₁ g₀ : Kˣ) : K) = m := hprim1.eq_orderOf.symm
        rw [hfrob_iter t g₀, ← pow_mod_orderOf, hord1, ← ZMod.val_natCast (n := m),
          Nat.cast_pow, hmod, ZMod.val_natCast, ← hord1, pow_mod_orderOf, ha]
      have hker_iter : ∀ n : ℕ, (frobChar^[n] χ₁).ker = H := fun n ↦ by
        induction n with
        | zero => exact hχ₁
        | succ n ih => rw [Function.iterate_succ_apply', hfrob_ker, ih]
      ext g; obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp (hz (QuotientGroup.mk' H g))
      have hval : ∀ χ : G →* Kˣ, χ.ker = H → χ g = (χ g₀) ^ s := fun χ hχ ↦ by
        have hdiff : g * (g₀ ^ s)⁻¹ ∈ H := (QuotientGroup.eq_one_iff _).mp (by
          rw [← QuotientGroup.mk'_apply H (g * (g₀ ^ s)⁻¹), map_mul, map_inv, map_zpow, hg₀, hs,
            mul_inv_cancel])
        rw [show g = (g * (g₀ ^ s)⁻¹) * g₀ ^ s by group, map_mul, map_zpow,
          MonoidHom.mem_ker.mp (hχ ▸ hdiff), one_mul]
      rw [hval _ (hker_iter t), hval _ hχ₂, hg₀_eq]
    · refine ⟨0, ?_⟩; ext g
      simp [MonoidHom.mem_ker.mp (hχ₁ ▸ Subgroup.mem_top g),
        MonoidHom.mem_ker.mp (hχ₂ ▸ Subgroup.mem_top g)]
  have hatom : ∀ H : Subgroup G, IsCocyclic H ∨ H = ⊤ → IsAtom (cocyclicIdeal F G H) := by
    intro H hH
    refine ⟨cocyclicIdeal_ne_bot F G H hH hcard, fun J hJ_lt ↦ ?_⟩
    by_contra hJ0
    obtain ⟨y, hyJ, hy0⟩ := (Submodule.ne_bot_iff _).mp hJ0
    have hy_mul : y * cocyclicIdem F G H = y :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self
        (isIdempotentElem_cocyclicIdem F G H hH hcard)).mp
        (cocyclicIdeal_def F G H ▸ hJ_lt.le hyJ)
    set C_H := Finset.univ.filter (fun χ : G →* Kˣ ↦ χ.ker = H)
    let c : (G →* Kˣ) → K := fun χ ↦ ∑ g : G, ι (y.coeff g) * ((χ g : Kˣ) : K)
    have hmul_char : ∀ χ : G →* Kˣ, Φ y * TauCeti.charIdempotent χ =
        c χ • TauCeti.charIdempotent χ := fun χ ↦ by
      have hy_sum : Φ y = ∑ g : G, ι (y.coeff g) • MonoidAlgebra.single g (1 : K) := by
        have hyF : y = ∑ g : G, y.coeff g • MonoidAlgebra.single g (1 : F) := by
          ext a; simp [MonoidAlgebra.coeff_sum]
        conv_lhs => rw [hyF, map_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_; ext g'; simp [Φ]
      rw [hy_sum, Finset.sum_mul]
      simp_rw [smul_mul_assoc, TauCeti.single_mul_charIdempotent, smul_smul, ← Finset.sum_smul]
      rfl
    have hΦy_sum : Φ y = ∑ χ ∈ C_H, c χ • TauCeti.charIdempotent χ := by
      calc Φ y = Φ y * ∑ χ ∈ C_H, TauCeti.charIdempotent χ := by
              rw [← mapRingHom_cocyclicIdem_eq_sum_charIdempotent F G H hH hcard,
                ← map_mul, hy_mul]
        _ = ∑ χ ∈ C_H, c χ • TauCeti.charIdempotent χ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun χ _ ↦ hmul_char χ)
    have hc_frob : ∀ χ : G →* Kˣ, c (frobChar χ) = σ (c χ) := fun χ ↦ by
      have h1 : Ψ (Φ y * TauCeti.charIdempotent χ) =
          Φ y * TauCeti.charIdempotent (frobChar χ) := by
        rw [map_mul, (hΨ_fixed (Φ y)).mpr ⟨y, rfl⟩, hΨ_idem χ]
      rw [hmul_char χ, hmul_char (frobChar χ)] at h1
      rw [show Ψ (c χ • TauCeti.charIdempotent χ) =
          σ (c χ) • TauCeti.charIdempotent (frobChar χ) from by
        rw [← hΨ_idem χ]; ext g; simp [Ψ]] at h1
      have hcoeff : σ (c χ) * (TauCeti.charIdempotent (frobChar χ)).coeff 1 =
          c (frobChar χ) * (TauCeti.charIdempotent (frobChar χ)).coeff 1 := by
        simpa [MonoidAlgebra.coeff_smul] using
          congrArg (fun x : MonoidAlgebra K G ↦ x.coeff 1) h1
      rw [TauCeti.coeff_charIdempotent] at hcoeff
      simp only [map_one, inv_one, Units.val_one, mul_one] at hcoeff
      have hmul_inv := congrArg (· * (Nat.card G : K)) hcoeff
      simp only [mul_assoc, Ring.inverse_mul_cancel _ hGK_ne.isUnit, mul_one] at hmul_inv
      exact hmul_inv.symm
    obtain ⟨χ₁, hχ₁C, hc₁⟩ : ∃ χ₁ ∈ C_H, c χ₁ ≠ 0 := by
      by_contra! hall
      exact hy0 (hΦ_inj (by
        rw [hΦy_sum, Finset.sum_eq_zero fun χ hχ ↦ by rw [hall χ hχ, zero_smul], map_zero]))
    have hiter : ∀ (n : ℕ) (η : G →* Kˣ), η ∈ C_H → frobChar^[n] η ∈ C_H := fun n η hη ↦ by
      induction n with
      | zero => exact hη
      | succ n ih =>
        rw [Function.iterate_succ_apply', Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hfrob_ker]; exact (Finset.mem_filter.mp ih).2⟩
    have hc_ne : ∀ χ ∈ C_H, c χ ≠ 0 := fun χ hχC ↦ by
      obtain ⟨t, rfl⟩ := htrans H hH χ₁ χ (Finset.mem_filter.mp hχ₁C).2
        (Finset.mem_filter.mp hχC).2
      induction t with
      | zero => exact hc₁
      | succ t ih =>
        rw [Function.iterate_succ_apply', hc_frob]
        exact (map_ne_zero (f := σ)).mpr (ih (hiter t χ₁ hχ₁C))
    let zK : MonoidAlgebra K G := ∑ χ ∈ C_H, (c χ)⁻¹ • TauCeti.charIdempotent χ
    have hzK_fix : Ψ zK = zK := by
      rw [map_sum]
      have hterm : ∀ χ ∈ C_H, Ψ ((c χ)⁻¹ • TauCeti.charIdempotent χ) =
          (c (frobChar χ))⁻¹ • TauCeti.charIdempotent (frobChar χ) := fun χ _ ↦ by
        have hsmul : Ψ ((c χ)⁻¹ • TauCeti.charIdempotent χ) =
            σ ((c χ)⁻¹) • Ψ (TauCeti.charIdempotent χ) := by ext g; simp [Ψ]
        rw [hsmul, map_inv₀, hc_frob χ, hΨ_idem χ]
      rw [Finset.sum_congr rfl hterm]
      exact Finset.sum_bijective frobChar (Finite.injective_iff_bijective.mp hfrob_inj)
        (fun χ ↦ by simp [C_H, hfrob_ker]) (fun _ _ ↦ rfl)
    obtain ⟨z, hz⟩ := (hΨ_fixed zK).mp hzK_fix
    have hzy : z * y = cocyclicIdem F G H := by
      apply hΦ_inj; rw [map_mul, hz, hΦy_sum, Finset.sum_mul]
      have hterm : ∀ χ ∈ C_H, ((c χ)⁻¹ • TauCeti.charIdempotent χ) *
          (∑ χ' ∈ C_H, c χ' • TauCeti.charIdempotent χ') = TauCeti.charIdempotent χ := by
        intro χ hχ; rw [Finset.mul_sum]
        have hinner : ∀ χ' ∈ C_H,
            ((c χ)⁻¹ • TauCeti.charIdempotent χ) * (c χ' • TauCeti.charIdempotent χ') =
            if χ' = χ then TauCeti.charIdempotent χ else 0 := fun χ' _ ↦ by
          rw [smul_mul_smul_comm, TauCeti.charIdempotent_mul]
          by_cases h' : χ' = χ
          · rw [h', inv_mul_cancel₀ (hc_ne χ hχ), one_smul]
          · simp [h', Ne.symm h']
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']; simp [hχ]
      rw [Finset.sum_congr rfl hterm,
        ← mapRingHom_cocyclicIdem_eq_sum_charIdempotent F G H hH hcard]
    exact hJ_lt.not_ge (cocyclicIdeal_def F G H ▸ Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (hzy ▸ Ideal.mul_mem_left J z hyJ)))
  ext I; rw [mem_cocyclicIdealSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨H, hH, hIH⟩ ↦ hIH ▸ hatom H hH, fun hI ↦ ?_⟩
  obtain ⟨y, hyI, hy0⟩ := (Submodule.ne_bot_iff _).mp hI.1
  let _ := Fintype.ofFinite (Subgroup G)
  have hsum1 : y = ∑ H ∈ Finset.univ.filter (fun H : Subgroup G ↦ IsCocyclic H ∨ H = ⊤),
      y * cocyclicIdem F G H := by
    rw [← Finset.mul_sum, sum_cocyclicIdem_eq_one F G hcard, mul_one]
  obtain ⟨H, hH_mem, hye⟩ : ∃ H ∈ Finset.univ.filter (fun H : Subgroup G ↦ IsCocyclic H ∨ H = ⊤),
      y * cocyclicIdem F G H ≠ 0 := by
    by_contra! hall; exact hy0 (by rw [hsum1]; exact Finset.sum_eq_zero hall)
  have hH : IsCocyclic H ∨ H = ⊤ := (Finset.mem_filter.mp hH_mem).2
  have hinf_ne : I ⊓ cocyclicIdeal F G H ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨y * cocyclicIdem F G H,
      Ideal.mem_inf.mpr ⟨mul_comm y _ ▸ Ideal.mul_mem_left I _ hyI,
        cocyclicIdeal_def F G H ▸ Ideal.mul_mem_left _ y
          (Ideal.subset_span (Set.mem_singleton _))⟩,
      hye⟩
  exact ⟨H, hH,
    (eq_of_le_of_not_lt inf_le_left (fun hlt ↦ hinf_ne (hI.2 _ hlt))).symm.trans
      (eq_of_le_of_not_lt inf_le_right (fun hlt ↦ hinf_ne ((hatom H hH).2 _ hlt)))⟩

end MinimalIdeals

end Papers.arxiv_2201_06366
