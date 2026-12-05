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

public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup
public import Papers.arxiv_2201_06366.Defs
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Papers.arxiv_2201_06366.IdempotentAlgebra
import TauCeti.RingTheory.Idempotents.Primitive.Basic


/-!
# Character Expansions, Completeness, and Dimension of Cocyclic Ideals

Expansion of subgroup and cocyclic idempotents in $\overline{\mathbb{F}}G$ into character
idempotents $e_\chi$, completeness $\sum e_H = 1$, nonvanishing and subgroup injectivity of $e_H$
and $I_H$, and the dimension formulas $\dim_{\mathbb{F}}(I_H) = \varphi([G : H])$ and
$[G : H] - [G : H^*]$.

## Main declarations

- `neZero_exponent_of_natCard_ne_zero`, `mapRingHom_injective_of_injective`,
  `charIdempotent_ne_zero`: basic semisimple group-algebra and scalar-extension helpers.
- `mapRingHom_subgroupIdem_eq_sum_charIdempotent`,
  `mapRingHom_cocyclicIdem_eq_sum_charIdempotent`: character expansion of $\widehat{L}$ and $e_H$
  over $\mathrm{AlgebraicClosure}\;\mathbb{F}$.
- `sum_cocyclicIdem_eq_one`, `cocyclicIdem_ne_zero`, `cocyclicIdeal_ne_bot`,
  `cocyclicIdem_eq_iff`, `cocyclicIdeal_eq_iff`: completeness, nonvanishing, and injectivity.
- `idealDim_cocyclicIdeal`, `idealDim_cocyclicIdeal_of_isPGroup`: dimension formulas for cocyclic
  ideals in semisimple finite abelian group algebras and $p$-group algebras.

## Source correspondence

- Formalizes the Section 2 character-idempotent completeness relation $\sum e_H + \widehat{G} = 1$
  (`Sec:2`, lines 217–219) and Section 3 $p$-group dimension formula
  $\dim(I_H) = |G/H| - |G/H^*|$ (`Sec:3`, line 364, cited from Ferraz–Polcino Milies `\cite{FM}`)
  of `main.tex` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2201_06366

section CharacterIdempotents

/-- If $|G| \ne 0$ in a field $\mathbb{F}$, then $\exp(G) \ne 0$ in $\mathbb{F}$. -/
theorem neZero_exponent_of_natCard_ne_zero {F G : Type*} [Field F] [Group G] [Finite G]
    (hG : (Nat.card G : F) ≠ 0) : NeZero ((Monoid.exponent G : ℕ) : F) :=
  ⟨fun h ↦ hG (by
    let _ := Fintype.ofFinite G
    obtain ⟨k, hk⟩ := Group.exponent_dvd_card (G := G)
    rw [Nat.card_eq_fintype_card, hk, Nat.cast_mul, h, zero_mul])⟩

/-- An injective ring homomorphism induces an injective `MonoidAlgebra.mapRingHom`. -/
theorem mapRingHom_injective_of_injective {F K G : Type*} [Semiring F] [Semiring K]
    [Monoid G] {f : F →+* K} (hf : Function.Injective f) :
    Function.Injective (MonoidAlgebra.mapRingHom G f) := fun _ _ h ↦ by
  ext g
  exact hf (by simpa using congrArg (fun z : MonoidAlgebra K G ↦ z.coeff g) h)

/-- Over $\overline{\mathbb{F}}$, each subgroup averaging idempotent $\widehat{L}$ expands as
the sum of character idempotents $e_\chi$ over characters $\chi$ with $L \le \ker(\chi)$. -/
theorem mapRingHom_subgroupIdem_eq_sum_charIdempotent (F G : Type*) [Field F] [CommGroup G]
    [Fintype G] (L : Subgroup G) (hG : (Nat.card G : F) ≠ 0)
    [DecidablePred (fun χ : G →* (AlgebraicClosure F)ˣ ↦ L ≤ χ.ker)] :
    MonoidAlgebra.mapRingHom G (algebraMap F (AlgebraicClosure F)) (subgroupIdem F L) =
      ∑ χ ∈ Finset.univ.filter (fun χ : G →* (AlgebraicClosure F)ˣ ↦ L ≤ χ.ker),
        TauCeti.charIdempotent χ := by
  classical
  let K := AlgebraicClosure F
  let _ := Fintype.ofFinite L
  have _ := neZero_exponent_of_natCard_ne_zero (G := G) hG
  have hGK_ne : (Nat.card G : K) ≠ 0 := by
    simpa [map_natCast] using (algebraMap F K).injective.ne hG
  rw [show MonoidAlgebra.mapRingHom G (algebraMap F K) (subgroupIdem F L) =
      subgroupIdem K L from by
    ext g
    rw [MonoidAlgebra.coeff_mapRingHom, subgroupIdem_coeff, subgroupIdem_coeff]
    split_ifs <;> simp [map_natCast]]
  calc subgroupIdem K L
      = subgroupIdem K L * ∑ χ : G →* Kˣ, TauCeti.charIdempotent χ := by
          rw [TauCeti.sum_charIdempotent (O := K) (H := G) hGK_ne.isUnit, mul_one]
    _ = ∑ χ : G →* Kˣ, subgroupIdem K L * TauCeti.charIdempotent χ := Finset.mul_sum _ _ _
    _ = ∑ χ : G →* Kˣ, if L ≤ χ.ker then TauCeti.charIdempotent χ else 0 := by
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [subgroupIdem_eq_smul_sum, smul_mul_assoc, Finset.sum_mul]
          simp_rw [TauCeti.single_mul_charIdempotent, ← Finset.sum_smul, smul_smul]
          split_ifs with hL
          · have h1 : (∑ l : L, ((χ l : Kˣ) : K)) = (Nat.card L : K) := by
              simp [fun l : L ↦ Units.val_eq_one.mpr (MonoidHom.mem_ker.mp (hL l.2)),
                Nat.card_eq_fintype_card]
            rw [h1, inv_mul_cancel₀ (natCard_subgroup_ne_zero K L hGK_ne), one_smul]
          · have hsum0 : (∑ l : L, ((χ l : Kˣ) : K)) = 0 :=
              sum_hom_units_eq_zero ((Units.coeHom K).comp (χ.comp L.subtype)) fun h1 ↦
                hL fun l hl ↦ by
                  rw [MonoidHom.mem_ker, ← Units.val_eq_one]
                  exact DFunLike.congr_fun h1 ⟨l, hl⟩
            rw [hsum0, mul_zero, zero_smul]
    _ = ∑ χ ∈ Finset.univ.filter (fun χ : G →* Kˣ ↦ L ≤ χ.ker), TauCeti.charIdempotent χ := by
          rw [Finset.sum_filter]

private lemma sum_pow_neg_one_primeLift_eq (K : Type*) [Field K] {G : Type*} [CommGroup G]
    [Finite G] (H : Subgroup G) (hH : IsCocyclic H ∨ H = ⊤) (M : Subgroup G)
    [∀ T, Decidable (cocyclicPrimeLift G H T ≤ M)] [Decidable (M = H)] :
    (∑ T ∈ H.index.primeFactors.powerset,
      if cocyclicPrimeLift G H T ≤ M then (-1 : K) ^ T.card else 0) =
    if M = H then 1 else 0 := by
  classical
  by_cases hHle : H ≤ M
  · by_cases hker : M = H
    · rw [show (if M = H then (1 : K) else 0) = 1 from by simp [hker]]
      have honly : ∀ T ∈ H.index.primeFactors.powerset,
          (if cocyclicPrimeLift G H T ≤ M then (-1 : K) ^ T.card else 0) =
          if T = ∅ then 1 else 0 := fun T hT ↦ by
        by_cases hT0 : T = ∅
        · subst hT0; simp [hker]
        · have hnot : ¬ cocyclicPrimeLift G H T ≤ M := fun hle ↦ by
            rw [hker] at hle
            obtain ⟨p, hpT⟩ := Finset.nonempty_iff_ne_empty.mpr hT0
            have hpP := Finset.mem_powerset.mp hT hpT
            have hp_prime := Nat.prime_of_mem_primeFactors hpP
            have _ : Fact p.Prime := ⟨hp_prime⟩
            obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ H) p
              (Subgroup.index_eq_card H ▸ Nat.dvd_of_mem_primeFactors hpP)
            obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
            have hg_lift : g ∈ cocyclicPrimeLift G H T := by
              rw [mem_cocyclicPrimeLift_iff]
              obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun r : ℕ ↦ r) hpT
              rw [hm, pow_mul, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow,
                QuotientGroup.mk_pow, ← QuotientGroup.mk'_apply, ← hq_ord, pow_orderOf_eq_one,
                one_pow]
            have hg_H : QuotientGroup.mk' H g = 1 :=
              (QuotientGroup.eq_one_iff g).mpr (hle hg_lift)
            rw [hg_H, orderOf_one] at hq_ord
            exact hp_prime.ne_one hq_ord.symm
          rw [ite_eq_right hnot, ite_eq_right hT0]
      rw [Finset.sum_congr rfl honly, Finset.sum_ite_eq']
      simp
    · rw [show (if M = H then (1 : K) else 0) = 0 from by simp [hker]]
      have hnot_le : ¬ M ≤ H := fun hle ↦ hker (le_antisymm hle hHle)
      have hcyc : IsCyclic (G ⧸ H) := by
        rcases hH with hC | rfl
        · exact hC.isCyclic_quotient
        · exact False.elim (hnot_le le_top)
      obtain ⟨p₀, hp₀P, hp₀_le⟩ :=
        exists_prime_mem_index_primeFactors_cocyclicPrimeLift_le hcyc hnot_le
      rw [sup_of_le_left hHle] at hp₀_le
      have hins : ∀ T ⊆ H.index.primeFactors,
          cocyclicPrimeLift G H (insert p₀ T) ≤ M ↔ cocyclicPrimeLift G H T ≤ M :=
        fun T hT ↦ by
          have hT_prime : ∀ q ∈ T, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors (hT hq)
          rw [cocyclicPrimeLift_eq_sup_finset_sup G H (insert p₀ T)
              (fun q hq ↦ (Finset.mem_insert.mp hq).elim
                (· ▸ Nat.prime_of_mem_primeFactors hp₀P) (hT_prime q)),
            cocyclicPrimeLift_eq_sup_finset_sup G H T hT_prime, Finset.sup_insert]
          simp [hHle, hp₀_le]
      refine Finset.sum_involution
        (fun T _ ↦ if p₀ ∈ T then T.erase p₀ else insert p₀ T) ?_ ?_ ?_ ?_
      · intro T hT
        have hT_sub := Finset.mem_powerset.mp hT
        by_cases hpT : p₀ ∈ T
        · have hiff :
              cocyclicPrimeLift G H (T.erase p₀) ≤ M ↔ cocyclicPrimeLift G H T ≤ M := by
            simpa [Finset.insert_erase hpT] using
              (hins (T.erase p₀) ((Finset.erase_subset p₀ T).trans hT_sub)).symm
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨p₀, hpT⟩).ne'
          simp only [hpT, ↓reduceIte, Finset.card_erase_of_mem hpT, hk, Nat.succ_sub_one,
            pow_succ, hiff]
          split_ifs <;> ring
        · have hiff := hins T hT_sub
          simp only [hpT, ↓reduceIte, Finset.card_insert_of_notMem hpT, pow_succ, hiff]
          split_ifs <;> ring
      · intro T _; by_cases hpT : p₀ ∈ T <;> simp [hpT]
      · intro T hT
        rw [Finset.mem_powerset] at hT ⊢
        by_cases hpT : p₀ ∈ T <;> simp only [hpT, ↓reduceIte]
        · exact (Finset.erase_subset p₀ T).trans hT
        · exact Finset.insert_subset_iff.mpr ⟨hp₀P, hT⟩
      · intro T _; by_cases hpT : p₀ ∈ T <;> simp [hpT]
  · rw [show (if M = H then (1 : K) else 0) = 0 from by
      simp [show M ≠ H from fun h ↦ hHle h.symm.le]]
    exact Finset.sum_eq_zero fun T _ ↦ by
      simp [show ¬ cocyclicPrimeLift G H T ≤ M from
        fun h ↦ hHle ((le_cocyclicPrimeLift G H T).trans h)]

/-- Over the algebraic closure $K = \overline{\mathbb{F}}$, each cocyclic idempotent $e_H$
decomposes as the sum of character idempotents $e_\chi$ over characters $\chi : G \to K^\times$
with $\ker(\chi) = H$. -/
theorem mapRingHom_cocyclicIdem_eq_sum_charIdempotent (F G : Type*) [Field F] [CommGroup G]
    [Fintype G] (H : Subgroup G) (hH : IsCocyclic H ∨ H = ⊤) (hG : (Nat.card G : F) ≠ 0)
    [DecidablePred (fun χ : G →* (AlgebraicClosure F)ˣ ↦ χ.ker = H)] :
    MonoidAlgebra.mapRingHom G (algebraMap F (AlgebraicClosure F)) (cocyclicIdem F G H) =
      ∑ χ ∈ Finset.univ.filter (fun χ : G →* (AlgebraicClosure F)ˣ ↦ χ.ker = H),
        TauCeti.charIdempotent χ := by
  classical
  let K := AlgebraicClosure F
  rw [cocyclicIdem_def, map_sum, Finset.sum_congr rfl fun T _ ↦ by
    rw [show MonoidAlgebra.mapRingHom G (algebraMap F K)
        ((-1 : F) ^ T.card • subgroupIdem F (cocyclicPrimeLift G H T)) =
        (-1 : K) ^ T.card • MonoidAlgebra.mapRingHom G (algebraMap F K)
          (subgroupIdem F (cocyclicPrimeLift G H T)) from by
        ext g
        simp only [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_neg, map_one],
      mapRingHom_subgroupIdem_eq_sum_charIdempotent F G _ hG, Finset.smul_sum]]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun χ _ ↦ by
    have hsc : (∑ T ∈ H.index.primeFactors.powerset,
        if cocyclicPrimeLift G H T ≤ χ.ker then (-1 : K) ^ T.card • TauCeti.charIdempotent χ
        else 0) =
        (∑ T ∈ H.index.primeFactors.powerset,
          if cocyclicPrimeLift G H T ≤ χ.ker then (-1 : K) ^ T.card else 0) •
          TauCeti.charIdempotent χ := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun T _ ↦ by split_ifs <;> simp
    rw [hsc, sum_pow_neg_one_primeLift_eq K H hH χ.ker]]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_; by_cases h : χ.ker = H <;> simp [h]

/-- Completeness of the cocyclic idempotents: in $\mathbb{F}G$ with $|G| \ne 0$ in $\mathbb{F}$,
$\sum_{H \in \mathcal{S}_{cc}(G) \cup \{G\}} e_H = 1$. -/
theorem sum_cocyclicIdem_eq_one (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    [Fintype (Subgroup G)]
    [DecidablePred (fun H : Subgroup G ↦ IsCocyclic H ∨ H = ⊤)]
    (hG : (Nat.card G : F) ≠ 0) :
    ∑ H ∈ Finset.univ.filter (fun H : Subgroup G ↦ IsCocyclic H ∨ H = ⊤),
      cocyclicIdem F G H = 1 := by
  classical
  let K := AlgebraicClosure F
  have _ := neZero_exponent_of_natCard_ne_zero (G := G) hG
  have hGK_ne : (Nat.card G : K) ≠ 0 := by
    simpa [map_natCast] using (algebraMap F K).injective.ne hG
  apply mapRingHom_injective_of_injective (algebraMap F K).injective
  rw [map_sum, map_one, Finset.sum_congr rfl fun H hH ↦
    mapRingHom_cocyclicIdem_eq_sum_charIdempotent F G H (Finset.mem_filter.mp hH).2 hG]
  have hmaps : ∀ χ ∈ (Finset.univ : Finset (G →* Kˣ)),
      χ.ker ∈ Finset.univ.filter (fun H : Subgroup G ↦ IsCocyclic H ∨ H = ⊤) := fun χ _ ↦ by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases htop : χ.ker = ⊤
    · exact Or.inr htop
    · have _ : Finite (G ⧸ χ.ker) := inferInstance
      exact Or.inl (isCocyclic_iff_of_comm.mpr ⟨htop, isCyclic_of_injective_ringHom
        ((Units.coeHom K).comp (QuotientGroup.kerLift χ))
        (Units.val_injective.comp (QuotientGroup.kerLift_injective χ))⟩)
  rw [show (∑ H ∈ Finset.univ.filter (fun H : Subgroup G ↦ IsCocyclic H ∨ H = ⊤),
      ∑ χ ∈ Finset.univ.filter (fun χ : G →* Kˣ ↦ χ.ker = H),
        TauCeti.charIdempotent χ) =
      ∑ χ : G →* Kˣ, TauCeti.charIdempotent χ from by
    simpa [eq_comm] using
      (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.univ.filter (fun H : Subgroup G ↦ IsCocyclic H ∨ H = ⊤))
        (g := fun χ : G →* Kˣ ↦ χ.ker) hmaps (fun χ ↦ TauCeti.charIdempotent χ)),
    TauCeti.sum_charIdempotent (O := K) (H := G) hGK_ne.isUnit]

private noncomputable def charKerEqEquivPrimitiveRoots (F G : Type*) [Field F] [CommGroup G]
    [Fintype G] (H : Subgroup G) (hcyc : IsCyclic (G ⧸ H)) :
    {χ : G →* (AlgebraicClosure F)ˣ // χ.ker = H} ≃
      {ζ : AlgebraicClosure F // IsPrimitiveRoot ζ H.index} := by
  classical
  let K := AlgebraicClosure F
  set m : ℕ := H.index
  have hm_pos : 0 < m := Subgroup.index_pos (H := H)
  let z : G ⧸ H := hcyc.exists_generator.choose
  have hz : ∀ x : G ⧸ H, x ∈ Subgroup.zpowers z := hcyc.exists_generator.choose_spec
  have hz_ord : orderOf z = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hz, ← Subgroup.index_eq_card]
  let eZ : Multiplicative (ZMod m) ≃* G ⧸ H :=
    zmodMulEquivOfGenerator hz (Subgroup.index_eq_card H).symm
  have _ : NeZero m := ⟨hm_pos.ne'⟩
  refine
    { toFun χ := ⟨((QuotientGroup.lift H χ.1 (le_of_eq χ.2.symm) z : Kˣ) : K), by
        have hinj : Function.Injective (QuotientGroup.lift H χ.1 (le_of_eq χ.2.symm)) := by
          rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_lift, χ.2]
          ext q
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
          simp [QuotientGroup.eq_one_iff]
        rw [IsPrimitiveRoot.iff_orderOf, orderOf_units, orderOf_injective _ hinj z, hz_ord]⟩
      invFun ζ := ⟨(MonoidHom.comp
        { toFun x := (ζ.2.isUnit hm_pos.ne').unit ^ (ZMod.val x.toAdd)
          map_one' := by simp
          map_mul' x y := by
            have hu : orderOf (ζ.2.isUnit hm_pos.ne').unit = m := by
              rw [← orderOf_units, IsUnit.unit_spec, ← ζ.2.eq_orderOf]
            have hmod : ∀ n, (ζ.2.isUnit hm_pos.ne').unit ^ (n % m) =
                (ζ.2.isUnit hm_pos.ne').unit ^ n := fun n ↦ by
              simpa [hu] using pow_mod_orderOf (ζ.2.isUnit hm_pos.ne').unit n
            simp only [toAdd_mul, ZMod.val_add, hmod, pow_add] }
        eZ.symm.toMonoidHom).comp (QuotientGroup.mk' H), by
        ext g
        simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          MonoidHom.coe_mk, OneHom.coe_mk]
        have hu : orderOf (ζ.2.isUnit hm_pos.ne').unit = m := by
          rw [← orderOf_units, IsUnit.unit_spec, ← ζ.2.eq_orderOf]
        rw [← orderOf_dvd_iff_pow_eq_one, hu]
        refine ⟨fun hdvd ↦ ?_, fun hgH ↦ by simp [(QuotientGroup.eq_one_iff g).mpr hgH]⟩
        have hval0 : ZMod.val (eZ.symm (QuotientGroup.mk' H g)).toAdd = 0 :=
          Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)
        exact (QuotientGroup.eq_one_iff g).mp (eZ.symm.injective (by
          simpa using (show eZ.symm (QuotientGroup.mk' H g) = 1 from by
            rw [← ofAdd_toAdd (eZ.symm (QuotientGroup.mk' H g)),
              ← ZMod.natCast_zmod_val (eZ.symm (QuotientGroup.mk' H g)).toAdd,
              hval0, Nat.cast_zero, ofAdd_zero])))⟩
      left_inv χ := by
        ext g
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hz (QuotientGroup.mk' H g))
        have hzpow : z ^ (k : ZMod m).val = QuotientGroup.mk' H g := by
          conv_lhs => rw [← zpow_natCast, ZMod.val_intCast, ← hz_ord]
          rw [zpow_mod_orderOf, hk]
        simp only [eZ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.coe_mk,
          OneHom.coe_mk, ← hk, zmodMulEquivOfGenerator_symm_apply_zpow, toAdd_ofAdd]
        rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec]
        change ((QuotientGroup.lift H χ.1 (le_of_eq χ.2.symm) z : Kˣ) : K) ^ (k : ZMod m).val =
          ((χ.1 g : Kˣ) : K)
        rw [← Units.val_pow_eq_pow_val, ← map_pow, hzpow, QuotientGroup.mk'_apply,
          QuotientGroup.lift_mk']
      right_inv ζ := by
        apply Subtype.ext
        obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective H z
        change ((QuotientGroup.lift H ((MonoidHom.comp _ eZ.symm.toMonoidHom).comp
          (QuotientGroup.mk' H)) _ z : Kˣ) : K) = ζ.1
        rw [← hg, QuotientGroup.mk'_apply, QuotientGroup.lift_mk']
        simp only [eZ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.coe_mk,
          OneHom.coe_mk, hg, zmodMulEquivOfGenerator_symm_apply_generator, toAdd_ofAdd]
        rcases eq_or_ne m 1 with hm1 | hm1
        · have hu1 : (ζ.2.isUnit hm_pos.ne').unit = 1 := by
            rw [← orderOf_eq_one_iff, ← orderOf_units, IsUnit.unit_spec, ← ζ.2.eq_orderOf, hm1]
          rw [hu1, one_pow, Units.val_one]
          have hm1' : orderOf ζ.1 = 1 := by rw [← ζ.2.eq_orderOf, hm1]
          exact (orderOf_eq_one_iff.mp hm1').symm
        · have _ : Fact (1 < m) := ⟨Nat.lt_of_le_of_ne hm_pos (Ne.symm hm1)⟩
          rw [ZMod.val_one, pow_one, IsUnit.unit_spec] }

private lemma exists_char_ker_eq (F G : Type*) [Field F] [CommGroup G] [Finite G]
    (H : Subgroup G) (hH : IsCocyclic H ∨ H = ⊤) (hG : (Nat.card G : F) ≠ 0) :
    ∃ χ : G →* (AlgebraicClosure F)ˣ, χ.ker = H := by
  let _ := Fintype.ofFinite G
  let K := AlgebraicClosure F
  have _ := neZero_exponent_of_natCard_ne_zero (G := G) hG
  have hcyc : IsCyclic (G ⧸ H) := by
    rcases hH with hC | rfl
    · exact hC.isCyclic_quotient
    · have := QuotientGroup.subsingleton_quotient_top (G := G); exact isCyclic_of_subsingleton
  have hdvd : H.index ∣ Monoid.exponent G := by
    obtain ⟨z, hz⟩ := hcyc.exists_generator
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H z
    rw [Subgroup.index_eq_card, ← orderOf_eq_card_of_forall_mem_zpowers hz]
    exact (orderOf_dvd_of_pow_eq_one (by
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, pow_orderOf_eq_one]
      exact H.one_mem)).trans (Monoid.order_dvd_exponent g)
  have _ : HasEnoughRootsOfUnity K H.index := HasEnoughRootsOfUnity.of_dvd K hdvd
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K H.index
  exact ⟨_, ((charKerEqEquivPrimitiveRoots F G H hcyc).symm ⟨ζ, hζ⟩).2⟩

/-- Every character idempotent $e_\chi$ is nonzero when $|G| \ne 0$ in the base field. -/
theorem charIdempotent_ne_zero {F G : Type*} [Field F] [Group G] [Fintype G]
    (hG : (Nat.card G : F) ≠ 0) (χ : G →* Fˣ) : TauCeti.charIdempotent χ ≠ 0 := fun h0 ↦ by
  have hcoeff : (TauCeti.charIdempotent χ).coeff 1 = 0 := by rw [h0]; simp
  rw [TauCeti.coeff_charIdempotent, map_one, inv_one, Units.val_one, mul_one] at hcoeff
  exact one_ne_zero ((Ring.mul_inverse_cancel _ hG.isUnit).symm.trans (by rw [hcoeff, mul_zero]))

/-- Every cocyclic idempotent $e_H$ ($H < G$ cocyclic or $H = G$) is nonzero when
$|G| \ne 0$ in $\mathbb{F}$. -/
theorem cocyclicIdem_ne_zero (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (H : Subgroup G) (hH : IsCocyclic H ∨ H = ⊤) (hG : (Nat.card G : F) ≠ 0) :
    cocyclicIdem F G H ≠ 0 := by
  classical
  let K := AlgebraicClosure F
  obtain ⟨χ₀, hχ₀⟩ := exists_char_ker_eq F G H hH hG
  intro h0
  have hmul := congrArg (· * TauCeti.charIdempotent χ₀)
    ((mapRingHom_cocyclicIdem_eq_sum_charIdempotent F G H hH hG).symm.trans
      (by rw [h0, map_zero]))
  rw [Finset.sum_mul, zero_mul, Finset.sum_congr rfl fun χ _ ↦ TauCeti.charIdempotent_mul χ χ₀,
    Finset.sum_ite_eq'] at hmul
  simp only [Finset.mem_filter, Finset.mem_univ, hχ₀, and_self, ↓reduceIte] at hmul
  exact charIdempotent_ne_zero (by simpa [map_natCast] using (algebraMap F K).injective.ne hG)
    χ₀ hmul

/-- Every cocyclic ideal $I_H = (\mathbb{F}G)e_H$ is nonzero when $|G| \ne 0$ in $\mathbb{F}$. -/
theorem cocyclicIdeal_ne_bot (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (H : Subgroup G) (hH : IsCocyclic H ∨ H = ⊤) (hG : (Nat.card G : F) ≠ 0) :
    cocyclicIdeal F G H ≠ ⊥ := by
  rw [cocyclicIdeal_def, Submodule.ne_bot_iff]
  exact ⟨cocyclicIdem F G H, Ideal.subset_span rfl, cocyclicIdem_ne_zero F G H hH hG⟩

/-- Distinct cocyclic (or whole-group) subgroups yield distinct idempotents:
$e_H = e_K \iff H = K$. -/
theorem cocyclicIdem_eq_iff (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    {H K : Subgroup G} (hH : IsCocyclic H ∨ H = ⊤) (hK : IsCocyclic K ∨ K = ⊤)
    (hG : (Nat.card G : F) ≠ 0) :
    cocyclicIdem F G H = cocyclicIdem F G K ↔ H = K := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  by_contra hne
  have hmul := cocyclicIdem_mul_cocyclicIdem_of_ne F G hH hK hne hG
  rw [← heq, (isIdempotentElem_cocyclicIdem F G H hH hG).eq] at hmul
  exact cocyclicIdem_ne_zero F G H hH hG hmul

/-- Distinct cocyclic (or whole-group) subgroups yield distinct ideals:
$I_H = I_K \iff H = K$. -/
theorem cocyclicIdeal_eq_iff (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    {H K : Subgroup G} (hH : IsCocyclic H ∨ H = ⊤) (hK : IsCocyclic K ∨ K = ⊤)
    (hG : (Nat.card G : F) ≠ 0) :
    cocyclicIdeal F G H = cocyclicIdeal F G K ↔ H = K := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  by_contra hne
  have hmem : cocyclicIdem F G K ∈ cocyclicIdeal F G H :=
    heq ▸ cocyclicIdeal_def F G K ▸ Ideal.subset_span (Set.mem_singleton _)
  have hmul_self : cocyclicIdem F G K * cocyclicIdem F G H = cocyclicIdem F G K :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self
      (isIdempotentElem_cocyclicIdem F G H hH hG)).mp (cocyclicIdeal_def F G H ▸ hmem)
  exact cocyclicIdem_ne_zero F G K hK hG
    (hmul_self.symm.trans (cocyclicIdem_mul_cocyclicIdem_of_ne F G hK hH (Ne.symm hne) hG))

private lemma finrank_span_singleton_mapRingHom (F G : Type*) [Field F] [CommGroup G] [Finite G]
    (e : MonoidAlgebra F G) :
    Module.finrank F (Ideal.span {e} : Ideal (MonoidAlgebra F G)) =
      Module.finrank (AlgebraicClosure F)
        (Ideal.span {MonoidAlgebra.mapRingHom G (algebraMap F (AlgebraicClosure F)) e} :
          Ideal (MonoidAlgebra (AlgebraicClosure F) G)) := by
  classical
  let _ := Fintype.ofFinite G
  let K := AlgebraicClosure F
  let Φ := MonoidAlgebra.mapRingHom G (algebraMap F K)
  let b := Module.finBasis F (Ideal.span {e} : Ideal (MonoidAlgebra F G))
  set d := Module.finrank F (Ideal.span {e} : Ideal (MonoidAlgebra F G))
  let w : Fin d → (Ideal.span {Φ e} : Ideal (MonoidAlgebra K G)) := fun i ↦
    ⟨Φ (b i).1, by
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (b i).2
      exact Ideal.mem_span_singleton.mpr ⟨Φ r, by rw [← map_mul, hr]⟩⟩
  have hli : LinearIndependent K w := by
    let ev : (Ideal.span {e} : Ideal (MonoidAlgebra F G)) →ₗ[F] (G → F) :=
      { toFun x g := (x : MonoidAlgebra F G).coeff g
        map_add' _ _ := funext fun _ ↦ by simp
        map_smul' _ _ := funext fun _ ↦ by simp }
    have hKv := (linearIndependent_algebraMap_comp_iff (R := F) (S := K)).mpr
      (b.linearIndependent.map' ev (LinearMap.ker_eq_bot.mpr fun _ _ hxy ↦
        Subtype.ext (by ext g; exact congrFun hxy g)))
    rw [Fintype.linearIndependent_iff] at hKv ⊢
    intro c hc i
    refine hKv c (funext fun g ↦ ?_) i
    have hcoeff : (∑ j : Fin d, c j • w j :
        (Ideal.span {Φ e} : Ideal (MonoidAlgebra K G))).1.coeff g = 0 := by rw [hc]; simp
    simpa [w, Φ, ev, MonoidAlgebra.coeff_sum, smul_eq_mul] using hcoeff
  have hsp : ∀ y : (Ideal.span {Φ e} : Ideal (MonoidAlgebra K G)),
      y ∈ Submodule.span K (Set.range w) := by
    rintro ⟨y, hy⟩
    rcases Ideal.mem_span_singleton.mp hy with ⟨r, rfl⟩
    have hr : r = ∑ g : G, r.coeff g • MonoidAlgebra.single g (1 : K) := by
      ext a; simp [MonoidAlgebra.coeff_sum]
    let y₀ : G → (Ideal.span {Φ e} : Ideal (MonoidAlgebra K G)) := fun g ↦
      ⟨Φ e * MonoidAlgebra.single g (1 : K), Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)⟩
    have hterm : ∀ g : G, y₀ g ∈ Submodule.span K (Set.range w) := fun g ↦ by
      let x₀ : (Ideal.span {e} : Ideal (MonoidAlgebra F G)) :=
        ⟨e * MonoidAlgebra.single g (1 : F), Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)⟩
      have hsub : y₀ g = ∑ i : Fin d, algebraMap F K (b.repr x₀ i) • w i := by
        apply Subtype.ext
        dsimp only [y₀]
        rw [Submodule.coe_sum]
        have hx₀_sum : x₀.1 = ∑ i : Fin d, b.repr x₀ i • (b i).1 := by
          simpa [-Module.Basis.sum_repr] using congrArg Subtype.val (b.sum_repr x₀).symm
        have h1 : Φ e * MonoidAlgebra.single g (1 : K) = Φ x₀.1 := by simp [x₀, Φ]
        rw [h1, hx₀_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ext a
        simp [w, Φ, MonoidAlgebra.coeff_mapRingHom, Algebra.smul_def]
      rw [hsub]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hy_eq : (⟨Φ e * r, hy⟩ : (Ideal.span {Φ e} : Ideal (MonoidAlgebra K G))) =
        ∑ g : G, r.coeff g • y₀ g := by
      apply Subtype.ext
      dsimp only [y₀]
      rw [Submodule.coe_sum]
      conv_lhs => rw [hr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Submodule.coe_smul_of_tower, mul_smul_comm]
    rw [hy_eq]
    exact Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (hterm g)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli fun x _ ↦ hsp x), Fintype.card_fin]

/-- Dimension formula for cocyclic ideals: for $H \le G$ with $G/H$ cyclic (or $H = G$) and
$|G| \ne 0$ in $\mathbb{F}$, $\dim_{\mathbb{F}}(I_H) = \varphi([G : H])$. -/
theorem idealDim_cocyclicIdeal (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (H : Subgroup G) (hH : IsCocyclic H ∨ H = ⊤) (hG : (Nat.card G : F) ≠ 0) :
    idealDim F (cocyclicIdeal F G H) = Nat.totient H.index := by
  classical
  let K := AlgebraicClosure F
  have _ := neZero_exponent_of_natCard_ne_zero (G := G) hG
  have hGK_ne : (Nat.card G : K) ≠ 0 := by
    simpa [map_natCast] using (algebraMap F K).injective.ne hG
  rw [idealDim_def, cocyclicIdeal_def,
    finrank_span_singleton_mapRingHom F G (cocyclicIdem F G H),
    mapRingHom_cocyclicIdem_eq_sum_charIdempotent F G H hH hG]
  set C_H := Finset.univ.filter (fun χ : G →* Kˣ ↦ χ.ker = H)
  have hchar_mul : ∀ χ ∈ C_H, TauCeti.charIdempotent χ *
      (∑ χ' ∈ C_H, TauCeti.charIdempotent χ') = TauCeti.charIdempotent χ := fun χ hχ ↦ by
    rw [Finset.mul_sum, Finset.sum_eq_single χ
        (fun χ' _ hne ↦ TauCeti.charIdempotent_mul_charIdempotent_of_ne hne.symm)
        (fun h ↦ False.elim (h hχ)),
      (TauCeti.isIdempotentElem_charIdempotent χ).eq]
  have hmem : ∀ f : C_H → K, (∑ χ : C_H, f χ • TauCeti.charIdempotent χ.1) ∈
      (Ideal.span {∑ χ ∈ C_H, TauCeti.charIdempotent χ} : Ideal (MonoidAlgebra K G)) := fun f ↦
    (show (∑ χ : C_H, f χ • TauCeti.charIdempotent χ.1) *
        (∑ χ ∈ C_H, TauCeti.charIdempotent χ) =
        ∑ χ : C_H, f χ • TauCeti.charIdempotent χ.1 from by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [smul_mul_assoc, hchar_mul χ.1 χ.2]) ▸
      Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  let ψ : (C_H → K) ≃ₗ[K]
      (Ideal.span {∑ χ ∈ C_H, TauCeti.charIdempotent χ} : Ideal (MonoidAlgebra K G)) :=
    LinearEquiv.ofBijective
      { toFun f := ⟨∑ χ : C_H, f χ • TauCeti.charIdempotent χ.1, hmem f⟩
        map_add' _ _ := Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
        map_smul' _ _ := Subtype.ext (by simp [Finset.smul_sum, smul_smul]) }
      ⟨fun f₁ f₂ h ↦ by
        ext χ
        have hmul := congrArg (· * TauCeti.charIdempotent χ.1)
          (show ∑ η : C_H, (f₁ η - f₂ η) • TauCeti.charIdempotent η.1 = 0 from by
            simpa [sub_smul, Finset.sum_sub_distrib] using
              sub_eq_zero.mpr (congrArg Subtype.val h))
        rw [Finset.sum_mul, zero_mul] at hmul
        have hterm : ∀ η : C_H,
            ((f₁ η - f₂ η) • TauCeti.charIdempotent η.1) * TauCeti.charIdempotent χ.1 =
            if η = χ then (f₁ χ - f₂ χ) • TauCeti.charIdempotent χ.1 else 0 := fun η ↦ by
          rw [smul_mul_assoc, TauCeti.charIdempotent_mul]
          by_cases hη : η = χ
          · subst hη; simp
          · simp [hη]
        rw [Finset.sum_congr rfl (fun η _ ↦ hterm η), Finset.sum_ite_eq'] at hmul
        simp only [Finset.mem_univ, ↓reduceIte] at hmul
        rcases smul_eq_zero.mp hmul with hsub | h0
        · exact sub_eq_zero.mp hsub
        · exact False.elim (charIdempotent_ne_zero hGK_ne χ.1 h0),
      fun ⟨y, hy⟩ ↦ by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hy
        refine ⟨fun χ ↦ ∑ g : G, r.coeff g * ((χ.1 g : Kˣ) : K), Subtype.ext ?_⟩
        change (∑ χ : C_H, (∑ g : G, r.coeff g * ((χ.1 g : Kˣ) : K)) •
          TauCeti.charIdempotent χ.1) = y
        rw [hr, mul_comm, Finset.mul_sum, ← Finset.sum_coe_sort C_H]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        have hr_sum : r = ∑ g : G, r.coeff g • MonoidAlgebra.single g (1 : K) := by
          ext a; simp [MonoidAlgebra.coeff_sum]
        conv_rhs => rw [hr_sum, Finset.sum_mul]
        simp_rw [smul_mul_assoc, TauCeti.single_mul_charIdempotent, smul_smul, ← Finset.sum_smul]⟩
  rw [← ψ.finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hcyc : IsCyclic (G ⧸ H) := by
    rcases hH with hC | rfl
    · exact hC.isCyclic_quotient
    · have := QuotientGroup.subsingleton_quotient_top (G := G); exact isCyclic_of_subsingleton
  obtain ⟨χ₀, hχ₀⟩ := exists_char_ker_eq F G H hH hG
  obtain ⟨ζ₀, hζ₀⟩ := charKerEqEquivPrimitiveRoots F G H hcyc ⟨χ₀, hχ₀⟩
  calc Fintype.card C_H
      = Nat.card {ζ : K // IsPrimitiveRoot ζ H.index} := by
          rw [← Nat.card_eq_fintype_card]
          exact Nat.card_congr (Equiv.trans
            ⟨fun χ ↦ ⟨χ.1, (Finset.mem_filter.mp χ.2).2⟩,
              fun χ ↦ ⟨χ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, χ.2⟩⟩,
              fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
            (charKerEqEquivPrimitiveRoots F G H hcyc))
    _ = Nat.card (primitiveRoots H.index K) := Nat.card_congr
          ⟨fun ζ ↦ ⟨ζ.1, (mem_primitiveRoots (Subgroup.index_pos (H := H))).mpr ζ.2⟩,
            fun ζ ↦ ⟨ζ.1, (mem_primitiveRoots (Subgroup.index_pos (H := H))).mp ζ.2⟩,
            fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    _ = Nat.totient H.index := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe, hζ₀.card_primitiveRoots]

/-- In a finite abelian $p$-group algebra $\mathbb{F}G$ with $|G| \ne 0$ in $\mathbb{F}$, the
dimension of a cocyclic ideal $I_H$ ($H < G$ cocyclic) equals $[G : H] - [G : H^*]$. -/
theorem idealDim_cocyclicIdeal_of_isPGroup (p : ℕ) (hp : p.Prime) (F G : Type*) [Field F]
    [CommGroup G] [Fintype G] (hGp : IsPGroup p G) (H : Subgroup G) (hH : IsCocyclic H)
    (hG : (Nat.card G : F) ≠ 0) :
    idealDim F (cocyclicIdeal F G H) = H.index - (cocyclicCover G p H).index := by
  have : Fact p.Prime := ⟨hp⟩
  rw [idealDim_cocyclicIdeal F G H (Or.inl hH) hG]
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card.mp (hGp.to_quotient H)).imp fun k hk ↦ by
    rwa [← Subgroup.index_eq_card] at hk
  rcases k with - | r
  · rw [pow_zero] at hk; exact False.elim (hH.ne_top (Subgroup.index_eq_one.mp hk))
  let Q : Subgroup (G ⧸ H) := (cocyclicCover G p H).map (QuotientGroup.mk' H)
  have hmul : Nat.card Q * (cocyclicCover G p H).index = H.index := by
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card,
      ← Nat.card_congr (QuotientGroup.quotientQuotientEquivQuotient H (cocyclicCover G p H)
        (le_cocyclicCover G p H)).toEquiv]
    exact Subgroup.card_mul_index Q
  have hQ_card : Nat.card Q = p := by
    have hcardQ : Nat.card (G ⧸ H) = p ^ (r + 1) := (Subgroup.index_eq_card H).symm.trans hk
    have : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let eZ : Multiplicative (ZMod (p ^ (r + 1))) ≃* G ⧸ H :=
      (ZMod.ringEquivCongr hcardQ).toAddEquiv.toMultiplicative.symm.trans
        (zmodCyclicMulEquiv hH.isCyclic_quotient)
    let φ : Q ≃ {x : ZMod (p ^ (r + 1)) // (p : ZMod (p ^ (r + 1))) * x = 0} :=
      ⟨fun q ↦ ⟨(eZ.symm q.1).toAdd, by
          rcases q.2 with ⟨g, hg, hgq⟩
          change g ∈ cocyclicCover G p H at hg; rw [mem_cocyclicCover_iff] at hg
          simpa [nsmul_eq_mul] using
            congrArg Multiplicative.toAdd (show (eZ.symm q.1) ^ p = 1 from by
              rw [← map_pow, ← hgq, ← map_pow, QuotientGroup.mk'_apply,
                (QuotientGroup.eq_one_iff (g ^ p)).mpr hg, map_one])⟩,
        fun x ↦ ⟨eZ (Multiplicative.ofAdd x.1), by
          obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective H (eZ (Multiplicative.ofAdd x.1))
          refine ⟨g, ?_, hg⟩; change g ∈ cocyclicCover G p H
          rw [mem_cocyclicCover_iff, ← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply,
            map_pow, hg, ← map_pow, show (Multiplicative.ofAdd x.1) ^ p = 1 from by
              rw [← ofAdd_nsmul, nsmul_eq_mul, x.2, ofAdd_zero], map_one]⟩,
        fun q ↦ Subtype.ext (eZ.apply_symm_apply q.1),
        fun x ↦ Subtype.ext (eZ.symm_apply_apply _)⟩
    have hZ : {x : ZMod (p ^ (r + 1)) // (p : ZMod (p ^ (r + 1))) * x = 0} ≃ Fin p :=
      ⟨fun x ↦ ⟨x.1.val / p ^ r,
          Nat.div_lt_of_lt_mul (by simpa [pow_succ] using ZMod.val_lt x.1)⟩,
        fun i ↦ ⟨(i.1 * p ^ r : ℕ), by
          rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]; exact ⟨i.1, by ring⟩⟩,
        fun x ↦ Subtype.ext <| by
          have hdvd : p ^ r ∣ x.1.val := Nat.dvd_of_mul_dvd_mul_left hp.pos (pow_succ' p r ▸
            (ZMod.natCast_eq_zero_iff (p * x.1.val) (p ^ (r + 1))).mp
              (by simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using x.2))
          change ((x.1.val / p ^ r * p ^ r : ℕ) : ZMod (p ^ (r + 1))) = x.1
          rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val],
        fun i ↦ Fin.ext <| by
          have hlt : i.1 * p ^ r < p ^ (r + 1) := by
            rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right i.2 (pow_pos hp.pos r)
          change ((i.1 * p ^ r : ℕ) : ZMod (p ^ (r + 1))).val / p ^ r = i.1
          rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ (pow_pos hp.pos r)]⟩
    rw [Nat.card_congr (φ.trans hZ), Nat.card_fin]
  rw [hQ_card, hk, pow_succ'] at hmul
  have hcov : (cocyclicCover G p H).index = p ^ r := Nat.mul_left_cancel hp.pos hmul
  rw [hk, hcov, Nat.totient_prime_pow_succ hp r, pow_succ, Nat.mul_sub_left_distrib, mul_one]

end CharacterIdempotents

end Papers.arxiv_2201_06366
