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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2201_06366.Defs
public import Papers.arxiv_2201_06366.PrimaryCocyclic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Papers.arxiv_2201_06366.CharacterIdempotents
import Papers.arxiv_2201_06366.CocyclicWeight
import Papers.arxiv_2201_06366.CornerReduction
import Papers.arxiv_2201_06366.HomocyclicClassification
import Papers.arxiv_2201_06366.IdempotentAlgebra
import Papers.arxiv_2201_06366.MinimalIdeals


/-!
# Composite Abelian Group Codes: Weights and Conditions A and B

Primary factorization of cocyclic idempotents $e_H = \prod_p e_{H_p}$, the composite minimum
weight formula $w(I_H) = 2^{k - |S|} |H|$, characterization of Condition A and Condition B for
$\mathcal{I}_{\mathbb{F}_q G}$ when $G$ has odd order, and the $C_6$ over $\mathbb{F}_5$
counterexample showing the necessity of odd $|G|$.

## Main declarations

- `primeFactors_index_eq_filter_primaryPart_ne_top`, `card_primeFactors_index_eq_sdiff`,
  `card_primeFactors_index_eq_sub`: prime factors of $[G : H]$ via non-full primary parts.
- `cocyclicIdem_eq_prod_primaryPart`: primary product factorization
  $e_H = \prod_{p \mid |G|} e_{H_p}$ in $\mathbb{F}G$.
- `natCard_ne_zero_of_coprime_card`, `idealWeight_cocyclicIdeal_eq_pow_sub`,
  `idealWeight_cocyclicIdeal_eq_pow_sdiff`: composite minimum Hamming weight formula
  $w(I_H) = 2^{k - |S|} |H|$ (Lemma `reduction2`).
- `conditionA_cocyclicIdealSet_iff`, `example_c6_zmod5`: characterization of Condition A for
  odd-order composite groups (Theorem `main2A`) and the $C_6$ over $\mathbb{F}_5$ example.
- `idealWeightDist_cocyclicIdeal_eq_of_card_eq`, `conditionB_cocyclicIdealSet_iff`: equality of
  weight distributions for equal-order cocyclic subgroups and characterization of Condition B
  for odd-order composite groups (Theorem `main2B`).

## Source correspondence

- Formalizes the primary idempotent product $e_H = e_{H_{p_1}} \cdots e_{H_{p_k}}$ (`Sec:2`,
  lines 212–220) and Section 4 (`reduction2` at lines 439–458, `main2A` at lines 461–488, the
  $C_6$ over $\mathbb{F}_5$ example at lines 493–499, and `main2B` at lines 501–529) of
  `main.tex` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2201_06366

/-! ### 1. Primary Index Factorization and Product Formula for `cocyclicIdem` -/

section PrimaryIdempotentProduct

/-- The prime factors of `[G : H]` are precisely the prime factors `p` of `|G|` for which
`primaryPart H p ≠ ⊤`. -/
theorem primeFactors_index_eq_filter_primaryPart_ne_top {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) [DecidablePred (fun p ↦ primaryPart H p ≠ ⊤)] :
    H.index.primeFactors =
      (Nat.card G).primeFactors.filter (fun p ↦ primaryPart H p ≠ ⊤) := by
  have hfact (p : ℕ) : (Nat.card G).factorization p =
      (Nat.card H).factorization p + H.index.factorization p := by
    rw [← Subgroup.card_mul_index H, Nat.factorization_mul Nat.card_pos.ne'
      (Subgroup.index_pos (H := H)).ne', Finsupp.add_apply]
  ext p
  rw [Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpdvd, _⟩
    refine ⟨⟨hp, hpdvd.trans (Subgroup.index_dvd_card H), Nat.card_pos.ne'⟩, fun htop ↦ ?_⟩
    have hcard_eq : Nat.card (primaryPart H p) = Nat.card (primarySubgroup G p) := by
      rw [htop, Subgroup.card_top]
    rw [natCard_primaryPart_eq H hp, natCard_primarySubgroup G hp] at hcard_eq
    have hexp_eq := Nat.pow_right_injective hp.two_le hcard_eq
    have hidx0 : H.index.factorization p = 0 := by have := hfact p; omega
    exact ((hp.dvd_iff_one_le_factorization (Subgroup.index_pos (H := H)).ne').mp hpdvd).not_gt
      (by omega)
  · rintro ⟨⟨hp, _, _⟩, hne⟩
    refine ⟨hp, ?_, (Subgroup.index_pos (H := H)).ne'⟩
    rw [hp.dvd_iff_one_le_factorization (Subgroup.index_pos (H := H)).ne']
    by_contra! hlt
    have hexp_eq : (Nat.card H).factorization p = (Nat.card G).factorization p := by
      have := hfact p; omega
    have hcard_eq : Nat.card (primaryPart H p) = Nat.card (primarySubgroup G p) := by
      rw [natCard_primaryPart_eq H hp, natCard_primarySubgroup G hp, hexp_eq]
    exact hne (Subgroup.eq_top_of_card_eq (primaryPart H p) hcard_eq)

/-- Cardinality of `H.index.primeFactors` as the set difference of `(Nat.card G).primeFactors`
and the primes with `primaryPart H p = ⊤`. -/
theorem card_primeFactors_index_eq_sdiff {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) [DecidablePred (fun p ↦ primaryPart H p = ⊤)] :
    H.index.primeFactors.card =
      ((Nat.card G).primeFactors \
        (Nat.card G).primeFactors.filter (fun p ↦ primaryPart H p = ⊤)).card := by
  classical
  have hset : (Nat.card G).primeFactors.filter (fun p ↦ primaryPart H p ≠ ⊤) =
      (Nat.card G).primeFactors \
        (Nat.card G).primeFactors.filter (fun p ↦ primaryPart H p = ⊤) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, ne_eq]; tauto
  rw [primeFactors_index_eq_filter_primaryPart_ne_top H, hset]

/-- Cardinality of `H.index.primeFactors` as `k - |S|`, where `k = (Nat.card G).primeFactors.card`
and `S` is the set of prime factors of `|G|` with `primaryPart H p = ⊤`. -/
theorem card_primeFactors_index_eq_sub {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) [DecidablePred (fun p ↦ primaryPart H p = ⊤)] :
    H.index.primeFactors.card =
      (Nat.card G).primeFactors.card -
        ((Nat.card G).primeFactors.filter (fun p ↦ primaryPart H p = ⊤)).card := by
  rw [card_primeFactors_index_eq_sdiff H,
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]

private noncomputable def charEquivPiPrimary (G M : Type*) [CommGroup G] [Finite G]
    [CommMonoid M] :
    (G →* M) ≃ (∀ p : (Nat.card G).primeFactors, primarySubgroup G p.1 →* M) where
  toFun η p := η.comp (primarySubgroup G p.1).subtype
  invFun χ :=
    { toFun g :=
        ∏ p : (Nat.card G).primeFactors, χ p ((primaryDecompositionMulEquiv G).symm g p)
      map_one' := by simp
      map_mul' g₁ g₂ := by simp only [map_mul, Pi.mul_apply, Finset.prod_mul_distrib] }
  left_inv η := by
    ext g
    have hg : g = ∏ p : (Nat.card G).primeFactors,
        (((primaryDecompositionMulEquiv G).symm g p : primarySubgroup G p.1) : G) := by
      rw [← primaryDecompositionMulEquiv_apply, MulEquiv.apply_symm_apply]
    conv_rhs => rw [hg, map_prod]
    rfl
  right_inv χ := by
    funext p; ext x
    change ∏ q : (Nat.card G).primeFactors,
      χ q ((primaryDecompositionMulEquiv G).symm (x : G) q) = χ p x
    rw [primaryDecompositionMulEquiv_symm_coe]
    classical
    rw [Finset.prod_eq_single p]
    · simp
    · intro q _ hqp; simp [Pi.mulSingle_eq_of_ne hqp]
    · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma charEquivPiPrimary_ker_eq_iff {G M : Type*} [CommGroup G] [Finite G]
    [CommMonoid M] (H : Subgroup G)
    (χ : ∀ p : (Nat.card G).primeFactors, primarySubgroup G p.1 →* M) :
    ((charEquivPiPrimary G M).symm χ).ker = H ↔
      ∀ p : (Nat.card G).primeFactors, (χ p).ker = primaryPart H p.1 := by
  have hcomp (p) (x : primarySubgroup G p.1) :
      ((charEquivPiPrimary G M).symm χ) (x : G) = χ p x := by
    change (charEquivPiPrimary G M ((charEquivPiPrimary G M).symm χ) p) x = χ p x
    rw [(charEquivPiPrimary G M).apply_symm_apply]
  constructor
  · intro hker p; ext x
    rw [MonoidHom.mem_ker, mem_primaryPart_iff, ← hker, MonoidHom.mem_ker, hcomp]
  · intro hker; ext g; rw [MonoidHom.mem_ker]
    have hg : g = primaryDecompositionMulEquiv G ((primaryDecompositionMulEquiv G).symm g) :=
      ((primaryDecompositionMulEquiv G).apply_symm_apply g).symm
    conv_rhs => rw [hg, mem_iff_forall_mem_primaryPart]
    simp_rw [← hker, MonoidHom.mem_ker]
    constructor
    · intro hprod p
      set y := (primaryDecompositionMulEquiv G).symm g
      set M_p : ℕ := ∏ q ∈ Finset.univ.erase p, Nat.card (primarySubgroup G q.1)
      have hpow_g : g ^ M_p = ((y p : primarySubgroup G p.1) : G) ^ M_p := by
        conv_lhs => rw [hg, primaryDecompositionMulEquiv_apply]
        rw [← Finset.prod_pow]
        refine Finset.prod_eq_single p (fun q _ hqp ↦ ?_)
          (fun hp ↦ absurd (Finset.mem_univ p) hp)
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem
          (fun r : (Nat.card G).primeFactors ↦ Nat.card (primarySubgroup G r.1))
          (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩)
        rw [show M_p = Nat.card (primarySubgroup G q.1) * k from hk, pow_mul,
          ← Subgroup.coe_pow, pow_card_eq_one', Subgroup.coe_one, one_pow]
      have hM_eq1 : (χ p (y p)) ^ M_p = 1 := by
        rw [← hcomp p (y p), ← map_pow, ← hpow_g, map_pow, hprod, one_pow]
      have hC_eq1 : (χ p (y p)) ^ Nat.card (primarySubgroup G p.1) = 1 := by
        rw [← map_pow, pow_card_eq_one', map_one]
      have hcop : Nat.Coprime M_p (Nat.card (primarySubgroup G p.1)) := by
        refine Nat.Coprime.prod_left fun q hq ↦ ?_
        have hq' := Nat.prime_of_mem_primeFactors q.2
        have hp' := Nat.prime_of_mem_primeFactors p.2
        rw [natCard_primarySubgroup G hq', natCard_primarySubgroup G hp']
        exact ((Nat.coprime_primes hq' hp').mpr
          (Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hq).1)).pow _ _
      exact orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <| hcop.gcd_eq_one ▸
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hM_eq1) (orderOf_dvd_of_pow_eq_one hC_eq1)
    · intro hall
      change ∏ p, χ p ((primaryDecompositionMulEquiv G).symm g p) = 1
      exact Finset.prod_eq_one fun p _ ↦ hall p

private lemma prod_mapDomain_charIdempotent {K G : Type*} [Field K] [CommGroup G] [Fintype G]
    [∀ p : (Nat.card G).primeFactors, Fintype (primarySubgroup G p.1)]
    (χ : ∀ p : (Nat.card G).primeFactors, primarySubgroup G p.1 →* Kˣ) :
    (∏ p : (Nat.card G).primeFactors,
        MonoidAlgebra.mapDomain (primarySubgroup G p.1).subtype
          (TauCeti.charIdempotent (χ p))) =
      TauCeti.charIdempotent ((charEquivPiPrimary G Kˣ).symm χ) := by
  classical
  let η := (charEquivPiPrimary G Kˣ).symm χ
  have hcardG :
      Nat.card G = ∏ p : (Nat.card G).primeFactors, Nat.card (primarySubgroup G p.1) := by
    conv_lhs => rw [Nat.card_congr (primaryDecompositionMulEquiv G).symm.toEquiv, Nat.card_pi]
  have hprod_inv :
      (∏ p : (Nat.card G).primeFactors, Ring.inverse (Nat.card (primarySubgroup G p.1) : K)) =
        Ring.inverse (Nat.card G : K) := by
    simp_rw [Ring.inverse_eq_inv', hcardG, Nat.cast_prod, Finset.prod_inv_distrib]
  have hmap (p : (Nat.card G).primeFactors) :
      MonoidAlgebra.mapDomain (primarySubgroup G p.1).subtype (TauCeti.charIdempotent (χ p)) =
        Ring.inverse (Nat.card (primarySubgroup G p.1) : K) • ∑ a : primarySubgroup G p.1,
          ((((χ p a)⁻¹ : Kˣ) : K) • MonoidAlgebra.single (a : G) (1 : K)) := by
    rw [TauCeti.charIdempotent_eq_sum, MonoidAlgebra.mapDomain_smul]; congr 1
    change MonoidAlgebra.mapDomainRingHom K (primarySubgroup G p.1).subtype _ = _
    rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    change MonoidAlgebra.mapDomain (primarySubgroup G p.1).subtype
      ((((χ p a)⁻¹ : Kˣ) : K) • MonoidAlgebra.of K (primarySubgroup G p.1) a) = _
    rw [MonoidAlgebra.mapDomain_smul, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]; rfl
  simp_rw [hmap, Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod, hprod_inv,
    ← Algebra.smul_def]
  rw [TauCeti.charIdempotent_eq_sum]; congr 1; rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (primaryDecompositionMulEquiv G).toEquiv _ _ fun f ↦ ?_
  have hcoeff :
      (∏ p : (Nat.card G).primeFactors, (((χ p (f p))⁻¹ : Kˣ) : K)) =
        (((η (primaryDecompositionMulEquiv G f))⁻¹ : Kˣ) : K) := by
    have hη : η (primaryDecompositionMulEquiv G f) = ∏ p, χ p (f p) := by
      change ∏ p, χ p
        ((primaryDecompositionMulEquiv G).symm (primaryDecompositionMulEquiv G f) p) = _
      simp_rw [MulEquiv.symm_apply_apply]
    rw [hη, ← Finset.prod_inv_distrib]
    exact (map_prod (Units.coeHom K) (fun p ↦ (χ p (f p))⁻¹) Finset.univ).symm
  have hsing :
      (∏ p : (Nat.card G).primeFactors,
          MonoidAlgebra.single ((f p : primarySubgroup G p.1) : G) (1 : K)) =
        MonoidAlgebra.single (primaryDecompositionMulEquiv G f) (1 : K) := by
    rw [MonoidAlgebra.prod_single, primaryDecompositionMulEquiv_apply, Finset.prod_const_one]
  simp_rw [Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod, hcoeff, hsing,
    ← Algebra.smul_def, MonoidAlgebra.of_apply]; rfl

/-- Primary factorization of the cocyclic idempotent $e_H = \prod_{p \mid |G|} e_{H_p}$ in
$\mathbb{F}G$ (`main.tex`, line 216). -/
theorem cocyclicIdem_eq_prod_primaryPart (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    [∀ p : (Nat.card G).primeFactors, Fintype (primarySubgroup G p.1)]
    (H : Subgroup G) (hH : IsCocyclic H ∨ H = ⊤) (hG : (Nat.card G : F) ≠ 0) :
    cocyclicIdem F G H =
      ∏ p : (Nat.card G).primeFactors,
        MonoidAlgebra.mapDomain (primarySubgroup G p.1).subtype
          (cocyclicIdem F (primarySubgroup G p.1) (primaryPart H p.1)) := by
  classical
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  let Φ : MonoidAlgebra F G →+* MonoidAlgebra K G := MonoidAlgebra.mapRingHom G ι
  have hHp_cc : ∀ p : (Nat.card G).primeFactors,
      IsCocyclic (primaryPart H p.1) ∨ primaryPart H p.1 = ⊤ := fun p ↦ by
    rcases hH with hcc | rfl
    · exact ((isCocyclic_iff_forall_primaryPart H).mp hcc).1 p.1
        (Nat.prime_of_mem_primeFactors p.2)
    · right; ext x; simp
  apply mapRingHom_injective_of_injective ι.injective
  change Φ (cocyclicIdem F G H) = Φ _
  rw [mapRingHom_cocyclicIdem_eq_sum_charIdempotent F G H hH hG, map_prod]
  have hfac : ∀ p : (Nat.card G).primeFactors,
      Φ (MonoidAlgebra.mapDomain (primarySubgroup G p.1).subtype
          (cocyclicIdem F (primarySubgroup G p.1) (primaryPart H p.1))) =
        ∑ χp : primarySubgroup G p.1 →* Kˣ,
          if χp.ker = primaryPart H p.1 then
            MonoidAlgebra.mapDomain (primarySubgroup G p.1).subtype (TauCeti.charIdempotent χp)
          else 0 := fun p ↦ by
    have hcomp := RingHom.congr_fun
      (MonoidAlgebra.mapRingHom_comp_mapDomainRingHom ι (primarySubgroup G p.1).subtype)
      (cocyclicIdem F (primarySubgroup G p.1) (primaryPart H p.1))
    change Φ (MonoidAlgebra.mapDomain (primarySubgroup G p.1).subtype _) =
      MonoidAlgebra.mapDomain (primarySubgroup G p.1).subtype
        (MonoidAlgebra.mapRingHom (primarySubgroup G p.1) ι _) at hcomp
    rw [hcomp, mapRingHom_cocyclicIdem_eq_sum_charIdempotent F (primarySubgroup G p.1)
        (primaryPart H p.1) (hHp_cc p) (natCard_subgroup_ne_zero F _ hG)]
    change MonoidAlgebra.mapDomainRingHom K (primarySubgroup G p.1).subtype _ = _
    rw [map_sum, Finset.sum_filter]; rfl
  rw [Finset.prod_congr rfl fun p _ ↦ hfac p, Fintype.prod_sum]
  have hprod_ite : ∀ χ : (∀ p : (Nat.card G).primeFactors, primarySubgroup G p.1 →* Kˣ),
      (∏ p : (Nat.card G).primeFactors,
        if (χ p).ker = primaryPart H p.1 then
          MonoidAlgebra.mapDomain (primarySubgroup G p.1).subtype (TauCeti.charIdempotent (χ p))
        else 0) =
      if ∀ p : (Nat.card G).primeFactors, (χ p).ker = primaryPart H p.1 then
        TauCeti.charIdempotent ((charEquivPiPrimary G Kˣ).symm χ)
      else 0 := fun χ ↦ by
    by_cases hall : ∀ p : (Nat.card G).primeFactors, (χ p).ker = primaryPart H p.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hall)),
        Finset.prod_congr rfl fun p _ ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hall p))),
        prod_mapDomain_charIdempotent χ]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hall h))]
      push Not at hall; obtain ⟨p₀, hp₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ p₀)
        (ite_eq_right_iff.mpr (fun h ↦ False.elim (hp₀ h)))
  simp_rw [hprod_ite]; rw [Finset.sum_filter]
  refine (Fintype.sum_equiv (charEquivPiPrimary G Kˣ).symm _ _ fun χ ↦ ?_).symm
  exact if_congr (charEquivPiPrimary_ker_eq_iff H χ).symm rfl rfl

end PrimaryIdempotentProduct

/-! ### 2. Lemma `reduction2`: Composite Minimum Weight Formula -/

section CompositeWeightFormula

/-- Coprimality of `Fintype.card F` and `Nat.card G` implies `(Nat.card G : F) ≠ 0`. -/
theorem natCard_ne_zero_of_coprime_card {F G : Type*} [Field F] [Fintype F]
    (hcop : (Fintype.card F).Coprime (Nat.card G)) :
    (Nat.card G : F) ≠ 0 := fun h0 ↦ by
  have hF0 : (Fintype.card F : F) = 0 := by
    rw [← Nat.card_eq_fintype_card, ← nsmul_one, card_nsmul_eq_zero']
  have h1 : ringChar F = 1 := Nat.dvd_one.mp <| hcop.gcd_eq_one ▸ Nat.dvd_gcd
    ((ringChar.spec F (Fintype.card F)).mp hF0) ((ringChar.spec F (Nat.card G)).mp h0)
  exact one_ne_zero <| Nat.cast_one (R := F) ▸ (ringChar.spec F 1).mpr (by rw [h1])

/-- **Lemma `reduction2`** (`main.tex`, lines 439–458): for a cocyclic subgroup $H < G$ of a
finite abelian group $G$ and field $\mathbb{F}$ with $|G| \ne 0$ in $\mathbb{F}$,
$w(I_H) = 2^{k - |S|} |H|$, where $k = |\pi(|G|)|$ and
$S = \{p \in \pi(|G|) \mid H_p = G_p\}$. -/
theorem idealWeight_cocyclicIdeal_eq_pow_sub (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (H : Subgroup G) (hH : IsCocyclic H) (hG : (Nat.card G : F) ≠ 0)
    [DecidablePred (fun p ↦ primaryPart H p = ⊤)] :
    idealWeight (cocyclicIdeal F G H) =
      2 ^ ((Nat.card G).primeFactors.card -
        ((Nat.card G).primeFactors.filter (fun p ↦ primaryPart H p = ⊤)).card) * Nat.card H := by
  rw [idealWeight_cocyclicIdeal F G H (Or.inl hH) hG, card_primeFactors_index_eq_sub H]

/-- Set-difference form of **Lemma `reduction2`**:
$w(I_H) = 2^{|\pi(|G|) \setminus S|} |H|$. -/
theorem idealWeight_cocyclicIdeal_eq_pow_sdiff (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (H : Subgroup G) (hH : IsCocyclic H) (hG : (Nat.card G : F) ≠ 0)
    [DecidablePred (fun p ↦ primaryPart H p = ⊤)] :
    idealWeight (cocyclicIdeal F G H) =
      2 ^ ((Nat.card G).primeFactors \
        (Nat.card G).primeFactors.filter (fun p ↦ primaryPart H p = ⊤)).card * Nat.card H := by
  rw [idealWeight_cocyclicIdeal F G H (Or.inl hH) hG, card_primeFactors_index_eq_sdiff H]

end CompositeWeightFormula

/-! ### 3. Theorem `main2A` and the $C_6$ over $\mathbb{F}_5$ Example -/

section ConditionAComposite

private lemma even_idealWeight_cocyclicIdeal {F G : Type*} [Field F] [CommGroup G] [Fintype G]
    {H : Subgroup G} (hH : IsCocyclic H) (hG : (Nat.card G : F) ≠ 0) :
    Even (idealWeight (cocyclicIdeal F G H)) := by
  have hgt : 1 < H.index := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨(Subgroup.index_pos (H := H)).ne', Subgroup.index_eq_one.not.mpr hH.ne_top⟩
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgt.ne'
  have hpos : 0 < H.index.primeFactors.card :=
    Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hgt.ne_bot⟩⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [idealWeight_cocyclicIdeal F G H (Or.inl hH) hG, hk, pow_succ', mul_assoc]
  exact even_two_mul _

private lemma eq_of_pow_two_mul_eq_of_odd {a b m n : ℕ} (hm : Odd m) (hn : Odd n)
    (heq : 2 ^ a * m = 2 ^ b * n) : m = n :=
  Nat.dvd_antisymm
    ((hm.coprime_two_left.symm.pow_right b).dvd_of_dvd_mul_left ⟨2 ^ a, by linarith⟩)
    ((hn.coprime_two_left.symm.pow_right a).dvd_of_dvd_mul_left ⟨2 ^ b, by linarith⟩)

/-- **Theorem `main2A`** (`main.tex`, lines 461–488): for a finite abelian group $G$ of odd order
and a finite field $\mathbb{F}_q$ with $\gcd(q, |G|) = 1$, Condition A holds for
$\mathcal{I}_{\mathbb{F}_q G}$ if and only if every Sylow $p$-subgroup of $G$ is homocyclic. -/
theorem conditionA_cocyclicIdealSet_iff (F G : Type*) [Field F] [Fintype F]
    [CommGroup G] [Fintype G] (hodd : Odd (Nat.card G))
    (hcop : (Fintype.card F).Coprime (Nat.card G)) :
    ConditionA (cocyclicIdealSet F G) ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.card G → IsHomocyclic (default : Sylow p G) := by
  classical
  have hG : (Nat.card G : F) ≠ 0 := natCard_ne_zero_of_coprime_card hcop
  rw [conditionA_iff]
  constructor
  · intro hA; by_contra hnot; push Not at hnot
    obtain ⟨H, K, hH, hK, hnot_iso, hcard_eq⟩ :=
      exists_not_mulEquiv_cocyclic_of_not_isHomocyclic hnot
    have hidx_eq : H.index = K.index := by
      have h1 := Subgroup.card_mul_index H; have h2 := Subgroup.card_mul_index K
      rw [hcard_eq] at h1; exact Nat.mul_left_cancel Nat.card_pos (h1.trans h2.symm)
    have hwt_eq : idealWeight (cocyclicIdeal F G H) = idealWeight (cocyclicIdeal F G K) := by
      rw [idealWeight_cocyclicIdeal F G H (Or.inl hH) hG,
        idealWeight_cocyclicIdeal F G K (Or.inl hK) hG, hidx_eq, hcard_eq]
    have hequiv := (hA _ ((mem_cocyclicIdealSet_iff F G _).mpr ⟨H, Or.inl hH, rfl⟩) _
      ((mem_cocyclicIdealSet_iff F G _).mpr ⟨K, Or.inl hK, rfl⟩)).mpr hwt_eq
    exact hnot_iso ((isGEquivalent_cocyclicIdeal_iff F G (Or.inl hH) (Or.inl hK) hG).mp
      hequiv).nonempty_mulEquiv
  · intro hhom I₁ hI₁ I₂ hI₂
    rcases (mem_cocyclicIdealSet_iff F G I₁).mp hI₁ with ⟨H, hH, rfl⟩
    rcases (mem_cocyclicIdealSet_iff F G I₂).mp hI₂ with ⟨K, hK, rfl⟩
    refine ⟨fun heq ↦ heq.idealWeight_eq, fun hwt ↦ ?_⟩
    rcases hH with hHcc | rfl <;> rcases hK with hKcc | rfl
    · rw [idealWeight_cocyclicIdeal_eq_pow_sub F G H hHcc hG,
        idealWeight_cocyclicIdeal_eq_pow_sub F G K hKcc hG] at hwt
      have hcard_eq := eq_of_pow_two_mul_eq_of_odd
        (hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card H))
        (hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card K)) hwt
      have hiso := (nonempty_mulEquiv_iff_card_eq_of_isHomocyclic hhom hHcc hKcc).mpr hcard_eq
      exact (isGEquivalent_cocyclicIdeal_iff F G (Or.inl hHcc) (Or.inl hKcc) hG).mpr
        ((isGIsomorphic_iff_nonempty_mulEquiv hHcc hKcc).mpr hiso)
    · exfalso; rw [idealWeight_cocyclicIdeal_top F G hG] at hwt
      exact (Nat.not_even_iff_odd.mpr hodd) (hwt ▸ even_idealWeight_cocyclicIdeal hHcc hG)
    · exfalso; rw [idealWeight_cocyclicIdeal_top F G hG] at hwt
      exact (Nat.not_even_iff_odd.mpr hodd) (hwt.symm ▸ even_idealWeight_cocyclicIdeal hKcc hG)
    · exact IsGEquivalent.refl _

private lemma isHomocyclic_of_isCyclic {C : Type*} [CommGroup C] [Finite C] (hC : IsCyclic C) :
    IsHomocyclic C := by
  let e1 : (Fin 1 → Multiplicative (ZMod (Nat.card C))) ≃* Multiplicative (ZMod (Nat.card C)) :=
    { toFun f := f 0, invFun x _ := x
      left_inv f := funext fun i ↦ by fin_cases i; rfl
      right_inv _ := rfl, map_mul' _ _ := rfl }
  exact (isHomocyclic_iff C).mpr
    ⟨1, Nat.card C, Nat.card_pos, ⟨(zmodCyclicMulEquiv hC).symm.trans e1.symm⟩⟩

/-- **Example** (`main.tex`, lines 493–499): in $\mathbb{F}_5 C_6$, the whole-group ideal
$I_{C_6}$ and the cocyclic ideal $I_{\langle a^2 \rangle}$ both have minimum weight $6$ but are
not $G$-equivalent, so Condition A fails even though every Sylow subgroup of $C_6$ is homocyclic.
-/
theorem example_c6_zmod5 :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let G := Multiplicative (ZMod 6)
    let H₂ : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6))
    (∀ p : ℕ, p.Prime → p ∣ Nat.card G → IsHomocyclic (default : Sylow p G)) ∧
      IsCocyclic H₂ ∧
      idealWeight (cocyclicIdeal (ZMod 5) G ⊤) = 6 ∧
      idealWeight (cocyclicIdeal (ZMod 5) G H₂) = 6 ∧
      ¬ IsGEquivalent (cocyclicIdeal (ZMod 5) G ⊤) (cocyclicIdeal (ZMod 5) G H₂) ∧
      ¬ ConditionA (cocyclicIdealSet (ZMod 5) G) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let G := Multiplicative (ZMod 6)
  let H₂ : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6))
  have hcardG : Nat.card G = 6 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hG_ne : (Nat.card G : ZMod 5) ≠ 0 := by rw [hcardG]; decide
  have hcardH₂ : Nat.card H₂ = 3 := by
    rw [Nat.card_zpowers, show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) from rfl,
      orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe 2 (by decide)]
    decide
  have hH₂_ne_top : H₂ ≠ ⊤ := fun htop ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
      (htop ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod 6)))
    have h0 : ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
        ((Multiplicative.ofAdd (2 : ZMod 6) ^ k).toAdd) = 0 := by
      rw [toAdd_zpow, toAdd_ofAdd, map_zsmul,
        show ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) 2 = 0 by decide, zsmul_zero]
    rw [hk, toAdd_ofAdd] at h0
    exact (by decide : ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) 1 ≠ 0) h0
  have hH₂_cc : IsCocyclic H₂ := isCocyclic_iff_of_comm.mpr
    ⟨hH₂_ne_top, isCyclic_of_surjective (QuotientGroup.mk' H₂) (QuotientGroup.mk'_surjective H₂)⟩
  have hwt1 : idealWeight (cocyclicIdeal (ZMod 5) G ⊤) = 6 := by
    rw [idealWeight_cocyclicIdeal_top (ZMod 5) G hG_ne, hcardG]
  have hwt2 : idealWeight (cocyclicIdeal (ZMod 5) G H₂) = 6 := by
    have hidx : H₂.index = 2 := by
      have hmul := Subgroup.card_mul_index H₂; rw [hcardG, hcardH₂] at hmul; omega
    rw [idealWeight_cocyclicIdeal (ZMod 5) G H₂ (Or.inl hH₂_cc) hG_ne, hidx, hcardH₂,
      Nat.prime_two.primeFactors, Finset.card_singleton, pow_one]
  have hnot_eq : ¬ IsGEquivalent (cocyclicIdeal (ZMod 5) G ⊤) (cocyclicIdeal (ZMod 5) G H₂) := by
    intro heq
    have hc := ((isGEquivalent_cocyclicIdeal_iff (ZMod 5) G (Or.inr rfl) (Or.inl hH₂_cc)
      hG_ne).mp heq).card_eq
    rw [Subgroup.card_top, hcardG, hcardH₂] at hc; omega
  refine ⟨fun p _ _ ↦ isHomocyclic_of_isCyclic inferInstance, hH₂_cc, hwt1, hwt2, hnot_eq, ?_⟩
  intro hA; rw [conditionA_iff] at hA
  exact hnot_eq ((hA _ ((mem_cocyclicIdealSet_iff (ZMod 5) G _).mpr ⟨⊤, Or.inr rfl, rfl⟩) _
    ((mem_cocyclicIdealSet_iff (ZMod 5) G _).mpr ⟨H₂, Or.inl hH₂_cc, rfl⟩)).mpr
      (hwt1.trans hwt2.symm))

end ConditionAComposite

/-! ### 4. Equal Weight Distributions and Theorem `main2B` -/

section ConditionBComposite

private lemma mapDomain_mulEquiv_subgroupIdem (F : Type*) {G₁ G₂ : Type*} [Field F]
    [Group G₁] [Group G₂] [Finite G₁] [Finite G₂] (e : G₁ ≃* G₂) (L : Subgroup G₁) :
    MonoidAlgebra.mapDomain e (subgroupIdem F L) = subgroupIdem F (L.map e.toMonoidHom) := by
  let _ := Fintype.ofFinite L; let _ := Fintype.ofFinite (L.map e.toMonoidHom)
  rw [subgroupIdem_eq_smul_sum, subgroupIdem_eq_smul_sum, MonoidAlgebra.mapDomain_smul]
  let φ : L ≃ L.map e.toMonoidHom :=
    ⟨fun l ↦ ⟨e l.1, Subgroup.mem_map_of_mem _ l.2⟩,
     fun l ↦ ⟨e.symm l.1, by rcases l.2 with ⟨x, hx, h⟩; simpa [← h] using hx⟩,
     fun l ↦ Subtype.ext (e.symm_apply_apply l.1),
     fun l ↦ Subtype.ext (e.apply_symm_apply l.1)⟩
  rw [Nat.card_congr φ]; congr 1
  change MonoidAlgebra.mapDomainRingHom F e.toMonoidHom
      (∑ t : L, MonoidAlgebra.single (t : G₁) 1) = _
  rw [map_sum]; exact Fintype.sum_equiv φ _ _ fun l ↦ by
    change MonoidAlgebra.mapDomain e.toMonoidHom (MonoidAlgebra.single (l : G₁) (1 : F)) = _
    rw [MonoidAlgebra.mapDomain_single]; rfl

private lemma mapDomain_mulEquiv_cocyclicIdem (F : Type*) {G₁ G₂ : Type*} [Field F]
    [CommGroup G₁] [CommGroup G₂] [Fintype G₁] [Fintype G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₁) :
    MonoidAlgebra.mapDomain e (cocyclicIdem F G₁ H) =
      cocyclicIdem F G₂ (H.map e.toMonoidHom) := by
  rw [cocyclicIdem_def, cocyclicIdem_def]
  have hidx : (H.map e.toMonoidHom).index = H.index := by
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.congr H (H.map e.toMonoidHom) e rfl).toEquiv.symm
  have hmap_lift (S : Finset ℕ) : (cocyclicPrimeLift G₁ H S).map e.toMonoidHom =
      cocyclicPrimeLift G₂ (H.map e.toMonoidHom) S := by
    ext y; obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_cocyclicPrimeLift_iff,
      e.apply_eq_iff_eq]
    exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z ^ (∏ p ∈ S, p), hz, by rw [← h, ← map_pow]⟩,
      fun ⟨z, hz, h⟩ ↦ ⟨x, by rw [← map_pow, e.apply_eq_iff_eq] at h; exact h ▸ hz, rfl⟩⟩
  rw [hidx]; change MonoidAlgebra.mapDomainRingHom F e.toMonoidHom _ = _; rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  change MonoidAlgebra.mapDomain e
      ((-1 : F) ^ S.card • subgroupIdem F (cocyclicPrimeLift G₁ H S)) = _
  rw [MonoidAlgebra.mapDomain_smul, mapDomain_mulEquiv_subgroupIdem, hmap_lift S]

/-- Equal-cardinality cocyclic (or whole-group) subgroups $H, K \le G$ in a semisimple finite
abelian group algebra have identical weight distributions. -/
theorem idealWeightDist_cocyclicIdeal_eq_of_card_eq (F G : Type*) [Field F]
    [CommGroup G] [Fintype G] {H K : Subgroup G}
    (hH : IsCocyclic H ∨ H = ⊤) (hK : IsCocyclic K ∨ K = ⊤)
    (hcard : Nat.card H = Nat.card K) (hG : (Nat.card G : F) ≠ 0) :
    idealWeightDist (cocyclicIdeal F G H) = idealWeightDist (cocyclicIdeal F G K) := by
  classical
  have := Fintype.ofFinite (G ⧸ H); have := Fintype.ofFinite (G ⧸ K)
  have hH_ne : (Nat.card H : F) ≠ 0 := natCard_subgroup_ne_zero F H hG
  have hK_ne : (Nat.card K : F) ≠ 0 := natCard_subgroup_ne_zero F K hG
  have hcardQ : Nat.card (G ⧸ H) = Nat.card (G ⧸ K) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    rw [hcard] at h1; exact Nat.mul_right_cancel Nat.card_pos (h1.symm.trans h2)
  have hcyc (L : Subgroup G) (hL : IsCocyclic L ∨ L = ⊤) : IsCyclic (G ⧸ L) := by
    rcases hL with hcc | rfl
    · exact hcc.isCyclic_quotient
    · have := QuotientGroup.subsingleton_quotient_top (G := G); exact isCyclic_of_subsingleton
  have hcycH := hcyc H hH; have hcycK := hcyc K hK
  let eQ : (G ⧸ H) ≃* (G ⧸ K) := mulEquivOfCyclicCardEq hcardQ
  let eAlg := MonoidAlgebra.mapDomainRingEquiv F eQ
  have heAlg_idem : eAlg (cocyclicIdem F (G ⧸ H) ⊥) = cocyclicIdem F (G ⧸ K) ⊥ := by
    rw [MonoidAlgebra.mapDomainRingEquiv_eq_mapDomain, mapDomain_mulEquiv_cocyclicIdem,
      Subgroup.map_bot]
  have heAlg_mem (x : MonoidAlgebra F (G ⧸ H)) :
      eAlg x ∈ cocyclicIdeal F (G ⧸ K) ⊥ ↔ x ∈ cocyclicIdeal F (G ⧸ H) ⊥ := by
    rw [cocyclicIdeal_def, cocyclicIdeal_def, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨eAlg.symm s, by
        apply eAlg.injective; rw [map_mul, eAlg.apply_symm_apply, heAlg_idem, hs]⟩,
      fun ⟨r, hr⟩ ↦ ⟨eAlg r, by rw [hr, map_mul, heAlg_idem]⟩⟩
  have heAlg_wt (x : MonoidAlgebra F (G ⧸ H)) : wordWeight (eAlg x) = wordWeight x := by
    rw [wordWeight_eq_card_support, wordWeight_eq_card_support]
    have hsupp : (eAlg x).coeff.support = x.coeff.support.image eQ := by
      ext q'; rw [Finset.mem_image, Finsupp.mem_support_iff]
      simp only [eAlg, MonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
      exact ⟨fun hne ↦ ⟨eQ.symm q', Finsupp.mem_support_iff.mpr hne, eQ.apply_symm_apply q'⟩,
        fun ⟨q, hq, hqq⟩ ↦ hqq ▸ by simpa using Finsupp.mem_support_iff.mp hq⟩
    rw [hsupp, Finset.card_image_of_injective _ eQ.injective]
  have hdistQ (w : ℕ) : idealWeightDist (cocyclicIdeal F (G ⧸ H) ⊥) w =
      idealWeightDist (cocyclicIdeal F (G ⧸ K) ⊥) w := by
    rw [idealWeightDist_eq_card, idealWeightDist_eq_card]
    refine Nat.card_congr
      ⟨fun x ↦ ⟨eAlg x.1, (heAlg_mem x.1).mpr x.2.1, (heAlg_wt x.1).trans x.2.2⟩,
       fun y ↦ ⟨eAlg.symm y.1, (heAlg_mem _).mp (by rw [eAlg.apply_symm_apply]; exact y.2.1),
         (heAlg_wt _).symm.trans (by rw [eAlg.apply_symm_apply]; exact y.2.2)⟩,
       fun x ↦ Subtype.ext (eAlg.symm_apply_apply x.1),
       fun y ↦ Subtype.ext (eAlg.apply_symm_apply y.1)⟩
  have hcH := cocyclicIdeal_mul_subgroupIdem_of_le (F := F) (G := G) (H := H) le_rfl hH_ne
  have hcK := cocyclicIdeal_mul_subgroupIdem_of_le (F := F) (G := G) (H := K) le_rfl hK_ne
  ext m; by_cases hm : Nat.card H ∣ m
  · obtain ⟨w, rfl⟩ := hm
    have hwH := idealWeightDist_quotientIdealOfCornerIdeal_mul F G H hH_ne _ hcH w
    have hwK := idealWeightDist_quotientIdealOfCornerIdeal_mul F G K hK_ne _ hcK w
    rw [quotientIdealOfCornerIdeal_cocyclicIdeal_self] at hwH hwK
    rw [hwH, hdistQ w, ← hwK, hcard]
  · rw [idealWeightDist_quotientIdealOfCornerIdeal_of_not_dvd F G H hH_ne _ hcH hm,
      idealWeightDist_quotientIdealOfCornerIdeal_of_not_dvd F G K hK_ne _ hcK (hcard ▸ hm)]

/-- **Theorem `main2B`** (`main.tex`, lines 501–529): for a finite abelian group $G$ of odd order
and a finite field $\mathbb{F}_q$ with $\gcd(q, |G|) = 1$, Condition B holds for
$\mathcal{I}_{\mathbb{F}_q G}$ if and only if every Sylow $p$-subgroup of $G$ is homocyclic. -/
theorem conditionB_cocyclicIdealSet_iff (F G : Type*) [Field F] [Fintype F]
    [CommGroup G] [Fintype G] (hodd : Odd (Nat.card G))
    (hcop : (Fintype.card F).Coprime (Nat.card G)) :
    ConditionB (cocyclicIdealSet F G) ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.card G → IsHomocyclic (default : Sylow p G) := by
  have hG : (Nat.card G : F) ≠ 0 := natCard_ne_zero_of_coprime_card hcop
  refine ⟨fun hB ↦ ?_, fun hhom ↦ conditionB_of_conditionA
    ((conditionA_cocyclicIdealSet_iff F G hodd hcop).mpr hhom)⟩
  rw [conditionB_iff] at hB
  by_contra hnot; push Not at hnot
  obtain ⟨H, K, hH, hK, hnot_iso, hcard_eq⟩ :=
    exists_not_mulEquiv_cocyclic_of_not_isHomocyclic hnot
  have hdist :=
    idealWeightDist_cocyclicIdeal_eq_of_card_eq F G (Or.inl hH) (Or.inl hK) hcard_eq hG
  have hequiv := (hB _ ((mem_cocyclicIdealSet_iff F G _).mpr ⟨H, Or.inl hH, rfl⟩) _
    ((mem_cocyclicIdealSet_iff F G _).mpr ⟨K, Or.inl hK, rfl⟩)).mpr hdist
  exact hnot_iso ((isGEquivalent_cocyclicIdeal_iff F G (Or.inl hH) (Or.inl hK) hG).mp
    hequiv).nonempty_mulEquiv

end ConditionBComposite

end Papers.arxiv_2201_06366
