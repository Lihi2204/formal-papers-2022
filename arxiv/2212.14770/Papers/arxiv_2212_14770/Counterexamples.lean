module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bijan Davvaz, Amartya Goswami, and
Karin-Therese Howell, "Primitive Hyperideals and Hyperstructure spaces of hyperrings",
arXiv:2212.14770 (v1), https://arxiv.org/abs/2212.14770. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Papers.arxiv_2212_14770.Functoriality

import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Counterexamples and Multivalued Realizations for Hyperstructure Spaces

This module complements `Papers.arxiv_2212_14770.HyperstructureSpace` and
`Papers.arxiv_2212_14770.Functoriality` strictly inside `namespace Papers.arxiv_2212_14770` by
constructing concrete counterexamples for the four statement discrepancies in Section 4
(*Hyperstructure spaces*) of Bijan Davvaz, Amartya Goswami, and Karin-Therese Howell, *Primitive
Hyperideals and Hyperstructure spaces of hyperrings* (`arXiv:2212.14770v1`), and establishing
joint realizations of all topological properties on genuinely multivalued Krasner quotient
hyperrings under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Discrete ring transfer bridges**: `discreteHyper_isNoetherian_of_isNoetherianRing`,
   `discreteHyper_isPrime_bot_of_isDomain`, `discreteHyper_primeRadical_eq_bot_of_isDomain`,
   `discreteHyper_jacobsonRadical_eq_maximalIdeal`.
2. **Non-sobriety of $\mathrm{Prim}(\mathbb{Z})$ (`DiscreteHyper ℤ`)**: `intPrimePrimSpectrum`,
   `intPrimePrimSpectrum_injective`, `jacobsonRadical_discreteHyper_int`,
   `isClosed_and_isIrreducible_univ_discreteHyper_int`,
   `not_exists_closure_singleton_eq_univ_discreteHyper_int`,
   `exists_isClosed_isIrreducible_not_closure_singleton`,
   `not_exists_isGenericPoint_univ_discreteHyper_int`,
   `not_quasiSober_primSpectrum_discreteHyper_int`,
   `univ_mem_irreducibleComponents_discreteHyper_int`, `isMinimal_intPrimePrimSpectrum`,
   `closure_intPrimePrimSpectrum_notMem_irreducibleComponents`,
   `isNoetherian_discreteHyper_int`, `infinite_minimal_primSpectrum_discreteHyper_int`,
   `not_finite_minimal_primSpectrum_discreteHyper_int`.
3. **Non-unital $T_1$ separation vs. maximality on $2\mathbb{Z}$ (`DiscreteHyper
   evenIntSubring`)**: `multFourHyperideal`, `isMaximal_multFourHyperideal`,
   `not_isPrimitive_multFourHyperideal`, `t1Space_primSpectrum_evenInt`,
   `t1Space_and_isPrimitive_ne_isMaximal_evenInt`.
4. **Non-primitive preimage along `DiscreteHyper ℤ → DiscreteHyper ℚ`**: `intToRatKrasnerHom`,
   `not_isPrimitive_comap_intToRat`, `exists_krasnerHom_isPrimitive_not_comap`.
5. **Jacobson radical vs. prime radical in density criteria on $\mathbb{Z}_{(2)}$ (`IntLocTwo`)**:
   `isPrime_span_two_int`, `IntLocTwo`, `locTwoMaxHyperideal`,
   `dense_range_surjective_not_ker_le_primeRadical`, `intToLocTwoKrasnerHom`,
   `isPrimitive_comap_intToLocTwoKrasnerHom`, `ker_le_primeRadical_and_not_dense_intToLocTwo`.
6. **Joint multivalued realizations**: `isNoetherian_krasnerQuotientRatTop`,
   `joint_hyperstructureSpace_krasnerQuotientRatTop`,
   `nontrivial_krasnerQuotientZModEightTop_hadd_one_one`,
   `primeRadical_ne_bot_krasnerQuotientZModEightTop`,
   `isNoetherian_krasnerQuotientZModEightTop`,
   `joint_hyperstructureSpace_krasnerQuotientZModEightTop`,
   `exists_multivalued_sober_noetherian_nontrivial_primeRadical`.

## Source correspondence and errata (`main.tex`, lines 299–452)
- **Lemma 4.4, Prop. 4.5, Prop. 4.6, Cor. 4.8
  (`lines 351–400`)**: Over `DiscreteHyper ℤ`, $\mathcal{J}(\mathbb{Z}) = \bigcap_p p\mathbb{Z} =
  (0)$ is prime (`discreteHyper_isPrime_bot_of_isDomain`) but not primitive;
  $\mathrm{Prim}(\mathbb{Z})$ is closed, irreducible, and an irreducible component with no generic
  point, so `PrimSpectrum (DiscreteHyper ℤ)` is not quasi-sober
  (`not_quasiSober_primSpectrum_discreteHyper_int`) and has infinitely many minimal primitive
  hyperideals despite `DiscreteHyper ℤ` being Noetherian.
- **Theorem 4.9 (`lines 404–411`)**: Over non-unital $2\mathbb{Z}$ (`DiscreteHyper evenIntSubring`),
  `PrimSpectrum` is $T_1$ (`t1Space_primSpectrum_evenInt`) while $4\mathbb{Z}$
  (`multFourHyperideal`) is maximal but not primitive
  (`t1Space_and_isPrimitive_ne_isMaximal_evenInt`).
- **Proposition 4.10 (, `lines 415–425`)**: Along $\mathbb{Z} \hookrightarrow
  \mathbb{Q}$ (`intToRatKrasnerHom`), $(0) \subseteq \mathbb{Q}$ is primitive while its preimage
  $(0) \subseteq \mathbb{Z}$ is not (`not_isPrimitive_comap_intToRat`).
- **Corollary 4.12 & Proposition 4.13 (`lines 441–451`)**: Over $\mathbb{Z}_{(2)}$ (`IntLocTwo`),
  quotienting by $2\mathbb{Z}_{(2)}$ gives a surjective spectral dense map whose kernel contains the
  non-nilpotent element $2$ (`dense_range_surjective_not_ker_le_primeRadical`), whereas
  $\mathbb{Z} \to \mathbb{Z}_{(2)}$ has trivial kernel yet non-dense spectral image `{2ℤ}`
  (`ker_le_primeRadical_and_not_dense_intToLocTwo`).
-/

public section

namespace Papers.arxiv_2212_14770

/-! ### Section 1: Discrete Commutative Ring Transfer Helpers -/

section DiscreteHyperTransfer

/-- If `A` is a commutative Noetherian ring, then `DiscreteHyper A` is a Noetherian Krasner
hyperring, transferred across `DiscreteHyper.hyperidealOrderIso`. -/
theorem discreteHyper_isNoetherian_of_isNoetherianRing {A : Type*} [CommRing A]
    [IsNoetherianRing A] :
    Hyperideal.IsNoetherian (DiscreteHyper A) :=
  (Hyperideal.isNoetherian_iff (DiscreteHyper A)).mpr
    ((DiscreteHyper.hyperidealOrderIso (R := A)).symm.toOrderEmbedding.wellFoundedGT)

/-- Over an integral domain `A`, the zero two-sided hyperideal `⊥` of `DiscreteHyper A` is prime. -/
theorem discreteHyper_isPrime_bot_of_isDomain {A : Type*} [CommRing A] [IsDomain A] :
    (⊥ : Hyperideal (DiscreteHyper A)).IsPrime := by
  rw [← (DiscreteHyper.hyperidealOrderIso (R := A)).map_bot,
    discreteHyper_isPrime_hyperidealOrderIso_iff]
  exact Ideal.isPrime_bot

/-- Over an integral domain `A`, the prime radical of `DiscreteHyper A` vanishes. -/
theorem discreteHyper_primeRadical_eq_bot_of_isDomain {A : Type*} [CommRing A] [IsDomain A] :
    primeRadical (DiscreteHyper A) = ⊥ :=
  le_bot_iff.mp fun _ hx ↦ mem_primeRadical.mp hx ⊥ discreteHyper_isPrime_bot_of_isDomain

/-- Over a commutative local ring `A`, `jacobsonRadical (DiscreteHyper A)` coincides with the
image of `IsLocalRing.maximalIdeal A` under `DiscreteHyper.hyperidealOrderIso`. -/
theorem discreteHyper_jacobsonRadical_eq_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A] :
    jacobsonRadical (DiscreteHyper A) =
      DiscreteHyper.hyperidealOrderIso (IsLocalRing.maximalIdeal A) := by
  let q₀ : PrimSpectrum (DiscreteHyper A) :=
    ⟨DiscreteHyper.hyperidealOrderIso (IsLocalRing.maximalIdeal A),
      discreteHyper_isPrimitive_hyperidealOrderIso_iff.mpr (IsLocalRing.maximalIdeal.isMaximal A)⟩
  refine SetLike.ext fun x ↦ ?_
  rw [mem_jacobsonRadical]
  refine ⟨fun h ↦ h q₀, fun hx q ↦ ?_⟩
  have hmax : (DiscreteHyper.hyperidealOrderIso.symm q.asHyperideal).IsMaximal := by
    rw [← discreteHyper_isPrimitive_hyperidealOrderIso_iff,
      DiscreteHyper.hyperidealOrderIso.apply_symm_apply]
    exact q.isPrimitive
  have hq : q.asHyperideal = DiscreteHyper.hyperidealOrderIso (IsLocalRing.maximalIdeal A) := by
    rw [← DiscreteHyper.hyperidealOrderIso.apply_symm_apply q.asHyperideal,
      IsLocalRing.eq_maximalIdeal hmax]
  exact hq ▸ hx

end DiscreteHyperTransfer

/-! ### Section 2: Non-Sobriety Counterexamples on `DiscreteHyper ℤ` -/

section DiscreteIntCounterexamples

/-- For every natural prime `p`, the principal ideal `pℤ` defines a primitive two-sided hyperideal
of `DiscreteHyper ℤ`. -/
theorem isPrimitive_span_prime_int (p : ℕ) (hp : Nat.Prime p) :
    IsPrimitive (DiscreteHyper.hyperidealOrderIso (Ideal.span {(p : ℤ)})) :=
  discreteHyper_isPrimitive_hyperidealOrderIso_iff.mpr
    (PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible)

/-- Bundled point of `PrimSpectrum (DiscreteHyper ℤ)` corresponding to the maximal ideal `pℤ`
generated by a natural prime `p`. -/
def intPrimePrimSpectrum (p : ℕ) (hp : Nat.Prime p) : PrimSpectrum (DiscreteHyper ℤ) where
  asHyperideal := DiscreteHyper.hyperidealOrderIso (Ideal.span {(p : ℤ)})
  isPrimitive := isPrimitive_span_prime_int p hp

@[simp] theorem intPrimePrimSpectrum_asHyperideal (p : ℕ) (hp : Nat.Prime p) :
    (intPrimePrimSpectrum p hp).asHyperideal =
      DiscreteHyper.hyperidealOrderIso (Ideal.span {(p : ℤ)}) := by
  rfl

@[simp, grind =] theorem mem_intPrimePrimSpectrum_iff {p : ℕ} {hp : Nat.Prime p}
    {x : DiscreteHyper ℤ} :
    x ∈ intPrimePrimSpectrum p hp ↔ (p : ℤ) ∣ x.val := by
  change x ∈ (intPrimePrimSpectrum p hp).asHyperideal ↔ (p : ℤ) ∣ x.val
  rw [intPrimePrimSpectrum_asHyperideal, DiscreteHyper.mem_hyperidealOrderIso,
    Ideal.mem_span_singleton]

/-- Distinct natural primes define distinct primitive hyperideals in `PrimSpectrum (DiscreteHyper
ℤ)`. -/
theorem intPrimePrimSpectrum_injective {p q : ℕ} {hp : Nat.Prime p} {hq : Nat.Prime q}
    (h : intPrimePrimSpectrum p hp = intPrimePrimSpectrum q hq) : p = q := by
  have hdvd {a b : ℕ} {ha : Nat.Prime a} {hb : Nat.Prime b}
      (hab : intPrimePrimSpectrum a ha = intPrimePrimSpectrum b hb) : b ∣ a := by
    have hmem : (⟨(a : ℤ)⟩ : DiscreteHyper ℤ) ∈ intPrimePrimSpectrum a ha :=
      mem_intPrimePrimSpectrum_iff.mpr (dvd_refl _)
    rw [hab, mem_intPrimePrimSpectrum_iff] at hmem
    exact Int.ofNat_dvd.mp hmem
  exact Nat.dvd_antisymm (hdvd h.symm) (hdvd h)

/-- The Jacobson radical of `DiscreteHyper ℤ` vanishes (`⋂_p pℤ = {0}`). -/
theorem jacobsonRadical_discreteHyper_int : jacobsonRadical (DiscreteHyper ℤ) = ⊥ := by
  refine le_bot_iff.mp fun ⟨z⟩ hz ↦ ?_
  rw [Hyperideal.mem_bot]
  by_contra hne
  have hz0 : z ≠ 0 := fun h0 ↦ hne (DiscreteHyper.ext h0)
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (z.natAbs + 1)
  have hdvd : (p : ℤ) ∣ z := mem_intPrimePrimSpectrum_iff.mp
    (mem_jacobsonRadical.mp hz (intPrimePrimSpectrum p hp))
  have hle : p ≤ z.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hz0))
    (Int.ofNat_dvd_left.mp hdvd)
  omega

/-- In `PrimSpectrum (DiscreteHyper ℤ)`, the entire space `Set.univ` is both closed and
irreducible. -/
theorem isClosed_and_isIrreducible_univ_discreteHyper_int :
    IsClosed (Set.univ : Set (PrimSpectrum (DiscreteHyper ℤ))) ∧
      IsIrreducible (Set.univ : Set (PrimSpectrum (DiscreteHyper ℤ))) := by
  refine ⟨isClosed_univ, ⟨⟨intPrimePrimSpectrum 2 Nat.prime_two, trivial⟩, ?_⟩⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro C₁ C₂ hC₁ hC₂ huniv
  obtain ⟨I, rfl⟩ := PrimSpectrum.isClosed_iff_exists_hull.mp hC₁
  obtain ⟨J, rfl⟩ := PrimSpectrum.isClosed_iff_exists_hull.mp hC₂
  rw [← PrimSpectrum.hull_mul, Set.univ_subset_iff, PrimSpectrum.hull_eq_univ_iff,
    jacobsonRadical_discreteHyper_int] at huniv
  rcases discreteHyper_isPrime_bot_of_isDomain.or_of_mul_le huniv with hI | hJ
  · left; rw [le_bot_iff.mp hI, PrimSpectrum.hull_bot]
  · right; rw [le_bot_iff.mp hJ, PrimSpectrum.hull_bot]

/-- In `PrimSpectrum (DiscreteHyper ℤ)`, the irreducible closed set `Set.univ` does not equal
`closure {q}` for any point `q : PrimSpectrum (DiscreteHyper ℤ)`. -/
theorem not_exists_closure_singleton_eq_univ_discreteHyper_int :
    ¬ ∃ q : PrimSpectrum (DiscreteHyper ℤ),
      (Set.univ : Set (PrimSpectrum (DiscreteHyper ℤ))) =
        closure ({q} : Set (PrimSpectrum (DiscreteHyper ℤ))) := by
  rintro ⟨q, hq⟩
  rw [isClosed_singleton.closure_eq] at hq
  have h2 : intPrimePrimSpectrum 2 Nat.prime_two = q := Set.mem_singleton_iff.mp (hq ▸ trivial)
  have h3 : intPrimePrimSpectrum 3 Nat.prime_three = q := Set.mem_singleton_iff.mp (hq ▸ trivial)
  exact absurd (intPrimePrimSpectrum_injective (h2.trans h3.symm)) (by decide)

/-- Existence of a commutative unital Krasner hyperring `R` and an irreducible closed subset `C` of
`PrimSpectrum R` that is not of the form `closure {q}` for any `q : PrimSpectrum R`. -/
theorem exists_isClosed_isIrreducible_not_closure_singleton :
    ∃ (R : Type) (_ : CommKrasnerHyperring R) (C : Set (PrimSpectrum R)),
      IsClosed C ∧ IsIrreducible C ∧
        ¬ ∃ q : PrimSpectrum R, C = closure ({q} : Set (PrimSpectrum R)) :=
  ⟨DiscreteHyper ℤ, inferInstance, Set.univ,
    isClosed_and_isIrreducible_univ_discreteHyper_int.1,
    isClosed_and_isIrreducible_univ_discreteHyper_int.2,
    not_exists_closure_singleton_eq_univ_discreteHyper_int⟩

/-- The irreducible closed subset `Set.univ` of `PrimSpectrum (DiscreteHyper ℤ)` possesses no
generic point. -/
theorem not_exists_isGenericPoint_univ_discreteHyper_int :
    ¬ ∃ q : PrimSpectrum (DiscreteHyper ℤ),
      IsGenericPoint q (Set.univ : Set (PrimSpectrum (DiscreteHyper ℤ))) := fun ⟨q, hq⟩ ↦
  not_exists_closure_singleton_eq_univ_discreteHyper_int ⟨q, hq.def.symm⟩

/-- `PrimSpectrum (DiscreteHyper ℤ)` is not quasi-sober, showing that sobriety of
`PrimSpectrum R` is not automatic over commutative Noetherian Krasner hyperrings. -/
theorem not_quasiSober_primSpectrum_discreteHyper_int :
    ¬ QuasiSober (PrimSpectrum (DiscreteHyper ℤ)) := fun hsob ↦
  not_exists_isGenericPoint_univ_discreteHyper_int
    (@QuasiSober.sober _ _ hsob Set.univ
      isClosed_and_isIrreducible_univ_discreteHyper_int.2
      isClosed_and_isIrreducible_univ_discreteHyper_int.1)

/-- `Set.univ` is an irreducible component of `PrimSpectrum (DiscreteHyper ℤ)` (and hence an
irreducible component need not be `closure {q}` for any minimal primitive hyperideal `q`). -/
theorem univ_mem_irreducibleComponents_discreteHyper_int :
    (Set.univ : Set (PrimSpectrum (DiscreteHyper ℤ))) ∈
      irreducibleComponents (PrimSpectrum (DiscreteHyper ℤ)) :=
  ⟨isClosed_and_isIrreducible_univ_discreteHyper_int.2, fun _ _ _ ↦ Set.subset_univ _⟩

/-- Every prime-generated point `intPrimePrimSpectrum p hp` is minimal in `PrimSpectrum
(DiscreteHyper ℤ)`. -/
theorem isMinimal_intPrimePrimSpectrum (p : ℕ) (hp : Nat.Prime p) :
    (intPrimePrimSpectrum p hp).IsMinimal :=
  PrimSpectrum.isMinimal_iff.mpr fun q hqp ↦
    PrimSpectrum.t1Space_iff_forall_le_eq.mp inferInstance q _ hqp

/-- For every natural prime `p`, `intPrimePrimSpectrum p hp` is a minimal primitive hyperideal of
`DiscreteHyper ℤ` whose closure `closure {intPrimePrimSpectrum p hp}` is not an irreducible
component of `PrimSpectrum (DiscreteHyper ℤ)`. -/
theorem closure_intPrimePrimSpectrum_notMem_irreducibleComponents (p : ℕ) (hp : Nat.Prime p) :
    closure ({intPrimePrimSpectrum p hp} : Set (PrimSpectrum (DiscreteHyper ℤ))) ∉
      irreducibleComponents (PrimSpectrum (DiscreteHyper ℤ)) := fun hmem ↦
  not_exists_closure_singleton_eq_univ_discreteHyper_int
    ⟨intPrimePrimSpectrum p hp, Set.Subset.antisymm
      (hmem.2 isClosed_and_isIrreducible_univ_discreteHyper_int.2 (Set.subset_univ _))
      (Set.subset_univ _)⟩

/-- `DiscreteHyper ℤ` is a Noetherian Krasner hyperring. -/
theorem isNoetherian_discreteHyper_int : Hyperideal.IsNoetherian (DiscreteHyper ℤ) :=
  discreteHyper_isNoetherian_of_isNoetherianRing

/-- Despite `DiscreteHyper ℤ` being Noetherian, its set of minimal primitive hyperideals is
infinite. -/
theorem infinite_minimal_primSpectrum_discreteHyper_int :
    {q : PrimSpectrum (DiscreteHyper ℤ) | q.IsMinimal}.Infinite := by
  let f : {p : ℕ // Nat.Prime p} → PrimSpectrum (DiscreteHyper ℤ) :=
    fun p ↦ intPrimePrimSpectrum p.1 p.2
  have hinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (intPrimePrimSpectrum_injective h)
  have hinf : Infinite {p : ℕ // Nat.Prime p} :=
    Set.infinite_coe_iff.mpr Nat.infinite_setOfPred_prime
  exact ((Set.infinite_range_iff hinj).mpr hinf).mono
    (by rintro _ ⟨p, rfl⟩; exact isMinimal_intPrimePrimSpectrum p.1 p.2)

/-- The set of minimal primitive hyperideals of the Noetherian hyperring `DiscreteHyper ℤ` is not
finite. -/
theorem not_finite_minimal_primSpectrum_discreteHyper_int :
    ¬ {q : PrimSpectrum (DiscreteHyper ℤ) | q.IsMinimal}.Finite :=
  infinite_minimal_primSpectrum_discreteHyper_int.not_finite

end DiscreteIntCounterexamples

/-! ### Section 3: Non-Unital $T_1$ Separation Counterexample on `DiscreteHyper evenIntSubring` -/

section NonUnitalT1Counterexample

/-- Two-sided hyperideal `4ℤ = {x ∈ 2ℤ | 4 ∣ x}` inside the commutative non-unital Krasner
hyperring `DiscreteHyper evenIntSubring` (`2ℤ`). -/
def multFourHyperideal : Hyperideal (DiscreteHyper evenIntSubring) where
  carrier := {x : DiscreteHyper evenIntSubring | 4 ∣ (x.val : ℤ)}
  zero_mem' := dvd_zero 4
  hadd_subset' {a b} (ha : 4 ∣ (a.val : ℤ)) (hb : 4 ∣ (b.val : ℤ)) z hz := by
    rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff, DiscreteHyper.mk.injEq] at hz
    change 4 ∣ (z.val : ℤ)
    rw [congrArg Subtype.val hz]
    exact dvd_add ha hb
  neg_mem' ha := dvd_neg.mpr ha
  mul_left_mem' r _ ha := dvd_mul_of_dvd_right ha (r.val : ℤ)
  mul_right_mem' r ha := dvd_mul_of_dvd_left ha (r.val : ℤ)

@[simp, grind =] theorem mem_multFourHyperideal_iff {x : DiscreteHyper evenIntSubring} :
    x ∈ multFourHyperideal ↔ 4 ∣ (x.val : ℤ) := by
  rfl

@[simp] theorem toRightHyperideal_multFourHyperideal :
    multFourHyperideal.toRightHyperideal = multFourRightHyperideal :=
  SetLike.ext fun _ ↦ mem_multFourHyperideal_iff.trans mem_multFourRightHyperideal_iff.symm

/-- `multFourHyperideal` (`4ℤ`) is a maximal two-sided hyperideal of `DiscreteHyper evenIntSubring`
(`2ℤ`). -/
theorem isMaximal_multFourHyperideal : multFourHyperideal.IsMaximal := by
  rw [Hyperideal.isMaximal_iff]
  have hmax := RightHyperideal.isMaximal_iff.mp isMaximal_multFourRightHyperideal
  refine ⟨fun htop ↦ hmax.1 ?_, fun J hJ ↦ ?_⟩
  · rw [← toRightHyperideal_multFourHyperideal, htop]; rfl
  · have hlt : multFourRightHyperideal < J.toRightHyperideal := by
      rw [← toRightHyperideal_multFourHyperideal]
      exact lt_of_le_of_ne (fun _ hx ↦ hJ.le hx) fun hEq ↦
        hJ.ne (SetLike.ext fun x ↦ SetLike.ext_iff.mp hEq x)
    exact SetLike.ext fun x ↦ SetLike.ext_iff.mp (hmax.2 J.toRightHyperideal hlt) x

/-- `multFourHyperideal` (`4ℤ`) is not a primitive hyperideal of `DiscreteHyper evenIntSubring`
(`2ℤ`), because `(2ℤ)^2 ⊆ 4ℤ` forces `M (⊤ * ⊤) = ⊥` against `M ⊤ = ⊤` on any simple right
hypermodule `M`. -/
theorem not_isPrimitive_multFourHyperideal : ¬ IsPrimitive multFourHyperideal := by
  intro hP
  rcases isPrimitive_iff.mp hP with ⟨M, _, _, hM, hann⟩
  have h1 : mulHyperideal M (⊤ : Hyperideal (DiscreteHyper evenIntSubring)) ≠ ⊥ := by
    rw [mulHyperideal_top_eq_topRsmul]
    exact hM.topRsmul_ne_bot
  have h2 : mulHyperideal M (⊤ : Hyperideal (DiscreteHyper evenIntSubring)) = ⊤ :=
    (hM.eq_bot_or_eq_top _).resolve_left h1
  have hle : (⊤ : Hyperideal (DiscreteHyper evenIntSubring)) * ⊤ ≤ multFourHyperideal :=
    Hyperideal.mul_le.mpr fun a _ b _ ↦ by
      obtain ⟨k, hk⟩ := mem_evenIntSubring_iff.mp a.val.2
      obtain ⟨l, hl⟩ := mem_evenIntSubring_iff.mp b.val.2
      refine mem_multFourHyperideal_iff.mpr ⟨k * l, ?_⟩
      change (a.val : ℤ) * (b.val : ℤ) = 4 * (k * l)
      rw [hk, hl]; ring
  exact h1 (mulHyperideal_eq_bot_of_mul_eq_bot
    (le_annihilator_iff.mp (hann.symm ▸ hle)) h2)

private lemma isMaximal_of_isPrimitive_evenInt
    {P : Hyperideal (DiscreteHyper evenIntSubring)} (hP : IsPrimitive P) : P.IsMaximal := by
  obtain ⟨m, hm, rfl⟩ := exists_isMaximal_eq_colon hP
  have hcomm : ∀ x y : DiscreteHyper evenIntSubring, x * y = y * x := fun x y ↦
    DiscreteHyper.ext (mul_comm x.val y.val)
  have hm_le : m ≤ (rightHyperidealColon m).toRightHyperideal := fun r hr ↦
    mem_rightHyperidealColon_iff.mpr fun x ↦ hcomm x r ▸ m.mul_right_mem x hr
  have hmax := RightHyperideal.isMaximal_iff.mp hm
  have hne_top : (rightHyperidealColon m).toRightHyperideal ≠ ⊤ := fun htop ↦
    isPrimitive_ne_top hP (SetLike.ext fun x ↦ SetLike.ext_iff.mp htop x)
  have hm_eq : m = (rightHyperidealColon m).toRightHyperideal :=
    (eq_or_lt_of_le hm_le).resolve_right fun hlt ↦ hne_top (hmax.2 _ hlt)
  rw [Hyperideal.isMaximal_iff]
  refine ⟨isPrimitive_ne_top hP, fun J hJ ↦ ?_⟩
  have hlt : m < J.toRightHyperideal :=
    hm_eq.symm ▸ lt_of_le_of_ne (fun _ hx ↦ hJ.le hx) fun hEq ↦
      hJ.ne (SetLike.ext fun x ↦ SetLike.ext_iff.mp hEq x)
  exact SetLike.ext fun x ↦ SetLike.ext_iff.mp (hmax.2 J.toRightHyperideal hlt) x

/-- Over the commutative non-unital Krasner hyperring `DiscreteHyper evenIntSubring` (`2ℤ`),
`PrimSpectrum` is a $T_1$ topological space because every primitive hyperideal is maximal. -/
theorem t1Space_primSpectrum_evenInt :
    T1Space (PrimSpectrum (DiscreteHyper evenIntSubring)) :=
  PrimSpectrum.t1Space_iff_forall_le_eq.mpr fun p q hpq ↦ PrimSpectrum.ext <| by
    have hle : p.asHyperideal ≤ q.asHyperideal := hpq
    exact (eq_or_lt_of_le hle).resolve_right fun hlt ↦
      q.ne_top ((Hyperideal.isMaximal_iff.mp (isMaximal_of_isPrimitive_evenInt p.isPrimitive)).2
        q.asHyperideal hlt)

/-- Non-unital counterexample showing that `T1Space (PrimSpectrum R)` does not imply coincidence of
primitive and maximal two-sided hyperideals when `R` lacks a multiplicative identity. -/
theorem t1Space_and_isPrimitive_ne_isMaximal_evenInt :
    T1Space (PrimSpectrum (DiscreteHyper evenIntSubring)) ∧
      {P : Hyperideal (DiscreteHyper evenIntSubring) | IsPrimitive P} ≠
        {P : Hyperideal (DiscreteHyper evenIntSubring) | P.IsMaximal} :=
  ⟨t1Space_primSpectrum_evenInt, fun hEq ↦
    not_isPrimitive_multFourHyperideal
      ((Set.ext_iff.mp hEq multFourHyperideal).mpr isMaximal_multFourHyperideal)⟩

end NonUnitalT1Counterexample

/-! ### Section 4: Pullback Non-Primitivity Counterexample on `DiscreteHyper ℤ → DiscreteHyper ℚ` -/

section PullbackCounterexample

/-- Canonical unital strong Krasner homomorphism `DiscreteHyper ℤ → DiscreteHyper ℚ` induced by
`Int.castRingHom ℚ`. -/
def intToRatKrasnerHom : KrasnerHom (DiscreteHyper ℤ) (DiscreteHyper ℚ) :=
  (Int.castRingHom ℚ).toKrasnerHom

@[simp, grind =] theorem intToRatKrasnerHom_apply (x : DiscreteHyper ℤ) :
    intToRatKrasnerHom x = ⟨(x.val : ℚ)⟩ := by
  rfl

theorem comap_bot_intToRatKrasnerHom :
    Hyperideal.comap intToRatKrasnerHom ⊥ = ⊥ := by
  ext ⟨z⟩; simp [DiscreteHyper.ext_iff]

/-- In `DiscreteHyper ℚ`, the zero hyperideal `⊥` is primitive, whereas its pullback along
`intToRatKrasnerHom` is `(⊥ : Hyperideal (DiscreteHyper ℤ))`, which is not primitive. -/
theorem not_isPrimitive_comap_intToRat :
    IsPrimitive (⊥ : Hyperideal (DiscreteHyper ℚ)) ∧
      ¬ IsPrimitive (Hyperideal.comap intToRatKrasnerHom ⊥) := by
  refine ⟨?_, ?_⟩
  · rw [← (DiscreteHyper.hyperidealOrderIso (R := ℚ)).map_bot,
      discreteHyper_isPrimitive_hyperidealOrderIso_iff]
    exact Ideal.bot_isMaximal
  · rw [comap_bot_intToRatKrasnerHom, isPrimitive_iff_isMaximal,
      Hyperideal.isMaximal_iff]
    rintro ⟨_, hmax⟩
    let P := (intPrimePrimSpectrum 2 Nat.prime_two).asHyperideal
    have hlt : (⊥ : Hyperideal (DiscreteHyper ℤ)) < P :=
      lt_of_le_of_ne bot_le fun hEq ↦ by
        have h2 : (⟨2⟩ : DiscreteHyper ℤ) ∈ P :=
          mem_intPrimePrimSpectrum_iff.mpr (dvd_refl _)
        rw [← hEq, Hyperideal.mem_bot] at h2
        exact absurd (congrArg DiscreteHyper.val h2) (by decide)
    exact (intPrimePrimSpectrum 2 Nat.prime_two).ne_top (hmax P hlt)

/-- Existence of commutative unital Krasner hyperrings `R`, `R'`, a unital strong homomorphism
`φ : KrasnerHom R R'`, and a primitive hyperideal `Q` of `R'` whose preimage `Hyperideal.comap φ Q`
is not primitive in `R`. -/
theorem exists_krasnerHom_isPrimitive_not_comap :
    ∃ (R R' : Type) (_ : CommKrasnerHyperring R) (_ : CommKrasnerHyperring R')
      (φ : KrasnerHom R R') (Q : Hyperideal R'),
      φ 1 = 1 ∧ IsPrimitive Q ∧ ¬ IsPrimitive (Hyperideal.comap φ Q) :=
  ⟨DiscreteHyper ℤ, DiscreteHyper ℚ, inferInstance, inferInstance, intToRatKrasnerHom, ⊥,
    (Int.castRingHom ℚ).toKrasnerHom_one, not_isPrimitive_comap_intToRat.1,
    not_isPrimitive_comap_intToRat.2⟩

end PullbackCounterexample

/-! ### Section 5: Density Counterexamples on `Localization.AtPrime (Ideal.span {(2 : ℤ)})` -/

section LocalizationDensityCounterexamples

/-- Primality proof for `Ideal.span {(2 : ℤ)}`. -/
theorem isPrime_span_two_int : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp Nat.prime_two)

/-- Localization $\mathbb{Z}_{(2)}$ of `ℤ` at the prime ideal `2ℤ`. -/
abbrev IntLocTwo : Type := @Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) isPrime_span_two_int

/-- Unique maximal (and unique primitive) two-sided hyperideal of `DiscreteHyper IntLocTwo`. -/
def locTwoMaxHyperideal : Hyperideal (DiscreteHyper IntLocTwo) :=
  have _ : (Ideal.span {(2 : ℤ)}).IsPrime := isPrime_span_two_int
  DiscreteHyper.hyperidealOrderIso (IsLocalRing.maximalIdeal IntLocTwo)

/-- Surjective counterexample on `DiscreteHyper IntLocTwo`: the quotient projection modulo
`locTwoMaxHyperideal` is surjective and induces a dense map on `PrimSpectrum`, yet its kernel is not
contained in `primeRadical` and contains a non-nilpotent element. -/
theorem dense_range_surjective_not_ker_le_primeRadical :
    Function.Surjective (Hyperideal.mkQ locTwoMaxHyperideal) ∧
      Dense (Set.range (PrimSpectrum.comapOfSurjective (Hyperideal.mkQ locTwoMaxHyperideal)
        (Hyperideal.mkQ_surjective locTwoMaxHyperideal))) ∧
      ¬ Hyperideal.ker (Hyperideal.mkQ locTwoMaxHyperideal) ≤
          primeRadical (DiscreteHyper IntLocTwo) ∧
      ∃ x ∈ Hyperideal.ker (Hyperideal.mkQ locTwoMaxHyperideal), ¬ IsNilpotent x := by
  have _ : (Ideal.span {(2 : ℤ)}).IsPrime := isPrime_span_two_int
  have hd : Dense (Set.range (PrimSpectrum.comapOfSurjective (Hyperideal.mkQ locTwoMaxHyperideal)
      (Hyperideal.mkQ_surjective locTwoMaxHyperideal))) := by
    rw [PrimSpectrum.dense_range_comapOfSurjective_iff, Hyperideal.ker_mkQ,
      discreteHyper_jacobsonRadical_eq_maximalIdeal]
    exact le_rfl
  let x : DiscreteHyper IntLocTwo := ⟨algebraMap ℤ IntLocTwo 2⟩
  have hx_mem : x ∈ Hyperideal.ker (Hyperideal.mkQ locTwoMaxHyperideal) := by
    rw [Hyperideal.ker_mkQ]
    change algebraMap ℤ IntLocTwo 2 ∈ IsLocalRing.maximalIdeal IntLocTwo
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff IntLocTwo
      (Ideal.span {(2 : ℤ)}) 2).mpr (Ideal.mem_span_singleton_self 2)
  have hx_ne : algebraMap ℤ IntLocTwo 2 ≠ 0 := fun h0 ↦
    absurd (FaithfulSMul.algebraMap_injective ℤ IntLocTwo (h0.trans (map_zero _).symm)) (by decide)
  have hx_not_nil : ¬ IsNilpotent x := fun ⟨n, hn⟩ ↦
    hx_ne (IsNilpotent.eq_zero ⟨n, congrArg DiscreteHyper.val hn⟩)
  refine ⟨Hyperideal.mkQ_surjective locTwoMaxHyperideal, hd, fun hle ↦ ?_, x, hx_mem, hx_not_nil⟩
  have hx_bot : x ∈ (⊥ : Hyperideal (DiscreteHyper IntLocTwo)) :=
    discreteHyper_primeRadical_eq_bot_of_isDomain (A := IntLocTwo) ▸ hle hx_mem
  exact hx_ne (congrArg DiscreteHyper.val (Hyperideal.mem_bot.mp hx_bot))

/-- Canonical strong Krasner homomorphism `DiscreteHyper ℤ → DiscreteHyper IntLocTwo` induced by
`algebraMap ℤ IntLocTwo`. -/
noncomputable def intToLocTwoKrasnerHom : KrasnerHom (DiscreteHyper ℤ) (DiscreteHyper IntLocTwo) :=
  (algebraMap ℤ IntLocTwo).toKrasnerHom

@[simp, grind =] theorem intToLocTwoKrasnerHom_apply (x : DiscreteHyper ℤ) :
    intToLocTwoKrasnerHom x = ⟨algebraMap ℤ IntLocTwo x.val⟩ := by
  rfl

private lemma comap_locTwoMaxHyperideal_eq :
    Hyperideal.comap intToLocTwoKrasnerHom locTwoMaxHyperideal =
      (intPrimePrimSpectrum 2 Nat.prime_two).asHyperideal := by
  have _ : (Ideal.span {(2 : ℤ)}).IsPrime := isPrime_span_two_int
  refine SetLike.ext fun ⟨z⟩ ↦ ?_
  rw [Hyperideal.mem_comap, intToLocTwoKrasnerHom_apply, PrimSpectrum.mem_asHyperideal,
    mem_intPrimePrimSpectrum_iff]
  change algebraMap ℤ IntLocTwo z ∈ IsLocalRing.maximalIdeal IntLocTwo ↔ (2 : ℤ) ∣ z
  have h := IsLocalization.AtPrime.to_map_mem_maximal_iff IntLocTwo (Ideal.span {(2 : ℤ)}) z
  rw [Ideal.mem_span_singleton] at h
  exact h

/-- Every primitive hyperideal of `DiscreteHyper IntLocTwo` pulls back along `intToLocTwoKrasnerHom`
to the primitive hyperideal `2ℤ` of `DiscreteHyper ℤ`. -/
theorem isPrimitive_comap_intToLocTwoKrasnerHom
    (q : PrimSpectrum (DiscreteHyper IntLocTwo)) :
    IsPrimitive (Hyperideal.comap intToLocTwoKrasnerHom q.asHyperideal) := by
  have _ : (Ideal.span {(2 : ℤ)}).IsPrime := isPrime_span_two_int
  have hmax : (DiscreteHyper.hyperidealOrderIso.symm q.asHyperideal).IsMaximal := by
    rw [← discreteHyper_isPrimitive_hyperidealOrderIso_iff,
      DiscreteHyper.hyperidealOrderIso.apply_symm_apply]
    exact q.isPrimitive
  have hq : q.asHyperideal = locTwoMaxHyperideal := by
    change q.asHyperideal = DiscreteHyper.hyperidealOrderIso (IsLocalRing.maximalIdeal IntLocTwo)
    rw [← DiscreteHyper.hyperidealOrderIso.apply_symm_apply q.asHyperideal,
      IsLocalRing.eq_maximalIdeal hmax]
  rw [hq, comap_locTwoMaxHyperideal_eq]
  exact (intPrimePrimSpectrum 2 Nat.prime_two).isPrimitive

/-- Non-surjective pullback counterexample: `intToLocTwoKrasnerHom` defines a continuous pullback on
`PrimSpectrum` with `Hyperideal.ker intToLocTwoKrasnerHom ≤ primeRadical (DiscreteHyper ℤ)`, yet
the induced image `{2ℤ}` is not dense in `PrimSpectrum (DiscreteHyper ℤ)`. -/
theorem ker_le_primeRadical_and_not_dense_intToLocTwo :
    Hyperideal.ker intToLocTwoKrasnerHom ≤ primeRadical (DiscreteHyper ℤ) ∧
      ¬ Dense (Set.range (PrimSpectrum.comap intToLocTwoKrasnerHom
        isPrimitive_comap_intToLocTwoKrasnerHom)) := by
  have _ : (Ideal.span {(2 : ℤ)}).IsPrime := isPrime_span_two_int
  refine ⟨fun ⟨z⟩ hz ↦ ?_, fun hd ↦ ?_⟩
  · rw [Hyperideal.mem_ker, intToLocTwoKrasnerHom_apply] at hz
    have hinj := FaithfulSMul.algebraMap_injective ℤ IntLocTwo
    have hz0 : z = 0 := hinj ((congrArg DiscreteHyper.val hz).trans (map_zero _).symm)
    exact (DiscreteHyper.ext hz0 : (⟨z⟩ : DiscreteHyper ℤ) = 0) ▸
      (primeRadical (DiscreteHyper ℤ)).zero_mem
  · rw [PrimSpectrum.dense_range_comap_iff, discreteHyper_jacobsonRadical_eq_maximalIdeal,
      jacobsonRadical_discreteHyper_int] at hd
    have h2 : (⟨2⟩ : DiscreteHyper ℤ) ∈ (⊥ : Hyperideal (DiscreteHyper ℤ)) :=
      hd (comap_locTwoMaxHyperideal_eq.symm ▸ mem_intPrimePrimSpectrum_iff.mpr (dvd_refl _))
    exact absurd (congrArg DiscreteHyper.val (Hyperideal.mem_bot.mp h2)) (by decide)

end LocalizationDensityCounterexamples

/-! ### Section 6: Joint Realizations on Genuinely Multivalued Krasner Quotient Hyperrings -/

section MultivaluedRealizations

private lemma isNoetherian_of_finite {R : Type*} [NonUnitalKrasnerHyperring R] [Finite R] :
    Hyperideal.IsNoetherian R := by
  have _ : Finite (Hyperideal R) := Finite.of_injective (SetLike.coe : Hyperideal R → Set R)
    SetLike.coe_injective
  exact (Hyperideal.isNoetherian_iff R).mpr Finite.to_wellFoundedGT

/-- Krasner's two-element rational quotient hyperfield `KrasnerQuotient (⊤ : Subgroup ℚˣ)` is a
Noetherian Krasner hyperring. -/
theorem isNoetherian_krasnerQuotientRatTop :
    Hyperideal.IsNoetherian (KrasnerQuotient (⊤ : Subgroup ℚˣ)) := by
  have _ : Finite (KrasnerQuotient (⊤ : Subgroup ℚˣ)) :=
    Set.finite_univ_iff.mp (KrasnerQuotient.univ_top_eq_pair (F := ℚ) ▸ by simp)
  exact isNoetherian_of_finite

/-- Joint realization on Krasner's genuinely multivalued quotient hyperfield
`KrasnerQuotient (⊤ : Subgroup ℚˣ)` (`1 + 1 = {0, 1}`): simultaneous satisfaction of multivalued
hyperaddition, nonemptiness of `PrimSpectrum`, `Hyperideal.IsNoetherian`,
`QuasiSober (PrimSpectrum ...)`, compactness, $T_0$ and $T_1$ separation, `NoetherianSpace`, and
finiteness of minimal primitives. -/
theorem joint_hyperstructureSpace_krasnerQuotientRatTop :
    (∃ x y : KrasnerQuotient (⊤ : Subgroup ℚˣ), (HyperAdd.hadd x y).Nontrivial) ∧
      Nonempty (PrimSpectrum (KrasnerQuotient (⊤ : Subgroup ℚˣ))) ∧
      Hyperideal.IsNoetherian (KrasnerQuotient (⊤ : Subgroup ℚˣ)) ∧
      QuasiSober (PrimSpectrum (KrasnerQuotient (⊤ : Subgroup ℚˣ))) ∧
      CompactSpace (PrimSpectrum (KrasnerQuotient (⊤ : Subgroup ℚˣ))) ∧
      T0Space (PrimSpectrum (KrasnerQuotient (⊤ : Subgroup ℚˣ))) ∧
      T1Space (PrimSpectrum (KrasnerQuotient (⊤ : Subgroup ℚˣ))) ∧
      TopologicalSpace.NoetherianSpace (PrimSpectrum (KrasnerQuotient (⊤ : Subgroup ℚˣ))) ∧
      {p : PrimSpectrum (KrasnerQuotient (⊤ : Subgroup ℚˣ)) | p.IsMinimal}.Finite :=
  ⟨⟨1, 1, nontrivial_krasnerQuotientRatTop_hadd_one_one⟩, inferInstance,
    isNoetherian_krasnerQuotientRatTop, quasiSober_primSpectrum_of_krasnerHyperfield,
    inferInstance, inferInstance, inferInstance,
    PrimSpectrum.noetherianSpace_of_isNoetherian isNoetherian_krasnerQuotientRatTop,
    @PrimSpectrum.finite_minimal_primSpectrum _ _
      quasiSober_primSpectrum_of_krasnerHyperfield isNoetherian_krasnerQuotientRatTop⟩

/-- In the finite Krasner quotient hyperring `KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)`, the binary
hypersum `1 + 1` is genuinely multivalued (containing both `0` and the nonzero class `mk ⊤ 2`). -/
theorem nontrivial_krasnerQuotientZModEightTop_hadd_one_one :
    (HyperAdd.hadd (1 : KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)) 1).Nontrivial := by
  let N : Subgroup (ZMod 8)ˣ := ⊤
  have h0 : (0 : KrasnerQuotient N) ∈ HyperAdd.hadd (1 : KrasnerQuotient N) 1 := by
    rw [← KrasnerQuotient.mk_zero N, ← KrasnerQuotient.mk_one N, KrasnerQuotient.mem_hadd_mk_iff]
    exact ⟨1, Subgroup.mem_top 1, -1, Subgroup.mem_top (-1), by decide⟩
  have h2 : KrasnerQuotient.mk N 2 ∈ HyperAdd.hadd (1 : KrasnerQuotient N) 1 := by
    have hmem := KrasnerQuotient.mk_add_mem_hadd N 1 1
    rwa [KrasnerQuotient.mk_one, show (1 : ZMod 8) + 1 = 2 from rfl] at hmem
  have hne : KrasnerQuotient.mk N 2 ≠ 0 := by rw [ne_eq, KrasnerQuotient.mk_eq_zero_iff]; decide
  exact ⟨KrasnerQuotient.mk N 2, h2, 0, h0, hne⟩

/-- In `KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)`, `primeRadical` is both nonzero and proper,
witnessed by the nonzero nilpotent coset `mk ⊤ 2` (`(mk ⊤ 2) ^ 3 = 0`). -/
theorem primeRadical_ne_bot_krasnerQuotientZModEightTop :
    primeRadical (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)) ≠ ⊥ ∧
      primeRadical (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)) ≠ ⊤ := by
  let N : Subgroup (ZMod 8)ˣ := ⊤
  have h10 : (1 : KrasnerQuotient N) ≠ 0 := by
    rw [← KrasnerQuotient.mk_one N, ne_eq, KrasnerQuotient.mk_eq_zero_iff]; decide
  have _ : Nontrivial (KrasnerQuotient N) := ⟨⟨1, 0, h10⟩⟩
  let t : KrasnerQuotient N := KrasnerQuotient.mk N 2
  have ht_ne : t ≠ 0 := by rw [ne_eq, KrasnerQuotient.mk_eq_zero_iff]; decide
  have ht_nil : IsNilpotent t := ⟨3, by
    change t * t * t = 0
    rw [KrasnerQuotient.mk_mul, KrasnerQuotient.mk_mul, KrasnerQuotient.mk_eq_zero_iff]; decide⟩
  refine ⟨fun hbot ↦ ht_ne ?_, fun htop ↦ ?_⟩
  · have hmem := mem_primeRadical_of_isNilpotent ht_nil
    rwa [hbot, Hyperideal.mem_bot] at hmem
  · obtain ⟨p⟩ := (inferInstance : Nonempty (PrimSpectrum (KrasnerQuotient N)))
    exact p.ne_top (top_unique (htop ▸ fun _ hx ↦ mem_primeRadical.mp hx _ p.isPrime))

private lemma finite_krasnerQuotientZModEightTop :
    Finite (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)) :=
  Finite.of_surjective (KrasnerQuotient.mk (⊤ : Subgroup (ZMod 8)ˣ))
    (KrasnerQuotient.ind fun x ↦ ⟨x, rfl⟩)

/-- `KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)` is a Noetherian Krasner hyperring. -/
theorem isNoetherian_krasnerQuotientZModEightTop :
    Hyperideal.IsNoetherian (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)) :=
  have _ := finite_krasnerQuotientZModEightTop
  isNoetherian_of_finite

/-- Joint realization on the genuinely multivalued finite local Krasner hyperring
`KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)` combining multivalued hyperaddition, nonzero proper
`primeRadical`, the quotient homeomorphism modulo `primeRadical`, `Hyperideal.IsNoetherian`,
`QuasiSober (PrimSpectrum ...)`, compactness, $T_0$ and $T_1$ separation, `NoetherianSpace`, and
finiteness of minimal primitive hyperideals. -/
theorem joint_hyperstructureSpace_krasnerQuotientZModEightTop :
    (∃ x y : KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ), (HyperAdd.hadd x y).Nontrivial) ∧
      Nonempty (PrimSpectrum (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ))) ∧
      primeRadical (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)) ≠ ⊥ ∧
      primeRadical (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)) ≠ ⊤ ∧
      Nonempty (PrimSpectrum (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)) ≃ₜ
        PrimSpectrum (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ) ⧸
          primeRadical (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)))) ∧
      Hyperideal.IsNoetherian (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)) ∧
      QuasiSober (PrimSpectrum (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ))) ∧
      CompactSpace (PrimSpectrum (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ))) ∧
      T0Space (PrimSpectrum (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ))) ∧
      T1Space (PrimSpectrum (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ))) ∧
      TopologicalSpace.NoetherianSpace
        (PrimSpectrum (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ))) ∧
      {p : PrimSpectrum (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)) | p.IsMinimal}.Finite := by
  have _ := finite_krasnerQuotientZModEightTop
  have h10 : (1 : KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)) ≠ 0 := by
    rw [← KrasnerQuotient.mk_one (⊤ : Subgroup (ZMod 8)ˣ), ne_eq, KrasnerQuotient.mk_eq_zero_iff]
    decide
  have _ : Nontrivial (KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ)) := ⟨⟨1, 0, h10⟩⟩
  exact ⟨⟨1, 1, nontrivial_krasnerQuotientZModEightTop_hadd_one_one⟩, inferInstance,
    primeRadical_ne_bot_krasnerQuotientZModEightTop.1,
    primeRadical_ne_bot_krasnerQuotientZModEightTop.2,
    ⟨PrimSpectrum.homeomorphQuotientPrimeRadical⟩,
    isNoetherian_krasnerQuotientZModEightTop, quasiSober_primSpectrum_of_finite,
    inferInstance, inferInstance, inferInstance,
    PrimSpectrum.noetherianSpace_of_isNoetherian isNoetherian_krasnerQuotientZModEightTop,
    @PrimSpectrum.finite_minimal_primSpectrum _ _
      quasiSober_primSpectrum_of_finite isNoetherian_krasnerQuotientZModEightTop⟩

/-- Packaged existential witness: there exists a genuinely multivalued commutative unital Krasner
hyperring `R` with nonempty sober Noetherian compact $T_1$ primitive spectrum and a nonzero proper
prime radical. -/
theorem exists_multivalued_sober_noetherian_nontrivial_primeRadical :
    ∃ (R : Type) (hR : CommKrasnerHyperring R),
      (∃ x y : R, (@HyperAdd.hadd R hR.toHyperAdd x y).Nontrivial) ∧
      Nonempty (@PrimSpectrum R hR.toNonUnitalKrasnerHyperring) ∧
      @primeRadical R hR.toNonUnitalKrasnerHyperring ≠ ⊥ ∧
      @primeRadical R hR.toNonUnitalKrasnerHyperring ≠ ⊤ ∧
      @Hyperideal.IsNoetherian R hR.toNonUnitalKrasnerHyperring ∧
      QuasiSober (@PrimSpectrum R hR.toNonUnitalKrasnerHyperring) ∧
      {p : @PrimSpectrum R hR.toNonUnitalKrasnerHyperring | p.IsMinimal}.Finite :=
  have _ := finite_krasnerQuotientZModEightTop
  ⟨KrasnerQuotient (⊤ : Subgroup (ZMod 8)ˣ), inferInstance,
    ⟨1, 1, nontrivial_krasnerQuotientZModEightTop_hadd_one_one⟩,
    joint_hyperstructureSpace_krasnerQuotientZModEightTop.2.1,
    primeRadical_ne_bot_krasnerQuotientZModEightTop.1,
    primeRadical_ne_bot_krasnerQuotientZModEightTop.2,
    isNoetherian_krasnerQuotientZModEightTop, quasiSober_primSpectrum_of_finite,
    joint_hyperstructureSpace_krasnerQuotientZModEightTop.2.2.2.2.2.2.2.2.2.2.2⟩

end MultivaluedRealizations

end Papers.arxiv_2212_14770

end
