module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Is\'{e}ki spaces of
   semirings", arXiv:2212.14769, https://arxiv.org/abs/2212.14769. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import Papers.arxiv_2212_14769.CompactnessAndSobriety
public import Papers.arxiv_2212_14769.ConnectednessAndMaps
public import Papers.arxiv_2212_14769.RangeDensity
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Counterexamples and Benchmark Witnesses for Iséki Spaces

This module provides compiling Lean 4 counterexamples (under standard Lean axioms) for the
Section 3 statement discrepancies in `arXiv:2212.14769`, together with non-degenerate benchmark
witnesses on intended commutative semiring and ring carriers (see
`Papers/arxiv_2212_14769/README.md`, `## Formalization Notes` and `## Refuted Key Results`):

## Part A: Counterexamples to Literal Source Claims

1. **Literal sobriety condition**:
   `IsekiSpace ℤ (maximalSpectrumSet ℤ)` is not quasi-sober (`not_quasiSober_maximalSpectrum_int`),
   even though the literal upper-cone inclusion holds unconditionally for every nonempty
   irreducible upper cone (`literal_sobriety_condition_maximalSpectrum_int`).
2. **Literal $T_1$ characterization**:
   Both `IsekiSpace ℤ {(⊥ : Ideal ℤ)}` and `IsekiSpace ℤ {Ideal.span {(2 : ℤ)}}` are $T_1$ spaces
   while their spectra are strictly smaller than `maximalSpectrumSet ℤ`.
3. **Literal discrete Noetherian implies Artinian corollary**:
   The localization `Localization.AtPrime (Ideal.span {(2 : ℤ)})` is Noetherian
   (`isNoetherianRing_localizationAtPrimeTwo`) and has discrete maximal Iséki space
   (`discreteTopology_maximalSpectrum_localizationAtPrimeTwo`), yet is not Artinian
   (`not_isArtinianRing_localizationAtPrimeTwo`).
4. **Surjective semiring homomorphism pullback ((2) and quotient corollary)**:
   - On `Nat.castRingHom (ZMod 2)` (surjective via `natCastZModTwo_surjective`) and
     `properSpectrumSet`, contraction holds (`isContractingHom_proper_natCastZModTwo`), yet
     `IsekiSpace (ZMod 2) (properSpectrumSet _)` is not homeomorphic to
     `upCone (properSpectrumSet ℕ) (RingHom.ker (Nat.castRingHom (ZMod 2)))`
     (`not_homeomorph_proper_natCastZModTwo`).
   - On the two-element Boolean semifield `BoolSemifield` and
     `BoolSemifield.ofZeroSumFreeDomain (R := ℕ) : ℕ →+* BoolSemifield` with `primeSpectrumSet`,
     contraction holds (`isContractingHom_prime_ofZeroSumFreeDomain_nat`) and
     `RingHom.ker (BoolSemifield.ofZeroSumFreeDomain (R := ℕ)) = ⊥`
     (`ker_ofZeroSumFreeDomain_nat_eq_bot`), yet
     `IsekiSpace BoolSemifield (primeSpectrumSet BoolSemifield)` is not homeomorphic to
     `upCone (primeSpectrumSet ℕ) (RingHom.ker (BoolSemifield.ofZeroSumFreeDomain (R := ℕ)))`
     (`not_homeomorph_prime_ofZeroSumFreeDomain_nat`).
5. **Backward density condition ((3) / ) for `primarySpectrumSet`**:
   Using `injRingHom : TrivSqZeroExt (Polynomial (ZMod 2)) F2AtZero →+*
   Polynomial (ZMod 2) × TrivSqZeroExt (ZMod 2) (ZMod 2)` (where `F2AtZero` is the quotient
   `Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2))}`),
   `RingHom.ker injRingHom = ⊥` (`ker_injRingHom_eq_bot`, hence `≤ sInf (primarySpectrumSet _)`
   via `ker_injRingHom_le_sInf_primary`), and `IsContractingHom` holds unconditionally for
   `primarySpectrumSet` (`isContractingHom_primary_injRingHom`), yet `comap injRingHom _` does not
   have dense range (`not_denseRange_comap_primary_injRingHom`).
6. **Prime-spectrum kernel equality remark (`iss.tex` line 358)**:
   On `RingHom.id (ZMod 4)`, `comap (RingHom.id (ZMod 4)) (isContractingHom_primeSpectrumSet _)`
   has dense range, while `RingHom.ker (RingHom.id (ZMod 4)) ≠ sInf (primeSpectrumSet (ZMod 4))`
   (`denseRange_and_ker_ne_sInf_prime_zmod4`).

## Part B: Intended-Domain Benchmark Witnesses

- `nat_iseki_prime_witness`: `IsekiSpace ℕ (primeSpectrumSet ℕ)` is compact, Noetherian,
  quasi-sober, and connected over a non-ring commutative semiring.
- `zmod6_stronglyDisconnected_witness`: `ZMod 6` has `semiringJacobson (ZMod 6) = ⊥` and its
  closed subbasis strongly disconnects `IsekiSpace (ZMod 6) (maximalSpectrumSet (ZMod 6))`,
  yielding a nontrivial idempotent in `ZMod 6`.
- `int_iseki_prime_and_quotient_witness`: `IsekiSpace ℤ (primeSpectrumSet ℤ)` is compact,
  Noetherian, quasi-sober, connected, and not $T_1$, and its quotient by `Ideal.span {(6 : ℤ)}`
  satisfies the canonical quotient homeomorphism onto `upCone (primeSpectrumSet ℤ) _`.
-/

@[expose] public section

namespace Papers.arxiv_2212_14769

/-! ### Part A.1: Literal Sobriety Condition Fails on `IsekiSpace ℤ (maximalSpectrumSet ℤ)` -/

section SobrietyCounterexample

/-- Helper: `Set.univ` is irreducible in `IsekiSpace ℤ (maximalSpectrumSet ℤ)` because every
nonempty open subset avoids only finitely many maximal ideals of `ℤ`. -/
private theorem isIrreducible_univ_maximalSpectrum_int :
    IsIrreducible (Set.univ : Set (IsekiSpace ℤ (maximalSpectrumSet ℤ))) := by
  classical
  have hm2 : (Ideal.span {(2 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  refine ⟨⟨⟨Ideal.span {(2 : ℤ)}, mem_maximalSpectrumSet_iff.mpr hm2⟩, Set.mem_univ _⟩,
    fun U V hU hV ⟨x₁, _, hx₁U⟩ ⟨x₂, _, hx₂V⟩ ↦ ?_⟩
  obtain ⟨_, ⟨G₁, ⟨hG₁fin, hG₁sub⟩, rfl⟩, hx₁G₁, hG₁U⟩ :=
    (TopologicalSpace.isTopologicalBasis_of_subbasis
      (topologicalSpace_eq_generateFrom (maximalSpectrumSet ℤ))).mem_nhds_iff.mp
      (hU.mem_nhds hx₁U)
  obtain ⟨_, ⟨G₂, ⟨hG₂fin, hG₂sub⟩, rfl⟩, hx₂G₂, hG₂V⟩ :=
    (TopologicalSpace.isTopologicalBasis_of_subbasis
      (topologicalSpace_eq_generateFrom (maximalSpectrumSet ℤ))).mem_nhds_iff.mp
      (hV.mem_nhds hx₂V)
  let G : Set (Set (IsekiSpace ℤ (maximalSpectrumSet ℤ))) := G₁ ∪ G₂
  have hGfin : G.Finite := hG₁fin.union hG₂fin
  have hGsub : ∀ W ∈ G, ∃ a : Ideal ℤ, (upCone (maximalSpectrumSet ℤ) a)ᶜ = W := by
    intro W hW
    rcases hW with hW₁ | hW₂
    · exact hG₁sub hW₁
    · exact hG₂sub hW₂
  let normOf : Set (IsekiSpace ℤ (maximalSpectrumSet ℤ)) → ℕ := fun W ↦
    if hW : W ∈ G then (Classical.choose (hGsub W hW)).absNorm else 0
  let F : Finset (Set (IsekiSpace ℤ (maximalSpectrumSet ℤ))) := hGfin.toFinset
  let N : ℕ := 1 + F.sup normOf
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes N
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  let M : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hM_max : M.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let m : IsekiSpace ℤ (maximalSpectrumSet ℤ) := ⟨M, mem_maximalSpectrumSet_iff.mpr hM_max⟩
  have hmG : ∀ W ∈ G, m ∈ W := by
    intro W hW
    let b : Ideal ℤ := Classical.choose (hGsub W hW)
    have hb_eq : (upCone (maximalSpectrumSet ℤ) b)ᶜ = W := Classical.choose_spec (hGsub W hW)
    have hb_ne_bot : b ≠ ⊥ := by
      intro hb_bot
      rcases hW with hW₁ | hW₂
      · have hx₁W : x₁ ∈ (upCone (maximalSpectrumSet ℤ) b)ᶜ := hb_eq.symm ▸ hx₁G₁ W hW₁
        exact hx₁W (hb_bot ▸ mem_upCone_iff.mpr bot_le)
      · have hx₂W : x₂ ∈ (upCone (maximalSpectrumSet ℤ) b)ᶜ := hb_eq.symm ▸ hx₂G₂ W hW₂
        exact hx₂W (hb_bot ▸ mem_upCone_iff.mpr bot_le)
    have hb_pos : 0 < b.absNorm := by
      refine Nat.pos_of_ne_zero fun h0 ↦ hb_ne_bot ?_
      rw [← Int.ideal_span_absNorm_eq_self b, h0, Nat.cast_zero, Ideal.span_singleton_zero]
    have hb_lt_p : b.absNorm < p := by
      have hWF : W ∈ F := hGfin.mem_toFinset.mpr hW
      have hnorm : b.absNorm = normOf W := by simp [normOf, hW, b]
      have hle : normOf W ≤ F.sup normOf := Finset.le_sup hWF
      omega
    rw [← hb_eq, Set.mem_compl_iff, mem_upCone_iff]
    intro hbM
    have hmemM : ((b.absNorm : ℕ) : ℤ) ∈ M := by
      have hmem_b : ((b.absNorm : ℕ) : ℤ) ∈ Ideal.span {((b.absNorm : ℕ) : ℤ)} :=
        Ideal.subset_span (Set.mem_singleton _)
      rw [Int.ideal_span_absNorm_eq_self b] at hmem_b
      exact hbM hmem_b
    have hdvd_int : (p : ℤ) ∣ (b.absNorm : ℤ) := Ideal.mem_span_singleton.mp hmemM
    have hdvd_nat : p ∣ b.absNorm := Int.natCast_dvd_natCast.mp hdvd_int
    exact (Nat.le_of_dvd hb_pos hdvd_nat).not_gt hb_lt_p
  refine ⟨m, Set.mem_univ m, hG₁U ?_, hG₂V ?_⟩
  · intro W hW
    exact hmG W (Set.mem_union_left G₂ hW)
  · intro W hW
    exact hmG W (Set.mem_union_right G₁ hW)

/-- The Iséki space `IsekiSpace ℤ (maximalSpectrumSet ℤ)` is not quasi-sober. -/
theorem not_quasiSober_maximalSpectrum_int :
    ¬ QuasiSober (IsekiSpace ℤ (maximalSpectrumSet ℤ)) := by
  intro hqs
  have hne : (upCone (maximalSpectrumSet ℤ) (⊥ : Ideal ℤ)).Nonempty := by
    rw [upCone_bot]
    exact isIrreducible_univ_maximalSpectrum_int.nonempty
  have hirr : IsIrreducible (upCone (maximalSpectrumSet ℤ) (⊥ : Ideal ℤ)) := by
    rw [upCone_bot]
    exact isIrreducible_univ_maximalSpectrum_int
  have hsInf_max :
      (sInf {x : Ideal ℤ | x ∈ maximalSpectrumSet ℤ ∧ (⊥ : Ideal ℤ) ≤ x}).IsMaximal :=
    mem_maximalSpectrumSet_iff.mp
      ((quasiSober_iff_sInf_mem_of_isIrreducible_upCone (maximalSpectrumSet ℤ)).mp hqs
        ⊥ hne hirr)
  have hm2 : (Ideal.span {(2 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  have hm3 : (Ideal.span {(3 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 3
  have hle2 : sInf {x : Ideal ℤ | x ∈ maximalSpectrumSet ℤ ∧ (⊥ : Ideal ℤ) ≤ x} ≤
      Ideal.span {(2 : ℤ)} :=
    sInf_le ⟨mem_maximalSpectrumSet_iff.mpr hm2, bot_le⟩
  have hle3 : sInf {x : Ideal ℤ | x ∈ maximalSpectrumSet ℤ ∧ (⊥ : Ideal ℤ) ≤ x} ≤
      Ideal.span {(3 : ℤ)} :=
    sInf_le ⟨mem_maximalSpectrumSet_iff.mpr hm3, bot_le⟩
  have heq2 : sInf {x : Ideal ℤ | x ∈ maximalSpectrumSet ℤ ∧ (⊥ : Ideal ℤ) ≤ x} =
      Ideal.span {(2 : ℤ)} :=
    hsInf_max.eq_of_le hm2.ne_top hle2
  have heq3 : sInf {x : Ideal ℤ | x ∈ maximalSpectrumSet ℤ ∧ (⊥ : Ideal ℤ) ≤ x} =
      Ideal.span {(3 : ℤ)} :=
    hsInf_max.eq_of_le hm3.ne_top hle3
  have h2_mem : (2 : ℤ) ∈ Ideal.span {(3 : ℤ)} := by
    rw [← heq3, heq2]
    exact Ideal.subset_span (Set.mem_singleton (2 : ℤ))
  have hdvd : (3 : ℤ) ∣ 2 := Ideal.mem_span_singleton.mp h2_mem
  norm_num at hdvd

/-- The literal upper-cone inclusion holds unconditionally for every nonempty irreducible upper
cone of `IsekiSpace ℤ (maximalSpectrumSet ℤ)`, despite `IsekiSpace ℤ (maximalSpectrumSet ℤ)` not
being quasi-sober. -/
theorem literal_sobriety_condition_maximalSpectrum_int :
    ∀ a : Ideal ℤ, (upCone (maximalSpectrumSet ℤ) a).Nonempty →
      IsIrreducible (upCone (maximalSpectrumSet ℤ) a) →
      (⋂ x ∈ {x : Ideal ℤ | x ∈ maximalSpectrumSet ℤ ∧ a ≤ x}, upCone (maximalSpectrumSet ℤ) x) ⊆
        upCone (maximalSpectrumSet ℤ) a :=
  fun _ hne _ ↦ sInter_upCone_subset_upCone hne

end SobrietyCounterexample

/-! ### Part A.2: Literal $T_1$ Characterization Fails Without `maximalSpectrumSet S ⊆ σ` -/

section T1Counterexamples

/-- The Iséki space of the singleton spectrum `{(⊥ : Ideal ℤ)}` is a $T_1$-space. -/
theorem t1Space_singleton_bot_int :
    T1Space (IsekiSpace ℤ {(⊥ : Ideal ℤ)}) := by
  refine t1Space_iff_antichain.mpr fun x y hx hy _ ↦ ?_
  rw [Set.mem_singleton_iff] at hx hy
  rw [hx, hy]

/-- The singleton spectrum `{(⊥ : Ideal ℤ)}` is strictly different from `maximalSpectrumSet ℤ`. -/
theorem singleton_bot_ne_maximalSpectrumSet_int :
    ({(⊥ : Ideal ℤ)} : Set (Ideal ℤ)) ≠ maximalSpectrumSet ℤ := by
  intro heq
  have hm2 : Ideal.span {(2 : ℤ)} ∈ maximalSpectrumSet ℤ :=
    mem_maximalSpectrumSet_iff.mpr (Int.ideal_span_isMaximal_of_prime 2)
  rw [← heq, Set.mem_singleton_iff] at hm2
  have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hm2 ▸ Ideal.subset_span (Set.mem_singleton (2 : ℤ))
  rw [Submodule.mem_bot] at h2
  norm_num at h2

/-- The Iséki space of the singleton spectrum `{Ideal.span {(2 : ℤ)}}` is a $T_1$-space. -/
theorem t1Space_singleton_two_int :
    T1Space (IsekiSpace ℤ {Ideal.span {(2 : ℤ)}}) := by
  refine t1Space_iff_antichain.mpr fun x y hx hy _ ↦ ?_
  rw [Set.mem_singleton_iff] at hx hy
  rw [hx, hy]

/-- The singleton spectrum `{Ideal.span {(2 : ℤ)}}` does not equal `maximalSpectrumSet ℤ`. -/
theorem singleton_two_ne_maximalSpectrumSet_int :
    ({Ideal.span {(2 : ℤ)}} : Set (Ideal ℤ)) ≠ maximalSpectrumSet ℤ := by
  intro heq
  have hm3 : Ideal.span {(3 : ℤ)} ∈ maximalSpectrumSet ℤ :=
    mem_maximalSpectrumSet_iff.mpr (Int.ideal_span_isMaximal_of_prime 3)
  rw [← heq, Set.mem_singleton_iff] at hm3
  have h3 : (3 : ℤ) ∈ Ideal.span {(2 : ℤ)} := hm3 ▸ Ideal.subset_span (Set.mem_singleton (3 : ℤ))
  have hdvd : (2 : ℤ) ∣ 3 := Ideal.mem_span_singleton.mp h3
  norm_num at hdvd

end T1Counterexamples

/-! ### Part A.3: Discrete Noetherian Rings Need Not Be Artinian Without All Primes -/

section ArtinianCounterexample

/-- The localization of `ℤ` at the prime ideal `Ideal.span {(2 : ℤ)}`. -/
abbrev LocTwo : Type :=
  @Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) (Int.ideal_span_isMaximal_of_prime 2).isPrime

/-- The localization `LocTwo` (`Localization.AtPrime (Ideal.span {(2 : ℤ)})`) is a Noetherian
ring. -/
theorem isNoetherianRing_localizationAtPrimeTwo : IsNoetherianRing LocTwo :=
  inferInstance

/-- The maximal Iséki space of `LocTwo` has only one point and is therefore discrete. -/
theorem discreteTopology_maximalSpectrum_localizationAtPrimeTwo :
    DiscreteTopology (IsekiSpace LocTwo (maximalSpectrumSet LocTwo)) := by
  let _ : (Ideal.span {(2 : ℤ)}).IsPrime := (Int.ideal_span_isMaximal_of_prime 2).isPrime
  let _ : IsLocalRing LocTwo := Localization.AtPrime.isLocalRing (Ideal.span {(2 : ℤ)})
  let _ : Subsingleton (IsekiSpace LocTwo (maximalSpectrumSet LocTwo)) :=
    ⟨fun x y ↦ IsekiSpace.ext
      ((IsLocalRing.eq_maximalIdeal (mem_maximalSpectrumSet_iff.mp x.mem_spectrum)).trans
        (IsLocalRing.eq_maximalIdeal (mem_maximalSpectrumSet_iff.mp y.mem_spectrum)).symm)⟩
  exact inferInstance

/-- The localization `LocTwo` (`Localization.AtPrime (Ideal.span {(2 : ℤ)})`) is not an Artinian
ring. -/
theorem not_isArtinianRing_localizationAtPrimeTwo : ¬ IsArtinianRing LocTwo := by
  intro hArt
  let _ : (Ideal.span {(2 : ℤ)}).IsPrime := (Int.ideal_span_isMaximal_of_prime 2).isPrime
  let _ : IsLocalRing LocTwo := Localization.AtPrime.isLocalRing (Ideal.span {(2 : ℤ)})
  let _ : IsDomain LocTwo := IsLocalization.isDomain_of_local_atPrime _
  have hbot_max : (⊥ : Ideal LocTwo).IsMaximal :=
    (IsArtinianRing.isPrime_iff_isMaximal ⊥).mp Ideal.isPrime_bot
  have hbot_eq : (⊥ : Ideal LocTwo) = IsLocalRing.maximalIdeal LocTwo :=
    IsLocalRing.eq_maximalIdeal hbot_max
  have h2_mem : algebraMap ℤ LocTwo 2 ∈ IsLocalRing.maximalIdeal LocTwo :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff LocTwo (Ideal.span {(2 : ℤ)}) 2).mpr
      (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
  rw [← hbot_eq, Submodule.mem_bot] at h2_mem
  have hinj : Function.Injective (algebraMap ℤ LocTwo) :=
    IsLocalization.injective LocTwo (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
  have h20 : (2 : ℤ) = 0 := hinj (h2_mem.trans (map_zero _).symm)
  norm_num at h20

end ArtinianCounterexample

/-! ### Part A.4: Surjective Semiring Pullback Embeddings Need Not Be Homeomorphisms -/

section SurjectivePullbackCounterexamples

/-- The canonical cast homomorphism `ℕ →+* ZMod 2` is surjective. -/
theorem natCastZModTwo_surjective :
    Function.Surjective (Nat.castRingHom (ZMod 2)) :=
  ZMod.natCast_zmod_surjective

/-- The cast homomorphism `ℕ →+* ZMod 2` satisfies contraction for `properSpectrumSet`. -/
theorem isContractingHom_proper_natCastZModTwo :
    IsContractingHom (properSpectrumSet ℕ) (properSpectrumSet (ZMod 2))
      (Nat.castRingHom (ZMod 2)) :=
  isContractingHom_properSpectrumSet (Nat.castRingHom (ZMod 2))

/-- The Iséki space `IsekiSpace (ZMod 2) (properSpectrumSet (ZMod 2))` is not homeomorphic to
`upCone (properSpectrumSet ℕ) (RingHom.ker (Nat.castRingHom (ZMod 2)))`. -/
theorem not_homeomorph_proper_natCastZModTwo :
    ¬ Nonempty (IsekiSpace (ZMod 2) (properSpectrumSet (ZMod 2)) ≃ₜ
      upCone (properSpectrumSet ℕ) (RingHom.ker (Nat.castRingHom (ZMod 2)))) := by
  rintro ⟨e⟩
  have hsub : Subsingleton (IsekiSpace (ZMod 2) (properSpectrumSet (ZMod 2))) := by
    refine ⟨fun x y ↦ IsekiSpace.ext ?_⟩
    have hbot : ∀ z : IsekiSpace (ZMod 2) (properSpectrumSet (ZMod 2)), z.asIdeal = ⊥ := by
      intro z
      refine eq_bot_iff.mpr fun a ha ↦ ?_
      fin_cases a
      · exact Submodule.zero_mem ⊥
      · exfalso
        exact (mem_properSpectrumSet_iff.mp z.mem_spectrum)
          ((Ideal.eq_top_iff_one z.asIdeal).mpr ha)
    exact (hbot x).trans (hbot y).symm
  let I₁ : Ideal ℕ := Ideal.span {(2 : ℕ)}
  have hI₁_ne : I₁ ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℕ) ∈ I₁ := htop ▸ Submodule.mem_top
    have hdvd : (2 : ℕ) ∣ 1 := Ideal.mem_span_singleton.mp h1
    omega
  have hker_le₁ : RingHom.ker (Nat.castRingHom (ZMod 2)) ≤ I₁ := by
    intro n hn
    rw [RingHom.mem_ker, eq_natCast] at hn
    exact Ideal.mem_span_singleton.mpr ((ZMod.natCast_eq_zero_iff n 2).mp hn)
  let I₂ : Ideal ℕ :=
    { carrier := {n : ℕ | n ≠ 1}
      add_mem' := fun {a b} ha hb hab ↦ by
        change a ≠ 1 at ha
        change b ≠ 1 at hb
        omega
      zero_mem' := by simp
      smul_mem' := fun r {a} ha hra ↦ by
        change a ≠ 1 at ha
        cases r with
        | zero => simp at hra
        | succ r =>
          rw [smul_eq_mul, Nat.succ_mul] at hra
          have ha0 : a = 0 := by omega
          rw [ha0, mul_zero, add_zero] at hra
          omega }
  have hI₂_ne : I₂ ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℕ) ∈ I₂ := htop ▸ Submodule.mem_top
    exact h1 rfl
  have hker_le₂ : RingHom.ker (Nat.castRingHom (ZMod 2)) ≤ I₂ := by
    intro n hn h1
    rw [RingHom.mem_ker, eq_natCast, h1, Nat.cast_one] at hn
    revert hn
    decide
  let p₁ : upCone (properSpectrumSet ℕ) (RingHom.ker (Nat.castRingHom (ZMod 2))) :=
    ⟨⟨I₁, mem_properSpectrumSet_iff.mpr hI₁_ne⟩, mem_upCone_iff.mpr hker_le₁⟩
  let p₂ : upCone (properSpectrumSet ℕ) (RingHom.ker (Nat.castRingHom (ZMod 2))) :=
    ⟨⟨I₂, mem_properSpectrumSet_iff.mpr hI₂_ne⟩, mem_upCone_iff.mpr hker_le₂⟩
  have hpeq : p₁ = p₂ := e.symm.injective (Subsingleton.elim (e.symm p₁) (e.symm p₂))
  have hIeq : I₁ = I₂ := congrArg (fun p ↦ p.1.asIdeal) hpeq
  have h3_mem₂ : (3 : ℕ) ∈ I₂ := by simp [I₂]
  have h3_mem₁ : (3 : ℕ) ∈ I₁ := hIeq ▸ h3_mem₂
  have hdvd : (2 : ℕ) ∣ 3 := Ideal.mem_span_singleton.mp h3_mem₁
  omega

/-- The canonical Boolean character `BoolSemifield.ofZeroSumFreeDomain (R := ℕ) : ℕ →+*
BoolSemifield` is surjective. -/
theorem ofZeroSumFreeDomain_nat_surjective :
    Function.Surjective (BoolSemifield.ofZeroSumFreeDomain (R := ℕ)) := by
  intro b
  rcases BoolSemifield.eq_zero_or_eq_one b with rfl | rfl
  · exact ⟨0, map_zero _⟩
  · exact ⟨1, map_one _⟩

/-- The homomorphism `BoolSemifield.ofZeroSumFreeDomain (R := ℕ)` satisfies contraction for
`primeSpectrumSet`. -/
theorem isContractingHom_prime_ofZeroSumFreeDomain_nat :
    IsContractingHom (primeSpectrumSet ℕ) (primeSpectrumSet BoolSemifield)
      (BoolSemifield.ofZeroSumFreeDomain (R := ℕ)) :=
  isContractingHom_primeSpectrumSet (BoolSemifield.ofZeroSumFreeDomain (R := ℕ))

/-- The kernel of `BoolSemifield.ofZeroSumFreeDomain (R := ℕ)` is the zero ideal `⊥`. -/
theorem ker_ofZeroSumFreeDomain_nat_eq_bot :
    RingHom.ker (BoolSemifield.ofZeroSumFreeDomain (R := ℕ)) = ⊥ :=
  BoolSemifield.ker_ofZeroSumFreeDomain

/-- Helper: for any prime `p : ℕ`, `Ideal.span {(p : ℕ)}` is a prime ideal of `ℕ`. -/
private theorem isPrime_nat_span_singleton {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℕ)}).IsPrime := by
  refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 : (1 : ℕ) ∈ Ideal.span {(p : ℕ)} := htop ▸ Submodule.mem_top
    exact hp.not_dvd_one (Ideal.mem_span_singleton.mp h1)
  · simp_rw [Ideal.mem_span_singleton] at hab ⊢
    exact hp.dvd_mul.mp hab

/-- `IsekiSpace BoolSemifield (primeSpectrumSet BoolSemifield)` is not homeomorphic to
`upCone (primeSpectrumSet ℕ) (RingHom.ker (BoolSemifield.ofZeroSumFreeDomain (R := ℕ)))`, showing
that contraction along a surjective semiring homomorphism does not suffice for the pullback
homeomorphism. -/
theorem not_homeomorph_prime_ofZeroSumFreeDomain_nat :
    ¬ Nonempty (IsekiSpace BoolSemifield (primeSpectrumSet BoolSemifield) ≃ₜ
      upCone (primeSpectrumSet ℕ) (RingHom.ker (BoolSemifield.ofZeroSumFreeDomain (R := ℕ)))) := by
  rintro ⟨e⟩
  have hsub : Subsingleton (IsekiSpace BoolSemifield (primeSpectrumSet BoolSemifield)) := by
    refine ⟨fun x y ↦ IsekiSpace.ext ?_⟩
    have hbot : ∀ z : IsekiSpace BoolSemifield (primeSpectrumSet BoolSemifield), z.asIdeal = ⊥ := by
      intro z
      refine eq_bot_iff.mpr fun a ha ↦ ?_
      rcases BoolSemifield.eq_zero_or_eq_one a with rfl | rfl
      · exact Submodule.zero_mem ⊥
      · exfalso
        exact (mem_primeSpectrumSet_iff.mp z.mem_spectrum).ne_top
          ((Ideal.eq_top_iff_one z.asIdeal).mpr ha)
    exact (hbot x).trans (hbot y).symm
  let p₂ : upCone (primeSpectrumSet ℕ)
      (RingHom.ker (BoolSemifield.ofZeroSumFreeDomain (R := ℕ))) :=
    ⟨⟨Ideal.span {(2 : ℕ)},
      mem_primeSpectrumSet_iff.mpr (isPrime_nat_span_singleton Nat.prime_two)⟩,
      mem_upCone_iff.mpr (ker_ofZeroSumFreeDomain_nat_eq_bot ▸ bot_le)⟩
  let p₃ : upCone (primeSpectrumSet ℕ)
      (RingHom.ker (BoolSemifield.ofZeroSumFreeDomain (R := ℕ))) :=
    ⟨⟨Ideal.span {(3 : ℕ)},
      mem_primeSpectrumSet_iff.mpr (isPrime_nat_span_singleton Nat.prime_three)⟩,
      mem_upCone_iff.mpr (ker_ofZeroSumFreeDomain_nat_eq_bot ▸ bot_le)⟩
  have hpeq : p₂ = p₃ := e.symm.injective (Subsingleton.elim (e.symm p₂) (e.symm p₃))
  have hIeq : Ideal.span {(2 : ℕ)} = Ideal.span {(3 : ℕ)} := congrArg (fun p ↦ p.1.asIdeal) hpeq
  have h2_mem : (2 : ℕ) ∈ Ideal.span {(3 : ℕ)} :=
    hIeq ▸ Ideal.subset_span (Set.mem_singleton (2 : ℕ))
  have hdvd : (3 : ℕ) ∣ 2 := Ideal.mem_span_singleton.mp h2_mem
  omega

end SurjectivePullbackCounterexamples

/-! ### Part A.5: Backward Density Fails for `primarySpectrumSet` -/

section PrimaryDensityCounterexample

/-- The canonical quotient `Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2))}`
equipped with its canonical `Polynomial (ZMod 2)`-module structure (evaluation at `0`). -/
abbrev F2AtZero : Type :=
  Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2))}

/-- The canonical evaluation ring homomorphism `F2AtZero →+* ZMod 2` induced by `p ↦ p.eval 0`. -/
noncomputable def f2AtZeroEval : F2AtZero →+* ZMod 2 :=
  Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial (ZMod 2))})
    (Polynomial.evalRingHom (0 : ZMod 2)) fun p hp ↦ by
      rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
      simp

@[simp]
theorem f2AtZeroEval_mk (p : Polynomial (ZMod 2)) :
    f2AtZeroEval (Ideal.Quotient.mk _ p) = p.eval 0 :=
  rfl

private theorem f2AtZeroEval_smul (p : Polynomial (ZMod 2)) (c : F2AtZero) :
    f2AtZeroEval (p • c) = p.eval 0 * f2AtZeroEval c := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← Ideal.Quotient.mk_eq_mk q, ← Submodule.Quotient.mk_smul, Ideal.Quotient.mk_eq_mk (p • q),
    Ideal.Quotient.mk_eq_mk q, smul_eq_mul, f2AtZeroEval_mk, f2AtZeroEval_mk, Polynomial.eval_mul]

private theorem f2AtZeroEval_injective : Function.Injective f2AtZeroEval := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [f2AtZeroEval_mk, ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.X_dvd_iff,
    ← Ideal.mem_span_singleton] at hc
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr hc

/-- The injective ring homomorphism
`TrivSqZeroExt (Polynomial (ZMod 2)) F2AtZero →+*`
`Polynomial (ZMod 2) × TrivSqZeroExt (ZMod 2) (ZMod 2)` sending `(p, c)` to
`(p, inl (p.eval 0) + inr (f2AtZeroEval c))`. -/
noncomputable def injRingHom :
    TrivSqZeroExt (Polynomial (ZMod 2)) F2AtZero →+*
      Polynomial (ZMod 2) × TrivSqZeroExt (ZMod 2) (ZMod 2) where
  toFun x := (x.fst, TrivSqZeroExt.inl (x.fst.eval 0) + TrivSqZeroExt.inr (f2AtZeroEval x.snd))
  map_one' := Prod.ext rfl (TrivSqZeroExt.ext (by simp) (by simp))
  map_mul' x y :=
    Prod.ext (TrivSqZeroExt.fst_mul x y)
      (TrivSqZeroExt.ext
        (by simp [TrivSqZeroExt.fst_mul])
        (by simp [TrivSqZeroExt.snd_mul, f2AtZeroEval_smul, mul_comm]))
  map_zero' := Prod.ext rfl (TrivSqZeroExt.ext (by simp) (by simp))
  map_add' x y := Prod.ext rfl (TrivSqZeroExt.ext (by simp) (by simp))

/-- Unfolding of `injRingHom`. -/
@[simp]
theorem injRingHom_apply (x : TrivSqZeroExt (Polynomial (ZMod 2)) F2AtZero) :
    injRingHom x =
      (x.fst, TrivSqZeroExt.inl (x.fst.eval 0) + TrivSqZeroExt.inr (f2AtZeroEval x.snd)) :=
  rfl

/-- The kernel of `injRingHom` is the zero ideal `⊥`. -/
theorem ker_injRingHom_eq_bot : RingHom.ker injRingHom = ⊥ := by
  ext x
  rw [RingHom.mem_ker, Submodule.mem_bot, injRingHom_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have h1 : x.fst = 0 := congrArg Prod.fst h
  have h2 : TrivSqZeroExt.inl (x.fst.eval 0) + TrivSqZeroExt.inr (f2AtZeroEval x.snd) = 0 :=
    congrArg Prod.snd h
  have h2snd : f2AtZeroEval x.snd = 0 := by
    have := congrArg TrivSqZeroExt.snd h2
    simpa using this
  exact TrivSqZeroExt.ext h1 (f2AtZeroEval_injective (by simpa using h2snd))

/-- The kernel of `injRingHom` is contained in `sInf (primarySpectrumSet _)`. -/
theorem ker_injRingHom_le_sInf_primary :
    RingHom.ker injRingHom ≤
      sInf (primarySpectrumSet (TrivSqZeroExt (Polynomial (ZMod 2)) F2AtZero)) :=
  ker_injRingHom_eq_bot ▸ bot_le

/-- The homomorphism `injRingHom` satisfies contraction for `primarySpectrumSet`. -/
theorem isContractingHom_primary_injRingHom :
    IsContractingHom
      (primarySpectrumSet (TrivSqZeroExt (Polynomial (ZMod 2)) F2AtZero))
      (primarySpectrumSet (Polynomial (ZMod 2) × TrivSqZeroExt (ZMod 2) (ZMod 2)))
      injRingHom :=
  isContractingHom_primarySpectrumSet injRingHom

private theorem mem_span_inl_X_sq_iff
    {u : TrivSqZeroExt (Polynomial (ZMod 2)) F2AtZero} :
    u ∈ Ideal.span
        ({TrivSqZeroExt.inl (Polynomial.X ^ 2 : Polynomial (ZMod 2))} :
          Set (TrivSqZeroExt (Polynomial (ZMod 2)) F2AtZero)) ↔
      Polynomial.X ^ 2 ∣ u.fst ∧ u.snd = 0 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨⟨f, hf⟩, hsnd⟩ ↦ ?_⟩
  · subst hk
    refine ⟨⟨k.fst, by simp [mul_comm]⟩, f2AtZeroEval_injective ?_⟩
    simp [TrivSqZeroExt.snd_mul, f2AtZeroEval_smul]
  · refine ⟨TrivSqZeroExt.inl f, TrivSqZeroExt.ext ?_ ?_⟩
    · simp [hf, mul_comm]
    · simp [hsnd]

private theorem isPrimary_span_inl_X_sq :
    (Ideal.span
      ({TrivSqZeroExt.inl (Polynomial.X ^ 2 : Polynomial (ZMod 2))} :
        Set (TrivSqZeroExt (Polynomial (ZMod 2)) F2AtZero))).IsPrimary := by
  rw [Ideal.isPrimary_iff]
  refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have h1 := htop ▸ (Submodule.mem_top :
      (1 : TrivSqZeroExt (Polynomial (ZMod 2)) F2AtZero) ∈ ⊤)
    rw [mem_span_inl_X_sq_iff] at h1
    rcases h1.1 with ⟨r, hr⟩
    have hev := congrArg (Polynomial.eval (0 : ZMod 2)) hr
    simp at hev
  · rw [mem_span_inl_X_sq_iff] at hxy
    by_cases hq0 : y.fst.eval 0 = 0
    · refine Or.inr ⟨3, ?_⟩
      rw [mem_span_inl_X_sq_iff]
      have hXq : Polynomial.X ∣ y.fst := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, hq0]
      rcases hXq with ⟨q₁, hq₁⟩
      have hsmul : y.fst ^ 2 • y.snd = 0 :=
        f2AtZeroEval_injective (by simp [f2AtZeroEval_smul, hq0])
      refine ⟨⟨q₁ ^ 3 * Polynomial.X, ?_⟩, f2AtZeroEval_injective ?_⟩
      · rw [TrivSqZeroExt.fst_pow, hq₁]
        ring
      · simp [TrivSqZeroExt.snd_pow, hsmul]
    · have hq1 : y.fst.eval 0 = 1 := by
        have h2 : y.fst.eval 0 = 0 ∨ y.fst.eval 0 = 1 := by
          generalize y.fst.eval 0 = v
          fin_cases v
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact h2.resolve_left hq0
      have hnXq : ¬ Polynomial.X ∣ y.fst := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
        exact hq0
      have hX2p : Polynomial.X ^ 2 ∣ x.fst := by
        have hmul : Polynomial.X ^ 2 ∣ x.fst * y.fst := by
          simpa [TrivSqZeroExt.fst_mul] using hxy.1
        rcases hmul with ⟨r, hr⟩
        have hX_dvd : Polynomial.X ∣ x.fst * y.fst := ⟨Polynomial.X * r, by linear_combination hr⟩
        have hXp : Polynomial.X ∣ x.fst :=
          (Polynomial.prime_X.dvd_or_dvd hX_dvd).resolve_right hnXq
        rcases hXp with ⟨p₁, hp₁⟩
        have hr' : p₁ * y.fst = Polynomial.X * r := by
          apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : Polynomial (ZMod 2)) ≠ 0)
          linear_combination hr - y.fst * hp₁
        have hXp₁ : Polynomial.X ∣ p₁ :=
          (Polynomial.prime_X.dvd_or_dvd ⟨r, hr'⟩).resolve_right hnXq
        rcases hXp₁ with ⟨p₂, hp₂⟩
        exact ⟨p₂, by rw [hp₁, hp₂]; ring⟩
      have hp0 : x.fst.eval 0 = 0 := by
        rcases hX2p with ⟨p₂, hp₂⟩
        simp [hp₂]
      have hc0 : x.snd = 0 := by
        have hsnd := congrArg f2AtZeroEval hxy.2
        refine f2AtZeroEval_injective ?_
        simpa [TrivSqZeroExt.snd_mul, f2AtZeroEval_smul, hp0, hq1] using hsnd
      exact Or.inl (mem_span_inl_X_sq_iff.mpr ⟨hX2p, hc0⟩)

/-- Even though `RingHom.ker injRingHom = ⊥ ≤ sInf (primarySpectrumSet _)`, the pullback map
`comap injRingHom isContractingHom_primary_injRingHom` fails to have dense range, disproving
the backward density implication for `primarySpectrumSet`. -/
theorem not_denseRange_comap_primary_injRingHom :
    ¬ DenseRange (comap injRingHom isContractingHom_primary_injRingHom) := by
  intro hdense
  let R := TrivSqZeroExt (Polynomial (ZMod 2)) F2AtZero
  let a₁ : Ideal R := Ideal.span {TrivSqZeroExt.inr (1 : F2AtZero)}
  let a₂ : Ideal R := Ideal.span {TrivSqZeroExt.inl Polynomial.X}
  let K : Set (IsekiSpace R (primarySpectrumSet R)) :=
    upCone (primarySpectrumSet R) a₁ ∪ upCone (primarySpectrumSet R) a₂
  have hK_closed : IsClosed K := (isClosed_upCone a₁).union (isClosed_upCone a₂)
  have hrange_sub :
      Set.range (comap injRingHom isContractingHom_primary_injRingHom) ⊆ K := by
    rintro _ ⟨Q, rfl⟩
    have hQ_prim : Q.asIdeal.IsPrimary := mem_primarySpectrumSet_iff.mp Q.mem_spectrum
    have hprod_eq :
        ((1 : Polynomial (ZMod 2)), (0 : TrivSqZeroExt (ZMod 2) (ZMod 2))) *
          (0, (1 : TrivSqZeroExt (ZMod 2) (ZMod 2))) = 0 := by
      ext <;> simp
    have hprod_mem :
        ((1 : Polynomial (ZMod 2)), (0 : TrivSqZeroExt (ZMod 2) (ZMod 2))) *
          (0, (1 : TrivSqZeroExt (ZMod 2) (ZMod 2))) ∈ Q.asIdeal := by
      rw [hprod_eq]
      exact Q.asIdeal.zero_mem
    rcases (Ideal.isPrimary_iff.mp hQ_prim).2 hprod_mem with hleft | ⟨n, hright⟩
    · right
      have hX_eq :
          injRingHom (TrivSqZeroExt.inl Polynomial.X) =
            ((Polynomial.X, (0 : TrivSqZeroExt (ZMod 2) (ZMod 2))) * (1, 0)) := by
        ext <;> simp
      rw [mem_upCone_iff, comap_asIdeal, Ideal.span_le, Set.singleton_subset_iff,
        SetLike.mem_coe, Ideal.mem_comap, hX_eq]
      exact Q.asIdeal.mul_mem_left (Polynomial.X, 0) hleft
    · have hright1 : ((0 : Polynomial (ZMod 2)), (1 : TrivSqZeroExt (ZMod 2) (ZMod 2))) ∈
          Q.asIdeal := by
        cases n with
        | zero =>
          exfalso
          rw [pow_zero] at hright
          exact hQ_prim.ne_top ((Ideal.eq_top_iff_one _).mpr hright)
        | succ k =>
          have hpow :
              (((0 : Polynomial (ZMod 2)), (1 : TrivSqZeroExt (ZMod 2) (ZMod 2))) ^ (k + 1)) =
                ((0 : Polynomial (ZMod 2)), (1 : TrivSqZeroExt (ZMod 2) (ZMod 2))) := by
            ext <;> simp
          rw [hpow] at hright
          exact hright
      left
      have hinr_eq :
          injRingHom (TrivSqZeroExt.inr (1 : F2AtZero)) =
            ((0 : Polynomial (ZMod 2)), (1 : TrivSqZeroExt (ZMod 2) (ZMod 2))) *
              (0, TrivSqZeroExt.inr 1) := by
        ext <;> simp
      rw [mem_upCone_iff, comap_asIdeal, Ideal.span_le, Set.singleton_subset_iff,
        SetLike.mem_coe, Ideal.mem_comap, hinr_eq]
      exact Q.asIdeal.mul_mem_right (0, TrivSqZeroExt.inr 1) hright1
  have hcl_sub :
      closure (Set.range (comap injRingHom isContractingHom_primary_injRingHom)) ⊆ K :=
    hK_closed.closure_subset_iff.mpr hrange_sub
  let I₀ : Ideal R := Ideal.span {TrivSqZeroExt.inl (Polynomial.X ^ 2 : Polynomial (ZMod 2))}
  let x₀ : IsekiSpace R (primarySpectrumSet R) :=
    ⟨I₀, mem_primarySpectrumSet_iff.mpr isPrimary_span_inl_X_sq⟩
  have hx₀_mem : x₀ ∈ K := by
    refine hcl_sub ?_
    rw [hdense.closure_range]
    exact Set.mem_univ x₀
  rcases hx₀_mem with h₁ | h₂
  · rw [mem_upCone_iff, Ideal.span_le, Set.singleton_subset_iff] at h₁
    have hmem := mem_span_inl_X_sq_iff.mp h₁
    have hsnd : (1 : F2AtZero) = 0 := by simpa using hmem.2
    have h10 : (1 : ZMod 2) = 0 := by simpa using congrArg f2AtZeroEval hsnd
    revert h10
    decide
  · rw [mem_upCone_iff, Ideal.span_le, Set.singleton_subset_iff] at h₂
    have hmem := mem_span_inl_X_sq_iff.mp h₂
    rcases hmem.1 with ⟨r, hr⟩
    rw [TrivSqZeroExt.fst_inl] at hr
    have hr' : (1 : Polynomial (ZMod 2)) = Polynomial.X * r := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : Polynomial (ZMod 2)) ≠ 0)
      linear_combination hr
    have hev := congrArg (Polynomial.eval (0 : ZMod 2)) hr'
    simp at hev

end PrimaryDensityCounterexample

/-! ### Part A.6: Prime-Spectrum Kernel Equality Remark (`iss.tex` line 358) -/

section PrimeKernelEqualityCounterexample

/-- On `ZMod 4`, the pullback along `RingHom.id (ZMod 4)` has dense range in the prime Iséki
space, whereas `RingHom.ker (RingHom.id (ZMod 4)) = ⊥` is strictly smaller than
`sInf (primeSpectrumSet (ZMod 4))` (the nilradical), refuting the `iss.tex` line 358 equality
remark. -/
theorem denseRange_and_ker_ne_sInf_prime_zmod4 :
    DenseRange (comap (RingHom.id (ZMod 4)) (isContractingHom_primeSpectrumSet _)) ∧
      RingHom.ker (RingHom.id (ZMod 4)) ≠ sInf (primeSpectrumSet (ZMod 4)) := by
  have hker_bot : RingHom.ker (RingHom.id (ZMod 4)) = ⊥ := by
    rw [RingHom.ker_eq_comap_bot, Ideal.comap_id]
  refine ⟨(denseRange_comap_primeSpectrum_iff _).mpr (hker_bot ▸ bot_le), fun heq ↦ ?_⟩
  have h2_nil : (2 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)).radical :=
    ⟨2, by rw [Submodule.mem_bot]; decide⟩
  rw [← sInf_primeSpectrumSet_eq_nilradical (ZMod 4), ← heq, hker_bot,
    Submodule.mem_bot] at h2_nil
  revert h2_nil
  decide

end PrimeKernelEqualityCounterexample

/-! ### Part B: Non-Vacuity and Benchmark Witnesses on Intended Domains -/

section BenchmarkWitnesses

/-- Benchmark witness on the non-ring commutative semiring `ℕ`: `IsekiSpace ℕ (primeSpectrumSet ℕ)`
is quasi-compact, Noetherian, quasi-sober, and connected. -/
theorem nat_iseki_prime_witness :
    CompactSpace (IsekiSpace ℕ (primeSpectrumSet ℕ)) ∧
      TopologicalSpace.NoetherianSpace (IsekiSpace ℕ (primeSpectrumSet ℕ)) ∧
      QuasiSober (IsekiSpace ℕ (primeSpectrumSet ℕ)) ∧
      ConnectedSpace (IsekiSpace ℕ (primeSpectrumSet ℕ)) :=
  ⟨compactSpace_primeSpectrum ℕ,
    noetherianSpace_of_isNoetherianRing (primeSpectrumSet ℕ),
    quasiSober_primeSpectrum ℕ,
    connectedSpace_of_bot_mem (mem_primeSpectrumSet_iff.mpr Ideal.isPrime_bot)⟩

private theorem isMaximal_span_two_zmod6 : (Ideal.span {(2 : ZMod 6)}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ?_, fun J x hle hxI hxJ ↦ ?_⟩
  · rcases Ideal.mem_span_singleton.mp h1 with ⟨c, hc⟩
    revert hc
    fin_cases c <;> decide
  · fin_cases x
    · exact (hxI (Ideal.zero_mem _)).elim
    · exact hxJ
    · exact (hxI (Ideal.subset_span (Set.mem_singleton (2 : ZMod 6)))).elim
    · have h2 : (2 : ZMod 6) ∈ J := hle (Ideal.subset_span (Set.mem_singleton (2 : ZMod 6)))
      have h1 : (1 : ZMod 6) = (3 : ZMod 6) + 2 * 2 := by decide
      rw [h1]
      exact J.add_mem hxJ (J.mul_mem_right 2 h2)
    · have h4 : (4 : ZMod 6) = (2 : ZMod 6) * 2 := by decide
      have h4_mem : (4 : ZMod 6) ∈ Ideal.span {(2 : ZMod 6)} :=
        h4 ▸ (Ideal.span {(2 : ZMod 6)}).mul_mem_right 2
          (Ideal.subset_span (Set.mem_singleton (2 : ZMod 6)))
      exact (hxI h4_mem).elim
    · have h1 : (1 : ZMod 6) = (5 : ZMod 6) * 5 := by decide
      rw [h1]
      exact J.mul_mem_right 5 hxJ

private theorem isMaximal_span_three_zmod6 : (Ideal.span {(3 : ZMod 6)}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ?_, fun J x hle hxI hxJ ↦ ?_⟩
  · rcases Ideal.mem_span_singleton.mp h1 with ⟨c, hc⟩
    revert hc
    fin_cases c <;> decide
  · fin_cases x
    · exact (hxI (Ideal.zero_mem _)).elim
    · exact hxJ
    · have h3 : (3 : ZMod 6) ∈ J := hle (Ideal.subset_span (Set.mem_singleton (3 : ZMod 6)))
      have h1 : (1 : ZMod 6) = (2 : ZMod 6) * 2 + 3 := by decide
      rw [h1]
      exact J.add_mem (J.mul_mem_right 2 hxJ) h3
    · exact (hxI (Ideal.subset_span (Set.mem_singleton (3 : ZMod 6)))).elim
    · have h3 : (3 : ZMod 6) ∈ J := hle (Ideal.subset_span (Set.mem_singleton (3 : ZMod 6)))
      have h1 : (1 : ZMod 6) = (4 : ZMod 6) + 3 := by decide
      rw [h1]
      exact J.add_mem hxJ h3
    · have h1 : (1 : ZMod 6) = (5 : ZMod 6) * 5 := by decide
      rw [h1]
      exact J.mul_mem_right 5 hxJ

/-- Benchmark witness on `ZMod 6`: `semiringJacobson (ZMod 6) = ⊥` and the closed subbasis
`closedSubbasis (maximalSpectrumSet (ZMod 6))` strongly disconnects
`IsekiSpace (ZMod 6) (maximalSpectrumSet (ZMod 6))`. -/
theorem zmod6_stronglyDisconnected_witness :
    semiringJacobson (ZMod 6) = ⊥ ∧
      StronglyDisconnects (closedSubbasis (maximalSpectrumSet (ZMod 6))) := by
  have hm2 := isMaximal_span_two_zmod6
  have hm3 := isMaximal_span_three_zmod6
  refine ⟨eq_bot_iff.mpr fun x hx ↦ ?_, ?_⟩
  · have hx2 : x ∈ Ideal.span {(2 : ZMod 6)} := mem_semiringJacobson_iff.mp hx hm2
    have hx3 : x ∈ Ideal.span {(3 : ZMod 6)} := mem_semiringJacobson_iff.mp hx hm3
    rcases Ideal.mem_span_singleton.mp hx2 with ⟨a, rfl⟩
    rcases Ideal.mem_span_singleton.mp hx3 with ⟨b, hb⟩
    have h3 : (3 : ZMod 6) * (2 * a) = 0 := by
      have h32 : (3 : ZMod 6) * 2 = 0 := by decide
      rw [← mul_assoc, h32, zero_mul]
    have h2 : (2 : ZMod 6) * (2 * a) = 0 := by
      have h23 : (2 : ZMod 6) * 3 = 0 := by decide
      rw [hb, ← mul_assoc, h23, zero_mul]
    have hsub : (2 : ZMod 6) * a = (3 - 2) * (2 * a) := by
      have h1 : (1 : ZMod 6) = 3 - 2 := by decide
      rw [← h1, one_mul]
    rw [hsub, sub_mul, h3, h2, sub_zero]
    exact Submodule.zero_mem ⊥
  · refine ⟨upCone (maximalSpectrumSet (ZMod 6)) (Ideal.span {(2 : ZMod 6)}), ⟨_, rfl⟩,
      upCone (maximalSpectrumSet (ZMod 6)) (Ideal.span {(3 : ZMod 6)}), ⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩
    · exact ⟨⟨Ideal.span {(2 : ZMod 6)}, mem_maximalSpectrumSet_iff.mpr hm2⟩,
        mem_upCone_iff.mpr le_rfl⟩
    · exact ⟨⟨Ideal.span {(3 : ZMod 6)}, mem_maximalSpectrumSet_iff.mpr hm3⟩,
        mem_upCone_iff.mpr le_rfl⟩
    · refine Set.eq_univ_of_forall fun p ↦ ?_
      have hp_prime : p.asIdeal.IsPrime := (mem_maximalSpectrumSet_iff.mp p.mem_spectrum).isPrime
      have h0 : ((2 : ZMod 6) * 3) ∈ p.asIdeal := by
        have hzero : (2 : ZMod 6) * 3 = 0 := by decide
        rw [hzero]
        exact p.asIdeal.zero_mem
      rcases hp_prime.mem_or_mem h0 with h2 | h3
      · exact Or.inl (mem_upCone_iff.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2)))
      · exact Or.inr (mem_upCone_iff.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h3)))
    · refine Set.eq_empty_iff_forall_notMem.mpr fun p ⟨hp2, hp3⟩ ↦ ?_
      have h2 : (2 : ZMod 6) ∈ p.asIdeal :=
        (mem_upCone_iff.mp hp2) (Ideal.subset_span (Set.mem_singleton (2 : ZMod 6)))
      have h3 : (3 : ZMod 6) ∈ p.asIdeal :=
        (mem_upCone_iff.mp hp3) (Ideal.subset_span (Set.mem_singleton (3 : ZMod 6)))
      have h1 : (1 : ZMod 6) ∈ p.asIdeal := by
        have heq : (1 : ZMod 6) = 2 * 2 + 3 := by decide
        rw [heq]
        exact p.asIdeal.add_mem (p.asIdeal.mul_mem_right 2 h2) h3
      exact (mem_maximalSpectrumSet_iff.mp p.mem_spectrum).ne_top
        ((Ideal.eq_top_iff_one p.asIdeal).mpr h1)

/-- Corollary of `zmod6_stronglyDisconnected_witness`:
`exists_nontrivial_idempotent_of_stronglyDisconnects` exhibits a nontrivial idempotent in
`ZMod 6`. -/
theorem zmod6_exists_nontrivial_idempotent :
    ∃ e : ZMod 6, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 :=
  exists_nontrivial_idempotent_of_stronglyDisconnects
    zmod6_stronglyDisconnected_witness.1 Set.Subset.rfl zmod6_stronglyDisconnected_witness.2

/-- Canonical quotient homeomorphism from
`IsekiSpace (ℤ ⧸ Ideal.span {(6 : ℤ)}) (primeSpectrumSet _)` onto
`upCone (primeSpectrumSet ℤ) (Ideal.span {(6 : ℤ)})`. -/
noncomputable def intModSixPrimeHomeomorph :
    IsekiSpace (ℤ ⧸ Ideal.span {(6 : ℤ)}) (primeSpectrumSet (ℤ ⧸ Ideal.span {(6 : ℤ)})) ≃ₜ
      upCone (primeSpectrumSet ℤ) (Ideal.span {(6 : ℤ)}) :=
  quotientHomeomorphUpCone (Ideal.span {(6 : ℤ)})
    (isContractingHom_primeSpectrumSet (Ideal.Quotient.mk (Ideal.span {(6 : ℤ)})))
    fun _ hle hI ↦ map_mem_primeSpectrumSet_of_surjective _ Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker]) hI

/-- Benchmark witness on `ℤ`: `IsekiSpace ℤ (primeSpectrumSet ℤ)` is quasi-compact, Noetherian,
quasi-sober, connected, and not $T_1$, and its quotient by `Ideal.span {(6 : ℤ)}` is
homeomorphic to `upCone (primeSpectrumSet ℤ) (Ideal.span {(6 : ℤ)})`. -/
theorem int_iseki_prime_and_quotient_witness :
    CompactSpace (IsekiSpace ℤ (primeSpectrumSet ℤ)) ∧
      TopologicalSpace.NoetherianSpace (IsekiSpace ℤ (primeSpectrumSet ℤ)) ∧
      QuasiSober (IsekiSpace ℤ (primeSpectrumSet ℤ)) ∧
      ConnectedSpace (IsekiSpace ℤ (primeSpectrumSet ℤ)) ∧
      ¬ T1Space (IsekiSpace ℤ (primeSpectrumSet ℤ)) ∧
      Nonempty
        (IsekiSpace (ℤ ⧸ Ideal.span {(6 : ℤ)}) (primeSpectrumSet (ℤ ⧸ Ideal.span {(6 : ℤ)})) ≃ₜ
          upCone (primeSpectrumSet ℤ) (Ideal.span {(6 : ℤ)})) := by
  refine ⟨compactSpace_primeSpectrum ℤ, noetherianSpace_of_isNoetherianRing (primeSpectrumSet ℤ),
    quasiSober_primeSpectrum ℤ,
    connectedSpace_of_bot_mem (mem_primeSpectrumSet_iff.mpr Ideal.isPrime_bot),
    fun hT1 ↦ ?_, ⟨intModSixPrimeHomeomorph⟩⟩
  have heq : (⊥ : Ideal ℤ) = Ideal.span {(2 : ℤ)} :=
    t1Space_iff_antichain.mp hT1
      (mem_primeSpectrumSet_iff.mpr Ideal.isPrime_bot)
      (mem_primeSpectrumSet_iff.mpr (Int.ideal_span_isMaximal_of_prime 2).isPrime)
      bot_le
  have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := heq ▸ Ideal.subset_span (Set.mem_singleton (2 : ℤ))
  rw [Submodule.mem_bot] at h2
  norm_num at h2

end BenchmarkWitnesses

end Papers.arxiv_2212_14769
