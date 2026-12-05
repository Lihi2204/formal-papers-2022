module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Burrell, William Cocke, Ryan
   McCulloch, "On groups with few subgroups not in the Chermak-Delgado lattice",
   arXiv:2211.14910, https://arxiv.org/abs/2211.14910, DOI:
   https://doi.org/10.1007/s40598-023-00237-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.Extraspecial
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import Papers.arxiv_2211_14910.Defs

import PaperLib.GroupTheory.SpecificGroups.PrimeCube
import Papers.arxiv_2211_14910.AbelianClassification
import Papers.arxiv_2211_14910.Nilpotency
import Papers.arxiv_2211_14910.NilpotentReduction
import Papers.arxiv_2211_14910.NonNilpotentFive
import Papers.arxiv_2211_14910.Preliminaries
import Papers.arxiv_2211_14910.ThreeGroups
import Papers.arxiv_2211_14910.TwoGroups

/-!
# Classification of Finite Groups with $\delta_{\mathcal{CD}}(G) < 5$

This module combines the nilpotency theorem (`thm: nil`), the nilpotent $p$-group reduction
(`lem: lt5->p-group`), the nonabelian $2$-group and $3$-group classifications (`thm: lt52` and
`thm: lt53`), and the abelian subgroup-count classification to establish Theorem C (`thm: lt5`) of
Burrell–Cocke–McCulloch (`arXiv:2211.14910v1`), together with the extraspecial identification of
$M_{27} = \mathrm{ModularMaximalCyclicGroup}\; 3\; 0$, the non-existence of nonabelian groups with
$\delta_{\mathcal{CD}}(G) = 3$, and joint inhabitation witnesses for every headline theorem.

## Main declarations

- `Papers.arxiv_2211_14910.isExtraspecialPGroup_modular_three_zero`,
  `Papers.arxiv_2211_14910.exponent_modular_three_zero`,
  `Papers.arxiv_2211_14910.modular_three_zero_extraspecial_props`: identification of
  `ModularMaximalCyclicGroup 3 0` as the extraspecial $3$-group of order $27$ and exponent $9$
  satisfying $\delta_{\mathcal{CD}}(M_{27}) = 4$.
- `Papers.arxiv_2211_14910.deltaCD_lt_five_classification`: Theorem C (`thm: lt5`), classifying
  all finite groups $G$ with $\delta_{\mathcal{CD}}(G) < 5$.
- `Papers.arxiv_2211_14910.deltaCD_eq_three_iff`,
  `Papers.arxiv_2211_14910.deltaCD_eq_four_iff`: exact if-and-only-if characterizations of
  $\delta_{\mathcal{CD}}(G) = 3$ and $\delta_{\mathcal{CD}}(G) = 4$.
- `Papers.arxiv_2211_14910.not_deltaCD_eq_three_of_not_isMulCommutative`: Conclusion remark that
  no finite nonabelian group satisfies $\delta_{\mathcal{CD}}(G) = 3$.
- `Papers.arxiv_2211_14910.nonabelian_deltaCD_eq_four_mulEquiv_modular_three_zero`:
  uniqueness of $M_{27}$ as the sole finite nonabelian group with $\delta_{\mathcal{CD}}(G) = 4$.
- `Papers.arxiv_2211_14910.main_theorems_inhabited`: joint non-vacuity check instantiating every
  branch of Theorems A, B, C, `thm: lt52`, `thm: lt53`, and the $D_8$ remark on concrete canonical
  finite groups.

## Source correspondence

- `main.tex` (lines 54–62, Theorem C `thm: lt5`; line 241,
  Conclusion remark) and `alternative_proofs.tex` (lines 95–126,
  Figure 3 caption and proof of `thm: lt5`, `arXiv:2211.14910v1`):
  `isExtraspecialPGroup_modular_three_zero`, `exponent_modular_three_zero`,
  `modular_three_zero_extraspecial_props`, `deltaCD_lt_five_classification`, `deltaCD_eq_three_iff`,
  `deltaCD_eq_four_iff`, `not_deltaCD_eq_three_of_not_isMulCommutative`,
  `nonabelian_deltaCD_eq_four_mulEquiv_modular_three_zero`, `main_theorems_inhabited`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14910

/-! ### 1. Extraspecial Order-$27$ Exponent-$9$ Identification of $M_{27}$ -/

section ExtraspecialM27

/-- `ModularMaximalCyclicGroup 3 0` is an extraspecial $3$-group. -/
theorem isExtraspecialPGroup_modular_three_zero :
    IsExtraspecialPGroup 3 (ModularMaximalCyclicGroup 3 0) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube
    natCard_modularMaximalCyclicGroup_three_zero).mpr
    not_isMulCommutative_modularMaximalCyclicGroup_three_zero

/-- `ModularMaximalCyclicGroup 3 0` has exponent $9$. -/
theorem exponent_modular_three_zero :
    Monoid.exponent (ModularMaximalCyclicGroup 3 0) = 9 := by
  have hpow9 : ∀ g : ModularMaximalCyclicGroup 3 0, g ^ 9 = 1 := fun g ↦ by
    have h3 : g ^ 3 = SemidirectProduct.inl
        (Multiplicative.ofAdd ((3 : ZMod 9) * Multiplicative.toAdd g.left)) :=
      ModularMaximalCyclicGroup.pow_of_odd (by decide : Odd 3) g
    calc g ^ 9 = (g ^ 3) ^ 3 := by rw [← pow_mul]
      _ = SemidirectProduct.inl
            ((Multiplicative.ofAdd ((3 : ZMod 9) * Multiplicative.toAdd g.left)) ^ 3) := by
          rw [h3, map_pow]
      _ = SemidirectProduct.inl (Multiplicative.ofAdd (0 : ZMod 9)) := by
          congr 1
          apply Multiplicative.toAdd.injective
          simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Nat.cast_ofNat]
          rw [← mul_assoc, show (3 : ZMod 9) * 3 = 0 by decide, zero_mul]
      _ = 1 := map_one _
  have hdvd : Monoid.exponent (ModularMaximalCyclicGroup 3 0) ∣ 9 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one hpow9
  let a : ModularMaximalCyclicGroup 3 0 :=
    SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 9))
  have ha3 : a ^ 3 ≠ 1 := fun h ↦ by
    have hl := congrArg (fun x : ModularMaximalCyclicGroup 3 0 ↦ Multiplicative.toAdd x.left) h
    simp only [a, ← map_pow, SemidirectProduct.left_inl, toAdd_pow, toAdd_ofAdd,
      SemidirectProduct.one_left, toAdd_one, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at hl
    exact (by decide : (3 : ZMod 9) ≠ 0) hl
  have hord9 : orderOf a = 9 := by
    have ha9 : a ^ 9 = 1 := hpow9 a
    obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
      (show orderOf a ∣ 3 ^ 2 from orderOf_dvd_of_pow_eq_one ha9)
    have hr2 : r = 2 := by
      by_contra hne
      have hle1 : r ≤ 1 := by omega
      exact ha3 (orderOf_dvd_iff_pow_eq_one.mp
        (hr ▸ by simpa only [pow_one] using Nat.pow_dvd_pow 3 hle1))
    rw [hr, hr2]; decide
  exact Nat.dvd_antisymm hdvd (hord9 ▸ Monoid.order_dvd_exponent a)

/-- Summary of the defining invariants of $M_{27} = \mathrm{ModularMaximalCyclicGroup}\; 3\; 0$:
extraspecial $3$-group of cardinality $27$, exponent $9$, and $\delta_{\mathcal{CD}}(M_{27}) = 4$.
-/
theorem modular_three_zero_extraspecial_props :
    IsExtraspecialPGroup 3 (ModularMaximalCyclicGroup 3 0) ∧
      Nat.card (ModularMaximalCyclicGroup 3 0) = 27 ∧
      Monoid.exponent (ModularMaximalCyclicGroup 3 0) = 9 ∧
      deltaCD (ModularMaximalCyclicGroup 3 0) = 4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨isExtraspecialPGroup_modular_three_zero, natCard_modularMaximalCyclicGroup_three_zero,
    exponent_modular_three_zero, modular_deltaCD_zero (p := 3) (by decide)⟩

end ExtraspecialM27

/-! ### 2. Main Classification Theorem (`thm: lt5`) and Exact Characterizations -/

section MainClassification

/-- **Theorem C (`thm: lt5`)**: Let $G$ be a finite group with $\delta_{\mathcal{CD}}(G) < 5$. Then
one of the following holds:
1. $\delta_{\mathcal{CD}}(G) < 3$;
2. $\delta_{\mathcal{CD}}(G) = 3$ and $G$ is cyclic of order $p q$ ($p \neq q$ primes) or $p^3$
   ($p$ prime);
3. $\delta_{\mathcal{CD}}(G) = 4$ and $G$ is cyclic of order $p^4$ ($p$ prime), isomorphic to
   $C_2 \times C_2$, or isomorphic to the extraspecial group `ModularMaximalCyclicGroup 3 0` of
   order $27$ and exponent $9$. -/
theorem deltaCD_lt_five_classification {G : Type*} [Group G] [Finite G]
    (h5 : deltaCD G < 5) :
    deltaCD G < 3 ∨
      (deltaCD G = 3 ∧ IsCyclic G ∧
        ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p * q) ∨
          (∃ p : ℕ, p.Prime ∧ Nat.card G = p ^ 3))) ∨
      (deltaCD G = 4 ∧
        ((IsCyclic G ∧ ∃ p : ℕ, p.Prime ∧ Nat.card G = p ^ 4) ∨
          Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∨
          Nonempty (G ≃* ModularMaximalCyclicGroup 3 0))) := by
  by_cases hlt3 : deltaCD G < 3
  · exact Or.inl hlt3
  · by_cases hcomm : IsMulCommutative G
    · rcases (show deltaCD G = 3 ∨ deltaCD G = 4 by omega) with h3 | h4
      · exact Or.inr (Or.inl ⟨h3, abelian_deltaCD_eq_three_classification h3⟩)
      · rcases abelian_deltaCD_eq_four_classification h4 with hcyc | hV4
        · exact Or.inr (Or.inr ⟨h4, Or.inl hcyc⟩)
        · exact Or.inr (Or.inr ⟨h4, Or.inr (Or.inl hV4)⟩)
    · have : Group.IsNilpotent G := isNilpotent_of_deltaCD_lt_five h5
      rcases isPGroup_two_or_three_of_isNilpotent_deltaCD_lt_six hcomm (by omega) with
        h2G | h3G
      · obtain ⟨eQ⟩ :=
          nonempty_mulEquiv_quaternionGroup_two_of_isPGroup_two_deltaCD_le_four h2G hcomm
            (by omega)
        have h1 : deltaCD G = 1 := (deltaCD_congr eQ).trans deltaCD_quaternionGroup_two
        omega
      · obtain ⟨hge4, hiff4⟩ := deltaCD_ge_four_and_eq_four_iff_of_isPGroup_three h3G hcomm
        have h4 : deltaCD G = 4 := by omega
        exact Or.inr (Or.inr ⟨h4, Or.inr (Or.inr (hiff4.mp h4))⟩)

/-- Exact characterization of $\delta_{\mathcal{CD}}(G) = 3$: a finite group $G$ satisfies
$\delta_{\mathcal{CD}}(G) = 3$ if and only if $G$ is cyclic of order $p q$ ($p \neq q$ primes) or
of order $p^3$ ($p$ prime). -/
theorem deltaCD_eq_three_iff {G : Type*} [Group G] [Finite G] :
    deltaCD G = 3 ↔
      IsCyclic G ∧
        ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p * q) ∨
          (∃ p : ℕ, p.Prime ∧ Nat.card G = p ^ 3)) := by
  constructor
  · intro h3
    rcases deltaCD_lt_five_classification (by omega : deltaCD G < 5) with hlt3 | ⟨-, hres⟩ | ⟨h4, -⟩
    · omega
    · exact hres
    · omega
  · rintro ⟨hcyc, ⟨p, q, hp, hq, hpq, hcard⟩ | ⟨p, hp, hcard⟩⟩
    · exact deltaCD_isCyclic_prime_mul_prime hp hq hpq hcyc hcard
    · exact deltaCD_isCyclic_prime_pow hp hcyc hcard

/-- Exact characterization of $\delta_{\mathcal{CD}}(G) = 4$: a finite group $G$ satisfies
$\delta_{\mathcal{CD}}(G) = 4$ if and only if $G$ is cyclic of order $p^4$ ($p$ prime), isomorphic
to $C_2 \times C_2$, or isomorphic to the extraspecial group `ModularMaximalCyclicGroup 3 0` of
order $27$ and exponent $9$. -/
theorem deltaCD_eq_four_iff {G : Type*} [Group G] [Finite G] :
    deltaCD G = 4 ↔
      (IsCyclic G ∧ ∃ p : ℕ, p.Prime ∧ Nat.card G = p ^ 4) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* ModularMaximalCyclicGroup 3 0) := by
  constructor
  · intro h4
    rcases deltaCD_lt_five_classification (by omega : deltaCD G < 5) with hlt3 | ⟨h3, -⟩ | ⟨-, hres⟩
    · omega
    · omega
    · exact hres
  · intro h
    rcases h with ⟨hcyc, p, hp, hcard⟩ | hV4 | hM27
    · exact deltaCD_isCyclic_prime_pow hp hcyc hcard
    · obtain ⟨eV4⟩ := hV4
      exact (deltaCD_congr eV4).trans deltaCD_zmod_two_prod_zmod_two
    · obtain ⟨eM27⟩ := hM27
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact (deltaCD_congr eM27).trans (modular_deltaCD_zero (p := 3) (by decide))

/-- Conclusion remark: there is no finite nonabelian group $G$ satisfying
$\delta_{\mathcal{CD}}(G) = 3$. -/
theorem not_deltaCD_eq_three_of_not_isMulCommutative {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) :
    deltaCD G ≠ 3 := fun h3 ↦ by
  obtain ⟨hcyc, -⟩ := deltaCD_eq_three_iff.mp h3
  exact hnc IsCyclic.isMulCommutative

/-- Figure 3 uniqueness remark: `ModularMaximalCyclicGroup 3 0` (the extraspecial group of order
$27$ and exponent $9$) is the unique finite nonabelian group up to isomorphism satisfying
$\delta_{\mathcal{CD}}(G) = 4$. -/
theorem nonabelian_deltaCD_eq_four_mulEquiv_modular_three_zero
    {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) (h4 : deltaCD G = 4) :
    Nonempty (G ≃* ModularMaximalCyclicGroup 3 0) := by
  rcases deltaCD_eq_four_iff.mp h4 with ⟨hcyc, -⟩ | hV4 | hM27
  · exact absurd IsCyclic.isMulCommutative hnc
  · obtain ⟨eV4⟩ := hV4
    exact absurd ⟨⟨fun x y ↦ eV4.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩ hnc
  · exact hM27

end MainClassification

/-! ### 3. Joint Non-Vacuity Witnesses for All Headline Theorems -/

section NonVacuity

/-- Concrete canonical-carrier witnesses instantiating every branch of Theorems A, B, C,
`thm: lt52`, `thm: lt53`, and the $D_8$ remark simultaneously. -/
theorem main_theorems_inhabited :
    deltaCD (Multiplicative (ZMod 6)) = 3 ∧
      deltaCD (Multiplicative (ZMod 8)) = 3 ∧
      deltaCD (Multiplicative (ZMod 16)) = 4 ∧
      deltaCD (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 ∧
      (IsExtraspecialPGroup 3 (ModularMaximalCyclicGroup 3 0) ∧
        Nat.card (ModularMaximalCyclicGroup 3 0) = 27 ∧
        Monoid.exponent (ModularMaximalCyclicGroup 3 0) = 9 ∧
        deltaCD (ModularMaximalCyclicGroup 3 0) = 4) ∧
      (¬ IsMulCommutative (QuaternionGroup 2) ∧ deltaCD (QuaternionGroup 2) = 1) ∧
      (¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) ∧ deltaCD (Equiv.Perm (Fin 3)) = 5) ∧
      deltaCD (DihedralGroup 4) = 5 := by
  have h6 : deltaCD (Multiplicative (ZMod 6)) = 3 :=
    deltaCD_isCyclic_prime_mul_prime Nat.prime_two Nat.prime_three (by decide) inferInstance
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  have h8 : deltaCD (Multiplicative (ZMod 8)) = 3 :=
    deltaCD_multiplicative_zmod_prime_pow Nat.prime_two 3
  have h16 : deltaCD (Multiplicative (ZMod 16)) = 4 :=
    deltaCD_multiplicative_zmod_prime_pow Nat.prime_two 4
  have hQ8_nc : ¬ IsMulCommutative (QuaternionGroup 2) :=
    isExtraspecialPGroup_two_quaternionGroup_two.not_isMulCommutative
  have hS3_nnil : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := fun hnil ↦ by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Group.IsNilpotent (Equiv.Perm (Fin 3)) := hnil
    have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
    have hS3_not_ab : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := fun hcomm ↦ by
      have h : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
          Equiv.swap 1 2 * Equiv.swap 0 1 := mul_comm' _ _
      exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
        Equiv.swap 1 2 * Equiv.swap 0 1) h
    have hlt6 : deltaCD (Equiv.Perm (Fin 3)) < 6 := by rw [deltaCD_perm_fin_three]; omega
    rcases isPGroup_two_or_three_of_isNilpotent_deltaCD_lt_six hS3_not_ab hlt6 with h2 | h3
    · obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp h2
      rw [hcard] at hk
      have hdvd : 3 ∣ 2 ^ k := hk ▸ (by decide : 3 ∣ 6)
      exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hdvd)
    · obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp h3
      rw [hcard] at hk
      have hdvd : 2 ∣ 3 ^ k := hk ▸ (by decide : 2 ∣ 6)
      exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hdvd)
  exact ⟨h6, h8, h16, deltaCD_zmod_two_prod_zmod_two, modular_three_zero_extraspecial_props,
    ⟨hQ8_nc, deltaCD_quaternionGroup_two⟩, ⟨hS3_nnil, deltaCD_perm_fin_three⟩,
    deltaCD_dihedralGroup_four⟩

end NonVacuity

end Papers.arxiv_2211_14910
