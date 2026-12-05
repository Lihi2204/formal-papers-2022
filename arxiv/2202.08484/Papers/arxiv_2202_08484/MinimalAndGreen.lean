module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susmita Mallick, "Interior ideal in regular
   and intra regular semigroup", arXiv:2202.08484, https://arxiv.org/abs/2202.08484. Original
   paper copyright (c) 2022 Susmita Mallick, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08484.RegularAndPrime
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Tactic.TFAE

/-!
# Minimal Interior Ideals and Green's Relations

Section 2 (Part B) of Susmita Mallick, *"Interior ideal in regular and intra regular semigroup"*
(`arXiv:2202.08484v1`), formalized under standard Lean axioms.

## Main declarations

- Minimality predicates and zero-semigroup helpers: `InteriorIdeal.IsMinimal`,
  `InteriorIdeal.IsZeroMinimal`, `InteriorIdeal.zero_mem`, `InteriorIdeal.zero`,
  `InteriorIdeal.IsZeroMinimal.zero_mem`, `InteriorIdeal.IsZeroMinimal.exists_ne_zero`.
- Characterizations of minimal and $0$-minimal interior ideals: `InteriorIdeal.isMinimal_tfae`,
  `InteriorIdeal.isZeroMinimal_iff_forall_ne_zero_principalInteriorIdeal_eq`,
  `InteriorIdeal.isZeroMinimal_and_univ_mul_mul_univ_ne_zero_iff_forall_ne_zero_sandwich_eq`,
  `InteriorIdeal.forall_ne_zero_sandwich_eq_of_isZeroMinimal_of_sq_ne_zero`,
  `forall_proper_isMinimal_iff_pairwise_disjoint`,
  `forall_proper_isZeroMinimal_iff_pairwise_inter_eq_zero`,
  `InteriorIdeal.isMinimal_iff_forall_principalInteriorIdeal_eq`,
  `InteriorIdeal.isZeroMinimal_iff_forall_ne_zero_principalInteriorIdeal_eq_pairs`.
- Green's relations and $\mathcal{I}$-classes: `greenL_iff_principalLeftIdeal_eq`,
  `greenR_iff_principalRightIdeal_eq`, `greenJ_iff_principalTwoSidedIdeal_eq`,
  `greenH_iff_greenL_and_greenR`, `InteriorRel`, `InteriorRel.greenJ`, `IsInteriorClass`,
  `IsGreenJClass`, `InteriorIdeal.isMinimal_iff_isInteriorClass`,
  `InteriorIdeal.isZeroMinimal_iff_sdiff_zero_isInteriorClass`,
  `IsRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal`, `IsRegular.greenJ_iff_interiorRel`,
  `IsIntraRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal`,
  `IsIntraRegular.greenJ_iff_interiorRel`, `isMinimal_iff_isGreenJClass_of_isRegular`,
  `isZeroMinimal_iff_sdiff_zero_isGreenJClass_of_isRegular`.
- Counterexamples and non-vacuity witnesses: `MinIdealTypoSemigroup`, `ZeroOneNilSemigroup`,
  `ExJNotISemigroup`, `AndBool`, and realizations on `Ex15Elem`, `ZeroTwoSemigroup`,
  `Semigroup.LeftZeroSemigroup Bool × Equiv.Perm (Fin 3)`, and `AndBool × Equiv.Perm (Fin 3)`.

## Source correspondence

- `main.tex` (Section 2, lines 754–911):
  - Definition 2.17 (lines 757–761): `InteriorIdeal.IsMinimal`, `InteriorIdeal.IsZeroMinimal`.
  - Theorem 2.18 (lines 765–803): `InteriorIdeal.isMinimal_tfae`,
    `MinIdealTypoSemigroup`,
    `InteriorIdeal.isZeroMinimal_iff_forall_ne_zero_principalInteriorIdeal_eq`,
    `InteriorIdeal.isZeroMinimal_and_univ_mul_mul_univ_ne_zero_iff_forall_ne_zero_sandwich_eq`,
    `InteriorIdeal.forall_ne_zero_sandwich_eq_of_isZeroMinimal_of_sq_ne_zero`,
    `ZeroTwoSemigroup.top_isZeroMinimal`, `ZeroTwoSemigroup.not_forall_mem_top_ne_zero_sandwich_eq`.
  - Theorem 2.19 (lines 805–824): `forall_proper_isMinimal_iff_pairwise_disjoint`,
    `forall_proper_isZeroMinimal_iff_pairwise_inter_eq_zero`, and `Ex15Elem` witnesses.
  - Theorem 2.20 (lines 825–845):
    `InteriorIdeal.isMinimal_iff_forall_principalInteriorIdeal_eq`,
    `InteriorIdeal.isZeroMinimal_iff_forall_ne_zero_principalInteriorIdeal_eq_pairs`.
  - Green's relations and $\mathcal{I}$ (lines 847–860): `greenL_iff_principalLeftIdeal_eq`,
    `greenR_iff_principalRightIdeal_eq`, `greenJ_iff_principalTwoSidedIdeal_eq`,
    `greenH_iff_greenL_and_greenR`, `InteriorRel`, `InteriorRel.greenJ`, `IsInteriorClass`,
    `IsGreenJClass`, `ExJNotISemigroup`.
  - Theorem 2.21 (lines 863–879):
    `InteriorIdeal.isMinimal_iff_isInteriorClass`,
    `InteriorIdeal.isZeroMinimal_iff_sdiff_zero_isInteriorClass`,
    `InteriorIdeal.IsZeroMinimal.not_isInteriorClass`.
  - Theorem 2.22 (lines 886–896):
    `IsRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal`,
    `IsRegular.greenJ_iff_interiorRel`.
  - Corollary 2.23 (lines 899–901):
    `IsIntraRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal`,
    `IsIntraRegular.greenJ_iff_interiorRel`.
  - Theorem 2.24 (lines 906–910): `isMinimal_iff_isGreenJClass_of_isRegular`,
    `isZeroMinimal_iff_sdiff_zero_isGreenJClass_of_isRegular`.
-/

@[expose] public section

namespace Papers.arxiv_2202_08484

open scoped Pointwise

/-! ### 1. Minimal and 0-Minimal Interior Ideals -/

namespace InteriorIdeal

section MinimalDefs
variable {S : Type*} [Semigroup S]

/-- An interior ideal $I$ of a semigroup $S$ is *minimal* if it contains no strictly smaller
interior ideal. -/
def IsMinimal (I : InteriorIdeal S) : Prop :=
  ∀ J : InteriorIdeal S, J ≤ I → J = I

lemma isMinimal_def (I : InteriorIdeal S) :
    IsMinimal I = ∀ J : InteriorIdeal S, J ≤ I → J = I := rfl

@[simp, grind =] theorem isMinimal_iff {I : InteriorIdeal S} :
    I.IsMinimal ↔ ∀ J : InteriorIdeal S, J ≤ I → J = I := Iff.rfl

end MinimalDefs

section ZeroMinimalDefs

/-- The zero interior ideal $\{0\}$ of a semigroup with zero. -/
def zero (S : Type*) [SemigroupWithZero S] : InteriorIdeal S where
  carrier := {0}
  nonempty' := ⟨0, rfl⟩
  mul_mem' {_ _} hx hy := by
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, mul_zero]
    rfl
  interior_mem' s₁ {_} s₂ hx := by
    rw [Set.mem_singleton_iff.mp hx, mul_zero, zero_mul]
    rfl

@[simp, norm_cast] theorem coe_zero (S : Type*) [SemigroupWithZero S] :
    (zero S : Set S) = {0} := rfl

variable {S : Type*} [SemigroupWithZero S]

/-- An interior ideal $I$ of a semigroup with zero $S$ is *$0$-minimal* if $I \ne \{0\}$ and
every interior ideal $J \le I$ satisfies $J = \{0\}$ or $J = I$. -/
def IsZeroMinimal (I : InteriorIdeal S) : Prop :=
  (I : Set S) ≠ {0} ∧ ∀ J : InteriorIdeal S, J ≤ I → (J : Set S) = {0} ∨ J = I

lemma isZeroMinimal_def (I : InteriorIdeal S) :
    IsZeroMinimal I =
      ((I : Set S) ≠ {0} ∧ ∀ J : InteriorIdeal S, J ≤ I → (J : Set S) = {0} ∨ J = I) := rfl

@[simp, grind =] theorem isZeroMinimal_iff {I : InteriorIdeal S} :
    I.IsZeroMinimal ↔
      (I : Set S) ≠ {0} ∧ ∀ J : InteriorIdeal S, J ≤ I → (J : Set S) = {0} ∨ J = I := Iff.rfl

/-- Every interior ideal of a semigroup with zero contains `0`. -/
theorem zero_mem (I : InteriorIdeal S) : (0 : S) ∈ I := by
  obtain ⟨x, hx⟩ := I.nonempty
  simpa only [zero_mul, mul_zero] using I.interior_mem 0 0 hx

@[simp, grind =] theorem mem_zero {x : S} : x ∈ zero S ↔ x = 0 := Iff.rfl

/-- The zero interior ideal $\{0\}$ is contained in every interior ideal of $S$. -/
theorem zero_le (I : InteriorIdeal S) : zero S ≤ I := fun _ hx ↦ by
  rw [mem_zero] at hx
  rw [hx]
  exact I.zero_mem

/-- Every interior ideal distinct from $\{0\}$ contains a non-zero element. -/
theorem exists_ne_zero_of_ne_singleton_zero {I : InteriorIdeal S} (hI : (I : Set S) ≠ {0}) :
    ∃ a ∈ I, a ≠ 0 := by
  by_contra hnone
  push Not at hnone
  apply hI
  ext x
  refine ⟨fun hx ↦ hnone x hx, fun hx ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hx]
  exact I.zero_mem

/-- Every $0$-minimal interior ideal contains `0`. -/
theorem IsZeroMinimal.zero_mem {I : InteriorIdeal S} (hI : I.IsZeroMinimal) : (0 : S) ∈ I := by
  obtain ⟨a, ha, _⟩ := exists_ne_zero_of_ne_singleton_zero hI.1
  simpa only [zero_mul, mul_zero] using I.interior_mem 0 0 ha

/-- Every $0$-minimal interior ideal contains a non-zero element. -/
theorem IsZeroMinimal.exists_ne_zero {I : InteriorIdeal S} (hI : I.IsZeroMinimal) :
    ∃ a ∈ I, a ≠ 0 :=
  exists_ne_zero_of_ne_singleton_zero hI.1

end ZeroMinimalDefs
end InteriorIdeal

section ZeroPrincipalLemmas
variable {S : Type*} [SemigroupWithZero S]

/-- The sandwich interior ideal generated by `0` is $\{0\}$. -/
theorem coe_sandwichInteriorIdeal_zero :
    (sandwichInteriorIdeal (0 : S) : Set S) = {0} := by
  ext x
  rw [SetLike.mem_coe, mem_sandwichInteriorIdeal, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ by simpa only [mul_zero, zero_mul] using h.symm,
    fun h ↦ ⟨0, 0, by simp only [mul_zero, h]⟩⟩

/-- The principal interior ideal generated by `0` is $\{0\}$. -/
theorem coe_principalInteriorIdeal_zero :
    (principalInteriorIdeal (0 : S) : Set S) = {0} := by
  ext x
  rw [SetLike.mem_coe, mem_principalInteriorIdeal, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ Or.inl h⟩
  rintro (rfl | h | ⟨s₁, s₂, h⟩)
  · rfl
  · simpa only [mul_zero] using h
  · simpa only [mul_zero, zero_mul] using h.symm

end ZeroPrincipalLemmas

/-! ### 2. Characterizations of Minimal and 0-Minimal Interior Ideals -/

section MinimalCharacterizations
variable {S : Type*} [Semigroup S]

namespace InteriorIdeal

/-- Equivalences characterizing minimal interior ideals via sandwich ideals $S a S$ and principal
interior ideals $\mathrm{IN}(a)$ for $a \in I$. -/
theorem isMinimal_tfae (I : InteriorIdeal S) :
    List.TFAE [
      I.IsMinimal,
      ∀ a ∈ I, (I : Set S) = Set.univ * ({a} : Set S) * Set.univ,
      ∀ a ∈ I, I = principalInteriorIdeal a
    ] := by
  tfae_have 1 → 2 := fun hI a ha ↦ by
    have hEq : sandwichInteriorIdeal a = I := hI _ (sandwichInteriorIdeal_le_of_mem ha)
    simpa only [coe_sandwichInteriorIdeal] using congrArg SetLike.coe hEq.symm
  tfae_have 2 → 3 := fun h a ha ↦ by
    refine le_antisymm ?_ (principalInteriorIdeal_le_iff.mpr ha)
    intro x hx
    have hmem : x ∈ Set.univ * ({a} : Set S) * Set.univ := (h a ha) ▸ hx
    exact sandwichInteriorIdeal_le_principalInteriorIdeal a hmem
  tfae_have 3 → 1 := fun h J hJI ↦ by
    obtain ⟨a, haJ⟩ := J.nonempty
    have haI : a ∈ I := hJI haJ
    have hIJ : I ≤ J := by
      rw [h a haI]
      exact principalInteriorIdeal_le_iff.mpr haJ
    exact le_antisymm hJI hIJ
  tfae_finish

/-- An interior ideal $I$ is minimal if and only if $I = S a S$ for every $a \in I$. -/
theorem isMinimal_iff_forall_univ_mul_singleton_mul_univ_eq (I : InteriorIdeal S) :
    I.IsMinimal ↔ ∀ a ∈ I, (I : Set S) = Set.univ * ({a} : Set S) * Set.univ :=
  (isMinimal_tfae I).out 1 2

/-- An interior ideal $I$ is minimal if and only if $I = \mathrm{sandwichInteriorIdeal}\,a$ for
every $a \in I$. -/
theorem isMinimal_iff_forall_eq_sandwichInteriorIdeal (I : InteriorIdeal S) :
    I.IsMinimal ↔ ∀ a ∈ I, I = sandwichInteriorIdeal a :=
  (isMinimal_iff_forall_univ_mul_singleton_mul_univ_eq I).trans
    (forall₂_congr fun a _ ↦
      ⟨fun h ↦ SetLike.coe_injective (h.trans (coe_sandwichInteriorIdeal a).symm),
       fun h ↦ (congrArg SetLike.coe h).trans (coe_sandwichInteriorIdeal a)⟩)

/-- An interior ideal $I$ is minimal if and only if $I = \mathrm{IN}(a)$ for every $a \in I$. -/
theorem isMinimal_iff_forall_eq_principalInteriorIdeal (I : InteriorIdeal S) :
    I.IsMinimal ↔ ∀ a ∈ I, I = principalInteriorIdeal a :=
  (isMinimal_tfae I).out 1 3

/-- For an interior ideal $I$, $I = S a S$ for all $a \in I$ if and only if
$I = \mathrm{IN}(a)$ for all $a \in I$. -/
theorem forall_univ_mul_singleton_mul_univ_eq_iff_forall_eq_principalInteriorIdeal
    (I : InteriorIdeal S) :
    (∀ a ∈ I, (I : Set S) = Set.univ * ({a} : Set S) * Set.univ) ↔
      ∀ a ∈ I, I = principalInteriorIdeal a :=
  (isMinimal_tfae I).out 2 3

end InteriorIdeal

/-- Two-element semigroup $\{z, u\}$ with $u^2 = u$ and all other products $z$, witnessing that the
literal $a \in S$ quantification in the minimal interior ideal characterization fails. -/
inductive MinIdealTypoSemigroup : Type | z | u deriving DecidableEq

namespace MinIdealTypoSemigroup

instance instNonempty : Nonempty MinIdealTypoSemigroup := ⟨.z⟩

/-- Multiplication on `MinIdealTypoSemigroup`: $u \cdot u = u$ and all other products equal $z$. -/
def mul : MinIdealTypoSemigroup → MinIdealTypoSemigroup → MinIdealTypoSemigroup
  | .u, .u => .u
  | _, _ => .z

instance instSemigroup : Semigroup MinIdealTypoSemigroup where
  mul := mul
  mul_assoc x y w := by cases x <;> cases y <;> cases w <;> rfl

/-- The singleton interior ideal $\{z\}$ of `MinIdealTypoSemigroup`. -/
def idealZ : InteriorIdeal MinIdealTypoSemigroup where
  carrier := {.z}
  nonempty' := ⟨.z, rfl⟩
  mul_mem' {x y} hx hy := by
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
    rfl
  interior_mem' s₁ {x} s₂ hx := by
    rw [Set.mem_singleton_iff.mp hx]
    cases s₁ <;> cases s₂ <;> rfl

@[simp, norm_cast] theorem coe_idealZ :
    (idealZ : Set MinIdealTypoSemigroup) = {.z} := rfl

/-- $\{z\}$ is a minimal interior ideal of `MinIdealTypoSemigroup`. -/
theorem idealZ_isMinimal : idealZ.IsMinimal := fun J hJI ↦ by
  refine le_antisymm hJI fun x hx ↦ ?_
  have hxz : x = .z := Set.mem_singleton_iff.mp hx
  obtain ⟨y, hy⟩ := J.nonempty
  have hyz : y = .z := Set.mem_singleton_iff.mp (hJI hy)
  rw [hxz, ← hyz]
  exact hy

/-- Disproof of the literal `∀ a ∈ S, I = S a S` wording: for `u ∈ MinIdealTypoSemigroup`,
$S u S = \{z, u\} \ne \{z\}$. -/
theorem not_forall_univ_mul_singleton_mul_univ_eq :
    ¬ ∀ a : MinIdealTypoSemigroup,
        (idealZ : Set MinIdealTypoSemigroup) = Set.univ * ({a} : Set _) * Set.univ := by
  intro h
  have hu : (.u : MinIdealTypoSemigroup) ∈
      Set.univ * ({MinIdealTypoSemigroup.u} : Set _) * Set.univ :=
    mem_univ_mul_singleton_mul_univ_iff.mpr ⟨.u, .u, rfl⟩
  have hmem : (.u : MinIdealTypoSemigroup) ∈ (idealZ : Set MinIdealTypoSemigroup) := by
    rw [h .u]
    exact hu
  exact MinIdealTypoSemigroup.noConfusion (Set.mem_singleton_iff.mp hmem)

/-- Disproof of the literal `∀ a ∈ S, I = IN(a)` wording on `MinIdealTypoSemigroup`. -/
theorem not_forall_eq_principalInteriorIdeal :
    ¬ ∀ a : MinIdealTypoSemigroup, idealZ = principalInteriorIdeal a := by
  intro h
  have hmem : (.u : MinIdealTypoSemigroup) ∈ idealZ := by
    rw [h .u]
    exact self_mem_principalInteriorIdeal MinIdealTypoSemigroup.u
  exact MinIdealTypoSemigroup.noConfusion (Set.mem_singleton_iff.mp hmem)

end MinIdealTypoSemigroup

section ZeroMinimalTheorems
variable {T : Type*} [SemigroupWithZero T]

namespace InteriorIdeal

/-- An interior ideal $I$ of a semigroup with zero is $0$-minimal if and only if $I \ne \{0\}$ and
$I = \mathrm{IN}(a)$ for every non-zero $a \in I$. -/
theorem isZeroMinimal_iff_forall_ne_zero_principalInteriorIdeal_eq (I : InteriorIdeal T) :
    I.IsZeroMinimal ↔
      (I : Set T) ≠ {0} ∧ ∀ a ∈ I, a ≠ 0 → I = principalInteriorIdeal a := by
  refine ⟨fun hI ↦ ⟨hI.1, fun a ha ha0 ↦ ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun J hJI ↦ ?_⟩⟩
  · have hle : principalInteriorIdeal a ≤ I := principalInteriorIdeal_le_iff.mpr ha
    rcases hI.2 (principalInteriorIdeal a) hle with h0 | heq
    · have ha0' : a ∈ ({0} : Set T) := h0 ▸ self_mem_principalInteriorIdeal a
      exact (ha0 (Set.mem_singleton_iff.mp ha0')).elim
    · exact heq.symm
  · by_cases hJ0 : (J : Set T) = {0}
    · exact Or.inl hJ0
    · obtain ⟨a, haJ, ha0⟩ := exists_ne_zero_of_ne_singleton_zero hJ0
      exact Or.inr (le_antisymm hJI (by
        rw [h a (hJI haJ) ha0]
        exact principalInteriorIdeal_le_iff.mpr haJ))

/-- Exact $0$-minimal sandwich characterization: an interior ideal $I$ is $0$-minimal with
$S I S \ne \{0\}$ if and only if $I \ne \{0\}$ and $I = S a S$ for every non-zero $a \in I$. -/
theorem isZeroMinimal_and_univ_mul_mul_univ_ne_zero_iff_forall_ne_zero_sandwich_eq
    (I : InteriorIdeal T) :
    (I.IsZeroMinimal ∧ Set.univ * (I : Set T) * Set.univ ≠ ({0} : Set T)) ↔
      (I : Set T) ≠ {0} ∧
        ∀ a ∈ I, a ≠ 0 → (I : Set T) = Set.univ * ({a} : Set T) * Set.univ := by
  refine ⟨fun ⟨hI, hSIS⟩ ↦ ⟨hI.1, fun a ha ha0 ↦ ?_⟩, fun ⟨hne, h⟩ ↦ ⟨⟨hne, fun J hJI ↦ ?_⟩, ?_⟩⟩
  · have hSIS_eq : (sandwichSet I.nonempty : Set T) = I := by
      have hle : sandwichSet I.nonempty ≤ I := I.univ_mul_mul_univ_subset
      rcases hI.2 (sandwichSet I.nonempty) hle with h0 | heq
      · exact (hSIS (by simpa only [coe_sandwichSet] using h0)).elim
      · exact congrArg SetLike.coe heq
    let K : InteriorIdeal T :=
      { carrier := {x : T | x ∈ I ∧ ∀ s₁ s₂ : T, s₁ * x * s₂ = 0}
        nonempty' := ⟨0, I.zero_mem, fun s₁ s₂ ↦ by simp only [mul_zero, zero_mul]⟩
        mul_mem' := fun {x y} hx hy ↦ ⟨mul_mem hx.1 hy.1, fun s₁ s₂ ↦ by
          have heq : s₁ * (x * y) * s₂ = s₁ * x * (y * s₂) := by simp only [mul_assoc]
          rw [heq]
          exact hx.2 s₁ (y * s₂)⟩
        interior_mem' := fun u {x} v hx ↦ ⟨I.interior_mem u v hx.1, fun s₁ s₂ ↦ by
          have heq : s₁ * (u * x * v) * s₂ = (s₁ * u) * x * (v * s₂) := by simp only [mul_assoc]
          rw [heq]
          exact hx.2 (s₁ * u) (v * s₂)⟩ }
    have hK_zero : (K : Set T) = {0} := by
      have hKI : K ≤ I := fun _ hx ↦ hx.1
      rcases hI.2 K hKI with h0 | hKI_eq
      · exact h0
      · exfalso
        apply hSIS
        ext z
        refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · obtain ⟨s₁, x, hxI, s₂, rfl⟩ := mem_univ_mul_mul_univ_iff.mp hz
          have hxK : x ∈ K := by
            rw [hKI_eq]
            exact hxI
          exact Set.mem_singleton_iff.mpr (hxK.2 s₁ s₂)
        · rw [Set.mem_singleton_iff.mp hz]
          exact mem_univ_mul_mul_univ_iff.mpr
            ⟨0, 0, I.zero_mem, 0, by simp only [mul_zero]⟩
    have hsnd_ne : (sandwichInteriorIdeal a : Set T) ≠ {0} := by
      intro hs0
      have haK : a ∈ K := ⟨ha, fun s₁ s₂ ↦ by
        have hmem : s₁ * a * s₂ ∈ ({0} : Set T) := by
          rw [← hs0, SetLike.mem_coe, mem_sandwichInteriorIdeal]
          exact ⟨s₁, s₂, rfl⟩
        exact Set.mem_singleton_iff.mp hmem⟩
      have ha0' : a ∈ ({0} : Set T) := hK_zero ▸ haK
      exact ha0 (Set.mem_singleton_iff.mp ha0')
    have hsnd_le : sandwichInteriorIdeal a ≤ I := sandwichInteriorIdeal_le_of_mem ha
    rcases hI.2 (sandwichInteriorIdeal a) hsnd_le with h0 | heq
    · exact (hsnd_ne h0).elim
    · simpa only [coe_sandwichInteriorIdeal] using (congrArg SetLike.coe heq).symm
  · by_cases hJ0 : (J : Set T) = {0}
    · exact Or.inl hJ0
    · obtain ⟨b, hbJ, hb0⟩ := exists_ne_zero_of_ne_singleton_zero hJ0
      refine Or.inr (le_antisymm hJI fun x hxI ↦ ?_)
      have hmem : x ∈ Set.univ * ({b} : Set T) * Set.univ := (h b (hJI hbJ) hb0) ▸ hxI
      exact sandwichInteriorIdeal_le_of_mem hbJ hmem
  · obtain ⟨a, haI, ha0⟩ := exists_ne_zero_of_ne_singleton_zero hne
    intro hSIS
    have ha_mem : a ∈ Set.univ * (I : Set T) * Set.univ := by
      have ha_sand : a ∈ Set.univ * ({a} : Set T) * Set.univ := (h a haI ha0) ▸ haI
      exact Set.mul_subset_mul_right
        (Set.mul_subset_mul_left (Set.singleton_subset_iff.mpr haI)) ha_sand
    have ha0' : a ∈ ({0} : Set T) := hSIS ▸ ha_mem
    exact ha0 (Set.mem_singleton_iff.mp ha0')

/-- If $I$ is a $0$-minimal interior ideal of $T$ with $I^2 \ne \{0\}$, then $I = S a S$ for every
non-zero $a \in I$. -/
theorem forall_ne_zero_sandwich_eq_of_isZeroMinimal_of_sq_ne_zero {I : InteriorIdeal T}
    (hI : I.IsZeroMinimal) (hsq : (I : Set T) * (I : Set T) ≠ {0}) :
    ∀ a ∈ I, a ≠ 0 → (I : Set T) = Set.univ * ({a} : Set T) * Set.univ := by
  have hSIS : Set.univ * (I : Set T) * Set.univ ≠ ({0} : Set T) := by
    intro h0
    let I2 : InteriorIdeal T :=
      { carrier := (I : Set T) * (I : Set T)
        nonempty' := ⟨0 * 0, Set.mul_mem_mul I.zero_mem I.zero_mem⟩
        mul_mem' := fun {x y} hx hy ↦ by
          obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := Set.mem_mul.mp hx
          obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := Set.mem_mul.mp hy
          have hmid : b₁ * a₂ * b₂ ∈ ({0} : Set T) := by
            rw [← h0]
            exact mem_univ_mul_mul_univ_iff.mpr ⟨b₁, a₂, ha₂, b₂, rfl⟩
          have hmid0 : b₁ * a₂ * b₂ = 0 := Set.mem_singleton_iff.mp hmid
          have heq : (a₁ * b₁) * (a₂ * b₂) = a₁ * (b₁ * a₂ * b₂) := by simp only [mul_assoc]
          rw [heq, hmid0, mul_zero]
          exact by simpa only [mul_zero] using Set.mul_mem_mul I.zero_mem I.zero_mem
        interior_mem' := fun s₁ {x} s₂ hx ↦ by
          obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
          have hmid : s₁ * a * b ∈ ({0} : Set T) := by
            rw [← h0]
            exact mem_univ_mul_mul_univ_iff.mpr ⟨s₁, a, ha, b, rfl⟩
          have hmid0 : s₁ * a * b = 0 := Set.mem_singleton_iff.mp hmid
          have heq : s₁ * (a * b) * s₂ = (s₁ * a * b) * s₂ := by simp only [mul_assoc]
          rw [heq, hmid0, zero_mul]
          exact by simpa only [mul_zero] using Set.mul_mem_mul I.zero_mem I.zero_mem }
    have hI2_le : I2 ≤ I := fun _ hx ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
      exact mul_mem ha hb
    rcases hI.2 I2 hI2_le with hI20 | hI2_eq
    · exact hsq hI20
    · apply hI.1
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have hx2 : x ∈ (I : Set T) * (I : Set T) := by
          change x ∈ (I2 : Set T)
          rw [hI2_eq]
          exact hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx2
        have hb2 : b ∈ (I : Set T) * (I : Set T) := by
          change b ∈ (I2 : Set T)
          rw [hI2_eq]
          exact hb
        obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.mp hb2
        have hmem : a * (c * d) ∈ ({0} : Set T) := by
          rw [← h0, ← mul_assoc]
          exact mem_univ_mul_mul_univ_iff.mpr ⟨a, c, hc, d, rfl⟩
        exact hmem
      · rw [Set.mem_singleton_iff.mp hx]
        exact I.zero_mem
  exact ((isZeroMinimal_and_univ_mul_mul_univ_ne_zero_iff_forall_ne_zero_sandwich_eq I).mp
    ⟨hI, hSIS⟩).2

end InteriorIdeal
end ZeroMinimalTheorems

namespace ZeroTwoSemigroup

/-- In `ZeroTwoSemigroup`, the whole semigroup `⊤` is a $0$-minimal interior ideal. -/
theorem top_isZeroMinimal : (⊤ : InteriorIdeal ZeroTwoSemigroup).IsZeroMinimal := by
  refine ⟨fun h ↦ ?_, fun J _ ↦ ?_⟩
  · have hone : ZeroTwoSemigroup.one ∈ ({0} : Set ZeroTwoSemigroup) :=
      h ▸ InteriorIdeal.mem_top ZeroTwoSemigroup.one
    exact ZeroTwoSemigroup.noConfusion hone
  · by_cases hJ0 : (J : Set ZeroTwoSemigroup) = {0}
    · exact Or.inl hJ0
    · exact Or.inr (SetLike.coe_injective (isZeroInteriorSimple.2 J hJ0))

/-- On `ZeroTwoSemigroup`, the $0$-minimal interior ideal `⊤` fails $I = S a S$ for $a = 1 \ne 0$,
showing the necessity of $S I S \ne \{0\}$. -/
theorem not_forall_mem_top_ne_zero_sandwich_eq :
    ¬ ∀ a ∈ (⊤ : InteriorIdeal ZeroTwoSemigroup), a ≠ 0 →
        ((⊤ : InteriorIdeal ZeroTwoSemigroup) : Set ZeroTwoSemigroup) =
          Set.univ * ({a} : Set ZeroTwoSemigroup) * Set.univ := by
  intro h
  exact not_forall_ne_zero_sandwich_eq_top fun a ha ↦ (h a trivial ha).symm

end ZeroTwoSemigroup

/-- Three-element semigroup $\{z, u, a\}$ with zero $z$, identity $u$, and $a^2 = z$, showing that
$S I S \ne \{0\}$ in `isZeroMinimal_and_univ_mul_mul_univ_ne_zero_iff_forall_ne_zero_sandwich_eq` is
strictly weaker than $I^2 \ne \{0\}$. -/
inductive ZeroOneNilSemigroup : Type | z | u | a deriving DecidableEq

namespace ZeroOneNilSemigroup

instance instNonempty : Nonempty ZeroOneNilSemigroup := ⟨.z⟩
instance instZero : Zero ZeroOneNilSemigroup := ⟨.z⟩

/-- Multiplication on `ZeroOneNilSemigroup`: $u$ is identity, $z$ is zero, and $a^2 = z$. -/
def mul : ZeroOneNilSemigroup → ZeroOneNilSemigroup → ZeroOneNilSemigroup
  | .u, x => x
  | x, .u => x
  | _, _ => .z

instance instSemigroupWithZero : SemigroupWithZero ZeroOneNilSemigroup where
  mul := mul
  mul_assoc x y w := by cases x <;> cases y <;> cases w <;> rfl
  zero_mul x := by cases x <;> rfl
  mul_zero x := by cases x <;> rfl

/-- The $0$-minimal interior ideal $I = \{z, a\}$ of `ZeroOneNilSemigroup`, which has $I^2 = \{0\}$
yet satisfies $I = S x S$ for every non-zero $x \in I$. -/
def idealZA : InteriorIdeal ZeroOneNilSemigroup where
  carrier := {.z, .a}
  nonempty' := ⟨.z, Or.inl rfl⟩
  mul_mem' {x y} hx hy := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact Or.inl rfl
  interior_mem' s₁ {x} s₂ hx := by
    cases s₁ <;> rcases hx with rfl | rfl <;> cases s₂ <;>
      first | exact Or.inl rfl | exact Or.inr rfl

/-- The interior ideal `idealZA` satisfies `idealZA^2 = {0}`. -/
theorem idealZA_sq_eq_zero : (idealZA : Set ZeroOneNilSemigroup) * idealZA = {0} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_mul.mp hx
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> exact Set.mem_singleton_iff.mpr rfl
  · rw [Set.mem_singleton_iff.mp hx]
    exact Set.mem_mul.mpr ⟨.z, Or.inl rfl, .z, Or.inl rfl, rfl⟩

/-- Every non-zero element of `idealZA` generates `idealZA` as $S x S$. -/
theorem idealZA_forall_ne_zero_sandwich_eq :
    ∀ x ∈ idealZA, x ≠ 0 →
      (idealZA : Set ZeroOneNilSemigroup) = Set.univ * ({x} : Set _) * Set.univ := by
  intro x hx hx0
  rcases hx with rfl | rfl
  · exact (hx0 rfl).elim
  · ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · rcases hy with rfl | rfl
      · exact mem_univ_mul_singleton_mul_univ_iff.mpr ⟨.z, .z, rfl⟩
      · exact mem_univ_mul_singleton_mul_univ_iff.mpr ⟨.u, .u, rfl⟩
    · exact idealZA.univ_mul_mul_univ_subset
        (Set.mul_subset_mul_right (Set.mul_subset_mul_left (Set.singleton_subset_iff.mpr
          (Or.inr rfl))) hy)

/-- `idealZA` is a $0$-minimal interior ideal of `ZeroOneNilSemigroup`. -/
theorem idealZA_isZeroMinimal : idealZA.IsZeroMinimal :=
  ((InteriorIdeal.isZeroMinimal_and_univ_mul_mul_univ_ne_zero_iff_forall_ne_zero_sandwich_eq
    idealZA).mpr ⟨fun h ↦ by
      have ha : ZeroOneNilSemigroup.a ∈ ({0} : Set ZeroOneNilSemigroup) := h ▸ Or.inr rfl
      exact ZeroOneNilSemigroup.noConfusion (Set.mem_singleton_iff.mp ha),
      idealZA_forall_ne_zero_sandwich_eq⟩).1

end ZeroOneNilSemigroup

/-- Every proper interior ideal of $S$ is minimal if and only if any two distinct proper interior
ideals of $S$ are disjoint. -/
theorem forall_proper_isMinimal_iff_pairwise_disjoint :
    (∀ I : InteriorIdeal S, (I : Set S) ≠ Set.univ → I.IsMinimal) ↔
      ∀ A B : InteriorIdeal S, (A : Set S) ≠ Set.univ → (B : Set S) ≠ Set.univ →
        A ≠ B → (A : Set S) ∩ (B : Set S) = ∅ := by
  refine ⟨fun h A B hA hB hAB ↦ ?_, fun h I hI J hJI ↦ ?_⟩
  · have hABeq : A = B := by
      have h1 : A.inter B = A := h A hA (A.inter B) Set.inter_subset_left
      have h2 : A.inter B = B := h B hB (A.inter B) Set.inter_subset_right
      exact h1.symm.trans h2
    exact (hAB hABeq).elim
  · by_contra hne
    have hJ : (J : Set S) ≠ Set.univ := fun hJu ↦
      hI (Set.eq_univ_of_univ_subset (hJu ▸ hJI))
    have hdisj : (J : Set S) ∩ (I : Set S) = ∅ := h J I hJ hI hne
    obtain ⟨x, hx⟩ := InteriorIdeal.inter_nonempty J I
    exact Set.notMem_empty x (hdisj ▸ hx)

/-- In a semigroup with zero $T$, every proper non-zero interior ideal is $0$-minimal if and only if
the intersection of any two distinct proper non-zero interior ideals is $\{0\}$. -/
theorem forall_proper_isZeroMinimal_iff_pairwise_inter_eq_zero {T : Type*} [SemigroupWithZero T] :
    (∀ I : InteriorIdeal T, (I : Set T) ≠ {0} → (I : Set T) ≠ Set.univ → I.IsZeroMinimal) ↔
      ∀ A B : InteriorIdeal T, (A : Set T) ≠ {0} → (A : Set T) ≠ Set.univ →
        (B : Set T) ≠ {0} → (B : Set T) ≠ Set.univ → A ≠ B →
          (A : Set T) ∩ (B : Set T) = {0} := by
  refine ⟨fun h A B hA0 hAu hB0 hBu hAB ↦ ?_, fun h I hI0 hIu ↦ ⟨hI0, fun J hJI ↦ ?_⟩⟩
  · let C := A.inter B
    rcases (h A hA0 hAu).2 C Set.inter_subset_left with hC0 | hCA
    · exact hC0
    · have hABle : A ≤ B := by
        rw [← hCA]
        exact Set.inter_subset_right
      rcases (h B hB0 hBu).2 A hABle with hA0' | hABeq
      · exact (hA0 hA0').elim
      · exact (hAB hABeq).elim
  · by_cases hJ0 : (J : Set T) = {0}
    · exact Or.inl hJ0
    · by_cases hJI_eq : J = I
      · exact Or.inr hJI_eq
      · exfalso
        have hJu : (J : Set T) ≠ Set.univ := fun hJuniv ↦
          hIu (Set.eq_univ_of_univ_subset (hJuniv ▸ hJI))
        have hinter : (J : Set T) ∩ (I : Set T) = {0} := h J I hJ0 hJu hI0 hIu hJI_eq
        have hinter_eq : (J : Set T) ∩ (I : Set T) = (J : Set T) :=
          Set.inter_eq_left.mpr hJI
        exact hJ0 (hinter_eq.symm.trans hinter)

namespace Ex15Elem

instance instZero : Zero Ex15Elem := ⟨.a⟩

instance instSemigroupWithZero : SemigroupWithZero Ex15Elem where
  zero_mul x := by cases x <;> rfl
  mul_zero x := by cases x <;> rfl

/-- The interior ideal `idealAB` is non-zero. -/
theorem idealAB_ne_zero : (idealAB : Set Ex15Elem) ≠ {0} := fun h ↦ by
  have hb : Ex15Elem.b ∈ ({0} : Set Ex15Elem) := h ▸ Or.inr rfl
  exact Ex15Elem.noConfusion (Set.mem_singleton_iff.mp hb)

/-- The interior ideal `idealAB` is proper. -/
theorem idealAB_ne_univ : (idealAB : Set Ex15Elem) ≠ Set.univ := fun h ↦ by
  have hc : Ex15Elem.c ∈ (idealAB : Set Ex15Elem) := h.symm ▸ Set.mem_univ Ex15Elem.c
  rcases hc with h' | h' <;> exact Ex15Elem.noConfusion h'

/-- The interior ideal `idealAC` is non-zero. -/
theorem idealAC_ne_zero : (idealAC : Set Ex15Elem) ≠ {0} := fun h ↦ by
  have hc : Ex15Elem.c ∈ ({0} : Set Ex15Elem) := h ▸ Or.inr rfl
  exact Ex15Elem.noConfusion (Set.mem_singleton_iff.mp hc)

/-- The interior ideal `idealAC` is proper. -/
theorem idealAC_ne_univ : (idealAC : Set Ex15Elem) ≠ Set.univ := fun h ↦ by
  have hb : Ex15Elem.b ∈ (idealAC : Set Ex15Elem) := h.symm ▸ Set.mem_univ Ex15Elem.b
  rcases hb with h' | h' <;> exact Ex15Elem.noConfusion h'

/-- `idealAB` and `idealAC` are distinct interior ideals of `Ex15Elem`. -/
theorem idealAB_ne_idealAC : idealAB ≠ idealAC := fun h ↦ by
  have hc : Ex15Elem.c ∈ ({Ex15Elem.a, Ex15Elem.b} : Set Ex15Elem) := by
    change Ex15Elem.c ∈ (idealAB : Set Ex15Elem)
    rw [h]
    exact Or.inr rfl
  rcases hc with h' | h' <;> exact Ex15Elem.noConfusion h'

/-- `{a, b}` is a $0$-minimal interior ideal of `Ex15Elem`. -/
theorem idealAB_isZeroMinimal : idealAB.IsZeroMinimal := by
  refine ⟨idealAB_ne_zero, fun J hJ ↦ ?_⟩
  rcases interiorIdeal_eq_cases J with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    have hc : Ex15Elem.c ∈ ({Ex15Elem.a, Ex15Elem.b} : Set Ex15Elem) := hJ (Or.inr rfl)
    rcases hc with h' | h' <;> exact Ex15Elem.noConfusion h'
  · exact (idealAB_ne_univ (Set.eq_univ_of_univ_subset hJ)).elim

/-- `{a, c}` is a $0$-minimal interior ideal of `Ex15Elem`. -/
theorem idealAC_isZeroMinimal : idealAC.IsZeroMinimal := by
  refine ⟨idealAC_ne_zero, fun J hJ ↦ ?_⟩
  rcases interiorIdeal_eq_cases J with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exfalso
    have hb : Ex15Elem.b ∈ ({Ex15Elem.a, Ex15Elem.c} : Set Ex15Elem) := hJ (Or.inr rfl)
    rcases hb with h' | h' <;> exact Ex15Elem.noConfusion h'
  · exact Or.inr rfl
  · exact (idealAC_ne_univ (Set.eq_univ_of_univ_subset hJ)).elim

/-- Every proper non-zero interior ideal of `Ex15Elem` is $0$-minimal. -/
theorem forall_proper_isZeroMinimal :
    ∀ I : InteriorIdeal Ex15Elem, (I : Set Ex15Elem) ≠ {0} → (I : Set Ex15Elem) ≠ Set.univ →
      I.IsZeroMinimal := by
  intro I hI0 hIu
  rcases interiorIdeal_eq_cases I with rfl | rfl | rfl | rfl
  · exact (hI0 rfl).elim
  · exact idealAB_isZeroMinimal
  · exact idealAC_isZeroMinimal
  · exact (hIu rfl).elim

/-- The two distinct $0$-minimal interior ideals `{a, b}` and `{a, c}` of `Ex15Elem` intersect in
`{0}`. -/
theorem coe_idealAB_inter_idealAC :
    (idealAB : Set Ex15Elem) ∩ (idealAC : Set Ex15Elem) = {0} := by
  ext x
  cases x
  · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨Or.inl rfl, Or.inl rfl⟩⟩
  · exact ⟨fun ⟨_, h⟩ ↦ by rcases h with h' | h' <;> exact Ex15Elem.noConfusion h',
      fun h ↦ Ex15Elem.noConfusion h⟩
  · exact ⟨fun ⟨h, _⟩ ↦ by rcases h with h' | h' <;> exact Ex15Elem.noConfusion h',
      fun h ↦ Ex15Elem.noConfusion h⟩

/-- Distinct proper non-zero interior ideals of `Ex15Elem` intersect in `{0}`. -/
theorem pairwise_proper_inter_eq_zero :
    ∀ A B : InteriorIdeal Ex15Elem, (A : Set Ex15Elem) ≠ {0} → (A : Set Ex15Elem) ≠ Set.univ →
      (B : Set Ex15Elem) ≠ {0} → (B : Set Ex15Elem) ≠ Set.univ → A ≠ B →
        (A : Set Ex15Elem) ∩ (B : Set Ex15Elem) = {0} :=
  forall_proper_isZeroMinimal_iff_pairwise_inter_eq_zero.mp forall_proper_isZeroMinimal

end Ex15Elem

namespace InteriorIdeal

/-- An interior ideal $I$ is minimal if and only if $\mathrm{IN}(a) = \mathrm{IN}(b)$ for all
$a, b \in I$. -/
theorem isMinimal_iff_forall_principalInteriorIdeal_eq (I : InteriorIdeal S) :
    I.IsMinimal ↔ ∀ a ∈ I, ∀ b ∈ I, principalInteriorIdeal a = principalInteriorIdeal b := by
  refine ⟨fun hI a ha b hb ↦ ?_, fun h J hJI ↦ ?_⟩
  · have hEq := I.isMinimal_iff_forall_eq_principalInteriorIdeal.mp hI
    exact (hEq a ha).symm.trans (hEq b hb)
  · obtain ⟨x, hxJ⟩ := J.nonempty
    refine le_antisymm hJI fun y hyI ↦ ?_
    have hy_in : y ∈ principalInteriorIdeal y := self_mem_principalInteriorIdeal y
    rw [← h x (hJI hxJ) y hyI] at hy_in
    exact principalInteriorIdeal_le_iff.mpr hxJ hy_in

/-- An interior ideal $I$ of a semigroup with zero $T$ is $0$-minimal if and only if $I \ne \{0\}$
and $\mathrm{IN}(a) = \mathrm{IN}(b)$ for all non-zero $a, b \in I$. -/
theorem isZeroMinimal_iff_forall_ne_zero_principalInteriorIdeal_eq_pairs
    {T : Type*} [SemigroupWithZero T] (I : InteriorIdeal T) :
    I.IsZeroMinimal ↔
      (I : Set T) ≠ {0} ∧
        ∀ a ∈ I, a ≠ 0 → ∀ b ∈ I, b ≠ 0 →
          principalInteriorIdeal a = principalInteriorIdeal b := by
  refine ⟨fun hI ↦ ⟨hI.1, fun a ha ha0 b hb hb0 ↦ ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun J hJI ↦ ?_⟩⟩
  · have hEq := (isZeroMinimal_iff_forall_ne_zero_principalInteriorIdeal_eq I).mp hI
    exact (hEq.2 a ha ha0).symm.trans (hEq.2 b hb hb0)
  · by_cases hJ0 : (J : Set T) = {0}
    · exact Or.inl hJ0
    · obtain ⟨x, hxJ, hx0⟩ := exists_ne_zero_of_ne_singleton_zero hJ0
      refine Or.inr (le_antisymm hJI fun y hyI ↦ ?_)
      by_cases hy0 : y = 0
      · rw [hy0]
        exact J.zero_mem
      · have hy_in : y ∈ principalInteriorIdeal y := self_mem_principalInteriorIdeal y
        rw [← h x (hJI hxJ) hx0 y hyI hy0] at hy_in
        exact principalInteriorIdeal_le_iff.mpr hxJ hy_in

end InteriorIdeal
end MinimalCharacterizations

/-! ### 3. Green's Relations and the Interior Relation I -/

section GreenAndInteriorRel
variable {S : Type*} [Semigroup S]

/-- Green's $\mathcal{L}$-relation holds iff the bundled principal left ideals coincide. -/
theorem greenL_iff_principalLeftIdeal_eq {a b : S} :
    Semigroup.GreenL a b ↔ principalLeftIdeal a = principalLeftIdeal b := by
  rw [Semigroup.greenL_iff_leftPrincipalIdeal_eq,
    ← coe_principalLeftIdeal_eq_leftPrincipalIdeal a,
    ← coe_principalLeftIdeal_eq_leftPrincipalIdeal b, SetLike.coe_set_eq]

/-- Green's $\mathcal{R}$-relation holds iff the bundled principal right ideals coincide. -/
theorem greenR_iff_principalRightIdeal_eq {a b : S} :
    Semigroup.GreenR a b ↔ principalRightIdeal a = principalRightIdeal b := by
  rw [Semigroup.greenR_iff_rightPrincipalIdeal_eq,
    ← coe_principalRightIdeal_eq_rightPrincipalIdeal a,
    ← coe_principalRightIdeal_eq_rightPrincipalIdeal b, SetLike.coe_set_eq]

/-- Green's $\mathcal{J}$-relation holds iff the bundled principal two-sided ideals coincide. -/
theorem greenJ_iff_principalTwoSidedIdeal_eq {a b : S} :
    Semigroup.GreenJ a b ↔ principalTwoSidedIdeal a = principalTwoSidedIdeal b := by
  rw [Semigroup.greenJ_iff_twoSidedPrincipalIdeal_eq,
    ← coe_principalTwoSidedIdeal_eq_twoSidedPrincipalIdeal a,
    ← coe_principalTwoSidedIdeal_eq_twoSidedPrincipalIdeal b, SetLike.coe_set_eq]

/-- Green's $\mathcal{H}$-relation holds iff both $\mathcal{L}$ and $\mathcal{R}$ hold. -/
theorem greenH_iff_greenL_and_greenR {a b : S} :
    Semigroup.GreenH a b ↔ Semigroup.GreenL a b ∧ Semigroup.GreenR a b :=
  Semigroup.greenH_iff

/-- The relation $\mathcal{I}$ on $S$ defined by $a \mathrel{\mathcal{I}} b \iff
\mathrm{IN}(a) = \mathrm{IN}(b)$. -/
def InteriorRel (a b : S) : Prop :=
  principalInteriorIdeal a = principalInteriorIdeal b

lemma interiorRel_def (a b : S) :
    InteriorRel a b = (principalInteriorIdeal a = principalInteriorIdeal b) := rfl

@[simp, grind =] theorem interiorRel_iff {a b : S} :
    InteriorRel a b ↔ principalInteriorIdeal a = principalInteriorIdeal b := Iff.rfl

@[refl] theorem InteriorRel.refl (a : S) : InteriorRel a a := rfl

@[symm] theorem InteriorRel.symm {a b : S} (h : InteriorRel a b) : InteriorRel b a := Eq.symm h

theorem InteriorRel.trans {a b c : S} (hab : InteriorRel a b) (hbc : InteriorRel b c) :
    InteriorRel a c := Eq.trans hab hbc

/-- The relation `InteriorRel` is an equivalence relation on $S$. -/
theorem interiorRel_equivalence : Equivalence (InteriorRel (S := S)) :=
  ⟨InteriorRel.refl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- In every semigroup, $\mathcal{I} \subseteq \mathcal{J}$ (since $\mathrm{IN}(x) \subseteq
I(x)$). -/
theorem InteriorRel.greenJ {a b : S} (h : InteriorRel a b) : Semigroup.GreenJ a b := by
  rw [greenJ_iff_principalTwoSidedIdeal_eq]
  have ha : a ∈ principalTwoSidedIdeal b :=
    principalInteriorIdeal_le_principalTwoSidedIdeal b
      (h ▸ self_mem_principalInteriorIdeal a)
  have hb : b ∈ principalTwoSidedIdeal a :=
    principalInteriorIdeal_le_principalTwoSidedIdeal a
      (h.symm ▸ self_mem_principalInteriorIdeal b)
  exact le_antisymm (principalTwoSidedIdeal_le_iff.mpr ha)
    (principalTwoSidedIdeal_le_iff.mpr hb)

/-- A subset $C \subseteq S$ is an *$\mathcal{I}$-class* if it is an equivalence class of
`InteriorRel`. -/
def IsInteriorClass (C : Set S) : Prop := ∃ a : S, C = {x : S | InteriorRel a x}

lemma isInteriorClass_def (C : Set S) :
    IsInteriorClass C = ∃ a : S, C = {x : S | InteriorRel a x} := rfl

theorem isInteriorClass_iff {C : Set S} :
    IsInteriorClass C ↔ ∃ a : S, C = {x : S | InteriorRel a x} := Iff.rfl

/-- A subset $C \subseteq S$ is a *$\mathcal{J}$-class* if it is an equivalence class of
`Semigroup.GreenJ`. -/
def IsGreenJClass (C : Set S) : Prop := ∃ a : S, C = {x : S | Semigroup.GreenJ a x}

lemma isGreenJClass_def (C : Set S) :
    IsGreenJClass C = ∃ a : S, C = {x : S | Semigroup.GreenJ a x} := rfl

theorem isGreenJClass_iff {C : Set S} :
    IsGreenJClass C ↔ ∃ a : S, C = {x : S | Semigroup.GreenJ a x} := Iff.rfl

end GreenAndInteriorRel

/-- Five-element semigroup $\{z, e, g, a, b\}$ where $\{e, g\} \cong \mathbb{Z}/2\mathbb{Z}$ acts
on $\{a, b\}$ on the left and all products with $z$ or with left factor $a, b$ equal $z$. -/
inductive ExJNotISemigroup : Type | z | e | g | a | b deriving DecidableEq

namespace ExJNotISemigroup

instance instNonempty : Nonempty ExJNotISemigroup := ⟨.z⟩

/-- Associative multiplication on `ExJNotISemigroup`. -/
def mul : ExJNotISemigroup → ExJNotISemigroup → ExJNotISemigroup
  | .e, .e => .e
  | .e, .g => .g
  | .g, .e => .g
  | .g, .g => .e
  | .e, .a => .a
  | .e, .b => .b
  | .g, .a => .b
  | .g, .b => .a
  | _, _ => .z

instance instSemigroup : Semigroup ExJNotISemigroup where
  mul := mul
  mul_assoc x y w := by cases x <;> cases y <;> cases w <;> rfl

/-- In `ExJNotISemigroup`, $a$ and $b$ are $\mathcal{J}$-related since $g a = b$ and $g b = a$. -/
theorem greenJ_a_b : Semigroup.GreenJ ExJNotISemigroup.a .b := by
  refine ⟨⟨(ExJNotISemigroup.g : ExJNotISemigroup), 1, ?_⟩,
    ⟨(ExJNotISemigroup.g : ExJNotISemigroup), 1, ?_⟩⟩
  · rw [mul_one, ← WithOne.coe_mul]
    rfl
  · rw [mul_one, ← WithOne.coe_mul]
    rfl

/-- In `ExJNotISemigroup`, $a$ and $b$ are not $\mathcal{I}$-related since
$\mathrm{IN}(a) = \{a, z\} \ne \mathrm{IN}(b)$. -/
theorem not_interiorRel_a_b : ¬ InteriorRel ExJNotISemigroup.a .b := by
  intro h
  have hb : ExJNotISemigroup.b ∈ principalInteriorIdeal ExJNotISemigroup.a := by
    rw [interiorRel_iff.mp h]
    exact self_mem_principalInteriorIdeal ExJNotISemigroup.b
  rcases mem_principalInteriorIdeal.mp hb with hba | hba2 | ⟨s₁, s₂, hs⟩
  · exact ExJNotISemigroup.noConfusion hba
  · exact ExJNotISemigroup.noConfusion hba2
  · have hzero : s₁ * ExJNotISemigroup.a * s₂ = .z := by cases s₁ <;> cases s₂ <;> rfl
    exact ExJNotISemigroup.noConfusion (hzero.symm.trans hs)

/-- Refutation of $\mathcal{J} \subseteq \mathcal{I}$ in general semigroups. -/
theorem not_forall_greenJ_imp_interiorRel :
    ¬ ∀ x y : ExJNotISemigroup, Semigroup.GreenJ x y → InteriorRel x y :=
  fun h ↦ not_interiorRel_a_b (h .a .b greenJ_a_b)

end ExJNotISemigroup

/-! ### 4. Minimal Interior Ideals, I-Classes, and J-Classes -/

section ClassesAndRegular
variable {S : Type*} [Semigroup S]

namespace InteriorIdeal

/-- An interior ideal $I$ of a semigroup $S$ is minimal if and only if $I$ is an
$\mathcal{I}$-class. -/
theorem isMinimal_iff_isInteriorClass (I : InteriorIdeal S) :
    I.IsMinimal ↔ IsInteriorClass (I : Set S) := by
  refine ⟨fun hI ↦ ?_, fun ⟨a, hC⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := I.nonempty
    refine ⟨a, Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
    · exact I.isMinimal_iff_forall_principalInteriorIdeal_eq.mp hI a ha x hx
    · have hmem : x ∈ principalInteriorIdeal x := self_mem_principalInteriorIdeal x
      rw [← interiorRel_iff.mp hx] at hmem
      exact principalInteriorIdeal_le_iff.mpr ha hmem
  · refine I.isMinimal_iff_forall_principalInteriorIdeal_eq.mpr fun x hx y hy ↦ ?_
    have hax : InteriorRel a x := by
      have hx' : x ∈ (I : Set S) := hx
      rwa [hC] at hx'
    have hay : InteriorRel a y := by
      have hy' : y ∈ (I : Set S) := hy
      rwa [hC] at hy'
    exact hax.symm.trans hay

/-- An interior ideal $I$ of a semigroup with zero $T$ is $0$-minimal if and only if $I \ne \{0\}$
and $I \setminus \{0\}$ is an $\mathcal{I}$-class. -/
theorem isZeroMinimal_iff_sdiff_zero_isInteriorClass {T : Type*} [SemigroupWithZero T]
    (I : InteriorIdeal T) :
    I.IsZeroMinimal ↔ (I : Set T) ≠ {0} ∧ IsInteriorClass ((I : Set T) \ {0}) := by
  refine ⟨fun hI ↦ ⟨hI.1, ?_⟩, fun ⟨hne, c, hC⟩ ↦ ?_⟩
  · obtain ⟨a, ha, ha0⟩ := hI.exists_ne_zero
    refine ⟨a, Set.Subset.antisymm (fun x ⟨hxI, hx0⟩ ↦ ?_) (fun x hx ↦ ?_)⟩
    · exact (isZeroMinimal_iff_forall_ne_zero_principalInteriorIdeal_eq_pairs I).mp hI
        |>.2 a ha ha0 x hxI hx0
    · have hmem : x ∈ principalInteriorIdeal x := self_mem_principalInteriorIdeal x
      rw [← interiorRel_iff.mp hx] at hmem
      refine ⟨principalInteriorIdeal_le_iff.mpr ha hmem, fun hx0 ↦ ?_⟩
      have ha_zero : a ∈ principalInteriorIdeal (0 : T) := by
        rw [← hx0, ← interiorRel_iff.mp hx]
        exact self_mem_principalInteriorIdeal a
      have ha0' : a ∈ ({0} : Set T) := coe_principalInteriorIdeal_zero (S := T) ▸ ha_zero
      exact ha0 (Set.mem_singleton_iff.mp ha0')
  · refine (isZeroMinimal_iff_forall_ne_zero_principalInteriorIdeal_eq_pairs I).mpr
      ⟨hne, fun a ha ha0 b hb hb0 ↦ ?_⟩
    have hca : InteriorRel c a := by
      have ha' : a ∈ (I : Set T) \ {0} := ⟨ha, ha0⟩
      rwa [hC] at ha'
    have hcb : InteriorRel c b := by
      have hb' : b ∈ (I : Set T) \ {0} := ⟨hb, hb0⟩
      rwa [hC] at hb'
    exact hca.symm.trans hcb

/-- A $0$-minimal interior ideal $I$ cannot itself be an $\mathcal{I}$-class (since $0 \in I$). -/
theorem IsZeroMinimal.not_isInteriorClass {T : Type*} [SemigroupWithZero T]
    {I : InteriorIdeal T} (hI : I.IsZeroMinimal) : ¬ IsInteriorClass (I : Set T) := by
  rintro ⟨c, hC⟩
  have hc0 : InteriorRel c 0 := by
    have h0 : (0 : T) ∈ (I : Set T) := I.zero_mem
    rwa [hC] at h0
  obtain ⟨a, ha, ha0⟩ := hI.exists_ne_zero
  have hca : InteriorRel c a := by
    have ha' : a ∈ (I : Set T) := ha
    rwa [hC] at ha'
  have ha_zero : a ∈ principalInteriorIdeal (0 : T) := by
    rw [← interiorRel_iff.mp hc0, interiorRel_iff.mp hca]
    exact self_mem_principalInteriorIdeal a
  have ha0' : a ∈ ({0} : Set T) := coe_principalInteriorIdeal_zero (S := T) ▸ ha_zero
  exact ha0 (Set.mem_singleton_iff.mp ha0')

end InteriorIdeal

/-- In a regular semigroup $S$, the principal two-sided ideal and principal interior ideal
generated by $a$ coincide. -/
theorem IsRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal (hS : Semigroup.IsRegular S)
    (a : S) :
    (principalTwoSidedIdeal a : Set S) = principalInteriorIdeal a := by
  refine Set.Subset.antisymm ?_ (principalInteriorIdeal_le_principalTwoSidedIdeal a)
  exact principalTwoSidedIdeal_le_iff.mpr
    (show a ∈ (principalInteriorIdeal a).toTwoSidedIdealOfIsRegular hS from
      self_mem_principalInteriorIdeal a)

/-- In a regular semigroup $S$, Green's $\mathcal{J}$-relation coincides with $\mathcal{I}$. -/
theorem IsRegular.greenJ_iff_interiorRel (hS : Semigroup.IsRegular S) (a b : S) :
    Semigroup.GreenJ a b ↔ InteriorRel a b := by
  rw [greenJ_iff_principalTwoSidedIdeal_eq, interiorRel_iff]
  constructor <;> intro h
  · exact SetLike.coe_injective
      ((IsRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal hS a).symm.trans
        ((congrArg SetLike.coe h).trans
          (IsRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal hS b)))
  · exact SetLike.coe_injective
      ((IsRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal hS a).trans
        ((congrArg SetLike.coe h).trans
          (IsRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal hS b).symm))

/-- In an intra-regular semigroup $S$, the principal two-sided ideal and principal interior ideal
generated by $a$ coincide. -/
theorem IsIntraRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal (hS : IsIntraRegular S)
    (a : S) :
    (principalTwoSidedIdeal a : Set S) = principalInteriorIdeal a := by
  refine Set.Subset.antisymm ?_ (principalInteriorIdeal_le_principalTwoSidedIdeal a)
  exact principalTwoSidedIdeal_le_iff.mpr
    (show a ∈ (principalInteriorIdeal a).toTwoSidedIdealOfIsIntraRegular hS from
      self_mem_principalInteriorIdeal a)

/-- In an intra-regular semigroup $S$, Green's $\mathcal{J}$-relation coincides with
$\mathcal{I}$. -/
theorem IsIntraRegular.greenJ_iff_interiorRel (hS : IsIntraRegular S) (a b : S) :
    Semigroup.GreenJ a b ↔ InteriorRel a b := by
  rw [greenJ_iff_principalTwoSidedIdeal_eq, interiorRel_iff]
  constructor <;> intro h
  · exact SetLike.coe_injective
      ((IsIntraRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal hS a).symm.trans
        ((congrArg SetLike.coe h).trans
          (IsIntraRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal hS b)))
  · exact SetLike.coe_injective
      ((IsIntraRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal hS a).trans
        ((congrArg SetLike.coe h).trans
          (IsIntraRegular.principalTwoSidedIdeal_eq_principalInteriorIdeal hS b).symm))

/-- In a regular semigroup $S$, a subset is an $\mathcal{I}$-class iff it is a
$\mathcal{J}$-class. -/
theorem isInteriorClass_iff_isGreenJClass_of_isRegular (hS : Semigroup.IsRegular S) (C : Set S) :
    IsInteriorClass C ↔ IsGreenJClass C :=
  exists_congr fun a ↦ by
    simp only [Set.ext_iff, Set.mem_ofPred_eq, IsRegular.greenJ_iff_interiorRel hS a]

/-- In an intra-regular semigroup $S$, a subset is an $\mathcal{I}$-class iff it is a
$\mathcal{J}$-class. -/
theorem isInteriorClass_iff_isGreenJClass_of_isIntraRegular (hS : IsIntraRegular S) (C : Set S) :
    IsInteriorClass C ↔ IsGreenJClass C :=
  exists_congr fun a ↦ by
    simp only [Set.ext_iff, Set.mem_ofPred_eq, IsIntraRegular.greenJ_iff_interiorRel hS a]

/-- In a regular semigroup $S$, an interior ideal $I$ is minimal if and only if it is a
$\mathcal{J}$-class. -/
theorem isMinimal_iff_isGreenJClass_of_isRegular (hS : Semigroup.IsRegular S)
    (I : InteriorIdeal S) :
    I.IsMinimal ↔ IsGreenJClass (I : Set S) :=
  I.isMinimal_iff_isInteriorClass.trans (isInteriorClass_iff_isGreenJClass_of_isRegular hS I)

/-- In an intra-regular semigroup $S$, an interior ideal $I$ is minimal if and only if it is a
$\mathcal{J}$-class. -/
theorem isMinimal_iff_isGreenJClass_of_isIntraRegular (hS : IsIntraRegular S)
    (I : InteriorIdeal S) :
    I.IsMinimal ↔ IsGreenJClass (I : Set S) :=
  I.isMinimal_iff_isInteriorClass.trans (isInteriorClass_iff_isGreenJClass_of_isIntraRegular hS I)

/-- In a regular semigroup with zero $T$, an interior ideal $I$ is $0$-minimal if and only if
$I \ne \{0\}$ and $I \setminus \{0\}$ is a $\mathcal{J}$-class. -/
theorem isZeroMinimal_iff_sdiff_zero_isGreenJClass_of_isRegular {T : Type*} [SemigroupWithZero T]
    (hT : Semigroup.IsRegular T) (I : InteriorIdeal T) :
    I.IsZeroMinimal ↔ (I : Set T) ≠ {0} ∧ IsGreenJClass ((I : Set T) \ {0}) :=
  I.isZeroMinimal_iff_sdiff_zero_isInteriorClass.trans
    (and_congr_right fun _ ↦ (isInteriorClass_iff_isGreenJClass_of_isRegular hT _))

end ClassesAndRegular

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

section LeftZeroProdPerm3

/-- Product semigroup `(LeftZeroSemigroup Bool) × Equiv.Perm (Fin 3)`. -/
abbrev LZPerm3 := Semigroup.LeftZeroSemigroup Bool × Equiv.Perm (Fin 3)

/-- `LeftZeroSemigroup Bool × Equiv.Perm (Fin 3)` is non-commutative. -/
theorem leftZeroProdPerm3_not_comm :
    ¬ ∀ x y : LZPerm3, x * y = y * x := by
  intro h
  have h1 := congrArg (fun p : LZPerm3 ↦ p.1.val) (h (⟨true⟩, 1) (⟨false⟩, 1))
  exact Bool.noConfusion h1

/-- `LeftZeroSemigroup Bool × Equiv.Perm (Fin 3)` is regular. -/
theorem leftZeroProdPerm3_isRegular : Semigroup.IsRegular LZPerm3 := fun ⟨b, σ⟩ ↦
  ⟨(b, σ⁻¹), Prod.ext (Semigroup.LeftZeroSemigroup.mul_eq _ _) (by simp)⟩

/-- `LeftZeroSemigroup Bool × Equiv.Perm (Fin 3)` is intra-regular. -/
theorem leftZeroProdPerm3_isIntraRegular : IsIntraRegular LZPerm3 := fun ⟨b, σ⟩ ↦
  ⟨(b, σ⁻¹), (b, 1), Prod.ext rfl (by simp)⟩

/-- `LeftZeroSemigroup Bool × Equiv.Perm (Fin 3)` is interior-simple. -/
theorem leftZeroProdPerm3_isInteriorSimple : IsInteriorSimple LZPerm3 := fun I ↦ by
  obtain ⟨⟨b₀, σ₀⟩, hmem⟩ := I.nonempty
  refine Set.eq_univ_iff_forall.mpr fun ⟨b, σ⟩ ↦ ?_
  have heq : ((⟨b.val⟩, σ * σ₀⁻¹) : LZPerm3) * (b₀, σ₀) * (b₀, 1) = (b, σ) :=
    Prod.ext rfl (by simp)
  rw [← heq]
  exact I.interior_mem (⟨b.val⟩, σ * σ₀⁻¹) (b₀, 1) hmem

/-- In `LeftZeroSemigroup Bool × Equiv.Perm (Fin 3)`, `⊤` is a minimal interior ideal. -/
theorem leftZeroProdPerm3_top_isMinimal :
    (⊤ : InteriorIdeal LZPerm3).IsMinimal := fun J _ ↦
  SetLike.coe_injective (leftZeroProdPerm3_isInteriorSimple J)

/-- In `LeftZeroSemigroup Bool × Equiv.Perm (Fin 3)`, `⊤` is an $\mathcal{I}$-class. -/
theorem leftZeroProdPerm3_top_isInteriorClass :
    IsInteriorClass ((⊤ : InteriorIdeal LZPerm3) : Set LZPerm3) :=
  (InteriorIdeal.isMinimal_iff_isInteriorClass ⊤).mp leftZeroProdPerm3_top_isMinimal

/-- In `LeftZeroSemigroup Bool × Equiv.Perm (Fin 3)`, `⊤` is a $\mathcal{J}$-class. -/
theorem leftZeroProdPerm3_top_isGreenJClass :
    IsGreenJClass ((⊤ : InteriorIdeal LZPerm3) : Set LZPerm3) :=
  (isMinimal_iff_isGreenJClass_of_isRegular leftZeroProdPerm3_isRegular ⊤).mp
    leftZeroProdPerm3_top_isMinimal

/-- Every two elements of `LeftZeroSemigroup Bool × Equiv.Perm (Fin 3)` are
$\mathcal{I}$-related. -/
theorem leftZeroProdPerm3_forall_interiorRel (x y : LZPerm3) : InteriorRel x y :=
  (InteriorIdeal.isMinimal_iff_forall_principalInteriorIdeal_eq ⊤).mp
    leftZeroProdPerm3_top_isMinimal x trivial y trivial

/-- Every two elements of `LeftZeroSemigroup Bool × Equiv.Perm (Fin 3)` are
$\mathcal{J}$-related. -/
theorem leftZeroProdPerm3_forall_greenJ (x y : LZPerm3) : Semigroup.GreenJ x y :=
  (IsRegular.greenJ_iff_interiorRel leftZeroProdPerm3_isRegular x y).mpr
    (leftZeroProdPerm3_forall_interiorRel x y)

end LeftZeroProdPerm3

/-- Two-element meet-semilattice $\{ff, tt\}$ with $ff \cdot x = x \cdot ff = ff$ and
$tt \cdot tt = tt$. -/
inductive AndBool : Type | ff | tt deriving DecidableEq

namespace AndBool

instance instNonempty : Nonempty AndBool := ⟨.ff⟩

/-- Semilattice multiplication on `AndBool`. -/
def mul : AndBool → AndBool → AndBool
  | .tt, .tt => .tt
  | _, _ => .ff

instance instSemigroup : Semigroup AndBool where
  mul := mul
  mul_assoc x y w := by cases x <;> cases y <;> cases w <;> rfl

@[simp] theorem mul_ff (x : AndBool) : x * .ff = .ff := by cases x <;> rfl
@[simp] theorem ff_mul (x : AndBool) : .ff * x = .ff := by cases x <;> rfl
@[simp] theorem mul_tt (x : AndBool) : x * .tt = x := by cases x <;> rfl
@[simp] theorem tt_mul (x : AndBool) : .tt * x = x := by cases x <;> rfl
@[simp] theorem mul_self (x : AndBool) : x * x = x := by cases x <;> rfl

end AndBool

section AndBoolProdPerm3

/-- Product semigroup `AndBool × Equiv.Perm (Fin 3)`. -/
abbrev ABPerm3 := AndBool × Equiv.Perm (Fin 3)

/-- `AndBool × Equiv.Perm (Fin 3)` is non-commutative. -/
theorem andBoolProdPerm3_not_comm : ¬ ∀ x y : ABPerm3, x * y = y * x := by
  intro h
  have h1 := congrArg (fun p : ABPerm3 ↦ p.2 0)
    (h (.tt, Equiv.swap 0 1) (.tt, Equiv.swap 1 2))
  exact absurd h1 (by decide)

/-- `AndBool × Equiv.Perm (Fin 3)` is regular. -/
theorem andBoolProdPerm3_isRegular : Semigroup.IsRegular ABPerm3 := fun ⟨b, σ⟩ ↦
  ⟨(b, σ⁻¹), Prod.ext (by simp) (by simp)⟩

/-- `AndBool × Equiv.Perm (Fin 3)` is intra-regular. -/
theorem andBoolProdPerm3_isIntraRegular : IsIntraRegular ABPerm3 := fun ⟨b, σ⟩ ↦
  ⟨(b, σ⁻¹), (b, 1), Prod.ext (by simp) (by simp)⟩

/-- The proper interior ideal $\{ff\} \times S_3$ of `AndBool × Equiv.Perm (Fin 3)`. -/
def andBoolProdPerm3IdealFalse : InteriorIdeal ABPerm3 where
  carrier := {p : ABPerm3 | p.1 = .ff}
  nonempty' := ⟨(.ff, 1), rfl⟩
  mul_mem' {_ _} hx hy := by
    change _ * _ = AndBool.ff
    rw [hx, hy, AndBool.mul_ff]
  interior_mem' s₁ {x} s₂ hx := by
    change s₁.1 * x.1 * s₂.1 = AndBool.ff
    rw [hx, AndBool.mul_ff, AndBool.ff_mul]

@[simp, norm_cast] theorem coe_andBoolProdPerm3IdealFalse :
    (andBoolProdPerm3IdealFalse : Set ABPerm3) = {p : ABPerm3 | p.1 = .ff} := rfl

@[simp, grind =] theorem mem_andBoolProdPerm3IdealFalse {p : ABPerm3} :
    p ∈ andBoolProdPerm3IdealFalse ↔ p.1 = .ff := Iff.rfl

/-- `andBoolProdPerm3IdealFalse` is a proper interior ideal of `AndBool × Equiv.Perm (Fin 3)`. -/
theorem andBoolProdPerm3IdealFalse_ne_univ :
    (andBoolProdPerm3IdealFalse : Set ABPerm3) ≠ Set.univ := by
  intro h
  have hmem : (AndBool.tt, (1 : Equiv.Perm (Fin 3))) ∈
      (andBoolProdPerm3IdealFalse : Set ABPerm3) := by
    rw [h]
    trivial
  exact AndBool.noConfusion hmem

/-- `andBoolProdPerm3IdealFalse` is contained in every interior ideal of
`AndBool × Equiv.Perm (Fin 3)`. -/
theorem andBoolProdPerm3IdealFalse_le (J : InteriorIdeal ABPerm3) :
    andBoolProdPerm3IdealFalse ≤ J := by
  intro ⟨b, τ⟩ hb
  have hb' : b = .ff := hb
  subst hb'
  obtain ⟨⟨c, σ⟩, hmem⟩ := J.nonempty
  have heq : (.ff, τ * σ⁻¹) * (c, σ) * (.ff, 1) = (AndBool.ff, τ) :=
    Prod.ext (by simp) (by simp)
  rw [← heq]
  exact J.interior_mem (.ff, τ * σ⁻¹) (.ff, 1) hmem

/-- Every interior ideal of `AndBool × Equiv.Perm (Fin 3)` is either `andBoolProdPerm3IdealFalse`
or `⊤`. -/
theorem andBoolProdPerm3Ideal_eq_cases (J : InteriorIdeal ABPerm3) :
    J = andBoolProdPerm3IdealFalse ∨ J = ⊤ := by
  by_cases htop : ∃ σ : Equiv.Perm (Fin 3), (AndBool.tt, σ) ∈ J
  · obtain ⟨σ, hσ⟩ := htop
    refine Or.inr (SetLike.coe_injective (Set.eq_univ_iff_forall.mpr fun ⟨b, τ⟩ ↦ ?_))
    cases b
    · exact andBoolProdPerm3IdealFalse_le J rfl
    · have heq : (AndBool.tt, τ * σ⁻¹) * (AndBool.tt, σ) * (.tt, 1) = (AndBool.tt, τ) :=
        Prod.ext rfl (by simp)
      rw [← heq]
      exact J.interior_mem (.tt, τ * σ⁻¹) (.tt, 1) hσ
  · refine Or.inl (le_antisymm (fun ⟨b, τ⟩ hb ↦ ?_) (andBoolProdPerm3IdealFalse_le J))
    cases b
    · rfl
    · exact (htop ⟨τ, hb⟩).elim

/-- `andBoolProdPerm3IdealFalse` is a minimal interior ideal. -/
theorem andBoolProdPerm3IdealFalse_isMinimal : andBoolProdPerm3IdealFalse.IsMinimal :=
  fun J hJ ↦ le_antisymm hJ (andBoolProdPerm3IdealFalse_le J)

/-- `andBoolProdPerm3IdealFalse` is strongly prime. -/
theorem andBoolProdPerm3IdealFalse_isStronglyPrime :
    andBoolProdPerm3IdealFalse.IsStronglyPrime := by
  intro I₁ I₂ hsub
  rcases andBoolProdPerm3Ideal_eq_cases I₁ with rfl | rfl
  · exact Or.inl le_rfl
  · rcases andBoolProdPerm3Ideal_eq_cases I₂ with rfl | rfl
    · exact Or.inr le_rfl
    · exfalso
      have hmem : (AndBool.tt, (1 : Equiv.Perm (Fin 3))) ∈
          (((⊤ : InteriorIdeal ABPerm3) : Set ABPerm3) *
            ((⊤ : InteriorIdeal ABPerm3) : Set ABPerm3)) ∩
          (((⊤ : InteriorIdeal ABPerm3) : Set ABPerm3) *
            ((⊤ : InteriorIdeal ABPerm3) : Set ABPerm3)) :=
        ⟨Set.mem_mul.mpr ⟨(.tt, 1), trivial, (.tt, 1), trivial, by simp⟩,
         Set.mem_mul.mpr ⟨(.tt, 1), trivial, (.tt, 1), trivial, by simp⟩⟩
      exact AndBool.noConfusion (hsub hmem)

/-- `andBoolProdPerm3IdealFalse` is prime. -/
theorem andBoolProdPerm3IdealFalse_isPrime : andBoolProdPerm3IdealFalse.IsPrime :=
  andBoolProdPerm3IdealFalse_isStronglyPrime.isPrime

/-- `andBoolProdPerm3IdealFalse` is strongly irreducible. -/
theorem andBoolProdPerm3IdealFalse_isStronglyIrreducible :
    andBoolProdPerm3IdealFalse.IsStronglyIrreducible := by
  intro I₁ I₂ hsub
  rcases andBoolProdPerm3Ideal_eq_cases I₁ with rfl | rfl
  · exact Or.inl le_rfl
  · rcases andBoolProdPerm3Ideal_eq_cases I₂ with rfl | rfl
    · exact Or.inr le_rfl
    · exfalso
      have hmem : (AndBool.tt, (1 : Equiv.Perm (Fin 3))) ∈
          ((⊤ : InteriorIdeal ABPerm3) : Set ABPerm3) ∩
            ((⊤ : InteriorIdeal ABPerm3) : Set ABPerm3) := ⟨trivial, trivial⟩
      exact AndBool.noConfusion (hsub hmem)

/-- `andBoolProdPerm3IdealFalse` is irreducible. -/
theorem andBoolProdPerm3IdealFalse_isIrreducible :
    andBoolProdPerm3IdealFalse.IsIrreducible :=
  andBoolProdPerm3IdealFalse_isStronglyIrreducible.isIrreducible

/-- `andBoolProdPerm3IdealFalse` is an $\mathcal{I}$-class. -/
theorem andBoolProdPerm3IdealFalse_isInteriorClass :
    IsInteriorClass (andBoolProdPerm3IdealFalse : Set ABPerm3) :=
  andBoolProdPerm3IdealFalse.isMinimal_iff_isInteriorClass.mp andBoolProdPerm3IdealFalse_isMinimal

/-- `andBoolProdPerm3IdealFalse` is a $\mathcal{J}$-class. -/
theorem andBoolProdPerm3IdealFalse_isGreenJClass :
    IsGreenJClass (andBoolProdPerm3IdealFalse : Set ABPerm3) :=
  (isMinimal_iff_isGreenJClass_of_isRegular andBoolProdPerm3_isRegular
    andBoolProdPerm3IdealFalse).mp andBoolProdPerm3IdealFalse_isMinimal

/-- The intersection of all interior ideals of `AndBool × Equiv.Perm (Fin 3)` is non-empty. -/
theorem andBoolProdPerm3_iInter_interiorIdeal_nonempty :
    (⋂ I : InteriorIdeal ABPerm3, (I : Set ABPerm3)).Nonempty :=
  ⟨(.ff, 1), Set.mem_iInter.mpr fun I ↦ andBoolProdPerm3IdealFalse_le I rfl⟩

end AndBoolProdPerm3
end NonVacuityWitnesses

end Papers.arxiv_2202_08484
