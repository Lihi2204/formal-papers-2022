module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Primitive ideals and
   Jacobson's structure spaces of noncommutative semigroups", arXiv:2209.12507,
   https://arxiv.org/abs/2209.12507. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12507.Defs
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Primitive and Prime Ideals of Noncommutative Semigroups

This module formalizes Section 1 of Amartya Goswami, *Primitive ideals and Jacobson's structure
spaces of noncommutative semigroups* (`arXiv:2209.12507`), together with the algebraic existence
results needed for Section 2 (primitivity of completely prime ideals, primitivity of the unique
maximal proper two-sided ideal of a monoid via `MonoidAlgebra (ZMod 2) S`, and pullback of
primitive ideals along surjective semigroup homomorphisms).

## Main declarations

- `Papers.arxiv_2209_12507.annihilator_isTwoSidedIdeal`
- `Papers.arxiv_2209_12507.ideal_mul_subset_inter`
- `Papers.arxiv_2209_12507.isPrimeIdeal_iff_mul_univ_mul`
- `Papers.arxiv_2209_12507.IsPrimitiveIdeal.isPrimeIdeal`
- `Papers.arxiv_2209_12507.isPrimitiveIdeal_of_completelyPrime`
- `Papers.arxiv_2209_12507.isPrimitiveIdeal_iff_isPrimeIdeal_of_commSemigroup`
- `Papers.arxiv_2209_12507.greatestProperIdeal`
- `Papers.arxiv_2209_12507.isPrimitiveIdeal_greatestProperIdeal`
- `Papers.arxiv_2209_12507.IsPrimitiveIdeal.preimage_of_surjective`

## Source correspondence

- `main.tex` (`arXiv:2209.12507`), Section 1:
  - Lemma (lines 108–114): `annihilator_isTwoSidedIdeal`,
    `annihilator_nonempty_iff`
  - Lemma `\label{dint}` (lines 123–124): `ideal_mul_subset_inter`
  - Proposition `\label{alpri}` (lines 129–136): `isPrimeIdeal_iff_mul_univ_mul`,
    `isPrimeIdeal_iff_forall_mul_mul`
  - Proposition `\label{prtpr}` (lines 140–148): `IsPrimitiveIdeal.isPrimeIdeal`

## Formalization Notes

- Lemma (lines 108–114) asserts that $\mathrm{Ann}_S(M)$ is a (nonempty) ideal of $S$; in general
  $\mathrm{Ann}_S(M)$ is always a possibly empty two-sided ideal (`annihilator_isTwoSidedIdeal`),
  and is empty when $S$ acts faithfully without annihilating elements. See
  `Papers/arxiv_2209_12507/Counterexamples.lean` and `README.md#formalization-notes`.
- The proof of Proposition `\label{prtpr}` (line 145) asserts that simplicity of $M$ yields a
  single element $s \in S$ with $s(bm') = m$, whereas in a semigroup module only an additive
  combination $\sum \pm s_i (bm') = m$ holds (`smul_closure_eq_top_of_simple`); the proposition
  itself holds unconditionally and is proved here using additivity of $a \cdot (-)$.
-/

public section

universe u v

namespace Papers.arxiv_2209_12507

open Set
open scoped Pointwise

/-! ### 1. Section 1: Annihilators, Products of Ideals, Prime and Primitive Ideals -/

section SectionOne

variable {S : Type u} [Semigroup S]

/-- The annihilator $\mathrm{Ann}_S(M)$ of any left $S$-module $M$ is a (possibly empty)
two-sided ideal of $S$. -/
theorem annihilator_isTwoSidedIdeal {M : Type v} [AddCommGroup M] [DistribSemigroupAction S M] :
    Semigroup.IsTwoSidedIdeal (annihilator S M : Set S) :=
  (annihilator S M).isTwoSidedIdeal

/-- The annihilator $\mathrm{Ann}_S(M)$ is nonempty if and only if some element of $S$ acts by
zero on $M$. -/
theorem annihilator_nonempty_iff {M : Type v} [AddCommGroup M] [DistribSemigroupAction S M] :
    (annihilator S M : Set S).Nonempty ↔ ∃ s : S, ∀ m : M, s • m = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, mem_annihilator_iff.mp hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, mem_annihilator_iff.mpr hs⟩

/-- For any two-sided ideals $\mathfrak{a}$ and $\mathfrak{b}$ of a semigroup $S$,
$\mathfrak{a}\mathfrak{b} \subseteq \mathfrak{a} \cap \mathfrak{b}$. -/
theorem ideal_mul_subset_inter (a b : Semigroup.TwoSidedIdeal S) :
    (a : Set S) * (b : Set S) ⊆ (a : Set S) ∩ (b : Set S) := by
  rintro x ⟨u, hu, v, hv, rfl⟩
  exact ⟨a.mul_right_mem hu v, b.mul_left_mem u hv⟩

/-- Elementwise characterization of prime ideals: a nonempty proper two-sided ideal $\mathfrak{q}$
is prime if and only if $aSb \subseteq \mathfrak{q}$ implies $a \in \mathfrak{q}$ or
$b \in \mathfrak{q}$ for all $a, b \in S$. -/
theorem isPrimeIdeal_iff_forall_mul_mul {q : Semigroup.TwoSidedIdeal S} :
    IsPrimeIdeal q ↔
      (q : Set S).Nonempty ∧ (q : Set S) ≠ Set.univ ∧
        ∀ a b : S, (∀ s : S, a * s * b ∈ q) → a ∈ q ∨ b ∈ q := by
  rw [isPrimeIdeal_iff]
  refine ⟨fun ⟨hne, hne_univ, hprime⟩ ↦ ⟨hne, hne_univ, fun a b hab ↦ ?_⟩,
    fun ⟨hne, hne_univ, hcond⟩ ↦ ⟨hne, hne_univ, fun A B hAne hBne hAB ↦ ?_⟩⟩
  · let A : Semigroup.TwoSidedIdeal S := idealGenerated {a}
    let B : Semigroup.TwoSidedIdeal S := idealGenerated {b}
    have hA_ne : (A : Set S).Nonempty := ⟨a, subset_idealGenerated {a} rfl⟩
    have hB_ne : (B : Set S).Nonempty := ⟨b, subset_idealGenerated {b} rfl⟩
    have hAS_ideal : Semigroup.IsTwoSidedIdeal ((A : Set S) * Set.univ) := by
      rw [Semigroup.isTwoSidedIdeal_iff]
      constructor
      · intro s _ hz
        rcases hz with ⟨x, hx, t, -, rfl⟩
        exact ⟨s * x, A.mul_left_mem s hx, t, trivial, mul_assoc s x t⟩
      · intro _ s hz
        rcases hz with ⟨x, hx, t, -, rfl⟩
        exact ⟨x, hx, t * s, trivial, (mul_assoc x t s).symm⟩
    let AS : Semigroup.TwoSidedIdeal S := Semigroup.TwoSidedIdeal.ofSet ((A : Set S) * Set.univ)
      hAS_ideal
    have hAS_ne : (AS : Set S).Nonempty :=
      ⟨a * a, a, subset_idealGenerated {a} rfl, a, trivial, rfl⟩
    have hASB : (AS : Set S) * (B : Set S) ⊆ (q : Set S) := by
      rintro z ⟨_, ⟨x, hx, s, -, rfl⟩, y, hy, rfl⟩
      rw [coe_idealGenerated] at hx hy
      have hleft : ∀ x' ∈ (A : Set S), ∃ t₁ : WithOne S, ∃ t₂ : WithOne S,
          (t₁ : WithOne S) * (a : WithOne S) * t₂ = (x' : WithOne S) := by
        intro x' hx'
        rw [coe_idealGenerated] at hx'
        rcases hx' with (((rfl | ⟨a', rfl, r, -, rfl⟩) | ⟨l, -, a', rfl, rfl⟩) |
            ⟨_, ⟨l, -, a', rfl, rfl⟩, r, -, rfl⟩)
        · exact ⟨1, 1, by simp⟩
        · exact ⟨1, r, by simp [WithOne.coe_mul]⟩
        · exact ⟨l, 1, by simp [WithOne.coe_mul]⟩
        · exact ⟨l, r, by simp [WithOne.coe_mul]⟩
      have hright : ∀ y' ∈ (B : Set S), ∃ t₃ : WithOne S, ∃ t₄ : WithOne S,
          (t₃ : WithOne S) * (b : WithOne S) * t₄ = (y' : WithOne S) := by
        intro y' hy'
        rw [coe_idealGenerated] at hy'
        rcases hy' with (((rfl | ⟨b', rfl, r, -, rfl⟩) | ⟨l, -, b', rfl, rfl⟩) |
            ⟨_, ⟨l, -, b', rfl, rfl⟩, r, -, rfl⟩)
        · exact ⟨1, 1, by simp⟩
        · exact ⟨1, r, by simp [WithOne.coe_mul]⟩
        · exact ⟨l, 1, by simp [WithOne.coe_mul]⟩
        · exact ⟨l, r, by simp [WithOne.coe_mul]⟩
      obtain ⟨t₁, t₂, ht₁₂⟩ := hleft x (by rw [coe_idealGenerated]; exact hx)
      obtain ⟨t₃, t₄, ht₃₄⟩ := hright y (by rw [coe_idealGenerated]; exact hy)
      have hmid_val : ∃ m : S, (t₂ : WithOne S) * (s : WithOne S) * t₃ = (m : WithOne S) := by
        cases t₂ with
        | one =>
          cases t₃ with
          | one => exact ⟨s, by simp⟩
          | coe r => exact ⟨s * r, by simp [WithOne.coe_mul]⟩
        | coe l =>
          cases t₃ with
          | one => exact ⟨l * s, by simp [WithOne.coe_mul]⟩
          | coe r => exact ⟨l * s * r, by simp [WithOne.coe_mul]⟩
      obtain ⟨m, hm⟩ := hmid_val
      have hprod : ((x * s * y : S) : WithOne S) =
          t₁ * ((a * m * b : S) : WithOne S) * t₄ := by
        calc ((x * s * y : S) : WithOne S)
            = (x : WithOne S) * (s : WithOne S) * (y : WithOne S) := by simp [WithOne.coe_mul]
          _ = (t₁ * (a : WithOne S) * t₂) * (s : WithOne S) * (t₃ * (b : WithOne S) * t₄) := by
              rw [ht₁₂, ht₃₄]
          _ = t₁ * ((a : WithOne S) * (t₂ * (s : WithOne S) * t₃) * (b : WithOne S)) * t₄ := by
              simp only [mul_assoc]
          _ = t₁ * ((a * m * b : S) : WithOne S) * t₄ := by
              rw [hm]
              simp only [WithOne.coe_mul, mul_assoc]
      have hcore : a * m * b ∈ q := hab m
      cases t₁ with
      | one =>
        cases t₄ with
        | one =>
          simp only [one_mul, mul_one, WithOne.coe_inj] at hprod
          change x * s * y ∈ q
          rw [hprod]
          exact hcore
        | coe r =>
          simp only [one_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hprod
          change x * s * y ∈ q
          rw [hprod]
          exact q.mul_right_mem hcore r
      | coe l =>
        cases t₄ with
        | one =>
          simp only [mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at hprod
          change x * s * y ∈ q
          rw [hprod]
          exact q.mul_left_mem l hcore
        | coe r =>
          simp only [← WithOne.coe_mul, WithOne.coe_inj] at hprod
          change x * s * y ∈ q
          rw [hprod]
          exact q.mul_right_mem (q.mul_left_mem l hcore) r
    rcases hprime AS B hAS_ne hB_ne hASB with hASq | hBq
    · have hAA : (A : Set S) * (A : Set S) ⊆ (q : Set S) := by
        rintro z ⟨x, hx, y, _, rfl⟩
        exact hASq ⟨x, hx, y, trivial, rfl⟩
      rcases hprime A A hA_ne hA_ne hAA with hAq | hAq
      · exact Or.inl (hAq (subset_idealGenerated {a} rfl))
      · exact Or.inl (hAq (subset_idealGenerated {a} rfl))
    · exact Or.inr (hBq (subset_idealGenerated {b} rfl))
  · by_cases hAq : A ≤ q
    · exact Or.inl hAq
    · right
      have hnot : ∃ a ∈ A, a ∉ q := by
        by_contra h
        push Not at h
        exact hAq fun x hx ↦ h x hx
      obtain ⟨a, haA, haq⟩ := hnot
      intro b hbB
      have hab : ∀ s : S, a * s * b ∈ q := fun s ↦
        hAB ⟨a * s, A.mul_right_mem haA s, b, hbB, rfl⟩
      exact (hcond a b hab).resolve_left haq

/-- Set-product formulation of Proposition `\label{alpri}`: a nonempty proper two-sided ideal
$\mathfrak{q}$ is prime if and only if $aSb \subseteq \mathfrak{q}$ implies $a \in \mathfrak{q}$
or $b \in \mathfrak{q}$ for all $a, b \in S$. -/
theorem isPrimeIdeal_iff_mul_univ_mul {q : Semigroup.TwoSidedIdeal S} :
    IsPrimeIdeal q ↔
      (q : Set S).Nonempty ∧ (q : Set S) ≠ Set.univ ∧
        ∀ a b : S, ({a} * Set.univ * {b} : Set S) ⊆ (q : Set S) → a ∈ q ∨ b ∈ q := by
  rw [isPrimeIdeal_iff_forall_mul_mul]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun a b ↦ imp_congr_left ?_
  constructor
  · intro h z hz
    rcases hz with ⟨_, ⟨a', ha', s, -, rfl⟩, b', hb', rfl⟩
    rw [Set.mem_singleton_iff] at ha' hb'
    subst ha' hb'
    exact h s
  · intro h s
    exact h ⟨a * s, ⟨a, rfl, s, trivial, rfl⟩, b, rfl, rfl⟩

/-- Every primitive ideal of a semigroup is a prime ideal (Proposition `\label{prtpr}`). -/
theorem IsPrimitiveIdeal.isPrimeIdeal {p : Semigroup.TwoSidedIdeal S} (hp : IsPrimitiveIdeal p) :
    IsPrimeIdeal p := by
  obtain ⟨hne, hne_univ, M, _, _, hM, rfl⟩ := isPrimitiveIdeal_iff.mp hp
  rw [isPrimeIdeal_iff_forall_mul_mul]
  refine ⟨hne, hne_univ, fun a b hab ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨ha, hb⟩ := hnot
  rw [mem_annihilator_iff] at ha hb
  push Not at ha hb
  obtain ⟨m, hm⟩ := ha
  obtain ⟨m', hm'⟩ := hb
  have hall : ∀ y ∈ AddSubgroup.closure {z : M | ∃ s : S, s • (b • m') = z}, a • y = 0 := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨s, rfl⟩ := hz
      have hzero : (a * s * b) • m' = 0 := (mem_annihilator_iff.mp (hab s)) m'
      simpa only [dsa_mul_smul] using hzero
    | zero => exact dsa_smul_zero a
    | add x y _ _ ihx ihy => rw [dsa_smul_add, ihx, ihy, add_zero]
    | neg x _ ihx => rw [dsa_smul_neg, ihx, neg_zero]
  have hm_mem : m ∈ AddSubgroup.closure {z : M | ∃ s : S, s • (b • m') = z} := by
    rw [smul_closure_eq_top_of_simple hM hm']
    trivial
  exact hm (hall m hm_mem)

end SectionOne

/-! ### 2. Primitivity of Completely Prime Ideals and Maximal Ideals of Monoids -/

section ExistenceOfPrimitiveIdeals

/-- Every nonempty proper completely prime two-sided ideal of a semigroup is primitive, witnessed
by the two-element simple $S$-module $\mathbb{Z}/2\mathbb{Z}$. -/
theorem isPrimitiveIdeal_of_completelyPrime {S : Type u} [Semigroup S]
    {q : Semigroup.TwoSidedIdeal S}
    (hne : (q : Set S).Nonempty)
    (hne_univ : (q : Set S) ≠ Set.univ)
    (hcp : ∀ a b : S, a * b ∈ q → a ∈ q ∨ b ∈ q) :
    IsPrimitiveIdeal q := by
  classical
  let dsa : DistribSemigroupAction S (ZMod 2) :=
    { smul := fun s m ↦ if s ∈ q then 0 else m
      mul_smul := fun s t m ↦ by
        change (if s * t ∈ q then (0 : ZMod 2) else m) =
          if s ∈ q then 0 else if t ∈ q then 0 else m
        by_cases hs : s ∈ q
        · have hst : s * t ∈ q := q.mul_right_mem hs t
          simp [hs, hst]
        · by_cases ht : t ∈ q
          · have hst : s * t ∈ q := q.mul_left_mem s ht
            simp [hs, ht, hst]
          · have hst : s * t ∉ q := fun h ↦ (hcp s t h).elim hs ht
            simp [hs, ht, hst]
      smul_zero := fun s ↦ by
        change (if s ∈ q then (0 : ZMod 2) else 0) = 0
        split_ifs <;> rfl
      smul_add := fun s m₁ m₂ ↦ by
        change (if s ∈ q then (0 : ZMod 2) else m₁ + m₂) =
          (if s ∈ q then 0 else m₁) + (if s ∈ q then 0 else m₂)
        split_ifs <;> simp }
  have hnot_mem : ∃ s₀ : S, s₀ ∉ q := by
    by_contra h
    push Not at h
    exact hne_univ (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨s₀, hs₀⟩ := hnot_mem
  have hsimple : @IsSimpleSemigroupModule S (ZMod 2) _ _ dsa := by
    rw [isSimpleSemigroupModule_iff]
    refine ⟨⟨s₀, (1 : ZMod 2), ?_⟩, fun N ↦ ?_⟩
    · change (if s₀ ∈ q then (0 : ZMod 2) else 1) ≠ 0
      simp [hs₀]
    · by_cases h1 : (1 : ZMod 2) ∈ N
      · right
        ext x
        refine ⟨fun _ ↦ SemigroupSubmodule.mem_top x, fun _ ↦ ?_⟩
        fin_cases x
        · exact N.zero_mem
        · exact h1
      · left
        ext x
        simp only [SemigroupSubmodule.mem_bot]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ N.zero_mem⟩
        fin_cases x
        · rfl
        · exact False.elim (h1 hx)
  have hann : @annihilator S (ZMod 2) _ _ dsa = q := by
    ext s
    rw [mem_annihilator_iff]
    constructor
    · intro hs
      by_contra hsq
      have h1 : (if s ∈ q then (0 : ZMod 2) else 1) = 0 := hs 1
      simp [hsq] at h1
    · intro hsq m
      change (if s ∈ q then (0 : ZMod 2) else m) = 0
      simp [hsq]
  have hprim := isPrimitiveIdeal_of_simple (S := S) (M := ZMod 2) hsimple
    (by rw [hann]; exact hne) (by rw [hann]; exact hne_univ)
  rwa [hann] at hprim

/-- In a commutative semigroup, a two-sided ideal is primitive if and only if it is prime. -/
theorem isPrimitiveIdeal_iff_isPrimeIdeal_of_commSemigroup {S : Type u} [CommSemigroup S]
    {q : Semigroup.TwoSidedIdeal S} :
    IsPrimitiveIdeal q ↔ IsPrimeIdeal q := by
  refine ⟨IsPrimitiveIdeal.isPrimeIdeal, fun hq ↦ ?_⟩
  obtain ⟨hne, hne_univ, hcond⟩ := isPrimeIdeal_iff_forall_mul_mul.mp hq
  refine isPrimitiveIdeal_of_completelyPrime hne hne_univ fun a b hab ↦ ?_
  refine hcond a b fun s ↦ ?_
  have hEq : a * s * b = (a * b) * s := by
    rw [mul_assoc, mul_comm s b, ← mul_assoc]
  rw [hEq]
  exact q.mul_right_mem hab s

/-- In any monoid $S$, the set $\{x \in S \mid \forall u, v \in S,\ u x v \neq 1\}$ is a proper
two-sided ideal containing every proper two-sided ideal of $S$. -/
def greatestProperIdeal (S : Type u) [Monoid S] : Semigroup.TwoSidedIdeal S where
  carrier := {x : S | ∀ u v : S, u * x * v ≠ 1}
  mul_mem' {a b} _ hb u v h := hb (u * a) v (by simpa only [mul_assoc] using h)
  mul_left_mem' s {x} hx u v h := hx (u * s) v (by simpa only [mul_assoc] using h)
  mul_right_mem' {x} s hx u v h := hx u (s * v) (by simpa only [mul_assoc] using h)

section MonoidMaximal

variable {S : Type u} [Monoid S]

@[simp]
theorem mem_greatestProperIdeal_iff {x : S} :
    x ∈ greatestProperIdeal S ↔ ∀ u v : S, u * x * v ≠ 1 := by rfl

theorem one_notMem_greatestProperIdeal : (1 : S) ∉ greatestProperIdeal S := fun h ↦
  h 1 1 (by simp)

theorem coe_greatestProperIdeal_ne_univ : (greatestProperIdeal S : Set S) ≠ Set.univ := fun h ↦
  one_notMem_greatestProperIdeal (h.symm ▸ Set.mem_univ (1 : S))

/-- Every proper two-sided ideal of a monoid $S$ is contained in `greatestProperIdeal S`. -/
theorem le_greatestProperIdeal_of_coe_ne_univ {I : Semigroup.TwoSidedIdeal S}
    (hI : (I : Set S) ≠ Set.univ) :
    I ≤ greatestProperIdeal S := by
  intro x hx u v huv
  have h1 : (1 : S) ∈ I := huv ▸ I.mul_right_mem (I.mul_left_mem u hx) v
  apply hI
  refine Set.eq_univ_iff_forall.mpr fun s ↦ SetLike.mem_coe.mpr ?_
  simpa only [mul_one] using I.mul_left_mem s h1

/-- If `greatestProperIdeal S` is nonempty, then it is a primitive ideal of the monoid $S$.
This is proved via the contracted monoid algebra $(\mathbb{Z}/2\mathbb{Z})[S]$ and Krull's theorem
for maximal left ideals. -/
theorem isPrimitiveIdeal_greatestProperIdeal (hne : (greatestProperIdeal S : Set S).Nonempty) :
    IsPrimitiveIdeal (greatestProperIdeal S) := by
  classical
  let R := MonoidAlgebra (ZMod 2) S
  let I_R : Ideal R :=
    { carrier := {f : R | ∀ s ∈ f.coeff.support, s ∈ greatestProperIdeal S}
      zero_mem' := fun s hs ↦ by simp at hs
      add_mem' := fun {f g} hf hg s hs ↦ by
        rw [MonoidAlgebra.coeff_add] at hs
        rcases Finset.mem_union.mp (Finsupp.support_add hs) with hfs | hgs
        · exact hf s hfs
        · exact hg s hgs
      smul_mem' := fun r f hf s hs ↦ by
        have hsub := MonoidAlgebra.support_coeff_mul_subset r f hs
        rcases Finset.mem_mul.mp hsub with ⟨a, _, b, hb, rfl⟩
        exact (greatestProperIdeal S).mul_left_mem a (hf b hb) }
  have hI_R_ne_top : I_R ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I_R := htop.symm ▸ Submodule.mem_top
    have hsupp : (1 : S) ∈ (1 : R).coeff.support := by
      rw [MonoidAlgebra.support_coeff_one]
      exact Finset.mem_singleton_self 1
    exact one_notMem_greatestProperIdeal (h1 1 hsupp)
  obtain ⟨L, hLmax, hI_le_L⟩ := Ideal.exists_le_maximal I_R hI_R_ne_top
  let M := R ⧸ L
  let dsaM : DistribSemigroupAction S M :=
    { smul := fun s m ↦ MonoidAlgebra.of (ZMod 2) S s • m
      mul_smul := fun s t m ↦ by
        change MonoidAlgebra.of (ZMod 2) S (s * t) • m =
          MonoidAlgebra.of (ZMod 2) S s • (MonoidAlgebra.of (ZMod 2) S t • m)
        rw [map_mul, mul_smul]
      smul_zero := fun s ↦ smul_zero (MonoidAlgebra.of (ZMod 2) S s)
      smul_add := fun s m₁ m₂ ↦ smul_add (MonoidAlgebra.of (ZMod 2) S s) m₁ m₂ }
  have hN_is_Rsub : ∀ (N : @SemigroupSubmodule S M _ _ dsaM) (r : R) (m : M),
      m ∈ N → r • m ∈ N := by
    intro N r m hm
    have hr : r = ∑ s ∈ r.coeff.support, MonoidAlgebra.single s (r.coeff s) := by
      apply MonoidAlgebra.coeff_injective
      rw [MonoidAlgebra.coeff_sum]
      simpa only [MonoidAlgebra.coeff_single, Finsupp.sum] using (Finsupp.sum_single r.coeff).symm
    rw [hr, Finset.sum_smul]
    refine N.toAddSubgroup.sum_mem fun s _ ↦ ?_
    have hc : r.coeff s = 0 ∨ r.coeff s = 1 := by
      generalize r.coeff s = c
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hc with h0 | h1
    · rw [h0, MonoidAlgebra.single_zero, zero_smul]
      exact N.zero_mem
    · rw [h1]
      exact N.smul_mem s hm
  have hsimple : @IsSimpleSemigroupModule S M _ _ dsaM := by
    rw [isSimpleSemigroupModule_iff]
    constructor
    · refine ⟨(1 : S), Submodule.Quotient.mk (p := L) (1 : R), ?_⟩
      change MonoidAlgebra.of (ZMod 2) S 1 • Submodule.Quotient.mk (p := L) (1 : R) ≠ 0
      rw [map_one, one_smul]
      intro h0
      have h1L : (1 : R) ∈ L := (Submodule.Quotient.mk_eq_zero L).mp h0
      exact hLmax.ne_top (Ideal.eq_top_of_isUnit_mem L h1L isUnit_one)
    · intro N
      let N_R : Submodule R M :=
        { toAddSubmonoid := N.toAddSubgroup.toAddSubmonoid
          smul_mem' := fun r {m} hm ↦ hN_is_Rsub N r m hm }
      let J : Ideal R := N_R.comap (Submodule.mkQ L)
      have hLJ : L ≤ J := fun x hx ↦ by
        change Submodule.Quotient.mk (p := L) x ∈ N_R
        rw [(Submodule.Quotient.mk_eq_zero L).mpr hx]
        exact N.zero_mem
      rcases eq_or_lt_of_le hLJ with hEq | hLt
      · left
        ext m
        simp only [SemigroupSubmodule.mem_bot]
        refine ⟨fun hm ↦ ?_, fun hm ↦ hm ▸ N.zero_mem⟩
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective L m
        have hrJ : r ∈ J := hm
        rw [← hEq] at hrJ
        exact (Submodule.Quotient.mk_eq_zero L).mpr hrJ
      · right
        have hJtop : J = ⊤ := hLmax.out.2 J hLt
        ext m
        refine ⟨fun _ ↦ SemigroupSubmodule.mem_top m, fun _ ↦ ?_⟩
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective L m
        have hrJ : r ∈ J := hJtop.symm ▸ Submodule.mem_top
        exact hrJ
  have hann : @annihilator S M _ _ dsaM = greatestProperIdeal S := by
    refine le_antisymm ?_ ?_
    · refine le_greatestProperIdeal_of_coe_ne_univ fun huniv ↦ ?_
      have h1 : (1 : S) ∈ (@annihilator S M _ _ dsaM : Set S) := huniv.symm ▸ Set.mem_univ (1 : S)
      have hzero :
          MonoidAlgebra.of (ZMod 2) S 1 • Submodule.Quotient.mk (p := L) (1 : R) = 0 :=
        mem_annihilator_iff.mp h1 (Submodule.Quotient.mk (p := L) (1 : R))
      rw [map_one, one_smul] at hzero
      have h1L : (1 : R) ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hzero
      exact hLmax.ne_top (Ideal.eq_top_of_isUnit_mem L h1L isUnit_one)
    · intro x hx
      rw [mem_annihilator_iff]
      intro m
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective L m
      change MonoidAlgebra.of (ZMod 2) S x • Submodule.Quotient.mk (p := L) r = 0
      change Submodule.Quotient.mk (p := L) (MonoidAlgebra.of (ZMod 2) S x * r) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      apply hI_le_L
      intro s hs
      have hsub := MonoidAlgebra.support_coeff_mul_subset (MonoidAlgebra.of (ZMod 2) S x) r hs
      rcases Finset.mem_mul.mp hsub with ⟨a, ha, b, _, rfl⟩
      have hax : a = x := by
        change a ∈ (MonoidAlgebra.single x (1 : ZMod 2)).coeff.support at ha
        rw [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff] at ha
        by_contra hne_ax
        exact ha (Finsupp.single_eq_of_ne hne_ax)
      subst hax
      exact (greatestProperIdeal S).mul_right_mem hx b
  have hprim := isPrimitiveIdeal_of_simple (S := S) (M := M) hsimple
    (by rw [hann]; exact hne) (by rw [hann]; exact coe_greatestProperIdeal_ne_univ)
  rwa [hann] at hprim

end MonoidMaximal

/-! ### 3. Pullback of Primitive Ideals Along Surjective Homomorphisms -/

section Pullback

/-- The preimage of a primitive ideal under a *surjective* semigroup homomorphism is primitive. -/
theorem IsPrimitiveIdeal.preimage_of_surjective {S : Type u} {T : Type v} [Semigroup S]
    [Semigroup T] (φ : S →ₙ* T) (hφ : Function.Surjective φ)
    {p : Semigroup.TwoSidedIdeal T} (hp : IsPrimitiveIdeal p) :
    IsPrimitiveIdeal (Semigroup.TwoSidedIdeal.ofSet (φ ⁻¹' (p : Set T))
      (p.isTwoSidedIdeal.preimage φ)) := by
  obtain ⟨⟨t₀, ht₀⟩, hne_univ, M, _, _, hM, rfl⟩ := isPrimitiveIdeal_iff.mp hp
  obtain ⟨s₀, hs₀⟩ := hφ t₀
  have hne_pre : (φ ⁻¹' (annihilator T M : Set T)).Nonempty :=
    ⟨s₀, by change φ s₀ ∈ annihilator T M; rwa [hs₀]⟩
  have hne_univ_pre : (φ ⁻¹' (annihilator T M : Set T)) ≠ Set.univ := by
    intro huniv
    apply hne_univ
    refine Set.eq_univ_iff_forall.mpr fun t ↦ ?_
    obtain ⟨s, rfl⟩ := hφ t
    have hs : s ∈ φ ⁻¹' (annihilator T M : Set T) := huniv.symm ▸ Set.mem_univ s
    exact hs
  let dsaS : DistribSemigroupAction S M := DistribSemigroupAction.compMulHom φ
  have hsimpleS : @IsSimpleSemigroupModule S M _ _ dsaS := by
    rw [isSimpleSemigroupModule_iff]
    constructor
    · obtain ⟨t, m, htm⟩ := (isSimpleSemigroupModule_iff.mp hM).1
      obtain ⟨s, rfl⟩ := hφ t
      exact ⟨s, m, htm⟩
    · intro N
      let N' : SemigroupSubmodule T M :=
        { toAddSubgroup := N.toAddSubgroup
          smul_mem' := fun t m hm ↦ by
            obtain ⟨s, rfl⟩ := hφ t
            exact N.smul_mem s hm }
      rcases (isSimpleSemigroupModule_iff.mp hM).2 N' with hbot | htop
      · left
        ext m
        exact SetLike.ext_iff.mp hbot m
      · right
        ext m
        exact SetLike.ext_iff.mp htop m
  have hann : @annihilator S M _ _ dsaS =
      Semigroup.TwoSidedIdeal.ofSet (φ ⁻¹' (annihilator T M : Set T))
        ((annihilator T M).isTwoSidedIdeal.preimage φ) := by
    ext s
    simp only [mem_annihilator_iff, Semigroup.TwoSidedIdeal.mem_ofSet, Set.mem_preimage,
      SetLike.mem_coe]
    rfl
  have hprim := isPrimitiveIdeal_of_simple (S := S) (M := M) hsimpleS
    (by rw [hann]; exact hne_pre) (by rw [hann]; exact hne_univ_pre)
  rwa [hann] at hprim

end Pullback

end ExistenceOfPrimitiveIdeals

end Papers.arxiv_2209_12507
