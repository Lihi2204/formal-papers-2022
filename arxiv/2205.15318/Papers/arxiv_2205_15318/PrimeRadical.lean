module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei, "Extensions of $n$-ary prime
   hyperideals via an $n$-ary multiplicative subset in a Krasner $(m,n)$-hyperring",
   arXiv:2205.15318, https://arxiv.org/abs/2205.15318. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.Nary.Hyperideal

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Erase
import Mathlib.Order.Zorn

/-!
# $n$-ary Prime Hyperideals, Radical, Prime Avoidance, and Primary Hyperideals

This module develops the foundational theory of $n$-ary prime hyperideals, the radical of a
hyperideal, prime avoidance, and $n$-ary primary hyperideals in unital commutative Krasner
$(m,n)$-hyperrings on top of `PaperLib.Algebra.Hyperstructure.Nary.Hyperideal`:

1. **$n$-ary prime hyperideals (`IsNaryPrime`)**: proper hyperideals `I` such that whenever
   `MNHyperideal.hyperidealProd U ≤ I` for `U : Fin n → MNHyperideal R m n`, some `U i ≤ I`;
   elementwise characterization (`isNaryPrime_iff_mem`), induced binary product characterization
   (`isNaryPrime_iff_binMul`), `binPow` primality, and preimage along homomorphisms
   (`IsNaryPrime.comap`).
2. **Hyperideal radical (`hyperidealRadical`)**: intersection of all $n$-ary prime hyperideals
   containing `I`, closure and lattice properties, Krull's radical theorem via Zorn's lemma
   (`mem_hyperidealRadical_iff_exists_binPow`), and the prefix/iterated product criterion
   (`mem_hyperidealRadical_iff_paper`).
3. **Prime avoidance (`prime_avoidance`, `prime_avoidance_fin`)**: if a hyperideal `I` is covered
   by a finite union of $n$-ary prime hyperideals, then `I` is contained in one of them.
4. **$n$-ary primary hyperideals (`IsNaryPrimary`)**: proper hyperideals `I` whose zero-divisors
   modulo `I` lie in `hyperidealRadical I`, binary product characterization
   (`isNaryPrimary_iff_binMul`), primality implication (`IsNaryPrime.isNaryPrimary`), and
   primeness of the radical (`IsNaryPrimary.hyperidealRadical_isNaryPrime`).

## Main declarations

- `IsNaryPrime`, `isNaryPrime_iff_mem`, `isNaryPrime_iff_binMul`, `IsNaryPrime.comap`:
  $n$-ary prime hyperideals and their elementwise and binary characterizations.
- `hyperidealRadical`, `mem_hyperidealRadical_iff_exists_binPow`, `mem_hyperidealRadical_iff_paper`:
  radical of a hyperideal, Krull's binary-power theorem, and the prefix/iterated criterion.
- `prime_avoidance`, `prime_avoidance_fin`: prime avoidance for $n$-ary prime hyperideals.
- `IsNaryPrimary`, `isNaryPrimary_iff_binMul`, `IsNaryPrime.isNaryPrimary`,
  `IsNaryPrimary.hyperidealRadical_isNaryPrime`: $n$-ary primary hyperideals and primeness of
  their radical.

## Source correspondence

- Source paper: `main.tex` (`arXiv:2205.15318`, Section 2,
  lines 185–203, and Section 3, line 270).
  - Section 2, line 185 (Definition of $n$-ary prime hyperideal): `IsNaryPrime`.
  - Section 2, line 189 (Lemma 4.5 of Ameri–Norouzi): `isNaryPrime_iff_mem`.
  - Section 2, line 191 (Definition of radical ${\sqrt I}^{(m,n)}$): `hyperidealRadical`.
  - Section 2, line 197 (Radical element criterion): `mem_hyperidealRadical_iff_paper`,
    `mem_hyperidealRadical_iff_exists_binPow`.
  - Section 2, line 200 (Definition of $n$-ary primary hyperideal): `IsNaryPrimary`.
  - Section 2, line 203 (Theorem 4.28 of Ameri–Norouzi):
    `IsNaryPrimary.hyperidealRadical_isNaryPrime`.
  - Section 3, line 270 (Prime avoidance, Theorem 5.1 of Ostadhadi-Dehkordi):
    `prime_avoidance`, `prime_avoidance_fin`.

## Formalization Notes

- Section 2, line 201 (Definition of $n$-ary primary hyperideal): the source states
  "$g(x_1^n) \in I$ and $x_i \notin I$ implies $g(x_1^{i-1}, 1_R, x_{i+1}^n) \in {\sqrt I}^{(m,n)}$
  for some $1 \leq i \leq n$". With existential quantification over $i$, this fails Theorem 4.28
  (line 203, ${\sqrt I}^{(m,n)}$ prime; counterexample in `ExamplesAndErrata.lean`). We
  formalize `IsNaryPrimary` with universal quantification `∀ i : Fin n`, matching Theorem 4.28
  and `isNaryPrimary_iff_binMul`.
-/

@[expose] public section

namespace Papers.arxiv_2205_15318

open Hyperstructure.Nary
open PaperLib.Hyperstructure.Nary

/-! ### Section 1: $n$-ary Prime Hyperideals -/

section Prime
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- A hyperideal `I` is $n$-ary prime if `I ≠ ⊤` and whenever `MNHyperideal.hyperidealProd U ≤ I`
for a family `U : Fin n → MNHyperideal R m n`, some factor satisfies `U i ≤ I`. -/
def IsNaryPrime (I : MNHyperideal R m n) : Prop :=
  I ≠ ⊤ ∧ ∀ U : Fin n → MNHyperideal R m n, MNHyperideal.hyperidealProd U ≤ I → ∃ i : Fin n, U i ≤ I

/-- Definitional unfolding of `IsNaryPrime`. -/
theorem isNaryPrime_def (I : MNHyperideal R m n) :
    IsNaryPrime I ↔
      I ≠ ⊤ ∧ ∀ U : Fin n → MNHyperideal R m n,
        MNHyperideal.hyperidealProd U ≤ I → ∃ i : Fin n, U i ≤ I := Iff.rfl

/-- An $n$-ary prime hyperideal is not `⊤`. -/
theorem IsNaryPrime.ne_top {I : MNHyperideal R m n} (hI : IsNaryPrime I) : I ≠ ⊤ := hI.1

/-- An $n$-ary prime hyperideal is proper. -/
theorem IsNaryPrime.isProper {I : MNHyperideal R m n} (hI : IsNaryPrime I) : I.IsProper :=
  MNHyperideal.isProper_iff_ne_top.mpr hI.1

/-- Ideal-product absorption for an $n$-ary prime hyperideal. -/
theorem IsNaryPrime.hyperidealProd_mem {I : MNHyperideal R m n} (hI : IsNaryPrime I)
    {U : Fin n → MNHyperideal R m n} (hU : MNHyperideal.hyperidealProd U ≤ I) :
    ∃ i : Fin n, U i ≤ I :=
  hI.2 U hU

/-- Elementwise characterization of $n$-ary prime hyperideals: `I ≠ ⊤` and whenever
`NaryMul.nmul x ∈ I`, some factor satisfies `x i ∈ I`. -/
theorem isNaryPrime_iff_mem {I : MNHyperideal R m n} :
    IsNaryPrime I ↔ I ≠ ⊤ ∧ ∀ x : Fin n → R, NaryMul.nmul x ∈ I → ∃ i : Fin n, x i ∈ I := by
  let _ : CommMonoidWithZero R := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n
  refine ⟨fun hI ↦ ⟨hI.1, fun x hx ↦ ?_⟩, fun ⟨hne, hmem⟩ ↦ ⟨hne, fun U hU ↦ ?_⟩⟩
  · have hprod : MNHyperideal.hyperidealProd (fun i : Fin n ↦ MNHyperideal.span {x i}) ≤ I := by
      refine MNHyperideal.hyperidealProd_le_iff.mpr ?_
      rintro z ⟨y, hy, rfl⟩
      have hrep : ∀ i : Fin n, ∃ r : R, NaryMul.binMul n r (x i) = y i := fun i ↦
        MNHyperideal.mem_span_singleton.mp (hy i)
      choose r hr using hrep
      have heq : NaryMul.nmul y = NaryMul.binMul n (NaryMul.nmul r) (NaryMul.nmul x) := by
        rw [UnitalCommKrasnerMNHyperring.nmul_eq_prod (m := m),
          UnitalCommKrasnerMNHyperring.nmul_eq_prod (m := m),
          UnitalCommKrasnerMNHyperring.nmul_eq_prod (m := m)]
        change (∏ i : Fin n, y i) = (∏ i : Fin n, r i) * ∏ i : Fin n, x i
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact (hr i).symm
      rw [heq]
      exact I.binMul_mem_left (NaryMul.nmul r) hx
    rcases hI.2 _ hprod with ⟨i, hi⟩
    exact ⟨i, hi (MNHyperideal.subset_span rfl)⟩
  · by_contra hnot
    push Not at hnot
    have hex : ∀ i : Fin n, ∃ x : R, x ∈ U i ∧ x ∉ I :=
      fun i ↦ IsConcreteLE.not_le_iff_exists.mp (hnot i)
    choose x hxU hxI using hex
    have hnx : NaryMul.nmul x ∈ I := hU (MNHyperideal.nmul_mem_hyperidealProd hxU)
    rcases hmem x hnx with ⟨i, hxi⟩
    exact hxI i hxi

/-- Elementwise $n$-ary product absorption for an $n$-ary prime hyperideal. -/
theorem IsNaryPrime.nmul_mem {I : MNHyperideal R m n} (hI : IsNaryPrime I) {x : Fin n → R}
    (hx : NaryMul.nmul x ∈ I) : ∃ i : Fin n, x i ∈ I :=
  (isNaryPrime_iff_mem.mp hI).2 x hx

/-- Binary multiplication characterization of $n$-ary prime hyperideals: `I ≠ ⊤` and whenever
`NaryMul.binMul n a b ∈ I`, either `a ∈ I` or `b ∈ I`. -/
theorem isNaryPrime_iff_binMul {I : MNHyperideal R m n} :
    IsNaryPrime I ↔ I ≠ ⊤ ∧ ∀ a b : R, NaryMul.binMul n a b ∈ I → a ∈ I ∨ b ∈ I := by
  classical
  let _ : CommMonoidWithZero R := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n
  rw [isNaryPrime_iff_mem]
  refine ⟨fun ⟨hne, hmem⟩ ↦ ⟨hne, fun a b hab ↦ ?_⟩, fun ⟨hne, hbin⟩ ↦ ⟨hne, fun x hx ↦ ?_⟩⟩
  · rw [NaryMul.binMul_def] at hab
    rcases hmem (pairConst n a b 1) hab with ⟨i, hi⟩
    simp only [pairConst_apply] at hi
    split_ifs at hi with hi0 hi1
    · exact .inl hi
    · exact .inr hi
    · exact absurd (MNHyperideal.eq_top_of_one_mem hi) hne
  · rw [UnitalCommKrasnerMNHyperring.nmul_eq_prod (m := m)] at hx
    have hfin : ∀ s : Finset (Fin n), (∏ i ∈ s, x i) ∈ I → ∃ i ∈ s, x i ∈ I := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro h1
        rw [Finset.prod_empty] at h1
        exact absurd (MNHyperideal.eq_top_of_one_mem h1) hne
      | @insert a s ha ih =>
        intro hins
        rw [Finset.prod_insert ha] at hins
        rcases hbin (x a) (∏ i ∈ s, x i) hins with hxa | hxs
        · exact ⟨a, Finset.mem_insert_self a s, hxa⟩
        · rcases ih hxs with ⟨i, his, hxi⟩
          exact ⟨i, Finset.mem_insert_of_mem his, hxi⟩
    rcases hfin Finset.univ hx with ⟨i, _, hxi⟩
    exact ⟨i, hxi⟩

/-- Membership equivalence for `binMul` in an $n$-ary prime hyperideal. -/
theorem IsNaryPrime.binMul_mem_iff {I : MNHyperideal R m n} (hI : IsNaryPrime I) {a b : R} :
    NaryMul.binMul n a b ∈ I ↔ a ∈ I ∨ b ∈ I :=
  ⟨(isNaryPrime_iff_binMul.mp hI).2 a b,
    fun h ↦ h.elim (fun ha ↦ I.binMul_mem_right ha b) (fun hb ↦ I.binMul_mem_left a hb)⟩

/-- Membership equivalence for positive binary powers `binPow n x k` (`1 ≤ k`) in an $n$-ary
prime hyperideal. -/
theorem IsNaryPrime.binPow_mem_iff {I : MNHyperideal R m n} (hI : IsNaryPrime I) {x : R}
    {k : ℕ} (hk : 1 ≤ k) : NaryMul.binPow n x k ∈ I ↔ x ∈ I := by
  refine ⟨fun h ↦ ?_, fun hx ↦ I.binPow_mem hx hk⟩
  induction k with
  | zero => omega
  | succ k ih =>
    rw [NaryMul.binPow_succ, hI.binMul_mem_iff] at h
    rcases h with hk' | hx
    · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · simp only [NaryMul.binPow_zero] at hk'
        exact absurd (MNHyperideal.eq_top_of_one_mem hk') hI.ne_top
      · exact ih hkpos hk'
    · exact hx

end Prime

section PrimeComap
variable {R₁ R₂ : Type*} {m n : ℕ}
  [CanonicalNaryHypergroup R₁ m] [CommNarySemigroup R₁ n] [One R₁]
  [UnitalCommKrasnerMNHyperring R₁ m n]
  [CanonicalNaryHypergroup R₂ m] [CommNarySemigroup R₂ n] [One R₂]
  [UnitalCommKrasnerMNHyperring R₂ m n]

/-- Preimage of an $n$-ary prime hyperideal along a `KrasnerMNHom` is $n$-ary prime whenever
`I.comap f ≠ ⊤`. -/
theorem IsNaryPrime.comap_of_ne_top (f : KrasnerMNHom R₁ R₂ m n) {I : MNHyperideal R₂ m n}
    (hI : IsNaryPrime I) (hne : I.comap f ≠ ⊤) : IsNaryPrime (I.comap f) := by
  refine isNaryPrime_iff_mem.mpr ⟨hne, fun x hx ↦ ?_⟩
  rw [MNHyperideal.mem_comap, f.map_nmul] at hx
  simpa [MNHyperideal.mem_comap] using hI.nmul_mem hx

/-- Preimage of an $n$-ary prime hyperideal along a unital `KrasnerMNHom` (`f 1 = 1`) is
$n$-ary prime. -/
theorem IsNaryPrime.comap (f : KrasnerMNHom R₁ R₂ m n) (hf1 : f 1 = 1) {I : MNHyperideal R₂ m n}
    (hI : IsNaryPrime I) : IsNaryPrime (I.comap f) := by
  refine hI.comap_of_ne_top f fun htop ↦ hI.isProper.one_notMem ?_
  have h1 : (1 : R₁) ∈ I.comap f := htop ▸ MNHyperideal.mem_top 1
  rwa [MNHyperideal.mem_comap, hf1] at h1

end PrimeComap

/-! ### Section 2: Radical of a Hyperideal and Krull's Theorem -/

section Radical
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- The radical ${\sqrt I}^{(m,n)}$ of a hyperideal `I`: the intersection of all $n$-ary prime
hyperideals containing `I`. -/
def hyperidealRadical (I : MNHyperideal R m n) : MNHyperideal R m n :=
  sInf {P : MNHyperideal R m n | IsNaryPrime P ∧ I ≤ P}

/-- Definitional unfolding of `hyperidealRadical`. -/
theorem hyperidealRadical_def (I : MNHyperideal R m n) :
    hyperidealRadical I = sInf {P : MNHyperideal R m n | IsNaryPrime P ∧ I ≤ P} := rfl

/-- Membership characterization for `hyperidealRadical I`. -/
theorem mem_hyperidealRadical {I : MNHyperideal R m n} {x : R} :
    x ∈ hyperidealRadical I ↔ ∀ P : MNHyperideal R m n, IsNaryPrime P → I ≤ P → x ∈ P := by
  simp [hyperidealRadical_def, MNHyperideal.mem_sInf]

/-- Every hyperideal is contained in its radical. -/
theorem le_hyperidealRadical (I : MNHyperideal R m n) : I ≤ hyperidealRadical I :=
  le_sInf fun _ hP ↦ hP.2

/-- Monotonicity of `hyperidealRadical`. -/
@[gcongr] theorem hyperidealRadical_mono {I J : MNHyperideal R m n} (h : I ≤ J) :
    hyperidealRadical I ≤ hyperidealRadical J :=
  sInf_le_sInf fun _ hP ↦ ⟨hP.1, h.trans hP.2⟩

/-- The radical of `⊤` is `⊤`. -/
@[simp] theorem hyperidealRadical_top : hyperidealRadical (⊤ : MNHyperideal R m n) = ⊤ :=
  top_unique (le_hyperidealRadical ⊤)

/-- The radical of an $n$-ary prime hyperideal equals itself. -/
theorem IsNaryPrime.hyperidealRadical_eq {P : MNHyperideal R m n} (hP : IsNaryPrime P) :
    hyperidealRadical P = P :=
  le_antisymm (sInf_le ⟨hP, le_rfl⟩) (le_hyperidealRadical P)

/-- Idempotence of `hyperidealRadical`. -/
@[simp] theorem hyperidealRadical_idem (I : MNHyperideal R m n) :
    hyperidealRadical (hyperidealRadical I) = hyperidealRadical I :=
  le_antisymm (le_sInf fun _ ⟨hP, hIP⟩ ↦ sInf_le ⟨hP, sInf_le ⟨hP, hIP⟩⟩) (le_hyperidealRadical _)

/-- The radical distributes over binary intersections `I ⊓ J`. -/
theorem hyperidealRadical_inf (I J : MNHyperideal R m n) :
    hyperidealRadical (I ⊓ J) = hyperidealRadical I ⊓ hyperidealRadical J := by
  refine le_antisymm
    (le_inf (hyperidealRadical_mono inf_le_left) (hyperidealRadical_mono inf_le_right)) ?_
  refine le_sInf fun P ⟨hP, hIJP⟩ ↦ ?_
  by_cases hIP : I ≤ P
  · exact inf_le_of_left_le (sInf_le ⟨hP, hIP⟩)
  · refine inf_le_of_right_le (sInf_le ⟨hP, fun b hbJ ↦ ?_⟩)
    obtain ⟨a, haI, haP⟩ := IsConcreteLE.not_le_iff_exists.mp hIP
    have hab : NaryMul.binMul n a b ∈ I ⊓ J :=
      MNHyperideal.mem_inf.mpr ⟨I.binMul_mem_right haI b, J.binMul_mem_left a hbJ⟩
    rcases (isNaryPrime_iff_binMul.mp hP).2 a b (hIJP hab) with ha | hb
    · exact absurd ha haP
    · exact hb

/-- Radical of an arbitrary infimum is contained in the infimum of radicals. -/
theorem hyperidealRadical_iInf_le {ι : Sort*} (I : ι → MNHyperideal R m n) :
    hyperidealRadical (⨅ i, I i) ≤ ⨅ i, hyperidealRadical (I i) :=
  le_iInf fun i ↦ hyperidealRadical_mono (iInf_le I i)

/-- Radical distributes over `Fin n`-indexed infima. -/
theorem hyperidealRadical_iInf_fin (I : Fin n → MNHyperideal R m n) :
    hyperidealRadical (⨅ i, I i) = ⨅ i, hyperidealRadical (I i) := by
  refine le_antisymm (hyperidealRadical_iInf_le I) ?_
  refine le_sInf fun P ⟨hP, hle⟩ ↦ ?_
  have hmem : ∃ i : Fin n, I i ≤ P := by
    by_contra hnot
    push Not at hnot
    have hex : ∀ i : Fin n, ∃ x : R, x ∈ I i ∧ x ∉ P :=
      fun i ↦ IsConcreteLE.not_le_iff_exists.mp (hnot i)
    choose x hxI hxP using hex
    have hprod : NaryMul.nmul x ∈ ⨅ i, I i :=
      MNHyperideal.mem_iInf.mpr fun i ↦ (I i).nmul_mem i (hxI i)
    rcases hP.nmul_mem (hle hprod) with ⟨i, hxiP⟩
    exact hxP i hxiP
  rcases hmem with ⟨i, hi⟩
  exact iInf_le_of_le i (sInf_le ⟨hP, hi⟩)

/-- **Krull's radical theorem** for unital commutative Krasner $(m,n)$-hyperrings: an element
`x` lies in `hyperidealRadical I` iff `binPow n x k ∈ I` for some `k ≥ 1`. -/
theorem mem_hyperidealRadical_iff_exists_binPow {I : MNHyperideal R m n} {x : R} :
    x ∈ hyperidealRadical I ↔ ∃ k : ℕ, 1 ≤ k ∧ NaryMul.binPow n x k ∈ I := by
  let _ : CommMonoidWithZero R := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk, hxk⟩ ↦ mem_hyperidealRadical.mpr fun P hP hIP ↦
    (hP.binPow_mem_iff hk).mp (hIP hxk)⟩
  by_contra hnot
  push Not at hnot
  let 𝒮 : Set (MNHyperideal R m n) :=
    {J | I ≤ J ∧ ∀ k : ℕ, 1 ≤ k → NaryMul.binPow n x k ∉ J}
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ≤ ·) c → ∀ J₀ ∈ c, ∃ ub ∈ 𝒮, ∀ J ∈ c, J ≤ ub := by
    intro c hcs hc J₀ hJ₀c
    let U : Set R := ⋃ J ∈ c, (J : Set R)
    let ub : MNHyperideal R m n := MNHyperideal.ofZeroNegBinHadd U
      (Set.mem_iUnion₂.mpr ⟨J₀, hJ₀c, J₀.zero_mem⟩)
      (fun _ ha ↦ by
        rcases Set.mem_iUnion₂.mp ha with ⟨J, hJc, haJ⟩
        exact Set.mem_iUnion₂.mpr ⟨J, hJc, J.neg_mem haJ⟩)
      (fun _ _ ha hb z hz ↦ by
        rcases Set.mem_iUnion₂.mp ha with ⟨J₁, hJ₁c, haJ₁⟩
        rcases Set.mem_iUnion₂.mp hb with ⟨J₂, hJ₂c, hbJ₂⟩
        rcases hc.total hJ₁c hJ₂c with h12 | h21
        · exact Set.mem_iUnion₂.mpr ⟨J₂, hJ₂c, J₂.binHadd_subset (h12 haJ₁) hbJ₂ hz⟩
        · exact Set.mem_iUnion₂.mpr ⟨J₁, hJ₁c, J₁.binHadd_subset haJ₁ (h21 hbJ₂) hz⟩)
      (fun y i hy ↦ by
        rcases Set.mem_iUnion₂.mp hy with ⟨J, hJc, hyJ⟩
        exact Set.mem_iUnion₂.mpr ⟨J, hJc, J.nmul_mem i hyJ⟩)
    have hle_ub : ∀ J ∈ c, J ≤ ub := fun J hJc z hzJ ↦ Set.mem_iUnion₂.mpr ⟨J, hJc, hzJ⟩
    refine ⟨ub, ⟨(hcs hJ₀c).1.trans (hle_ub J₀ hJ₀c), fun k hk hkub ↦ ?_⟩, hle_ub⟩
    rcases Set.mem_iUnion₂.mp hkub with ⟨J, hJc, hxkJ⟩
    exact (hcs hJc).2 k hk hxkJ
  obtain ⟨P, hIP, hPmax⟩ := zorn_le_nonempty₀ 𝒮 hchain I ⟨le_rfl, hnot⟩
  have hP𝒮 : P ∈ 𝒮 := hPmax.prop
  have hPprime : IsNaryPrime P := by
    refine isNaryPrime_iff_binMul.mpr ⟨fun htop ↦ hP𝒮.2 1 le_rfl (htop ▸ trivial), fun a b hab ↦ ?_⟩
    by_contra hnotab
    push Not at hnotab
    rcases hnotab with ⟨haP, hbP⟩
    have hnot_sup : ∀ c : R, c ∉ P → ∃ k : ℕ, 1 ≤ k ∧
        NaryMul.binPow n x k ∈ P ⊔ MNHyperideal.span {c} := by
      intro c hcP
      let Pc := P ⊔ MNHyperideal.span {c}
      have hPc_notin : Pc ∉ 𝒮 := by
        intro hPc𝒮
        have hle : Pc ≤ P := hPmax.le_of_ge hPc𝒮 le_sup_left
        have hcle : MNHyperideal.span {c} ≤ Pc := le_sup_right
        exact hcP (hle (hcle (MNHyperideal.subset_span rfl)))
      have hPc_notall : ¬ ∀ k : ℕ, 1 ≤ k → NaryMul.binPow n x k ∉ Pc :=
        fun hall ↦ hPc_notin ⟨hP𝒮.1.trans le_sup_left, hall⟩
      push Not at hPc_notall
      exact hPc_notall
    obtain ⟨k₁, hk₁, hxk₁⟩ := hnot_sup a haP
    obtain ⟨k₂, hk₂, hxk₂⟩ := hnot_sup b hbP
    rcases MNHyperideal.mem_sup.mp hxk₁ with ⟨p₁, hp₁, u₁, hu₁, hy₁⟩
    rcases MNHyperideal.mem_sup.mp hxk₂ with ⟨p₂, hp₂, u₂, hu₂, hy₂⟩
    obtain ⟨r₁, rfl⟩ := MNHyperideal.mem_span_singleton.mp hu₁
    obtain ⟨r₂, rfl⟩ := MNHyperideal.mem_span_singleton.mp hu₂
    let y₁ := NaryMul.binPow n x k₁
    let y₂ := NaryMul.binPow n x k₂
    have hmul1 : NaryMul.binMul n y₂ y₁ ∈
        NaryHyperAdd.binHadd m (NaryMul.binMul n y₂ p₁)
          (NaryMul.binMul n y₂ (NaryMul.binMul n r₁ a)) := by
      rw [← UnitalCommKrasnerMNHyperring.image_binMul_binHadd (m := m)]
      exact ⟨y₁, hy₁, rfl⟩
    have hmul2 : NaryMul.binMul n y₂ (NaryMul.binMul n r₁ a) ∈
        NaryHyperAdd.binHadd m (NaryMul.binMul n p₂ (NaryMul.binMul n r₁ a))
          (NaryMul.binMul n (NaryMul.binMul n r₂ b) (NaryMul.binMul n r₁ a)) := by
      rw [← UnitalCommKrasnerMNHyperring.image_binMul_right_binHadd (m := m)]
      exact ⟨y₂, hy₂, rfl⟩
    have hterm1 : NaryMul.binMul n y₂ p₁ ∈ P := P.binMul_mem_left y₂ hp₁
    have hterm2 : NaryMul.binMul n p₂ (NaryMul.binMul n r₁ a) ∈ P := P.binMul_mem_right hp₂ _
    have hterm3 : NaryMul.binMul n (NaryMul.binMul n r₂ b) (NaryMul.binMul n r₁ a) ∈ P := by
      have heq : NaryMul.binMul n (NaryMul.binMul n r₂ b) (NaryMul.binMul n r₁ a) =
          NaryMul.binMul n (NaryMul.binMul n r₂ r₁) (NaryMul.binMul n a b) := by
        change (r₂ * b) * (r₁ * a) = (r₂ * r₁) * (a * b)
        calc (r₂ * b) * (r₁ * a) = (r₂ * r₁) * (b * a) := mul_mul_mul_comm r₂ b r₁ a
          _ = (r₂ * r₁) * (a * b) := by rw [mul_comm b a]
      rw [heq]
      exact P.binMul_mem_left _ hab
    have hmid : NaryMul.binMul n y₂ (NaryMul.binMul n r₁ a) ∈ P :=
      P.binHadd_subset hterm2 hterm3 hmul2
    have hpow_mem : NaryMul.binPow n x (k₁ + k₂) ∈ P := by
      rw [UnitalCommKrasnerMNHyperring.binPow_add (m := m),
        UnitalCommKrasnerMNHyperring.binMul_comm (m := m)]
      exact P.binHadd_subset hterm1 hmid hmul1
    exact hP𝒮.2 (k₁ + k₂) (by omega) hpow_mem
  have hxP : x ∈ P := mem_hyperidealRadical.mp hx P hPprime hIP
  have hx1 : NaryMul.binPow n x 1 ∈ P := by
    rwa [UnitalCommKrasnerMNHyperring.binPow_one (m := m)]
  exact hP𝒮.2 1 le_rfl hx1

/-- Prefix and iterated-product characterization of membership in `hyperidealRadical I`. -/
theorem mem_hyperidealRadical_iff_paper {I : MNHyperideal R m n} {x : R} :
    x ∈ hyperidealRadical I ↔
      (∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧
        NaryMul.nmul (fun j : Fin n ↦ if j.1 < t then x else 1) ∈ I) ∨
      (∃ l : ℕ, NaryMulop.iterNmul (n := n) NaryMul.nmul l (fun _ ↦ x) ∈ I) := by
  rw [mem_hyperidealRadical_iff_exists_binPow]
  refine ⟨fun ⟨k, hk1, hmem⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hkn : k ≤ n
    · refine .inl ⟨k, hk1, hkn, ?_⟩
      rwa [UnitalCommKrasnerMNHyperring.nmul_repeatPrefix_eq_binPow (m := m), Nat.min_eq_left hkn]
    · refine .inr ⟨k, ?_⟩
      have hn : 2 ≤ n := UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n)
      have hle : k ≤ k * (n - 1) + 1 := by
        have h1 : k * 1 ≤ k * (n - 1) := Nat.mul_le_mul_left k (by omega)
        omega
      rw [UnitalCommKrasnerMNHyperring.iterNmul_const_eq_binPow (m := m),
        show k * (n - 1) + 1 = k + (k * (n - 1) + 1 - k) by omega,
        UnitalCommKrasnerMNHyperring.binPow_add (m := m)]
      exact I.binMul_mem_right hmem _
  · rcases h with ⟨t, ht1, htn, hmem⟩ | ⟨l, hmem⟩
    · rw [UnitalCommKrasnerMNHyperring.nmul_repeatPrefix_eq_binPow (m := m),
        Nat.min_eq_left htn] at hmem
      exact ⟨t, ht1, hmem⟩
    · rw [UnitalCommKrasnerMNHyperring.iterNmul_const_eq_binPow (m := m)] at hmem
      exact ⟨l * (n - 1) + 1, by omega, hmem⟩

end Radical

/-! ### Section 3: Prime Avoidance for $n$-ary Prime Hyperideals -/

section PrimeAvoidance
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- **Prime avoidance** for $n$-ary prime hyperideals: if a hyperideal `I` is covered by a
finite union of $n$-ary prime hyperideals `⋃ i ∈ s, P i`, then `I ≤ P i` for some `i ∈ s`. -/
theorem prime_avoidance {ι : Type*} (s : Finset ι) (P : ι → MNHyperideal R m n)
    (hP : ∀ i ∈ s, IsNaryPrime (P i)) (I : MNHyperideal R m n)
    (hsub : (I : Set R) ⊆ ⋃ i ∈ s, (P i : Set R)) :
    ∃ i ∈ s, I ≤ P i := by
  classical
  let _ : CommMonoidWithZero R := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n
  suffices h : ∀ k : ℕ, ∀ s : Finset ι, s.card = k →
      (∀ i ∈ s, IsNaryPrime (P i)) →
      (I : Set R) ⊆ ⋃ i ∈ s, (P i : Set R) → ∃ i ∈ s, I ≤ P i from h s.card s rfl hP hsub
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hcard hPs hsub_s
    by_cases hred : ∃ j ∈ s, (I : Set R) ⊆ ⋃ i ∈ s.erase j, (P i : Set R)
    · rcases hred with ⟨j, hjs, hsub_j⟩
      have hlt : (s.erase j).card < k := hcard ▸ Finset.card_erase_lt_of_mem hjs
      rcases ih (s.erase j).card hlt (s.erase j) rfl
        (fun i hi ↦ hPs i (Finset.mem_of_mem_erase hi)) hsub_j with ⟨i, hi_er, hi_le⟩
      exact ⟨i, Finset.mem_of_mem_erase hi_er, hi_le⟩
    · push Not at hred
      have hmin : ∀ j ∈ s, ∃ x ∈ I, ∀ i ∈ s.erase j, x ∉ P i := by
        intro j hjs
        obtain ⟨x, hxI, hx_not⟩ := Set.not_subset.mp (hred j hjs)
        simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hx_not
        exact ⟨x, hxI, hx_not⟩
      rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀s⟩
      · have h0 := hsub_s I.zero_mem
        simp at h0
      · set t := s.erase i₀
        rcases t.eq_empty_or_nonempty with ht_emp | ⟨j₁, hj₁t⟩
        · refine ⟨i₀, hi₀s, fun x hxI ↦ ?_⟩
          have hx_u := hsub_s hxI
          simp only [Set.mem_iUnion, exists_prop] at hx_u
          rcases hx_u with ⟨i, his, hxi⟩
          by_cases hio : i = i₀
          · exact hio ▸ hxi
          · have hit : i ∈ t := Finset.mem_erase.mpr ⟨hio, his⟩
            rw [ht_emp] at hit
            exact absurd hit (Finset.notMem_empty i)
        · obtain ⟨x₀, hx₀I, hx₀_not⟩ := hmin i₀ hi₀s
          have hx₀_Pi₀ : x₀ ∈ P i₀ := by
            have hx₀_u := hsub_s hx₀I
            simp only [Set.mem_iUnion, exists_prop] at hx₀_u
            rcases hx₀_u with ⟨i, his, hxi⟩
            by_cases hio : i = i₀
            · exact hio ▸ hxi
            · exact absurd hxi (hx₀_not i (Finset.mem_erase.mpr ⟨hio, his⟩))
          have hex_t : ∀ j ∈ t, ∃ x ∈ I, x ∈ P j ∧ x ∉ P i₀ := by
            intro j hjt
            have hjs : j ∈ s := Finset.mem_of_mem_erase hjt
            obtain ⟨xj, hxjI, hxj_not⟩ := hmin j hjs
            have hxj_Pj : xj ∈ P j := by
              have hxj_u := hsub_s hxjI
              simp only [Set.mem_iUnion, exists_prop] at hxj_u
              rcases hxj_u with ⟨r, hrs, hxr⟩
              by_cases hrj : r = j
              · exact hrj ▸ hxr
              · exact absurd hxr (hxj_not r (Finset.mem_erase.mpr ⟨hrj, hrs⟩))
            have hne_i₀ : i₀ ≠ j := (Finset.ne_of_mem_erase hjt).symm
            exact ⟨xj, hxjI, hxj_Pj, hxj_not i₀ (Finset.mem_erase.mpr ⟨hne_i₀, hi₀s⟩)⟩
          choose x hxI hxPj hxPi₀ using hex_t
          let y : R := ∏ j ∈ t.attach, x j.1 j.2
          have hyI : y ∈ I := by
            have hj₁a : (⟨j₁, hj₁t⟩ : {j // j ∈ t}) ∈ t.attach := Finset.mem_attach t ⟨j₁, hj₁t⟩
            have hy_eq : y = NaryMul.binMul n (x j₁ hj₁t)
                (∏ u ∈ t.attach.erase ⟨j₁, hj₁t⟩, x u.1 u.2) :=
              (Finset.mul_prod_erase t.attach (fun u ↦ x u.1 u.2) hj₁a).symm
            rw [hy_eq]
            exact I.binMul_mem_right (hxI j₁ hj₁t) _
          have hy_mem_t : ∀ j ∈ t, y ∈ P j := by
            intro j hjt
            have hja : (⟨j, hjt⟩ : {u // u ∈ t}) ∈ t.attach := Finset.mem_attach t ⟨j, hjt⟩
            have hy_eq : y = NaryMul.binMul n (x j hjt)
                (∏ u ∈ t.attach.erase ⟨j, hjt⟩, x u.1 u.2) :=
              (Finset.mul_prod_erase t.attach (fun u ↦ x u.1 u.2) hja).symm
            rw [hy_eq]
            exact (P j).binMul_mem_right (hxPj j hjt) _
          obtain ⟨z, hz⟩ := NaryHyperAdd.binHadd_nonempty (m := m) x₀ y
          have hzI : z ∈ I := I.binHadd_subset hx₀I hyI hz
          have hz_u := hsub_s hzI
          simp only [Set.mem_iUnion, exists_prop] at hz_u
          rcases hz_u with ⟨r, hrs, hzr⟩
          by_cases hrio : r = i₀
          · subst hrio
            have hy_rev : y ∈ NaryHyperAdd.binHadd m (-x₀) z :=
              (NaryHyperAdd.mem_binHadd_rev_right).mp hz
            have hy_Pi₀ : y ∈ P r :=
              (P r).binHadd_subset ((P r).neg_mem hx₀_Pi₀) hzr hy_rev
            have hprod_mem : ∀ u : Finset {j // j ∈ t},
                (∏ v ∈ u, x v.1 v.2) ∈ P r → ∃ v ∈ u, x v.1 v.2 ∈ P r := by
              intro u
              induction u using Finset.induction_on with
              | empty =>
                intro h1
                rw [Finset.prod_empty] at h1
                exact absurd (MNHyperideal.eq_top_of_one_mem h1) (hPs r hrs).ne_top
              | @insert v u hvu ihu =>
                intro hins
                rw [Finset.prod_insert hvu] at hins
                rcases ((isNaryPrime_iff_binMul.mp (hPs r hrs)).2 _ _ hins) with hv | hu
                · exact ⟨v, Finset.mem_insert_self v u, hv⟩
                · rcases ihu hu with ⟨w, hwu, hw⟩
                  exact ⟨w, Finset.mem_insert_of_mem hwu, hw⟩
            rcases hprod_mem t.attach hy_Pi₀ with ⟨v, _, hv⟩
            exact absurd hv (hxPi₀ v.1 v.2)
          · have hrt : r ∈ t := Finset.mem_erase.mpr ⟨hrio, hrs⟩
            have hx₀_rev : x₀ ∈ NaryHyperAdd.binHadd m z (-y) :=
              (NaryHyperAdd.mem_binHadd_rev_left).mp hz
            have hx₀_Pr : x₀ ∈ P r :=
              (P r).binHadd_subset hzr ((P r).neg_mem (hy_mem_t r hrt)) hx₀_rev
            exact absurd hx₀_Pr (hx₀_not r hrt)

/-- Specialization of `prime_avoidance` to a `Fin n`-indexed family of $n$-ary prime
hyperideals. -/
theorem prime_avoidance_fin (P : Fin n → MNHyperideal R m n) (hP : ∀ i : Fin n, IsNaryPrime (P i))
    (I : MNHyperideal R m n) (hsub : (I : Set R) ⊆ ⋃ i : Fin n, (P i : Set R)) :
    ∃ i : Fin n, I ≤ P i := by
  have hsub' : (I : Set R) ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)), (P i : Set R) := by
    simpa using hsub
  rcases prime_avoidance Finset.univ P (fun i _ ↦ hP i) I hsub' with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

end PrimeAvoidance

/-! ### Section 4: $n$-ary Primary Hyperideals -/

section Primary
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- A hyperideal `I` is $n$-ary primary if `I` is proper and whenever `NaryMul.nmul x ∈ I` for
`x : Fin n → R`, for every index `i : Fin n` either `x i ∈ I` or
`NaryMul.nmul (Function.update x i 1) ∈ hyperidealRadical I`. -/
def IsNaryPrimary (I : MNHyperideal R m n) : Prop :=
  I.IsProper ∧ ∀ x : Fin n → R, NaryMul.nmul x ∈ I →
    ∀ i : Fin n, x i ∈ I ∨ NaryMul.nmul (Function.update x i 1) ∈ hyperidealRadical I

/-- Definitional unfolding of `IsNaryPrimary`. -/
theorem isNaryPrimary_def (I : MNHyperideal R m n) :
    IsNaryPrimary I ↔
      I.IsProper ∧ ∀ x : Fin n → R, NaryMul.nmul x ∈ I →
        ∀ i : Fin n, x i ∈ I ∨ NaryMul.nmul (Function.update x i 1) ∈ hyperidealRadical I :=
  Iff.rfl

/-- An $n$-ary primary hyperideal is proper. -/
theorem IsNaryPrimary.isProper {I : MNHyperideal R m n} (hI : IsNaryPrimary I) : I.IsProper :=
  hI.1

/-- An $n$-ary primary hyperideal is not `⊤`. -/
theorem IsNaryPrimary.ne_top {I : MNHyperideal R m n} (hI : IsNaryPrimary I) : I ≠ ⊤ :=
  MNHyperideal.isProper_iff_ne_top.mp hI.1

/-- Elementwise primary condition at index `i : Fin n`. -/
theorem IsNaryPrimary.nmul_mem {I : MNHyperideal R m n} (hI : IsNaryPrimary I)
    {x : Fin n → R} (hx : NaryMul.nmul x ∈ I) (i : Fin n) :
    x i ∈ I ∨ NaryMul.nmul (Function.update x i 1) ∈ hyperidealRadical I :=
  hI.2 x hx i

/-- Binary multiplication characterization of $n$-ary primary hyperideals: `I.IsProper` and
whenever `NaryMul.binMul n a b ∈ I`, either `a ∈ I` or `b ∈ hyperidealRadical I`. -/
theorem isNaryPrimary_iff_binMul {I : MNHyperideal R m n} :
    IsNaryPrimary I ↔
      I.IsProper ∧ ∀ a b : R, NaryMul.binMul n a b ∈ I → a ∈ I ∨ b ∈ hyperidealRadical I := by
  have hn : 2 ≤ n := UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n)
  refine ⟨fun hI ↦ ⟨hI.1, fun a b hab ↦ ?_⟩, fun ⟨hprop, hbin⟩ ↦ ⟨hprop, fun x hx i ↦ ?_⟩⟩
  · let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
    let i₁ : Fin n := ⟨1, hn⟩
    rcases hI.2 (pairConst n a b 1) hab i₀ with ha | hb
    · simpa [pairConst_apply, i₀] using Or.inl ha
    · have hupd : Function.update (pairConst n a b 1) i₀ 1 =
          constWith n (1 : R) i₁ b := by
        ext j
        by_cases hj0 : j = i₀
        · subst hj0
          have hne : i₀ ≠ i₁ := fun h ↦ by simp [Fin.ext_iff, i₀, i₁] at h
          simp [hne]
        · rw [Function.update_of_ne hj0]
          simp only [pairConst_apply, constWith_apply]
          by_cases hj1 : j = i₁
          · subst hj1; simp [i₁]
          · have hne0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have hne1 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
            simp [hj1, hne0, hne1]
      rw [hupd, UnitalCommKrasnerMNHyperring.nmul_constWith_one (m := m)] at hb
      exact .inr hb
  · rw [UnitalCommKrasnerMNHyperring.nmul_eq_binMul_erase (m := m) x i] at hx
    exact hbin (x i) (NaryMul.nmul (Function.update x i 1)) hx

/-- Every $n$-ary prime hyperideal is $n$-ary primary. -/
theorem IsNaryPrime.isNaryPrimary {I : MNHyperideal R m n} (hI : IsNaryPrime I) :
    IsNaryPrimary I := by
  refine isNaryPrimary_iff_binMul.mpr ⟨hI.isProper, fun a b hab ↦ ?_⟩
  rcases (isNaryPrime_iff_binMul.mp hI).2 a b hab with ha | hb
  · exact .inl ha
  · exact .inr (le_hyperidealRadical I hb)

private lemma binPow_one_left (k : ℕ) : NaryMul.binPow n (1 : R) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [NaryMul.binPow_succ, ih, UnitalCommKrasnerMNHyperring.binMul_one (m := m)]

/-- The radical ${\sqrt I}^{(m,n)}$ of an $n$-ary primary hyperideal `I` is $n$-ary prime. -/
theorem IsNaryPrimary.hyperidealRadical_isNaryPrime {I : MNHyperideal R m n}
    (hI : IsNaryPrimary I) : IsNaryPrime (hyperidealRadical I) := by
  refine isNaryPrime_iff_binMul.mpr ⟨fun htop ↦ ?_, fun a b hab ↦ ?_⟩
  · have h1 : (1 : R) ∈ hyperidealRadical I := htop ▸ trivial
    obtain ⟨k, _, hk1⟩ := mem_hyperidealRadical_iff_exists_binPow.mp h1
    rw [binPow_one_left (m := m)] at hk1
    exact hI.isProper.one_notMem hk1
  · by_cases ha : a ∈ hyperidealRadical I
    · exact .inl ha
    · refine .inr ?_
      obtain ⟨k, hk1, hpow⟩ := mem_hyperidealRadical_iff_exists_binPow.mp hab
      rw [UnitalCommKrasnerMNHyperring.binPow_binMul (m := m)] at hpow
      rcases (isNaryPrimary_iff_binMul.mp hI).2 _ _ hpow with hak | hbk
      · exact absurd (mem_hyperidealRadical_iff_exists_binPow.mpr ⟨k, hk1, hak⟩) ha
      · have hb_rad : b ∈ hyperidealRadical (hyperidealRadical I) :=
          mem_hyperidealRadical_iff_exists_binPow.mpr ⟨k, hk1, hbk⟩
        rwa [hyperidealRadical_idem] at hb_rad

end Primary

end Papers.arxiv_2205_15318

end
