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
public import PaperLib.Algebra.Hyperstructure.Nary.Model
public import Papers.arxiv_2205_15318.PrimeRadical
public import Papers.arxiv_2205_15318.Constructions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Erase

/-!
# $n$-ary $S$-Prime Hyperideals in Krasner $(m,n)$-Hyperrings

This module formalizes the theory of $n$-ary $S$-prime hyperideals from Section 3 of
`arXiv:2205.15318` on top of `PaperLib.Algebra.Hyperstructure.Nary`, `PrimeRadical`, and
`Constructions`:

1. **Definition & characterizations (`IsNarySPrime`)**: disjointness `Disjoint (I : Set R) S`
   together with a witness `s ∈ S` such that `nmul x ∈ I` forces `binMul n s (x i) ∈ I` for
   some `i`; induced binary-product characterization (`isNarySPrime_iff_binMul`), colon-prime
   criterion (`isNarySPrime_iff_exists_colon_isNaryPrime`), and hyperideal-product criterion
   (`isNarySPrime_iff_hyperidealProd`) with the `S = {1}` specialization.
2. **Avoidance, radical absorption & functoriality**: subhyperring contraction
   (`IsNarySPrime.comap_subhyperring`), $S$-prime avoidance (`sPrime_avoidance`,
   `sPrime_avoidance_fin`), radical absorption (`sPrime_radical_le`, `sPrime_iInf_radical_le`),
   and homomorphism preimage (`IsNarySPrime.comap`).
3. **Localization, quotients & products**: localization correspondence (`localization_isNaryPrime`,
   `isNarySPrime_of_localization`), quotient hyperring $R/J$ (`quotient_isNarySPrime`), normal
   quotient $[R : I^*]$ (`normalQuotient_isNarySPrime`), binary products (`prodIdeal`,
   `prod_isNarySPrime_iff`), and indexed products (`pi_isNarySPrime_iff`, `pi_fin_isNarySPrime`).

## Main declarations

- `IsNarySPrime`, `isNarySPrime_iff_binMul`, `isNarySPrime_iff_exists_colon_isNaryPrime`:
  $n$-ary $S$-prime hyperideals and their binary and colon-prime characterizations.
- `sPrime_avoidance`, `sPrime_avoidance_fin`, `isNarySPrime_iff_hyperidealProd`:
  $S$-prime avoidance and the hyperideal-product characterization.
- `sPrime_radical_le`, `sPrime_iInf_radical_le`, `IsNarySPrime.comap`:
  radical absorption and preimage under Krasner $(m,n)$-hyperring homomorphisms.
- `localization_isNaryPrime`, `isNarySPrime_of_localization`, `quotient_isNarySPrime`,
  `normalQuotient_isNarySPrime`, `prod_isNarySPrime_iff`, `pi_isNarySPrime_iff`:
  stability under localization, quotients, normal quotients, and finite products.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2205.15318`, Section 3).
  - Line 222 (Definition of $n$-ary $S$-prime hyperideal): `IsNarySPrime`.
  - Line 253 (Theorem `\ref{31}`): `isNarySPrime_iff_exists_colon_isNaryPrime`.
  - Line 260 (Extension to subhyperrings): `IsNarySPrime.comap_subhyperring`.
  - Line 266 (Theorem `\ref{32}`): `sPrime_avoidance_fin`, `sPrime_avoidance`.
  - Line 272 (Theorem `\ref{33}`): `isNarySPrime_iff_hyperidealProd`.
  - Line 280 (Corollary `\ref{34}`): `isNarySPrime_singleton_one`,
    `isNaryPrime_iff_of_sPrime_one`.
  - Line 286 (Theorem `\ref{35}`): `sPrime_radical_le`.
  - Line 292 (Theorem `\ref{36}`): `sPrime_iInf_radical_le`.
  - Line 298 (Theorem `\ref{37}`): `IsNarySPrime.comap`.
  - Lines 305, 313 (Localization theorems): `localization_isNaryPrime`,
    `isNarySPrime_of_localization`.
  - Line 334 (Theorem `\ref{51}`, Quotient $R/J$): `quotient_isNarySPrime`.
  - Line 369 (Normal quotient $[R : I^*]$): `normalQuotient_isNarySPrime`.
  - Lines 392, 400 (Binary & $t$-fold products): `prod_isNarySPrime_iff`, `pi_isNarySPrime_iff`,
    `pi_fin_isNarySPrime`.

## Formalization Notes

- Section 3, line 267 (Theorem `\ref{32}`): the statement prints $P_i$ instead of $I_i$ in
  $g(s, I, 1^{(n-2)}) \subseteq P_i$, matching $I_i$ in its proof (line 270).
- Section 3, line 273 (Theorem `\ref{33}`): the statement prints $g(s, I_i, 1^{(n-1)}) \subseteq I$
  (which has $n+1$ arguments), corrected to $g(s, I_i, 1^{(n-2)}) \subseteq I$ as in line 276.
- Section 3, line 335 (Theorem `\ref{51}`): the set $\bar{S}$ is written with $m$-ary hyperaddition
  over $n$-ary parameters $\{f(s_1^{i-1}, J, s_{i+1}^n)\}$, whereas the proof (line 358) uses the
  canonical coset image `QuotientMN.mkHom J '' S = {f(s, J, 1^{(m-2)}) | s ∈ S}`.
- Section 3, line 396 (Product theorem): the forward proof uses `(s₁, 1_{R₂})`, which assumes
  `1_{R₂} ∈ S₂`; picking an arbitrary element `s₂ ∈ S₂` from `S₂.Nonempty` removes that assumption.
-/

@[expose] public section

namespace Papers.arxiv_2205_15318

open Hyperstructure.Nary
open PaperLib.Hyperstructure.Nary

section Helpers
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- In an $n$-ary multiplicative subset `S` disjoint from a hyperideal `I`, no binary power
`binPow n s k` of an element `s ∈ S` can belong to `I`. -/
theorem binPow_notMem_of_disjoint {S : Set R} (hS : IsNaryMultiplicative n S)
    {I : MNHyperideal R m n} (hdisj : Disjoint (I : Set R) S) {s : R} (hs : s ∈ S)
    (k : ℕ) : NaryMul.binPow n s k ∉ I := by
  intro hmem
  have hn : 2 ≤ n := UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n)
  have hle : k ≤ k * (n - 1) + 1 := by
    have h1 : k * 1 ≤ k * (n - 1) := Nat.mul_le_mul_left k (by omega)
    omega
  have hpowI : NaryMul.binPow n s (k * (n - 1) + 1) ∈ I := by
    rw [show k * (n - 1) + 1 = k + (k * (n - 1) + 1 - k) by omega,
      UnitalCommKrasnerMNHyperring.binPow_add (m := m)]
    exact I.binMul_mem_right hmem _
  have hpowS : NaryMul.binPow n s (k * (n - 1) + 1) ∈ S := by
    rw [← UnitalCommKrasnerMNHyperring.iterNmul_const_eq_binPow (m := m)]
    exact hS.iterNmul_mem k (fun _ ↦ s) (fun _ ↦ hs)
  exact Set.disjoint_left.mp hdisj hpowI hpowS

/-- In an $n$-ary multiplicative subset `S` disjoint from a hyperideal `I`, no binary power
`binPow n s k` of `s ∈ S` belongs to `hyperidealRadical I`. -/
theorem binPow_notMem_hyperidealRadical {S : Set R} (hS : IsNaryMultiplicative n S)
    {I : MNHyperideal R m n} (hdisj : Disjoint (I : Set R) S) {s : R} (hs : s ∈ S)
    (k : ℕ) : NaryMul.binPow n s k ∉ hyperidealRadical I := by
  intro hrad
  obtain ⟨t, _, hpow⟩ := mem_hyperidealRadical_iff_exists_binPow.mp hrad
  rw [← UnitalCommKrasnerMNHyperring.binPow_mul (m := m)] at hpow
  exact binPow_notMem_of_disjoint hS hdisj hs (k * t) hpow

/-- A hyperideal `I` disjoint from an $n$-ary multiplicative subset `S` has disjoint radical
`hyperidealRadical I`. -/
theorem disjoint_hyperidealRadical {S : Set R} (hS : IsNaryMultiplicative n S)
    {I : MNHyperideal R m n} (hdisj : Disjoint (I : Set R) S) :
    Disjoint (hyperidealRadical I : Set R) S := by
  rw [Set.disjoint_left]
  intro s hsrad hsS
  have h1 : NaryMul.binPow n s 1 ∈ hyperidealRadical I := by
    rwa [UnitalCommKrasnerMNHyperring.binPow_one (m := m)]
  exact binPow_notMem_hyperidealRadical hS hdisj hsS 1 h1

end Helpers

/-! ### Section 1: $n$-ary $S$-Prime Hyperideals and Characterizations -/

section SPrimeDef
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [NaryMul R n] [One R]

/-- A hyperideal `I` is $n$-ary $S$-prime (with respect to `S : Set R`) if `Disjoint (I : Set R) S`
and there exists `s ∈ S` such that whenever `NaryMul.nmul x ∈ I`, some factor satisfies
`NaryMul.binMul n s (x i) ∈ I`. -/
def IsNarySPrime (S : Set R) (I : MNHyperideal R m n) : Prop :=
  Disjoint (I : Set R) S ∧ ∃ s ∈ S, ∀ x : Fin n → R,
    NaryMul.nmul x ∈ I → ∃ i : Fin n, NaryMul.binMul n s (x i) ∈ I

/-- Definitional unfolding of `IsNarySPrime`. -/
theorem isNarySPrime_def (S : Set R) (I : MNHyperideal R m n) :
    IsNarySPrime S I ↔
      Disjoint (I : Set R) S ∧ ∃ s ∈ S, ∀ x : Fin n → R,
        NaryMul.nmul x ∈ I → ∃ i : Fin n, NaryMul.binMul n s (x i) ∈ I :=
  Iff.rfl

/-- An $n$-ary $S$-prime hyperideal is disjoint from `S`. -/
theorem IsNarySPrime.disjoint {S : Set R} {I : MNHyperideal R m n} (hI : IsNarySPrime S I) :
    Disjoint (I : Set R) S :=
  hI.1

/-- An $n$-ary $S$-prime hyperideal is proper. -/
theorem IsNarySPrime.isProper {S : Set R} {I : MNHyperideal R m n} (hI : IsNarySPrime S I) :
    I.IsProper := by
  rcases hI.2 with ⟨s, hs, _⟩
  exact MNHyperideal.isProper_iff_exists_notMem.mpr ⟨s, Set.disjoint_right.mp hI.1 hs⟩

end SPrimeDef

section SPrime
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- An $n$-ary prime hyperideal disjoint from a nonempty set `S` is $n$-ary $S$-prime. -/
theorem IsNaryPrime.isNarySPrime {S : Set R} (hSne : S.Nonempty) {I : MNHyperideal R m n}
    (hI : IsNaryPrime I) (hdisj : Disjoint (I : Set R) S) : IsNarySPrime S I := by
  rcases hSne with ⟨s, hs⟩
  refine ⟨hdisj, s, hs, fun x hx ↦ ?_⟩
  rcases hI.nmul_mem hx with ⟨i, hxi⟩
  exact ⟨i, I.binMul_mem_left s hxi⟩

/-- Characterization of $n$-ary $S$-prime hyperideals via the colon hyperideal `I.colon s`:
for `S` $n$-ary multiplicative and `Disjoint (I : Set R) S`, `IsNarySPrime S I` holds iff
`I.colon s` is $n$-ary prime for some `s ∈ S`. -/
theorem isNarySPrime_iff_exists_colon_isNaryPrime {S : Set R} (hS : IsNaryMultiplicative n S)
    {I : MNHyperideal R m n} (hdisj : Disjoint (I : Set R) S) :
    IsNarySPrime S I ↔ ∃ s ∈ S, IsNaryPrime (I.colon s) := by
  refine ⟨fun ⟨_, s, hs, hmem⟩ ↦ ⟨s, hs, isNaryPrime_iff_mem.mpr ⟨?_, fun y hy ↦ ?_⟩⟩,
    fun ⟨s, hs, hp⟩ ↦ ⟨hdisj, s, hs, fun x hx ↦ ?_⟩⟩
  · exact MNHyperideal.isProper_iff_ne_top.mp
      (MNHyperideal.colon_isProper_iff.mpr (Set.disjoint_right.mp hdisj hs))
  · have hn : 2 ≤ n := UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n)
    let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
    have hyI : NaryMul.binMul n s (NaryMul.nmul y) ∈ I :=
      MNHyperideal.mem_colon_iff_left.mp hy
    have hupd : NaryMul.nmul (Function.update y i₀ (NaryMul.binMul n s (y i₀))) ∈ I := by
      rw [UnitalCommKrasnerMNHyperring.nmul_eq_binMul_erase (m := m) _ i₀]
      have heq : Function.update (Function.update y i₀ (NaryMul.binMul n s (y i₀))) i₀ 1 =
          Function.update y i₀ 1 := by
        ext j; by_cases hj : j = i₀ <;> simp [hj]
      rw [heq, Function.update_self, UnitalCommKrasnerMNHyperring.binMul_assoc (m := m),
        ← UnitalCommKrasnerMNHyperring.nmul_eq_binMul_erase (m := m) y i₀]
      exact hyI
    rcases hmem _ hupd with ⟨i, hi⟩
    rcases eq_or_ne i i₀ with rfl | hio
    · rw [Function.update_self, ← UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)] at hi
      have h2 : NaryMul.binPow n s 2 = NaryMul.binMul n s s := by
        rw [NaryMul.binPow_succ, UnitalCommKrasnerMNHyperring.binPow_one (m := m)]
      have hbin : NaryMul.binMul n (NaryMul.binPow n s 2) (y i₀) ∈ I := by rwa [h2]
      have hpair : NaryMul.nmul (pairConst n (NaryMul.binPow n s 2) (y i₀) 1) ∈ I := by
        rwa [← NaryMul.binMul_def]
      rcases hmem _ hpair with ⟨j, hj⟩
      simp only [pairConst_apply] at hj
      split_ifs at hj with hj0 hj1
      · have hs3 : NaryMul.binPow n s 3 ∈ I := by
          simpa [NaryMul.binPow_succ, UnitalCommKrasnerMNHyperring.binPow_one (m := m),
            UnitalCommKrasnerMNHyperring.binMul_comm (m := m)] using hj
        exact absurd hs3 (binPow_notMem_of_disjoint hS hdisj hs 3)
      · exact ⟨i₀, MNHyperideal.mem_colon_iff_left.mpr hj⟩
      · rw [UnitalCommKrasnerMNHyperring.binMul_one (m := m)] at hj
        exact absurd hj (Set.disjoint_right.mp hdisj hs)
    · rw [Function.update_of_ne hio] at hi
      exact ⟨i, MNHyperideal.mem_colon_iff_left.mpr hi⟩
  · have hx' : NaryMul.nmul x ∈ I.colon s := MNHyperideal.le_colon I s hx
    rcases hp.nmul_mem hx' with ⟨i, hi⟩
    exact ⟨i, MNHyperideal.mem_colon_iff_left.mp hi⟩

/-- Binary multiplication characterization of $n$-ary $S$-prime hyperideals: when `S` is
$n$-ary multiplicative, `IsNarySPrime S I` holds iff `Disjoint (I : Set R) S` and some `s ∈ S`
satisfies `∀ a b, binMul n a b ∈ I → binMul n s a ∈ I ∨ binMul n s b ∈ I`. -/
theorem isNarySPrime_iff_binMul {S : Set R} (hS : IsNaryMultiplicative n S)
    {I : MNHyperideal R m n} :
    IsNarySPrime S I ↔
      Disjoint (I : Set R) S ∧ ∃ s ∈ S, ∀ a b : R,
        NaryMul.binMul n a b ∈ I → NaryMul.binMul n s a ∈ I ∨ NaryMul.binMul n s b ∈ I := by
  refine ⟨fun hI ↦ ?_, fun ⟨hdisj, s, hs, hbin⟩ ↦ ?_⟩
  · rcases (isNarySPrime_iff_exists_colon_isNaryPrime hS hI.1).mp hI with ⟨s, hs, hp⟩
    refine ⟨hI.1, s, hs, fun a b hab ↦ ?_⟩
    rcases (isNaryPrime_iff_binMul.mp hp).2 a b (MNHyperideal.le_colon I s hab) with ha | hb
    · exact .inl (MNHyperideal.mem_colon_iff_left.mp ha)
    · exact .inr (MNHyperideal.mem_colon_iff_left.mp hb)
  · have hs2 : ∀ r : R,
        NaryMul.binMul n s (NaryMul.binMul n s r) ∈ I → NaryMul.binMul n s r ∈ I := by
      intro r hr
      have h2 : NaryMul.binPow n s 2 = NaryMul.binMul n s s := by
        rw [NaryMul.binPow_succ, UnitalCommKrasnerMNHyperring.binPow_one (m := m)]
      have hr' : NaryMul.binMul n (NaryMul.binPow n s 2) r ∈ I := by
        rwa [h2, UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)]
      rcases hbin _ _ hr' with hs3 | hsr
      · have hs3' : NaryMul.binPow n s 3 ∈ I := by
          simpa [NaryMul.binPow_succ, UnitalCommKrasnerMNHyperring.binPow_one (m := m),
            UnitalCommKrasnerMNHyperring.binMul_comm (m := m)] using hs3
        exact absurd hs3' (binPow_notMem_of_disjoint hS hdisj hs 3)
      · exact hsr
    refine ⟨hdisj, s, hs, fun x hx ↦ ?_⟩
    classical
    let _ : CommMonoidWithZero R := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n
    let _ : Nonempty (Fin n) :=
      ⟨⟨0, lt_of_lt_of_le (by decide)
        (UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n))⟩⟩
    rw [UnitalCommKrasnerMNHyperring.nmul_eq_prod (m := m)] at hx
    have hfin : ∀ u : Finset (Fin n), u.Nonempty →
        NaryMul.binMul n s (∏ i ∈ u, x i) ∈ I → ∃ i ∈ u, NaryMul.binMul n s (x i) ∈ I := by
      intro u hu
      induction u using Finset.induction_on with
      | empty => exact absurd hu Finset.not_nonempty_empty
      | @insert a u ha ih =>
        intro hins
        rcases u.eq_empty_or_nonempty with rfl | hune
        · rw [Finset.prod_insert ha, Finset.prod_empty] at hins
          change NaryMul.binMul n s (NaryMul.binMul n (x a) 1) ∈ I at hins
          rw [UnitalCommKrasnerMNHyperring.binMul_one (m := m)] at hins
          exact ⟨a, Finset.mem_singleton_self a, hins⟩
        · rw [Finset.prod_insert ha] at hins
          change NaryMul.binMul n s (NaryMul.binMul n (x a) (∏ i ∈ u, x i)) ∈ I at hins
          rw [← UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)] at hins
          rcases hbin _ _ hins with hsa | hsu
          · exact ⟨a, Finset.mem_insert_self a u, hs2 (x a) hsa⟩
          · rcases ih hune hsu with ⟨i, hiu, hsi⟩
            exact ⟨i, Finset.mem_insert_of_mem hiu, hsi⟩
    rcases hfin Finset.univ Finset.univ_nonempty (I.binMul_mem_left s hx) with ⟨i, _, hi⟩
    exact ⟨i, hi⟩

/-- Hyperideal-product characterization of $n$-ary $S$-prime hyperideals: `IsNarySPrime S I`
holds iff `Disjoint (I : Set R) S` and some `s ∈ S` satisfies that `hyperidealProd U ≤ I` implies
`∀ a ∈ U i, binMul n s a ∈ I` for some `i : Fin n`. -/
theorem isNarySPrime_iff_hyperidealProd {S : Set R} {I : MNHyperideal R m n} :
    IsNarySPrime S I ↔
      Disjoint (I : Set R) S ∧ ∃ s ∈ S, ∀ U : Fin n → MNHyperideal R m n,
        MNHyperideal.hyperidealProd U ≤ I → ∃ i : Fin n, ∀ a ∈ U i, NaryMul.binMul n s a ∈ I := by
  let _ : CommMonoidWithZero R := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n
  refine ⟨fun ⟨hdisj, s, hs, hmem⟩ ↦ ⟨hdisj, s, hs, fun U hU ↦ ?_⟩,
    fun ⟨hdisj, s, hs, hprod⟩ ↦ ⟨hdisj, s, hs, fun x hx ↦ ?_⟩⟩
  · by_contra hnot
    push Not at hnot
    have hex : ∀ i : Fin n, ∃ a ∈ U i, NaryMul.binMul n s a ∉ I := fun i ↦ hnot i
    choose a haU haI using hex
    have hnm : NaryMul.nmul a ∈ I := hU (MNHyperideal.nmul_mem_hyperidealProd haU)
    rcases hmem a hnm with ⟨i, hi⟩
    exact haI i hi
  · let U : Fin n → MNHyperideal R m n := fun i ↦ MNHyperideal.span {x i}
    have hU : MNHyperideal.hyperidealProd U ≤ I := by
      refine MNHyperideal.hyperidealProd_le_iff.mpr ?_
      rintro z ⟨y, hy, rfl⟩
      have hrep : ∀ i : Fin n, ∃ r : R, NaryMul.binMul n r (x i) = y i :=
        fun i ↦ MNHyperideal.mem_span_singleton.mp (hy i)
      choose r hr using hrep
      have heq : NaryMul.nmul y = NaryMul.binMul n (NaryMul.nmul r) (NaryMul.nmul x) := by
        rw [UnitalCommKrasnerMNHyperring.nmul_eq_prod (m := m),
          UnitalCommKrasnerMNHyperring.nmul_eq_prod (m := m),
          UnitalCommKrasnerMNHyperring.nmul_eq_prod (m := m)]
        change (∏ i : Fin n, y i) = (∏ i : Fin n, r i) * ∏ i : Fin n, x i
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ (hr i).symm
      rw [heq]
      exact I.binMul_mem_left (NaryMul.nmul r) hx
    rcases hprod U hU with ⟨i, hi⟩
    exact ⟨i, hi (x i) (MNHyperideal.subset_span rfl)⟩

/-- `{1}`-primeness coincides with $n$-ary primeness. -/
theorem isNarySPrime_singleton_one {I : MNHyperideal R m n} :
    IsNarySPrime ({1} : Set R) I ↔ IsNaryPrime I := by
  rw [isNaryPrime_iff_mem, isNarySPrime_def]
  refine ⟨fun ⟨hdisj, s, hs, hmem⟩ ↦ ?_, fun ⟨hne, hmem⟩ ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    refine ⟨fun htop ↦ Set.disjoint_left.mp hdisj (htop ▸ MNHyperideal.mem_top 1) rfl,
      fun x hx ↦ ?_⟩
    simpa [UnitalCommKrasnerMNHyperring.one_binMul (m := m)] using hmem x hx
  · have h1not : (1 : R) ∉ I := (MNHyperideal.isProper_iff_ne_top.mpr hne).one_notMem
    refine ⟨Set.disjoint_singleton_right.mpr h1not, 1, rfl, fun x hx ↦ ?_⟩
    simpa [UnitalCommKrasnerMNHyperring.one_binMul (m := m)] using hmem x hx

/-- Specialization of `isNarySPrime_iff_hyperidealProd` to `S = {1}` recovering the
hyperideal-product characterization of $n$-ary prime hyperideals. -/
theorem isNaryPrime_iff_of_sPrime_one {I : MNHyperideal R m n} :
    IsNaryPrime I ↔
      I.IsProper ∧ ∀ U : Fin n → MNHyperideal R m n,
        MNHyperideal.hyperidealProd U ≤ I → ∃ i : Fin n, U i ≤ I := by
  rw [← isNarySPrime_singleton_one, isNarySPrime_iff_hyperidealProd]
  refine ⟨fun ⟨hdisj, s, hs, hprod⟩ ↦ ⟨?_, fun U hU ↦ ?_⟩,
    fun ⟨hprop, hprod⟩ ↦ ⟨Set.disjoint_singleton_right.mpr hprop.one_notMem, 1, rfl, fun U hU ↦ ?_⟩⟩
  · exact MNHyperideal.isProper_iff_one_notMem.mpr (Set.disjoint_right.mp hdisj rfl)
  · rw [Set.mem_singleton_iff] at hs; subst hs
    rcases hprod U hU with ⟨i, hi⟩
    exact ⟨i, fun a ha ↦ by simpa [UnitalCommKrasnerMNHyperring.one_binMul (m := m)] using hi a ha⟩
  · rcases hprod U hU with ⟨i, hi⟩
    exact ⟨i, fun a ha ↦ by simpa [UnitalCommKrasnerMNHyperring.one_binMul (m := m)] using hi ha⟩

end SPrime

/-! ### Section 2: Subhyperrings, Avoidance, Radicals, and Homomorphisms -/

section Structural
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- Contraction of an $n$-ary $S$-prime hyperideal of `R` to a subhyperring `Rsub` containing `S`
is $n$-ary $S$-prime in `Rsub`. -/
theorem IsNarySPrime.comap_subhyperring (Rsub : KrasnerMNSubhyperring R m n)
    {S : Set ↥Rsub} {I : MNHyperideal R m n} (hI : IsNarySPrime (Rsub.subtype '' S) I) :
    IsNarySPrime S (I.comap Rsub.subtype) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hxI hxS
    exact Set.disjoint_left.mp hI.1 hxI ⟨x, hxS, rfl⟩
  · rcases hI.2 with ⟨_, ⟨s, hsS, rfl⟩, hs'⟩
    refine ⟨s, hsS, fun x hx ↦ ?_⟩
    have hnx : NaryMul.nmul (Rsub.subtype ∘ x) ∈ I := by
      rw [← Rsub.subtype.map_nmul]; exact hx
    rcases hs' _ hnx with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [MNHyperideal.mem_comap]
    have hpc : (fun j ↦ (pairConst n s (x i) 1 j).1) =
        pairConst n (Rsub.subtype s) (Rsub.subtype (x i)) 1 := by
      ext j; simp only [pairConst_apply]; split_ifs <;> rfl
    change (NaryMul.binMul n s (x i)).1 ∈ I
    rwa [NaryMul.binMul_def, Rsub.coe_nmul, hpc, ← NaryMul.binMul_def]

/-- **$S$-Prime Avoidance**: if a hyperideal `I` is covered by a finite union of $n$-ary
$S$-prime hyperideals `⋃ i ∈ idx, P i`, then `g(s, I, 1^{(n-2)}) ⊆ P i` for some `i ∈ idx` and
some `s ∈ S`. -/
theorem sPrime_avoidance {ι : Type*} (idx : Finset ι) {S : Set R} (hS : IsNaryMultiplicative n S)
    (P : ι → MNHyperideal R m n) (hP : ∀ i ∈ idx, IsNarySPrime S (P i))
    (I : MNHyperideal R m n) (hsub : (I : Set R) ⊆ ⋃ i ∈ idx, (P i : Set R)) :
    ∃ i ∈ idx, ∃ s ∈ S, ∀ a ∈ I, NaryMul.binMul n s a ∈ P i := by
  classical
  have hex : ∀ i : ι, ∃ s : R, i ∈ idx → s ∈ S ∧ IsNaryPrime ((P i).colon s) := by
    intro i
    by_cases hi : i ∈ idx
    · obtain ⟨s, hs, hp⟩ := (isNarySPrime_iff_exists_colon_isNaryPrime hS (hP i hi).1).mp (hP i hi)
      exact ⟨s, fun _ ↦ ⟨hs, hp⟩⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose s hs using hex
  have hsub' : (I : Set R) ⊆ ⋃ i ∈ idx, ((P i).colon (s i) : Set R) := by
    intro a ha
    rcases Set.mem_iUnion₂.mp (hsub ha) with ⟨i, hi, hai⟩
    exact Set.mem_iUnion₂.mpr ⟨i, hi, MNHyperideal.le_colon (P i) (s i) hai⟩
  rcases prime_avoidance idx (fun i ↦ (P i).colon (s i)) (fun i hi ↦ (hs i hi).2) I hsub' with
    ⟨i, hi, hle⟩
  exact ⟨i, hi, s i, (hs i hi).1, fun a ha ↦ MNHyperideal.mem_colon_iff_left.mp (hle ha)⟩

/-- **$S$-Prime Avoidance** for a `Fin n`-indexed family of $n$-ary $S$-prime hyperideals. -/
theorem sPrime_avoidance_fin {S : Set R} (hS : IsNaryMultiplicative n S)
    (P : Fin n → MNHyperideal R m n) (hP : ∀ i : Fin n, IsNarySPrime S (P i))
    (I : MNHyperideal R m n) (hsub : (I : Set R) ⊆ ⋃ i : Fin n, (P i : Set R)) :
    ∃ i : Fin n, ∃ s ∈ S, ∀ a ∈ I, NaryMul.binMul n s a ∈ P i := by
  have hsub' : (I : Set R) ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)), (P i : Set R) := by
    simpa using hsub
  rcases sPrime_avoidance Finset.univ hS P (fun i _ ↦ hP i) I hsub' with ⟨i, _, s, hs, h⟩
  exact ⟨i, s, hs, h⟩

/-- If `I` is an $n$-ary $S$-prime hyperideal and `J ≤ I`, then there exists `s ∈ S` such that
`g(s, hyperidealRadical J, 1^{(n-2)}) ⊆ I`. -/
theorem sPrime_radical_le {S : Set R} (hS : IsNaryMultiplicative n S) {I J : MNHyperideal R m n}
    (hI : IsNarySPrime S I) (hJI : J ≤ I) :
    ∃ s ∈ S, ∀ a ∈ hyperidealRadical J, NaryMul.binMul n s a ∈ I := by
  rcases (isNarySPrime_iff_exists_colon_isNaryPrime hS hI.1).mp hI with ⟨s, hs, hp⟩
  refine ⟨s, hs, fun a ha ↦ ?_⟩
  have hJcol : J ≤ I.colon s := hJI.trans (I.le_colon s)
  exact MNHyperideal.mem_colon_iff_left.mp (mem_hyperidealRadical.mp ha (I.colon s) hp hJcol)

/-- For a `Fin n`-indexed family of $n$-ary $S$-prime hyperideals `I : Fin n → MNHyperideal R m n`,
there exists `s ∈ S` such that `g(s, hyperidealRadical (⨅ i, I i), 1^{(n-2)}) ⊆ ⨅ i, I i`. -/
theorem sPrime_iInf_radical_le {S : Set R} (hS : IsNaryMultiplicative n S)
    (I : Fin n → MNHyperideal R m n) (hI : ∀ i : Fin n, IsNarySPrime S (I i)) :
    ∃ s ∈ S, ∀ a ∈ hyperidealRadical (⨅ i, I i), NaryMul.binMul n s a ∈ ⨅ i, I i := by
  have hex : ∀ i : Fin n, ∃ s ∈ S, ∀ a ∈ hyperidealRadical (I i), NaryMul.binMul n s a ∈ I i :=
    fun i ↦ sPrime_radical_le hS (hI i) le_rfl
  choose s hsS hs_abs using hex
  refine ⟨NaryMul.nmul s, hS.nmul_mem hsS, fun a ha ↦ MNHyperideal.mem_iInf.mpr fun i ↦ ?_⟩
  rw [hyperidealRadical_iInf_fin, MNHyperideal.mem_iInf] at ha
  have hs_eq : NaryMul.nmul s =
      NaryMul.binMul n (NaryMul.nmul (Function.update s i 1)) (s i) := by
    rw [UnitalCommKrasnerMNHyperring.nmul_eq_binMul_erase (m := m) s i,
      UnitalCommKrasnerMNHyperring.binMul_comm (m := m)]
  rw [hs_eq, UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)]
  exact (I i).binMul_mem_left _ (hs_abs i a (ha i))

end Structural

section ComapHelpers
variable {R₂ : Type*} {m n : ℕ}
  [CanonicalNaryHypergroup R₂ m] [CommNarySemigroup R₂ n] [One R₂]
  [instU2 : UnitalCommKrasnerMNHyperring R₂ m n]
include instU2

private lemma nmul_pairConst_eq_binMul_left (x y z : R₂) :
    ∃ r : R₂, NaryMul.nmul (pairConst n x y z) =
      NaryMul.binMul n (NaryMul.binMul n x y) r := by
  classical
  let _ : CommMonoidWithZero R₂ := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R₂ m n
  have hn : 2 ≤ n := UnitalCommKrasnerMNHyperring.two_le_n (R := R₂) (m := m) (n := n)
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hne : i₁ ∈ (Finset.univ : Finset (Fin n)).erase i₀ :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [i₀, i₁]), Finset.mem_univ i₁⟩
  refine ⟨∏ j ∈ ((Finset.univ : Finset (Fin n)).erase i₀).erase i₁,
      pairConst n x y z j, ?_⟩
  rw [UnitalCommKrasnerMNHyperring.nmul_eq_prod (m := m)]
  change (∏ j : Fin n, pairConst n x y z j) =
    (x * y) * ∏ j ∈ ((Finset.univ : Finset (Fin n)).erase i₀).erase i₁, pairConst n x y z j
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin n)).erase i₀) _ hne, ← mul_assoc]
  have hi₀ : pairConst n x y z i₀ = x := by simp [pairConst_apply, i₀]
  have hi₁ : pairConst n x y z i₁ = y := by simp [pairConst_apply, i₁]
  rw [hi₀, hi₁]

end ComapHelpers

section Comap
variable {R₁ R₂ : Type*} {m n : ℕ}
  [CanonicalNaryHypergroup R₁ m] [CommNarySemigroup R₁ n] [One R₁]
  [CanonicalNaryHypergroup R₂ m] [CommNarySemigroup R₂ n] [One R₂]
  [instU2 : UnitalCommKrasnerMNHyperring R₂ m n]
include instU2

/-- Preimage of an $n$-ary `(h '' S)`-prime hyperideal along a `KrasnerMNHom` `h` is $n$-ary
`S`-prime in `R₁`. -/
theorem IsNarySPrime.comap (h : KrasnerMNHom R₁ R₂ m n) {S : Set R₁} {I₂ : MNHyperideal R₂ m n}
    (hI₂ : IsNarySPrime (h '' S) I₂) : IsNarySPrime S (I₂.comap h) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hxI hxS
    exact Set.disjoint_left.mp hI₂.1 hxI ⟨x, hxS, rfl⟩
  · rcases hI₂.2 with ⟨_, ⟨s, hsS, rfl⟩, hs'⟩
    refine ⟨s, hsS, fun x hx ↦ ?_⟩
    have hnx : NaryMul.nmul (h ∘ x) ∈ I₂ := by
      rw [← h.map_nmul]; exact hx
    rcases hs' _ hnx with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [MNHyperideal.mem_comap, NaryMul.binMul_def, h.map_nmul]
    have hpc : (h ∘ pairConst n s (x i) 1) =
        pairConst n (h s) (h (x i)) (h 1) := by
      ext j; simp only [Function.comp_apply, pairConst_apply]; split_ifs <;> rfl
    obtain ⟨r, hr⟩ := nmul_pairConst_eq_binMul_left (m := m) (n := n) (h s) (h (x i)) (h 1)
    rw [hpc, hr]
    exact I₂.binMul_mem_right hi r

end Comap

/-! ### Section 3: Localization, Quotients, and Products -/

section Localization
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- If `1 ∈ S` and `I` is $n$-ary $S$-prime, then `LocalizationMN.ideal hS h1 I` is an $n$-ary
prime hyperideal of `LocalizationMN R m hS h1`. -/
theorem localization_isNaryPrime {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    {I : MNHyperideal R m n} (hI : IsNarySPrime S I) :
    IsNaryPrime (LocalizationMN.ideal (m := m) hS h1 I) := by
  refine isNaryPrime_iff_binMul.mpr ⟨fun htop ↦ ?_, fun a b hab ↦ ?_⟩
  · have hmem : LocalizationMN.mk (m := m) hS h1 1 ⟨1, h1⟩ ∈ LocalizationMN.ideal hS h1 I :=
      htop ▸ MNHyperideal.mem_top _
    rw [LocalizationMN.mem_ideal_mk_iff] at hmem
    rcases hmem with ⟨t, htS, htI⟩
    rw [UnitalCommKrasnerMNHyperring.binMul_one (m := m)] at htI
    exact Set.disjoint_left.mp hI.1 htI htS
  · rcases (isNarySPrime_iff_binMul hS).mp hI with ⟨_, s, hsS, hbin⟩
    rcases @Quotient.exists_rep _ (fracSetoid (m := m) hS h1) a with ⟨⟨a₁, s₁⟩, ha⟩
    rcases @Quotient.exists_rep _ (fracSetoid (m := m) hS h1) b with ⟨⟨b₁, s₂⟩, hb⟩
    change LocalizationMN.mk (m := m) hS h1 a₁ s₁ = a at ha
    change LocalizationMN.mk (m := m) hS h1 b₁ s₂ = b at hb
    rw [← ha, ← hb, LocalizationMN.binMul_mk, LocalizationMN.mem_ideal_mk_iff] at hab
    rcases hab with ⟨t, htS, htab⟩
    rw [← UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)] at htab
    rcases hbin _ _ htab with hta | hsb
    · rw [← UnitalCommKrasnerMNHyperring.binMul_assoc (m := m),
        UnitalCommKrasnerMNHyperring.binMul_comm (m := m) s t] at hta
      left
      rw [← ha, LocalizationMN.mem_ideal_mk_iff]
      exact ⟨NaryMul.binMul n t s, hS.binMul_mem h1 htS hsS, hta⟩
    · right
      rw [← hb, LocalizationMN.mem_ideal_mk_iff]
      exact ⟨s, hsS, hsb⟩

/-- Converse localization theorem: if `S⁻¹I` is $n$-ary prime and `(S⁻¹I).comap mkHom = I.colon s`
for some `s ∈ S`, with `Disjoint (I : Set R) S`, then `I` is $n$-ary $S$-prime. -/
theorem isNarySPrime_of_localization {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    {I : MNHyperideal R m n} (hdisj : Disjoint (I : Set R) S)
    (hp : IsNaryPrime (LocalizationMN.ideal (m := m) hS h1 I))
    {s : R} (hs : s ∈ S)
    (hcomap : MNHyperideal.comap (LocalizationMN.mkHom (m := m) hS h1)
      (LocalizationMN.ideal hS h1 I) = I.colon s) :
    IsNarySPrime S I := by
  refine ⟨hdisj, s, hs, fun x hx ↦ ?_⟩
  have hnm : NaryMul.nmul (LocalizationMN.mkHom (m := m) hS h1 ∘ x) ∈
      LocalizationMN.ideal hS h1 I := by
    rw [← (LocalizationMN.mkHom (m := m) hS h1).map_nmul, LocalizationMN.mkHom_apply,
      LocalizationMN.mem_ideal_mk_iff]
    exact ⟨1, h1, by rwa [UnitalCommKrasnerMNHyperring.one_binMul (m := m)]⟩
  rcases hp.nmul_mem hnm with ⟨i, hi⟩
  have hcol : x i ∈ I.colon s := by
    rw [← hcomap, MNHyperideal.mem_comap]
    exact hi
  exact ⟨i, MNHyperideal.mem_colon_iff_left.mp hcol⟩

end Localization

section Quotients
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

private lemma quotient_binMul_mk (J : MNHyperideal R m n) (a b : R) :
    NaryMul.binMul n (QuotientMN.mk J a) (QuotientMN.mk J b) =
      QuotientMN.mk J (NaryMul.binMul n a b) := by
  rw [NaryMul.binMul_def, NaryMul.binMul_def, ← QuotientMN.nmul_mk]
  congr 1; ext j; simp only [pairConst_apply]; split_ifs <;> rfl

/-- Quotient stability (`Theorem \ref{51}`): if `J ≤ I` and `I` is $n$-ary $S$-prime in `R`, then
`QuotientMN.mapIdeal J I hJI` is $n$-ary `(QuotientMN.mkHom J '' S)`-prime in `QuotientMN J`. -/
theorem quotient_isNarySPrime {S : Set R} {J I : MNHyperideal R m n} (hJI : J ≤ I)
    (hI : IsNarySPrime S I) :
    IsNarySPrime (QuotientMN.mkHom J '' S) (QuotientMN.mapIdeal J I hJI) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ hxI ⟨s, hsS, rfl⟩
    rw [SetLike.mem_coe, QuotientMN.mkHom_apply, QuotientMN.mem_mapIdeal_iff hJI] at hxI
    exact Set.disjoint_left.mp hI.1 hxI hsS
  · rcases hI.2 with ⟨s, hsS, hs⟩
    refine ⟨QuotientMN.mkHom J s, ⟨s, hsS, rfl⟩, fun x hx ↦ ?_⟩
    choose a ha using fun i ↦ QuotientMN.mk_surjective J (x i)
    have hxa : x = fun i ↦ QuotientMN.mk J (a i) := funext fun i ↦ (ha i).symm
    rw [hxa, QuotientMN.nmul_mk, QuotientMN.mem_mapIdeal_iff hJI] at hx
    rcases hs a hx with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [← ha i, QuotientMN.mkHom_apply, quotient_binMul_mk, QuotientMN.mem_mapIdeal_iff hJI]
    exact hi

/-- Normal quotient stability: if `I ≤ J` and `J` is $n$-ary $S$-prime in `R`, then
`NormalQuotientMN.mapIdeal I J hIJ` is $n$-ary `(NormalQuotientMN.mkHom I '' S)`-prime in
`NormalQuotientMN I`. -/
theorem normalQuotient_isNarySPrime {S : Set R} {I J : MNHyperideal R m n} (hIJ : I ≤ J)
    (hJ : IsNarySPrime S J) :
    IsNarySPrime (NormalQuotientMN.mkHom I '' S) (NormalQuotientMN.mapIdeal I J hIJ) := by
  refine ⟨(NormalQuotientMN.disjoint_mapIdeal_image_iff hIJ S).mpr hJ.1, ?_⟩
  rcases hJ.2 with ⟨s, hsS, hs⟩
  refine ⟨NormalQuotientMN.mkHom I s, ⟨s, hsS, rfl⟩, fun x hx ↦ ?_⟩
  choose a ha using fun i ↦ NormalQuotientMN.mk_surjective I (x i)
  have hxa : x = fun i ↦ NormalQuotientMN.mk I (a i) := funext fun i ↦ (ha i).symm
  rw [hxa, NormalQuotientMN.nmul_mk, NormalQuotientMN.mem_mapIdeal_iff hIJ] at hx
  rcases hs a hx with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rw [← ha i, NormalQuotientMN.mkHom_apply]
  change NaryMul.binMul n (QuotientMN.mk I s) (QuotientMN.mk I (a i)) ∈
    QuotientMN.mapIdeal I J hIJ
  rw [quotient_binMul_mk, QuotientMN.mem_mapIdeal_iff hIJ]
  exact hi

end Quotients

section Products
variable {R₁ R₂ : Type*} {m n : ℕ}
  [CanonicalNaryHypergroup R₁ m] [CommNarySemigroup R₁ n] [One R₁]
  [instU1 : UnitalCommKrasnerMNHyperring R₁ m n]
  [CanonicalNaryHypergroup R₂ m] [CommNarySemigroup R₂ n] [One R₂]
  [instU2 : UnitalCommKrasnerMNHyperring R₂ m n]
include instU1 instU2

/-- Product hyperideal `I₁ × I₂` in `R₁ × R₂`. -/
def prodIdeal (I₁ : MNHyperideal R₁ m n) (I₂ : MNHyperideal R₂ m n) : MNHyperideal (R₁ × R₂) m n :=
  I₁.comap (Prod.fstKrasnerMNHom R₁ R₂ m n) ⊓ I₂.comap (Prod.sndKrasnerMNHom R₁ R₂ m n)

/-- Membership in `prodIdeal I₁ I₂`. -/
@[simp, grind =] theorem mem_prodIdeal {I₁ : MNHyperideal R₁ m n} {I₂ : MNHyperideal R₂ m n}
    {x : R₁ × R₂} : x ∈ prodIdeal I₁ I₂ ↔ x.1 ∈ I₁ ∧ x.2 ∈ I₂ := Iff.rfl

/-- Binary product theorem: for nonempty `S₂`, `I₁` is $n$-ary `S₁`-prime in `R₁` iff
`prodIdeal I₁ ⊤` (`I₁ × R₂`) is $n$-ary `(S₁ ×ˢ S₂)`-prime in `R₁ × R₂`. -/
theorem prod_isNarySPrime_iff {S₁ : Set R₁} {S₂ : Set R₂} (hS₂ : S₂.Nonempty)
    {I₁ : MNHyperideal R₁ m n} :
    IsNarySPrime S₁ I₁ ↔ IsNarySPrime (S₁ ×ˢ S₂) (prodIdeal I₁ ⊤) := by
  refine ⟨fun ⟨hdisj, s₁, hs₁, hmem⟩ ↦ ?_, fun ⟨hdisj, ⟨s₁, s₂⟩, ⟨hs₁, _⟩, hmem⟩ ↦ ?_⟩
  · rcases hS₂ with ⟨s₂, hs₂⟩
    refine ⟨?_, (s₁, s₂), ⟨hs₁, hs₂⟩, fun x hx ↦ ?_⟩
    · rw [Set.disjoint_left]
      rintro ⟨a, b⟩ hab ⟨haS, _⟩
      exact Set.disjoint_left.mp hdisj ((mem_prodIdeal.mp hab).1) haS
    · have hx1 : NaryMul.nmul (Prod.fst ∘ x) ∈ I₁ := by
        simpa [Prod.nmul_fst] using (mem_prodIdeal.mp hx).1
      rcases hmem (Prod.fst ∘ x) hx1 with ⟨i, hi⟩
      refine ⟨i, mem_prodIdeal.mpr ⟨?_, trivial⟩⟩
      simpa [Prod.binMul_eq] using hi
  · rcases hS₂ with ⟨t₂, ht₂⟩
    refine ⟨?_, s₁, hs₁, fun x hx ↦ ?_⟩
    · rw [Set.disjoint_left]
      intro a haI haS
      exact Set.disjoint_left.mp hdisj
        ((mem_prodIdeal (x := (a, t₂))).mpr ⟨haI, trivial⟩) ⟨haS, ht₂⟩
    · have hy : NaryMul.nmul (fun i : Fin n ↦ (x i, (1 : R₂))) ∈ prodIdeal I₁ ⊤ := by
        refine mem_prodIdeal.mpr ⟨?_, trivial⟩
        simpa [Prod.nmul_fst, Function.comp_def] using hx
      rcases hmem _ hy with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      simpa [Prod.binMul_eq] using (mem_prodIdeal.mp hi).1

end Products

section PiProducts
variable {ι : Type*} [Nonempty ι] {R : ι → Type*} {m n : ℕ}
  [∀ k, CanonicalNaryHypergroup (R k) m] [∀ k, CommNarySemigroup (R k) n] [∀ k, One (R k)]
  [instU : ∀ k, UnitalCommKrasnerMNHyperring (R k) m n]
include instU

/-- Dependent product theorem: if `S j` is nonempty for every `j : ι`, then `I` is $n$-ary
`(S k)`-prime in `R k` iff `I.comap (Pi.evalKrasnerMNHom R m n k)` is $n$-ary
`(Set.pi Set.univ S)`-prime in `∀ j, R j`. -/
theorem pi_isNarySPrime_iff (S : ∀ j, Set (R j)) (hSne : ∀ j, (S j).Nonempty) (k : ι)
    {I : MNHyperideal (R k) m n} :
    IsNarySPrime (S k) I ↔
      IsNarySPrime (Set.pi Set.univ S) (I.comap (Pi.evalKrasnerMNHom R m n k)) := by
  classical
  refine ⟨fun ⟨hdisj, sk, hsk, hmem⟩ ↦ ?_, fun ⟨hdisj, s, hsS, hmem⟩ ↦ ?_⟩
  · choose s hs using hSne
    let svec : ∀ j, R j := Function.update s k sk
    have hsvec : svec ∈ Set.pi Set.univ S := fun j _ ↦ by
      by_cases hj : j = k
      · subst hj; simpa [svec] using hsk
      · simpa [svec, hj] using hs j
    refine ⟨?_, svec, hsvec, fun x hx ↦ ?_⟩
    · rw [Set.disjoint_left]
      intro f hfI hfS
      change f k ∈ I at hfI
      exact Set.disjoint_left.mp hdisj hfI (hfS k trivial)
    · have hxk : NaryMul.nmul (fun i ↦ x i k) ∈ I := by
        change (NaryMul.nmul x) k ∈ I at hx
        simpa [Pi.nmul_apply] using hx
      rcases hmem _ hxk with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      change NaryMul.binMul n svec (x i) k ∈ I
      rw [Pi.binMul_apply]
      simpa [svec] using hi
  · choose t ht using hSne
    refine ⟨?_, s k, hsS k trivial, fun x hx ↦ ?_⟩
    · rw [Set.disjoint_left]
      intro a haI haS
      let f : ∀ j, R j := Function.update t k a
      have hfI : f ∈ I.comap (Pi.evalKrasnerMNHom R m n k) := by
        change f k ∈ I
        simpa [f] using haI
      have hfS : f ∈ Set.pi Set.univ S := fun j _ ↦ by
        by_cases hj : j = k
        · subst hj; simpa [f] using haS
        · simpa [f, hj] using ht j
      exact Set.disjoint_left.mp hdisj hfI hfS
    · let y : Fin n → ∀ j, R j := fun i j ↦ if hj : j = k then hj ▸ x i else 1
      have hy : NaryMul.nmul y ∈ I.comap (Pi.evalKrasnerMNHom R m n k) := by
        change NaryMul.nmul y k ∈ I
        rw [Pi.nmul_apply]
        simpa [y] using hx
      rcases hmem y hy with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      change NaryMul.binMul n s (y i) k ∈ I at hi
      rw [Pi.binMul_apply] at hi
      simpa [y] using hi

end PiProducts

section PiFinProducts

/-- Specialization of `pi_isNarySPrime_iff` to a finite `Fin t`-indexed product of Krasner
$(m,n)$-hyperrings (`t ≥ 1`). -/
theorem pi_fin_isNarySPrime {m n t : ℕ} [NeZero t] {R' : Fin t → Type*}
    [∀ k, CanonicalNaryHypergroup (R' k) m] [∀ k, CommNarySemigroup (R' k) n] [∀ k, One (R' k)]
    [∀ k, UnitalCommKrasnerMNHyperring (R' k) m n]
    (S : ∀ k, Set (R' k)) (hSne : ∀ k, (S k).Nonempty) (k : Fin t)
    {I : MNHyperideal (R' k) m n} (hI : IsNarySPrime (S k) I) :
    IsNarySPrime (Set.pi Set.univ S) (I.comap (Pi.evalKrasnerMNHom R' m n k)) :=
  (pi_isNarySPrime_iff S hSne k).mp hI

end PiFinProducts

end Papers.arxiv_2205_15318

end
