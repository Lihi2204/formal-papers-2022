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
public import Papers.arxiv_2205_15318.PrimeRadical
public import Papers.arxiv_2205_15318.Constructions
public import Papers.arxiv_2205_15318.SPrime

/-!
# $n$-ary $S$-Primary Hyperideals in Krasner $(m,n)$-Hyperrings

This module formalizes the theory of $n$-ary $S$-primary hyperideals from Section 4 of
`arXiv:2205.15318` on top of `PrimeRadical`, `Constructions`, and `SPrime`:

1. **Definition & characterizations (`IsNarySPrimary`, `IsNaryPSPrimary`)**: disjointness
   `Disjoint (I : Set R) S` with a witness `s ∈ S` such that `nmul x ∈ I` forces
   `binMul n s (x i) ∈ I` or `nmul (Function.update x i s) ∈ hyperidealRadical I` for every index
   `i`; binary characterization (`isNarySPrimary_iff_binMul`), implications from primary and
   $S$-prime hyperideals, units equivalence (`isNarySPrimary_iff_isNaryPrimary_of_subset_unitSet`),
   and the colon criterion (`isNarySPrimary_iff_exists_colon_isNaryPrimary`).
2. **Radicals, intersections & hyperideal products**: $S$-primeness of the radical
   (`IsNarySPrimary.hyperidealRadical_isNarySPrime`), stability under finite intersections of
   $P$-$S$-primary hyperideals (`iInf_isNaryPSPrimary_fin`, `iInf_isNaryPSPrimary_finset`), and
   stability under products `g(U_0, ..., U_{n-2}, I)` where each `U_j` meets `S`
   (`hyperidealProd_isNarySPrimary`).
3. **Localization**: commutation of radicals with localization (`localization_hyperidealRadical`),
   primarity of `S⁻¹I` when `I` is $S$-primary (`localization_isNaryPrimary`), and the converse
   (`isNarySPrimary_of_localization`).

## Main declarations

- `IsNarySPrimary`, `IsNaryPSPrimary`, `isNarySPrimary_iff_binMul`:
  $n$-ary $S$-primary and $P$-$S$-primary hyperideals and their binary characterization.
- `isNarySPrimary_iff_isNaryPrimary_of_subset_unitSet`,
  `isNarySPrimary_iff_exists_colon_isNaryPrimary`:
  units equivalence and colon-primary criterion.
- `IsNarySPrimary.hyperidealRadical_isNarySPrime`, `inf_isNaryPSPrimary`,
  `iInf_isNaryPSPrimary_fin`, `iInf_isNaryPSPrimary_finset`, `hyperidealProd_isNarySPrimary`:
  radical $S$-primeness, finite intersections, and hyperideal-product stability.
- `localization_hyperidealRadical`, `localization_isNaryPrimary`,
  `isNarySPrimary_of_localization`:
  radical commutation and localization correspondence for $n$-ary $S$-primary hyperideals.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2205.15318`, Section 4).
  - Line 408 (Definition of $n$-ary $S$-primary hyperideal): `IsNarySPrimary`.
  - Line 416 (Units equivalence): `isNarySPrimary_iff_isNaryPrimary_of_subset_unitSet`.
  - Line 419 (Colon criterion): `isNarySPrimary_iff_exists_colon_isNaryPrimary`.
  - Line 428 (Radical theorem): `IsNarySPrimary.hyperidealRadical_isNarySPrime`.
  - Line 463 (Associated $S$-prime / $P$-$S$-primary): `IsNaryPSPrimary`.
  - Line 464 (Intersection of $P$-$S$-primary hyperideals): `iInf_isNaryPSPrimary_fin`,
    `iInf_isNaryPSPrimary_finset`.
  - Line 470 (Ideal product `g(I₁^{n-1}, I)`): `hyperidealProd_isNarySPrimary`.
  - Line 485 (Localization forward, including Lemma 4.7 of Anbarloei `[mah5]`):
    `localization_hyperidealRadical`, `localization_isNaryPrimary`.
  - Line 496 (Localization converse): `isNarySPrimary_of_localization`.

## Formalization Notes

- Section 4, line 409 (Definition of $n$-ary $S$-primary hyperideal): the source omits the
  universal quantifier `∀ 1 ≤ i ≤ n`, following the existential-index phrasing from Section 2
  (line 201). Under existential quantification over `i`, the units theorem (line 416) and colon
  theorem (line 419) fail even for `n = 2, S = {1}` (counterexample in `ExamplesAndErrata.lean`).
  We formalize `IsNarySPrimary` with universal quantification `∀ i : Fin n`, matching
  `isNarySPrimary_iff_binMul` and all Section 4 theorems.
- Section 4, line 474 (Ideal product proof): the proof defines `u = g(u_1^{n-1}, 1)` and
  `g(u, s, 1^{(n-2)})`, which requires `1 ∈ S`; forming `s' = g(u_1, ..., u_{n-1}, s) ∈ S`
  directly avoids needing `1 ∈ S`.
-/

@[expose] public section

namespace Papers.arxiv_2205_15318

open Hyperstructure.Nary
open PaperLib.Hyperstructure.Nary

/-! ### Section 1: $n$-ary $S$-Primary Hyperideals and Characterizations -/

section SPrimary
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- A hyperideal `I` is $n$-ary $S$-primary if `Disjoint (I : Set R) S` and there exists `s ∈ S`
such that whenever `NaryMul.nmul x ∈ I`, for every `i : Fin n` either `NaryMul.binMul n s (x i) ∈ I`
or `NaryMul.nmul (Function.update x i s) ∈ hyperidealRadical I`. -/
def IsNarySPrimary (S : Set R) (I : MNHyperideal R m n) : Prop :=
  Disjoint (I : Set R) S ∧ ∃ s ∈ S, ∀ x : Fin n → R, NaryMul.nmul x ∈ I → ∀ i : Fin n,
    NaryMul.binMul n s (x i) ∈ I ∨
      NaryMul.nmul (Function.update x i s) ∈ hyperidealRadical I

/-- Definitional unfolding of `IsNarySPrimary`. -/
theorem isNarySPrimary_def (S : Set R) (I : MNHyperideal R m n) :
    IsNarySPrimary S I ↔
      Disjoint (I : Set R) S ∧ ∃ s ∈ S, ∀ x : Fin n → R, NaryMul.nmul x ∈ I → ∀ i : Fin n,
        NaryMul.binMul n s (x i) ∈ I ∨
          NaryMul.nmul (Function.update x i s) ∈ hyperidealRadical I :=
  Iff.rfl

/-- An $n$-ary $S$-primary hyperideal is disjoint from `S`. -/
theorem IsNarySPrimary.disjoint {S : Set R} {I : MNHyperideal R m n} (hI : IsNarySPrimary S I) :
    Disjoint (I : Set R) S :=
  hI.1

/-- An $n$-ary $S$-primary hyperideal is proper. -/
theorem IsNarySPrimary.isProper {S : Set R} {I : MNHyperideal R m n} (hI : IsNarySPrimary S I) :
    I.IsProper := by
  rcases hI.2 with ⟨s, hs, _⟩
  exact MNHyperideal.isProper_iff_exists_notMem.mpr ⟨s, Set.disjoint_right.mp hI.1 hs⟩

private lemma nmul_update_eq_binMul_erase (x : Fin n → R) (i : Fin n) (s : R) :
    NaryMul.nmul (Function.update x i s) =
      NaryMul.binMul n s (NaryMul.nmul (Function.update x i 1)) := by
  rw [UnitalCommKrasnerMNHyperring.nmul_eq_binMul_erase (m := m) (Function.update x i s) i,
    Function.update_self]
  congr 2
  ext j
  by_cases hj : j = i <;> simp [hj]

/-- Binary multiplication characterization of $n$-ary $S$-primary hyperideals: `IsNarySPrimary S I`
holds iff `Disjoint (I : Set R) S` and some `s ∈ S` satisfies
`∀ a b, binMul n a b ∈ I → binMul n s a ∈ I ∨ binMul n s b ∈ hyperidealRadical I`. -/
theorem isNarySPrimary_iff_binMul {S : Set R} {I : MNHyperideal R m n} :
    IsNarySPrimary S I ↔
      Disjoint (I : Set R) S ∧ ∃ s ∈ S, ∀ a b : R, NaryMul.binMul n a b ∈ I →
        NaryMul.binMul n s a ∈ I ∨ NaryMul.binMul n s b ∈ hyperidealRadical I := by
  have hn : 2 ≤ n := UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n)
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
  refine ⟨fun ⟨hdisj, s, hs, hmem⟩ ↦ ⟨hdisj, s, hs, fun a b hab ↦ ?_⟩,
    fun ⟨hdisj, s, hs, hbin⟩ ↦ ⟨hdisj, s, hs, fun x hx i ↦ ?_⟩⟩
  · rcases hmem (pairConst n a b 1) hab i₀ with ha | hb
    · simpa [pairConst_apply, i₀] using Or.inl ha
    · have hupd : Function.update (pairConst n a b 1) i₀ s =
          pairConst n s b 1 := by
        ext j
        by_cases hj0 : j = i₀
        · subst hj0; simp [pairConst_apply, i₀]
        · rw [Function.update_of_ne hj0]
          simp only [pairConst_apply]
          have hne0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          simp [hne0]
      rw [hupd, ← NaryMul.binMul_def] at hb
      exact .inr hb
  · rw [UnitalCommKrasnerMNHyperring.nmul_eq_binMul_erase (m := m) x i] at hx
    rcases hbin (x i) (NaryMul.nmul (Function.update x i 1)) hx with hxa | hxb
    · exact .inl hxa
    · rw [← nmul_update_eq_binMul_erase (m := m) x i s] at hxb
      exact .inr hxb

private lemma binPow_binMul_mem_of_binMul_binPow_mem {I : MNHyperideal R m n} {s a : R} {k : ℕ}
    (hk1 : 1 ≤ k) (hmem : NaryMul.binMul n s (NaryMul.binPow n a k) ∈ I) :
    NaryMul.binPow n (NaryMul.binMul n s a) k ∈ I := by
  have hs_split : NaryMul.binPow n s k = NaryMul.binMul n (NaryMul.binPow n s (k - 1)) s := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1]
    rw [NaryMul.binPow_succ]
  rw [UnitalCommKrasnerMNHyperring.binPow_binMul (m := m), hs_split,
    UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)]
  exact I.binMul_mem_left _ hmem

/-- Every $n$-ary primary hyperideal disjoint from a nonempty set `S` is $n$-ary $S$-primary. -/
theorem IsNaryPrimary.isNarySPrimary {S : Set R} (hSne : S.Nonempty) {I : MNHyperideal R m n}
    (hI : IsNaryPrimary I) (hdisj : Disjoint (I : Set R) S) : IsNarySPrimary S I := by
  rcases hSne with ⟨s, hs⟩
  refine isNarySPrimary_iff_binMul.mpr ⟨hdisj, s, hs, fun a b hab ↦ ?_⟩
  rcases (isNaryPrimary_iff_binMul.mp hI).2 a b hab with ha | hb
  · exact .inl (I.binMul_mem_left s ha)
  · exact .inr ((hyperidealRadical I).binMul_mem_left s hb)

/-- Every $n$-ary $S$-prime hyperideal is $n$-ary $S$-primary. -/
theorem IsNarySPrime.isNarySPrimary {S : Set R} {I : MNHyperideal R m n} (hI : IsNarySPrime S I) :
    IsNarySPrimary S I := by
  rcases hI.2 with ⟨s, hs, hmem⟩
  refine ⟨hI.1, s, hs, fun x hx i ↦ ?_⟩
  rcases hmem x hx with ⟨j, hj⟩
  by_cases hij : j = i
  · subst hij; exact .inl hj
  · refine .inr (le_hyperidealRadical I ?_)
    rw [nmul_update_eq_binMul_erase (m := m) x i s,
      UnitalCommKrasnerMNHyperring.nmul_eq_binMul_erase (m := m) (Function.update x i 1) j,
      Function.update_of_ne hij, ← UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)]
    exact I.binMul_mem_right hj _

/-- A hyperideal `I` is $n$-ary $P$-$S$-primary if `IsNarySPrimary S I` and
`hyperidealRadical I = P`. -/
def IsNaryPSPrimary (S : Set R) (P I : MNHyperideal R m n) : Prop :=
  IsNarySPrimary S I ∧ hyperidealRadical I = P

/-- Definitional unfolding of `IsNaryPSPrimary`. -/
theorem isNaryPSPrimary_def (S : Set R) (P I : MNHyperideal R m n) :
    IsNaryPSPrimary S P I ↔ IsNarySPrimary S I ∧ hyperidealRadical I = P :=
  Iff.rfl

/-- Units equivalence: when `S ⊆ unitSet R n`, `I` is $n$-ary $S$-primary iff `I` is $n$-ary
primary. -/
theorem isNarySPrimary_iff_isNaryPrimary_of_subset_unitSet {S : Set R}
    (hS : IsNaryMultiplicative n S) (hSU : S ⊆ unitSet R n) {I : MNHyperideal R m n} :
    IsNarySPrimary S I ↔ IsNaryPrimary I := by
  refine ⟨fun hI ↦ isNaryPrimary_iff_binMul.mpr ⟨hI.isProper, fun a b hab ↦ ?_⟩,
    fun hI ↦ ?_⟩
  · rcases isNarySPrimary_iff_binMul.mp hI with ⟨_, s, hsS, hbin⟩
    have hinv : IsInvertible n s := (mem_unitSet_iff).mp (hSU hsS)
    rcases hbin a b hab with ha | hb
    · exact .inl (hinv.binMul_mem_iff.mp ha)
    · exact .inr (hinv.binMul_mem_iff.mp hb)
  · have hdisj : Disjoint (I : Set R) S := hI.isProper.disjoint_unitSet.mono_right hSU
    exact hI.isNarySPrimary hS.1 hdisj

/-- Colon criterion: for $n$-ary multiplicative `S` with `Disjoint (I : Set R) S`,
`IsNarySPrimary S I` holds iff `IsNaryPrimary (I.colon s)` for some `s ∈ S`. -/
theorem isNarySPrimary_iff_exists_colon_isNaryPrimary {S : Set R} (hS : IsNaryMultiplicative n S)
    {I : MNHyperideal R m n} (hdisj : Disjoint (I : Set R) S) :
    IsNarySPrimary S I ↔ ∃ s ∈ S, IsNaryPrimary (I.colon s) := by
  refine ⟨fun hI ↦ ?_, fun ⟨s, hs, hp⟩ ↦ ?_⟩
  · rcases isNarySPrimary_iff_binMul.mp hI with ⟨_, s, hs, hbin⟩
    refine ⟨s, hs, isNaryPrimary_iff_binMul.mpr ⟨MNHyperideal.colon_isProper_iff.mpr
      (Set.disjoint_right.mp hdisj hs), fun a b hab ↦ ?_⟩⟩
    have hab' : NaryMul.binMul n (NaryMul.binMul n s a) b ∈ I := by
      rw [UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)]
      exact MNHyperideal.mem_colon_iff_left.mp hab
    rcases hbin _ _ hab' with hssa | hsb
    · have ha_s2 : NaryMul.binMul n a (NaryMul.binPow n s 2) ∈ I := by
        have h2 : NaryMul.binPow n s 2 = NaryMul.binMul n s s := by
          rw [NaryMul.binPow_succ, UnitalCommKrasnerMNHyperring.binPow_one (m := m)]
        rwa [h2, UnitalCommKrasnerMNHyperring.binMul_comm (m := m) a _,
          UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)]
      rcases hbin _ _ ha_s2 with hsa | hs3
      · exact .inl (MNHyperideal.mem_colon_iff_left.mpr hsa)
      · have hs3' : NaryMul.binPow n s 3 ∈ hyperidealRadical I := by
          simpa [NaryMul.binPow_succ, UnitalCommKrasnerMNHyperring.binPow_one (m := m),
            UnitalCommKrasnerMNHyperring.binMul_comm (m := m)] using hs3
        exact absurd hs3' (binPow_notMem_hyperidealRadical hS hdisj hs 3)
    · obtain ⟨k, hk1, hsk⟩ := mem_hyperidealRadical_iff_exists_binPow.mp hsb
      rw [UnitalCommKrasnerMNHyperring.binPow_binMul (m := m),
        UnitalCommKrasnerMNHyperring.binMul_comm (m := m)] at hsk
      rcases hbin _ _ hsk with hsbk | hsk1
      · exact .inr (mem_hyperidealRadical_iff_exists_binPow.mpr
          ⟨k, hk1, MNHyperideal.mem_colon_iff_left.mpr hsbk⟩)
      · have hpow : NaryMul.binPow n s (k + 1) ∈ hyperidealRadical I := by
          rwa [NaryMul.binPow_succ, UnitalCommKrasnerMNHyperring.binMul_comm (m := m)]
        exact absurd hpow (binPow_notMem_hyperidealRadical hS hdisj hs (k + 1))
  · refine isNarySPrimary_iff_binMul.mpr ⟨hdisj, s, hs, fun a b hab ↦ ?_⟩
    rcases (isNaryPrimary_iff_binMul.mp hp).2 a b (MNHyperideal.le_colon I s hab) with ha | hb
    · exact .inl (MNHyperideal.mem_colon_iff_left.mp ha)
    · obtain ⟨k, hk1, hbk⟩ := mem_hyperidealRadical_iff_exists_binPow.mp hb
      exact .inr (mem_hyperidealRadical_iff_exists_binPow.mpr
        ⟨k, hk1, binPow_binMul_mem_of_binMul_binPow_mem hk1
          (MNHyperideal.mem_colon_iff_left.mp hbk)⟩)

end SPrimary

/-! ### Section 2: Radicals, Intersections, Ideal Products, and Localization -/

section RadicalAndClosure
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- If `I` is $n$-ary $S$-primary (for $n$-ary multiplicative `S`), then `hyperidealRadical I` is
an $n$-ary $S$-prime hyperideal of `R`. -/
theorem IsNarySPrimary.hyperidealRadical_isNarySPrime {S : Set R} (hS : IsNaryMultiplicative n S)
    {I : MNHyperideal R m n} (hI : IsNarySPrimary S I) :
    IsNarySPrime S (hyperidealRadical I) := by
  have hdisj : Disjoint (hyperidealRadical I : Set R) S := disjoint_hyperidealRadical hS hI.disjoint
  rcases isNarySPrimary_iff_binMul.mp hI with ⟨_, s, hs, hbin⟩
  refine isNarySPrime_iff_binMul hS |>.mpr ⟨hdisj, s, hs, fun a b hab ↦ ?_⟩
  obtain ⟨k, hk1, hpow⟩ := mem_hyperidealRadical_iff_exists_binPow.mp hab
  rw [UnitalCommKrasnerMNHyperring.binPow_binMul (m := m)] at hpow
  rcases hbin _ _ hpow with hsak | hsbk
  · exact .inl (mem_hyperidealRadical_iff_exists_binPow.mpr
      ⟨k, hk1, binPow_binMul_mem_of_binMul_binPow_mem hk1 hsak⟩)
  · obtain ⟨t, ht1, hpowt⟩ := mem_hyperidealRadical_iff_exists_binPow.mp hsbk
    rw [UnitalCommKrasnerMNHyperring.binPow_binMul (m := m),
      ← UnitalCommKrasnerMNHyperring.binPow_mul (m := m),
      UnitalCommKrasnerMNHyperring.binMul_comm (m := m)] at hpowt
    rcases hbin _ _ hpowt with hsbkt | hst1
    · exact .inr (mem_hyperidealRadical_iff_exists_binPow.mpr
        ⟨k * t, Nat.mul_pos hk1 ht1,
          binPow_binMul_mem_of_binMul_binPow_mem (Nat.mul_pos hk1 ht1) hsbkt⟩)
    · have hpow' : NaryMul.binPow n s (t + 1) ∈ hyperidealRadical I := by
        rwa [NaryMul.binPow_succ, UnitalCommKrasnerMNHyperring.binMul_comm (m := m)]
      exact absurd hpow' (binPow_notMem_hyperidealRadical hS hI.disjoint hs (t + 1))

/-- Finite intersection of `n` $P$-$S$-primary hyperideals is $P$-$S$-primary. -/
theorem iInf_isNaryPSPrimary_fin {S : Set R} (hS : IsNaryMultiplicative n S)
    {P : MNHyperideal R m n} (I : Fin n → MNHyperideal R m n)
    (hI : ∀ i : Fin n, IsNaryPSPrimary S P (I i)) :
    IsNaryPSPrimary S P (⨅ i, I i) := by
  have hn : 2 ≤ n := UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n)
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
  let _ : Nonempty (Fin n) := ⟨i₀⟩
  have hrad : hyperidealRadical (⨅ i, I i) = P := by
    rw [hyperidealRadical_iInf_fin]
    simp_rw [fun i ↦ (hI i).2]
    exact iInf_const
  refine ⟨isNarySPrimary_iff_binMul.mpr ⟨?_, ?_⟩, hrad⟩
  · refine Set.disjoint_left.mpr fun x hx hxS ↦ ?_
    exact Set.disjoint_left.mp (hI i₀).1.disjoint (MNHyperideal.mem_iInf.mp hx i₀) hxS
  · have hex : ∀ i : Fin n, ∃ s ∈ S, ∀ a b : R, NaryMul.binMul n a b ∈ I i →
        NaryMul.binMul n s a ∈ I i ∨ NaryMul.binMul n s b ∈ hyperidealRadical (I i) :=
      fun i ↦ (isNarySPrimary_iff_binMul.mp (hI i).1).2
    choose s hsS hs_prop using hex
    refine ⟨NaryMul.nmul s, hS.nmul_mem hsS, fun a b hab ↦ ?_⟩
    by_cases hsa : NaryMul.binMul n (NaryMul.nmul s) a ∈ ⨅ i, I i
    · exact .inl hsa
    · right
      rw [MNHyperideal.mem_iInf] at hsa
      push Not at hsa
      rcases hsa with ⟨j, hj⟩
      have hs_eq : NaryMul.nmul s =
          NaryMul.binMul n (NaryMul.nmul (Function.update s j 1)) (s j) := by
        rw [UnitalCommKrasnerMNHyperring.nmul_eq_binMul_erase (m := m) s j,
          UnitalCommKrasnerMNHyperring.binMul_comm (m := m)]
      have hsja : NaryMul.binMul n (s j) a ∉ I j := fun hmem ↦ hj (by
        rw [hs_eq, UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)]
        exact (I j).binMul_mem_left _ hmem)
      rcases hs_prop j a b (MNHyperideal.mem_iInf.mp hab j) with hbad | hb
      · exact absurd hbad hsja
      · rw [(hI j).2] at hb
        rw [hrad, hs_eq, UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)]
        exact P.binMul_mem_left _ hb

/-- Binary intersection of two $P$-$S$-primary hyperideals is $P$-$S$-primary. -/
theorem inf_isNaryPSPrimary {S : Set R} (hS : IsNaryMultiplicative n S)
    {P I₁ I₂ : MNHyperideal R m n} (hI₁ : IsNaryPSPrimary S P I₁)
    (hI₂ : IsNaryPSPrimary S P I₂) :
    IsNaryPSPrimary S P (I₁ ⊓ I₂) := by
  have hn : 2 ≤ n := UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n)
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hrad : hyperidealRadical (I₁ ⊓ I₂) = P := by
    rw [hyperidealRadical_inf, hI₁.2, hI₂.2, inf_idem]
  refine ⟨isNarySPrimary_iff_binMul.mpr ⟨hI₁.1.disjoint.mono_left inf_le_left, ?_⟩, hrad⟩
  rcases (isNarySPrimary_iff_binMul.mp hI₁.1).2 with ⟨s₁, hs₁, hbin₁⟩
  rcases (isNarySPrimary_iff_binMul.mp hI₂.1).2 with ⟨s₂, hs₂, hbin₂⟩
  let v : Fin n → R := constWith n s₁ i₀ s₂
  let s : R := NaryMul.nmul v
  have hsS : s ∈ S := hS.nmul_mem fun j ↦ by
    by_cases hj : j = i₀ <;> simp [v, hj, hs₁, hs₂]
  have hs_eq2 : s = NaryMul.binMul n (NaryMul.nmul (Function.update v i₀ 1)) s₂ := by
    change NaryMul.nmul v = _
    rw [UnitalCommKrasnerMNHyperring.nmul_eq_binMul_erase (m := m) v i₀,
      UnitalCommKrasnerMNHyperring.binMul_comm (m := m)]
    simp [v]
  have hs_eq1 : s = NaryMul.binMul n (NaryMul.nmul (Function.update v i₁ 1)) s₁ := by
    have hne : i₁ ≠ i₀ := fun h ↦ by simp [Fin.ext_iff, i₀, i₁] at h
    change NaryMul.nmul v = _
    rw [UnitalCommKrasnerMNHyperring.nmul_eq_binMul_erase (m := m) v i₁,
      UnitalCommKrasnerMNHyperring.binMul_comm (m := m)]
    simp [v, hne]
  refine ⟨s, hsS, fun a b hab ↦ ?_⟩
  by_cases hsa : NaryMul.binMul n s a ∈ I₁ ⊓ I₂
  · exact .inl hsa
  · right
    rw [hrad]
    rcases not_and_or.mp (mt MNHyperideal.mem_inf.mpr hsa) with h1 | h2
    · have hs₁a : NaryMul.binMul n s₁ a ∉ I₁ := fun hm ↦ h1 (by
        rw [hs_eq1, UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)]
        exact I₁.binMul_mem_left _ hm)
      rcases hbin₁ a b (MNHyperideal.mem_inf.mp hab).1 with ha | hb
      · exact absurd ha hs₁a
      · rw [hI₁.2] at hb
        rw [hs_eq1, UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)]
        exact P.binMul_mem_left _ hb
    · have hs₂a : NaryMul.binMul n s₂ a ∉ I₂ := fun hm ↦ h2 (by
        rw [hs_eq2, UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)]
        exact I₂.binMul_mem_left _ hm)
      rcases hbin₂ a b (MNHyperideal.mem_inf.mp hab).2 with ha | hb
      · exact absurd ha hs₂a
      · rw [hI₂.2] at hb
        rw [hs_eq2, UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)]
        exact P.binMul_mem_left _ hb

/-- Nonempty `Finset`-indexed intersection of $P$-$S$-primary hyperideals is $P$-$S$-primary. -/
theorem iInf_isNaryPSPrimary_finset {ι : Type*} {S : Set R} (hS : IsNaryMultiplicative n S)
    {P : MNHyperideal R m n} (s : Finset ι) (hs : s.Nonempty) (I : ι → MNHyperideal R m n)
    (hI : ∀ i ∈ s, IsNaryPSPrimary S P (I i)) :
    IsNaryPSPrimary S P (⨅ i ∈ s, I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a u hau ih =>
    rcases u.eq_empty_or_nonempty with rfl | hune
    · have hsingle : (⨅ i ∈ insert a (∅ : Finset ι), I i) = I a := by
        refine le_antisymm (iInf_le_of_le a (iInf_le _ (Finset.mem_insert_self a ∅)))
          (le_iInf fun i ↦ le_iInf fun hi ↦ ?_)
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | h0
        · exact le_rfl
        · exact absurd h0 (Finset.notMem_empty i)
      rw [hsingle]
      exact hI a (Finset.mem_insert_self a ∅)
    · have hsplit : (⨅ i ∈ insert a u, I i) = I a ⊓ ⨅ i ∈ u, I i := by
        refine le_antisymm (le_inf (iInf_le_of_le a (iInf_le _ (Finset.mem_insert_self a u)))
          (le_iInf fun i ↦ le_iInf fun hi ↦
            iInf_le_of_le i (iInf_le _ (Finset.mem_insert_of_mem hi))))
          (le_iInf fun i ↦ le_iInf fun hi ↦ ?_)
        rcases Finset.mem_insert.mp hi with rfl | hiu
        · exact inf_le_left
        · exact inf_le_of_right_le (iInf_le_of_le i (iInf_le _ hiu))
      rw [hsplit]
      exact inf_isNaryPSPrimary hS (hI a (Finset.mem_insert_self a u))
        (ih hune fun i hi ↦ hI i (Finset.mem_insert_of_mem hi))

/-- Product stability (`g(I_1^{n-1}, I)`): if `U : Fin (n - 1) → MNHyperideal R m n` is a family
of hyperideals each intersecting `S`, and `I` is $n$-ary $S$-primary, then the $n$-ary product
`hyperidealProd (U 0, ..., U (n-2), I)` is $n$-ary $S$-primary. -/
theorem hyperidealProd_isNarySPrimary {S : Set R} (hS : IsNaryMultiplicative n S)
    (U : Fin (n - 1) → MNHyperideal R m n) (hUS : ∀ j : Fin (n - 1), ((U j : Set R) ∩ S).Nonempty)
    {I : MNHyperideal R m n} (hI : IsNarySPrimary S I) :
    IsNarySPrimary S
      (MNHyperideal.hyperidealProd
        (fun j : Fin n ↦ if hj : j.1 < n - 1 then U ⟨j.1, hj⟩ else I)) := by
  have hn : 2 ≤ n := UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n)
  let J : Fin n → MNHyperideal R m n :=
    fun j ↦ if hj : j.1 < n - 1 then U ⟨j.1, hj⟩ else I
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hJLast : J iLast = I := by simp [J, iLast]
  have hJPle : MNHyperideal.hyperidealProd J ≤ I := by
    rw [← hJLast]
    exact MNHyperideal.hyperidealProd_le J iLast
  have hdisj : Disjoint (MNHyperideal.hyperidealProd J : Set R) S :=
    hI.disjoint.mono_left hJPle
  choose u huU huS using hUS
  rcases isNarySPrimary_iff_binMul.mp hI with ⟨_, s, hsS, hbin⟩
  let v : Fin n → R := fun j ↦ if hj : j.1 < n - 1 then u ⟨j.1, hj⟩ else s
  let p : Fin n → R := fun j ↦ if hj : j.1 < n - 1 then u ⟨j.1, hj⟩ else 1
  let s' : R := NaryMul.nmul v
  let q : R := NaryMul.nmul p
  have hs'S : s' ∈ S := hS.nmul_mem fun j ↦ by
    by_cases hj : j.1 < n - 1
    · simpa [v, hj] using huS ⟨j.1, hj⟩
    · simpa [v, hj] using hsS
  have hs'_eq : s' = NaryMul.binMul n s q := by
    have hupd : Function.update v iLast 1 = p := by
      ext j
      by_cases hj : j = iLast
      · subst hj; simp [p, iLast]
      · have hjlt : j.1 < n - 1 := by
          have := j.isLt
          have hne : j.1 ≠ n - 1 := fun h ↦ hj (Fin.ext h)
          omega
        simp [Function.update_of_ne hj, v, p, hjlt]
    simpa [s', q, v, iLast, hupd] using
      UnitalCommKrasnerMNHyperring.nmul_eq_binMul_erase (m := m) v iLast
  have hq_absorb : ∀ r ∈ I, NaryMul.binMul n q r ∈ MNHyperideal.hyperidealProd J := by
    intro r hrI
    have heq : NaryMul.binMul n q r = NaryMul.nmul (Function.update p iLast r) := by
      have hupd : Function.update (Function.update p iLast r) iLast 1 = p := by
        ext j
        by_cases hj : j = iLast
        · subst hj; simp [p, iLast]
        · simp [Function.update_of_ne hj]
      rw [UnitalCommKrasnerMNHyperring.nmul_eq_binMul_erase (m := m) _ iLast, hupd,
        Function.update_self, UnitalCommKrasnerMNHyperring.binMul_comm (m := m)]
    rw [heq]
    refine MNHyperideal.nmul_mem_hyperidealProd fun j ↦ ?_
    by_cases hj : j = iLast
    · subst hj; simpa [J, iLast] using hrI
    · have hjlt : j.1 < n - 1 := by
        have := j.isLt
        have hne : j.1 ≠ n - 1 := fun h ↦ hj (Fin.ext h)
        omega
      simpa [J, p, hj, hjlt] using huU ⟨j.1, hjlt⟩
  refine isNarySPrimary_iff_binMul.mpr ⟨hdisj, s', hs'S, fun a b hab ↦ ?_⟩
  rcases hbin a b (hJPle hab) with hsa | hsb
  · left
    rw [hs'_eq, UnitalCommKrasnerMNHyperring.binMul_comm (m := m) s q,
      UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)]
    exact hq_absorb _ hsa
  · right
    obtain ⟨k, hk1, hpow⟩ := mem_hyperidealRadical_iff_exists_binPow.mp hsb
    refine mem_hyperidealRadical_iff_exists_binPow.mpr ⟨k, hk1, ?_⟩
    have hq_split : NaryMul.binPow n q k = NaryMul.binMul n q (NaryMul.binPow n q (k - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1]
      rw [NaryMul.binPow_succ, UnitalCommKrasnerMNHyperring.binMul_comm (m := m)]
    rw [hs'_eq, UnitalCommKrasnerMNHyperring.binMul_comm (m := m) s q,
      UnitalCommKrasnerMNHyperring.binMul_assoc (m := m),
      UnitalCommKrasnerMNHyperring.binPow_binMul (m := m), hq_split,
      UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)]
    exact hq_absorb _ (I.binMul_mem_left _ hpow)

end RadicalAndClosure

section Localization
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

private lemma localization_binPow_mk {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    (a : R) (s : S) (k : ℕ) :
    NaryMul.binPow n (LocalizationMN.mk (m := m) hS h1 a s) k =
      LocalizationMN.mk (m := m) hS h1 (NaryMul.binPow n a k)
        ⟨NaryMul.binPow n s.1 k, hS.binPow_mem h1 s.2 k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [NaryMul.binPow_succ, ih, LocalizationMN.binMul_mk, NaryMul.binPow_succ]
    rfl

private lemma binPow_one_left' (k : ℕ) : NaryMul.binPow n (1 : R) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [NaryMul.binPow_succ, ih, UnitalCommKrasnerMNHyperring.binMul_one (m := m)]

/-- Radical commutes with localization:
`hyperidealRadical (LocalizationMN.ideal hS h1 I) =
LocalizationMN.ideal hS h1 (hyperidealRadical I)`. -/
theorem localization_hyperidealRadical {S : Set R} (hS : IsNaryMultiplicative n S)
    (h1 : (1 : R) ∈ S) (I : MNHyperideal R m n) :
    hyperidealRadical (LocalizationMN.ideal (m := m) hS h1 I) =
      LocalizationMN.ideal (m := m) hS h1 (hyperidealRadical I) := by
  ext z
  rcases @Quotient.exists_rep _ (fracSetoid (m := m) hS h1) z with ⟨⟨a, s⟩, rfl⟩
  change LocalizationMN.mk (m := m) hS h1 a s ∈ hyperidealRadical (LocalizationMN.ideal hS h1 I) ↔
    LocalizationMN.mk (m := m) hS h1 a s ∈ LocalizationMN.ideal hS h1 (hyperidealRadical I)
  rw [mem_hyperidealRadical_iff_exists_binPow, LocalizationMN.mem_ideal_mk_iff]
  refine ⟨fun ⟨k, hk1, hpow⟩ ↦ ?_, fun ⟨t, htS, hta⟩ ↦ ?_⟩
  · rw [localization_binPow_mk, LocalizationMN.mem_ideal_mk_iff] at hpow
    rcases hpow with ⟨t, htS, htak⟩
    exact ⟨t, htS, mem_hyperidealRadical_iff_exists_binPow.mpr
      ⟨k, hk1, binPow_binMul_mem_of_binMul_binPow_mem hk1 htak⟩⟩
  · obtain ⟨k, hk1, hpow⟩ := mem_hyperidealRadical_iff_exists_binPow.mp hta
    rw [UnitalCommKrasnerMNHyperring.binPow_binMul (m := m)] at hpow
    refine ⟨k, hk1, ?_⟩
    rw [localization_binPow_mk, LocalizationMN.mem_ideal_mk_iff]
    exact ⟨NaryMul.binPow n t k, hS.binPow_mem h1 htS k, hpow⟩

/-- Forward localization theorem for $n$-ary $S$-primary hyperideals: if `1 ∈ S` and `I` is
$n$-ary $S$-primary in `R`, then `LocalizationMN.ideal hS h1 I` is $n$-ary primary in
`LocalizationMN R m hS h1`. -/
theorem localization_isNaryPrimary {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    {I : MNHyperideal R m n} (hI : IsNarySPrimary S I) :
    IsNaryPrimary (LocalizationMN.ideal (m := m) hS h1 I) := by
  refine isNaryPrimary_iff_binMul.mpr ⟨MNHyperideal.isProper_iff_one_notMem.mpr fun h1mem ↦ ?_,
    fun a b hab ↦ ?_⟩
  · rw [← LocalizationMN.mk_one (m := m) hS h1, LocalizationMN.mem_ideal_mk_iff] at h1mem
    rcases h1mem with ⟨t, htS, htI⟩
    rw [UnitalCommKrasnerMNHyperring.binMul_one (m := m)] at htI
    exact Set.disjoint_left.mp hI.disjoint htI htS
  · rcases isNarySPrimary_iff_binMul.mp hI with ⟨_, s, hsS, hbin⟩
    rcases @Quotient.exists_rep _ (fracSetoid (m := m) hS h1) a with ⟨⟨a₁, s₁⟩, ha⟩
    rcases @Quotient.exists_rep _ (fracSetoid (m := m) hS h1) b with ⟨⟨b₁, s₂⟩, hb⟩
    change LocalizationMN.mk (m := m) hS h1 a₁ s₁ = a at ha
    change LocalizationMN.mk (m := m) hS h1 b₁ s₂ = b at hb
    rw [← ha, ← hb, LocalizationMN.binMul_mk, LocalizationMN.mem_ideal_mk_iff] at hab
    rcases hab with ⟨t, htS, htab⟩
    rw [← UnitalCommKrasnerMNHyperring.binMul_assoc (m := m)] at htab
    rcases hbin _ _ htab with hta | hsb
    · left
      rw [← ha, LocalizationMN.mem_ideal_mk_iff]
      rw [← UnitalCommKrasnerMNHyperring.binMul_assoc (m := m),
        UnitalCommKrasnerMNHyperring.binMul_comm (m := m) s t] at hta
      exact ⟨NaryMul.binMul n t s, hS.binMul_mem h1 htS hsS, hta⟩
    · right
      rw [localization_hyperidealRadical, ← hb, LocalizationMN.mem_ideal_mk_iff]
      exact ⟨s, hsS, hsb⟩

/-- Converse localization theorem for $n$-ary $S$-primary hyperideals: if `1 ∈ S`,
`Disjoint (I : Set R) S`, `S⁻¹I` is $n$-ary primary, and `(S⁻¹I).comap mkHom = I.colon s` for
some `s ∈ S`, then `I` is $n$-ary $S$-primary. -/
theorem isNarySPrimary_of_localization {S : Set R} (hS : IsNaryMultiplicative n S)
    (h1 : (1 : R) ∈ S) {I : MNHyperideal R m n} (hdisj : Disjoint (I : Set R) S)
    (hp : IsNaryPrimary (LocalizationMN.ideal (m := m) hS h1 I))
    {s : R} (hs : s ∈ S)
    (hcomap : MNHyperideal.comap (LocalizationMN.mkHom (m := m) hS h1)
      (LocalizationMN.ideal hS h1 I) = I.colon s) :
    IsNarySPrimary S I := by
  refine isNarySPrimary_iff_binMul.mpr ⟨hdisj, s, hs, fun a b hab ↦ ?_⟩
  have hmk : NaryMul.binMul n (LocalizationMN.mkHom (m := m) hS h1 a)
      (LocalizationMN.mkHom (m := m) hS h1 b) ∈ LocalizationMN.ideal hS h1 I := by
    rw [LocalizationMN.mkHom_apply, LocalizationMN.mkHom_apply, LocalizationMN.binMul_mk,
      LocalizationMN.mem_ideal_mk_iff]
    exact ⟨1, h1, by rwa [UnitalCommKrasnerMNHyperring.one_binMul (m := m)]⟩
  rcases (isNaryPrimary_iff_binMul.mp hp).2 _ _ hmk with ha | hb
  · left
    have hcol : a ∈ I.colon s := by
      rw [← hcomap, MNHyperideal.mem_comap]
      exact ha
    exact MNHyperideal.mem_colon_iff_left.mp hcol
  · right
    obtain ⟨k, hk1, hpow⟩ := mem_hyperidealRadical_iff_exists_binPow.mp hb
    have hpow' : LocalizationMN.mkHom (m := m) hS h1 (NaryMul.binPow n b k) ∈
        LocalizationMN.ideal hS h1 I := by
      rw [LocalizationMN.mkHom_apply] at hpow ⊢
      rw [localization_binPow_mk] at hpow
      have hden : (⟨NaryMul.binPow n (1 : R) k, hS.binPow_mem h1 h1 k⟩ : S) = ⟨1, h1⟩ :=
        Subtype.ext (binPow_one_left' (m := m) k)
      rwa [hden] at hpow
    have hcol : NaryMul.binPow n b k ∈ I.colon s := by
      rw [← hcomap, MNHyperideal.mem_comap]
      exact hpow'
    exact mem_hyperidealRadical_iff_exists_binPow.mpr
      ⟨k, hk1, binPow_binMul_mem_of_binMul_binPow_mem hk1
        (MNHyperideal.mem_colon_iff_left.mp hcol)⟩

end Localization

end Papers.arxiv_2205_15318

end
