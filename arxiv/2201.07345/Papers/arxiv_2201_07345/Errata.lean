module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Trombetti, "A note on the series' of
   ordinal numbers", arXiv:2201.07345v1, https://arxiv.org/abs/2201.07345. Original paper
   copyright (c) 2022 Marco Trombetti, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07345.RemainderCounterexamples

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bidirectional Counterexamples for the Block-Union Step in Theorem 2.3

This module re-exports `Papers.arxiv_2201_07345.RemainderCounterexamples` and formalizes
genuine-carrier bidirectional counterexamples for the intermediate block-union assertion
$T'(\mathcal{U}) = T'(\mathcal{S})$ in the proof of Theorem 2.3 (, `main.tex`,
line 208) of Marco Trombetti, *A note on the series' of ordinal numbers* (`arXiv:2201.07345v1`),
documented in `README.md#formalization-notes`:

* `theo1_blockUnion_not_superset`: on $\lambda = \omega \cdot 2$ with $\alpha_n = 1$ ($n < \omega$)
  and $\alpha_{\omega + n} = 0$ ($n < \omega$), splitting into $\mathcal{S}_0$ on $[0, \omega)$ and
  $\mathcal{S}_1$ on $[\omega, \omega \cdot 2)$ gives $T'(\mathcal{S}_0) = \{\omega\}$ and
  $T'(\mathcal{S}_1) = \{0\}$, so $1 \in T'(\mathcal{S}) \setminus T'(\mathcal{U})$ for every
  $\omega$-sequence $\mathcal{U}$ in $T'(\mathcal{S}_0) \cup T'(\mathcal{S}_1) \cup \{0\}$.
* `theo1_blockUnion_not_subset`: on $\lambda = \omega \cdot 2$ with $\alpha_0 = 1$, $\alpha_1 = 2$,
  and $\alpha_j = 0$ ($j \ge 2$), $\{1, 2, 3\} \subseteq T'(\mathcal{S}_0)$ gives
  $6 \in T'(\mathcal{U}) \setminus T'(\mathcal{S})$ whenever $\mathcal{U}$ contains
  $T'(\mathcal{S}_0)$ and infinitely many zeros. Carrying out the transfinite induction on
  `rangeSums μ C` (`countable_rangeSums_of_lt_aleph1_ord`) repairs the step and preserves
  Theorem 2.3 verbatim.

## Main declarations

* `Papers.arxiv_2201_07345.theo1_blockUnion_not_superset`: counterexample to
  $T'(\mathcal{S}) \subseteq T'(\mathcal{U})$ on $\lambda = \omega \cdot 2$.
* `Papers.arxiv_2201_07345.theo1_blockUnion_not_subset`: counterexample to
  $T'(\mathcal{U}) \subseteq T'(\mathcal{S})$ on $\lambda = \omega \cdot 2$.

## Source correspondence

* `main.tex` (`arXiv:2201.07345v1`), line 208.

## Formalization Notes

Formalizes Item 2 of `README.md#formalization-notes` (and re-exports Item 1 from
`Papers/arxiv_2201_07345/RemainderCounterexamples.lean`).
-/

public noncomputable section

namespace Papers.arxiv_2201_07345

open Function Order Set
open scoped Cardinal Ordinal

universe u

section Theo1BlockUnionCounterexample

private lemma ord_natCast_lt {a b : ℕ} (h : a < b) : (a : Ordinal.{u}) < (b : Ordinal.{u}) :=
  Nat.cast_lt.mpr h

/-- First direction of the counterexample to $T'(\mathcal{U}) = T'(\mathcal{S})$ in the proof of
Theorem 2.3 (`main.tex`, line 208): on $\lambda = \omega \cdot 2$ with $\alpha_n = 1$ ($n <
\omega$) and $\alpha_{\omega + n} = 0$ ($n < \omega$), splitting into $\mathcal{S}_0$ on
$[0, \omega)$ and $\mathcal{S}_1$ on $[\omega, \omega \cdot 2)$ gives $T'(\mathcal{S}_0) =
\{\omega\}$ and $T'(\mathcal{S}_1) = \{0\}$, so for **every** $\omega$-sequence $\mathcal{U}$
whose entries lie in $T'(\mathcal{S}_0) \cup T'(\mathcal{S}_1) \cup \{0\}$, we have
$1 \in T'(\mathcal{S}) \setminus T'(\mathcal{U})$. -/
theorem theo1_blockUnion_not_superset :
    let S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u} :=
      fun i ↦ if i.1 < ω then 1 else 0
    let S₀ : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u} :=
      fun i ↦ S ⟨i.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp i.2).trans_le
        (Ordinal.mul_two ω ▸ le_self_add))⟩
    let S₁ : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u} :=
      fun i ↦ S ⟨ω + i.1, Set.mem_Iio.mpr (by
        rw [Ordinal.mul_two]
        exact (add_lt_add_iff_left ω).mpr (Set.mem_Iio.mp i.2))⟩
    injectiveSums S₀ = {ω} ∧
      injectiveSums S₁ = {0} ∧
      ∀ U : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u},
        Set.range U ⊆ injectiveSums S₀ ∪ injectiveSums S₁ ∪ {0} →
        (1 : Ordinal.{u}) ∈ injectiveSums S ∧ (1 : Ordinal.{u}) ∉ injectiveSums U := by
  intro S S₀ S₁
  have hS₀ : injectiveSums S₀ = {ω} := by
    ext x
    rw [mem_injectiveSums_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨τ, _, rfl⟩
      rw [Ordinal.sumIio_omega0]
      have h1 : (fun n : ℕ ↦ (S₀ ∘ τ) ⟨n, Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩) =
          fun _ : ℕ ↦ (1 : Ordinal.{u}) := by
        ext n
        have hlt : (τ ⟨n, Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩).1 < ω :=
          Set.mem_Iio.mp (τ _).2
        simp [Function.comp_apply, S₀, S, hlt]
      rw [h1, Ordinal.iSum_const, Ordinal.lift_uzero, one_mul, Ordinal.type_nat_lt,
        Ordinal.lift_omega0]
    · rintro rfl
      refine ⟨id, Function.injective_id, ?_⟩
      symm
      dsimp only [Function.comp_id]
      rw [Ordinal.sumIio_omega0]
      have h1 : (fun n : ℕ ↦ S₀ ⟨n, Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩) =
          fun _ : ℕ ↦ (1 : Ordinal.{u}) := by
        ext n
        simp [S₀, S, Ordinal.natCast_lt_omega0 n]
      rw [h1, Ordinal.iSum_const, Ordinal.lift_uzero, one_mul, Ordinal.type_nat_lt,
        Ordinal.lift_omega0]
  have hS₁ : injectiveSums S₁ = {0} := by
    ext x
    rw [mem_injectiveSums_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨τ, _, rfl⟩
      rw [Ordinal.sumIio_omega0, Ordinal.iSum_eq_zero_iff]
      intro n
      simp [Function.comp_apply, S₁, S]
    · rintro rfl
      refine ⟨id, Function.injective_id, ?_⟩
      symm
      dsimp only [Function.comp_id]
      rw [Ordinal.sumIio_omega0, Ordinal.iSum_eq_zero_iff]
      intro n
      simp [S₁, S]
  refine ⟨hS₀, hS₁, fun U hU ↦ ⟨?_, ?_⟩⟩
  · let eTwo := natSumNatEquivIioOmega0MulTwo.{u}
    let φRaw : (ℕ ⊕ ℕ) → (ℕ ⊕ ℕ) := fun s ↦ match s with
      | Sum.inl 0 => Sum.inl 0
      | Sum.inl (n + 1) => Sum.inr (2 * n)
      | Sum.inr n => Sum.inr (2 * n + 1)
    have hφRaw_inj : Function.Injective φRaw := by
      intro a b hab
      cases a with
      | inl m =>
        cases m with
        | zero =>
          cases b with
          | inl k => cases k with | zero => rfl | succ _ => cases hab
          | inr _ => cases hab
        | succ m =>
          cases b with
          | inl k =>
            cases k with
            | zero => cases hab
            | succ k =>
              dsimp only [φRaw] at hab
              injection hab with h
              congr 1
              omega
          | inr k =>
            dsimp only [φRaw] at hab
            injection hab with h
            omega
      | inr m =>
        cases b with
        | inl k =>
          cases k with
          | zero => cases hab
          | succ k =>
            dsimp only [φRaw] at hab
            injection hab with h
            omega
        | inr k =>
          dsimp only [φRaw] at hab
          injection hab with h
          congr 1
          omega
    let φ : Set.Iio (ω * 2 : Ordinal.{u}) → Set.Iio (ω * 2 : Ordinal.{u}) :=
      eTwo ∘ φRaw ∘ eTwo.symm
    have hφ_inj : Function.Injective φ :=
      eTwo.injective.comp (hφRaw_inj.comp eTwo.symm.injective)
    rw [mem_injectiveSums_iff]
    refine ⟨φ, hφ_inj, ?_⟩
    rw [Ordinal.sumIio_omega0_mul_two]
    have hfirst : (Ordinal.iSum fun n : ℕ ↦
        (S ∘ φ) ⟨n, Set.mem_Iio.mpr ((Ordinal.natCast_lt_omega0 n).trans_le
          (Ordinal.mul_two ω ▸ le_self_add))⟩) = 1 := by
      rw [PaperLib.Ordinal.iSum_nat_succ]
      have h0 : (S ∘ φ) ⟨(0 : ℕ), Set.mem_Iio.mpr ((Ordinal.natCast_lt_omega0 0).trans_le
          (Ordinal.mul_two ω ▸ le_self_add))⟩ = 1 := by
        have hinl : eTwo.symm ⟨(0 : ℕ), Set.mem_Iio.mpr ((Ordinal.natCast_lt_omega0 0).trans_le
            (Ordinal.mul_two ω ▸ le_self_add))⟩ = Sum.inl 0 := by
          rw [← natSumNatEquivIioOmega0MulTwo_inl 0, eTwo.symm_apply_apply]
        dsimp only [Function.comp_apply, φ]
        rw [hinl]
        simp [φRaw, eTwo, S, Ordinal.omega0_pos]
      have htail : (Ordinal.iSum fun n : ℕ ↦
          (S ∘ φ) ⟨(n + 1 : ℕ), Set.mem_Iio.mpr ((Ordinal.natCast_lt_omega0 (n + 1)).trans_le
            (Ordinal.mul_two ω ▸ le_self_add))⟩) = 0 := by
        rw [Ordinal.iSum_eq_zero_iff]
        intro n
        have hinl : eTwo.symm ⟨(n + 1 : ℕ), Set.mem_Iio.mpr
            ((Ordinal.natCast_lt_omega0 (n + 1)).trans_le (Ordinal.mul_two ω ▸ le_self_add))⟩ =
            Sum.inl (n + 1) := by
          rw [← natSumNatEquivIioOmega0MulTwo_inl (n + 1), eTwo.symm_apply_apply]
        dsimp only [Function.comp_apply, φ]
        rw [hinl]
        simp [φRaw, eTwo, S]
      rw [h0, htail, add_zero]
    have hsecond : (Ordinal.iSum fun n : ℕ ↦
        (S ∘ φ) ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩) = 0 := by
      rw [Ordinal.iSum_eq_zero_iff]
      intro n
      have hinr : eTwo.symm ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩ =
          Sum.inr n := by
        rw [← natSumNatEquivIioOmega0MulTwo_inr n, eTwo.symm_apply_apply]
      dsimp only [Function.comp_apply, φ]
      rw [hinr]
      simp [φRaw, eTwo, S]
    rw [hfirst, hsecond, add_zero]
  · intro h1
    rw [mem_injectiveSums_iff] at h1
    rcases h1 with ⟨ψ, _, hsum⟩
    rw [Ordinal.sumIio_omega0] at hsum
    let g : ℕ → Ordinal.{u} :=
      fun n ↦ (U ∘ ψ) ⟨n, Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩
    by_cases hall : ∀ n : ℕ, g n = 0
    · have h0 : Ordinal.iSum g = 0 := (Ordinal.iSum_eq_zero_iff g).mpr hall
      exact one_ne_zero (hsum.trans h0)
    · push Not at hall
      obtain ⟨n₀, hn₀⟩ := hall
      have hmem : g n₀ ∈ injectiveSums S₀ ∪ injectiveSums S₁ ∪ {0} :=
        hU ⟨ψ ⟨n₀, Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n₀)⟩, rfl⟩
      rw [hS₀, hS₁] at hmem
      have hgn₀ : g n₀ = ω := by
        rcases hmem with ((hω | h0) | h0)
        · exact Set.mem_singleton_iff.mp hω
        · exact False.elim (hn₀ (Set.mem_singleton_iff.mp h0))
        · exact False.elim (hn₀ (Set.mem_singleton_iff.mp h0))
      have hle : ω ≤ Ordinal.iSum g := by
        have h1le := Ordinal.le_iSum g n₀
        rwa [Ordinal.lift_uzero, hgn₀] at h1le
      rw [← hsum] at hle
      exact (not_le_of_gt Ordinal.one_lt_omega0) hle

private lemma foldr_natCast_eq (L : List ℕ) :
    (L.map (Nat.cast : ℕ → Ordinal.{u})).foldr (· + ·) 0 = (L.sum : Ordinal.{u}) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons, ih, Nat.cast_add]

private lemma if_natCast_add_two_eq_zero (n : ℕ) :
    (if ((n + 2 : ℕ) : Ordinal.{u}) = 0 then (1 : ℕ)
      else if ((n + 2 : ℕ) : Ordinal.{u}) = 1 then 2 else 0) = 0 := by
  have h0 : ((n + 2 : ℕ) : Ordinal.{u}) ≠ 0 := by
    intro h
    have hn : n + 2 = 0 := by exact_mod_cast h
    omega
  have h1 : ((n + 2 : ℕ) : Ordinal.{u}) ≠ 1 := by
    intro h
    have hn : n + 2 = 1 := by exact_mod_cast h
    omega
  simp only [h0, h1, ↓reduceIte]

/-- Second direction of the counterexample to $T'(\mathcal{U}) = T'(\mathcal{S})$ in the proof of
Theorem 2.3 (`main.tex`, line 208): on $\lambda = \omega \cdot 2$ with $\alpha_0 = 1$,
$\alpha_1 = 2$, and $\alpha_j = 0$ for $j \ge 2$, the first block $\mathcal{S}_0$ on $[0, \omega)$
satisfies $\{1, 2, 3\} \subseteq T'(\mathcal{S}_0)$, so for every $\omega$-sequence $\mathcal{U}$
containing $T'(\mathcal{S}_0)$ in its range, $6 \in T'(\mathcal{U}) \setminus T'(\mathcal{S})$
(assuming $\mathcal{U}$ also contains infinitely many zeros, as in the disjoint union with
$T'(\mathcal{S}_1) = \{0\}$ and empty tail blocks). -/
theorem theo1_blockUnion_not_subset :
    let sNat : Set.Iio (ω * 2 : Ordinal.{u}) → ℕ :=
      fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then 2 else 0
    let S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u} := fun i ↦ (sNat i : Ordinal.{u})
    let S₀ : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u} :=
      fun i ↦ S ⟨i.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp i.2).trans_le
        (Ordinal.mul_two ω ▸ le_self_add))⟩
    ({1, 2, 3} : Set Ordinal.{u}) ⊆ injectiveSums S₀ ∧
      (∀ x ∈ injectiveSums S, x ≤ 3) ∧
      ∀ U : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u},
        injectiveSums S₀ ⊆ Set.range U →
        { i : Set.Iio (ω : Ordinal.{u}) | U i = 0 }.Infinite →
        (6 : Ordinal.{u}) ∈ injectiveSums U ∧ (6 : Ordinal.{u}) ∉ injectiveSums S := by
  intro sNat S S₀
  let eNat := natEquivIioOmega0.{u}
  have h1_mem : (1 : Ordinal.{u}) ∈ injectiveSums S₀ := by
    let τ : Set.Iio (ω : Ordinal.{u}) → Set.Iio (ω : Ordinal.{u}) :=
      fun i ↦ eNat (if eNat.symm i = 0 then 0 else eNat.symm i + 1)
    have hτ_inj : Function.Injective τ := by
      intro a b hab
      have h := eNat.injective hab
      split_ifs at h <;> exact eNat.symm.injective (by omega)
    rw [mem_injectiveSums_iff]
    refine ⟨τ, hτ_inj, ?_⟩
    symm
    rw [Ordinal.sumIio_omega0, PaperLib.Ordinal.iSum_nat_succ]
    have h0 : (S₀ ∘ τ) ⟨(0 : ℕ), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 0)⟩ = 1 := by
      have hn0 : eNat.symm ⟨(0 : ℕ), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 0)⟩ = 0 := by
        rw [← natEquivIioOmega0_apply 0, eNat.symm_apply_apply]
      dsimp only [Function.comp_apply, τ]
      rw [hn0]
      simp [eNat, S₀, S, sNat]
    have htail : (Ordinal.iSum fun n : ℕ ↦
        (S₀ ∘ τ) ⟨(n + 1 : ℕ), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 (n + 1))⟩) = 0 := by
      rw [Ordinal.iSum_eq_zero_iff]
      intro n
      have hn : eNat.symm ⟨(n + 1 : ℕ), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 (n + 1))⟩ =
          n + 1 := by
        rw [← natEquivIioOmega0_apply (n + 1), eNat.symm_apply_apply]
      have hne : n + 1 ≠ 0 := by omega
      dsimp only [Function.comp_apply, τ]
      rw [hn]
      simp only [hne, ↓reduceIte]
      dsimp only [eNat, S₀, S, sNat]
      rw [natEquivIioOmega0_apply]
      dsimp only
      rw [if_natCast_add_two_eq_zero n, Nat.cast_zero]
    rw [h0, htail, add_zero]
  have h2_mem : (2 : Ordinal.{u}) ∈ injectiveSums S₀ := by
    let τ : Set.Iio (ω : Ordinal.{u}) → Set.Iio (ω : Ordinal.{u}) :=
      fun i ↦ eNat (eNat.symm i + 1)
    have hτ_inj : Function.Injective τ := by
      intro a b hab
      have h := eNat.injective hab
      exact eNat.symm.injective (by omega)
    rw [mem_injectiveSums_iff]
    refine ⟨τ, hτ_inj, ?_⟩
    symm
    rw [Ordinal.sumIio_omega0, PaperLib.Ordinal.iSum_nat_succ]
    have h0 : (S₀ ∘ τ) ⟨(0 : ℕ), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 0)⟩ = 2 := by
      have hn0 : eNat.symm ⟨(0 : ℕ), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 0)⟩ = 0 := by
        rw [← natEquivIioOmega0_apply 0, eNat.symm_apply_apply]
      dsimp only [Function.comp_apply, τ]
      rw [hn0]
      simp [eNat, S₀, S, sNat]
    have htail : (Ordinal.iSum fun n : ℕ ↦
        (S₀ ∘ τ) ⟨(n + 1 : ℕ), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 (n + 1))⟩) = 0 := by
      rw [Ordinal.iSum_eq_zero_iff]
      intro n
      have hn : eNat.symm ⟨(n + 1 : ℕ), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 (n + 1))⟩ =
          n + 1 := by
        rw [← natEquivIioOmega0_apply (n + 1), eNat.symm_apply_apply]
      dsimp only [Function.comp_apply, τ]
      rw [hn]
      dsimp only [eNat, S₀, S, sNat]
      rw [natEquivIioOmega0_apply]
      dsimp only
      rw [if_natCast_add_two_eq_zero n, Nat.cast_zero]
    rw [h0, htail, add_zero]
  have h3_mem : (3 : Ordinal.{u}) ∈ injectiveSums S₀ := by
    rw [mem_injectiveSums_iff]
    refine ⟨id, Function.injective_id, ?_⟩
    symm
    dsimp only [Function.comp_id]
    rw [Ordinal.sumIio_omega0, PaperLib.Ordinal.iSum_nat_succ, PaperLib.Ordinal.iSum_nat_succ]
    have h0 : S₀ ⟨(0 : ℕ), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 0)⟩ = 1 := by
      simp [S₀, S, sNat]
    have h1 : S₀ ⟨((0 + 1 : ℕ) : Ordinal.{u}),
        Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 1)⟩ = 2 := by
      simp [S₀, S, sNat]
    have htail : (Ordinal.iSum fun n : ℕ ↦
        S₀ ⟨((n + 1 + 1 : ℕ) : Ordinal.{u}),
          Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 (n + 2))⟩) = 0 := by
      rw [Ordinal.iSum_eq_zero_iff]
      intro n
      dsimp only [S₀, S, sNat]
      rw [if_natCast_add_two_eq_zero n, Nat.cast_zero]
    rw [h0, h1, htail, add_zero]
    exact_mod_cast (by decide : (1 : ℕ) + 2 = 3)
  have hsub123 : ({1, 2, 3} : Set Ordinal.{u}) ⊆ injectiveSums S₀ := by
    rintro x (rfl | rfl | rfl)
    · exact h1_mem
    · exact h2_mem
    · exact h3_mem
  have hbound : ∀ x ∈ injectiveSums S, x ≤ 3 := by
    intro x hx
    rw [mem_injectiveSums_iff] at hx
    rcases hx with ⟨φ, hφ_inj, rfl⟩
    rw [Ordinal.sumIio_omega0_mul_two]
    classical
    let z0 : Set.Iio (ω * 2 : Ordinal.{u}) :=
      ⟨(0 : ℕ), Set.mem_Iio.mpr (natCast_lt_omega0_mul_two 0)⟩
    let z1 : Set.Iio (ω * 2 : Ordinal.{u}) :=
      ⟨(1 : ℕ), Set.mem_Iio.mpr (natCast_lt_omega0_mul_two 1)⟩
    let i1 : ℕ → Set.Iio (ω * 2 : Ordinal.{u}) :=
      fun n ↦ ⟨n, Set.mem_Iio.mpr ((Ordinal.natCast_lt_omega0 n).trans_le
        (Ordinal.mul_two ω ▸ le_self_add))⟩
    let i2 : ℕ → Set.Iio (ω * 2 : Ordinal.{u}) :=
      fun n ↦ ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩
    let M : ℕ :=
      (if h : ∃ n, φ (i1 n) = z0 then h.choose + 1 else 0) +
      (if h : ∃ n, φ (i1 n) = z1 then h.choose + 1 else 0) +
      (if h : ∃ n, φ (i2 n) = z0 then h.choose + 1 else 0) +
      (if h : ∃ n, φ (i2 n) = z1 then h.choose + 1 else 0)
    have htail1 : (Ordinal.iSum fun n : ℕ ↦ (S ∘ φ) (i1 (M + n))) = 0 := by
      rw [Ordinal.iSum_eq_zero_iff]
      intro n
      have hne0 : (φ (i1 (M + n))).1 ≠ 0 := by
        intro h0
        have heq : φ (i1 (M + n)) = z0 := Subtype.ext (by simpa [z0] using h0)
        have hex : ∃ m, φ (i1 m) = z0 := ⟨M + n, heq⟩
        have hm : hex.choose = M + n := by
          have := hφ_inj (hex.choose_spec.trans heq.symm)
          have hval := congrArg Subtype.val this
          exact Nat.cast_inj.mp hval
        have hMge : hex.choose + 1 ≤ M := by simp only [M, hex, ↓reduceDIte]; omega
        omega
      have hne1 : (φ (i1 (M + n))).1 ≠ 1 := by
        intro h1
        have heq : φ (i1 (M + n)) = z1 := Subtype.ext (by simpa [z1] using h1)
        have hex : ∃ m, φ (i1 m) = z1 := ⟨M + n, heq⟩
        have hm : hex.choose = M + n := by
          have := hφ_inj (hex.choose_spec.trans heq.symm)
          have hval := congrArg Subtype.val this
          exact Nat.cast_inj.mp hval
        have hMge : hex.choose + 1 ≤ M := by simp only [M, hex, ↓reduceDIte]; omega
        omega
      simp [Function.comp_apply, S, sNat, hne0, hne1]
    have htail2 : (Ordinal.iSum fun n : ℕ ↦ (S ∘ φ) (i2 (M + n))) = 0 := by
      rw [Ordinal.iSum_eq_zero_iff]
      intro n
      have hne0 : (φ (i2 (M + n))).1 ≠ 0 := by
        intro h0
        have heq : φ (i2 (M + n)) = z0 := Subtype.ext (by simpa [z0] using h0)
        have hex : ∃ m, φ (i2 m) = z0 := ⟨M + n, heq⟩
        have hm : hex.choose = M + n := by
          have := hφ_inj (hex.choose_spec.trans heq.symm)
          have hval := (add_left_cancel_iff).mp (congrArg Subtype.val this)
          exact Nat.cast_inj.mp hval
        have hMge : hex.choose + 1 ≤ M := by simp only [M, hex, ↓reduceDIte]; omega
        omega
      have hne1 : (φ (i2 (M + n))).1 ≠ 1 := by
        intro h1
        have heq : φ (i2 (M + n)) = z1 := Subtype.ext (by simpa [z1] using h1)
        have hex : ∃ m, φ (i2 m) = z1 := ⟨M + n, heq⟩
        have hm : hex.choose = M + n := by
          have := hφ_inj (hex.choose_spec.trans heq.symm)
          have hval := (add_left_cancel_iff).mp (congrArg Subtype.val this)
          exact Nat.cast_inj.mp hval
        have hMge : hex.choose + 1 ≤ M := by simp only [M, hex, ↓reduceDIte]; omega
        omega
      simp [Function.comp_apply, S, sNat, hne0, hne1]
    rw [PaperLib.Ordinal.iSum_nat_split (fun n ↦ (S ∘ φ) (i1 n)) M, htail1, add_zero,
      PaperLib.Ordinal.iSum_nat_split (fun n ↦ (S ∘ φ) (i2 n)) M, htail2, add_zero]
    let g1 : Fin M → ℕ := fun k ↦ sNat (φ (i1 k.1))
    let g2 : Fin M → ℕ := fun k ↦ sNat (φ (i2 k.1))
    have hf1 : (Ordinal.iSum fun k : Fin M ↦ (S ∘ φ) (i1 k.1)) =
        ((List.ofFn g1).sum : Ordinal.{u}) := by
      rw [PaperLib.Ordinal.iSum_fin_eq_foldr_ofFn]
      have hmap : List.ofFn (fun k : Fin M ↦ (S ∘ φ) (i1 k.1)) =
          (List.ofFn g1).map (Nat.cast : ℕ → Ordinal.{u}) := by
        simp [List.ofFn_eq_map, S, g1]
      rw [hmap, foldr_natCast_eq]
    have hf2 : (Ordinal.iSum fun k : Fin M ↦ (S ∘ φ) (i2 k.1)) =
        ((List.ofFn g2).sum : Ordinal.{u}) := by
      rw [PaperLib.Ordinal.iSum_fin_eq_foldr_ofFn]
      have hmap : List.ofFn (fun k : Fin M ↦ (S ∘ φ) (i2 k.1)) =
          (List.ofFn g2).map (Nat.cast : ℕ → Ordinal.{u}) := by
        simp [List.ofFn_eq_map, S, g2]
      rw [hmap, foldr_natCast_eq]
    rw [hf1, hf2, ← Nat.cast_add, Fin.sum_ofFn g1, Fin.sum_ofFn g2]
    let emb : (Fin M ⊕ Fin M) ↪ Set.Iio (ω * 2 : Ordinal.{u}) :=
      { toFun := Sum.elim (fun k ↦ φ (i1 k.1)) (fun k ↦ φ (i2 k.1))
        inj' := by
          intro a b hab
          cases a with
          | inl k1 =>
            cases b with
            | inl k2 =>
              have h := hφ_inj hab
              exact congrArg Sum.inl (Fin.ext (Nat.cast_inj.mp (congrArg Subtype.val h)))
            | inr k2 =>
              have h := congrArg Subtype.val (hφ_inj hab)
              change (k1.1 : Ordinal.{u}) = ω + k2.1 at h
              exfalso
              exact (not_le_of_gt (Ordinal.natCast_lt_omega0 k1.1)) (le_self_add.trans_eq h.symm)
          | inr k1 =>
            cases b with
            | inl k2 =>
              have h := congrArg Subtype.val (hφ_inj hab)
              change ω + k1.1 = (k2.1 : Ordinal.{u}) at h
              exfalso
              exact (not_le_of_gt (Ordinal.natCast_lt_omega0 k2.1)) (le_self_add.trans_eq h)
            | inr k2 =>
              have h := congrArg Subtype.val (hφ_inj hab)
              have h' := (add_left_cancel_iff).mp h
              exact congrArg Sum.inr (Fin.ext (Nat.cast_inj.mp h')) }
    have htot : (∑ k : Fin M, g1 k) + (∑ k : Fin M, g2 k) ≤ 3 := by
      have heq_sum : (∑ k : Fin M, g1 k) + (∑ k : Fin M, g2 k) =
          ∑ x ∈ Finset.univ.map emb, sNat x := by
        rw [Finset.sum_map, Fintype.sum_sum_type]
        rfl
      rw [heq_sum, ← Finset.sum_filter_ne_zero]
      let B : Finset (Set.Iio (ω * 2 : Ordinal.{u})) := {z0, z1}
      have hleB : ∑ x ∈ (Finset.univ.map emb).filter (fun x ↦ sNat x ≠ 0), sNat x ≤
          ∑ x ∈ B, sNat x := by
        refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
        have hxne : sNat x ≠ 0 := (Finset.mem_filter.mp hx).2
        by_cases hx0 : x.1 = 0
        · have hxz0 : x = z0 := Subtype.ext (by simpa [z0] using hx0)
          simp [B, hxz0]
        · by_cases hx1 : x.1 = 1
          · have hxz1 : x = z1 := Subtype.ext (by simpa [z1] using hx1)
            simp [B, hxz1]
          · exfalso
            exact hxne (by simp [sNat, hx0, hx1])
      have hB : ∑ x ∈ B, sNat x = 3 := by
        simp [B, sNat, z0, z1]
      omega
    exact_mod_cast htot
  refine ⟨hsub123, hbound, fun U hU hZ_inf ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨i₁, hi₁⟩ := hU h1_mem
    obtain ⟨i₂, hi₂⟩ := hU h2_mem
    obtain ⟨i₃, hi₃⟩ := hU h3_mem
    let Z₀ : Set ℕ := eNat ⁻¹' { i : Set.Iio (ω : Ordinal.{u}) | U i = 0 }
    have hZ₀_inf : Z₀.Infinite := by
      intro hfin
      have hsub : { i : Set.Iio (ω : Ordinal.{u}) | U i = 0 } ⊆ eNat '' Z₀ := fun i hi ↦
        ⟨eNat.symm i, by simpa [Z₀] using hi, eNat.apply_symm_apply i⟩
      exact hZ_inf ((hfin.image eNat).subset hsub)
    have _ : Infinite Z₀ := hZ₀_inf.to_subtype
    have _ : Countable Z₀ := inferInstance
    have hZ_card : #Z₀ = ℵ₀ := le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk Z₀)
    obtain ⟨eZ⟩ : Nonempty (ℕ ≃ Z₀) := Cardinal.eq.mp (by rw [Cardinal.mk_nat, hZ_card])
    let ψ : Set.Iio (ω : Ordinal.{u}) → Set.Iio (ω : Ordinal.{u}) := fun i ↦
      match eNat.symm i with
      | 0 => i₁
      | 1 => i₂
      | 2 => i₃
      | n + 3 => eNat (eZ n).1
    have h12 : i₁ ≠ i₂ := by
      intro h
      have heq := hi₁.symm.trans (congrArg U h |>.trans hi₂)
      have hn : (1 : ℕ) = 2 := by exact_mod_cast heq
      omega
    have h13 : i₁ ≠ i₃ := by
      intro h
      have heq := hi₁.symm.trans (congrArg U h |>.trans hi₃)
      have hn : (1 : ℕ) = 3 := by exact_mod_cast heq
      omega
    have h23 : i₂ ≠ i₃ := by
      intro h
      have heq := hi₂.symm.trans (congrArg U h |>.trans hi₃)
      have hn : (2 : ℕ) = 3 := by exact_mod_cast heq
      omega
    have hU_z : ∀ n : ℕ, U (eNat (eZ n).1) = 0 := fun n ↦ (eZ n).2
    have h10 : ∀ n : ℕ, i₁ ≠ eNat (eZ n).1 := by
      intro n h
      have heq := hi₁.symm.trans (congrArg U h |>.trans (hU_z n))
      exact one_ne_zero heq
    have h20 : ∀ n : ℕ, i₂ ≠ eNat (eZ n).1 := by
      intro n h
      have heq := hi₂.symm.trans (congrArg U h |>.trans (hU_z n))
      have hn : (2 : ℕ) = 0 := by exact_mod_cast heq
      omega
    have h30 : ∀ n : ℕ, i₃ ≠ eNat (eZ n).1 := by
      intro n h
      have heq := hi₃.symm.trans (congrArg U h |>.trans (hU_z n))
      have hn : (3 : ℕ) = 0 := by exact_mod_cast heq
      omega
    have hψ_inj : Function.Injective ψ := by
      intro a b hab
      dsimp only [ψ] at hab
      rcases ha : eNat.symm a with _ | _ | _ | na <;>
        rcases hb : eNat.symm b with _ | _ | _ | nb <;>
        rw [ha, hb] at hab <;>
        dsimp only at hab
      · exact eNat.symm.injective (ha.trans hb.symm)
      · exact False.elim (h12 hab)
      · exact False.elim (h13 hab)
      · exact False.elim (h10 nb hab)
      · exact False.elim (h12 hab.symm)
      · exact eNat.symm.injective (ha.trans hb.symm)
      · exact False.elim (h23 hab)
      · exact False.elim (h20 nb hab)
      · exact False.elim (h13 hab.symm)
      · exact False.elim (h23 hab.symm)
      · exact eNat.symm.injective (ha.trans hb.symm)
      · exact False.elim (h30 nb hab)
      · exact False.elim (h10 na hab.symm)
      · exact False.elim (h20 na hab.symm)
      · exact False.elim (h30 na hab.symm)
      · have h1 := eNat.injective hab
        have h2 := eZ.injective (Subtype.ext h1)
        exact eNat.symm.injective (by omega)
    rw [mem_injectiveSums_iff]
    refine ⟨ψ, hψ_inj, ?_⟩
    symm
    rw [Ordinal.sumIio_omega0, PaperLib.Ordinal.iSum_nat_succ, PaperLib.Ordinal.iSum_nat_succ,
      PaperLib.Ordinal.iSum_nat_succ]
    have hψ0 : (U ∘ ψ) ⟨(0 : ℕ), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 0)⟩ = 1 := by
      have hn : eNat.symm ⟨(0 : ℕ), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 0)⟩ = 0 := by
        rw [← natEquivIioOmega0_apply 0, eNat.symm_apply_apply]
      dsimp only [Function.comp_apply, ψ]; rw [hn]; exact hi₁
    have hψ1 : (U ∘ ψ) ⟨((0 + 1 : ℕ) : Ordinal.{u}),
        Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 1)⟩ = 2 := by
      have hn : eNat.symm ⟨((0 + 1 : ℕ) : Ordinal.{u}),
          Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 1)⟩ = 1 := by
        rw [← natEquivIioOmega0_apply 1, eNat.symm_apply_apply]
      dsimp only [Function.comp_apply, ψ]; rw [hn]; exact hi₂
    have hψ2 : (U ∘ ψ) ⟨((0 + 1 + 1 : ℕ) : Ordinal.{u}),
        Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 2)⟩ = 3 := by
      have hn : eNat.symm ⟨((0 + 1 + 1 : ℕ) : Ordinal.{u}),
          Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 2)⟩ = 2 := by
        rw [← natEquivIioOmega0_apply 2, eNat.symm_apply_apply]
      dsimp only [Function.comp_apply, ψ]; rw [hn]; exact hi₃
    have htail : (Ordinal.iSum fun n : ℕ ↦
        (U ∘ ψ) ⟨((n + 1 + 1 + 1 : ℕ) : Ordinal.{u}),
           Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 (n + 3))⟩) = 0 := by
      rw [Ordinal.iSum_eq_zero_iff]
      intro n
      have hn : eNat.symm ⟨((n + 1 + 1 + 1 : ℕ) : Ordinal.{u}),
          Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 (n + 3))⟩ = n + 3 := by
        rw [← natEquivIioOmega0_apply (n + 3), eNat.symm_apply_apply]
      dsimp only [Function.comp_apply, ψ]; rw [hn]; exact hU_z n
    rw [hψ0, hψ1, hψ2, htail, add_zero]
    exact_mod_cast (by decide : (1 : ℕ) + (2 + 3) = 6)
  · intro h6
    exact (not_le_of_gt (ord_natCast_lt (a := 3) (b := 6) (by decide))) (hbound 6 h6)

end Theo1BlockUnionCounterexample

end Papers.arxiv_2201_07345
