module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Dung The Tran,
   "The Erdos-Falconer distance problem in the tree setting", arXiv:2203.10423 (v1),
   https://arxiv.org/abs/2203.10423. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2203_10423.ArbitraryFieldTrees
public import Papers.arxiv_2203_10423.Defs
public import Papers.arxiv_2203_10423.LargeFieldTrees
public import Papers.arxiv_2203_10423.MediumFieldTrees
public import Papers.arxiv_2203_10423.PinnedLemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples and Joint-Satisfiability Witnesses

This module provides compiling counterexamples on genuine carriers for the source omissions in
Lemma 2.5 and Theorem 4.1 of Pham–Senger–Tran (`arXiv:2203.10423v1`), together with explicit
joint-satisfiability non-vacuity witnesses for all main theorems over $\mathbb{R}^2$,
$(\mathbb{Z}/p\mathbb{Z})^2$ (in both the strict medium-size and large-size regimes), finite
fields of odd characteristic, and $\mathbb{C}^2$ (with genuine isotropic lines).

## Main declarations

- `Papers.«arxiv-2203.10423».counterexample_lemma_2_5_missing_char_cutoff`: counterexample to
  Lemma 2.5 without the positive-characteristic cutoff on $(\mathbb{Z}/p\mathbb{Z})^2$ for
  arbitrarily large primes $p \equiv 3 \pmod 4$.
- `Papers.«arxiv-2203.10423».counterexample_lemma_2_5_card_one`: counterexample to Lemma 2.5 at
  $|E| = 1$ over $\mathbb{R}^2$.
- `Papers.«arxiv-2203.10423».counterexample_theorem_4_1_card_one`: counterexample to Theorem 4.1
  without a lower cardinality bound on $K_2$ and $\{(0, 0)\} \subset \mathbb{R}^2$.
- `Papers.«arxiv-2203.10423».starTree`, `Papers.«arxiv-2203.10423».isTree_starTree`,
  `Papers.«arxiv-2203.10423».card_edgeFinset_starTree`: the $k$-edge star tree on
  $\mathrm{Fin}\,(k + 1)$.
- `Papers.«arxiv-2203.10423».nonvacuity_theorem_1_1_ou_taylor`: joint witness for Theorem 1.1
  using $[-1, 1]^2$ and `starTree k`.
- `Papers.«arxiv-2203.10423».nonvacuity_prime_medium_regime`,
  `Papers.«arxiv-2203.10423».nonvacuity_prime_and_finite_field_large_regime`: joint witnesses for
  Lemma 2.2, Theorem 3.1, Theorem 3.2, Theorem 3.3, and Theorem 1.2 in the strict medium-size
  regime $5 \cdot 2^{16k} p^{5/4} \le |E| \le p^{4/3}$ and on $(\mathbb{Z}/p\mathbb{Z})^2$.
- `Papers.«arxiv-2203.10423».nonvacuity_arbitrary_field_real`,
  `Papers.«arxiv-2203.10423».nonvacuity_arbitrary_field_zmod`,
  `Papers.«arxiv-2203.10423».nonvacuity_arbitrary_field_complex`: joint witnesses for Lemma 2.5,
  Theorem 4.1, and Theorem 1.3 over $\mathbb{R}$, $\mathbb{Z}/p\mathbb{Z}$, and $\mathbb{C}$
  (with genuine isotropic lines).

## Source correspondence

- `arXiv:2203.10423v1` (`main.tex`):
  - Lemma 2.5 (`\label{arbi}`, lines 232–255) and Theorem 4.1 (`\label{techArbi}`, lines
    320–322): counterexamples in Part 1.
  - Theorems 1.1 (`\label{O-T}`), 1.2 (`\label{tree0}`), 1.3 (`\label{tree1}`), 3.1
    (`\label{techP}`), 3.2 (`\label{techPP}`), 3.3 (`\label{techPPF_Q}`), 4.1 (`\label{techArbi}`),
    and Lemmas 2.2 (`\label{54}`), 2.5 (`\label{arbi}`): joint non-vacuity witnesses in Part 2.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_10423

open PlanarDistance FiniteFieldIncidence EuclideanGeometry

/-! ### 1. Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

private lemma prod_mod_four_eq_one_of_forall :
    ∀ L : List ℕ, (∀ q ∈ L, q % 4 = 1) → L.prod % 4 = 1
  | [], _ => by simp
  | a :: t, h => by
    have ha : a % 4 = 1 := h a (by simp)
    have ht : t.prod % 4 = 1 := prod_mod_four_eq_one_of_forall t fun q hq ↦ h q (by simp [hq])
    rw [List.prod_cons, Nat.mul_mod, ha, ht]

/-- Euclid-style existence of arbitrarily large primes congruent to $3 \pmod 4$. -/
private lemma exists_prime_gt_mod_four_eq_three (B : ℕ) :
    ∃ p : ℕ, B ≤ p ∧ p.Prime ∧ p % 4 = 3 := by
  let m := max B 3
  let N := 4 * Nat.factorial m - 1
  have hm3 : 3 ≤ m := le_max_right B 3
  have hfact : 6 ≤ Nat.factorial m :=
    (show 6 = Nat.factorial 3 by decide) ▸ Nat.factorial_le hm3
  have hN_pos : 1 < N := by omega
  have hN_mod : N % 4 = 3 := by omega
  have hex : ∃ q ∈ N.primeFactorsList, q % 4 = 3 := by
    by_contra hno
    push Not at hno
    have hall : ∀ q ∈ N.primeFactorsList, q % 4 = 1 := by
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
      have hqd : q ∣ N := Nat.dvd_of_mem_primeFactorsList hq
      have hq2 : q ≠ 2 := by
        rintro rfl
        have : N % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hqd
        omega
      rcases hqp.eq_two_or_odd with rfl | hodd
      · exact (hq2 rfl).elim
      · have hne3 : q % 4 ≠ 3 := hno q hq
        omega
    have hprod1 : N.primeFactorsList.prod % 4 = 1 := prod_mod_four_eq_one_of_forall _ hall
    rw [Nat.prod_primeFactorsList (by omega)] at hprod1
    omega
  obtain ⟨p, hp_mem, hp4⟩ := hex
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
  have hp_dvdN : p ∣ N := Nat.dvd_of_mem_primeFactorsList hp_mem
  refine ⟨p, ?_, hp_prime, hp4⟩
  by_contra hlt
  push Not at hlt
  have hpm : p ≤ m := le_trans hlt.le (le_max_left B 3)
  have hp_fact : p ∣ 4 * Nat.factorial m :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hp_prime.pos hpm) 4
  have hN_add : N + 1 = 4 * Nat.factorial m := by omega
  rw [← hN_add] at hp_fact
  have hp_one : p ∣ 1 := (Nat.dvd_add_right hp_dvdN).mp hp_fact
  exact hp_prime.not_dvd_one hp_one

private lemma not_isSquare_neg_one_real : ¬ IsSquare (-1 : ℝ) := by
  rintro ⟨a, ha⟩
  have ha2 : 0 ≤ a * a := mul_self_nonneg a
  linarith

private lemma ringChar_real_eq_zero : ringChar ℝ = 0 :=
  ringChar.eq_zero

private lemma ringChar_complex_eq_zero : ringChar ℂ = 0 :=
  ringChar.eq_zero

/-- Counterexample showing that `lemma_2_5_arbitrary_field` fails if the positive-characteristic
cutoff `ringChar F ≠ 0 → |E| ≤ (ringChar F)^(4/3)` is omitted: for every positive constant `c > 0`
and every `N₀ : ℕ`, there exist a prime `p` (`p ≡ 3 mod 4`) and
`E = Finset.univ : Finset (ZMod p × ZMod p)` with `N₀ ≤ E.card`, `2 ≤ E.card`, and zero points on
every isotropic line (`M = 0 < E.card / 4`), yet every `x : ZMod p × ZMod p` satisfies
`(pinnedNonzeroDistSet x E).card < c * E.card^(2/3)`. -/
theorem counterexample_lemma_2_5_missing_char_cutoff (c : ℝ) (hc : 0 < c) (N₀ : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      let E : Finset (ZMod p × ZMod p) := Finset.univ
      N₀ ≤ E.card ∧ 2 ≤ E.card ∧
        (0 : ℝ) < (E.card : ℝ) / 4 ∧
        (∀ ℓ : AffineLine (ZMod p), IsIsotropicLine ℓ →
          ((E.filter fun q ↦ ℓ.mem q).card : ℝ) ≤ 0) ∧
        ∀ x : ZMod p × ZMod p,
          ((pinnedNonzeroDistSet x E).card : ℝ) < c * (E.card : ℝ) ^ (2 / 3 : ℝ) := by
  let B : ℕ := max N₀ (⌈(1 / c) ^ 3⌉₊ + 2)
  obtain ⟨p, hp_ge, hp_prime, hp4⟩ := exists_prime_gt_mod_four_eq_three B
  have : Fact p.Prime := ⟨hp_prime⟩
  refine ⟨p, ⟨hp_prime⟩, ?_⟩
  intro E
  have hE_card : E.card = p * p := by
    simp [E, Fintype.card_prod, ZMod.card]
  have hp_pos_nat : 0 < p := hp_prime.pos
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hB_N₀ : N₀ ≤ B := le_max_left _ _
  have hB_ceil : ⌈(1 / c) ^ 3⌉₊ + 2 ≤ B := le_max_right _ _
  have hp_le_E : p ≤ E.card := by
    rw [hE_card]
    exact Nat.le_mul_of_pos_right p hp_pos_nat
  refine ⟨le_trans hB_N₀ (le_trans hp_ge hp_le_E), by nlinarith, ?_, ?_, ?_⟩
  · have hE_pos : (0 : ℝ) < (E.card : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by omega) hp_le_E)
    positivity
  · intro ℓ hℓ
    have hns : ¬ IsSquare (-1 : ZMod p) := by
      rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
      exact not_not.mpr hp4
    exact absurd hℓ (not_isIsotropicLine_of_not_isSquare_neg_one hns ℓ)
  · intro x
    have hlt_p_nat : (pinnedNonzeroDistSet x E).card < p := by
      simpa [ZMod.card] using card_pinnedNonzeroDistSet_lt_card_field x E
    have hlt_p : ((pinnedNonzeroDistSet x E).card : ℝ) < (p : ℝ) := by
      exact_mod_cast hlt_p_nat
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_nat
    have hceil_lt_p : (⌈(1 / c) ^ 3⌉₊ : ℝ) < (p : ℝ) := by
      exact_mod_cast (by omega : ⌈(1 / c) ^ 3⌉₊ < p)
    have hinv_cube_lt : (1 / c) ^ 3 < (p : ℝ) :=
      (Nat.le_ceil _).trans_lt hceil_lt_p
    have hp13_cube : ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (p : ℝ) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hp_pos.le]
      norm_num
    have hinv_lt_p13 : 1 / c < (p : ℝ) ^ (1 / 3 : ℝ) := by
      refine lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg hp_pos.le _) ?_
      rwa [hp13_cube]
    have hone_lt : 1 < c * (p : ℝ) ^ (1 / 3 : ℝ) := by
      have h := mul_lt_mul_of_pos_left hinv_lt_p13 hc
      rwa [mul_one_div_cancel hc.ne'] at h
    have hp_lt_mul : (p : ℝ) < c * ((p : ℝ) * (p : ℝ) ^ (1 / 3 : ℝ)) := by
      have h := mul_lt_mul_of_pos_left hone_lt hp_pos
      linarith
    have hE_rpow : (E.card : ℝ) ^ (2 / 3 : ℝ) = (p : ℝ) * (p : ℝ) ^ (1 / 3 : ℝ) := by
      have hE_real : (E.card : ℝ) = (p : ℝ) ^ (2 : ℝ) := by
        rw [hE_card, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        push_cast; ring
      rw [hE_real, ← Real.rpow_mul hp_pos.le,
        show (2 : ℝ) * (2 / 3 : ℝ) = 1 + (1 / 3 : ℝ) by norm_num,
        Real.rpow_add hp_pos, Real.rpow_one]
    rw [hE_rpow]
    exact hlt_p.trans hp_lt_mul

/-- Counterexample showing that `lemma_2_5_arbitrary_field` fails at cardinality `n = 1` over `ℝ`
without `2 ≤ E.card`: for `E = {(0, 0)} ⊂ ℝ^2` and `M = 0`, `|E| = 1`, `ringChar ℝ = 0`,
`M = 0 < 1 / 4 = |E| / 4`, and every isotropic line in `ℝ^2` contains `0 ≤ M` points of `E` (as no
isotropic lines exist over `ℝ`), yet `pinnedNonzeroDistSet x E = ∅` for every `x ∈ E`. -/
theorem counterexample_lemma_2_5_card_one :
    let E : Finset (ℝ × ℝ) := {(0, 0)}
    E.card = 1 ∧
      (ringChar ℝ ≠ 0 → (E.card : ℝ) ≤ (ringChar ℝ : ℝ) ^ (4 / 3 : ℝ)) ∧
      (0 : ℝ) < (E.card : ℝ) / 4 ∧
      (∀ ℓ : AffineLine ℝ, IsIsotropicLine ℓ →
        ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ 0) ∧
      ∀ x ∈ E, pinnedNonzeroDistSet x E = ∅ := by
  intro E
  refine ⟨by simp [E], fun h ↦ absurd ringChar_real_eq_zero h, by simp [E], ?_, ?_⟩
  · intro ℓ hℓ
    exact absurd hℓ (not_isIsotropicLine_of_not_isSquare_neg_one not_isSquare_neg_one_real ℓ)
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    simp [E, pinnedNonzeroDistSet_def]

/-- Counterexample showing that `theorem_4_1_arbitrary_field` fails if its lower cardinality
threshold `2 ^ (3 * k + 3) ≤ E.card` is omitted: for `T = ⊤ : SimpleGraph (Fin 2)` (`k = 1`) and
`E = {(0, 0)} ⊂ ℝ^2`, `|E| = 1`, `ringChar ℝ = 0`, and for every `K ≥ 4` every isotropic line
meets `E` in at most `4⁻¹ * (16 * K) ^ (-(k - 1)) * ⌊|E| / 8⌋ ^ ((2 / 3) ^ (k - 1))` points, yet
`pinnedTreeEdgeLengthVectors T 0 x E = ∅` for every `x ∈ E`. -/
theorem counterexample_theorem_4_1_card_one :
    let T : SimpleGraph (Fin 2) := ⊤
    let E : Finset (ℝ × ℝ) := {(0, 0)}
    T.IsTree ∧ T.edgeFinset.card = 1 ∧ E.card = 1 ∧
      (ringChar ℝ ≠ 0 → (E.card : ℝ) ≤ (ringChar ℝ : ℝ) ^ (4 / 3 : ℝ)) ∧
      (∀ K : ℝ, 4 ≤ K → ∀ ℓ : AffineLine ℝ, IsIsotropicLine ℓ →
        ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤
          (1 / 4 : ℝ) * ((16 * K) ^ (1 - 1 : ℕ))⁻¹ *
            ((E.card / 8 : ℕ) : ℝ) ^ ((2 / 3 : ℝ) ^ (1 - 1 : ℕ))) ∧
      ∀ x ∈ E, pinnedTreeEdgeLengthVectors T 0 x E = ∅ := by
  intro T E
  refine ⟨isTree_top_fin_two, card_edgeFinset_top_fin_two, by simp [E],
    fun h ↦ absurd ringChar_real_eq_zero h, ?_, ?_⟩
  · intro _ _ ℓ hℓ
    exact absurd hℓ (not_isIsotropicLine_of_not_isSquare_neg_one not_isSquare_neg_one_real ℓ)
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    rw [Finset.eq_empty_iff_forall_notMem]
    intro L hL
    obtain ⟨ψ, hψ, -⟩ := mem_pinnedTreeEdgeLengthVectors_iff.mp hL
    obtain ⟨hψ0, hψE⟩ := isPinnedTreeRealization_iff.mp hψ
    have hψ1 : ψ 1 = (0, 0) := Finset.mem_singleton.mp (hψE 1 (by decide))
    have h01 : (1 : Fin 2) = 0 := ψ.injective (hψ1.trans hψ0.symm)
    exact (by decide : (1 : Fin 2) ≠ 0) h01

end ErrataCounterexamples

/-! ### 2. Star Trees and Joint-Satisfiability Non-Vacuity Witnesses -/

section StarTree

/-- The star tree on `Fin (k + 1)` centered at vertex `0`, having `k` edges. -/
def starTree (k : ℕ) : SimpleGraph (Fin (k + 1)) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨by
    rintro u v (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
    · exact Or.inr ⟨rfl, hv⟩
    · exact Or.inl ⟨rfl, hu⟩⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨rfl, hu⟩ | ⟨rfl, hu⟩ <;> exact hu rfl⟩

@[simp]
theorem starTree_adj (k : ℕ) (u v : Fin (k + 1)) :
    (starTree k).Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := Iff.rfl

instance instDecidableRelStarTreeAdj (k : ℕ) : DecidableRel (starTree k).Adj :=
  fun u v ↦ decidable_of_iff _ (starTree_adj k u v).symm

/-- `starTree k` has exactly `k` edges. -/
theorem card_edgeFinset_starTree (k : ℕ) : (starTree k).edgeFinset.card = k := by
  let f : Fin k → Sym2 (Fin (k + 1)) := fun i ↦ s(0, i.succ)
  have himg : (starTree k).edgeFinset = Finset.univ.image f := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_univ,
        true_and, f, Sym2.eq_iff]
      constructor
      · rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
        · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hb
          exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
        · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr ha
          exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, Fin.succ_ne_zero i⟩
        · exact Or.inr ⟨rfl, Fin.succ_ne_zero i⟩
  have hinj : Function.Injective f := by
    intro i j h
    rw [show f i = s(0, i.succ) from rfl, show f j = s(0, j.succ) from rfl, Sym2.eq_iff] at h
    rcases h with ⟨_, hij⟩ | ⟨h0, _⟩
    · exact Fin.succ_injective k hij
    · exact absurd h0.symm (Fin.succ_ne_zero j)
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- `starTree k` is a tree on `Fin (k + 1)`. -/
theorem isTree_starTree (k : ℕ) : (starTree k).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.Connected.mk fun u v ↦ ?_, ?_⟩
  · have hreach0 : ∀ w : Fin (k + 1), (starTree k).Reachable 0 w := by
      intro w
      by_cases hw : w = 0
      · subst hw; exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable ((starTree_adj k 0 w).mpr (Or.inl ⟨rfl, hw⟩))
    exact (hreach0 u).symm.trans (hreach0 v)
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← SimpleGraph.edgeFinset_card, card_edgeFinset_starTree]

end StarTree

section NonVacuityWitnesses

/-- Joint non-vacuity witness for `theorem_1_1_ou_taylor`: for every `k ≥ 1`, `starTree k`
and the planar unit cube `[-1, 1]^2` satisfy all hypotheses and the positive-volume conclusion of
`theorem_1_1_ou_taylor`. -/
theorem nonvacuity_theorem_1_1_ou_taylor {k : ℕ} (hk : 1 ≤ k) :
    let T := starTree k
    let A := MeasureTheory.closedCube 2 1
    T.IsTree ∧ T.edgeFinset.card = k ∧ 1 ≤ T.edgeFinset.card ∧
      IsCompact A ∧ ENNReal.ofReal (5 / 4 : ℝ) < dimH A ∧
      ∃ x ∈ A, 0 < MeasureTheory.volume (pinnedTreeEdgeLengthSet T 0 x A) := by
  intro T A
  have hT : T.IsTree := isTree_starTree k
  have hk_edges : T.edgeFinset.card = k := card_edgeFinset_starTree k
  have hk1 : 1 ≤ T.edgeFinset.card := hk_edges.symm ▸ hk
  have hA : IsCompact A := MeasureTheory.isCompact_closedCube 2 1
  have hdim : ENNReal.ofReal (5 / 4 : ℝ) < dimH A := dimH_closedCube_two_gt
  exact ⟨hT, hk_edges, hk1, hA, hdim, theorem_1_1_ou_taylor T hT hk1 0 A hA hdim⟩

/-- Joint non-vacuity witness in the strict medium-size regime over prime fields: for every
`k ≥ 1`, there exist a prime `p` and a subset `E ⊆ (ZMod p)^2` satisfying
`5 * 2^(16*k) * p^(5/4) ≤ E.card ≤ p^(4/3)` together with the conclusions of
`theorem_2_1_murphy_prime`, `lemma_2_2_medium_size`, `theorem_3_1_medium_size`, and
`theorem_1_2_pinned_trees_prime` on `starTree k`. -/
theorem nonvacuity_prime_medium_regime {k : ℕ} (hk : 1 ≤ k) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (E : Finset (ZMod p × ZMod p)),
      (starTree k).IsTree ∧ (starTree k).edgeFinset.card = k ∧
        5 * (2 : ℝ) ^ (16 * k) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) ∧
        (E.card : ℝ) ≤ (p : ℝ) ^ (4 / 3 : ℝ) ∧
        (∃ C > 0, (isoscelesTriples E E : ℝ) ≤
          C * ((E.card : ℝ) ^ 3 / (p : ℝ) +
            (p : ℝ) ^ (2 / 3 : ℝ) * (E.card : ℝ) ^ (5 / 3 : ℝ) +
            (p : ℝ) ^ (1 / 4 : ℝ) * (E.card : ℝ) ^ 2)) ∧
        (∃ c > 0, ∃ H' ⊆ E, ((E.card : ℝ) + 1) / (2 : ℝ) ^ 8 ≤ (H'.card : ℝ) ∧
          ∀ x ∈ H', c * (p : ℝ) ≤ ((pinnedNonzeroDistSet x E).card : ℝ)) ∧
        (∃ c > 0, ∃ E' ⊆ E, (E.card : ℝ) / (2 : ℝ) ^ (8 * k) ≤ (E'.card : ℝ) ∧
          ∀ x ∈ E', c * (p : ℝ) ^ k ≤
            ((pinnedTreeEdgeLengthVectors (starTree k) 0 x E).card : ℝ)) ∧
        (∃ c > 0, ∃ E' ⊆ E, (E.card : ℝ) / (2 : ℝ) ^ (24 * k + 2) ≤ (E'.card : ℝ) ∧
          ∀ x ∈ E', c * (p : ℝ) ^ k ≤
            ((pinnedTreeEdgeLengthVectors (starTree k) 0 x E).card : ℝ)) := by
  let M : ℕ := 5 * 2 ^ (16 * k) + 1
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (M ^ 12 + 1)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  let m : ℕ := ⌊(p : ℝ) ^ (4 / 3 : ℝ)⌋₊
  have hp43_le_sq : (p : ℝ) ^ (4 / 3 : ℝ) ≤ ((p * p : ℕ) : ℝ) := by
    have h1 : (p : ℝ) ^ (4 / 3 : ℝ) ≤ (p : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp_one (by norm_num)
    have h2 : (p : ℝ) ^ (2 : ℝ) = ((p * p : ℕ) : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring
    exact h1.trans_eq h2
  have hm_le_univ : m ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
    exact Nat.floor_le_of_le hp43_le_sq
  obtain ⟨E, _, hE_card⟩ := Finset.exists_subset_card_eq hm_le_univ
  have hm_le_rpow : (E.card : ℝ) ≤ (p : ℝ) ^ (4 / 3 : ℝ) := by
    rw [hE_card]
    exact Nat.floor_le (by positivity)
  have hM_le_p112 : (M : ℝ) ≤ (p : ℝ) ^ (1 / 12 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (by positivity) ?_
    have hp12 : ((p : ℝ) ^ (1 / 12 : ℝ)) ^ 12 = (p : ℝ) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (1 / 12 : ℝ)) 12, ← Real.rpow_mul hp_pos.le]
      norm_num
    rw [hp12]
    exact_mod_cast (show M ^ 12 ≤ p by omega)
  have hp54_one : 1 ≤ (p : ℝ) ^ (5 / 4 : ℝ) := Real.one_le_rpow hp_one (by norm_num)
  have hM_mul_p54 : (M : ℝ) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (p : ℝ) ^ (4 / 3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hM_le_p112 (by positivity : 0 ≤ (p : ℝ) ^ (5 / 4 : ℝ))
    have hexp : (p : ℝ) ^ (1 / 12 : ℝ) * (p : ℝ) ^ (5 / 4 : ℝ) = (p : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add hp_pos]
      norm_num
    exact h1.trans_eq hexp
  have h5_le_E : 5 * (2 : ℝ) ^ (16 * k) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) := by
    have hM_real : (M : ℝ) = 5 * (2 : ℝ) ^ (16 * k) + 1 := by
      dsimp only [M]; push_cast; ring
    have hlt_floor : (p : ℝ) ^ (4 / 3 : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hE_card]
    rw [hM_real] at hM_mul_p54
    linarith
  have h5_med : 5 * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (16 * k) := one_le_pow₀ (by norm_num)
    nlinarith
  have hT := isTree_starTree k
  have hk_edges := card_edgeFinset_starTree k
  obtain ⟨C21, hC21_pos, h21⟩ := theorem_2_1_murphy_prime
  obtain ⟨c22, hc22_pos, h22⟩ := lemma_2_2_medium_size
  obtain ⟨c31, hc31_pos, h31⟩ := theorem_3_1_medium_size.{0} hk
  obtain ⟨c12, hc12_pos, h12⟩ := theorem_1_2_pinned_trees_prime.{0} hk
  refine ⟨p, ⟨hp_prime⟩, E, hT, hk_edges, h5_le_E, hm_le_rpow,
    ⟨C21, hC21_pos, h21 E⟩,
    ⟨c22, hc22_pos, h22 E E rfl h5_med⟩,
    ⟨c31, hc31_pos, h31 (starTree k) hT hk_edges 0 p E E rfl h5_le_E⟩,
    ⟨c12, hc12_pos, h12 (starTree k) hT hk_edges 0 p E h5_le_E⟩⟩

/-- Joint non-vacuity witness on `Finset.univ : Finset (ZMod p × ZMod p)` for the large-size and
global prime/finite-field theorems (`lemma_2_2_medium_size`, `theorem_3_1_medium_size`,
`theorem_3_2_large_size_prime`, `theorem_3_3_large_size_finite_field`, and
`theorem_1_2_pinned_trees_prime`) on `starTree k`. -/
theorem nonvacuity_prime_and_finite_field_large_regime {k : ℕ} (hk : 1 ≤ k) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      let E : Finset (ZMod p × ZMod p) := Finset.univ
      (starTree k).IsTree ∧ (starTree k).edgeFinset.card = k ∧
        ringChar (ZMod p) ≠ 2 ∧
        5 * (2 : ℝ) ^ (16 * k) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) ∧
        4 * (2 : ℝ) ^ (16 * k) * (Fintype.card (ZMod p) : ℝ) ^ (4 / 3 : ℝ) ≤ (E.card : ℝ) ∧
        (∃ c > 0, ∃ H' ⊆ E, ((E.card : ℝ) + 1) / (2 : ℝ) ^ 8 ≤ (H'.card : ℝ) ∧
          ∀ x ∈ H', c * (p : ℝ) ≤ ((pinnedNonzeroDistSet x E).card : ℝ)) ∧
        (∃ c > 0, ∃ E' ⊆ E, (E.card : ℝ) / (2 : ℝ) ^ (8 * k) ≤ (E'.card : ℝ) ∧
          ∀ x ∈ E', c * (p : ℝ) ^ k ≤
            ((pinnedTreeEdgeLengthVectors (starTree k) 0 x E).card : ℝ)) ∧
        (∃ c > 0, ∃ E' ⊆ E, (E.card : ℝ) / (2 : ℝ) ^ (8 * k) ≤ (E'.card : ℝ) ∧
          ∀ x ∈ E', c * (Fintype.card (ZMod p) : ℝ) ^ k ≤
            ((pinnedTreeEdgeLengthVectors (starTree k) 0 x E).card : ℝ)) ∧
        (∃ c > 0, ∃ E' ⊆ E, (E.card : ℝ) / (2 : ℝ) ^ (24 * k + 2) ≤ (E'.card : ℝ) ∧
          ∀ x ∈ E', c * (p : ℝ) ^ k ≤
            ((pinnedTreeEdgeLengthVectors (starTree k) 0 x E).card : ℝ)) := by
  let M : ℕ := 5 * 2 ^ (16 * k)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (M ^ 2)
  have : Fact p.Prime := ⟨hp_prime⟩
  refine ⟨p, ⟨hp_prime⟩, ?_⟩
  intro E
  have hM5 : 5 ≤ M := by
    have : 1 ≤ 2 ^ (16 * k) := Nat.one_le_pow _ _ (by norm_num)
    dsimp only [M]; omega
  have hp25 : 25 ≤ p := le_trans (by nlinarith) hp_ge
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hE_card : (E.card : ℝ) = (p : ℝ) ^ (2 : ℕ) := by
    simp [E, Fintype.card_prod, ZMod.card]; ring
  have hM_le_p12 : (M : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
    have hp12 : ((p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (p : ℝ) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hp_pos.le]
      norm_num
    rw [hp12]
    exact_mod_cast hp_ge
  have hM_le_p23 : (M : ℝ) ≤ (p : ℝ) ^ (2 / 3 : ℝ) :=
    hM_le_p12.trans (Real.rpow_le_rpow_of_exponent_le hp_one (by norm_num))
  have hM_mul_p43 : (M : ℝ) * (p : ℝ) ^ (4 / 3 : ℝ) ≤ (E.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hM_le_p23 (by positivity : 0 ≤ (p : ℝ) ^ (4 / 3 : ℝ))
    have hexp : (p : ℝ) ^ (2 / 3 : ℝ) * (p : ℝ) ^ (4 / 3 : ℝ) = (E.card : ℝ) := by
      rw [← Real.rpow_add hp_pos, hE_card, ← Real.rpow_natCast (p : ℝ) 2]
      norm_num
    exact h1.trans_eq hexp
  have hM_real : (M : ℝ) = 5 * (2 : ℝ) ^ (16 * k) := by dsimp only [M]; push_cast; ring
  have hp54_le_p43 : (p : ℝ) ^ (5 / 4 : ℝ) ≤ (p : ℝ) ^ (4 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp_one (by norm_num)
  have hlo54 : 5 * (2 : ℝ) ^ (16 * k) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) := by
    have h1 : 5 * (2 : ℝ) ^ (16 * k) * (p : ℝ) ^ (5 / 4 : ℝ) ≤
        5 * (2 : ℝ) ^ (16 * k) * (p : ℝ) ^ (4 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hp54_le_p43 (by positivity)
    linarith [hM_real ▸ hM_mul_p43]
  have hlo43_p : 4 * (2 : ℝ) ^ (16 * k) * (p : ℝ) ^ (4 / 3 : ℝ) ≤ (E.card : ℝ) := by
    have h45 : 4 * (2 : ℝ) ^ (16 * k) ≤ 5 * (2 : ℝ) ^ (16 * k) := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (16 * k)]
    have h1 : 4 * (2 : ℝ) ^ (16 * k) * (p : ℝ) ^ (4 / 3 : ℝ) ≤
        5 * (2 : ℝ) ^ (16 * k) * (p : ℝ) ^ (4 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right h45 (by positivity)
    linarith [hM_real ▸ hM_mul_p43]
  have hlo43 : 4 * (2 : ℝ) ^ (16 * k) * (Fintype.card (ZMod p) : ℝ) ^ (4 / 3 : ℝ) ≤
      (E.card : ℝ) := by rwa [ZMod.card]
  have h5_med : 5 * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (16 * k) := one_le_pow₀ (by norm_num)
    nlinarith
  have hT := isTree_starTree k
  have hk_edges := card_edgeFinset_starTree k
  obtain ⟨c22, hc22_pos, h22⟩ := lemma_2_2_medium_size
  obtain ⟨c32, hc32_pos, h32⟩ := theorem_3_2_large_size_prime.{0} hk
  obtain ⟨c33, hc33_pos, h33⟩ := theorem_3_3_large_size_finite_field.{0, 0} hk
  obtain ⟨c12, hc12_pos, h12⟩ := theorem_1_2_pinned_trees_prime.{0} hk
  exact ⟨hT, hk_edges, hchar, hlo54, hlo43,
    ⟨c22, hc22_pos, h22 E E rfl h5_med⟩,
    ⟨c32, hc32_pos, h32 (starTree k) hT hk_edges 0 p E E rfl hlo43_p⟩,
    ⟨c33, hc33_pos, h33 (starTree k) hT hk_edges 0 hchar E E rfl hlo43⟩,
    ⟨c12, hc12_pos, h12 (starTree k) hT hk_edges 0 p E hlo54⟩⟩

/-- Horizontal-axis helper: over any field `F`, any isotropic line `ℓ` meets any finite subset
`E ⊆ {(x, 0) | x : F}` in at most one point. -/
private lemma card_filter_isotropicLine_xAxis_le_one {F : Type*} [Field F] [DecidableEq F]
    {E : Finset (F × F)} (hE : ∀ p ∈ E, p.2 = 0)
    {ℓ : AffineLine F} (hℓ : IsIsotropicLine ℓ) :
    (E.filter fun p ↦ ℓ.mem p).card ≤ 1 := by
  obtain ⟨m, b, rfl, hm⟩ := (isIsotropicLine_iff_nonVertical_slope ℓ).mp hℓ
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  refine Finset.card_le_one.mpr fun p hp q hq ↦ ?_
  obtain ⟨hpE, hpm⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqE, hqm⟩ := Finset.mem_filter.mp hq
  rw [AffineLine.mem_nonVertical, hE p hpE] at hpm
  rw [AffineLine.mem_nonVertical, hE q hqE] at hqm
  have hp1 : p.1 = -b / m := eq_div_of_mul_eq hm0 (by linear_combination -hpm)
  have hq1 : q.1 = -b / m := eq_div_of_mul_eq hm0 (by linear_combination -hqm)
  exact Prod.ext (hp1.trans hq1.symm) ((hE p hpE).trans (hE q hqE).symm)

/-- Joint non-vacuity witness over `ℝ` (characteristic 0, non-isotropic): for every `k ≥ 1`,
there exists `E ⊂ ℝ × ℝ` along the horizontal axis satisfying all hypotheses and conclusions of
`lemma_2_5_arbitrary_field`, `theorem_4_1_arbitrary_field`, and `theorem_1_3_pinned_trees_arbitrary`
on `starTree k`. -/
theorem nonvacuity_arbitrary_field_real {k : ℕ} (hk : 1 ≤ k) :
    ∃ E : Finset (ℝ × ℝ),
      (starTree k).IsTree ∧ (starTree k).edgeFinset.card = k ∧
        2 ^ (3 * k + 3) ≤ E.card ∧
        (ringChar ℝ ≠ 0 → (E.card : ℝ) ≤ (ringChar ℝ : ℝ) ^ (4 / 3 : ℝ)) ∧
        (∀ ℓ : AffineLine ℝ, IsIsotropicLine ℓ →
          ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ isotropicThreshold.{0} k E.card) ∧
        (∃ H' ⊆ E,
          (E.card : ℝ) ^ (2 / 3 : ℝ) / (8 * (murphyConst.{0} + 1)) ≤ (H'.card : ℝ) ∧
          ∀ x ∈ H', (E.card : ℝ) ^ (2 / 3 : ℝ) / (8 * (murphyConst.{0} + 1)) ≤
            ((pinnedNonzeroDistSet x E).card : ℝ)) ∧
        (∃ c > 0, ∃ H' ⊆ E,
          ((16 * murphyConst.{0}) ^ k)⁻¹ * (E.card : ℝ) ^ ((2 / 3 : ℝ) ^ k) ≤ (H'.card : ℝ) ∧
          ∀ x ∈ H', c * (E.card : ℝ) ^ ((2 * k : ℝ) / 3) ≤
            ((pinnedTreeEdgeLengthVectors (starTree k) 0 x E).card : ℝ)) ∧
        (∃ N₀ : ℕ, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ N₀ ≤ E.card ∧
          ∃ E' ⊆ E, c₁ * (E.card : ℝ) ^ ((2 / 3 : ℝ) ^ k) ≤ (E'.card : ℝ) ∧
            ∀ x ∈ E', c₂ * (E.card : ℝ) ^ ((2 * k : ℝ) / 3) ≤
              ((pinnedTreeEdgeLengthVectors (starTree k) 0 x E).card : ℝ)) := by
  obtain ⟨N₀, c₁, c₂, hc₁_pos, hc₂_pos, h13⟩ := theorem_1_3_pinned_trees_arbitrary.{0, 0} hk
  let n : ℕ := max N₀ (2 ^ (3 * k + 3))
  let E : Finset (ℝ × ℝ) := (Finset.range n).image fun i : ℕ ↦ ((i : ℝ), 0)
  have hinj : Function.Injective (fun i : ℕ ↦ ((i : ℝ), (0 : ℝ))) := fun i j h ↦
    Nat.cast_injective (Prod.mk.inj h).1
  have hE_card : E.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hcard : 2 ^ (3 * k + 3) ≤ E.card := hE_card ▸ le_max_right N₀ _
  have hN₀ : N₀ ≤ E.card := hE_card ▸ le_max_left N₀ _
  have hchar : ringChar ℝ ≠ 0 → (E.card : ℝ) ≤ (ringChar ℝ : ℝ) ^ (4 / 3 : ℝ) :=
    fun h ↦ absurd ringChar_real_eq_zero h
  have hiso0 : ∀ ℓ : AffineLine ℝ, IsIsotropicLine ℓ →
      ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ 0 := fun ℓ hℓ ↦
    absurd hℓ (not_isIsotropicLine_of_not_isSquare_neg_one not_isSquare_neg_one_real ℓ)
  have hiso : ∀ ℓ : AffineLine ℝ, IsIsotropicLine ℓ →
      ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ isotropicThreshold.{0} k E.card := fun ℓ hℓ ↦
    absurd hℓ (not_isIsotropicLine_of_not_isSquare_neg_one not_isSquare_neg_one_real ℓ)
  have h64 : 64 ≤ E.card := by
    have hpow : 64 ≤ 2 ^ (3 * k + 3) :=
      (show 64 = 2 ^ 6 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hpow.trans hcard
  have h0_lt : (0 : ℝ) < (E.card : ℝ) / 4 := by
    have : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast (by omega : 0 < E.card)
    positivity
  have hT := isTree_starTree k
  have hk_edges := card_edgeFinset_starTree k
  obtain ⟨c, hc_pos, h41⟩ := theorem_4_1_arbitrary_field.{0, 0} hk
  exact ⟨E, hT, hk_edges, hcard, hchar, hiso,
    lemma_2_5_arbitrary_field.{0} E E rfl (by omega) hchar h0_lt hiso0,
    ⟨c, hc_pos, h41 (starTree k) hT hk_edges 0 E E rfl hcard hchar hiso⟩,
    ⟨N₀, c₁, c₂, hc₁_pos, hc₂_pos, hN₀,
      h13 (starTree k) hT hk_edges 0 E hN₀ hchar hiso⟩⟩

/-- Joint non-vacuity witness over `ZMod p` (positive characteristic): for every `k ≥ 1`, there
exists a prime `p ≡ 3 mod 4` and `E = {(x, 0) | x : ZMod p}` with `2 ^ (3 * k + 3) ≤ E.card`,
`ringChar (ZMod p) ≠ 0`, and `E.card ≤ (ringChar (ZMod p)) ^ (4 / 3)` satisfying
`lemma_2_5_arbitrary_field`, `theorem_4_1_arbitrary_field`, and
`theorem_1_3_pinned_trees_arbitrary` on `starTree k`. -/
theorem nonvacuity_arbitrary_field_zmod {k : ℕ} (hk : 1 ≤ k) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      let E : Finset (ZMod p × ZMod p) := Finset.univ.image fun x : ZMod p ↦ (x, 0)
      (starTree k).IsTree ∧ (starTree k).edgeFinset.card = k ∧
        ringChar (ZMod p) ≠ 0 ∧
        2 ^ (3 * k + 3) ≤ E.card ∧
        (E.card : ℝ) ≤ (ringChar (ZMod p) : ℝ) ^ (4 / 3 : ℝ) ∧
        (∀ ℓ : AffineLine (ZMod p), IsIsotropicLine ℓ →
          ((E.filter fun q ↦ ℓ.mem q).card : ℝ) ≤ isotropicThreshold.{0} k E.card) ∧
        (∃ H' ⊆ E,
          (E.card : ℝ) ^ (2 / 3 : ℝ) / (8 * (murphyConst.{0} + 1)) ≤ (H'.card : ℝ) ∧
          ∀ x ∈ H', (E.card : ℝ) ^ (2 / 3 : ℝ) / (8 * (murphyConst.{0} + 1)) ≤
            ((pinnedNonzeroDistSet x E).card : ℝ)) ∧
        (∃ c > 0, ∃ H' ⊆ E,
          ((16 * murphyConst.{0}) ^ k)⁻¹ * (E.card : ℝ) ^ ((2 / 3 : ℝ) ^ k) ≤ (H'.card : ℝ) ∧
          ∀ x ∈ H', c * (E.card : ℝ) ^ ((2 * k : ℝ) / 3) ≤
            ((pinnedTreeEdgeLengthVectors (starTree k) 0 x E).card : ℝ)) ∧
        (∃ N₀ : ℕ, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ N₀ ≤ E.card ∧
          ∃ E' ⊆ E, c₁ * (E.card : ℝ) ^ ((2 / 3 : ℝ) ^ k) ≤ (E'.card : ℝ) ∧
            ∀ x ∈ E', c₂ * (E.card : ℝ) ^ ((2 * k : ℝ) / 3) ≤
              ((pinnedTreeEdgeLengthVectors (starTree k) 0 x E).card : ℝ)) := by
  obtain ⟨N₀, c₁, c₂, hc₁_pos, hc₂_pos, h13⟩ := theorem_1_3_pinned_trees_arbitrary.{0, 0} hk
  obtain ⟨p, hp_ge, hp_prime, hp4⟩ := exists_prime_gt_mod_four_eq_three (max N₀ (2 ^ (3 * k + 3)))
  have : Fact p.Prime := ⟨hp_prime⟩
  refine ⟨p, ⟨hp_prime⟩, ?_⟩
  intro E
  have hinj : Function.Injective (fun x : ZMod p ↦ (x, (0 : ZMod p))) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  have hE_card : E.card = p := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  have hchar_ne : ringChar (ZMod p) ≠ 0 := by
    rw [ZMod.ringChar_zmod_n]; exact hp_prime.ne_zero
  have hchar_le : (E.card : ℝ) ≤ (ringChar (ZMod p) : ℝ) ^ (4 / 3 : ℝ) := by
    rw [hE_card, ZMod.ringChar_zmod_n]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.pos
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : (1 : ℝ) ≤ 4 / 3)
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
    exact not_not.mpr hp4
  have hiso0 : ∀ ℓ : AffineLine (ZMod p), IsIsotropicLine ℓ →
      ((E.filter fun q ↦ ℓ.mem q).card : ℝ) ≤ 0 := fun ℓ hℓ ↦
    absurd hℓ (not_isIsotropicLine_of_not_isSquare_neg_one hns ℓ)
  have hiso : ∀ ℓ : AffineLine (ZMod p), IsIsotropicLine ℓ →
      ((E.filter fun q ↦ ℓ.mem q).card : ℝ) ≤ isotropicThreshold.{0} k E.card := fun ℓ hℓ ↦
    absurd hℓ (not_isIsotropicLine_of_not_isSquare_neg_one hns ℓ)
  have hcard : 2 ^ (3 * k + 3) ≤ E.card := hE_card.symm ▸ le_trans (le_max_right N₀ _) hp_ge
  have hN₀ : N₀ ≤ E.card := hE_card.symm ▸ le_trans (le_max_left N₀ _) hp_ge
  have h64 : 64 ≤ E.card := by
    have hpow : 64 ≤ 2 ^ (3 * k + 3) :=
      (show 64 = 2 ^ 6 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hpow.trans hcard
  have h0_lt : (0 : ℝ) < (E.card : ℝ) / 4 := by
    have : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast (by omega : 0 < E.card)
    positivity
  have hT := isTree_starTree k
  have hk_edges := card_edgeFinset_starTree k
  obtain ⟨c, hc_pos, h41⟩ := theorem_4_1_arbitrary_field.{0, 0} hk
  exact ⟨hT, hk_edges, hchar_ne, hcard, hchar_le, hiso,
    lemma_2_5_arbitrary_field.{0} E E rfl (by omega) (fun _ ↦ hchar_le) h0_lt hiso0,
    ⟨c, hc_pos, h41 (starTree k) hT hk_edges 0 E E rfl hcard (fun _ ↦ hchar_le) hiso⟩,
    ⟨N₀, c₁, c₂, hc₁_pos, hc₂_pos, hN₀,
      h13 (starTree k) hT hk_edges 0 E hN₀ (fun _ ↦ hchar_le) hiso⟩⟩

/-- Joint non-vacuity witness over `ℂ` (characteristic 0 with genuine isotropic lines
`y = ±i x + b`): for every `k ≥ 1`, there exists `E ⊂ ℂ × ℂ` along the real horizontal axis
such that isotropic lines exist in `ℂ^2`, `1 ≤ isotropicThreshold.{0} k E.card`, every isotropic
line meets `E` in at most `1` point, and `lemma_2_5_arbitrary_field`,
`theorem_4_1_arbitrary_field`, and `theorem_1_3_pinned_trees_arbitrary` all hold on
`starTree k`. -/
theorem nonvacuity_arbitrary_field_complex {k : ℕ} (hk : 1 ≤ k) :
    ∃ E : Finset (ℂ × ℂ),
      (starTree k).IsTree ∧ (starTree k).edgeFinset.card = k ∧
        (∃ ℓ : AffineLine ℂ, IsIsotropicLine ℓ) ∧
        2 ^ (3 * k + 3) ≤ E.card ∧
        (ringChar ℂ ≠ 0 → (E.card : ℝ) ≤ (ringChar ℂ : ℝ) ^ (4 / 3 : ℝ)) ∧
        1 ≤ isotropicThreshold.{0} k E.card ∧
        (∀ ℓ : AffineLine ℂ, IsIsotropicLine ℓ →
          ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ isotropicThreshold.{0} k E.card) ∧
        (∃ H' ⊆ E,
          (E.card : ℝ) ^ (2 / 3 : ℝ) / (8 * (murphyConst.{0} + 1)) ≤ (H'.card : ℝ) ∧
          ∀ x ∈ H', (E.card : ℝ) ^ (2 / 3 : ℝ) / (8 * (murphyConst.{0} + 1)) ≤
            ((pinnedNonzeroDistSet x E).card : ℝ)) ∧
        (∃ c > 0, ∃ H' ⊆ E,
          ((16 * murphyConst.{0}) ^ k)⁻¹ * (E.card : ℝ) ^ ((2 / 3 : ℝ) ^ k) ≤ (H'.card : ℝ) ∧
          ∀ x ∈ H', c * (E.card : ℝ) ^ ((2 * k : ℝ) / 3) ≤
            ((pinnedTreeEdgeLengthVectors (starTree k) 0 x E).card : ℝ)) ∧
        (∃ N₀ : ℕ, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ N₀ ≤ E.card ∧
          ∃ E' ⊆ E, c₁ * (E.card : ℝ) ^ ((2 / 3 : ℝ) ^ k) ≤ (E'.card : ℝ) ∧
            ∀ x ∈ E', c₂ * (E.card : ℝ) ^ ((2 * k : ℝ) / 3) ≤
              ((pinnedTreeEdgeLengthVectors (starTree k) 0 x E).card : ℝ)) := by
  obtain ⟨N₀, c₁, c₂, hc₁_pos, hc₂_pos, h13⟩ := theorem_1_3_pinned_trees_arbitrary.{0, 0} hk
  let C : ℝ := 4 * (16 * murphyConst.{0}) ^ (k - 1)
  let m : ℕ := ⌈C ^ ((3 / 2 : ℝ) ^ (k - 1))⌉₊ + max N₀ (2 ^ (3 * k))
  let n : ℕ := 8 * m
  let E : Finset (ℂ × ℂ) := (Finset.range n).image fun i : ℕ ↦ ((i : ℂ), 0)
  have hinj : Function.Injective (fun i : ℕ ↦ ((i : ℂ), (0 : ℂ))) := fun i j h ↦
    Nat.cast_injective (Prod.mk.inj h).1
  have hE_card : E.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hcard : 2 ^ (3 * k + 3) ≤ E.card := by
    rw [hE_card]
    have hm_ge : 2 ^ (3 * k) ≤ m := le_trans (le_max_right N₀ _) (Nat.le_add_left _ _)
    calc 2 ^ (3 * k + 3) = 2 ^ (3 * k) * 8 := by rw [pow_add]; norm_num
      _ = 8 * 2 ^ (3 * k) := by rw [mul_comm]
      _ ≤ 8 * m := Nat.mul_le_mul_left 8 hm_ge
  have hN₀ : N₀ ≤ E.card := by
    rw [hE_card]
    have hm_ge : N₀ ≤ m := le_trans (le_max_left N₀ _) (Nat.le_add_left _ _)
    have h1m : m ≤ 8 * m := by omega
    exact hm_ge.trans h1m
  have hK4 : 4 ≤ murphyConst.{0} := four_le_murphyConst.{0}
  have hC_pos : 0 < C := by
    dsimp only [C]
    exact mul_pos (by norm_num) (pow_pos (by linarith) _)
  have hC_le_rpow : C ≤ (m : ℝ) ^ ((2 / 3 : ℝ) ^ (k - 1)) := by
    have hm_ge_ceil : C ^ ((3 / 2 : ℝ) ^ (k - 1)) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ (max N₀ (2 ^ (3 * k))))
    have hexp_nonneg : 0 ≤ (2 / 3 : ℝ) ^ (k - 1) := pow_nonneg (by norm_num) _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hC_pos.le _) hm_ge_ceil hexp_nonneg
    have hcancel : (C ^ ((3 / 2 : ℝ) ^ (k - 1))) ^ ((2 / 3 : ℝ) ^ (k - 1)) = C := by
      rw [← Real.rpow_mul hC_pos.le, ← mul_pow]
      norm_num
    exact hcancel ▸ hpow
  have hthresh : 1 ≤ isotropicThreshold.{0} k E.card := by
    rw [isotropicThreshold_def, hE_card]
    have hdiv8 : (n / 8 : ℕ) = m := Nat.mul_div_right m (by norm_num)
    rw [hdiv8]
    have hden_pos : 0 < (16 * murphyConst.{0}) ^ (k - 1) := pow_pos (by linarith) _
    have hmul := mul_le_mul_of_nonneg_left hC_le_rpow
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (inv_nonneg.mpr hden_pos.le))
    have hleft : (1 / 4 : ℝ) * ((16 * murphyConst.{0}) ^ (k - 1))⁻¹ * C = 1 := by
      dsimp only [C]
      field_simp [hden_pos.ne']
    linarith
  have hE_axis : ∀ p ∈ E, p.2 = (0 : ℂ) := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    rfl
  have hiso_one : ∀ ℓ : AffineLine ℂ, IsIsotropicLine ℓ →
      ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ 1 := fun ℓ hℓ ↦ by
    exact_mod_cast card_filter_isotropicLine_xAxis_le_one hE_axis hℓ
  have hiso : ∀ ℓ : AffineLine ℂ, IsIsotropicLine ℓ →
      ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ isotropicThreshold.{0} k E.card :=
    fun ℓ hℓ ↦ (hiso_one ℓ hℓ).trans hthresh
  have hex_iso : ∃ ℓ : AffineLine ℂ, IsIsotropicLine ℓ := by
    refine ⟨.nonVertical Complex.I 0, ?_⟩
    rw [isIsotropicLine_iff_nonVertical_slope]
    exact ⟨Complex.I, 0, rfl, by simp [Complex.I_sq]⟩
  have hchar : ringChar ℂ ≠ 0 → (E.card : ℝ) ≤ (ringChar ℂ : ℝ) ^ (4 / 3 : ℝ) :=
    fun h ↦ absurd ringChar_complex_eq_zero h
  have hn_ge_64 : 64 ≤ E.card := by
    have h64 : 64 ≤ 2 ^ (3 * k + 3) :=
      (show 64 = 2 ^ 6 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    exact h64.trans hcard
  have hM_lt : (1 : ℝ) < (E.card : ℝ) / 4 := by
    have : (64 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hn_ge_64
    linarith
  have hT := isTree_starTree k
  have hk_edges := card_edgeFinset_starTree k
  obtain ⟨c, hc_pos, h41⟩ := theorem_4_1_arbitrary_field.{0, 0} hk
  exact ⟨E, hT, hk_edges, hex_iso, hcard, hchar, hthresh, hiso,
    lemma_2_5_arbitrary_field.{0} E E rfl (by omega) hchar hM_lt hiso_one,
    ⟨c, hc_pos, h41 (starTree k) hT hk_edges 0 E E rfl hcard hchar hiso⟩,
    ⟨N₀, c₁, c₂, hc₁_pos, hc₂_pos, hN₀,
      h13 (starTree k) hT hk_edges 0 E hN₀ hchar hiso⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2203_10423

end
