module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Domokos, Botond Miklósi, "Symmetric
   polynomials over finite fields", arXiv:2211.08124, https://arxiv.org/abs/2211.08124v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08124.Defs
public import Papers.arxiv_2211_08124.SeparatingEsymm
public import PaperLib.RingTheory.Invariant.MultisymmetricSeparation
public import PaperLib.RingTheory.Invariant.SeparatingSet

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# Multisymmetric Separating Sets over Finite Fields

This module formalizes Section 5 (`sec:multisymmetric`) of Domokos and Miklósi,
*Symmetric polynomials over finite fields* (`arXiv:2211.08124v1`), together with the verified
cardinality discrepancy theorems for Proposition `prop:DKW` highlighted by Example `example:26`.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `prop_DKW`: Draisma–Kemper–Wehlau cheap polarizations `cheapPolarizedEsymm` form a
  multisymmetric separating set over any field `F`.
* `prop_amitsur`: Amitsur–Domokos monomial-elementary symmetric polynomials `esymmMonomial`
  with `Finset.univ.gcd α = 1` and `k * ∑ j, α j ≤ n` form a multisymmetric separating set.
* `multisymmetricSepSet`, `multisymmetricSepSet_def`, `mem_multisymmetricSepSet_iff`,
  `thm_multisymmetric`: finite-field separating set of `esymmMonomial (Fin n) m F (j * p ^ k) α`
  over a finite field `F` of cardinality `q = p ^ (e + 1)`.
* `example_26_part1`, `example_26_part2`: exact cardinalities of `multisymmetricSepSet`, the
  Amitsur separating set, `S_n`-orbit spaces, and Kemper–Lopatin–Reimers minimal separating
  sets over `ZMod 3` for `(n, m) = (26, 2)` and `(8, 2)`.
* `dkw_index_ncard`, `dkw_set_ncard_two`, `dkw_strict_lt_of_three_le`,
  `dkw_counterexample_eight`, `dkw_counterexample_twentySix`: exact index vs. distinct-element
  cardinalities for `prop_DKW` at `m = 2`, establishing `45 < 72` at `n = 8`, `378 < 702` at
  `n = 26`, and strict inequality for all `n ≥ 3`.

## Source correspondence

* `main.tex` (`arXiv:2211.08124v1`), Section 5:
  * `\label{prop:DKW}`: `prop_DKW`.
  * `\label{prop:amitsur}`: `prop_amitsur`.
  * `\label{thm:multisymmetric}`: `multisymmetricSepSet`, `thm_multisymmetric`.
  * `\label{example:26}`: `example_26_part1`, `example_26_part2`.
  * Verified `prop:DKW` cardinality discrepancy: `dkw_index_ncard`, `dkw_set_ncard_two`,
    `dkw_strict_lt_of_three_le`, `dkw_counterexample_eight`, `dkw_counterexample_twentySix`.

## Formalization Notes

* In `main.tex` (`arXiv:2211.08124v1`), Example `example:26` states that the separating set of
  Proposition `prop:DKW` has `n * (n * (m - 1) + 1)` elements (`702` for `n = 26, m = 2`; `72`
  for `n = 8, m = 2`). For `m = 2`, the index set `(Set.Icc 1 n) ×ˢ (Set.Icc 0 n)` indeed has
  cardinality `n * (n + 1)`, while distinct values of `cheapPolarizedEsymm (Fin n) 2 F k d`
  yield `if n ≤ 1 then 2 * n else 1 + n * (n + 3) / 2` elements (`45` for `n = 8`, `378` for
  `n = 26`, and strictly fewer than `n * (n + 1)` for all `n ≥ 3`), because `k < d` collapses
  to `0`.
-/

public section

namespace Papers.arxiv_2211_08124

section MultisymmetricTheorems

/-- **Proposition (`prop:DKW`)**: over any field `F`, the Draisma–Kemper–Wehlau cheap
polarizations `MvPolynomial.cheapPolarizedEsymm (Fin n) m F k d` with `k ∈ Set.Icc 1 n` and
`d ∈ Set.Icc 0 ((m - 1) * n)` form a multisymmetric separating set. -/
theorem prop_DKW (F : Type*) [Field F] (n m : ℕ) :
    MvPolynomial.IsMultisymmSeparating (Fin n) (Fin m) F
      {MvPolynomial.cheapPolarizedEsymm (Fin n) m F k d |
        (k ∈ Set.Icc 1 n) (d ∈ Set.Icc 0 ((m - 1) * n))} := by
  simpa using MvPolynomial.isMultisymmSeparating_cheapPolarizedEsymm (Fin n) m F

/-- **Proposition (`prop:amitsur`)**: over any field `F`, the monomial-elementary symmetric
polynomials `MvPolynomial.esymmMonomial (Fin n) m F k α` with `1 ≤ k`, `Finset.univ.gcd α = 1`,
and `k * (∑ j : Fin m, α j) ≤ n` form a multisymmetric separating set. -/
theorem prop_amitsur (F : Type*) [Field F] (n m : ℕ) :
    MvPolynomial.IsMultisymmSeparating (Fin n) (Fin m) F
      {MvPolynomial.esymmMonomial (Fin n) m F k α |
        (k : ℕ) (α : Fin m → ℕ) (_ : 1 ≤ k) (_ : Finset.univ.gcd α = 1)
          (_ : k * (∑ j : Fin m, α j) ≤ n)} := by
  simpa using MvPolynomial.isMultisymmSeparating_esymmMonomial (Fin n) m F

/-- The multisymmetric separating set over a finite field `F` from Theorem `thm:multisymmetric`,
consisting of `MvPolynomial.esymmMonomial (Fin n) m F (j * cardPrime F ^ k) α` for
`1 ≤ j ≤ Nat.card F - 1`, coprime `α : Fin m → ℕ` with `∑ r, α r ≤ n` and
`∀ r, α r ≤ Nat.card F - 1`, and `0 ≤ k ≤ Nat.log (cardPrime F) (n / ∑ r, α r)`. -/
noncomputable def multisymmetricSepSet (F : Type*) [Field F] (n m : ℕ) :
    Set (MvPolynomial (Fin n × Fin m) F) :=
  {MvPolynomial.esymmMonomial (Fin n) m F (j * cardPrime F ^ k) α |
    (j ∈ Set.Icc 1 (Nat.card F - 1)) (α : Fin m → ℕ)
    (_ : ∑ r : Fin m, α r ≤ n) (_ : Finset.univ.gcd α = 1)
    (_ : ∀ r : Fin m, α r ≤ Nat.card F - 1)
    (k ∈ Set.Icc 0 (Nat.log (cardPrime F) (n / ∑ r : Fin m, α r)))}

/-- Definitional unfolding of `multisymmetricSepSet`. -/
theorem multisymmetricSepSet_def (F : Type*) [Field F] (n m : ℕ) :
    multisymmetricSepSet F n m =
      {MvPolynomial.esymmMonomial (Fin n) m F (j * cardPrime F ^ k) α |
        (j ∈ Set.Icc 1 (Nat.card F - 1)) (α : Fin m → ℕ)
        (_ : ∑ r : Fin m, α r ≤ n) (_ : Finset.univ.gcd α = 1)
        (_ : ∀ r : Fin m, α r ≤ Nat.card F - 1)
        (k ∈ Set.Icc 0 (Nat.log (cardPrime F) (n / ∑ r : Fin m, α r)))} := by rfl

/-- Membership characterization of `multisymmetricSepSet`. -/
@[simp]
theorem mem_multisymmetricSepSet_iff {F : Type*} [Field F] {n m : ℕ}
    {f : MvPolynomial (Fin n × Fin m) F} :
    f ∈ multisymmetricSepSet F n m ↔
      ∃ j, 1 ≤ j ∧ j ≤ Nat.card F - 1 ∧ ∃ α : Fin m → ℕ,
        ∑ r : Fin m, α r ≤ n ∧ Finset.univ.gcd α = 1 ∧
        (∀ r : Fin m, α r ≤ Nat.card F - 1) ∧
        ∃ k, k ≤ Nat.log (cardPrime F) (n / ∑ r : Fin m, α r) ∧
          MvPolynomial.esymmMonomial (Fin n) m F (j * cardPrime F ^ k) α = f := by
  simp only [multisymmetricSepSet_def, Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and,
    exists_prop, and_assoc]

private lemma pow_reduce_natCard (F : Type*) [Field F] [Finite F] (x : F) (a : ℕ) :
    x ^ (if a = 0 then 0 else 1 + (a - 1) % (Nat.card F - 1)) = x ^ a := by
  let _ := Fintype.ofFinite F
  split_ifs with ha0
  · simp [ha0]
  · by_cases hx0 : x = 0
    · subst hx0; rw [zero_pow (by omega), zero_pow ha0]
    · have hq : 1 < Nat.card F := one_lt_natCard F
      have hxpow : x ^ (Nat.card F - 1) = 1 := by
        rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one x hx0
      have hdiv := Nat.div_add_mod (a - 1) (Nat.card F - 1)
      have ha_eq : a = (1 + (a - 1) % (Nat.card F - 1)) +
          (Nat.card F - 1) * ((a - 1) / (Nat.card F - 1)) := by omega
      conv_rhs => rw [ha_eq, pow_add, pow_mul, hxpow, one_pow, mul_one]

private lemma sum_pos_of_gcd_eq_one {m : ℕ} {α : Fin m → ℕ}
    (hgcd : Finset.univ.gcd α = 1) : 1 ≤ ∑ r : Fin m, α r := by
  by_contra h0
  have hsum0 : ∑ r : Fin m, α r = 0 := by omega
  have hall : ∀ r ∈ (Finset.univ : Finset (Fin m)), α r = 0 := Finset.sum_eq_zero_iff.mp hsum0
  exact absurd (Finset.gcd_eq_zero_iff.mpr hall) (by omega)

/-- **Theorem (`thm:multisymmetric`)**: over any finite field `F`, `multisymmetricSepSet F n m`
is a multisymmetric separating set in `F[x_i^{(j)}]^{S_n}`. -/
theorem thm_multisymmetric (F : Type*) [Field F] [Finite F] (n m : ℕ) :
    MvPolynomial.IsMultisymmSeparating (Fin n) (Fin m) F (multisymmetricSepSet F n m) := by
  refine MvPolynomial.isMultisymmSeparating_iff.mpr ⟨?_, fun v w heq ↦ ?_⟩
  · rintro f hf
    obtain ⟨j, _, _, α, _, _, _, k, _, rfl⟩ := mem_multisymmetricSepSet_iff.mp hf
    exact MvPolynomial.isMultisymmetric_esymmMonomial (Fin n) m F (j * cardPrime F ^ k) α
  · refine (MvPolynomial.isMultisymmSeparating_iff.mp (prop_amitsur F n m)).2 v w ?_
    rintro _ ⟨k, α, hk, hgcd, hle, rfl⟩
    have hmain : ∀ S t : ℕ, ∀ β : Fin m → ℕ, S = ∑ r : Fin m, β r → 1 ≤ t → 1 ≤ S →
        t * S ≤ n →
        MvPolynomial.aeval v (MvPolynomial.esymmMonomial (Fin n) m F t β) =
          MvPolynomial.aeval w (MvPolynomial.esymmMonomial (Fin n) m F t β) := by
      intro S
      induction S using Nat.strong_induction_on with
      | ind S ih =>
        intro t β hS ht hS1 hle_n
        by_cases hred : ∃ r : Fin m, Nat.card F ≤ β r
        · obtain ⟨r₀, hr₀⟩ := hred
          let γ : Fin m → ℕ := fun r ↦ if β r = 0 then 0 else 1 + (β r - 1) % (Nat.card F - 1)
          have hq : 1 < Nat.card F := one_lt_natCard F
          have hγ_le : ∀ r : Fin m, γ r ≤ β r := fun r ↦ by
            dsimp only [γ]; split_ifs; · omega
            have := Nat.mod_le (β r - 1) (Nat.card F - 1); omega
          have hγ_lt0 : γ r₀ < β r₀ := by
            dsimp only [γ]; split_ifs; · omega
            have := Nat.mod_lt (β r₀ - 1) (by omega : 0 < Nat.card F - 1); omega
          have hsum_lt : ∑ r : Fin m, γ r < S :=
            hS ▸ Finset.sum_lt_sum (fun r _ ↦ hγ_le r) ⟨r₀, Finset.mem_univ r₀, hγ_lt0⟩
          have hγ0 : 1 ≤ γ r₀ := by dsimp only [γ]; split_ifs <;> omega
          have hsum_pos : 1 ≤ ∑ r : Fin m, γ r :=
            hγ0.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r₀))
          have hle' : t * ∑ r : Fin m, γ r ≤ n :=
            (Nat.mul_le_mul_left t hsum_lt.le).trans hle_n
          have heq_u : ∀ u : Fin n × Fin m → F,
              MvPolynomial.aeval u (MvPolynomial.esymmMonomial (Fin n) m F t β) =
                MvPolynomial.aeval u (MvPolynomial.esymmMonomial (Fin n) m F t γ) := fun u ↦ by
            rw [MvPolynomial.aeval_esymmMonomial, MvPolynomial.aeval_esymmMonomial]
            exact congrArg (fun f : Fin n → F ↦ (Finset.univ.val.map f).esymm t) <| funext fun i ↦
              Finset.prod_congr rfl fun r _ ↦ (pow_reduce_natCard F (u (i, r)) (β r)).symm
          rw [heq_u v, heq_u w]
          exact ih (∑ r : Fin m, γ r) hsum_lt t γ rfl ht hsum_pos hle'
        · push Not at hred
          have hbd : ∀ r : Fin m, β r ≤ Nat.card F - 1 := fun r ↦ Nat.le_pred_of_lt (hred r)
          by_cases hgcd_one : Finset.univ.gcd β = 1
          · let O : OrbitWeight F n := orbitWeightOfVec fun i ↦ ∏ r : Fin m, v (i, r) ^ β r
            let P : OrbitWeight F n := orbitWeightOfVec fun i ↦ ∏ r : Fin m, w (i, r) ^ β r
            have hlog_le :
                Nat.log (cardPrime F) t ≤ Nat.log (cardPrime F) (n / ∑ r : Fin m, β r) :=
              Nat.log_mono_right
                ((Nat.le_div_iff_mul_le (by omega : 0 < ∑ r : Fin m, β r)).mpr
                  (by rw [← hS]; exact hle_n))
            have hagree : ∀ j ∈ Set.Icc 1 (Nat.card F - 1),
                ∀ k' ∈ Set.Icc 0 (Nat.log (cardPrime F) t),
                  orbitEsymm O (j * cardPrime F ^ k') = orbitEsymm P (j * cardPrime F ^ k') := by
              intro j hj k' hk'
              have hmem : MvPolynomial.esymmMonomial (Fin n) m F (j * cardPrime F ^ k') β ∈
                  multisymmetricSepSet F n m := mem_multisymmetricSepSet_iff.mpr
                ⟨j, hj.1, hj.2, β, hS ▸ (Nat.le_mul_of_pos_left S ht).trans hle_n,
                  hgcd_one, hbd, k', hk'.2.trans hlog_le, rfl⟩
              simpa only [O, P, orbitEsymm_orbitWeightOfVec, MvPolynomial.aeval_esymmMonomial,
                MvPolynomial.aeval_esymm_eq_multiset_esymm] using heq _ hmem
            simpa only [O, P, orbitEsymm_orbitWeightOfVec, MvPolynomial.aeval_esymmMonomial,
              MvPolynomial.aeval_esymm_eq_multiset_esymm] using
              (cor_s_t O P t hagree).2
          · let d : ℕ := Finset.univ.gcd β
            have hd0 : d ≠ 0 := fun hd ↦ by
              have h0 : ∑ r : Fin m, β r = 0 := Finset.sum_eq_zero fun r _ ↦ by
                have hdvd : d ∣ β r := Finset.gcd_dvd (Finset.mem_univ r)
                rw [hd, zero_dvd_iff] at hdvd; exact hdvd
              omega
            have hd1 : 1 < d := by omega
            let γ : Fin m → ℕ := fun r ↦ β r / d
            have hβ_eq : β = fun r ↦ d * γ r := funext fun r ↦
              (Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ r))).symm
            have hsum_eq : ∑ r : Fin m, β r = d * ∑ r : Fin m, γ r := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun r _ ↦ congrFun hβ_eq r
            have hsum_pos : 1 ≤ ∑ r : Fin m, γ r := by
              by_contra hnot; have h0 : ∑ r : Fin m, γ r = 0 := by omega
              rw [h0, mul_zero] at hsum_eq; omega
            have hsum_lt : ∑ r : Fin m, γ r < S :=
              hS ▸ hsum_eq ▸ lt_mul_of_one_lt_left hsum_pos hd1
            have hsub : Algebra.adjoin F
                {MvPolynomial.esymmMonomial (Fin n) m F u γ | u ∈ Set.Icc 1 (t * d)} ≤
                AlgHom.equalizer (MvPolynomial.aeval v : MvPolynomial (Fin n × Fin m) F →ₐ[F] F)
                  (MvPolynomial.aeval w) := by
              refine Algebra.adjoin_le ?_
              rintro _ ⟨u, hu, rfl⟩
              have hule : u * ∑ r : Fin m, γ r ≤ n := (Nat.mul_le_mul_right _ hu.2).trans
                (by rw [mul_assoc, ← hsum_eq, ← hS]; exact hle_n)
              exact ih (∑ r : Fin m, γ r) hsum_lt u γ rfl hu.1 hsum_pos hule
            rw [hβ_eq]
            exact hsub (MvPolynomial.esymmMonomial_smul_mem_adjoin (Fin n) m F t d γ)
    exact hmain (∑ r : Fin m, α r) k α rfl hk (sum_pos_of_gcd_eq_one hgcd) hle

end MultisymmetricTheorems

section MonomialInjectivity

private noncomputable def evalMonomialTest (F : Type*) [CommSemiring F] (n m k : ℕ) :
    Fin n × Fin m → MvPolynomial (Fin m) F :=
  fun p ↦ if (p.1 : ℕ) < k then MvPolynomial.X p.2 else 0

private lemma prod_X_pow_eq_monomial {m : ℕ} {F : Type*} [CommSemiring F] (β : Fin m → ℕ) :
    (∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ β j) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) 1 := by
  classical
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod]
  refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  rw [show β j = 0 by simpa [Finsupp.mem_support_iff] using hj, pow_zero]

private lemma prod_evalMonomialTest_eq {n m k : ℕ} {F : Type*} [CommSemiring F]
    {α : Fin m → ℕ} (hα : α ≠ 0) (i : Fin n) :
    (∏ j : Fin m, evalMonomialTest F n m k (i, j) ^ α j) =
      if (i : ℕ) < k then
        ∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ α j
      else 0 := by
  dsimp only [evalMonomialTest]
  split_ifs with hik
  · rfl
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (zero_pow hj₀)

private lemma card_filter_lt_fin {n k : ℕ} (hk : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ (i : ℕ) < k)).card = k := by
  let s₀ := (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ (i : ℕ) < k)
  let e : Fin k ≃ s₀ :=
    { toFun := fun i ↦ ⟨Fin.castLE hk i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
      invFun := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simpa using (Fintype.card_congr e).symm

private lemma prod_evalMonomialTest_eq_zero_of_not_subset {n m k : ℕ} {F : Type*}
    [CommSemiring F] {α : Fin m → ℕ} (hα : α ≠ 0) {s : Finset (Fin n)}
    (hnot : ¬ s ⊆ (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ (i : ℕ) < k)) :
    (∏ i ∈ s, ∏ j : Fin m, evalMonomialTest F n m k (i, j) ^ α j) = 0 := by
  obtain ⟨i, his, hi0⟩ := Finset.not_subset.mp hnot
  have hik : ¬ (i : ℕ) < k := fun hik ↦ hi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩)
  exact Finset.prod_eq_zero his
    (by rw [prod_evalMonomialTest_eq hα i, ite_eq_right_iff]; exact fun h ↦ absurd h hik)

private lemma aeval_evalMonomialTest_esymmMonomial_of_lt {n m k k' : ℕ} {F : Type*}
    [CommSemiring F] {α : Fin m → ℕ} (hkn : k ≤ n) (hα : α ≠ 0) (hlt : k < k') :
    MvPolynomial.aeval (evalMonomialTest F n m k)
        (MvPolynomial.esymmMonomial (Fin n) m F k' α) = 0 := by
  classical
  let s₀ := (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ (i : ℕ) < k)
  rw [MvPolynomial.aeval_esymmMonomial, Finset.esymm_map_val]
  refine Finset.sum_eq_zero fun s hs ↦
    prod_evalMonomialTest_eq_zero_of_not_subset hα fun hsub ↦ ?_
  have hle : s.card ≤ s₀.card := Finset.card_le_card hsub
  rw [(Finset.mem_powersetCard.mp hs).2, card_filter_lt_fin hkn] at hle
  omega

private lemma aeval_evalMonomialTest_esymmMonomial_self {n m k : ℕ} {F : Type*}
    [CommSemiring F] {α : Fin m → ℕ} (hkn : k ≤ n) (hα : α ≠ 0) :
    MvPolynomial.aeval (evalMonomialTest F n m k)
        (MvPolynomial.esymmMonomial (Fin n) m F k α) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun j ↦ k * α j)) 1 := by
  classical
  let s₀ := (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ (i : ℕ) < k)
  have hs₀_card : s₀.card = k := card_filter_lt_fin hkn
  rw [MvPolynomial.aeval_esymmMonomial, Finset.esymm_map_val, Finset.sum_eq_single s₀]
  · have hterm : ∀ i ∈ s₀, (∏ j : Fin m, evalMonomialTest F n m k (i, j) ^ α j) =
        ∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ α j := fun i hi ↦ by
      rw [prod_evalMonomialTest_eq hα i, ite_eq_left_iff]
      exact fun h ↦ absurd (Finset.mem_filter.mp hi).2 h
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, hs₀_card, ← Finset.prod_pow]
    have hpow : (∏ j : Fin m, ((MvPolynomial.X j : MvPolynomial (Fin m) F) ^ α j) ^ k) =
        ∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ (k * α j) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
    rw [hpow, prod_X_pow_eq_monomial]
  · intro s hs hne
    exact prod_evalMonomialTest_eq_zero_of_not_subset hα fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub
        (by rw [(Finset.mem_powersetCard.mp hs).2, hs₀_card]))
  · exact fun hnot ↦ absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs₀_card⟩) hnot

private lemma esymmMonomial_inj_aux {n m : ℕ} {F : Type*} [CommSemiring F] [Nontrivial F]
    {k₁ k₂ : ℕ} {α₁ α₂ : Fin m → ℕ} (hk₁ : 1 ≤ k₁) (hk₁n : k₁ ≤ n) (hα₁ : α₁ ≠ 0)
    (hk₂n : k₂ ≤ n) (hα₂ : α₂ ≠ 0)
    (heq : MvPolynomial.esymmMonomial (Fin n) m F k₁ α₁ =
      MvPolynomial.esymmMonomial (Fin n) m F k₂ α₂) :
    k₁ = k₂ ∧ α₁ = α₂ := by
  have hnot_lt : ∀ (a b : ℕ) (β₁ β₂ : Fin m → ℕ), a ≤ n → β₁ ≠ 0 → β₂ ≠ 0 → a < b →
      MvPolynomial.esymmMonomial (Fin n) m F a β₁ =
        MvPolynomial.esymmMonomial (Fin n) m F b β₂ → False :=
    fun a b β₁ β₂ ha hβ₁ hβ₂ hlt h ↦ by
      have h1 := congrArg (MvPolynomial.aeval (evalMonomialTest F n m a)) h
      rw [aeval_evalMonomialTest_esymmMonomial_self ha hβ₁,
        aeval_evalMonomialTest_esymmMonomial_of_lt ha hβ₂ hlt] at h1
      have h0 := congrArg (fun p : MvPolynomial (Fin m) F ↦
        p.coeff (Finsupp.equivFunOnFinite.symm (fun j ↦ a * β₁ j))) h1
      simp only [MvPolynomial.coeff_monomial, ite_true] at h0
      simp at h0
  have hk_eq : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd heq (hnot_lt k₁ k₂ α₁ α₂ hk₁n hα₁ hα₂ hlt)
    · rfl
    · exact absurd heq.symm (hnot_lt k₂ k₁ α₂ α₁ hk₂n hα₂ hα₁ hgt)
  subst hk_eq
  refine ⟨rfl, ?_⟩
  have h1 := congrArg (MvPolynomial.aeval (evalMonomialTest F n m k₁)) heq
  rw [aeval_evalMonomialTest_esymmMonomial_self hk₁n hα₁,
    aeval_evalMonomialTest_esymmMonomial_self hk₁n hα₂] at h1
  have hmon := (MvPolynomial.monomial_left_inj (one_ne_zero : (1 : F) ≠ 0)).mp h1
  ext j
  exact mul_left_cancel₀ (by omega) (congrFun (Finsupp.equivFunOnFinite.symm.injective hmon) j)

private lemma mul_three_pow_inj {j₁ k₁ j₂ k₂ : ℕ}
    (hj₁ : 1 ≤ j₁ ∧ j₁ ≤ 2) (hj₂ : 1 ≤ j₂ ∧ j₂ ≤ 2)
    (heq : j₁ * 3 ^ k₁ = j₂ * 3 ^ k₂) : j₁ = j₂ ∧ k₁ = k₂ := by
  have hnot_lt : ∀ (a b c d : ℕ), 1 ≤ a → a ≤ 2 → b < d → a * 3 ^ b = c * 3 ^ d → False :=
    fun a b c d ha0 ha2 hlt h ↦ by
      have hdvd : 3 ^ (b + 1) ∣ a * 3 ^ b :=
        h ▸ dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 hlt) c
      rw [pow_succ'] at hdvd
      have h3dvd : 3 ∣ a := (Nat.mul_dvd_mul_iff_right (pow_pos (by decide : 0 < 3) b)).mp hdvd
      omega
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd heq (hnot_lt j₁ k₁ j₂ k₂ hj₁.1 hj₁.2 hlt)
    · rfl
    · exact absurd heq.symm (hnot_lt j₂ k₂ j₁ k₁ hj₂.1 hj₂.2 hgt)
  subst hk
  exact ⟨mul_right_cancel₀ (pow_ne_zero k₁ (by decide : 3 ≠ 0)) heq, rfl⟩

end MonomialInjectivity

section Example26

private lemma gcd_univ_fin_two (α : Fin 2 → ℕ) :
    Finset.univ.gcd α = Nat.gcd (α 0) (α 1) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.gcd_insert, Finset.gcd_singleton]; simp; rfl

private lemma fin_two_vec_ne_zero {a b : ℕ} (hgcd : Nat.gcd a b = 1) :
    (![a, b] : Fin 2 → ℕ) ≠ 0 := fun h0 ↦ by
  have ha0 : a = 0 := by simpa using congrFun h0 0
  have hb0 : b = 0 := by simpa using congrFun h0 1
  simp [ha0, hb0] at hgcd

private def sepIdxTwo (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 2) ×ˢ (Finset.Icc 0 2) ×ˢ (Finset.Icc 0 2) ×ˢ
      (Finset.Icc 0 (Nat.log 3 n))).filter
    fun x ↦ x.2.1 + x.2.2.1 ≤ n ∧ Nat.gcd x.2.1 x.2.2.1 = 1 ∧
      x.2.2.2 ≤ Nat.log 3 (n / (x.2.1 + x.2.2.1))

private lemma cardPrime_zmod_three : cardPrime (ZMod 3) = 3 := by
  rw [cardPrime_def, ZMod.ringChar_zmod_n]

private lemma natCard_zmod_three : Nat.card (ZMod 3) = 3 := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

private lemma multisymmetricSepSet_zmod_three_two_eq (n : ℕ) :
    multisymmetricSepSet (ZMod 3) n 2 =
      (fun x : ℕ × ℕ × ℕ × ℕ ↦
        MvPolynomial.esymmMonomial (Fin n) 2 (ZMod 3) (x.1 * 3 ^ x.2.2.2) ![x.2.1, x.2.2.1]) ''
          (sepIdxTwo n : Set (ℕ × ℕ × ℕ × ℕ)) := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  ext f
  simp only [mem_multisymmetricSepSet_iff, cardPrime_zmod_three, natCard_zmod_three,
    Set.mem_image, Finset.mem_coe, sepIdxTwo, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Prod.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj1, hj2, α, hsum, hgcd, hbd, k, hk, rfl⟩
    have hsum2 : α 0 + α 1 ≤ n := by simpa [Fin.sum_univ_two] using hsum
    have hgcd2 : Nat.gcd (α 0) (α 1) = 1 := by simpa [gcd_univ_fin_two] using hgcd
    have hk_log : k ≤ Nat.log 3 n :=
      (by simpa [Fin.sum_univ_two] using hk : k ≤ Nat.log 3 (n / (α 0 + α 1))).trans
        (Nat.log_mono_right (Nat.div_le_self n _))
    have hα_eq : ![α 0, α 1] = α := by ext r; fin_cases r <;> rfl
    refine ⟨j, α 0, α 1, k,
      ⟨⟨⟨hj1, hj2⟩, ⟨Nat.zero_le _, hbd 0⟩, ⟨Nat.zero_le _, hbd 1⟩, ⟨Nat.zero_le _, hk_log⟩⟩,
        hsum2, hgcd2, by simpa [Fin.sum_univ_two] using hk⟩, by rw [hα_eq]⟩
  · rintro ⟨j, a, b, k, ⟨⟨⟨hj1, hj2⟩, ⟨_, ha2⟩, ⟨_, hb2⟩, _⟩, hsum, hgcd, hk⟩, rfl⟩
    refine ⟨j, hj1, hj2, ![a, b], by simpa [Fin.sum_univ_two] using hsum,
      by simpa [gcd_univ_fin_two] using hgcd, ?_, k, by simpa [Fin.sum_univ_two] using hk, rfl⟩
    intro r; fin_cases r <;> simpa using ‹_›

private lemma ncard_multisymmetricSepSet_zmod_three_two {n : ℕ}
    (hle : ∀ x ∈ sepIdxTwo n, x.1 * 3 ^ x.2.2.2 ≤ n) :
    (multisymmetricSepSet (ZMod 3) n 2).ncard = (sepIdxTwo n).card := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [multisymmetricSepSet_zmod_three_two_eq, Set.InjOn.ncard_image]
  · exact Set.ncard_coe_finset (sepIdxTwo n)
  · rintro ⟨j₁, a₁, b₁, k₁⟩ hx₁ ⟨j₂, a₂, b₂, k₂⟩ hx₂ heq
    have hx₁' := Finset.mem_filter.mp hx₁; have hx₂' := Finset.mem_filter.mp hx₂
    have hj₁ := Finset.mem_Icc.mp (Finset.mem_product.mp hx₁'.1).1
    have hj₂ := Finset.mem_Icc.mp (Finset.mem_product.mp hx₂'.1).1
    have hpow := esymmMonomial_inj_aux (Nat.mul_pos hj₁.1 (pow_pos (by decide : 0 < 3) k₁))
      (hle _ hx₁) (fin_two_vec_ne_zero hx₁'.2.2.1) (hle _ hx₂)
      (fin_two_vec_ne_zero hx₂'.2.2.1) heq
    obtain ⟨rfl, rfl⟩ := mul_three_pow_inj hj₁ hj₂ hpow.1
    have ha : a₁ = a₂ := by simpa using congrFun hpow.2 0
    have hb : b₁ = b₂ := by simpa using congrFun hpow.2 1
    subst ha; subst hb; rfl

private def amitsurIdxEightTwo : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 8) ×ˢ (Finset.Icc 0 8) ×ˢ (Finset.Icc 0 8)).filter
    fun x ↦ Nat.gcd x.2.1 x.2.2 = 1 ∧ x.1 * (x.2.1 + x.2.2) ≤ 8

private lemma amitsurSet_eight_two_eq :
    {MvPolynomial.esymmMonomial (Fin 8) 2 (ZMod 3) k α |
      (k : ℕ) (α : Fin 2 → ℕ) (_ : 1 ≤ k) (_ : Finset.univ.gcd α = 1)
        (_ : k * (∑ j : Fin 2, α j) ≤ 8)} =
      (fun x : ℕ × ℕ × ℕ ↦
        MvPolynomial.esymmMonomial (Fin 8) 2 (ZMod 3) x.1 ![x.2.1, x.2.2]) ''
          (amitsurIdxEightTwo : Set (ℕ × ℕ × ℕ)) := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, amitsurIdxEightTwo,
    Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, α, hk, hgcd, hle, rfl⟩
    have hS1 : 1 ≤ α 0 + α 1 := by
      simpa [Fin.sum_univ_two] using sum_pos_of_gcd_eq_one hgcd
    have hle' : k * (α 0 + α 1) ≤ 8 := by simpa [Fin.sum_univ_two] using hle
    have hk8 : k ≤ 8 := (Nat.le_mul_of_pos_right k hS1).trans hle'
    have hS8 : α 0 + α 1 ≤ 8 := (Nat.le_mul_of_pos_left (α 0 + α 1) hk).trans hle'
    have hα_eq : ![α 0, α 1] = α := by ext r; fin_cases r <;> rfl
    refine ⟨k, α 0, α 1, ⟨⟨⟨hk, hk8⟩, ⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩,
      by simpa [gcd_univ_fin_two] using hgcd, hle'⟩, by rw [hα_eq]⟩
  · rintro ⟨k, a, b, ⟨⟨⟨hk, _⟩, _, _⟩, hgcd, hle⟩, rfl⟩
    exact ⟨k, ![a, b], hk, by simpa [gcd_univ_fin_two] using hgcd,
      by simpa [Fin.sum_univ_two] using hle, rfl⟩

section MultisymmetricMinCard
open scoped MvPolynomial.MultisymmetricAction

private lemma sInf_ncard_isMultisymmSeparating_eq_clog (F : Type*) [Field F] [Finite F]
    (n m : ℕ) :
    sInf {r : ℕ | ∃ T : Set (MvPolynomial (Fin n × Fin m) F), T.Finite ∧
      (∀ f ∈ T, MvPolynomial.IsMultisymmetric (Fin n) (Fin m) F f) ∧
      MvPolynomial.IsMultisymmSeparating (Fin n) (Fin m) F T ∧ T.ncard = r} =
      Nat.clog (Nat.card F) (Nat.card
        (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → Fin m → F)))) := by
  have _ : Finite (Equiv.Perm (Fin n))ᵈᵐᵃ := Finite.of_equiv _ DomMulAct.mk
  have hklr := FiniteField.sInf_ncard_isSeparating_eq_clog (F := F) (ι := Fin n × Fin m)
    (G := (Equiv.Perm (Fin n))ᵈᵐᵃ)
    (fun g v f ↦ MvPolynomial.MultisymmetricAction.aeval_domMulAct_prod_smul g v f)
  have hset :
      {r : ℕ | ∃ T : Set (MvPolynomial (Fin n × Fin m) F), T.Finite ∧
        T ⊆ (FixedPoints.subalgebra F (MvPolynomial (Fin n × Fin m) F)
          (Equiv.Perm (Fin n))ᵈᵐᵃ : Set (MvPolynomial (Fin n × Fin m) F)) ∧
        MulAction.IsSeparating (Equiv.Perm (Fin n))ᵈᵐᵃ
          (fun (v : Fin n × Fin m → F) (f : MvPolynomial (Fin n × Fin m) F) ↦
            MvPolynomial.aeval v f) T ∧ T.ncard = r} =
      {r : ℕ | ∃ T : Set (MvPolynomial (Fin n × Fin m) F), T.Finite ∧
        (∀ f ∈ T, MvPolynomial.IsMultisymmetric (Fin n) (Fin m) F f) ∧
        MvPolynomial.IsMultisymmSeparating (Fin n) (Fin m) F T ∧ T.ncard = r} := by
    ext r; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun T ↦ and_congr_right fun _ ↦ ?_
    rw [show (T ⊆ (FixedPoints.subalgebra F (MvPolynomial (Fin n × Fin m) F)
        (Equiv.Perm (Fin n))ᵈᵐᵃ : Set (MvPolynomial (Fin n × Fin m) F))) ↔
        (∀ f ∈ T, MvPolynomial.IsMultisymmetric (Fin n) (Fin m) F f) by
      simp only [Set.subset_def, SetLike.mem_coe,
        MvPolynomial.MultisymmetricAction.mem_fixedPoints_subalgebra_domMulAct_prod_iff]]
    exact ⟨fun ⟨hs, hp, hc⟩ ↦
        ⟨hs, MvPolynomial.isMultisymmSeparating_iff_isSeparating.mpr ⟨hs, hp⟩, hc⟩,
      fun ⟨hs, hp, hc⟩ ↦
        ⟨hs, (MvPolynomial.isMultisymmSeparating_iff_isSeparating.mp hp).2, hc⟩⟩
  let e : Quotient (MulAction.orbitRel (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n × Fin m → F)) ≃
      Quotient (MulAction.orbitRel (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → Fin m → F)) :=
    Quotient.congr (Equiv.curry (Fin n) (Fin m) F) fun v w ↦ by
      simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, funext₂ fun i j ↦ ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g, funext fun ⟨i, j⟩ ↦ ?_⟩⟩
      · simpa [DomMulAct.smul_apply,
          MvPolynomial.MultisymmetricAction.domMulAct_prod_smul_apply] using congrFun hg (i, j)
      · simpa [DomMulAct.smul_apply,
          MvPolynomial.MultisymmetricAction.domMulAct_prod_smul_apply] using
          congrFun (congrFun hg i) j
  rw [← hset, hklr, Nat.card_congr e]

end MultisymmetricMinCard

private lemma nat_clog_eq_of_pow_lt_le {b x c : ℕ} (hb : 1 < b)
    (hlt : b ^ (c - 1) < x) (hle : x ≤ b ^ c) : Nat.clog b x = c := by
  have hlt_clog : c - 1 < Nat.clog b x := (Nat.lt_clog_iff_pow_lt hb).mpr hlt
  have hle_clog : Nat.clog b x ≤ c := Nat.clog_le_of_le_pow hle
  omega

/-- **Example (`example:26`, part (i))**: for `q = 3`, `m = 2`, and `n = 26`,
`multisymmetricSepSet (ZMod 3) 26 2` has `26` elements, the `S_{26}`-orbit space on
`Fin 26 → Fin 2 → ZMod 3` has `Nat.choose 34 8 = 18156204` orbits, and the minimal cardinality
of a multisymmetric separating set is `16`. -/
theorem example_26_part1 :
    (multisymmetricSepSet (ZMod 3) 26 2).ncard = 26 ∧
    Nat.card
      (Quotient (MulAction.orbitRel (Equiv.Perm (Fin 26))ᵈᵐᵃ (Fin 26 → Fin 2 → ZMod 3))) =
      18156204 ∧
    sInf {r : ℕ | ∃ T : Set (MvPolynomial (Fin 26 × Fin 2) (ZMod 3)), T.Finite ∧
      (∀ f ∈ T, MvPolynomial.IsMultisymmetric (Fin 26) (Fin 2) (ZMod 3) f) ∧
      MvPolynomial.IsMultisymmSeparating (Fin 26) (Fin 2) (ZMod 3) T ∧ T.ncard = r} = 16 := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have horb : Nat.card
      (Quotient (MulAction.orbitRel (Equiv.Perm (Fin 26))ᵈᵐᵃ (Fin 26 → Fin 2 → ZMod 3))) =
      18156204 := by
    rw [FiniteField.natCard_orbitRelQuotient_domMulAct_fin, natCard_zmod_three,
      show 3 ^ 2 + 26 - 1 = 34 by decide, ← Nat.choose_symm (by decide : 26 ≤ 34)]; decide
  refine ⟨by rw [ncard_multisymmetricSepSet_zmod_three_two (by decide)]; decide, horb, ?_⟩
  rw [sInf_ncard_isMultisymmSeparating_eq_clog, horb, natCard_zmod_three]
  exact nat_clog_eq_of_pow_lt_le (by decide) (by norm_num) (by norm_num)

/-- **Example (`example:26`, part (ii))**: for `q = 3`, `m = 2`, and `n = 8`,
`multisymmetricSepSet (ZMod 3) 8 2` has `16` elements, the Amitsur separating set has `44`
elements, and the minimal cardinality of a multisymmetric separating set is `9`. -/
theorem example_26_part2 :
    (multisymmetricSepSet (ZMod 3) 8 2).ncard = 16 ∧
    ({MvPolynomial.esymmMonomial (Fin 8) 2 (ZMod 3) k α |
      (k : ℕ) (α : Fin 2 → ℕ) (_ : 1 ≤ k) (_ : Finset.univ.gcd α = 1)
        (_ : k * (∑ j : Fin 2, α j) ≤ 8)}).ncard = 44 ∧
    sInf {r : ℕ | ∃ T : Set (MvPolynomial (Fin 8 × Fin 2) (ZMod 3)), T.Finite ∧
      (∀ f ∈ T, MvPolynomial.IsMultisymmetric (Fin 8) (Fin 2) (ZMod 3) f) ∧
      MvPolynomial.IsMultisymmSeparating (Fin 8) (Fin 2) (ZMod 3) T ∧ T.ncard = r} = 9 := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hncard2 : ({MvPolynomial.esymmMonomial (Fin 8) 2 (ZMod 3) k α |
      (k : ℕ) (α : Fin 2 → ℕ) (_ : 1 ≤ k) (_ : Finset.univ.gcd α = 1)
        (_ : k * (∑ j : Fin 2, α j) ≤ 8)}).ncard = 44 := by
    rw [amitsurSet_eight_two_eq, Set.InjOn.ncard_image]
    · rw [Set.ncard_coe_finset]; decide
    · rintro ⟨k₁, a₁, b₁⟩ hx₁ ⟨k₂, a₂, b₂⟩ hx₂ heq
      have hx₁' := Finset.mem_filter.mp hx₁; have hx₂' := Finset.mem_filter.mp hx₂
      have hk₁ := Finset.mem_Icc.mp (Finset.mem_product.mp hx₁'.1).1
      have hk₂ := Finset.mem_Icc.mp (Finset.mem_product.mp hx₂'.1).1
      have hpow := esymmMonomial_inj_aux hk₁.1 hk₁.2 (fin_two_vec_ne_zero hx₁'.2.1)
        hk₂.2 (fin_two_vec_ne_zero hx₂'.2.1) heq
      have ha : a₁ = a₂ := by simpa using congrFun hpow.2 0
      have hb : b₁ = b₂ := by simpa using congrFun hpow.2 1
      subst ha; subst hb; exact congrArg (fun k ↦ (k, a₁, b₁)) hpow.1
  have horb : Nat.card
      (Quotient (MulAction.orbitRel (Equiv.Perm (Fin 8))ᵈᵐᵃ (Fin 8 → Fin 2 → ZMod 3))) =
      12870 := by
    rw [FiniteField.natCard_orbitRelQuotient_domMulAct_fin, natCard_zmod_three]; decide
  refine ⟨by rw [ncard_multisymmetricSepSet_zmod_three_two (by decide)]; decide, hncard2, ?_⟩
  rw [sInf_ncard_isMultisymmSeparating_eq_clog, horb, natCard_zmod_three]
  exact nat_clog_eq_of_pow_lt_le (by decide) (by norm_num) (by norm_num)

end Example26

section DKWErratum

/-- Cardinality of the index set `(Set.Icc 1 n) ×ˢ (Set.Icc 0 ((m - 1) * n))` in Proposition
`prop:DKW`: `n * (n * (m - 1) + 1)`. -/
theorem dkw_index_ncard (n m : ℕ) :
    ((Set.Icc 1 n) ×ˢ (Set.Icc 0 ((m - 1) * n))).ncard = n * (n * (m - 1) + 1) := by
  rw [Set.ncard_prod, ← Finset.coe_Icc, ← Finset.coe_Icc, Set.ncard_coe_finset,
    Set.ncard_coe_finset, Nat.card_Icc, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, tsub_zero]; ring

private lemma cheapPolarizedEsymm_two_of_le (F : Type*) [Field F] {n k d : ℕ} (hdk : d ≤ k) :
    MvPolynomial.cheapPolarizedEsymm (Fin n) 2 F k d =
      MvPolynomial.polarizedEsymm (Fin n) 2 F k ![k - d, d] := by
  classical
  rw [MvPolynomial.cheapPolarizedEsymm_def]
  let α₀ : Fin 2 → ℕ := ![k - d, d]
  have hmem : α₀ ∈ ((Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (k + 1)).filter
      (fun α ↦ ∑ j : Fin 2, (j : ℕ) * α j = d)) := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, ?_⟩
    · fin_cases j
      · simp [α₀]
      · simp [α₀]; omega
    · simp [α₀, Fin.sum_univ_two]
  rw [Finset.sum_eq_single α₀]
  · intro α hα hne
    refine MvPolynomial.polarizedEsymm_eq_zero_of_sum_ne fun hsum ↦ hne ?_
    have hd : α 1 = d := by simpa [Fin.sum_univ_two] using (Finset.mem_filter.mp hα).2
    have h0 : α 0 = k - d := by
      have : α 0 + α 1 = k := by simpa [Fin.sum_univ_two] using hsum
      omega
    ext j; fin_cases j <;> simp [α₀, h0, hd]
  · exact fun hnot ↦ absurd hmem hnot

private noncomputable def evalPolarTest (F : Type*) [Field F] (n k d : ℕ) :
    Fin n × Fin 2 → MvPolynomial (Fin 2) F := fun p ↦
  if (p.1 : ℕ) < k - d then (if p.2 = 0 then MvPolynomial.X 0 else 0)
  else if (p.1 : ℕ) < k then (if p.2 = 1 then MvPolynomial.X 1 else 0)
  else 0

private lemma polarizedEsymm_two_ne_zero (F : Type*) [Field F] {n k d : ℕ}
    (hdk : d ≤ k) (hkn : k ≤ n) :
    MvPolynomial.polarizedEsymm (Fin n) 2 F k ![k - d, d] ≠ 0 := by
  classical
  let v := evalPolarTest F n k d
  let γ₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![k - d, d]
  let s₀ := (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ (i : ℕ) < k)
  have hs₀_card : s₀.card = k := card_filter_lt_fin hkn
  have hsum_i : ∀ i : Fin n, (∑ j : Fin 2, v (i, j)) =
      if (i : ℕ) < k - d then MvPolynomial.X 0
      else if (i : ℕ) < k then MvPolynomial.X 1 else 0 := fun i ↦ by
    rw [Fin.sum_univ_two]; dsimp only [v, evalPolarTest]
    by_cases h1 : (i : ℕ) < k - d <;> by_cases h2 : (i : ℕ) < k <;> simp [h1, h2]
  have heval_sum :
      MvPolynomial.aeval v
          (MvPolynomial.aeval
            (fun i : Fin n ↦
              ∑ j : Fin 2, (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin 2) F))
            (MvPolynomial.esymm (Fin n) F k)) =
        MvPolynomial.monomial γ₀ (1 : F) := by
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_esymm_eq_multiset_esymm,
      Finset.esymm_map_val]
    simp only [map_sum, MvPolynomial.aeval_X]
    rw [Finset.sum_eq_single s₀]
    · have hcard1 : (s₀.filter (fun i : Fin n ↦ (i : ℕ) < k - d)).card = k - d := by
        rw [show s₀.filter (fun i : Fin n ↦ (i : ℕ) < k - d) =
            (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ (i : ℕ) < k - d) from by
          ext i; simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          card_filter_lt_fin (by omega)]
      have hcard_split := Finset.card_filter_add_card_filter_not (s := s₀)
        (fun i : Fin n ↦ (i : ℕ) < k - d)
      rw [hcard1, hs₀_card] at hcard_split
      have hcard2 : (s₀.filter (fun i : Fin n ↦ ¬ (i : ℕ) < k - d)).card = d := by omega
      have h1 : (∏ i ∈ s₀.filter (fun i : Fin n ↦ (i : ℕ) < k - d), ∑ j : Fin 2, v (i, j)) =
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ (k - d) := by
        rw [Finset.prod_congr rfl fun i hi ↦ ?_, Finset.prod_const, hcard1]
        rw [hsum_i i, ite_eq_left_iff]; exact fun h ↦ absurd (Finset.mem_filter.mp hi).2 h
      have h2 : (∏ i ∈ s₀.filter (fun i : Fin n ↦ ¬ (i : ℕ) < k - d), ∑ j : Fin 2, v (i, j)) =
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ^ d := by
        rw [Finset.prod_congr rfl fun i hi ↦ ?_, Finset.prod_const, hcard2]
        have hi_s0 := Finset.mem_filter.mp hi
        rw [hsum_i i, ite_eq_right_iff.mpr (fun h ↦ False.elim (hi_s0.2 h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_filter.mp hi_s0.1).2))]
      rw [← Finset.prod_filter_mul_prod_filter_not s₀ (fun i : Fin n ↦ (i : ℕ) < k - d), h1, h2,
        ← prod_X_pow_eq_monomial ![k - d, d], Fin.prod_univ_two]; rfl
    · intro s hs hne
      obtain ⟨i, his, hi0⟩ := Finset.not_subset.mp fun hsub ↦
        hne (Finset.eq_of_subset_of_card_le hsub (by rw [(Finset.mem_powersetCard.mp hs).2,
          hs₀_card]))
      have hik : ¬ (i : ℕ) < k := fun hik ↦ hi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩)
      refine Finset.prod_eq_zero his ?_
      rw [hsum_i i, ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hik),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
    · exact fun hnot ↦ absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs₀_card⟩) hnot
  have haeval_pol : ∀ (α : Fin 2 → ℕ), α ≠ ![k - d, d] →
      (MvPolynomial.aeval v (MvPolynomial.polarizedEsymm (Fin n) 2 F k α)).coeff γ₀ = 0 := by
    intro α hne
    rw [MvPolynomial.polarizedEsymm_def, map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hmd := (Finset.mem_filter.mp he).2
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    by_cases hall : ∀ q ∈ e.support, v q ≠ 0
    · have hprod_mon : ∀ s : Finset (Fin n × Fin 2),
          (∏ q ∈ s, (MvPolynomial.X q.2 : MvPolynomial (Fin 2) F) ^ e q) =
            MvPolynomial.monomial (∑ q ∈ s, Finsupp.single q.2 (e q)) (1 : F) := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp
        | @insert q s hq ih =>
          rw [Finset.prod_insert hq, ih, Finset.sum_insert hq, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one]
      have hq_eq : ∀ q ∈ e.support, v q = MvPolynomial.X q.2 := fun q hq ↦ by
        have hvq := hall q hq; dsimp only [v, evalPolarTest] at hvq ⊢
        split_ifs at hvq ⊢ <;> simp_all
      have hsum_single : ∑ q ∈ e.support, Finsupp.single q.2 (e q) =
          Finsupp.equivFunOnFinite.symm α := by
        ext j; rw [Finsupp.finsetSum_apply]
        simp only [Finsupp.single_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [← hmd j, MvPolynomial.multidegree_def, Finsupp.sum]
        exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> rfl
      rw [Finsupp.prod, Finset.prod_congr rfl fun q hq ↦ by rw [hq_eq q hq], hprod_mon,
        hsum_single, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
        ite_eq_right_iff]
      intro heq_γ; dsimp only [γ₀] at heq_γ
      exact False.elim (hne (Finsupp.equivFunOnFinite.symm.injective heq_γ))
    · push Not at hall; obtain ⟨q, hq, hvq⟩ := hall
      have hprod0 : (e.prod fun q' c ↦ v q' ^ c) = 0 :=
        Finset.prod_eq_zero hq (by dsimp only; rw [hvq, zero_pow (Finsupp.mem_support_iff.mp hq)])
      rw [hprod0, mul_zero]; simp
  intro h0
  rw [MvPolynomial.aeval_sum_esymm_eq_sum_polarizedEsymm] at heval_sum
  have hc := congrArg (fun p : MvPolynomial (Fin 2) F ↦ p.coeff γ₀) heval_sum
  rw [map_sum, MvPolynomial.coeff_sum] at hc
  simp only [MvPolynomial.coeff_monomial, ite_true] at hc
  have hmem : ![k - d, d] ∈ (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (k + 1)).filter
      (fun α ↦ ∑ j : Fin 2, α j = k) := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, ?_⟩
    · fin_cases j
      · simp
      · simp; omega
    · simp [Fin.sum_univ_two]; omega
  rw [Finset.sum_eq_single ![k - d, d]] at hc
  · rw [h0, map_zero] at hc; simp at hc
  · intro α _ hne; exact haeval_pol α hne
  · exact fun hnot ↦ absurd hmem hnot

private lemma polarizedEsymm_two_inj (F : Type*) [Field F] {n k₁ d₁ k₂ d₂ : ℕ}
    (hd₁ : d₁ ≤ k₁) (hk₁ : k₁ ≤ n) (hd₂ : d₂ ≤ k₂)
    (heq : MvPolynomial.polarizedEsymm (Fin n) 2 F k₁ ![k₁ - d₁, d₁] =
      MvPolynomial.polarizedEsymm (Fin n) 2 F k₂ ![k₂ - d₂, d₂]) :
    k₁ = k₂ ∧ d₁ = d₂ := by
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr (polarizedEsymm_two_ne_zero F hd₁ hk₁)
  have hc₁ : (MvPolynomial.polarizedEsymm (Fin n) 2 F k₁ ![k₁ - d₁, d₁]).coeff e ≠ 0 :=
    MvPolynomial.mem_support_iff.mp he
  have hc₂ : (MvPolynomial.polarizedEsymm (Fin n) 2 F k₂ ![k₂ - d₂, d₂]).coeff e ≠ 0 := by
    rwa [← heq]
  rw [MvPolynomial.coeff_polarizedEsymm] at hc₁ hc₂
  have h1 : ∀ j : Fin 2, MvPolynomial.multidegree e j = ![k₁ - d₁, d₁] j := by
    by_contra hnot; exact hc₁ (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  have h2 : ∀ j : Fin 2, MvPolynomial.multidegree e j = ![k₂ - d₂, d₂] j := by
    by_contra hnot; exact hc₂ (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  have hd : d₁ = d₂ := (h1 1).symm.trans (h2 1)
  have hkd : k₁ - d₁ = k₂ - d₂ := (h1 0).symm.trans (h2 0)
  omega

private lemma sum_Icc_succ (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k + 1)) = n * (n + 3) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih,
      show (n + 1) * (n + 1 + 3) = n * (n + 3) + 2 * (n + 2) by ring,
      Nat.add_mul_div_left _ _ (by omega)]

/-- **Verified `prop:DKW` cardinality discrepancy for `m = 2`**: over any field `F`, the actual
number of distinct polynomials in the `prop:DKW` set for `m = 2` is `2 * n` when `n ≤ 1` and
`1 + n * (n + 3) / 2` when `2 ≤ n`. -/
theorem dkw_set_ncard_two (F : Type*) [Field F] (n : ℕ) :
    ({MvPolynomial.cheapPolarizedEsymm (Fin n) 2 F k d |
      (k ∈ Set.Icc 1 n) (d ∈ Set.Icc 0 n)}).ncard =
      if n ≤ 1 then 2 * n else 1 + n * (n + 3) / 2 := by
  classical
  let T : Set (MvPolynomial (Fin n × Fin 2) F) :=
    {MvPolynomial.cheapPolarizedEsymm (Fin n) 2 F k d | (k ∈ Set.Icc 1 n) (d ∈ Set.Icc 0 n)}
  change T.ncard = _
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hT0 : T = ∅ := by
      ext f; simp only [T, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, hk, _⟩; omega
    rw [hT0, Set.ncard_empty]; simp
  · by_cases hn1 : n ≤ 1
    · obtain rfl : n = 1 := by omega
      have hT1 : T = {MvPolynomial.polarizedEsymm (Fin 1) 2 F 1 ![1, 0],
          MvPolynomial.polarizedEsymm (Fin 1) 2 F 1 ![0, 1]} := by
        ext f
        simp only [T, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨k, hk, d, hd, rfl⟩
          obtain rfl : k = 1 := by omega
          rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
          · left; exact cheapPolarizedEsymm_two_of_le F (by omega)
          · right; exact cheapPolarizedEsymm_two_of_le F (by omega)
        · rintro (rfl | rfl)
          · exact ⟨1, ⟨le_rfl, le_rfl⟩, 0, ⟨Nat.zero_le _, by omega⟩,
              cheapPolarizedEsymm_two_of_le F (by omega)⟩
          · exact ⟨1, ⟨le_rfl, le_rfl⟩, 1, ⟨Nat.zero_le _, le_rfl⟩,
              cheapPolarizedEsymm_two_of_le F le_rfl⟩
      have hne : MvPolynomial.polarizedEsymm (Fin 1) 2 F 1 ![1, 0] ≠
          MvPolynomial.polarizedEsymm (Fin 1) 2 F 1 ![0, 1] := fun heq ↦ by
        have h1 := (polarizedEsymm_two_inj F (n := 1) (k₁ := 1) (d₁ := 0) (k₂ := 1) (d₂ := 1)
          (by omega) le_rfl le_rfl heq).2
        omega
      rw [hT1, Set.ncard_pair hne]; simp
    · have hn2 : 2 ≤ n := by omega
      let A : Finset (ℕ × ℕ) :=
        ((Finset.Icc 1 n) ×ˢ (Finset.Icc 0 n)).filter (fun p ↦ p.2 ≤ p.1)
      let g : ℕ × ℕ → MvPolynomial (Fin n × Fin 2) F :=
        fun p ↦ MvPolynomial.cheapPolarizedEsymm (Fin n) 2 F p.1 p.2
      have hT_eq : T = insert 0 (g '' (A : Set (ℕ × ℕ))) := by
        ext f
        simp only [T, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_insert_iff, Set.mem_image,
          Finset.mem_coe, A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists]
        refine ⟨?_, ?_⟩
        · rintro ⟨k, hk, d, hd, rfl⟩
          by_cases hdk : d ≤ k
          · right; exact ⟨k, d, ⟨⟨hk, hd⟩, hdk⟩, rfl⟩
          · left; exact MvPolynomial.cheapPolarizedEsymm_eq_zero_of_lt (m := 2) (σ := Fin n)
              (R := F) (by omega)
        · rintro (rfl | ⟨k, d, ⟨⟨hk, hd⟩, _⟩, rfl⟩)
          · exact ⟨1, ⟨le_rfl, by omega⟩, 2, ⟨Nat.zero_le _, hn2⟩,
              MvPolynomial.cheapPolarizedEsymm_eq_zero_of_lt (m := 2) (σ := Fin n) (R := F)
                (by omega)⟩
          · exact ⟨k, hk, d, hd, rfl⟩
      have h0_not_mem : (0 : MvPolynomial (Fin n × Fin 2) F) ∉ g '' (A : Set (ℕ × ℕ)) := by
        rintro ⟨⟨k, d⟩, hx, h0⟩
        have hx' := Finset.mem_filter.mp hx; dsimp only [g] at h0
        rw [cheapPolarizedEsymm_two_of_le F hx'.2] at h0
        exact polarizedEsymm_two_ne_zero F hx'.2
          (Finset.mem_Icc.mp (Finset.mem_product.mp hx'.1).1).2 h0
      have hinj : Set.InjOn g (A : Set (ℕ × ℕ)) := by
        rintro ⟨k₁, d₁⟩ hx₁ ⟨k₂, d₂⟩ hx₂ heq
        have hx₁' := Finset.mem_filter.mp hx₁; have hx₂' := Finset.mem_filter.mp hx₂
        dsimp only [g] at heq
        rw [cheapPolarizedEsymm_two_of_le F hx₁'.2, cheapPolarizedEsymm_two_of_le F hx₂'.2] at heq
        obtain ⟨rfl, rfl⟩ := polarizedEsymm_two_inj F hx₁'.2
          (Finset.mem_Icc.mp (Finset.mem_product.mp hx₁'.1).1).2 hx₂'.2 heq
        rfl
      let emb : ((k : ℕ) × ℕ) ↪ ℕ × ℕ :=
        ⟨fun p ↦ (p.1, p.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩
      have hA_eq : A = ((Finset.Icc 1 n).sigma (fun k ↦ Finset.Icc 0 k)).map emb := by
        ext ⟨k, d⟩
        simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_map,
          Finset.mem_sigma, emb]
        refine ⟨fun ⟨⟨hk, hd⟩, hdk⟩ ↦ ⟨⟨k, d⟩, ⟨hk, hd.1, hdk⟩, rfl⟩, ?_⟩
        rintro ⟨⟨k', d'⟩, ⟨hk', hd'⟩, h⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨⟨hk', hd'.1, hd'.2.trans hk'.2⟩, hd'.2⟩
      have hA_card : A.card = n * (n + 3) / 2 := by
        rw [hA_eq, Finset.card_map, Finset.card_sigma]
        simpa [Nat.card_Icc] using sum_Icc_succ n
      rw [hT_eq, Set.ncard_insert_of_notMem h0_not_mem, Set.InjOn.ncard_image hinj,
        Set.ncard_coe_finset, hA_card, ite_eq_right_iff.mpr (fun h ↦ absurd h hn1)]; omega

/-- **Strict cardinality inequality for `n ≥ 3`**: the actual size `1 + n * (n + 3) / 2` of the
`prop:DKW` separating set for `m = 2` is strictly smaller than the index count `n * (n + 1)`
for every `n ≥ 3`. -/
theorem dkw_strict_lt_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    1 + n * (n + 3) / 2 < n * (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hle : 2 * ((m + 3) * (m + 3 + 3) / 2) ≤ (m + 3) * (m + 3 + 3) := Nat.mul_div_le _ 2
  have hquad : 2 + (m + 3) * (m + 3 + 3) < 2 * ((m + 3) * (m + 3 + 1)) := by
    rw [show 2 + (m + 3) * (m + 3 + 3) = m * m + 9 * m + 20 by ring,
      show 2 * ((m + 3) * (m + 3 + 1)) = 2 * (m * m) + 14 * m + 24 by ring]
    omega
  omega

/-- **Concrete `prop:DKW` cardinality counterexample at `n = 8, m = 2`**: the actual separating
set has `45` elements, whereas the index set `(Set.Icc 1 8) ×ˢ (Set.Icc 0 8)` has `72`
elements. -/
theorem dkw_counterexample_eight (F : Type*) [Field F] :
    ({MvPolynomial.cheapPolarizedEsymm (Fin 8) 2 F k d |
      (k ∈ Set.Icc 1 8) (d ∈ Set.Icc 0 ((2 - 1) * 8))}).ncard = 45 ∧
    ((Set.Icc 1 8) ×ˢ (Set.Icc 0 ((2 - 1) * 8))).ncard = 72 ∧
    ({MvPolynomial.cheapPolarizedEsymm (Fin 8) 2 F k d |
      (k ∈ Set.Icc 1 8) (d ∈ Set.Icc 0 ((2 - 1) * 8))}).ncard <
      ((Set.Icc 1 8) ×ˢ (Set.Icc 0 ((2 - 1) * 8))).ncard := by
  simp only [dkw_index_ncard]; simp only [Nat.reduceSub, one_mul, dkw_set_ncard_two]; norm_num

/-- **Concrete `prop:DKW` cardinality counterexample at `n = 26, m = 2`**: the actual separating
set has `378` elements, whereas the index set `(Set.Icc 1 26) ×ˢ (Set.Icc 0 26)` has `702`
elements. -/
theorem dkw_counterexample_twentySix (F : Type*) [Field F] :
    ({MvPolynomial.cheapPolarizedEsymm (Fin 26) 2 F k d |
      (k ∈ Set.Icc 1 26) (d ∈ Set.Icc 0 ((2 - 1) * 26))}).ncard = 378 ∧
    ((Set.Icc 1 26) ×ˢ (Set.Icc 0 ((2 - 1) * 26))).ncard = 702 ∧
    ({MvPolynomial.cheapPolarizedEsymm (Fin 26) 2 F k d |
      (k ∈ Set.Icc 1 26) (d ∈ Set.Icc 0 ((2 - 1) * 26))}).ncard <
      ((Set.Icc 1 26) ×ˢ (Set.Icc 0 ((2 - 1) * 26))).ncard := by
  simp only [dkw_index_ncard]; simp only [Nat.reduceSub, one_mul, dkw_set_ncard_two]; norm_num

end DKWErratum

end Papers.arxiv_2211_08124
