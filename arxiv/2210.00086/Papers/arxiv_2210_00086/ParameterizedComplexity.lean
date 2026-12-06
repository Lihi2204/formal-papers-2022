module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Mandel, Alexander Ushakov, "The
   Diophantine problem for systems of algebraic equations with exponents", arXiv:2210.00086,
   https://arxiv.org/abs/2210.00086, DOI: https://doi.org/10.1016/j.jalgebra.2023.08.025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00086.SolutionSet

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Parameterized Complexity of the Diophantine Problem (`arXiv:2210.00086`, §7)

This module formalizes Section 7 (`\label{se:semenov-parametrized-complexity}`,
`main.tex:1240–1288`) of Mandel–Ushakov (`arXiv:2210.00086v2`), establishing both the exact
certificate-enumeration bounds, deterministic polynomial-time bounded-variable decision algorithms,
and the sharp boundary induced by Equation `(16)` (`\label{eq:N-exp-bound}`):

## Main declarations

- `Papers.arxiv_2210_00086.boundedCertBox`, `Papers.arxiv_2210_00086.card_boundedCertBox`,
  `Papers.arxiv_2210_00086.hasSolution_iff_exists_mem_boundedCertBox`: the finite certificate box
  `[0, N_E + maxSpanSys(E_{\le t}))^k` of cardinality `(N_E + maxSpanSys(E_{\le t}))^k`
  (`main.tex:1266–1270`).
- `Papers.arxiv_2210_00086.card_boundedCertBox_le_repaired` and
  `Papers.arxiv_2210_00086.card_boundedCertBox_le_of_isPureNonROU`: repaired search-box upper
  bound in terms of `s - t` (`2^{(s-t)k} size^{2(s-t)k}`), specializing at `t = s` (`IsPureNonROU`)
  to a pure polynomial `(1 + C (size(E) + 1)^{10})^k` for fixed `k` and arbitrary `s`.
- `Papers.arxiv_2210_00086.erratum3_certBox_superpoly_for_two_vars` and
  `Papers.arxiv_2210_00086.erratum3_min_solution_superpoly_for_two_vars`: standard-Lean-axioms
  disproofs (via Bertrand primes and Chinese-remainder congruences at `k = 2`) showing that when the
  number of root-of-unity equations `s - t` is unbounded, neither `(boundedCertBox E 0).card` nor
  even the minimum solution norm `min_{x ∈ S(E)} max_j |x_j|` is bounded by any polynomial in
  `uniformSize E`.
- `Papers.arxiv_2210_00086.decideBoundedBox` and
  `Papers.arxiv_2210_00086.computableInPolyTime_decideBoundedBox`: explicit deterministic
  polynomial-time grid enumerator calling `checkExpSystemSol` on `[-R(L), R(L)]^k` for `k ≤ K`.
- `Papers.arxiv_2210_00086.exists_polyTime_decide_pureNonROU_boundedVar` and
  `Papers.arxiv_2210_00086.exists_polyTime_decide_boundedROU_boundedVar`: deterministic
  polynomial-time decision theorems (`\label{pr:complexity}` and
  `\label{co:bounded-Semenov-polynomial-time}`) for `k ≤ K` on pure non-ROU systems (arbitrary `s`)
  and mixed systems with at most `R` root-of-unity equations (arbitrary `t`, homogeneous or not).
- `Papers.arxiv_2210_00086.fixedBaseBoundedVarLanguage` and
  `Papers.arxiv_2210_00086.fixedBaseBoundedVarLanguage_inP`: unconditional `InP id` membership on
  arbitrary bitstrings for any fixed tuple of bases `baseVec : Fin s → ℚ̄ \ {0, 1}` and `k ≤ K`
  (zero megatheorems).

## Source correspondence

- `\label{pr:complexity}` & `\label{eq:k-poly-bound}` (`main.tex:1256–1271`):
  `card_boundedCertBox`, `card_boundedCertBox_le_repaired`,
  `card_boundedCertBox_le_of_isPureNonROU`, `erratum3_certBox_superpoly_for_two_vars`,
  `erratum3_min_solution_superpoly_for_two_vars`, `computableInPolyTime_decideBoundedBox`.
- `\label{co:bounded-Semenov-polynomial-time}` (`main.tex:1273–1287`):
  `exists_polyTime_decide_pureNonROU_boundedVar`, `exists_polyTime_decide_boundedROU_boundedVar`,
  `fixedBaseBoundedVarLanguage_inP`.

## Formalization notes

Because `\label{eq:N-exp-bound}` (`main.tex:1136`) has exponent `s - t` rather than `k`, the
certificate-box bound `(N_E + maxSpanSys(E_{\le t}))^k` in the proof of `\label{pr:complexity}`
(`main.tex:1268`) is polynomial in `size(E)` for fixed `k ≤ K` when `s - t` is bounded (including
all pure non-ROU systems `t = s` with arbitrary `s`, single equations `s = 1`, and all fixed-base
systems), whereas for unbounded `s - t` even `k = 2` admits solvable homogeneous pure-ROU systems
whose certificate box and minimum solution norm grow superpolynomially in `size(E)`
(`erratum3_certBox_superpoly_for_two_vars`, `erratum3_min_solution_superpoly_for_two_vars`).
-/

public section

namespace Papers.arxiv_2210_00086

open Computability Polynomial

/-! ### Section 7.1: Bounded Certificate Box and Repaired Cardinality Bounds -/

/-- Finite box `[0, N_E + maxSpanSys(E_{\le t}))^k ⊆ (Fin k → ℤ)` of bounded certificates from
`Theorem 5.2` (`eq:Semenov-bound-general3`, `main.tex:1266–1268`). -/
noncomputable def boundedCertBox {s k : ℕ} (E : ExpSystem s k) (t : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ : Fin k ↦
    Finset.Ico (0 : ℤ) ((rouOrderLcm E t : ℤ) + (maxSpanSys (E.nonROUSubsystem t) : ℤ))

theorem mem_boundedCertBox_iff {s k : ℕ} (E : ExpSystem s k) (t : ℕ) (x : Fin k → ℤ) :
    x ∈ boundedCertBox E t ↔
      ∀ j : Fin k, 0 ≤ x j ∧
        x j < (rouOrderLcm E t : ℤ) + (maxSpanSys (E.nonROUSubsystem t) : ℤ) := by
  simp [boundedCertBox, Fintype.mem_piFinset, Finset.mem_Ico]

/-- Exact cardinality `(boundedCertBox E t).card = (N_E + maxSpanSys(E_{\le t}))^k`
(`main.tex:1268`). -/
theorem card_boundedCertBox {s k : ℕ} (E : ExpSystem s k) (t : ℕ) :
    (boundedCertBox E t).card = (rouOrderLcm E t + maxSpanSys (E.nonROUSubsystem t)) ^ k := by
  rw [boundedCertBox, Fintype.card_piFinset_const, Int.card_Ico, sub_zero]
  have htoNat : ((rouOrderLcm E t : ℤ) + (maxSpanSys (E.nonROUSubsystem t) : ℤ)).toNat =
      rouOrderLcm E t + maxSpanSys (E.nonROUSubsystem t) := by omega
  rw [htoNat]

/-- A homogeneous split system `E` (`E.IsSplitROU t`) has an integer solution if and only if it has
a solution in `boundedCertBox E t` (`main.tex:1266–1270`). -/
theorem hasSolution_iff_exists_mem_boundedCertBox {s k t : ℕ} {E : ExpSystem s k}
    (hHom : E.IsHomogeneous) (hSplit : E.IsSplitROU t) :
    E.HasSolution ↔ ∃ x ∈ boundedCertBox E t, E.IsSolution x := by
  constructor
  · intro hHas
    obtain ⟨x, hx, hbd⟩ := exists_bounded_solution_of_isSplitROU hHom hSplit hHas
    exact ⟨x, (mem_boundedCertBox_iff E t x).mpr hbd, hx⟩
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩

private lemma uniformSize_nonROUSubsystem_le' {s k : ℕ} (E : ExpSystem s k) (t : ℕ) :
    uniformSize (E.nonROUSubsystem t) ≤ uniformSize E := by
  rw [uniformSize_def, uniformSize_def, fixedBaseSize_def, fixedBaseSize_def]
  let emb : Fin (min t s) ↪ Fin s :=
    ⟨fun r ↦ ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩,
      fun a b h ↦ Fin.ext (by simpa using h)⟩
  have hmap_le : ∀ (f : Fin s → ℝ), (∀ i, 0 ≤ f i) →
      (∑ r : Fin (min t s), f (emb r)) ≤ ∑ i : Fin s, f i := fun f hf ↦ by
    rw [← Finset.sum_map Finset.univ emb f]
    exact Finset.sum_le_univ_sum_of_nonneg hf
  have hfb := hmap_le (fun i ↦
    (∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h)) +
      ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h))
    (fun _ ↦ add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        zero_le_one.trans (one_le_ratBitSize _))
      (Finset.sum_nonneg fun _ _ ↦ zero_le_one.trans (one_le_ratBitSize _)))
  have hbp := hmap_le (fun i ↦ basePolyBitSize (E.base i)) fun i ↦
    le_trans (Nat.cast_nonneg _) (natDegree_lt_basePolyBitSize (E.base i)).le
  exact add_le_add hfb hbp

private lemma zero_le_uniformSize {s k : ℕ} (E : ExpSystem s k) : 0 ≤ uniformSize E := by
  rw [uniformSize_def]
  exact add_nonneg (zero_le_fixedBaseSize E)
    (Finset.sum_nonneg fun i _ ↦
      le_trans (Nat.cast_nonneg _) (natDegree_lt_basePolyBitSize (E.base i)).le)

/-- Repaired search-box cardinality bound (`\label{pr:complexity}`, `main.tex:1268`): there exists a
universal constant `C > 0` such that for every homogeneous system `E` with `E.IsSplitROU t`,
`((boundedCertBox E t).card : ℝ)` is bounded by
`(2^(s-t) * (uniformSize E + 1)^(2*(s-t)) + C * (uniformSize E + 1)^10)^k`. -/
theorem card_boundedCertBox_le_repaired :
    ∃ C : ℝ, 0 < C ∧ ∀ {s k t : ℕ} (E : ExpSystem s k), E.IsHomogeneous → E.IsSplitROU t →
      ((boundedCertBox E t).card : ℝ) ≤
        ((2 : ℝ) ^ (s - t) * (uniformSize E + 1) ^ (2 * (s - t)) +
          C * (uniformSize E + 1) ^ 10) ^ k := by
  obtain ⟨C, hC, hspan⟩ := maxSpanSys_le_poly_uniformSize
  refine ⟨C, hC, fun {s k t} E hHom hSplit ↦ ?_⟩
  rw [card_boundedCertBox, Nat.cast_pow, Nat.cast_add]
  have hU_nn := zero_le_uniformSize E
  have hN : (rouOrderLcm E t : ℝ) ≤ (2 : ℝ) ^ (s - t) * (uniformSize E + 1) ^ (2 * (s - t)) := by
    by_cases hts : t < s
    · have hlt := rouOrderLcm_lt_exp_uniformSize hts hSplit.2.2
      have hpow : uniformSize E ^ (2 * (s - t)) ≤ (uniformSize E + 1) ^ (2 * (s - t)) :=
        pow_le_pow_left₀ hU_nn (by linarith) _
      exact hlt.le.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    · have heq : s - t = 0 := by have := hSplit.1; omega
      rw [rouOrderLcm_eq_one_of_le E (not_lt.mp hts), heq]
      norm_num
  have hsub_hom : (E.nonROUSubsystem t).IsHomogeneous := fun r ↦
    hHom ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩
  have hsub_pure : (E.nonROUSubsystem t).IsPureNonROU := fun r ↦
    hSplit.2.1 ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩
      (lt_of_lt_of_le r.2 (Nat.min_le_left t s))
  have hM : (maxSpanSys (E.nonROUSubsystem t) : ℝ) ≤ C * (uniformSize E + 1) ^ 10 := by
    have h1 := hspan (E.nonROUSubsystem t) hsub_hom hsub_pure
    have hle : uniformSize (E.nonROUSubsystem t) + 1 ≤ uniformSize E + 1 := by
      linarith [uniformSize_nonROUSubsystem_le' E t]
    have hnn : 0 ≤ uniformSize (E.nonROUSubsystem t) + 1 := by
      linarith [zero_le_uniformSize (E.nonROUSubsystem t)]
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle 10) hC.le)
  exact pow_le_pow_left₀ (by positivity) (add_le_add hN hM) k

/-- Pure non-root-of-unity search-box polynomial bound (`t = s` case of `\label{pr:complexity}`):
there exists `C > 0` such that for every homogeneous pure non-ROU system `E : ExpSystem s k`
(arbitrary `s`), `((boundedCertBox E s).card : ℝ) ≤ (1 + C * (uniformSize E + 1) ^ 10) ^ k`. -/
theorem card_boundedCertBox_le_of_isPureNonROU :
    ∃ C : ℝ, 0 < C ∧ ∀ {s k : ℕ} (E : ExpSystem s k), E.IsHomogeneous → E.IsPureNonROU →
      ((boundedCertBox E s).card : ℝ) ≤ (1 + C * (uniformSize E + 1) ^ 10) ^ k := by
  obtain ⟨C, hC, hrep⟩ := card_boundedCertBox_le_repaired
  refine ⟨C, hC, fun {s k} E hHom hPure ↦ ?_⟩
  have hSplit : E.IsSplitROU s := ⟨le_rfl, fun i _ ↦ hPure i, fun i hi ↦ absurd i.2 (not_lt.mpr hi)⟩
  simpa using hrep E hHom hSplit

/-! ### Section 7.2: Superpolynomial Lower Bounds at `k = 2` for Unbounded ROU Equations -/

private noncomputable def bertrandPrime : ℕ → ℕ
  | 0 => 3
  | i + 1 =>
    if h : bertrandPrime i = 0 then 3
    else Classical.choose (Nat.exists_prime_lt_and_le_two_mul (bertrandPrime i) h)

private lemma bertrandPrime_props (i : ℕ) :
    Nat.Prime (bertrandPrime i) ∧ 3 ≤ bertrandPrime i ∧
      bertrandPrime i < bertrandPrime (i + 1) ∧ bertrandPrime (i + 1) ≤ 2 * bertrandPrime i := by
  induction i with
  | zero =>
    have h0 : bertrandPrime 0 ≠ 0 := by decide
    have hspec := Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (bertrandPrime 0) h0)
    have h1 : bertrandPrime 1 = Classical.choose
        (Nat.exists_prime_lt_and_le_two_mul (bertrandPrime 0) h0) := by
      rw [bertrandPrime]; simp [h0]
    exact ⟨by decide, by decide, h1 ▸ hspec.2.1, h1 ▸ hspec.2.2⟩
  | succ i ih =>
    have hpos0 : bertrandPrime i ≠ 0 := by omega
    have hpos : bertrandPrime (i + 1) ≠ 0 := by omega
    have hspec := Classical.choose_spec
      (Nat.exists_prime_lt_and_le_two_mul (bertrandPrime (i + 1)) hpos)
    have h1 : bertrandPrime (i + 1) =
        Classical.choose (Nat.exists_prime_lt_and_le_two_mul (bertrandPrime i) hpos0) := by
      rw [bertrandPrime]; simp [hpos0]
    have hspec0 := Classical.choose_spec
      (Nat.exists_prime_lt_and_le_two_mul (bertrandPrime i) hpos0)
    have h2 : bertrandPrime (i + 2) =
        Classical.choose (Nat.exists_prime_lt_and_le_two_mul (bertrandPrime (i + 1)) hpos) := by
      rw [bertrandPrime]; simp [hpos]
    exact ⟨h1 ▸ hspec0.1, by omega, h2 ▸ hspec.2.1, h2 ▸ hspec.2.2⟩

private lemma bertrandPrime_prime (i : ℕ) : Nat.Prime (bertrandPrime i) :=
  (bertrandPrime_props i).1

private lemma bertrandPrime_ge (i : ℕ) : i + 3 ≤ bertrandPrime i := by
  induction i with
  | zero => exact (bertrandPrime_props 0).2.1
  | succ i ih => have := (bertrandPrime_props i).2.2.1; omega

private lemma bertrandPrime_le (i : ℕ) : bertrandPrime i ≤ 3 * 2 ^ i := by
  induction i with
  | zero => simp [bertrandPrime]
  | succ i ih =>
    have hle := (bertrandPrime_props i).2.2.2
    calc bertrandPrime (i + 1) ≤ 2 * bertrandPrime i := hle
      _ ≤ 2 * (3 * 2 ^ i) := Nat.mul_le_mul_left 2 ih
      _ = 3 * 2 ^ (i + 1) := by ring

private lemma bertrandPrime_strictMono : StrictMono bertrandPrime :=
  strictMono_nat_of_lt_succ fun i ↦ (bertrandPrime_props i).2.2.1

private lemma exists_primRoot_bertrand (i : ℕ) :
    ∃ ζ : AlgebraicClosure ℚ, ζ ≠ 0 ∧ ζ ≠ 1 ∧ IsOfFinOrder ζ ∧ orderOf ζ = bertrandPrime i ∧
      TauCeti.primitiveMinpoly ζ = cyclotomic (bertrandPrime i) ℤ := by
  let p := bertrandPrime i
  have hp : Nat.Prime p := bertrandPrime_prime i
  have hp3 : 3 ≤ p := (bertrandPrime_props i).2.1
  have hp0 : 0 < p := by omega
  have hdeg : (cyclotomic p (AlgebraicClosure ℚ)).degree ≠ 0 := by
    rw [degree_eq_natDegree (cyclotomic_ne_zero p _), natDegree_cyclotomic, Nat.totient_prime hp]
    exact_mod_cast (show p - 1 ≠ 0 by omega)
  obtain ⟨ζ, hroot⟩ := IsAlgClosed.exists_root _ hdeg
  have hprim : IsPrimitiveRoot ζ p := (isRoot_cyclotomic_iff_charZero hp0).mp hroot
  have haev : aeval ζ (cyclotomic p ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]; exact hroot
  have hlc : 0 < (cyclotomic p ℤ).leadingCoeff := by
    rw [(cyclotomic.monic p ℤ).leadingCoeff]; decide
  exact ⟨ζ, hprim.ne_zero hp0.ne', hprim.ne_one (by omega),
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp0, hprim.pow_eq_one⟩, hprim.eq_orderOf.symm,
    TauCeti.primitiveMinpoly_eq_of_irreducible (cyclotomic.irreducible hp0) hlc haev⟩

private lemma prod_bertrandPrime_dvd {s : ℕ} {N : ℕ}
    (hdvd : ∀ i : Fin s, bertrandPrime i.1 ∣ N) :
    (∏ i : Fin s, bertrandPrime i.1) ∣ N := by
  have hcop_list : ∀ (a : Fin s) (m : List (Fin s)), a ∉ m →
      Nat.Coprime (bertrandPrime a.1) (m.map (fun b : Fin s ↦ bertrandPrime b.1)).prod :=
    fun a m hnm ↦ by
      induction m with
      | nil => simp
      | cons b m ihm =>
        rw [List.mem_cons, not_or] at hnm
        rw [List.map_cons, List.prod_cons]
        have hne : bertrandPrime a.1 ≠ bertrandPrime b.1 := fun heq ↦
          hnm.1 (Fin.ext (bertrandPrime_strictMono.injective heq))
        have hcb : Nat.Coprime (bertrandPrime a.1) (bertrandPrime b.1) :=
          (bertrandPrime_prime a.1).coprime_iff_not_dvd.mpr fun hd ↦
            hne (((bertrandPrime_prime b.1).dvd_iff_eq (by
              have := bertrandPrime_ge a.1; omega)).mp hd).symm
        exact hcb.mul_right (ihm hnm.2)
  have hlist : ∀ l : List (Fin s), l.Nodup →
      (l.map (fun b : Fin s ↦ bertrandPrime b.1)).prod ∣ N := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons]
      exact (hcop_list a l hl.1).mul_dvd_of_dvd_of_dvd (hdvd a) (ih hl.2)
  have h := hlist (List.finRange s) (List.nodup_finRange s)
  rwa [← Fin.prod_univ_def] at h

private lemma prod_bertrandPrime_odd (s : ℕ) : Odd (∏ i : Fin s, bertrandPrime i.1) := by
  have haux : ∀ S : Finset (Fin s), Odd (∏ i ∈ S, bertrandPrime i.1) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => exact odd_one
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha]
      exact ((bertrandPrime_prime a.1).odd_of_ne_two
        (by have := bertrandPrime_ge a.1; omega)).mul ih
  exact haux Finset.univ

private lemma prod_bertrandPrime_ge_pow (M : ℕ) :
    M ^ M ≤ ∏ i : Fin (2 * M), bertrandPrime i.1 := by
  let emb : Fin M ↪ Fin (2 * M) :=
    ⟨fun r ↦ ⟨M + r.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using h)⟩
  have hsub : Finset.map emb Finset.univ ⊆ (Finset.univ : Finset (Fin (2 * M))) :=
    Finset.subset_univ _
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin (2 * M))), i ∉ Finset.map emb Finset.univ →
      1 ≤ bertrandPrime i.1 := fun i _ _ ↦ by have := bertrandPrime_ge i.1; omega
  have hle_prod := Finset.prod_le_prod_of_subset_of_one_le hsub h1
  rw [Finset.prod_map] at hle_prod
  have hlow : M ^ M ≤ ∏ r : Fin M, bertrandPrime (emb r).1 := by
    calc M ^ M = ∏ _r : Fin M, M := by simp
      _ ≤ ∏ r : Fin M, bertrandPrime (emb r).1 :=
          Finset.prod_le_prod fun r _ ↦ by
            change M ≤ bertrandPrime (M + r.1)
            have := bertrandPrime_ge (M + r.1); omega
  exact hlow.trans hle_prod

private lemma two_var_crt_system (s : ℕ) :
    let P := ∏ i : Fin s, bertrandPrime i.1
    let M_sol := (P - 1) / 2
    ∃ E : ExpSystem s 2, E.IsHomogeneous ∧ E.IsSplitROU 0 ∧
      (∀ (i : Fin s) (j : Fin 2), E.lhsCoeff i j ≠ 0) ∧
      E.IsSolution ![((M_sol : ℕ) : ℤ), 0] ∧
      (∀ x : Fin 2 → ℤ, E.IsSolution x → M_sol ≤ (x 0 - x 1).natAbs) ∧
      uniformSize E ≤ (s : ℝ) * (24 * (2 : ℝ) ^ s) := by
  intro P M_sol
  let hζ := fun i : Fin s ↦ exists_primRoot_bertrand i.1
  let ζ : Fin s → AlgebraicClosure ℚ := fun i ↦ Classical.choose (hζ i)
  have hspec := fun i : Fin s ↦ Classical.choose_spec (hζ i)
  have hdeg_eq : ∀ i : Fin s, (minpoly ℚ (ζ i)).natDegree = bertrandPrime i.1 - 1 := fun i ↦ by
    rw [← TauCeti.natDegree_primitiveMinpoly, (hspec i).2.2.2.2, natDegree_cyclotomic,
      Nat.totient_prime (bertrandPrime_prime i.1)]
  let E : ExpSystem s 2 := {
    base := ζ
    base_ne_zero := fun i ↦ (hspec i).1
    base_ne_one := fun i ↦ (hspec i).2.1
    lhsCoord := fun i j h ↦
      if j.1 = 0 then (if h.1 = 0 then 1 else 0)
      else
        let r := M_sol % bertrandPrime i.1
        if r < bertrandPrime i.1 - 1 then (if h.1 = r then -1 else 0) else 1
    rhsCoord := fun _ _ ↦ 0
  }
  have hHom : E.IsHomogeneous := fun _ ↦ rfl
  have hSplit : E.IsSplitROU 0 := ⟨Nat.zero_le _, fun _ h ↦ by omega, fun i _ ↦ (hspec i).2.2.1⟩
  have hlhs0 : ∀ i : Fin s, E.lhsCoeff i 0 = 1 := fun i ↦ by
    have hd_pos : 0 < (minpoly ℚ (E.base i)).natDegree := E.one_le_baseDeg i
    rw [ExpSystem.lhsCoeff_def, Finset.sum_eq_single ⟨0, hd_pos⟩
      (fun h _ hne ↦ by
        have h0 : h.1 ≠ 0 := fun hh ↦ hne (Fin.ext hh); simp [E, h0])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [E]
  have hlhs1 : ∀ i : Fin s, E.lhsCoeff i 1 = -(E.base i) ^ (M_sol % bertrandPrime i.1) := fun i ↦ by
    let p := bertrandPrime i.1
    let r := M_sol % p
    have hp3 : 3 ≤ p := (bertrandPrime_props i.1).2.1
    have hr_lt : r < p := Nat.mod_lt M_sol (by omega)
    have hd : (minpoly ℚ (E.base i)).natDegree = p - 1 := hdeg_eq i
    have hcoord1 : ∀ h : Fin (minpoly ℚ (E.base i)).natDegree,
        E.lhsCoord i 1 h = (if r < p - 1 then (if h.1 = r then -1 else 0) else 1) := fun h ↦ by
      dsimp only [E, r, p]; simp
    by_cases hr_small : r < p - 1
    · have hr_d : r < (minpoly ℚ (E.base i)).natDegree := by omega
      rw [ExpSystem.lhsCoeff_def, Finset.sum_eq_single ⟨r, hr_d⟩
        (fun h _ hne ↦ by
          have hnr : h.1 ≠ r := fun hh ↦ hne (Fin.ext hh)
          rw [hcoord1 h]; simp [hr_small, hnr])
        (fun hm ↦ absurd (Finset.mem_univ _) hm), hcoord1 ⟨r, hr_d⟩]
      simp [hr_small, r, p]
    · have hr_eq : r = p - 1 := by omega
      have hpow_one : (E.base i) ^ p = 1 := by
        dsimp only [p]
        rw [show E.base i = ζ i from rfl, ← (hspec i).2.2.2.1, pow_orderOf_eq_one]
      have hgeom : (∑ m ∈ Finset.range p, (E.base i) ^ m) * (E.base i - 1) = 0 := by
        rw [geom_sum_mul, hpow_one, sub_self]
      have hcyc : ∑ m ∈ Finset.range p, (E.base i) ^ m = 0 :=
        (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (E.base_ne_one i))
      rw [show p = (p - 1) + 1 by omega, Finset.sum_range_succ] at hcyc
      have hsum_d : ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, (E.base i) ^ h.1 =
          ∑ m ∈ Finset.range (p - 1), (E.base i) ^ m := by
        refine Finset.sum_bij (fun h _ ↦ h.1) (fun h _ ↦ Finset.mem_range.mpr (by omega))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [ExpSystem.lhsCoeff_def]
      have h1 : (∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
          (E.lhsCoord i 1 h : AlgebraicClosure ℚ) * (E.base i) ^ h.1) =
          ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, (E.base i) ^ h.1 := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [hcoord1 h]; simp [hr_small]
      change _ = -(E.base i) ^ r
      rw [h1, hsum_d, hr_eq]
      linear_combination hcyc
  have hcoeff_ne : ∀ (i : Fin s) (j : Fin 2), E.lhsCoeff i j ≠ 0 := fun i j ↦ by
    fin_cases j
    · change E.lhsCoeff i 0 ≠ 0; rw [hlhs0 i]; exact one_ne_zero
    · change E.lhsCoeff i 1 ≠ 0
      rw [hlhs1 i]; exact neg_ne_zero.mpr (pow_ne_zero _ (E.base_ne_zero i))
  have hpow_p : ∀ i : Fin s, (E.base i) ^ (M_sol % bertrandPrime i.1) = (E.base i) ^ M_sol :=
    fun i ↦ by
      have hp1 : (E.base i) ^ (bertrandPrime i.1) = 1 := by
        rw [show E.base i = ζ i from rfl, ← (hspec i).2.2.2.1, pow_orderOf_eq_one]
      conv_rhs =>
        rw [← Nat.div_add_mod M_sol (bertrandPrime i.1), pow_add, pow_mul, hp1, one_pow, one_mul]
  have hSol_M : E.IsSolution ![((M_sol : ℕ) : ℤ), 0] := fun i ↦ by
    rw [Fin.sum_univ_two, hlhs0 i, hlhs1 i, hpow_p i,
      ExpSystem.rhsCoeff_eq_zero_of_isHomogeneous hHom i]
    simp [zpow_natCast]
  have hMin : ∀ x : Fin 2 → ℤ, E.IsSolution x → M_sol ≤ (x 0 - x 1).natAbs := fun x hx ↦ by
    have hdvd_i : ∀ i : Fin s, bertrandPrime i.1 ∣ (x 0 - x 1 - (M_sol : ℤ)).natAbs := fun i ↦ by
      have hxi := hx i
      rw [Fin.sum_univ_two, hlhs0 i, hlhs1 i, hpow_p i,
        ExpSystem.rhsCoeff_eq_zero_of_isHomogeneous hHom i, one_mul, neg_mul] at hxi
      have heq_z : (E.base i) ^ (x 0) = (E.base i) ^ ((M_sol : ℤ) + x 1) := by
        rw [zpow_add₀ (E.base_ne_zero i), zpow_natCast]
        linear_combination hxi
      have h1 : (E.base i) ^ (x 0 - x 1 - (M_sol : ℤ)) = 1 := by
        have hsub : x 0 - x 1 - (M_sol : ℤ) = x 0 - ((M_sol : ℤ) + x 1) := by ring
        rw [hsub, zpow_sub₀ (E.base_ne_zero i), heq_z, div_self (zpow_ne_zero _ (E.base_ne_zero i))]
      have hnat : (E.base i) ^ (x 0 - x 1 - (M_sol : ℤ)).natAbs = 1 := by
        rcases Int.natAbs_eq (x 0 - x 1 - (M_sol : ℤ)) with hpos | hneg
        · rw [← zpow_natCast, ← hpos]; exact h1
        · have hneg' : (x 0 - x 1 - (M_sol : ℤ)).natAbs = (-(x 0 - x 1 - (M_sol : ℤ))).toNat := by
            omega
          have hinv : (E.base i) ^ (-(x 0 - x 1 - (M_sol : ℤ))) = 1 := by
            rw [zpow_neg, h1, inv_one]
          have hcast : (((x 0 - x 1 - (M_sol : ℤ)).natAbs : ℕ) : ℤ) =
              -(x 0 - x 1 - (M_sol : ℤ)) := by omega
          rw [← zpow_natCast, hcast]; exact hinv
      rw [← (hspec i).2.2.2.1]
      exact orderOf_dvd_iff_pow_eq_one.mpr hnat
    have hPdvd : P ∣ (x 0 - x 1 - (M_sol : ℤ)).natAbs := prod_bertrandPrime_dvd hdvd_i
    have hP_odd : Odd P := prod_bertrandPrime_odd s
    obtain ⟨m_odd, hm_odd⟩ := hP_odd
    have hM_eq : M_sol = m_odd := by dsimp only [M_sol]; omega
    rcases Nat.eq_zero_or_pos (x 0 - x 1 - (M_sol : ℤ)).natAbs with h0 | hpos
    · have hsub0 : x 0 - x 1 - (M_sol : ℤ) = 0 := Int.natAbs_eq_zero.mp h0
      omega
    · have hge_P : P ≤ (x 0 - x 1 - (M_sol : ℤ)).natAbs := Nat.le_of_dvd hpos hPdvd
      omega
  have hU_le : uniformSize E ≤ (s : ℝ) * (24 * (2 : ℝ) ^ s) := by
    have hrat_le : ∀ q : ℚ, q = 1 ∨ q = -1 ∨ q = 0 → ratBitSize q ≤ 2 := by
      rintro q (rfl | rfl | rfl)
      · rw [ratBitSize_def]; norm_num [Real.logb_self_eq_one]
      · rw [ratBitSize_neg, ratBitSize_def]; norm_num [Real.logb_self_eq_one]
      · rw [ratBitSize_zero]; norm_num
    have hdeg_le : ∀ i : Fin s, ((minpoly ℚ (E.base i)).natDegree : ℝ) ≤ 3 * (2 : ℝ) ^ s :=
      fun i ↦ by
        have h1 : (minpoly ℚ (E.base i)).natDegree ≤ 3 * 2 ^ i.1 := by
          change (minpoly ℚ (ζ i)).natDegree ≤ 3 * 2 ^ i.1
          have := bertrandPrime_le i.1; have := hdeg_eq i; omega
        have h2 : 3 * 2 ^ i.1 ≤ 3 * 2 ^ s :=
          Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) i.2.le)
        exact_mod_cast h1.trans h2
    have hfb_le : fixedBaseSize E ≤ (s : ℝ) * (18 * (2 : ℝ) ^ s) := by
      rw [fixedBaseSize_def]
      have heq_le : ∀ i : Fin s,
          ((∑ j : Fin 2, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
              ratBitSize (E.lhsCoord i j h)) +
            ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h)) ≤
          18 * (2 : ℝ) ^ s := fun i ↦ by
        have hl : ∀ j : Fin 2,
            ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h) ≤
            6 * (2 : ℝ) ^ s := fun j ↦ by
          calc ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h)
              ≤ ∑ _h : Fin (minpoly ℚ (E.base i)).natDegree, (2 : ℝ) :=
                Finset.sum_le_sum fun h _ ↦ by
                  dsimp only [E]; split_ifs
                  · exact hrat_le 1 (Or.inl rfl)
                  · exact hrat_le 0 (Or.inr (Or.inr rfl))
                  · exact hrat_le (-1) (Or.inr (Or.inl rfl))
                  · exact hrat_le 0 (Or.inr (Or.inr rfl))
                  · exact hrat_le 1 (Or.inl rfl)
            _ = 2 * ((minpoly ℚ (E.base i)).natDegree : ℝ) := by simp [mul_comm]
            _ ≤ 6 * (2 : ℝ) ^ s := by linarith [hdeg_le i]
        have hr : ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h) ≤
            6 * (2 : ℝ) ^ s := by
          calc ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h)
              = ((minpoly ℚ (E.base i)).natDegree : ℝ) := by simp [E, ratBitSize_zero]
            _ ≤ 6 * (2 : ℝ) ^ s := by
                have : (0 : ℝ) ≤ (2 : ℝ) ^ s := by positivity
                linarith [hdeg_le i]
        rw [Fin.sum_univ_two]; linarith [hl 0, hl 1]
      calc ∑ i : Fin s, _ ≤ ∑ _i : Fin s, (18 * (2 : ℝ) ^ s) := Finset.sum_le_sum fun i _ ↦ heq_le i
        _ = (s : ℝ) * (18 * (2 : ℝ) ^ s) := by simp
    have hbp_le : ∑ i : Fin s, basePolyBitSize (E.base i) ≤ (s : ℝ) * (6 * (2 : ℝ) ^ s) := by
      have hi_le : ∀ i : Fin s, basePolyBitSize (E.base i) ≤ 6 * (2 : ℝ) ^ s := fun i ↦ by
        have hp := bertrandPrime_prime i.1
        have hprim_eq := (hspec i).2.2.2.2
        have hcyc : cyclotomic (bertrandPrime i.1) ℤ =
            ∑ m ∈ Finset.range (bertrandPrime i.1), X ^ m :=
          @Polynomial.cyclotomic_prime ℤ _ (bertrandPrime i.1) ⟨hp⟩
        rw [basePolyBitSize_def, show E.base i = ζ i from rfl, hprim_eq]
        have hdeg_c : (cyclotomic (bertrandPrime i.1) ℤ).natDegree + 1 = bertrandPrime i.1 := by
          rw [natDegree_cyclotomic, Nat.totient_prime hp]
          have := (bertrandPrime_props i.1).2.1; omega
        rw [hdeg_c]
        have hc_le : ∀ j ∈ Finset.range (bertrandPrime i.1),
            Real.logb 2 ((((cyclotomic (bertrandPrime i.1) ℤ).coeff j).natAbs : ℝ) + 2) ≤ 2 :=
          fun j hj ↦ by
            rw [hcyc, finsetSum_coeff]
            have hcj : (∑ m ∈ Finset.range (bertrandPrime i.1), (X ^ m : ℤ[X]).coeff j) = 1 := by
              rw [Finset.sum_eq_single j
                (fun m _ hne ↦ by
                  rw [coeff_X_pow]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hne)
                (fun hm ↦ absurd hj hm), coeff_X_pow]
              simp
            rw [hcj]; simp only [Int.natAbs_one, Nat.cast_one]
            calc Real.logb 2 (1 + 2) ≤ Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
                  (Real.logb_le_logb (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
              _ = 2 := by
                  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]; norm_num
        have hp_le : (bertrandPrime i.1 : ℝ) ≤ 3 * (2 : ℝ) ^ s := by
          have h1 := bertrandPrime_le i.1
          have h2 : 3 * 2 ^ i.1 ≤ 3 * 2 ^ s :=
            Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) i.2.le)
          exact_mod_cast h1.trans h2
        calc ∑ j ∈ Finset.range (bertrandPrime i.1), _
            ≤ ∑ _j ∈ Finset.range (bertrandPrime i.1), (2 : ℝ) := Finset.sum_le_sum hc_le
          _ = 2 * (bertrandPrime i.1 : ℝ) := by simp [mul_comm]
          _ ≤ 6 * (2 : ℝ) ^ s := by linarith
      calc ∑ i : Fin s, basePolyBitSize (E.base i) ≤ ∑ _i : Fin s, (6 * (2 : ℝ) ^ s) :=
            Finset.sum_le_sum fun i _ ↦ hi_le i
        _ = (s : ℝ) * (6 * (2 : ℝ) ^ s) := by simp
    rw [uniformSize_def]; linarith
  exact ⟨E, hHom, hSplit, hcoeff_ne, hSol_M, hMin, hU_le⟩

private lemma superpoly_growth_arith (C d : ℕ) :
    let M := 2 ^ (4 * d + 10) + C
    4 * (C + 1) * (48 * M * 2 ^ (2 * M) + 1) ^ d + 4 < M ^ M := by
  intro M
  have hM_ge : 2 ^ (4 * d + 10) ≤ M := Nat.le_add_right _ _
  have hM_lt_pow : M ≤ 2 ^ M := (Nat.lt_two_pow_self (n := M)).le
  have hbase_le : 48 * M * 2 ^ (2 * M) + 1 ≤ 2 ^ (3 * M + 6) := by
    have h49 : 48 * M + 1 ≤ 64 * M := by
      have : 1 ≤ 2 ^ (4 * d + 10) := Nat.one_le_two_pow
      dsimp only [M]; omega
    have h1 : 48 * M * 2 ^ (2 * M) + 1 ≤ 64 * M * 2 ^ (2 * M) := by
      have : 1 ≤ 2 ^ (2 * M) := Nat.one_le_two_pow
      nlinarith
    have h2 : 64 * M * 2 ^ (2 * M) ≤ 2 ^ 6 * 2 ^ M * 2 ^ (2 * M) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hM_lt_pow)
    have h3 : 2 ^ 6 * 2 ^ M * 2 ^ (2 * M) = 2 ^ (3 * M + 6) := by
      rw [← pow_add, ← pow_add]
      exact congrArg (2 ^ ·) (by ring)
    exact h1.trans (h2.trans_eq h3)
  have hC_le : 4 * (C + 1) ≤ 4 * M := by
    have : 1 ≤ 2 ^ (4 * d + 10) := Nat.one_le_two_pow
    dsimp only [M]; omega
  have hlhs_le : 4 * (C + 1) * (48 * M * 2 ^ (2 * M) + 1) ^ d + 4 ≤
      2 ^ (M + 3 * d * M + 6 * d + 4) := by
    have hp1 : 4 * (C + 1) * (48 * M * 2 ^ (2 * M) + 1) ^ d ≤
        4 * M * (2 ^ (3 * M + 6)) ^ d :=
      Nat.mul_le_mul hC_le (Nat.pow_le_pow_left hbase_le d)
    have hp2 : 4 * M * (2 ^ (3 * M + 6)) ^ d ≤ 2 ^ 2 * 2 ^ M * 2 ^ ((3 * M + 6) * d) := by
      rw [← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hM_lt_pow)
    have hp3 : 2 ^ 2 * 2 ^ M * 2 ^ ((3 * M + 6) * d) = 2 ^ (M + 3 * d * M + 6 * d + 2) := by
      rw [← pow_add, ← pow_add]
      exact congrArg (2 ^ ·) (by ring)
    have hp4 : 2 ^ (M + 3 * d * M + 6 * d + 2) + 4 ≤ 2 ^ (M + 3 * d * M + 6 * d + 4) := by
      have hge4 : 2 ^ 2 ≤ 2 ^ (M + 3 * d * M + 6 * d + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      calc 2 ^ (M + 3 * d * M + 6 * d + 2) + 4
          ≤ 2 ^ (M + 3 * d * M + 6 * d + 2) + 2 ^ (M + 3 * d * M + 6 * d + 2) := by omega
        _ = 2 ^ (M + 3 * d * M + 6 * d + 3) := by rw [pow_succ']; ring
        _ ≤ 2 ^ (M + 3 * d * M + 6 * d + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.add_le_add_right hp1 4).trans ((Nat.add_le_add_right (hp2.trans_eq hp3) 4).trans hp4)
  have hexp_lt : M + 3 * d * M + 6 * d + 4 < (4 * d + 10) * M := by
    have hM10 : 10 ≤ M := by
      have h1 : 10 ≤ 2 ^ 10 := by decide
      have h2 : 2 ^ 10 ≤ 2 ^ (4 * d + 10) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [M]; omega
    nlinarith
  have hrhs_ge : 2 ^ ((4 * d + 10) * M) ≤ M ^ M := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hM_ge M
  exact (hlhs_le.trans_lt (Nat.pow_lt_pow_right (by decide) hexp_lt)).trans_le hrhs_ge

/-- Disproof of the un-repaired `k`-only polynomial bound at `k = 2` (minimum solution norm form):
for *every* polynomial bound `C * (size(E) + 1)^d`, there exist an equation count `s` and a
solvable `2`-variable homogeneous pure-ROU system `E : ExpSystem s 2` (with all `lhsCoeff i j ≠ 0`)
such that *every* integer solution `x` of `E` satisfies
`C * (uniformSize E + 1)^d < max |x_0| |x_1|`. -/
theorem erratum3_min_solution_superpoly_for_two_vars (C d : ℕ) :
    ∃ (s : ℕ) (E : ExpSystem s 2), E.IsHomogeneous ∧ E.IsSplitROU 0 ∧
      (∀ (i : Fin s) (j : Fin 2), E.lhsCoeff i j ≠ 0) ∧ E.HasSolution ∧
      ∀ x : Fin 2 → ℤ, E.IsSolution x →
        (C : ℝ) * (uniformSize E + 1) ^ d < max ((x 0).natAbs : ℝ) ((x 1).natAbs : ℝ) := by
  let M := 2 ^ (4 * d + 10) + C
  let s := 2 * M
  obtain ⟨E, hHom, hSplit, hcoeff, hSol_M, hMin, hU_le⟩ := two_var_crt_system s
  refine ⟨s, E, hHom, hSplit, hcoeff, ⟨_, hSol_M⟩, fun x hx ↦ ?_⟩
  let P := ∏ i : Fin s, bertrandPrime i.1
  have hP_ge : M ^ M ≤ P := prod_bertrandPrime_ge_pow M
  set K_bd := (C + 1) * (48 * M * 2 ^ (2 * M) + 1) ^ d
  have harith : 4 * K_bd + 4 < M ^ M := by
    have h := superpoly_growth_arith C d
    dsimp only at h
    have heq : 4 * (C + 1) * (48 * M * 2 ^ (2 * M) + 1) ^ d = 4 * K_bd := by
      dsimp only [K_bd]; ring
    change 4 * (C + 1) * (48 * M * 2 ^ (2 * M) + 1) ^ d + 4 < M ^ M at h
    omega
  obtain ⟨m_odd, hm_odd⟩ := prod_bertrandPrime_odd s
  change P = 2 * m_odd + 1 at hm_odd
  have hM_sol : (P - 1) / 2 ≤ (x 0 - x 1).natAbs := hMin x hx
  have hm_eq : (P - 1) / 2 = m_odd := by omega
  have hmax_ge : m_odd ≤ 2 * max (x 0).natAbs (x 1).natAbs := by
    have htri : (x 0 - x 1).natAbs ≤ (x 0).natAbs + (x 1).natAbs := by omega
    have hle_max : (x 0).natAbs + (x 1).natAbs ≤ 2 * max (x 0).natAbs (x 1).natAbs := by omega
    omega
  have hmax_strict : K_bd < max (x 0).natAbs (x 1).natAbs := by omega
  have hU_nat : uniformSize E + 1 ≤ ((48 * M * 2 ^ (2 * M) + 1 : ℕ) : ℝ) := by
    have hs_eq : (s : ℝ) * (24 * (2 : ℝ) ^ s) = ((48 * M * 2 ^ (2 * M) : ℕ) : ℝ) := by
      dsimp only [s]; push_cast; ring
    push_cast at hs_eq ⊢
    linarith
  have hU_nn : 0 ≤ uniformSize E + 1 := by linarith [zero_le_uniformSize E]
  have hpow_le : (C : ℝ) * (uniformSize E + 1) ^ d ≤
      (((C + 1) * (48 * M * 2 ^ (2 * M) + 1) ^ d : ℕ) : ℝ) := by
    calc (C : ℝ) * (uniformSize E + 1) ^ d
        ≤ ((C + 1 : ℕ) : ℝ) * (((48 * M * 2 ^ (2 * M) + 1 : ℕ) : ℝ) ^ d) :=
          mul_le_mul (by push_cast; linarith) (pow_le_pow_left₀ hU_nn hU_nat d)
            (by positivity) (by positivity)
      _ = (((C + 1) * (48 * M * 2 ^ (2 * M) + 1) ^ d : ℕ) : ℝ) := by push_cast; rfl
  have hlt_R : (((C + 1) * (48 * M * 2 ^ (2 * M) + 1) ^ d : ℕ) : ℝ) <
      ((max (x 0).natAbs (x 1).natAbs : ℕ) : ℝ) := by exact_mod_cast hmax_strict
  rw [Nat.cast_max] at hlt_R
  exact hpow_le.trans_lt hlt_R

/-- Disproof of the un-repaired `k`-only polynomial bound on `(boundedCertBox E 0).card` at `k = 2`
(`main.tex:1268`): for every `C, d : ℕ`, there exist `s` and a solvable homogeneous pure-ROU system
`E : ExpSystem s 2` with `C * (uniformSize E + 1)^d < (boundedCertBox E 0).card`. -/
theorem erratum3_certBox_superpoly_for_two_vars (C d : ℕ) :
    ∃ (s : ℕ) (E : ExpSystem s 2), E.IsHomogeneous ∧ E.IsSplitROU 0 ∧
      (∀ (i : Fin s) (j : Fin 2), E.lhsCoeff i j ≠ 0) ∧ E.HasSolution ∧
      (C : ℝ) * (uniformSize E + 1) ^ d < ((boundedCertBox E 0).card : ℝ) := by
  obtain ⟨s, E, hHom, hSplit, hcoeff, hHas, hmin⟩ :=
    erratum3_min_solution_superpoly_for_two_vars C d
  obtain ⟨x, hmem, hx⟩ := (hasSolution_iff_exists_mem_boundedCertBox hHom hSplit).mp hHas
  have hbd := (mem_boundedCertBox_iff E 0 x).mp hmem
  let B := rouOrderLcm E 0 + maxSpanSys (E.nonROUSubsystem 0)
  have hx0 : (x 0).natAbs < B := by have := hbd 0; dsimp only [B]; omega
  have hx1 : (x 1).natAbs < B := by have := hbd 1; dsimp only [B]; omega
  have hmax_lt : max ((x 0).natAbs : ℝ) ((x 1).natAbs : ℝ) < (B : ℝ) :=
    max_lt (by exact_mod_cast hx0) (by exact_mod_cast hx1)
  have hB_le : (B : ℝ) ≤ ((boundedCertBox E 0).card : ℝ) := by
    rw [card_boundedCertBox]
    have hB1 : 1 ≤ B := by
      have := rouOrderLcm_pos_of_rou hSplit.2.2; dsimp only [B]; omega
    have hpow : B ≤ B ^ 2 := by nlinarith
    exact_mod_cast hpow
  exact ⟨s, E, hHom, hSplit, hcoeff, hHas, (hmin x hx).trans (hmax_lt.trans_le hB_le)⟩

/-! ### Section 7.3: Deterministic Polynomial-Time Bounded-Variable Solvers (`Corollary 7.2`) -/

private def powCap : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | c + 1, b, j => if j = 0 then 1 else b * powCap c b (j - 1)

private lemma powCap_eq_pow {c b j : ℕ} (hj : j ≤ c) : powCap c b j = b ^ j := by
  induction c generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ c ih =>
    rcases j with _ | j'
    · rfl
    · simp only [powCap, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih (by omega), pow_succ']

private lemma computableInPolyTime_powCap (c : ℕ) :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p ↦ powCap c p.1 p.2) := by
  induction c with
  | zero => exact computableInPolyTime_const _ unaryUnit 1
  | succ c ih =>
    let enc := encodeProdList unaryUnit unaryUnit
    have hb : ComputableInPolyTime enc unaryUnit Prod.fst :=
      computableInPolyTime_fst unaryUnit unaryUnit
    have hj : ComputableInPolyTime enc unaryUnit Prod.snd :=
      computableInPolyTime_snd unaryUnit unaryUnit
    have hj0 := (hj.prodMk (computableInPolyTime_const enc unaryUnit 0)).comp
      computableInPolyTime_eq_unary
    have hj_sub := (hj.prodMk (computableInPolyTime_const enc unaryUnit 1)).comp
      computableInPolyTime_sub_unary
    have hrec := (hb.prodMk hj_sub).comp ih
    have hmul := (hb.prodMk hrec).comp computableInPolyTime_mul_unary
    exact (ComputableInPolyTime.ite hj0 (computableInPolyTime_const enc unaryUnit 1) hmul).of_eq
      fun ⟨b, j⟩ ↦ by dsimp only [powCap, Function.comp_apply]; simp only [decide_eq_true_eq]

private lemma computableInPolyTime_pow_fixed (K : ℕ) :
    ComputableInPolyTime unaryUnit unaryUnit (fun b ↦ b ^ K) := by
  induction K with
  | zero => exact computableInPolyTime_const unaryUnit unaryUnit 1
  | succ K ih =>
    exact ((ih.prodMk (computableInPolyTime_id unaryUnit)).comp
      computableInPolyTime_mul_unary).of_eq fun b ↦ (pow_succ b K).symm

private lemma computableInPolyTime_polyEval_unary' (p : Polynomial ℕ) :
    ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    exact ((hp₁.prodMk hp₂).comp computableInPolyTime_add_unary).of_eq fun _ ↦
      Polynomial.eval_add.symm
  | monomial m c =>
    exact (((computableInPolyTime_const unaryUnit unaryUnit c).prodMk
      (computableInPolyTime_pow_fixed m)).comp computableInPolyTime_mul_unary).of_eq fun _ ↦
      Polynomial.eval_monomial.symm

/-- Mixed-radix candidate generator decoding `idx < (2 * R + 1) ^ K` into a list of `k` integers in
`[-R, R]`. -/
def gridCandidateList (K R k idx : ℕ) : List ℤ :=
  let B := 2 * R + 1
  (List.range k).map fun j ↦ (((idx / powCap K B j) % B : ℕ) : ℤ) - (R : ℤ)

private def encodeDigits (B : ℕ) : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, d => d 0 + B * encodeDigits B m (fun j ↦ d j.succ)

private lemma encodeDigits_lt {B : ℕ} (hB : 0 < B) :
    ∀ {m : ℕ} (d : Fin m → ℕ), (∀ j, d j < B) → encodeDigits B m d < B ^ m
  | 0, _, _ => by simp [encodeDigits]
  | m + 1, d, hd => by
    simp only [encodeDigits, pow_succ']
    have ih := encodeDigits_lt hB (fun j ↦ d j.succ) (fun j ↦ hd j.succ)
    have h0 := hd 0
    have h1 : encodeDigits B m (fun j ↦ d j.succ) + 1 ≤ B ^ m := ih
    calc d 0 + B * encodeDigits B m (fun j ↦ d j.succ)
        < B + B * encodeDigits B m (fun j ↦ d j.succ) := by omega
      _ = B * (encodeDigits B m (fun j ↦ d j.succ) + 1) := by ring
      _ ≤ B * B ^ m := Nat.mul_le_mul_left B h1

private lemma encodeDigits_digit {B : ℕ} (hB : 0 < B) :
    ∀ {m : ℕ} (d : Fin m → ℕ), (∀ j, d j < B) → ∀ j : Fin m,
      (encodeDigits B m d / B ^ j.1) % B = d j
  | 0, _, _, j => j.elim0
  | m + 1, d, hd, j => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, encodeDigits]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0)]
    · simp only [Fin.val_succ, pow_succ', encodeDigits]
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hd 0), zero_add]
      exact encodeDigits_digit hB (fun r ↦ d r.succ) (fun r ↦ hd r.succ) j'

private lemma exists_idx_gridCandidateList_eq {K R k : ℕ} (hk : k ≤ K) (x : Fin k → ℤ)
    (hx : ∀ j : Fin k, (x j).natAbs ≤ R) :
    ∃ idx < (2 * R + 1) ^ K, gridCandidateList K R k idx = List.ofFn x := by
  let B := 2 * R + 1
  have hB : 0 < B := by omega
  let d : Fin k → ℕ := fun j ↦ (x j + (R : ℤ)).toNat
  have hd_lt : ∀ j : Fin k, d j < B := fun j ↦ by
    have := hx j; dsimp only [d, B]; omega
  let idx := encodeDigits B k d
  have hidx_lt : idx < B ^ K :=
    (encodeDigits_lt hB d hd_lt).trans_le (Nat.pow_le_pow_right hB hk)
  refine ⟨idx, hidx_lt, List.ext_getElem (by simp [gridCandidateList]) fun j hj1 hj2 ↦ ?_⟩
  simp only [gridCandidateList, List.length_map, List.length_range] at hj1
  simp only [gridCandidateList, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hjK : j ≤ K := by omega
  rw [powCap_eq_pow hjK]
  have hdig := encodeDigits_digit hB d hd_lt ⟨j, hj1⟩
  dsimp only [idx, B] at hdig ⊢
  rw [hdig]
  have := hx ⟨j, hj1⟩
  dsimp only [d]
  omega

/-- Deterministic bounded-box solver (`\label{pr:complexity}` &
`\label{co:bounded-Semenov-polynomial-time}`): for a fixed variable cap `K` and polynomial search
radius `pRad`, enumerates all `(2 * R + 1)^K` exponent tuples in `[-R, R]^k` (`R = pRad(L)`) and
invokes `checkExpSystemSol`. -/
def decideBoundedBox (K : ℕ) (pRad : Polynomial ℕ) (inp : RawExpSystemInput) : Bool :=
  let xs := inp.toIntList
  let s := rawNumEqs xs
  if s = 0 then true
  else
    let k := min (rawNumVarsClamped xs) K
    let R := pRad.eval (encodeRawExpSystem inp).length
    let B := 2 * R + 1
    !((List.range (B ^ K)).all fun idx ↦ !checkExpSystemSol inp (gridCandidateList K R k idx))

/-- For every fixed `K : ℕ` and radius polynomial `pRad : Polynomial ℕ`, `decideBoundedBox K pRad`
runs in deterministic polynomial time (`ComputableInPolyTime`). -/
theorem computableInPolyTime_decideBoundedBox (K : ℕ) (pRad : Polynomial ℕ) :
    ComputableInPolyTime encodeRawExpSystem encodeBool (decideBoundedBox K pRad) := by
  let idB : List Bool → List Bool := id
  let enc := encodeRawExpSystem
  let encI := encodeProdList enc unaryUnit
  let encIJ := encodeProdList encI unaryUnit
  have hinp : ComputableInPolyTime enc enc id := computableInPolyTime_id enc
  have hraw : ComputableInPolyTime enc idB encodeRawExpSystem := by
    rcases computableInPolyTime_iff.mp hinp with ⟨M⟩
    exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩
  have htoInt : ComputableInPolyTime enc encodeBinaryIntList RawExpSystemInput.toIntList :=
    hraw.comp computableInPolyTime_decodeBinaryIntList |>.of_eq fun inp ↦ by
      simp [encodeRawExpSystem_def]
  have hs := htoInt.comp computableInPolyTime_rawNumEqs
  have hs0 := (hs.prodMk (computableInPolyTime_const enc unaryUnit 0)).comp
    computableInPolyTime_eq_unary
  have hkc := htoInt.comp computableInPolyTime_rawNumVarsClamped
  have hk_min : ComputableInPolyTime enc unaryUnit
      (fun inp ↦ min (rawNumVarsClamped inp.toIntList) K) :=
    ComputableInPolyTime.ite
      ((hkc.prodMk (computableInPolyTime_const enc unaryUnit K)).comp computableInPolyTime_le_unary)
      hkc (computableInPolyTime_const enc unaryUnit K) |>.of_eq fun inp ↦ by
        dsimp only [Function.comp_apply]
        by_cases h : rawNumVarsClamped inp.toIntList ≤ K
        · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left h]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
            Nat.min_eq_right (Nat.le_of_not_ge h)]
  have hL := hraw.comp (computableInPolyTime_length idB)
  have hR := hL.comp (computableInPolyTime_polyEval_unary' pRad)
  have hB := (((computableInPolyTime_const enc unaryUnit 2).prodMk hR).comp
    computableInPolyTime_mul_unary |>.prodMk (computableInPolyTime_const enc unaryUnit 1)).comp
    computableInPolyTime_add_unary
  have hBK := hB.comp (computableInPolyTime_pow_fixed K)
  have hfI : ComputableInPolyTime encI enc Prod.fst := computableInPolyTime_fst enc unaryUnit
  have hidxI : ComputableInPolyTime encI unaryUnit Prod.snd :=
    computableInPolyTime_snd enc unaryUnit
  have hfIJ : ComputableInPolyTime encIJ encI Prod.fst := computableInPolyTime_fst encI unaryUnit
  have hjIJ : ComputableInPolyTime encIJ unaryUnit Prod.snd :=
    computableInPolyTime_snd encI unaryUnit
  have hBIJ := (hfIJ.comp hfI).comp hB
  have hRIJ := (hfIJ.comp hfI).comp hR
  have hidxIJ := hfIJ.comp hidxI
  have hpowIJ := (hBIJ.prodMk hjIJ).comp (computableInPolyTime_powCap K)
  have hdigNat := (((hidxIJ.prodMk hpowIJ).comp computableInPolyTime_div_unary).prodMk hBIJ).comp
    computableInPolyTime_mod_unary
  have u2z : ∀ {γ γΓ : Type} {eγ : γ → List γΓ} {f : γ → ℕ},
      ComputableInPolyTime eγ unaryUnit f →
      ComputableInPolyTime eγ encodeBinaryInt (fun x ↦ (f x : ℤ)) := fun hf ↦
    (hf.comp computableInPolyTime_unaryUnit_to_binaryNat).comp computableInPolyTime_int_ofNat
  have hcoordIJ := ((u2z hdigNat).prodMk (u2z hRIJ)).comp computableInPolyTime_binaryInt_sub
  have hcandI : ComputableInPolyTime encI encodeBinaryIntList
      (fun p ↦ gridCandidateList K (pRad.eval (encodeRawExpSystem p.1).length)
        (min (rawNumVarsClamped p.1.toIntList) K) p.2) :=
    (computableInPolyTime_build_intList (hfI.comp hk_min) hcoordIJ).of_eq fun ⟨_, _⟩ ↦ rfl
  have hchkI := (hfI.prodMk hcandI).comp computableInPolyTime_checkExpSystemSol
  have hexists := (hBK.forall_lt hchkI.not).not
  exact (ComputableInPolyTime.ite hs0 (computableInPolyTime_const enc encodeBool true)
    hexists).of_eq fun inp ↦ by
      dsimp only [decideBoundedBox, Function.comp_apply, idB]
      by_cases h : rawNumEqs inp.toIntList = 0 <;> simp [h]

/-- Exactness of `decideBoundedBox K pRad` on any system `E : ExpSystem s k` (`k ≤ K`) whose
solvability is witnessed within radius `pRad((encodeRawExpSystem inp).length)`. -/
theorem decideBoundedBox_eq_true_iff_of_radius {K s k : ℕ} {pRad : Polynomial ℕ}
    {E : ExpSystem s k} {inp : RawExpSystemInput} (hk : k ≤ K) (henc : inp.Encodes E)
    (hRad : E.HasSolution → ∃ x : Fin k → ℤ, E.IsSolution x ∧
      ∀ j : Fin k, (x j).natAbs ≤ pRad.eval (encodeRawExpSystem inp).length) :
    decideBoundedBox K pRad inp = true ↔ E.HasSolution := by
  dsimp only [decideBoundedBox]
  rw [rawNumEqs_eq_of_encodes henc]
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp only [↓reduceIte, true_iff]
    exact ⟨fun _ ↦ 0, fun i ↦ i.elim0⟩
  · have hs_ne : s ≠ 0 := hs_pos.ne'
    have hk_eq : min (rawNumVarsClamped inp.toIntList) K = k := by
      rw [rawNumVarsClamped_eq_of_encodes henc hs_pos, Nat.min_eq_left hk]
    simp only [hs_ne, ↓reduceIte, hk_eq, Bool.not_eq_true', List.all_eq_false, List.mem_range,
      Bool.not_eq_false]
    constructor
    · rintro ⟨idx, _, hchk⟩
      have hsol := (checkExpSystemSol_eq_true_iff_list henc _).mp hchk
      exact ⟨_, hsol.2⟩
    · intro hHas
      obtain ⟨x, hx, hbd⟩ := hRad hHas
      obtain ⟨idx, hidx_lt, hcand⟩ := exists_idx_gridCandidateList_eq hk x hbd
      exact ⟨idx, hidx_lt, hcand.symm ▸ (checkExpSystemSol_eq_true_iff henc x).mpr hx⟩

/-- **Proposition 7.1 & Corollary 7.2(a) (`\label{pr:complexity}`,
`\label{co:bounded-Semenov-polynomial-time}`, Pure Non-ROU Systems)**: for every fixed variable
bound `K : ℕ`, there exist a deterministic polynomial time bound `qTime : Polynomial ℕ` and an
algorithm `decideAlg : RawExpSystemInput → Bool` running in time `qTime` (`ComputableInTime`) such
that `decideAlg inp = true ↔ E.HasSolution` for *every* pure non-root-of-unity system
`E : ExpSystem s k` (`k ≤ K`, arbitrary unbounded equation count `s`, homogeneous or not) and valid
encoding `inp.Encodes E`. -/
theorem exists_polyTime_decide_pureNonROU_boundedVar (K : ℕ) :
    ∃ (qTime : Polynomial ℕ) (decideAlg : RawExpSystemInput → Bool),
      ComputableInTime encodeRawExpSystem encodeBool (fun n ↦ qTime.eval n) decideAlg ∧
      ∀ {s k : ℕ} (E : ExpSystem s k) (inp : RawExpSystemInput),
        k ≤ K → E.IsPureNonROU → inp.Encodes E → (decideAlg inp = true ↔ E.HasSolution) := by
  obtain ⟨C₀, _, hspan⟩ := maxSpanSys_le_poly_uniformSize
  let c₀ := Nat.ceil C₀ + 1
  let pRad : Polynomial ℕ :=
    Polynomial.C 1 + Polynomial.C c₀ * (Polynomial.C 2 * (Polynomial.X + Polynomial.C 1)) ^ 10
  obtain ⟨qTime, hTime⟩ :=
    computableInPolyTime_iff_exists_poly.mp (computableInPolyTime_decideBoundedBox K pRad)
  refine ⟨qTime, decideBoundedBox K pRad, hTime, fun {s k} E inp hk hPure henc ↦ ?_⟩
  refine decideBoundedBox_eq_true_iff_of_radius hk henc fun hHas ↦ ?_
  have hSplit : E.homogenize.IsSplitROU s :=
    ⟨le_rfl, fun i _ ↦ hPure i, fun i hi ↦ absurd i.2 (not_lt.mpr hi)⟩
  obtain ⟨y, hy_sol, hy_bd⟩ := exists_bounded_solution_of_isSplitROU
    E.homogenize_isHomogeneous hSplit (E.homogenize_hasSolution_iff.mp hHas)
  refine ⟨fun j ↦ y j.succ - y 0, dehomogenize_isSolution hy_sol, fun j ↦ ?_⟩
  set L := (encodeRawExpSystem inp).length
  have hU_L : uniformSize E ≤ (L : ℝ) := uniformSize_le_length_encodeRawExpSystem henc
  have hU_hom : uniformSize E.homogenize ≤ 2 * (L : ℝ) := by
    rw [uniformSize_homogenize]
    have hle : ∑ i : Fin s, (E.baseDeg i : ℝ) ≤ ∑ i : Fin s, basePolyBitSize (E.base i) :=
      Finset.sum_le_sum fun i _ ↦ (natDegree_lt_basePolyBitSize (E.base i)).le
    linarith [uniformSize_def E, zero_le_fixedBaseSize E]
  have hsub_hom : (E.homogenize.nonROUSubsystem s).IsHomogeneous := fun r ↦
    E.homogenize_isHomogeneous ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right s s)⟩
  have hsub_pure : (E.homogenize.nonROUSubsystem s).IsPureNonROU := fun r ↦
    hPure ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right s s)⟩
  have hsp := hspan (E.homogenize.nonROUSubsystem s) hsub_hom hsub_pure
  have hsub_U : uniformSize (E.homogenize.nonROUSubsystem s) + 1 ≤ ((2 * (L + 1) : ℕ) : ℝ) := by
    have := uniformSize_nonROUSubsystem_le' E.homogenize s
    push_cast; linarith
  have hsub_nn : 0 ≤ uniformSize (E.homogenize.nonROUSubsystem s) + 1 := by
    linarith [zero_le_uniformSize (E.homogenize.nonROUSubsystem s)]
  have hc₀_le : C₀ ≤ (c₀ : ℝ) := by dsimp only [c₀]; push_cast; linarith [Nat.le_ceil C₀]
  have hM_le : maxSpanSys (E.homogenize.nonROUSubsystem s) ≤ c₀ * (2 * (L + 1)) ^ 10 := by
    have hR : (maxSpanSys (E.homogenize.nonROUSubsystem s) : ℝ) ≤
        ((c₀ * (2 * (L + 1)) ^ 10 : ℕ) : ℝ) := by
      calc (maxSpanSys (E.homogenize.nonROUSubsystem s) : ℝ)
          ≤ C₀ * (uniformSize (E.homogenize.nonROUSubsystem s) + 1) ^ 10 := hsp
        _ ≤ (c₀ : ℝ) * ((2 * (L + 1) : ℕ) : ℝ) ^ 10 :=
            mul_le_mul hc₀_le (pow_le_pow_left₀ hsub_nn hsub_U 10) (by positivity) (by positivity)
        _ = _ := by push_cast; rfl
    exact_mod_cast hR
  have hN1 : rouOrderLcm E.homogenize s = 1 := rouOrderLcm_eq_one_of_le _ le_rfl
  obtain ⟨hyj0, hyjB⟩ := hy_bd j.succ
  obtain ⟨hy00, hy0B⟩ := hy_bd 0
  rw [hN1] at hyjB hy0B
  have habs_lt : (y j.succ - y 0).natAbs < 1 + maxSpanSys (E.homogenize.nonROUSubsystem s) := by
    omega
  simp only [pRad, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

/-- **Proposition 7.1 & Corollary 7.2(b) (`\label{pr:complexity}`,
`\label{co:bounded-Semenov-polynomial-time}`, Bounded ROU Equation Count)**: for every fixed
variable bound `K : ℕ` and root-of-unity equation cap `R : ℕ` (which in particular covers all
systems with `s ≤ R`, such as single equations `s = 1`), there exist a polynomial `qTime` and an
algorithm `decideAlg : RawExpSystemInput → Bool` running in time `qTime` (`ComputableInTime`) that
decides solvability for every `E : ExpSystem s k` (`k ≤ K`, homogeneous or not) having at most `R`
root-of-unity bases (and arbitrarily many non-root-of-unity bases). -/
theorem exists_polyTime_decide_boundedROU_boundedVar (K R : ℕ) :
    ∃ (qTime : Polynomial ℕ) (decideAlg : RawExpSystemInput → Bool),
      ComputableInTime encodeRawExpSystem encodeBool (fun n ↦ qTime.eval n) decideAlg ∧
      ∀ {s k : ℕ} (E : ExpSystem s k) (inp : RawExpSystemInput),
        k ≤ K →
        (∀ S : Finset (Fin s), (∀ i ∈ S, IsOfFinOrder (E.base i)) → S.card ≤ R) →
        inp.Encodes E → (decideAlg inp = true ↔ E.HasSolution) := by
  obtain ⟨C₀, _, hspan⟩ := maxSpanSys_le_poly_uniformSize
  let c₀ := Nat.ceil C₀ + 1
  let pRad : Polynomial ℕ :=
    (Polynomial.C 2 * (Polynomial.C 2 * (Polynomial.X + Polynomial.C 1)) ^ 2) ^ R +
      Polynomial.C c₀ * (Polynomial.C 2 * (Polynomial.X + Polynomial.C 1)) ^ 10
  obtain ⟨qTime, hTime⟩ :=
    computableInPolyTime_iff_exists_poly.mp (computableInPolyTime_decideBoundedBox K pRad)
  refine ⟨qTime, decideBoundedBox K pRad, hTime, fun {s k} E inp hk hROU_cap henc ↦ ?_⟩
  refine decideBoundedBox_eq_true_iff_of_radius hk henc fun hHas ↦ ?_
  obtain ⟨t, σ, hSplit⟩ := exists_perm_isSplitROU E.homogenize
  let E' := E.homogenize.reindexEqs σ
  have hE'_hom : E'.IsHomogeneous := fun i ↦ E.homogenize_isHomogeneous (σ i)
  have hE'_has : E'.HasSolution := by
    obtain ⟨y, hy⟩ := E.homogenize_hasSolution_iff.mp hHas
    exact ⟨y, (E.homogenize.reindexEqs_isSolution_iff σ y).mpr hy⟩
  obtain ⟨y, hy_sol, hy_bd⟩ := exists_bounded_solution_of_isSplitROU hE'_hom hSplit hE'_has
  refine ⟨fun j ↦ y j.succ - y 0,
    dehomogenize_isSolution ((E.homogenize.reindexEqs_isSolution_iff σ y).mp hy_sol), fun j ↦ ?_⟩
  set L := (encodeRawExpSystem inp).length
  have hU_L : uniformSize E ≤ (L : ℝ) := uniformSize_le_length_encodeRawExpSystem henc
  have hU_E' : uniformSize E' ≤ 2 * (L : ℝ) := by
    rw [uniformSize_reindexEqs, uniformSize_homogenize]
    have hle : ∑ i : Fin s, (E.baseDeg i : ℝ) ≤ ∑ i : Fin s, basePolyBitSize (E.base i) :=
      Finset.sum_le_sum fun i _ ↦ (natDegree_lt_basePolyBitSize (E.base i)).le
    linarith [uniformSize_def E, zero_le_fixedBaseSize E]
  have hst_le : s - t ≤ R := by
    classical
    let S_idx := (Finset.univ : Finset (Fin s)).filter fun i : Fin s ↦ t ≤ i.1
    have hcard : S_idx.card = s - t := by
      have hbij : S_idx = (Finset.Ico t s).attach.image
          (fun x ↦ (⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ : Fin s)) := by
        ext i; simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
        exact ⟨fun h ↦ ⟨i.1, ⟨h, i.2⟩, Fin.ext rfl⟩,
          fun ⟨a, ⟨ha1, _⟩, heq⟩ ↦ by subst heq; exact ha1⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Nat.card_Ico]
    have himg : (S_idx.image σ).card = S_idx.card := Finset.card_image_of_injective _ σ.injective
    rw [← hcard, ← himg]
    refine hROU_cap (S_idx.image σ) fun i hi ↦ ?_
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
    exact hSplit.2.2 r (Finset.mem_filter.mp hr).2
  have hN_le : rouOrderLcm E' t ≤ (2 * (2 * (L + 1)) ^ 2) ^ R := by
    have hb1 : 1 ≤ 2 * (2 * (L + 1)) ^ 2 := Nat.succ_le_of_lt (by positivity)
    by_cases hts : t < s
    · have hlt := rouOrderLcm_lt_exp_uniformSize hts hSplit.2.2
      have hU_nn := zero_le_uniformSize E'
      have hU_le2 : uniformSize E' ≤ ((2 * (L + 1) : ℕ) : ℝ) := by push_cast; linarith
      have hpow_le : (2 : ℝ) ^ (s - t) * uniformSize E' ^ (2 * (s - t)) ≤
          (((2 * (2 * (L + 1)) ^ 2) ^ (s - t) : ℕ) : ℝ) := by
        calc (2 : ℝ) ^ (s - t) * uniformSize E' ^ (2 * (s - t))
            ≤ (2 : ℝ) ^ (s - t) * (((2 * (L + 1) : ℕ) : ℝ) ^ 2) ^ (s - t) := by
              rw [← pow_mul]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU_nn hU_le2 _) (by positivity)
          _ = (((2 * (2 * (L + 1)) ^ 2) ^ (s - t) : ℕ) : ℝ) := by
              rw [← mul_pow]; push_cast; rfl
      have hN_st : rouOrderLcm E' t ≤ (2 * (2 * (L + 1)) ^ 2) ^ (s - t) := by
        exact_mod_cast (hlt.trans_le hpow_le).le
      exact hN_st.trans (Nat.pow_le_pow_right hb1 hst_le)
    · rw [rouOrderLcm_eq_one_of_le E' (not_lt.mp hts)]
      exact Nat.one_le_pow R _ hb1
  have hsub_hom : (E'.nonROUSubsystem t).IsHomogeneous := fun r ↦
    hE'_hom ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩
  have hsub_pure : (E'.nonROUSubsystem t).IsPureNonROU := fun r ↦
    hSplit.2.1 ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩
      (lt_of_lt_of_le r.2 (Nat.min_le_left t s))
  have hsp := hspan (E'.nonROUSubsystem t) hsub_hom hsub_pure
  have hsub_U : uniformSize (E'.nonROUSubsystem t) + 1 ≤ ((2 * (L + 1) : ℕ) : ℝ) := by
    have := uniformSize_nonROUSubsystem_le' E' t
    push_cast; linarith
  have hsub_nn : 0 ≤ uniformSize (E'.nonROUSubsystem t) + 1 := by
    linarith [zero_le_uniformSize (E'.nonROUSubsystem t)]
  have hc₀_le : C₀ ≤ (c₀ : ℝ) := by dsimp only [c₀]; push_cast; linarith [Nat.le_ceil C₀]
  have hM_le : maxSpanSys (E'.nonROUSubsystem t) ≤ c₀ * (2 * (L + 1)) ^ 10 := by
    have hR' : (maxSpanSys (E'.nonROUSubsystem t) : ℝ) ≤
        ((c₀ * (2 * (L + 1)) ^ 10 : ℕ) : ℝ) := by
      calc (maxSpanSys (E'.nonROUSubsystem t) : ℝ)
          ≤ C₀ * (uniformSize (E'.nonROUSubsystem t) + 1) ^ 10 := hsp
        _ ≤ (c₀ : ℝ) * ((2 * (L + 1) : ℕ) : ℝ) ^ 10 :=
            mul_le_mul hc₀_le (pow_le_pow_left₀ hsub_nn hsub_U 10) (by positivity) (by positivity)
        _ = _ := by push_cast; rfl
    exact_mod_cast hR'
  obtain ⟨hyj0, hyjB⟩ := hy_bd j.succ
  obtain ⟨hy00, hy0B⟩ := hy_bd 0
  have habs_lt : (y j.succ - y 0).natAbs <
      rouOrderLcm E' t + maxSpanSys (E'.nonROUSubsystem t) := by omega
  simp only [pRad, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

/-- The fixed-base bounded-variable Diophantine language (`k ≤ K`, arbitrary bases `baseVec` in
`ℚ̄ \ {0, 1}`, homogeneous or non-homogeneous) over arbitrary bitstrings `Set (List Bool)`. -/
@[expose] def fixedBaseBoundedVarLanguage {s : ℕ} (baseVec : Fin s → AlgebraicClosure ℚ)
    (K : ℕ) : Set (List Bool) :=
  {bs | ∃ (k : ℕ) (E : ExpSystem s k) (inp : RawExpSystemInput),
    k ≤ K ∧ E.base = baseVec ∧ inp.Encodes E ∧ encodeRawExpSystem inp = bs ∧ E.HasSolution}

/-- **Corollary 7.2 (`\label{co:bounded-Semenov-polynomial-time}`, Fixed-Base `InP` Language,
Zero Megatheorems)**: for *every* `s : ℕ`, *every* tuple of bases
`baseVec : Fin s → AlgebraicClosure ℚ` avoiding `0` and `1` (roots of unity and non-roots of unity
alike), and *every* variable cap `K : ℕ`, `fixedBaseBoundedVarLanguage baseVec K` belongs to
`InP (id : List Bool → List Bool)` under standard Lean axioms alone. -/
theorem fixedBaseBoundedVarLanguage_inP {s : ℕ} (baseVec : Fin s → AlgebraicClosure ℚ)
    (hb0 : ∀ i, baseVec i ≠ 0) (hb1 : ∀ i, baseVec i ≠ 1) (K : ℕ) :
    InP (id : List Bool → List Bool) (fixedBaseBoundedVarLanguage baseVec K) := by
  obtain ⟨_, decideAlg, hTime, hExact⟩ := exists_polyTime_decide_boundedROU_boundedVar K s
  have hAlg : ComputableInPolyTime encodeRawExpSystem encodeBool decideAlg :=
    computableInPolyTime_iff_exists_poly.mpr ⟨_, hTime⟩
  have hcand : ComputableInPolyTime encodeBinaryIntList encodeRawExpSystem candRawInput := by
    rcases computableInPolyTime_iff.mp computableInPolyTime_encode_candRawInput with ⟨M⟩
    exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩
  let d : List Bool → Bool := fun bs ↦
    let xs := decodeBinaryIntList bs
    isWellFormedFixedBaseBytes baseVec bs && decide ((xs.getD 1 0).toNat ≤ K) &&
      decideAlg (candRawInput xs)
  have hd : ComputableInPolyTime (id : List Bool → List Bool) encodeBool d := by
    have hwf := computableInPolyTime_isWellFormedFixedBaseBytes baseVec
    have hxs := computableInPolyTime_decodeBinaryIntList
    have hx1 := ((hxs.prodMk (computableInPolyTime_const (id : List Bool → List Bool)
      unaryUnit 1)).comp computableInPolyTime_binaryIntList_getD)
    have hkLe : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
        (fun bs ↦ decide ((decodeBinaryIntList bs).getD 1 0 < ((K + 1 : ℕ) : ℤ))) :=
      (hx1.prodMk (computableInPolyTime_const (id : List Bool → List Bool)
        encodeBinaryInt ((K + 1 : ℕ) : ℤ))).comp computableInPolyTime_binaryInt_lt
    have htoNat_iff : ∀ z : ℤ, decide (z.toNat ≤ K) = decide (z < ((K + 1 : ℕ) : ℤ)) := fun z ↦ by
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega
    exact ((hwf.and (hkLe.of_eq fun bs ↦ (htoNat_iff _).symm)).and
      ((hxs.comp hcand).comp hAlg)).of_eq fun _ ↦ rfl
  refine inP_iff.mpr ⟨d, fun bs ↦ ⟨?_, ?_⟩, hd⟩
  · rintro ⟨k, E, inp, hk, hbase, henc, rfl, hHas⟩
    dsimp only [d]
    have hwf : isWellFormedFixedBaseBytes baseVec (encodeRawExpSystem inp) = true :=
      (isWellFormedFixedBaseBytes_eq_true_iff baseVec hb0 hb1 _).mpr ⟨k, E, inp, hbase, henc, rfl⟩
    have hdec : decodeBinaryIntList (encodeRawExpSystem inp) = inp.toIntList := by
      simp [encodeRawExpSystem_def]
    have hx1 : inp.toIntList.getD 1 0 = (k : ℤ) := by rcases henc with ⟨_, rfl, _, _, _⟩; rfl
    rw [hwf, Bool.true_and, hdec, hx1, Int.toNat_natCast, candRawInput_eq_of_encodes henc,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hk, (hExact E inp hk (fun S _ ↦ (Finset.card_le_univ S).trans_eq (Fintype.card_fin s))
      henc).mpr hHas⟩
  · intro hd_true
    dsimp only [d] at hd_true
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd_true
    obtain ⟨⟨hwf, hk_raw⟩, hdecAlg⟩ := hd_true
    obtain ⟨k, E, inp, hbase, henc, rfl⟩ :=
      (isWellFormedFixedBaseBytes_eq_true_iff baseVec hb0 hb1 bs).mp hwf
    have hdec : decodeBinaryIntList (encodeRawExpSystem inp) = inp.toIntList := by
      simp [encodeRawExpSystem_def]
    have hx1 : inp.toIntList.getD 1 0 = (k : ℤ) := by rcases henc with ⟨_, rfl, _, _, _⟩; rfl
    rw [hdec, hx1, Int.toNat_natCast] at hk_raw
    rw [hdec, candRawInput_eq_of_encodes henc] at hdecAlg
    have hHas := (hExact E inp hk_raw
      (fun S _ ↦ (Finset.card_le_univ S).trans_eq (Fintype.card_fin s)) henc).mp hdecAlg
    exact ⟨k, E, inp, hk_raw, hbase, henc, rfl, hHas⟩

end Papers.arxiv_2210_00086

end
