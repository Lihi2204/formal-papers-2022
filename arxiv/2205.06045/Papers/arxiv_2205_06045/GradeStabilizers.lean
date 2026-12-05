module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. R. Filimoshina, D. S. Shirokov, "On
   generalization of Lipschitz groups and spin groups", arXiv:2205.06045,
   https://arxiv.org/abs/2205.06045, DOI: https://doi.org/10.1002/mma.8530. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06045.GeneralizedSpin

import Papers.arxiv_2205_06045.QuaternionStabilizers
import TauCeti.LinearAlgebra.CliffordAlgebra.Center
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Action
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis

/-!
# Grade Stabilizer Subgroups `Γ^k` and `Γ̌^k`

This module formalizes Section 6 of `arXiv:2205.06045`, establishing the inclusions and
characterizations of the grade stabilizer subgroups `Γ^k = gammaAdj Q (gradeSubmodule Q k)` and
`Γ̌^k = gammaCheck Q (gradeSubmodule Q k)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_06045.gammaCheck_gradeSubmodule_le_qPlusMinus_of_odd`,
  `gammaCheck_gradeSubmodule_le_qPlusMinus_of_mod_four_ne_zero`, and
  `gammaCheck_gradeSubmodule_le_qPrime_of_even`: Lemma 6.1 inclusions into `Q^±` and `Q'`.
* `not_gammaCheck_gradeSubmodule_le_qPlusMinus_of_even_of_mod_four_eq_zero` and
  `exists_mem_gammaCheck_gradeTwo_notMem_qPlusMinus_realCliffordForm_four`
  (in `Papers.arxiv_2205_06045`): Remark 6.2.
* `Papers.arxiv_2205_06045.gammaCheck_gradeSubmodule_le_pPlusMinus`: Lemma 6.3 (`Γ̌^k ≤ P^±`).
* `Papers.arxiv_2205_06045.gammaCheck_gradeSubmodule_eq_pPlusMinus_inf_gammaAdj`,
  `gammaCheck_gradeSubmodule_le_gammaAdj`, `gammaAdj_gradeSubmodule_le_pGroup`,
  `gammaAdj_gradeSubmodule_eq_centerUnits_sup_gammaCheck`, and
  `gammaCheck_gradeSubmodule_eq_gammaAdj_of_even`: equivalent definition and `Γ^k = Z^× Γ̌^k`.
* `Papers.arxiv_2205_06045.gammaAdj_gradeSubmodule_one_le`,
  `lipschitzGroup_le_gammaCheck_gradeSubmodule`, `gammaCheck_gradeSubmodule_one_le`,
  `iInf_gammaCheck_gradeSubmodule`, `iInf_gammaCheck_gradeSubmodule_eq_lipschitzGroup`, and
  `gammaCheck_gradeSubmodule_one_eq_pPlusMinus_inf_iInf_gammaAdj`: Lemma 6.4.
* `Papers.arxiv_2205_06045.gammaAdj_gradeSubmodule_one_eq_qGroup_of_finrank_le_five`,
  `gammaAdj_gradeSubmodule_one_lt_qGroup_of_six_le`,
  `gammaAdj_gradeSubmodule_one_ne_qGroup_of_six_le`,
  `gammaCheck_gradeSubmodule_one_eq_qPlusMinus_of_finrank_le_five`,
  `gammaCheck_gradeSubmodule_one_lt_qPlusMinus_of_six_le`,
  `gammaCheck_gradeSubmodule_one_ne_qPlusMinus_of_six_le`: Lemma 6.5.
* `Papers.arxiv_2205_06045.gammaAdj_gradeSubmodule_sub` and
  `gammaCheck_gradeSubmodule_sub`: Lemma 6.6 duality `Γ^k = Γ^{n-k}` and `Γ̌^k = Γ̌^{n-k}`.

## Source correspondence

Corresponds to Section 6 (`\label{sectiongk'}`, `L982–1161`) of `arXiv:2205.06045`
(`wileyNJD-Doc.tex`).
-/

public section

namespace Papers.arxiv_2205_06045

open CliffordAlgebra Module TauCeti
open scoped symmDiff

section Helpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma mem_foldr_symmDiff_iff {α : Type*} [DecidableEq α] (l : List (Finset α)) (i : α) :
    i ∈ l.foldr symmDiff ∅ ↔ Odd (l.countP (fun s ↦ decide (i ∈ s))) := by
  induction l with
  | nil => simp
  | cons s t ih =>
    simp only [List.foldr_cons, Finset.mem_symmDiff, List.countP_cons, ih]
    by_cases hi : i ∈ s
    · simp [hi, Nat.odd_add_one]
    · simp [hi]

private lemma exists_ne_zero_smul_basis_foldr_symmDiff {Q : QuadraticForm K V} [Invertible (2 : K)]
    {n : ℕ} {b : Module.Basis (Fin n) K V} (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (haniso : ∀ i, Q (b i) ≠ 0) (l : List (Finset (Fin n))) :
    ∃ c : K, c ≠ 0 ∧ (l.map (basis Q b)).prod = c • basis Q b (l.foldr symmDiff ∅) := by
  induction l with
  | nil =>
    refine ⟨1, one_ne_zero, ?_⟩
    simp only [List.map_nil, List.prod_nil, List.foldr_nil]
    rw [basis_empty, one_smul]
  | cons s t ih =>
    obtain ⟨c, hc, hprod⟩ := ih
    refine ⟨c * ((-1 : K) ^ (∑ i ∈ s, ((t.foldr symmDiff ∅).filter (· < i)).card) *
      ∏ i ∈ s ∩ t.foldr symmDiff ∅, Q (b i)), ?_, ?_⟩
    · exact mul_ne_zero hc (mul_ne_zero (by simp)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ haniso i))
    · simp only [List.map_cons, List.prod_cons, List.foldr_cons, hprod, Algebra.mul_smul_comm,
        basis_mul_basis hb, smul_smul]

private lemma countP_map_toList_erase {n : ℕ} (A S : Finset (Fin n)) (i : Fin n) :
    (A.toList.map (fun x ↦ S.erase x)).countP (fun s ↦ decide (i ∈ s)) =
      (A.filter (fun x ↦ i ∈ S.erase x)).card := by
  rw [List.countP_map, List.countP_eq_length_filter]
  have hnd : (A.toList.filter ((fun s ↦ decide (i ∈ s)) ∘ fun x ↦ S.erase x)).Nodup :=
    A.nodup_toList.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp

private lemma exists_odd_list_gradeSubmodule_prod_eq_smul_ι {Q : QuadraticForm K V}
    [Invertible (2 : K)] {n : ℕ} {b : Module.Basis (Fin n) K V}
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) (haniso : ∀ i, Q (b i) ≠ 0) {k : ℕ}
    (hk : Odd k) (hkn : k < n) (a : Fin n) :
    ∃ l : List (CliffordAlgebra Q), Odd l.length ∧
      (∀ U ∈ l, U ∈ gradeSubmodule Q k) ∧
      ∃ c : K, c ≠ 0 ∧ l.prod = c • ι Q (b a) := by
  have hcard : k ≤ (Finset.univ.erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcard
  have haA : a ∉ A := fun ha ↦ (Finset.mem_erase.mp (hAsub ha)).1 rfl
  let S : Finset (Fin n) := insert a A
  have hScard : S.card = k + 1 := by rw [Finset.card_insert_of_notMem haA, hAcard]
  let ls : List (Finset (Fin n)) := A.toList.map (fun x ↦ S.erase x)
  obtain ⟨c, hc, hprod⟩ := exists_ne_zero_smul_basis_foldr_symmDiff hb haniso ls
  have hfold : ls.foldr symmDiff ∅ = {a} := by
    ext i
    rw [mem_foldr_symmDiff_iff, Finset.mem_singleton, countP_map_toList_erase]
    by_cases hia : i = a
    · subst hia
      have hfilt : A.filter (fun x ↦ i ∈ S.erase x) = A := by
        rw [Finset.filter_eq_self]
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h ↦ haA (h ▸ hx), Finset.mem_insert_self i A⟩
      rw [hfilt, hAcard]
      exact iff_of_true hk rfl
    · refine iff_of_false ?_ hia
      by_cases hiA : i ∈ A
      · have hfilt : A.filter (fun x ↦ i ∈ S.erase x) = A.erase i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, S, Finset.mem_insert,
            Or.inr hiA, and_true]
          exact ⟨fun ⟨hxA, hne⟩ ↦ ⟨hne.symm, hxA⟩, fun ⟨hne, hxA⟩ ↦ ⟨hxA, hne.symm⟩⟩
        rw [hfilt, Finset.card_erase_of_mem hiA, hAcard, ← Nat.not_even_iff_odd]
        push Not
        obtain ⟨m, hm⟩ := hk
        exact ⟨m, by omega⟩
      · have hfilt : A.filter (fun x ↦ i ∈ S.erase x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x _ hx
          rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hx) with rfl | h
          · exact hia rfl
          · exact hiA h
        rw [hfilt, Finset.card_empty]
        exact Nat.not_odd_zero
  refine ⟨ls.map (basis Q b), ?_, ?_, c, hc, ?_⟩
  · simp [ls, hAcard, hk]
  · intro U hU
    rw [List.mem_map] at hU
    obtain ⟨s, hs, rfl⟩ := hU
    rw [List.mem_map] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    have hxA : x ∈ A := Finset.mem_toList.mp hx
    have hcard_s : (S.erase x).card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hxA), hScard]
      omega
    simpa [hcard_s] using basis_mem_gradeSubmodule (Q := Q) b (S.erase x)
  · rw [hprod, hfold, basis_singleton]

private lemma exists_odd_list_gradeSubmodule_prod_eq_smul_one {Q : QuadraticForm K V}
    [Invertible (2 : K)] {n : ℕ} {b : Module.Basis (Fin n) K V}
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) (haniso : ∀ i, Q (b i) ≠ 0) {k : ℕ}
    (hk : Even k) (hkn : k < n) :
    ∃ l : List (CliffordAlgebra Q), Odd l.length ∧
      (∀ U ∈ l, U ∈ gradeSubmodule Q k) ∧
      ∃ c : K, c ≠ 0 ∧ l.prod = c • (1 : CliffordAlgebra Q) := by
  have hcard : k + 1 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hcard
  let ls : List (Finset (Fin n)) := S.toList.map (fun x ↦ S.erase x)
  obtain ⟨c, hc, hprod⟩ := exists_ne_zero_smul_basis_foldr_symmDiff hb haniso ls
  have hfold : ls.foldr symmDiff ∅ = ∅ := by
    ext i
    rw [mem_foldr_symmDiff_iff, countP_map_toList_erase]
    simp only [Finset.notMem_empty, iff_false]
    by_cases hiS : i ∈ S
    · have hfilt : S.filter (fun x ↦ i ∈ S.erase x) = S.erase i := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, hiS, and_true]
        exact ⟨fun ⟨hxS, hne⟩ ↦ ⟨hne.symm, hxS⟩, fun ⟨hne, hxS⟩ ↦ ⟨hxS, hne.symm⟩⟩
      rw [hfilt, Finset.card_erase_of_mem hiS, hScard, Nat.add_sub_cancel, ← Nat.not_even_iff_odd]
      exact not_not.mpr hk
    · have hfilt : S.filter (fun x ↦ i ∈ S.erase x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        exact hiS (Finset.mem_of_mem_erase hx)
      rw [hfilt, Finset.card_empty]
      exact Nat.not_odd_zero
  refine ⟨ls.map (basis Q b), ?_, ?_, c, hc, ?_⟩
  · simp only [List.length_map, ls, Finset.length_toList, hScard]
    obtain ⟨m, hm⟩ := hk
    exact ⟨m, by omega⟩
  · intro U hU
    rw [List.mem_map] at hU
    obtain ⟨s, hs, rfl⟩ := hU
    rw [List.mem_map] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    have hxS : x ∈ S := Finset.mem_toList.mp hx
    have hcard_s : (S.erase x).card = k := by
      rw [Finset.card_erase_of_mem hxS, hScard, Nat.add_sub_cancel]
    simpa [hcard_s] using basis_mem_gradeSubmodule (Q := Q) b (S.erase x)
  · rw [hprod, hfold, basis_empty]

private lemma exists_two_gradeSubmodule_mul_eq_smul_bivector {Q : QuadraticForm K V}
    [Invertible (2 : K)] {n : ℕ} {b : Module.Basis (Fin n) K V}
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) (haniso : ∀ i, Q (b i) ≠ 0) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) {i j : Fin n} (hij : i ≠ j) :
    ∃ u₁ u₂ : CliffordAlgebra Q, u₁ ∈ gradeSubmodule Q k ∧ u₂ ∈ gradeSubmodule Q k ∧
      ∃ c : K, c ≠ 0 ∧ u₁ * u₂ = c • (ι Q (b i) * ι Q (b j)) := by
  have hcard : k - 1 ≤ ((Finset.univ.erase i).erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcard
  have hiA : i ∉ A := fun hi ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hAsub hi))).1 rfl
  have hjA : j ∉ A := fun hj ↦ (Finset.mem_erase.mp (hAsub hj)).1 rfl
  let s₁ : Finset (Fin n) := insert i A
  let s₂ : Finset (Fin n) := insert j A
  have hs₁_card : s₁.card = k := by rw [Finset.card_insert_of_notMem hiA, hAcard]; omega
  have hs₂_card : s₂.card = k := by rw [Finset.card_insert_of_notMem hjA, hAcard]; omega
  have hsd : s₁ ∆ s₂ = ({i} : Finset (Fin n)) ∆ {j} := by
    ext x
    simp only [Finset.mem_symmDiff, s₁, s₂, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxA : x ∈ A
    · have hxi : x ≠ i := fun h ↦ hiA (h ▸ hxA)
      have hxj : x ≠ j := fun h ↦ hjA (h ▸ hxA)
      simp [hxA, hxi, hxj]
    · simp [hxA]
  refine ⟨basis Q b s₁, basis Q b s₂,
    hs₁_card ▸ basis_mem_gradeSubmodule (Q := Q) b s₁,
    hs₂_card ▸ basis_mem_gradeSubmodule (Q := Q) b s₂, ?_⟩
  have h1 := basis_mul_basis (Q := Q) hb s₁ s₂
  have h2 := basis_mul_basis (Q := Q) hb {i} {j}
  rw [basis_singleton, basis_singleton, ← hsd] at h2
  set c₁ : K := (-1 : K) ^ (∑ a ∈ s₁, (s₂.filter (· < a)).card) * ∏ a ∈ s₁ ∩ s₂, Q (b a)
  set c₂ : K := (-1 : K) ^ (∑ a ∈ ({i} : Finset (Fin n)),
    (({j} : Finset (Fin n)).filter (· < a)).card) * ∏ a ∈ ({i} : Finset (Fin n)) ∩ {j}, Q (b a)
  have hc₁ : c₁ ≠ 0 := mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.mpr fun a _ ↦ haniso a)
  have hc₂ : c₂ ≠ 0 := mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.mpr fun a _ ↦ haniso a)
  refine ⟨c₁ * c₂⁻¹, mul_ne_zero hc₁ (inv_ne_zero hc₂), ?_⟩
  rw [h1, h2, smul_smul, mul_assoc, inv_mul_cancel₀ hc₂, mul_one]

private lemma comm_list_ι_of_even_nodup {Q : QuadraticForm K V} {n : ℕ}
    {b : Module.Basis (Fin n) K V} {X : CliffordAlgebra Q}
    (hX : ∀ i j : Fin n, i ≠ j → X * (ι Q (b i) * ι Q (b j)) = (ι Q (b i) * ι Q (b j)) * X) :
    ∀ l : List (Fin n), Even l.length → l.Nodup →
      X * (l.map fun i ↦ ι Q (b i)).prod = (l.map fun i ↦ ι Q (b i)).prod * X
  | [], _, _ => by simp
  | [_], heven, _ => by simp at heven
  | i :: j :: t, heven, hnd => by
    have hij : i ≠ j := by
      have := (List.nodup_cons.mp hnd).1
      exact fun h ↦ this (h ▸ List.mem_cons_self)
    have ht_nd : t.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
    have ht_even : Even t.length := by
      simp only [List.length_cons] at heven
      obtain ⟨m, hm⟩ := heven
      exact ⟨m - 1, by omega⟩
    have ih := comm_list_ι_of_even_nodup hX t ht_even ht_nd
    simp only [List.map_cons, List.prod_cons]
    calc X * (ι Q (b i) * (ι Q (b j) * (t.map fun k ↦ ι Q (b k)).prod))
        = (X * (ι Q (b i) * ι Q (b j))) * (t.map fun k ↦ ι Q (b k)).prod := by
          simp only [mul_assoc]
      _ = ((ι Q (b i) * ι Q (b j)) * X) * (t.map fun k ↦ ι Q (b k)).prod := by rw [hX i j hij]
      _ = (ι Q (b i) * ι Q (b j)) * (X * (t.map fun k ↦ ι Q (b k)).prod) := by
          simp only [mul_assoc]
      _ = (ι Q (b i) * ι Q (b j)) * ((t.map fun k ↦ ι Q (b k)).prod * X) := by rw [ih]
      _ = ι Q (b i) * (ι Q (b j) * (t.map fun k ↦ ι Q (b k)).prod) * X := by
          simp only [mul_assoc]

private lemma comm_evenOdd_zero_of_comm_ortho_bivectors {Q : QuadraticForm K V} [Invertible (2 : K)]
    {n : ℕ} {b : Module.Basis (Fin n) K V} (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    {X : CliffordAlgebra Q}
    (hX : ∀ i j : Fin n, i ≠ j → X * (ι Q (b i) * ι Q (b j)) = (ι Q (b i) * ι Q (b j)) * X) :
    ∀ Y ∈ evenOdd Q 0, X * Y = Y * X := by
  let S : Submodule K (CliffordAlgebra Q) :=
    { carrier := {Y | X * Y = Y * X}
      add_mem' := fun {a c} ha hc ↦ by
        simp only [Set.mem_ofPred_eq] at ha hc ⊢
        rw [mul_add, add_mul, ha, hc]
      zero_mem' := by simp
      smul_mem' := fun r {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ha] }
  have hle : evenOdd Q 0 ≤ S := by
    rw [evenOdd_eq_iSup_gradeSubmodule Q 0]
    refine iSup_le fun ⟨k, hk⟩ ↦ ?_
    rw [gradeSubmodule_eq_span_basis Q b k, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    change X * basis Q b s.1 = basis Q b s.1 * X
    rw [basis_eq_prod_map_sort hb s.1, List.map_map]
    have hs_even : Even s.1.sort.length := by
      rw [Finset.length_sort, s.2, Nat.even_iff]
      have hval := congrArg ZMod.val hk
      rw [ZMod.val_natCast, ZMod.val_zero] at hval
      exact hval
    exact comm_list_ι_of_even_nodup hX s.1.sort hs_even (Finset.sort_nodup s.1 _)
  exact fun Y hY ↦ hle hY

private lemma involute_mul_ι_of_basis {Q : QuadraticForm K V} {n : ℕ}
    {b : Module.Basis (Fin n) K V} {X : CliffordAlgebra Q}
    (hX : ∀ a : Fin n, involute X * ι Q (b a) = ι Q (b a) * X) (v : V) :
    involute X * ι Q v = ι Q v * X := by
  have hv : v = ∑ a : Fin n, b.repr v a • b a := (b.sum_repr v).symm
  rw [hv, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hX a]

private lemma twisted_norm_comm_of_mem_gammaCheck_gradeSubmodule
    {Q : QuadraticForm K V} [FiniteDimensional K V] [Invertible (2 : K)] {k : ℕ}
    {T : (CliffordAlgebra Q)ˣ} (hT : T ∈ gammaCheck Q (gradeSubmodule Q k))
    {U : CliffordAlgebra Q} (hU : U ∈ gradeSubmodule Q k) :
    involute (reverse T.val * T.val) * U = U * (reverse T.val * T.val) ∧
      involute (star T.val * T.val) * U = U * (star T.val * T.val) := by
  have hTU : twistedAd Q T U ∈ gradeSubmodule Q k := mem_gammaCheck_iff.mp hT U hU
  have hrev_inv : reverse T.val * reverse T⁻¹.val = 1 := by
    rw [← reverse.map_mul, Units.inv_mul, reverse.map_one]
  have hstar_inv : star T.val * star T⁻¹.val = 1 := by
    rw [← star_mul, Units.inv_mul, star_one]
  have hstar_invol : involute (star T.val) = reverse T.val := by
    rw [star_def', involute_involute]
  have hrev_invol : involute (reverse T.val) = star T.val := (star_def' T.val).symm
  have h1 : involute (star T.val * T.val) * U = U * (star T.val * T.val) := by
    have hrev := reverse_eq_of_mem_gradeSubmodule hTU
    rw [twistedAd_apply, reverse.map_mul, reverse.map_mul, reverse_eq_of_mem_gradeSubmodule hU,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← star_def] at hrev
    have hcancel : involute T.val * U * T⁻¹.val = reverse T⁻¹.val * U * star T.val := by
      have h' := congrArg (((-1 : K) ^ (k.choose 2)) • ·) hrev.symm
      simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at h'
      rwa [← mul_assoc] at h'
    calc involute (star T.val * T.val) * U
        = reverse T.val * (involute T.val * U * T⁻¹.val) * T.val := by
          rw [map_mul, hstar_invol, mul_assoc, mul_assoc, mul_assoc, ← Units.val_mul,
            inv_mul_cancel, Units.val_one, mul_one, ← mul_assoc]
      _ = reverse T.val * (reverse T⁻¹.val * U * star T.val) * T.val := by rw [hcancel]
      _ = U * (star T.val * T.val) := by
          rw [← mul_assoc, ← mul_assoc, hrev_inv, one_mul, mul_assoc]
  have h2 : involute (reverse T.val * T.val) * U = U * (reverse T.val * T.val) := by
    have hst := star_eq_of_mem_gradeSubmodule hTU
    have hstar_inv_T : star (involute T.val) = reverse T.val := by rw [star_def, involute_involute]
    rw [twistedAd_apply, star_mul, star_mul, star_eq_of_mem_gradeSubmodule hU,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hstar_inv_T] at hst
    have hcancel : involute T.val * U * T⁻¹.val = star T⁻¹.val * U * reverse T.val := by
      have h' := congrArg (((-1 : K) ^ ((k + 1).choose 2)) • ·) hst.symm
      simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at h'
      rwa [← mul_assoc] at h'
    calc involute (reverse T.val * T.val) * U
        = star T.val * (involute T.val * U * T⁻¹.val) * T.val := by
          rw [map_mul, hrev_invol, mul_assoc, mul_assoc, mul_assoc, ← Units.val_mul,
            inv_mul_cancel, Units.val_one, mul_one, ← mul_assoc]
      _ = star T.val * (star T⁻¹.val * U * reverse T.val) * T.val := by rw [hcancel]
      _ = U * (reverse T.val * T.val) := by
          rw [← mul_assoc, ← mul_assoc, hstar_inv, one_mul, mul_assoc]
  exact ⟨h2, h1⟩

private lemma involute_mul_inv_comm_of_mem_gammaAdj_gradeSubmodule
    {Q : QuadraticForm K V} [FiniteDimensional K V] [Invertible (2 : K)] {k : ℕ}
    {T : (CliffordAlgebra Q)ˣ} (hT : T ∈ gammaAdj Q (gradeSubmodule Q k))
    {U : CliffordAlgebra Q} (hU : U ∈ gradeSubmodule Q k) :
    (involute T.val * T⁻¹.val) * U = U * (involute T.val * T⁻¹.val) := by
  have hTi : T⁻¹ ∈ gammaAdj Q (gradeSubmodule Q k) := (gammaAdj Q _).inv_mem hT
  have hTU : ad Q T⁻¹ U ∈ gradeSubmodule Q k := mem_gammaAdj_iff.mp hTi U hU
  have hinv := involute_eq_of_mem_gradeSubmodule hTU
  rw [ad_apply, inv_inv, map_mul, map_mul, involute_eq_of_mem_gradeSubmodule hU,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at hinv
  have hcancel : T⁻¹.val * U * T.val = involute T⁻¹.val * U * involute T.val := by
    have h' := congrArg (((-1 : K) ^ k) • ·) hinv.symm
    simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at h'
    exact h'
  have hmul_inv : involute T.val * involute T⁻¹.val = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc (involute T.val * T⁻¹.val) * U
      = involute T.val * (T⁻¹.val * U * T.val) * T⁻¹.val := by
        rw [mul_assoc, mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          mul_one, ← mul_assoc]
    _ = involute T.val * (involute T⁻¹.val * U * involute T.val) * T⁻¹.val := by rw [hcancel]
    _ = U * (involute T.val * T⁻¹.val) := by
        rw [← mul_assoc, ← mul_assoc, hmul_inv, one_mul, mul_assoc]

private lemma gradePair_zero_top_inf_quatSubspace_zero_le_one
    {Q : QuadraticForm K V} [Invertible (2 : K)] {n : ℕ} (hn0 : n ≠ 0)
    (hmod : (n : ZMod 4) ≠ 0) {X : CliffordAlgebra Q}
    (hX : X ∈ gradePair Q 0 n) (hXq : X ∈ quatSubspace Q 0) :
    X ∈ (1 : Submodule K (CliffordAlgebra Q)) := by
  rw [mem_gradePair_iff, Submodule.mem_sup] at hX
  obtain ⟨x₀, hx₀, xₙ, hxₙ, rfl⟩ := hX
  have hproj_q : gradeProj Q n (x₀ + xₙ) ∈ quatSubspace Q 0 := by
    rw [mem_quatSubspace_zero_iff] at hXq ⊢
    exact ⟨by rw [involute_gradeProj, ← gradeProj_involute, hXq.1],
      by rw [reverse_gradeProj, ← gradeProj_reverse, hXq.2]⟩
  have hproj_n : gradeProj Q n (x₀ + xₙ) ∈ quatSubspace Q (n : ZMod 4) :=
    gradeSubmodule_le_quatSubspace Q n (gradeProj_mem Q n _)
  have hproj_zero : gradeProj Q n (x₀ + xₙ) = 0 := by
    have hmem : gradeProj Q n (x₀ + xₙ) ∈ quatSubspace Q (n : ZMod 4) ⊓ quatSubspace Q 0 :=
      ⟨hproj_n, hproj_q⟩
    rwa [quatSubspace_inf_eq_bot Q hmod, Submodule.mem_bot] at hmem
  rw [map_add, gradeProj_eq_zero_of_mem hn0 hx₀, zero_add, gradeProj_eq_self_of_mem hxₙ]
    at hproj_zero
  rw [hproj_zero, add_zero, ← gradeSubmodule_zero Q]
  exact hx₀

private lemma exists_scalar_quad_ne_zero [CharZero K] {a b : K} (ha : a ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ a - t ^ 2 * b ≠ 0 := by
  by_cases h1 : a - 1 ^ 2 * b ≠ 0
  · exact ⟨1, one_ne_zero, h1⟩
  · push Not at h1
    refine ⟨2, two_ne_zero, fun h2 ↦ ha ?_⟩
    have hb0 : b = 0 := (mul_eq_zero.mp (show (3 : K) * b = 0 by
      linear_combination h1 - h2)).resolve_left (by norm_num)
    linear_combination h1 + hb0

private def oneAddSmulSqUnit {Q : QuadraticForm K V} {ω : CliffordAlgebra Q} {s t : K}
    (hω : ω * ω = algebraMap K _ s) (hd : 1 - t ^ 2 * s ≠ 0) : (CliffordAlgebra Q)ˣ :=
  have hmul₁ : (1 + t • ω) * (1 - t • ω) = (1 - t ^ 2 * s) • (1 : CliffordAlgebra Q) := by
    simp only [add_mul, mul_sub, one_mul, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, hω, Algebra.algebraMap_eq_smul_one]
    module
  have hmul₂ : (1 - t • ω) * (1 + t • ω) = (1 - t ^ 2 * s) • (1 : CliffordAlgebra Q) := by
    simp only [sub_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, hω, Algebra.algebraMap_eq_smul_one]
    module
  ⟨1 + t • ω, (1 - t ^ 2 * s)⁻¹ • (1 - t • ω),
    by rw [Algebra.mul_smul_comm, hmul₁, smul_smul, inv_mul_cancel₀ hd, one_smul],
    by rw [Algebra.smul_mul_assoc, hmul₂, smul_smul, inv_mul_cancel₀ hd, one_smul]⟩

private lemma even_of_mod_four_eq_zero {n : ℕ} (h : (n : ZMod 4) = 0) : Even n := by
  rw [Nat.even_iff]
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero] at hval
  omega

private lemma pPlusMinus_inf_gammaCheck_eq_inf_gammaAdj {Q : QuadraticForm K V}
    [FiniteDimensional K V] [Invertible (2 : K)] (S : Submodule K (CliffordAlgebra Q)) :
    pPlusMinus Q ⊓ gammaCheck Q S = pPlusMinus Q ⊓ gammaAdj Q S := by
  ext T
  rw [Subgroup.mem_inf, Subgroup.mem_inf, mem_gammaCheck_iff, mem_gammaAdj_iff]
  refine and_congr_right fun hT ↦ ?_
  rcases twistedAd_eq_ad_or_neg_of_mem_pPlusMinus hT with hpos | hneg
  · simp_rw [hpos]
  · simp_rw [hneg, Submodule.neg_mem_iff]

private lemma centerUnits_le_gammaAdj {Q : QuadraticForm K V} [FiniteDimensional K V]
    (S : Submodule K (CliffordAlgebra Q)) :
    centerUnits Q ≤ gammaAdj Q S := fun W hW ↦ mem_gammaAdj_iff.mpr fun u hu ↦ by
  have hW' : W ∈ (centerUnits Q : Set _) := hW
  rw [← ker_ad_eq_centerUnits Q] at hW'
  rwa [hW' u]

private lemma prod_list_ι_mul_basis_univ_of_even {Q : QuadraticForm K V} [Invertible (2 : K)]
    {n : ℕ} {b : Module.Basis (Fin n) K V} (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (heven : Even n) (l : List (Fin n)) :
    (l.map fun i ↦ ι Q (b i)).prod * basis Q b Finset.univ =
      ((-1 : K) ^ l.length) • (basis Q b Finset.univ * (l.map fun i ↦ ι Q (b i)).prod) := by
  induction l with
  | nil => simp
  | cons i t ih =>
    have hcomm_i : ι Q (b i) * basis Q b Finset.univ = -(basis Q b Finset.univ * ι Q (b i)) := by
      have h := basis_mul_ι_of_mem (Q := Q) hb (s := Finset.univ) (Finset.mem_univ i)
      rw [Finset.card_univ, Fintype.card_fin] at h
      have hodd : Odd (n - 1) := by
        obtain ⟨m, hm⟩ := heven
        have hn0 : 0 < n := Fin.pos i
        exact ⟨m - 1, by omega⟩
      rw [hodd.neg_one_pow, neg_one_smul] at h
      rw [h, neg_neg]
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    calc ι Q (b i) * (t.map fun j ↦ ι Q (b j)).prod * basis Q b Finset.univ
        = ι Q (b i) * (((-1 : K) ^ t.length) •
            (basis Q b Finset.univ * (t.map fun j ↦ ι Q (b j)).prod)) := by
          rw [mul_assoc, ih]
      _ = ((-1 : K) ^ t.length) • ((ι Q (b i) * basis Q b Finset.univ) *
            (t.map fun j ↦ ι Q (b j)).prod) := by
          rw [Algebra.mul_smul_comm, mul_assoc]
      _ = ((-1 : K) ^ (t.length + 1)) •
            (basis Q b Finset.univ * (ι Q (b i) * (t.map fun j ↦ ι Q (b j)).prod)) := by
          rw [hcomm_i, neg_mul, smul_neg, pow_succ, mul_neg_one, neg_smul, mul_assoc]

private lemma mul_basis_univ_eq_neg_of_mem_evenOdd_one {Q : QuadraticForm K V} [Invertible (2 : K)]
    {n : ℕ} {b : Module.Basis (Fin n) K V} (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (heven : Even n) {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 1) :
    x * basis Q b Finset.univ = -(basis Q b Finset.univ * x) := by
  let S : Submodule K (CliffordAlgebra Q) :=
    { carrier := {y | y * basis Q b Finset.univ = -(basis Q b Finset.univ * y)}
      add_mem' := fun {a c} ha hc ↦ by
        simp only [Set.mem_ofPred_eq] at ha hc ⊢
        rw [add_mul, mul_add, ha, hc, neg_add]
      zero_mem' := by simp
      smul_mem' := fun r {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ha, smul_neg] }
  have hle : evenOdd Q 1 ≤ S := by
    rw [evenOdd_eq_iSup_gradeSubmodule Q 1]
    refine iSup_le fun ⟨k, hk⟩ ↦ ?_
    rw [gradeSubmodule_eq_span_basis Q b k, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    change basis Q b s.1 * basis Q b Finset.univ = -(basis Q b Finset.univ * basis Q b s.1)
    rw [basis_eq_prod_map_sort hb s.1, List.map_map]
    have hprod : (s.1.sort.map fun i ↦ ι Q (b i)).prod * basis Q b Finset.univ =
        ((-1 : K) ^ s.1.sort.length) •
          (basis Q b Finset.univ * (s.1.sort.map fun i ↦ ι Q (b i)).prod) :=
      prod_list_ι_mul_basis_univ_of_even hb heven _
    change (s.1.sort.map fun i ↦ ι Q (b i)).prod * basis Q b Finset.univ =
      -(basis Q b Finset.univ * (s.1.sort.map fun i ↦ ι Q (b i)).prod)
    rw [hprod]
    have hodd : Odd s.1.sort.length := by
      rw [Finset.length_sort, s.2, Nat.odd_iff]
      have hval := congrArg ZMod.val hk
      rw [ZMod.val_natCast, show (1 : ZMod 2).val = 1 from rfl] at hval
      exact hval
    rw [hodd.neg_one_pow, neg_one_smul]
  exact hle hx

end Helpers

/-! ### Lemma 6.1: Inclusions of `Γ̌^k` into `Q^±` and `Q'` -/

section Lemma61

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Invertible (2 : K)] {Q : QuadraticForm K V}

/-- For odd `k < finrank K V`, the twisted-adjoint grade stabilizer `Γ̌^k` is contained in
`Q^±`. -/
theorem gammaCheck_gradeSubmodule_le_qPlusMinus_of_odd (hQ : Q.Nondegenerate) {k : ℕ}
    (hk : Odd k) (hkn : k < finrank K V) :
    gammaCheck Q (gradeSubmodule Q k) ≤ qPlusMinus Q := by
  intro T hT
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  have hH : ∀ U ∈ (gradeSubmodule Q k : Set (CliffordAlgebra Q)),
      U ∈ evenOdd Q 0 ∨ U ∈ evenOdd Q 1 := fun U hU ↦ by
    have hk1 : (k : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod, Nat.odd_iff.mp hk, Nat.cast_one]
    exact Or.inr (hk1 ▸ gradeSubmodule_le_evenOdd Q k hU)
  have hmem_zero (X : CliffordAlgebra Q)
      (hX : ∀ U ∈ (gradeSubmodule Q k : Set _), involute X * U = U * X) :
      X ∈ (1 : Submodule K (CliffordAlgebra Q)) := by
    rw [← gradeSubmodule_zero Q, ← mem_gradeSubmodule_zero_of_involute_mul_ι_eq hQ]
    refine involute_mul_ι_of_basis (b := b) fun a ↦ ?_
    obtain ⟨l, hl_odd, hl_mem, c, hc, hprod⟩ :=
      exists_odd_list_gradeSubmodule_prod_eq_smul_ι hb haniso hk hkn a
    have hcomm := involute_mul_list_prod_eq hH hX hl_mem hl_odd
    rw [hprod, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at hcomm
    exact smul_right_injective (CliffordAlgebra Q) hc hcomm
  rw [qPlusMinus_eq_aPlusMinus_inf_bPlusMinus Q]
  exact ⟨mem_aPlusMinus_iff.mpr (hmem_zero _ fun U hU ↦
    (twisted_norm_comm_of_mem_gammaCheck_gradeSubmodule hT hU).1),
    mem_bPlusMinus_iff.mpr (hmem_zero _ fun U hU ↦
      (twisted_norm_comm_of_mem_gammaCheck_gradeSubmodule hT hU).2)⟩

private lemma even_gradeSubmodule_norm_mem_gradePair (hQ : Q.Nondegenerate) {k : ℕ}
    (hk : Even k) (hk0 : 0 < k) (hkn : k < finrank K V) {T : (CliffordAlgebra Q)ˣ}
    (hT : T ∈ gammaCheck Q (gradeSubmodule Q k)) :
    (reverse T.val * T.val ∈ gradePair Q 0 (finrank K V) ∧
      involute (reverse T.val * T.val) = reverse T.val * T.val) ∧
    (star T.val * T.val ∈ gradePair Q 0 (finrank K V) ∧
      involute (star T.val * T.val) = star T.val * T.val) := by
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  have hH : ∀ U ∈ (gradeSubmodule Q k : Set (CliffordAlgebra Q)),
      U ∈ evenOdd Q 0 ∨ U ∈ evenOdd Q 1 := fun U hU ↦ by
    have hk0' : (k : ZMod 2) = 0 := by
      rw [← ZMod.natCast_mod, Nat.even_iff.mp hk, Nat.cast_zero]
    exact Or.inl (hk0' ▸ gradeSubmodule_le_evenOdd Q k hU)
  have hanalyze (X : CliffordAlgebra Q)
      (hX : ∀ U ∈ (gradeSubmodule Q k : Set _), involute X * U = U * X) :
      X ∈ gradePair Q 0 (finrank K V) ∧ involute X = X := by
    have hinv : involute X = X := by
      obtain ⟨l, hl_odd, hl_mem, c, hc, hprod⟩ :=
        exists_odd_list_gradeSubmodule_prod_eq_smul_one hb haniso hk hkn
      have hcomm := involute_mul_list_prod_eq hH hX hl_mem hl_odd
      rw [hprod, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul] at hcomm
      exact smul_right_injective (CliffordAlgebra Q) hc hcomm
    have hcommU : ∀ U ∈ gradeSubmodule Q k, X * U = U * X := fun U hU ↦ by
      conv_lhs => rw [← hinv]
      exact hX U hU
    have hcomm_biv : ∀ i j : Fin (finrank K V), i ≠ j →
        X * (ι Q (b i) * ι Q (b j)) = (ι Q (b i) * ι Q (b j)) * X := fun i j hij ↦ by
      obtain ⟨u₁, u₂, hu₁, hu₂, c, hc, hmul⟩ :=
        exists_two_gradeSubmodule_mul_eq_smul_bivector hb haniso (by omega) hkn hij
      have hcomm12 : X * (u₁ * u₂) = (u₁ * u₂) * X := by
        rw [← mul_assoc, hcommU u₁ hu₁, mul_assoc, hcommU u₂ hu₂, ← mul_assoc]
      rw [hmul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at hcomm12
      exact smul_right_injective (CliffordAlgebra Q) hc hcomm12
    have hmem : X ∈ (gradePair Q 0 (finrank K V) : Set (CliffordAlgebra Q)) := by
      rw [← centralizer_evenOdd_zero hQ]
      exact comm_evenOdd_zero_of_comm_ortho_bivectors hb hcomm_biv
    exact ⟨hmem, hinv⟩
  exact ⟨hanalyze _ fun U hU ↦ (twisted_norm_comm_of_mem_gammaCheck_gradeSubmodule hT hU).1,
    hanalyze _ fun U hU ↦ (twisted_norm_comm_of_mem_gammaCheck_gradeSubmodule hT hU).2⟩

/-- For `1 ≤ k < finrank K V` and `(finrank K V : ZMod 4) ≠ 0`, `Γ̌^k ≤ Q^±`. -/
theorem gammaCheck_gradeSubmodule_le_qPlusMinus_of_mod_four_ne_zero (hQ : Q.Nondegenerate)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < finrank K V) (hmod : (finrank K V : ZMod 4) ≠ 0) :
    gammaCheck Q (gradeSubmodule Q k) ≤ qPlusMinus Q := by
  rcases Nat.even_or_odd k with hk | hk
  · intro T hT
    obtain ⟨⟨ha_pair, ha_inv⟩, ⟨hb_pair, hb_inv⟩⟩ :=
      even_gradeSubmodule_norm_mem_gradePair hQ hk (by omega) hkn hT
    have ha_q0 : reverse T.val * T.val ∈ quatSubspace Q 0 :=
      mem_quatSubspace_zero_iff.mpr ⟨ha_inv,
        mem_quatSubspace_zero_sup_one_iff.mp (reverse_mul_self_mem_quatSubspace_zero_sup_one T.val)⟩
    have hb_star : star (star T.val * T.val) = star T.val * T.val :=
      mem_quatSubspace_zero_sup_three_iff.mp
        (star_mul_self_mem_quatSubspace_zero_sup_three T.val)
    have hb_rev : reverse (star T.val * T.val) = star T.val * T.val := by
      rw [← involute_involute (reverse _), ← star_def', hb_star, hb_inv]
    have hb_q0 : star T.val * T.val ∈ quatSubspace Q 0 :=
      mem_quatSubspace_zero_iff.mpr ⟨hb_inv, hb_rev⟩
    rw [qPlusMinus_eq_aPlusMinus_inf_bPlusMinus Q]
    exact ⟨mem_aPlusMinus_iff.mpr
        (gradePair_zero_top_inf_quatSubspace_zero_le_one (by omega) hmod ha_pair ha_q0),
      mem_bPlusMinus_iff.mpr
        (gradePair_zero_top_inf_quatSubspace_zero_le_one (by omega) hmod hb_pair hb_q0)⟩
  · exact gammaCheck_gradeSubmodule_le_qPlusMinus_of_odd hQ hk hkn

/-- For even `0 < k < finrank K V`, `Γ̌^k ≤ Q'` (used in Lemma 6.1 when
`(finrank K V : ZMod 4) = 0`). -/
theorem gammaCheck_gradeSubmodule_le_qPrime_of_even (hQ : Q.Nondegenerate) {k : ℕ}
    (hk : Even k) (hk0 : 0 < k) (hkn : k < finrank K V) :
    gammaCheck Q (gradeSubmodule Q k) ≤ qPrime Q hQ := by
  intro T hT
  obtain ⟨⟨ha_pair, _⟩, ⟨hb_pair, _⟩⟩ :=
    even_gradeSubmodule_norm_mem_gradePair hQ hk hk0 hkn hT
  exact (mem_qPrime_iff_mem_aPrimeSet_and_bPrimeSet hQ).mpr
    ⟨mem_aPrimeSet_iff.mpr ha_pair, mem_bPrimeSet_iff.mpr hb_pair⟩

end Lemma61

/-! ### Remark 6.2: Strictness `Γ̌^k ⊄ Q^±` for even `k` when `n ≡ 0 (mod 4)` -/

section Remark62

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Invertible (2 : K)] {Q : QuadraticForm K V}

/-- Over a characteristic-zero field, when `(finrank K V : ZMod 4) = 0` and `k` is even with
`0 < k < finrank K V`, `Γ̌^k` is not contained in `Q^±`. -/
theorem not_gammaCheck_gradeSubmodule_le_qPlusMinus_of_even_of_mod_four_eq_zero
    (hQ : Q.Nondegenerate) [CharZero K] {k : ℕ} (hk : Even k) (hk0 : 0 < k)
    (hkn : k < finrank K V) (hmod : (finrank K V : ZMod 4) = 0) :
    ¬ gammaCheck Q (gradeSubmodule Q k) ≤ qPlusMinus Q := by
  intro hle
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  let ω : CliffordAlgebra Q := basis Q b Finset.univ
  have hω_mem : ω ∈ gradeSubmodule Q (finrank K V) := by
    simpa [ω] using basis_mem_gradeSubmodule (Q := Q) b (Finset.univ : Finset (Fin (finrank K V)))
  have hω_unit : IsUnit ω := isUnit_basis hb Finset.univ fun i _ ↦ (haniso i).isUnit
  obtain ⟨s, hsq⟩ : ∃ s : K, ω * ω = algebraMap K _ s := ⟨_, by
    rw [show ω = basis Q b Finset.univ from rfl, basis_mul_basis hb, symmDiff_self,
      Finset.bot_eq_empty, basis_empty, Algebra.algebraMap_eq_smul_one]⟩
  obtain ⟨t, ht0, hd⟩ := exists_scalar_quad_ne_zero (K := K) (b := s) one_ne_zero
  let T : (CliffordAlgebra Q)ˣ := oneAddSmulSqUnit hsq hd
  have heven_n : Even (finrank K V) := even_of_mod_four_eq_zero hmod
  have hinv_ω : involute ω = ω := by
    rw [involute_eq_of_mem_gradeSubmodule hω_mem, heven_n.neg_one_pow, one_smul]
  have hinv_T : involute T.val = T.val := by
    change involute (1 + t • ω) = 1 + t • ω
    rw [map_add, map_one, map_smul, hinv_ω]
  have hω_comm : ∀ U ∈ evenOdd Q 0, ω * U = U * ω := by
    have hω_pair : ω ∈ (gradePair Q 0 (finrank K V) : Set (CliffordAlgebra Q)) :=
      mem_gradePair_iff.mpr (Submodule.mem_sup_right hω_mem)
    rw [← centralizer_evenOdd_zero hQ] at hω_pair
    exact hω_pair
  have hT_mem : T ∈ gammaCheck Q (gradeSubmodule Q k) := by
    refine mem_gammaCheck_iff.mpr fun U hU ↦ ?_
    have hk0' : (k : ZMod 2) = 0 := by
      rw [← ZMod.natCast_mod, Nat.even_iff.mp hk, Nat.cast_zero]
    have hU0 : U ∈ evenOdd Q 0 := hk0' ▸ gradeSubmodule_le_evenOdd Q k hU
    have hTU : T.val * U = U * T.val := by
      change (1 + t • ω) * U = U * (1 + t • ω)
      rw [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        hω_comm U hU0]
    rw [twistedAd_apply, hinv_T, hTU, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      mul_one]
    exact hU
  have hrev_ω : reverse ω = ω :=
    (mem_quatSubspace_zero_iff.mp (hmod ▸ gradeSubmodule_le_quatSubspace Q _ hω_mem)).2
  have hTT : reverse T.val * T.val = algebraMap K _ (1 + t ^ 2 * s) + (2 * t) • ω := by
    change reverse (1 + t • ω) * (1 + t • ω) = _
    rw [map_add, reverse.map_one, map_smul, hrev_ω]
    simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hsq]
    module
  have ha := mem_aPlusMinus_iff.mp (qPlusMinus_le_aPlusMinus Q (hle hT_mem))
  have hproj : gradeProj Q (finrank K V) (reverse T.val * T.val) = 0 :=
    gradeProj_eq_zero_of_mem (by omega) (gradeSubmodule_zero Q ▸ ha)
  rw [hTT, map_add, gradeProj_eq_zero_of_mem (by omega)
    (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨_, rfl⟩), zero_add, map_smul,
    gradeProj_eq_self_of_mem hω_mem] at hproj
  exact hω_unit.ne_zero ((smul_eq_zero.mp hproj).resolve_left (mul_ne_zero two_ne_zero ht0))

/-- Explicit Remark 6.2 witness in dimension `4` on `realCliffordForm 4 0`: the invertible element
`T = 1 + 2 e_{1234}` lies in `Γ̌^2` but not in `Q^±`. -/
theorem exists_mem_gammaCheck_gradeTwo_notMem_qPlusMinus_realCliffordForm_four :
    let Q := realCliffordForm 4 0
    let ω := basis Q (Pi.basisFun ℝ (Fin 4)) Finset.univ
    ∃ T : (CliffordAlgebra Q)ˣ, (T : CliffordAlgebra Q) = 1 + (2 : ℝ) • ω ∧
      T ∈ gammaCheck Q (gradeSubmodule Q 2) ∧ T ∉ qPlusMinus Q := by
  let Q := realCliffordForm 4 0
  let b := Pi.basisFun ℝ (Fin 4)
  let ω : CliffordAlgebra Q := basis Q b Finset.univ
  have hQ : Q.Nondegenerate := nondegenerate_realCliffordForm 4 0
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b :=
    isOrthoᵢ_associated_realCliffordForm 4 0
  have haniso : ∀ i : Fin 4, Q (b i) = 1 := fun i ↦ by
    dsimp only [Q, b]
    rw [Pi.basisFun_apply]
    exact realCliffordForm_zero_single_one 4 i
  have hsq : ω * ω = algebraMap ℝ _ (1 : ℝ) := by
    rw [show ω = basis Q b Finset.univ from rfl, basis_mul_basis hb, symmDiff_self,
      Finset.bot_eq_empty, basis_empty, Algebra.algebraMap_eq_smul_one]
    have hsum : ∑ i : Fin 4, (Finset.univ.filter (· < i)).card = 6 := by decide
    have hprod : ∏ i : Fin 4, Q (b i) = 1 := Finset.prod_eq_one fun i _ ↦ haniso i
    rw [Finset.inter_self, hsum, hprod, mul_one, show (-1 : ℝ) ^ 6 = 1 by norm_num]
  have hd : (1 : ℝ) - (2 : ℝ) ^ 2 * 1 ≠ 0 := by norm_num
  let T : (CliffordAlgebra Q)ˣ := oneAddSmulSqUnit hsq hd
  have hω_mem : ω ∈ gradeSubmodule Q 4 := by
    simpa [ω] using basis_mem_gradeSubmodule (Q := Q) b (Finset.univ : Finset (Fin 4))
  have hω_unit : IsUnit ω :=
    isUnit_basis hb Finset.univ fun i _ ↦ by rw [haniso i]; exact isUnit_one
  have hinv_T : involute T.val = T.val := by
    change involute (1 + (2 : ℝ) • ω) = 1 + (2 : ℝ) • ω
    rw [map_add, map_one, map_smul, involute_eq_of_mem_gradeSubmodule hω_mem]
    norm_num
  have hω_comm : ∀ U ∈ evenOdd Q 0, ω * U = U * ω := by
    have hω_pair : ω ∈ (gradePair Q 0 (finrank ℝ (Fin 4 → ℝ)) : Set (CliffordAlgebra Q)) := by
      rw [Module.finrank_pi]
      exact mem_gradePair_iff.mpr (Submodule.mem_sup_right hω_mem)
    rw [← centralizer_evenOdd_zero hQ] at hω_pair
    exact hω_pair
  refine ⟨T, rfl, mem_gammaCheck_iff.mpr fun U hU ↦ ?_, fun hTq ↦ ?_⟩
  · have hU0 : U ∈ evenOdd Q 0 := by
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      exact h2 ▸ gradeSubmodule_le_evenOdd Q 2 hU
    have hTU : T.val * U = U * T.val := by
      change (1 + (2 : ℝ) • ω) * U = U * (1 + (2 : ℝ) • ω)
      rw [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        hω_comm U hU0]
    rw [twistedAd_apply, hinv_T, hTU, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      mul_one]
    exact hU
  · have hrev_ω : reverse ω = ω := by
      rw [reverse_eq_of_mem_gradeSubmodule hω_mem, show Nat.choose 4 2 = 6 from rfl,
        Even.neg_one_pow (by decide : Even 6), one_smul]
    have hTT : reverse T.val * T.val = algebraMap ℝ _ (5 : ℝ) + (4 : ℝ) • ω := by
      change reverse (1 + (2 : ℝ) • ω) * (1 + (2 : ℝ) • ω) = _
      rw [map_add, reverse.map_one, map_smul, hrev_ω]
      simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, one_mul, mul_one,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hsq]
      module
    have ha := mem_aPlusMinus_iff.mp (qPlusMinus_le_aPlusMinus Q hTq)
    have hproj : gradeProj Q 4 (reverse T.val * T.val) = 0 :=
      gradeProj_eq_zero_of_mem (by decide) (gradeSubmodule_zero Q ▸ ha)
    rw [hTT, map_add, gradeProj_eq_zero_of_mem (by decide)
      (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨_, rfl⟩), zero_add, map_smul,
      gradeProj_eq_self_of_mem hω_mem] at hproj
    exact hω_unit.ne_zero ((smul_eq_zero.mp hproj).resolve_left (by norm_num))

end Remark62

/-! ### Lemma 6.3 and Equivalent Definitions of `Γ̌^k` and `Γ^k` -/

section Lemma63AndEquiv

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Invertible (2 : K)] {Q : QuadraticForm K V}

/-- Lemma 6.3: for `1 ≤ k < finrank K V`, `Γ̌^k ≤ P^±`. -/
theorem gammaCheck_gradeSubmodule_le_pPlusMinus (hQ : Q.Nondegenerate) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < finrank K V) :
    gammaCheck Q (gradeSubmodule Q k) ≤ pPlusMinus Q := by
  by_cases hmod : (finrank K V : ZMod 4) = 0
  · rcases Nat.even_or_odd k with hk | hk
    · exact (gammaCheck_gradeSubmodule_le_qPrime_of_even hQ hk (by omega) hkn).trans
        (qPrime_le_pPlusMinus_of_even hQ (even_of_mod_four_eq_zero hmod))
    · exact (gammaCheck_gradeSubmodule_le_qPlusMinus_of_odd hQ hk hkn).trans
        (qPlusMinus_le_pPlusMinus Q)
  · exact (gammaCheck_gradeSubmodule_le_qPlusMinus_of_mod_four_ne_zero hQ hk1 hkn hmod).trans
      (qPlusMinus_le_pPlusMinus Q)

/-- Equivalent definition of `Γ̌^k` for `k < finrank K V`: `Γ̌^k = P^± ⊓ Γ^k`. -/
theorem gammaCheck_gradeSubmodule_eq_pPlusMinus_inf_gammaAdj (hQ : Q.Nondegenerate) {k : ℕ}
    (hkn : k < finrank K V) :
    gammaCheck Q (gradeSubmodule Q k) = pPlusMinus Q ⊓ gammaAdj Q (gradeSubmodule Q k) := by
  symm
  rw [← pPlusMinus_inf_gammaCheck_eq_inf_gammaAdj, inf_eq_right]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [gammaCheck_gradeSubmodule_zero Q]
  · exact gammaCheck_gradeSubmodule_le_pPlusMinus hQ hkpos hkn

/-- For `k < finrank K V`, `Γ̌^k ≤ Γ^k`. -/
theorem gammaCheck_gradeSubmodule_le_gammaAdj (hQ : Q.Nondegenerate) {k : ℕ}
    (hkn : k < finrank K V) :
    gammaCheck Q (gradeSubmodule Q k) ≤ gammaAdj Q (gradeSubmodule Q k) := by
  rw [gammaCheck_gradeSubmodule_eq_pPlusMinus_inf_gammaAdj hQ hkn]
  exact inf_le_right

/-- For `1 ≤ k < finrank K V`, `Γ^k ≤ P`. -/
theorem gammaAdj_gradeSubmodule_le_pGroup (hQ : Q.Nondegenerate) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < finrank K V) :
    gammaAdj Q (gradeSubmodule Q k) ≤ pGroup Q := by
  intro T hT
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  have hcommU : ∀ U ∈ gradeSubmodule Q k,
      (involute T.val * T⁻¹.val) * U = U * (involute T.val * T⁻¹.val) := fun U hU ↦
    involute_mul_inv_comm_of_mem_gammaAdj_gradeSubmodule hT hU
  have hcomm_biv : ∀ i j : Fin (finrank K V), i ≠ j →
      (involute T.val * T⁻¹.val) * (ι Q (b i) * ι Q (b j)) =
        (ι Q (b i) * ι Q (b j)) * (involute T.val * T⁻¹.val) := fun i j hij ↦ by
    obtain ⟨u₁, u₂, hu₁, hu₂, c, hc, hmul⟩ :=
      exists_two_gradeSubmodule_mul_eq_smul_bivector hb haniso hk1 hkn hij
    have hcomm12 : (involute T.val * T⁻¹.val) * (u₁ * u₂) =
        (u₁ * u₂) * (involute T.val * T⁻¹.val) := by
      rw [← mul_assoc, hcommU u₁ hu₁, mul_assoc, hcommU u₂ hu₂, ← mul_assoc]
    rw [hmul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at hcomm12
    exact smul_right_injective (CliffordAlgebra Q) hc hcomm12
  have hmem : involute T.val * T⁻¹.val ∈
      (gradePair Q 0 (finrank K V) : Set (CliffordAlgebra Q)) := by
    rw [← centralizer_evenOdd_zero hQ]
    exact comm_evenOdd_zero_of_comm_ortho_bivectors hb hcomm_biv
  rw [← gammaCheck_gradePair_zero_top hQ, mem_gammaCheck_gradePair_zero_top_iff hQ]
  exact hmem

/-- For `1 ≤ k < finrank K V`, `Γ^k = Z^× ⊔ Γ̌^k`. -/
theorem gammaAdj_gradeSubmodule_eq_centerUnits_sup_gammaCheck (hQ : Q.Nondegenerate) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < finrank K V) :
    gammaAdj Q (gradeSubmodule Q k) = centerUnits Q ⊔ gammaCheck Q (gradeSubmodule Q k) := by
  refine le_antisymm (fun T hT ↦ ?_)
    (sup_le (centerUnits_le_gammaAdj _) (gammaCheck_gradeSubmodule_le_gammaAdj hQ hkn))
  obtain ⟨W, hW, U, hU, rfl⟩ := mem_pGroup_iff.mp (gammaAdj_gradeSubmodule_le_pGroup hQ hk1 hkn hT)
  have hUa : U ∈ gammaAdj Q (gradeSubmodule Q k) := by
    simpa using (gammaAdj Q _).mul_mem ((gammaAdj Q _).inv_mem (centerUnits_le_gammaAdj _ hW)) hT
  have hUc : U ∈ gammaCheck Q (gradeSubmodule Q k) := by
    rw [gammaCheck_gradeSubmodule_eq_pPlusMinus_inf_gammaAdj hQ hkn]
    exact ⟨hU, hUa⟩
  exact Subgroup.mul_mem_sup hW hUc

/-- When `finrank K V` is even and `1 ≤ k < finrank K V`, `Γ̌^k = Γ^k`. -/
theorem gammaCheck_gradeSubmodule_eq_gammaAdj_of_even (hQ : Q.Nondegenerate)
    (heven : Even (finrank K V)) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < finrank K V) :
    gammaCheck Q (gradeSubmodule Q k) = gammaAdj Q (gradeSubmodule Q k) := by
  rw [gammaCheck_gradeSubmodule_eq_pPlusMinus_inf_gammaAdj hQ hkn,
    pPlusMinus_eq_pGroup_of_even hQ heven,
    inf_eq_right.mpr (gammaAdj_gradeSubmodule_le_pGroup hQ hk1 hkn)]

end Lemma63AndEquiv

/-! ### Lemma 6.4: Monotonicity from Grade 1 and Intersection Characterization -/

section Lemma64

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Invertible (2 : K)]

/-- Equation `(\ref{ggk})`: the Clifford group `Γ^1 = Γ(C^1)` preserves every grade subspace
`C^k`. -/
theorem gammaAdj_gradeSubmodule_one_le (Q : QuadraticForm K V) (k : ℕ) :
    gammaAdj Q (gradeSubmodule Q 1) ≤ gammaAdj Q (gradeSubmodule Q k) := by
  intro T hT
  have hrange : ∀ v : V, ad Q T (ι Q v) ∈ LinearMap.range (ι Q) := fun v ↦ by
    rw [← gradeSubmodule_one Q]
    exact mem_gammaAdj_iff.mp hT (ι Q v) (gradeSubmodule_one Q ▸ ⟨v, rfl⟩)
  let fLin : V →ₗ[K] V :=
    { toFun := fun v ↦ ιInv Q (ad Q T (ι Q v))
      map_add' := fun x y ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun r x ↦ by rw [map_smul, map_smul, map_smul]; rfl }
  have hιf : ∀ v : V, ι Q (fLin v) = ad Q T (ι Q v) := fun v ↦ by
    obtain ⟨w, hw⟩ := hrange v
    change ι Q (ιInv Q (ad Q T (ι Q v))) = ad Q T (ι Q v)
    rw [← hw, ιInv_ι]
  let f : Q →qᵢ Q :=
    { toLinearMap := fLin
      map_app' := fun v ↦ by
        apply algebraMap_injective Q
        change algebraMap K (CliffordAlgebra Q) (Q (fLin v)) = _
        rw [← ι_sq_scalar, hιf v, ← map_mul, ι_sq_scalar, AlgEquiv.commutes] }
  have hmap : CliffordAlgebra.map f = (ad Q T).toAlgHom := by
    apply CliffordAlgebra.hom_ext
    rw [map_comp_ι]
    ext v
    exact hιf v
  refine mem_gammaAdj_iff.mpr fun u hu ↦ ?_
  have hEq : ad Q T u = CliffordAlgebra.map f u :=
    (AlgHom.congr_fun hmap u).symm
  rw [hEq]
  exact map_mem_gradeSubmodule f hu

/-- The Lipschitz group `lipschitzGroup Q` preserves every grade subspace `C^k` under the twisted
adjoint representation. -/
theorem lipschitzGroup_le_gammaCheck_gradeSubmodule (Q : QuadraticForm K V) (k : ℕ) :
    lipschitzGroup Q ≤ gammaCheck Q (gradeSubmodule Q k) := by
  intro T hT
  have hTp : T ∈ pPlusMinus Q := lipschitzGroup_le_pPlusMinus hT
  have hT1 : T ∈ gammaAdj Q (gradeSubmodule Q 1) := by
    refine mem_gammaAdj_iff.mpr fun u hu ↦ ?_
    rw [gradeSubmodule_one Q] at hu ⊢
    obtain ⟨v, rfl⟩ := hu
    have htw : twistedAd Q T (ι Q v) ∈ LinearMap.range (ι Q) := by
      rw [twistedAd_apply]
      exact ⟨lipschitzVectorAction Q ⟨T, hT⟩ v, ι_lipschitzVectorAction_apply ⟨T, hT⟩ v⟩
    rcases twistedAd_eq_ad_or_neg_of_mem_pPlusMinus hTp with hpos | hneg
    · rwa [← hpos (ι Q v)]
    · have := hneg (ι Q v)
      rw [← neg_eq_iff_eq_neg] at this
      rw [← this]
      exact Submodule.neg_mem _ htw
  have hTk : T ∈ gammaAdj Q (gradeSubmodule Q k) := gammaAdj_gradeSubmodule_one_le Q k hT1
  have hmem : T ∈ pPlusMinus Q ⊓ gammaCheck Q (gradeSubmodule Q k) := by
    rw [pPlusMinus_inf_gammaCheck_eq_inf_gammaAdj]
    exact ⟨hTp, hTk⟩
  exact hmem.2

/-- Lemma 6.4 (first part): for `0 < finrank K V`, `Γ̌^1 ≤ Γ̌^k` for every `k : ℕ`. -/
theorem gammaCheck_gradeSubmodule_one_le {Q : QuadraticForm K V} (hQ : Q.Nondegenerate)
    (hn : 0 < finrank K V) (k : ℕ) :
    gammaCheck Q (gradeSubmodule Q 1) ≤ gammaCheck Q (gradeSubmodule Q k) := by
  rw [← lipschitzGroup_eq_gammaCheck_gradeSubmodule_one hQ hn]
  exact lipschitzGroup_le_gammaCheck_gradeSubmodule Q k

/-- Lemma 6.4 (second part): for `0 < finrank K V`, `⋂_{k=0}^n Γ̌^k = Γ̌^1`. -/
theorem iInf_gammaCheck_gradeSubmodule {Q : QuadraticForm K V} (hQ : Q.Nondegenerate)
    (hn : 0 < finrank K V) :
    (⨅ k : Fin (finrank K V + 1), gammaCheck Q (gradeSubmodule Q k)) =
      gammaCheck Q (gradeSubmodule Q 1) :=
  le_antisymm
    (iInf_le (fun k : Fin (finrank K V + 1) ↦ gammaCheck Q (gradeSubmodule Q k)) ⟨1, by omega⟩)
    (le_iInf fun k ↦ gammaCheck_gradeSubmodule_one_le hQ hn k.1)

/-- For `0 < finrank K V`, `⋂_{k=0}^n Γ̌^k = lipschitzGroup Q`. -/
theorem iInf_gammaCheck_gradeSubmodule_eq_lipschitzGroup {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (hn : 0 < finrank K V) :
    (⨅ k : Fin (finrank K V + 1), gammaCheck Q (gradeSubmodule Q k)) = lipschitzGroup Q := by
  rw [iInf_gammaCheck_gradeSubmodule hQ hn, lipschitzGroup_eq_gammaCheck_gradeSubmodule_one hQ hn]

/-- Lemma 6.4 (third part): for `0 < finrank K V`, `Γ̌^1 = P^± ⊓ ⋂_{k=0}^n Γ^k`. -/
theorem gammaCheck_gradeSubmodule_one_eq_pPlusMinus_inf_iInf_gammaAdj {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (hn : 0 < finrank K V) :
    gammaCheck Q (gradeSubmodule Q 1) =
      pPlusMinus Q ⊓ ⨅ k : Fin (finrank K V + 1), gammaAdj Q (gradeSubmodule Q k) := by
  refine le_antisymm ?_ ?_
  · rw [← lipschitzGroup_eq_gammaCheck_gradeSubmodule_one hQ hn]
    refine le_inf lipschitzGroup_le_pPlusMinus (le_iInf fun k ↦ ?_)
    intro T hT
    have hTchk : T ∈ gammaCheck Q (gradeSubmodule Q k.1) :=
      lipschitzGroup_le_gammaCheck_gradeSubmodule Q k.1 hT
    have hmem : T ∈ pPlusMinus Q ⊓ gammaAdj Q (gradeSubmodule Q k.1) := by
      rw [← pPlusMinus_inf_gammaCheck_eq_inf_gammaAdj]
      exact ⟨lipschitzGroup_le_pPlusMinus hT, hTchk⟩
    exact hmem.2
  · intro T hT
    rw [← lipschitzGroup_eq_gammaCheck_gradeSubmodule_one hQ hn,
      mem_lipschitzGroup_iff_mem_pPlusMinus_and_ad_gradeOne hQ hn]
    refine ⟨hT.1, mem_gammaAdj_iff.mp ?_⟩
    exact Subgroup.mem_iInf.mp hT.2 ⟨1, by omega⟩

end Lemma64

/-! ### Lemma 6.5: Comparison of `Γ^1` with `Q` and `Γ̌^1` with `Q^±` -/

section Lemma65

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Invertible (2 : K)] {Q : QuadraticForm K V}

/-- Equation `(\ref{gq56OnInner})` (first part): for `0 < finrank K V ≤ 5`, `Γ^1 = Q`. -/
theorem gammaAdj_gradeSubmodule_one_eq_qGroup_of_finrank_le_five (hQ : Q.Nondegenerate)
    (hpos : 0 < finrank K V) (hn : finrank K V ≤ 5) :
    gammaAdj Q (gradeSubmodule Q 1) = qGroup Q := by
  rw [gammaAdj_gradeSubmodule_one_eq_centerUnits_sup_lipschitzGroup hQ hpos,
    lipschitzGroup_eq_qPlusMinus_of_finrank_le_five hQ hpos hn,
    qGroup_eq_centerUnits_sup_qPlusMinus hQ]

/-- Equation `(\ref{gq56OnInner})` (second part, strict inclusion): over a characteristic-zero
field, for `6 ≤ finrank K V`, `Γ^1 < Q`. -/
theorem gammaAdj_gradeSubmodule_one_lt_qGroup_of_six_le (hQ : Q.Nondegenerate) [CharZero K]
    (hn : 6 ≤ finrank K V) :
    gammaAdj Q (gradeSubmodule Q 1) < qGroup Q := by
  have hle : gammaAdj Q (gradeSubmodule Q 1) ≤ qGroup Q := by
    rw [gammaAdj_gradeSubmodule_one_eq_centerUnits_sup_lipschitzGroup hQ (by omega),
      qGroup_eq_centerUnits_sup_qPlusMinus hQ]
    exact sup_le_sup_left lipschitzGroup_le_qPlusMinus (centerUnits Q)
  refine lt_of_le_not_ge hle fun hge ↦ ?_
  have hq : qPlusMinus Q ≤ lipschitzGroup Q := fun T hT ↦
    (mem_lipschitzGroup_iff_mem_pPlusMinus_and_ad_gradeOne hQ (by omega)).mpr
      ⟨qPlusMinus_le_pPlusMinus Q hT,
        mem_gammaAdj_iff.mp (hge (qPlusMinus_le_qGroup Q hT))⟩
  have hlt := lipschitzGroup_lt_qPlusMinus_of_six_le hQ hn
  rw [Subsingleton.elim (invertibleTwo : Invertible (2 : K)) ‹Invertible (2 : K)›] at hlt
  exact not_le_of_gt hlt hq

/-- Equation `(\ref{gq56OnInner})` (second part): over a characteristic-zero field, for
`6 ≤ finrank K V`, `Γ^1 ≠ Q`. -/
theorem gammaAdj_gradeSubmodule_one_ne_qGroup_of_six_le (hQ : Q.Nondegenerate) [CharZero K]
    (hn : 6 ≤ finrank K V) :
    gammaAdj Q (gradeSubmodule Q 1) ≠ qGroup Q :=
  ne_of_lt (gammaAdj_gradeSubmodule_one_lt_qGroup_of_six_le hQ hn)

/-- Lemma 6.5 (first part): for `0 < finrank K V ≤ 5`, `Γ̌^1 = Q^±`. -/
theorem gammaCheck_gradeSubmodule_one_eq_qPlusMinus_of_finrank_le_five (hQ : Q.Nondegenerate)
    (hpos : 0 < finrank K V) (hn : finrank K V ≤ 5) :
    gammaCheck Q (gradeSubmodule Q 1) = qPlusMinus Q := by
  rw [← lipschitzGroup_eq_gammaCheck_gradeSubmodule_one hQ hpos,
    lipschitzGroup_eq_qPlusMinus_of_finrank_le_five hQ hpos hn]

/-- Lemma 6.5 (second part, strict inclusion): over a characteristic-zero field, for
`6 ≤ finrank K V`, `Γ̌^1 < Q^±`. -/
theorem gammaCheck_gradeSubmodule_one_lt_qPlusMinus_of_six_le (hQ : Q.Nondegenerate) [CharZero K]
    (hn : 6 ≤ finrank K V) :
    gammaCheck Q (gradeSubmodule Q 1) < qPlusMinus Q := by
  rw [← lipschitzGroup_eq_gammaCheck_gradeSubmodule_one hQ (by omega)]
  have hlt := lipschitzGroup_lt_qPlusMinus_of_six_le hQ hn
  rw [Subsingleton.elim (invertibleTwo : Invertible (2 : K)) ‹Invertible (2 : K)›] at hlt
  exact hlt

/-- Lemma 6.5 (second part): over a characteristic-zero field, for `6 ≤ finrank K V`,
`Γ̌^1 ≠ Q^±`. -/
theorem gammaCheck_gradeSubmodule_one_ne_qPlusMinus_of_six_le (hQ : Q.Nondegenerate) [CharZero K]
    (hn : 6 ≤ finrank K V) :
    gammaCheck Q (gradeSubmodule Q 1) ≠ qPlusMinus Q :=
  ne_of_lt (gammaCheck_gradeSubmodule_one_lt_qPlusMinus_of_six_le hQ hn)

/-- Explicit dimension-6 corollary of Lemma 6.5 on `realCliffordForm 6 0`: `Γ̌^1 ≠ Q^±`. -/
theorem gammaCheck_gradeSubmodule_one_ne_qPlusMinus_realCliffordForm_six :
    gammaCheck (realCliffordForm 6 0) (gradeSubmodule (realCliffordForm 6 0) 1) ≠
      qPlusMinus (realCliffordForm 6 0) :=
  gammaCheck_gradeSubmodule_one_ne_qPlusMinus_of_six_le (nondegenerate_realCliffordForm 6 0)
    (by simp)

/-- Explicit dimension-6 corollary of `(\ref{gq56OnInner})` on `realCliffordForm 6 0`:
`Γ^1 ≠ Q`. -/
theorem gammaAdj_gradeSubmodule_one_ne_qGroup_realCliffordForm_six :
    gammaAdj (realCliffordForm 6 0) (gradeSubmodule (realCliffordForm 6 0) 1) ≠
      qGroup (realCliffordForm 6 0) :=
  gammaAdj_gradeSubmodule_one_ne_qGroup_of_six_le (nondegenerate_realCliffordForm 6 0) (by simp)

end Lemma65

/-! ### Lemma 6.6: Duality `Γ^k = Γ^{n-k}` and `Γ̌^k = Γ̌^{n-k}` -/

section Lemma66

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Invertible (2 : K)] {Q : QuadraticForm K V}

private lemma gammaAdj_gradeSubmodule_le_sub (hQ : Q.Nondegenerate) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < finrank K V) :
    gammaAdj Q (gradeSubmodule Q k) ≤ gammaAdj Q (gradeSubmodule Q (finrank K V - k)) := by
  intro T hT
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  let ω : CliffordAlgebra Q := basis Q b Finset.univ
  have hω_unit : IsUnit ω := isUnit_basis hb Finset.univ fun i _ ↦ (haniso i).isUnit
  let ωU : (CliffordAlgebra Q)ˣ := hω_unit.unit
  have hωU_val : (ωU : CliffordAlgebra Q) = ω := hω_unit.unit_spec
  obtain ⟨s, hs0, hsq⟩ : ∃ s : K, s ≠ 0 ∧ ω * ω = algebraMap K _ s := by
    refine ⟨(-1 : K) ^ (∑ i : Fin (finrank K V), (Finset.univ.filter (· < i)).card) *
        ∏ i : Fin (finrank K V), Q (b i), ?_, ?_⟩
    · exact mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ haniso i)
    · rw [show ω = basis Q b Finset.univ from rfl, basis_mul_basis hb, symmDiff_self,
        Finset.bot_eq_empty, Finset.inter_self, basis_empty, Algebra.algebraMap_eq_smul_one]
  have hωU_inv : ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = s⁻¹ • ω := by
    have hmul : ω * (s⁻¹ • ω) = 1 := by
      rw [Algebra.mul_smul_comm, hsq, Algebra.algebraMap_eq_smul_one, smul_smul,
        inv_mul_cancel₀ hs0, one_smul]
    calc ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
        = ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * (ω * (s⁻¹ • ω)) := by
          rw [hmul, mul_one]
      _ = (((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * (ωU : CliffordAlgebra Q)) *
            (s⁻¹ • ω) := by rw [hωU_val, mul_assoc]
      _ = s⁻¹ • ω := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hT_comm : T.val * ω = ω * T.val ∨ T.val * ω = -(ω * T.val) := by
    rcases Nat.even_or_odd (finrank K V) with heven | hodd
    · have hTp : T ∈ pPlusMinus Q := by
        rw [pPlusMinus_eq_pGroup_of_even hQ heven]
        exact gammaAdj_gradeSubmodule_le_pGroup hQ hk1 hkn hT
      rcases mem_pPlusMinus_iff.mp hTp with h0 | h1
      · left
        have hω_pair : ω ∈ (gradePair Q 0 (finrank K V) : Set (CliffordAlgebra Q)) :=
          mem_gradePair_iff.mpr (Submodule.mem_sup_right (by
            simpa [ω] using basis_mem_gradeSubmodule (Q := Q) b
              (Finset.univ : Finset (Fin (finrank K V)))))
        rw [← centralizer_evenOdd_zero hQ] at hω_pair
        exact (hω_pair T.val h0).symm
      · right
        exact mul_basis_univ_eq_neg_of_mem_evenOdd_one hb heven h1
    · left
      have hω_center : ω ∈ Subalgebra.center K (CliffordAlgebra Q) :=
        basis_univ_mem_center_of_odd_card hb (by simpa using hodd)
      exact Subalgebra.mem_center_iff.mp hω_center T.val
  have hTinv_comm : ω * T⁻¹.val = T⁻¹.val * ω ∨ ω * T⁻¹.val = -(T⁻¹.val * ω) := by
    rcases hT_comm with hpos | hneg
    · left
      calc ω * T⁻¹.val = T⁻¹.val * (T.val * ω) * T⁻¹.val := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        _ = T⁻¹.val * (ω * T.val) * T⁻¹.val := by rw [hpos]
        _ = T⁻¹.val * ω := by
            rw [mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    · right
      calc ω * T⁻¹.val = T⁻¹.val * (T.val * ω) * T⁻¹.val := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        _ = T⁻¹.val * (-(ω * T.val)) * T⁻¹.val := by rw [hneg]
        _ = -(T⁻¹.val * ω) := by
            rw [mul_neg, neg_mul, mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel,
              Units.val_one, mul_one]
  refine mem_gammaAdj_iff.mpr fun u hu ↦ ?_
  have huω : u * ω ∈ gradeSubmodule Q k := by
    have h := mul_basis_univ_mem_gradeSubmodule_sub Q hb hu
    simpa [ω, Fintype.card_fin, Nat.sub_sub_self (le_of_lt hkn)] using h
  have had_mem : ad Q T (u * ω) ∈ gradeSubmodule Q k := mem_gammaAdj_iff.mp hT _ huω
  have hmul_sub : ad Q T (u * ω) * ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
      gradeSubmodule Q (finrank K V - k) := by
    rw [hωU_inv, Algebra.mul_smul_comm]
    refine Submodule.smul_mem _ _ ?_
    simpa [ω, Fintype.card_fin] using mul_basis_univ_mem_gradeSubmodule_sub Q hb had_mem
  rcases hTinv_comm with hpos | hneg
  · have hEq : ad Q T (u * ω) * ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ad Q T u := by
      calc ad Q T (u * ω) * ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
          = (T.val * u) * (ω * T⁻¹.val) *
              ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
            rw [ad_apply]; simp only [mul_assoc]
        _ = (T.val * u) * (T⁻¹.val * ω) *
              ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by rw [hpos]
        _ = (T.val * u * T⁻¹.val) *
              (ω * ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
            simp only [mul_assoc]
        _ = ad Q T u := by
            rw [← hωU_val, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, ← ad_apply]
    rwa [hEq] at hmul_sub
  · have hEq : ad Q T (u * ω) * ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
        -(ad Q T u) := by
      calc ad Q T (u * ω) * ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
          = (T.val * u) * (ω * T⁻¹.val) *
              ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
            rw [ad_apply]; simp only [mul_assoc]
        _ = (T.val * u) * (-(T⁻¹.val * ω)) *
              ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by rw [hneg]
        _ = -((T.val * u * T⁻¹.val) *
              (ω * ((ωU⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))) := by
            simp only [mul_neg, neg_mul, mul_assoc]
        _ = -(ad Q T u) := by
            rw [← hωU_val, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, ← ad_apply]
    rw [hEq, Submodule.neg_mem_iff] at hmul_sub
    exact hmul_sub

/-- Lemma 6.6 (adjoint version): for `1 ≤ k < finrank K V`, `Γ^k = Γ^{n-k}`. -/
theorem gammaAdj_gradeSubmodule_sub (hQ : Q.Nondegenerate) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < finrank K V) :
    gammaAdj Q (gradeSubmodule Q k) = gammaAdj Q (gradeSubmodule Q (finrank K V - k)) := by
  refine le_antisymm (gammaAdj_gradeSubmodule_le_sub hQ hk1 hkn) ?_
  have h := gammaAdj_gradeSubmodule_le_sub hQ (k := finrank K V - k) (by omega) (by omega)
  rwa [Nat.sub_sub_self (le_of_lt hkn)] at h

/-- Lemma 6.6 (twisted-adjoint version): for `1 ≤ k < finrank K V`, `Γ̌^k = Γ̌^{n-k}`. -/
theorem gammaCheck_gradeSubmodule_sub (hQ : Q.Nondegenerate) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < finrank K V) :
    gammaCheck Q (gradeSubmodule Q k) = gammaCheck Q (gradeSubmodule Q (finrank K V - k)) := by
  rw [gammaCheck_gradeSubmodule_eq_pPlusMinus_inf_gammaAdj hQ hkn,
    gammaCheck_gradeSubmodule_eq_pPlusMinus_inf_gammaAdj hQ (by omega),
    gammaAdj_gradeSubmodule_sub hQ hk1 hkn]

end Lemma66

end Papers.arxiv_2205_06045
