/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v2),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs
public import Papers.arxiv_2210_01327.ExpansionSmall

import Papers.arxiv_2210_01327.OutGraphProb
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small-Set Edge Expansion in $G_{k\text{-out}}(n)$

This module proves Property B and the main w.h.p. small-set edge expansion theorems for
$G_{k\text{-out}}(n)$ from Deepak Bal, Alan Frieze, and Paweł Prałat, *Rainbow spanning trees
in randomly coloured $G_{k-out}$* (`arXiv:2210.01327v2`):

- `expansion_small_sets_whp`: for every fixed $k \ge 2$, w.h.p. in $G_{k\text{-out}}(n)$,
  every $1 \le m \le m_0(n, k)$ and every $U \subseteq [n]$ with $9m \le |U| \le n / 2$
  satisfies `outEdgeCutCount S U > k * m + k`.
- `edgeCutCount_expansion_small_sets_whp`: `edgeCutCount (outGraph S) U`
  formulation of `expansion_small_sets_whp`.

## Source correspondence

- `Rkout.tex` (Lemma , lines 525–560), generalized from
  $k = 2$ to all fixed $k \ge 2$ with Property A threshold $n / (200 \cdot 4^{k-2})$.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Graph

namespace Papers.arxiv_2210_01327

open Graph
open scoped Papers.arxiv_2210_01327

section Expansion

private lemma propB_emb_split_ratio_le {n k : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n - 1)
    (hn2k : 2 * k ≤ n) (v : Fin n) (Av : Finset (Fin k))
    (Tv : Finset {u : Fin n // u ≠ v}) (p q : ℕ)
    (hTv : Tv.card = p) (hpq : n - 1 - p ≤ q)
    (P : (Fin k ↪ {u : Fin n // u ≠ v}) → Prop) [DecidablePred P]
    (hP : (Finset.univ.filter P).card =
      (Finset.univ.filter fun g : Fin k ↪ {u : Fin n // u ≠ v} ↦
        (∀ a ∈ Av, g a ∈ Tv) ∧ (∀ a ∉ Av, g a ∉ Tv)).card) :
    ((Finset.univ.filter P).card : ℝ) / (((n - 1).descFactorial k : ℕ) : ℝ) ≤
      ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ k *
        (((p : ℝ) / (n : ℝ)) ^ Av.card * ((q : ℝ) / (n : ℝ)) ^ (k - Av.card)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden_le : (((n - k : ℕ) : ℝ) ^ k) ≤ (((n - 1).descFactorial k : ℕ) : ℝ) := by
    exact_mod_cast nat_sub_pow_le_descFactorial n k hnk
  have hden_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) ^ k :=
    pow_pos (Nat.cast_pos.mpr (by omega)) k
  have hn_k_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ n)]
  have hsplit_c : (Finset.univ.filter P).card ≤
      p.descFactorial Av.card * (n - 1 - p).descFactorial (k - Av.card) := by
    have hc0 := card_filter_emb_split_le Av Tv
    rw [hTv, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq] at hc0
    rw [hP]; convert hc0
  have h1 : p.descFactorial Av.card ≤ p ^ Av.card := Nat.descFactorial_le_pow _ _
  have h2 : (n - 1 - p).descFactorial (k - Av.card) ≤ q ^ (k - Av.card) :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hpq _)
  have hc_le : ((Finset.univ.filter P).card : ℝ) ≤
      (p : ℝ) ^ Av.card * (q : ℝ) ^ (k - Av.card) := by
    exact_mod_cast hsplit_c.trans (Nat.mul_le_mul h1 h2)
  have ha_le : Av.card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  have hk_split : k = Av.card + (k - Av.card) := (Nat.add_sub_cancel' ha_le).symm
  calc ((Finset.univ.filter P).card : ℝ) / (((n - 1).descFactorial k : ℕ) : ℝ)
      ≤ (p : ℝ) ^ Av.card * (q : ℝ) ^ (k - Av.card) / ((n - k : ℕ) : ℝ) ^ k :=
        div_le_div₀ (by positivity) hc_le hden_pos hden_le
    _ = ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ k *
          (((p : ℝ) / (n : ℝ)) ^ Av.card * ((q : ℝ) / (n : ℝ)) ^ (k - Av.card)) := by
        rw [hn_k_cast, div_pow, div_pow, div_pow, div_mul_div_comm, ← pow_add, ← hk_split,
          div_mul_div_comm, mul_comm (((n : ℝ) - (k : ℝ)) ^ k) ((n : ℝ) ^ k),
          mul_div_mul_left _ _ (pow_ne_zero k hn_pos.ne')]

private lemma propB_pow_drop_le {p δ : ℝ} {a j b M : ℕ} (hδ : 0 < δ) (hdp : δ ≤ p)
    (hp1 : p ≤ 1) (hjM : j ≤ M) (hja : j ≤ a) :
    p ^ (a - j + b) ≤ (1 / δ) ^ M * p ^ a := by
  have hp0 : 0 ≤ p := hδ.le.trans hdp
  have hdrop : p ^ (a - j + b) ≤ p ^ (a - j) := by
    rw [pow_add]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp0 hp1)
  have h1 : 1 ≤ (1 / δ) * p := by
    calc (1 : ℝ) = (1 / δ) * δ := by field_simp [hδ.ne']
      _ ≤ (1 / δ) * p := by gcongr
  have h2 : p ^ (a - j) ≤ ((1 / δ) ^ j * p ^ j) * p ^ (a - j) := by
    have hpow := pow_le_pow_left₀ (by positivity) h1 j
    rw [one_pow, mul_pow] at hpow
    exact le_mul_of_one_le_left (by positivity) hpow
  have h1δ : 1 ≤ 1 / δ := by rw [one_le_div hδ]; linarith [hp1.trans' hdp]
  have hpowM : (1 / δ) ^ j ≤ (1 / δ) ^ M := pow_le_pow_right₀ h1δ hjM
  have ha_eq : j + (a - j) = a := Nat.add_sub_cancel' hja
  calc p ^ (a - j + b) ≤ p ^ (a - j) := hdrop
    _ ≤ (1 / δ) ^ j * (p ^ j * p ^ (a - j)) := by linarith
    _ = (1 / δ) ^ j * p ^ a := by rw [← pow_add, ha_eq]
    _ ≤ (1 / δ) ^ M * p ^ a := by gcongr

private lemma propB_hnk_ratio_le {n k : ℕ} (hk : 1 ≤ k) (hn2k : 2 * k ≤ n) :
    ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (k * n) ≤ Real.exp (2 * (k : ℝ) ^ 2) := by
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (2 * k : ℝ) ≤ n := by exact_mod_cast hn2k
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    linarith
  have h1 : (n : ℝ) / ((n : ℝ) - (k : ℝ)) = 1 + (k : ℝ) / ((n : ℝ) - (k : ℝ)) := by
    field_simp [hnk_pos.ne']; ring
  have hexp : 1 + (k : ℝ) / ((n : ℝ) - (k : ℝ)) ≤
      Real.exp ((k : ℝ) / ((n : ℝ) - (k : ℝ))) := by
    linarith [Real.add_one_le_exp ((k : ℝ) / ((n : ℝ) - (k : ℝ)))]
  calc ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (k * n)
      ≤ (Real.exp ((k : ℝ) / ((n : ℝ) - (k : ℝ)))) ^ (k * n) := by
          rw [h1]; exact pow_le_pow_left₀ (by positivity) hexp _
    _ = Real.exp (((k * n : ℕ) : ℝ) * ((k : ℝ) / ((n : ℝ) - (k : ℝ)))) := by
          rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (2 * (k : ℝ) ^ 2) := by
          apply Real.exp_le_exp.mpr
          rw [Nat.cast_mul, mul_assoc,
            show (k : ℝ) * ((n : ℝ) * ((k : ℝ) / ((n : ℝ) - (k : ℝ)))) =
              (k : ℝ) ^ 2 * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) by ring]
          have h2k : (n : ℝ) / ((n : ℝ) - (k : ℝ)) ≤ 2 := by
            rw [div_le_iff₀ hnk_pos]
            have hn_2k : (2 * (k : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hn2k
            linarith
          calc (k : ℝ) ^ 2 * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ≤ (k : ℝ) ^ 2 * 2 := by gcongr
            _ = 2 * (k : ℝ) ^ 2 := by ring

private lemma propB_prod_b_eq {n k s j₁ j₂ : ℕ} (U : Finset (Fin n)) (hUc : U.card = s)
    (Av Bv : Fin n → Finset (Fin k))
    (hsum_Av : ∑ v ∈ U, (Av v).card = j₁) (hsum_Bv : ∑ v ∈ Uᶜ, (Bv v).card = j₂) :
    let b : Fin n → ℝ := fun v ↦
      ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ k *
        if v ∈ U then (1 - (s : ℝ) / (n : ℝ)) ^ (Av v).card *
          ((s : ℝ) / (n : ℝ)) ^ (k - (Av v).card)
        else ((s : ℝ) / (n : ℝ)) ^ (Bv v).card *
          (1 - (s : ℝ) / (n : ℝ)) ^ (k - (Bv v).card)
    ∏ v : Fin n, b v =
      ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (k * n) *
        ((s : ℝ) / (n : ℝ)) ^ (k * s - j₁ + j₂) *
        (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s) - j₂ + j₁) := by
  classical
  have hsum_k_Av : ∑ v ∈ U, (k - (Av v).card) = k * s - j₁ := by
    have hle : ∀ v ∈ U, (Av v).card ≤ k := fun v _ ↦
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have hsum_add : ∑ v ∈ U, (k - (Av v).card) + ∑ v ∈ U, (Av v).card = ∑ _v ∈ U, k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv ↦ Nat.sub_add_cancel (hle v hv)
    rw [hsum_Av, Finset.sum_const, hUc, smul_eq_mul, mul_comm s k] at hsum_add
    omega
  have hsum_k_Bv : ∑ v ∈ Uᶜ, (k - (Bv v).card) = k * (n - s) - j₂ := by
    have hle : ∀ v ∈ Uᶜ, (Bv v).card ≤ k := fun v _ ↦
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have hsum_add : ∑ v ∈ Uᶜ, (k - (Bv v).card) + ∑ v ∈ Uᶜ, (Bv v).card = ∑ _v ∈ Uᶜ, k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv ↦ Nat.sub_add_cancel (hle v hv)
    rw [hsum_Bv, Finset.sum_const, Finset.card_compl, Fintype.card_fin, hUc,
      smul_eq_mul, mul_comm (n - s) k] at hsum_add
    omega
  have hU_eq : Finset.univ.filter (fun v ↦ v ∈ U) = U := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hUc_eq : Finset.univ.filter (fun v ↦ ¬ v ∈ U) = Uᶜ := by
    rw [Finset.filter_not, hU_eq, Finset.compl_eq_univ_sdiff]
  let c := ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ k
  intro b
  have hsplit_all : ∏ v : Fin n, b v =
      (∏ _v : Fin n, c) * (∏ v ∈ U, ((1 - (s : ℝ) / (n : ℝ)) ^ (Av v).card *
        ((s : ℝ) / (n : ℝ)) ^ (k - (Av v).card))) *
      (∏ v ∈ Uᶜ, (((s : ℝ) / (n : ℝ)) ^ (Bv v).card *
        (1 - (s : ℝ) / (n : ℝ)) ^ (k - (Bv v).card))) := by
    have h1 : ∏ v : Fin n, b v = (∏ _v : Fin n, c) *
        ∏ v : Fin n, (if v ∈ U then (1 - (s : ℝ) / (n : ℝ)) ^ (Av v).card *
          ((s : ℝ) / (n : ℝ)) ^ (k - (Av v).card)
        else ((s : ℝ) / (n : ℝ)) ^ (Bv v).card *
          (1 - (s : ℝ) / (n : ℝ)) ^ (k - (Bv v).card)) := by
      rw [← Finset.prod_mul_distrib]
    rw [h1, mul_assoc]; congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v ↦ v ∈ U), hU_eq, hUc_eq]
    congr 1
    · exact Finset.prod_congr rfl fun v hv ↦ by simp [Finset.mem_coe.mp hv]
    · exact Finset.prod_congr rfl fun v hv ↦ by simp [Finset.mem_compl.mp hv]
  rw [hsplit_all, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm k n, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    hsum_Av, hsum_k_Av, hsum_Bv, hsum_k_Bv, mul_comm n k, pow_add, pow_add]
  ring

private lemma propB_sum_snd_filter {n k : ℕ} (S : Finset (Fin n)) (A : Finset (↥S × Fin k)) :
    ∑ v ∈ S, ((A.filter fun e ↦ e.1.1 = v).image Prod.snd).card = A.card := by
  classical
  rw [← Finset.sum_coe_sort S, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2))
    (fun p hp ↦ by
      obtain ⟨e, he, hsnd⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp hp).2
      rcases Finset.mem_filter.mp he with ⟨heA, hev⟩
      have : e = (p.1, p.2) := Prod.ext (Subtype.ext hev) hsnd
      rwa [← this])
    (fun p₁ _ p₂ _ h ↦ by
      rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨h1, h2⟩; subst h1; subst h2; rfl)
    (fun ⟨v, j⟩ hj ↦ ⟨⟨v, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_image.mpr ⟨(v, j), Finset.mem_filter.mpr ⟨hj, rfl⟩, rfl⟩⟩, rfl⟩)

private lemma propB_AB_prob_le {n k s M j₁ j₂ : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n - 1)
    (hn2k : 2 * k ≤ n) (hsn : s ≤ n) (hj₁ : j₁ ≤ M) (hj₂ : j₂ ≤ M)
    (hδ_s : (1 : ℝ) / (400 * 4 ^ (k - 2)) ≤ (s : ℝ) / (n : ℝ))
    (hs_half : (s : ℝ) / (n : ℝ) ≤ 1 / 2)
    (U : Finset (Fin n)) (hUc : U.card = s)
    (A : Finset (↥U × Fin k)) (hAc : A.card = j₁)
    (B : Finset (↥Uᶜ × Fin k)) (hBc : B.card = j₂) :
    (kOutInjProb n k).real {f : OutInjChoice n k |
      (∀ v : Fin n, ∀ hv : v ∈ U, ∀ j : Fin k, (f v j).1 ∉ U ↔ (⟨v, hv⟩, j) ∈ A) ∧
      (∀ v : Fin n, ∀ hv : v ∉ U, ∀ j : Fin k,
        (f v j).1 ∈ U ↔ (⟨v, Finset.mem_compl.mpr hv⟩, j) ∈ B)} ≤
      Real.exp (2 * (k : ℝ) ^ 2) * (800 * (4 : ℝ) ^ (k - 2)) ^ M *
        (((s : ℝ) / (n : ℝ)) ^ (k * s) * (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s))) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnk_ratio := propB_hnk_ratio_le hk hn2k
  let Av (v : Fin n) : Finset (Fin k) := (A.filter fun e ↦ e.1.1 = v).image Prod.snd
  let Bv (v : Fin n) : Finset (Fin k) := (B.filter fun e ↦ e.1.1 = v).image Prod.snd
  have hAv_iff : ∀ v (hv : v ∈ U) j, j ∈ Av v ↔ (⟨v, hv⟩, j) ∈ A := fun v hv j ↦ by
    simp only [Av, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨e, ⟨heA, hev⟩, hej⟩ ↦ by
        rcases e with ⟨fst, snd⟩; simp only at hev hej; subst hej
        have : fst = ⟨v, hv⟩ := Subtype.ext hev
        rwa [← this],
      fun hj ↦ ⟨(⟨v, hv⟩, j), ⟨hj, rfl⟩, rfl⟩⟩
  have hBv_iff : ∀ v (hv : v ∉ U) j, j ∈ Bv v ↔ (⟨v, Finset.mem_compl.mpr hv⟩, j) ∈ B :=
    fun v hv j ↦ by
      simp only [Bv, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨e, ⟨heB, hev⟩, hej⟩ ↦ by
          rcases e with ⟨fst, snd⟩; simp only at hev hej; subst hej
          have : fst = ⟨v, Finset.mem_compl.mpr hv⟩ := Subtype.ext hev
          rwa [← this],
        fun hj ↦ ⟨(⟨v, Finset.mem_compl.mpr hv⟩, j), ⟨hj, rfl⟩, rfl⟩⟩
  let P (v : Fin n) (g : Fin k ↪ {u : Fin n // u ≠ v}) : Prop :=
    if hv : v ∈ U then (∀ j ∈ Av v, (g j).1 ∉ U) ∧ (∀ j ∉ Av v, (g j).1 ∈ U)
    else (∀ j ∈ Bv v, (g j).1 ∈ U) ∧ (∀ j ∉ Bv v, (g j).1 ∉ U)
  have heq_set : {f : OutInjChoice n k |
      (∀ v : Fin n, ∀ hv : v ∈ U, ∀ j : Fin k, (f v j).1 ∉ U ↔ (⟨v, hv⟩, j) ∈ A) ∧
      (∀ v : Fin n, ∀ hv : v ∉ U, ∀ j : Fin k,
        (f v j).1 ∈ U ↔ (⟨v, Finset.mem_compl.mpr hv⟩, j) ∈ B)} =
      {f : OutInjChoice n k | ∀ v : Fin n, P v (f v)} := by
    ext f; simp only [Set.mem_ofPred_eq, P]
    constructor
    · rintro ⟨h1, h2⟩ v
      by_cases hv : v ∈ U
      · simp only [hv, ↓reduceDIte]
        exact ⟨fun j hj ↦ (h1 v hv j).mpr ((hAv_iff v hv j).mp hj),
          fun j hj ↦ by_contra fun hn ↦ hj ((hAv_iff v hv j).mpr ((h1 v hv j).mp hn))⟩
      · simp only [hv, ↓reduceDIte]
        exact ⟨fun j hj ↦ (h2 v hv j).mpr ((hBv_iff v hv j).mp hj),
          fun j hj ↦ by_contra fun hn ↦
            hj ((hBv_iff v hv j).mpr ((h2 v hv j).mp (not_not.mp hn)))⟩
    · intro h
      refine ⟨fun v hv j ↦ ?_, fun v hv j ↦ ?_⟩
      · have hv' := h v; simp only [hv, ↓reduceDIte] at hv'
        exact ⟨fun hn ↦ (hAv_iff v hv j).mp (by_contra fun hnot ↦ hn (hv'.2 j hnot)),
          fun hm ↦ hv'.1 j ((hAv_iff v hv j).mpr hm)⟩
      · have hv' := h v; simp only [hv, ↓reduceDIte] at hv'
        exact ⟨fun hm ↦ (hBv_iff v hv j).mp (by_contra fun hnot ↦ absurd hm (hv'.2 j hnot)),
          fun hm ↦ hv'.1 j ((hBv_iff v hv j).mpr hm)⟩
  rw [heq_set]
  let b (v : Fin n) : ℝ :=
    ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ k *
      if v ∈ U then (1 - (s : ℝ) / (n : ℝ)) ^ (Av v).card *
        ((s : ℝ) / (n : ℝ)) ^ (k - (Av v).card)
      else ((s : ℝ) / (n : ℝ)) ^ (Bv v).card *
        (1 - (s : ℝ) / (n : ℝ)) ^ (k - (Bv v).card)
  have h1s : 1 - (s : ℝ) / (n : ℝ) = ((n - s : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hsn]; field_simp [hn_pos.ne']
  have hb : ∀ v : Fin n, ((Finset.univ.filter (P v)).card : ℝ) /
      (((n - 1).descFactorial k : ℕ) : ℝ) ≤ b v := fun v ↦ by
    by_cases hv : v ∈ U
    · let Tv : Finset {u : Fin n // u ≠ v} := Finset.univ.filter fun u ↦ u.1 ∉ U
      have hTv : Tv.card = n - s := by
        have hbij : Tv.card = Uᶜ.card := Finset.card_bij (fun u _ ↦ u.1)
          (fun u hu ↦ Finset.mem_compl.mpr (Finset.mem_filter.mp hu).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun u hu ↦ ⟨⟨u, fun h ↦ by subst h; exact (Finset.mem_compl.mp hu) hv⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp hu⟩, rfl⟩)
        rw [hbij, Finset.card_compl, Fintype.card_fin, hUc]
      have hratio := propB_emb_split_ratio_le hk hnk hn2k v (Av v) Tv (n - s) s hTv
        (by omega) (P v) (congrArg Finset.card (by ext g; simp [P, Tv, hv]))
      simpa [b, hv, h1s] using hratio
    · let Tv : Finset {u : Fin n // u ≠ v} := Finset.univ.filter fun u ↦ u.1 ∈ U
      have hTv : Tv.card = s := by
        have hbij : Tv.card = U.card := Finset.card_bij (fun u _ ↦ u.1)
          (fun u hu ↦ (Finset.mem_filter.mp hu).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun u hu ↦ ⟨⟨u, fun h ↦ by subst h; exact hv hu⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
        rw [hbij, hUc]
      have hratio := propB_emb_split_ratio_le hk hnk hn2k v (Bv v) Tv s (n - s) hTv
        (by omega) (P v) (congrArg Finset.card (by ext g; simp [P, Tv, hv]))
      simpa [b, hv, h1s] using hratio
  have hsum_Av : ∑ v ∈ U, (Av v).card = j₁ := (propB_sum_snd_filter U A).trans hAc
  have hsum_Bv : ∑ v ∈ Uᶜ, (Bv v).card = j₂ := (propB_sum_snd_filter Uᶜ B).trans hBc
  have hprod_b := propB_prod_b_eq U hUc Av Bv hsum_Av hsum_Bv
  have hdrop : ((s : ℝ) / (n : ℝ)) ^ (k * s - j₁ + j₂) *
        (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s) - j₂ + j₁) ≤
      (800 * (4 : ℝ) ^ (k - 2)) ^ M *
        ((s : ℝ) / (n : ℝ)) ^ (k * s) * (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s)) := by
    have hj1_le : j₁ ≤ k * s := by
      rw [← hAc]; exact (Finset.card_le_univ _).trans_eq
        (by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hUc, mul_comm])
    have hj2_le : j₂ ≤ k * (n - s) := by
      rw [← hBc]; exact (Finset.card_le_univ _).trans_eq
        (by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
          Finset.card_compl, Fintype.card_fin, hUc, mul_comm])
    have hsp0 : 0 ≤ (s : ℝ) / (n : ℝ) := by positivity
    have hsp1 : (s : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast hsn
    have h1 := propB_pow_drop_le (by positivity) hδ_s hsp1 hj₁ hj1_le (b := j₂)
    have h2 := propB_pow_drop_le (p := 1 - (s : ℝ) / (n : ℝ)) (δ := 1 / 2)
      (by norm_num) (by linarith) (by linarith) hj₂ hj2_le (b := j₁)
    have h800 : (1 / (1 / (400 * (4 : ℝ) ^ (k - 2)))) ^ M * (1 / (1 / (2 : ℝ))) ^ M =
        (800 * (4 : ℝ) ^ (k - 2)) ^ M := by
      rw [one_div_one_div, one_div_one_div, ← mul_pow]; congr 1; ring
    calc _ ≤ ((1 / (1 / (400 * (4 : ℝ) ^ (k - 2)))) ^ M * ((s : ℝ) / (n : ℝ)) ^ (k * s)) *
            ((1 / (1 / (2 : ℝ))) ^ M * (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s))) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (800 * (4 : ℝ) ^ (k - 2)) ^ M *
            ((s : ℝ) / (n : ℝ)) ^ (k * s) * (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s)) := by
          rw [← h800]; ring
  calc (kOutInjProb n k).real {f : OutInjChoice n k | ∀ v : Fin n, P v (f v)}
      ≤ ∏ v : Fin n, b v := kOutInjProb_pi_le hnk P b hb
    _ = ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (k * n) *
          (((s : ℝ) / (n : ℝ)) ^ (k * s - j₁ + j₂) *
            (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s) - j₂ + j₁)) := by
          rw [hprod_b, mul_assoc]
    _ ≤ Real.exp (2 * (k : ℝ) ^ 2) *
          ((800 * (4 : ℝ) ^ (k - 2)) ^ M *
            ((s : ℝ) / (n : ℝ)) ^ (k * s) * (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s))) :=
          mul_le_mul hnk_ratio hdrop
            (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by linarith) _))
            (Real.exp_pos _).le
    _ = Real.exp (2 * (k : ℝ) ^ 2) * (800 * (4 : ℝ) ^ (k - 2)) ^ M *
          (((s : ℝ) / (n : ℝ)) ^ (k * s) * (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s))) := by ring

private lemma propB_U_prob_le {n k s M : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n - 1) (hn2k : 2 * k ≤ n)
    (hsn : s ≤ n) (hM_pos : 1 ≤ M) (hM_half : 2 * M ≤ k * n)
    (hδ_s : (1 : ℝ) / (400 * 4 ^ (k - 2)) ≤ (s : ℝ) / (n : ℝ))
    (hs_half : (s : ℝ) / (n : ℝ) ≤ 1 / 2)
    (U : Finset (Fin n)) (hUc : U.card = s) :
    (kOutInjProb n k).real {f : OutInjChoice n k | outInjEdgeCutCount f U ≤ M} ≤
      (M + 1 : ℝ) ^ 2 * Real.exp (2 * (k : ℝ) ^ 2) * (800 * (4 : ℝ) ^ (k - 2)) ^ M *
        ((Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M) ^ 2 *
        (((s : ℝ) / (n : ℝ)) ^ (k * s) * (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s))) := by
  classical
  have hIsProb : IsProbabilityMeasure (kOutInjProb n k) := isProbabilityMeasure_kOutInjProb hnk
  have hsub_AB : {f : OutInjChoice n k | outInjEdgeCutCount f U ≤ M} ⊆
      ⋃ j₁ ∈ Finset.range (M + 1), ⋃ j₂ ∈ Finset.range (M + 1),
      ⋃ A ∈ (Finset.univ : Finset (↥U × Fin k)).powersetCard j₁,
      ⋃ B ∈ (Finset.univ : Finset (↥Uᶜ × Fin k)).powersetCard j₂,
        {f : OutInjChoice n k |
          (∀ v : Fin n, ∀ hv : v ∈ U, ∀ j : Fin k, (f v j).1 ∉ U ↔ (⟨v, hv⟩, j) ∈ A) ∧
          (∀ v : Fin n, ∀ hv : v ∉ U, ∀ j : Fin k,
            (f v j).1 ∈ U ↔ (⟨v, Finset.mem_compl.mpr hv⟩, j) ∈ B)} := fun f hf ↦ by
    let A : Finset (↥U × Fin k) := Finset.univ.filter fun e ↦ (f e.1.1 e.2).1 ∉ U
    let B : Finset (↥Uᶜ × Fin k) := Finset.univ.filter fun e ↦ (f e.1.1 e.2).1 ∈ U
    have hA_le : A.card ≤ M := by
      have h1 : A.card = (Finset.univ.filter fun e : Fin n × Fin k ↦
          e.1 ∈ U ∧ (f e.1 e.2).1 ∉ U).card :=
        Finset.card_bij (fun e _ ↦ (e.1.1, e.2))
          (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1.2, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2)
          (fun e he ↦ ⟨(⟨e.1, (Finset.mem_filter.mp he).2.1⟩, e.2),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩, rfl⟩)
      have h2 : (Finset.univ.filter fun e : Fin n × Fin k ↦ e.1 ∈ U ∧ (f e.1 e.2).1 ∉ U).card ≤
          outInjEdgeCutCount f U := by
        rw [outInjEdgeCutCount_def]
        exact Finset.card_le_card fun e he ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp he).2⟩
      exact h1.le.trans (h2.trans hf)
    have hB_le : B.card ≤ M := by
      have h1 : B.card = (Finset.univ.filter fun e : Fin n × Fin k ↦
          e.1 ∉ U ∧ (f e.1 e.2).1 ∈ U).card :=
        Finset.card_bij (fun e _ ↦ (e.1.1, e.2))
          (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_compl.mp e.1.2, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2)
          (fun e he ↦ ⟨(⟨e.1, Finset.mem_compl.mpr (Finset.mem_filter.mp he).2.1⟩, e.2),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩, rfl⟩)
      have h2 : (Finset.univ.filter fun e : Fin n × Fin k ↦ e.1 ∉ U ∧ (f e.1 e.2).1 ∈ U).card ≤
          outInjEdgeCutCount f U := by
        rw [outInjEdgeCutCount_def]
        exact Finset.card_le_card fun e he ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp he).2⟩
      exact h1.le.trans (h2.trans hf)
    refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hA_le))
      (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hB_le))
      (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩)
      (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩) ⟨?_, ?_⟩)))
    · intro v hv j; simp [A]
    · intro v hv j; simp [B]
  let C_AB : ℝ := Real.exp (2 * (k : ℝ) ^ 2) * (800 * (4 : ℝ) ^ (k - 2)) ^ M *
    (((s : ℝ) / (n : ℝ)) ^ (k * s) * (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s)))
  have hchoose_single : ∀ a ≤ n, ∀ j ≤ M,
      ((k * a).choose j : ℝ) ≤ (Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M := fun a ha j hj ↦ by
    have h1 : (k * a).choose j ≤ (k * n).choose j :=
      Nat.choose_le_choose j (Nat.mul_le_mul_left k ha)
    have h2 : (k * n).choose j ≤ (k * n).choose M := nat_choose_mono_le_half hj hM_half
    have h3 := nat_choose_le_exp_pow (k * n) M hM_pos
    have hc : ((k * n : ℕ) : ℝ) = (k : ℝ) * (n : ℝ) := Nat.cast_mul _ _
    rw [hc] at h3
    refine (Nat.cast_le.mpr (h1.trans h2)).trans ?_
    simpa [mul_assoc] using h3
  calc (kOutInjProb n k).real {f : OutInjChoice n k | outInjEdgeCutCount f U ≤ M}
      ≤ (kOutInjProb n k).real
          (⋃ j₁ ∈ Finset.range (M + 1), ⋃ j₂ ∈ Finset.range (M + 1),
           ⋃ A ∈ (Finset.univ : Finset (↥U × Fin k)).powersetCard j₁,
           ⋃ B ∈ (Finset.univ : Finset (↥Uᶜ × Fin k)).powersetCard j₂, _) :=
        measureReal_mono (h₂ := measure_ne_top _ _) hsub_AB
    _ ≤ ∑ j₁ ∈ Finset.range (M + 1), (kOutInjProb n k).real _ :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j₁ ∈ Finset.range (M + 1), ∑ j₂ ∈ Finset.range (M + 1),
          ∑ _A ∈ (Finset.univ : Finset (↥U × Fin k)).powersetCard j₁,
          ∑ _B ∈ (Finset.univ : Finset (↥Uᶜ × Fin k)).powersetCard j₂, C_AB := by
        refine Finset.sum_le_sum fun j₁ hj1 ↦ (measureReal_biUnion_finset_le _ _).trans ?_
        refine Finset.sum_le_sum fun j₂ hj2 ↦ (measureReal_biUnion_finset_le _ _).trans ?_
        refine Finset.sum_le_sum fun A hA ↦ (measureReal_biUnion_finset_le _ _).trans ?_
        refine Finset.sum_le_sum fun B hB ↦ ?_
        have hAc : A.card = j₁ := (Finset.mem_powersetCard.mp hA).2
        have hBc : B.card = j₂ := (Finset.mem_powersetCard.mp hB).2
        exact propB_AB_prob_le hk hnk hn2k hsn
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1))
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)) hδ_s hs_half U hUc A hAc B hBc
    _ ≤ ∑ _j₁ ∈ Finset.range (M + 1), ∑ _j₂ ∈ Finset.range (M + 1),
          ((Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M) ^ 2 * C_AB := by
        refine Finset.sum_le_sum fun j₁ hj1 ↦ Finset.sum_le_sum fun j₂ hj2 ↦ ?_
        simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Finset.card_compl,
          hUc, nsmul_eq_mul]
        have hc1 := hchoose_single s hsn j₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1))
        have hc2 := hchoose_single (n - s) (Nat.sub_le _ _) j₂
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2))
        have hCAB0 : 0 ≤ C_AB := mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))
          (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by linarith) _))
        rw [mul_comm s k, mul_comm (n - s) k]
        calc (((k * s).choose j₁ : ℝ) * (((k * (n - s)).choose j₂ : ℝ) * C_AB))
            ≤ (Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M *
                ((Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M * C_AB) :=
              mul_le_mul hc1 (mul_le_mul hc2 le_rfl hCAB0 (by positivity))
                (mul_nonneg (Nat.cast_nonneg _) hCAB0) (by positivity)
          _ = ((Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M) ^ 2 * C_AB := by ring
    _ = (M + 1 : ℝ) ^ 2 * Real.exp (2 * (k : ℝ) ^ 2) * (800 * (4 : ℝ) ^ (k - 2)) ^ M *
          ((Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M) ^ 2 *
          (((s : ℝ) / (n : ℝ)) ^ (k * s) * (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s))) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        dsimp [C_AB]; ring

private lemma expansion_propB_prob_bound {n k : ℕ} (hk : 2 ≤ k) (hnk : k ≤ n - 1)
    (hn2k : 2 * k ≤ n) (hn400 : 400 * 4 ^ (k - 2) ≤ n)
    {M : ℕ} (hM_pos : 1 ≤ M) (hM_half : 2 * M ≤ k * n)
    {η : ℝ} (hη : ∀ x : ℝ, (1 : ℝ) / (400 * 4 ^ (k - 2)) ≤ x → x ≤ 1 / 2 →
      x * Real.log x + (1 - x) * Real.log (1 - x) ≤ -η) :
    (kOutInjProb n k).real
      {f : OutInjChoice n k | ∃ U : Finset (Fin n),
        n / (200 * 4 ^ (k - 2)) ≤ U.card ∧ U.card ≤ n / 2 ∧
        outInjEdgeCutCount f U ≤ M} ≤
      ((M + 1 : ℝ) ^ 2 * Real.exp (2 * (k : ℝ) ^ 2) *
        (800 * (4 : ℝ) ^ (k - 2)) ^ M *
        ((Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M) ^ 2 * ((n : ℝ) + 1)) *
        Real.exp (-((k - 1 : ℝ) * η * (n : ℝ))) := by
  classical
  have hIsProb : IsProbabilityMeasure (kOutInjProb n k) := isProbabilityMeasure_kOutInjProb hnk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let sMin := n / (200 * 4 ^ (k - 2))
  let δ : ℝ := 1 / (400 * 4 ^ (k - 2))
  have hδ_pos : 0 < δ := by positivity
  let badU (U : Finset (Fin n)) : Set (OutInjChoice n k) :=
    {f | outInjEdgeCutCount f U ≤ M}
  have hsub_s : {f : OutInjChoice n k | ∃ U : Finset (Fin n),
        sMin ≤ U.card ∧ U.card ≤ n / 2 ∧ outInjEdgeCutCount f U ≤ M} ⊆
      ⋃ s ∈ Finset.Icc sMin (n / 2),
        ⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s, badU U := fun f ⟨U, h1, h2, h3⟩ ↦
    Set.mem_biUnion (Finset.mem_Icc.mpr ⟨h1, h2⟩)
      (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩) h3)
  have hs_bound : ∀ s ∈ Finset.Icc sMin (n / 2),
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (kOutInjProb n k).real (badU U) ≤
        ((M + 1 : ℝ) ^ 2 * Real.exp (2 * (k : ℝ) ^ 2) *
          (800 * (4 : ℝ) ^ (k - 2)) ^ M *
          ((Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M) ^ 2) *
          Real.exp (-((k - 1 : ℝ) * η * (n : ℝ))) := fun s hs ↦ by
    rw [Finset.mem_Icc] at hs
    have hsn : s ≤ n := hs.2.trans (Nat.div_le_self _ _)
    have hs_δ : δ ≤ (s : ℝ) / (n : ℝ) := by
      have h200 : n ≤ (s + 1) * (200 * 4 ^ (k - 2)) := by
        have hdiv := Nat.lt_mul_div_succ n (by positivity : 0 < 200 * 4 ^ (k - 2))
        have hlt : n < (200 * 4 ^ (k - 2)) * (s + 1) := by
          calc n < (200 * 4 ^ (k - 2)) * (n / (200 * 4 ^ (k - 2)) + 1) := hdiv
            _ ≤ (200 * 4 ^ (k - 2)) * (s + 1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hs.1 1)
        rw [Nat.mul_comm] at hlt; exact hlt.le
      have hs1 : (1 : ℝ) ≤ s := by
        have : 2 ≤ s := by
          have : 2 ≤ sMin := Nat.le_div_iff_mul_le (by positivity) |>.mpr (by nlinarith)
          omega
        exact_mod_cast (by omega : 1 ≤ s)
      have h400 : (n : ℝ) ≤ (s : ℝ) * (400 * 4 ^ (k - 2)) := by
        have h200r : (n : ℝ) ≤ ((s : ℝ) + 1) * (200 * (4 : ℝ) ^ (k - 2)) := by exact_mod_cast h200
        have : (s : ℝ) + 1 ≤ 2 * (s : ℝ) := by linarith
        nlinarith [show (0 : ℝ) ≤ 200 * (4 : ℝ) ^ (k - 2) by positivity]
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) hn_pos]; linarith
    have hs_half : (s : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      exact_mod_cast (by omega : s * 2 ≤ 1 * n)
    have hφ_x := hη ((s : ℝ) / (n : ℝ)) hs_δ hs_half
    have hbase_exp : (((s : ℝ) / (n : ℝ)) ^ s * (1 - (s : ℝ) / (n : ℝ)) ^ (n - s)) ^ (k - 1) ≤
        Real.exp (-((k - 1 : ℝ) * η * (n : ℝ))) := by
      have hsp : 0 < (s : ℝ) / (n : ℝ) := lt_of_lt_of_le hδ_pos hs_δ
      have h1sp : 0 < 1 - (s : ℝ) / (n : ℝ) := by linarith
      have heq_base : ((s : ℝ) / (n : ℝ)) ^ s * (1 - (s : ℝ) / (n : ℝ)) ^ (n - s) =
          Real.exp ((n : ℝ) * (((s : ℝ) / (n : ℝ)) * Real.log ((s : ℝ) / (n : ℝ)) +
            (1 - (s : ℝ) / (n : ℝ)) * Real.log (1 - (s : ℝ) / (n : ℝ)))) := by
        conv_lhs => arg 1; arg 1; rw [← Real.exp_log hsp]
        conv_lhs => arg 2; arg 1; rw [← Real.exp_log h1sp]
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; rw [Nat.cast_sub hsn]; field_simp [hn_pos.ne']
      rw [heq_base, ← Real.exp_nat_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      apply Real.exp_le_exp.mpr
      have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hmul := mul_le_mul_of_nonneg_left hφ_x hn_pos.le
      have hmul2 := mul_le_mul_of_nonneg_left hmul hk1
      linarith
    have hchoose_prod : (n.choose s : ℝ) *
        (((s : ℝ) / (n : ℝ)) ^ (k * s) * (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s))) ≤
        Real.exp (-((k - 1 : ℝ) * η * (n : ℝ))) := by
      have h1 := choose_mul_prob_pow_le_one n s hsn (by omega)
      have heq : (n.choose s : ℝ) *
          (((s : ℝ) / (n : ℝ)) ^ (k * s) * (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s))) =
          ((n.choose s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ s * (1 - (s : ℝ) / (n : ℝ)) ^ (n - s)) *
            (((s : ℝ) / (n : ℝ)) ^ s * (1 - (s : ℝ) / (n : ℝ)) ^ (n - s)) ^ (k - 1) := by
        have hk1 : k = 1 + (k - 1) := by omega
        conv_lhs => rw [hk1, add_mul, add_mul, one_mul, pow_add, pow_add]
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s (k - 1), mul_comm (n - s) (k - 1)]; ring
      rw [heq]
      have hbase_nn : 0 ≤ (((s : ℝ) / (n : ℝ)) ^ s * (1 - (s : ℝ) / (n : ℝ)) ^ (n - s)) ^ (k - 1) :=
        pow_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) _
      calc _ ≤ 1 * (((s : ℝ) / (n : ℝ)) ^ s * (1 - (s : ℝ) / (n : ℝ)) ^ (n - s)) ^ (k - 1) :=
            mul_le_mul_of_nonneg_right h1 hbase_nn
        _ ≤ Real.exp (-((k - 1 : ℝ) * η * (n : ℝ))) := by rw [one_mul]; exact hbase_exp
    calc ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (kOutInjProb n k).real (badU U)
        ≤ ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ((M + 1 : ℝ) ^ 2 * Real.exp (2 * (k : ℝ) ^ 2) * (800 * (4 : ℝ) ^ (k - 2)) ^ M *
              ((Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M) ^ 2 *
              (((s : ℝ) / (n : ℝ)) ^ (k * s) * (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s)))) := by
          refine Finset.sum_le_sum fun U hU ↦ ?_
          have hUc : U.card = s := (Finset.mem_powersetCard.mp hU).2
          exact propB_U_prob_le (by omega) hnk hn2k hsn hM_pos hM_half hs_δ hs_half U hUc
      _ = ((M + 1 : ℝ) ^ 2 * Real.exp (2 * (k : ℝ) ^ 2) * (800 * (4 : ℝ) ^ (k - 2)) ^ M *
            ((Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M) ^ 2) *
            ((n.choose s : ℝ) *
              (((s : ℝ) / (n : ℝ)) ^ (k * s) * (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s)))) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr
  calc (kOutInjProb n k).real {f : OutInjChoice n k | ∃ U : Finset (Fin n),
          sMin ≤ U.card ∧ U.card ≤ n / 2 ∧ outInjEdgeCutCount f U ≤ M}
      ≤ (kOutInjProb n k).real (⋃ s ∈ Finset.Icc sMin (n / 2),
          ⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s, badU U) :=
        measureReal_mono (h₂ := measure_ne_top _ _) hsub_s
    _ ≤ ∑ s ∈ Finset.Icc sMin (n / 2),
          (kOutInjProb n k).real (⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s, badU U) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.Icc sMin (n / 2),
          ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (kOutInjProb n k).real (badU U) :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ Finset.Icc sMin (n / 2), _ := Finset.sum_le_sum hs_bound
    _ ≤ ((n : ℝ) + 1) * _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : ((Finset.Icc sMin (n / 2)).card : ℝ) ≤ (n : ℝ) + 1 := by
          have hs_sub : Finset.Icc sMin (n / 2) ⊆ Finset.range (n + 1) := fun t ht ↦
            Finset.mem_range.mpr (by rw [Finset.mem_Icc] at ht; omega)
          exact_mod_cast (Finset.card_le_card hs_sub).trans_eq (Finset.card_range (n + 1))
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

private lemma propB_M_exp_le {n k M : ℕ} (hk : 2 ≤ k) (hn_pos : 0 < (n : ℝ))
    (hM_pos : 1 ≤ M) {L G A_k η : ℝ} (hL250 : 250 ≤ L) (hη_pos : 0 < η)
    (hlogn_pos : 0 < G) (hL_pos : 0 < L) (hL2G : L ^ 2 / G ≤ 6 / L)
    (hL_CL : 24 * 10004 * (|A_k| + 2) / η ≤ L)
    (hM_real_ge : (n : ℝ) * L / G ≤ (M : ℝ)) (hM_le_nLG : (M : ℝ) ≤ 10003 * (n : ℝ) * L / G)
    (hA_def : A_k = Real.log (800 * (4 : ℝ) ^ (k - 2)) + 2 * Real.log (Real.exp 1 * (k : ℝ)))
    (hL_def : L = Real.log G) :
    (800 * (4 : ℝ) ^ (k - 2)) ^ M * ((Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M) ^ 2 ≤
      Real.exp ((η / 4) * (n : ℝ)) := by
  have hratio : Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ) ≤ Real.exp 1 * (k : ℝ) * G := by
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    rw [div_le_iff₀ hM_pos_r]
    have hL1 : 1 ≤ L := by linarith only [hL250]
    have hn_le_nL : (n : ℝ) ≤ (n : ℝ) * L := le_mul_of_one_le_right hn_pos.le hL1
    calc Real.exp 1 * (k : ℝ) * (n : ℝ)
        = Real.exp 1 * (k : ℝ) * G * ((n : ℝ) / G) := by field_simp [hlogn_pos.ne']
      _ ≤ Real.exp 1 * (k : ℝ) * G * ((n : ℝ) * L / G) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn_le_nL hlogn_pos.le)
              (by positivity)
      _ ≤ Real.exp 1 * (k : ℝ) * G * (M : ℝ) := mul_le_mul_of_nonneg_left hM_real_ge (by positivity)
  have hbase_le : (800 * (4 : ℝ) ^ (k - 2)) * (Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ 2 ≤
      (800 * (4 : ℝ) ^ (k - 2)) * (Real.exp 1 * (k : ℝ) * G) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 2) (by positivity)
  have hbase_pos : 0 < (800 * (4 : ℝ) ^ (k - 2)) * (Real.exp 1 * (k : ℝ) * G) ^ 2 := by positivity
  have hlog_base : Real.log ((800 * (4 : ℝ) ^ (k - 2)) * (Real.exp 1 * (k : ℝ) * G) ^ 2) =
      A_k + 2 * L := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [hA_def, hL_def, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) hlogn_pos.ne']
    ring
  have hpow_eq : ((800 * (4 : ℝ) ^ (k - 2)) * (Real.exp 1 * (k : ℝ) * G) ^ 2) ^ M =
      Real.exp ((M : ℝ) * (A_k + 2 * L)) := by
    rw [← Real.exp_log hbase_pos, hlog_base, ← Real.exp_nat_mul]
  have hexp_le : (M : ℝ) * (A_k + 2 * L) ≤ (η / 4) * (n : ℝ) := by
    have hL1 : 1 ≤ L := by linarith only [hL250]
    have h1 : A_k + 2 * L ≤ (|A_k| + 2) * L := by
      have hA : A_k ≤ |A_k| := le_abs_self A_k
      have hAL : |A_k| ≤ |A_k| * L := le_mul_of_one_le_right (abs_nonneg _) hL1
      linarith only [hA, hAL]
    have h2a : (M : ℝ) * (A_k + 2 * L) ≤ (M : ℝ) * ((|A_k| + 2) * L) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h2b : (M : ℝ) * ((|A_k| + 2) * L) ≤ (10003 * (n : ℝ) * L / G) * ((|A_k| + 2) * L) :=
      mul_le_mul_of_nonneg_right hM_le_nLG (by positivity)
    have h3 : (10003 * (n : ℝ) * L / G) * ((|A_k| + 2) * L) =
        10003 * (|A_k| + 2) * (n : ℝ) * (L ^ 2 / G) := by ring
    have h4 : 10003 * (|A_k| + 2) * (n : ℝ) * (L ^ 2 / G) ≤
        10003 * (|A_k| + 2) * (n : ℝ) * (6 / L) :=
      mul_le_mul_of_nonneg_left hL2G (by positivity)
    have h5 : 24 * 10004 * (|A_k| + 2) ≤ η * L :=
      ((div_le_iff₀ hη_pos).mp hL_CL).trans_eq (mul_comm L η)
    have h6 : 10003 * (|A_k| + 2) * (6 / L) ≤ η / 4 := by
      rw [mul_div_assoc', div_le_iff₀ hL_pos]; nlinarith only [abs_nonneg A_k, h5]
    calc (M : ℝ) * (A_k + 2 * L) ≤ (10003 * (n : ℝ) * L / G) * ((|A_k| + 2) * L) := h2a.trans h2b
      _ = 10003 * (|A_k| + 2) * (n : ℝ) * (L ^ 2 / G) := h3
      _ ≤ 10003 * (|A_k| + 2) * (n : ℝ) * (6 / L) := h4
      _ = (n : ℝ) * (10003 * (|A_k| + 2) * (6 / L)) := by ring
      _ ≤ (n : ℝ) * (η / 4) := mul_le_mul_of_nonneg_left h6 hn_pos.le
      _ = (η / 4) * (n : ℝ) := by ring
  calc (800 * (4 : ℝ) ^ (k - 2)) ^ M * ((Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M) ^ 2
      = ((800 * (4 : ℝ) ^ (k - 2)) * (Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ 2) ^ M := by
          rw [← pow_mul, mul_comm M 2, pow_mul, ← mul_pow]
    _ ≤ ((800 * (4 : ℝ) ^ (k - 2)) * (Real.exp 1 * (k : ℝ) * G) ^ 2) ^ M :=
          pow_le_pow_left₀ (by positivity) hbase_le M
    _ = Real.exp ((M : ℝ) * (A_k + 2 * L)) := hpow_eq
    _ ≤ Real.exp ((η / 4) * (n : ℝ)) := Real.exp_le_exp.mpr hexp_le

private lemma propB_M_bounds {n k : ℕ} (hk : 2 ≤ k) (hn100 : 100 ≤ n)
    (hL250 : 250 ≤ Real.log (Real.log (n : ℝ))) (hLk : (k : ℝ) ≤ Real.log (Real.log (n : ℝ))) :
    let L := Real.log (Real.log (n : ℝ))
    let G := Real.log (n : ℝ)
    let M : ℕ := k * mZero n k + k
    0 < G ∧ 0 < L ∧ L ^ 2 / G ≤ 6 / L ∧ 1 ≤ M ∧ (n : ℝ) * L / G ≤ (M : ℝ) ∧
      (M : ℝ) ≤ 10003 * (n : ℝ) * L / G ∧ (M : ℝ) ≤ (n : ℝ) ∧ 2 * M ≤ k * n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hlogn_ge : Real.exp 250 ≤ Real.log (n : ℝ) := by
    have := Real.exp_le_exp.mpr hL250
    rwa [Real.exp_log (by
      by_contra hle; push Not at hle
      have h1 : Real.log (n : ℝ) ≤ 1 := by linarith
      have h0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have : Real.log (Real.log (n : ℝ)) ≤ 0 := Real.log_nonpos h0 h1
      linarith)] at this
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 250) hlogn_ge
  set L := Real.log (Real.log (n : ℝ))
  set G := Real.log (n : ℝ)
  have hL3 : L ^ 3 / 6 ≤ G := by
    have := Real.pow_div_factorial_le_exp (x := L) hL_pos.le 3
    rw [Real.exp_log hlogn_pos] at this; simpa [Nat.factorial] using this
  have hLG : L / G ≤ 6 / L ^ 2 := by
    rw [div_le_div_iff₀ hlogn_pos (sq_pos_of_pos hL_pos)]
    calc L * L ^ 2 = L ^ 3 := by ring
      _ ≤ 6 * G := by linarith
  have hL2G : L ^ 2 / G ≤ 6 / L := by
    rw [div_le_div_iff₀ hlogn_pos hL_pos]
    calc L ^ 2 * L = L ^ 3 := by ring
      _ ≤ 6 * G := by linarith
  let M : ℕ := k * mZero n k + k
  have hM_pos : 1 ≤ M := by omega
  have hM_real_le : (M : ℝ) ≤ 10002 * (n : ℝ) * L / G + (k : ℝ) := by
    have hm : (mZero n k : ℝ) ≤ 10002 * (n : ℝ) * L / ((k : ℝ) * G) := by
      rw [mZero_def]
      exact Nat.floor_le (show 0 ≤ 10002 * (n : ℝ) * L / ((k : ℝ) * G) by positivity)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (M : ℝ) = (k : ℝ) * (mZero n k : ℝ) + (k : ℝ) := by push_cast [M]; rfl
      _ ≤ (k : ℝ) * (10002 * (n : ℝ) * L / ((k : ℝ) * G)) + (k : ℝ) := by gcongr
      _ = 10002 * (n : ℝ) * L / G + (k : ℝ) := by field_simp [hk0]
  have hM_real_ge : (n : ℝ) * L / G ≤ (M : ℝ) := by
    have hm_gt : 10002 * (n : ℝ) * L / ((k : ℝ) * G) ≤ (mZero n k : ℝ) + 1 := by
      rw [mZero_def]; exact (Nat.lt_floor_add_one (10002 * (n : ℝ) * L / ((k : ℝ) * G))).le
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (n : ℝ) * L / G = 1 * ((n : ℝ) * L / G) := (one_mul _).symm
      _ ≤ 10002 * ((n : ℝ) * L / G) := by gcongr; norm_num
      _ = (k : ℝ) * (10002 * (n : ℝ) * L / ((k : ℝ) * G)) := by field_simp [hk0]
      _ ≤ (k : ℝ) * ((mZero n k : ℝ) + 1) := by gcongr
      _ = (M : ℝ) := by push_cast [M]; ring
  have hkn_le : (k : ℝ) ≤ (n : ℝ) * L / G := by
    have hG_le_n : G ≤ (n : ℝ) := by linarith [Real.add_one_le_exp G, Real.exp_log hn_pos]
    rw [le_div_iff₀ hlogn_pos]
    calc (k : ℝ) * G ≤ L * (n : ℝ) := mul_le_mul hLk hG_le_n hlogn_pos.le (by positivity)
      _ = (n : ℝ) * L := by ring
  have hM_le_nLG : (M : ℝ) ≤ 10003 * (n : ℝ) * L / G := by
    have h10003 : 10003 * (n : ℝ) * L / G = 10002 * (n : ℝ) * L / G + (n : ℝ) * L / G := by ring
    linarith
  have hM_le_n : (M : ℝ) ≤ (n : ℝ) := by
    have h1 : L / G ≤ 1 / 10003 := by
      refine hLG.trans ?_; rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) (by norm_num)]; nlinarith
    calc (M : ℝ) ≤ 10003 * (n : ℝ) * (L / G) := by simpa [mul_div_assoc] using hM_le_nLG
      _ ≤ 10003 * (n : ℝ) * (1 / 10003) := by gcongr
      _ = (n : ℝ) := by ring
  have hM_half : 2 * M ≤ k * n := by
    have hMr : (2 * M : ℝ) ≤ (k * n : ℝ) := by
      have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    exact_mod_cast hMr
  exact ⟨hlogn_pos, hL_pos, hL2G, hM_pos, hM_real_ge, hM_le_nLG, hM_le_n, hM_half⟩

private lemma expansion_propB_whp (k : ℕ) (hk : 2 ≤ k) :
    Whp fun n ↦ (kOutInjProb n k).real
      {f : OutInjChoice n k | ∀ (m : ℕ) (U : Finset (Fin n)),
        1 ≤ m → m ≤ mZero n k → n / (200 * 4 ^ (k - 2)) ≤ U.card → U.card ≤ n / 2 →
        k * m + k < outInjEdgeCutCount f U} := by
  classical
  let δ : ℝ := 1 / (400 * 4 ^ (k - 2))
  have hδ0 : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := by
    have : (1 : ℝ) ≤ 4 ^ (k - 2) := one_le_pow₀ (by norm_num)
    dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hδ1 : δ < 1 := by linarith
  let η : ℝ := -(max (δ * Real.log δ + (1 - δ) * Real.log (1 - δ)) (-(Real.log 2)))
  have hη_pos : 0 < η := by
    have hlogδ : Real.log δ < 0 := Real.log_neg hδ0 hδ1
    have hlog1δ : Real.log (1 - δ) < 0 := Real.log_neg (by linarith) (by linarith)
    have h1 : δ * Real.log δ + (1 - δ) * Real.log (1 - δ) < 0 := by nlinarith
    have h2 : -(Real.log 2) < 0 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    dsimp [η]; linarith [max_lt h1 h2]
  have hη_bound : ∀ x : ℝ, δ ≤ x → x ≤ 1 / 2 →
      x * Real.log x + (1 - x) * Real.log (1 - x) ≤ -η := fun x hx1 hx2 ↦ by
    dsimp [η]; linarith [binary_entropy_neg_le_max hδ0 hδ4 hx1 hx2]
  let A_k : ℝ := Real.log (800 * (4 : ℝ) ^ (k - 2)) + 2 * Real.log (Real.exp 1 * (k : ℝ))
  let C_L : ℝ := max (max 250 (k : ℝ)) (24 * 10004 * (|A_k| + 2) / η)
  have hloglog_ev : ∀ᶠ n : ℕ in Filter.atTop, C_L ≤ Real.log (Real.log (n : ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (Filter.eventually_ge_atTop C_L)
  apply Whp.of_one_sub_tendsto_zero
  let C_pre : ℝ := 48 * (4 / η) ^ 3 * Real.exp (2 * (k : ℝ) ^ 2)
  have htend : Filter.Tendsto (fun n : ℕ ↦ C_pre * Real.exp (-(η / 2) * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun n : ℕ ↦ -(η / 2) * (n : ℝ)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    have : IsProbabilityMeasure (kOutInjProb n k) := isProbabilityMeasure_kOutInjProb (by omega)
    linarith [measureReal_le_one (μ := kOutInjProb n k)
      (s := {f | ∀ (m : ℕ) (U : Finset (Fin n)),
        1 ≤ m → m ≤ mZero n k → n / (200 * 4 ^ (k - 2)) ≤ U.card → U.card ≤ n / 2 →
        k * m + k < outInjEdgeCutCount f U})]
  · filter_upwards [hloglog_ev,
        Filter.eventually_ge_atTop (max 100 (400 * 4 ^ (k - 2) + 2 * k + 1))]
      with n hL hn
    have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hn
    have hn400 : 400 * 4 ^ (k - 2) ≤ n := by have := le_trans (le_max_right _ _) hn; omega
    have hn2k : 2 * k ≤ n := by have := le_trans (le_max_right _ _) hn; omega
    have hnk : k ≤ n - 1 := by omega
    have : IsProbabilityMeasure (kOutInjProb n k) := isProbabilityMeasure_kOutInjProb hnk
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hL250 : 250 ≤ Real.log (Real.log (n : ℝ)) :=
      (le_trans (le_max_left _ _) (le_max_left _ _)).trans hL
    have hLk : (k : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hL
    have hL_CL : 24 * 10004 * (|A_k| + 2) / η ≤ Real.log (Real.log (n : ℝ)) :=
      (le_max_right _ _).trans hL
    set L := Real.log (Real.log (n : ℝ))
    set G := Real.log (n : ℝ)
    let M : ℕ := k * mZero n k + k
    obtain ⟨hlogn_pos, hL_pos, hL2G, hM_pos, hM_real_ge, hM_le_nLG, hM_le_n, hM_half⟩ :=
      propB_M_bounds hk hn100 hL250 hLk
    have h_ev_sub : ({f : OutInjChoice n k | ∀ (m : ℕ) (U : Finset (Fin n)),
          1 ≤ m → m ≤ mZero n k → n / (200 * 4 ^ (k - 2)) ≤ U.card → U.card ≤ n / 2 →
          k * m + k < outInjEdgeCutCount f U})ᶜ ⊆
        {f : OutInjChoice n k | ∃ U : Finset (Fin n),
          n / (200 * 4 ^ (k - 2)) ≤ U.card ∧ U.card ≤ n / 2 ∧
          outInjEdgeCutCount f U ≤ M} := fun f hf ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hf
      obtain ⟨m, U, hm1, hmm, hU1, hU2, hcut⟩ := hf
      have hkm_le : k * m + k ≤ M := by
        dsimp [M]; exact Nat.add_le_add_right (Nat.mul_le_mul_left k hmm) k
      exact ⟨U, hU1, hU2, hcut.trans hkm_le⟩
    have hB := expansion_propB_prob_bound hk hnk hn2k hn400 hM_pos hM_half hη_bound
    have hpoly_exp : ((M + 1 : ℝ) ^ 2 * ((n : ℝ) + 1)) ≤
        48 * (4 / η) ^ 3 * Real.exp ((η / 4) * (n : ℝ)) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have h1 : (M + 1 : ℝ) ≤ 2 * (n : ℝ) := by linarith
      have h2 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      have h8n3 : (M + 1 : ℝ) ^ 2 * ((n : ℝ) + 1) ≤ 8 * (n : ℝ) ^ 3 := by
        calc (M + 1 : ℝ) ^ 2 * ((n : ℝ) + 1) ≤ (2 * (n : ℝ)) ^ 2 * (2 * (n : ℝ)) := by gcongr
          _ = 8 * (n : ℝ) ^ 3 := by ring
      have hy3 : ((η / 4) * (n : ℝ)) ^ 3 / 6 ≤ Real.exp ((η / 4) * (n : ℝ)) := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp
          (x := (η / 4) * (n : ℝ)) (by positivity) 3
      calc (M + 1 : ℝ) ^ 2 * ((n : ℝ) + 1) ≤ 8 * (n : ℝ) ^ 3 := h8n3
        _ = 48 * (4 / η) ^ 3 * (((η / 4) * (n : ℝ)) ^ 3 / 6) := by
            field_simp [hη_pos.ne']; ring
        _ ≤ 48 * (4 / η) ^ 3 * Real.exp ((η / 4) * (n : ℝ)) := by gcongr
    have hM_exp := propB_M_exp_le hk hn_pos hM_pos hL250 hη_pos hlogn_pos hL_pos hL2G hL_CL
      hM_real_ge hM_le_nLG rfl rfl
    have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith only [this]
    have hexp_decay : Real.exp (-((k - 1 : ℝ) * η * (n : ℝ))) ≤ Real.exp (-(η * (n : ℝ))) :=
      Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_right hk1_ge1 (mul_nonneg hη_pos.le hn_pos.le)
        linarith only [this])
    have huniv : (kOutInjProb n k).real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    have hstep1 : 1 - (kOutInjProb n k).real {f | ∀ (m : ℕ) (U : Finset (Fin n)),
            1 ≤ m → m ≤ mZero n k → n / (200 * 4 ^ (k - 2)) ≤ U.card → U.card ≤ n / 2 →
            k * m + k < outInjEdgeCutCount f U} ≤
        ((M + 1 : ℝ) ^ 2 * Real.exp (2 * (k : ℝ) ^ 2) *
          (800 * (4 : ℝ) ^ (k - 2)) ^ M *
          ((Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M) ^ 2 * ((n : ℝ) + 1)) *
          Real.exp (-((k - 1 : ℝ) * η * (n : ℝ))) := by
      have hc_eq : 1 - (kOutInjProb n k).real {f | ∀ (m : ℕ) (U : Finset (Fin n)),
            1 ≤ m → m ≤ mZero n k → n / (200 * 4 ^ (k - 2)) ≤ U.card → U.card ≤ n / 2 →
            k * m + k < outInjEdgeCutCount f U} =
          (kOutInjProb n k).real ({f | ∀ (m : ℕ) (U : Finset (Fin n)),
            1 ≤ m → m ≤ mZero n k → n / (200 * 4 ^ (k - 2)) ≤ U.card → U.card ≤ n / 2 →
            k * m + k < outInjEdgeCutCount f U})ᶜ := by
        rw [measureReal_compl MeasurableSet.of_discrete, huniv]
      rw [hc_eq]
      exact (measureReal_mono (h₂ := measure_ne_top _ _) h_ev_sub).trans hB
    refine hstep1.trans ?_
    have hpre_eq : ((M + 1 : ℝ) ^ 2 * Real.exp (2 * (k : ℝ) ^ 2) *
          (800 * (4 : ℝ) ^ (k - 2)) ^ M *
          ((Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M) ^ 2 * ((n : ℝ) + 1)) *
          Real.exp (-((k - 1 : ℝ) * η * (n : ℝ))) =
        Real.exp (2 * (k : ℝ) ^ 2) * ((M + 1 : ℝ) ^ 2 * ((n : ℝ) + 1)) *
          ((800 * (4 : ℝ) ^ (k - 2)) ^ M *
            ((Real.exp 1 * (k : ℝ) * (n : ℝ) / (M : ℝ)) ^ M) ^ 2) *
          Real.exp (-((k - 1 : ℝ) * η * (n : ℝ))) := by ring
    rw [hpre_eq]
    have hm1 := mul_le_mul_of_nonneg_left hpoly_exp (Real.exp_pos (2 * (k : ℝ) ^ 2)).le
    have hm2 := mul_le_mul hm1 hM_exp (by positivity) (by positivity)
    have hm3 := mul_le_mul hm2 hexp_decay (Real.exp_pos (-((k - 1 : ℝ) * η * (n : ℝ)))).le
      (by positivity)
    refine hm3.trans_eq ?_
    calc Real.exp (2 * (k : ℝ) ^ 2) * (48 * (4 / η) ^ 3 * Real.exp ((η / 4) * (n : ℝ))) *
          Real.exp ((η / 4) * (n : ℝ)) * Real.exp (-(η * (n : ℝ)))
        = C_pre * (Real.exp ((η / 4) * (n : ℝ)) * Real.exp ((η / 4) * (n : ℝ)) *
            Real.exp (-(η * (n : ℝ)))) := by dsimp [C_pre]; ring
      _ = C_pre * Real.exp (-(η / 2) * (n : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- For every fixed $k \ge 2$, w.h.p. in $G_{k\text{-out}}(n)$, for every $1 \le m \le m_0(n, k)$
and every $U \subseteq [n]$ with $9m \le |U| \le n / 2$, `outEdgeCutCount S U > k * m + k`
(and in particular `> k * m`). -/
theorem expansion_small_sets_whp (k : ℕ) (hk : 2 ≤ k) :
    Whp fun n ↦ (kOutProb n k).real
      {S | ∀ (m : ℕ) (U : Finset (Fin n)),
        1 ≤ m → m ≤ mZero n k → 9 * m ≤ U.card → U.card ≤ n / 2 →
        k * m + k < outEdgeCutCount S U} := by
  classical
  let A_const : ℝ := (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 4 +
    (Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5 * 22 + 1
  have hpropA : Whp fun n ↦ (kOutInjProb n k).real
      {f | ∀ (m : ℕ) (U : Finset (Fin n)),
        1 ≤ m → 9 * m ≤ U.card → U.card ≤ n / (200 * 4 ^ (k - 2)) →
        k * m + k < outInjEdgeCutCount f U} := by
    apply Whp.of_one_sub_tendsto_zero
    have htend : Filter.Tendsto (fun n : ℕ ↦ A_const / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
      have : IsProbabilityMeasure (kOutInjProb n k) := isProbabilityMeasure_kOutInjProb (by omega)
      linarith [measureReal_le_one (μ := kOutInjProb n k)
        (s := {f | ∀ (m : ℕ) (U : Finset (Fin n)),
          1 ≤ m → 9 * m ≤ U.card → U.card ≤ n / (200 * 4 ^ (k - 2)) →
          k * m + k < outInjEdgeCutCount f U})]
    · filter_upwards [Filter.eventually_ge_atTop
          (max 22500 ((Nat.ceil (64 * Real.exp 1 ^ 2 * 4 ^ (k - 2))) ^ 2 + 200 * 4 ^ (k - 2)))]
        with n hn
      have hnk : k ≤ n - 1 := by
        have h22 : 22500 ≤ n := le_trans (le_max_left _ _) hn
        have hnc : 200 * 4 ^ (k - 2) ≤ n := by
          have := le_trans (le_max_right _ _) hn; omega
        have h4 := nat_le_four_pow_sub_two_add_two k hk
        omega
      have : IsProbabilityMeasure (kOutInjProb n k) := isProbabilityMeasure_kOutInjProb hnk
      have huniv : (kOutInjProb n k).real Set.univ = 1 := by
        rw [measureReal_def, measure_univ, ENNReal.toReal_one]
      have hsub : ({f : OutInjChoice n k | ∀ (m : ℕ) (U : Finset (Fin n)),
            1 ≤ m → 9 * m ≤ U.card → U.card ≤ n / (200 * 4 ^ (k - 2)) →
            k * m + k < outInjEdgeCutCount f U})ᶜ ⊆
          {f : OutInjChoice n k | ∃ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m ∧ 9 * m ≤ U.card ∧
            U.card ≤ n / (200 * 4 ^ (k - 2)) ∧ outInjEdgeCutCount f U ≤ k * m + k} := by
        intro f hf
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hf
        obtain ⟨m, U, h1, h2, h3, h4⟩ := hf
        exact ⟨m, U, h1, h2, h3, h4⟩
      calc 1 - (kOutInjProb n k).real {f | ∀ (m : ℕ) (U : Finset (Fin n)),
              1 ≤ m → 9 * m ≤ U.card → U.card ≤ n / (200 * 4 ^ (k - 2)) →
              k * m + k < outInjEdgeCutCount f U}
          = (kOutInjProb n k).real ({f | ∀ (m : ℕ) (U : Finset (Fin n)),
              1 ≤ m → 9 * m ≤ U.card → U.card ≤ n / (200 * 4 ^ (k - 2)) →
              k * m + k < outInjEdgeCutCount f U})ᶜ := by
            rw [measureReal_compl MeasurableSet.of_discrete, huniv]
        _ ≤ (kOutInjProb n k).real {f | ∃ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m ∧ 9 * m ≤ U.card ∧
              U.card ≤ n / (200 * 4 ^ (k - 2)) ∧ outInjEdgeCutCount f U ≤ k * m + k} :=
            measureReal_mono (h₂ := measure_ne_top _ _) hsub
        _ ≤ A_const / (n : ℝ) := expansion_propA_le hk hn
  have hprob : ∀ᶠ n : ℕ in Filter.atTop, IsProbabilityMeasure (kOutInjProb n k) := by
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    exact isProbabilityMeasure_kOutInjProb (by omega)
  have hboth := Whp.and_prob (fun n ↦ kOutInjProb n k) hprob
    (Filter.Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete)
    hpropA (expansion_propB_whp k hk)
  refine Whp.mono hboth ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    have hnk : k ≤ n - 1 := by omega
    have : IsProbabilityMeasure (kOutInjProb n k) := isProbabilityMeasure_kOutInjProb hnk
    rw [kOutProb_real_eq_kOutInjProb hnk]
    refine measureReal_mono (h₂ := measure_ne_top _ _) fun f hf ↦ ?_
    rcases hf with ⟨hfA, hfB⟩
    intro m U hm1 hmm h9m hU2
    rw [outEdgeCutCount_forgetOrder_eq]
    by_cases hU_split : U.card ≤ n / (200 * 4 ^ (k - 2))
    · exact hfA m U hm1 h9m hU_split
    · exact hfB m U hm1 hmm (by omega) hU2
  · filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    have : IsProbabilityMeasure (kOutProb n k) := isProbabilityMeasure_kOutProb (by omega)
    exact measureReal_le_one

/-- `edgeCutCount` formulation of `expansion_small_sets_whp`. -/
theorem edgeCutCount_expansion_small_sets_whp (k : ℕ) (hk : 2 ≤ k) :
    Whp fun n ↦ (kOutProb n k).real
      {S | ∀ (m : ℕ) (U : Finset (Fin n)),
        1 ≤ m → m ≤ mZero n k → 9 * m ≤ U.card → U.card ≤ n / 2 →
        k * m + k < edgeCutCount (outGraph S) U} := by
  refine Whp.mono (expansion_small_sets_whp k hk) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    have : IsProbabilityMeasure (kOutProb n k) := isProbabilityMeasure_kOutProb (by omega)
    refine measureReal_mono (h₂ := measure_ne_top _ _) fun S hS m U hm1 hmm h9m hU2 ↦ ?_
    rw [edgeCutCount_outGraph_eq]
    exact hS m U hm1 hmm h9m hU2
  · filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    have : IsProbabilityMeasure (kOutProb n k) := isProbabilityMeasure_kOutProb (by omega)
    exact measureReal_le_one

end Expansion

end Papers.arxiv_2210_01327
