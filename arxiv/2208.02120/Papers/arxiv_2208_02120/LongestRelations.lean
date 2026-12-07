module

public import Papers.arxiv_2208_02120.Defs

import PaperLib.GroupTheory.Braid.ArtinFaithfulness
import Mathlib.Tactic.Group

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Namanya, "Pure braid group
   presentations via longest elements", arXiv:2208.02120v3, https://arxiv.org/abs/2208.02120,
   DOI: https://doi.org/10.1016/j.jalgebra.2023.02.033. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Longest-Element Braid Identities, Commutator Relations, and Box Relations

This module formalizes Sections 2.2 and 3.1 of Caroline Namanya, *Pure braid group presentations
via longest elements* (`arXiv:2208.02120v3`):

1. **Longest-element factorizations and Artin pure generators (§2.2)**:
   - Lemma (`\ref{09 july 2021}`): ascending/descending factorizations and `braidRev` invariance
     of `subHalfTwist n i j`, together with both iterated-sweep products.
   - Corollary (`\ref{2nd 07 july 2021}`): the four recursive decompositions of
     `subFullTwist n i j` and iterated product expansions.
   - Proposition (`\ref{02 of 15 may 2022}`): expression of `artinPureGen n i j` in terms of four
     squared longest elements `subFullTwist`.
   - Corollary (`\ref{04 of 15 may 2022}`): generation of `pureSubgroup (n + 1)` by
     `{b | ∃ A : ConnSubgraph n, b = A.fullTwist}`.
2. **Commutator, power, and box relations (§3.1)**:
   - Lemma (`\ref{11 february 2022}`): commutation of `(s_n ⋯ s_1)(s_1 ⋯ s_n)` and
     `(s_1 ⋯ s_n)(s_n ⋯ s_1)` with interior subgraph half-twists.
   - Lemma (`\ref{03 march 2022}`): torus-power formulas
     `subFullTwist n i j = descProd n j i ^ (j - i + 2) = ascProd n i j ^ (j - i + 2)`.
   - Lemma (`\ref{2nd of 03 march 2022}`): two-step quadratic conjugation identities.
   - Notation (`\ref{03 april 2022}`), Lemma (`\ref{01 of 22 june 2022}`), and Corollary
     (`\ref{02 of 22 june 2022}`): general `frakC` and `frakD` sweep factorizations and the
     exchange identity `frakC = frakD`.
   - Proposition (`\ref{3 of 29 january 2022}`): far-commutativity, inclusion-commutativity, and
     the length-5 palindromic box relation on `subFullTwist` and `ConnSubgraph.fullTwist`.
-/

namespace Papers.arxiv_2208_02120

open TauCeti TauCeti.BraidGroup

public section

section LongestElementFactorizations

/-- **Lemma (`\ref{09 july 2021}`, right-descending factorization)**:
`ℓ_{i,j} = ℓ_{i,j-1} * (s_j ⋯ s_i)` for `1 ≤ i < j ≤ n`. -/
theorem subHalfTwist_eq_mul_descProd {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n) :
    subHalfTwist n i j = subHalfTwist n i (j - 1) * descProd n j i := by
  have hjm : j = (j - 1) + 1 := by omega
  nth_rw 1 [hjm]
  rw [subHalfTwist_succ_right h1 (by omega) (by omega), ← hjm]

/-- **Lemma (`\ref{09 july 2021}`, right-ascending factorization)**:
`ℓ_{i,j} = (s_i ⋯ s_j) * ℓ_{i,j-1}` for `1 ≤ i < j ≤ n`. -/
theorem subHalfTwist_eq_ascProd_mul {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n) :
    subHalfTwist n i j = ascProd n i j * subHalfTwist n i (j - 1) := by
  induction j, h2 using Nat.le_induction with
  | base =>
    rw [subHalfTwist_succ_right h1 le_rfl h3, show i + 1 - 1 = i by omega,
      subHalfTwist_self h1 (by omega), descProd_succ_left h1 (by omega), descProd_self h1,
      ascProd_succ_right h1 (by omega), ascProd_self h1, ← mul_assoc, genS_braid h1 h3]
  | succ j hij ih =>
    have hcomm : subHalfTwist n i (j - 1) * genS n (j + 1) =
        genS n (j + 1) * subHalfTwist n i (j - 1) :=
      (genS_comm_subHalfTwist (Or.inr (by omega))).symm
    rw [show j + 1 - 1 = j by omega]
    conv_lhs =>
      rw [subHalfTwist_succ_right h1 (by omega) h3, ih (by omega),
        descProd_succ_left h1 (by omega)]
      simp only [mul_assoc]
      rw [← mul_assoc (subHalfTwist n i (j - 1)), hcomm]
      simp only [← mul_assoc]
      rw [← ascProd_succ_right h1 (by omega), mul_assoc,
        ← subHalfTwist_eq_mul_descProd h1 hij (by omega)]

/-- Word reversal fixes every subgraph longest element `ℓ_{i,j}`. -/
@[simp]
theorem braidRev_subHalfTwist (n i j : ℕ) :
    braidRev n (subHalfTwist n i j) = subHalfTwist n i j := by
  by_cases h : 1 ≤ i ∧ i ≤ j ∧ j ≤ n
  · rcases h with ⟨h1, h2, h3⟩
    induction j, h2 using Nat.le_induction with
    | base => rw [subHalfTwist_self h1 h3, braidRev_genS]
    | succ j hij ih =>
      nth_rw 1 [subHalfTwist_succ_right h1 hij h3]
      rw [braidRev_mul, braidRev_descProd, ih (by omega)]
      have hsub := subHalfTwist_eq_ascProd_mul h1 (by omega : i < j + 1) h3
      rwa [show j + 1 - 1 = j by omega, eq_comm] at hsub
  · rw [subHalfTwist_def, ite_eq_right_of_eq_false _ _ (eq_false h), braidRev_one]

/-- Conjugation of an ascending sweep by `subHalfTwist n i j` reflects its indices about `i + j`
and reverses it to a descending sweep. -/
theorem subHalfTwist_mul_ascProd {n i j a b : ℕ} (h1 : 1 ≤ i) (hia : i ≤ a) (hab : a ≤ b)
    (hbj : b ≤ j) (hjn : j ≤ n) :
    subHalfTwist n i j * ascProd n a b =
      descProd n (i + j - a) (i + j - b) * subHalfTwist n i j := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [ascProd_self (by omega), descProd_self (by omega), subHalfTwist_mul_genS h1 hia hbj hjn]
  | succ b hab ih =>
    rw [ascProd_succ_right (by omega) (by omega), ← mul_assoc, ih (by omega), mul_assoc,
      subHalfTwist_mul_genS h1 (by omega) hbj hjn, ← mul_assoc,
      show i + j - b = i + j - (b + 1) + 1 by omega, ← descProd_succ_right (by omega) (by omega)]

/-- Conjugation of a descending sweep by `subHalfTwist n i j` reflects its indices about `i + j`
and reverses it to an ascending sweep. -/
theorem subHalfTwist_mul_descProd {n i j a b : ℕ} (h1 : 1 ≤ i) (hia : i ≤ a) (hab : a ≤ b)
    (hbj : b ≤ j) (hjn : j ≤ n) :
    subHalfTwist n i j * descProd n b a =
      ascProd n (i + j - b) (i + j - a) * subHalfTwist n i j := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [descProd_self (by omega), ascProd_self (by omega), subHalfTwist_mul_genS h1 hia hbj hjn]
  | succ b hab ih =>
    rw [descProd_succ_left (by omega) (by omega), ← mul_assoc,
      subHalfTwist_mul_genS h1 (by omega) hbj hjn, mul_assoc, ih (by omega), ← mul_assoc,
      show i + j - b = i + j - (b + 1) + 1 by omega, ← ascProd_succ_left (by omega) (by omega)]

private lemma subHalfTwist_left_factors_aux (n : ℕ) :
    ∀ d i j : ℕ, 1 ≤ i → i < j → j ≤ n → j - i ≤ d →
      subHalfTwist n i j = descProd n j i * subHalfTwist n (i + 1) j ∧
      subHalfTwist n i j = subHalfTwist n (i + 1) j * ascProd n i j
  | 0, _, _, _, _, _, hd => absurd hd (by omega)
  | d + 1, i, j, h1, h2, h3, hd => by
    have hconj : ∀ a b : ℕ, i ≤ a → a ≤ b → b ≤ j → b - a ≤ d →
        subHalfTwist n i j * subHalfTwist n a b =
          subHalfTwist n (i + j - b) (i + j - a) * subHalfTwist n i j := by
      intro a b hia hab hbj hba
      induction b, hab using Nat.le_induction with
      | base =>
        rw [subHalfTwist_self (by omega) (by omega), subHalfTwist_self (by omega) (by omega),
          subHalfTwist_mul_genS h1 hia hbj h3]
      | succ b hab ih =>
        have hstep := (subHalfTwist_left_factors_aux n d (i + j - (b + 1)) (i + j - a)
          (by omega) (by omega) (by omega) (by omega)).2
        rw [subHalfTwist_succ_right (by omega) hab (by omega), ← mul_assoc,
          ih (by omega) (by omega), mul_assoc,
          subHalfTwist_mul_descProd h1 hia (Nat.le_succ_of_le hab) hbj h3,
          show i + j - b = i + j - (b + 1) + 1 by omega, ← mul_assoc, ← hstep]
    have hmid : subHalfTwist n i j * subHalfTwist n i (j - 1) =
        subHalfTwist n (i + 1) j * subHalfTwist n i j := by
      simpa [show i + j - (j - 1) = i + 1 by omega, show i + j - i = j by omega] using
        hconj i (j - 1) le_rfl (by omega) (by omega) (by omega)
    have hma := subHalfTwist_mul_ascProd h1 le_rfl h2.le le_rfl h3
    rw [show i + j - i = j by omega, show i + j - j = i by omega] at hma
    have hsq : subHalfTwist n i j * subHalfTwist n i j =
        (descProd n j i * subHalfTwist n (i + 1) j) * subHalfTwist n i j := by
      nth_rw 2 [subHalfTwist_eq_ascProd_mul h1 h2 h3]
      rw [← mul_assoc, hma, mul_assoc, hmid, ← mul_assoc]
    have hL : subHalfTwist n i j = descProd n j i * subHalfTwist n (i + 1) j :=
      mul_right_cancel hsq
    have hR : subHalfTwist n i j = subHalfTwist n (i + 1) j * ascProd n i j := by
      have hrev := congrArg (braidRev n) hL
      simpa only [braidRev_subHalfTwist, braidRev_mul, braidRev_descProd] using hrev
    exact ⟨hL, hR⟩

/-- **Lemma (`\ref{09 july 2021}`, left-descending factorization)**:
`ℓ_{i,j} = (s_j ⋯ s_i) * ℓ_{i+1,j}` for `1 ≤ i < j ≤ n`. -/
theorem subHalfTwist_eq_descProd_mul_subHalfTwist_left {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j)
    (h3 : j ≤ n) :
    subHalfTwist n i j = descProd n j i * subHalfTwist n (i + 1) j :=
  (subHalfTwist_left_factors_aux n (j - i) i j h1 h2 h3 le_rfl).1

/-- **Lemma (`\ref{09 july 2021}`, left-ascending factorization)**:
`ℓ_{i,j} = ℓ_{i+1,j} * (s_i ⋯ s_j)` for `1 ≤ i < j ≤ n`. -/
theorem subHalfTwist_eq_subHalfTwist_left_mul_ascProd {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j)
    (h3 : j ≤ n) :
    subHalfTwist n i j = subHalfTwist n (i + 1) j * ascProd n i j :=
  (subHalfTwist_left_factors_aux n (j - i) i j h1 h2 h3 le_rfl).2

/-- Conjugation of any subinterval half-twist `ℓ_{a,b}` (`i ≤ a ≤ b ≤ j`) by `ℓ_{i,j}` reflects
the interval endpoints across `i + j`. -/
theorem subHalfTwist_mul_subHalfTwist {n i j a b : ℕ} (h1 : 1 ≤ i) (hia : i ≤ a) (hab : a ≤ b)
    (hbj : b ≤ j) (hjn : j ≤ n) :
    subHalfTwist n i j * subHalfTwist n a b =
      subHalfTwist n (i + j - b) (i + j - a) * subHalfTwist n i j := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [subHalfTwist_self (by omega) (by omega), subHalfTwist_self (by omega) (by omega),
      subHalfTwist_mul_genS h1 hia hbj hjn]
  | succ b hab ih =>
    rw [subHalfTwist_succ_right (by omega) hab (by omega), ← mul_assoc, ih (by omega), mul_assoc,
      subHalfTwist_mul_descProd h1 hia (Nat.le_succ_of_le hab) hbj hjn,
      show i + j - b = i + j - (b + 1) + 1 by omega, ← mul_assoc,
      ← subHalfTwist_eq_subHalfTwist_left_mul_ascProd (by omega) (by omega) (by omega)]

/-- **Lemma (`\ref{09 july 2021}`, first iterated-sweep formula)**:
`ℓ_{i,j} = (s_i)(s_{i+1} s_i) ⋯ (s_j ⋯ s_i)` for `1 ≤ i ≤ j ≤ n`. -/
theorem subHalfTwist_eq_list_prod_descProd {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ n) :
    subHalfTwist n i j =
      ((List.range (j + 1 - i)).map (fun k ↦ descProd n (i + k) i)).prod := by
  induction j, h2 using Nat.le_induction with
  | base => simp [subHalfTwist_self h1 h3, descProd_self h1]
  | succ j hij ih =>
    rw [show j + 1 + 1 - i = (j + 1 - i) + 1 by omega, List.range_succ, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton, ← ih (by omega),
      show i + (j + 1 - i) = j + 1 by omega, ← subHalfTwist_succ_right h1 hij h3]

/-- **Lemma (`\ref{09 july 2021}`, second iterated-sweep formula)**:
`ℓ_{i,j} = (s_j)(s_{j-1} s_j) ⋯ (s_i ⋯ s_j)` for `1 ≤ i ≤ j ≤ n`. -/
theorem subHalfTwist_eq_list_prod_ascProd {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ n) :
    subHalfTwist n i j =
      ((List.range (j + 1 - i)).map (fun k ↦ ascProd n (j - k) j)).prod := by
  obtain ⟨d, hd⟩ : ∃ d, j - i = d := ⟨_, rfl⟩
  induction d generalizing i with
  | zero =>
    have heq : i = j := by omega
    subst heq
    simp [subHalfTwist_self h1 h3, ascProd_self h1]
  | succ d ih =>
    rw [show j + 1 - i = (j - i) + 1 by omega, List.range_succ, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton,
      show j - i = j + 1 - (i + 1) by omega, ← ih (by omega) (by omega) (by omega),
      show j - (j + 1 - (i + 1)) = i by omega,
      ← subHalfTwist_eq_subHalfTwist_left_mul_ascProd h1 (by omega) h3]

private lemma braidRev_subFullTwist (n i j : ℕ) :
    braidRev n (subFullTwist n i j) = subFullTwist n i j := by
  rw [subFullTwist_def, braidRev_pow, braidRev_subHalfTwist]

/-- **Corollary (`\ref{2nd 07 july 2021}`, formula 1)**:
`ℓ_{i,j}^2 = (s_j ⋯ s_i)(s_i ⋯ s_j) ℓ_{i,j-1}^2` for `1 ≤ i < j ≤ n`. -/
theorem subFullTwist_eq_desc_asc_mul {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n) :
    subFullTwist n i j = descProd n j i * ascProd n i j * subFullTwist n i (j - 1) := by
  rw [subFullTwist_def, subFullTwist_def, sq, sq]
  nth_rw 1 [subHalfTwist_eq_descProd_mul_subHalfTwist_left h1 h2 h3]
  rw [subHalfTwist_eq_ascProd_mul h1 h2 h3, mul_assoc, ← mul_assoc (subHalfTwist n (i + 1) j),
    ← subHalfTwist_eq_subHalfTwist_left_mul_ascProd h1 h2 h3,
    subHalfTwist_eq_ascProd_mul h1 h2 h3]
  simp only [mul_assoc]

/-- **Corollary (`\ref{2nd 07 july 2021}`, formula 2)**:
`ℓ_{i,j}^2 = (s_i ⋯ s_j)(s_j ⋯ s_i) ℓ_{i+1,j}^2` for `1 ≤ i < j ≤ n`. -/
theorem subFullTwist_eq_asc_desc_mul {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n) :
    subFullTwist n i j = ascProd n i j * descProd n j i * subFullTwist n (i + 1) j := by
  rw [subFullTwist_def, subFullTwist_def, sq, sq]
  nth_rw 1 [subHalfTwist_eq_ascProd_mul h1 h2 h3]
  rw [subHalfTwist_eq_descProd_mul_subHalfTwist_left h1 h2 h3, mul_assoc,
    ← mul_assoc (subHalfTwist n i (j - 1)), ← subHalfTwist_eq_mul_descProd h1 h2 h3,
    subHalfTwist_eq_descProd_mul_subHalfTwist_left h1 h2 h3]
  simp only [mul_assoc]

/-- **Corollary (`\ref{2nd 07 july 2021}`, formula 3)**:
`ℓ_{i,j}^2 = ℓ_{i,j-1}^2 (s_j ⋯ s_i)(s_i ⋯ s_j)` for `1 ≤ i < j ≤ n`. -/
theorem subFullTwist_eq_mul_desc_asc {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n) :
    subFullTwist n i j = subFullTwist n i (j - 1) * descProd n j i * ascProd n i j := by
  have h := congrArg (braidRev n) (subFullTwist_eq_desc_asc_mul h1 h2 h3)
  simpa only [braidRev_subFullTwist, braidRev_mul, braidRev_descProd, braidRev_ascProd,
    mul_assoc] using h

/-- **Corollary (`\ref{2nd 07 july 2021}`, formula 4)**:
`ℓ_{i,j}^2 = ℓ_{i+1,j}^2 (s_i ⋯ s_j)(s_j ⋯ s_i)` for `1 ≤ i < j ≤ n`. -/
theorem subFullTwist_eq_mul_asc_desc {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n) :
    subFullTwist n i j = subFullTwist n (i + 1) j * ascProd n i j * descProd n j i := by
  have h := congrArg (braidRev n) (subFullTwist_eq_asc_desc_mul h1 h2 h3)
  simpa only [braidRev_subFullTwist, braidRev_mul, braidRev_descProd, braidRev_ascProd,
    mul_assoc] using h

end LongestElementFactorizations

section IteratedTwistsAndPureGen

/-- Iterated product `(s_k ⋯ s_i^2 ⋯ s_k) ⋯ (s_{j+1} ⋯ s_i^2 ⋯ s_{j+1})` (`k - j` factors). -/
def conjDescAscProd (n i j k : ℕ) : BraidGroup (n + 1) :=
  ((List.range (k - j)).map (fun t ↦ descProd n (k - t) i * ascProd n i (k - t))).prod

theorem conjDescAscProd_def (n i j k : ℕ) :
    conjDescAscProd n i j k =
      ((List.range (k - j)).map (fun t ↦ descProd n (k - t) i * ascProd n i (k - t))).prod :=
  (rfl)

/-- Iterated product `(s_{j+1} ⋯ s_p^2 ⋯ s_{j+1}) ⋯ (s_a ⋯ s_p^2 ⋯ s_a)` (`j + 2 - a`
factors). -/
def conjAscDescProd (n a j p : ℕ) : BraidGroup (n + 1) :=
  ((List.range (j + 2 - a)).map
    (fun t ↦ ascProd n (j + 1 - t) p * descProd n p (j + 1 - t))).prod

theorem conjAscDescProd_def (n a j p : ℕ) :
    conjAscDescProd n a j p =
      ((List.range (j + 2 - a)).map
        (fun t ↦ ascProd n (j + 1 - t) p * descProd n p (j + 1 - t))).prod :=
  (rfl)

theorem conjDescAscProd_self (n i j : ℕ) : conjDescAscProd n i j j = 1 := by
  simp [conjDescAscProd_def]

theorem conjDescAscProd_succ_right {n i j k : ℕ} (hjk : j ≤ k) :
    conjDescAscProd n i j (k + 1) =
      (descProd n (k + 1) i * ascProd n i (k + 1)) * conjDescAscProd n i j k := by
  rw [conjDescAscProd_def, conjDescAscProd_def,
    show k + 1 - j = 1 + (k - j) by omega, List.range_add, List.map_append, List.prod_append]
  simp only [List.range_one, List.map_singleton, List.prod_singleton, Nat.sub_zero, List.map_map,
    Function.comp_def]
  congr 1
  refine congrArg List.prod (List.map_congr_left fun t _ ↦ ?_)
  rw [show k + 1 - (1 + t) = k - t by omega]

theorem conjAscDescProd_of_gt {n a j p : ℕ} (h : j + 2 ≤ a) :
    conjAscDescProd n a j p = 1 := by
  rw [conjAscDescProd_def, show j + 2 - a = 0 by omega, List.range_zero, List.map_nil,
    List.prod_nil]

theorem conjAscDescProd_succ_left {n a j p : ℕ} (ha : a ≤ j + 1) :
    conjAscDescProd n a j p =
      conjAscDescProd n (a + 1) j p * (ascProd n a p * descProd n p a) := by
  rw [conjAscDescProd_def, conjAscDescProd_def,
    show j + 2 - a = (j + 2 - (a + 1)) + 1 by omega, List.range_succ, List.map_append,
    List.map_singleton, List.prod_append, List.prod_singleton,
    show j + 1 - (j + 2 - (a + 1)) = a by omega]

private lemma commute_ascProd_of_genS {n a b : ℕ} {z : BraidGroup (n + 1)}
    (h : ∀ k, a ≤ k → k ≤ b → Commute (genS n k) z) : Commute (ascProd n a b) z := by
  by_cases hab : 1 ≤ a ∧ a ≤ b
  · rcases hab with ⟨ha1, hab⟩
    induction b, hab using Nat.le_induction with
    | base => rw [ascProd_self ha1]; exact h a le_rfl le_rfl
    | succ b hle ih =>
      rw [ascProd_succ_right ha1 (by omega)]
      exact (ih fun k hk1 hk2 ↦ h k hk1 (by omega)).mul_left (h (b + 1) (by omega) le_rfl)
  · rw [ascProd_def, ite_eq_right_of_eq_false _ _ (eq_false hab)]; exact Commute.one_left _

private lemma commute_descProd_of_genS {n a b : ℕ} {z : BraidGroup (n + 1)}
    (h : ∀ k, a ≤ k → k ≤ b → Commute (genS n k) z) : Commute (descProd n b a) z := by
  by_cases hab : 1 ≤ a ∧ a ≤ b
  · rcases hab with ⟨ha1, hab⟩
    induction b, hab using Nat.le_induction with
    | base => rw [descProd_self ha1]; exact h a le_rfl le_rfl
    | succ b hle ih =>
      rw [descProd_succ_left ha1 (by omega)]
      exact (h (b + 1) (by omega) le_rfl).mul_left (ih fun k hk1 hk2 ↦ h k hk1 (by omega))
  · rw [descProd_def, ite_eq_right_of_eq_false _ _ (eq_false hab)]; exact Commute.one_left _

theorem commute_subFullTwist_of_sub {n a b c d : ℕ} (h1 : 1 ≤ c) (hca : c ≤ a) (hab : a ≤ b)
    (hbd : b ≤ d) (hdn : d ≤ n) :
    Commute (subFullTwist n a b) (subFullTwist n c d) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [subFullTwist_self (by omega) (by omega)]
    exact (commute_genS_subFullTwist h1 hca hbd hdn).pow_left 2
  | succ b hab ih =>
    rw [subFullTwist_eq_desc_asc_mul (by omega) (by omega) (by omega),
      show b + 1 - 1 = b by omega]
    have hcd := commute_descProd_of_genS (a := a) (b := b + 1) fun m hm1 hm2 ↦
      commute_genS_subFullTwist h1 (by omega) (by omega) hdn
    have hca' := commute_ascProd_of_genS (a := a) (b := b + 1) fun m hm1 hm2 ↦
      commute_genS_subFullTwist h1 (by omega) (by omega) hdn
    exact (hcd.mul_left hca').mul_left (ih (by omega))

theorem subFullTwist_eq_conjDescAscProd_mul {n i j k : ℕ} (h1 : 1 ≤ i) (hij : i ≤ j)
    (hjk : j ≤ k) (hkn : k ≤ n) :
    subFullTwist n i k = conjDescAscProd n i j k * subFullTwist n i j := by
  induction k, hjk using Nat.le_induction with
  | base => rw [conjDescAscProd_self, one_mul]
  | succ k hjk ih =>
    rw [subFullTwist_eq_desc_asc_mul h1 (by omega) hkn, show k + 1 - 1 = k by omega,
      ih (by omega), ← mul_assoc, ← conjDescAscProd_succ_right hjk]

theorem subFullTwist_eq_mul_conjDescAscProd {n i j k : ℕ} (h1 : 1 ≤ i) (hij : i ≤ j)
    (hjk : j ≤ k) (hkn : k ≤ n) :
    subFullTwist n i k = subFullTwist n i j * conjDescAscProd n i j k := by
  have hcomm := (commute_subFullTwist_of_sub h1 le_rfl hij hjk hkn).eq
  apply mul_right_cancel (b := subFullTwist n i j)
  rw [← hcomm, mul_assoc, ← subFullTwist_eq_conjDescAscProd_mul h1 hij hjk hkn]

theorem subFullTwist_eq_mul_conjAscDescProd {n a j p : ℕ} (h1 : 1 ≤ a) (haj : a ≤ j + 2)
    (hjp : j + 2 ≤ p) (hpn : p ≤ n) :
    subFullTwist n a p = subFullTwist n (j + 2) p * conjAscDescProd n a j p := by
  obtain ⟨d, hd⟩ : ∃ d, j + 2 - a = d := ⟨_, rfl⟩
  induction d generalizing a with
  | zero =>
    have heq : a = j + 2 := by omega
    subst heq
    rw [conjAscDescProd_of_gt le_rfl, mul_one]
  | succ d ih =>
    rw [subFullTwist_eq_mul_asc_desc h1 (by omega) hpn, ih (by omega) (by omega) (by omega),
      mul_assoc, mul_assoc, ← conjAscDescProd_succ_left (by omega)]

theorem subFullTwist_eq_conjAscDescProd_mul {n a j p : ℕ} (h1 : 1 ≤ a) (haj : a ≤ j + 2)
    (hjp : j + 2 ≤ p) (hpn : p ≤ n) :
    subFullTwist n a p = conjAscDescProd n a j p * subFullTwist n (j + 2) p := by
  have hcomm := (commute_subFullTwist_of_sub h1 haj hjp le_rfl hpn).eq
  apply mul_left_cancel (a := subFullTwist n (j + 2) p)
  rw [← mul_assoc, ← subFullTwist_eq_mul_conjAscDescProd h1 haj hjp hpn, hcomm]

/-- **Proposition (`\ref{02 of 15 may 2022}`)**: every Artin pure braid generator `A_{i,j}`
factors as `ℓ_{i,j-2}^{-2} ℓ_{i,j-1}^2 ℓ_{i+1,j-2}^2 ℓ_{i+1,j-1}^{-2}` for `1 ≤ i < j ≤ n + 1`. -/
theorem artinPureGen_eq_subFullTwist {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n + 1) :
    artinPureGen n i j =
      (subFullTwist n i (j - 2))⁻¹ * subFullTwist n i (j - 1) *
        subFullTwist n (i + 1) (j - 2) * (subFullTwist n (i + 1) (j - 1))⁻¹ := by
  by_cases hadj : j = i + 1
  · subst hadj
    rw [artinPureGen_succ h1 h3, show i + 1 - 2 = i - 1 by omega, show i + 1 - 1 = i by omega,
      subFullTwist_of_lt (by omega : i - 1 < i), subFullTwist_of_lt (by omega : i - 1 < i + 1),
      subFullTwist_of_lt (Nat.lt_succ_self i), subFullTwist_self h1 (by omega)]
    group
  · have hjm1 : j - 1 ≤ n := by omega
    have hl1 : subHalfTwist n i (j - 1) =
        subHalfTwist n i (j - 2) * descProd n (j - 1) i := by
      simpa only [show j - 1 - 1 = j - 2 by omega] using
        subHalfTwist_eq_mul_descProd h1 (by omega : i < j - 1) hjm1
    have hl1' := subHalfTwist_eq_subHalfTwist_left_mul_ascProd h1 (by omega : i < j - 1) hjm1
    have hl1'' := subHalfTwist_eq_descProd_mul_subHalfTwist_left h1 (by omega : i < j - 1) hjm1
    have hdesc_split : descProd n (j - 1) i = descProd n (j - 1) (i + 1) * genS n i :=
      descProd_succ_right h1 (by omega)
    have hasc_join : genS n i * ascProd n (i + 1) (j - 1) = ascProd n i (j - 1) :=
      (ascProd_succ_left h1 (by omega)).symm
    have hl2 : subHalfTwist n (i + 1) (j - 1) =
        descProd n (j - 1) (i + 1) * subHalfTwist n (i + 2) (j - 1) := by
      by_cases hij3 : i + 1 = j - 1
      · rw [← hij3, subHalfTwist_self (by omega) (by omega), descProd_self (by omega),
          subHalfTwist_of_lt (Nat.lt_succ_self _), mul_one]
      · exact subHalfTwist_eq_descProd_mul_subHalfTwist_left (by omega) (by omega) hjm1
    have hl2' : subHalfTwist n (i + 1) (j - 1) =
        subHalfTwist n (i + 2) (j - 1) * ascProd n (i + 1) (j - 1) := by
      have h := congrArg (braidRev n) hl2
      simpa only [braidRev_subHalfTwist, braidRev_mul, braidRev_descProd] using h
    have hl2'' : subHalfTwist n (i + 1) (j - 1) =
        ascProd n (i + 1) (j - 1) * subHalfTwist n (i + 1) (j - 2) := by
      by_cases hij3 : i + 1 = j - 1
      · rw [← hij3, subHalfTwist_self (by omega) (by omega), ascProd_self (by omega),
          subHalfTwist_of_lt (by omega : j - 2 < i + 1), mul_one]
      · exact subHalfTwist_eq_ascProd_mul (by omega) (by omega) hjm1
    have hcore : subFullTwist n i (j - 2) * artinPureGen n i j *
        subFullTwist n (i + 1) (j - 1) =
        subFullTwist n i (j - 1) * subFullTwist n (i + 1) (j - 2) := by
      rw [artinPureGen_eq h1 h2 h3, subFullTwist_def, subFullTwist_def, subFullTwist_def,
        subFullTwist_def, sq, sq, sq, sq, sq]
      have hA : subHalfTwist n i (j - 2) * descProd n (j - 1) (i + 1) * genS n i =
          subHalfTwist n i (j - 1) := by rw [mul_assoc, ← hdesc_split, ← hl1]
      have hB : (descProd n (j - 1) (i + 1))⁻¹ * subHalfTwist n (i + 1) (j - 1) =
          subHalfTwist n (i + 2) (j - 1) := by rw [hl2, inv_mul_cancel_left]
      calc
        subHalfTwist n i (j - 2) * subHalfTwist n i (j - 2) *
            (descProd n (j - 1) (i + 1) * (genS n i * genS n i) *
              (descProd n (j - 1) (i + 1))⁻¹) *
            (subHalfTwist n (i + 1) (j - 1) * subHalfTwist n (i + 1) (j - 1)) =
            subHalfTwist n i (j - 2) *
              (subHalfTwist n i (j - 2) * descProd n (j - 1) (i + 1) * genS n i) * genS n i *
              ((descProd n (j - 1) (i + 1))⁻¹ * subHalfTwist n (i + 1) (j - 1)) *
              subHalfTwist n (i + 1) (j - 1) := by group
        _ = subHalfTwist n i (j - 2) * subHalfTwist n i (j - 1) * genS n i *
              (subHalfTwist n (i + 2) (j - 1) * ascProd n (i + 1) (j - 1)) *
              subHalfTwist n (i + 1) (j - 2) := by
          rw [hA, hB, hl2'']; simp only [mul_assoc]
        _ = (subHalfTwist n i (j - 2) * descProd n (j - 1) i) *
              (subHalfTwist n (i + 1) (j - 1) * (genS n i * ascProd n (i + 1) (j - 1))) *
              (subHalfTwist n (i + 1) (j - 2) * subHalfTwist n (i + 1) (j - 2)) := by
          rw [← hl2', hl1'']; nth_rw 2 [hl2'']; simp only [mul_assoc]
        _ = (subHalfTwist n i (j - 1) * subHalfTwist n i (j - 1)) *
              (subHalfTwist n (i + 1) (j - 2) * subHalfTwist n (i + 1) (j - 2)) := by
          rw [← hl1, hasc_join, ← hl1']
    rw [mul_assoc _ (subFullTwist n i (j - 1)), ← hcore]; group

private lemma subFullTwist_mem_closure (n i j : ℕ) :
    subFullTwist n i j ∈
      Subgroup.closure {b : BraidGroup (n + 1) | ∃ A : ConnSubgraph n, b = A.fullTwist} := by
  by_cases h : 1 ≤ i ∧ i ≤ j ∧ j ≤ n
  · refine Subgroup.subset_closure ⟨⟨i, j, h.1, h.2.1, h.2.2⟩, ?_⟩
    rw [ConnSubgraph.fullTwist_def]
  · have h1 : subHalfTwist n i j = 1 := by
      rw [subHalfTwist_def, ite_eq_right_of_eq_false _ _ (eq_false h)]
    rw [subFullTwist_def, h1, one_pow]; exact Subgroup.one_mem _

theorem artinPureGen_mem_closure_subFullTwist (n i j : ℕ) :
    artinPureGen n i j ∈
      Subgroup.closure {b : BraidGroup (n + 1) | ∃ A : ConnSubgraph n, b = A.fullTwist} := by
  by_cases h : 1 ≤ min i j ∧ min i j < max i j ∧ max i j ≤ n + 1
  · wlog hij : i ≤ j generalizing i j
    · rw [artinPureGen_comm]
      exact this j i (by simpa only [min_comm, max_comm] using h) (le_of_not_ge hij)
    rw [artinPureGen_eq_subFullTwist (by omega) (by omega) (by omega)]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.inv_mem _ (subFullTwist_mem_closure _ _ _)) (subFullTwist_mem_closure _ _ _))
      (subFullTwist_mem_closure _ _ _)) (Subgroup.inv_mem _ (subFullTwist_mem_closure _ _ _))
  · rw [artinPureGen_def, artinSigma_def, ite_eq_right_of_eq_false _ _ (eq_false h), one_pow]
    exact Subgroup.one_mem _

private lemma strandRev_ascSweep {n i l : ℕ} (hil : i + l ≤ n) :
    strandRev (n + 1) (ascSweep (n + 1) i l) = descProd n (n - i) (n + 1 - (i + l)) := by
  induction l with
  | zero => rw [ascSweep_zero, map_one, add_zero, descProd_of_lt (by omega)]
  | succ l ih =>
    have hil1 : i + l < (n + 1) - 1 := by omega
    have hrev_lt : n - 1 - (i + l) < (n + 1) - 1 := by omega
    have hrev : (⟨i + l, hil1⟩ : Fin ((n + 1) - 1)).rev = ⟨n - 1 - (i + l), hrev_lt⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have hs : sigma (n := n + 1) ⟨n - 1 - (i + l), hrev_lt⟩ = genS n (n - (i + l)) := by
      rw [genS_eq_sigma (by omega) (by omega)]; congr 1; ext; dsimp; omega
    rw [ascSweep_succ, sigmaNat_eq_sigma hil1, map_mul, ih (by omega), strandRev_sigma, hrev, hs,
      show n + 1 - (i + (l + 1)) = n - (i + l) by omega,
      descProd_succ_right (by omega : 1 ≤ n - (i + l)) (by omega : n - (i + l) ≤ n - i),
      show n - (i + l) + 1 = n + 1 - (i + l) by omega]

private lemma strandRev_pureBraidGen {n : ℕ} (i j : Fin (n + 1)) (hij : i < j) :
    strandRev (n + 1) (pureBraidGen i j hij) = artinPureGen n (n + 1 - j.1) (n + 1 - i.1) := by
  have hi := i.2; have hj := j.2
  have hrev_lt : n - 1 - (j.1 - 1) < (n + 1) - 1 := by omega
  have hrev : (⟨j.1 - 1, by omega⟩ : Fin ((n + 1) - 1)).rev = ⟨n - 1 - (j.1 - 1), hrev_lt⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have hs : sigma (n := n + 1) ⟨n - 1 - (j.1 - 1), hrev_lt⟩ = genS n (n + 1 - j.1) := by
    rw [genS_eq_sigma (by omega) (by omega)]; congr 1; ext; dsimp; omega
  rw [pureBraidGen_def, map_mul, map_mul, map_inv, map_pow, strandRev_sigma, hrev, hs,
    strandRev_ascSweep (by omega), show i.1 + (j.1 - 1 - i.1) = j.1 - 1 by omega,
    show n + 1 - (j.1 - 1) = (n + 1 - j.1) + 1 by omega,
    artinPureGen_eq (by omega) (by omega) (by omega), show n + 1 - i.1 - 1 = n - i.1 by omega]

/-- **Proposition (`\ref{04 of 15 may 2022}`) / Corollary (`\ref{04 of 15 may 2022}`)**:
the set `{ℓ_A^2 | A ⊆ A_n connected}` generates the pure braid group `pureSubgroup (n + 1)`. -/
theorem pureSubgroup_eq_closure_subFullTwist (n : ℕ) :
    Subgroup.closure {b : BraidGroup (n + 1) | ∃ A : ConnSubgraph n, b = A.fullTwist} =
      pureSubgroup (n + 1) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
  · rintro _ ⟨A, rfl⟩; exact A.fullTwist_mem_pureSubgroup
  · let C := Subgroup.closure {b : BraidGroup (n + 1) | ∃ A : ConnSubgraph n, b = A.fullTwist}
    have hrev_mem : ∀ x ∈ pureSubgroup (n + 1), strandRev (n + 1) x ∈ C := by
      intro x hx
      rw [pureSubgroup_eq_closure] at hx
      induction hx using Subgroup.closure_induction with
      | mem _ hgen =>
        rcases hgen with ⟨i, j, hij, rfl⟩
        rw [strandRev_pureBraidGen i j hij]; exact artinPureGen_mem_closure_subFullTwist n _ _
      | one => rw [map_one]; exact Subgroup.one_mem _
      | mul _ _ _ _ ih1 ih2 => rw [map_mul]; exact Subgroup.mul_mem _ ih1 ih2
      | inv _ _ ih1 => rw [map_inv]; exact Subgroup.inv_mem _ ih1
    intro b hb
    simpa only [strandRev_strandRev] using
      hrev_mem (strandRev (n + 1) b) ((strandRev_mem_pureSubgroup_iff (n + 1) b).mpr hb)

end IteratedTwistsAndPureGen

section CommutatorAndPowerRelations

theorem strandRev_genS (n k : ℕ) :
    strandRev (n + 1) (genS n k) = genS n (n + 1 - k) := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · have hrev : (⟨k - 1, by omega⟩ : Fin ((n + 1) - 1)).rev = ⟨n + 1 - k - 1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [genS_eq_sigma h.1 h.2, strandRev_sigma, hrev, genS_eq_sigma (by omega) (by omega)]
  · rw [genS_def, dite_eq_right_of_eq_false (eq_false h), map_one, genS_def,
      dite_eq_right_of_eq_false (eq_false (by omega))]

theorem strandRev_ascProd {n i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ n) :
    strandRev (n + 1) (ascProd n i j) = descProd n (n + 1 - i) (n + 1 - j) := by
  induction j, hij using Nat.le_induction with
  | base => rw [ascProd_self hi, descProd_self (by omega), strandRev_genS]
  | succ j hij ih =>
    have hdesc : descProd n (n + 1 - i) (n + 1 - (j + 1)) =
        descProd n (n + 1 - i) (n + 1 - j) * genS n (n + 1 - (j + 1)) := by
      have h := descProd_succ_right (n := n) (j := n + 1 - i) (i := n + 1 - (j + 1))
        (by omega) (by omega)
      rwa [show n + 1 - (j + 1) + 1 = n + 1 - j by omega] at h
    rw [ascProd_succ_right hi (by omega), map_mul, ih (by omega), strandRev_genS, hdesc]

theorem strandRev_descProd {n i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ n) :
    strandRev (n + 1) (descProd n j i) = ascProd n (n + 1 - j) (n + 1 - i) := by
  have h := congrArg (strandRev (n + 1))
    (strandRev_ascProd (n := n) (i := n + 1 - j) (j := n + 1 - i)
      (by omega) (by omega) (by omega))
  rw [strandRev_strandRev, show n + 1 - (n + 1 - j) = j by omega,
    show n + 1 - (n + 1 - i) = i by omega] at h
  exact h.symm

theorem strandRev_subHalfTwist (n i j : ℕ) :
    strandRev (n + 1) (subHalfTwist n i j) = subHalfTwist n (n + 1 - j) (n + 1 - i) := by
  by_cases h : 1 ≤ i ∧ i ≤ j ∧ j ≤ n
  · rcases h with ⟨h1, h2, h3⟩
    rw [subHalfTwist_eq_list_prod_descProd h1 h2 h3,
      subHalfTwist_eq_list_prod_ascProd (n := n) (i := n + 1 - j) (j := n + 1 - i)
        (by omega) (by omega) (by omega),
      map_list_prod, List.map_map, show n + 1 - i + 1 - (n + 1 - j) = j + 1 - i by omega]
    refine congrArg List.prod (List.map_congr_left fun k hk ↦ ?_)
    rw [List.mem_range] at hk
    dsimp [Function.comp_def]
    rw [strandRev_descProd (by omega) (by omega) (by omega),
      show n + 1 - (i + k) = n + 1 - i - k by omega]
  · rw [subHalfTwist_def, ite_eq_right_of_eq_false _ _ (eq_false h), map_one, subHalfTwist_def,
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem strandRev_subFullTwist (n i j : ℕ) :
    strandRev (n + 1) (subFullTwist n i j) = subFullTwist n (n + 1 - j) (n + 1 - i) := by
  rw [subFullTwist_def, subFullTwist_def, map_pow, strandRev_subHalfTwist]

theorem strandRev_braidRev (n : ℕ) (b : BraidGroup (n + 1)) :
    strandRev (n + 1) (braidRev n b) = braidRev n (strandRev (n + 1) b) := by
  induction b using sigma_induction_on with
  | sigma _ => rw [braidRev_sigma, strandRev_sigma, braidRev_sigma]
  | one => simp
  | mul _ _ ha hb => simp [ha, hb]
  | inv _ ha => simp [ha]

private lemma descProd_split_gen {n i k j : ℕ} (hi : 1 ≤ i) (hik : i - 1 ≤ k) (hkj : k ≤ j) :
    descProd n j i = descProd n j (k + 1) * descProd n k i := by
  by_cases h0 : k = i - 1
  · subst h0; rw [descProd_of_lt (by omega : i - 1 < i), mul_one, show i - 1 + 1 = i by omega]
  · exact descProd_split hi (by omega) hkj

private lemma ascProd_split_gen {n i k j : ℕ} (hi : 1 ≤ i) (hik : i - 1 ≤ k) (hkj : k ≤ j) :
    ascProd n i j = ascProd n i k * ascProd n (k + 1) j := by
  by_cases h0 : k = i - 1
  · subst h0; rw [ascProd_of_lt (by omega : i - 1 < i), one_mul, show i - 1 + 1 = i by omega]
  · exact ascProd_split hi (by omega) hkj

private lemma descProd_comm_subHalfTwist {n a b i j : ℕ} (h : b + 2 ≤ i ∨ j + 2 ≤ a) :
    descProd n b a * subHalfTwist n i j = subHalfTwist n i j * descProd n b a :=
  (commute_descProd_of_genS fun _ _ _ ↦ genS_comm_subHalfTwist (by omega)).eq

private lemma ascProd_comm_subHalfTwist {n a b i j : ℕ} (h : b + 2 ≤ i ∨ j + 2 ≤ a) :
    ascProd n a b * subHalfTwist n i j = subHalfTwist n i j * ascProd n a b :=
  (commute_ascProd_of_genS fun _ _ _ ↦ genS_comm_subHalfTwist (by omega)).eq

/-- **Lemma (`\ref{11 february 2022}`, part 1)**:
`(s_n ⋯ s_1)(s_1 ⋯ s_n)` commutes with `ℓ_{i,j}` whenever `1 ≤ i ≤ j < n`. -/
theorem commute_descProd_ascProd_subHalfTwist {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j)
    (h3 : j < n) :
    Commute (descProd n n 1 * ascProd n 1 n) (subHalfTwist n i j) := by
  rw [commute_iff_eq]
  have hd_split : descProd n n 1 =
      descProd n n (j + 2) * descProd n (j + 1) i * descProd n (i - 1) 1 := by
    rw [descProd_split_gen (by omega) (by omega) (by omega : i - 1 ≤ n),
      descProd_split_gen (by omega) (by omega) (by omega : j + 1 ≤ n),
      show i - 1 + 1 = i by omega, show j + 1 + 1 = j + 2 by omega]
  have ha_split : ascProd n 1 n =
      ascProd n 1 (i - 1) * ascProd n i (j + 1) * ascProd n (j + 2) n := by
    rw [ascProd_split_gen (by omega) (by omega) (by omega : i - 1 ≤ n),
      ascProd_split_gen (by omega) (by omega) (by omega : j + 1 ≤ n),
      show i - 1 + 1 = i by omega, show j + 1 + 1 = j + 2 by omega, mul_assoc]
  have hstep1 : subHalfTwist n i j * descProd n (j + 1) i =
      descProd n (j + 1) i * subHalfTwist n (i + 1) (j + 1) := by
    have h := subHalfTwist_eq_mul_descProd (n := n) (i := i) (j := j + 1) h1 (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega] at h
    rw [← h, subHalfTwist_eq_descProd_mul_subHalfTwist_left h1 (by omega) (by omega)]
  have hstep2 : subHalfTwist n (i + 1) (j + 1) * ascProd n i (j + 1) =
      ascProd n i (j + 1) * subHalfTwist n i j := by
    rw [← subHalfTwist_eq_subHalfTwist_left_mul_ascProd h1 (by omega) (by omega),
      subHalfTwist_eq_ascProd_mul h1 (by omega) (by omega), show j + 1 - 1 = j by omega]
  have hc1 : (descProd n (i - 1) 1 * ascProd n 1 (i - 1)) * subHalfTwist n (i + 1) (j + 1) =
      subHalfTwist n (i + 1) (j + 1) * (descProd n (i - 1) 1 * ascProd n 1 (i - 1)) := by
    rw [mul_assoc, ascProd_comm_subHalfTwist (Or.inl (by omega)), ← mul_assoc,
      descProd_comm_subHalfTwist (Or.inl (by omega)), mul_assoc]
  rw [hd_split, ha_split]
  simp only [mul_assoc]
  rw [ascProd_comm_subHalfTwist (Or.inr le_rfl),
    ← mul_assoc (ascProd n i (j + 1)) (subHalfTwist n i j), ← hstep2]
  simp only [mul_assoc]
  rw [← mul_assoc (descProd n (i - 1) 1) (ascProd n 1 (i - 1)),
    ← mul_assoc (descProd n (i - 1) 1 * ascProd n 1 (i - 1))
      (subHalfTwist n (i + 1) (j + 1)), hc1]
  simp only [mul_assoc]
  rw [← mul_assoc (descProd n (j + 1) i) (subHalfTwist n (i + 1) (j + 1)), ← hstep1]
  simp only [mul_assoc]
  rw [← mul_assoc (descProd n n (j + 2)) (subHalfTwist n i j),
    descProd_comm_subHalfTwist (Or.inr le_rfl)]
  simp only [mul_assoc]

/-- **Lemma (`\ref{11 february 2022}`, part 1 for `ConnSubgraph`)**:
`(s_n ⋯ s_1)(s_1 ⋯ s_n)` commutes with `ℓ_K` for any connected `K ⊆ [1, n - 1]`. -/
theorem commute_descProd_ascProd_connSubgraph {n : ℕ} (K : ConnSubgraph n) (hK : K.hi < n) :
    Commute (descProd n n 1 * ascProd n 1 n) (subHalfTwist n K.lo K.hi) :=
  commute_descProd_ascProd_subHalfTwist K.one_le_lo K.lo_le_hi hK

/-- **Lemma (`\ref{11 february 2022}`, part 2)**:
`(s_1 ⋯ s_n)(s_n ⋯ s_1)` commutes with `ℓ_{i,j}` whenever `2 ≤ i ≤ j ≤ n`. -/
theorem commute_ascProd_descProd_subHalfTwist {n i j : ℕ} (h1 : 2 ≤ i) (h2 : i ≤ j)
    (h3 : j ≤ n) :
    Commute (ascProd n 1 n * descProd n n 1) (subHalfTwist n i j) := by
  have h := congrArg (strandRev (n + 1))
    (commute_descProd_ascProd_subHalfTwist (n := n) (i := n + 1 - j) (j := n + 1 - i)
      (by omega) (by omega) (by omega)).eq
  have h1n : n + 1 - n = 1 := by omega
  have h2n : n + 1 - 1 = n := by omega
  have hd : strandRev (n + 1) (descProd n n 1) = ascProd n 1 n := by
    rw [strandRev_descProd (by omega) (by omega) le_rfl, h1n, h2n]
  have ha : strandRev (n + 1) (ascProd n 1 n) = descProd n n 1 := by
    rw [strandRev_ascProd (by omega) (by omega) le_rfl, h2n, h1n]
  have ht : strandRev (n + 1) (subHalfTwist n (n + 1 - j) (n + 1 - i)) = subHalfTwist n i j := by
    rw [strandRev_subHalfTwist, show n + 1 - (n + 1 - i) = i by omega,
      show n + 1 - (n + 1 - j) = j by omega]
  rwa [map_mul, map_mul, map_mul, map_mul, hd, ha, ht] at h

/-- **Lemma (`\ref{11 february 2022}`, part 2 for `ConnSubgraph`)**:
`(s_1 ⋯ s_n)(s_n ⋯ s_1)` commutes with `ℓ_K` for any connected `K ⊆ [2, n]`. -/
theorem commute_ascProd_descProd_connSubgraph {n : ℕ} (K : ConnSubgraph n) (hK : 1 < K.lo) :
    Commute (ascProd n 1 n * descProd n n 1) (subHalfTwist n K.lo K.hi) :=
  commute_ascProd_descProd_subHalfTwist hK K.lo_le_hi K.hi_le_n

private lemma subBraidEmb_ascSweep {n a m : ℕ} (ham : a + m ≤ n) {k : ℕ} (hk : k ≤ m) :
    subBraidEmb n a m ham (ascSweep (m + 1) 0 k) = ascSweep (n + 1) a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascSweep_succ, ascSweep_succ, zero_add, map_mul, ih (by omega),
      subBraidEmb_sigmaNat ham k, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]

/-- **Lemma (`\ref{03 march 2022}`, descending torus power)**:
`ℓ_{i,j}^2 = (s_j ⋯ s_i)^{(j - i) + 2}` for `1 ≤ i ≤ j ≤ n`. -/
theorem subFullTwist_eq_descProd_pow {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ n) :
    subFullTwist n i j = descProd n j i ^ (j - i + 2) := by
  by_cases hij : i = j
  · subst hij; rw [subFullTwist_self h1 h3, descProd_self h1, show i - i + 2 = 2 by omega]
  · let m := j + 1 - i
    have ham : (i - 1) + m ≤ n := by omega
    have hpow := congrArg (subBraidEmb n (i - 1) m ham) (descSweep_pow_eq_fullTwist (m + 1))
    rw [congrArg (descSweep (m + 1) 0) (by omega : m + 1 - 1 = m), map_pow,
      subBraidEmb_descSweep ham le_rfl, ← subFullTwist_eq_subBraidEmb_fullTwist h1 h2 h3,
      ← descProd_eq_descSweep h1 h2] at hpow
    rw [show j - i + 2 = m + 1 by omega]; exact hpow.symm

/-- **Lemma (`\ref{03 march 2022}`, ascending torus power)**:
`ℓ_{i,j}^2 = (s_i ⋯ s_j)^{(j - i) + 2}` for `1 ≤ i ≤ j ≤ n`. -/
theorem subFullTwist_eq_ascProd_pow {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ n) :
    subFullTwist n i j = ascProd n i j ^ (j - i + 2) := by
  by_cases hij : i = j
  · subst hij; rw [subFullTwist_self h1 h3, ascProd_self h1, show i - i + 2 = 2 by omega]
  · let m := j + 1 - i
    have ham : (i - 1) + m ≤ n := by omega
    have hpow := congrArg (subBraidEmb n (i - 1) m ham) (torusBraid_pow_eq_fullTwist (m + 1))
    rw [torusBraid_def, congrArg (ascSweep (m + 1) 0) (by omega : m + 1 - 1 = m), map_pow,
      subBraidEmb_ascSweep ham le_rfl, ← subFullTwist_eq_subBraidEmb_fullTwist h1 h2 h3,
      ← ascProd_eq_ascSweep h1 h2] at hpow
    rw [show j - i + 2 = m + 1 by omega]; exact hpow.symm

end CommutatorAndPowerRelations

section FrakCDSweepAndBox

private lemma ascProd_comm_descProd {n a b c d : ℕ} (h : b + 2 ≤ c ∨ d + 2 ≤ a) :
    ascProd n a b * descProd n d c = descProd n d c * ascProd n a b :=
  (commute_ascProd_of_genS fun _ _ _ ↦ genS_comm_descProd (j := d) (i := c) (by omega)).eq

private lemma ascProd_comm_ascProd {n a b c d : ℕ} (h : b + 2 ≤ c ∨ d + 2 ≤ a) :
    ascProd n a b * ascProd n c d = ascProd n c d * ascProd n a b :=
  (commute_ascProd_of_genS fun _ _ _ ↦ genS_comm_ascProd (i := c) (j := d) (by omega)).eq

private lemma descProd_comm_descProd {n a b c d : ℕ} (h : b + 2 ≤ c ∨ d + 2 ≤ a) :
    descProd n b a * descProd n d c = descProd n d c * descProd n b a :=
  (commute_descProd_of_genS fun _ _ _ ↦ genS_comm_descProd (j := d) (i := c) (by omega)).eq

private lemma ascProd_mul_descProd {n p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) (hq : q ≤ n) :
    ascProd n p (q - 1) * descProd n q p = descProd n q (p + 1) * ascProd n p q := by
  induction q, hpq using Nat.le_induction with
  | base =>
    rw [show p + 1 - 1 = p by omega, ascProd_self hp, descProd_succ_left hp (by omega),
      descProd_self hp, descProd_self (by omega), ascProd_succ_right hp (by omega),
      ascProd_self hp, ← mul_assoc, genS_braid hp hq, mul_assoc]
  | succ q hpq ih =>
    have hqm : q = (q - 1) + 1 := by omega
    have hasc : ascProd n p q = ascProd n p (q - 1) * genS n q := by
      nth_rw 1 [hqm]; rw [ascProd_succ_right hp (by omega), ← hqm]
    have hdesc : descProd n q p = genS n q * descProd n (q - 1) p := by
      nth_rw 1 [hqm]; rw [descProd_succ_left hp (by omega), ← hqm]
    have hbraid : genS n q * genS n (q + 1) * genS n q =
        genS n (q + 1) * genS n q * genS n (q + 1) := genS_braid (by omega) hq
    rw [show q + 1 - 1 = q by omega, descProd_succ_left hp (by omega), hasc, hdesc]
    simp only [mul_assoc]
    rw [← mul_assoc (genS n q) (genS n (q + 1)), ← mul_assoc (genS n q * genS n (q + 1)),
      hbraid]
    simp only [mul_assoc]
    rw [genS_comm_descProd (j := q - 1) (i := p) (Or.inr (by omega)),
      ← mul_assoc (ascProd n p (q - 1)) (genS n (q + 1)),
      ← genS_comm_ascProd (i := p) (j := q - 1) (Or.inr (by omega)), mul_assoc (genS n (q + 1)),
      ← mul_assoc (genS n q) (descProd n (q - 1) p), ← hdesc,
      ← mul_assoc (ascProd n p (q - 1)), ih (by omega),
      mul_assoc (descProd n q (p + 1)), ← mul_assoc (genS n (q + 1)),
      ← descProd_succ_left (by omega) (by omega), ← ascProd_succ_right hp (by omega)]

private lemma ascProd_mul_descProd_rev {n p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) (hq : q ≤ n) :
    ascProd n p q * descProd n (q - 1) p = descProd n q p * ascProd n (p + 1) q := by
  have h := congrArg (braidRev n) (ascProd_mul_descProd hp hpq hq)
  simpa only [braidRev_mul, braidRev_ascProd, braidRev_descProd] using h

private lemma ascProd_mul_descProd_shift {n i a b : ℕ} (hi : 1 ≤ i) (hia : i ≤ a)
    (hab : a < b) (hbn : b ≤ n) :
    ascProd n a b * descProd n (b - 1) i = descProd n b i * ascProd n (a + 1) b := by
  have h1 := descProd_split_gen (n := n) (i := i) (k := a - 1) (j := b - 1)
    hi (by omega) (by omega)
  have h2 := descProd_split_gen (n := n) (i := i) (k := a - 1) (j := b) hi (by omega) (by omega)
  rw [show a - 1 + 1 = a by omega] at h1 h2
  rw [h1, ← mul_assoc, ascProd_mul_descProd_rev (by omega) hab hbn, mul_assoc,
    ascProd_comm_descProd (Or.inr (by omega)), ← mul_assoc, ← h2]

/-- **Notation (`\ref{03 april 2022}`, `c`)**: `frakC n x α β` is the product of `α + x - β`
ascending sweeps of length `x`, starting at `s_α ⋯ s_{α+x-1}` and stepping down by `1` at each
factor to end at `s_β` (i.e., `s_{β+1-x} ⋯ s_β`). -/
def frakC (n x α β : ℕ) : BraidGroup (n + 1) :=
  ((List.range (α + x - β)).map (fun t ↦ ascProd n (α - t) (α + x - 1 - t))).prod

theorem frakC_def (n x α β : ℕ) :
    frakC n x α β =
      ((List.range (α + x - β)).map (fun t ↦ ascProd n (α - t) (α + x - 1 - t))).prod :=
  (rfl)

/-- **Notation (`\ref{03 april 2022}`, `d`)**: `frakD n y α β` is the product of `β + y - α`
descending sweeps of length `y`, starting at `s_α ⋯ s_{α+1-y}` and stepping up by `1` at each
factor to end at `s_β` (i.e., `s_{β+y-1} ⋯ s_β`). -/
def frakD (n y α β : ℕ) : BraidGroup (n + 1) :=
  ((List.range (β + y - α)).map (fun t ↦ descProd n (α + t) (α + 1 + t - y))).prod

theorem frakD_def (n y α β : ℕ) :
    frakD n y α β =
      ((List.range (β + y - α)).map (fun t ↦ descProd n (α + t) (α + 1 + t - y))).prod :=
  (rfl)

private lemma braidRev_list_range_map (n L : ℕ) (f : ℕ → BraidGroup (n + 1)) :
    braidRev n ((List.range L).map f).prod =
      ((List.range L).map (fun u ↦ braidRev n (f (L - 1 - u)))).prod := by
  induction L with
  | zero => simp
  | succ L ih =>
    conv_lhs => rw [List.range_succ]
    conv_rhs => rw [show L + 1 = 1 + L by omega, List.range_add]
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, braidRev_mul,
      ih, List.map_append, List.prod_append, List.range_one, List.map_singleton,
      List.prod_singleton, show 1 + L - 1 - 0 = L by omega]
    congr 1; simp only [List.map_map, Function.comp_def]
    refine congrArg List.prod (List.map_congr_left fun u _ ↦ ?_)
    rw [show 1 + L - 1 - (1 + u) = L - 1 - u by omega]

@[simp]
theorem braidRev_frakC (n x α β : ℕ) :
    braidRev n (frakC n x α β) = frakD n x β α := by
  rw [frakC_def, frakD_def, braidRev_list_range_map]
  refine congrArg List.prod (List.map_congr_left fun u hu ↦ ?_)
  rw [List.mem_range] at hu
  rw [braidRev_ascProd, show α + x - 1 - (α + x - β - 1 - u) = β + u by omega,
    show α - (α + x - β - 1 - u) = β + 1 + u - x by omega]

@[simp]
theorem braidRev_frakD (n y α β : ℕ) :
    braidRev n (frakD n y α β) = frakC n y β α := by
  have h := congrArg (braidRev n) (braidRev_frakC n y β α)
  rw [braidRev_involutive] at h
  exact h.symm

theorem strandRev_frakC {n x α β : ℕ} (hx : 1 ≤ x) (hxb : x ≤ β) (hba : β ≤ α + x)
    (han : α + x - 1 ≤ n) :
    strandRev (n + 1) (frakC n x α β) = frakD n x (n + 1 - α) (n + 1 - β) := by
  rw [frakC_def, frakD_def, map_list_prod, List.map_map,
    show (n + 1 - β) + x - (n + 1 - α) = α + x - β by omega]
  refine congrArg List.prod (List.map_congr_left fun t ht ↦ ?_)
  rw [List.mem_range] at ht; dsimp [Function.comp_def]
  rw [strandRev_ascProd (by omega) (by omega) (by omega),
    show n + 1 - (α - t) = n + 1 - α + t by omega,
    show n + 1 - (α + x - 1 - t) = (n + 1 - α) + 1 + t - x by omega]

theorem frakC_mul_frakC {n x α γ β : ℕ} (hbg : β ≤ γ) (hga : γ ≤ α + x) (hxg : x ≤ γ) :
    frakC n x α γ * frakC n x (γ - x) β = frakC n x α β := by
  rw [frakC_def, frakC_def, frakC_def, show α + x - β = (α + x - γ) + (γ - x + x - β) by omega,
    List.range_add, List.map_append, List.prod_append]
  congr 1; simp only [List.map_map, Function.comp_def]
  refine congrArg List.prod (List.map_congr_left fun t _ ↦ ?_)
  rw [show α - (α + x - γ + t) = γ - x - t by omega,
    show α + x - 1 - (α + x - γ + t) = γ - x + x - 1 - t by omega]

private lemma genS_comm_list_prod {n k : ℕ} {l : List (BraidGroup (n + 1))}
    (h : ∀ b ∈ l, genS n k * b = b * genS n k) :
    l.prod * genS n k = genS n k * l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, mul_assoc, ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)),
      ← mul_assoc, ← h a List.mem_cons_self, mul_assoc]

private lemma frakC_peel_aux (n x α m : ℕ) (hx : 1 ≤ x) (hm : m ≤ α) :
    ((List.range m).map (fun t ↦ ascProd n (α - t) (α + x - t))).prod =
      descProd n α (α + 1 - m) *
        ((List.range m).map (fun t ↦ ascProd n (α + 1 - t) (α + x - t))).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih (by omega)]
    have hsplit : ascProd n (α - m) (α + x - m) =
        genS n (α - m) * ascProd n (α + 1 - m) (α + x - m) := by
      rw [ascProd_succ_left (by omega : 1 ≤ α - m) (by omega : α - m ≤ α + x - m),
        show α - m + 1 = α + 1 - m by omega]
    have hcomm : ((List.range m).map (fun t ↦ ascProd n (α + 1 - t) (α + x - t))).prod *
        genS n (α - m) =
        genS n (α - m) *
          ((List.range m).map (fun t ↦ ascProd n (α + 1 - t) (α + x - t))).prod := by
      refine genS_comm_list_prod fun b hb ↦ ?_
      rcases List.mem_map.mp hb with ⟨t, ht, rfl⟩
      rw [List.mem_range] at ht; exact genS_comm_ascProd (Or.inl (by omega))
    have hjoin : descProd n α (α + 1 - m) * genS n (α - m) = descProd n α (α + 1 - (m + 1)) := by
      rw [show α + 1 - (m + 1) = α - m by omega, show α + 1 - m = α - m + 1 by omega,
        ← descProd_succ_right (by omega : 1 ≤ α - m) (by omega : α - m ≤ α)]
    rw [hsplit, mul_assoc (descProd n α (α + 1 - m)), ← mul_assoc _ (genS n (α - m)), hcomm,
      mul_assoc (genS n (α - m)), ← mul_assoc (descProd n α (α + 1 - m)), hjoin,
      List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]

private lemma frakC_single {n x α : ℕ} (h : 1 ≤ α + x) :
    frakC n x α (α + x - 1) = ascProd n α (α + x - 1) := by
  rw [frakC_def, show α + x - (α + x - 1) = 1 by omega, List.range_one, List.map_singleton,
    List.prod_singleton, Nat.sub_zero, Nat.sub_zero]

private lemma ascProd_mul_frakC {n x α β : ℕ} (hx : 1 ≤ x) (hbx : β ≤ α + x - 1) (hxb : x ≤ β) :
    ascProd n α (α + x - 1) * frakC n x (α - 1) β = frakC n x α β := by
  have hm := frakC_mul_frakC (n := n) (x := x) (α := α) (γ := α + x - 1) (β := β)
    hbx (by omega) (by omega)
  rwa [frakC_single (by omega), show α + x - 1 - x = α - 1 by omega] at hm

private lemma frakC_one {n α β : ℕ} (hb : 1 ≤ β) (hba : β ≤ α) :
    frakC n 1 α β = descProd n α β := by
  rw [frakC_def]
  induction α, hba using Nat.le_induction with
  | base => simp [ascProd_self hb, descProd_self hb]
  | succ α hba ih =>
    rw [show α + 1 + 1 - β = 1 + (α + 1 - β) by omega, List.range_add, List.map_append,
      List.prod_append, List.range_one, List.map_singleton, List.prod_singleton, Nat.sub_zero,
      show α + 1 + 1 - 1 = α + 1 by omega, show α + 1 - 0 = α + 1 by omega,
      ascProd_self (by omega : 1 ≤ α + 1), List.map_map]
    have htail : ((List.range (α + 1 - β)).map
        ((fun t ↦ ascProd n (α + 1 - t) (α + 1 - t)) ∘ (1 + ·))).prod =
        ((List.range (α + 1 - β)).map (fun t ↦ ascProd n (α - t) (α + 1 - 1 - t))).prod :=
      congrArg List.prod (List.map_congr_left fun t _ ↦ by
        dsimp; rw [show α + 1 - (1 + t) = α - t by omega])
    rw [htail, ih, ← descProd_succ_left hb (by omega)]

theorem frakC_eq_frakD {n x α β : ℕ} (hx : 1 ≤ x) (hxb : x ≤ β) (hba : β + 1 ≤ α + x) :
    frakC n x α β = frakD n (α + x - β) α β := by
  induction x generalizing α with
  | zero => omega
  | succ x ih =>
    by_cases hx0 : x = 0
    · subst hx0
      rw [Nat.zero_add, frakC_one hxb (by omega), frakD_def,
        show β + (α + 1 - β) - α = 1 by omega, List.range_one, List.map_singleton,
        List.prod_singleton, add_zero, show α + 1 - (α + 1 - β) = β by omega]
    · have hx1 : 1 ≤ x := by omega
      have hC : frakC n (x + 1) α β = descProd n α (β - x) * frakC n x (α + 1) β := by
        rw [frakC_def, frakC_def]
        have hl := congrArg List.prod (List.map_congr_left (l := List.range (α + (x + 1) - β))
          fun t _ ↦ show ascProd n (α - t) (α + (x + 1) - 1 - t) =
            ascProd n (α - t) (α + x - t) by rw [show α + (x + 1) - 1 - t = α + x - t by omega])
        have hr := congrArg List.prod (List.map_congr_left (l := List.range (α + (x + 1) - β))
          fun t _ ↦ show ascProd n (α + 1 - t) (α + x - t) =
            ascProd n (α + 1 - t) (α + 1 + x - 1 - t) by
            rw [show α + 1 + x - 1 - t = α + x - t by omega])
        rw [hl, frakC_peel_aux n x α (α + (x + 1) - β) hx1 (by omega),
          show α + 1 - (α + (x + 1) - β) = β - x by omega, hr,
          show α + (x + 1) - β = α + 1 + x - β by omega]
      have hD : descProd n α (β - x) * frakD n (α + 1 + x - β) (α + 1) β =
          frakD n (α + (x + 1) - β) α β := by
        rw [show α + 1 + x - β = α + (x + 1) - β by omega, frakD_def, frakD_def,
          show β + (α + (x + 1) - β) - α = 1 + x by omega, List.range_add, List.map_append,
          List.prod_append, List.range_one, List.map_singleton, List.prod_singleton, add_zero,
          show α + 1 - (α + (x + 1) - β) = β - x by omega]
        congr 1; rw [show β + (α + (x + 1) - β) - (α + 1) = x by omega]; simp only [List.map_map]
        exact congrArg List.prod (List.map_congr_left fun t _ ↦ by
          dsimp; rw [show α + (1 + t) = α + 1 + t by omega,
            show α + 1 + (1 + t) - (α + (x + 1) - β) =
              α + 1 + 1 + t - (α + (x + 1) - β) by omega])
      rw [hC, ih (α := α + 1) hx1 (by omega) (by omega), hD]

private lemma descProd_pow_step {n q x k : ℕ} (hq : 1 ≤ q) (hx : 1 ≤ x)
    (hqxk : q + x ≤ k) (hkn : k ≤ n) :
    descProd n k q ^ x = descProd n k (q + 1) ^ x * ascProd n q (q + x - 1) := by
  induction x, hx using Nat.le_induction with
  | base =>
    rw [pow_one, pow_one, show q + 1 - 1 = q by omega, ascProd_self hq]
    exact descProd_succ_right hq (by omega)
  | succ x hx ih =>
    have hsplit :=
      descProd_split_gen (n := n) (i := q) (k := q + x) (j := k) hq (by omega) (by omega)
    have hcomm := ascProd_comm_descProd (n := n) (a := q) (b := q + x - 1)
      (c := q + x + 1) (d := k) (Or.inl (by omega))
    have hbraid := ascProd_mul_descProd (n := n) (p := q) (q := q + x) hq (by omega) (by omega)
    have hjoin := (descProd_split_gen (n := n) (i := q + 1) (k := q + x) (j := k)
      (by omega) (by omega) (by omega)).symm
    rw [pow_succ, ih (by omega), hsplit]; simp only [mul_assoc]
    rw [← mul_assoc (ascProd n q (q + x - 1)), hcomm, mul_assoc (descProd n k (q + x + 1)),
      hbraid, ← mul_assoc (descProd n k (q + x + 1)), hjoin, ← mul_assoc, ← pow_succ,
      show q + (x + 1) - 1 = q + x by omega]

private lemma descProd_pow_eq_mul_frakC {n i a x k : ℕ} (hi : 1 ≤ i) (hia : i ≤ a)
    (hx : 1 ≤ x) (haxk : a + x - 1 ≤ k) (hkn : k ≤ n) :
    descProd n k i ^ x = descProd n k a ^ x * frakC n x (a - 1) (i + x - 1) := by
  induction a, hia using Nat.le_induction with
  | base => simp [frakC_def, show i - 1 + x - (i + x - 1) = 0 by omega]
  | succ a hia ih =>
    rw [ih (by omega), descProd_pow_step (by omega) hx (by omega) hkn, mul_assoc,
      ascProd_mul_frakC hx (by omega) (by omega), show a + 1 - 1 = a by omega]

private lemma ascProd_mul_descProd_pow {n i a k r : ℕ} (hi : 1 ≤ i) (hia : i ≤ a)
    (hark : a + r ≤ k) (hkn : k + 1 ≤ n) :
    ascProd n a (k + 1) * descProd n k i ^ r =
      descProd n (k + 1) i ^ r * ascProd n (a + r) (k + 1) := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    have hstep : ascProd n a (k + 1) * descProd n k i =
        descProd n (k + 1) i * ascProd n (a + 1) (k + 1) := by
      simpa only [Nat.add_sub_cancel] using
        ascProd_mul_descProd_shift (b := k + 1) hi hia (by omega) hkn
    rw [pow_succ', ← mul_assoc, hstep, mul_assoc, ih (by omega) (by omega),
      ← mul_assoc, ← pow_succ', add_assoc, add_comm 1 r]

private lemma conjDescAscProd_eq_pow_mul_frakC {n i j k : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hjk : j + 1 ≤ k) (hkn : k ≤ n) :
    conjDescAscProd n i j k =
      descProd n k i ^ (k - j) * frakC n (j + 2 - i) (i + (k - j) - 1) (j + 1) := by
  induction k, hjk using Nat.le_induction with
  | base =>
    rw [show j + 1 - j = 1 by omega, pow_one, conjDescAscProd_succ_right le_rfl,
      conjDescAscProd_self, mul_one, show i + 1 - 1 = i by omega,
      show j + 1 = i + (j + 2 - i) - 1 by omega, frakC_single (by omega)]
  | succ k hjk ih =>
    have hhp := ascProd_mul_descProd_pow (n := n) (i := i) (a := i) (k := k) (r := k - j)
      hi le_rfl (by omega) hkn
    have hC : ascProd n (i + (k - j)) (k + 1) *
        frakC n (j + 2 - i) (i + (k - j) - 1) (j + 1) =
        frakC n (j + 2 - i) (i + (k + 1 - j) - 1) (j + 1) := by
      simpa only [show i + (k + 1 - j) - 1 = i + (k - j) by omega,
        show i + (k - j) + (j + 2 - i) - 1 = k + 1 by omega] using
        ascProd_mul_frakC (n := n) (x := j + 2 - i) (α := i + (k - j)) (β := j + 1)
          (by omega) (by omega) (by omega)
    rw [conjDescAscProd_succ_right (by omega), ih (by omega)]; simp only [mul_assoc]
    rw [← mul_assoc (ascProd n i (k + 1)), hhp, mul_assoc (descProd n (k + 1) i ^ (k - j)), hC,
      ← mul_assoc, ← pow_succ', show k - j + 1 = k + 1 - j by omega]

theorem braidRev_conjDescAscProd_eq_list_prod {n i j k : ℕ} (hjk : j ≤ k) :
    braidRev n (conjDescAscProd n i j k) =
      ((List.range (k - j)).map
        (fun t ↦ descProd n (j + 1 + t) i * ascProd n i (j + 1 + t))).prod := by
  rw [conjDescAscProd_def, braidRev_list_range_map]
  refine congrArg List.prod (List.map_congr_left fun u hu ↦ ?_)
  rw [List.mem_range] at hu
  rw [braidRev_mul, braidRev_ascProd, braidRev_descProd, show k - (k - j - 1 - u) = j + 1 + u
    by omega]

theorem braidRev_conjAscDescProd_eq_list_prod {n a j p : ℕ} (haj : a ≤ j + 2) :
    braidRev n (conjAscDescProd n a j p) =
      ((List.range (j + 2 - a)).map
        (fun t ↦ ascProd n (a + t) p * descProd n p (a + t))).prod := by
  rw [conjAscDescProd_def, braidRev_list_range_map]
  refine congrArg List.prod (List.map_congr_left fun u hu ↦ ?_)
  rw [List.mem_range] at hu
  rw [braidRev_mul, braidRev_ascProd, braidRev_descProd, show j + 1 - (j + 2 - a - 1 - u) = a + u
    by omega]

/-- **Lemma (`\ref{01 of 22 june 2022}`, part 1)**:
`(s_k ⋯ s_i^2 ⋯ s_k) ⋯ (s_{j+1} ⋯ s_i^2 ⋯ s_{j+1})` decomposes as
`(s_k ⋯ s_a)^x ⋅ c_{a-1,b} ⋅ \bar{c}_{a-1,b} ⋅ \bar{c}_{j+1,a+x-1}` for
`1 ≤ i < a ≤ j + 1 ≤ k ≤ n` with `x = k - j` and `b = i + (k - (j + 1))`. -/
theorem conjDescAscProd_eq_frakC {n i a j k : ℕ} (hi : 1 ≤ i) (hia : i < a) (haj : a ≤ j + 1)
    (hjk : j + 1 ≤ k) (hkn : k ≤ n) :
    conjDescAscProd n i j k =
      descProd n k a ^ (k - j) * frakC n (k - j) (a - 1) (i + (k - (j + 1))) *
        braidRev n (frakC n (k - j) (a - 1) (i + (k - (j + 1)))) *
        braidRev n (frakC n (k - j) (j + 1) (a + (k - j) - 1)) := by
  have hb : i + (k - (j + 1)) = i + (k - j) - 1 := by omega
  have h1 := conjDescAscProd_eq_pow_mul_frakC hi (by omega) hjk hkn
  have h2 := descProd_pow_eq_mul_frakC (x := k - j) (k := k) hi hia.le (by omega) (by omega) hkn
  have hCD := frakC_eq_frakD (n := n) (x := j + 2 - i) (α := i + (k - j) - 1) (β := j + 1)
    (by omega) (by omega) (by omega)
  have hsplit : frakC n (k - j) (j + 1) (i + (k - (j + 1))) =
      frakC n (k - j) (j + 1) (a + (k - j) - 1) *
        frakC n (k - j) (a - 1) (i + (k - (j + 1))) := by
    have hm := frakC_mul_frakC (n := n) (x := k - j) (α := j + 1) (γ := a + (k - j) - 1)
      (β := i + (k - (j + 1))) (by omega) (by omega) (by omega)
    rwa [show a + (k - j) - 1 - (k - j) = a - 1 by omega, eq_comm] at hm
  have hrev : frakD n (i + (k - j) - 1 + (j + 2 - i) - (j + 1)) (i + (k - j) - 1) (j + 1) =
      braidRev n (frakC n (k - j) (a - 1) (i + (k - (j + 1)))) *
        braidRev n (frakC n (k - j) (j + 1) (a + (k - j) - 1)) := by
    rw [show i + (k - j) - 1 + (j + 2 - i) - (j + 1) = k - j by omega, ← hb, ← braidRev_frakC,
      hsplit, braidRev_mul]
  rw [h1, h2, hCD, hrev, ← hb]; simp only [mul_assoc]

/-- **Lemma (`\ref{01 of 22 june 2022}`, part 4)**:
word reversal of part 1. -/
theorem braidRev_conjDescAscProd_eq_frakC {n i a j k : ℕ} (hi : 1 ≤ i) (hia : i < a)
    (haj : a ≤ j + 1) (hjk : j + 1 ≤ k) (hkn : k ≤ n) :
    braidRev n (conjDescAscProd n i j k) =
      frakC n (k - j) (j + 1) (a + (k - j) - 1) *
        frakC n (k - j) (a - 1) (i + (k - (j + 1))) *
        braidRev n (frakC n (k - j) (a - 1) (i + (k - (j + 1)))) *
        ascProd n a k ^ (k - j) := by
  have h := congrArg (braidRev n) (conjDescAscProd_eq_frakC hi hia haj hjk hkn)
  simpa only [braidRev_mul, braidRev_pow, braidRev_descProd, braidRev_involutive,
    mul_assoc] using h

private lemma strandRev_desc_eq {n a b : ℕ} (a' b' : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n)
    (ha' : n + 1 - b = a') (hb' : n + 1 - a = b') :
    strandRev (n + 1) (descProd n b a) = ascProd n a' b' := by
  subst ha' hb'; exact strandRev_descProd ha hab hb

private lemma strandRev_asc_eq {n a b : ℕ} (a' b' : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n)
    (ha' : n + 1 - b = a') (hb' : n + 1 - a = b') :
    strandRev (n + 1) (ascProd n a b) = descProd n b' a' := by
  subst ha' hb'; exact strandRev_ascProd ha hab hb

private lemma strandRev_frakC_eq {n x α β : ℕ} (α' β' : ℕ) (hx : 1 ≤ x) (hxb : x ≤ β)
    (hba : β ≤ α + x) (han : α + x - 1 ≤ n) (ha' : n + 1 - α = α') (hb' : n + 1 - β = β') :
    strandRev (n + 1) (frakC n x α β) = frakD n x α' β' := by
  subst ha' hb'; exact strandRev_frakC hx hxb hba han

/-- **Lemma (`\ref{01 of 22 june 2022}`, part 3)**:
`(s_a ⋯ s_p^2 ⋯ s_a) ⋯ (s_{j+1} ⋯ s_p^2 ⋯ s_{j+1})` decomposes as
`(s_a ⋯ s_k)^y ⋅ d_{k+1,h} ⋅ \bar{d}_{k+1,h} ⋅ \bar{d}_{j+1,k-y+1}` for
`1 ≤ a ≤ j + 1 ≤ k < p ≤ n` with `y = j + 2 - a` and `h = a + (p - (j + 1))`. -/
theorem braidRev_conjAscDescProd_eq_frakD {n a j k p : ℕ} (ha : 1 ≤ a) (haj : a ≤ j + 1)
    (hjk : j + 1 ≤ k) (hkp : k < p) (hpn : p ≤ n) :
    braidRev n (conjAscDescProd n a j p) =
      ascProd n a k ^ (j + 2 - a) * frakD n (j + 2 - a) (k + 1) (a + (p - (j + 1))) *
        braidRev n (frakD n (j + 2 - a) (k + 1) (a + (p - (j + 1)))) *
        braidRev n (frakD n (j + 2 - a) (j + 1) (k - (j + 2 - a) + 1)) := by
  have h1 := congrArg (strandRev (n + 1))
    (conjDescAscProd_eq_frakC (n := n) (i := n + 1 - p) (a := n + 1 - k)
      (j := n - 1 - j) (k := n + 1 - a) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hlhs : strandRev (n + 1) (conjDescAscProd n (n + 1 - p) (n - 1 - j) (n + 1 - a)) =
      braidRev n (conjAscDescProd n a j p) := by
    rw [conjDescAscProd_def, braidRev_conjAscDescProd_eq_list_prod (by omega),
      map_list_prod, List.map_map, show n + 1 - a - (n - 1 - j) = j + 2 - a by omega]
    refine congrArg List.prod (List.map_congr_left fun t ht ↦ ?_)
    rw [List.mem_range] at ht; dsimp [Function.comp_def]
    rw [map_mul, strandRev_desc_eq (a + t) p (by omega) (by omega) (by omega) (by omega)
        (by omega),
      strandRev_asc_eq (a + t) p (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [map_mul, map_pow, strandRev_braidRev, hlhs,
    show n + 1 - a - (n - 1 - j) = j + 2 - a by omega] at h1
  rw [strandRev_desc_eq a k (by omega) (by omega) (by omega) (by omega) (by omega),
    strandRev_frakC_eq (k + 1) (a + (p - (j + 1))) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega),
    strandRev_frakC_eq (j + 1) (k - (j + 2 - a) + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)] at h1
  exact h1

/-- **Lemma (`\ref{01 of 22 june 2022}`, part 2)**:
word reversal of part 3. -/
theorem conjAscDescProd_eq_frakD {n a j k p : ℕ} (ha : 1 ≤ a) (haj : a ≤ j + 1)
    (hjk : j + 1 ≤ k) (hkp : k < p) (hpn : p ≤ n) :
    conjAscDescProd n a j p =
      frakD n (j + 2 - a) (j + 1) (k - (j + 2 - a) + 1) *
        frakD n (j + 2 - a) (k + 1) (a + (p - (j + 1))) *
        braidRev n (frakD n (j + 2 - a) (k + 1) (a + (p - (j + 1)))) *
        descProd n k a ^ (j + 2 - a) := by
  have h := congrArg (braidRev n) (braidRev_conjAscDescProd_eq_frakD ha haj hjk hkp hpn)
  simpa only [braidRev_mul, braidRev_pow, braidRev_ascProd, braidRev_involutive,
    mul_assoc] using h

/-- **Corollary (`\ref{02 of 22 june 2022}`, part 1)**:
`c_{j+1, a+x-1} = d_{j+1, k-y+1}` for `a ≤ j + 1 ≤ k` with `x = k - j` and `y = j + 2 - a`. -/
theorem frakC_eq_frakD_box {n a j k : ℕ} (ha : 1 ≤ a) (haj : a ≤ j + 1) (hjk : j + 1 ≤ k) :
    frakC n (k - j) (j + 1) (a + (k - j) - 1) =
      frakD n (j + 2 - a) (j + 1) (k - (j + 2 - a) + 1) := by
  have h := frakC_eq_frakD (n := n) (x := k - j) (α := j + 1) (β := a + (k - j) - 1)
    (by omega) (by omega) (by omega)
  conv_rhs at h =>
    rw [show j + 1 + (k - j) - (a + (k - j) - 1) = j + 2 - a by omega,
      show a + (k - j) - 1 = k - (j + 2 - a) + 1 by omega]
  exact h

/-- **Corollary (`\ref{02 of 22 june 2022}`, part 2)**:
`\bar{c}_{j+1, a+x-1} = \bar{d}_{j+1, k-y+1}`. -/
theorem braidRev_frakC_eq_braidRev_frakD_box {n a j k : ℕ} (ha : 1 ≤ a) (haj : a ≤ j + 1)
    (hjk : j + 1 ≤ k) :
    braidRev n (frakC n (k - j) (j + 1) (a + (k - j) - 1)) =
      braidRev n (frakD n (j + 2 - a) (j + 1) (k - (j + 2 - a) + 1)) :=
  congrArg (braidRev n) (frakC_eq_frakD_box ha haj hjk)

/-- **Lemma (`\ref{2nd of 03 march 2022}`, part 1)**:
`(s_j ⋯ s_i^2 ⋯ s_j)(s_{j-1} ⋯ s_i^2 ⋯ s_{j-1})` for `1 ≤ i`, `i + 2 ≤ j ≤ n`. -/
theorem twoStep_conjDescAscProd_eq {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i + 2 ≤ j) (h3 : j ≤ n) :
    (descProd n j i * ascProd n i j) * (descProd n (j - 1) i * ascProd n i (j - 1)) =
      descProd n j (i + 1) ^ 2 * genS n i * genS n (i + 1) *
        ((List.range (j - i)).map (fun t ↦ genS n (i + 1 + t) * genS n (i + t))).prod := by
  have h := conjDescAscProd_eq_frakC (n := n) (i := i) (a := i + 1) (j := j - 2) (k := j)
    h1 (by omega) (by omega) (by omega) h3
  rw [conjDescAscProd_def, show j - (j - 2) = 2 by omega, List.range_succ, List.range_one,
    List.map_append, List.map_singleton, List.map_singleton, List.prod_append,
    List.prod_singleton, List.prod_singleton, Nat.sub_zero, show i + 1 - 1 = i by omega,
    show i + (j - (j - 2 + 1)) = i + 1 by omega, show j - 2 + 1 = j - 1 by omega,
    show i + 1 + 2 - 1 = i + 2 by omega] at h
  have hc1 : frakC n 2 i (i + 1) = genS n i * genS n (i + 1) := by
    rw [show i + 1 = i + 2 - 1 by omega, frakC_single (by omega),
      show i + 2 - 1 = i + 1 by omega, ascProd_succ_right h1 (by omega), ascProd_self h1]
  have hD : braidRev n (frakC n 2 (j - 1) (i + 2)) =
      ((List.range (j - i - 1)).map
        (fun t ↦ genS n (i + 2 + t) * genS n (i + 1 + t))).prod := by
    rw [braidRev_frakC, frakD_def, show j - 1 + 2 - (i + 2) = j - i - 1 by omega]
    refine congrArg List.prod (List.map_congr_left fun t _ ↦ ?_)
    rw [show i + 2 + 1 + t - 2 = i + 1 + t by omega, show i + 2 + t = (i + 1 + t) + 1 by omega,
      descProd_succ_left (by omega : 1 ≤ i + 1 + t) (by omega), descProd_self (by omega)]
  have hjoin : (genS n (i + 1) * genS n i) *
      ((List.range (j - i - 1)).map (fun t ↦ genS n (i + 2 + t) * genS n (i + 1 + t))).prod =
      ((List.range (j - i)).map (fun t ↦ genS n (i + 1 + t) * genS n (i + t))).prod := by
    conv_rhs => rw [show j - i = 1 + (j - i - 1) by omega, List.range_add]
    rw [List.map_append, List.prod_append, List.range_one, List.map_singleton,
      List.prod_singleton, add_zero]
    congr 1; simp only [List.map_map, Function.comp_def]
    exact congrArg List.prod (List.map_congr_left fun t _ ↦ by
      rw [show i + 1 + (1 + t) = i + 2 + t by omega, show i + (1 + t) = i + 1 + t by omega])
  rw [hc1, braidRev_mul, braidRev_genS, braidRev_genS, hD] at h
  rw [h]; simp only [mul_assoc, hjoin]

/-- **Lemma (`\ref{2nd of 03 march 2022}`, part 2)**:
`(s_i ⋯ s_j^2 ⋯ s_i)(s_{i+1} ⋯ s_j^2 ⋯ s_{i+1})` for `1 ≤ i`, `i + 2 ≤ j ≤ n`. -/
theorem twoStep_conjAscDescProd_rev_eq {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i + 2 ≤ j) (h3 : j ≤ n) :
    (ascProd n i j * descProd n j i) * (ascProd n (i + 1) j * descProd n j (i + 1)) =
      ascProd n i (j - 1) ^ 2 * genS n j * genS n (j - 1) *
        ((List.range (j - i)).map (fun t ↦ genS n (j - 1 - t) * genS n (j - t))).prod := by
  have h := congrArg (strandRev (n + 1))
    (twoStep_conjDescAscProd_eq (n := n) (i := n + 1 - j) (j := n + 1 - i)
      (by omega) (by omega) (by omega))
  simp only [map_mul, map_pow, strandRev_genS, map_list_prod, List.map_map, Function.comp_def,
    show n + 1 - i - (n + 1 - j) = j - i by omega] at h
  rw [strandRev_desc_eq i j (by omega) (by omega) (by omega) (by omega) (by omega),
    strandRev_asc_eq i j (by omega) (by omega) (by omega) (by omega) (by omega),
    strandRev_desc_eq (i + 1) j (by omega) (by omega) (by omega) (by omega) (by omega),
    strandRev_asc_eq (i + 1) j (by omega) (by omega) (by omega) (by omega) (by omega),
    strandRev_desc_eq i (j - 1) (by omega) (by omega) (by omega) (by omega) (by omega),
    show n + 1 - (n + 1 - j) = j by omega,
    show n + 1 - (n + 1 - j + 1) = j - 1 by omega] at h
  refine h.trans ?_; congr 1
  refine congrArg List.prod (List.map_congr_left fun t ht ↦ ?_)
  rw [List.mem_range] at ht
  rw [show n + 1 - (n + 1 - j + 1 + t) = j - 1 - t by omega,
    show n + 1 - (n + 1 - j + t) = j - t by omega]

private lemma braidRev_range_genS_pair {n L : ℕ} {f g f' g' : ℕ → ℕ}
    (hf : ∀ u < L, f (L - 1 - u) = g' u) (hg : ∀ u < L, g (L - 1 - u) = f' u) :
    braidRev n ((List.range L).map (fun t ↦ genS n (f t) * genS n (g t))).prod =
      ((List.range L).map (fun u ↦ genS n (f' u) * genS n (g' u))).prod := by
  rw [braidRev_list_range_map]
  refine congrArg List.prod (List.map_congr_left fun u hu ↦ ?_)
  rw [List.mem_range] at hu
  rw [braidRev_mul, braidRev_genS, braidRev_genS, hf u hu, hg u hu]

/-- **Lemma (`\ref{2nd of 03 march 2022}`, part 3)**:
`(s_{j-1} ⋯ s_i^2 ⋯ s_{j-1})(s_j ⋯ s_i^2 ⋯ s_j)` for `1 ≤ i`, `i + 2 ≤ j ≤ n`. -/
theorem twoStep_conjDescAscProd_rev_eq {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i + 2 ≤ j) (h3 : j ≤ n) :
    (descProd n (j - 1) i * ascProd n i (j - 1)) * (descProd n j i * ascProd n i j) =
      ((List.range (j - i)).map (fun t ↦ genS n (j - 1 - t) * genS n (j - t))).prod *
        genS n (i + 1) * genS n i * ascProd n (i + 1) j ^ 2 := by
  have h := congrArg (braidRev n) (twoStep_conjDescAscProd_eq h1 h2 h3)
  simp only [braidRev_mul, braidRev_pow, braidRev_descProd, braidRev_ascProd, braidRev_genS] at h
  rw [braidRev_range_genS_pair (f' := fun t ↦ j - 1 - t) (g' := fun t ↦ j - t)
    (fun _ hu ↦ by omega) (fun _ hu ↦ by omega)] at h
  simpa only [mul_assoc] using h

/-- **Lemma (`\ref{2nd of 03 march 2022}`, part 4)**:
`(s_{i+1} ⋯ s_j^2 ⋯ s_{i+1})(s_i ⋯ s_j^2 ⋯ s_i)` for `1 ≤ i`, `i + 2 ≤ j ≤ n`. -/
theorem twoStep_conjAscDescProd_eq {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i + 2 ≤ j) (h3 : j ≤ n) :
    (ascProd n (i + 1) j * descProd n j (i + 1)) * (ascProd n i j * descProd n j i) =
      ((List.range (j - i)).map (fun t ↦ genS n (i + 1 + t) * genS n (i + t))).prod *
        genS n (j - 1) * genS n j * descProd n (j - 1) i ^ 2 := by
  have h := congrArg (braidRev n) (twoStep_conjAscDescProd_rev_eq h1 h2 h3)
  simp only [braidRev_mul, braidRev_pow, braidRev_descProd, braidRev_ascProd, braidRev_genS] at h
  rw [braidRev_range_genS_pair (f' := fun t ↦ i + 1 + t) (g' := fun t ↦ i + t)
    (fun _ hu ↦ by omega) (fun _ hu ↦ by omega)] at h
  simpa only [mul_assoc] using h

end FrakCDSweepAndBox

section BoxAndCommutatorProposition

private lemma subHalfTwist_comm_of_far {n a b i j : ℕ} (h : b + 2 ≤ i ∨ j + 2 ≤ a) :
    Commute (subHalfTwist n a b) (subHalfTwist n i j) := by
  by_cases hab : 1 ≤ a ∧ a ≤ b ∧ b ≤ n
  · rcases hab with ⟨h1, h2, h3⟩
    revert h h3
    induction b, h2 using Nat.le_induction with
    | base =>
      intro h h3
      rw [subHalfTwist_self h1 h3]
      exact genS_comm_subHalfTwist (by omega)
    | succ b hab ih =>
      intro h h3
      rw [subHalfTwist_succ_right h1 hab h3]
      exact (ih (by omega) (by omega)).mul_left (descProd_comm_subHalfTwist (by omega))
  · rw [subHalfTwist_def, ite_eq_right_of_eq_false _ _ (eq_false hab)]; exact Commute.one_left _

/-- **Proposition (`\ref{3 of 29 january 2022}`, part 1, index form)**:
`ℓ_{i₁,j₁}^2` and `ℓ_{i₂,j₂}^2` commute whenever `j₁ + 2 ≤ i₂ ∨ j₂ + 2 ≤ i₁`. -/
theorem subFullTwist_comm_of_far {n i1 j1 i2 j2 : ℕ} (h : j1 + 2 ≤ i2 ∨ j2 + 2 ≤ i1) :
    Commute (subFullTwist n i1 j1) (subFullTwist n i2 j2) := by
  rw [subFullTwist_def, subFullTwist_def]
  exact (subHalfTwist_comm_of_far h).pow_left 2 |>.pow_right 2

/-- **Proposition (`\ref{3 of 29 january 2022}`, part 1, subgraph form)**:
`ℓ_J^2` and `ℓ_K^2` commute whenever `2 ≤ d(J, K)`. -/
theorem ConnSubgraph.fullTwist_comm_of_dist {n : ℕ} {J K : ConnSubgraph n}
    (h : 2 ≤ intervalDist J K) :
    Commute J.fullTwist K.fullTwist := by
  rw [ConnSubgraph.fullTwist_def, ConnSubgraph.fullTwist_def]
  exact subFullTwist_comm_of_far (two_le_intervalDist_iff.mp h)

/-- **Proposition (`\ref{3 of 29 january 2022}`, part 2, index form)**:
`ℓ_{a,b}^2` and `ℓ_{c,d}^2` commute whenever one interval is contained in the other. -/
theorem subFullTwist_comm_of_sub {n a b c d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n)
    (hc : 1 ≤ c) (hcd : c ≤ d) (hd : d ≤ n) (hsub : (c ≤ a ∧ b ≤ d) ∨ (a ≤ c ∧ d ≤ b)) :
    Commute (subFullTwist n a b) (subFullTwist n c d) := by
  rcases hsub with ⟨hca, hbd⟩ | ⟨hac, hdb⟩
  · exact commute_subFullTwist_of_sub hc hca hab hbd hd
  · exact (commute_subFullTwist_of_sub ha hac hcd hdb hb).symm

/-- **Proposition (`\ref{3 of 29 january 2022}`, part 2, subgraph form)**:
`ℓ_J^2` and `ℓ_K^2` commute whenever `J ⊆ K` or `K ⊆ J`. -/
theorem ConnSubgraph.fullTwist_comm_of_sub {n : ℕ} {J K : ConnSubgraph n}
    (h : J.Sub K ∨ K.Sub J) :
    Commute J.fullTwist K.fullTwist := by
  rw [ConnSubgraph.fullTwist_def, ConnSubgraph.fullTwist_def]
  rcases h with hJK | hKJ
  · rw [ConnSubgraph.sub_def] at hJK
    exact commute_subFullTwist_of_sub K.one_le_lo hJK.1 J.lo_le_hi hJK.2 K.hi_le_n
  · rw [ConnSubgraph.sub_def] at hKJ
    exact (commute_subFullTwist_of_sub J.one_le_lo hKJ.1 K.lo_le_hi hKJ.2 J.hi_le_n).symm

private lemma commute_list_prod_right {G : Type*} [Monoid G] {a : G} {l : List G}
    (h : ∀ y ∈ l, Commute a y) : Commute a l.prod := by
  induction l with
  | nil => exact Commute.one_right _
  | cons b u ih =>
    rw [List.prod_cons]
    exact (h b List.mem_cons_self).mul_right (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

private lemma list_prod_comm_of_forall {G : Type*} [Monoid G] {l1 l2 : List G}
    (h : ∀ x ∈ l1, ∀ y ∈ l2, Commute x y) :
    Commute l1.prod l2.prod := by
  induction l1 with
  | nil => exact Commute.one_left _
  | cons a t ih =>
    rw [List.prod_cons]
    exact (commute_list_prod_right (h a List.mem_cons_self)).mul_left
      (ih fun x hx y hy ↦ h x (List.mem_cons_of_mem _ hx) y hy)

private lemma list_prod_comm_map {n L1 L2 : ℕ} {f g : ℕ → BraidGroup (n + 1)}
    (h : ∀ t1 < L1, ∀ t2 < L2, f t1 * g t2 = g t2 * f t1) :
    Commute ((List.range L1).map f).prod ((List.range L2).map g).prod :=
  list_prod_comm_of_forall fun _ hu _ hv ↦ by
    rcases List.mem_map.mp hu with ⟨t1, ht1, rfl⟩
    rcases List.mem_map.mp hv with ⟨t2, ht2, rfl⟩
    exact h t1 (List.mem_range.mp ht1) t2 (List.mem_range.mp ht2)

private lemma commute_frakC_frakD_box {n i a j k p : ℕ} (hi : 1 ≤ i) (hia : i < a)
    (haj : a ≤ j + 1) (hjk : j + 1 ≤ k) (hkp : k < p) :
    Commute
      (frakC n (k - j) (a - 1) (i + (k - (j + 1))) *
        braidRev n (frakC n (k - j) (a - 1) (i + (k - (j + 1)))))
      (frakD n (j + 2 - a) (k + 1) (a + (p - (j + 1))) *
        braidRev n (frakD n (j + 2 - a) (k + 1) (a + (p - (j + 1))))) := by
  rw [braidRev_frakC, braidRev_frakD, frakC_def, frakC_def, frakD_def, frakD_def]
  refine ((list_prod_comm_map ?_).mul_right (list_prod_comm_map ?_)).mul_left
    ((list_prod_comm_map ?_).mul_right (list_prod_comm_map ?_)) <;> intro t1 ht1 t2 ht2
  · exact ascProd_comm_descProd (Or.inl (by omega))
  · exact ascProd_comm_ascProd (Or.inl (by omega))
  · exact descProd_comm_descProd (Or.inl (by omega))
  · exact (ascProd_comm_descProd (Or.inr (by omega))).symm

/-- **Proposition (`\ref{3 of 29 january 2022}`, part 3, index form)**:
the length-five palindromic box relation
`ℓ_{i,k}^{-2} ℓ_{i,j}^2 ℓ_{a,k}^2 ℓ_{j+2,p}^2 ℓ_{a,p}^{-2} =`
`ℓ_{a,p}^{-2} ℓ_{j+2,p}^2 ℓ_{a,k}^2 ℓ_{i,j}^2 ℓ_{i,k}^{-2}`
for `1 ≤ i < a ≤ j + 1 ≤ k < p ≤ n`. -/
theorem subFullTwist_box_rel {n i a j k p : ℕ} (hi : 1 ≤ i) (hia : i < a) (haj : a ≤ j + 1)
    (hjk : j + 1 ≤ k) (hkp : k < p) (hpn : p ≤ n) :
    (subFullTwist n i k)⁻¹ * subFullTwist n i j * subFullTwist n a k *
        subFullTwist n (j + 2) p * (subFullTwist n a p)⁻¹ =
      (subFullTwist n a p)⁻¹ * subFullTwist n (j + 2) p * subFullTwist n a k *
        subFullTwist n i j * (subFullTwist n i k)⁻¹ := by
  let x := k - j; let y := j + 2 - a
  let b := i + (k - (j + 1)); let h := a + (p - (j + 1))
  let C1 := frakC n x (a - 1) b; let C2 := frakC n x (j + 1) (a + x - 1)
  let D1 := frakD n y (k + 1) h; let D2 := frakD n y (j + 1) (k - y + 1)
  have hCD2 : C2 = D2 := frakC_eq_frakD_box (by omega) haj hjk
  have hmid : (C1 * braidRev n C1)⁻¹ * (D1 * braidRev n D1)⁻¹ =
      (D1 * braidRev n D1)⁻¹ * (C1 * braidRev n C1)⁻¹ :=
    ((commute_frakC_frakD_box hi hia haj hjk hkp).inv_left.inv_right).eq
  have hik_L : (subFullTwist n i k)⁻¹ * subFullTwist n i j = (conjDescAscProd n i j k)⁻¹ := by
    rw [subFullTwist_eq_mul_conjDescAscProd (j := j) hi (by omega) (by omega) (by omega)]; group
  have hap_L : subFullTwist n (j + 2) p * (subFullTwist n a p)⁻¹ =
      (conjAscDescProd n a j p)⁻¹ := by
    rw [subFullTwist_eq_conjAscDescProd_mul (a := a) (j := j) (by omega) (by omega) (by omega)
      hpn]; group
  have hik_R : subFullTwist n i j * (subFullTwist n i k)⁻¹ =
      (braidRev n (conjDescAscProd n i j k))⁻¹ := by
    have hr := congrArg (braidRev n) (subFullTwist_eq_mul_conjDescAscProd (n := n) (i := i)
      (j := j) (k := k) hi (by omega) (by omega) (by omega))
    simp only [braidRev_subFullTwist, braidRev_mul] at hr; rw [hr]; group
  have hap_R : (subFullTwist n a p)⁻¹ * subFullTwist n (j + 2) p =
      (braidRev n (conjAscDescProd n a j p))⁻¹ := by
    have hr := congrArg (braidRev n) (subFullTwist_eq_conjAscDescProd_mul (n := n) (a := a)
      (j := j) (p := p) (by omega) (by omega) (by omega) hpn)
    simp only [braidRev_subFullTwist, braidRev_mul] at hr; rw [hr]; group
  have hpow_d : subFullTwist n a k = descProd n k a ^ x * descProd n k a ^ y := by
    rw [subFullTwist_eq_descProd_pow (by omega) (by omega) (by omega), ← pow_add,
      show k - a + 2 = x + y by omega]
  have hpow_a : subFullTwist n a k = ascProd n a k ^ y * ascProd n a k ^ x := by
    rw [subFullTwist_eq_ascProd_pow (by omega) (by omega) (by omega), ← pow_add,
      show k - a + 2 = y + x by omega]
  have hL1 : conjDescAscProd n i j k = descProd n k a ^ x * C1 * braidRev n C1 * braidRev n C2 :=
    conjDescAscProd_eq_frakC hi hia haj hjk (by omega)
  have hL2 : conjAscDescProd n a j p = D2 * D1 * braidRev n D1 * descProd n k a ^ y :=
    conjAscDescProd_eq_frakD (by omega) haj hjk hkp hpn
  have hR1 : braidRev n (conjAscDescProd n a j p) =
      ascProd n a k ^ y * D1 * braidRev n D1 * braidRev n D2 :=
    braidRev_conjAscDescProd_eq_frakD (by omega) haj hjk hkp hpn
  have hR2 : braidRev n (conjDescAscProd n i j k) =
      C2 * C1 * braidRev n C1 * ascProd n a k ^ x :=
    braidRev_conjDescAscProd_eq_frakC hi hia haj hjk (by omega)
  have hLHS : (subFullTwist n i k)⁻¹ * subFullTwist n i j * subFullTwist n a k *
      subFullTwist n (j + 2) p * (subFullTwist n a p)⁻¹ =
      (braidRev n C2)⁻¹ * (C1 * braidRev n C1)⁻¹ * (D1 * braidRev n D1)⁻¹ * D2⁻¹ := by
    calc _ = ((subFullTwist n i k)⁻¹ * subFullTwist n i j) * subFullTwist n a k *
          (subFullTwist n (j + 2) p * (subFullTwist n a p)⁻¹) := by group
      _ = (descProd n k a ^ x * C1 * braidRev n C1 * braidRev n C2)⁻¹ *
            (descProd n k a ^ x * descProd n k a ^ y) *
            (D2 * D1 * braidRev n D1 * descProd n k a ^ y)⁻¹ := by
          rw [hik_L, hap_L, hpow_d, hL1, hL2]
      _ = _ := by group
  have hRHS : (subFullTwist n a p)⁻¹ * subFullTwist n (j + 2) p * subFullTwist n a k *
      subFullTwist n i j * (subFullTwist n i k)⁻¹ =
      (braidRev n D2)⁻¹ * (D1 * braidRev n D1)⁻¹ * (C1 * braidRev n C1)⁻¹ * C2⁻¹ := by
    calc _ = ((subFullTwist n a p)⁻¹ * subFullTwist n (j + 2) p) * subFullTwist n a k *
          (subFullTwist n i j * (subFullTwist n i k)⁻¹) := by group
      _ = (ascProd n a k ^ y * D1 * braidRev n D1 * braidRev n D2)⁻¹ *
            (ascProd n a k ^ y * ascProd n a k ^ x) *
            (C2 * C1 * braidRev n C1 * ascProd n a k ^ x)⁻¹ := by
          rw [hap_R, hik_R, hpow_a, hR1, hR2]
      _ = _ := by group
  rw [hLHS, hRHS, hCD2]; simp only [mul_assoc]
  rw [← mul_assoc (C1 * braidRev n C1)⁻¹, hmid, mul_assoc]

/-- **Proposition (`\ref{3 of 29 january 2022}`, part 3, subgraph form)**:
for any compatible triple `(A, B, C)` of connected subgraphs of `A_n`,
`(A ∪ B)^{-2} ℓ_A^2 ℓ_B^2 ℓ_C^2 (B ∪ C)^{-2} = (C ∪ B)^{-2} ℓ_C^2 ℓ_B^2 ℓ_A^2 (B ∪ A)^{-2}`. -/
theorem ConnSubgraph.fullTwist_box_rel {n : ℕ} {A B C : ConnSubgraph n}
    (h : A.Compatible B C) :
    (A.span B).fullTwist⁻¹ * (A.fullTwist * B.fullTwist * C.fullTwist) *
        (B.span C).fullTwist⁻¹ =
      (C.span B).fullTwist⁻¹ * (C.fullTwist * B.fullTwist * A.fullTwist) *
        (B.span A).fullTwist⁻¹ := by
  have case_left : ∀ {X Y Z : ConnSubgraph n},
      Z.lo = X.hi + 2 → X.lo < Y.lo → Y.lo ≤ X.hi + 1 → X.hi + 1 ≤ Y.hi → Y.hi < Z.hi →
      (X.span Y).fullTwist⁻¹ * (X.fullTwist * Y.fullTwist * Z.fullTwist) *
          (Y.span Z).fullTwist⁻¹ =
        (Z.span Y).fullTwist⁻¹ * (Z.fullTwist * Y.fullTwist * X.fullTwist) *
          (Y.span X).fullTwist⁻¹ := by
    intro X Y Z hZlo hXYlo hYloX hXYhi hYZhi
    rw [ConnSubgraph.span_comm Z Y, ConnSubgraph.span_comm Y X]
    simp only [ConnSubgraph.fullTwist_def, ConnSubgraph.span_lo, ConnSubgraph.span_hi]
    rw [min_eq_left hXYlo.le, max_eq_right (by omega : X.hi ≤ Y.hi),
      min_eq_left (hYloX.trans (by omega : X.hi + 1 ≤ Z.lo)),
      max_eq_right hYZhi.le, hZlo]
    simpa only [mul_assoc] using
      subFullTwist_box_rel X.one_le_lo hXYlo hYloX hXYhi hYZhi Z.hi_le_n
  rw [ConnSubgraph.compatible_def] at h
  rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact case_left h1 h2 h3 h4 h5
  · exact (case_left h1 h2 h3 h4 h5).symm

end BoxAndCommutatorProposition

end

end Papers.arxiv_2208_02120
