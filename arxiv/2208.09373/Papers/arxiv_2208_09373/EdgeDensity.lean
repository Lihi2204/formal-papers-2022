module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "An $2\sqrt{k}$-approximation
   algorithm for minimum power $k$ edge disjoint $st$ -paths", arXiv:2208.09373,
   https://arxiv.org/abs/2208.09373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2208_09373.MinCutOrdering

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-Density Bound (Lemma `l:bound`), Induced-Subgraph Lemma (`l:edp`), and Corollary `c:edp`

Formalization of Lemma `l:bound`, Lemma `l:edp`, and Corollary `c:edp`
(`main.tex:189-192, 230-234, 315-317, 373-436`) of Zeev Nutov,
*A $2\sqrt{2k}$-approximation algorithm for minimum power $k$ edge disjoint $st$-paths*
(`arXiv:2208.09373`).

## Main results

* `card_arcs_le_sqrt_two_mul_of_ordering`: **Lemma `l:bound`** (`main.tex:373-377`).
* `exists_minimal_orientation`: orienting $k$ edge-disjoint $st$-paths in a minimally
  $k$-$st$-edge-connected simple graph produces a minimally $k$-$st$-arc-connected orientation
  (`main.tex:315-317`).
* `card_induced_arcs_le_sqrt_two_mul`, `card_induced_edges_le_sqrt_two_mul`: **Lemma `l:edp`**
  (`main.tex:230-234, 427-436`).
* `card_edges_le_sqrt_two_mul_card_verts`, `card_arcs_le_sqrt_two_mul_card_verts`:
  **Corollary `c:edp`** (`main.tex:189-192`).
-/

public section

namespace Papers.arxiv_2208_09373

open Finset
open Cslib.Algorithms.Lean.MaxFlow

/-! ### Part 1: Proof of Lemma `l:bound` (`main.tex:373-425`) -/

section LemmaBound

/-- All forward pairs `(a, b)` on `Fin n` with length `b - a ≤ ℓ` (`main.tex:387`). -/
private def shortPairs (n ℓ : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.val < p.2.val ∧ p.2.val - p.1.val ≤ ℓ

/-- Pairs `(a, b)` on `Fin n` of exact length `j` (`main.tex:388`). -/
private def exactLenPairs (n j : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.val < p.2.val ∧ p.2.val - p.1.val = j

private theorem card_exactLenPairs (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (exactLenPairs n j).card = n - j := by
  have hbij : (exactLenPairs n j).card = (Finset.range (n - j)).card := by
    refine Finset.card_bij (fun p _ ↦ p.1.val) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun a ha ↦ ?_)
    · obtain ⟨hlt, heq⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by omega)
    · obtain ⟨hlt₁, heq₁⟩ := (Finset.mem_filter.mp hp₁).2
      obtain ⟨hlt₂, heq₂⟩ := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
    · have ha' : a < n - j := Finset.mem_range.mp ha
      refine ⟨(⟨a, by omega⟩, ⟨a + j, by omega⟩), ?_, rfl⟩
      simp only [exactLenPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Finset.card_range]

private theorem two_mul_card_shortPairs (n ℓ : ℕ) (hℓ : ℓ ≤ n) :
    2 * (shortPairs n ℓ).card = ℓ * (2 * n - ℓ - 1) := by
  induction ℓ with
  | zero =>
    have h0 : shortPairs n 0 = ∅ := by
      ext p
      simp only [shortPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      omega
    simp [h0]
  | succ ℓ ih =>
    have hdisj : Disjoint (shortPairs n ℓ) (exactLenPairs n (ℓ + 1)) := by
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      have h1 := (Finset.mem_filter.mp hp₁).2.2
      have h2 := (Finset.mem_filter.mp hp₂).2.2
      omega
    have hunion : shortPairs n (ℓ + 1) = shortPairs n ℓ ∪ exactLenPairs n (ℓ + 1) := by
      ext p
      simp only [shortPairs, exactLenPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, mul_add, ih (by omega),
      card_exactLenPairs n (ℓ + 1) (by omega) hℓ]
    zify [show ℓ + 1 ≤ n by omega, show ℓ + 1 ≤ 2 * n by omega, show ℓ ≤ 2 * n by omega,
      show 1 ≤ 2 * n - ℓ by omega, show 1 ≤ 2 * n - (ℓ + 1) by omega]
    ring

private theorem six_mul_sumLen_shortPairs (n ℓ : ℕ) (hℓ : ℓ ≤ n) :
    6 * (∑ p ∈ shortPairs n ℓ, (p.2.val - p.1.val)) =
      ℓ * (ℓ + 1) * (3 * n - 2 * ℓ - 1) := by
  induction ℓ with
  | zero =>
    have h0 : shortPairs n 0 = ∅ := by
      ext p
      simp only [shortPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      omega
    simp [h0]
  | succ ℓ ih =>
    have hdisj : Disjoint (shortPairs n ℓ) (exactLenPairs n (ℓ + 1)) := by
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      have h1 := (Finset.mem_filter.mp hp₁).2.2
      have h2 := (Finset.mem_filter.mp hp₂).2.2
      omega
    have hunion : shortPairs n (ℓ + 1) = shortPairs n ℓ ∪ exactLenPairs n (ℓ + 1) := by
      ext p
      simp only [shortPairs, exactLenPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      omega
    have hsum_exact : ∑ p ∈ exactLenPairs n (ℓ + 1), (p.2.val - p.1.val) =
        (n - (ℓ + 1)) * (ℓ + 1) := by
      calc ∑ p ∈ exactLenPairs n (ℓ + 1), (p.2.val - p.1.val)
          = ∑ _p ∈ exactLenPairs n (ℓ + 1), (ℓ + 1) :=
            Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2.2
        _ = (exactLenPairs n (ℓ + 1)).card * (ℓ + 1) := by simp
        _ = (n - (ℓ + 1)) * (ℓ + 1) := by
            rw [card_exactLenPairs n (ℓ + 1) (by omega) hℓ]
    rw [hunion, Finset.sum_union hdisj, mul_add, ih (by omega), hsum_exact]
    zify [show ℓ + 1 ≤ n by omega, show 2 * ℓ ≤ 3 * n by omega,
      show 1 ≤ 3 * n - 2 * ℓ by omega, show 2 * (ℓ + 1) ≤ 3 * n by omega,
      show 1 ≤ 3 * n - 2 * (ℓ + 1) by omega]
    ring

/-- Core extremal inequality (`main.tex:384-424`): for any set `A` of forward pairs `(a, b)`
($a < b$) on `Fin n`, $|A|^2 \le 2 n \sum_{(a, b) \in A} (b - a)$. -/
private theorem sq_card_le_two_mul_n_mul_sumLen {n : ℕ} (A : Finset (Fin n × Fin n))
    (hA : ∀ p ∈ A, p.1.val < p.2.val) :
    (A.card : ℝ) ^ 2 ≤ 2 * (n : ℝ) * ((∑ p ∈ A, (p.2.val - p.1.val) : ℕ) : ℝ) := by
  by_cases hn : n = 0
  · subst hn
    have hA0 : A = ∅ := Finset.eq_empty_of_isEmpty A
    simp [hA0]
  have hA_sub_all : A ⊆ shortPairs n (n - 1) := by
    intro p hp
    have hlt := hA p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlt, by omega⟩
  let Lset : Finset ℕ := (Finset.range n).filter fun ℓ ↦ (shortPairs n ℓ).card ≤ A.card
  have h0_mem : 0 ∈ Lset := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have h0 : shortPairs n 0 = ∅ := by
      ext p
      simp only [shortPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      omega
    simp [h0]
  let ℓ : ℕ := Lset.max' ⟨0, h0_mem⟩
  have hℓ_mem : ℓ ∈ Lset := Finset.max'_mem Lset ⟨0, h0_mem⟩
  have hℓ_lt_n : ℓ < n := Finset.mem_range.mp (Finset.mem_filter.mp hℓ_mem).1
  have hℓ_card_le : (shortPairs n ℓ).card ≤ A.card := (Finset.mem_filter.mp hℓ_mem).2
  let r : ℕ := A.card - (shortPairs n ℓ).card
  have hcard_eq : A.card = (shortPairs n ℓ).card + r := by omega
  have hr_lt_n : r < n := by
    by_cases htop : ℓ = n - 1
    · have hle_top : A.card ≤ (shortPairs n ℓ).card := by
        rw [htop]
        exact Finset.card_le_card hA_sub_all
      omega
    · have hsucc_lt : ℓ + 1 < n := by omega
      have hsucc_not : ℓ + 1 ∉ Lset := fun hmem ↦ by
        have hle := Finset.le_max' Lset (ℓ + 1) hmem
        omega
      have hgt : A.card < (shortPairs n (ℓ + 1)).card := by
        by_contra hle
        push Not at hle
        exact hsucc_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsucc_lt, hle⟩)
      have hunion : shortPairs n (ℓ + 1) = shortPairs n ℓ ∪ exactLenPairs n (ℓ + 1) := by
        ext p
        simp only [shortPairs, exactLenPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        omega
      have hdisj : Disjoint (shortPairs n ℓ) (exactLenPairs n (ℓ + 1)) := by
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
        have h1 := (Finset.mem_filter.mp hp₁).2.2
        have h2 := (Finset.mem_filter.mp hp₂).2.2
        omega
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        card_exactLenPairs n (ℓ + 1) (by omega) (by omega)] at hgt
      omega
  have hlen_ge : (∑ p ∈ shortPairs n ℓ, (p.2.val - p.1.val)) + r * (ℓ + 1) ≤
      ∑ p ∈ A, (p.2.val - p.1.val) := by
    let B := A \ shortPairs n ℓ
    let C := shortPairs n ℓ \ A
    have hdisj_AB : Disjoint (A ∩ shortPairs n ℓ) B :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hunion_AB : (A ∩ shortPairs n ℓ) ∪ B = A := by
      ext x
      simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hA_part : ∑ p ∈ A, (p.2.val - p.1.val) =
        (∑ p ∈ A ∩ shortPairs n ℓ, (p.2.val - p.1.val)) +
        ∑ p ∈ B, (p.2.val - p.1.val) := by
      rw [← Finset.sum_union hdisj_AB, hunion_AB]
    have hE_part : ∑ p ∈ shortPairs n ℓ, (p.2.val - p.1.val) =
        (∑ p ∈ A ∩ shortPairs n ℓ, (p.2.val - p.1.val)) +
        ∑ p ∈ C, (p.2.val - p.1.val) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        (Finset.mem_sdiff.mp hx₂).2 (Finset.mem_inter.mp hx₁).1)]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hcard_rel : B.card = C.card + r := by
      have h1 : A.card = (A ∩ shortPairs n ℓ).card + B.card := by
        rw [← Finset.card_union_of_disjoint hdisj_AB, hunion_AB]
      have h2 : (shortPairs n ℓ).card = (A ∩ shortPairs n ℓ).card + C.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          (Finset.mem_sdiff.mp hx₂).2 (Finset.mem_inter.mp hx₁).1)]
        congr 1
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      omega
    have hB_ge : B.card * (ℓ + 1) ≤ ∑ p ∈ B, (p.2.val - p.1.val) := by
      calc B.card * (ℓ + 1) = ∑ _p ∈ B, (ℓ + 1) := by simp
        _ ≤ ∑ p ∈ B, (p.2.val - p.1.val) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hpA : p ∈ A := (Finset.mem_sdiff.mp hp).1
            have hpNot : p ∉ shortPairs n ℓ := (Finset.mem_sdiff.mp hp).2
            have hlt := hA p hpA
            simp only [shortPairs, Finset.mem_filter, Finset.mem_univ, true_and, hlt,
              true_and] at hpNot
            omega
    have hC_le : ∑ p ∈ C, (p.2.val - p.1.val) ≤ C.card * ℓ := by
      calc ∑ p ∈ C, (p.2.val - p.1.val)
          ≤ ∑ _p ∈ C, ℓ := Finset.sum_le_sum fun p hp ↦
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.2
        _ = C.card * ℓ := by simp
    have hdiff : C.card * ℓ + r * (ℓ + 1) ≤ B.card * (ℓ + 1) := by
      rw [hcard_rel, add_mul]
      nlinarith
    omega
  have h2card : (2 : ℝ) * ((shortPairs n ℓ).card : ℝ) =
      (ℓ : ℝ) * (2 * (n : ℝ) - (ℓ : ℝ) - 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) (two_mul_card_shortPairs n ℓ (by omega))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_mul] at h
    simpa using h
  have h6len : (6 : ℝ) * ((∑ p ∈ shortPairs n ℓ, (p.2.val - p.1.val) : ℕ) : ℝ) =
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (3 * (n : ℝ) - 2 * (ℓ : ℝ) - 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) (six_mul_sumLen_shortPairs n ℓ (by omega))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul] at h
    simpa using h
  have hlen_ge_R : ((∑ p ∈ shortPairs n ℓ, (p.2.val - p.1.val) : ℕ) : ℝ) +
      (r : ℝ) * ((ℓ : ℝ) + 1) ≤ ((∑ p ∈ A, (p.2.val - p.1.val) : ℕ) : ℝ) := by
    exact_mod_cast hlen_ge
  have hcard_R : (A.card : ℝ) = ((shortPairs n ℓ).card : ℝ) + (r : ℝ) := by
    exact_mod_cast hcard_eq
  have hℓn : (ℓ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show ℓ + 1 ≤ n by omega)
  have hrn : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show r ≤ n by omega)
  have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpoly : (3 : ℝ) * ((ℓ : ℝ) * (2 * (n : ℝ) - (ℓ : ℝ) - 1) + 2 * (r : ℝ)) ^ 2 ≤
      4 * (n : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (3 * (n : ℝ) - 2 * (ℓ : ℝ) - 1)) +
        24 * (n : ℝ) * (r : ℝ) * ((ℓ : ℝ) + 1) := by
    have hterm1 : (0 : ℝ) ≤ (ℓ : ℝ) * (4 * (n : ℝ) * (3 * (n : ℝ) - ((ℓ : ℝ) + 1))) :=
      mul_nonneg hℓ0 (mul_nonneg (by linarith) (by linarith))
    have hterm2 : (0 : ℝ) ≤
        (ℓ : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (4 * (n : ℝ) - 3 * ((ℓ : ℝ) + 1))) :=
      mul_nonneg hℓ0 (mul_nonneg (mul_nonneg hℓ0 (by linarith)) (by linarith))
    have hℓsq : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) := mul_nonneg hℓ0 (by linarith)
    have hterm3 : (0 : ℝ) ≤
        12 * (r : ℝ) * (2 * (n : ℝ) + (ℓ : ℝ) * ((ℓ : ℝ) + 1) - (r : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    have hident : 4 * (n : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (3 * (n : ℝ) - 2 * (ℓ : ℝ) - 1)) +
        24 * (n : ℝ) * (r : ℝ) * ((ℓ : ℝ) + 1) -
        3 * ((ℓ : ℝ) * (2 * (n : ℝ) - (ℓ : ℝ) - 1) + 2 * (r : ℝ)) ^ 2 =
        (ℓ : ℝ) * (4 * (n : ℝ) * (3 * (n : ℝ) - ((ℓ : ℝ) + 1))) +
        (ℓ : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (4 * (n : ℝ) - 3 * ((ℓ : ℝ) + 1))) +
        12 * (r : ℝ) * (2 * (n : ℝ) + (ℓ : ℝ) * ((ℓ : ℝ) + 1) - (r : ℝ)) := by ring
    linarith
  nlinarith

/-- **Lemma `l:bound`** (`main.tex:373-377`):
if a loopless directed simple graph `D` on `V` admits an ordering `e : Fin (Fintype.card V) ≃ V`
such that every proper prefix `C_i` satisfies $d_D^{\sf out}(C_i) \le k$ and
$d_D^{\sf in}(C_i) = 0$, then $|E(D)| \le \sqrt{2k}\, |V|$. -/
theorem card_arcs_le_sqrt_two_mul_of_ordering {V : Type*} [Fintype V] (D : Digraph V)
    (hloop : ∀ v : V, ¬ D.Adj v v) (e : Fin (Fintype.card V) ≃ V) {k : ℕ}
    (hout : ∀ i : Fin (Fintype.card V), i.val + 1 < Fintype.card V →
      digraphOutDeg D (prefixSet e i) ≤ k)
    (hin : ∀ i : Fin (Fintype.card V), i.val + 1 < Fintype.card V →
      digraphInDeg D (prefixSet e i) = 0) :
    ((digraphArcFinset D).card : ℝ) ≤ Real.sqrt (2 * (k : ℝ)) * (Fintype.card V : ℝ) := by
  classical
  let A : Finset (Fin (Fintype.card V) × Fin (Fintype.card V)) :=
    (digraphArcFinset D).image fun p ↦ (e.symm p.1, e.symm p.2)
  have hA_card : A.card = (digraphArcFinset D).card := by
    refine Finset.card_image_of_injective _ fun p₁ p₂ h ↦ ?_
    exact Prod.ext (e.symm.injective (Prod.mk.inj h).1) (e.symm.injective (Prod.mk.inj h).2)
  have hA_fwd : ∀ p ∈ A, p.1.val < p.2.val := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hqAdj : D.Adj q.1 q.2 := mem_digraphArcFinset.mp hq
    have hne : e.symm q.1 ≠ e.symm q.2 := fun h ↦
      hloop q.1 ((e.symm.injective h) ▸ hqAdj)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt
    · exfalso
      have hjlt : (e.symm q.2).val + 1 < Fintype.card V := by omega
      have h0 := hin (e.symm q.2) hjlt
      rw [digraphInDeg_eq_card_filter] at h0
      have hmem : q ∈ (digraphArcFinset D).filter fun r : V × V ↦
          r.1 ∉ prefixSet e (e.symm q.2) ∧ r.2 ∈ prefixSet e (e.symm q.2) := by
        refine Finset.mem_filter.mpr ⟨hq, ?_, ?_⟩
        · rw [mem_prefixSet]; omega
        · rw [mem_prefixSet]
      have hpos : 0 < ((digraphArcFinset D).filter fun r : V × V ↦
          r.1 ∉ prefixSet e (e.symm q.2) ∧ r.2 ∈ prefixSet e (e.symm q.2)).card :=
        Finset.card_pos.mpr ⟨q, hmem⟩
      omega
  have hsum_eq : ∑ p ∈ A, (p.2.val - p.1.val) =
      ∑ i ∈ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.val + 1 < Fintype.card V),
        digraphOutDeg D (prefixSet e i) := by
    have hinner : ∀ p ∈ A, p.2.val - p.1.val =
        ((Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.val + 1 < Fintype.card V).filter
          fun i ↦ p.1.val ≤ i.val ∧ i.val < p.2.val).card := by
      intro p hp
      have hlt := hA_fwd p hp
      have hbij : ((Finset.univ.filter fun i : Fin (Fintype.card V) ↦
            i.val + 1 < Fintype.card V).filter
          fun i ↦ p.1.val ≤ i.val ∧ i.val < p.2.val).card =
          (Finset.Ico p.1.val p.2.val).card := by
        refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
        · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_Ico.mpr ⟨h1, h2⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
          refine ⟨⟨m, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [hbij, Nat.card_Ico]
    calc ∑ p ∈ A, (p.2.val - p.1.val)
        = ∑ p ∈ A, ∑ i ∈ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
            i.val + 1 < Fintype.card V),
            if p.1.val ≤ i.val ∧ i.val < p.2.val then 1 else 0 := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [hinner p hp, Finset.card_filter]
      _ = ∑ i ∈ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.val + 1 < Fintype.card V),
            ∑ p ∈ A, if p.1.val ≤ i.val ∧ i.val < p.2.val then 1 else 0 := Finset.sum_comm
      _ = ∑ i ∈ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.val + 1 < Fintype.card V),
            digraphOutDeg D (prefixSet e i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.card_filter, digraphOutDeg_eq_card_filter]
          refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) (fun p hp ↦ ?_)
            (fun p₁ _ p₂ _ h ↦ Prod.ext (e.injective (Prod.mk.inj h).1)
              (e.injective (Prod.mk.inj h).2))
            (fun q hq ↦ ?_)
          · obtain ⟨hpA, h1, h2⟩ := Finset.mem_filter.mp hp
            obtain ⟨q, hqD, rfl⟩ := Finset.mem_image.mp hpA
            dsimp at h1 h2
            simp only [Equiv.apply_symm_apply]
            refine Finset.mem_filter.mpr ⟨hqD, ?_, ?_⟩
            · rw [mem_prefixSet]; exact h1
            · rw [mem_prefixSet]; dsimp; omega
          · obtain ⟨hqD, hq1, hq2⟩ := Finset.mem_filter.mp hq
            rw [mem_prefixSet] at hq1 hq2
            refine ⟨(e.symm q.1, e.symm q.2), Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨q, hqD, rfl⟩, hq1, by dsimp; omega⟩, ?_⟩
            simp
  have hsum_le : ∑ p ∈ A, (p.2.val - p.1.val) ≤ k * Fintype.card V := by
    rw [hsum_eq]
    calc ∑ i ∈ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.val + 1 < Fintype.card V),
          digraphOutDeg D (prefixSet e i)
        ≤ ∑ _i ∈ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.val + 1 < Fintype.card V),
            k :=
          Finset.sum_le_sum fun i hi ↦ hout i (Finset.mem_filter.mp hi).2
      _ = (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.val + 1 < Fintype.card V).card *
            k := by simp
      _ ≤ Fintype.card V * k := Nat.mul_le_mul_right k
          ((Finset.card_filter_le _ _).trans (by simp))
      _ = k * Fintype.card V := mul_comm _ _
  have hsq := sq_card_le_two_mul_n_mul_sumLen A hA_fwd
  have hsum_le_R :
      ((∑ p ∈ A, (p.2.val - p.1.val) : ℕ) : ℝ) ≤ (k : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast hsum_le
  have hsq2 : ((digraphArcFinset D).card : ℝ) ^ 2 ≤
      (Real.sqrt (2 * (k : ℝ)) * (Fintype.card V : ℝ)) ^ 2 := by
    rw [← hA_card, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hrhs0 : 0 ≤ Real.sqrt (2 * (k : ℝ)) * (Fintype.card V : ℝ) := by positivity
  nlinarith [sq_nonneg (((digraphArcFinset D).card : ℝ) -
    Real.sqrt (2 * (k : ℝ)) * (Fintype.card V : ℝ))]

end LemmaBound

/-! ### Part 2: Proof of Lemma `l:edp` and Corollary `c:edp` (`main.tex:189-192, 230-234`) -/

section LemmaEdpAndCorollary

variable {V : Type*}

private theorem pathArcs_eq_zip_tail_ed : ∀ p : List V, pathArcs p = p.zip p.tail
  | [] => rfl
  | [_] => rfl
  | _ :: v :: rest => by simp [pathArcs_cons_cons, pathArcs_eq_zip_tail_ed (v :: rest)]

/-- **Lemma `l:edp` (directed form)** (`main.tex:230-234, 427-432`):
for any subset `U ⊆ V` of a loopless minimally $k$-$st$-arc-connected directed simple graph `D`,
the induced subgraph on `U` has at most $\sqrt{2k}\, |U|$ arcs. -/
theorem card_induced_arcs_le_sqrt_two_mul [Finite V] (D : Digraph V)
    (hloop : ∀ v : V, ¬ D.Adj v v) {s t : V} {k : ℕ}
    (hmin : DigraphIsMinimallyArcConnected D s t k) (U : Finset V) :
    ((digraphInducedArcs D U).card : ℝ) ≤ Real.sqrt (2 * (k : ℝ)) * (U.card : ℝ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hst : s = t
  · subst hst
    have hD_empty : ∀ u v, ¬ D.Adj u v := by
      intro u v huv
      have hbot : DigraphHasArcDisjointPaths (⟨fun _ _ ↦ False⟩ : Digraph V) s s k := by
        rw [digraphHasArcDisjointPaths_iff]
        exact ⟨fun _ ↦ [s], fun _ ↦ ⟨List.nodup_singleton _, rfl, rfl, List.isChain_singleton _⟩,
          fun _ _ _ _ h ↦ by simp at h⟩
      exact (digraphIsMinimallyArcConnected_iff.mp hmin).2
        ⟨fun _ _ ↦ False⟩ (fun _ _ h ↦ h.elim) ⟨u, v, huv, id⟩ hbot
    have h0 : digraphInducedArcs D U = ∅ := by
      ext p
      simp [hD_empty p.1 p.2]
    rw [h0]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨e, -, -, -, hord⟩ := exists_minCut_ordering_digraph D hst hmin
  let DU : Digraph {u : V // u ∈ U} := ⟨fun x y ↦ D.Adj x.1 y.1⟩
  have hloopU : ∀ x : {u : V // u ∈ U}, ¬ DU.Adj x x := fun x ↦ hloop x.1
  let idxSet : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun j ↦ e j ∈ U
  have hcard_idx : idxSet.card = Fintype.card {u : V // u ∈ U} := by
    rw [Fintype.card_coe]
    refine Finset.card_bij (fun j _ ↦ e j) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ e.injective h) (fun u hu ↦ ⟨e.symm u,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hu]⟩, e.apply_symm_apply u⟩)
  let ordIdx : Fin (Fintype.card {u : V // u ∈ U}) ≃o idxSet :=
    Finset.orderIsoOfFin idxSet hcard_idx
  let eU : Fin (Fintype.card {u : V // u ∈ U}) ≃ {u : V // u ∈ U} :=
    { toFun := fun r ↦ ⟨e (ordIdx r).1, (Finset.mem_filter.mp (ordIdx r).2).2⟩
      invFun := fun x ↦ ordIdx.symm ⟨e.symm x.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [x.2]⟩⟩
      left_inv := fun r ↦ by
        simp only [Equiv.symm_apply_apply, Subtype.coe_eta, OrderIso.symm_apply_apply]
      right_inv := fun x ↦ by
        ext
        simp only [OrderIso.apply_symm_apply, Equiv.apply_symm_apply] }
  have hpref_sub : ∀ r : Fin (Fintype.card {u : V // u ∈ U}),
      ∀ x : {u : V // u ∈ U},
        x ∈ prefixSet eU r ↔ x.1 ∈ prefixSet e (ordIdx r).1 := by
    intro r x
    rw [mem_prefixSet, mem_prefixSet]
    have hsym : eU.symm x =
        ordIdx.symm ⟨e.symm x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x.2]⟩⟩ := rfl
    rw [hsym]
    have hiff : (ordIdx.symm ⟨e.symm x.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x.2]⟩⟩).val ≤ r.val ↔
        ordIdx (ordIdx.symm ⟨e.symm x.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x.2]⟩⟩) ≤ ordIdx r := by
      rw [← Fin.le_def, ordIdx.le_iff_le]
    rw [OrderIso.apply_symm_apply] at hiff
    exact hiff
  have houtU : ∀ r : Fin (Fintype.card {u : V // u ∈ U}),
      r.val + 1 < Fintype.card {u : V // u ∈ U} → digraphOutDeg DU (prefixSet eU r) ≤ k := by
    intro r hr
    have hr_lt : (ordIdx r).1.val + 1 < Fintype.card V := by
      let r' : Fin (Fintype.card {u : V // u ∈ U}) := ⟨r.val + 1, hr⟩
      have hlt : (ordIdx r).1 < (ordIdx r').1 := ordIdx.strictMono (show r < r' by
        change r.val < r.val + 1; omega)
      have hlt' : (ordIdx r).1.val < (ordIdx r').1.val := hlt
      omega
    have hle_D :
        digraphOutDeg DU (prefixSet eU r) ≤ digraphOutDeg D (prefixSet e (ordIdx r).1) := by
      rw [digraphOutDeg_eq_card_filter, digraphOutDeg_eq_card_filter]
      refine Finset.card_le_card_of_injOn (fun p ↦ (p.1.1, p.2.1)) (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1)
          (Subtype.ext (Prod.mk.inj h).2))
      obtain ⟨hpD, hp1, hp2⟩ := Finset.mem_filter.mp hp
      have hpAdj : D.Adj p.1.1 p.2.1 := mem_digraphArcFinset.mp hpD
      refine Finset.mem_filter.mpr ⟨mem_digraphArcFinset.mpr hpAdj,
        (hpref_sub r p.1).mp hp1, fun h ↦ hp2 ((hpref_sub r p.2).mpr h)⟩
    exact hle_D.trans (hord (ordIdx r).1 hr_lt).1.le
  have hinU : ∀ r : Fin (Fintype.card {u : V // u ∈ U}),
      r.val + 1 < Fintype.card {u : V // u ∈ U} → digraphInDeg DU (prefixSet eU r) = 0 := by
    intro r hr
    have hr_lt : (ordIdx r).1.val + 1 < Fintype.card V := by
      let r' : Fin (Fintype.card {u : V // u ∈ U}) := ⟨r.val + 1, hr⟩
      have hlt : (ordIdx r).1 < (ordIdx r').1 := ordIdx.strictMono (show r < r' by
        change r.val < r.val + 1; omega)
      have hlt' : (ordIdx r).1.val < (ordIdx r').1.val := hlt
      omega
    have hle_D : digraphInDeg DU (prefixSet eU r) ≤ digraphInDeg D (prefixSet e (ordIdx r).1) := by
      rw [digraphInDeg_eq_card_filter, digraphInDeg_eq_card_filter]
      refine Finset.card_le_card_of_injOn (fun p ↦ (p.1.1, p.2.1)) (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1)
          (Subtype.ext (Prod.mk.inj h).2))
      obtain ⟨hpD, hp1, hp2⟩ := Finset.mem_filter.mp hp
      have hpAdj : D.Adj p.1.1 p.2.1 := mem_digraphArcFinset.mp hpD
      refine Finset.mem_filter.mpr ⟨mem_digraphArcFinset.mpr hpAdj,
        fun h ↦ hp1 ((hpref_sub r p.1).mpr h), (hpref_sub r p.2).mp hp2⟩
    have h0 := (hord (ordIdx r).1 hr_lt).2.1
    omega
  have hbound := card_arcs_le_sqrt_two_mul_of_ordering DU hloopU eU houtU hinU
  have hcard_eq : (digraphInducedArcs D U).card = (digraphArcFinset DU).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1)) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2))
      (fun q hq ↦ ?_)
    · have hpAdj : D.Adj p.1.1 p.2.1 := mem_digraphArcFinset.mp hp
      exact mem_digraphInducedArcs.mpr ⟨hpAdj, p.1.2, p.2.2⟩
    · obtain ⟨hqD, hq1, hq2⟩ := mem_digraphInducedArcs.mp hq
      exact ⟨(⟨q.1, hq1⟩, ⟨q.2, hq2⟩), mem_digraphArcFinset.mpr hqD, rfl⟩
  rw [hcard_eq, ← Fintype.card_coe U]
  exact hbound

private theorem walk_edges_eq_map_zip {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.edges = (w.support.zip w.support.tail).map fun e ↦ s(e.1, e.2) := by
  induction w with
  | nil => simp
  | cons _ p ih => cases p <;> simp [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons, *]

/-- Orienting `k` edge-disjoint `s`-`t` paths in a minimally $k$-$st$-edge-connected simple
undirected graph `G` yields a loopless minimally $k$-$st$-arc-connected orientation `D` with
the exact same edge count on every vertex subset `U` (`main.tex:315-317`). -/
theorem exists_minimal_orientation [Finite V] {G : SimpleGraph V} {s t : V} {k : ℕ}
    (hmin : IsMinimallyEdgeConnected G s t k) :
    ∃ D : Digraph V,
      (∀ v, ¬ D.Adj v v) ∧
      (∀ u v, D.Adj u v → G.Adj u v) ∧
      (∀ u v, D.Adj u v → ¬ D.Adj v u) ∧
      (∀ u v, G.Adj u v → D.Adj u v ∨ D.Adj v u) ∧
      DigraphIsMinimallyArcConnected D s t k ∧
      ∀ U : Finset V, (inducedEdges G U).card = (digraphInducedArcs D U).card := by
  classical
  obtain ⟨W, hW, hdisj⟩ := hasEdgeDisjointPaths_iff.mp hmin.hasPaths
  let D : Digraph V :=
    ⟨fun u v ↦ ∃ i : Fin k, (u, v) ∈ (W i).support.zip (W i).support.tail⟩
  have hD_adj_G : ∀ u v, D.Adj u v → G.Adj u v := by
    rintro u v ⟨i, hi⟩
    have hmem : s(u, v) ∈ (W i).edges := by
      rw [walk_edges_eq_map_zip]
      exact List.mem_map.mpr ⟨(u, v), hi, rfl⟩
    exact (W i).edges_subset_edgeSet hmem
  have hD_loop : ∀ v, ¬ D.Adj v v := fun v h ↦ G.loopless.irrefl v (hD_adj_G v v h)
  have hD_asym : ∀ u v, D.Adj u v → ¬ D.Adj v u := by
    rintro u v ⟨i, hi⟩ ⟨j, hj⟩
    by_cases hij : i = j
    · subst hij
      have hnd := (hW i).support_nodup
      rw [← pathArcs_eq_zip_tail_ed] at hi hj
      exact not_swap_mem_pathArcs hnd hi hj
    · have h1 : s(u, v) ∈ (W i).edges := by
        rw [walk_edges_eq_map_zip]
        exact List.mem_map.mpr ⟨(u, v), hi, rfl⟩
      have h2 : s(u, v) ∈ (W j).edges := by
        rw [walk_edges_eq_map_zip]
        exact List.mem_map.mpr ⟨(v, u), hj, Sym2.eq_swap⟩
      exact hdisj hij s(u, v) h1 h2
  have hD_cover : ∀ u v, G.Adj u v → D.Adj u v ∨ D.Adj v u := by
    intro u v huv
    obtain ⟨i, hi⟩ := hmin.mem_exists_walk_edges hW hdisj (show s(u, v) ∈ G.edgeSet from huv)
    rw [walk_edges_eq_map_zip] at hi
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hi
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨i, by rwa [← h1, ← h2]⟩
    · exact Or.inr ⟨i, by rwa [← h1, ← h2]⟩
  have hD_paths : DigraphHasArcDisjointPaths D s t k := by
    rw [digraphHasArcDisjointPaths_iff]
    refine ⟨fun i ↦ (W i).support, fun i ↦ ?_, fun i j hij e hi hj ↦ ?_⟩
    · refine ⟨(hW i).support_nodup, ?_, ?_,
        Digraph.isChain_iff_forall_mem_zip_tail.mpr fun e he ↦ ⟨i, he⟩⟩
      · rw [List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil (W i)),
          SimpleGraph.Walk.head_support]
      · rw [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil (W i)),
          SimpleGraph.Walk.getLast_support]
    · have h1 : s(e.1, e.2) ∈ (W i).edges := by
        rw [walk_edges_eq_map_zip]
        exact List.mem_map.mpr ⟨e, hi, rfl⟩
      have h2 : s(e.1, e.2) ∈ (W j).edges := by
        rw [walk_edges_eq_map_zip]
        exact List.mem_map.mpr ⟨e, hj, rfl⟩
      exact hdisj hij s(e.1, e.2) h1 h2
  have hD_min : DigraphIsMinimallyArcConnected D s t k := by
    rw [digraphIsMinimallyArcConnected_iff]
    refine ⟨hD_paths, fun D' hsub ⟨a, b, habD, habD'⟩ hQpaths ↦ ?_⟩
    obtain ⟨Q, hQ, hQdisj⟩ := digraphHasArcDisjointPaths_iff.mp hQpaths
    let H := G.deleteEdges {s(a, b)}
    have hD'_H : ∀ u v, D'.Adj u v → H.Adj u v := by
      intro u v huv
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hD_adj_G u v (hsub u v huv), fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact habD' huv
      · exact hD_asym _ _ habD (hsub _ _ huv)
    have hwalk : ∀ i : Fin k, ∃ w : H.Walk s t, w.IsPath ∧ w.support = Q i := by
      intro i
      obtain ⟨hnd, hs, ht, hch⟩ := hQ i
      have hchH : (Q i).IsChain H.Adj := hch.imp fun u v h ↦ hD'_H u v h
      have hne : Q i ≠ [] := fun h ↦ by simp [h] at hs
      refine ⟨(SimpleGraph.Walk.ofSupport (Q i) hne hchH).copy
        (Option.some.inj (by rwa [← List.head?_eq_some_head hne]))
        (Option.some.inj (by rwa [← List.getLast?_eq_some_getLast hne])),
        by rw [SimpleGraph.Walk.isPath_copy]
           exact SimpleGraph.Walk.IsPath.mk'
             (by rw [SimpleGraph.Walk.support_ofSupport]; exact hnd),
        by rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]⟩
    choose WH hWH hWHs using hwalk
    have hH_paths : HasEdgeDisjointPaths H s t k := by
      rw [hasEdgeDisjointPaths_iff]
      refine ⟨WH, hWH, fun i j hij e hei hej ↦ ?_⟩
      rw [walk_edges_eq_map_zip, hWHs i] at hei
      rw [walk_edges_eq_map_zip, hWHs j] at hej
      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hei
      obtain ⟨e₂, he₂, heq⟩ := List.mem_map.mp hej
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hQdisj hij e₁ he₁ (Prod.ext h1 h2 ▸ he₂)
      · have hd1 : D.Adj e₁.1 e₁.2 :=
          hsub _ _ (Digraph.isChain_iff_forall_mem_zip_tail.mp (hQ i).2.2.2 e₁ he₁)
        have hd2 : D.Adj e₁.2 e₁.1 :=
          hsub _ _ (Digraph.isChain_iff_forall_mem_zip_tail.mp (hQ j).2.2.2 e₂ he₂
            |> fun h ↦ by rwa [h1, h2] at h)
        exact hD_asym e₁.1 e₁.2 hd1 hd2
    exact (isMinimallyEdgeConnected_iff_deleteEdge G s t k).mp hmin |>.2 s(a, b)
      (hD_adj_G a b habD) hH_paths
  refine ⟨D, hD_loop, hD_adj_G, hD_asym, hD_cover, hD_min, fun U ↦ ?_⟩
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun e he ↦ ?_)
  · obtain ⟨hpD, hp1, hp2⟩ := mem_digraphInducedArcs.mp hp
    refine mem_inducedEdges.mpr ⟨hD_adj_G p.1 p.2 hpD, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  · obtain ⟨h1D, -, -⟩ := mem_digraphInducedArcs.mp hp₁
    obtain ⟨h2D, -, -⟩ := mem_digraphInducedArcs.mp hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ h2 ▸ h1D) (hD_asym p₂.1 p₂.2 h2D)
  · obtain ⟨heG, heU⟩ := mem_inducedEdges.mp he
    induction e using Sym2.ind with
    | _ x y =>
      have hxU : x ∈ U := heU x (Sym2.mem_mk_left x y)
      have hyU : y ∈ U := heU y (Sym2.mem_mk_right x y)
      rcases hD_cover x y heG with hxy | hyx
      · exact ⟨(x, y), mem_digraphInducedArcs.mpr ⟨hxy, hxU, hyU⟩, rfl⟩
      · exact ⟨(y, x), mem_digraphInducedArcs.mpr ⟨hyx, hyU, hxU⟩, Sym2.eq_swap⟩

/-- **Lemma `l:edp`** (`main.tex:230-234`):
let `G = (V, E)` be a simple minimally $k$-$st$-edge-connected graph. Then for any $U \subseteq V$,
$|E_U| \le \sqrt{2k}\, |U|$, where $E_U$ is the set of edges in `E` with both ends in `U`. -/
theorem card_induced_edges_le_sqrt_two_mul [Finite V] (G : SimpleGraph V) {s t : V} {k : ℕ}
    (hmin : IsMinimallyEdgeConnected G s t k) (U : Finset V) :
    ((inducedEdges G U).card : ℝ) ≤ Real.sqrt (2 * (k : ℝ)) * (U.card : ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨D, hloop, -, -, -, hDmin, hcard⟩ := exists_minimal_orientation hmin
  rw [hcard U]
  exact card_induced_arcs_le_sqrt_two_mul D hloop hDmin U

/-- **Corollary `c:edp` (undirected form)** (`main.tex:189-192`):
let `G = (V, E)` be a minimally $k$-$st$-edge-connected undirected simple graph. Then
$|E| \le \sqrt{2k}\, |V|$. -/
theorem card_edges_le_sqrt_two_mul_card_verts [Fintype V] (G : SimpleGraph V) {s t : V} {k : ℕ}
    (hmin : IsMinimallyEdgeConnected G s t k) :
    ((edgeFinsetOf G).card : ℝ) ≤ Real.sqrt (2 * (k : ℝ)) * (Fintype.card V : ℝ) := by
  simpa [inducedEdges_univ] using card_induced_edges_le_sqrt_two_mul G hmin Finset.univ

/-- **Corollary `c:edp` (directed form)** (`main.tex:189-192`):
let `D = (V, E)` be a minimally $k$-$st$-arc-connected directed simple graph. Then
$|E| \le \sqrt{2k}\, |V|$. -/
theorem card_arcs_le_sqrt_two_mul_card_verts [Fintype V] (D : Digraph V)
    (hloop : ∀ v : V, ¬ D.Adj v v) {s t : V} {k : ℕ}
    (hmin : DigraphIsMinimallyArcConnected D s t k) :
    ((digraphArcFinset D).card : ℝ) ≤ Real.sqrt (2 * (k : ℝ)) * (Fintype.card V : ℝ) := by
  have huniv : digraphInducedArcs D Finset.univ = digraphArcFinset D := by
    ext p
    simp
  simpa [huniv] using card_induced_arcs_le_sqrt_two_mul D hloop hmin Finset.univ

end LemmaEdpAndCorollary

end Papers.arxiv_2208_09373
