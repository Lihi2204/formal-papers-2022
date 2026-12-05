module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Additive.ProgressionFree
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Behrend-Type Sum-Free $t$-Tuples in $\mathbb{Z}/P\mathbb{Z}$

Lean 4 formalization (under standard Lean axioms) of the Behrend-type construction of dense
sum-free collections of $t$-tuples modulo a prime $P$ from Cosmin Pohoata, Lisa Sauermann, and
Dmitrii Zakharov, *Sharp bounds for rainbow matchings in hypergraphs*
(`main.tex`, Lemma 4.4 and its immediate injectivity
remark, following Lovász–Sauermann and Alon).

## Main declarations

* `Papers.arxiv_2212_07580.exists_behrend_sumFree_tuples`: for every `t ≥ 3` and prime `P ≥ t`,
  constructs `R : ℕ` and `y : Fin t → Fin R → ZMod P` with
  `R ≥ P * exp (-12 * √(log P * log t))` such that `∑ i, y i (h i) = 0` holds if and only if
  `h` is constant.
* `Papers.arxiv_2212_07580.injective_of_behrend_sumFree_tuples`: the sum-free tuple condition
  for `t ≥ 2` implies injectivity of `y i : Fin R → ZMod P` for each coordinate `i : Fin t`.
* `Papers.arxiv_2212_07580.exists_behrend_sumFree_tuples_injective`: combined corollary packaging
  `1 ≤ R`, the exponential lower bound, the sum-free equivalence, and coordinatewise injectivity.

## Source correspondence

* Lemma 4.4 (`lines 348–352`): `Papers.arxiv_2212_07580.exists_behrend_sumFree_tuples`
* Injectivity follow-up (`lines 354–355`):
  `Papers.arxiv_2212_07580.injective_of_behrend_sumFree_tuples`,
  `Papers.arxiv_2212_07580.exists_behrend_sumFree_tuples_injective`
-/

public section

namespace Papers.arxiv_2212_07580

open Finset
open scoped BigOperators

section BehrendLemma

/-- Geometric-sum identity in `ℕ`: for `1 ≤ B`, `1 + ∑ j ∈ range n, (B - 1) * B ^ j = B ^ n`. -/
private theorem one_add_sum_sub_one_mul_pow {B : ℕ} (hB : 1 ≤ B) :
    ∀ n : ℕ, 1 + ∑ j ∈ Finset.range n, (B - 1) * B ^ j = B ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, one_add_sum_sub_one_mul_pow hB n]
    have hB_eq : B = (B - 1) + 1 := (Nat.sub_add_cancel hB).symm
    calc
      B ^ n + (B - 1) * B ^ n = ((B - 1) + 1) * B ^ n := by ring
      _ = B * B ^ n := by rw [← hB_eq]
      _ = B ^ (n + 1) := (pow_succ' B n).symm

/-- Pigeonhole selection of a dense Euclidean sphere inside `[0, d)^n`: for `n ≥ 1` and `d ≥ 1`,
there exists a squared radius `R₀` whose lattice sphere `S ⊆ [0, d)^n` satisfies
`d ^ n ≤ (n * d ^ 2) * #S`. -/
private theorem exists_behrend_sphere_pigeonhole {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∃ (R₀ : ℕ) (S : Finset (Fin n → ℕ)),
      (∀ v ∈ S, (∀ j, v j < d) ∧ ∑ j : Fin n, v j ^ 2 = R₀) ∧
      d ^ n ≤ (n * d ^ 2) * #S := by
  let Q : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n ↦ Finset.range d
  have hQ_card : #Q = d ^ n := by simp [Q]
  have hmaps : ∀ v ∈ Q, (∑ j : Fin n, v j ^ 2) ∈ Finset.range (n * d ^ 2) := by
    intro v hv
    rw [mem_range]
    have hlt_each : ∀ j : Fin n, v j ^ 2 < d ^ 2 := fun j ↦ by
      have hvj : v j < d := mem_range.mp (Fintype.mem_piFinset.mp hv j)
      exact Nat.pow_lt_pow_left hvj (by decide)
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    calc
      ∑ j : Fin n, v j ^ 2 < ∑ _j : Fin n, d ^ 2 :=
        Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hlt_each j
      _ = n * d ^ 2 := by simp
  have hpigeon :
      ∃ R₀ ∈ Finset.range (n * d ^ 2),
        d ^ n ≤ (n * d ^ 2) * #(Q.filter fun v ↦ ∑ j : Fin n, v j ^ 2 = R₀) := by
    by_contra hno
    push Not at hno
    have hne : (Finset.range (n * d ^ 2)).Nonempty :=
      ⟨0, mem_range.mpr (Nat.mul_pos (by omega) (by positivity))⟩
    have hsum_eq :
        #Q = ∑ R₀ ∈ Finset.range (n * d ^ 2),
          #(Q.filter fun v ↦ ∑ j : Fin n, v j ^ 2 = R₀) :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hmul_lt : (n * d ^ 2) * #Q < (n * d ^ 2) * d ^ n := by
      calc
        (n * d ^ 2) * #Q
          = ∑ R₀ ∈ Finset.range (n * d ^ 2),
              (n * d ^ 2) * #(Q.filter fun v ↦ ∑ j : Fin n, v j ^ 2 = R₀) := by
            rw [hsum_eq, Finset.mul_sum]
        _ < ∑ _R₀ ∈ Finset.range (n * d ^ 2), d ^ n :=
            Finset.sum_lt_sum_of_nonempty hne hno
        _ = (n * d ^ 2) * d ^ n := by simp
    rw [hQ_card] at hmul_lt
    exact lt_irrefl _ hmul_lt
  obtain ⟨R₀, _, hR_card⟩ := hpigeon
  refine ⟨R₀, Q.filter fun v ↦ ∑ j : Fin n, v j ^ 2 = R₀, fun v hv ↦ ?_, hR_card⟩
  have hvQ := (mem_filter.mp hv).1
  exact ⟨fun j ↦ mem_range.mp (Fintype.mem_piFinset.mp hvQ j), (mem_filter.mp hv).2⟩

/-- Base-`(t * d)` encoding of digits in `[0, d)^m` satisfies `t * Φ v < (t * d) ^ m`. -/
private theorem mul_encode_lt_pow {t d m : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d) {v : Fin m → ℕ}
    (hv : ∀ j, v j < d) :
    t * ∑ j : Fin m, v j * (t * d) ^ j.val < (t * d) ^ m := by
  have hB_ge : 1 ≤ t * d := Nat.mul_pos (by omega) (by omega)
  have hpow_pos : 1 ≤ (t * d) ^ m := Nat.one_le_pow m (t * d) hB_ge
  have hstep :
      t * ∑ j : Fin m, v j * (t * d) ^ j.val ≤
        ∑ j ∈ Finset.range m, (t * d - 1) * (t * d) ^ j := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j ↦ (t * d - 1) * (t * d) ^ j)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hvj : v j ≤ d - 1 := Nat.le_pred_of_lt (hv j)
    have hmul : t * v j ≤ t * d - 1 := by
      have h1 : t * v j ≤ t * (d - 1) := Nat.mul_le_mul_left t hvj
      have h2 : t * (d - 1) + t = t * d := by
        rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right t hd)]
      omega
    calc
      t * (v j * (t * d) ^ j.val) = (t * v j) * (t * d) ^ j.val := by ring
      _ ≤ (t * d - 1) * (t * d) ^ j.val := Nat.mul_le_mul_right _ hmul
  have hgeom := one_add_sum_sub_one_mul_pow hB_ge m
  omega

/-- If `v : Fin t → Fin m → ℕ` lies on a sphere of squared radius `R₀` inside `[0, d)^m` and
satisfies `∑_{i ∈ rest} Φ(v i) = (t - 1) * Φ(v lastIdx)` in base `t * d`, then all `v i`
equal `v lastIdx`. -/
private theorem sphere_vectors_eq_of_sum_encode_eq {t m d R₀ : ℕ} (ht : 3 ≤ t) (hd : 1 ≤ d)
    (lastIdx : Fin t) (hrest_card : #(Finset.univ.erase lastIdx) = t - 1)
    {v : Fin t → Fin m → ℕ} (hv_lt : ∀ i j, v i j < d)
    (hv_R : ∀ i, ∑ j : Fin m, (v i j : ℤ) ^ 2 = (R₀ : ℤ))
    (hAC_Z :
      (∑ i ∈ Finset.univ.erase lastIdx, (∑ j : Fin m, v i j * (t * d) ^ j.val : ℕ) : ℤ) =
        (((t - 1) * ∑ j : Fin m, v lastIdx j * (t * d) ^ j.val : ℕ) : ℤ)) :
    ∀ i : Fin t, v i = v lastIdx := by
  let rest : Finset (Fin t) := Finset.univ.erase lastIdx
  let Φ : (Fin m → ℕ) → ℕ := fun u ↦ ∑ j : Fin m, u j * (t * d) ^ j.val
  let c : Fin m → ℤ := fun j ↦ ∑ i ∈ rest, ((v i j : ℤ) - (v lastIdx j : ℤ))
  have hsumZ : ∑ j : Fin m, c j * ((t * d : ℕ) : ℤ) ^ j.val = 0 := by
    have hdiff_i : ∑ i ∈ rest, ((Φ (v i) : ℤ) - (Φ (v lastIdx) : ℤ)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hrest_card, nsmul_eq_mul]
      have hA_Z : ∑ i ∈ rest, (Φ (v i) : ℤ) =
          (∑ i ∈ rest, (∑ j : Fin m, v i j * (t * d) ^ j.val : ℕ) : ℤ) := by
        dsimp only [Φ]
      have hC_Z : ((t - 1 : ℕ) : ℤ) * (Φ (v lastIdx) : ℤ) =
          (((t - 1) * ∑ j : Fin m, v lastIdx j * (t * d) ^ j.val : ℕ) : ℤ) := by
        dsimp only [Φ]; push_cast; rfl
      rw [hA_Z, hC_Z, hAC_Z, sub_self]
    have hswap :
        ∑ i ∈ rest, ((Φ (v i) : ℤ) - (Φ (v lastIdx) : ℤ)) =
          ∑ j : Fin m, c j * ((t * d : ℕ) : ℤ) ^ j.val := by
      calc
        ∑ i ∈ rest, ((Φ (v i) : ℤ) - (Φ (v lastIdx) : ℤ))
          = ∑ i ∈ rest, ∑ j : Fin m,
              ((v i j : ℤ) - (v lastIdx j : ℤ)) * ((t * d : ℕ) : ℤ) ^ j.val := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [Φ]
              push_cast
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
        _ = ∑ j : Fin m, ∑ i ∈ rest,
              ((v i j : ℤ) - (v lastIdx j : ℤ)) * ((t * d : ℕ) : ℤ) ^ j.val :=
            Finset.sum_comm
        _ = ∑ j : Fin m, c j * ((t * d : ℕ) : ℤ) ^ j.val := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [c]
            rw [Finset.sum_mul]
    rw [← hswap, hdiff_i]
  have hc_bound : ∀ j : Fin m, |c j| < ((t * d : ℕ) : ℤ) := fun j ↦ by
    have hle : |c j| ≤ ∑ i ∈ rest, |(v i j : ℤ) - (v lastIdx j : ℤ)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ i ∈ rest, |(v i j : ℤ) - (v lastIdx j : ℤ)| ≤ (d : ℤ) - 1 := fun i _ ↦ by
      have h1 := hv_lt i j
      have h2 := hv_lt lastIdx j
      rw [abs_le]
      omega
    have hsum_le : ∑ i ∈ rest, |(v i j : ℤ) - (v lastIdx j : ℤ)| ≤
        ((t - 1 : ℕ) : ℤ) * ((d : ℤ) - 1) := by
      calc
        ∑ i ∈ rest, |(v i j : ℤ) - (v lastIdx j : ℤ)|
          ≤ ∑ _i ∈ rest, ((d : ℤ) - 1) := Finset.sum_le_sum hterm
        _ = ((t - 1 : ℕ) : ℤ) * ((d : ℤ) - 1) := by
            rw [Finset.sum_const, hrest_card, nsmul_eq_mul]
    have hlt_B : ((t - 1 : ℕ) : ℤ) * ((d : ℤ) - 1) < ((t * d : ℕ) : ℤ) := by
      have ht_ge : (3 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
      have hd_ge : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
      have htm : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      rw [htm]
      push_cast
      nlinarith
    exact lt_of_le_of_lt (le_trans hle hsum_le) hlt_B
  have hc_zero : ∀ j : Fin m, ∑ i ∈ rest, (v i j : ℤ) =
      ((t - 1 : ℕ) : ℤ) * (v lastIdx j : ℤ) := fun j ↦ by
    have hcj := Finset.eq_zero_of_sum_mul_pow_eq_zero hc_bound hsumZ j
    dsimp only [c] at hcj
    rw [Finset.sum_sub_distrib, Finset.sum_const, hrest_card, nsmul_eq_mul] at hcj
    exact sub_eq_zero.mp hcj
  have hsq_zero :
      ∑ j : Fin m, ∑ i ∈ rest, ((v i j : ℤ) - (v lastIdx j : ℤ)) ^ 2 = 0 := by
    have hinner : ∀ j : Fin m,
        ∑ i ∈ rest, ((v i j : ℤ) - (v lastIdx j : ℤ)) ^ 2 =
          ∑ i ∈ rest, (v i j : ℤ) ^ 2 - ((t - 1 : ℕ) : ℤ) * (v lastIdx j : ℤ) ^ 2 := by
      intro j
      calc
        ∑ i ∈ rest, ((v i j : ℤ) - (v lastIdx j : ℤ)) ^ 2
          = ∑ i ∈ rest, ((v i j : ℤ) ^ 2 - 2 * (v lastIdx j : ℤ) * (v i j : ℤ) +
              (v lastIdx j : ℤ) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = ∑ i ∈ rest, (v i j : ℤ) ^ 2 -
              2 * (v lastIdx j : ℤ) * ∑ i ∈ rest, (v i j : ℤ) +
              ((t - 1 : ℕ) : ℤ) * (v lastIdx j : ℤ) ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_const, nsmul_eq_mul]
              dsimp only [rest]
              rw [hrest_card]
        _ = ∑ i ∈ rest, (v i j : ℤ) ^ 2 - ((t - 1 : ℕ) : ℤ) * (v lastIdx j : ℤ) ^ 2 := by
              rw [hc_zero j]
              ring
    calc
      ∑ j : Fin m, ∑ i ∈ rest, ((v i j : ℤ) - (v lastIdx j : ℤ)) ^ 2
        = ∑ j : Fin m, (∑ i ∈ rest, (v i j : ℤ) ^ 2 -
            ((t - 1 : ℕ) : ℤ) * (v lastIdx j : ℤ) ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ hinner j
      _ = ∑ j : Fin m, ∑ i ∈ rest, (v i j : ℤ) ^ 2 -
            ((t - 1 : ℕ) : ℤ) * ∑ j : Fin m, (v lastIdx j : ℤ) ^ 2 := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = ∑ i ∈ rest, ∑ j : Fin m, (v i j : ℤ) ^ 2 -
            ((t - 1 : ℕ) : ℤ) * (R₀ : ℤ) := by
          rw [Finset.sum_comm, hv_R lastIdx]
      _ = ((t - 1 : ℕ) : ℤ) * (R₀ : ℤ) - ((t - 1 : ℕ) : ℤ) * (R₀ : ℤ) := by
          have hsum_R : ∑ i ∈ rest, ∑ j : Fin m, (v i j : ℤ) ^ 2 =
              ((t - 1 : ℕ) : ℤ) * (R₀ : ℤ) := by
            calc
              ∑ i ∈ rest, ∑ j : Fin m, (v i j : ℤ) ^ 2 = ∑ _i ∈ rest, (R₀ : ℤ) :=
                Finset.sum_congr rfl fun i _ ↦ hv_R i
              _ = ((t - 1 : ℕ) : ℤ) * (R₀ : ℤ) := by
                  rw [Finset.sum_const, hrest_card, nsmul_eq_mul]
          rw [hsum_R]
      _ = 0 := sub_self _
  intro i
  by_cases hi : i = lastIdx
  · rw [hi]
  · have hirest : i ∈ rest := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsq_zero
    funext j
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      sq_nonneg _)).mp (houter j (Finset.mem_univ j))
    have hsq := sq_eq_zero_iff.mp (hinner i hirest)
    omega

/-- Algebraic core of Behrend's lemma on a lattice sphere `S ⊆ [0, d)^m` with `(t * d)^m ≤ P`. -/
private theorem behrend_sphere_sumFree {t P m d R₀ : ℕ} (ht : 3 ≤ t) (hd : 1 ≤ d)
    (hp : Nat.Prime P) (hpow : (t * d) ^ m ≤ P) {S : Finset (Fin m → ℕ)}
    (hS : ∀ v ∈ S, (∀ j, v j < d) ∧ ∑ j : Fin m, v j ^ 2 = R₀) :
    let e : Fin #S ≃ S := S.equivFin.symm
    let Φ : (Fin m → ℕ) → ℕ := fun v ↦ ∑ j : Fin m, v j * (t * d) ^ j.val
    let y : Fin t → Fin #S → ZMod P := fun i r ↦
      if i.val + 1 < t then (Φ (e r).1 : ZMod P)
      else -(((t - 1) * Φ (e r).1 : ℕ) : ZMod P)
    ∀ h : Fin t → Fin #S, (∑ i : Fin t, y i (h i) = 0) ↔ ∀ i j : Fin t, h i = h j := by
  intro e Φ y h
  have : NeZero P := ⟨hp.ne_zero⟩
  let lastIdx : Fin t := ⟨t - 1, by omega⟩
  let rest : Finset (Fin t) := Finset.univ.erase lastIdx
  have hrest_card : #rest = t - 1 := by
    simp [rest, Finset.card_erase_of_mem (Finset.mem_univ lastIdx)]
  have hrest_ne : rest.Nonempty := by
    rw [← Finset.card_pos, hrest_card]
    omega
  have hy_rest : ∀ i ∈ rest, y i (h i) = (Φ (e (h i)).1 : ZMod P) := fun i hi ↦ by
    have hne : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
    have hlt : i.val + 1 < t := by
      have hi_lt : i.val < t := i.isLt
      have hne_val : i.val ≠ t - 1 := fun hv ↦ hne (Fin.ext hv)
      omega
    simp [y, hlt]
  have hy_last : y lastIdx (h lastIdx) = -(((t - 1) * Φ (e (h lastIdx)).1 : ℕ) : ZMod P) := by
    have hnlt : ¬ lastIdx.val + 1 < t := by
      change ¬ (t - 1) + 1 < t
      omega
    simp [y, hnlt]
  let A : ℕ := ∑ i ∈ rest, Φ (e (h i)).1
  let C : ℕ := (t - 1) * Φ (e (h lastIdx)).1
  have hsum_eq : ∑ i : Fin t, y i (h i) = (A : ZMod P) - (C : ZMod P) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ y i (h i)) (Finset.mem_univ lastIdx)]
    have hsum_rest : ∑ i ∈ rest, y i (h i) = (A : ZMod P) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i hi ↦ hy_rest i hi
    rw [hsum_rest, hy_last]
    ring
  rw [hsum_eq, sub_eq_zero]
  constructor
  · intro hAC_mod
    have hlt_pow : ∀ u ∈ S, t * Φ u < (t * d) ^ m := fun u hu ↦
      mul_encode_lt_pow (by omega) hd (hS u hu).1
    have hA_lt : A < P := by
      have htA : t * A < t * (t * d) ^ m := by
        calc
          t * A = ∑ i ∈ rest, t * Φ (e (h i)).1 := Finset.mul_sum _ _ _
          _ < ∑ _i ∈ rest, (t * d) ^ m :=
              Finset.sum_lt_sum_of_nonempty hrest_ne fun i _ ↦ hlt_pow _ (e (h i)).2
          _ = (t - 1) * (t * d) ^ m := by simp [hrest_card]
          _ ≤ t * (t * d) ^ m := Nat.mul_le_mul_right _ (by omega)
      exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left htA) hpow
    have hC_lt : C < P := by
      have hC_le : C ≤ t * Φ (e (h lastIdx)).1 := Nat.mul_le_mul_right _ (by omega)
      exact lt_of_le_of_lt hC_le (lt_of_lt_of_le (hlt_pow _ (e (h lastIdx)).2) hpow)
    have hAC : A = C := by
      have hval := congrArg ZMod.val hAC_mod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hA_lt, Nat.mod_eq_of_lt hC_lt]
        at hval
      exact hval
    let v : Fin t → Fin m → ℕ := fun i ↦ (e (h i)).1
    have hv_eq := sphere_vectors_eq_of_sum_encode_eq ht hd lastIdx hrest_card
      (fun i ↦ (hS (v i) (e (h i)).2).1)
      (fun i ↦ by exact_mod_cast (hS (v i) (e (h i)).2).2)
      (by exact_mod_cast hAC)
    have hh_eq : ∀ i : Fin t, h i = h lastIdx := fun i ↦
      e.injective (Subtype.ext (hv_eq i))
    intro i j
    rw [hh_eq i, hh_eq j]
  · intro hconst
    have hA_eq : A = C := by
      calc
        A = ∑ _i ∈ rest, Φ (e (h lastIdx)).1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hconst i lastIdx]
        _ = (t - 1) * Φ (e (h lastIdx)).1 := by
            rw [Finset.sum_const, hrest_card, smul_eq_mul]
    rw [hA_eq]

/-- Analytic lower bound on `#S` in Case 2 (`144 * log t < log P`). -/
private theorem behrend_analytic_bound {t P m d cardS : ℕ} (ht : 3 ≤ t) (hm : 12 ≤ m)
    (hd : 4 ≤ d) (hL_pos : 0 < Real.log (P : ℝ)) (hT_gt_one : 1 < Real.log (t : ℝ))
    (hm_le : (m : ℝ) ≤ Real.sqrt (Real.log (P : ℝ) / Real.log (t : ℝ)))
    (hsqrt_lt : Real.sqrt (Real.log (P : ℝ) / Real.log (t : ℝ)) < (m : ℝ) + 1)
    (hd_le : (d : ℝ) ≤ Real.exp (Real.log (P : ℝ) / (m : ℝ)) / (t : ℝ))
    (hd_ge : Real.exp (Real.log (P : ℝ) / (m : ℝ)) / (t : ℝ) / 2 ≤ (d : ℝ))
    (hR : d ^ m ≤ (m * d ^ 2) * cardS) :
    (P : ℝ) * Real.exp (-12 * Real.sqrt (Real.log (P : ℝ) * Real.log (t : ℝ))) ≤ (cardS : ℝ) := by
  set L : ℝ := Real.log (P : ℝ)
  set T : ℝ := Real.log (t : ℝ)
  set r : ℝ := Real.sqrt (L / T)
  set S : ℝ := Real.sqrt (L * T)
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt_one
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := by
    by_contra hle
    push Not at hle
    have hle1 : (P : ℝ) ≤ 1 := by linarith
    have hL_le : L ≤ 0 := Real.log_nonpos (Nat.cast_nonneg P) hle1
    linarith
  have hexpL : Real.exp L = (P : ℝ) := Real.exp_log hP_pos
  have hexpT : Real.exp T = (t : ℝ) := Real.exp_log ht_pos
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hrS : r * S = L := by
    dsimp only [r, S]
    rw [← Real.sqrt_mul (div_nonneg hL_pos.le hT_pos.le)]
    have hprod : (L / T) * (L * T) = L ^ 2 := by
      field_simp
    rw [hprod, Real.sqrt_sq hL_pos.le]
  have hrT : r * T = S := by
    dsimp only [r, S]
    calc
      Real.sqrt (L / T) * T = Real.sqrt (L / T) * Real.sqrt (T ^ 2) := by
          rw [Real.sqrt_sq hT_pos.le]
      _ = Real.sqrt ((L / T) * T ^ 2) := (Real.sqrt_mul (div_nonneg hL_pos.le hT_pos.le) _).symm
      _ = Real.sqrt (L * T) := by congr 1; field_simp
  have hm_le_exp : (m : ℝ) ≤ Real.exp S := by
    have hr_le_S : r ≤ S := by
      dsimp only [r, S]
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ hT_pos]
      have hT2 : 1 ≤ T * T := by nlinarith
      calc
        L = L * 1 := (mul_one L).symm
        _ ≤ L * (T * T) := mul_le_mul_of_nonneg_left hT2 hL_pos.le
        _ = L * T * T := by ring
    linarith [Real.add_one_le_exp S]
  have h2tm_le : (2 * (t : ℝ)) ^ m ≤ Real.exp (2 * S) := by
    have h2t_pos : (0 : ℝ) < 2 * (t : ℝ) := by positivity
    have hlog2t : Real.log (2 * (t : ℝ)) ≤ 2 * T := by
      have ht_ge3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hle : 2 * (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
      calc
        Real.log (2 * (t : ℝ)) ≤ Real.log ((t : ℝ) ^ 2) := Real.log_le_log h2t_pos hle
        _ = 2 * T := by dsimp only [T]; rw [Real.log_pow]; norm_num
    have hexp_le : (m : ℝ) * Real.log (2 * (t : ℝ)) ≤ 2 * S := by
      calc
        (m : ℝ) * Real.log (2 * (t : ℝ)) ≤ (m : ℝ) * (2 * T) :=
            mul_le_mul_of_nonneg_left hlog2t hm_pos.le
        _ ≤ r * (2 * T) := by
            gcongr
        _ = 2 * (r * T) := by ring
        _ = 2 * S := by rw [hrT]
    calc
      (2 * (t : ℝ)) ^ m = Real.exp ((m : ℝ) * Real.log (2 * (t : ℝ))) := by
          rw [Real.exp_nat_mul, Real.exp_log h2t_pos]
      _ ≤ Real.exp (2 * S) := Real.exp_le_exp.mpr hexp_le
  have hdsq_le : (d : ℝ) ^ 2 ≤ Real.exp (3 * S) := by
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by
      have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    have hd_le_exp : (d : ℝ) ≤ Real.exp (L / (m : ℝ)) :=
      le_trans hd_le (div_le_self (Real.exp_pos _).le ht_ge1)
    have h2Lm : 2 * (L / (m : ℝ)) ≤ 3 * S := by
      have hm12 : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hr_le_1312 : (12 / 13 : ℝ) * r ≤ (m : ℝ) := by linarith
      have hLm : L / (m : ℝ) ≤ (13 / 12 : ℝ) * S := by
        rw [div_le_iff₀ hm_pos]
        calc
          L = r * S := hrS.symm
          _ = ((13 / 12 : ℝ) * S) * ((12 / 13 : ℝ) * r) := by ring
          _ ≤ ((13 / 12 : ℝ) * S) * (m : ℝ) :=
              mul_le_mul_of_nonneg_left hr_le_1312 (by positivity)
      linarith
    calc
      (d : ℝ) ^ 2 ≤ (Real.exp (L / (m : ℝ))) ^ 2 := by gcongr
      _ = Real.exp (2 * (L / (m : ℝ))) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (3 * S) := Real.exp_le_exp.mpr h2Lm
  have hnum : (P : ℝ) * Real.exp (-2 * S) ≤ (d : ℝ) ^ m := by
    calc
      (P : ℝ) * Real.exp (-2 * S)
        = Real.exp L * (Real.exp (2 * S))⁻¹ := by rw [hexpL, neg_mul, Real.exp_neg]
      _ ≤ Real.exp L * ((2 * (t : ℝ)) ^ m)⁻¹ := by
          gcongr
      _ = (Real.exp (L / (m : ℝ))) ^ m / (2 * (t : ℝ)) ^ m := by
          rw [← div_eq_mul_inv, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm_pos.ne']
      _ = (Real.exp (L / (m : ℝ)) / (t : ℝ) / 2) ^ m := by
          rw [← div_pow, div_div, mul_comm (t : ℝ) 2]
      _ ≤ (d : ℝ) ^ m := by gcongr
  have hden : (m : ℝ) * (d : ℝ) ^ 2 ≤ Real.exp (4 * S) := by
    calc
      (m : ℝ) * (d : ℝ) ^ 2 ≤ Real.exp S * Real.exp (3 * S) :=
          mul_le_mul hm_le_exp hdsq_le (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (S + 3 * S) := (Real.exp_add _ _).symm
      _ = Real.exp (4 * S) := by congr 1; ring
  have hden_pos : (0 : ℝ) < (m : ℝ) * (d : ℝ) ^ 2 := by positivity
  have hR_real : (d : ℝ) ^ m ≤ ((m : ℝ) * (d : ℝ) ^ 2) * (cardS : ℝ) := by
    exact_mod_cast hR
  calc
    (P : ℝ) * Real.exp (-12 * S)
      ≤ (P : ℝ) * Real.exp (-6 * S) := by
        gcongr
        linarith
    _ = (P : ℝ) * Real.exp (-2 * S) * (Real.exp (4 * S))⁻¹ := by
        rw [← Real.exp_neg, mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ (d : ℝ) ^ m * ((m : ℝ) * (d : ℝ) ^ 2)⁻¹ :=
        mul_le_mul hnum (inv_anti₀ hden_pos hden) (inv_nonneg.mpr (Real.exp_pos _).le)
          (by positivity)
    _ ≤ (cardS : ℝ) := by
        rw [← div_eq_mul_inv, div_le_iff₀ hden_pos, mul_comm (cardS : ℝ)]
        exact hR_real

/-- **Behrend-type sum-free $t$-tuples modulo $P$**: for every integer `t ≥ 3` and prime `P ≥ t`,
there exists a collection of `R` $t$-tuples `(y 0 h, ..., y (t-1) h) ∈ (ZMod P)^t` with
`R ≥ P * exp (-12 * √(log P * log t))` such that `∑ i, y i (h i) = 0` in `ZMod P` if and only
if `h` is constant. -/
theorem exists_behrend_sumFree_tuples (t P : ℕ) (ht : 3 ≤ t) (hp : Nat.Prime P) (htP : t ≤ P) :
    ∃ (R : ℕ) (y : Fin t → Fin R → ZMod P),
      (P : ℝ) * Real.exp (-12 * Real.sqrt (Real.log (P : ℝ) * Real.log (t : ℝ))) ≤ (R : ℝ) ∧
      ∀ h : Fin t → Fin R,
        (∑ i : Fin t, y i (h i) = 0) ↔ ∀ i j : Fin t, h i = h j := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := by
    have : 3 ≤ P := le_trans ht htP
    positivity
  set L : ℝ := Real.log (P : ℝ)
  set T : ℝ := Real.log (t : ℝ)
  have hT_gt_one : 1 < T := by
    have hexp1_lt : Real.exp 1 < (t : ℝ) := by
      have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith [Real.exp_one_lt_d9]
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (t : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp1_lt
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt_one
  have hL_ge_T : T ≤ L := Real.log_le_log ht_pos (by exact_mod_cast htP)
  have hL_pos : 0 < L := lt_of_lt_of_le hT_pos hL_ge_T
  by_cases hsmall : L ≤ 144 * T
  · refine ⟨1, fun _ _ ↦ 0, ?_, ?_⟩
    · rw [Nat.cast_one]
      have hsq : L ^ 2 ≤ (12 * Real.sqrt (L * T)) ^ 2 := by
        calc
          L ^ 2 = L * L := sq L
          _ ≤ (144 * T) * L := mul_le_mul_of_nonneg_right hsmall hL_pos.le
          _ = 144 * (L * T) := by ring
          _ = 12 ^ 2 * (Real.sqrt (L * T)) ^ 2 := by
              rw [Real.sq_sqrt (mul_nonneg hL_pos.le hT_pos.le)]; ring
          _ = (12 * Real.sqrt (L * T)) ^ 2 := by ring
      have hL_le : L ≤ 12 * Real.sqrt (L * T) := by
        nlinarith [Real.sqrt_nonneg (L * T)]
      calc
        (P : ℝ) * Real.exp (-12 * Real.sqrt (L * T))
          = Real.exp L * Real.exp (-12 * Real.sqrt (L * T)) := by rw [Real.exp_log hP_pos]
        _ = Real.exp (L + -12 * Real.sqrt (L * T)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    · intro h
      refine ⟨fun _ i j ↦ Subsingleton.elim (h i) (h j), fun _ ↦ by simp⟩
  · push Not at hsmall
    set r : ℝ := Real.sqrt (L / T)
    have hr_gt : 12 < r := by
      have h144 : (12 : ℝ) ^ 2 < L / T := by
        rw [lt_div_iff₀ hT_pos]
        linarith
      exact Real.lt_sqrt_of_sq_lt h144
    set m : ℕ := ⌊r⌋₊
    have hm_ge12 : 12 ≤ m := Nat.le_floor hr_gt.le
    have hm_ge1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge12
      linarith
    have hm_le_r : (m : ℝ) ≤ r := Nat.floor_le (Real.sqrt_nonneg _)
    have hr_lt_m1 : r < (m : ℝ) + 1 := Nat.lt_floor_add_one r
    have hLm_gt : 12 * T < L / (m : ℝ) := by
      have hrT : r * T = Real.sqrt (L * T) := by
        calc
          Real.sqrt (L / T) * T = Real.sqrt (L / T) * Real.sqrt (T ^ 2) := by
              rw [Real.sqrt_sq hT_pos.le]
          _ = Real.sqrt ((L / T) * T ^ 2) :=
              (Real.sqrt_mul (div_nonneg hL_pos.le hT_pos.le) _).symm
          _ = Real.sqrt (L * T) := by congr 1; field_simp
      have h12T_lt_S : 12 * T < Real.sqrt (L * T) := by
        have hsq : (12 * T) ^ 2 < L * T := by
          have : 144 * T < L := hsmall
          nlinarith
        exact Real.lt_sqrt_of_sq_lt hsq
      have hS_le : Real.sqrt (L * T) ≤ L / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos, ← hrT]
        calc
          r * T * (m : ℝ) ≤ r * T * r := by gcongr
          _ = r ^ 2 * T := by ring
          _ = (L / T) * T := by rw [Real.sq_sqrt (div_nonneg hL_pos.le hT_pos.le)]
          _ = L := div_mul_cancel₀ L hT_pos.ne'
      exact lt_of_lt_of_le h12T_lt_S hS_le
    set x : ℝ := Real.exp (L / (m : ℝ)) / (t : ℝ)
    have hx_ge4 : (4 : ℝ) ≤ x := by
      have h3T : 3 * T ≤ L / (m : ℝ) := by linarith
      have hexp_ge : (t : ℝ) ^ 3 ≤ Real.exp (L / (m : ℝ)) := by
        calc
          (t : ℝ) ^ 3 = (Real.exp T) ^ 3 := by rw [Real.exp_log ht_pos]
          _ = Real.exp (3 * T) := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (L / (m : ℝ)) := Real.exp_le_exp.mpr h3T
      have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have ht2_ge4 : (4 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
      calc
        (4 : ℝ) ≤ (t : ℝ) ^ 2 := ht2_ge4
        _ = (t : ℝ) ^ 3 / (t : ℝ) := by field_simp
        _ ≤ Real.exp (L / (m : ℝ)) / (t : ℝ) := by gcongr
    set d : ℕ := ⌊x⌋₊
    have hd_ge4 : 4 ≤ d := Nat.le_floor hx_ge4
    have hd_ge1 : 1 ≤ d := by omega
    have hd_le_x : (d : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_half_le_d : x / 2 ≤ (d : ℝ) := by
      have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge4
      linarith [Nat.lt_floor_add_one x]
    have hpow_le_P : (t * d) ^ m ≤ P := by
      have hpowR : (((t * d) ^ m : ℕ) : ℝ) ≤ (P : ℝ) := by
        push_cast
        calc
          ((t : ℝ) * (d : ℝ)) ^ m ≤ ((t : ℝ) * x) ^ m := by gcongr
          _ = (Real.exp (L / (m : ℝ))) ^ m := by
              dsimp only [x]; rw [mul_div_cancel₀ _ ht_pos.ne']
          _ = Real.exp ((m : ℝ) * (L / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
          _ = Real.exp L := by rw [mul_div_cancel₀ _ hm_pos.ne']
          _ = (P : ℝ) := Real.exp_log hP_pos
      exact_mod_cast hpowR
    obtain ⟨R₀, S, hS, hR_card⟩ := exists_behrend_sphere_pigeonhole hm_ge1 hd_ge1
    let e : Fin #S ≃ S := S.equivFin.symm
    let Φ : (Fin m → ℕ) → ℕ := fun v ↦ ∑ j : Fin m, v j * (t * d) ^ j.val
    let y : Fin t → Fin #S → ZMod P := fun i r ↦
      if i.val + 1 < t then (Φ (e r).1 : ZMod P)
      else -(((t - 1) * Φ (e r).1 : ℕ) : ZMod P)
    refine ⟨#S, y, ?_, behrend_sphere_sumFree ht hd_ge1 hp hpow_le_P hS⟩
    exact behrend_analytic_bound ht hm_ge12 hd_ge4 hL_pos hT_gt_one hm_le_r hr_lt_m1
      hd_le_x hx_half_le_d hR_card

/-- If `y : Fin t → Fin R → ZMod P` (`t ≥ 2`) satisfies the sum-free tuple condition
`(∑ i, y i (h i) = 0) ↔ ∀ i j, h i = h j`, then `y i` is injective for every `i : Fin t`. -/
theorem injective_of_behrend_sumFree_tuples {t P R : ℕ} (ht : 2 ≤ t)
    {y : Fin t → Fin R → ZMod P}
    (hy : ∀ h : Fin t → Fin R, (∑ i : Fin t, y i (h i) = 0) ↔ ∀ i j : Fin t, h i = h j)
    (i : Fin t) : Function.Injective (y i) := by
  intro r₁ r₂ heq
  let f : Fin t → Fin R := fun k ↦ if k = i then r₂ else r₁
  have hsum_const : ∑ k : Fin t, y k r₁ = 0 := (hy fun _ ↦ r₁).mpr fun _ _ ↦ rfl
  have hsum_f : ∑ k : Fin t, y k (f k) = 0 := by
    rw [← hsum_const]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = i
    · subst hk
      simp [f, heq]
    · simp [f, hk]
  have hf_const := (hy f).mp hsum_f
  have hne : ∃ j : Fin t, j ≠ i := by
    by_cases hi0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
  obtain ⟨j, hj⟩ := hne
  have hfi : f i = r₂ := by simp [f]
  have hfj : f j = r₁ := by simp [f, hj]
  rw [← hfi, ← hfj]
  exact hf_const i j |>.symm

/-- Combined corollary of Behrend's sum-free tuple construction: for `t ≥ 3` and prime `P ≥ t`,
there exist `R ≥ 1` and `y : Fin t → Fin R → ZMod P` satisfying the exponential lower bound,
the sum-free equivalence, and coordinatewise injectivity `Function.Injective (y i)`. -/
theorem exists_behrend_sumFree_tuples_injective (t P : ℕ) (ht : 3 ≤ t) (hp : Nat.Prime P)
    (htP : t ≤ P) :
    ∃ (R : ℕ) (y : Fin t → Fin R → ZMod P),
      1 ≤ R ∧
      (P : ℝ) * Real.exp (-12 * Real.sqrt (Real.log (P : ℝ) * Real.log (t : ℝ))) ≤ (R : ℝ) ∧
      (∀ h : Fin t → Fin R,
        (∑ i : Fin t, y i (h i) = 0) ↔ ∀ i j : Fin t, h i = h j) ∧
      ∀ i : Fin t, Function.Injective (y i) := by
  obtain ⟨R, y, hbound, hy⟩ := exists_behrend_sumFree_tuples t P ht hp htP
  have hP_pos : (0 : ℝ) < (P : ℝ) := by
    have : 3 ≤ P := le_trans ht htP
    positivity
  have hR_pos : (0 : ℝ) < (R : ℝ) :=
    lt_of_lt_of_le (mul_pos hP_pos (Real.exp_pos _)) hbound
  have hR_ge_one : 1 ≤ R := by
    by_contra hlt
    have hR0 : R = 0 := by omega
    rw [hR0, Nat.cast_zero] at hR_pos
    exact lt_irrefl 0 hR_pos
  exact ⟨R, y, hR_ge_one, hbound, hy, fun i ↦
    injective_of_behrend_sumFree_tuples (by omega) hy i⟩

end BehrendLemma

end Papers.arxiv_2212_07580
