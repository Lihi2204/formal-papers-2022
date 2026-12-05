module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Underapproximation by
   Egyptian fractions", arXiv:2202.00191, https://arxiv.org/abs/2202.00191, DOI:
   https://doi.org/10.1016/j.jnt.2022.07.005. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00191.BestUnderapprox
public import Papers.arxiv_2202_00191.Muirhead

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# When Greedy Underapproximation Is Unique Best and Counterexamples

Formalization of Section 4 (`Egyptian:section:bb`, lines 670–688 and 709–789), Section 5
(`Egyptian:section:cc`, lines 792–844), and Section 8 Problem 1 (lines 1333–1340) of Melvyn B.
Nathanson, *Underapproximation by Egyptian fractions* (`arXiv:2202.00191`).

## Main declarations

* `Papers.arxiv_2202_00191.pq_greedy_unique_best`
* `Papers.arxiv_2202_00191.isUniqueBestUnderapproxSeq_pq_greedy`
* `Papers.arxiv_2202_00191.isBestUnderapproxSeq_pq_greedy`
* `Papers.arxiv_2202_00191.isUniqueBestUnderapproxSeq_unit_frac`
* `Papers.arxiv_2202_00191.isUniqueBestUnderapproxSeq_one_sylvester`
* `Papers.arxiv_2202_00191.sylvester_unique_best`
* `Papers.arxiv_2202_00191.two_thirty_greedy_and_nonunique`
* `Papers.arxiv_2202_00191.three_seventeen_greedy_not_best`
* `Papers.arxiv_2202_00191.four_seven_unique_best`
* `Papers.arxiv_2202_00191.three_seventeen_not_best_and_four_seven_best`
* `Papers.arxiv_2202_00191.not_isUniqueBest_greedySeqFin_two_of_mem`
* `Papers.arxiv_2202_00191.not_isBest_greedySeqFin_two_of_mem`

## Source correspondence

* Section 4 (`Egyptian:section:bb`, lines 670–688, 709–789): Theorem 5
  (`Egyptian:theorem:pq-greedy`) and Kellogg–Curtiss–Takenouchi–Soundararajan theorem.
* Section 5 (`Egyptian:section:cc`, lines 792–844): `(2, 30)` and `(3, 17)` counterexamples.
* Section 8, Problem 1 (lines 1333–1340): `isUniqueBestUnderapproxSeq_pq_greedy`,
  `not_isUniqueBest_greedySeqFin_two_of_mem`, `not_isBest_greedySeqFin_two_of_mem`.

## Proof notes

In the inductive step of `pq_greedy_unique_best`, the maximal tail-product index `m < n` is split
into `m = 0` (handled directly via Muirhead's inequality on the full `n`-term sequences) and
`1 ≤ m` (reduced via the strong induction hypothesis on the `m`-term prefix).
-/

public section

namespace Papers.arxiv_2202_00191

open Finset

/-! ### Auxiliary helpers for Theorem 5 -/

private lemma pq_mem_Ioc {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q) :
    ((p : ℝ) / q) ∈ Set.Ioc 0 1 :=
  ⟨div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq),
    (div_le_one (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hpq)⟩

private lemma prod_fin_eq_prod_range_nat {n : ℕ} (f : ℕ → ℕ) :
    ∏ i : Fin n, f i.1 = ∏ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.prod_univ_castSucc, Finset.prod_range_succ]; simp [ih]

private lemma prod_greedySeq_le_prod_of_sum_le {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≤ q) (hdvd : p ∣ q + 1) {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℕ}
    (hx : IsUnderapproxSeq ((p : ℝ) / q) x)
    (hle : ∑ i : Fin n, (1 : ℝ) / (greedySeq ((p : ℝ) / q) i.1 : ℝ) ≤
      ∑ i : Fin n, (1 : ℝ) / (x i : ℝ)) :
    ∏ i : Fin n, greedySeq ((p : ℝ) / q) i.1 ≤ ∏ i : Fin n, x i := by
  let a : ℕ → ℕ := greedySeq ((p : ℝ) / q)
  set Pa : ℕ := ∏ i : Fin n, a i.1
  set Px : ℕ := ∏ i : Fin n, x i
  have hθ := pq_mem_Ioc hp hq hpq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hPa_pos : 0 < Pa :=
    Finset.prod_pos fun i _ ↦ lt_of_lt_of_le (by decide) (greedySeq_ge_two hθ i.1)
  have hPx_pos : 0 < Px := Finset.prod_pos fun i _ ↦ hx.isEgyptianSeq.pos i
  have hsum_a : (p : ℝ) / q - ∑ i : Fin n, (1 : ℝ) / (a i.1 : ℝ) =
      1 / ((q : ℝ) * (Pa : ℝ)) := by
    have h := pq_greedySeq_sum_eq hp hq hpq hdvd hn
    have hsum_eq : ∑ i ∈ Finset.range n, (1 : ℝ) / (a i : ℝ) =
        ∑ i : Fin n, (1 : ℝ) / (a i.1 : ℝ) :=
      (Fin.sum_univ_eq_sum_range (fun j ↦ (1 : ℝ) / (a j : ℝ)) n).symm
    have hprod_eq : (∏ i ∈ Finset.range n, a i) = Pa := (prod_fin_eq_prod_range_nat a).symm
    dsimp only [a] at hsum_eq hprod_eq ⊢; rw [hsum_eq, hprod_eq] at h; linarith
  let r : ℤ := (p : ℤ) * (Px : ℤ) -
    (q : ℤ) * ∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, (x j : ℤ)
  have hr_eq : ((p : ℝ) / q - ∑ i : Fin n, (1 : ℝ) / (x i : ℝ)) * ((q : ℝ) * (Px : ℝ)) =
      (r : ℝ) := by
    have hmul_sum : (∑ i : Fin n, (1 : ℝ) / (x i : ℝ)) * ((q : ℝ) * (Px : ℝ)) =
        (q : ℝ) * ∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, (x j : ℝ) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx_ne : (x i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hx.isEgyptianSeq.pos i).ne'
      have hPx_split : (Px : ℝ) = (x i : ℝ) * ∏ j ∈ Finset.univ.erase i, (x j : ℝ) := by
        simpa [Px, Nat.cast_prod] using congrArg (Nat.cast (R := ℝ))
          (Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)).symm
      rw [hPx_split]; field_simp [hx_ne]
    have hp_mul : (p : ℝ) / q * ((q : ℝ) * (Px : ℝ)) = (p : ℝ) * (Px : ℝ) := by
      field_simp [hq_pos.ne']
    rw [sub_mul, hmul_sum, hp_mul]
    simp only [r, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_prod]
  have hqPx_pos : (0 : ℝ) < (q : ℝ) * (Px : ℝ) := by positivity
  have hqPa_pos : (0 : ℝ) < (q : ℝ) * (Pa : ℝ) := by positivity
  have hr_pos_real : (0 : ℝ) < (r : ℝ) := by
    rw [← hr_eq]; exact mul_pos (sub_pos.mpr hx.sum_lt) hqPx_pos
  have hr_ge_one : (1 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (Int.add_one_le_of_lt (Int.cast_pos.mp hr_pos_real) : (1 : ℤ) ≤ r)
  have h_inv_le : 1 / ((q : ℝ) * (Px : ℝ)) ≤ 1 / ((q : ℝ) * (Pa : ℝ)) := by
    have hx_diff : 1 / ((q : ℝ) * (Px : ℝ)) ≤ (p : ℝ) / q - ∑ i : Fin n, (1 : ℝ) / (x i : ℝ) :=
      (div_le_iff₀ hqPx_pos).mpr (by rw [hr_eq]; exact hr_ge_one)
    linarith [hsum_a]
  exact Nat.cast_le.mp (le_of_mul_le_mul_left
    ((one_div_le_one_div hqPx_pos hqPa_pos).mp h_inv_le) hq_pos)

private lemma sum_fin_split {n m : ℕ} (hm : m ≤ n) (g : Fin n → ℝ) :
    ∑ i : Fin n, g i =
      (∑ i : Fin m, g ⟨i.1, lt_of_lt_of_le i.2 hm⟩) +
        ∑ j : Fin (n - m), g ⟨m + j.1, by omega⟩ := by
  let g0 : ℕ → ℝ := fun k ↦ if hk : k < n then g ⟨k, hk⟩ else 0
  have h1 : ∑ i : Fin n, g i = ∑ k ∈ Finset.range n, g0 k := by
    rw [← Fin.sum_univ_eq_sum_range g0 n]; exact Finset.sum_congr rfl fun i _ ↦ by simp [g0]
  have h2 : ∑ i : Fin m, g ⟨i.1, lt_of_lt_of_le i.2 hm⟩ = ∑ k ∈ Finset.range m, g0 k := by
    rw [← Fin.sum_univ_eq_sum_range g0 m]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g0, lt_of_lt_of_le i.2 hm]
  have h3 : ∑ j : Fin (n - m), g ⟨m + j.1, by omega⟩ =
      ∑ r ∈ Finset.range (n - m), g0 (m + r) := by
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦ g0 (m + r)) (n - m)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [g0, show m + j.1 < n by omega]
  rw [h1, h2, h3, ← Finset.sum_range_add g0 m (n - m), Nat.add_sub_of_le hm]

private def tailProd {n : ℕ} (f : Fin n → ℕ) (m : ℕ) : ℕ :=
  ∏ i ∈ Finset.Ico m n, if hi : i < n then f ⟨i, hi⟩ else 1

private lemma tailProd_zero {n : ℕ} (f : Fin n → ℕ) : tailProd f 0 = ∏ i : Fin n, f i := by
  simp only [tailProd, Nat.Ico_zero_eq_range]
  rw [← Fin.prod_univ_eq_prod_range (fun i ↦ if hi : i < n then f ⟨i, hi⟩ else 1) n]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

private lemma tailProd_split_Iic {n m : ℕ} (hm : m < n) (f : Fin n → ℕ) (k : Fin (n - m)) :
    (∏ j ∈ Finset.Iic k, f ⟨m + j.1, by omega⟩) * tailProd f (m + k.1 + 1) = tailProd f m := by
  let g : ℕ → ℕ := fun i ↦ if hi : i < n then f ⟨i, hi⟩ else 1
  have hbij : (∏ j ∈ Finset.Iic k, f ⟨m + j.1, by omega⟩) =
      ∏ r ∈ Finset.range (k.1 + 1), g (m + r) := by
    refine Finset.prod_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hj))))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun r hr ↦ by
        have hr' : r < k.1 + 1 := Finset.mem_range.mp hr
        exact ⟨⟨r, by omega⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.le_of_lt_succ hr')), rfl⟩)
      (fun j _ ↦ by simp [g, show m + j.1 < n by omega])
  have hIco : ∏ i ∈ Finset.Ico m (m + k.1 + 1), g i =
      ∏ r ∈ Finset.range (k.1 + 1), g (m + r) := by
    rw [Finset.prod_Ico_eq_prod_range, show m + k.1 + 1 - m = k.1 + 1 by omega]
  rw [hbij, ← hIco]
  exact Finset.prod_Ico_consecutive g (by omega : m ≤ m + k.1 + 1) (by omega : m + k.1 + 1 ≤ n)

private lemma isUnderapproxSeq_prefix {n m : ℕ} (hm : m ≤ n) {θ : ℝ} {x : Fin n → ℕ}
    (hx : IsUnderapproxSeq θ x) :
    IsUnderapproxSeq θ (fun i : Fin m ↦ x ⟨i.1, lt_of_lt_of_le i.2 hm⟩) := by
  rw [isUnderapproxSeq_iff, isEgyptianSeq_iff]
  refine ⟨⟨fun i ↦ hx.isEgyptianSeq.two_le _, fun i j hij ↦ hx.isEgyptianSeq.monotone hij⟩, ?_⟩
  have hsplit := sum_fin_split hm (fun i : Fin n ↦ (1 : ℝ) / (x i : ℝ))
  have hnonneg : 0 ≤ ∑ j : Fin (n - m), (1 : ℝ) / (x ⟨m + j.1, by omega⟩ : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [hx.sum_lt]

/-! ### Theorem 5 and uniqueness corollaries -/

/-- For positive integers `p ≤ q` with `p ∣ q + 1`, `n ≥ 1`, and any `n`-term Egyptian
underapproximation sequence `x` of `p / q`, if `∑ 1 / x_i ≥ ∑ 1 / a_i` (where `a` is the greedy
underapproximation sequence of `p / q`), then `x_i = a_i` for every `i : Fin n`. -/
theorem pq_greedy_unique_best {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q)
    (hdvd : p ∣ q + 1) {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℕ}
    (hx : IsUnderapproxSeq ((p : ℝ) / q) x)
    (hle : ∑ i : Fin n, (1 : ℝ) / (greedySeq ((p : ℝ) / q) i.1 : ℝ) ≤
      ∑ i : Fin n, (1 : ℝ) / (x i : ℝ)) :
    ∀ i : Fin n, x i = greedySeq ((p : ℝ) / q) i.1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let a : ℕ → ℕ := greedySeq ((p : ℝ) / q)
    have hθ := pq_mem_Ioc hp hq hpq
    rcases eq_or_lt_of_le hn with rfl | hn2
    · intro i
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      have ha0_ge2 : 2 ≤ a 0 := greedySeq_ge_two hθ 0
      have hx0_pos : (0 : ℝ) < (x 0 : ℝ) := Nat.cast_pos.mpr (hx.isEgyptianSeq.pos 0)
      have ha0_pos : (0 : ℝ) < (a 0 : ℝ) := by positivity
      have ha01_pos : (0 : ℝ) < (a 0 : ℝ) - 1 := by
        have : (2 : ℝ) ≤ a 0 := by exact_mod_cast ha0_ge2
        linarith
      have hle' : (1 : ℝ) / (a 0 : ℝ) ≤ 1 / (x 0 : ℝ) := by
        simpa [a, Fin.sum_univ_one] using hle
      have hx_le_a : x 0 ≤ a 0 := Nat.cast_le.mp ((one_div_le_one_div ha0_pos hx0_pos).mp hle')
      have ha_le_x : a 0 ≤ x 0 := by
        have hx_lt : (1 : ℝ) / (x 0 : ℝ) < 1 / ((a 0 : ℝ) - 1) := by
          have hsum_lt := hx.sum_lt
          rw [Fin.sum_univ_one] at hsum_lt
          exact lt_of_lt_of_le hsum_lt (by simpa [a] using sub_sum_le_inv_greedySeq_sub_one hθ 0)
        have hlt_nat : a 0 - 1 < x 0 := Nat.cast_lt (α := ℝ).mp (by
          rw [Nat.cast_sub (by omega : 1 ≤ a 0), Nat.cast_one]
          exact (one_div_lt_one_div hx0_pos ha01_pos).mp hx_lt)
        omega
      exact le_antisymm hx_le_a ha_le_x
    · let aFin : Fin n → ℕ := fun i ↦ a i.1
      have hprod0 : tailProd aFin 0 ≤ tailProd x 0 := by
        rw [tailProd_zero, tailProd_zero]
        exact prod_greedySeq_le_prod_of_sum_le hp hq hpq hdvd hn hx hle
      let S : Finset ℕ := (Finset.range n).filter (fun m ↦ tailProd aFin m ≤ tailProd x m)
      have hS_ne : S.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprod0⟩⟩
      set m : ℕ := S.max' hS_ne
      have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
      have hm_lt : m < n := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
      have hm_prod : tailProd aFin m ≤ tailProd x m := (Finset.mem_filter.mp hm_mem).2
      have hm_max : ∀ m' : ℕ, m < m' → m' < n → tailProd x m' < tailProd aFin m' := by
        intro m' hmm' hm'n
        by_contra! hle'
        exact absurd (Finset.le_max' S m' (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hm'n, hle'⟩)) (Nat.not_le.mpr hmm')
      let l : ℕ := n - m
      let xTail : Fin l → ℝ := fun j ↦ (x ⟨m + j.1, by omega⟩ : ℝ)
      let aTail : Fin l → ℝ := fun j ↦ (a (m + j.1) : ℝ)
      have hxTail_mono : Monotone xTail := fun i j hij ↦
        Nat.cast_le.mpr (hx.isEgyptianSeq.monotone (Fin.le_def.mpr (Nat.add_le_add_left hij m)))
      have haTail_mono : Monotone aTail := fun i j hij ↦
        Nat.cast_le.mpr ((strictMono_greedySeq hθ).monotone (Nat.add_le_add_left hij m))
      have hxTail_pos : ∀ j : Fin l, 0 < xTail j := fun j ↦
        Nat.cast_pos.mpr (hx.isEgyptianSeq.pos ⟨m + j.1, by omega⟩)
      have haTail_pos : ∀ j : Fin l, 0 < aTail j := fun j ↦
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (greedySeq_ge_two hθ (m + j.1)))
      have htail_Iic : ∀ k : Fin l,
          ∏ j ∈ Finset.Iic k, aTail j ≤ ∏ j ∈ Finset.Iic k, xTail j := by
        intro k
        have hnat : ∏ j ∈ Finset.Iic k, aFin ⟨m + j.1, by omega⟩ ≤
            ∏ j ∈ Finset.Iic k, x ⟨m + j.1, by omega⟩ := by
          have ha_split := tailProd_split_Iic hm_lt aFin k
          have hx_split := tailProd_split_Iic hm_lt x k
          rcases eq_or_lt_of_le (show m + k.1 + 1 ≤ n by omega) with h_eq_n | h_lt_n
          · have h1 (f : Fin n → ℕ) : tailProd f (m + k.1 + 1) = 1 := by simp [tailProd, h_eq_n]
            rw [h1 aFin, mul_one] at ha_split; rw [h1 x, mul_one] at hx_split; linarith
          · have htail_lt := hm_max (m + k.1 + 1) (by omega) h_lt_n
            by_contra! hxt_lt
            have hmul_lt := Nat.mul_lt_mul_of_lt_of_lt hxt_lt htail_lt
            rw [hx_split, ha_split] at hmul_lt
            exact not_le_of_gt hmul_lt hm_prod
        simpa [aTail, xTail, aFin, Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hnat
      have hsplit_x := sum_fin_split hm_lt.le (fun i : Fin n ↦ (1 : ℝ) / (x i : ℝ))
      have hsplit_a := sum_fin_split hm_lt.le (fun i : Fin n ↦ (1 : ℝ) / (a i.1 : ℝ))
      have htail_eq : xTail = aTail := by
        by_contra hne
        have hmuir : ∑ j : Fin l, (1 : ℝ) / xTail j < ∑ j : Fin l, (1 : ℝ) / aTail j :=
          muirhead_inv_sum_lt_fin hxTail_mono haTail_mono hxTail_pos haTail_pos hne htail_Iic
        dsimp only [xTail, aTail] at hmuir
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · have hzero : ∀ (f : Fin m → ℝ), ∑ i : Fin m, f i = 0 := fun _ ↦
            Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
          linarith [hzero fun i ↦ (1 : ℝ) / (x ⟨i.1, lt_of_lt_of_le i.2 hm_lt.le⟩ : ℝ),
            hzero fun i ↦ (1 : ℝ) / (a i.1 : ℝ)]
        · have hpre_eq := ih m hm_lt hm_pos (isUnderapproxSeq_prefix hm_lt.le hx) (by linarith)
          have hsum_pre_eq : ∑ i : Fin m, (1 : ℝ) / (x ⟨i.1, lt_of_lt_of_le i.2 hm_lt.le⟩ : ℝ) =
              ∑ i : Fin m, (1 : ℝ) / (a i.1 : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hpre_eq i]
          linarith
      have htail_nat : ∀ j : Fin l, x ⟨m + j.1, by omega⟩ = a (m + j.1) := fun j ↦
        Nat.cast_injective (congr_fun htail_eq j)
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · intro i; simpa [hm0] using htail_nat ⟨i.1, by omega⟩
      · have hsum_tail_eq : ∑ j : Fin l, (1 : ℝ) / (x ⟨m + j.1, by omega⟩ : ℝ) =
            ∑ j : Fin l, (1 : ℝ) / (a (m + j.1) : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [htail_nat j]
        have hpre_eq := ih m hm_lt hm_pos (isUnderapproxSeq_prefix hm_lt.le hx) (by linarith)
        intro i
        by_cases him : i.1 < m
        · exact hpre_eq ⟨i.1, him⟩
        · have him_ge : m ≤ i.1 := Nat.not_lt.mp him
          simpa [Nat.add_sub_cancel' him_ge] using htail_nat ⟨i.1 - m, by omega⟩

/-- For `0 < p ≤ q` with `p ∣ q + 1` and `n ≥ 1`, `greedySeqFin n (p / q)` is the unique best
`n`-term Egyptian underapproximation sequence of `p / q`. -/
theorem isUniqueBestUnderapproxSeq_pq_greedy {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q)
    (hdvd : p ∣ q + 1) {n : ℕ} (hn : 1 ≤ n) :
    IsUniqueBestUnderapproxSeq ((p : ℝ) / q) (greedySeqFin n ((p : ℝ) / q)) := by
  have hθ := pq_mem_Ioc hp hq hpq
  refine (isUniqueBestUnderapproxSeq_iff_forall_imp_eq hn hθ).mpr
    ⟨(mem_underapproxSet_iff).mpr (isUnderapproxSeq_greedySeqFin hn hθ), fun x hx hle ↦ ?_⟩
  have hle' : ∑ i : Fin n, (1 : ℝ) / (greedySeq ((p : ℝ) / q) i.1 : ℝ) ≤
      ∑ i : Fin n, (1 : ℝ) / (x i : ℝ) := by simpa [greedySeqFin_apply] using hle
  ext i; rw [greedySeqFin_apply,
    pq_greedy_unique_best hp hq hpq hdvd hn (mem_underapproxSet_iff.mp hx) hle' i]

/-- For `0 < p ≤ q` with `p ∣ q + 1` and `n ≥ 1`, `greedySeqFin n (p / q)` is a best `n`-term
Egyptian underapproximation sequence of `p / q`. -/
theorem isBestUnderapproxSeq_pq_greedy {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q)
    (hdvd : p ∣ q + 1) {n : ℕ} (hn : 1 ≤ n) :
    IsBestUnderapproxSeq ((p : ℝ) / q) (greedySeqFin n ((p : ℝ) / q)) :=
  ((isUniqueBestUnderapproxSeq_iff).mp (isUniqueBestUnderapproxSeq_pq_greedy hp hq hpq hdvd hn)).1

/-- For every `q ≥ 1` and `n ≥ 1`, `greedySeqFin n (1 / q)` is the unique best `n`-term Egyptian
underapproximation sequence of `1 / q`. -/
theorem isUniqueBestUnderapproxSeq_unit_frac {q : ℕ} (hq : 0 < q) {n : ℕ} (hn : 1 ≤ n) :
    IsUniqueBestUnderapproxSeq (1 / (q : ℝ)) (greedySeqFin n (1 / (q : ℝ))) := by
  simpa using isUniqueBestUnderapproxSeq_pq_greedy (p := 1) (q := q) Nat.one_pos hq hq
    (one_dvd (q + 1)) hn

/-- Kellogg–Curtiss–Takenouchi–Soundararajan theorem: for every `n ≥ 1`, the first `n` terms of
Sylvester's sequence form the unique best `n`-term Egyptian underapproximation sequence of `1`. -/
theorem isUniqueBestUnderapproxSeq_one_sylvester {n : ℕ} (hn : 1 ≤ n) :
    IsUniqueBestUnderapproxSeq 1 (fun i : Fin n ↦ sylvesterSeq i.1) := by
  have h := isUniqueBestUnderapproxSeq_unit_frac (q := 1) Nat.one_pos hn
  have h1 : (1 / ((1 : ℕ) : ℝ)) = 1 := by norm_num
  have hseq : greedySeqFin n 1 = fun i : Fin n ↦ sylvesterSeq i.1 := by
    ext i; rw [greedySeqFin_apply, greedySeq_one_eq_sylvesterSeq]
  rwa [h1, hseq] at h

/-- Equivalent formulation of the Kellogg–Curtiss–Takenouchi–Soundararajan theorem: if
`x : Fin n → ℕ` (`n ≥ 1`) is an Egyptian underapproximation of `1` with reciprocal sum at least
that of the first `n` Sylvester numbers, then `x i = sylvesterSeq i.1` for all `i : Fin n`. -/
theorem sylvester_unique_best {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℕ} (hx : IsUnderapproxSeq 1 x)
    (hle : ∑ i : Fin n, (1 : ℝ) / (sylvesterSeq i.1 : ℝ) ≤ ∑ i : Fin n, (1 : ℝ) / (x i : ℝ)) :
    ∀ i : Fin n, x i = sylvesterSeq i.1 :=
  congr_fun (((isUniqueBestUnderapproxSeq_iff_forall_imp_eq hn ⟨zero_lt_one, le_rfl⟩).mp
    (isUniqueBestUnderapproxSeq_one_sylvester hn)).2 x ((mem_underapproxSet_iff).mpr hx) hle)

/-! ### Section 5 counterexamples and Problem 1 remarks -/

private lemma nat_mul_lt_of_div_lt_inv (a b : ℕ) {y : ℕ} (hb : 0 < b) (hy : 0 < y)
    (h : (a : ℝ) / b < 1 / (y : ℝ)) : y * a < b := by
  have h1 := (div_lt_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hy)).mp h
  exact Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)

private lemma nat_lt_mul_of_inv_lt_div (a b : ℕ) {y : ℕ} (hb : 0 < b) (hy : 0 < y)
    (h : 1 / (y : ℝ) < (a : ℝ) / b) : b < y * a := by
  have h1 := (div_lt_div_iff₀ (Nat.cast_pos.mpr hy) (Nat.cast_pos.mpr hb)).mp h
  exact Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)

private lemma nat_mul_le_of_div_le_inv (a b : ℕ) {y : ℕ} (hb : 0 < b) (hy : 0 < y)
    (h : (a : ℝ) / b ≤ 1 / (y : ℝ)) : y * a ≤ b := by
  have h1 := (div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hy)).mp h
  exact Nat.cast_le (α := ℝ).mp (by push_cast; linarith)

private lemma best_two_thirty {θ : ℝ} (hθ : θ ∈ Set.Ioc ((8 : ℝ) / 15) (31 / 58))
    {x : Fin 2 → ℕ} (hx : x ∈ underapproxSet 2 θ) :
    ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ) ≤ 8 / 15 := by
  by_contra! hgt
  have hx_seq := mem_underapproxSet_iff.mp hx
  have hx_lt : (1 : ℝ) / (x 0 : ℝ) + 1 / (x 1 : ℝ) < 31 / 58 := by
    have hsum := hx_seq.sum_lt; rw [Fin.sum_univ_two] at hsum; linarith [hθ.2]
  have hx_gt : (8 : ℝ) / 15 < (1 : ℝ) / (x 0 : ℝ) + 1 / (x 1 : ℝ) := by
    rw [Fin.sum_univ_two] at hgt; exact hgt
  have hx0_ge2 : 2 ≤ x 0 := hx_seq.isEgyptianSeq.two_le 0
  have hx0_lt4 : x 0 < 4 := by
    by_contra! h
    have h4 (i : Fin 2) : (1 : ℝ) / (x i : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast le_trans h (hx_seq.isEgyptianSeq.monotone (Fin.zero_le i)))
    linarith [h4 0, h4 1]
  have hx1_pos : 0 < x 1 := hx_seq.isEgyptianSeq.pos 1
  interval_cases h0 : x 0
  · have h1 := nat_mul_lt_of_div_lt_inv 1 30 (by decide) hx1_pos (by push_cast at hx_gt ⊢; linarith)
    have h2 := nat_lt_mul_of_inv_lt_div 1 29 (by decide) hx1_pos (by push_cast at hx_lt ⊢; linarith)
    omega
  · have h1 := nat_mul_lt_of_div_lt_inv 1 5 (by decide) hx1_pos (by push_cast at hx_gt ⊢; linarith)
    have h2 := nat_lt_mul_of_inv_lt_div 35 174 (by decide) hx1_pos
      (by push_cast at hx_lt ⊢; linarith)
    omega

/-- For every `θ ∈ (8/15, 31/58]`, `![2, 30]` is the `2`-term greedy underapproximation sequence
of `θ`, both `![2, 30]` and `![3, 5]` are best `2`-term underapproximations of `θ`, and hence the
best `2`-term underapproximation is not unique. -/
theorem two_thirty_greedy_and_nonunique {θ : ℝ} (hθ : θ ∈ Set.Ioc ((8 : ℝ) / 15) (31 / 58)) :
    IsGreedySeq θ ![2, 30] ∧ IsBestUnderapproxSeq θ ![2, 30] ∧
      IsBestUnderapproxSeq θ ![3, 5] ∧ ¬ IsUniqueBestUnderapproxSeq θ ![2, 30] := by
  have hθ01 : θ ∈ Set.Ioc 0 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hgreedy : IsGreedySeq θ ![2, 30] :=
    (isGreedySeq_fin_two_iff hθ01 (a₁ := 2) (a₂ := 30) (by decide) (by decide)).mpr
      ⟨by decide, by norm_num; linarith [hθ.1], by norm_num; linarith [hθ.2]⟩
  have hbest230 : IsBestUnderapproxSeq θ ![2, 30] :=
    (isBestUnderapproxSeq_iff_forall_le (n := 2) (by decide) hθ01).mpr
      ⟨(mem_underapproxSet_iff).mpr ((isUnderapproxSeq_fin_two_iff θ 2 30).mpr
        ⟨by decide, by decide, by norm_num; linarith [hθ.1]⟩),
        fun x hx ↦ (best_two_thirty hθ hx).trans_eq (by norm_num [Fin.sum_univ_two])⟩
  have hbest35 : IsBestUnderapproxSeq θ ![3, 5] :=
    (isBestUnderapproxSeq_iff_forall_le (n := 2) (by decide) hθ01).mpr
      ⟨(mem_underapproxSet_iff).mpr ((isUnderapproxSeq_fin_two_iff θ 3 5).mpr
        ⟨by decide, by decide, by norm_num; linarith [hθ.1]⟩),
        fun x hx ↦ (best_two_thirty hθ hx).trans_eq (by norm_num [Fin.sum_univ_two])⟩
  have hnonuniq : ¬ IsUniqueBestUnderapproxSeq θ ![2, 30] := fun huniq ↦ by
    have h0 := congr_fun (((isUniqueBestUnderapproxSeq_iff).mp huniq).2 ![3, 5] hbest35) 0
    norm_num at h0
  exact ⟨hgreedy, hbest230, hbest35, hnonuniq⟩

/-- For every `θ ∈ (20/51, 19/48]`, `![3, 17]` is the `2`-term greedy underapproximation sequence
of `θ`. -/
theorem three_seventeen_greedy_not_best {θ : ℝ} (hθ : θ ∈ Set.Ioc ((20 : ℝ) / 51) (19 / 48)) :
    IsGreedySeq θ ![3, 17] :=
  (isGreedySeq_fin_two_iff ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (a₁ := 3) (a₂ := 17)
    (by decide) (by decide)).mpr
      ⟨by decide, by norm_num; linarith [hθ.1], by norm_num; linarith [hθ.2]⟩

/-- For every `θ ∈ (11/28, 19/48]`, `![4, 7]` is the unique best `2`-term Egyptian
underapproximation sequence of `θ`. -/
theorem four_seven_unique_best {θ : ℝ} (hθ : θ ∈ Set.Ioc ((11 : ℝ) / 28) (19 / 48)) :
    IsUniqueBestUnderapproxSeq θ ![4, 7] := by
  have hθ01 : θ ∈ Set.Ioc 0 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine (isUniqueBestUnderapproxSeq_iff_forall_imp_eq (n := 2) (by decide) hθ01).mpr ⟨?_, ?_⟩
  · rw [mem_underapproxSet_iff, isUnderapproxSeq_fin_two_iff]
    exact ⟨by decide, by decide, by norm_num; linarith [hθ.1]⟩
  · intro x hx hle
    have hx_seq := mem_underapproxSet_iff.mp hx
    have hx_lt : (1 : ℝ) / (x 0 : ℝ) + 1 / (x 1 : ℝ) < 19 / 48 := by
      have hsum := hx_seq.sum_lt; rw [Fin.sum_univ_two] at hsum; linarith [hθ.2]
    have hx_ge : (11 : ℝ) / 28 ≤ (1 : ℝ) / (x 0 : ℝ) + 1 / (x 1 : ℝ) := by
      have hsum47 : ∑ i : Fin 2, (1 : ℝ) / ((![4, 7] i : ℕ) : ℝ) = 11 / 28 := by
        norm_num [Fin.sum_univ_two]
      rw [hsum47, Fin.sum_univ_two] at hle; exact hle
    have hx0_ge2 : 2 ≤ x 0 := hx_seq.isEgyptianSeq.two_le 0
    have hx0_lt6 : x 0 < 6 := by
      by_contra! h
      have h6 (i : Fin 2) : (1 : ℝ) / (x i : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast le_trans h (hx_seq.isEgyptianSeq.monotone (Fin.zero_le i)))
      linarith [h6 0, h6 1]
    have hx1_pos : 0 < x 1 := hx_seq.isEgyptianSeq.pos 1
    interval_cases h0 : x 0
    · linarith [one_div_pos.mpr (Nat.cast_pos (α := ℝ).mpr hx1_pos),
        show (1 : ℝ) / (2 : ℕ) = 1 / 2 by norm_num]
    · have h1 := nat_mul_le_of_div_le_inv 5 84 (by decide) hx1_pos
        (by push_cast at hx_ge ⊢; linarith)
      have h2 := nat_lt_mul_of_inv_lt_div 1 16 (by decide) hx1_pos
        (by push_cast at hx_lt ⊢; linarith)
      omega
    · have h1 := nat_mul_le_of_div_le_inv 1 7 (by decide) hx1_pos
        (by push_cast at hx_ge ⊢; linarith)
      have h2 := nat_lt_mul_of_inv_lt_div 7 48 (by decide) hx1_pos
        (by push_cast at hx_lt ⊢; linarith)
      have hx1_eq : x 1 = 7 := by omega
      ext i; fin_cases i <;> simp [h0, hx1_eq]
    · have h1 := nat_mul_le_of_div_le_inv 27 140 (by decide) hx1_pos
        (by push_cast at hx_ge ⊢; linarith)
      have h2 := nat_lt_mul_of_inv_lt_div 47 240 (by decide) hx1_pos
        (by push_cast at hx_lt ⊢; linarith)
      omega

/-- For every `θ ∈ (11/28, 19/48]`, `![3, 17]` is the `2`-term greedy underapproximation sequence
of `θ`, `![3, 17]` is not a best `2`-term underapproximation of `θ`, and `![4, 7]` is a best
`2`-term underapproximation of `θ`. -/
theorem three_seventeen_not_best_and_four_seven_best
    {θ : ℝ} (hθ : θ ∈ Set.Ioc ((11 : ℝ) / 28) (19 / 48)) :
    IsGreedySeq θ ![3, 17] ∧ ¬ IsBestUnderapproxSeq θ ![3, 17] ∧
      IsBestUnderapproxSeq θ ![4, 7] := by
  have hθ01 : θ ∈ Set.Ioc 0 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hbest47 := ((isUniqueBestUnderapproxSeq_iff).mp (four_seven_unique_best hθ)).1
  have hnot : ¬ IsBestUnderapproxSeq θ ![3, 17] := fun h317 ↦ by
    have hle := ((isBestUnderapproxSeq_iff_forall_le (n := 2) (by decide) hθ01).mp h317).2
      ![4, 7] ((isBestUnderapproxSeq_iff).mp hbest47).1
    norm_num [Fin.sum_univ_two] at hle
  exact ⟨three_seventeen_greedy_not_best ⟨by linarith [hθ.1], hθ.2⟩, hnot, hbest47⟩

/-- For every `θ ∈ (8/15, 31/58]`, the `2`-term greedy underapproximation sequence
`greedySeqFin 2 θ` is not uniquely best. -/
theorem not_isUniqueBest_greedySeqFin_two_of_mem
    {θ : ℝ} (hθ : θ ∈ Set.Ioc ((8 : ℝ) / 15) (31 / 58)) :
    ¬ IsUniqueBestUnderapproxSeq θ (greedySeqFin 2 θ) := by
  obtain ⟨hg, -, -, hnonuniq⟩ := two_thirty_greedy_and_nonunique hθ
  have heq : greedySeqFin 2 θ = ![2, 30] := by ext i; rw [greedySeqFin_apply, hg.apply i]
  rwa [heq]

/-- For every `θ ∈ (11/28, 19/48]`, the `2`-term greedy underapproximation sequence
`greedySeqFin 2 θ` is not a best `2`-term underapproximation sequence of `θ`. -/
theorem not_isBest_greedySeqFin_two_of_mem
    {θ : ℝ} (hθ : θ ∈ Set.Ioc ((11 : ℝ) / 28) (19 / 48)) :
    ¬ IsBestUnderapproxSeq θ (greedySeqFin 2 θ) := by
  obtain ⟨hg, hnot, -⟩ := three_seventeen_not_best_and_four_seven_best hθ
  have heq : greedySeqFin 2 θ = ![3, 17] := by ext i; rw [greedySeqFin_apply, hg.apply i]
  rwa [heq]

end Papers.arxiv_2202_00191
