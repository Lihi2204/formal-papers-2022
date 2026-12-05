module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tipaluck Krityakierne, Thotsaporn Aek
   Thanatipanonda, "Ansatz in a Nutshell: A comprehensive step-by-step guide to polynomial,
   $C$-finite, holonomic, and $C^2$-finite sequences", arXiv:2201.08035 (v1),
   https://arxiv.org/abs/2201.08035. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_08035.Holonomic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Closure Properties of Holonomic Sequences and D-Finite Series

This module formalizes the closure properties of holonomic (P-recursive) sequences and D-finite
power series from Subsection 2.3 (Item 5, `\label{hoclose}`, plus derivative/antiderivative
closure) of Krityakierne and Thanatipanonda (`arXiv:2201.08035v1`), proved in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2201_08035.IsHolonomicOfOrder.add`: addition closure (`r + s` order bound).
* `Papers.arxiv_2201_08035.IsHolonomicOfOrder.mul`: Hadamard product closure (`r * s` order
  bound).
* `Papers.arxiv_2201_08035.IsHolonomicOfOrderDeg.partialSum`,
  `Papers.arxiv_2201_08035.IsStrictHolonomicOfOrderDeg.partialSum`,
  `Papers.arxiv_2201_08035.IsHolonomicOfOrder.partialSum`: partial sum closure (`r + 1`
  order bound, preserved degree `k`).
* `Papers.arxiv_2201_08035.IsHolonomicOfOrder.linearSubseq`,
  `Papers.arxiv_2201_08035.IsHolonomicSeq.linearSubseq`: linear subsequence closure
  (`n ↦ a (m * n)`).
* `Papers.arxiv_2201_08035.exists_homog_ode_cauchyProd`,
  `Papers.arxiv_2201_08035.IsHolonomicSeq.cauchyProd`: Cauchy product closure (`r₁ * r₂` ODE
  order bound).
* `Papers.arxiv_2201_08035.IsHolonomicOfOrder.shift`,
  `Papers.arxiv_2201_08035.IsHolonomicOfOrder.derivSeq`,
  `Papers.arxiv_2201_08035.IsHolonomicSeq.derivSeq`,
  `Papers.arxiv_2201_08035.IsHolonomicOfOrder.antiderivSeq`,
  `Papers.arxiv_2201_08035.IsHolonomicSeq.antiderivSeq`: shift, formal derivative, and formal
  antiderivative closure.

## Source correspondence

* `ansatz.tex`, Subsection 2.3 (`\subsection{Holonomic}`,
  Item 5, `\label{hoclose}`, lines 1108–1316).
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2201_08035

/-! ### 1. Rational-matrix nullspace and finite-support helpers -/

/-- Helper to drop trailing zero entries from a bounded-degree family `Fin (N + 1) → M` until the
leading entry is nonzero. -/
private theorem exists_last_ne_zero_le {M : Type*} [Zero M]
    {P : ∀ N : ℕ, (Fin (N + 1) → M) → Prop}
    (hP : ∀ N c, c (Fin.last (N + 1)) = 0 → P (N + 1) c → P N fun i ↦ c i.castSucc) :
    ∀ {N : ℕ} {c : Fin (N + 1) → M}, c ≠ 0 → P N c →
      ∃ N' ≤ N, ∃ c' : Fin (N' + 1) → M, c' (Fin.last N') ≠ 0 ∧ P N' c'
  | 0, c, hc, h =>
    ⟨0, le_rfl, c, fun h0 ↦ hc (funext fun i ↦ by rwa [Fin.fin_one_eq_zero i]), h⟩
  | N + 1, c, hc, h => by
    by_cases hlast : c (Fin.last (N + 1)) = 0
    · obtain ⟨N', hN', c', hc', hP'⟩ := exists_last_ne_zero_le hP (N := N)
        (c := fun i ↦ c i.castSucc)
        (fun h0 ↦ hc (funext (Fin.lastCases hlast fun j ↦ congrFun h0 j))) (hP N c hlast h)
      exact ⟨N', hN'.trans (Nat.le_succ N), c', hc', hP'⟩
    · exact ⟨N + 1, le_rfl, c, hlast, h⟩

/-- Any `R + 1` polynomial-fraction rows `(u m j, D m)` (`j : Fin d`) with `D m ≠ 0` and `d ≤ R`
admit a nontrivial polynomial left-nullspace relation `P : Fin (R + 1) → K[X]` (`P ≠ 0`). -/
private theorem exists_poly_relation_of_fractions {K : Type*} [Field K] {R d : ℕ} (hd : d ≤ R)
    (u : Fin (R + 1) → Fin d → K[X]) (D : Fin (R + 1) → K[X]) (hD : ∀ m, D m ≠ 0) :
    ∃ P : Fin (R + 1) → K[X], P ≠ 0 ∧
      ∀ j : Fin d, ∑ m : Fin (R + 1), P m * (∏ l ∈ Finset.univ.erase m, D l) * u m j = 0 := by
  classical
  let hinj := IsFractionRing.injective K[X] (RatFunc K)
  have hD_map : ∀ m, algebraMap K[X] (RatFunc K) (D m) ≠ 0 :=
    fun m ↦ (hinj.ne_iff' (map_zero _)).mpr (hD m)
  let v : Fin (R + 1) → (Fin d → RatFunc K) :=
    fun m j ↦ algebraMap K[X] (RatFunc K) (u m j) / algebraMap K[X] (RatFunc K) (D m)
  have hnotli : ¬ LinearIndependent (RatFunc K) v := by
    intro hli
    have hcard := LinearIndependent.fintype_card_le_finrank hli
    simp only [Module.finrank_pi, Fintype.card_fin] at hcard
    omega
  obtain ⟨c, hc0, m₀, hcm₀⟩ := Fintype.not_linearIndependent_iff.mp hnotli
  let Q : Fin (R + 1) → K[X] :=
    fun m ↦ (∏ l ∈ Finset.univ.erase m, (c l).denom) * (c m).num
  let Cden : K[X] := ∏ l : Fin (R + 1), (c l).denom
  have hCden : Cden ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ RatFunc.denom_ne_zero (c l)
  have hQ_map : ∀ m : Fin (R + 1),
      algebraMap K[X] (RatFunc K) (Q m) = algebraMap K[X] (RatFunc K) Cden * c m := by
    intro m
    have hCm : Cden = (∏ l ∈ Finset.univ.erase m, (c l).denom) * (c m).denom := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun l ↦ (c l).denom) (Finset.mem_univ m)]
    have hden_ne : algebraMap K[X] (RatFunc K) (c m).denom ≠ 0 :=
      (hinj.ne_iff' (map_zero _)).mpr (RatFunc.denom_ne_zero (c m))
    rw [hCm, map_mul, map_mul, mul_assoc]; congr 1
    calc algebraMap K[X] (RatFunc K) (c m).num
        = algebraMap K[X] (RatFunc K) (c m).denom *
            (algebraMap K[X] (RatFunc K) (c m).num /
              algebraMap K[X] (RatFunc K) (c m).denom) := (mul_div_cancel₀ _ hden_ne).symm
      _ = algebraMap K[X] (RatFunc K) (c m).denom * c m := by rw [RatFunc.num_div_denom]
  refine ⟨Q, fun hQ0 ↦ hcm₀ ?_, fun j ↦ ?_⟩
  · have h0 := congrArg (algebraMap K[X] (RatFunc K)) (congrFun hQ0 m₀)
    rw [hQ_map m₀, Pi.zero_apply, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left ((hinj.ne_iff' (map_zero _)).mpr hCden)
  · apply hinj
    rw [map_zero, map_sum]
    let Dprod : K[X] := ∏ l : Fin (R + 1), D l
    have hstep : ∀ m : Fin (R + 1),
        algebraMap K[X] (RatFunc K) (Q m * (∏ l ∈ Finset.univ.erase m, D l) * u m j) =
          algebraMap K[X] (RatFunc K) Cden * algebraMap K[X] (RatFunc K) Dprod *
            (c m * v m j) := by
      intro m
      have hDm : Dprod = (∏ l ∈ Finset.univ.erase m, D l) * D m := by
        rw [mul_comm, Finset.mul_prod_erase Finset.univ D (Finset.mem_univ m)]
      rw [map_mul, map_mul, hQ_map m, hDm, map_mul]
      have hd_ne := hD_map m
      dsimp only [v]
      field_simp [hd_ne]
    simp_rw [hstep, ← Finset.mul_sum]
    have hcj : ∑ m : Fin (R + 1), c m * v m j = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc0 j
    rw [hcj, mul_zero]

/-- Repeated recurrence substitution in polynomial-fraction form: if `p_r ≠ 0` and
`∑ i, p_i(n) a_{n + i} = 0` for all `n`, then for every `r ≥ 1` and shift `k : ℕ` there exist
polynomial numerators `u : Fin r → K[X]` and a nonzero denominator `D : K[X]` such that
`D(n) a_{n + k} = ∑ j : Fin r, u_j(n) a_{n + j}` for every `n : ℕ`. -/
private theorem exists_shift_fraction_rep {K : Type*} [CommRing K] [IsDomain K]
    {r : ℕ} (hr : 1 ≤ r) {p : Fin (r + 1) → K[X]} (hp0 : p (Fin.last r) ≠ 0) {a : ℕ → K}
    (hrec : ∀ n : ℕ, ∑ i : Fin (r + 1), (p i).eval (n : K) * a (n + i) = 0) :
    ∀ k : ℕ, ∃ (u : Fin r → K[X]) (D : K[X]), D ≠ 0 ∧
      ∀ n : ℕ, D.eval (n : K) * a (n + k) = ∑ j : Fin r, (u j).eval (n : K) * a (n + j)
  | 0 => by
    classical
    let j0 : Fin r := ⟨0, hr⟩
    refine ⟨fun j ↦ if j = j0 then 1 else 0, 1, one_ne_zero, fun n ↦ ?_⟩
    rw [Finset.sum_eq_single j0 (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp [j0]
  | k + 1 => by
    classical
    obtain ⟨u, D, hD0, hu⟩ := exists_shift_fraction_rep hr hp0 hrec k
    let jlast : Fin r := ⟨r - 1, by omega⟩
    let D' : K[X] := Polynomial.taylor 1 D * p (Fin.last r)
    have hD'0 : D' ≠ 0 := mul_ne_zero
      (fun h0 ↦ hD0 (by
        have h1 := congrArg (Polynomial.taylor (-1 : K)) h0
        simpa [Polynomial.taylor_taylor] using h1))
      hp0
    let u' : Fin r → K[X] := fun i ↦
      (if hi : (i : ℕ) = 0 then 0
        else Polynomial.taylor 1 (u ⟨(i : ℕ) - 1, by omega⟩) * p (Fin.last r)) -
      Polynomial.taylor 1 (u jlast) * p i.castSucc
    refine ⟨u', D', hD'0, fun n ↦ ?_⟩
    have hu1 := hu (n + 1)
    have hcast1 : ((n + 1 : ℕ) : K) = (n : K) + 1 := by push_cast; ring
    have hD_ev : (Polynomial.taylor 1 D).eval (n : K) = D.eval ((n + 1 : ℕ) : K) := by
      rw [Polynomial.taylor_eval, hcast1]
    have hpr_rel : (p (Fin.last r)).eval (n : K) * a (n + r) =
        -∑ i : Fin r, (p i.castSucc).eval (n : K) * a (n + i) := by
      have h := hrec n
      rw [Fin.sum_univ_castSucc, Fin.val_last] at h
      exact eq_neg_of_add_eq_zero_right (by simpa [Fin.val_castSucc] using h)
    calc D'.eval (n : K) * a (n + (k + 1))
        = (p (Fin.last r)).eval (n : K) * (D.eval ((n + 1 : ℕ) : K) * a (n + 1 + k)) := by
          simp only [D', Polynomial.eval_mul, hD_ev, show n + (k + 1) = n + 1 + k by omega]
          ring
      _ = (p (Fin.last r)).eval (n : K) *
            ∑ j : Fin r, (u j).eval ((n + 1 : ℕ) : K) * a (n + 1 + j) := by rw [hu1]
      _ = ∑ i : Fin r, (u' i).eval (n : K) * a (n + i) := by
          obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, show n + 1 + r' = n + (r' + 1) by omega]
          rw [mul_add, Finset.mul_sum,
            show (p (Fin.last (r' + 1))).eval (n : K) *
              ((u (Fin.last r')).eval ((n + 1 : ℕ) : K) * a (n + (r' + 1))) =
              (u (Fin.last r')).eval ((n + 1 : ℕ) : K) *
                ((p (Fin.last (r' + 1))).eval (n : K) * a (n + (r' + 1))) by ring,
            hpr_rel, mul_neg, Finset.mul_sum]
          have hshift_sum : ∑ x : Fin r',
              (p (Fin.last (r' + 1))).eval (n : K) *
                ((u x.castSucc).eval ((n + 1 : ℕ) : K) * a (n + 1 + x.castSucc)) =
              ∑ i : Fin (r' + 1),
                (if hi : (i : ℕ) = 0 then (0 : K[X])
                  else Polynomial.taylor 1 (u ⟨(i : ℕ) - 1, by omega⟩) *
                    p (Fin.last (r' + 1))).eval (n : K) * a (n + i) := by
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, ↓reduceDIte, Polynomial.eval_zero, zero_mul, zero_add,
              Fin.val_succ, Nat.succ_ne_zero, Polynomial.eval_mul, Polynomial.taylor_eval]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hx : (⟨(x : ℕ) + 1 - 1, by omega⟩ : Fin (r' + 1)) = x.castSucc := by
              ext; simp
            rw [hx, Fin.val_castSucc, hcast1, show n + ((x : ℕ) + 1) = n + 1 + x by omega]
            ring
          rw [hshift_sum]
          have hjlast : jlast = Fin.last r' := by ext; simp [jlast]
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [u', hjlast, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.taylor_eval,
            hcast1]
          ring

/-- An order-`0` holonomic sequence over an integral domain in characteristic zero has finite
support on `ℕ`. -/
private theorem finite_support_of_order_zero {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {a : ℕ → K} (ha : IsHolonomicOfOrder 0 a) : (Function.support a).Finite := by
  obtain ⟨k, r', hr'0, p, hp0, -, hrec⟩ := ha
  obtain rfl : r' = 0 := Nat.eq_zero_of_le_zero hr'0
  obtain ⟨N₀, hN₀⟩ := exists_nat_root_threshold hp0
  refine (Set.finite_lt_nat N₀).subset fun n hn ↦ ?_
  by_contra hge
  have hn_ge : n ≥ N₀ := by
    change ¬ n < N₀ at hge
    omega
  have h0 := hrec n
  rw [Fin.sum_univ_one] at h0
  simp only [Fin.val_zero, add_zero] at h0
  have hlast : (0 : Fin 1) = Fin.last 0 := rfl
  rw [hlast] at h0
  exact hn ((mul_eq_zero.mp h0).resolve_left (hN₀ n hn_ge))

/-- Any finitely supported sequence `a : ℕ → K` is holonomic of order `0` via the polynomial
`∏_{m ∈ S} (X - m)` vanishing on its support `S`. -/
private theorem isHolonomicOfOrder_zero_of_finite_support {K : Type*} [CommRing K] [Nontrivial K]
    {a : ℕ → K} (hfin : (Function.support a).Finite) : IsHolonomicOfOrder 0 a := by
  classical
  let S := hfin.toFinset
  let P : K[X] := ∏ m ∈ S, (Polynomial.X - Polynomial.C (m : K))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun m _ ↦ Polynomial.monic_X_sub_C _
  refine ⟨P.natDegree, 0, le_rfl, ![P], ?_, ?_, ?_⟩
  · simpa using hP_monic.ne_zero
  · intro i
    rw [Fin.fin_one_eq_zero i]
    simp
  · intro n
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Matrix.cons_val_zero, add_zero]
    by_cases hn : a n = 0
    · simp [hn]
    · have hmem : n ∈ S := hfin.mem_toFinset.mpr hn
      have hev : P.eval (n : K) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hmem (by simp)
      simp [hev]

/-- Adding a finitely supported sequence `a` to a sequence `b` satisfying `IsHolonomicOfOrder s b`
preserves `IsHolonomicOfOrder s` without increasing the order bound. -/
private theorem isHolonomicOfOrder_add_of_finite_support {K : Type*} [CommRing K] [IsDomain K]
    {s : ℕ} {a b : ℕ → K} (hfin : (Function.support a).Finite) (hb : IsHolonomicOfOrder s b) :
    IsHolonomicOfOrder s (fun n ↦ a n + b n) := by
  classical
  obtain ⟨kb, s', hs', q, hq0, hqdeg, hqrec⟩ := hb
  let S := hfin.toFinset
  let W : K[X] := ∏ m ∈ S, ∏ i : Fin (s' + 1),
    (Polynomial.X + Polynomial.C ((i : ℕ) : K) - Polynomial.C (m : K))
  have hW_ne : W ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hmon : (Polynomial.X + Polynomial.C ((i : ℕ) : K) - Polynomial.C (m : K)).Monic := by
      rw [sub_eq_add_neg, add_assoc, ← Polynomial.C_neg, ← Polynomial.C_add]
      exact Polynomial.monic_X_add_C _
    exact hmon.ne_zero
  let q' : Fin (s' + 1) → K[X] := fun i ↦ W * q i
  refine ⟨W.natDegree + kb, s', hs', q', mul_ne_zero hW_ne hq0, fun i ↦ ?_, fun n ↦ ?_⟩
  · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add le_rfl (hqdeg i))
  · by_cases hall : ∀ i : Fin (s' + 1), a (n + i) = 0
    · simp only [q', Polynomial.eval_mul, mul_assoc, ← Finset.mul_sum]
      have hsum_eq : ∑ i : Fin (s' + 1), (q i).eval (n : K) * (a (n + i) + b (n + i)) =
          ∑ i : Fin (s' + 1), (q i).eval (n : K) * b (n + i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hall i, zero_add]
      rw [hsum_eq, hqrec n, mul_zero]
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hmem : n + (i₀ : ℕ) ∈ S := hfin.mem_toFinset.mpr hi₀
      have hWev : W.eval (n : K) = 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero hmem ?_
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [Nat.cast_add]
      simp [q', hWev]

/-- Master rational-matrix elimination lemma for holonomic sequence closure. -/
private theorem isHolonomicOfOrder_of_fraction_basis {K : Type*} [Field K] [CharZero K]
    {R d : ℕ} (hd : d ≤ R) {c : ℕ → K} (B : ℕ → Fin d → K)
    (u : Fin (R + 1) → Fin d → K[X]) (D : Fin (R + 1) → K[X]) (hD : ∀ m, D m ≠ 0)
    (hrep : ∀ (m : Fin (R + 1)) (n : ℕ),
      (D m).eval (n : K) * c (n + m) = ∑ j : Fin d, (u m j).eval (n : K) * B n j) :
    IsHolonomicOfOrder R c := by
  classical
  obtain ⟨P, hP0, hPrel⟩ := exists_poly_relation_of_fractions hd u D hD
  let Dprod : K[X] := ∏ l : Fin (R + 1), D l
  have hDprod0 : Dprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ hD l
  let Sroots := Dprod.roots.toFinset.preimage (Nat.cast : ℕ → K) (Nat.cast_injective (R := K)).injOn
  let W : K[X] := ∏ z ∈ Sroots, (Polynomial.X - Polynomial.C (z : K))
  have hW0 : W ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  let Pfin : Fin (R + 1) → K[X] := fun m ↦ W * P m
  have hPfin0 : Pfin ≠ 0 := by
    obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hP0
    exact fun h0 ↦ mul_ne_zero hW0 hm₀ (congrFun h0 m₀)
  have hPfin_rec : ∀ n : ℕ, ∑ m : Fin (R + 1), (Pfin m).eval (n : K) * c (n + m) = 0 := by
    intro n
    by_cases hDn : Dprod.eval (n : K) = 0
    · have hn_mem : n ∈ Sroots := by
        rw [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hDprod0]
        exact hDn
      have hWn : W.eval (n : K) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hn_mem (by simp)
      simp [Pfin, hWn]
    · simp only [Pfin, Polynomial.eval_mul, mul_assoc, ← Finset.mul_sum]
      suffices hsum : ∑ m : Fin (R + 1), (P m).eval (n : K) * c (n + m) = 0 by
        rw [hsum, mul_zero]
      apply mul_left_cancel₀ hDn
      rw [mul_zero, Finset.mul_sum]
      have hterm : ∀ m : Fin (R + 1),
          Dprod.eval (n : K) * ((P m).eval (n : K) * c (n + m)) =
            ∑ j : Fin d,
              (P m * (∏ l ∈ Finset.univ.erase m, D l) * u m j).eval (n : K) * B n j := by
        intro m
        have hDm : Dprod = (∏ l ∈ Finset.univ.erase m, D l) * D m := by
          rw [mul_comm, Finset.mul_prod_erase Finset.univ D (Finset.mem_univ m)]
        calc Dprod.eval (n : K) * ((P m).eval (n : K) * c (n + m))
            = (P m).eval (n : K) * (∏ l ∈ Finset.univ.erase m, D l).eval (n : K) *
                ((D m).eval (n : K) * c (n + m)) := by
              conv_lhs => rw [hDm, Polynomial.eval_mul]
              ring
          _ = ∑ j : Fin d,
                (P m * (∏ l ∈ Finset.univ.erase m, D l) * u m j).eval (n : K) * B n j := by
              rw [hrep m n, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [Polynomial.eval_mul]; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_mul, ← Polynomial.eval_finsetSum, hPrel j, Polynomial.eval_zero, zero_mul]
  let degB := Finset.univ.sup fun m ↦ (Pfin m).natDegree
  obtain ⟨R', hR', P', hP'0, hP'deg, hP'rec⟩ := exists_last_ne_zero_le
    (P := fun M (g : Fin (M + 1) → K[X]) ↦ (∀ t, (g t).natDegree ≤ degB) ∧
      ∀ N : ℕ, ∑ t : Fin (M + 1), (g t).eval (N : K) * c (N + t) = 0)
    (fun M g hlast ⟨hd', hr'⟩ ↦ ⟨fun i ↦ hd' i.castSucc,
      fun N ↦ by simpa [Fin.sum_univ_castSucc, hlast] using hr' N⟩)
    hPfin0 ⟨fun m ↦ Finset.le_sup (f := fun l ↦ (Pfin l).natDegree) (Finset.mem_univ m), hPfin_rec⟩
  exact ⟨degB, R', hR', P', hP'0, hP'deg, hP'rec⟩

/-! ### 2. Addition, Hadamard product, partial sum, and linear subsequence closure -/

/-- Closure of holonomic sequences under addition with quantitative order bound `r + s`. -/
theorem IsHolonomicOfOrder.add {K : Type*} [Field K] [CharZero K] {r s : ℕ} {a b : ℕ → K}
    (ha : IsHolonomicOfOrder r a) (hb : IsHolonomicOfOrder s b) :
    IsHolonomicOfOrder (r + s) (fun n ↦ a n + b n) := by
  classical
  obtain ⟨_, r', hr', p, hp0, -, hprec⟩ := ha
  obtain ⟨_, s', hs', q, hq0, -, hqrec⟩ := hb
  have ha' : IsHolonomicOfOrder r' a :=
    ⟨Finset.univ.sup fun i ↦ (p i).natDegree, r', le_rfl, p, hp0,
      fun i ↦ Finset.le_sup (f := fun j ↦ (p j).natDegree) (Finset.mem_univ i), hprec⟩
  have hb' : IsHolonomicOfOrder s' b :=
    ⟨Finset.univ.sup fun i ↦ (q i).natDegree, s', le_rfl, q, hq0,
      fun i ↦ Finset.le_sup (f := fun j ↦ (q j).natDegree) (Finset.mem_univ i), hqrec⟩
  suffices hsub : IsHolonomicOfOrder (r' + s') (fun n ↦ a n + b n) from
    hsub.mono (Nat.add_le_add hr' hs')
  by_cases hr0 : r' = 0
  · subst hr0
    simpa using isHolonomicOfOrder_add_of_finite_support (finite_support_of_order_zero ha') hb'
  · by_cases hs0 : s' = 0
    · subst hs0
      have hcomm : (fun n ↦ a n + b n) = (fun n ↦ b n + a n) := funext fun _ ↦ add_comm _ _
      rw [hcomm, Nat.add_zero]
      exact isHolonomicOfOrder_add_of_finite_support (finite_support_of_order_zero hb') ha'
    · choose ua Da hDa hua using exists_shift_fraction_rep (Nat.pos_of_ne_zero hr0) hp0 hprec
      choose ub Db hDb hub using exists_shift_fraction_rep (Nat.pos_of_ne_zero hs0) hq0 hqrec
      refine isHolonomicOfOrder_of_fraction_basis le_rfl
        (fun n ↦ Fin.addCases (fun i : Fin r' ↦ a (n + i)) (fun j : Fin s' ↦ b (n + j)))
        (fun m ↦ Fin.addCases (fun i : Fin r' ↦ ua m i * Db m) (fun j : Fin s' ↦ Da m * ub m j))
        (fun m ↦ Da m * Db m) (fun m ↦ mul_ne_zero (hDa m) (hDb m)) fun m n ↦ ?_
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, Polynomial.eval_mul]
      calc ((Da m).eval (n : K) * (Db m).eval (n : K)) * (a (n + m) + b (n + m))
          = (Db m).eval (n : K) * ((Da m).eval (n : K) * a (n + m)) +
              (Da m).eval (n : K) * ((Db m).eval (n : K) * b (n + m)) := by ring
        _ = _ := by
            rw [hua m n, hub m n, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Closure of holonomic sequences under term-wise (Hadamard) multiplication with quantitative
order bound `r * s`. -/
theorem IsHolonomicOfOrder.mul {K : Type*} [Field K] [CharZero K] {r s : ℕ} {a b : ℕ → K}
    (ha : IsHolonomicOfOrder r a) (hb : IsHolonomicOfOrder s b) :
    IsHolonomicOfOrder (r * s) (fun n ↦ a n * b n) := by
  classical
  obtain ⟨_, r', hr', p, hp0, -, hprec⟩ := ha
  obtain ⟨_, s', hs', q, hq0, -, hqrec⟩ := hb
  have ha' : IsHolonomicOfOrder r' a :=
    ⟨Finset.univ.sup fun i ↦ (p i).natDegree, r', le_rfl, p, hp0,
      fun i ↦ Finset.le_sup (f := fun j ↦ (p j).natDegree) (Finset.mem_univ i), hprec⟩
  have hb' : IsHolonomicOfOrder s' b :=
    ⟨Finset.univ.sup fun i ↦ (q i).natDegree, s', le_rfl, q, hq0,
      fun i ↦ Finset.le_sup (f := fun j ↦ (q j).natDegree) (Finset.mem_univ i), hqrec⟩
  suffices hsub : IsHolonomicOfOrder (r' * s') (fun n ↦ a n * b n) from
    hsub.mono (Nat.mul_le_mul hr' hs')
  by_cases hr0 : r' = 0
  · subst hr0
    rw [Nat.zero_mul]
    exact isHolonomicOfOrder_zero_of_finite_support
      ((finite_support_of_order_zero ha').subset fun n hn han ↦ hn (by simp [han]))
  · by_cases hs0 : s' = 0
    · subst hs0
      rw [Nat.mul_zero]
      exact isHolonomicOfOrder_zero_of_finite_support
        ((finite_support_of_order_zero hb').subset fun n hn hbn ↦ hn (by simp [hbn]))
    · choose ua Da hDa hua using exists_shift_fraction_rep (Nat.pos_of_ne_zero hr0) hp0 hprec
      choose ub Db hDb hub using exists_shift_fraction_rep (Nat.pos_of_ne_zero hs0) hq0 hqrec
      let e : Fin (r' * s') ≃ Fin r' × Fin s' := finProdFinEquiv.symm
      refine isHolonomicOfOrder_of_fraction_basis le_rfl
        (fun n idx ↦ a (n + (e idx).1) * b (n + (e idx).2))
        (fun m idx ↦ ua m (e idx).1 * ub m (e idx).2)
        (fun m ↦ Da m * Db m) (fun m ↦ mul_ne_zero (hDa m) (hDb m)) fun m n ↦ ?_
      calc (Da m * Db m).eval (n : K) * (a (n + m) * b (n + m))
          = ((Da m).eval (n : K) * a (n + m)) * ((Db m).eval (n : K) * b (n + m)) := by
            simp only [Polynomial.eval_mul]; ring
        _ = _ := by
            rw [hua m n, hub m n, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
            refine Finset.sum_equiv e.symm (by simp) fun ij _ ↦ ?_
            simp only [Equiv.apply_symm_apply, Polynomial.eval_mul]; ring

/-- Closure of `IsHolonomicOfOrderDeg` under partial sums `n ↦ ∑ i ∈ Finset.range (n + 1), a i`,
increasing the order by `1` and preserving the polynomial degree bound `k`. -/
theorem IsHolonomicOfOrderDeg.partialSum {K : Type*} [CommRing K] {r k : ℕ} {a : ℕ → K}
    (ha : IsHolonomicOfOrderDeg r k a) :
    IsHolonomicOfOrderDeg (r + 1) k (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i) := by
  obtain ⟨r', hr', p, hp0, hdeg, hrec⟩ := ha
  let p₁ : Fin (r' + 1) → K[X] := fun i ↦ Polynomial.taylor 1 (p i)
  let q : Fin (r' + 2) → K[X] :=
    fun j ↦ Fin.cons (α := fun _ ↦ K[X]) 0 p₁ j - Fin.snoc (α := fun _ ↦ K[X]) p₁ 0 j
  refine ⟨r' + 1, Nat.add_le_add_right hr' 1, q, ?_, ?_, ?_⟩
  · have hlast : Fin.last (r' + 1) = (Fin.last r').succ := rfl
    simp only [q, Fin.snoc_last, sub_zero]
    rw [hlast, Fin.cons_succ]
    intro h0
    apply hp0
    have h1 := congrArg (Polynomial.taylor (-1 : K)) h0
    simpa [p₁, Polynomial.taylor_taylor] using h1
  · intro j
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · induction j using Fin.cases with
      | zero => simp
      | succ i => simp [p₁, Polynomial.natDegree_taylor, hdeg i]
    · induction j using Fin.lastCases with
      | last => simp
      | cast i => simp [p₁, Polynomial.natDegree_taylor, hdeg i]
  · intro n
    let c : ℕ → K := fun m ↦ ∑ l ∈ Finset.range (m + 1), a l
    change ∑ j : Fin (r' + 2), (q j).eval (n : K) * c (n + j) = 0
    simp_rw [q, Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib]
    have hs1 : ∑ x : Fin (r' + 2),
        (Fin.cons (α := fun _ ↦ K[X]) 0 p₁ x).eval (n : K) * c (n + x) =
        ∑ i : Fin (r' + 1), (p₁ i).eval (n : K) * c (n + i + 1) := by
      rw [Fin.sum_univ_succ]; simp [add_assoc]
    have hs2 : ∑ x : Fin (r' + 2),
        (Fin.snoc (α := fun _ ↦ K[X]) p₁ 0 x).eval (n : K) * c (n + x) =
        ∑ i : Fin (r' + 1), (p₁ i).eval (n : K) * c (n + i) := by
      rw [Fin.sum_univ_castSucc]; simp
    rw [hs1, hs2, ← Finset.sum_sub_distrib]
    have hdiff : ∑ i : Fin (r' + 1),
        ((p₁ i).eval (n : K) * c (n + i + 1) - (p₁ i).eval (n : K) * c (n + i)) =
        ∑ i : Fin (r' + 1), (p i).eval ((n + 1 : ℕ) : K) * a (n + 1 + i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_sub]
      have hc : c (n + i + 1) - c (n + i) = a (n + 1 + i) := by
        simp only [c, Finset.sum_range_succ, add_sub_cancel_left]; congr 1; omega
      have hp₁ : (p₁ i).eval (n : K) = (p i).eval ((n + 1 : ℕ) : K) := by
        simp only [p₁, Polynomial.taylor_eval, Nat.cast_add, Nat.cast_one]
      rw [hc, hp₁]
    rw [hdiff]
    exact hrec (n + 1)

/-- Strict holonomic recurrences are also directly preserved under partial sums with order `r + 1`
and unchanged degree bound `k`. -/
theorem IsStrictHolonomicOfOrderDeg.partialSum {K : Type*} [CommRing K] {r k : ℕ} {a : ℕ → K}
    (ha : IsStrictHolonomicOfOrderDeg r k a) :
    IsStrictHolonomicOfOrderDeg (r + 1) k (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i) := by
  obtain ⟨r', hr', p, hp0, hdeg, hrec⟩ := ha
  let p₁ : Fin (r' + 1) → K[X] := fun i ↦ Polynomial.taylor 1 (p i)
  let q : Fin (r' + 2) → K[X] :=
    fun j ↦ Fin.cons (α := fun _ ↦ K[X]) 0 p₁ j - Fin.snoc (α := fun _ ↦ K[X]) p₁ 0 j
  refine ⟨r' + 1, Nat.add_le_add_right hr' 1, q, ?_, ?_, ?_⟩
  · intro n
    have hlast : Fin.last (r' + 1) = (Fin.last r').succ := rfl
    simp only [q, Fin.snoc_last, sub_zero]
    rw [hlast, Fin.cons_succ]
    simpa [p₁, Polynomial.taylor_eval, Nat.cast_add, Nat.cast_one] using hp0 (n + 1)
  · intro j
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · induction j using Fin.cases with
      | zero => simp
      | succ i => simp [p₁, Polynomial.natDegree_taylor, hdeg i]
    · induction j using Fin.lastCases with
      | last => simp
      | cast i => simp [p₁, Polynomial.natDegree_taylor, hdeg i]
  · intro n
    let c : ℕ → K := fun m ↦ ∑ l ∈ Finset.range (m + 1), a l
    change ∑ j : Fin (r' + 2), (q j).eval (n : K) * c (n + j) = 0
    simp_rw [q, Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib]
    have hs1 : ∑ x : Fin (r' + 2),
        (Fin.cons (α := fun _ ↦ K[X]) 0 p₁ x).eval (n : K) * c (n + x) =
        ∑ i : Fin (r' + 1), (p₁ i).eval (n : K) * c (n + i + 1) := by
      rw [Fin.sum_univ_succ]; simp [add_assoc]
    have hs2 : ∑ x : Fin (r' + 2),
        (Fin.snoc (α := fun _ ↦ K[X]) p₁ 0 x).eval (n : K) * c (n + x) =
        ∑ i : Fin (r' + 1), (p₁ i).eval (n : K) * c (n + i) := by
      rw [Fin.sum_univ_castSucc]; simp
    rw [hs1, hs2, ← Finset.sum_sub_distrib]
    have hdiff : ∑ i : Fin (r' + 1),
        ((p₁ i).eval (n : K) * c (n + i + 1) - (p₁ i).eval (n : K) * c (n + i)) =
        ∑ i : Fin (r' + 1), (p i).eval ((n + 1 : ℕ) : K) * a (n + 1 + i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_sub]
      have hc : c (n + i + 1) - c (n + i) = a (n + 1 + i) := by
        simp only [c, Finset.sum_range_succ, add_sub_cancel_left]; congr 1; omega
      have hp₁ : (p₁ i).eval (n : K) = (p i).eval ((n + 1 : ℕ) : K) := by
        simp only [p₁, Polynomial.taylor_eval, Nat.cast_add, Nat.cast_one]
      rw [hc, hp₁]
    rw [hdiff]
    exact hrec (n + 1)

/-- Closure of `IsHolonomicOfOrder` under partial sums with quantitative order bound `r + 1`. -/
theorem IsHolonomicOfOrder.partialSum {K : Type*} [CommRing K] {r : ℕ} {a : ℕ → K}
    (ha : IsHolonomicOfOrder r a) :
    IsHolonomicOfOrder (r + 1) (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i) :=
  let ⟨k, hk⟩ := ha; ⟨k, hk.partialSum⟩

/-- Closure of holonomic sequences under linear subsequences `n ↦ a (m * n)` (`m > 0`) with
preserved order bound `r`. -/
theorem IsHolonomicOfOrder.linearSubseq {K : Type*} [Field K] [CharZero K] {r : ℕ} {a : ℕ → K}
    (ha : IsHolonomicOfOrder r a) {m : ℕ} (hm : 0 < m) :
    IsHolonomicOfOrder r (fun n ↦ a (m * n)) := by
  classical
  obtain ⟨_, r', hr', p, hp0, -, hprec⟩ := ha
  have ha' : IsHolonomicOfOrder r' a :=
    ⟨Finset.univ.sup fun i ↦ (p i).natDegree, r', le_rfl, p, hp0,
      fun i ↦ Finset.le_sup (f := fun j ↦ (p j).natDegree) (Finset.mem_univ i), hprec⟩
  suffices hsub : IsHolonomicOfOrder r' (fun n ↦ a (m * n)) from hsub.mono hr'
  by_cases hr0 : r' = 0
  · subst hr0
    exact isHolonomicOfOrder_zero_of_finite_support ((finite_support_of_order_zero ha').preimage
      fun x _ y _ hxy ↦ Nat.eq_of_mul_eq_mul_left hm hxy)
  · choose ua Da hDa hua using exists_shift_fraction_rep (Nat.pos_of_ne_zero hr0) hp0 hprec
    let scaleX : K[X] := Polynomial.C (m : K) * Polynomial.X
    have hcomp_ne : ∀ {Q : K[X]}, Q ≠ 0 → Q.comp scaleX ≠ 0 := by
      intro Q hQ h0
      obtain ⟨N₀, hN₀⟩ := exists_nat_root_threshold hQ
      have hev := congrArg (Polynomial.eval (N₀ : K)) h0
      simp only [scaleX, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_zero, ← Nat.cast_mul] at hev
      exact hN₀ (m * N₀) (Nat.le_mul_of_pos_left N₀ hm) hev
    refine isHolonomicOfOrder_of_fraction_basis le_rfl
      (fun n j ↦ a (m * n + j))
      (fun s j ↦ (ua (m * s) j).comp scaleX)
      (fun s ↦ (Da (m * s)).comp scaleX)
      (fun s ↦ hcomp_ne (hDa (m * s))) fun s n ↦ ?_
    have h1 := hua (m * s) (m * n)
    simp only [scaleX, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, ← Nat.cast_mul, show m * (n + (s : ℕ)) = m * n + m * s by ring]
    exact h1

/-- Linear subsequence closure for arbitrary `m : ℕ`. -/
theorem IsHolonomicSeq.linearSubseq {K : Type*} [Field K] [CharZero K] {a : ℕ → K}
    (ha : IsHolonomicSeq a) (m : ℕ) : IsHolonomicSeq (fun n ↦ a (m * n)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, 0, 1, le_rfl, ![-1, 1], by simp, fun i ↦ ?_, fun n ↦ ?_⟩
    · fin_cases i <;> simp
    · simp [Fin.sum_univ_two]
  · obtain ⟨r, k, hk⟩ := ha
    exact (hk.isHolonomicOfOrder.linearSubseq hm).isHolonomicSeq

/-! ### 3. Cauchy product, derivative, and antiderivative closure -/

/-- Repeated ODE derivative reduction in polynomial-fraction form: if `q_r ≠ 0` and
`∑ i, q_i • A^{(i)} = 0` with `r ≥ 1`, then for every order `m : ℕ` there exist polynomials
`u : Fin r → K[X]` and `D ≠ 0` such that `D • A^{(m)} = ∑ i : Fin r, u_i • A^{(i)}`. -/
private theorem exists_deriv_fraction_rep {K : Type*} [CommRing K] [IsDomain K]
    {r : ℕ} (hr : 1 ≤ r) {q : Fin (r + 1) → K[X]} (hq0 : q (Fin.last r) ≠ 0) {A : K⟦X⟧}
    (hode : ∑ i : Fin (r + 1), q i • (PowerSeries.derivative (R := K))^[i] A = 0) :
    ∀ m : ℕ, ∃ (u : Fin r → K[X]) (D : K[X]), D ≠ 0 ∧
      D • (PowerSeries.derivative (R := K))^[m] A =
        ∑ i : Fin r, u i • (PowerSeries.derivative (R := K))^[i] A
  | 0 => by
    classical
    let i0 : Fin r := ⟨0, hr⟩
    refine ⟨fun i ↦ if i = i0 then 1 else 0, 1, one_ne_zero, ?_⟩
    rw [Finset.sum_eq_single i0 (fun i _ hi ↦ by simp [hi]) (by simp)]
    simp [i0]
  | m + 1 => by
    classical
    obtain ⟨u, D, hD0, hu⟩ := exists_deriv_fraction_rep hr hq0 hode m
    let D' : K[X] := q (Fin.last r) * D ^ 2
    have hD'0 : D' ≠ 0 := mul_ne_zero hq0 (pow_ne_zero 2 hD0)
    have hqr_rel : q (Fin.last r) • (PowerSeries.derivative (R := K))^[r] A =
        -∑ i : Fin r, q i.castSucc • (PowerSeries.derivative (R := K))^[i] A := by
      have h := hode
      rw [Fin.sum_univ_castSucc, Fin.val_last] at h
      exact eq_neg_of_add_eq_zero_right (by simpa [Fin.val_castSucc] using h)
    let ilast : Fin r := ⟨r - 1, by omega⟩
    let w : Fin r → K[X] := fun i ↦ Polynomial.derivative (u i) * D - Polynomial.derivative D * u i
    let u' : Fin r → K[X] := fun i ↦
      q (Fin.last r) * w i +
      (if hi : (i : ℕ) = 0 then 0 else q (Fin.last r) * (D * u ⟨(i : ℕ) - 1, by omega⟩)) -
      D * u ilast * q i.castSucc
    refine ⟨u', D', hD'0, ?_⟩
    have hd_hu := congrArg (PowerSeries.derivative (R := K)) hu
    rw [PowerSeries.derivative_polynomial_smul, map_sum] at hd_hu
    have hd_rhs : (D ^ 2) • PowerSeries.derivative (R := K)
          ((PowerSeries.derivative (R := K))^[m] A) =
        D • (∑ i : Fin r, PowerSeries.derivative (R := K)
          (u i • (PowerSeries.derivative (R := K))^[i] A)) -
        Polynomial.derivative D • (D • (PowerSeries.derivative (R := K))^[m] A) := by
      have h1 := congrArg (D • ·) hd_hu
      rw [smul_add, smul_comm D (Polynomial.derivative D), ← mul_smul D D, ← sq] at h1
      exact eq_sub_of_add_eq' h1
    rw [hu] at hd_rhs
    have hstep1 : (D ^ 2) • (PowerSeries.derivative (R := K))^[m + 1] A =
        ∑ i : Fin r, (w i • (PowerSeries.derivative (R := K))^[i] A +
          (D * u i) • (PowerSeries.derivative (R := K))^[i + 1] A) := by
      rw [Function.iterate_succ_apply', hd_rhs, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PowerSeries.derivative_polynomial_smul, Function.iterate_succ_apply', smul_add,
        ← mul_smul, ← mul_smul, ← mul_smul]
      simp only [w, sub_smul]
      rw [mul_comm D (Polynomial.derivative (u i)), add_sub_right_comm]
    calc D' • (PowerSeries.derivative (R := K))^[m + 1] A
        = q (Fin.last r) • ((D ^ 2) • (PowerSeries.derivative (R := K))^[m + 1] A) := by
          simp [D', mul_smul]
      _ = q (Fin.last r) • ∑ i : Fin r, w i • (PowerSeries.derivative (R := K))^[i] A +
            q (Fin.last r) • ∑ i : Fin r,
              (D * u i) • (PowerSeries.derivative (R := K))^[i + 1] A := by
          rw [hstep1, Finset.sum_add_distrib, smul_add]
      _ = ∑ i : Fin r, u' i • (PowerSeries.derivative (R := K))^[i] A := by
          obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          have hsplit2 : ∑ i : Fin (r' + 1),
              (D * u i) • (PowerSeries.derivative (R := K))^[i + 1] A =
              (∑ x : Fin r', (D * u x.castSucc) •
                (PowerSeries.derivative (R := K))^[x.castSucc + 1] A) +
              (D * u (Fin.last r')) • (PowerSeries.derivative (R := K))^[r' + 1] A := by
            rw [Fin.sum_univ_castSucc]; simp
          rw [hsplit2, smul_add]
          have hlast_term : q (Fin.last (r' + 1)) •
              ((D * u (Fin.last r')) • (PowerSeries.derivative (R := K))^[r' + 1] A) =
              -∑ i : Fin (r' + 1),
                (D * u (Fin.last r') * q i.castSucc) •
                  (PowerSeries.derivative (R := K))^[i] A := by
            rw [smul_comm, hqr_rel, smul_neg, Finset.smul_sum]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_smul]
          have hshift_term : q (Fin.last (r' + 1)) • ∑ x : Fin r',
              (D * u x.castSucc) • (PowerSeries.derivative (R := K))^[x.castSucc + 1] A =
              ∑ i : Fin (r' + 1),
                (if hi : (i : ℕ) = 0 then (0 : K[X])
                  else q (Fin.last (r' + 1)) * (D * u ⟨(i : ℕ) - 1, by omega⟩)) •
                  (PowerSeries.derivative (R := K))^[i] A := by
            rw [Finset.smul_sum]
            symm
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, ↓reduceDIte, zero_smul, zero_add, Fin.val_succ,
              Nat.succ_ne_zero]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hx : (⟨(x : ℕ) + 1 - 1, by omega⟩ : Fin (r' + 1)) = x.castSucc := by ext; simp
            rw [hx, Fin.val_castSucc, mul_smul]
          rw [hlast_term, hshift_term, Finset.smul_sum]
          have hilast : ilast = Fin.last r' := by ext; simp [ilast]
          simp_rw [u', hilast, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← mul_smul]
          abel

/-- Cauchy product closure with quantitative differential-equation order bound `r₁ * r₂`. -/
theorem exists_homog_ode_cauchyProd {K : Type*} [Field K] {r₁ d₁ r₂ d₂ : ℕ}
    {p : Fin (r₁ + 1) → K[X]} {q : Fin (r₂ + 1) → K[X]} {a b : ℕ → K}
    (hA : IsDFiniteHomogEq r₁ d₁ p (PowerSeries.mk a))
    (hB : IsDFiniteHomogEq r₂ d₂ q (PowerSeries.mk b)) :
    let c : ℕ → K := fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)
    ∃ r' ≤ r₁ * r₂, ∃ d' : ℕ, ∃ P : Fin (r' + 1) → K[X],
      PowerSeries.mk c = PowerSeries.mk a * PowerSeries.mk b ∧
        IsDFiniteHomogEq r' d' P (PowerSeries.mk c) := by
  classical
  intro c
  let A := PowerSeries.mk a
  let B := PowerSeries.mk b
  have hcAB : PowerSeries.mk c = A * B := by
    ext n
    simp only [c, A, B, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a i * b j) n]
  obtain ⟨hp0, -, hpode⟩ := hA
  obtain ⟨hq0, -, hqode⟩ := hB
  by_cases hr₁ : r₁ = 0
  · subst hr₁
    rw [Fin.sum_univ_one] at hpode
    have hlast0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [hlast0] at hpode
    have hA0 : A = 0 := (smul_eq_zero_iff_right hp0).mp (by simpa using hpode)
    refine ⟨0, Nat.zero_le _, 0, ![1], hcAB, by simp, fun i ↦ by simp [Fin.fin_one_eq_zero i], ?_⟩
    simp [hcAB, hA0]
  · by_cases hr₂ : r₂ = 0
    · subst hr₂
      rw [Fin.sum_univ_one] at hqode
      have hlast0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [hlast0] at hqode
      have hB0 : B = 0 := (smul_eq_zero_iff_right hq0).mp (by simpa using hqode)
      refine ⟨0, Nat.zero_le _, 0, ![1], hcAB, by simp,
        fun i ↦ by simp [Fin.fin_one_eq_zero i], ?_⟩
      simp [hcAB, hB0]
    · choose ua Da hDa hua using exists_deriv_fraction_rep (Nat.pos_of_ne_zero hr₁) hp0 hpode
      choose ub Db hDb hub using exists_deriv_fraction_rep (Nat.pos_of_ne_zero hr₂) hq0 hqode
      let R := r₁ * r₂
      let e : Fin (r₁ * r₂) ≃ Fin r₁ × Fin r₂ := finProdFinEquiv.symm
      let D : Fin (R + 1) → K[X] := fun m ↦
        ∏ ij ∈ Finset.antidiagonal (m : ℕ), (Da ij.1 * Db ij.2)
      have hD : ∀ m, D m ≠ 0 := fun m ↦
        Finset.prod_ne_zero_iff.mpr fun ij _ ↦ mul_ne_zero (hDa ij.1) (hDb ij.2)
      let u : Fin (R + 1) → Fin (r₁ * r₂) → K[X] := fun m idx ↦
        ∑ ij ∈ Finset.antidiagonal (m : ℕ),
          Polynomial.C ((Nat.choose (m : ℕ) ij.1 : ℕ) : K) *
            (∏ kl ∈ (Finset.antidiagonal (m : ℕ)).erase ij, (Da kl.1 * Db kl.2)) *
            (ua ij.1 (e idx).1 * ub ij.2 (e idx).2)
      have hrep_C : ∀ m : Fin (R + 1),
          D m • (PowerSeries.derivative (R := K))^[m] (A * B) =
            ∑ idx : Fin (r₁ * r₂), u m idx •
              ((PowerSeries.derivative (R := K))^[(e idx).1] A *
                (PowerSeries.derivative (R := K))^[(e idx).2] B) := by
        intro m
        rw [Derivation.iterate_apply_mul, Finset.smul_sum]
        have hterm : ∀ ij ∈ Finset.antidiagonal (m : ℕ),
            D m • ((m : ℕ).choose ij.1 •
              ((PowerSeries.derivative (R := K))^[ij.1] A *
                (PowerSeries.derivative (R := K))^[ij.2] B)) =
              ∑ idx : Fin (r₁ * r₂),
                (Polynomial.C ((Nat.choose (m : ℕ) ij.1 : ℕ) : K) *
                  (∏ kl ∈ (Finset.antidiagonal (m : ℕ)).erase ij, (Da kl.1 * Db kl.2)) *
                  (ua ij.1 (e idx).1 * ub ij.2 (e idx).2)) •
                ((PowerSeries.derivative (R := K))^[(e idx).1] A *
                  (PowerSeries.derivative (R := K))^[(e idx).2] B) := by
          intro ij hij
          have hDm : D m = (∏ kl ∈ (Finset.antidiagonal (m : ℕ)).erase ij, (Da kl.1 * Db kl.2)) *
              (Da ij.1 * Db ij.2) := by
            dsimp only [D]
            rw [mul_comm, Finset.mul_prod_erase _ (fun kl : ℕ × ℕ ↦ Da kl.1 * Db kl.2) hij]
          have hprod_smul : (Da ij.1 * Db ij.2) •
              ((PowerSeries.derivative (R := K))^[ij.1] A *
                (PowerSeries.derivative (R := K))^[ij.2] B) =
              (Da ij.1 • (PowerSeries.derivative (R := K))^[ij.1] A) *
                (Db ij.2 • (PowerSeries.derivative (R := K))^[ij.2] B) := by
            simp only [Algebra.smul_def, map_mul]; ring
          have hexp : (Da ij.1 • (PowerSeries.derivative (R := K))^[ij.1] A) *
              (Db ij.2 • (PowerSeries.derivative (R := K))^[ij.2] B) =
              ∑ idx : Fin (r₁ * r₂),
                (ua ij.1 (e idx).1 * ub ij.2 (e idx).2) •
                  ((PowerSeries.derivative (R := K))^[(e idx).1] A *
                    (PowerSeries.derivative (R := K))^[(e idx).2] B) := by
            rw [hua ij.1, hub ij.2, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
            refine Finset.sum_equiv e.symm (by simp) fun rs _ ↦ ?_
            simp only [Equiv.apply_symm_apply, Algebra.smul_def, map_mul]; ring
          have hnsmul : (m : ℕ).choose ij.1 •
              ((PowerSeries.derivative (R := K))^[ij.1] A *
                (PowerSeries.derivative (R := K))^[ij.2] B) =
              (Polynomial.C ((Nat.choose (m : ℕ) ij.1 : ℕ) : K) : K[X]) •
                ((PowerSeries.derivative (R := K))^[ij.1] A *
                  (PowerSeries.derivative (R := K))^[ij.2] B) := by
            rw [PowerSeries.polynomial_C_smul, Nat.cast_smul_eq_nsmul]
          rw [hnsmul, smul_comm, hDm, mul_smul, hprod_smul, hexp,
            Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          rw [← mul_smul, ← mul_smul, mul_assoc]
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [← Finset.sum_smul]
      obtain ⟨P₀, hP₀0, hP₀rel⟩ := exists_poly_relation_of_fractions le_rfl u D hD
      have hDprod_ne : algebraMap K[X] K⟦X⟧ (∏ l : Fin (R + 1), D l) ≠ 0 := by
        intro h0
        have hinj : Function.Injective (algebraMap K[X] K⟦X⟧) := by
          intro x y hxy
          rw [PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply'] at hxy
          exact Polynomial.coe_injective K
            (PowerSeries.map_injective (algebraMap K K) (algebraMap K K).injective hxy)
        exact Finset.prod_ne_zero_iff.mpr (fun l _ ↦ hD l) (hinj (by simpa using h0))
      have hP₀_ode : ∑ m : Fin (R + 1),
          P₀ m • (PowerSeries.derivative (R := K))^[m] (A * B) = 0 := by
        let Dprod : K[X] := ∏ l : Fin (R + 1), D l
        suffices hmul : Dprod • ∑ m : Fin (R + 1),
            P₀ m • (PowerSeries.derivative (R := K))^[m] (A * B) = 0 by
          rw [Algebra.smul_def] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left hDprod_ne
        rw [Finset.smul_sum]
        have hstep : ∀ m : Fin (R + 1),
            Dprod • (P₀ m • (PowerSeries.derivative (R := K))^[m] (A * B)) =
              ∑ idx : Fin (r₁ * r₂),
                (P₀ m * (∏ l ∈ Finset.univ.erase m, D l) * u m idx) •
                  ((PowerSeries.derivative (R := K))^[(e idx).1] A *
                    (PowerSeries.derivative (R := K))^[(e idx).2] B) := by
          intro m
          have hDm : Dprod = (∏ l ∈ Finset.univ.erase m, D l) * D m := by
            rw [mul_comm, Finset.mul_prod_erase Finset.univ D (Finset.mem_univ m)]
          rw [smul_comm, hDm, mul_smul, hrep_C m, Finset.smul_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun idx _ ↦ by rw [← mul_smul, ← mul_smul, mul_assoc]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun idx _ ↦ ?_
        rw [← Finset.sum_smul, hP₀rel idx, zero_smul]
      let degB := Finset.univ.sup fun m ↦ (P₀ m).natDegree
      obtain ⟨r', hr', P, hP0, hPdeg, hPode⟩ := exists_last_ne_zero_le
        (P := fun M (g : Fin (M + 1) → K[X]) ↦ (∀ t, (g t).natDegree ≤ degB) ∧
          ∑ t : Fin (M + 1), g t • (PowerSeries.derivative (R := K))^[t] (A * B) = 0)
        (fun M g hlast ⟨hd', ho⟩ ↦ ⟨fun i ↦ hd' i.castSucc,
          by simpa [Fin.sum_univ_castSucc, hlast] using ho⟩)
        hP₀0 ⟨fun m ↦ Finset.le_sup (f := fun l ↦ (P₀ l).natDegree) (Finset.mem_univ m), hP₀_ode⟩
      exact ⟨r', hr', degB, P, hcAB, hP0, hPdeg, hcAB ▸ hPode⟩

/-- Cauchy product closure for holonomic sequences. -/
theorem IsHolonomicSeq.cauchyProd {K : Type*} [Field K] {a b : ℕ → K}
    (ha : IsHolonomicSeq a) (hb : IsHolonomicSeq b) :
    IsHolonomicSeq (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) := by
  obtain ⟨ra, ka, hka⟩ := ha
  obtain ⟨rb, kb, hkb⟩ := hb
  obtain ⟨ra', -, pa, hpa⟩ := hka.exists_homog_ode
  obtain ⟨rb', -, pb, hpb⟩ := hkb.exists_homog_ode
  obtain ⟨r', -, d', P, -, hP⟩ := exists_homog_ode_cauchyProd hpa hpb
  exact hP.isHolonomicOfOrderDeg.isHolonomicOfOrder.isHolonomicSeq

/-- If `a : ℕ → K` is holonomic of order at most `r`, then its unit shift `n ↦ a (n + 1)` is also
holonomic of order at most `r`. -/
theorem IsHolonomicOfOrder.shift {K : Type*} [CommRing K] {r : ℕ} {a : ℕ → K}
    (ha : IsHolonomicOfOrder r a) : IsHolonomicOfOrder r (fun n ↦ a (n + 1)) := by
  obtain ⟨k, r', hr', p, hp0, hdeg, hrec⟩ := ha
  refine ⟨k, r', hr', fun i ↦ Polynomial.taylor 1 (p i), ?_, ?_, ?_⟩
  · intro h0
    apply hp0
    have h1 := congrArg (Polynomial.taylor (-1 : K)) h0
    simpa [Polynomial.taylor_taylor] using h1
  · exact fun i ↦ (Polynomial.natDegree_taylor _ _).trans_le (hdeg i)
  · intro n
    simpa [Polynomial.taylor_eval, Nat.cast_add, Nat.cast_one,
      show ∀ i : ℕ, n + 1 + i = n + i + 1 by omega] using hrec (n + 1)

/-- If `a : ℕ → K` is holonomic of order at most `r`, then the coefficient sequence
`n ↦ (n + 1) * a (n + 1)` of `d⁄dX (PowerSeries.mk a)` is holonomic of order at most `r`. -/
theorem IsHolonomicOfOrder.derivSeq {K : Type*} [Field K] [CharZero K] {r : ℕ} {a : ℕ → K}
    (ha : IsHolonomicOfOrder r a) :
    IsHolonomicOfOrder r (fun n ↦ ((n + 1 : ℕ) : K) * a (n + 1)) := by
  have hlin : IsHolonomicOfOrder 1 (fun n : ℕ ↦ ((n + 1 : ℕ) : K)) := by
    refine ⟨1, 1, le_rfl, ![-(Polynomial.X + 2), Polynomial.X + 1], ?_, ?_, ?_⟩
    · simp [show (Polynomial.X + 1 : K[X]) ≠ 0 from Polynomial.X_add_C_ne_zero 1]
    · intro i
      fin_cases i
      · change (-(Polynomial.X + 2 : K[X])).natDegree ≤ 1
        rw [Polynomial.natDegree_neg]
        exact (Polynomial.natDegree_X_add_C 2).le
      · change (Polynomial.X + 1 : K[X]).natDegree ≤ 1
        exact (Polynomial.natDegree_X_add_C 1).le
    · intro n
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Matrix.cons_val_zero, Fin.val_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one, add_zero]
      push_cast; ring
  simpa only [one_mul] using hlin.mul ha.shift

/-- If `a : ℕ → K` is holonomic, then the coefficient sequence `n ↦ (n + 1) * a (n + 1)` of
`PowerSeries.derivative K (PowerSeries.mk a)` is holonomic, and its generating series equals
`PowerSeries.derivative K (PowerSeries.mk a)`. -/
theorem IsHolonomicSeq.derivSeq {K : Type*} [Field K] [CharZero K] {a : ℕ → K}
    (ha : IsHolonomicSeq a) :
    PowerSeries.derivative (R := K) (PowerSeries.mk a) =
      PowerSeries.mk (fun n ↦ ((n + 1 : ℕ) : K) * a (n + 1)) ∧
      IsHolonomicSeq (fun n ↦ ((n + 1 : ℕ) : K) * a (n + 1)) := by
  refine ⟨?_, ?_⟩
  · ext n; simp [PowerSeries.coeff_derivative, mul_comm]
  · obtain ⟨r, _, hk⟩ := ha
    exact hk.isHolonomicOfOrder.derivSeq.isHolonomicSeq

/-- Formal antiderivative closure: if `a : ℕ → K` is holonomic of order at most `r`, then for any
integration constant `c : K` the formal antiderivative coefficient sequence
`fun n ↦ if n = 0 then c else a (n - 1) / n` is holonomic of order at most `r + 1`. -/
theorem IsHolonomicOfOrder.antiderivSeq {K : Type*} [Field K] [CharZero K] {r : ℕ} {a : ℕ → K}
    (ha : IsHolonomicOfOrder r a) (c : K) :
    let b : ℕ → K := fun n ↦ if n = 0 then c else a (n - 1) / (n : K)
    PowerSeries.derivative (R := K) (PowerSeries.mk b) = PowerSeries.mk a ∧
      IsHolonomicOfOrder (r + 1) b := by
  intro b
  refine ⟨?_, ?_⟩
  · ext n
    have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simp only [b, PowerSeries.coeff_derivative, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, ← Nat.cast_add_one]
    exact div_mul_cancel₀ (a n) hn1
  · obtain ⟨k, r', hr', p, hp0, hdeg, hrec⟩ := ha
    let q : Fin (r' + 2) → K[X] := fun j ↦
      if hj : (j : ℕ) = 0 then 0
      else p ⟨(j : ℕ) - 1, by omega⟩ * (Polynomial.X + Polynomial.C ((j : ℕ) : K))
    refine ⟨k + 1, r' + 1, Nat.add_le_add_right hr' 1, q, ?_, ?_, ?_⟩
    · simp only [q, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte]
      have hidx : (⟨r' + 1 - 1, by omega⟩ : Fin (r' + 1)) = Fin.last r' := by ext; simp
      rw [hidx]
      exact mul_ne_zero hp0 (Polynomial.X_add_C_ne_zero _)
    · intro j
      dsimp only [q]
      split_ifs with hj
      · simp
      · exact Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add (hdeg _) (Polynomial.natDegree_X_add_C _).le)
    · intro n
      rw [Fin.sum_univ_succ]
      simp only [q, Fin.val_zero, ↓reduceDIte, Polynomial.eval_zero, zero_mul, zero_add,
        Fin.val_succ, Nat.succ_ne_zero, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      have hmatch : ∑ x : Fin (r' + 1),
          ((p ⟨(x : ℕ) + 1 - 1, by omega⟩).eval (n : K) * ((n : K) + (((x : ℕ) + 1 : ℕ) : K))) *
            b (n + ((x : ℕ) + 1)) =
          ∑ x : Fin (r' + 1), (p x).eval (n : K) * a (n + x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx : (⟨(x : ℕ) + 1 - 1, by omega⟩ : Fin (r' + 1)) = x := by ext; simp
        have hnz : n + ((x : ℕ) + 1) ≠ 0 := by omega
        have hcast_ne : ((n + ((x : ℕ) + 1) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hnz
        have hsub : n + ((x : ℕ) + 1) - 1 = n + x := by omega
        simp only [b, hx, hnz, ↓reduceIte, hsub, ← Nat.cast_add, mul_assoc]
        rw [mul_div_cancel₀ _ hcast_ne]
      rw [hmatch]
      exact hrec n

/-- Sequence-level formal antiderivative closure for `IsHolonomicSeq`. -/
theorem IsHolonomicSeq.antiderivSeq {K : Type*} [Field K] [CharZero K] {a : ℕ → K}
    (ha : IsHolonomicSeq a) (c : K) :
    IsHolonomicSeq (fun n ↦ if n = 0 then c else a (n - 1) / (n : K)) := by
  obtain ⟨r, _, hk⟩ := ha
  exact (hk.isHolonomicOfOrder.antiderivSeq c).2.isHolonomicSeq

end Papers.arxiv_2201_08035
