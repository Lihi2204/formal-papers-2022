module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Argyrios Deligkas, Michail Fasoulakis,
   Evangelos Markakis, "A Polynomial-Time Algorithm for 1/3-Approximate Nash Equilibria in
   Bimatrix Games", arXiv:2204.11525, https://arxiv.org/abs/2204.11525. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11525.Descent
public import CslibFrontier.Computability.PolyTime.Int.Table
public import CslibFrontier.GameTheory.Bimatrix.FNP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Size Bounds for Saddle-Point and Outer Descent Loops

This module establishes purely arithmetic bit-length (`Nat.size` of `Int.natAbs`) invariants for
the inner Rounded Regret Matching loop (`saddleStep` / `solveSaddleInt`, holding unconditionally on
arbitrary `SaddleParam`) and the outer descent grid denominators (`descentGridL`, `saddleRoundsT`,
`saddleGridK`), together with elementary `BimatrixCode` dimension bounds against `encBimatrix`.

## Main definitions

* `Papers.arxiv_2204_11525.SaddleParam.EntrySizeLe`: uniform bit-size bound `M` on all
  dimensions and integer entries of a `SaddleParam`.

## Main results

* `Papers.arxiv_2204_11525.saddleDualDist_size_le`: bit-size bound for `saddleDualDist P R`
  independent of `R`.
* `Papers.arxiv_2204_11525.saddleStep_size_invariant`: unconditional reachable-prefix bit-size
  invariant for `(saddleStep P)^[t] (saddleInit P)`.
* `Papers.arxiv_2204_11525.bimatrix_rows_le_enc`,
  `Papers.arxiv_2204_11525.bimatrix_cols_le_enc`,
  `Papers.arxiv_2204_11525.natAbs_size_le_of_le`,
  `Papers.arxiv_2204_11525.natAbs_size_descentGridL_le`,
  `Papers.arxiv_2204_11525.natAbs_size_TK_le`: dimension and parameter bit-size bounds for the
  outer descent loop.
-/

public section

namespace Papers.arxiv_2204_11525

open Cslib Cslib.GameTheory Turing.MultiTapeTM Mathlib.Tactic.Matrix

section ElementaryBitSizes

/-- Floor division `(K * r) / s` with `0 ≤ r ≤ s` and `0 < s` never increases `|K|`. -/
theorem ediv_mul_natAbs_le (K r s : ℤ) (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs : 0 < s) :
    ((K * r) / s).natAbs ≤ K.natAbs := by
  by_cases hK : 0 ≤ K
  · have h0 : 0 ≤ (K * r) / s := Int.ediv_nonneg (mul_nonneg hK hr0) hs.le
    have h1 : (K * r) / s ≤ K := by
      have hmul : K * r ≤ K * s := mul_le_mul_of_nonneg_left hrs hK
      have := Int.ediv_le_ediv hs hmul
      rwa [Int.mul_ediv_cancel K hs.ne'] at this
    omega
  · have hK' : K ≤ 0 := le_of_not_ge hK
    have h0 : (K * r) / s ≤ 0 := by
      have hmul : K * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK' hr0
      have := Int.ediv_le_ediv hs hmul
      simpa using this
    have h1 : K ≤ (K * r) / s := by
      have hmul : K * s ≤ K * r := mul_le_mul_of_nonpos_left hrs hK'
      have := Int.ediv_le_ediv hs hmul
      rwa [Int.mul_ediv_cancel K hs.ne'] at this
    omega

/-- Binary bit-length is at most the value itself. -/
private lemma nat_size_le_self (n : ℕ) : n.size ≤ n :=
  Nat.size_le.2 Nat.lt_two_pow_self

/-- Monotonicity of `natAbs.size` under `natAbs` inequality. -/
theorem natAbs_size_le_of_le {a b : ℤ} (h : a.natAbs ≤ b.natAbs) :
    a.natAbs.size ≤ b.natAbs.size :=
  Nat.size_le_size h

/-- Entrywise bit-size bound lifts to `List.getD _ _ 0`. -/
theorem size_getD_le_of_forall {l : List ℤ} {b : ℕ} (h : ∀ z ∈ l, z.natAbs.size ≤ b)
    (i : ℕ) : (l.getD i 0).natAbs.size ≤ b := by
  by_cases hi : i < l.length
  · exact h _ (getD_mem_of_lt hi 0)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.1 hi)]

/-- Every integer entry of `l` has `natAbs.size ≤ (encList encIntBin l).length`. -/
theorem size_getD_encList_le (l : List ℤ) (i : ℕ) :
    (l.getD i 0).natAbs.size ≤ (encList encIntBin l).length := by
  refine size_getD_le_of_forall (fun z hz => ?_) i
  have h1 := SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encList encIntBin) l z hz
  rw [length_encIntBin] at h1
  omega

/-- Every integer entry of an encoded table `M` has `natAbs.size ≤ (encIntTable M).length`. -/
theorem size_rowEntry_encIntTable_le (M : List (List ℤ)) (i j : ℕ) :
    (rowEntry M i j).natAbs.size ≤ (encIntTable M).length := by
  dsimp only [rowEntry]
  by_cases hi : i < M.length
  · have hrow := SizedListEncoding.length_elem_le (encA := encList encIntBin)
      (encL := encIntTable) M (M.getD i []) (getD_mem_of_lt hi [])
    exact (size_getD_encList_le (M.getD i []) j).trans hrow
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.1 hi)]

/-- Bit-size bound for padded integer dot products. -/
theorem size_dotProduct_le (n : ℕ) (u v : List ℤ) {bu bv : ℕ}
    (hu : ∀ i < n, (u.getD i 0).natAbs.size ≤ bu)
    (hv : ∀ i < n, (v.getD i 0).natAbs.size ≤ bv) :
    (ListMatrix.dotProduct n u v).natAbs.size ≤ bu + bv + n := by
  rw [ListMatrix.dotProduct_eq_sum_map_range]
  have hterm : ∀ z ∈ (List.range n).map (fun i => u.getD i 0 * v.getD i 0),
      z.natAbs.size ≤ bu + bv := by
    intro z hz
    simp only [List.mem_map, List.mem_range] at hz
    rcases hz with ⟨i, hi, rfl⟩
    exact (Int.size_natAbs_mul_le _ _).trans (Nat.add_le_add (hu i hi) (hv i hi))
  have hsum := Int.size_natAbs_sum_le hterm
  simp only [List.length_map, List.length_range] at hsum
  exact hsum.trans (Nat.add_le_add_left (nat_size_le_self n) _)

/-- Every element of a nonnegative integer list is bounded above by the list sum. -/
theorem mem_le_sum_of_nonneg {l : List ℤ} (hnn : ∀ a ∈ l, 0 ≤ a) {a : ℤ} (ha : a ∈ l) :
    a ≤ l.sum := by
  induction l with
  | nil => cases ha
  | cons b ls ih =>
    have hb0 : 0 ≤ b := hnn b List.mem_cons_self
    have hls0 : 0 ≤ ls.sum := List.sum_nonneg fun x hx => hnn x (List.mem_cons_of_mem b hx)
    simp only [List.mem_cons, List.sum_cons] at ha ⊢
    rcases ha with rfl | ha
    · linarith
    · linarith [ih (fun x hx => hnn x (List.mem_cons_of_mem b hx)) ha]

end ElementaryBitSizes

section SaddleSizeBounds

/-- Uniform bound `M` on dimensions and entry bit-sizes of a `SaddleParam`. -/
structure SaddleParam.EntrySizeLe (P : SaddleParam) (M : ℕ) : Prop where
  hm : P.m ≤ M
  hn : P.n ≤ M
  hL : P.L.natAbs.size ≤ M
  hK : P.K.natAbs.size ≤ M
  hxAy : P.xAy.natAbs.size ≤ M
  hxBy : P.xBy.natAbs.size ≤ M
  hA : ∀ i j, (rowEntry P.A i j).natAbs.size ≤ M
  hB : ∀ i j, (rowEntry P.B i j).natAbs.size ≤ M
  hAt : ∀ i j, (rowEntry P.At i j).natAbs.size ≤ M
  hAy : ∀ i, (P.Ay.getD i 0).natAbs.size ≤ M
  hBy : ∀ i, (P.By.getD i 0).natAbs.size ≤ M
  hxA : ∀ j, (P.xA.getD j 0).natAbs.size ≤ M
  hxB : ∀ j, (P.xB.getD j 0).natAbs.size ≤ M

/-- Length and bit-size bound on `saddleDualDist P R`, independent of the regret vector `R`. -/
theorem saddleDualDist_size_le {P : SaddleParam} {M : ℕ} (hM : P.EntrySizeLe M) (R : List ℤ) :
    (saddleDualDist P R).length = P.m + P.n ∧
    ∀ z ∈ saddleDualDist P R, z.natAbs.size ≤ 3 * M + 2 := by
  have hm := hM.hm
  have hn := hM.hn
  have hK := hM.hK
  rw [saddleDualDist_eq]
  dsimp only
  set N := P.m + P.n
  set Rpos := (List.range N).map fun a => if P.active.getD a false then max (R.getD a 0) 0 else 0
  set Psum := Rpos.sum
  split_ifs with hP
  · refine ⟨by simp [N], fun z hz => ?_⟩
    simp only [List.mem_map, List.mem_range] at hz
    rcases hz with ⟨a, -, rfl⟩
    split_ifs <;> [omega; simp]
  · push Not at hP
    set q := Rpos.map fun r => (P.K * r) / Psum
    set rem := P.K - q.sum
    have hRpos_nn : ∀ r ∈ Rpos, 0 ≤ r := by
      intro r hr
      simp only [Rpos, List.mem_map, List.mem_range] at hr
      rcases hr with ⟨a, -, rfl⟩
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl
    have hRpos_le : ∀ r ∈ Rpos, r ≤ Psum := fun r hr => mem_le_sum_of_nonneg hRpos_nn hr
    have hq_sz : ∀ z ∈ q, z.natAbs.size ≤ M := by
      intro z hz
      simp only [q, List.mem_map] at hz
      rcases hz with ⟨r, hr, rfl⟩
      exact (natAbs_size_le_of_le (ediv_mul_natAbs_le P.K r Psum (hRpos_nn r hr)
        (hRpos_le r hr) hP)).trans hK
    have hq_sum_sz : q.sum.natAbs.size ≤ 3 * M := by
      have h1 := Int.size_natAbs_sum_le hq_sz
      have hlen : q.length = N := by simp [q, Rpos]
      rw [hlen] at h1
      have h2 := nat_size_le_self N
      omega
    have hrem_sz : rem.natAbs.size ≤ 3 * M + 1 := by
      have h1 := Int.size_natAbs_sub_le P.K q.sum
      dsimp only [rem]; omega
    refine ⟨by simp [N], fun z hz => ?_⟩
    simp only [List.mem_map, List.mem_range] at hz
    rcases hz with ⟨a, -, rfl⟩
    have hqa : (q.getD a 0).natAbs.size ≤ M := size_getD_le_of_forall hq_sz a
    split_ifs
    · have hadd := Int.size_natAbs_add_le (q.getD a 0) rem
      omega
    · omega

/-- Unconditional reachable-prefix bit-size invariant for `(saddleStep P)^[t] (saddleInit P)` on
any `SaddleParam P` satisfying `P.EntrySizeLe M`. -/
theorem saddleStep_size_invariant {P : SaddleParam} {M : ℕ} (hM : P.EntrySizeLe M) :
    ∀ t : ℕ,
      let st := (saddleStep P)^[t] (saddleInit P)
      let B := t + 7 * M + 12
      st.R.length = P.m + P.n ∧
      st.xCount.length = P.m ∧
      st.yCount.length = P.n ∧
      st.uSum.length = P.m + P.n ∧
      (∀ z ∈ st.R, z.natAbs.size ≤ B) ∧
      (∀ z ∈ st.xCount, z.natAbs.size ≤ B) ∧
      (∀ z ∈ st.yCount, z.natAbs.size ≤ B) ∧
      (∀ z ∈ st.uSum, z.natAbs.size ≤ B) ∧
      st.valSum.natAbs.size ≤ B := by
  have hm := hM.hm
  have hn := hM.hn
  have hL := hM.hL
  have hK := hM.hK
  have hxAy := hM.hxAy
  have hxBy := hM.hxBy
  have hA := hM.hA
  have hB := hM.hB
  have hAt := hM.hAt
  have hAy := hM.hAy
  have hBy := hM.hBy
  have hxA := hM.hxA
  have hxB := hM.hxB
  have hphi : ∀ k l a, (saddlePhi P k l a).natAbs.size ≤ 3 * M + 3 := fun k l a => by
    rw [saddlePhi_eq]
    have hLL : (P.L * P.L).natAbs.size ≤ 2 * M := by
      have := Int.size_natAbs_mul_le P.L P.L; omega
    split_ifs
    · have t1 : (P.L * P.L * rowEntry P.A a l).natAbs.size ≤ 3 * M := by
        have := Int.size_natAbs_mul_le (P.L * P.L) (rowEntry P.A a l)
        have := hA a l; omega
      have t2 : (P.L * P.xA.getD l 0).natAbs.size ≤ 2 * M := by
        have := Int.size_natAbs_mul_le P.L (P.xA.getD l 0); have := hxA l; omega
      have t3 : (P.L * P.Ay.getD k 0).natAbs.size ≤ 2 * M := by
        have := Int.size_natAbs_mul_le P.L (P.Ay.getD k 0); have := hAy k; omega
      have s1 := Int.size_natAbs_sub_le (P.L * P.L * rowEntry P.A a l) (P.L * P.xA.getD l 0)
      have s2 := Int.size_natAbs_sub_le
        (P.L * P.L * rowEntry P.A a l - P.L * P.xA.getD l 0) (P.L * P.Ay.getD k 0)
      have s3 := Int.size_natAbs_add_le
        (P.L * P.L * rowEntry P.A a l - P.L * P.xA.getD l 0 - P.L * P.Ay.getD k 0) P.xAy
      omega
    · have t1 : (P.L * P.L * rowEntry P.B k (a - P.m)).natAbs.size ≤ 3 * M := by
        have := Int.size_natAbs_mul_le (P.L * P.L) (rowEntry P.B k (a - P.m))
        have := hB k (a - P.m); omega
      have t2 : (P.L * P.By.getD k 0).natAbs.size ≤ 2 * M := by
        have := Int.size_natAbs_mul_le P.L (P.By.getD k 0); have := hBy k; omega
      have t3 : (P.L * P.xB.getD l 0).natAbs.size ≤ 2 * M := by
        have := Int.size_natAbs_mul_le P.L (P.xB.getD l 0); have := hxB l; omega
      have s1 := Int.size_natAbs_sub_le (P.L * P.L * rowEntry P.B k (a - P.m)) (P.L * P.By.getD k 0)
      have s2 := Int.size_natAbs_sub_le
        (P.L * P.L * rowEntry P.B k (a - P.m) - P.L * P.By.getD k 0) (P.L * P.xB.getD l 0)
      have s3 := Int.size_natAbs_add_le
        (P.L * P.L * rowEntry P.B k (a - P.m) - P.L * P.By.getD k 0 - P.L * P.xB.getD l 0) P.xBy
      omega
  intro t
  induction t with
  | zero =>
    simp only [Function.iterate_zero_apply, saddleInit_eq, List.length_replicate,
      List.mem_replicate, Int.natAbs_zero, Nat.size_zero, Nat.zero_le, and_true, true_and]
    refine ⟨fun _ h => by simp [h.2], fun _ h => by simp [h.2],
      fun _ h => by simp [h.2], fun _ h => by simp [h.2]⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set st := (saddleStep P)^[t] (saddleInit P)
    obtain ⟨hR_l, hx_l, hy_l, hu_l, hR_s, hx_s, hy_s, hu_s, hv_s⟩ := ih
    rw [saddleStep_eq]
    dsimp only
    set u := saddleDualDist P st.R
    obtain ⟨hu_len, hu_sz⟩ := saddleDualDist_size_le hM st.R
    have hsI_sz : (u.take P.m).sum.natAbs.size ≤ 4 * M + 2 := by
      have h1 := Int.size_natAbs_sum_le (l := u.take P.m)
        (fun z hz => hu_sz z (List.mem_of_mem_take hz))
      have h2 := nat_size_le_self (u.take P.m).length
      have h3 : (u.take P.m).length ≤ P.m := List.length_take_le _ _
      omega
    have hsJ_sz : (u.drop P.m).sum.natAbs.size ≤ 4 * M + 2 := by
      have h1 := Int.size_natAbs_sum_le (l := u.drop P.m)
        (fun z hz => hu_sz z (List.mem_of_mem_drop hz))
      have h2 := nat_size_le_self (u.drop P.m).length
      have h3 : (u.drop P.m).length ≤ P.n := by
        rw [List.length_drop]; dsimp only [u]; omega
      omega
    have hrS_sz : ∀ z ∈ saddleRowScores P u, z.natAbs.size ≤ 7 * M + 5 := by
      intro z hz
      simp only [saddleRowScores_eq, List.mem_map, List.mem_range] at hz
      rcases hz with ⟨k, -, rfl⟩
      have hdot := size_dotProduct_le P.n (P.B.getD k []) (u.drop P.m)
        (fun j _ => hB k j)
        (fun j _ => size_getD_le_of_forall (fun a ha => hu_sz a (List.mem_of_mem_drop ha)) j)
      have hLL : (P.L * P.L).natAbs.size ≤ 2 * M := by
        have := Int.size_natAbs_mul_le P.L P.L; omega
      have t1 : (P.L * P.L * ListMatrix.dotProduct P.n (P.B.getD k []) (u.drop P.m)).natAbs.size ≤
          7 * M + 2 := by
        have := Int.size_natAbs_mul_le (P.L * P.L)
          (ListMatrix.dotProduct P.n (P.B.getD k []) (u.drop P.m))
        omega
      have t2 : (P.L * (u.take P.m).sum * P.Ay.getD k 0).natAbs.size ≤ 6 * M + 2 := by
        have := Int.size_natAbs_mul_le (P.L * (u.take P.m).sum) (P.Ay.getD k 0)
        have := Int.size_natAbs_mul_le P.L (u.take P.m).sum
        have := hAy k; omega
      have t3 : (P.L * (u.drop P.m).sum * P.By.getD k 0).natAbs.size ≤ 6 * M + 2 := by
        have := Int.size_natAbs_mul_le (P.L * (u.drop P.m).sum) (P.By.getD k 0)
        have := Int.size_natAbs_mul_le P.L (u.drop P.m).sum
        have := hBy k; omega
      have s1 := Int.size_natAbs_sub_le
        (P.L * P.L * ListMatrix.dotProduct P.n (P.B.getD k []) (u.drop P.m))
        (P.L * (u.take P.m).sum * P.Ay.getD k 0)
      have s2 := Int.size_natAbs_sub_le
        (P.L * P.L * ListMatrix.dotProduct P.n (P.B.getD k []) (u.drop P.m) -
          P.L * (u.take P.m).sum * P.Ay.getD k 0)
        (P.L * (u.drop P.m).sum * P.By.getD k 0)
      omega
    have hcS_sz : ∀ z ∈ saddleColScores P u, z.natAbs.size ≤ 7 * M + 5 := by
      intro z hz
      simp only [saddleColScores_eq, List.mem_map, List.mem_range] at hz
      rcases hz with ⟨l, -, rfl⟩
      have hdot := size_dotProduct_le P.m (P.At.getD l []) (u.take P.m)
        (fun i _ => hAt l i)
        (fun i _ => size_getD_le_of_forall (fun a ha => hu_sz a (List.mem_of_mem_take ha)) i)
      have hLL : (P.L * P.L).natAbs.size ≤ 2 * M := by
        have := Int.size_natAbs_mul_le P.L P.L; omega
      have t1 : (P.L * P.L * ListMatrix.dotProduct P.m (P.At.getD l []) (u.take P.m)).natAbs.size ≤
          7 * M + 2 := by
        have := Int.size_natAbs_mul_le (P.L * P.L)
          (ListMatrix.dotProduct P.m (P.At.getD l []) (u.take P.m))
        omega
      have t2 : (P.L * (u.take P.m).sum * P.xA.getD l 0).natAbs.size ≤ 6 * M + 2 := by
        have := Int.size_natAbs_mul_le (P.L * (u.take P.m).sum) (P.xA.getD l 0)
        have := Int.size_natAbs_mul_le P.L (u.take P.m).sum
        have := hxA l; omega
      have t3 : (P.L * (u.drop P.m).sum * P.xB.getD l 0).natAbs.size ≤ 6 * M + 2 := by
        have := Int.size_natAbs_mul_le (P.L * (u.drop P.m).sum) (P.xB.getD l 0)
        have := Int.size_natAbs_mul_le P.L (u.drop P.m).sum
        have := hxB l; omega
      have s1 := Int.size_natAbs_sub_le
        (P.L * P.L * ListMatrix.dotProduct P.m (P.At.getD l []) (u.take P.m))
        (P.L * (u.take P.m).sum * P.xA.getD l 0)
      have s2 := Int.size_natAbs_sub_le
        (P.L * P.L * ListMatrix.dotProduct P.m (P.At.getD l []) (u.take P.m) -
          P.L * (u.take P.m).sum * P.xA.getD l 0)
        (P.L * (u.drop P.m).sum * P.xB.getD l 0)
      omega
    set kt := argminIdx (saddleRowScores P u)
    set lt := argminIdx (saddleColScores P u)
    set vt := (saddleRowScores P u).getD kt 0 + (saddleColScores P u).getD lt 0 +
      (u.take P.m).sum * P.xAy + (u.drop P.m).sum * P.xBy
    have hvt_sz : vt.natAbs.size ≤ 7 * M + 8 := by
      have h1 := size_getD_le_of_forall hrS_sz kt
      have h2 := size_getD_le_of_forall hcS_sz lt
      have h3 : ((u.take P.m).sum * P.xAy).natAbs.size ≤ 5 * M + 2 := by
        have := Int.size_natAbs_mul_le (u.take P.m).sum P.xAy; omega
      have h4 : ((u.drop P.m).sum * P.xBy).natAbs.size ≤ 5 * M + 2 := by
        have := Int.size_natAbs_mul_le (u.drop P.m).sum P.xBy; omega
      have a1 := Int.size_natAbs_add_le
        ((saddleRowScores P u).getD kt 0) ((saddleColScores P u).getD lt 0)
      have a2 := Int.size_natAbs_add_le
        ((saddleRowScores P u).getD kt 0 + (saddleColScores P u).getD lt 0)
        ((u.take P.m).sum * P.xAy)
      have a3 := Int.size_natAbs_add_le
        ((saddleRowScores P u).getD kt 0 + (saddleColScores P u).getD lt 0 +
          (u.take P.m).sum * P.xAy)
        ((u.drop P.m).sum * P.xBy)
      dsimp only [vt]; omega
    refine ⟨by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp only [List.mem_map, List.mem_range] at hz
      rcases hz with ⟨a, -, rfl⟩
      split_ifs
      · have h1 := size_getD_le_of_forall hR_s a
        have h2 : (P.K * saddlePhi P kt lt a).natAbs.size ≤ 4 * M + 3 := by
          have := Int.size_natAbs_mul_le P.K (saddlePhi P kt lt a)
          have := hphi kt lt a; omega
        have h3 := Int.size_natAbs_sub_le (P.K * saddlePhi P kt lt a) vt
        have h4 := Int.size_natAbs_add_le (st.R.getD a 0) (P.K * saddlePhi P kt lt a - vt)
        omega
      · simp
    · intro z hz
      simp only [List.mem_map, List.mem_range] at hz
      rcases hz with ⟨k, -, rfl⟩
      have h1 := size_getD_le_of_forall hx_s k
      have h2 := Int.size_natAbs_add_le (st.xCount.getD k 0) (if k = kt then (1 : ℤ) else 0)
      have h3 : (if k = kt then (1 : ℤ) else 0).natAbs.size ≤ 1 := by split_ifs <;> decide
      omega
    · intro z hz
      simp only [List.mem_map, List.mem_range] at hz
      rcases hz with ⟨l, -, rfl⟩
      have h1 := size_getD_le_of_forall hy_s l
      have h2 := Int.size_natAbs_add_le (st.yCount.getD l 0) (if l = lt then (1 : ℤ) else 0)
      have h3 : (if l = lt then (1 : ℤ) else 0).natAbs.size ≤ 1 := by split_ifs <;> decide
      omega
    · intro z hz
      simp only [List.mem_map, List.mem_range] at hz
      rcases hz with ⟨a, -, rfl⟩
      have h1 := size_getD_le_of_forall hu_s a
      have h2 : (u.getD a 0).natAbs.size ≤ 3 * M + 2 := size_getD_le_of_forall hu_sz a
      have h3 := Int.size_natAbs_add_le (st.uSum.getD a 0) (u.getD a 0)
      omega
    · have h1 := Int.size_natAbs_add_le st.valSum vt
      omega

end SaddleSizeBounds

section DescentSizeBounds

/-- Row count `c.rows` is bounded by the bit-length of `encBimatrix c`. -/
theorem bimatrix_rows_le_enc (c : BimatrixCode) :
    c.rows ≤ (encBimatrix c).length := by
  have h1 := SizedListEncoding.length_le (encA := encList encRat)
    (encL := encList (encList encRat)) c.matA
  exact h1.trans (encBimatrix_matA_length_le c)

/-- Column count `c.cols` is bounded by the bit-length of `encBimatrix c`. -/
theorem bimatrix_cols_le_enc (c : BimatrixCode) :
    c.cols ≤ (encBimatrix c).length := by
  dsimp only [BimatrixCode.cols]
  cases h : c.matA with
  | nil => simp
  | cons r rs =>
    simp only [List.headD_cons]
    have h1 := SizedListEncoding.length_le (encA := encRat) (encL := encList encRat) r
    have h2 := SizedListEncoding.length_elem_le (encA := encList encRat)
      (encL := encList (encList encRat)) (r :: rs) r List.mem_cons_self
    have h3 := encBimatrix_matA_length_le c
    rw [h] at h3
    exact h1.trans (h2.trans h3)

/-- Bit-size bound for `descentGridL` in terms of `N`. -/
theorem natAbs_size_descentGridL_le {m n s N : ℕ} (hm : m ≤ N) (hn : n ≤ N) (hs : s ≤ N + 3) :
    (2000 * ((m + n : ℕ) : ℤ) * (s : ℤ) ^ 2).natAbs.size ≤ 4 * N + 25 := by
  have h1 := Int.size_natAbs_mul_le (2000 * ((m + n : ℕ) : ℤ)) ((s : ℤ) ^ 2)
  have h2 := Int.size_natAbs_mul_le (2000 : ℤ) ((m + n : ℕ) : ℤ)
  have h3 := Int.size_natAbs_pow_le (s : ℤ) 2
  have h2000 : ((2000 : ℤ).natAbs).size = 11 := by decide
  have hmn : (((m + n : ℕ) : ℤ).natAbs).size ≤ m + n := by
    rw [Int.natAbs_natCast]; exact nat_size_le_self (m + n)
  have hs_sz : ((s : ℤ).natAbs).size ≤ s := by
    rw [Int.natAbs_natCast]; exact nat_size_le_self s
  omega

/-- Bit-size bound for `T * K` in terms of `N`. -/
theorem natAbs_size_TK_le {m n s N : ℕ} (hm : m ≤ N) (hn : n ≤ N) (hs : s ≤ N + 3) :
    ((512 * (m + n) * s ^ 2 : ℕ) * (2 * ((m + n : ℕ) : ℤ) *
      (512 * (m + n) * s ^ 2 : ℕ))).natAbs.size ≤ 10 * N + 45 := by
  set T : ℕ := 512 * (m + n) * s ^ 2
  have hT_sz : ((T : ℤ).natAbs).size ≤ 4 * N + 20 := by
    have heq : (T : ℤ) = (512 : ℤ) * ((m + n : ℕ) : ℤ) * (s : ℤ) ^ 2 := by
      dsimp only [T]; push_cast; ring
    rw [heq]
    have h1 := Int.size_natAbs_mul_le ((512 : ℤ) * ((m + n : ℕ) : ℤ)) ((s : ℤ) ^ 2)
    have h2 := Int.size_natAbs_mul_le (512 : ℤ) ((m + n : ℕ) : ℤ)
    have h3 := Int.size_natAbs_pow_le (s : ℤ) 2
    have h512 : ((512 : ℤ).natAbs).size = 10 := by decide
    have hmn : (((m + n : ℕ) : ℤ).natAbs).size ≤ m + n := by
      rw [Int.natAbs_natCast]; exact nat_size_le_self (m + n)
    have hs_sz : ((s : ℤ).natAbs).size ≤ s := by
      rw [Int.natAbs_natCast]; exact nat_size_le_self s
    omega
  have h1 := Int.size_natAbs_mul_le (T : ℤ) (2 * ((m + n : ℕ) : ℤ) * (T : ℤ))
  have h2 := Int.size_natAbs_mul_le (2 * ((m + n : ℕ) : ℤ)) (T : ℤ)
  have h3 := Int.size_natAbs_mul_le (2 : ℤ) ((m + n : ℕ) : ℤ)
  have h2_sz : ((2 : ℤ).natAbs).size = 2 := by decide
  have hmn : (((m + n : ℕ) : ℤ).natAbs).size ≤ m + n := by
    rw [Int.natAbs_natCast]; exact nat_size_le_self (m + n)
  omega

end DescentSizeBounds

end Papers.arxiv_2204_11525
