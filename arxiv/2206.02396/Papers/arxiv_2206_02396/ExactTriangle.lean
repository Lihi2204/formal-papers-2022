module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.RealRAMSort
public import Papers.arxiv_2206_02396.ExactTriangleCase1
public import Papers.arxiv_2206_02396.ExactTriangleCase2Extract

/-!
# Exact `O(n log n)` Largest-Perimeter Triangle Algorithm (Theorem 1)

This module completes the formalization of **Theorem 1** (`thm:exacttri`, `main.tex:342-345`) of
Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`): the largest-perimeter
triangle contained in a 1.5D terrain `T` of `n` vertices can be computed in deterministic
`O(n log n)` time and `O(n)` space on the Real-RAM (`exactTriangleProg : Stmt true`).

The algorithm executes:
1. `case1Prog` (`O(n)` time, `O(n)` space): covers every base-grounded triangle with top vertex
   `c ∈ T.boundary` (Case (i) of Lemma 3).
2. `extractCase2ChordsProg` (`O(n)` time, `O(n)` space): extracts `N ≤ 4 * T.m` sound Case (ii)
   left and right chords into `(arrR 5 = X, arrR 6 = ab, arrR 7 = uv, arrN 1 = isL)`.
3. `case2DCProg` (`O(n log n)` time, `O(n)` space, pure algebraic `Stmt false`): sorts the chord
   indices by `X` using `mergeSortPermProg 5 2 3`, then runs `⌈log₂ N⌉` bottom-up CDQ
   divide-and-conquer levels, each calling `case2CrossPassStmt` (upper hull + linear-time
   two-pointer fractional optimizer) followed by `mergePassStmt 7 2 3` (merging `uv`-sorted blocks).

## Main definitions

* `Papers.arxiv_2206_02396.case2CrossPassStmt`: single `O(N)` bottom-up CDQ cross-optimization
  pass.
* `Papers.arxiv_2206_02396.case2DCProg`: pure algebraic `O(N log N)` CDQ divide-and-conquer
  solver.
* `Papers.arxiv_2206_02396.case2Prog`: complete `O(n log n)` Case (ii) solver (`Stmt false`).
* `Papers.arxiv_2206_02396.exactTriangleProg`: complete `O(n log n)` Theorem 1 program.

## Main results

* `Papers.arxiv_2206_02396.exec_case2DCProg`
* `Papers.arxiv_2206_02396.exec_exactTriangleProg`
* `Papers.arxiv_2206_02396.theorem_exact_largest_perimeter_triangle`: **Theorem 1**
  (`thm:exacttri`, `main.tex:342-345`).
-/

public section

namespace Papers.arxiv_2206_02396

open Set

private theorem one_sub_halfAngle_mul_pos {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    0 < 1 - halfAngleParam m * halfAngleParam n := by
  nlinarith [halfAngleParam_pos hm, halfAngleParam_lt_one hm,
    halfAngleParam_pos hn, halfAngleParam_lt_one hn]

/-! ## Block Permutation Utilities for Bottom-Up CDQ Divide-and-Conquer -/

/-- Canonical array view of a permutation `π : Equiv.Perm (Fin N)`. -/
private def permFun {N : ℕ} (π : Equiv.Perm (Fin N)) (p : ℕ) : ℕ :=
  if h : p < N then (π ⟨p, h⟩).val else 0

/-- Every `w`-block `[q * w, (q + 1) * w) ∩ [0, N)` of `ord` is a permutation of the same block
of the initial `X`-sorted permutation `π`. -/
private def BlockPermOf {N : ℕ} (π : Equiv.Perm (Fin N)) (ord : ℕ → ℕ) (w : ℕ) : Prop :=
  ∀ q, (arraySlice ord (min (q * w) N) (min ((q + 1) * w) N)).Perm
    (arraySlice (permFun π) (min (q * w) N) (min ((q + 1) * w) N))

private theorem blockPermOf_one {N : ℕ} {π : Equiv.Perm (Fin N)} {ord : ℕ → ℕ}
    (hord : ∀ i : Fin N, ord i.val = (π i).val) :
    BlockPermOf π ord 1 := by
  intro q
  have heq : arraySlice ord (min (q * 1) N) (min ((q + 1) * 1) N) =
      arraySlice (permFun π) (min (q * 1) N) (min ((q + 1) * 1) N) :=
    arraySlice_congr fun k _ hk ↦ by
      have hlt : k < N := by omega
      have h1 := hord ⟨k, hlt⟩
      simp only [permFun, hlt, ↓reduceDIte]
      exact h1
  rw [heq]

private theorem blockPermOf_double {N w : ℕ} {π : Equiv.Perm (Fin N)} {ord ord' : ℕ → ℕ}
    (hbp : BlockPermOf π ord w)
    (hmerge : ∀ q,
      (arraySlice ord' (min (q * (2 * w)) N) (min ((q + 1) * (2 * w)) N)).Perm
        (arraySlice ord (min (q * (2 * w)) N) (min ((q + 1) * (2 * w)) N))) :
    BlockPermOf π ord' (2 * w) := by
  intro q
  have hlo : q * (2 * w) = (2 * q) * w := by ring
  have hmid : (2 * q + 1) * w = q * (2 * w) + w := by ring
  have hhi : (q + 1) * (2 * w) = (2 * q + 2) * w := by ring
  have h1 : min (q * (2 * w)) N ≤ min ((2 * q + 1) * w) N :=
    min_le_min_right N (by nlinarith)
  have h2 : min ((2 * q + 1) * w) N ≤ min ((q + 1) * (2 * w)) N :=
    min_le_min_right N (by nlinarith)
  refine (hmerge q).trans ?_
  rw [← arraySlice_append ord h1 h2, ← arraySlice_append (permFun π) h1 h2]
  have hpL := hbp (2 * q)
  have hpR := hbp (2 * q + 1)
  have e1 : (2 * q) * w = q * (2 * w) := hlo.symm
  have e2 : (2 * q + 1 + 1) * w = (q + 1) * (2 * w) := by ring
  rw [e1] at hpL
  rw [e2] at hpR
  exact hpL.append hpR

private theorem blockPermOf_elem_in_range {N w q r : ℕ} {π : Equiv.Perm (Fin N)} {ord : ℕ → ℕ}
    (hbp : BlockPermOf π ord w)
    (hr1 : min (q * w) N ≤ r) (hr2 : r < min ((q + 1) * w) N) :
    ∃ p : Fin N, min (q * w) N ≤ p.val ∧ p.val < min ((q + 1) * w) N ∧ ord r = (π p).val := by
  have hmem : ord r ∈ arraySlice ord (min (q * w) N) (min ((q + 1) * w) N) :=
    mem_arraySlice_iff.mpr ⟨r, hr1, hr2, rfl⟩
  rw [(hbp q).mem_iff, mem_arraySlice_iff] at hmem
  obtain ⟨p, hp1, hp2, hpeq⟩ := hmem
  have hpN : p < N := hp2.trans_le (min_le_right _ _)
  refine ⟨⟨p, hpN⟩, hp1, hp2, ?_⟩
  simpa [permFun, hpN] using hpeq.symm

private theorem blockPermOf_exists_pos {N w q : ℕ} {π : Equiv.Perm (Fin N)} {ord : ℕ → ℕ}
    (hbp : BlockPermOf π ord w) {p : Fin N}
    (hp1 : min (q * w) N ≤ p.val) (hp2 : p.val < min ((q + 1) * w) N) :
    ∃ r, min (q * w) N ≤ r ∧ r < min ((q + 1) * w) N ∧ ord r = (π p).val := by
  have hmem : (π p).val ∈ arraySlice (permFun π) (min (q * w) N) (min ((q + 1) * w) N) :=
    mem_arraySlice_iff.mpr ⟨p.val, hp1, hp2, by simp [permFun, p.isLt]⟩
  rw [← (hbp q).mem_iff, mem_arraySlice_iff] at hmem
  exact hmem

/-! ## Level-`w` Cross-Optimization Pass (`case2CrossPassStmt`) -/

/-- Single `O(N)` bottom-up CDQ cross-optimization pass at block width `w = regN 2` (`N = regN 1`):
for every block `[lo, hi)` (`lo = q * 2w`, `mid = min (lo + w) N`, `hi = min (lo + 2w) N`) with
`mid < hi`, builds the upper hull of all `R`-chords in `[lo, mid)` and sweeps all `L`-chords in
`[mid, hi)` against it in linear time. -/
@[expose] def case2CrossPassStmt : Stmt false :=
  .seq (.setN 3 (.const 0))
    (.whileLoop (.nlt (.reg 3) (.reg 1)) (seqList [
      seqList [
        .setN 4 (.add (.reg 3) (.reg 2)),
        Stmt.ifThen (.nlt (.reg 1) (.reg 4)) (.setN 4 (.reg 1)),
        .setN 5 (.add (.reg 3) (.mul (.const 2) (.reg 2))),
        Stmt.ifThen (.nlt (.reg 1) (.reg 5)) (.setN 5 (.reg 1))
      ],
      Stmt.ifThen (.nlt (.reg 4) (.reg 5)) (seqList [
        .setN 10 (.reg 3),
        .setN 11 (.reg 4),
        buildUpperHullStmt,
        .setN 10 (.reg 4),
        .setN 11 (.reg 5),
        optCrossLinearStmt
      ]),
      .setN 3 (.add (.reg 3) (.mul (.const 2) (.reg 2)))
    ]))

/-- Exact Hoare rule for `case2CrossPassStmt`: preserves `BestTriInv T` and `arrN`/`arrR` (outside
`arrR 8, 9`), runs in `≤ 540 * N + 20` steps, and certifies the Case (ii) perimeter bound for every
pair `(p_R, p_L)` separated by a `w`-boundary (`p_R / (2w) = p_L / (2w)` and
`p_R / w < p_L / w`). -/
private theorem exec_case2CrossPassStmt {T : Terrain} {N w : ℕ} {π : Equiv.Perm (Fin N)}
    {σ₀ : RealRAMState}
    (hbest : BestTriInv T σ₀) (hbest_pos : 0 < σ₀.regR 0)
    (hN1 : σ₀.regN 1 = N) (hN2 : σ₀.regN 2 = w) (hw : 1 ≤ w)
    (hpool : Case2ChordPoolInv T N σ₀)
    (hX_sorted : ∀ p₁ p₂ : Fin N, p₁ ≤ p₂ → σ₀.arrR 5 (π p₁).val ≤ σ₀.arrR 5 (π p₂).val)
    (hbp : BlockPermOf π (σ₀.arrN 2) w)
    (huv_sorted : ∀ q, SliceSorted (σ₀.arrR 7) (σ₀.arrN 2) (min (q * w) N) (min ((q + 1) * w) N)) :
    ∃ σ' t, Exec case2CrossPassStmt σ₀ σ' t ∧
      BestTriInv T σ' ∧
      σ₀.regR 0 ≤ σ'.regR 0 ∧
      (∀ pR pL : Fin N,
        pR.val / (2 * w) = pL.val / (2 * w) → pR.val / w < pL.val / w →
        σ₀.arrN 1 (π pR).val = 0 → σ₀.arrN 1 (π pL).val = 1 →
        2 * (σ₀.arrR 6 (π pR).val - σ₀.arrR 6 (π pL).val) ≤
          σ'.regR 0 * (1 - σ₀.arrR 7 (π pL).val * σ₀.arrR 7 (π pR).val)) ∧
      σ'.regN 0 = σ₀.regN 0 ∧ σ'.regN 1 = N ∧ σ'.regN 2 = w ∧
      (∀ id : Fin 16, id ≠ 8 → id ≠ 9 →
        σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      σ'.highR 8 ≤ max (σ₀.highR 8) N ∧
      σ'.highR 9 ≤ max (σ₀.highR 9) N ∧
      t ≤ 540 * N + 20 := by
  let Inv : RealRAMState → Prop := fun σ ↦
    ∃ q : ℕ, σ.regN 3 = q * (2 * w) ∧
    BestTriInv T σ ∧ σ₀.regR 0 ≤ σ.regR 0 ∧
    (∀ pR pL : Fin N, pR.val / (2 * w) < q →
      pR.val / (2 * w) = pL.val / (2 * w) → pR.val / w < pL.val / w →
      σ₀.arrN 1 (π pR).val = 0 → σ₀.arrN 1 (π pL).val = 1 →
      2 * (σ₀.arrR 6 (π pR).val - σ₀.arrR 6 (π pL).val) ≤
        σ.regR 0 * (1 - σ₀.arrR 7 (π pL).val * σ₀.arrR 7 (π pR).val)) ∧
    σ.regN 0 = σ₀.regN 0 ∧ σ.regN 1 = N ∧ σ.regN 2 = w ∧
    (∀ id : Fin 16, id ≠ 8 → id ≠ 9 →
      σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
    σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN ∧
    σ.highR 8 ≤ max (σ₀.highR 8) N ∧
    σ.highR 9 ≤ max (σ₀.highR 9) N
  let s0 := σ₀.writeRegN 3 0
  have he0 : Exec (b := false) (.setN 3 (.const 0)) σ₀ s0 2 := .setN _ _ _
  have hInv0 : Inv s0 :=
    ⟨0, by simp [s0], hbest, le_refl _, fun _ _ h ↦ (Nat.not_lt_zero _ h).elim,
      by simp [s0], by simp [s0, hN1], by simp [s0, hN2],
      fun _ _ _ ↦ ⟨rfl, rfl⟩, rfl, rfl, le_max_left _ _, le_max_left _ _⟩
  let body : Stmt false := seqList [
    seqList [
      .setN 4 (.add (.reg 3) (.reg 2)),
      Stmt.ifThen (.nlt (.reg 1) (.reg 4)) (.setN 4 (.reg 1)),
      .setN 5 (.add (.reg 3) (.mul (.const 2) (.reg 2))),
      Stmt.ifThen (.nlt (.reg 1) (.reg 5)) (.setN 5 (.reg 1))
    ],
    Stmt.ifThen (.nlt (.reg 4) (.reg 5)) (seqList [
      .setN 10 (.reg 3),
      .setN 11 (.reg 4),
      buildUpperHullStmt,
      .setN 10 (.reg 4),
      .setN 11 (.reg 5),
      optCrossLinearStmt
    ]),
    .setN 3 (.add (.reg 3) (.mul (.const 2) (.reg 2)))
  ]
  have hstep : ∀ σ, Inv σ → evalB (.nlt (.reg 3) (.reg 1)) σ = true →
      ∃ σ' dt, Exec body σ σ' dt ∧ Inv σ' ∧ (N - σ'.regN 3) < (N - σ.regN 3) ∧
        (1 + costB (.nlt (.reg 3) (.reg 1))) + dt + 540 * (N - σ'.regN 3) ≤
          540 * (N - σ.regN 3) := by
    intro σ ⟨q, hq, hbest_σ, hge_σ, hdone_σ, hN0_σ, hN1_σ, hN2_σ, hAR_σ, hAN_σ, hHN_σ,
      hH8_σ, hH9_σ⟩ hct
    have hlt_N : σ.regN 3 < N := by simpa [evalN, hN1_σ] using hct
    let lo := q * (2 * w)
    let mid := min (lo + w) N
    let hi := min (lo + 2 * w) N
    have hlo_lt : lo < N := by dsimp only [lo]; rw [← hq]; exact hlt_N
    have hlo_le_mid : lo ≤ mid := le_min (by omega) hlo_lt.le
    have hmid_le_hi : mid ≤ hi := min_le_min_right N (by omega)
    have hhi_le_N : hi ≤ N := min_le_right _ _
    have hlo_eq : lo = min (2 * q * w) N := by
      have : 2 * q * w = lo := by dsimp only [lo]; ring
      rw [this, min_eq_left hlo_lt.le]
    have hmid_eq : mid = min ((2 * q + 1) * w) N := by
      have : (2 * q + 1) * w = lo + w := by dsimp only [lo]; ring
      rw [this]
    have hhi_eq : hi = min ((2 * q + 1 + 1) * w) N := by
      have : (2 * q + 1 + 1) * w = lo + 2 * w := by dsimp only [lo]; ring
      rw [this]
    -- Compute `regN 4 := mid`, `regN 5 := hi`:
    let a1 := (σ.writeRegN 4 mid).writeRegN 5 hi
    have he_bds : ∃ tb, Exec (b := false) (seqList [
        .setN 4 (.add (.reg 3) (.reg 2)),
        Stmt.ifThen (.nlt (.reg 1) (.reg 4)) (.setN 4 (.reg 1)),
        .setN 5 (.add (.reg 3) (.mul (.const 2) (.reg 2))),
        Stmt.ifThen (.nlt (.reg 1) (.reg 5)) (.setN 5 (.reg 1))]) σ a1 tb ∧ tb ≤ 28 := by
      let u1 := σ.writeRegN 4 (lo + w)
      have eu1 : Exec (b := false) (.setN 4 (.add (.reg 3) (.reg 2))) σ u1 4 := by
        have hv : evalN (.add (.reg 3) (.reg 2)) σ = lo + w := by simp [evalN, hq, hN2_σ, lo]
        dsimp only [u1]; rw [← hv]; exact .setN _ _ _
      have heu2 : ∃ t2, Exec (b := false)
          (Stmt.ifThen (.nlt (.reg 1) (.reg 4)) (.setN 4 (.reg 1))) u1
          (σ.writeRegN 4 mid) t2 ∧ t2 ≤ 7 := by
        by_cases h1 : N < lo + w
        · have hc : evalB (.nlt (.reg 1) (.reg 4)) u1 = true := by
            simp [evalN, u1, hN1_σ, h1]
          have es : Exec (b := false) (.setN 4 (.reg 1)) u1 (σ.writeRegN 4 mid) 2 := by
            have hv : evalN (.reg 1) u1 = mid := by
              simp [evalN, u1, hN1_σ, mid, min_eq_right h1.le]
            have hwr : u1.writeRegN 4 mid = σ.writeRegN 4 mid := by
              ext r <;> by_cases hr : r = 4 <;> simp [u1, hr]
            rw [← hwr, ← hv]; exact .setN _ _ _
          exact ⟨_, .iteTrue hc es, by decide⟩
        · have hc : evalB (.nlt (.reg 1) (.reg 4)) u1 = false := by
            simp [evalN, u1, hN1_σ, h1]
          have hEq : u1 = σ.writeRegN 4 mid := by
            simp [u1, mid, min_eq_left (not_lt.mp h1)]
          exact ⟨_, by rw [← hEq]; exact .iteFalse hc (.skip u1), by decide⟩
      obtain ⟨t2, eu2, ht2⟩ := heu2
      let u2 := σ.writeRegN 4 mid
      let u3 := u2.writeRegN 5 (lo + 2 * w)
      have eu3 : Exec (b := false)
          (.setN 5 (.add (.reg 3) (.mul (.const 2) (.reg 2)))) u2 u3 6 := by
        have hv : evalN (.add (.reg 3) (.mul (.const 2) (.reg 2))) u2 = lo + 2 * w := by
          simp [evalN, u2, hq, hN2_σ, lo]
        dsimp only [u3]; rw [← hv]; exact .setN _ _ _
      have heu4 : ∃ t4, Exec (b := false)
          (Stmt.ifThen (.nlt (.reg 1) (.reg 5)) (.setN 5 (.reg 1))) u3 a1 t4 ∧ t4 ≤ 7 := by
        by_cases h2 : N < lo + 2 * w
        · have hc : evalB (.nlt (.reg 1) (.reg 5)) u3 = true := by
            simp [evalN, u3, u2, hN1_σ, h2]
          have es : Exec (b := false) (.setN 5 (.reg 1)) u3 a1 2 := by
            have hv : evalN (.reg 1) u3 = hi := by
              simp [evalN, u3, u2, hN1_σ, hi, min_eq_right h2.le]
            have hwr : u3.writeRegN 5 hi = a1 := by
              ext r <;> by_cases hr : r = 5 <;> simp [u3, u2, a1, hr]
            rw [← hwr, ← hv]; exact .setN _ _ _
          exact ⟨_, .iteTrue hc es, by decide⟩
        · have hc : evalB (.nlt (.reg 1) (.reg 5)) u3 = false := by
            simp [evalN, u3, u2, hN1_σ, h2]
          have hEq : u3 = a1 := by simp [u3, u2, a1, hi, min_eq_left (not_lt.mp h2)]
          exact ⟨_, by rw [← hEq]; exact .iteFalse hc (.skip u3), by decide⟩
      obtain ⟨t4, eu4, ht4⟩ := heu4
      exact ⟨4 + (t2 + (6 + t4)), .seq eu1 (.seq eu2 (.seq eu3 eu4)), by omega⟩
    obtain ⟨tb, heb, htb⟩ := he_bds
    -- Cross-optimize `[lo, mid)` vs `[mid, hi)` if `mid < hi`:
    have hcross : ∃ a2 tc, Exec (b := false)
        (Stmt.ifThen (.nlt (.reg 4) (.reg 5)) (seqList [
          .setN 10 (.reg 3), .setN 11 (.reg 4), buildUpperHullStmt,
          .setN 10 (.reg 4), .setN 11 (.reg 5), optCrossLinearStmt])) a1 a2 tc ∧
        BestTriInv T a2 ∧ σ.regR 0 ≤ a2.regR 0 ∧
        (∀ pR pL : Fin N, pR.val / (2 * w) = q → pL.val / (2 * w) = q →
          pR.val / w < pL.val / w →
          σ₀.arrN 1 (π pR).val = 0 → σ₀.arrN 1 (π pL).val = 1 →
          2 * (σ₀.arrR 6 (π pR).val - σ₀.arrR 6 (π pL).val) ≤
            a2.regR 0 * (1 - σ₀.arrR 7 (π pL).val * σ₀.arrR 7 (π pR).val)) ∧
        a2.regN 0 = σ₀.regN 0 ∧ a2.regN 1 = N ∧ a2.regN 2 = w ∧ a2.regN 3 = lo ∧
        (∀ id : Fin 16, id ≠ 8 → id ≠ 9 →
          a2.arrR id = σ₀.arrR id ∧ a2.highR id = σ₀.highR id) ∧
        a2.arrN = σ₀.arrN ∧ a2.highN = σ₀.highN ∧
        a2.highR 8 ≤ max (σ₀.highR 8) N ∧ a2.highR 9 ≤ max (σ₀.highR 9) N ∧
        tc ≤ 380 * (hi - lo) + 106 := by
      by_cases hmh : mid < hi
      · have hc : evalB (.nlt (.reg 4) (.reg 5)) a1 = true := by simp [evalN, a1, hmh]
        let b1 := a1.writeRegN 10 lo
        let b2 := b1.writeRegN 11 mid
        have eb1 : Exec (b := false) (.setN 10 (.reg 3)) a1 b1 2 := by
          have hv : evalN (.reg 3) a1 = lo := by simp [evalN, a1, hq, lo]
          dsimp only [b1]; rw [← hv]; exact .setN _ _ _
        have eb2 : Exec (b := false) (.setN 11 (.reg 4)) b1 b2 2 := by
          have hv : evalN (.reg 4) b1 = mid := by simp [evalN, b1, a1]
          dsimp only [b2]; rw [← hv]; exact .setN _ _ _
        have h7_b2 : b2.arrR 7 = σ₀.arrR 7 := (hAR_σ 7 (by decide) (by decide)).1
        have hN_b2 : b2.arrN = σ₀.arrN := hAN_σ
        obtain ⟨b3, t3, eb3, hUH3, hRR3, hRN3, hAR3, hAN3, hHN3, hH8_3, hH9_3, ht3⟩ :=
          exec_buildUpperHullStmt (σ₀ := b2) (by simp [b2, b1]) (by simp [b2]) hlo_le_mid
            (fun p1 p2 hp1 hp12 hp2 ↦ by
              rw [h7_b2, hN_b2]
              exact huv_sorted (2 * q) p1 p2 (hlo_eq ▸ hp1) hp12 (hmid_eq ▸ hp2))
        let b4 := b3.writeRegN 10 mid
        let b5 := b4.writeRegN 11 hi
        have eb4 : Exec (b := false) (.setN 10 (.reg 4)) b3 b4 2 := by
          have hv : evalN (.reg 4) b3 = mid := by
            rw [evalN, hRN3 4 (by decide)]; simp [b2, b1, a1]
          dsimp only [b4]; rw [← hv]; exact .setN _ _ _
        have eb5 : Exec (b := false) (.setN 11 (.reg 5)) b4 b5 2 := by
          have hv : evalN (.reg 5) b4 = hi := by
            simp only [evalN, b4, RealRAMState.writeRegN_regN_ne _ (by decide : (5 : Fin 32) ≠ 10)]
            rw [hRN3 5 (by decide)]; simp [b2, b1, a1]
          dsimp only [b5]; rw [← hv]; exact .setN _ _ _
        have hmid_lt_N : mid < N := hmh.trans_le hhi_le_N
        let Xsplit := σ₀.arrR 5 (π ⟨mid, hmid_lt_N⟩).val
        have hAR_b5 : ∀ id : Fin 16, id ≠ 8 → id ≠ 9 →
            b5.arrR id = σ₀.arrR id ∧ b5.highR id = σ₀.highR id := fun id h8 h9 ↦ by
          change b3.arrR id = σ₀.arrR id ∧ b3.highR id = σ₀.highR id
          obtain ⟨p1, p2⟩ := hAR3 id h8 h9
          rw [p1, p2]; exact hAR_σ id h8 h9
        have hAN_b5 : b5.arrN = σ₀.arrN := hAN3.trans hAN_σ
        have hbest5 : BestTriInv T b5 := by
          have h06 : ∀ r : Fin 32, r.val < 7 → b5.regR r = σ.regR r := fun r hr ↦ by
            change b3.regR r = σ.regR r; exact hRR3 r (by omega)
          simpa [bestTriInv_iff, h06 0 (by decide), h06 1 (by decide), h06 2 (by decide),
            h06 3 (by decide), h06 4 (by decide), h06 5 (by decide), h06 6 (by decide)]
            using hbest_σ
        have h0_b5 : b5.regR 0 = σ.regR 0 := hRR3 0 (by decide)
        have hUH5 : UpperHullInv lo mid b5 :=
          upperHullInv_congr rfl rfl rfl rfl rfl rfl rfl hUH3
        have hR_snd : ∀ r, lo ≤ r → r < mid → b5.arrN 1 (b5.arrN 2 r) = 0 →
            ∃ R : Case2RightChord T,
              b5.arrR 6 (b5.arrN 2 r) = R.b ∧ b5.arrR 7 (b5.arrN 2 r) = halfAngleParam R.slope ∧
              R.xStart ≤ Xsplit := by
          intro r hr1 hr2 htag
          rw [hAN_b5] at htag ⊢
          rw [(hAR_b5 6 (by decide) (by decide)).1, (hAR_b5 7 (by decide) (by decide)).1]
          obtain ⟨p, _, hp2, hord_eq⟩ :=
            blockPermOf_elem_in_range hbp (hlo_eq ▸ hr1) (hmid_eq ▸ hr2)
          rw [hord_eq] at htag ⊢
          obtain ⟨R, hX, hb, hv⟩ := (hpool (π p).val (π p).isLt).2.2 htag
          refine ⟨R, hb, hv, ?_⟩
          rw [← hX]
          have hp_lt : p ≤ ⟨mid, hmid_lt_N⟩ := by
            rw [← hmid_eq] at hp2; exact Fin.le_def.mpr hp2.le
          exact hX_sorted p ⟨mid, hmid_lt_N⟩ hp_lt
        have hL_snd : ∀ r, mid ≤ r → r < hi → b5.arrN 1 (b5.arrN 2 r) = 1 →
            ∃ L : Case2LeftChord T,
              b5.arrR 6 (b5.arrN 2 r) = L.a ∧ b5.arrR 7 (b5.arrN 2 r) = halfAngleParam L.slope ∧
              Xsplit ≤ L.xEnd := by
          intro r hr1 hr2 htag
          rw [hAN_b5] at htag ⊢
          rw [(hAR_b5 6 (by decide) (by decide)).1, (hAR_b5 7 (by decide) (by decide)).1]
          obtain ⟨p, hp1, _, hord_eq⟩ :=
            blockPermOf_elem_in_range hbp (hmid_eq ▸ hr1) (hhi_eq ▸ hr2)
          rw [hord_eq] at htag ⊢
          obtain ⟨L, hX, ha, hu⟩ := (hpool (π p).val (π p).isLt).2.1 htag
          refine ⟨L, ha, hu, ?_⟩
          rw [← hX]
          have hp_ge : ⟨mid, hmid_lt_N⟩ ≤ p := by
            rw [← hmid_eq] at hp1; exact Fin.le_def.mpr hp1
          exact hX_sorted ⟨mid, hmid_lt_N⟩ p hp_ge
        obtain ⟨b6, t6, eb6, hbest6, hge6, hopt6, hAR6, hAN6, hHR6, hHN6, hRN6, ht6⟩ :=
          exec_optCrossLinearStmt hbest5 (h0_b5.symm ▸ (hbest_pos.trans_le hge_σ))
            (by simp [b5, b4]) (by simp [b5]) hmid_le_hi hUH5 hR_snd hL_snd
            (fun p1 p2 hp1 hp12 hp2 ↦ by
              rw [hAN_b5, (hAR_b5 7 (by decide) (by decide)).1]
              exact huv_sorted (2 * q + 1) p1 p2 (hmid_eq ▸ hp1) hp12 (hhi_eq ▸ hp2))
        have hq_le : b5.regN 12 ≤ mid - lo := hUH5.1
        have hcost_if : 1 + costB (.nlt (.reg 4) (.reg 5)) = 4 := rfl
        refine ⟨b6, _,
          .iteTrue hc (.seq eb1 (.seq eb2 (.seq eb3 (.seq eb4 (.seq eb5 eb6))))),
          hbest6, h0_b5 ▸ hge6, ?_,
          by rw [hRN6 0 (by decide)]; change b3.regN 0 = _
             rw [hRN3 0 (by decide)]; simp [b2, b1, a1, hN0_σ],
          by rw [hRN6 1 (by decide)]; change b3.regN 1 = _
             rw [hRN3 1 (by decide)]; simp [b2, b1, a1, hN1_σ],
          by rw [hRN6 2 (by decide)]; change b3.regN 2 = _
             rw [hRN3 2 (by decide)]; simp [b2, b1, a1, hN2_σ],
          by rw [hRN6 3 (by decide)]; change b3.regN 3 = _
             rw [hRN3 3 (by decide)]; simp [b2, b1, a1, hq, lo],
          fun id h8 h9 ↦ by rw [hAR6, hHR6]; exact hAR_b5 id h8 h9,
          hAN6.trans hAN_b5, hHN6.trans (hHN3.trans hHN_σ),
          by rw [hHR6]; change b3.highR 8 ≤ _; exact hH8_3.trans (max_le hH8_σ
            (le_max_of_le_right (by omega))),
          by rw [hHR6]; change b3.highR 9 ≤ _; exact hH9_3.trans (max_le hH9_σ
            (le_max_of_le_right (by omega))),
          by omega⟩
        intro pR pL hqR hqL hdiv htagR htagL
        have hpR_lo : lo ≤ pR.val := by
          have := Nat.div_mul_le_self pR.val (2 * w); rw [hqR] at this; exact this
        have hpL_hi : pL.val < hi := by
          have h1 : pL.val < lo + 2 * w := by
            have := Nat.lt_div_mul_add (a := pL.val) (b := 2 * w) (by omega)
            rw [hqL] at this; dsimp only [lo]; linarith
          exact lt_min h1 pL.isLt
        have hdivR : pR.val / w = 2 * q := by
          have h1 : pR.val / (2 * w) = (pR.val / w) / 2 := by
            rw [Nat.div_div_eq_div_mul, mul_comm]
          have h2 : pL.val / (2 * w) = (pL.val / w) / 2 := by
            rw [Nat.div_div_eq_div_mul, mul_comm]
          omega
        have hdivL : pL.val / w = 2 * q + 1 := by
          have h1 : pR.val / (2 * w) = (pR.val / w) / 2 := by
            rw [Nat.div_div_eq_div_mul, mul_comm]
          have h2 : pL.val / (2 * w) = (pL.val / w) / 2 := by
            rw [Nat.div_div_eq_div_mul, mul_comm]
          omega
        have hpR_lt_mid : pR.val < mid := by
          have h1 : pR.val < (2 * q + 1) * w := by
            have := Nat.lt_div_mul_add (a := pR.val) (b := w) (by omega)
            rw [hdivR] at this; linarith
          rw [hmid_eq]; exact lt_min h1 pR.isLt
        have hpL_ge_mid : mid ≤ pL.val := by
          have h1 : (2 * q + 1) * w ≤ pL.val := by
            have := Nat.div_mul_le_self pL.val w; rw [hdivL] at this; exact this
          rw [hmid_eq]; exact (min_le_left _ _).trans h1
        obtain ⟨rR, hrR1, hrR2, hordR⟩ :=
          blockPermOf_exists_pos hbp (hlo_eq ▸ hpR_lo) (hmid_eq ▸ hpR_lt_mid)
        obtain ⟨rL, hrL1, hrL2, hordL⟩ :=
          blockPermOf_exists_pos hbp (hmid_eq ▸ hpL_ge_mid) (hhi_eq ▸ hpL_hi)
        have hopt := hopt6 rL (hmid_eq ▸ hrL1) (hhi_eq ▸ hrL2)
          (by rw [hAN_b5, hordL]; exact htagL) rR (hlo_eq ▸ hrR1) (hmid_eq ▸ hrR2)
          (by rw [hAN_b5, hordR]; exact htagR)
        rw [hAN_b5, (hAR_b5 6 (by decide) (by decide)).1,
          (hAR_b5 7 (by decide) (by decide)).1, hordL, hordR] at hopt
        exact hopt
      · -- `mid = hi`: no pairs can split across `mid`!
        have hc : evalB (.nlt (.reg 4) (.reg 5)) a1 = false := by simp [evalN, a1, hmh]
        have hcost_if : 1 + costB (.nlt (.reg 4) (.reg 5)) = 4 := rfl
        refine ⟨a1, _, .iteFalse hc (.skip a1), hbest_σ, le_refl _, ?_,
          by simp [a1, hN0_σ], by simp [a1, hN1_σ], by simp [a1, hN2_σ], by simp [a1, hq, lo],
          hAR_σ, hAN_σ, hHN_σ, hH8_σ, hH9_σ, by omega⟩
        intro pR pL hqR hqL hdiv
        exfalso
        have hmid_ge_N : N ≤ lo + w := by
          have h1 : hi ≤ mid := not_lt.mp hmh
          dsimp only [mid, hi] at h1; omega
        have hdivL : pL.val / w = 2 * q + 1 := by
          have h1 : pR.val / (2 * w) = (pR.val / w) / 2 := by
            rw [Nat.div_div_eq_div_mul, mul_comm]
          have h2 : pL.val / (2 * w) = (pL.val / w) / 2 := by
            rw [Nat.div_div_eq_div_mul, mul_comm]
          omega
        have h1 : (2 * q + 1) * w ≤ pL.val := by
          have := Nat.div_mul_le_self pL.val w; rw [hdivL] at this; exact this
        have h2 : (2 * q + 1) * w = lo + w := by dsimp only [lo]; ring
        have := pL.isLt; omega
    obtain ⟨a2, tc, hec, hbest2, hge2, hcov2, hN0_2, hN1_2, hN2_2, hN3_2, hAR2, hAN2, hHN2,
      hH8_2, hH9_2, htc⟩ := hcross
    -- Advance `regN 3 := lo + 2 * w = (q + 1) * (2 * w)`:
    let a3 := a2.writeRegN 3 ((q + 1) * (2 * w))
    have ea3 : Exec (b := false)
        (.setN 3 (.add (.reg 3) (.mul (.const 2) (.reg 2)))) a2 a3 6 := by
      have hv : evalN (.add (.reg 3) (.mul (.const 2) (.reg 2))) a2 = (q + 1) * (2 * w) := by
        simp only [evalN, hN3_2, hN2_2, lo]; ring
      dsimp only [a3]; rw [← hv]; exact .setN _ _ _
    have hdiff : (N - σ.regN 3) - (N - a3.regN 3) = hi - lo := by
      have h1 : (q + 1) * (2 * w) = lo + 2 * w := by dsimp only [lo]; ring
      simp only [a3, RealRAMState.writeRegN_regN_self, h1, hq]
      change (N - lo) - (N - (lo + 2 * w)) = min (lo + 2 * w) N - lo; omega
    have hpos : 1 ≤ hi - lo := by dsimp only [hi]; omega
    have hcost_g : 1 + costB (.nlt (.reg 3) (.reg 1)) = 4 := rfl
    refine ⟨a3, tb + (tc + 6), .seq heb (.seq hec ea3),
      ⟨q + 1, by simp [a3], hbest2, hge_σ.trans hge2, ?_,
        by simp [a3, hN0_2], by simp [a3, hN1_2], by simp [a3, hN2_2],
        hAR2, hAN2, hHN2, hH8_2, hH9_2⟩,
      by omega, by omega⟩
    intro pR pL hltq hqeq hdiv htagR htagL
    rcases Nat.lt_succ_iff_lt_or_eq.mp hltq with hlt | heq
    · have hprev := hdone_σ pR pL hlt hqeq hdiv htagR htagL
      obtain ⟨R, _, _, hvR⟩ := (hpool (π pR).val (π pR).isLt).2.2 htagR
      obtain ⟨L, _, _, huL⟩ := (hpool (π pL).val (π pL).isLt).2.1 htagL
      have hden : 0 < 1 - σ₀.arrR 7 (π pL).val * σ₀.arrR 7 (π pR).val := by
        rw [huL, hvR]; exact one_sub_halfAngle_mul_pos L.slope_pos R.slope_pos
      exact hprev.trans (mul_le_mul_of_nonneg_right hge2 hden.le)
    · exact hcov2 pR pL heq (hqeq.symm.trans heq) hdiv htagR htagL
  obtain ⟨σf, tw, hew, ⟨qf, hqf, hbestf, hgef, hdonef, hN0f, hN1f, hN2f, hARf, hANf, hHNf,
    hH8f, hH9f⟩, hgf, htw⟩ :=
    exec_while_potential Inv (fun σ ↦ N - σ.regN 3) (fun σ ↦ 540 * (N - σ.regN 3)) hstep s0 hInv0
  have hgeN : N ≤ qf * (2 * w) := by
    have : ¬ σf.regN 3 < N := by simpa [evalN, hN1f] using hgf
    omega
  have hcost_g : 1 + costB (.nlt (.reg 3) (.reg 1)) = 4 := rfl
  refine ⟨σf, _, .seq he0 hew, hbestf, hgef, ?_, hN0f, hN1f, hN2f, hARf, hANf, hHNf, hH8f, hH9f,
    by simp only [s0, RealRAMState.writeRegN_regN_self, Nat.sub_zero] at htw; omega⟩
  intro pR pL hqeq hdiv htagR htagL
  have hltq : pR.val / (2 * w) < qf := by
    by_contra hge; push Not at hge
    have h1 : qf * (2 * w) ≤ pR.val := (Nat.mul_le_mul_right _ hge).trans (Nat.div_mul_le_self _ _)
    have := pR.isLt; omega
  exact hdonef pR pL hltq hqeq hdiv htagR htagL

/-! ## Complete Pure Algebraic `O(N log N)` CDQ Solver (`case2DCProg`) -/

/-- Pure algebraic Real-RAM (`Stmt false`) `O(N log N)` bottom-up CDQ divide-and-conquer solver for
Case (ii) of Theorem 1: sorts `0..N-1` (`N = regN 20`) by `arrR 5 = X` into `arrN 2 = ord`, then
runs `⌈log₂ N⌉` doubling levels alternating `case2CrossPassStmt` and `mergePassStmt 7 2 3`. -/
@[expose] def case2DCProg : Stmt false :=
  seqList [
    mergeSortPermProg 5 2 3,
    .setN 1 (.reg 20),
    .setN 2 (.const 1),
    .whileLoop (.nlt (.reg 2) (.reg 1)) (seqList [
      case2CrossPassStmt,
      .setN 20 (.reg 1),
      .setN 21 (.reg 2),
      mergePassStmt 7 2 3,
      .setN 2 (.mul (.const 2) (.reg 2))
    ])
  ]

/-- Exact verification of `case2DCProg`: preserves `BestTriInv T`, certifies the Case (ii)
perimeter inequality for EVERY `(iL, iR)` pair with `X[iR] < X[iL]`, runs in
`≤ 1100 * N * (Nat.clog 2 N + 1) + 150` steps and `≤ max (high) N` space. -/
theorem exec_case2DCProg {T : Terrain} {σ₀ : RealRAMState}
    (hbest : BestTriInv T σ₀) (hbest_pos : 0 < σ₀.regR 0)
    (hpool : Case2ChordPoolInv T (σ₀.regN 20) σ₀) :
    let N := σ₀.regN 20
    ∃ σ' t, Exec case2DCProg σ₀ σ' t ∧
      BestTriInv T σ' ∧
      σ₀.regR 0 ≤ σ'.regR 0 ∧
      (∀ iL iR, iL < N → iR < N →
        σ₀.arrN 1 iL = 1 → σ₀.arrN 1 iR = 0 →
        σ₀.arrR 5 iR < σ₀.arrR 5 iL →
        2 * (σ₀.arrR 6 iR - σ₀.arrR 6 iL) ≤
          σ'.regR 0 * (1 - σ₀.arrR 7 iL * σ₀.arrR 7 iR)) ∧
      (∀ id : Fin 16, σ'.highR id ≤ max (σ₀.highR id) N) ∧
      (∀ id : Fin 16, σ'.highN id ≤ max (σ₀.highN id) N) ∧
      t ≤ 1100 * N * (Nat.clog 2 N + 1) + 150 := by
  intro N
  -- Step 1: sort `0..N-1` by `X = arrR 5` into `arrN 2` using `arrN 3`:
  obtain ⟨s1, t1, e1, ⟨π, hπ⟩, hX_ord, hRN1, hRR1, hAR1, hHR1, hAN1, hH2_1, hH3_1, ht1⟩ :=
    exec_mergeSortPermProg 5 2 3 (by decide) σ₀
  have hX_sorted : ∀ p₁ p₂ : Fin N, p₁ ≤ p₂ → σ₀.arrR 5 (π p₁).val ≤ σ₀.arrR 5 (π p₂).val :=
    fun p₁ p₂ hp ↦ by simpa [hπ] using hX_ord p₁ p₂ hp
  let s2 := s1.writeRegN 1 N
  let s3 := s2.writeRegN 2 1
  have e2 : Exec (b := false) (.setN 1 (.reg 20)) s1 s2 2 := by
    have hv : evalN (.reg 20) s1 = N := hRN1 20 (by decide)
    dsimp only [s2]; rw [← hv]; exact .setN _ _ _
  have e3 : Exec (b := false) (.setN 2 (.const 1)) s2 s3 2 := .setN _ _ _
  -- Outer doubling loop invariant at depth `d` (`w = 2 ^ d`):
  let LevelInv : RealRAMState → Prop := fun σ ↦
    ∃ d : ℕ, d ≤ Nat.clog 2 N ∧ σ.regN 1 = N ∧ σ.regN 2 = 2 ^ d ∧
    BestTriInv T σ ∧ σ₀.regR 0 ≤ σ.regR 0 ∧
    BlockPermOf π (σ.arrN 2) (2 ^ d) ∧
    (∀ q, SliceSorted (σ₀.arrR 7) (σ.arrN 2) (min (q * 2 ^ d) N) (min ((q + 1) * 2 ^ d) N)) ∧
    (∀ pR pL : Fin N, pR < pL → pR.val / 2 ^ d = pL.val / 2 ^ d →
      σ₀.arrN 1 (π pR).val = 0 → σ₀.arrN 1 (π pL).val = 1 →
      2 * (σ₀.arrR 6 (π pR).val - σ₀.arrR 6 (π pL).val) ≤
        σ.regR 0 * (1 - σ₀.arrR 7 (π pL).val * σ₀.arrR 7 (π pR).val)) ∧
    (∀ id : Fin 16, id ≠ 8 → id ≠ 9 →
      σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
    (∀ id : Fin 16, id ≠ 2 → id ≠ 3 →
      σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highR 8 ≤ max (σ₀.highR 8) N ∧ σ.highR 9 ≤ max (σ₀.highR 9) N ∧
    σ.highN 2 ≤ max (σ₀.highN 2) N ∧ σ.highN 3 ≤ max (σ₀.highN 3) N
  have hInv3 : LevelInv s3 := by
    refine ⟨0, Nat.zero_le _, by simp [s3, s2], by simp [s3],
      by simpa [bestTriInv_iff, s3, s2, hRR1] using hbest, by simp [s3, s2, hRR1],
      blockPermOf_one hπ, ?_, ?_,
      fun id _ _ ↦ ⟨by simp [s3, s2, hAR1], by simp [s3, s2, hHR1]⟩,
      fun id h2 h3 ↦ by simpa [s3, s2] using hAN1 id h2 h3,
      by simp [s3, s2, hHR1], by simp [s3, s2, hHR1],
      by simpa [s3, s2] using hH2_1, by simpa [s3, s2] using hH3_1⟩
    · intro q p1 p2 hp1 hp12 hp2
      simp only [pow_zero, mul_one] at hp1 hp2
      have : p1 = p2 := by omega
      subst this; exact le_refl _
    · intro pR pL hlt heq
      simp only [pow_zero, Nat.div_one] at heq
      have : pR.val < pL.val := hlt; omega
  -- Induction on remaining levels `k = Nat.clog 2 N - d`:
  let loopBody : Stmt false := seqList [
    case2CrossPassStmt,
    .setN 20 (.reg 1),
    .setN 21 (.reg 2),
    mergePassStmt 7 2 3,
    .setN 2 (.mul (.const 2) (.reg 2))
  ]
  have houter : ∀ (k : ℕ) (σ : RealRAMState), LevelInv σ →
      (∀ d, σ.regN 2 = 2 ^ d → Nat.clog 2 N - d ≤ k) →
      ∃ σ' t, Exec (.whileLoop (.nlt (.reg 2) (.reg 1)) loopBody) σ σ' t ∧
        LevelInv σ' ∧ N ≤ σ'.regN 2 ∧ t ≤ (780 * N + 80) * k + 4 := by
    intro k
    induction k with
    | zero =>
      intro σ hI hrem
      have hI_saved := hI
      obtain ⟨d, _, hN1, hN2, _⟩ := hI
      have hd_eq : d = Nat.clog 2 N := by have := hrem d hN2; omega
      have hgeN : N ≤ 2 ^ d := by rw [hd_eq]; exact Nat.le_pow_clog (by decide) N
      have hcf : evalB (.nlt (.reg 2) (.reg 1)) σ = false := by
        simp [evalN, hN1, hN2, not_lt.mpr hgeN]
      exact ⟨σ, 4, .whileFalse hcf, hI_saved, by omega, by omega⟩
    | succ k ih =>
      intro σ hI hrem
      have hI_saved := hI
      obtain ⟨d, hd, hN1, hN2, hbest_σ, hge_σ, hbp_σ, huv_σ, hdone_σ, hAR_σ, hAN_σ,
        hH8_σ, hH9_σ, hH2_σ, hH3_σ⟩ := hI
      by_cases hlt : 2 ^ d < N
      · have hct : evalB (.nlt (.reg 2) (.reg 1)) σ = true := by
          simp [evalN, hN1, hN2, hlt]
        have hd_lt : d < Nat.clog 2 N := by
          by_contra hge; push Not at hge
          have : N ≤ 2 ^ d := (Nat.le_pow_clog (by decide) N).trans
            (Nat.pow_le_pow_right (by decide) hge)
          omega
        have hpool_σ : Case2ChordPoolInv T N σ := by
          intro i hi
          rw [(hAN_σ 1 (by decide) (by decide)).1,
            (hAR_σ 5 (by decide) (by decide)).1,
            (hAR_σ 6 (by decide) (by decide)).1,
            (hAR_σ 7 (by decide) (by decide)).1]
          exact hpool i hi
        have hX_σ : ∀ p₁ p₂ : Fin N, p₁ ≤ p₂ → σ.arrR 5 (π p₁).val ≤ σ.arrR 5 (π p₂).val := by
          rw [(hAR_σ 5 (by decide) (by decide)).1]; exact hX_sorted
        have huv_σ' : ∀ q, SliceSorted (σ.arrR 7) (σ.arrN 2)
            (min (q * 2 ^ d) N) (min ((q + 1) * 2 ^ d) N) := by
          rw [(hAR_σ 7 (by decide) (by decide)).1]; exact huv_σ
        obtain ⟨a1, t_c, he_c, hbest1, hge1, hcov1, _, hN1_1, hN2_1, hAR1, hAN1, hHN1,
          hH8_1, hH9_1, ht_c⟩ :=
          exec_case2CrossPassStmt hbest_σ (hbest_pos.trans_le hge_σ) hN1 hN2 Nat.one_le_two_pow
            hpool_σ hX_σ hbp_σ huv_σ'
        let a2 := a1.writeRegN 20 N
        let a3 := a2.writeRegN 21 (2 ^ d)
        have he_20 : Exec (b := false) (.setN 20 (.reg 1)) a1 a2 2 := by
          have hv : evalN (.reg 1) a1 = N := hN1_1
          dsimp only [a2]; rw [← hv]; exact .setN _ _ _
        have he_21 : Exec (b := false) (.setN 21 (.reg 2)) a2 a3 2 := by
          have hv : evalN (.reg 2) a2 = 2 ^ d := by simp [evalN, a2, hN2_1]
          dsimp only [a3]; rw [← hv]; exact .setN _ _ _
        have h7_a3 : a3.arrR 7 = σ₀.arrR 7 := by
          change a1.arrR 7 = σ₀.arrR 7
          rw [(hAR1 7 (by decide) (by decide)).1, (hAR_σ 7 (by decide) (by decide)).1]
        have hN_a3 : a3.arrN 2 = σ.arrN 2 := by change a1.arrN 2 = _; rw [hAN1]
        obtain ⟨a4, t_m, he_m, huv4, hblpm4, _, hRN4, hRR4, hAR4, hHR4, hAN4,
          hH2_4, hH3_4, ht_m⟩ :=
          exec_mergePassStmt 7 2 3 (by decide) a3
            (by rw [show a3.regN 21 = 2 ^ d from RealRAMState.writeRegN_regN_self _ _ _]
                exact Nat.one_le_two_pow)
            (by simpa [a3, a2, h7_a3, hN_a3] using huv_σ)
        let a5 := a4.writeRegN 2 (2 ^ (d + 1))
        have he_dbl : Exec (b := false) (.setN 2 (.mul (.const 2) (.reg 2))) a4 a5 4 := by
          have hv : evalN (.mul (.const 2) (.reg 2)) a4 = 2 ^ (d + 1) := by
            have h2 : a4.regN 2 = 2 ^ d := (hRN4 2 (by decide)).trans (by simp [a3, a2, hN2_1])
            simp only [evalN, h2, pow_succ']
          dsimp only [a5]; rw [← hv]; exact .setN _ _ _
        have hpow : 2 * 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ']
        have hInv5 : LevelInv a5 := by
          refine ⟨d + 1, by omega,
            by simp [a5, hRN4 1 (by decide), a3, a2, hN1_1], by simp [a5],
            by simpa [bestTriInv_iff, a5, hRR4, a3, a2] using hbest1,
            hge_σ.trans (by simpa [a5, hRR4, a3, a2] using hge1),
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← hpow]
            exact blockPermOf_double hbp_σ (by simpa [a5, a3, a2, hN_a3] using hblpm4)
          · rw [← hpow]; simpa [a5, a3, a2, h7_a3] using huv4
          · intro pR pL hltp hdiv2 htagR htagL
            simp only [a5, RealRAMState.writeRegN_regR, hRR4, a3, a2]
            have hdiv_step : ∀ x, x / 2 ^ (d + 1) = (x / 2 ^ d) / 2 := fun x ↦ by
              rw [Nat.div_div_eq_div_mul, pow_succ]
            by_cases hsame : pR.val / 2 ^ d = pL.val / 2 ^ d
            · have hprev := hdone_σ pR pL hltp hsame htagR htagL
              obtain ⟨R, _, _, hvR⟩ := (hpool (π pR).val (π pR).isLt).2.2 htagR
              obtain ⟨L, _, _, huL⟩ := (hpool (π pL).val (π pL).isLt).2.1 htagL
              have hden : 0 < 1 - σ₀.arrR 7 (π pL).val * σ₀.arrR 7 (π pR).val := by
                rw [huL, hvR]; exact one_sub_halfAngle_mul_pos L.slope_pos R.slope_pos
              exact hprev.trans (mul_le_mul_of_nonneg_right hge1 hden.le)
            · have hle_div : pR.val / 2 ^ d ≤ pL.val / 2 ^ d := Nat.div_le_div_right hltp.le
              have hlt_div : pR.val / 2 ^ d < pL.val / 2 ^ d := lt_of_le_of_ne hle_div hsame
              have hq_eq : pR.val / (2 * 2 ^ d) = pL.val / (2 * 2 ^ d) := by rwa [hpow]
              have hc := hcov1 pR pL hq_eq hlt_div
                (by rw [(hAN_σ 1 (by decide) (by decide)).1]; exact htagR)
                (by rw [(hAN_σ 1 (by decide) (by decide)).1]; exact htagL)
              rw [(hAR_σ 6 (by decide) (by decide)).1, (hAR_σ 7 (by decide) (by decide)).1] at hc
              exact hc
          · intro id h8 h9
            change a4.arrR id = σ₀.arrR id ∧ a4.highR id = σ₀.highR id
            rw [hAR4, hHR4]
            change a1.arrR id = σ₀.arrR id ∧ a1.highR id = σ₀.highR id
            obtain ⟨p1, p2⟩ := hAR1 id h8 h9
            rw [p1, p2]; exact hAR_σ id h8 h9
          · intro id h2 h3
            change a4.arrN id = σ₀.arrN id ∧ a4.highN id = σ₀.highN id
            obtain ⟨p1, p2⟩ := hAN4 id h2 h3
            rw [p1, p2]; change a1.arrN id = _ ∧ a1.highN id = _
            rw [hAN1, hHN1]; exact hAN_σ id h2 h3
          · change a4.highR 8 ≤ _; rw [hHR4]
            exact hH8_1.trans (max_le hH8_σ (le_max_right _ _))
          · change a4.highR 9 ≤ _; rw [hHR4]
            exact hH9_1.trans (max_le hH9_σ (le_max_right _ _))
          · change a4.highN 2 ≤ _; simp only [a3, a2, RealRAMState.writeRegN_regN_ne _
              (by decide : (20 : Fin 32) ≠ 21), RealRAMState.writeRegN_regN_self,
              RealRAMState.writeRegN_highN, hHN1] at hH2_4
            exact hH2_4.trans (max_le hH2_σ (le_max_right _ _))
          · change a4.highN 3 ≤ _; simp only [a3, a2, RealRAMState.writeRegN_regN_ne _
              (by decide : (20 : Fin 32) ≠ 21), RealRAMState.writeRegN_regN_self,
              RealRAMState.writeRegN_highN, hHN1] at hH3_4
            exact hH3_4.trans (max_le hH3_σ (le_max_right _ _))
        obtain ⟨σ', tr, her, hInv', hge', htr⟩ := ih a5 hInv5 (fun d' hd' ↦ by
          have h2 : 2 ^ d' = 2 ^ (d + 1) := by simpa [a5] using hd'.symm
          have heq : d' = d + 1 := Nat.pow_right_injective (by decide : 1 < 2) h2
          have := hrem d hN2; omega)
        have hN_a3_eq : a3.regN 20 = N := by simp [a3, a2]
        rw [hN_a3_eq] at ht_m
        have hcost : 1 + costB (.nlt (.reg 2) (.reg 1)) = 4 := rfl
        have hmul : (780 * N + 80) * (k + 1) = (780 * N + 80) * k + (780 * N + 80) := by ring
        refine ⟨σ', _, .whileTrue hct (.seq he_c (.seq he_20 (.seq he_21 (.seq he_m he_dbl)))) her,
          hInv', hge', by omega⟩
      · have hcf : evalB (.nlt (.reg 2) (.reg 1)) σ = false := by
          simp [evalN, hN1, hN2, hlt]
        exact ⟨σ, 4, .whileFalse hcf, hI_saved, by omega, by omega⟩
  obtain ⟨σf, tw, hew, ⟨df, _, _, hN2f, hbestf, hgef, _, _, hdonef, hARf, hANf,
    hH8f, hH9f, hH2f, hH3f⟩, hgeN, htw⟩ :=
    houter (Nat.clog 2 N) s3 hInv3 (fun _ _ ↦ Nat.sub_le _ _)
  have hge_pow : N ≤ 2 ^ df := by omega
  refine ⟨σf, _, .seq e1 (.seq e2 (.seq e3 hew)), hbestf, hgef, ?_, ?_, ?_, ?_⟩
  · intro iL iR hiL hiR htagL htagR hXlt
    let pL := π.symm ⟨iL, hiL⟩
    let pR := π.symm ⟨iR, hiR⟩
    have hπL : (π pL).val = iL := by simp [pL]
    have hπR : (π pR).val = iR := by simp [pR]
    have hp_lt : pR < pL := by
      by_contra hge; push Not at hge
      have h1 := hX_sorted pL pR hge
      rw [hπL, hπR] at h1; linarith
    have hdiv_eq : pR.val / 2 ^ df = pL.val / 2 ^ df := by
      rw [Nat.div_eq_of_lt (pR.isLt.trans_le hge_pow), Nat.div_eq_of_lt (pL.isLt.trans_le hge_pow)]
    have hc := hdonef pR pL hp_lt hdiv_eq (by rwa [hπR]) (by rwa [hπL])
    rwa [hπL, hπR] at hc
  · intro id
    by_cases h8 : id = 8
    · subst h8; exact hH8f
    · by_cases h9 : id = 9
      · subst h9; exact hH9f
      · rw [(hARf id h8 h9).2]; exact le_max_left _ _
  · intro id
    by_cases h2 : id = 2
    · subst h2; exact hH2f
    · by_cases h3 : id = 3
      · subst h3; exact hH3f
      · rw [(hANf id h2 h3).2]; exact le_max_left _ _
  · have hlog_le : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
    have h1 : (780 * N + 80) * Nat.clog 2 N = 780 * N * Nat.clog 2 N + 80 * Nat.clog 2 N := by ring
    have h2 : 1100 * N * (Nat.clog 2 N + 1) = 1100 * N * Nat.clog 2 N + 1100 * N := by ring
    have h3 : 250 * N * (Nat.clog 2 N + 1) = 250 * N * Nat.clog 2 N + 250 * N := by ring
    nlinarith

/-! ## Complete Exact Theorem 1 Program (`exactTriangleProg`) and Main Theorem -/

/-- Complete pure algebraic `O(n log n)` Case (ii) solver (`Stmt false`). -/
@[expose] def case2Prog : Stmt false :=
  .seq extractCase2ChordsProg case2DCProg

/-- Complete `O(n log n)`-time, `O(n)`-space Real-RAM program (`Stmt true`) for **Theorem 1**
(`thm:exacttri`, `main.tex:342-345`): runs Case (i) boundary scan `case1Prog` followed by Case (ii)
interior chord extraction & CDQ divide-and-conquer `case2Prog.lift`, leaving an optimal triangle
`(a, b, c)` in `regR 1..6` and `maxTrianglePerimeter T` in `regR 0`. -/
@[expose] def exactTriangleProg : Stmt true :=
  .seq case1Prog case2Prog.lift

/-- Helper: if an interior apex `c ∉ T.boundary` has two distinct terrain vertices on the leg
`segment ℝ a c` (with `a ∈ T.base`, `a 0 ≤ c 0`), then necessarily `a 0 < c 0` (a vertical leg
below an interior point cannot pass through any terrain vertex). -/
private theorem base_x_lt_interior_apex_x {T : Terrain} {a c : Point}
    (ha : a ∈ T.base) (hc_reg : c ∈ T.region) (hc_nbd : c ∉ T.boundary)
    (hle : a 0 ≤ c 0)
    (h2v : ∃ v₁ v₂ : Point, v₁ ∈ T.vertices ∧ v₂ ∈ T.vertices ∧ v₁ ≠ v₂ ∧
      v₁ ∈ segment ℝ a c ∧ v₂ ∈ segment ℝ a c) :
    a 0 < c 0 := by
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hc_xL : T.leftX < c 0 := lt_of_le_of_ne hc_reg.1 fun h ↦
    hc_nbd (Or.inr ⟨hc_reg, Or.inl h.symm⟩)
  have hc_xR : c 0 < T.rightX := lt_of_le_of_ne hc_reg.2.1 fun h ↦
    hc_nbd (Or.inr ⟨hc_reg, Or.inr h⟩)
  have hc_yU : c 1 < T.upperEnv (c 0) := lt_of_le_of_ne hc_reg.2.2.2 fun h ↦
    hc_nbd (Or.inl (Or.inr ⟨hc_reg.1, hc_reg.2.1, h⟩))
  obtain ⟨v₁, _, hv₁, _, _, hs₁, _⟩ := h2v
  obtain ⟨t, ⟨ht0, ht1⟩, hvx, hvy⟩ := mem_segment_iff_exists_t.mp hs₁
  have hvx_eq : v₁ 0 = c 0 := by rw [hvx, heq]; ring
  have hvy_le : v₁ 1 ≤ c 1 := by rw [hvy, ha.2.2]; nlinarith [hc_reg.2.2.1]
  rw [T.mem_vertices_iff] at hv₁
  rcases hv₁ with rfl | rfl | ⟨i, rfl⟩
  · simp only [Terrain.leftBase_zero] at hvx_eq; linarith
  · simp only [Terrain.rightBase_zero] at hvx_eq; linarith
  · simp only [Terrain.upperVertex_zero, Terrain.upperVertex_one] at hvx_eq hvy_le
    rw [← T.upperEnv_knot i, hvx_eq] at hvy_le
    linarith

/-- Full correctness, `O(n log n)` step bound, and `O(n)` peak-space bound of
`exactTriangleProg`. -/
theorem exec_exactTriangleProg (T : Terrain) :
    ∃ σ' steps, Exec exactTriangleProg (RealRAMState.ofTerrain T) σ' steps ∧
      let a := mkPt (σ'.regR 1) (σ'.regR 2)
      let b := mkPt (σ'.regR 3) (σ'.regR 4)
      let c := mkPt (σ'.regR 5) (σ'.regR 6)
      IsLargestPerimeterTriangle T a b c ∧
      σ'.regR 0 = maxTrianglePerimeter T ∧
      steps ≤ 20000 * T.vertexCount * (Nat.clog 2 T.vertexCount + 1) ∧
      σ'.liveSpace ≤ 130 * T.vertexCount := by
  -- Phase 1: Case (i) boundary scan (`O(m)` time & space):
  obtain ⟨s1, t1, e1, hbest1, h0_1, hcov1, hN0_1, h01_1, hHR1, hHN1, ht1⟩ := exec_case1Prog T
  -- Phase 2a: Case (ii) chord extraction (`O(m)` time & space):
  obtain ⟨s2, t2, e2, hN_le, hpool2, hcov2_chords, _, hRR2, hHR2, hHN2, ht2⟩ :=
    exec_extractCase2ChordsProg T s1 hN0_1 h01_1 hHR1 hHN1
  have hbest2 : BestTriInv T s2 := by
    simpa [bestTriInv_iff, hRR2 0 (by decide), hRR2 1 (by decide), hRR2 2 (by decide),
      hRR2 3 (by decide), hRR2 4 (by decide), hRR2 5 (by decide), hRR2 6 (by decide)] using hbest1
  have h0_2_eq : s2.regR 0 = s1.regR 0 := hRR2 0 (by decide)
  have hbest2_pos : 0 < s2.regR 0 := by rw [h0_2_eq]; linarith [T.leftX_lt_rightX]
  -- Phase 2b: Case (ii) CDQ divide-and-conquer (`O(m log m)` time, `O(m)` space):
  obtain ⟨s3, t3, e3, hbest3, hge3, hcov3, hHR3, hHN3, ht3⟩ :=
    exec_case2DCProg hbest2 hbest2_pos hpool2
  -- Optimality: compare `s3.regR 0` against a base-grounded largest-perimeter triangle:
  obtain ⟨a, b, c, hopt, ha_b, hb_b, hab_le⟩ := exists_largestPerimeterTriangle_base_on_base T
  have hmax_le : maxTrianglePerimeter T ≤ s3.regR 0 := by
    rw [← hopt.2]
    rcases largestPerimeterTriangle_on_base_characterization hopt ha_b hb_b hab_le with
      ⟨hc_bnd, _, _⟩ | ⟨hc_nbd, h2L, h2R, _⟩
    · exact (hcov1 a b c hopt.1 ha_b hb_b hc_bnd).trans (h0_2_eq ▸ hge3)
    · obtain ⟨⟨hac_le, hcb_le⟩, _, _⟩ := base_angles_le_pi_div_two hopt ha_b hb_b hab_le
      obtain ⟨_, hc_pos⟩ := largestPerimeterTriangle_base_nondegenerate hopt ha_b hb_b hab_le
      have hvis := (triangleInTerrain_iff_visible T a b c).mp hopt.1
      have hc_reg : c ∈ T.region := hvis.2.1 (right_mem_segment ℝ b c)
      have hac : a 0 < c 0 := base_x_lt_interior_apex_x ha_b hc_reg hc_nbd hac_le h2L
      have hcb : c 0 < b 0 := by
        have hb' : reflectX b ∈ T.reflect.base := (T.mem_reflect_base b).mpr hb_b
        have hc_reg' : reflectX c ∈ T.reflect.region := (T.mem_reflect_region c).mpr hc_reg
        have hc_nbd' : reflectX c ∉ T.reflect.boundary := fun h ↦
          hc_nbd ((T.mem_reflect_boundary c).mp h)
        have h2R' : ∃ v₁ v₂ : Point, v₁ ∈ T.reflect.vertices ∧ v₂ ∈ T.reflect.vertices ∧ v₁ ≠ v₂ ∧
            v₁ ∈ segment ℝ (reflectX b) (reflectX c) ∧
            v₂ ∈ segment ℝ (reflectX b) (reflectX c) := by
          obtain ⟨w₁, w₂, hw₁, hw₂, hne, hs₁, hs₂⟩ := h2R
          refine ⟨reflectX w₁, reflectX w₂, (T.mem_reflect_vertices w₁).mpr hw₁,
            (T.mem_reflect_vertices w₂).mpr hw₂,
            fun h ↦ hne (by simpa using congrArg reflectX h), ?_, ?_⟩
          · obtain ⟨t, ht, hx, hy⟩ := mem_segment_iff_exists_t.mp hs₁
            exact mem_segment_iff_exists_t.mpr ⟨t, ht, by simp [hx]; ring,
              by simp [hy]⟩
          · obtain ⟨t, ht, hx, hy⟩ := mem_segment_iff_exists_t.mp hs₂
            exact mem_segment_iff_exists_t.mpr ⟨t, ht, by simp [hx]; ring,
              by simp [hy]⟩
        have hlt' := base_x_lt_interior_apex_x hb' hc_reg' hc_nbd'
          (by simp; linarith) h2R'
        simp only [reflectX_zero] at hlt'; linarith
      obtain ⟨iL, iR, hiL, hiR, htagL, htagR, hXlt, habL, habR, huvL, huvR⟩ :=
        hcov2_chords a b c ha_b hb_b hc_reg hc_nbd hac hcb hvis.2.2.symm hvis.2.1 h2L h2R
      have hbd := hcov3 iL iR hiL hiR htagL htagR hXlt
      rw [habL, habR, huvL, huvR] at hbd
      set m := c 1 / (c 0 - a 0)
      set n := c 1 / (b 0 - c 0)
      have hm : 0 < m := div_pos hc_pos (sub_pos.mpr hac)
      have hn : 0 < n := div_pos hc_pos (sub_pos.mpr hcb)
      have hden : 0 < 1 - halfAngleParam m * halfAngleParam n :=
        one_sub_halfAngle_mul_pos hm hn
      have ha_eq : a = mkPt (a 0) 0 := point_ext rfl ha_b.2.2
      have hb_eq : b = mkPt (b 0) 0 := point_ext rfl hb_b.2.2
      have hc_eq : c = case2Apex (a 0) (b 0) m n := by
        have hdxL : c 0 - a 0 ≠ 0 := (sub_pos.mpr hac).ne'
        have hdxR : b 0 - c 0 ≠ 0 := (sub_pos.mpr hcb).ne'
        have hmn : m + n ≠ 0 := (add_pos hm hn).ne'
        have hba : b 0 - a 0 ≠ 0 := by linarith
        apply point_ext
        · simp only [case2Apex_zero, m, n]
          field_simp [hdxL, hdxR, hmn]; ring
        · simp only [case2Apex_one, m, n]
          field_simp [hdxL, hdxR, hmn]; ring
      rw [ha_eq, hb_eq, hc_eq, case2_triangle_perimeter_eq (hac.trans hcb) hm hn]
      exact (div_le_iff₀ hden).mpr hbd
  have hbest3_eq : s3.regR 0 = maxTrianglePerimeter T :=
    le_antisymm (hbest3.2.2.2 ▸ trianglePerimeter_le_max hbest3.1) hmax_le
  -- Asymptotic time `O(n log n)` and space `O(n)` bounds in terms of `T.vertexCount`:
  have hvc := T.vertexCount_bounds
  have hvc3 := T.three_le_vertexCount
  have hm_ge1 : 1 ≤ T.m := T.hm
  have hspace : s3.liveSpace ≤ 130 * T.vertexCount := by
    have h1 := RealRAMState.liveSpace_le_of_uniform_high s3 (MR := 4 * T.m + 1) (MN := 4 * T.m + 1)
      (fun id ↦ (hHR3 id).trans (max_le (hHR2 id) (by omega)))
      (fun id ↦ (hHN3 id).trans (max_le (hHN2 id) (by omega)))
    omega
  have hsteps : t1 + (t2 + t3) ≤ 20000 * T.vertexCount * (Nat.clog 2 T.vertexCount + 1) := by
    have hN_vc : s2.regN 20 ≤ 4 * T.vertexCount := by omega
    have hclog : Nat.clog 2 (s2.regN 20) ≤ Nat.clog 2 T.vertexCount + 2 := by
      have h1 : s2.regN 20 ≤ 2 ^ (Nat.clog 2 T.vertexCount + 2) := by
        have h2 := Nat.le_pow_clog (by decide : 1 < 2) T.vertexCount
        calc s2.regN 20 ≤ 4 * T.vertexCount := hN_vc
          _ ≤ 4 * 2 ^ Nat.clog 2 T.vertexCount := Nat.mul_le_mul_left 4 h2
          _ = 2 ^ (Nat.clog 2 T.vertexCount + 2) := by rw [pow_add]; ring
      exact Nat.clog_le_of_le_pow h1
    have ht3' : t3 ≤ 1100 * (4 * T.vertexCount) * (Nat.clog 2 T.vertexCount + 3) + 150 := by
      have h1 : 1100 * s2.regN 20 * (Nat.clog 2 (s2.regN 20) + 1) ≤
          1100 * (4 * T.vertexCount) * (Nat.clog 2 T.vertexCount + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 1100 hN_vc) (by omega)
      omega
    have hlin : t1 + t2 ≤ 6300 * T.vertexCount + 800 := by omega
    set L := Nat.clog 2 T.vertexCount
    have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
    nlinarith
  exact ⟨s3, t1 + (t2 + t3), Exec.seq e1 (Exec.seq e2 e3).lift,
    ⟨hbest3.1, hbest3.2.2.2.trans hbest3_eq⟩, hbest3_eq, hsteps, hspace⟩

/-- **Theorem 1 (`thm:exacttri`, `main.tex:342-345`)**: the largest-perimeter triangle contained in
a 1.5D terrain `T` of `n` vertices can be computed in deterministic `O(n log n)` time and `O(n)`
space on the Real-RAM (`exactTriangleProg : Stmt true`), outputting optimal triangle vertices
`(a, b, c)` in `regR 1..6` and `maxTrianglePerimeter T` in `regR 0`. -/
theorem theorem_exact_largest_perimeter_triangle :
    ∃ (prog : Stmt true) (C₁ C₂ : ℕ), ∀ T : Terrain,
      ∃ σ' steps, Exec prog (RealRAMState.ofTerrain T) σ' steps ∧
        let a := mkPt (σ'.regR 1) (σ'.regR 2)
        let b := mkPt (σ'.regR 3) (σ'.regR 4)
        let c := mkPt (σ'.regR 5) (σ'.regR 6)
        IsLargestPerimeterTriangle T a b c ∧
        σ'.regR 0 = maxTrianglePerimeter T ∧
        steps ≤ C₁ * T.vertexCount * (Nat.clog 2 T.vertexCount + 1) ∧
        σ'.liveSpace ≤ C₂ * T.vertexCount :=
  ⟨exactTriangleProg, 20000, 130, exec_exactTriangleProg⟩

end Papers.arxiv_2206_02396
