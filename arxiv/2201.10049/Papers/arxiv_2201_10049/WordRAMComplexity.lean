module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Wang, Jinyao Xie, Jiongzhi Zheng,
   Kun He, "An Efficient Algorithm for the Partitioning Min-Max Weighted Matching Problem",
   arXiv:2201.10049, https://arxiv.org/abs/2201.10049. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.Hungarian.MemLayout
public import CslibFrontier.Algorithms.WordRAM.Hungarian.Programs
public import Papers.arxiv_2201_10049.KMM
import CslibFrontier.Algorithms.WordRAM.Hungarian.Argmin
import CslibFrontier.Algorithms.WordRAM.Hungarian.Augment
import CslibFrontier.Algorithms.WordRAM.Hungarian.Dual
import CslibFrontier.Algorithms.WordRAM.Hungarian.Extend
import CslibFrontier.Algorithms.WordRAM.Hungarian.Init
import CslibFrontier.Foundations.Data.Matrix.PairChunks
import Mathlib.Tactic.Linarith

/-!
# Machine-Checked `O(n²)` Word-RAM Complexity of KM-M (`arXiv:2201.10049`, Sections 1 & 5.2)

Constructs a standard-basis 28-register Word-RAM program `kmMWordRAMCode` directly atop the
subroutines of `CslibFrontier.Algorithms.WordRAM.Hungarian` (`initPhaseCode`, `argminCode`,
`dualCode`, `extendCode`, `augmentCode`), proving that a single incremental KM-M matching phase
after increasing the cost of one matched edge `(u, v)` runs in at most
`kmMTime n = 99 n² + 69 n + 33 = O(n²)` Word-RAM instructions and leaves a certified
minimum-cost perfect matching of the updated cost matrix in memory.

Comparing against `Cslib.Algorithms.WordRAM.Hungarian.hungarianTime n = 99 n³ + 91 n² + 58 n + 52`
(`O(n³)`), we obtain the exact factor-`n` separation `n * kmMTime n ≤ hungarianTime n` for all `n`,
formalizing the paper's central algorithmic complexity improvement from `O(n³)` to `O(n²)`
(`main.tex:211`, `main.tex:272`, `main.tex:587`).

## Main definitions

* `colShiftCost`: adds `d = -z[v] ≥ 0` uniformly across column `v` of the updated cost matrix,
  preserving the set of minimum-cost perfect matchings while restoring `free_z_zero` for unsigned
  Word-RAM potential bounds.
* `kmMWordRAMCode`: `O(n²)` Word-RAM incremental KM-M program updating `(u, v)`, shifting
  column `v`, and running a single alternating-tree phase rooted at `u`.
* `kmMTime`: explicit instruction bound `99 n² + 69 n + 33`.

## Main results

* `isMinCostPerfectMatching_colShiftCost_iff`: column shifting preserves minimum-cost perfect
  matchings.
* `exec_kmMWordRAMCode`: machine-checked `O(n²)` Word-RAM execution and optimality theorem for
  KM-M, producing a certified `IsMinCostPerfectMatching` for the updated edge cost `C'` and
  preserving `HgOuterBound` / `OuterMem` for subsequent iterations.
* `mul_kmMTime_le_hungarianTime`: exact factor-`n` complexity separation
  `n * kmMTime n ≤ hungarianTime n` for every `n : ℕ`.
-/

public section

namespace Papers.arxiv_2201_10049

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.Hungarian
open Cslib.Algorithms.WordRAM.Hungarian.Reg

/-! ### Column-shift invariance and `HgOuterBound` restoration -/

section ColumnShift

variable {n : ℕ}

/-- Add a uniform nonnegative shift `d` to column `v` of a cost matrix `C'`. -/
@[expose] def colShiftCost (C' : Fin n × Fin n → ℕ) (v : Fin n) (d : ℕ) : Fin n × Fin n → ℕ :=
  fun e => if e.2 = v then C' e + d else C' e

/-- Adding a constant `d` to column `v` increases the cost of every perfect matching by exactly
`d`, because every perfect matching covers column `v` once. -/
theorem matchingCost_colShiftCost (C' : Fin n × Fin n → ℕ) (v : Fin n) (d : ℕ)
    {M : Finset (Fin n × Fin n)} (hM : IsPerfectMatching (fun _ => true) M) :
    matchingCost (fun p => (colShiftCost C' v d p : ℤ)) M =
      matchingCost (fun p => (C' p : ℤ)) M + (d : ℤ) := by
  obtain ⟨u₀, hu₀⟩ := mem_matchedRight.mp (hM.2.2 ▸ Finset.mem_univ v)
  have hsplit : ∀ e : Fin n × Fin n, (colShiftCost C' v d e : ℤ) =
      (C' e : ℤ) + if e.2 = v then (d : ℤ) else 0 := by
    intro e
    unfold colShiftCost
    by_cases hv : e.2 = v
    · rw [ite_eq_left hv, ite_eq_left hv, Nat.cast_add]
    · rw [ite_eq_right hv, ite_eq_right hv, add_zero]
  unfold matchingCost
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (u₀, v)]
  · simp
  · intro e he hne
    have hve : e.2 ≠ v := by
      intro hveq
      apply hne
      have hu : e.1 = u₀ := hM.1.2.2 e.1 u₀ v (hveq ▸ he) hu₀
      exact Prod.ext hu hveq
    rw [ite_eq_right hve]
  · intro hnot; exact absurd hu₀ hnot

/-- Shifting column `v` by `d` preserves minimum-cost perfect matchings. -/
theorem isMinCostPerfectMatching_colShiftCost_iff (C' : Fin n × Fin n → ℕ) (v : Fin n) (d : ℕ)
    (M : Finset (Fin n × Fin n)) :
    IsMinCostPerfectMatching (fun _ => true) (fun p => (colShiftCost C' v d p : ℤ)) M ↔
      IsMinCostPerfectMatching (fun _ => true) (fun p => (C' p : ℤ)) M := by
  constructor <;> rintro ⟨hM, hopt⟩ <;> refine ⟨hM, fun M' hM' => ?_⟩
  · have h := hopt M' hM'
    rw [matchingCost_colShiftCost C' v d hM, matchingCost_colShiftCost C' v d hM'] at h
    omega
  · have h := hopt M' hM'
    rw [matchingCost_colShiftCost C' v d hM, matchingCost_colShiftCost C' v d hM']
    omega

/-- After increasing `C (u, v)` to `CNew` (`C (u, v) ≤ CNew ≤ W'`), shifting column `v` by
`d = (-vget z v).toNat`, setting `z'[v] = 0`, and unmatching `(u, v)`, the resulting state
satisfies `HgOuterBound` with weight bound `W' + W`. -/
theorem hgOuterBound_after_colShift {W W' : ℕ} {C : Fin n × Fin n → ℕ}
    {y z : Vector ℤ n} {mate : Vector (Option (Fin n)) n}
    (hCW : ∀ i j, C (i, j) ≤ W)
    (hWW' : W ≤ W')
    (hOB : HgOuterBound (fun p => (C p : ℤ)) W y z mate)
    (hSat : matchedLeft (mateMatching mate) = Finset.univ)
    {u v : Fin n} (huv : vget mate v = some u)
    {CNew : ℕ} (hge : C (u, v) ≤ CNew) (hle : CNew ≤ W') :
    let C' := updateEdgeWeight C u v CNew
    let d := (-vget z v).toNat
    let CShift := colShiftCost C' v d
    (∀ i j, CShift (i, j) ≤ W' + W) ∧
      HgOuterBound (fun p => (CShift p : ℤ)) (W' + W) y (vset z v 0) (vset mate v none) ∧
      u ∉ matchedLeft (mateMatching (vset mate v none)) ∧
      insert u (matchedLeft (mateMatching (vset mate v none))) = Finset.univ := by
  intro C' d CShift
  have hzv := hOB.z_bounds v
  have hd_cast : (d : ℤ) = -vget z v := by
    simp only [d]; omega
  have hd_le : d ≤ W := by
    simp only [d]; omega
  have hC'_le : ∀ i j, C' (i, j) ≤ W' := by
    intro i j
    by_cases he : (i, j) = (u, v)
    · cases he; simpa [C', updateEdgeWeight_self] using hle
    · rw [show C' (i, j) = C (i, j) from updateEdgeWeight_ne C CNew he]
      exact (hCW i j).trans hWW'
  have hCShift_le : ∀ i j, CShift (i, j) ≤ W' + W := by
    intro i j
    unfold CShift colShiftCost
    split_ifs
    · have := hC'_le i j; omega
    · have := hC'_le i j; omega
  have hmem' : ∀ i j, (i, j) ∈ mateMatching (vset mate v none) ↔
      (i, j) ≠ (u, v) ∧ (i, j) ∈ mateMatching mate := by
    intro i j
    rw [mem_mateMatching, mem_mateMatching]
    rcases eq_or_ne j v with rfl | hne
    · simp only [vget_vset_self, reduceCtorEq, false_iff, not_and]
      intro hne' hm
      exact hne' (Prod.ext (Option.some.inj (hm.symm.trans huv)) rfl)
    · rw [vget_vset_ne _ _ hne.symm]
      have hpair : (i, j) ≠ (u, v) := fun h => hne (congrArg Prod.snd h)
      simp [hpair]
  have hM' : IsMatching (fun _ => true) (mateMatching (vset mate v none)) := by
    refine ⟨fun _ _ => rfl, fun i j₁ j₂ h₁ h₂ => ?_, fun i₁ i₂ j h₁ h₂ => ?_⟩
    · exact hOB.matching.2.1 i j₁ j₂ ((hmem' i j₁).mp h₁).2 ((hmem' i j₂).mp h₂).2
    · exact hOB.matching.2.2 i₁ i₂ j ((hmem' i₁ j).mp h₁).2 ((hmem' i₂ j).mp h₂).2
  have hR_univ : matchedRight (mateMatching mate) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [card_matchedRight hOB.matching, ← card_matchedLeft hOB.matching, hSat, Finset.card_univ]
  have hOB' : HgOuterBound (fun p => (CShift p : ℤ)) (W' + W) y (vset z v 0)
      (vset mate v none) := by
    refine ⟨⟨hM', fun i j => ?_, fun i j hm => ?_⟩, fun i => ?_, fun j => ?_, fun j hm => ?_⟩
    · unfold hgRed CShift colShiftCost
      rcases eq_or_ne j v with rfl | hne
      · simp only [↓reduceIte, vget_vset_self, Nat.cast_add, hd_cast]
        have hf := hOB.feas i j
        unfold hgRed at hf
        dsimp only at hf
        by_cases hi : i = u
        · subst hi
          simp only [C', updateEdgeWeight_self]
          omega
        · have hne' : (i, j) ≠ (u, j) := fun h => hi (congrArg Prod.fst h)
          simp only [C', updateEdgeWeight_ne C CNew hne']
          omega
      · simp only [hne, ↓reduceIte, vget_vset_ne _ _ hne.symm]
        have hne' : (i, j) ≠ (u, v) := fun h => hne (congrArg Prod.snd h)
        simp only [C', updateEdgeWeight_ne C CNew hne']
        exact hOB.feas i j
    · have hpair := (hmem' i j).mp (mem_mateMatching.mpr hm)
      have hne : j ≠ v := by
        intro hjv; subst hjv
        simp [vget_vset_self] at hm
      unfold hgRed CShift colShiftCost
      simp only [hne, ↓reduceIte, vget_vset_ne _ _ hne.symm, C',
        updateEdgeWeight_ne C CNew hpair.1]
      exact hOB.tight i j (mem_mateMatching.mp hpair.2)
    · have := hOB.y_bounds i; omega
    · rcases eq_or_ne j v with rfl | hne
      · simp [vget_vset_self]
      · rw [vget_vset_ne _ _ hne.symm]; have := hOB.z_bounds j; omega
    · rcases eq_or_ne j v with rfl | hne
      · simp [vget_vset_self]
      · rw [vget_vset_ne _ _ hne.symm] at hm
        obtain ⟨i₀, hi₀⟩ := mem_matchedRight.mp (hR_univ ▸ Finset.mem_univ j)
        exact absurd (mem_mateMatching.mp hi₀) (by simp [hm])
  have hu_free : u ∉ matchedLeft (mateMatching (vset mate v none)) := by
    intro hmem
    obtain ⟨j, hj⟩ := mem_matchedLeft.mp hmem
    have hp := (hmem' u j).mp hj
    have hjv : j = v := hOB.matching.2.1 u j v hp.2 (mem_mateMatching.mpr huv)
    exact hp.1 (Prod.ext rfl hjv)
  have hIns : insert u (matchedLeft (mateMatching (vset mate v none))) = Finset.univ := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hi : i = u
    · exact .inl hi
    · right
      obtain ⟨j, hj⟩ := mem_matchedLeft.mp (hSat ▸ Finset.mem_univ i)
      refine mem_matchedLeft.mpr ⟨j, (hmem' i j).mpr ⟨fun heq => hi (congrArg Prod.fst heq), hj⟩⟩
  exact ⟨hCShift_le, hOB', hu_free, hIns⟩

end ColumnShift

/-! ### `O(n²)` Word-RAM KM-M Program -/

section WordRAMProgram

/-- Unmatch row `rr` (`v := rowMate[rr]`), write new edge cost `C[rr, v] := rdelta`, load
`d := nz[v]` into `rdelta`, zero `nz[v]`, and clear `colMate[v]` and `rowMate[rr]` to `n`. -/
private def kmMUnmatchCode : Code .standard 28 := ram[
  addr ← baseRowMate + rr; rj1 ← *addr;
  addr ← rr * rn; addr ← addr + rj1; addr ← baseC + addr; *addr ← rdelta;
  addr ← baseNZ + rj1; rdelta ← *addr; *addr ← zero;
  addr ← baseColMate + rj1; *addr ← rn;
  addr ← baseRowMate + rr; *addr ← rn ]

/-- Add `rdelta` to entry `(idx, rj1)` of the in-memory cost matrix `C`. -/
private def kmMShiftColBody : Code .standard 28 := ram[
  addr ← idx * rn; addr ← addr + rj1; addr ← baseC + addr;
  val ← *addr; val ← val + rdelta; *addr ← val;
  idx ← idx + one ]

/-- Add `rdelta` to every entry in column `rj1` of `C` in `O(n)` instructions. -/
private def kmMShiftColCode : Code .standard 28 :=
  .seq (ram[ idx ← #0 ]) (.loop (.lt idx rn) kmMShiftColBody)

/-- One tree-growing or augmenting round of the single KM-M phase (identical to
`Cslib.Algorithms.WordRAM.Hungarian.Core`'s round body, built from public subroutines). -/
private def kmMRoundBody : Code .standard 28 :=
  .seq argminCode
    (.seq dualCode
      (.seq (ram[ addr ← baseColMate + rj1; ri0 ← *addr ])
        (ram[ if ri0 = rn then [ ⟪augmentCode⟫ ] else [ ⟪extendCode⟫ ] ])))

/-- Single `O(n²)` alternating-tree matching phase rooted at free row `rr`. -/
def kmMPhaseCode : Code .standard 28 :=
  .seq initPhaseCode (.loop (.eq augmented zero) kmMRoundBody)

/-- Complete `O(n²)` Word-RAM KM-M incremental update program: unmatch row `rr`, install new edge
cost `rdelta`, shift column `v` by `nz[v]`, and execute a single augmenting phase `kmMPhaseCode`. -/
def kmMWordRAMCode : Code .standard 28 :=
  .seq kmMUnmatchCode (.seq kmMShiftColCode kmMPhaseCode)

/-- Exact Word-RAM instruction bound for `kmMWordRAMCode`: `99 n² + 69 n + 33 = O(n²)`. -/
@[expose] def kmMTime (n : ℕ) : ℕ :=
  99 * n ^ 2 + 69 * n + 33

private theorem pair_index_inj {n : ℕ} {i j u v : Fin n}
    (h : i.val * n + j.val = u.val * n + v.val) : (i, j) = (u, v) := by
  have hj := j.isLt
  have hv := v.isLt
  have hi : i.val = u.val := by nlinarith
  exact Prod.ext (Fin.ext hi) (Fin.ext (by nlinarith))

private theorem exec_kmMUnmatchCode {w n bC M W W' : ℕ} {C : Fin n × Fin n → ℕ}
    {y₀ z₀ : Vector ℤ n} {mate₀ : Vector (Option (Fin n)) n}
    (hOB : HgOuterBound (fun p => (C p : ℤ)) W y₀ z₀ mate₀)
    {u v : Fin n} (huv : vget mate₀ v = some u) {CNew : ℕ}
    (x : Data 28) (hb : BaseRegs n bC M x)
    (hC : CostMem bC C x.mem) (hOM : OuterMem bC y₀ z₀ mate₀ x.mem)
    (hu_reg : x.regs rr = u.val) (hc_reg : x.regs rdelta = CNew)
    (hfit : Fits w (bC + n * n + 8 * n + 2 * (W' + W) + 2)) :
    ∃ y, ExecWithin w kmMUnmatchCode x y 13 ∧
      (∀ i : Fin 28, i.val < 17 → y.regs i = x.regs i) ∧
      y.regs rj1 = v.val ∧
      y.regs rdelta = (-vget z₀ v).toNat ∧
      CostMem bC (updateEdgeWeight C u v CNew) y.mem ∧
      OuterMem bC y₀ (vset z₀ v 0) (vset mate₀ v none) y.mem ∧
      (∀ a, a < bC ∨ bC + n * n + 8 * n + 1 ≤ a → y.mem a = x.mem a) := by
  have hu_lt : u.val < n := u.isLt
  have hv_lt : v.val < n := v.isLt
  have huv_lt : u.val * n + v.val < n * n := Cslib.Matrix.pairIndex_lt (u, v)
  have hf1 : Fits w (bC + n * n + 7 * n + 1 + u.val) := hfit.of_le (by omega)
  have hf2 : Fits w (u.val * n) := hfit.of_le (by omega)
  have hf3 : Fits w (u.val * n + v.val) := hfit.of_le (by omega)
  have hf4 : Fits w (bC + (u.val * n + v.val)) := hfit.of_le (by omega)
  have hf5 : Fits w (bC + n * n + n + v.val) := hfit.of_le (by omega)
  have hf6 : Fits w (bC + n * n + 2 * n + v.val) := hfit.of_le (by omega)
  have hrm_u : x.mem (bC + n * n + 7 * n + 1 + u.val) = v.val := hOM.hrow_some v u huv
  have hnz_v : x.mem (bC + n * n + n + v.val) = (-vget z₀ v).toNat := hOM.hnz v
  have hne_c_nz : bC + n * n + n + v.val ≠ bC + (u.val * n + v.val) := by omega
  refine WP.exists_execWithin ?_
  unfold kmMUnmatchCode
  wram_exec [hb.hbaseRowMate, hb.hrn, hb.hbaseC, hb.hbaseNZ, hb.hzero, hb.hbaseColMate,
    hu_reg, hc_reg, hrm_u, hnz_v, hne_c_nz, hf1, hf2, hf3, hf4, hf5, hf6]
  refine ⟨fun i hi => by wram_simp, by wram_simp, by wram_simp, ?_, ?_, ?_⟩
  · intro i j
    have hij_lt : i.val * n + j.val < n * n := Cslib.Matrix.pairIndex_lt (i, j)
    by_cases he : (i, j) = (u, v)
    · cases he
      wram_simp [updateEdgeWeight_self]
    · have h4 : bC + (i.val * n + j.val) ≠ bC + (u.val * n + v.val) := by
        intro heq
        exact he (pair_index_inj (by omega))
      wram_simp [h4, updateEdgeWeight_ne C CNew he, hC i j]
  · refine ⟨fun i => ?_, fun j => ?_, fun j => ?_, fun j i hm => ?_, fun i hall => ?_⟩
    · have hi := i.isLt
      wram_simp [hOM.hy i]
    · have hj := j.isLt
      rcases eq_or_ne j v with rfl | hne
      · wram_simp [vget_vset_self]
        rfl
      · have hne_val : j.val ≠ v.val := fun h => hne (Fin.ext h)
        wram_simp [hne_val, vget_vset_ne _ _ hne.symm, hOM.hnz j]
    · have hj := j.isLt
      rcases eq_or_ne j v with rfl | hne
      · wram_simp [vget_vset_self, encodeOptFin]
      · have hne_val : j.val ≠ v.val := fun h => hne (Fin.ext h)
        wram_simp [hne_val, vget_vset_ne _ _ hne.symm, hOM.hcol j]
    · have hi := i.isLt
      have hjv : j ≠ v := fun h => by subst h; simp [vget_vset_self] at hm
      rw [vget_vset_ne _ _ hjv.symm] at hm
      have hiu : i ≠ u := fun h => by
        subst h
        exact hjv (hOB.matching.2.1 i j v (mem_mateMatching.mpr hm) (mem_mateMatching.mpr huv))
      have hiu_val : i.val ≠ u.val := fun h => hiu (Fin.ext h)
      wram_simp [hiu_val, hOM.hrow_some j i hm]
    · have hi := i.isLt
      rcases eq_or_ne i u with rfl | hiu
      · wram_simp
      · have hiu_val : i.val ≠ u.val := fun h => hiu (Fin.ext h)
        wram_simp [hiu_val]
        refine hOM.hrow_none i fun j hm => ?_
        have hjv : j ≠ v := fun h => by
          subst h
          exact hiu (Option.some.inj (hm.symm.trans huv))
        exact hall j (by rwa [vget_vset_ne _ _ hjv.symm])
  · intro a ha
    wram_simp

private theorem exec_kmMShiftColCode {w n bC M W W' : ℕ} {C' : Fin n × Fin n → ℕ}
    (hC' : ∀ i j, C' (i, j) ≤ W') (v : Fin n) {d : ℕ} (hd : d ≤ W)
    (x : Data 28) (hb : BaseRegs n bC M x)
    (hC : CostMem bC C' x.mem)
    (hv_reg : x.regs rj1 = v.val) (hd_reg : x.regs rdelta = d)
    (hfit : Fits w (bC + n * n + 8 * n + 2 * (W' + W) + 2)) :
    ∃ y, ExecWithin w kmMShiftColCode x y (9 * n + 3) ∧
      (∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) ∧
      CostMem bC (colShiftCost C' v d) y.mem ∧
      (∀ a, a < bC ∨ bC + n * n ≤ a → y.mem a = x.mem a) := by
  let P (k : ℕ) (y : Data 28) : Prop :=
    (∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) ∧
      (∀ i j : Fin n, y.mem (bC + (i.val * n + j.val)) =
        if i.val < k ∧ j = v then C' (i, j) + d else C' (i, j)) ∧
      (∀ a, a < bC ∨ bC + n * n ≤ a → y.mem a = x.mem a)
  have hbody (y : Data 28) (hy : P (y.regs idx) y) (hlt : y.regs idx < n) :
      ∃ z, ExecWithin w kmMShiftColBody y z 7 ∧ P (y.regs idx + 1) z ∧
        z.regs idx = y.regs idx + 1 := by
    obtain ⟨hr, hmemC, hout⟩ := hy
    let k₀ : Fin n := ⟨y.regs idx, hlt⟩
    have hby : BaseRegs n bC M y := hb.of_eq fun i hi => hr i (by omega)
    have hv_y : y.regs rj1 = v.val := (hr rj1 (by decide)).trans hv_reg
    have hd_y : y.regs rdelta = d := (hr rdelta (by decide)).trans hd_reg
    have hkv_lt : y.regs idx * n + v.val < n * n := Cslib.Matrix.pairIndex_lt (k₀, v)
    have hload : y.mem (bC + (y.regs idx * n + v.val)) = C' (k₀, v) := by
      have hm := hmemC k₀ v
      simp only [k₀, lt_irrefl, false_and, ↓reduceIte] at hm
      exact hm
    have hf1 : Fits w (y.regs idx * n) := hfit.of_le (by omega)
    have hf2 : Fits w (y.regs idx * n + v.val) := hfit.of_le (by omega)
    have hf3 : Fits w (bC + (y.regs idx * n + v.val)) := hfit.of_le (by omega)
    have hf4 : Fits w (C' (k₀, v) + d) := hfit.of_le (by have := hC' k₀ v; omega)
    have hf5 : Fits w (y.regs idx + 1) := hfit.of_le (by omega)
    refine WP.exists_execWithin ?_
    unfold kmMShiftColBody
    wram_exec [hby.hrn, hby.hbaseC, hby.hone, hv_y, hd_y, hload, hf1, hf2, hf3, hf4, hf5]
    refine ⟨⟨fun i hi => by wram_simp [hr i hi], fun i j => ?_, fun a ha => ?_⟩, by wram_simp⟩
    · by_cases hij : (i, j) = (k₀, v)
      · cases hij
        wram_simp [k₀, Nat.lt_succ_self]
      · have hne_addr : bC + (i.val * n + j.val) ≠ bC + (y.regs idx * n + v.val) := by
          intro heq
          exact hij (pair_index_inj (u := k₀) (v := v)
            (by simpa [k₀] using Nat.add_left_cancel heq))
        wram_simp [hne_addr, hmemC i j]
        by_cases hj : j = v
        · subst hj
          have hi_ne : i.val ≠ y.regs idx := fun h => hij (Prod.ext (Fin.ext h) rfl)
          have hiff : (i.val < y.regs idx ∧ j = j) ↔ (i.val < y.regs idx + 1 ∧ j = j) := by
            simp only [and_true]; omega
          exact if_congr hiff rfl rfl
        · simp [hj]
    · wram_simp [hout a ha]
  have h0 : P 0 (x.set idx 0) := by
    refine ⟨fun i hi => by wram_simp, fun i j => ?_, fun a _ => rfl⟩
    simp only [Data.set, Nat.not_lt_zero, false_and, ↓reduceIte]
    exact hC i j
  obtain ⟨y, he, hr, hmemC, hout⟩ :=
    exec_forLoop (idxReg := idx) (limReg := rn) (N := n) (T := 7)
      P (fun y hy => (hy.1 rn (by decide)).trans hb.hrn) hbody h0
  refine ⟨y, he.mono (by omega), hr, fun i j => ?_, hout⟩
  have hm := hmemC i j
  simp only [i.isLt, true_and] at hm
  unfold colShiftCost
  exact hm

private theorem exec_kmMPhaseCode {w n bC M W : ℕ} {C : Fin n × Fin n → ℕ}
    {y₀ z₀ : Vector ℤ n} {mate₀ : Vector (Option (Fin n)) n}
    (hCW : ∀ u v, C (u, v) ≤ W)
    (hOB : HgOuterBound (fun p => (C p : ℤ)) W y₀ z₀ mate₀)
    (r : Fin n) (hr_free : r ∉ matchedLeft (mateMatching mate₀))
    (x : Data 28) (hb : BaseRegs n bC M x)
    (hC : CostMem bC C x.mem) (hOM : OuterMem bC y₀ z₀ mate₀ x.mem)
    (hr_reg : x.regs rr = r.val)
    (hfit : Fits w (bC + n * n + 8 * n + 2 * W + 2)) :
    ∃ y, ExecWithin w kmMPhaseCode x y (99 * n * n + 60 * n + 17) ∧
      (∀ i : Fin 28, i.val < 17 → y.regs i = x.regs i) ∧
      HgOuterBound (fun p => (C p : ℤ)) W
        (hgPhase (fun p => (C p : ℤ)) y₀ z₀ mate₀ r).y
        (hgPhase (fun p => (C p : ℤ)) y₀ z₀ mate₀ r).z
        (hgPhase (fun p => (C p : ℤ)) y₀ z₀ mate₀ r).mate ∧
      matchedLeft (mateMatching (hgPhase (fun p => (C p : ℤ)) y₀ z₀ mate₀ r).mate) =
        insert r (matchedLeft (mateMatching mate₀)) ∧
      OuterMem bC
        (hgPhase (fun p => (C p : ℤ)) y₀ z₀ mate₀ r).y
        (hgPhase (fun p => (C p : ℤ)) y₀ z₀ mate₀ r).z
        (hgPhase (fun p => (C p : ℤ)) y₀ z₀ mate₀ r).mate y.mem ∧
      (∀ a, ¬(bC + n * n ≤ a ∧ a < bC + n * n + 8 * n + 1 ∧ a ≠ bC + n * n + 7 * n) →
        y.mem a = x.mem a) := by
  let c : Fin n × Fin n → ℤ := fun p => (C p : ℤ)
  have hc_bounds : ∀ u v, 0 ≤ c (u, v) ∧ c (u, v) ≤ W :=
    fun u v => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hCW u v)⟩
  let s_end := hgPhase c y₀ z₀ mate₀ r
  obtain ⟨y_init, he_init, hr_init, haug_init, hSM_init, hf_init⟩ :=
    exec_initPhaseCode hCW hOB r x hb hC hOM hr_reg hfit
  let I (y : Data 28) : Prop :=
    (∀ i : Fin 28, i.val < 17 → y.regs i = x.regs i) ∧
      (∀ a, ¬(bC + n * n ≤ a ∧ a < bC + n * n + 8 * n + 1 ∧ a ≠ bC + n * n + 7 * n) →
        y.mem a = x.mem a) ∧
      ((y.regs augmented = 1 ∧
          HgOuterBound c W s_end.y s_end.z s_end.mate ∧
          matchedLeft (mateMatching s_end.mate) = insert r (matchedLeft (mateMatching mate₀)) ∧
          OuterMem bC s_end.y s_end.z s_end.mate y.mem) ∨
       (y.regs augmented = 0 ∧
          ∃ (s : HgState n) (bestRow : Fin n → Fin n) (fuel : ℕ),
            s.mate = mate₀ ∧
            fuel + usedCount s.used = n ∧
            0 < fuel ∧
            HgStepInv c W r s bestRow ∧
            StepMem bC s bestRow y.mem ∧
            hgLoop c fuel s = s_end))
  let rank (y : Data 28) : ℕ :=
    if y.regs augmented = 0 then
      n - (Finset.univ.filter fun j : Fin n => y.mem (bC + n * n + 3 * n + j.val) = 1).card
    else 0
  have hused_card_eq : ∀ {s : HgState n} {bestRow : Fin n → Fin n} {m : ℕ → ℕ},
      StepMem bC s bestRow m →
      (Finset.univ.filter fun j : Fin n => m (bC + n * n + 3 * n + j.val) = 1).card =
        usedCount s.used := by
    intro s bestRow m hSM
    unfold usedCount
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSM.hused j]
    cases vget s.used j <;> simp
  have hstepRound (y : Data 28) (hy : I y) (hc : (Cond.eq augmented zero).Holds y) :
      ∃ z, ExecWithin w kmMRoundBody y z (94 * n + 28) ∧ I z ∧ rank z < rank y := by
    obtain ⟨hr, hf, hstate⟩ := hy
    have hby : BaseRegs n bC M y := hb.of_eq fun i hi => hr i (by omega)
    have haug0 : y.regs augmented = 0 := by simpa only [Cond.holds_eq, hby.hzero] using hc
    rcases hstate with ⟨h1, _⟩ |
        ⟨_, s, bestRow, fuel, hs_mate, hfuel_eq, hfuel_pos, hSI, hSM, hloop_eq⟩
    · omega
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfuel_pos)
    have hCy : CostMem bC C y.mem := hC.of_outside fun a ha => hf a (by omega)
    obtain ⟨y₁, j₁, he₁, hr₁, hmem₁, harg, hrj1₁, hrdel₁⟩ := exec_argminCode hSI y hby hSM hfit
    obtain ⟨hj₁_unused, hmin⟩ := hgArgmin_some harg
    have hb₁ : BaseRegs n bC M y₁ := hby.of_eq fun i hi => hr₁ i (by omega)
    have hSM₁ : StepMem bC s bestRow y₁.mem := hmem₁ ▸ hSM
    obtain ⟨y₂, he₂, hr₂, hSM₂, hf₂⟩ :=
      exec_dualCode hCW hSI hj₁_unused hmin y₁ hb₁ hSM₁ hrdel₁ hfit
    have hSD := hgStepInv_dual hc_bounds hSI hj₁_unused hmin
    have hz_j₁ : vget (hgDual s (vget s.minv j₁)).minv j₁ = 0 := by
      rw [hgDual_minv, hj₁_unused, ite_eq_right Bool.false_ne_true, sub_self]
    have hb₂ : BaseRegs n bC M y₂ := hb₁.of_eq fun i hi => hr₂ i (by omega)
    have hrj1₂ : y₂.regs rj1 = j₁.val := (hr₂ rj1 (by decide)).trans hrj1₁
    have hcm_j₁ : y₂.mem (bC + n * n + 2 * n + j₁.val) = encodeOptFin (vget s.mate j₁) := by
      simpa only [hgDual_mate] using hSM₂.hcol j₁
    have hstep₃ : ∃ y₃, ExecWithin w (ram[ addr ← baseColMate + rj1; ri0 ← *addr ]) y₂ y₃ 2 ∧
        (∀ i : Fin 28, i.val < 20 → y₃.regs i = y₂.regs i) ∧
        y₃.mem = y₂.mem ∧
        y₃.regs ri0 = encodeOptFin (vget s.mate j₁) := by
      refine WP.exists_execWithin ?_
      have := j₁.isLt
      wram_exec [hb₂.hbaseColMate, hrj1₂, hcm_j₁]
      exact ⟨fun i hi => by wram_simp, rfl, by wram_simp⟩
    obtain ⟨y₃, he₃, hr₃, hmem₃, hri0₃⟩ := hstep₃
    have hb₃ : BaseRegs n bC M y₃ := hb₂.of_eq fun i hi => hr₃ i (by omega)
    have hrj1₃ : y₃.regs rj1 = j₁.val := (hr₃ rj1 (by decide)).trans hrj1₂
    have hSM₃ : StepMem bC (hgDual s (vget s.minv j₁)) bestRow y₃.mem := hmem₃ ▸ hSM₂
    have hout₃ : ∀ a, ¬(bC + n * n ≤ a ∧ a < bC + n * n + 8 * n + 1 ∧ a ≠ bC + n * n + 7 * n) →
        y₃.mem a = x.mem a := fun a ha =>
      (congrFun hmem₃ a).trans ((hf₂ a (by omega)).trans ((congrFun hmem₁ a).trans (hf a ha)))
    cases hm : vget s.mate j₁ with
    | none =>
      have hri0_n : y₃.regs ri0 = n := by simpa [hm, encodeOptFin] using hri0₃
      have hmate_d : vget (hgDual s (vget s.minv j₁)).mate j₁ = none := by
        simpa only [hgDual_mate] using hm
      obtain ⟨hOB', hL'⟩ := hgOuterBound_augment hSD hj₁_unused hz_j₁ hmate_d
      obtain ⟨y₄, he₄, hr₄, haug₄, hOM₄, hf₄⟩ :=
        exec_augmentCode hSD hj₁_unused hz_j₁ hmate_d y₃ hb₃ hSM₃ hrj1₃ hfit
      have hbr : ExecWithin w (ram[ if ri0 = rn then [ ⟪augmentCode⟫ ] else [ ⟪extendCode⟫ ] ])
          y₃ y₄ (22 * n + 11) := by
        obtain ⟨t, ht, hex⟩ := he₄
        exact ⟨t + 1, by omega, .branch_pos (by simp [Cond.holds_eq, hri0_n, hb₃.hrn]) hex⟩
      have hsend : { (hgDual s (vget s.minv j₁)) with
          mate := hgApplyEdges (hgDual s (vget s.minv j₁)).mate
            (vget (hgDual s (vget s.minv j₁)).path j₁) } = s_end := by
        simp [← hloop_eq, hgLoop, harg, hm]
      refine ⟨y₄, (he₁.seq (he₂.seq (he₃.seq hbr))).mono (by omega),
        ⟨fun i hi => ?_, fun a ha => (hf₄ a (by omega)).trans (hout₃ a ha),
          .inl ⟨haug₄, ?_, ?_, ?_⟩⟩, ?_⟩
      · rw [hr₄ i hi, hr₃ i (by omega), hr₂ i (by omega), hr₁ i (by omega), hr i hi]
      · simpa only [← hsend] using hOB'
      · simpa only [← hsend, hgDual_mate, hs_mate] using hL'
      · simpa only [← hsend] using hOM₄
      · simp only [rank, haug0, haug₄, one_ne_zero, ↓reduceIte, hused_card_eq hSM]
        omega
    | some i₀ =>
      have hri0_i : y₃.regs ri0 = i₀.val := by simpa [hm, encodeOptFin] using hri0₃
      have hri0_ne : y₃.regs ri0 ≠ n := by rw [hri0_i]; exact ne_of_lt i₀.isLt
      have hmate_d : vget (hgDual s (vget s.minv j₁)).mate j₁ = some i₀ := by
        simpa only [hgDual_mate] using hm
      have hSE := hgStepInv_extend hc_bounds hSD hj₁_unused hz_j₁ hmate_d
      have hC₃ : CostMem bC C y₃.mem := hC.of_outside fun a ha => hout₃ a (by omega)
      obtain ⟨y₄, he₄, hr₄, hSM₄, hf₄⟩ :=
        exec_extendCode hCW hSD y₃ hb₃ hC₃ hSM₃ hrj1₃ hri0_i hfit
      have hbr : ExecWithin w (ram[ if ri0 = rn then [ ⟪augmentCode⟫ ] else [ ⟪extendCode⟫ ] ])
          y₃ y₄ (48 * n + 12) := by
        obtain ⟨t, ht, hex⟩ := he₄
        exact ⟨t + 2, by omega, .branch_neg (by simp [Cond.holds_eq, hri0_ne, hb₃.hrn]) hex⟩
      have haug₄ : y₄.regs augmented = 0 :=
        ((((hr₄ augmented (by decide)).trans (hr₃ augmented (by decide))).trans
          (hr₂ augmented (by decide))).trans (hr₁ augmented (by decide))).trans haug0
      have hcnt' : usedCount (hgExtend c (hgDual s (vget s.minv j₁)) j₁ i₀).used =
          usedCount s.used + 1 := by
        rw [hgExtend_used, hgDual_used]
        exact usedCount_vset hj₁_unused
      have hfuel'_pos : 0 < fuel' := by
        have h1 := usedCount_le hSE.matching hSE.used_mate
        have h2 := card_lt_of_root_free hSE.matching hSE.root_free
        omega
      refine ⟨y₄, (he₁.seq (he₂.seq (he₃.seq hbr))).mono (by omega),
        ⟨fun i hi => ?_, fun a ha => (hf₄ a (by omega)).trans (hout₃ a ha),
          .inr ⟨haug₄, _, _, fuel', by rw [hgExtend_mate, hgDual_mate, hs_mate],
            by omega, hfuel'_pos, hSE, hSM₄, by simp [← hloop_eq, hgLoop, harg, hm]⟩⟩, ?_⟩
      · rw [hr₄ i (by omega), hr₃ i (by omega), hr₂ i (by omega), hr₁ i (by omega), hr i hi]
      · simp only [rank, haug0, haug₄, ↓reduceIte, hused_card_eq hSM, hused_card_eq hSM₄]
        rw [hcnt']; omega
  have hI_init : I y_init := by
    have hcnt0 : usedCount (hgInit c y₀ z₀ mate₀ r).used = 0 := by simp [usedCount, hgInit_used]
    refine ⟨hr_init, fun a ha => hf_init a (by omega),
      .inr ⟨haug_init, hgInit c y₀ z₀ mate₀ r, fun _ => r, n, rfl, by omega, r.pos,
        hgStepInv_init hc_bounds hOB hr_free, hSM_init, rfl⟩⟩
  have hrank_init : rank y_init ≤ n := by
    dsimp only [rank]
    split_ifs
    omega
  obtain ⟨y, hl, hIy, hcy⟩ := ExecWithin.loop_invariant
    (cond := .eq augmented zero) (body := kmMRoundBody) I rank (T := 94 * n + 28) hstepRound hI_init
  obtain ⟨hr, hf, hstate⟩ := hIy
  have hby : BaseRegs n bC M y := hb.of_eq fun i hi => hr i (by omega)
  rcases hstate with ⟨_, hOB_end, hL_end, hOM_end⟩ | ⟨haug0, _⟩
  · refine ⟨y, (he_init.seq hl).mono ?_, hr, hOB_end, hL_end, hOM_end, hf⟩
    have := Nat.mul_le_mul_right (94 * n + 28 + 2) hrank_init
    nlinarith
  · exact absurd (Cond.holds_eq.mpr (haug0.trans hby.hzero.symm)) hcy

/-- **Machine-checked `O(n²)` Word-RAM execution and optimality theorem for KM-M**
(`main.tex:211`, `main.tex:272`, `main.tex:587`, `main.tex:666-669`):
given an in-memory optimal Hungarian state `(y₀, z₀, mate₀)` for an `n × n` nonnegative cost matrix
`C ≤ W` (`HgOuterBound` + `OuterMem` + `CostMem`), increasing the cost of matched edge `(u, v)` to
`CNew` (`C (u, v) ≤ CNew ≤ W'`, with `W ≤ W'`) and running `kmMWordRAMCode` (with `rr = u.val` and
`rdelta = CNew`):
1. halts within **`kmMTime n = 99 n² + 69 n + 33 = O(n²)`** Word-RAM instructions,
2. leaves a certified **minimum-cost perfect matching of the updated cost matrix
   `C' = updateEdgeWeight C u v CNew`** in `colMate`/`rowMate`, and
3. preserves `HgOuterBound`, `OuterMem`, and `CostMem` (for the column-shifted matrix `CShift`) so
   subsequent `MP_{KM-M}` iterations can invoke `kmMWordRAMCode` directly. -/
theorem exec_kmMWordRAMCode {w n bC M W W' : ℕ} {C : Fin n × Fin n → ℕ}
    {y₀ z₀ : Vector ℤ n} {mate₀ : Vector (Option (Fin n)) n}
    (hCW : ∀ i j, C (i, j) ≤ W)
    (hWW' : W ≤ W')
    (hOB : HgOuterBound (fun p => (C p : ℤ)) W y₀ z₀ mate₀)
    (hSat : matchedLeft (mateMatching mate₀) = Finset.univ)
    {u v : Fin n} (huv : vget mate₀ v = some u)
    {CNew : ℕ} (hge : C (u, v) ≤ CNew) (hle : CNew ≤ W')
    (x : Data 28) (hb : BaseRegs n bC M x)
    (hC : CostMem bC C x.mem) (hOM : OuterMem bC y₀ z₀ mate₀ x.mem)
    (hu_reg : x.regs rr = u.val) (hc_reg : x.regs rdelta = CNew)
    (hfit : Fits w (bC + n * n + 8 * n + 2 * (W' + W) + 2)) :
    let C' := updateEdgeWeight C u v CNew
    let d := (-vget z₀ v).toNat
    let CShift := colShiftCost C' v d
    let res := hgPhase (fun p => (CShift p : ℤ)) y₀ (vset z₀ v 0) (vset mate₀ v none) u
    ∃ y, ExecWithin w kmMWordRAMCode x y (kmMTime n) ∧
      (∀ i : Fin 28, i.val < 17 → y.regs i = x.regs i) ∧
      IsMinCostPerfectMatching (fun _ => true) (fun p => (C' p : ℤ)) (mateMatching res.mate) ∧
      HgOuterBound (fun p => (CShift p : ℤ)) (W' + W) res.y res.z res.mate ∧
      matchedLeft (mateMatching res.mate) = Finset.univ ∧
      CostMem bC CShift y.mem ∧
      OuterMem bC res.y res.z res.mate y.mem := by
  intro C' d CShift res
  obtain ⟨hCShift_le, hOB_shift, hu_free, hIns⟩ :=
    hgOuterBound_after_colShift hCW hWW' hOB hSat huv hge hle
  have hC'_le : ∀ i j, C' (i, j) ≤ W' := by
    intro i j
    by_cases he : (i, j) = (u, v)
    · cases he; simpa [C', updateEdgeWeight_self] using hle
    · rw [show C' (i, j) = C (i, j) from updateEdgeWeight_ne C CNew he]
      exact (hCW i j).trans hWW'
  have hd_le : d ≤ W := by
    have := hOB.z_bounds v
    simp only [d]; omega
  obtain ⟨y₁, he₁, hr₁, hv₁, hd₁, hC₁, hOM₁, _⟩ :=
    exec_kmMUnmatchCode hOB huv x hb hC hOM hu_reg hc_reg hfit
  have hb₁ : BaseRegs n bC M y₁ := hb.of_eq fun i hi => hr₁ i (by omega)
  obtain ⟨y₂, he₂, hr₂, hC₂, hf₂⟩ :=
    exec_kmMShiftColCode hC'_le v hd_le y₁ hb₁ hC₁ hv₁ hd₁ hfit
  have hb₂ : BaseRegs n bC M y₂ := hb₁.of_eq fun i hi => hr₂ i (by omega)
  have hrr₂ : y₂.regs rr = u.val := ((hr₂ rr (by decide)).trans (hr₁ rr (by decide))).trans hu_reg
  have hOM₂ : OuterMem bC y₀ (vset z₀ v 0) (vset mate₀ v none) y₂.mem :=
    ⟨fun i => (hf₂ _ (by right; omega)).trans (hOM₁.hy i),
     fun j => (hf₂ _ (by right; omega)).trans (hOM₁.hnz j),
     fun j => (hf₂ _ (by right; omega)).trans (hOM₁.hcol j),
     fun j i hm => (hf₂ _ (by right; omega)).trans (hOM₁.hrow_some j i hm),
     fun i hall => (hf₂ _ (by right; omega)).trans (hOM₁.hrow_none i hall)⟩
  obtain ⟨y₃, he₃, hr₃, hOB₃, hL₃, hOM₃, hf₃⟩ :=
    exec_kmMPhaseCode hCShift_le hOB_shift u hu_free y₂ hb₂ hC₂ hOM₂ hrr₂ hfit
  have hL_univ : matchedLeft (mateMatching res.mate) = Finset.univ := by
    simpa only [res, hIns] using hL₃
  have hR_univ : matchedRight (mateMatching res.mate) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [card_matchedRight hOB₃.matching, ← card_matchedLeft hOB₃.matching, hL_univ,
      Finset.card_univ]
  have hP : IsPerfectMatching (fun _ => true) (mateMatching res.mate) :=
    ⟨hOB₃.matching, hL_univ, hR_univ⟩
  have hFeas : IsFeasiblePotential (fun _ => true) (fun p => (CShift p : ℤ))
      (vget res.y) (vget res.z) := fun i j _ =>
    sub_nonneg.mp (sub_sub (CShift (i, j) : ℤ) (vget res.y i) (vget res.z j) ▸ hOB₃.feas i j)
  have hTight : ∀ e ∈ mateMatching res.mate,
      vget res.y e.1 + vget res.z e.2 = (CShift e : ℤ) := fun ⟨i, j⟩ he =>
    (sub_eq_zero.mp (sub_sub (CShift (i, j) : ℤ) (vget res.y i) (vget res.z j) ▸
      hOB₃.tight i j (mem_mateMatching.mp he))).symm
  have hMinShift : IsMinCostPerfectMatching (fun _ => true) (fun p => (CShift p : ℤ))
      (mateMatching res.mate) :=
    hP.isMinCostPerfectMatching_of_tight hFeas hTight
  have hMinC' : IsMinCostPerfectMatching (fun _ => true) (fun p => (C' p : ℤ))
      (mateMatching res.mate) :=
    (isMinCostPerfectMatching_colShiftCost_iff C' v d _).mp hMinShift
  have hC₃ : CostMem bC CShift y₃.mem := hC₂.of_outside fun a ha => hf₃ a (by omega)
  refine ⟨y₃, (he₁.seq (he₂.seq he₃)).mono ?_, fun i hi => ?_, hMinC', hOB₃, hL_univ, hC₃, hOM₃⟩
  · unfold kmMTime
    nlinarith
  · exact (hr₃ i hi).trans ((hr₂ i (by omega)).trans (hr₁ i hi))

/-- **Exact factor-`n` complexity improvement (`O(n³) → O(n²)`, `main.tex:211`, `main.tex:587`)**:
the Word-RAM instruction bound `kmMTime n` of a single KM-M incremental update satisfies both
`kmMTime n < hungarianTime n` and `n * kmMTime n ≤ hungarianTime n` for every `n : ℕ`. -/
theorem mul_kmMTime_le_hungarianTime (n : ℕ) :
    kmMTime n < hungarianTime n ∧ n * kmMTime n ≤ hungarianTime n := by
  unfold kmMTime hungarianTime
  constructor
  · rcases n with _ | n
    · decide
    · nlinarith
  · nlinarith

end WordRAMProgram

end Papers.arxiv_2201_10049
