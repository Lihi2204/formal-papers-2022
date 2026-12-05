module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqian Guo, Zhitao Li, "Robust Set
   Stability of Logic Dynamical Systems with respect to Uncertain Switching", arXiv:2210.01015
   (v1), https://arxiv.org/abs/2210.01015. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01015.SwitchedLDS

/-!
# Illustrative Examples and Computable Reachability / LRIS Decision Procedures

This module formalizes Section 7.1 of Yuqian Guo and Zhitao Li,
"Robust Set Stability of Logic Dynamical Systems with respect to Uncertain Switching"
(`arXiv:2210.01015v1`), together with computable `Bool` decision procedures on `Fin n` for
bounded reachability, self-reachability, and the largest robustly invariant subset (LRIS):

- **Column-map constructor and computable reachability**: `SwitchedLDS.ofColFun`,
  `kStepReachBool`, `boundedReachBool`, and `reachBool`, proved equivalent to
  `SwitchedLDS.IsKStepReachable`, `SwitchedLDS.IsReachable`, `SwitchedLDS.IsSelfReachable`, and
  positivity / vanishing of the reachability matrix `SwitchedLDS.reachMat`.
- **Computable LRIS membership**: `lrisBool`, proved equivalent to membership in
  `SwitchedLDS.lris` via `mem_lris_iff_lrisBool`.
- **Three illustrative examples**:
  `exampleMBool`, `exampleM`, `example1F` / `example1LDS`, `example2F` / `example2LDS`, and
  `example3F` / `example3LDS`, verifying their self-reachable sets $\mathcal C_0$, LRIS sets
  $I(\mathcal M)$, STG path properties, and stability separations (robust vs. uniform robust
  set stability, robust vs. LRIS robust stability, and asymptotical stability with ratio one
  vs. robust set stability).

## Source correspondence

- `ForArXiv.tex` (`arXiv:2210.01015v1`, Section 7.1):
  - `\label{Example1}`: `example1F`, `example1LDS`, `example1LDS_selfReachableSet_eq`,
    `example1LDS_lris_eq`, `example1LDS_isRobustlyStable`,
    `example1LDS_not_isUniformlyRobustlyStable`, `example1LDS_not_isRobustlyStable_lris`.
  - `\label{Example2}`: `example2F`, `example2LDS`, `example2LDS_selfReachableSet_eq`,
    `example2LDS_lris_eq`, `example2LDS_isUniformlyRobustlyStable_lris`,
    `example2LDS_isUniformlyRobustlyStable`, `example2LDS_isFiniteTimeStableRatioOne`.
  - `\label{Example3}`: `example3F`, `example3LDS`, `example3LDS_selfReachableSet_eq`,
    `example3LDS_lris_eq`, `example3LDS_forall_exists_path_to_lris`,
    `example3LDS_not_isRobustlyStable`, `example3LDS_isAsymptoticallyStableRatioOne`.

## Formalization Notes

None in Section 7.1.
-/

@[expose] public section

open scoped BigOperators Matrix
open Filter

namespace Papers.arxiv_2210_01015

/-! ### 1. Functional Column Constructor and Computable Reachability -/

section ComputableReachability

/-- Construct a `SwitchedLDS n m` directly from `m` column-index maps
`f : Fin m → Fin n → Fin n` (`L_j = \ddelta_n[f_j(0), \dots, f_j(n-1)]`). -/
def SwitchedLDS.ofColFun {n m : ℕ} (f : Fin m → Fin n → Fin n) : SwitchedLDS n m :=
  ⟨fun j ↦ logicMatrixOfCols (f j)⟩

/-- Definitional unfolding of `SwitchedLDS.ofColFun`. -/
theorem SwitchedLDS.ofColFun_def {n m : ℕ} (f : Fin m → Fin n → Fin n) :
    SwitchedLDS.ofColFun f = ⟨fun j ↦ logicMatrixOfCols (f j)⟩ :=
  rfl

/-- One-step transition of `SwitchedLDS.ofColFun f` maps `x` to `deltaState n (f j (idx x))`. -/
@[simp, grind =]
theorem SwitchedLDS.step_ofColFun {n m : ℕ} (f : Fin m → Fin n → Fin n)
    (j : Fin m) (x : LogicState n) :
    (SwitchedLDS.ofColFun f).step j x = deltaState n (f j (idx x)) := by
  apply idx_injective n
  rw [SwitchedLDS.idx_step, SwitchedLDS.ofColFun_def]
  simp

/-- Computable `k`-step reachability predicate on `Fin n`: `kStepReachBool n m f k i j = true`
iff `deltaState n i` is `k`-step reachable from `deltaState n j` for `k ≥ 1` (with `k = 0`
encoding equality `i = j`). -/
def kStepReachBool (n m : ℕ) (f : Fin m → Fin n → Fin n) : ℕ → Fin n → Fin n → Bool
  | 0, i, j => i == j
  | 1, i, j => (List.finRange m).any fun s ↦ f s j == i
  | k + 2, i, j =>
      (List.finRange n).any fun r ↦
        kStepReachBool n m f (k + 1) r j && kStepReachBool n m f 1 i r

/-- Computable bounded-horizon reachability predicate on `Fin n` over step counts
`1, 2, ..., B`. -/
def boundedReachBool (n m : ℕ) (f : Fin m → Fin n → Fin n) (B : ℕ) (i j : Fin n) : Bool :=
  (List.range B).any fun k ↦ kStepReachBool n m f (k + 1) i j

/-- Definitional unfolding of `boundedReachBool`. -/
theorem boundedReachBool_def (n m : ℕ) (f : Fin m → Fin n → Fin n) (B : ℕ) (i j : Fin n) :
    boundedReachBool n m f B i j =
      (List.range B).any fun k ↦ kStepReachBool n m f (k + 1) i j :=
  rfl

/-- Computable reachability predicate on `Fin n`: `reachBool n m f i j = true` iff
`deltaState n i` is reachable from `deltaState n j` in `SwitchedLDS.ofColFun f`. -/
def reachBool (n m : ℕ) (f : Fin m → Fin n → Fin n) (i j : Fin n) : Bool :=
  boundedReachBool n m f n i j

/-- Definitional unfolding of `reachBool`. -/
theorem reachBool_def (n m : ℕ) (f : Fin m → Fin n → Fin n) (i j : Fin n) :
    reachBool n m f i j = boundedReachBool n m f n i j :=
  rfl

private theorem kStepReachBool_one_iff (n m : ℕ) (f : Fin m → Fin n → Fin n) (i j : Fin n) :
    kStepReachBool n m f 1 i j = true ↔
      (SwitchedLDS.ofColFun f).IsKStepReachable 1 (deltaState n j) (deltaState n i) := by
  rw [SwitchedLDS.isKStepReachable_def]
  simp only [kStepReachBool, List.any_eq_true, List.mem_finRange, beq_iff_eq, true_and,
    zero_lt_one]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun _ ↦ s, ?_⟩
    simp [hs]
  · rintro ⟨σ, hσ⟩
    refine ⟨σ 0, ?_⟩
    have hidx : idx ((SwitchedLDS.ofColFun f).trajPrefix 1 σ (deltaState n j)) =
        idx (deltaState n i) := congrArg idx hσ
    simpa using hidx

/-- Exact equivalence between `kStepReachBool n m f k i j = true` and `k`-step reachability
from `deltaState n j` to `deltaState n i` for `0 < m` and `0 < k`. -/
theorem kStepReachBool_eq_true_iff (n m : ℕ) (hm : 0 < m)
    (f : Fin m → Fin n → Fin n) {k : ℕ} (hk : 0 < k) (i j : Fin n) :
    kStepReachBool n m f k i j = true ↔
      (SwitchedLDS.ofColFun f).IsKStepReachable k (deltaState n j) (deltaState n i) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction k' generalizing i j with
  | zero => exact kStepReachBool_one_iff n m f i j
  | succ k' ih =>
      rw [kStepReachBool]
      simp only [List.any_eq_true, List.mem_finRange, Bool.and_eq_true, true_and]
      constructor
      · rintro ⟨r, hr1, hr2⟩
        have h1 := (ih r j).mp hr1
        have h2 := (kStepReachBool_one_iff n m f i r).mp hr2
        exact h1.trans hm h2
      · rintro ⟨_, σ, hσ⟩
        let z := (SwitchedLDS.ofColFun f).trajPrefix (k' + 1)
          (fun s : Fin (k' + 1) ↦ σ s.castSucc) (deltaState n j)
        refine ⟨idx z, (ih (idx z) j).mpr ⟨Nat.succ_pos k', fun s ↦ σ s.castSucc,
          (deltaState_idx z).symm⟩, (kStepReachBool_one_iff n m f i (idx z)).mpr
          ⟨zero_lt_one, fun _ ↦ σ (Fin.last (k' + 1)), ?_⟩⟩
        simpa [z] using hσ

/-- Exact equivalence between `reachBool n m f i j = true` and reachability from
`deltaState n j` to `deltaState n i` for `0 < m`. -/
theorem reachBool_eq_true_iff (n m : ℕ) (hm : 0 < m)
    (f : Fin m → Fin n → Fin n) (i j : Fin n) :
    reachBool n m f i j = true ↔
      (SwitchedLDS.ofColFun f).IsReachable (deltaState n j) (deltaState n i) := by
  rw [(SwitchedLDS.ofColFun f).isReachable_iff_exists_le hm]
  simp only [reachBool, boundedReachBool, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨k, hk, hreach⟩
    exact ⟨k + 1, Nat.succ_pos k, hk,
      (kStepReachBool_eq_true_iff n m hm f (Nat.succ_pos k) i j).mp hreach⟩
  · rintro ⟨k, hk0, hkn, hreach⟩
    refine ⟨k - 1, by omega, ?_⟩
    have hkeq : k - 1 + 1 = k := Nat.sub_add_cancel hk0
    rw [hkeq]
    exact (kStepReachBool_eq_true_iff n m hm f hk0 i j).mpr hreach

/-- Exact equivalence between diagonal `reachBool n m f i i = true` and self-reachability of
`deltaState n i` for `0 < m`. -/
theorem reachBool_diag_eq_true_iff (n m : ℕ) (hm : 0 < m)
    (f : Fin m → Fin n → Fin n) (i : Fin n) :
    reachBool n m f i i = true ↔
      (SwitchedLDS.ofColFun f).IsSelfReachable (deltaState n i) :=
  reachBool_eq_true_iff n m hm f i i

/-- Positivity of `[\mathbf R]_{i,j}` for `SwitchedLDS.ofColFun f` is equivalent to
`reachBool n m f i j = true` when `0 < m`. -/
theorem reachMat_pos_iff_reachBool (n m : ℕ) (hm : 0 < m)
    (f : Fin m → Fin n → Fin n) (i j : Fin n) :
    0 < (SwitchedLDS.ofColFun f).reachMat i j ↔ reachBool n m f i j = true := by
  rw [← (SwitchedLDS.ofColFun f).isReachable_iff_reachMat_pos hm i j,
    reachBool_eq_true_iff n m hm f i j]

/-- Vanishing of `[\mathbf R]_{i,j}` for `SwitchedLDS.ofColFun f` is equivalent to
`reachBool n m f i j = false` when `0 < m`. -/
theorem reachMat_eq_zero_iff_reachBool_false (n m : ℕ) (hm : 0 < m)
    (f : Fin m → Fin n → Fin n) (i j : Fin n) :
    (SwitchedLDS.ofColFun f).reachMat i j = 0 ↔ reachBool n m f i j = false := by
  have hnonneg : 0 ≤ (SwitchedLDS.ofColFun f).reachMat i j :=
    (SwitchedLDS.ofColFun f).reachMat_nonneg i j
  have hzero : (SwitchedLDS.ofColFun f).reachMat i j = 0 ↔
      ¬ (0 < (SwitchedLDS.ofColFun f).reachMat i j) := by
    constructor
    · intro h
      rw [h]
      exact lt_irrefl 0
    · intro hlt
      exact le_antisymm (not_lt.mp hlt) hnonneg
  rw [hzero, reachMat_pos_iff_reachBool n m hm f i j, Bool.not_eq_true]

/-- State-indexed reachability characterization for `SwitchedLDS.ofColFun f`. -/
theorem isReachable_ofColFun_iff (n m : ℕ) (hm : 0 < m)
    (f : Fin m → Fin n → Fin n) (x y : LogicState n) :
    (SwitchedLDS.ofColFun f).IsReachable x y ↔ reachBool n m f (idx y) (idx x) = true := by
  have h := reachBool_eq_true_iff n m hm f (idx y) (idx x)
  simpa only [deltaState_idx] using h.symm

/-- State-indexed self-reachability characterization for `SwitchedLDS.ofColFun f`. -/
theorem isSelfReachable_ofColFun_iff (n m : ℕ) (hm : 0 < m)
    (f : Fin m → Fin n → Fin n) (x : LogicState n) :
    (SwitchedLDS.ofColFun f).IsSelfReachable x ↔ reachBool n m f (idx x) (idx x) = true :=
  isReachable_ofColFun_iff n m hm f x x

end ComputableReachability

/-! ### 2. Computable LRIS Membership Check -/

section ComputableLRIS

/-- Computable `Bool` membership predicate for the LRIS `I(\mathcal M)` of
`SwitchedLDS.ofColFun f`: `i` belongs to `I(\mathcal M)` iff `i ∈ M` and no state `j ∉ M` is
reachable from `i`. -/
def lrisBool (n m : ℕ) (f : Fin m → Fin n → Fin n) (M : Fin n → Bool) (i : Fin n) : Bool :=
  M i && !((List.finRange n).any fun j ↦ !M j && reachBool n m f j i)

/-- Definitional unfolding of `lrisBool`. -/
theorem lrisBool_def (n m : ℕ) (f : Fin m → Fin n → Fin n) (M : Fin n → Bool) (i : Fin n) :
    lrisBool n m f M i =
      (M i && !((List.finRange n).any fun j ↦ !M j && reachBool n m f j i)) :=
  rfl

/-- Exact equivalence between membership of `deltaState n i` in `I(\mathcal M)` and
`lrisBool n m f M i = true` when `0 < m`. -/
theorem mem_lris_iff_lrisBool (n m : ℕ) (hm : 0 < m)
    (f : Fin m → Fin n → Fin n) (M : Fin n → Bool) (i : Fin n) :
    deltaState n i ∈ (SwitchedLDS.ofColFun f).lris {x | M (idx x) = true} ↔
      lrisBool n m f M i = true := by
  rw [(SwitchedLDS.ofColFun f).mem_lris_iff hm]
  simp only [Set.mem_ofPred_eq, idx_deltaState, lrisBool, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false, List.mem_finRange, Bool.and_eq_true, Bool.not_eq_true', true_implies]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h j ⟨hMj, hr⟩
    have hmem := h (deltaState n j) ((reachBool_eq_true_iff n m hm f j i).mp hr)
    rw [idx_deltaState] at hmem
    exact Bool.false_ne_true (hMj.symm.trans hmem)
  · intro h y hy
    obtain ⟨j, rfl⟩ := deltaState_surjective n y
    rw [idx_deltaState]
    by_contra hMj
    have hMjf : M j = false := Bool.eq_false_iff.mpr hMj
    exact h j ⟨hMjf, (reachBool_eq_true_iff n m hm f j i).mpr hy⟩

/-- State-indexed LRIS membership characterization for `SwitchedLDS.ofColFun f`. -/
theorem mem_lris_ofColFun_iff (n m : ℕ) (hm : 0 < m)
    (f : Fin m → Fin n → Fin n) (M : Fin n → Bool) (x : LogicState n) :
    x ∈ (SwitchedLDS.ofColFun f).lris {y | M (idx y) = true} ↔
      lrisBool n m f M (idx x) = true := by
  have h := mem_lris_iff_lrisBool n m hm f M (idx x)
  simpa only [deltaState_idx] using h

end ComputableLRIS

/-! ### 3. Tabulated Kernel Evaluator for Finite `decide` Verification -/

section FastKernelReachability

/-- One-step reachability column vector for `reachTable`. -/
def oneStepVec (n m : ℕ) (f : Fin m → Fin n → Fin n) (j : Fin n) : List Bool :=
  List.ofFn fun i : Fin n ↦ (List.finRange m).any fun s ↦ f s j == i

/-- Step-advance operator on Boolean reachability column vectors for `reachTable`. -/
def nextStepVec (n m : ℕ) (f : Fin m → Fin n → Fin n) (v : List Bool) : List Bool :=
  List.ofFn fun i : Fin n ↦
    (List.finRange n).any fun r ↦ v.getD r.1 false && (List.finRange m).any fun s ↦ f s r == i

/-- Accumulator `(boundedUnion, kStepVec)` for column `j` up to horizon `B`. -/
def boundedReachAux (n m : ℕ) (f : Fin m → Fin n → Fin n) (j : Fin n) :
    ℕ → List Bool × List Bool
  | 0 => (List.replicate n false, List.ofFn fun i : Fin n ↦ i == j)
  | B + 1 =>
      let p := boundedReachAux n m f j B
      let nxt := if B == 0 then oneStepVec n m f j else nextStepVec n m f p.2
      (List.zipWith (· || ·) p.1 nxt, nxt)

/-- Column-tabulated Boolean reachability matrix for fast kernel evaluation. -/
def reachTable (n m : ℕ) (f : Fin m → Fin n → Fin n) : List (List Bool) :=
  List.ofFn fun j : Fin n ↦ (boundedReachAux n m f j n).1

private theorem list_getD_ofFn {α : Type*} (d : α) {n : ℕ} (g : Fin n → α) (i : Fin n) :
    (List.ofFn g).getD i.1 d = g i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

private theorem list_getD_zipWith_or (l₁ l₂ : List Bool) (k : ℕ)
    (hk₁ : k < l₁.length) (hk₂ : k < l₂.length) :
    (List.zipWith (· || ·) l₁ l₂).getD k false = (l₁.getD k false || l₂.getD k false) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_zipWith, List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂]
  rfl

private theorem boundedReachAux_snd_getD (n m : ℕ) (f : Fin m → Fin n → Fin n)
    (j : Fin n) (B : ℕ) (i : Fin n) :
    (boundedReachAux n m f j B).2.getD i.1 false = kStepReachBool n m f B i j := by
  induction B generalizing i with
  | zero =>
      rw [boundedReachAux, kStepReachBool, list_getD_ofFn]
  | succ B ih =>
      cases B with
      | zero =>
          have h0 : (0 == 0) = true := rfl
          rw [boundedReachAux, h0, ite_eq_left, kStepReachBool, oneStepVec, list_getD_ofFn]
          rfl
      | succ B' =>
          have hne : (B' + 1 == 0) = false := rfl
          rw [boundedReachAux, hne, ite_eq_right, nextStepVec, list_getD_ofFn, kStepReachBool]
          · congr 1
            funext r
            rw [ih r, kStepReachBool]
          · exact Bool.false_ne_true

private theorem boundedReachAux_length (n m : ℕ) (f : Fin m → Fin n → Fin n)
    (j : Fin n) (B : ℕ) :
    (boundedReachAux n m f j B).1.length = n ∧
      (boundedReachAux n m f j B).2.length = n := by
  induction B with
  | zero =>
      simp [boundedReachAux]
  | succ B ih =>
      cases B with
      | zero =>
          change (List.zipWith (· || ·) (boundedReachAux n m f j 0).1
            (oneStepVec n m f j)).length = n ∧ (oneStepVec n m f j).length = n
          simp [ih.1, oneStepVec]
      | succ B' =>
          change (List.zipWith (· || ·) (boundedReachAux n m f j (B' + 1)).1
            (nextStepVec n m f (boundedReachAux n m f j (B' + 1)).2)).length = n ∧
            (nextStepVec n m f (boundedReachAux n m f j (B' + 1)).2).length = n
          simp [ih.1, nextStepVec]

private theorem boundedReachAux_fst_getD (n m : ℕ) (f : Fin m → Fin n → Fin n)
    (j : Fin n) (B : ℕ) (i : Fin n) :
    (boundedReachAux n m f j B).1.getD i.1 false = boundedReachBool n m f B i j := by
  induction B with
  | zero =>
      simp [boundedReachAux, boundedReachBool, List.getD_eq_getElem?_getD]
  | succ B ih =>
      have hlen1 : i.1 < (boundedReachAux n m f j B).1.length := by
        rw [(boundedReachAux_length n m f j B).1]
        exact i.isLt
      cases B with
      | zero =>
          have hlen2 : i.1 < (oneStepVec n m f j).length := by
            simp [oneStepVec, i.isLt]
          have hzip := list_getD_zipWith_or (boundedReachAux n m f j 0).1
            (oneStepVec n m f j) i.1 hlen1 hlen2
          have hsnd : (oneStepVec n m f j).getD i.1 false = kStepReachBool n m f 1 i j := by
            simpa [boundedReachAux] using boundedReachAux_snd_getD n m f j 1 i
          change (List.zipWith (· || ·) (boundedReachAux n m f j 0).1
            (oneStepVec n m f j)).getD i.1 false = boundedReachBool n m f 1 i j
          rw [hzip, ih, hsnd]
          simp [boundedReachBool]
      | succ B' =>
          have hne : (B' + 1 == 0) = false := rfl
          have hlen2 : i.1 < (nextStepVec n m f (boundedReachAux n m f j (B' + 1)).2).length := by
            simp [nextStepVec, i.isLt]
          have hzip := list_getD_zipWith_or (boundedReachAux n m f j (B' + 1)).1
            (nextStepVec n m f (boundedReachAux n m f j (B' + 1)).2) i.1 hlen1 hlen2
          have hsnd : (nextStepVec n m f (boundedReachAux n m f j (B' + 1)).2).getD i.1 false =
              kStepReachBool n m f (B' + 2) i j := by
            simpa [boundedReachAux, hne] using boundedReachAux_snd_getD n m f j (B' + 2) i
          have hbr : boundedReachBool n m f (B' + 2) i j =
              (boundedReachBool n m f (B' + 1) i j || kStepReachBool n m f (B' + 2) i j) := by
            rw [boundedReachBool, boundedReachBool, List.range_succ, List.any_append,
              List.any_cons, List.any_nil, Bool.or_false]
          change (List.zipWith (· || ·) (boundedReachAux n m f j (B' + 1)).1
            (nextStepVec n m f (boundedReachAux n m f j (B' + 1)).2)).getD i.1 false =
              boundedReachBool n m f (B' + 2) i j
          rw [hzip, ih, hsnd, hbr]

private theorem reachBool_eq_reachTable (n m : ℕ) (f : Fin m → Fin n → Fin n) (i j : Fin n) :
    reachBool n m f i j = ((reachTable n m f).getD j.1 []).getD i.1 false := by
  rw [reachTable, list_getD_ofFn]
  exact (boundedReachAux_fst_getD n m f j n i).symm

end FastKernelReachability

/-! ### 4. Target Set and Examples 1–3 -/

section ExamplesSetup

/-- Column-lookup helper on `Fin 8` mapping `0..7` to `c0..c7`. -/
abbrev colMap8 (c0 c1 c2 c3 c4 c5 c6 c7 : Fin 8) (i : Fin 8) : Fin 8 :=
  if i.1 == 0 then c0
  else if i.1 == 1 then c1
  else if i.1 == 2 then c2
  else if i.1 == 3 then c3
  else if i.1 == 4 then c4
  else if i.1 == 5 then c5
  else if i.1 == 6 then c6
  else c7

/-- Computable Boolean indicator of the target set
`\mathcal M = \{\ddelta_8^3, \ddelta_8^4, \ddelta_8^6, \ddelta_8^7, \ddelta_8^8\}`
(`0`-based indices `{2, 3, 5, 6, 7} ⊆ Fin 8`). -/
def exampleMBool (i : Fin 8) : Bool :=
  decide (i.1 ∈ ({2, 3, 5, 6, 7} : Finset ℕ))

/-- Target subset `\mathcal M = \{\ddelta_8^3, \ddelta_8^4, \ddelta_8^6, \ddelta_8^7, \ddelta_8^8\}`
of `LogicState 8` used in `\label{SubSectionExample}`. -/
def exampleM : Set (LogicState 8) :=
  {x | exampleMBool (idx x) = true}

/-- Definitional unfolding of `exampleM`. -/
theorem exampleM_def : exampleM = {x : LogicState 8 | exampleMBool (idx x) = true} :=
  rfl

@[simp]
theorem mem_exampleM_iff (x : LogicState 8) :
    x ∈ exampleM ↔ exampleMBool (idx x) = true :=
  Iff.rfl

/-- Column index maps of `\label{Example1}` (`L_1 = \ddelta_8[2,3,4,3,8,7,6,7]`,
`L_2 = \ddelta_8[5,5,5,3,6,7,7,6]` in `1`-based notation). -/
def example1F (j : Fin 2) (i : Fin 8) : Fin 8 :=
  if j.1 == 0 then colMap8 1 2 3 2 7 6 5 6 i
  else colMap8 4 4 4 2 5 6 6 5 i

/-- Switched LDS of `\label{Example1}` (`N = 8`, `M = 2`). -/
def example1LDS : SwitchedLDS 8 2 :=
  SwitchedLDS.ofColFun example1F

/-- Definitional unfolding of `example1LDS`. -/
theorem example1LDS_def : example1LDS = SwitchedLDS.ofColFun example1F :=
  rfl

/-- Column index maps of `\label{Example2}` (`L_1 = \ddelta_8[2,3,6,3,8,7,6,7]`,
`L_2 = \ddelta_8[5,5,5,7,6,7,7,6]` in `1`-based notation). -/
def example2F (j : Fin 2) (i : Fin 8) : Fin 8 :=
  if j.1 == 0 then colMap8 1 2 5 2 7 6 5 6 i
  else colMap8 4 4 4 6 5 6 6 5 i

/-- Switched LDS of `\label{Example2}` (`N = 8`, `M = 2`). -/
def example2LDS : SwitchedLDS 8 2 :=
  SwitchedLDS.ofColFun example2F

/-- Definitional unfolding of `example2LDS`. -/
theorem example2LDS_def : example2LDS = SwitchedLDS.ofColFun example2F :=
  rfl

/-- Column index maps of `\label{Example3}` (`L_1 = \ddelta_8[2,3,2,6,6,7,6,6]`,
`L_2 = \ddelta_8[5,5,3,7,8,7,7,7]` in `1`-based notation). -/
def example3F (j : Fin 2) (i : Fin 8) : Fin 8 :=
  if j.1 == 0 then colMap8 1 2 1 5 5 6 5 5 i
  else colMap8 4 4 2 6 7 6 6 6 i

/-- Switched LDS of `\label{Example3}` (`N = 8`, `M = 2`). -/
def example3LDS : SwitchedLDS 8 2 :=
  SwitchedLDS.ofColFun example3F

/-- Definitional unfolding of `example3LDS`. -/
theorem example3LDS_def : example3LDS = SwitchedLDS.ofColFun example3F :=
  rfl

end ExamplesSetup

/-! ### 5. Verification of Examples 1, 2, and 3 -/

section ExamplesVerification

/-! #### Example 1 -/

private theorem example1_reachBool_diag_iff (i : Fin 8) :
    reachBool 8 2 example1F i i = true ↔ i.1 ∈ ({2, 3, 5, 6} : Finset ℕ) := by
  rw [reachBool_eq_reachTable]
  revert i
  decide +kernel

private theorem example1_lrisBool_iff (i : Fin 8) :
    lrisBool 8 2 example1F exampleMBool i = true ↔ i.1 ∈ ({5, 6, 7} : Finset ℕ) := by
  rw [lrisBool]
  simp_rw [reachBool_eq_reachTable]
  revert i
  decide +kernel

/-- In `\label{Example1}`, `[\mathbf R]_{i,i} = 0` for every `i \in \mathrm{Idx}(\mathcal M^c)`. -/
theorem example1LDS_reachMat_diag_compl (i : Fin 8) (hi : exampleMBool i = false) :
    example1LDS.reachMat i i = 0 := by
  rw [example1LDS, reachMat_eq_zero_iff_reachBool_false 8 2 zero_lt_two example1F i i,
    reachBool_eq_reachTable]
  revert i hi
  decide +kernel

/-- In `\label{Example1}`, the self-reachable set is
`\mathcal C_0 = \{\ddelta_8^3, \ddelta_8^4, \ddelta_8^6, \ddelta_8^7\}`. -/
theorem example1LDS_selfReachableSet_eq :
    example1LDS.selfReachableSet = {x : LogicState 8 | (idx x).1 ∈ ({2, 3, 5, 6} : Finset ℕ)} := by
  ext x
  rw [SwitchedLDS.mem_selfReachableSet_iff, example1LDS,
    isSelfReachable_ofColFun_iff 8 2 zero_lt_two example1F x, example1_reachBool_diag_iff]
  rfl

/-- In `\label{Example1}`, `\ddelta_8^5 \in \mathcal M^c` is reachable from the self-reachable
states `\ddelta_8^3` and `\ddelta_8^4` (`[\mathbf R]_{5,3} > 0` and `[\mathbf R]_{5,4} > 0`). -/
theorem example1LDS_reachMat_five_pos :
    0 < example1LDS.reachMat 4 2 ∧ 0 < example1LDS.reachMat 4 3 := by
  simp only [example1LDS, reachMat_pos_iff_reachBool 8 2 zero_lt_two example1F,
    reachBool_eq_reachTable]
  decide +kernel

/-- In `\label{Example1}`, the LRIS in `\mathcal M` is
`I(\mathcal M) = \{\ddelta_8^6, \ddelta_8^7, \ddelta_8^8\}`. -/
theorem example1LDS_lris_eq :
    example1LDS.lris exampleM = {x : LogicState 8 | (idx x).1 ∈ ({5, 6, 7} : Finset ℕ)} := by
  ext x
  rw [example1LDS, exampleM, mem_lris_ofColFun_iff 8 2 zero_lt_two example1F exampleMBool x,
    example1_lrisBool_iff]
  rfl

private theorem example1_step_abs (x : LogicState 8)
    (hx : (idx x).1 ∈ ({5, 6, 7} : Finset ℕ)) (j : Fin 2) :
    (idx (example1LDS.step j x)).1 ∈ ({5, 6, 7} : Finset ℕ) := by
  rw [example1LDS, SwitchedLDS.step_ofColFun, idx_deltaState]
  generalize idx x = i at hx ⊢
  clear x
  revert i j hx
  decide +kernel

private theorem example1_traj_abs {t₀ : ℕ} {x₀ : LogicState 8} {σ : ℕ → Fin 2}
    (ht₀ : (idx (example1LDS.traj t₀ x₀ σ)).1 ∈ ({5, 6, 7} : Finset ℕ)) :
    ∀ t : ℕ, t₀ ≤ t → (idx (example1LDS.traj t x₀ σ)).1 ∈ ({5, 6, 7} : Finset ℕ) := by
  intro t ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => simpa using ht₀
  | succ d ih =>
      rw [← add_assoc, SwitchedLDS.traj_succ]
      exact example1_step_abs _ ih (σ (t₀ + d))

private theorem example1_step_four {x : LogicState 8} (hx : (idx x).1 = 4) (j : Fin 2) :
    (idx (example1LDS.step j x)).1 ∈ ({5, 6, 7} : Finset ℕ) := by
  rw [example1LDS, SwitchedLDS.step_ofColFun, idx_deltaState]
  generalize idx x = i at hx ⊢
  clear x
  revert i j hx
  decide +kernel

private theorem example1_transient_step (x : LogicState 8) (j : Fin 2)
    (h1 : (idx x).1 ∈ ({0, 1, 2, 3} : Finset ℕ))
    (h2 : (idx (example1LDS.step j x)).1 ∈ ({0, 1, 2, 3} : Finset ℕ)) :
    (idx (example1LDS.step j x)).1 ∈ ({1, 2, 3} : Finset ℕ) := by
  rw [example1LDS, SwitchedLDS.step_ofColFun, idx_deltaState] at h2 ⊢
  generalize idx x = i at h1 h2 ⊢
  clear x
  revert i j h1 h2
  decide +kernel

private theorem example1_transient_step2 (x : LogicState 8) (j : Fin 2)
    (h1 : (idx x).1 ∈ ({1, 2, 3} : Finset ℕ))
    (h2 : (idx (example1LDS.step j x)).1 ∈ ({0, 1, 2, 3} : Finset ℕ)) :
    (idx (example1LDS.step j x)).1 ∈ ({2, 3} : Finset ℕ) := by
  rw [example1LDS, SwitchedLDS.step_ofColFun, idx_deltaState] at h2 ⊢
  generalize idx x = i at h1 h2 ⊢
  clear x
  revert i j h1 h2
  decide +kernel

private theorem example1_cycle_step (x : LogicState 8) (j : Fin 2)
    (h1 : (idx x).1 ∈ ({2, 3} : Finset ℕ))
    (h2 : (idx (example1LDS.step j x)).1 ∈ ({0, 1, 2, 3} : Finset ℕ)) :
    (idx (example1LDS.step j x)).1 ∈ ({2, 3} : Finset ℕ) := by
  rw [example1LDS, SwitchedLDS.step_ofColFun, idx_deltaState] at h2 ⊢
  generalize idx x = i at h1 h2 ⊢
  clear x
  revert i j h1 h2
  decide +kernel

private theorem example1_trichotomy (i : Fin 8) :
    (i.1 ∈ ({0, 1, 2, 3} : Finset ℕ) ∧ (i.1 ≠ 4 ∧ i.1 ∉ ({5, 6, 7} : Finset ℕ))) ∨
      i.1 = 4 ∨ i.1 ∈ ({5, 6, 7} : Finset ℕ) := by
  revert i
  decide +kernel

private theorem example1_mem_M_of_abs (x : LogicState 8)
    (hx : (idx x).1 ∈ ({5, 6, 7} : Finset ℕ)) : x ∈ exampleM := by
  rw [mem_exampleM_iff]
  generalize idx x = i at hx ⊢
  clear x
  revert i hx
  decide +kernel

private theorem example1_mem_M_of_cycle (x : LogicState 8)
    (hx : (idx x).1 ∈ ({2, 3} : Finset ℕ)) : x ∈ exampleM := by
  rw [mem_exampleM_iff]
  generalize idx x = i at hx ⊢
  clear x
  revert i hx
  decide +kernel

/-- The LDS in `\label{Example1}` is robustly `\mathcal M`-stable. -/
theorem example1LDS_isRobustlyStable : example1LDS.IsRobustlyStable exampleM := by
  intro x₀ σ
  by_cases hex : ∃ t₀ : ℕ,
      (idx (example1LDS.traj t₀ x₀ σ)).1 = 4 ∨
        (idx (example1LDS.traj t₀ x₀ σ)).1 ∈ ({5, 6, 7} : Finset ℕ)
  · obtain ⟨t₀, h4 | habs⟩ := hex
    · refine ⟨t₀ + 1, Nat.succ_pos t₀, fun t ht ↦ ?_⟩
      have habs1 : (idx (example1LDS.traj (t₀ + 1) x₀ σ)).1 ∈ ({5, 6, 7} : Finset ℕ) := by
        rw [SwitchedLDS.traj_succ]
        exact example1_step_four h4 (σ t₀)
      exact example1_mem_M_of_abs _ (example1_traj_abs habs1 t (Nat.le_of_lt ht))
    · refine ⟨t₀ + 1, Nat.succ_pos t₀, fun t ht ↦ ?_⟩
      exact example1_mem_M_of_abs _ (example1_traj_abs habs t (by omega))
  · push Not at hex
    have hlow : ∀ t : ℕ, (idx (example1LDS.traj t x₀ σ)).1 ∈ ({0, 1, 2, 3} : Finset ℕ) := by
      intro t
      rcases example1_trichotomy (idx (example1LDS.traj t x₀ σ)) with ⟨h, _⟩ | h4 | habs
      · exact h
      · exact False.elim ((hex t).1 h4)
      · exact False.elim ((hex t).2 habs)
    have hstep1 : (idx (example1LDS.traj 1 x₀ σ)).1 ∈ ({1, 2, 3} : Finset ℕ) := by
      rw [SwitchedLDS.traj_succ]
      exact example1_transient_step _ (σ 0) (hlow 0) (hlow 1)
    have hstep2 : (idx (example1LDS.traj 2 x₀ σ)).1 ∈ ({2, 3} : Finset ℕ) := by
      rw [SwitchedLDS.traj_succ]
      exact example1_transient_step2 _ (σ 1) hstep1 (hlow 2)
    refine ⟨2, zero_lt_two, fun t ht ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt ht)
    have hcyc : ∀ k : ℕ, (idx (example1LDS.traj (2 + k) x₀ σ)).1 ∈ ({2, 3} : Finset ℕ) := by
      intro k
      induction k with
      | zero => simpa using hstep2
      | succ k ih =>
          rw [← add_assoc, SwitchedLDS.traj_succ]
          exact example1_cycle_step _ (σ (2 + k)) ih (hlow (2 + k + 1))
    exact example1_mem_M_of_cycle _ (hcyc d)

private theorem example1_mode0_cycle (k : ℕ) :
    example1LDS.traj (2 * k) (deltaState 8 2) (fun _ ↦ 0) = deltaState 8 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [mul_add, mul_one, SwitchedLDS.traj_succ, SwitchedLDS.traj_succ, ih]
      simp only [example1LDS, SwitchedLDS.step_ofColFun, idx_deltaState]
      congr 1

/-- The LDS in `\label{Example1}` is not uniformly robustly `\mathcal M`-stable. -/
theorem example1LDS_not_isUniformlyRobustlyStable :
    ¬ example1LDS.IsUniformlyRobustlyStable exampleM := by
  rintro ⟨T, _, hunif⟩
  let σ : ℕ → Fin 2 := fun t ↦ if t < 2 * T then 0 else 1
  have hprefix : example1LDS.traj (2 * T) (deltaState 8 2) σ = deltaState 8 2 := by
    rw [example1LDS.traj_congr (σ₂ := fun _ ↦ 0) (fun s hs ↦ by simp [σ, hs])]
    exact example1_mode0_cycle T
  have hat : example1LDS.traj (2 * T + 1) (deltaState 8 2) σ = deltaState 8 4 := by
    rw [SwitchedLDS.traj_succ, hprefix]
    simp only [σ, lt_self_iff_false, ↓reduceIte, example1LDS, SwitchedLDS.step_ofColFun,
      idx_deltaState]
    congr 1
  have hmem := hunif (deltaState 8 2) σ (2 * T + 1) (by omega)
  rw [hat, mem_exampleM_iff, idx_deltaState] at hmem
  revert hmem
  decide +kernel

/-- The LDS in `\label{Example1}` is not robustly `I(\mathcal M)`-stable. -/
theorem example1LDS_not_isRobustlyStable_lris :
    ¬ example1LDS.IsRobustlyStable (example1LDS.lris exampleM) := by
  intro hrob
  obtain ⟨T, _, hT⟩ := hrob (deltaState 8 2) (fun _ ↦ 0)
  have hmem := hT (2 * T + 2) (by omega)
  have heq : 2 * T + 2 = 2 * (T + 1) := by ring
  rw [heq, example1_mode0_cycle (T + 1), example1LDS_lris_eq] at hmem
  simp only [Set.mem_ofPred_eq, idx_deltaState] at hmem
  revert hmem
  decide +kernel

/-! #### Example 2 -/

private theorem example2_reachBool_diag_iff (i : Fin 8) :
    reachBool 8 2 example2F i i = true ↔ i.1 ∈ ({5, 6} : Finset ℕ) := by
  rw [reachBool_eq_reachTable]
  revert i
  decide +kernel

private theorem example2_lrisBool_iff (i : Fin 8) :
    lrisBool 8 2 example2F exampleMBool i = true ↔ i.1 ∈ ({5, 6, 7} : Finset ℕ) := by
  rw [lrisBool]
  simp_rw [reachBool_eq_reachTable]
  revert i
  decide +kernel

/-- In `\label{Example2}`, the self-reachable set is
`\mathcal C_0 = \{\ddelta_8^6, \ddelta_8^7\}`. -/
theorem example2LDS_selfReachableSet_eq :
    example2LDS.selfReachableSet = {x : LogicState 8 | (idx x).1 ∈ ({5, 6} : Finset ℕ)} := by
  ext x
  rw [SwitchedLDS.mem_selfReachableSet_iff, example2LDS,
    isSelfReachable_ofColFun_iff 8 2 zero_lt_two example2F x, example2_reachBool_diag_iff]
  rfl

/-- In `\label{Example2}`, no state in `\mathcal C_0` has a directed path in the STG to
`\mathcal M^c`. -/
theorem example2LDS_no_path_from_selfReachable_to_compl :
    ∀ x ∈ example2LDS.selfReachableSet, ∀ y ∉ exampleM, ¬ example2LDS.stgHasPath x y := by
  intro x hx y hy hpath
  rw [example2LDS_selfReachableSet_eq] at hx
  change (idx x).1 ∈ ({5, 6} : Finset ℕ) at hx
  rw [mem_exampleM_iff] at hy
  rw [example2LDS, SwitchedLDS.stgHasPath_iff_isReachable _ zero_lt_two,
    isReachable_ofColFun_iff 8 2 zero_lt_two example2F] at hpath
  generalize idx x = ix at hx hpath
  generalize idx y = iy at hy hpath
  clear x y
  rw [reachBool_eq_reachTable] at hpath
  revert ix iy hx hy hpath
  decide +kernel

/-- In `\label{Example2}`, the LRIS in `\mathcal M` is
`I(\mathcal M) = \{\ddelta_8^6, \ddelta_8^7, \ddelta_8^8\}`. -/
theorem example2LDS_lris_eq :
    example2LDS.lris exampleM = {x : LogicState 8 | (idx x).1 ∈ ({5, 6, 7} : Finset ℕ)} := by
  ext x
  rw [example2LDS, exampleM, mem_lris_ofColFun_iff 8 2 zero_lt_two example2F exampleMBool x,
    example2_lrisBool_iff]
  rfl

/-- In `\label{Example2}`, `I(\mathcal M)` contains all self-reachable states (`\mathcal C_0`). -/
theorem example2LDS_selfReachableSet_subset_lris :
    example2LDS.selfReachableSet ⊆ example2LDS.lris exampleM := by
  rw [example2LDS_selfReachableSet_eq, example2LDS_lris_eq]
  intro x hx
  change (idx x).1 ∈ ({5, 6} : Finset ℕ) at hx
  change (idx x).1 ∈ ({5, 6, 7} : Finset ℕ)
  generalize idx x = i at hx ⊢
  clear x
  revert i hx
  decide +kernel

private theorem example2_step_s1 (x : LogicState 8) (j : Fin 2) :
    (idx (example2LDS.step j x)).1 ∈ ({1, 2, 4, 5, 6, 7} : Finset ℕ) := by
  rw [example2LDS, SwitchedLDS.step_ofColFun, idx_deltaState]
  generalize idx x = i
  clear x
  revert i j
  decide +kernel

private theorem example2_step_s2 (x : LogicState 8)
    (hx : (idx x).1 ∈ ({1, 2, 4, 5, 6, 7} : Finset ℕ)) (j : Fin 2) :
    (idx (example2LDS.step j x)).1 ∈ ({2, 4, 5, 6, 7} : Finset ℕ) := by
  rw [example2LDS, SwitchedLDS.step_ofColFun, idx_deltaState]
  generalize idx x = i at hx ⊢
  clear x
  revert i j hx
  decide +kernel

private theorem example2_step_s3 (x : LogicState 8)
    (hx : (idx x).1 ∈ ({2, 4, 5, 6, 7} : Finset ℕ)) (j : Fin 2) :
    (idx (example2LDS.step j x)).1 ∈ ({4, 5, 6, 7} : Finset ℕ) := by
  rw [example2LDS, SwitchedLDS.step_ofColFun, idx_deltaState]
  generalize idx x = i at hx ⊢
  clear x
  revert i j hx
  decide +kernel

private theorem example2_step_s4 (x : LogicState 8)
    (hx : (idx x).1 ∈ ({4, 5, 6, 7} : Finset ℕ)) (j : Fin 2) :
    (idx (example2LDS.step j x)).1 ∈ ({5, 6, 7} : Finset ℕ) := by
  rw [example2LDS, SwitchedLDS.step_ofColFun, idx_deltaState]
  generalize idx x = i at hx ⊢
  clear x
  revert i j hx
  decide +kernel

private theorem example2_step_abs (x : LogicState 8)
    (hx : (idx x).1 ∈ ({5, 6, 7} : Finset ℕ)) (j : Fin 2) :
    (idx (example2LDS.step j x)).1 ∈ ({5, 6, 7} : Finset ℕ) := by
  rw [example2LDS, SwitchedLDS.step_ofColFun, idx_deltaState]
  generalize idx x = i at hx ⊢
  clear x
  revert i j hx
  decide +kernel

/-- The LDS in `\label{Example2}` is uniformly robustly `I(\mathcal M)`-stable. -/
theorem example2LDS_isUniformlyRobustlyStable_lris :
    example2LDS.IsUniformlyRobustlyStable (example2LDS.lris exampleM) := by
  refine ⟨3, by norm_num, fun x₀ σ t ht ↦ ?_⟩
  have hs1 : (idx (example2LDS.traj 1 x₀ σ)).1 ∈ ({1, 2, 4, 5, 6, 7} : Finset ℕ) :=
    example2_step_s1 x₀ (σ 0)
  have hs2 : (idx (example2LDS.traj 2 x₀ σ)).1 ∈ ({2, 4, 5, 6, 7} : Finset ℕ) :=
    example2_step_s2 _ hs1 (σ 1)
  have hs3 : (idx (example2LDS.traj 3 x₀ σ)).1 ∈ ({4, 5, 6, 7} : Finset ℕ) :=
    example2_step_s3 _ hs2 (σ 2)
  have hs4 : (idx (example2LDS.traj 4 x₀ σ)).1 ∈ ({5, 6, 7} : Finset ℕ) :=
    example2_step_s4 _ hs3 (σ 3)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ t by omega)
  have habs : ∀ k : ℕ, (idx (example2LDS.traj (4 + k) x₀ σ)).1 ∈ ({5, 6, 7} : Finset ℕ) := by
    intro k
    induction k with
    | zero => simpa using hs4
    | succ k ih =>
        rw [← add_assoc, SwitchedLDS.traj_succ]
        exact example2_step_abs _ ih (σ (4 + k))
  rw [example2LDS_lris_eq]
  exact habs d

/-- The LDS in `\label{Example2}` is uniformly robustly `\mathcal M`-stable. -/
theorem example2LDS_isUniformlyRobustlyStable :
    example2LDS.IsUniformlyRobustlyStable exampleM := by
  obtain ⟨T, hT, hunif⟩ := example2LDS_isUniformlyRobustlyStable_lris
  exact ⟨T, hT, fun x₀ σ t ht ↦ example2LDS.lris_subset exampleM (hunif x₀ σ t ht)⟩

/-- The LDS in `\label{Example2}` is robustly `I(\mathcal M)`-stable. -/
theorem example2LDS_isRobustlyStable_lris :
    example2LDS.IsRobustlyStable (example2LDS.lris exampleM) :=
  example2LDS_isUniformlyRobustlyStable_lris.isRobustlyStable

/-- The LDS in `\label{Example2}` is finite-time `\mathcal M`-stable with ratio one. -/
theorem example2LDS_isFiniteTimeStableRatioOne :
    example2LDS.IsFiniteTimeStableRatioOne exampleM :=
  (example2LDS.isFiniteTimeStableRatioOne_iff_isUniformlyRobustlyStable
    zero_lt_two exampleM).mpr example2LDS_isUniformlyRobustlyStable

/-! #### Example 3 -/

private theorem example3_reachBool_diag_iff (i : Fin 8) :
    reachBool 8 2 example3F i i = true ↔ i.1 ∈ ({1, 2, 5, 6} : Finset ℕ) := by
  rw [reachBool_eq_reachTable]
  revert i
  decide +kernel

private theorem example3_lrisBool_iff (i : Fin 8) :
    lrisBool 8 2 example3F exampleMBool i = true ↔ i.1 ∈ ({3, 5, 6, 7} : Finset ℕ) := by
  rw [lrisBool]
  simp_rw [reachBool_eq_reachTable]
  revert i
  decide +kernel

/-- In `\label{Example3}`, the LRIS in `\mathcal M` is
`I(\mathcal M) = \{\ddelta_8^4, \ddelta_8^6, \ddelta_8^7, \ddelta_8^8\}`. -/
theorem example3LDS_lris_eq :
    example3LDS.lris exampleM = {x : LogicState 8 | (idx x).1 ∈ ({3, 5, 6, 7} : Finset ℕ)} := by
  ext x
  rw [example3LDS, exampleM, mem_lris_ofColFun_iff 8 2 zero_lt_two example3F exampleMBool x,
    example3_lrisBool_iff]
  rfl

/-- In `\label{Example3}`, the self-reachable set is
`\mathcal C_0 = \{\ddelta_8^2, \ddelta_8^3, \ddelta_8^6, \ddelta_8^7\}`. -/
theorem example3LDS_selfReachableSet_eq :
    example3LDS.selfReachableSet = {x : LogicState 8 | (idx x).1 ∈ ({1, 2, 5, 6} : Finset ℕ)} := by
  ext x
  rw [SwitchedLDS.mem_selfReachableSet_iff, example3LDS,
    isSelfReachable_ofColFun_iff 8 2 zero_lt_two example3F x, example3_reachBool_diag_iff]
  rfl

/-- In `\label{Example3}`, every vertex in the STG has a directed path to `I(\mathcal M)`. -/
theorem example3LDS_forall_exists_path_to_lris :
    ∀ x : LogicState 8, ∃ y ∈ example3LDS.lris exampleM, example3LDS.stgHasPath x y := by
  intro x
  refine ⟨deltaState 8 5, ?_, ?_⟩
  · rw [example3LDS_lris_eq]
    simp
  · rw [example3LDS, SwitchedLDS.stgHasPath_iff_isReachable _ zero_lt_two,
      isReachable_ofColFun_iff 8 2 zero_lt_two example3F, idx_deltaState, reachBool_eq_reachTable]
    generalize idx x = i
    clear x
    revert i
    decide +kernel

/-- In `\label{Example3}`, `\ddelta_8^2 \in \mathcal M^c` is self-reachable. -/
theorem example3LDS_delta2_not_mem_exampleM_and_selfReachable :
    deltaState 8 1 ∉ exampleM ∧ example3LDS.IsSelfReachable (deltaState 8 1) := by
  refine ⟨?_, ?_⟩
  · rw [mem_exampleM_iff, idx_deltaState]
    decide +kernel
  · rw [example3LDS, ← reachBool_diag_eq_true_iff 8 2 zero_lt_two example3F 1,
      reachBool_eq_reachTable]
    decide +kernel

private theorem example3_mode0_cycle (k : ℕ) :
    example3LDS.traj (2 * k) (deltaState 8 1) (fun _ ↦ 0) = deltaState 8 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [mul_add, mul_one, SwitchedLDS.traj_succ, SwitchedLDS.traj_succ, ih]
      simp only [example3LDS, SwitchedLDS.step_ofColFun, idx_deltaState]
      congr 1

/-- The LDS in `\label{Example3}` is not robustly `\mathcal M`-stable. -/
theorem example3LDS_not_isRobustlyStable :
    ¬ example3LDS.IsRobustlyStable exampleM := by
  intro hrob
  obtain ⟨T, _, hT⟩ := hrob (deltaState 8 1) (fun _ ↦ 0)
  have hmem := hT (2 * T + 2) (by omega)
  have heq : 2 * T + 2 = 2 * (T + 1) := by ring
  rw [heq, example3_mode0_cycle (T + 1), mem_exampleM_iff, idx_deltaState] at hmem
  revert hmem
  decide +kernel

private def example3Core : Set (LogicState 8) :=
  {x | (idx x).1 ∈ ({5, 6} : Finset ℕ)}

private theorem example3Core_subset_exampleM : example3Core ⊆ exampleM := by
  intro x hx
  rw [mem_exampleM_iff]
  change (idx x).1 ∈ ({5, 6} : Finset ℕ) at hx
  generalize idx x = i at hx ⊢
  clear x
  revert i hx
  decide +kernel

private theorem example3_isRobustlyInvariant_core :
    example3LDS.IsRobustlyInvariant example3Core := by
  rw [example3LDS.isRobustlyInvariant_iff_forall_step]
  intro x hx j
  change (idx x).1 ∈ ({5, 6} : Finset ℕ) at hx
  change (idx (example3LDS.step j x)).1 ∈ ({5, 6} : Finset ℕ)
  rw [example3LDS, SwitchedLDS.step_ofColFun, idx_deltaState]
  generalize idx x = i at hx ⊢
  clear x
  revert i j hx
  decide +kernel

private theorem example3_trajPrefix_core_add (a b : ℕ) (σ : Fin (a + b) → Fin 2)
    (x₀ : LogicState 8)
    (h : example3LDS.trajPrefix a (fun s : Fin a ↦ σ ⟨s.1, by omega⟩) x₀ ∈ example3Core) :
    example3LDS.trajPrefix (a + b) σ x₀ ∈ example3Core := by
  let τ : ℕ → Fin 2 := fun t ↦ if ht : t < a + b then σ ⟨t, ht⟩ else 0
  have hfull : example3LDS.traj (a + b) x₀ τ = example3LDS.trajPrefix (a + b) σ x₀ := by
    rw [example3LDS.traj_eq_trajPrefix]
    congr 1
    ext s
    simp [τ, s.isLt]
  have hpref : example3LDS.traj a x₀ τ =
      example3LDS.trajPrefix a (fun s : Fin a ↦ σ ⟨s.1, by omega⟩) x₀ := by
    rw [example3LDS.traj_eq_trajPrefix]
    congr 1
    ext s
    have hs : s.1 < a + b := by omega
    simp [τ, hs]
  rw [← hfull, example3LDS.traj_add, hpref]
  exact example3_isRobustlyInvariant_core _ h (fun s ↦ τ (a + s)) b

/-- Three-step state transition function for `\label{Example3}`. -/
def example3Step3 (j₀ j₁ j₂ : Fin 2) (i : Fin 8) : Fin 8 :=
  example3F j₂ (example3F j₁ (example3F j₀ i))

private theorem example3_exists_step3_core (i : Fin 8) :
    ∃ j₀ j₁ j₂ : Fin 2, (example3Step3 j₀ j₁ j₂ i).1 ∈ ({5, 6} : Finset ℕ) := by
  revert i
  decide +kernel

private theorem example3_exists_trajPrefix3_core (x₀ : LogicState 8) :
    ∃ σ : Fin 3 → Fin 2, example3LDS.trajPrefix 3 σ x₀ ∈ example3Core := by
  obtain ⟨j₀, j₁, j₂, hj⟩ := example3_exists_step3_core (idx x₀)
  let σ : Fin 3 → Fin 2 := fun s ↦ match s.1 with | 0 => j₀ | 1 => j₁ | _ => j₂
  refine ⟨σ, ?_⟩
  change (idx (example3LDS.trajPrefix 3 σ x₀)).1 ∈ ({5, 6} : Finset ℕ)
  have hidx : idx (example3LDS.trajPrefix 3 σ x₀) = example3Step3 j₀ j₁ j₂ (idx x₀) := by
    simp [example3LDS, example3Step3, σ]
  rw [hidx]
  exact hj

private noncomputable def example3BadPatterns (k : ℕ) (x₀ : LogicState 8) :
    Finset (Fin k → Fin 2) := by
  classical
  exact Finset.univ.filter fun σ ↦ example3LDS.trajPrefix k σ x₀ ∉ example3Core

private theorem mem_example3BadPatterns_iff (k : ℕ) (x₀ : LogicState 8)
    (σ : Fin k → Fin 2) :
    σ ∈ example3BadPatterns k x₀ ↔ example3LDS.trajPrefix k σ x₀ ∉ example3Core := by
  classical
  simp [example3BadPatterns]

private theorem example3_card_badPatterns_three (x₀ : LogicState 8) :
    (example3BadPatterns 3 x₀).card ≤ 7 := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := example3_exists_trajPrefix3_core x₀
  have hssub : example3BadPatterns 3 x₀ ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro huniv
    have hmem : σ₀ ∈ example3BadPatterns 3 x₀ := huniv ▸ Finset.mem_univ σ₀
    rw [mem_example3BadPatterns_iff] at hmem
    exact hmem hσ₀
  have hlt := Finset.card_lt_card hssub
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hlt
  omega

private def patternAppend (a b : ℕ) (σ₁ : Fin a → Fin 2) (σ₂ : Fin b → Fin 2) :
    Fin (a + b) → Fin 2 :=
  fun s ↦ if h : s.1 < a then σ₁ ⟨s.1, h⟩ else σ₂ ⟨s.1 - a, by omega⟩

private theorem trajPrefix_patternAppend (a b : ℕ) (σ₁ : Fin a → Fin 2) (σ₂ : Fin b → Fin 2)
    (x₀ : LogicState 8) :
    example3LDS.trajPrefix (a + b) (patternAppend a b σ₁ σ₂) x₀ =
      example3LDS.trajPrefix b σ₂ (example3LDS.trajPrefix a σ₁ x₀) := by
  let τ : ℕ → Fin 2 := fun t ↦ if ht : t < a + b then patternAppend a b σ₁ σ₂ ⟨t, ht⟩ else 0
  have h1 : example3LDS.traj (a + b) x₀ τ =
      example3LDS.trajPrefix (a + b) (patternAppend a b σ₁ σ₂) x₀ := by
    rw [example3LDS.traj_eq_trajPrefix]
    congr 1
    ext s
    simp [τ, s.isLt]
  have h2 : example3LDS.traj a x₀ τ = example3LDS.trajPrefix a σ₁ x₀ := by
    rw [example3LDS.traj_eq_trajPrefix]
    congr 1
    ext s
    have hs : s.1 < a + b := by omega
    simp [τ, hs, patternAppend, s.isLt]
  have h3 : example3LDS.traj b (example3LDS.trajPrefix a σ₁ x₀) (fun s ↦ τ (a + s)) =
      example3LDS.trajPrefix b σ₂ (example3LDS.trajPrefix a σ₁ x₀) := by
    rw [example3LDS.traj_eq_trajPrefix]
    congr 1
    ext s
    have hs : a + s.1 < a + b := by omega
    have hnot : ¬ (a + s.1 < a) := by omega
    simp [τ, hs, patternAppend, hnot]
  rw [← h1, example3LDS.traj_add, h2, h3]

private theorem example3_card_badPatterns_mul_three (q : ℕ) (x₀ : LogicState 8) :
    (example3BadPatterns (3 * q) x₀).card ≤ 7 ^ q := by
  classical
  induction q generalizing x₀ with
  | zero =>
      have hle := Finset.card_le_univ (example3BadPatterns (3 * 0) x₀)
      simpa using hle
  | succ q ih =>
      have hmul : 3 * (q + 1) = 3 * q + 3 := by ring
      rw [hmul]
      let S := (example3BadPatterns (3 * q) x₀).sigma
        fun σ₁ ↦ example3BadPatterns 3 (example3LDS.trajPrefix (3 * q) σ₁ x₀)
      have hcard : (example3BadPatterns (3 * q + 3) x₀).card ≤ S.card := by
        refine Finset.card_le_card_of_injOn
          (fun σ ↦ ⟨fun s : Fin (3 * q) ↦ σ ⟨s.1, by omega⟩,
            fun s : Fin 3 ↦ σ ⟨3 * q + s.1, by omega⟩⟩) ?_ ?_
        · intro σ hσ
          rw [Finset.mem_coe, mem_example3BadPatterns_iff] at hσ
          have h1 : (fun s : Fin (3 * q) ↦ σ ⟨s.1, by omega⟩) ∈
              example3BadPatterns (3 * q) x₀ := by
            rw [mem_example3BadPatterns_iff]
            intro hcore
            exact hσ (example3_trajPrefix_core_add (3 * q) 3 σ x₀ hcore)
          have h2 : (fun s : Fin 3 ↦ σ ⟨3 * q + s.1, by omega⟩) ∈
              example3BadPatterns 3
                (example3LDS.trajPrefix (3 * q) (fun s : Fin (3 * q) ↦ σ ⟨s.1, by omega⟩) x₀) := by
            rw [mem_example3BadPatterns_iff]
            have heq : patternAppend (3 * q) 3
                (fun s : Fin (3 * q) ↦ σ ⟨s.1, by omega⟩)
                (fun s : Fin 3 ↦ σ ⟨3 * q + s.1, by omega⟩) = σ := by
              ext s
              by_cases hs : s.1 < 3 * q
              · simp [patternAppend, hs]
              · have hsub : 3 * q + (s.1 - 3 * q) = s.1 := by omega
                simp [patternAppend, hs, hsub]
            rw [← trajPrefix_patternAppend, heq]
            exact hσ
          exact Finset.mem_sigma.mpr ⟨h1, h2⟩
        · intro σ₁ _ σ₂ _ hpair
          have h1 : (fun s : Fin (3 * q) ↦ σ₁ ⟨s.1, by omega⟩) =
              (fun s : Fin (3 * q) ↦ σ₂ ⟨s.1, by omega⟩) :=
            congrArg Sigma.fst hpair
          have h2 : (fun s : Fin 3 ↦ σ₁ ⟨3 * q + s.1, by omega⟩) =
              (fun s : Fin 3 ↦ σ₂ ⟨3 * q + s.1, by omega⟩) := by
            have heq := Sigma.ext_iff.mp hpair
            exact eq_of_heq heq.2
          ext s
          by_cases hs : s.1 < 3 * q
          · exact congrArg Fin.val (congrFun h1 ⟨s.1, hs⟩)
          · have hsub : 3 * q + (s.1 - 3 * q) = s.1 := by omega
            have hval := congrArg Fin.val (congrFun h2 ⟨s.1 - 3 * q, by omega⟩)
            simpa [hsub] using hval
      have hScard : S.card ≤ 7 ^ (q + 1) := by
        rw [Finset.card_sigma]
        calc
          ∑ σ₁ ∈ example3BadPatterns (3 * q) x₀,
              (example3BadPatterns 3 (example3LDS.trajPrefix (3 * q) σ₁ x₀)).card
            ≤ ∑ _σ₁ ∈ example3BadPatterns (3 * q) x₀, 7 :=
                Finset.sum_le_sum fun σ₁ _ ↦ example3_card_badPatterns_three _
          _ = (example3BadPatterns (3 * q) x₀).card * 7 := by simp
          _ ≤ 7 ^ q * 7 := Nat.mul_le_mul_right 7 (ih x₀)
          _ = 7 ^ (q + 1) := by ring
      exact hcard.trans hScard

private theorem example3_card_badPatterns_add (q r : ℕ) (x₀ : LogicState 8) :
    (example3BadPatterns (3 * q + r) x₀).card ≤ 7 ^ q * 2 ^ r := by
  classical
  have hle : (example3BadPatterns (3 * q + r) x₀).card ≤
      ((example3BadPatterns (3 * q) x₀) ×ˢ (Finset.univ : Finset (Fin r → Fin 2))).card := by
    refine Finset.card_le_card_of_injOn
      (fun σ ↦ (fun s : Fin (3 * q) ↦ σ ⟨s.1, by omega⟩,
        fun s : Fin r ↦ σ ⟨3 * q + s.1, by omega⟩)) ?_ ?_
    · intro σ hσ
      rw [Finset.mem_coe, mem_example3BadPatterns_iff] at hσ
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      rw [mem_example3BadPatterns_iff]
      intro hcore
      exact hσ (example3_trajPrefix_core_add (3 * q) r σ x₀ hcore)
    · intro σ₁ _ σ₂ _ hpair
      ext s
      by_cases hs : s.1 < 3 * q
      · exact congrArg Fin.val (congrFun (congrArg Prod.fst hpair) ⟨s.1, hs⟩)
      · have hsub : 3 * q + (s.1 - 3 * q) = s.1 := by omega
        have hval := congrArg Fin.val (congrFun (congrArg Prod.snd hpair) ⟨s.1 - 3 * q, by omega⟩)
        simpa [hsub] using hval
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hle
  exact hle.trans (Nat.mul_le_mul_right (2 ^ r) (example3_card_badPatterns_mul_three q x₀))

private theorem example3_card_badPatterns_le (k : ℕ) (x₀ : LogicState 8) :
    (example3BadPatterns k x₀).card ≤ 7 ^ (k / 3) * 2 ^ (k % 3) := by
  have h := example3_card_badPatterns_add (k / 3) (k % 3) x₀
  rwa [Nat.div_add_mod k 3] at h

private theorem example3_reachableRatioSet_ge (k : ℕ) (x₀ : LogicState 8) :
    1 - (7 / 8 : ℝ) ^ (k / 3) ≤ example3LDS.reachableRatioSet k x₀ exampleM := by
  classical
  have hsum : (example3LDS.reachablePatternsSet k x₀ example3Core).card +
      (example3BadPatterns k x₀).card = 2 ^ k := by
    have hunion : example3LDS.reachablePatternsSet k x₀ example3Core ∪
        example3BadPatterns k x₀ = Finset.univ := by
      ext σ
      simp only [Finset.mem_union, SwitchedLDS.mem_reachablePatternsSet_iff,
        mem_example3BadPatterns_iff, Finset.mem_univ, iff_true]
      exact em _
    have hdisj : Disjoint (example3LDS.reachablePatternsSet k x₀ example3Core)
        (example3BadPatterns k x₀) := by
      rw [Finset.disjoint_left]
      intro σ h1 h2
      rw [SwitchedLDS.mem_reachablePatternsSet_iff] at h1
      rw [mem_example3BadPatterns_iff] at h2
      exact h2 h1
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hsub : example3LDS.reachablePatternsSet k x₀ example3Core ⊆
      example3LDS.reachablePatternsSet k x₀ exampleM := by
    intro σ hσ
    rw [SwitchedLDS.mem_reachablePatternsSet_iff] at hσ ⊢
    exact example3Core_subset_exampleM hσ
  have hcard_le := Finset.card_le_card hsub
  have hbad_real : ((example3BadPatterns k x₀).card : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤
      (7 / 8 : ℝ) ^ (k / 3) := by
    have hnat : ((example3BadPatterns k x₀).card : ℝ) ≤
        ((7 ^ (k / 3) * 2 ^ (k % 3) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (example3_card_badPatterns_le k x₀)
    push_cast at hnat
    have hpow : ((2 ^ k : ℕ) : ℝ) = ((2 ^ (3 * (k / 3) + k % 3) : ℕ) : ℝ) := by
      congr 2
      exact (Nat.div_add_mod k 3).symm
    rw [hpow]
    push_cast
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k % 3) := by positivity
    calc
      ((example3BadPatterns k x₀).card : ℝ) / ((2 : ℝ) ^ (3 * (k / 3) + k % 3))
        ≤ ((7 : ℝ) ^ (k / 3) * (2 : ℝ) ^ (k % 3)) /
            ((2 : ℝ) ^ (3 * (k / 3)) * (2 : ℝ) ^ (k % 3)) := by
          rw [← pow_add]
          exact div_le_div_of_nonneg_right hnat (by positivity)
      _ = (7 : ℝ) ^ (k / 3) / (2 : ℝ) ^ (3 * (k / 3)) :=
          mul_div_mul_right _ _ h2pos.ne'
      _ = (7 / 8 : ℝ) ^ (k / 3) := by
          rw [pow_mul, show (2 : ℝ) ^ 3 = 8 by norm_num, div_pow]
  have hden : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  have hcore_eq : example3LDS.reachableRatioSet k x₀ example3Core =
      1 - ((example3BadPatterns k x₀).card : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
    rw [SwitchedLDS.reachableRatioSet_def]
    have hcast : ((example3LDS.reachablePatternsSet k x₀ example3Core).card : ℝ) =
        ((2 ^ k : ℕ) : ℝ) - ((example3BadPatterns k x₀).card : ℝ) := by
      have hsumR : ((example3LDS.reachablePatternsSet k x₀ example3Core).card : ℝ) +
          ((example3BadPatterns k x₀).card : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast hsum
      linarith
    rw [hcast, sub_div, div_self hden]
  have hratio_le : example3LDS.reachableRatioSet k x₀ example3Core ≤
      example3LDS.reachableRatioSet k x₀ exampleM := by
    rw [SwitchedLDS.reachableRatioSet_def, SwitchedLDS.reachableRatioSet_def]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
  linarith

private theorem example3_reachableRatioSet_le_one (k : ℕ) (x₀ : LogicState 8) :
    example3LDS.reachableRatioSet k x₀ exampleM ≤ 1 := by
  rw [SwitchedLDS.reachableRatioSet_def]
  have hcard : (example3LDS.reachablePatternsSet k x₀ exampleM).card ≤ 2 ^ k := by
    have hle := Finset.card_le_univ (example3LDS.reachablePatternsSet k x₀ exampleM)
    simpa using hle
  have hden : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  rw [div_le_one hden]
  exact Nat.cast_le.mpr hcard

private theorem tendsto_nat_add_one_div_three_atTop :
    Filter.Tendsto (fun k : ℕ ↦ (k + 1) / 3) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨3 * b, fun k hk ↦ ?_⟩
  omega

/-- The LDS in `\label{Example3}` is asymptotically `\mathcal M`-stable with ratio one. -/
theorem example3LDS_isAsymptoticallyStableRatioOne :
    example3LDS.IsAsymptoticallyStableRatioOne exampleM := by
  intro x₀
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (7 / 8 : ℝ) ^ ((k + 1) / 3))
      Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      tendsto_nat_add_one_div_three_atTop
  have hlow : Filter.Tendsto (fun k : ℕ ↦ 1 - (7 / 8 : ℝ) ^ ((k + 1) / 3))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun k ↦ example3_reachableRatioSet_ge (k + 1) x₀)
    (fun k ↦ example3_reachableRatioSet_le_one (k + 1) x₀)

end ExamplesVerification

end Papers.arxiv_2210_01015
