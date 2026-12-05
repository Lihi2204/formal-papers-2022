module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.RealRAM

import Mathlib.Data.Nat.Log

/-!
# Real-RAM Frame Lemmas, Hoare Combinators, and Reusable Subroutines

This module provides state-frame simplification lemmas, geometric expression macros (`dist`,
`cross2Expr`, `triPerim`), Hoare-style sequencing and `for`-loop rules, and reusable pure Real-RAM
(`Stmt false`) subroutines — including exact binary search (`O(log N)`) — shared across the exact
and approximation algorithms in this package.

## Main definitions

* `Papers.arxiv_2206_02396.RExpr.dist`, `Papers.arxiv_2206_02396.RExpr.cross2Expr`,
  `Papers.arxiv_2206_02396.RExpr.triPerim`: first-order Real-RAM geometric expressions.
* `Papers.arxiv_2206_02396.Stmt.ifThen`: one-branch conditional `ite c body skip`.
* `Papers.arxiv_2206_02396.Stmt.forRange`: counted `for` loop over `[lo, hi)`.
* `Papers.arxiv_2206_02396.binarySearchProg`: exact `O(log N)` lower-bound binary search over a
  sorted real array.

## Main results

* `Papers.arxiv_2206_02396.exec_forRange`: exact Hoare rule and linear step bound for
  `Stmt.forRange`.
* `Papers.arxiv_2206_02396.RealRAMState.liveSpace_le_of_high`: peak-space bounding lemma.
* `Papers.arxiv_2206_02396.exec_binarySearchProg`: exact correctness, `O(log N)` step bound, and
  frame preservation for `binarySearchProg`.
-/

public section

namespace Papers.arxiv_2206_02396

/-! ## Geometric Real-RAM Expressions -/

namespace RExpr

/-- First-order Real-RAM expression for squared Euclidean distance `(x1 - x2)² + (y1 - y2)²`. -/
@[expose] def distSq (x1 y1 x2 y2 : RExpr) : RExpr :=
  .add (.mul (.sub x1 x2) (.sub x1 x2)) (.mul (.sub y1 y2) (.sub y1 y2))

/-- First-order Real-RAM expression for Euclidean distance `dist (x1, y1) (x2, y2)`. -/
@[expose] def dist (x1 y1 x2 y2 : RExpr) : RExpr :=
  .sqrt (distSq x1 y1 x2 y2)

/-- First-order Real-RAM expression for `cross2 (ax, ay) (bx, by) (cx, cy)`. -/
@[expose] def cross2Expr (ax ay bx by_ cx cy : RExpr) : RExpr :=
  .sub (.mul (.sub bx ax) (.sub cy ay)) (.mul (.sub by_ ay) (.sub cx ax))

/-- First-order Real-RAM expression for `trianglePerimeter (ax, ay) (bx, by) (cx, cy)`. -/
@[expose] def triPerim (ax ay bx by_ cx cy : RExpr) : RExpr :=
  .add (.add (dist ax ay bx by_) (dist bx by_ cx cy)) (dist cx cy ax ay)

end RExpr

theorem evalR_dist (x1 y1 x2 y2 : RExpr) (σ : RealRAMState) :
    evalR (RExpr.dist x1 y1 x2 y2) σ =
      dist (mkPt (evalR x1 σ) (evalR y1 σ)) (mkPt (evalR x2 σ) (evalR y2 σ)) := by
  simp only [RExpr.dist, RExpr.distSq, evalR, dist_mkPt, sq]

theorem evalR_cross2 (ax ay bx by_ cx cy : RExpr) (σ : RealRAMState) :
    evalR (RExpr.cross2Expr ax ay bx by_ cx cy) σ =
      cross2 (mkPt (evalR ax σ) (evalR ay σ)) (mkPt (evalR bx σ) (evalR by_ σ))
        (mkPt (evalR cx σ) (evalR cy σ)) := by
  simp [RExpr.cross2Expr, evalR, cross2_eq_det]

theorem evalR_triPerim (ax ay bx by_ cx cy : RExpr) (σ : RealRAMState) :
    evalR (RExpr.triPerim ax ay bx by_ cx cy) σ =
      trianglePerimeter (mkPt (evalR ax σ) (evalR ay σ)) (mkPt (evalR bx σ) (evalR by_ σ))
        (mkPt (evalR cx σ) (evalR cy σ)) := by
  simp only [RExpr.triPerim, evalR, evalR_dist, trianglePerimeter_eq_sum]

/-! ## Structured Control-Flow Combinators and Hoare Rules -/

namespace Stmt

/-- One-armed conditional `if c then t else skip`. -/
@[expose] def ifThen {b : Bool} (c : BExpr) (t : Stmt b) : Stmt b :=
  .ite c t .skip

/-- Counted `for`-loop: initializes `r := lo`, then while `r < hi` executes `body` followed by
`r := r + 1`. -/
@[expose] def forRange {b : Bool} (r : Fin 32) (lo hi : NExpr) (body : Stmt b) : Stmt b :=
  .seq (.setN r lo)
    (.whileLoop (.nlt (.reg r) hi) (.seq body (.setN r (.add (.reg r) (.const 1)))))

end Stmt

/-- True-branch big-step rule for `Stmt.ifThen`. -/
theorem Exec.ifThen_true {b : Bool} {c : BExpr} {t : Stmt b} {σ σ' : RealRAMState} {dt : ℕ}
    (hc : evalB c σ = true) (ht : Exec t σ σ' dt) :
    Exec (.ifThen c t) σ σ' (1 + costB c + dt) :=
  .iteTrue hc ht

/-- False-branch big-step rule for `Stmt.ifThen` (no-op skip). -/
theorem Exec.ifThen_false {b : Bool} {c : BExpr} {t : Stmt b} {σ : RealRAMState}
    (hc : evalB c σ = false) :
    Exec (.ifThen c t) σ σ (1 + costB c) := by
  have h := Exec.iteFalse (t := t) hc (.skip σ)
  unfold Stmt.ifThen
  simpa using h

/-- Big-step sequencing rule for `Stmt.forRange` from initialization and loop execution. -/
theorem Exec.forRange_intro {b : Bool} {r : Fin 32} {lo hi : NExpr} {body : Stmt b}
    {σ₀ σ₁ σ₂ : RealRAMState} {t₁ t₂ : ℕ}
    (hinit : Exec (b := b) (.setN r lo) σ₀ σ₁ t₁)
    (hloop : Exec (b := b) (.whileLoop (.nlt (.reg r) hi)
      (.seq body (.setN r (.add (.reg r) (.const 1))))) σ₁ σ₂ t₂) :
    Exec (.forRange r lo hi body) σ₀ σ₂ (t₁ + t₂) :=
  .seq hinit hloop

/-- Existential sequencing combinator for composing Real-RAM sub-derivations. -/
theorem exec_seq_compose {b : Bool} {s₁ s₂ : Stmt b} {σ : RealRAMState}
    {P : RealRAMState → Prop} {Q : RealRAMState → Prop} {B₁ B₂ : ℕ}
    (h₁ : ∃ σ₁ t₁, Exec s₁ σ σ₁ t₁ ∧ P σ₁ ∧ t₁ ≤ B₁)
    (h₂ : ∀ σ₁, P σ₁ → ∃ σ₂ t₂, Exec s₂ σ₁ σ₂ t₂ ∧ Q σ₂ ∧ t₂ ≤ B₂) :
    ∃ σ₂ t, Exec (.seq s₁ s₂) σ σ₂ t ∧ Q σ₂ ∧ t ≤ B₁ + B₂ := by
  obtain ⟨σ₁, t₁, he₁, hP, ht₁⟩ := h₁
  obtain ⟨σ₂, t₂, he₂, hQ, ht₂⟩ := h₂ σ₁ hP
  exact ⟨σ₂, t₁ + t₂, .seq he₁ he₂, hQ, by omega⟩

/-- Hoare rule for `Stmt.forRange r lo hi body` when `hi` is invariant under `body` and `r` is
preserved by `body`, with uniform per-iteration step bound `B`. -/
theorem exec_forRange {b : Bool} {r : Fin 32} {lo hi : NExpr} {body : Stmt b}
    (Inv : ℕ → RealRAMState → Prop) (B : ℕ) (σ₀ : RealRAMState)
    (hlo_le : evalN lo σ₀ ≤ evalN hi σ₀)
    (hhi_set : evalN hi (σ₀.writeRegN r (evalN lo σ₀)) = evalN hi σ₀)
    (hinit : Inv (evalN lo σ₀) (σ₀.writeRegN r (evalN lo σ₀)))
    (hstep : ∀ i σ, evalN lo σ₀ ≤ i → i < evalN hi σ₀ →
      σ.regN r = i → evalN hi σ = evalN hi σ₀ → Inv i σ →
      ∃ σ₁ dt, Exec body σ σ₁ dt ∧ dt ≤ B ∧
        σ₁.regN r = i ∧ evalN hi σ₁ = evalN hi σ₀ ∧
        evalN hi (σ₁.writeRegN r (i + 1)) = evalN hi σ₀ ∧
        Inv (i + 1) (σ₁.writeRegN r (i + 1))) :
    ∃ σ' steps, Exec (Stmt.forRange r lo hi body) σ₀ σ' steps ∧
      Inv (evalN hi σ₀) σ' ∧ σ'.regN r = evalN hi σ₀ ∧
      steps ≤ (1 + costN lo) + (evalN hi σ₀ - evalN lo σ₀) * (7 + costN hi + B) +
        (3 + costN hi) := by
  set L := evalN lo σ₀
  set H := evalN hi σ₀
  let c : BExpr := .nlt (.reg r) hi
  have hcost_c : 1 + costB c = 3 + costN hi := by simp [c, costN]; omega
  let body' : Stmt b := .seq body (.setN r (.add (.reg r) (.const 1)))
  let WInv : RealRAMState → Prop := fun σ ↦
    L ≤ σ.regN r ∧ σ.regN r ≤ H ∧ evalN hi σ = H ∧ Inv (σ.regN r) σ
  let var : RealRAMState → ℕ := fun σ ↦ H - σ.regN r
  let stepPerIter : ℕ := 7 + costN hi + B
  let Phi : RealRAMState → ℕ := fun σ ↦ (H - σ.regN r) * stepPerIter
  have hw := exec_while_potential (c := c) (body := body') WInv var Phi (fun σ hW hguard ↦ by
    rcases hW with ⟨hge, hle, hhi_eq, hInv⟩
    have hlt : σ.regN r < H := by
      simp only [c, evalB_nlt, evalN, hhi_eq, decide_eq_true_eq] at hguard
      exact hguard
    obtain ⟨σ₁, dt, hbody, hdt, hr1, hhi1, hhi2, hInv2⟩ :=
      hstep (σ.regN r) σ hge hlt rfl hhi_eq hInv
    let σ₂ := σ₁.writeRegN r (σ.regN r + 1)
    have hset : Exec (b := b) (.setN r (.add (.reg r) (.const 1))) σ₁ σ₂ 4 := by
      have hval : evalN (.add (.reg r) (.const 1)) σ₁ = σ.regN r + 1 := by
        simp [evalN, hr1]
      have hcost : 1 + costN (.add (.reg r) (.const 1)) = 4 := rfl
      dsimp only [σ₂]
      rw [← hval, ← hcost]
      exact .setN r (.add (.reg r) (.const 1)) σ₁
    refine ⟨σ₂, dt + 4, .seq hbody hset, ?_, ?_, ?_⟩
    · refine ⟨by simp [σ₂]; omega, by simp [σ₂]; omega, hhi2, ?_⟩
      simpa [σ₂] using hInv2
    · simp only [var, σ₂, RealRAMState.writeRegN_regN_self]; omega
    · simp only [Phi, σ₂, RealRAMState.writeRegN_regN_self, hcost_c, stepPerIter]
      have hdiff : H - σ.regN r = (H - (σ.regN r + 1)) + 1 := by omega
      rw [hdiff, add_mul, one_mul]
      omega)
  let σ₁ := σ₀.writeRegN r L
  have hW₁ : WInv σ₁ := ⟨by simp [σ₁], by simp [σ₁, hlo_le], hhi_set, by simpa [σ₁] using hinit⟩
  obtain ⟨σ', steps_w, he_w, hW', hguard', hbound_w⟩ := hw σ₁ hW₁
  have hr_eq : σ'.regN r = H := by
    have hnot : ¬ (σ'.regN r < H) := by
      simp only [c, evalB_nlt, evalN, hW'.2.2.1, decide_eq_false_iff_not] at hguard'
      exact hguard'
    omega
  refine ⟨σ', (1 + costN lo) + steps_w, .seq (.setN r lo σ₀) he_w, hr_eq ▸ hW'.2.2.2, hr_eq, ?_⟩
  simp only [Phi, σ₁, RealRAMState.writeRegN_regN_self, hcost_c, stepPerIter] at hbound_w
  omega

/-- Pure Real-RAM (`Stmt false`) iterative binary search on sorted real keys `arrR keyArr[0..n-1]`:
given `n = regN lenR` and target `x = regR targetR`, sets `regN outR` to the smallest `i ≤ n` such
that `x ≤ arrR keyArr i` (or `n` if all keys are `< x`), using scratch registers `loR, hiR, midR`,
in `≤ 20 * (Nat.clog 2 (n + 1) + 1) + 10` steps and `0` array writes! -/
@[expose] def binarySearchProg (keyArr : Fin 16) (lenR targetR outR loR hiR midR : Fin 32) :
    Stmt false :=
  seqList [
    .setN loR (.const 0),
    .setN hiR (.reg lenR),
    .whileLoop (.nlt (.reg loR) (.reg hiR)) (seqList [
      .setN midR (.div (.add (.reg loR) (.reg hiR)) (.const 2)),
      .ite (.rlt (.load keyArr (.reg midR)) (.reg targetR))
        (.setN loR (.add (.reg midR) (.const 1)))
        (.setN hiR (.reg midR))
    ]),
    .setN outR (.reg loR)
  ]

/-- Correctness and exact `O(log n)` step bound (zero space growth) of `binarySearchProg`. -/
theorem exec_binarySearchProg {keyArr : Fin 16} {lenR targetR outR loR hiR midR : Fin 32}
    (hne_lo_hi : loR ≠ hiR) (hne_lo_mid : loR ≠ midR) (hne_hi_mid : hiR ≠ midR)
    (hne_len_lo : lenR ≠ loR) (σ₀ : RealRAMState)
    (hmono : ∀ i j, i ≤ j → j < σ₀.regN lenR → σ₀.arrR keyArr i ≤ σ₀.arrR keyArr j) :
    ∃ σ' steps, Exec (binarySearchProg keyArr lenR targetR outR loR hiR midR) σ₀ σ' steps ∧
      σ'.arrR = σ₀.arrR ∧ σ'.arrN = σ₀.arrN ∧
      σ'.highR = σ₀.highR ∧ σ'.highN = σ₀.highN ∧
      σ'.regR = σ₀.regR ∧
      σ'.regN outR ≤ σ₀.regN lenR ∧
      (∀ i < σ'.regN outR, σ₀.arrR keyArr i < σ₀.regR targetR) ∧
      (∀ j, σ'.regN outR ≤ j → j < σ₀.regN lenR → σ₀.regR targetR ≤ σ₀.arrR keyArr j) ∧
      steps ≤ 20 * (Nat.clog 2 (σ₀.regN lenR + 1) + 1) + 12 := by
  set n := σ₀.regN lenR
  set x := σ₀.regR targetR
  let σ₁ := (σ₀.writeRegN loR 0).writeRegN hiR n
  let c : BExpr := .nlt (.reg loR) (.reg hiR)
  let body : Stmt false := seqList [
    .setN midR (.div (.add (.reg loR) (.reg hiR)) (.const 2)),
    .ite (.rlt (.load keyArr (.reg midR)) (.reg targetR))
      (.setN loR (.add (.reg midR) (.const 1)))
      (.setN hiR (.reg midR))
  ]
  let Inv : RealRAMState → Prop := fun σ ↦
    σ.arrR = σ₀.arrR ∧ σ.arrN = σ₀.arrN ∧ σ.highR = σ₀.highR ∧ σ.highN = σ₀.highN ∧
    σ.regR = σ₀.regR ∧ σ.regN loR ≤ σ.regN hiR ∧ σ.regN hiR ≤ n ∧
    (∀ i < σ.regN loR, σ₀.arrR keyArr i < x) ∧
    (∀ j, σ.regN hiR ≤ j → j < n → x ≤ σ₀.arrR keyArr j)
  let var : RealRAMState → ℕ := fun σ ↦ σ.regN hiR - σ.regN loR
  let Phi : RealRAMState → ℕ := fun σ ↦ 20 * Nat.clog 2 (σ.regN hiR - σ.regN loR + 1)
  have hw := exec_while_potential (c := c) (body := body) Inv var Phi (fun σ hInv hguard ↦ by
    rcases hInv with ⟨hAR, hAN, hHR, hHN, hRR, hle, hhin, hltL, hgeR⟩
    have hlo_lt_hi : σ.regN loR < σ.regN hiR := by
      have h : decide (σ.regN loR < σ.regN hiR) = true := hguard
      exact of_decide_eq_true h
    set lo := σ.regN loR
    set hi := σ.regN hiR
    set mid := (lo + hi) / 2
    have hmid_lo : lo ≤ mid := by omega
    have hmid_hi : mid < hi := by omega
    let σm := σ.writeRegN midR mid
    have he_mid : Exec (b := false)
        (.setN midR (.div (.add (.reg loR) (.reg hiR)) (.const 2))) σ σm 6 := by
      have hv : evalN (.div (.add (.reg loR) (.reg hiR)) (.const 2)) σ = mid := rfl
      dsimp only [σm]; rw [← hv]; exact .setN _ _ _
    have hcond_cost : costB (.rlt (.load keyArr (.reg midR)) (.reg targetR)) = 4 := rfl
    have hlog_drop : ∀ d' : ℕ, 2 * d' ≤ hi - lo →
        Nat.clog 2 (d' + 1) + 1 ≤ Nat.clog 2 (hi - lo + 1) := by
      intro d' hd'
      have h1 : d' + 1 ≤ (hi - lo + 1 + 1) / 2 := by omega
      have h2 := Nat.clog_mono_right 2 h1
      have h3 : Nat.clog 2 (hi - lo + 1) = Nat.clog 2 ((hi - lo + 1 + 1) / 2) + 1 :=
        Nat.clog_of_one_lt (by norm_num) (by omega)
      omega
    by_cases hcmp : σ₀.arrR keyArr mid < x
    · have hcond_t : evalB (.rlt (.load keyArr (.reg midR)) (.reg targetR)) σm = true := by
        simp [evalR, evalN, σm, hAR, hRR, hcmp, x]
      let σ2 := σm.writeRegN loR (mid + 1)
      have he_set : Exec (b := false) (.setN loR (.add (.reg midR) (.const 1))) σm σ2 4 := by
        have hv : evalN (.add (.reg midR) (.const 1)) σm = mid + 1 := by simp [evalN, σm]
        dsimp only [σ2]; rw [← hv]; exact .setN _ _ _
      have he_body : Exec body σ σ2 15 := by
        exact .seq he_mid (.iteTrue hcond_t he_set)
      refine ⟨σ2, 15, he_body, ?_, ?_, ?_⟩
      · refine ⟨hAR, hAN, hHR, hHN, hRR, ?_, ?_, ?_, ?_⟩
        · simp [σ2, σm, hne_lo_hi.symm, hne_hi_mid]; omega
        · simp only [σ2, σm, RealRAMState.writeRegN_regN_ne _ hne_lo_hi.symm,
            RealRAMState.writeRegN_regN_ne _ hne_hi_mid]
          exact hhin
        · intro i hi_lt
          simp only [σ2, RealRAMState.writeRegN_regN_self] at hi_lt
          exact (hmono i mid (by omega) (by omega)).trans_lt hcmp
        · intro j hj1 hj2
          simp only [σ2, σm, RealRAMState.writeRegN_regN_ne _ hne_lo_hi.symm,
            RealRAMState.writeRegN_regN_ne _ hne_hi_mid] at hj1
          exact hgeR j hj1 hj2
      · simp only [var, σ2, σm, RealRAMState.writeRegN_regN_self,
          RealRAMState.writeRegN_regN_ne _ hne_lo_hi.symm,
          RealRAMState.writeRegN_regN_ne _ hne_hi_mid]
        omega
      · simp only [Phi, σ2, σm, RealRAMState.writeRegN_regN_self,
          RealRAMState.writeRegN_regN_ne _ hne_lo_hi.symm,
          RealRAMState.writeRegN_regN_ne _ hne_hi_mid]
        have hcost_c : 1 + costB c = 4 := rfl
        have hdrop := hlog_drop (hi - (mid + 1)) (by omega)
        change 4 + 15 + 20 * Nat.clog 2 (hi - (mid + 1) + 1) ≤ 20 * Nat.clog 2 (hi - lo + 1)
        omega
    · push Not at hcmp
      have hcond_f : evalB (.rlt (.load keyArr (.reg midR)) (.reg targetR)) σm = false := by
        simp [evalR, evalN, σm, hAR, hRR, not_lt.mpr hcmp, x]
      let σ2 := σm.writeRegN hiR mid
      have he_set : Exec (b := false) (.setN hiR (.reg midR)) σm σ2 2 := by
        have hv : evalN (.reg midR) σm = mid := by simp [evalN, σm]
        dsimp only [σ2]; rw [← hv]; exact .setN _ _ _
      have he_body : Exec body σ σ2 13 := .seq he_mid (.iteFalse hcond_f he_set)
      refine ⟨σ2, 13, he_body, ?_, ?_, ?_⟩
      · refine ⟨hAR, hAN, hHR, hHN, hRR, ?_, ?_, ?_, ?_⟩
        · simp [σ2, σm, hne_lo_hi, hne_lo_mid]; omega
        · simp [σ2]; omega
        · intro i hi_lt
          simp only [σ2, σm, RealRAMState.writeRegN_regN_ne _ hne_lo_hi,
            RealRAMState.writeRegN_regN_ne _ hne_lo_mid] at hi_lt
          exact hltL i hi_lt
        · intro j hj1 hj2
          simp only [σ2, RealRAMState.writeRegN_regN_self] at hj1
          exact hcmp.trans (hmono mid j hj1 hj2)
      · simp only [var, σ2, σm, RealRAMState.writeRegN_regN_self,
          RealRAMState.writeRegN_regN_ne _ hne_lo_hi,
          RealRAMState.writeRegN_regN_ne _ hne_lo_mid]
        omega
      · simp only [Phi, σ2, σm, RealRAMState.writeRegN_regN_self,
          RealRAMState.writeRegN_regN_ne _ hne_lo_hi,
          RealRAMState.writeRegN_regN_ne _ hne_lo_mid]
        have hcost_c : 1 + costB c = 4 := rfl
        have hdrop := hlog_drop (mid - lo) (by omega)
        change 4 + 13 + 20 * Nat.clog 2 (mid - lo + 1) ≤ 20 * Nat.clog 2 (hi - lo + 1)
        omega)
  have hInv₁ : Inv σ₁ := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp [σ₁, hne_lo_hi]
    · simp [σ₁]
    · intro i hi; simp [σ₁, hne_lo_hi] at hi
    · intro j hj1 hj2; simp [σ₁] at hj1; omega
  obtain ⟨σ₂, t_w, he_w, hInv₂, hguard₂, hbound_w⟩ := hw σ₁ hInv₁
  rcases hInv₂ with ⟨hAR, hAN, hHR, hHN, hRR, hle, hhin, hltL, hgeR⟩
  have hlo_eq_hi : σ₂.regN loR = σ₂.regN hiR := by
    have h : decide (σ₂.regN loR < σ₂.regN hiR) = false := hguard₂
    have hnot : ¬ (σ₂.regN loR < σ₂.regN hiR) := of_decide_eq_false h
    omega
  let σ₃ := σ₂.writeRegN outR (σ₂.regN loR)
  have he₃ : Exec (b := false) (.setN outR (.reg loR)) σ₂ σ₃ 2 := .setN _ _ _
  have he_full : Exec (binarySearchProg keyArr lenR targetR outR loR hiR midR) σ₀ σ₃
      (4 + t_w + 2) := by
    unfold binarySearchProg; simp only [seqList_cons_cons, seqList_singleton]
    have ha : Exec (b := false) (.setN loR (.const 0)) σ₀ (σ₀.writeRegN loR 0) 2 := .setN _ _ _
    have hb : Exec (b := false) (.setN hiR (.reg lenR)) (σ₀.writeRegN loR 0) σ₁ 2 := by
      have hlen : evalN (.reg lenR) (σ₀.writeRegN loR 0) = n := by
        simp [evalN, hne_len_lo, n]
      dsimp only [σ₁]
      rw [← hlen]; exact .setN _ _ _
    have hc : Exec (b := false) (.seq (.setN loR (.const 0)) (.seq (.setN hiR (.reg lenR))
        (.seq (.whileLoop c body) (.setN outR (.reg loR))))) σ₀ σ₃ (2 + (2 + (t_w + 2))) :=
      .seq ha (.seq hb (.seq he_w he₃))
    have heq : 2 + (2 + (t_w + 2)) = 4 + t_w + 2 := by omega
    rwa [heq] at hc
  refine ⟨σ₃, 4 + t_w + 2, he_full, hAR, hAN, hHR, hHN, hRR, ?_, ?_, ?_, ?_⟩
  · simp [σ₃]; omega
  · intro i hi; simp only [σ₃, RealRAMState.writeRegN_regN_self] at hi; exact hltL i hi
  · intro j hj1 hj2
    simp only [σ₃, RealRAMState.writeRegN_regN_self, hlo_eq_hi] at hj1
    exact hgeR j hj1 hj2
  · simp only [Phi, σ₁, RealRAMState.writeRegN_regN_self,
      RealRAMState.writeRegN_regN_ne _ hne_lo_hi, Nat.sub_zero] at hbound_w
    have hcost_c : 1 + costB c = 4 := rfl
    omega

end Papers.arxiv_2206_02396
