module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASRAMHull

import Mathlib.Data.Finset.Powerset

/-!
# Real-RAM Polygon Scoring and Combination-Odometer Subroutines

This module implements and verifies the pure algebraic Real-RAM (`Stmt false`) exact Shoelace
area (`polyAreaStmt`), cyclic Euclidean perimeter (`polyPerimStmt`), and lexicographic
combination odometer (`combOdometerLoop`) subroutines shared by the Area and Perimeter FPTAS
algorithms.

## Main definitions

* `Papers.arxiv_2206_02396.polyAreaStmt`, `Papers.arxiv_2206_02396.polyPerimStmt`,
  `Papers.arxiv_2206_02396.IsValidComb`, `Papers.arxiv_2206_02396.combOdometerInitStmt`,
  `Papers.arxiv_2206_02396.combOdometerNextStmt`, `Papers.arxiv_2206_02396.combOdometerLoop`.

## Main results

* `Papers.arxiv_2206_02396.exec_polyAreaStmt`,
  `Papers.arxiv_2206_02396.exec_polyPerimStmt`,
  `Papers.arxiv_2206_02396.exec_combOdometerLoop`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Section 3: `O(k)` Shoelace Area & Cyclic Perimeter (`polyAreaStmt`, `polyPerimStmt`) -/

/-- Exact `O(wsLen)` Shoelace area of `arrR 4, 5[0..regN 21 - 1]` into `regR 14` (0 array writes).
Touches ONLY `regR 14, 15`, `regN 23, 24`. -/
@[expose] def polyAreaStmt : Stmt false :=
  .ite (.nlt (.reg 21) (.const 2))
    (.setR 14 (.const 0))
    (seqList [
      .setR 15 (.const 0),
      Stmt.forRange 23 (.const 0) (.reg 21) (seqList [
        .setN 24 (.mod (.add (.reg 23) (.const 1)) (.reg 21)),
        .setR 15 (.add (.reg 15)
          (.sub (.mul (.load 4 (.reg 23)) (.load 5 (.reg 24)))
                (.mul (.load 4 (.reg 24)) (.load 5 (.reg 23)))))
      ]),
      .setR 14 (.div (.abs (.reg 15)) (.const 2))
    ])

/-- Exact Hoare rule for `polyAreaStmt`. -/
theorem exec_polyAreaStmt (σ₀ : RealRAMState) :
    let len := σ₀.regN 21
    let ws : List Point := List.ofFn fun i : Fin len ↦ mkPt (σ₀.arrR 4 i.val) (σ₀.arrR 5 i.val)
    ∃ σ' steps, Exec polyAreaStmt σ₀ σ' steps ∧
      σ'.regR 14 = polyArea ws ∧
      σ'.arrR = σ₀.arrR ∧ σ'.arrN = σ₀.arrN ∧
      σ'.highR = σ₀.highR ∧ σ'.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 14 → r ≠ 15 → σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 23 → r ≠ 24 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 35 * len + 25 := by
  intro len ws
  by_cases hlt : len < 2
  · have hct : evalB (.nlt (.reg 21) (.const 2)) σ₀ = true := by simp [evalN, hlt, len]
    have ha0 : polyArea ws = 0 :=
      polyArea_of_length_lt_two (by simp [ws, hlt])
    refine ⟨σ₀.writeRegR 14 0, _, .iteTrue hct (.setR _ _ _), by simp [ha0],
      rfl, rfl, rfl, rfl, fun r h14 _ ↦ by simp [h14], fun _ _ _ ↦ rfl, by
        have hc : costB (.nlt (.reg 21) (.const 2)) = 3 := rfl
        have hc0 : costR (.const 0) = 1 := rfl
        omega⟩
  · have hcf : evalB (.nlt (.reg 21) (.const 2)) σ₀ = false := by simp [evalN, hlt, len]
    have hge2 : 2 ≤ len := by omega
    let term : ℕ → ℝ := fun i ↦
      let j := (i + 1) % len
      σ₀.arrR 4 i * σ₀.arrR 5 j - σ₀.arrR 4 j * σ₀.arrR 5 i
    let s1 := σ₀.writeRegR 15 0
    let InvA : ℕ → RealRAMState → Prop := fun i σ ↦
      σ.regR 15 = ∑ k ∈ Finset.range i, term k ∧
      σ.arrR = σ₀.arrR ∧ σ.arrN = σ₀.arrN ∧ σ.highR = σ₀.highR ∧ σ.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 15 → σ.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 23 → r ≠ 24 → σ.regN r = σ₀.regN r)
    have hlp := exec_forRange (b := false) (r := 23) (lo := .const 0) (hi := .reg 21)
      (body := seqList [
        .setN 24 (.mod (.add (.reg 23) (.const 1)) (.reg 21)),
        .setR 15 (.add (.reg 15)
          (.sub (.mul (.load 4 (.reg 23)) (.load 5 (.reg 24)))
                (.mul (.load 4 (.reg 24)) (.load 5 (.reg 23)))))
      ]) InvA 24 s1 (by simp [evalN, s1]) (by simp [evalN, s1])
      ⟨by simp [s1, evalN], rfl, rfl, rfl, rfl, fun r hr ↦ by simp [s1, hr],
        fun r h23 _ ↦ by simp [s1, h23]⟩
      (fun i σ _ hi h23 _ hI ↦ by
        rcases hI with ⟨hsum, hAR, hAN, hHR, hHN, hRR, hRN⟩
        have h21 : σ.regN 21 = len := hRN 21 (by decide) (by decide)
        let σ1 := σ.writeRegN 24 ((i + 1) % len)
        let σ2 := σ1.writeRegR 15 (σ.regR 15 + term i)
        have he_1 : Exec (b := false) (.setN 24 (.mod (.add (.reg 23) (.const 1)) (.reg 21)))
            σ σ1 6 := by
          have hv : evalN (.mod (.add (.reg 23) (.const 1)) (.reg 21)) σ = (i + 1) % len := by
            simp [evalN, h23, h21]
          have h := Exec.setN (b := false) 24 (.mod (.add (.reg 23) (.const 1)) (.reg 21)) σ
          rwa [hv] at h
        let areaExpr : RExpr := .add (.reg 15)
          (.sub (.mul (.load 4 (.reg 23)) (.load 5 (.reg 24)))
                (.mul (.load 4 (.reg 24)) (.load 5 (.reg 23))))
        have hca : costR areaExpr ≤ 17 := by decide
        have he_2 : Exec (b := false) (.setR 15 areaExpr) σ1 σ2 (1 + costR areaExpr) := by
          have hv : evalR areaExpr σ1 = σ.regR 15 + term i := by
            simp [areaExpr, evalR, evalN, σ1, h23, hAR, term]
          have h := Exec.setR (b := false) 15 areaExpr σ1
          rwa [hv] at h
        refine ⟨σ2, _, .seq he_1 he_2, by omega, by simp [σ2, σ1, h23],
          by simp [evalN, σ2, σ1, h21, s1, len], by simp [evalN, σ2, σ1, h21, s1, len],
          ⟨by simp [σ2, hsum, Finset.sum_range_succ], hAR, hAN, hHR, hHN,
            fun r hr ↦ by simp [σ2, σ1, hr, hRR r hr],
            fun r h23 h24 ↦ by simp [σ2, σ1, h23, h24, hRN r h23 h24]⟩⟩)
    obtain ⟨s2, t_lp, he_lp, hI2, _, ht_lp⟩ := hlp
    rcases hI2 with ⟨hsum2, hAR2, hAN2, hHR2, hHN2, hRR2, hRN2⟩
    simp only [evalN, s1, RealRAMState.writeRegR_regN] at hsum2 ht_lp
    have hsum_eq : ∑ k ∈ Finset.range len, term k = polySignedArea2 ws := by
      have hlen_ws : ws.length = len := by simp [ws]
      rw [polySignedArea2_of_two_le (by omega)]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv (finCongr hlen_ws.symm) _ _ fun i ↦ ?_
      simp only [finCongr_apply, Fin.val_cast, ws, term, List.get_eq_getElem, List.getElem_ofFn,
        List.length_ofFn, mkPt_zero, mkPt_one]
    let s3 := s2.writeRegR 14 (|s2.regR 15| / 2)
    have he3 : Exec (b := false) (.setR 14 (.div (.abs (.reg 15)) (.const 2))) s2 s3 5 :=
      .setR _ _ _
    change s2.regR 15 = ∑ k ∈ Finset.range len, term k at hsum2
    refine ⟨s3, _, .iteFalse hcf (.seq (.setR _ _ _) (.seq he_lp he3)),
      by simp only [s3, RealRAMState.writeRegR_regR_self, hsum2, hsum_eq, polyArea_eq_half_abs],
      hAR2, hAN2, hHR2, hHN2,
      fun r h14 h15 ↦ by simp [s3, h14, hRR2 r h15], hRN2, ?_⟩
    have hc : costB (.nlt (.reg 21) (.const 2)) = 3 := rfl
    have hc0 : costN (.const 0) = 1 := rfl
    have hc1 : costN (.reg 21) = 1 := rfl
    have hcr0 : costR (.const 0) = 1 := rfl
    simp only [hc0, hc1, Nat.sub_zero] at ht_lp
    dsimp only [len] at *; omega

/-- Exact `O(wsLen)` cyclic Euclidean perimeter of `arrR 4, 5[0..regN 21 - 1]` into `regR 14`
(0 array writes). Touches ONLY `regR 14, 15`, `regN 23, 24`. -/
@[expose] def polyPerimStmt : Stmt false :=
  .ite (.nlt (.reg 21) (.const 2))
    (.setR 14 (.const 0))
    (seqList [
      .setR 15 (.const 0),
      Stmt.forRange 23 (.const 0) (.reg 21) (seqList [
        .setN 24 (.mod (.add (.reg 23) (.const 1)) (.reg 21)),
        .setR 15 (.add (.reg 15)
          (RExpr.dist (.load 4 (.reg 23)) (.load 5 (.reg 23))
                      (.load 4 (.reg 24)) (.load 5 (.reg 24))))
      ]),
      .setR 14 (.reg 15)
    ])

/-- Exact Hoare rule for `polyPerimStmt`. -/
theorem exec_polyPerimStmt (σ₀ : RealRAMState) :
    let len := σ₀.regN 21
    let ws : List Point := List.ofFn fun i : Fin len ↦ mkPt (σ₀.arrR 4 i.val) (σ₀.arrR 5 i.val)
    ∃ σ' steps, Exec polyPerimStmt σ₀ σ' steps ∧
      σ'.regR 14 = polyPerimeter ws ∧
      σ'.arrR = σ₀.arrR ∧ σ'.arrN = σ₀.arrN ∧
      σ'.highR = σ₀.highR ∧ σ'.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 14 → r ≠ 15 → σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 23 → r ≠ 24 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 45 * len + 25 := by
  intro len ws
  by_cases hlt : len < 2
  · have hct : evalB (.nlt (.reg 21) (.const 2)) σ₀ = true := by simp [evalN, hlt, len]
    have hp0 : polyPerimeter ws = 0 := polyPerimeter_of_length_lt_two (by simp [ws, hlt])
    refine ⟨σ₀.writeRegR 14 0, _, .iteTrue hct (.setR _ _ _), by simp [hp0],
      rfl, rfl, rfl, rfl, fun r h14 _ ↦ by simp [h14], fun _ _ _ ↦ rfl, by
        have hc : costB (.nlt (.reg 21) (.const 2)) = 3 := rfl
        have hc0 : costR (.const 0) = 1 := rfl
        omega⟩
  · have hcf : evalB (.nlt (.reg 21) (.const 2)) σ₀ = false := by simp [evalN, hlt, len]
    have hge2 : 2 ≤ len := by omega
    let term : ℕ → ℝ := fun i ↦
      let j := (i + 1) % len
      dist (mkPt (σ₀.arrR 4 i) (σ₀.arrR 5 i)) (mkPt (σ₀.arrR 4 j) (σ₀.arrR 5 j))
    let s1 := σ₀.writeRegR 15 0
    let InvP : ℕ → RealRAMState → Prop := fun i σ ↦
      σ.regR 15 = ∑ k ∈ Finset.range i, term k ∧
      σ.arrR = σ₀.arrR ∧ σ.arrN = σ₀.arrN ∧ σ.highR = σ₀.highR ∧ σ.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 15 → σ.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 23 → r ≠ 24 → σ.regN r = σ₀.regN r)
    have hlp := exec_forRange (b := false) (r := 23) (lo := .const 0) (hi := .reg 21)
      (body := seqList [
        .setN 24 (.mod (.add (.reg 23) (.const 1)) (.reg 21)),
        .setR 15 (.add (.reg 15)
          (RExpr.dist (.load 4 (.reg 23)) (.load 5 (.reg 23))
                      (.load 4 (.reg 24)) (.load 5 (.reg 24))))
      ]) InvP 36 s1 (by simp [evalN, s1]) (by simp [evalN, s1])
      ⟨by simp [s1, evalN], rfl, rfl, rfl, rfl, fun r hr ↦ by simp [s1, hr],
        fun r h23 _ ↦ by simp [s1, h23]⟩
      (fun i σ _ hi h23 _ hI ↦ by
        rcases hI with ⟨hsum, hAR, hAN, hHR, hHN, hRR, hRN⟩
        have h21 : σ.regN 21 = len := hRN 21 (by decide) (by decide)
        let σ1 := σ.writeRegN 24 ((i + 1) % len)
        let σ2 := σ1.writeRegR 15 (σ.regR 15 + term i)
        have he_1 : Exec (b := false) (.setN 24 (.mod (.add (.reg 23) (.const 1)) (.reg 21)))
            σ σ1 6 := by
          have hv : evalN (.mod (.add (.reg 23) (.const 1)) (.reg 21)) σ = (i + 1) % len := by
            simp [evalN, h23, h21]
          have h := Exec.setN (b := false) 24 (.mod (.add (.reg 23) (.const 1)) (.reg 21)) σ
          rwa [hv] at h
        let distExpr : RExpr := .add (.reg 15)
          (RExpr.dist (.load 4 (.reg 23)) (.load 5 (.reg 23))
                      (.load 4 (.reg 24)) (.load 5 (.reg 24)))
        have hcd : costR distExpr ≤ 29 := by decide
        have he_2 : Exec (b := false) (.setR 15 distExpr) σ1 σ2 (1 + costR distExpr) := by
          have hv : evalR distExpr σ1 = σ.regR 15 + term i := by
            simp [distExpr, evalR, evalR_dist, evalN, σ1, h23, hAR, term]
          have h := Exec.setR (b := false) 15 distExpr σ1
          rwa [hv] at h
        refine ⟨σ2, _, .seq he_1 he_2, by omega, by simp [σ2, σ1, h23],
          by simp [evalN, σ2, σ1, h21, s1, len], by simp [evalN, σ2, σ1, h21, s1, len],
          ⟨by simp [σ2, hsum, Finset.sum_range_succ], hAR, hAN, hHR, hHN,
            fun r hr ↦ by simp [σ2, σ1, hr, hRR r hr],
            fun r h23 h24 ↦ by simp [σ2, σ1, h23, h24, hRN r h23 h24]⟩⟩)
    obtain ⟨s2, t_lp, he_lp, hI2, _, ht_lp⟩ := hlp
    rcases hI2 with ⟨hsum2, hAR2, hAN2, hHR2, hHN2, hRR2, hRN2⟩
    simp only [evalN, s1, RealRAMState.writeRegR_regN] at hsum2 ht_lp
    have hsum_eq : ∑ k ∈ Finset.range len, term k = polyPerimeter ws := by
      have hlen_ws : ws.length = len := by simp [ws]
      rw [polyPerimeter_of_two_le (by omega)]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv (finCongr hlen_ws.symm) _ _ fun i ↦ ?_
      simp only [finCongr_apply, Fin.val_cast, ws, term, List.get_eq_getElem, List.getElem_ofFn,
        List.length_ofFn]
    let s3 := s2.writeRegR 14 (s2.regR 15)
    have he3 : Exec (b := false) (.setR 14 (.reg 15)) s2 s3 2 := .setR _ _ _
    change s2.regR 15 = ∑ k ∈ Finset.range len, term k at hsum2
    refine ⟨s3, _, .iteFalse hcf (.seq (.setR _ _ _) (.seq he_lp he3)),
      by simp only [s3, RealRAMState.writeRegR_regR_self, hsum2, hsum_eq],
      hAR2, hAN2, hHR2, hHN2,
      fun r h14 h15 ↦ by simp [s3, h14, hRR2 r h15], hRN2, ?_⟩
    have hc : costB (.nlt (.reg 21) (.const 2)) = 3 := rfl
    have hc0 : costN (.const 0) = 1 := rfl
    have hc1 : costN (.reg 21) = 1 := rfl
    have hcr0 : costR (.const 0) = 1 := rfl
    simp only [hc0, hc1, Nat.sub_zero] at ht_lp
    dsimp only [len] at *; omega

/-! ## Section 4: Exact Lexicographic Combination Odometer (`combOdometerLoop`) -/

/-- Predicate that a list `c` is a valid strictly increasing `r`-tuple in `{0, ..., N - 1}`. -/
@[expose] def IsValidComb (N r : ℕ) (c : List ℕ) : Prop :=
  c.length = r ∧ c.Pairwise (· < ·) ∧ ∀ x ∈ c, x < N

/-- Strict lexicographic order on natural-number lists of equal length. -/
@[expose] def listNatLexLt : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: as, b :: bs => a < b ∨ (a = b ∧ listNatLexLt as bs)
  | _, _ => False

private theorem listNatLexLt_irrefl : ∀ l : List ℕ, ¬ listNatLexLt l l
  | [] => id
  | _ :: xs => by
    rintro (h | ⟨_, h⟩)
    · exact Nat.lt_irrefl _ h
    · exact listNatLexLt_irrefl xs h

private theorem listNatLexLt_trans : ∀ {a b c : List ℕ},
    listNatLexLt a b → listNatLexLt b c → listNatLexLt a c
  | [], [], [] => fun h _ ↦ h
  | [], [], _ :: _ => fun h _ ↦ h.elim
  | _ :: _, _ :: _, _ :: _ => by
    rintro (h1 | ⟨rfl, h1⟩) (h2 | ⟨rfl, h2⟩)
    · exact Or.inl (h1.trans h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, listNatLexLt_trans h1 h2⟩
  | [], _ :: _, _ => fun h _ ↦ h.elim
  | _ :: _, [], _ => fun h _ ↦ h.elim
  | _ :: _, _ :: _, [] => fun _ h ↦ h.elim

private theorem listNatLexLt_trichotomy : ∀ {a b : List ℕ},
    a.length = b.length → listNatLexLt a b ∨ a = b ∨ listNatLexLt b a
  | [], [] => fun _ ↦ Or.inr (Or.inl rfl)
  | x :: xs, y :: ys => fun hlen ↦ by
    rcases lt_trichotomy x y with h | rfl | h
    · exact Or.inl (Or.inl h)
    · rcases listNatLexLt_trichotomy (Nat.succ.inj hlen) with h1 | rfl | h2
      · exact Or.inl (Or.inr ⟨rfl, h1⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  | [], _ :: _ => fun h ↦ by simp at h
  | _ :: _, [] => fun h ↦ by simp at h

private theorem listNatLexLt_iff_exists_diff {a b : List ℕ} (hlen : a.length = b.length) :
    listNatLexLt a b ↔
      ∃ p : Fin a.length,
        (∀ q : Fin a.length, q.val < p.val → a.get q = b.get ⟨q.val, hlen ▸ q.isLt⟩) ∧
        a.get p < b.get ⟨p.val, hlen ▸ p.isLt⟩ := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [listNatLexLt]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [listNatLexLt]
      constructor
      · rintro (hlt | ⟨rfl, hrest⟩)
        · exact ⟨⟨0, by simp⟩, fun q hq ↦ by simp at hq, by simpa using hlt⟩
        · obtain ⟨p, hp_eq, hp_lt⟩ := (ih (Nat.succ.inj hlen)).mp hrest
          refine ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, fun q hq ↦ ?_, by simpa using hp_lt⟩
          rcases q with ⟨qv, hqv⟩
          cases qv with
          | zero => simp [List.get_eq_getElem]
          | succ q' =>
            have hq' : q' < xs.length := by simp at hqv; omega
            have hq_lt : q' < p.val := by dsimp only at hq; omega
            have := hp_eq ⟨q', hq'⟩ hq_lt
            simpa [List.get_eq_getElem] using this
      · rintro ⟨p, hp_eq, hp_lt⟩
        rcases p with ⟨pv, hpv⟩
        cases pv with
        | zero => left; simpa [List.get_eq_getElem] using hp_lt
        | succ p' =>
          have hx_eq : x = y := by
            have := hp_eq ⟨0, by simp⟩ (by dsimp; omega)
            simpa using this
          right
          refine ⟨hx_eq, (ih (Nat.succ.inj hlen)).mpr ⟨⟨p', by simp at hpv; omega⟩,
            fun q hq ↦ ?_, by simpa [List.get_eq_getElem] using hp_lt⟩⟩
          have hq_lt : q.val + 1 < p' + 1 := by dsimp only at hq; omega
          have := hp_eq ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩ hq_lt
          simpa [List.get_eq_getElem] using this

private theorem isValidComb_upper_bound {N r : ℕ} {c : List ℕ} (hc : IsValidComb N r c)
    (i : Fin c.length) : c.get i + r ≤ N + i.val := by
  have hpw := List.pairwise_iff_get.mp hc.2.1
  have hstep : ∀ d : ℕ, (hd : i.val + d < c.length) →
      c.get i + d ≤ c.get ⟨i.val + d, hd⟩ := by
    intro d
    induction d with
    | zero => intro _; exact le_refl _
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hpw ⟨i.val + d, by omega⟩ ⟨i.val + (d + 1), hd⟩ (Fin.lt_def.mpr (by dsimp; omega))
      omega
  have hlast := hstep (c.length - 1 - i.val) (by have := i.isLt; omega)
  have hmem_last : c.get ⟨i.val + (c.length - 1 - i.val), by have := i.isLt; omega⟩ < N :=
    hc.2.2 _ (List.get_mem _ _)
  have := hc.1
  omega

private theorem isValidComb_lower_bound {N r : ℕ} {c : List ℕ} (hc : IsValidComb N r c)
    (i : Fin c.length) : i.val ≤ c.get i := by
  have hpw := List.pairwise_iff_get.mp hc.2.1
  rcases i with ⟨iv, hiv⟩
  induction iv with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := hpw ⟨k, by omega⟩ ⟨k + 1, hiv⟩ (Fin.lt_def.mpr (by dsimp; omega))
    dsimp only at h1 ⊢
    omega

/-- Number of valid strictly increasing `r`-subsets of `range N` strictly lex-greater than `c`. -/
private noncomputable def combRemaining (N r : ℕ) (c : List ℕ) : ℕ := by
  classical
  exact (((Finset.range N).powersetCard r).filter fun S ↦ listNatLexLt c (S.sort (· ≤ ·))).card

private theorem sort_powersetCard_valid {N r : ℕ} {S : Finset ℕ}
    (hS : S ∈ (Finset.range N).powersetCard r) :
    IsValidComb N r (S.sort (· ≤ ·)) := by
  rw [Finset.mem_powersetCard] at hS
  refine ⟨by rw [Finset.length_sort, hS.2], ?_, ?_⟩
  · have hpw := Finset.pairwise_sort S (· ≤ ·)
    have hnd := S.sort_nodup (· ≤ ·)
    rw [List.pairwise_iff_get] at hpw ⊢
    intro i j hij
    exact lt_of_le_of_ne (hpw i j hij) (hnd.get_inj_iff.ne.mpr hij.ne)
  · intro x hx
    rw [Finset.mem_sort] at hx
    exact Finset.mem_range.mp (hS.1 hx)

private theorem toFinset_validComb_sort {N r : ℕ} {c : List ℕ} (hc : IsValidComb N r c) :
    c.toFinset ∈ (Finset.range N).powersetCard r ∧ c.toFinset.sort (· ≤ ·) = c := by
  have hnd : c.Nodup := hc.2.1.imp (fun h ↦ ne_of_lt h)
  have hmem : c.toFinset ∈ (Finset.range N).powersetCard r := by
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ Finset.mem_range.mpr (hc.2.2 x (List.mem_toFinset.mp hx)), ?_⟩
    rw [List.toFinset_card_of_nodup hnd, hc.1]
  refine ⟨hmem, ?_⟩
  have h1 := sort_powersetCard_valid hmem
  have hlen : (c.toFinset.sort (· ≤ ·)).length = c.length := h1.1.trans hc.1.symm
  -- Equal length, pairwise `<`, same membership ⇒ equal!
  have hmem_eq : ∀ x, x ∈ c.toFinset.sort (· ≤ ·) ↔ x ∈ c := by
    intro x; simp [Finset.mem_sort]
  suffices huniq : ∀ l₁ l₂ : List ℕ, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ from huniq _ _ h1.2.1 hc.2.1 hmem_eq
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hm; cases l₂ with
    | nil => rfl
    | cons b _ => have : b ∈ ([] : List ℕ) := (hm b).mpr (by simp); simp at this
  | cons a as ih =>
    intro l₂ hp1 hp2 hm
    cases l₂ with
    | nil => have : a ∈ ([] : List ℕ) := (hm a).mp (by simp); simp at this
    | cons b bs =>
      have ⟨ha, has⟩ := List.pairwise_cons.mp hp1
      have ⟨hb, hbs⟩ := List.pairwise_cons.mp hp2
      have hab : a = b := by
        rcases List.mem_cons.mp ((hm a).mp (by simp)) with rfl | h1
        · rfl
        · rcases List.mem_cons.mp ((hm b).mpr (by simp)) with rfl | h2
          · rfl
          · have := ha b h2; have := hb a h1; omega
      subst hab
      congr 1; refine ih bs has hbs fun x ↦ ?_
      have hx := hm x; simp only [List.mem_cons] at hx
      constructor
      · intro h; rcases hx.mp (Or.inr h) with rfl | h'
        · have := ha x h; omega
        · exact h'
      · intro h; rcases hx.mpr (Or.inr h) with rfl | h'
        · have := hb x h; omega
        · exact h'

/-- Initialize combination odometer `arrN 3[0..r-1] := [0, 1, ..., r - 1]` and `regN 9 := 0`
(or `regN 9 := 1` if `regN 6 < regN 8`). Touches ONLY `arrN 3[0..r-1]`, `regN 9, 23`. -/
@[expose] def combOdometerInitStmt : Stmt false :=
  .ite (.nle (.reg 8) (.reg 6))
    (seqList [
      Stmt.forRange 23 (.const 0) (.reg 8) (.storeN 3 (.reg 23) (.reg 23)),
      .setN 9 (.const 0)
    ])
    (.setN 9 (.const 1))

/-- Advance combination odometer `arrN 3[0..regN 8 - 1]` in `Fin (regN 6)` to its exact
lexicographic successor, or set `regN 9 := 1` if already maximal.
Touches ONLY `arrN 3[0..regN 8 - 1]`, `regN 9, 23, 24, 25`. -/
@[expose] def combOdometerNextStmt : Stmt false :=
  seqList [
    .setN 23 (.reg 8),
    .setN 24 (.const 0),
    .whileLoop (.band (.nlt (.const 0) (.reg 23)) (.neq (.reg 24) (.const 0))) (seqList [
      .setN 23 (.sub (.reg 23) (.const 1)),
      Stmt.ifThen (.nlt (.add (.load 3 (.reg 23)) (.reg 8)) (.add (.reg 6) (.reg 23))) (seqList [
        .storeN 3 (.reg 23) (.add (.load 3 (.reg 23)) (.const 1)),
        Stmt.forRange 25 (.add (.reg 23) (.const 1)) (.reg 8)
          (.storeN 3 (.reg 25) (.add (.load 3 (.sub (.reg 25) (.const 1))) (.const 1))),
        .setN 24 (.const 1)
      ])
    ]),
    Stmt.ifThen (.neq (.reg 24) (.const 0)) (.setN 9 (.const 1))
  ]

/-- Generic combination odometer loop: enumerates all `N.choose r` strictly increasing `r`-tuples
in `0..N-1` (with `N = regN 6`, `r = regN 8`), running `body` on each tuple in `arrN 3[0..r-1]`. -/
@[expose] def combOdometerLoop (body : Stmt false) : Stmt false :=
  .seq combOdometerInitStmt
    (.whileLoop (.neq (.reg 9) (.const 0)) (.seq body combOdometerNextStmt))

/-- Step lemma for `combOdometerNextStmt`. -/
private theorem exec_combOdometerNextStmt (σ₀ : RealRAMState)
    {N r : ℕ} (hN : σ₀.regN 6 = N) (hr : σ₀.regN 8 = r)
    (hvalid : IsValidComb N r (List.ofFn fun i : Fin r ↦ σ₀.arrN 3 i.val)) :
    let c := List.ofFn fun i : Fin r ↦ σ₀.arrN 3 i.val
    ∃ σ' steps, Exec combOdometerNextStmt σ₀ σ' steps ∧
      (∀ id : Fin 16, id ≠ 3 → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN 3 ≤ max (σ₀.highN 3) r ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧ σ'.regR = σ₀.regR ∧
      (∀ reg : Fin 32, reg ≠ 9 → reg ≠ 23 → reg ≠ 24 → reg ≠ 25 → σ'.regN reg = σ₀.regN reg) ∧
      steps ≤ 45 * r + 45 ∧
      ((σ'.regN 9 = σ₀.regN 9 ∧
        let c' := List.ofFn fun i : Fin r ↦ σ'.arrN 3 i.val
        IsValidComb N r c' ∧ listNatLexLt c c' ∧
        ∀ d, IsValidComb N r d → listNatLexLt c d → c' = d ∨ listNatLexLt c' d) ∨
       (σ'.regN 9 = 1 ∧ ∀ d, IsValidComb N r d → ¬ listNatLexLt c d)) := by
  intro c
  have hc_get : ∀ (j : ℕ) (hj : j < r), c.get ⟨j, by simp [c, hj]⟩ = σ₀.arrN 3 j := by
    intro j hj; simp [c]
  let s0 := σ₀.writeRegN 23 r
  let s1 := s0.writeRegN 24 0
  have he_i1 : Exec (b := false) (.setN 23 (.reg 8)) σ₀ s0 2 := by
    have hv : evalN (.reg 8) σ₀ = r := hr
    have h := Exec.setN (b := false) 23 (.reg 8) σ₀
    rwa [hv] at h
  have he_i2 : Exec (b := false) (.setN 24 (.const 0)) s0 s1 2 := .setN _ _ _
  let condW : BExpr := .band (.nlt (.const 0) (.reg 23)) (.neq (.reg 24) (.const 0))
  have hcW : costB condW = 7 := rfl
  let WInv : RealRAMState → Prop := fun σ ↦
    σ.regN 23 ≤ r ∧ (σ.regN 24 = 0 ∨ σ.regN 24 = 1) ∧
    (∀ id : Fin 16, id ≠ 3 → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN 3 ≤ max (σ₀.highN 3) r ∧
    σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧ σ.regR = σ₀.regR ∧
    (∀ reg : Fin 32, reg ≠ 23 → reg ≠ 24 → reg ≠ 25 → σ.regN reg = σ₀.regN reg) ∧
    (σ.regN 24 = 0 →
      σ.arrN 3 = σ₀.arrN 3 ∧
      ∀ q, σ.regN 23 ≤ q → q < r → σ₀.arrN 3 q + r = N + q) ∧
    (σ.regN 24 = 1 →
      let c' := List.ofFn fun i : Fin r ↦ σ.arrN 3 i.val
      IsValidComb N r c' ∧ listNatLexLt c c' ∧
      ∀ d, IsValidComb N r d → listNatLexLt c d → c' = d ∨ listNatLexLt c' d)
  have hw := exec_while_potential (b := false) (c := condW)
    (body := seqList [
      .setN 23 (.sub (.reg 23) (.const 1)),
      Stmt.ifThen (.nlt (.add (.load 3 (.reg 23)) (.reg 8)) (.add (.reg 6) (.reg 23))) (seqList [
        .storeN 3 (.reg 23) (.add (.load 3 (.reg 23)) (.const 1)),
        Stmt.forRange 25 (.add (.reg 23) (.const 1)) (.reg 8)
          (.storeN 3 (.reg 25) (.add (.load 3 (.sub (.reg 25) (.const 1))) (.const 1))),
        .setN 24 (.const 1)
      ])
    ]) WInv (fun σ ↦ σ.regN 23)
    (fun σ ↦ if σ.regN 24 = 1 then 0 else 20 * r + 25 * σ.regN 23 + 20)
    (fun σ hW hg ↦ by
      rcases hW with ⟨hp_le, h24_01, hAN_o, hH3, hAR, hHR, hRR, hRN, hf0, hf1⟩
      have hcond : 0 < σ.regN 23 ∧ σ.regN 24 = 0 := by
        simp only [condW, evalB_band, evalB_nlt, evalB_neq, evalN, Bool.and_eq_true] at hg
        exact ⟨of_decide_eq_true hg.1, of_decide_eq_true hg.2⟩
      have ⟨hA3_eq, hmax_suf⟩ := hf0 hcond.2
      set p := σ.regN 23 - 1
      have hp_lt : p < r := by omega
      let σ1 := σ.writeRegN 23 p
      have he_dec : Exec (b := false) (.setN 23 (.sub (.reg 23) (.const 1))) σ σ1 4 := .setN _ _ _
      have h6_1 : σ1.regN 6 = N := by simp [σ1, hRN 6 (by decide) (by decide) (by decide), hN]
      have h8_1 : σ1.regN 8 = r := by simp [σ1, hRN 8 (by decide) (by decide) (by decide), hr]
      let chkC : BExpr := .nlt (.add (.load 3 (.reg 23)) (.reg 8)) (.add (.reg 6) (.reg 23))
      have hchk_c : costB chkC = 8 := rfl
      by_cases hcan : σ₀.arrN 3 p + r < N + p
      · have hct : evalB chkC σ1 = true := by
          simp only [chkC, evalB_nlt, evalN, σ1, RealRAMState.writeRegN_regN_self,
            RealRAMState.writeRegN_arrN, h6_1, h8_1, hA3_eq]
          exact decide_eq_true hcan
        let σ2 := σ1.writeArrN 3 p (σ₀.arrN 3 p + 1)
        have he_inc : Exec (b := false) (.storeN 3 (.reg 23) (.add (.load 3 (.reg 23)) (.const 1)))
            σ1 σ2 6 := by
          have hv : evalN (.add (.load 3 (.reg 23)) (.const 1)) σ1 = σ₀.arrN 3 p + 1 := by
            simp [evalN, σ1, hA3_eq]
          have h := Exec.storeN (b := false) 3 (.reg 23) (.add (.load 3 (.reg 23)) (.const 1)) σ1
          have hi : evalN (.reg 23) σ1 = p := by simp [evalN, σ1]
          rwa [hi, hv] at h
        let FillInv : ℕ → RealRAMState → Prop := fun j τ ↦
          (∀ k < p, τ.arrN 3 k = σ₀.arrN 3 k) ∧
          (∀ k, p ≤ k → k < j → τ.arrN 3 k = σ₀.arrN 3 p + 1 + (k - p)) ∧
          (∀ id : Fin 16, id ≠ 3 → τ.arrN id = σ₀.arrN id ∧ τ.highN id = σ₀.highN id) ∧
          τ.highN 3 ≤ max (σ₀.highN 3) r ∧
          τ.arrR = σ₀.arrR ∧ τ.highR = σ₀.highR ∧ τ.regR = σ₀.regR ∧
          (∀ reg : Fin 32, reg ≠ 25 → τ.regN reg = σ2.regN reg)
        have hfill := exec_forRange (b := false) (r := 25) (lo := .add (.reg 23) (.const 1))
          (hi := .reg 8)
          (body := .storeN 3 (.reg 25) (.add (.load 3 (.sub (.reg 25) (.const 1))) (.const 1)))
          FillInv 12 σ2
          (by simp only [evalN, σ2, RealRAMState.writeArrN_regN, σ1,
                RealRAMState.writeRegN_regN_self, h8_1]; omega)
          (by simp [evalN, σ2])
          ⟨fun k hk ↦ by
              simp only [RealRAMState.writeRegN_arrN, σ2,
                RealRAMState.writeArrN_arrN_ne_idx _ _ (by omega : k ≠ p),
                σ1, hA3_eq],
            fun k hk1 hk2 ↦ by
              simp only [evalN, σ2, RealRAMState.writeArrN_regN, σ1,
                RealRAMState.writeRegN_regN_self] at hk2
              have hkp : k = p := by omega
              subst hkp
              simp only [RealRAMState.writeRegN_arrN, σ2, RealRAMState.writeArrN_arrN_self]
              omega,
            fun id h3 ↦ by
              simp [σ2, σ1, h3, (hAN_o id h3).1, (hAN_o id h3).2],
            by simp only [RealRAMState.writeRegN_highN, σ2, RealRAMState.writeArrN_highN_self, σ1]
               exact max_le hH3 (le_max_of_le_right (by omega)),
            hAR, hHR, hRR, fun reg h25 ↦ by simp [h25]⟩
          (fun j τ hj_lo hj_hi h25 _ hFI ↦ by
            rcases hFI with ⟨hpre, hmid, hANτ, hH3τ, hARτ, hHRτ, hRRτ, hRNτ⟩
            have hj_gt : p < j := by
              simp only [evalN, σ2, RealRAMState.writeArrN_regN, σ1,
                RealRAMState.writeRegN_regN_self] at hj_lo; omega
            have hj_lt : j < r := by
              simp only [evalN, σ2, RealRAMState.writeArrN_regN, h8_1] at hj_hi; exact hj_hi
            let τ1 := τ.writeArrN 3 j (σ₀.arrN 3 p + 1 + (j - p))
            have he_st : Exec (b := false)
                (.storeN 3 (.reg 25) (.add (.load 3 (.sub (.reg 25) (.const 1))) (.const 1)))
                τ τ1 8 := by
              have hv : evalN (.add (.load 3 (.sub (.reg 25) (.const 1))) (.const 1)) τ =
                  σ₀.arrN 3 p + 1 + (j - p) := by
                simp only [evalN, h25]
                rw [hmid (j - 1) (by omega) (by omega)]; omega
              have hi : evalN (.reg 25) τ = j := h25
              have h := Exec.storeN (b := false) 3 (.reg 25)
                (.add (.load 3 (.sub (.reg 25) (.const 1))) (.const 1)) τ
              rwa [hi, hv] at h
            refine ⟨τ1, 8, he_st, by omega, h25,
              by simp [evalN, τ1, hRNτ 8 (by decide), σ2, h8_1],
              by simp [evalN, τ1, hRNτ 8 (by decide), σ2, h8_1],
              ⟨fun k hk ↦ by simp [τ1, RealRAMState.writeArrN_arrN_ne_idx _ _ (by omega : k ≠ j),
                  hpre k hk],
                fun k hk1 hk2 ↦ by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hlt | rfl
                  · simp [τ1, RealRAMState.writeArrN_arrN_ne_idx _ _ (by omega : k ≠ j),
                      hmid k hk1 hlt]
                  · simp [τ1],
                fun id h3 ↦ by simp [τ1, h3, (hANτ id h3).1, (hANτ id h3).2],
                by change max (τ.highN 3) (j + 1) ≤ _
                   exact max_le hH3τ (le_max_of_le_right (by omega)),
                hARτ, hHRτ, hRRτ, fun reg h25 ↦ by simp [τ1, h25, hRNτ reg h25]⟩⟩)
        obtain ⟨σ3, t_f, he_f, hF3, _, ht_f⟩ := hfill
        rcases hF3 with ⟨hpre3, hmid3, hAN3, hH3_3, hAR3, hHR3, hRR3, hRN3⟩
        simp only [evalN, σ2, RealRAMState.writeArrN_regN, σ1, RealRAMState.writeRegN_regN_self,
          h8_1] at hmid3 ht_f
        let σ4 := σ3.writeRegN 24 1
        have he_f1 : Exec (b := false) (.setN 24 (.const 1)) σ3 σ4 2 := .setN _ _ _
        set c' := List.ofFn fun i : Fin r ↦ σ4.arrN 3 i.val
        have hlen_c' : c'.length = r := by simp [c']
        have hget_c' : ∀ (j : ℕ) (hj : j < c'.length), c'.get ⟨j, hj⟩ = σ3.arrN 3 j := by
          intro j hj; simp [c', σ4]
        have hc'_valid : IsValidComb N r c' := by
          refine ⟨hlen_c', ?_, ?_⟩
          · rw [List.pairwise_iff_get]
            intro a b hab
            have ha_r : a.val < r := by rw [← hlen_c']; exact a.isLt
            have hb_r : b.val < r := by rw [← hlen_c']; exact b.isLt
            rw [show a = ⟨a.val, a.isLt⟩ from rfl, hget_c' a.val a.isLt,
              show b = ⟨b.val, b.isLt⟩ from rfl, hget_c' b.val b.isLt]
            by_cases hb_p : b.val < p
            · rw [hpre3 a.val (by omega), hpre3 b.val hb_p]
              have := (List.pairwise_iff_get.mp hvalid.2.1) ⟨a.val, by simp; omega⟩
                ⟨b.val, by simp; omega⟩ (Fin.lt_def.mpr hab)
              simpa [c] using this
            · by_cases ha_p : a.val < p
              · rw [hpre3 a.val ha_p, hmid3 b.val (by omega) hb_r]
                have := (List.pairwise_iff_get.mp hvalid.2.1) ⟨a.val, by simp; omega⟩
                  ⟨p, by simp; omega⟩ (Fin.lt_def.mpr ha_p)
                simp only [List.get_eq_getElem, List.getElem_ofFn] at this; omega
              · rw [hmid3 a.val (by omega) ha_r, hmid3 b.val (by omega) hb_r]; omega
          · intro x hx
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
            change σ3.arrN 3 i.val < N
            by_cases hip : i.val < p
            · rw [hpre3 i.val hip]; exact hvalid.2.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
            · rw [hmid3 i.val (by omega) i.isLt]; omega
        have hc_lt_c' : listNatLexLt c c' := by
          rw [listNatLexLt_iff_exists_diff (by simp [c, c'])]
          refine ⟨⟨p, by simp [c]; omega⟩, fun q hq ↦ ?_, ?_⟩
          · simp only [c, c', List.get_eq_getElem, List.getElem_ofFn, σ4,
              RealRAMState.writeRegN_arrN]
            exact (hpre3 q.val hq).symm
          · simp only [c, c', List.get_eq_getElem, List.getElem_ofFn, σ4,
              RealRAMState.writeRegN_arrN]
            rw [hmid3 p (le_refl _) hp_lt]; omega
        have hc'_next : ∀ d, IsValidComb N r d → listNatLexLt c d → c' = d ∨ listNatLexLt c' d := by
          intro d hd hcd
          have hlen_cd : c.length = d.length := by rw [hvalid.1, hd.1]
          have hlen_c'd : c'.length = d.length := by simp [c', hd.1]
          obtain ⟨q, hq_eq, hq_lt⟩ := (listNatLexLt_iff_exists_diff hlen_cd).mp hcd
          have hq_le_p : q.val ≤ p := by
            by_contra hgt; push Not at hgt
            have hq_lt_r : q.val < r := by simpa [c] using q.isLt
            have hmax_q := hmax_suf q.val (by omega) hq_lt_r
            have hub := isValidComb_upper_bound hd ⟨q.val, hlen_cd ▸ q.isLt⟩
            dsimp only at hub
            have hcq : c.get q = σ₀.arrN 3 q.val := by simp [c]
            omega
          rcases lt_or_eq_of_le hq_le_p with hq_lt_p | hq_eq_p
          · right
            rw [listNatLexLt_iff_exists_diff hlen_c'd]
            refine ⟨⟨q.val, by simp [c']; have := q.isLt; simp [c] at this; omega⟩,
              fun s hs ↦ ?_, ?_⟩
            · rw [show s = ⟨s.val, s.isLt⟩ from rfl, hget_c' s.val s.isLt,
                hpre3 s.val (by dsimp only at hs; omega)]
              have := hq_eq ⟨s.val, by simp [c]; have := q.isLt; simp [c] at this; omega⟩ hs
              simpa [c, List.get_eq_getElem] using this
            · rw [hget_c' q.val _, hpre3 q.val hq_lt_p]
              simpa [c, List.get_eq_getElem] using hq_lt
          · have hdp_ge : σ₀.arrN 3 p + 1 ≤ d.get ⟨p, by rw [hd.1]; exact hp_lt⟩ := by
              have h1 : σ₀.arrN 3 p < d.get ⟨p, by rw [hd.1]; exact hp_lt⟩ := by
                have h2 : c.get q = σ₀.arrN 3 p := by simp [c, hq_eq_p]
                have h3 : (⟨q.val, hlen_cd ▸ q.isLt⟩ : Fin d.length) =
                    ⟨p, by rw [hd.1]; exact hp_lt⟩ := Fin.ext hq_eq_p
                rw [h2, h3] at hq_lt; exact hq_lt
              omega
            have hd_ge_c' : ∀ k (hk : k < r),
                c'.get ⟨k, by rw [hlen_c']; exact hk⟩ ≤ d.get ⟨k, by rw [hd.1]; exact hk⟩ := by
              intro k hk
              by_cases hkp : k < p
              · rw [hget_c' k (by rw [hlen_c']; exact hk), hpre3 k hkp]
                have := hq_eq ⟨k, by simp [c]; omega⟩ (by dsimp; omega)
                simpa [c] using this.le
              · rw [hget_c' k (by rw [hlen_c']; exact hk), hmid3 k (by omega) hk]
                have hstep : ∀ t : ℕ, (ht : p + t < r) →
                    d.get ⟨p, by rw [hd.1]; exact hp_lt⟩ + t ≤
                      d.get ⟨p + t, by rw [hd.1]; exact ht⟩ := by
                  intro t
                  induction t with
                  | zero => intro _; exact le_refl _
                  | succ t iht =>
                    intro ht
                    have h1 := iht (by omega)
                    have h2 := (List.pairwise_iff_get.mp hd.2.1)
                      ⟨p + t, by rw [hd.1]; omega⟩ ⟨p + (t + 1), by rw [hd.1]; exact ht⟩
                      (Fin.lt_def.mpr (by dsimp; omega))
                    omega
                have hpk := hstep (k - p) (by omega)
                have hfin : (⟨p + (k - p), by rw [hd.1]; omega⟩ : Fin d.length) =
                    ⟨k, by rw [hd.1]; exact hk⟩ := Fin.ext (by dsimp; omega)
                rw [hfin] at hpk; omega
            rcases listNatLexLt_trichotomy hlen_c'd with h1 | h2 | h3
            · exact Or.inr h1
            · exact Or.inl h2
            · exfalso
              obtain ⟨s, _, hs_lt⟩ := (listNatLexLt_iff_exists_diff hlen_c'd.symm).mp h3
              have hs_r : s.val < r := by rw [← hd.1]; exact s.isLt
              have hge := hd_ge_c' s.val hs_r
              simp only [List.get_eq_getElem] at hge hs_lt
              omega
        have hc_lo : costN (.add (.reg 23) (.const 1)) = 3 := rfl
        have hc_hi : costN (.reg 8) = 1 := rfl
        have hsub_mul : (r - (p + 1)) * 20 ≤ r * 20 := Nat.mul_le_mul_right 20 (Nat.sub_le _ _)
        refine ⟨σ4, _, .seq he_dec (.iteTrue hct (.seq he_inc (.seq he_f he_f1))),
          ⟨by simp [σ4, hRN3 23 (by decide), σ2, σ1]; omega,
            Or.inr (by simp [σ4]), hAN3, hH3_3, hAR3, hHR3, hRR3,
            fun reg h23 h24 h25 ↦ by
              simp only [σ4, RealRAMState.writeRegN_regN_ne _ h24]
              rw [hRN3 reg h25]; simp [σ2, σ1, h23, hRN reg h23 h24 h25],
            fun h0 ↦ by simp [σ4] at h0,
            fun _ ↦ ⟨hc'_valid, hc_lt_c', hc'_next⟩⟩,
          by simp [σ4, hRN3 23 (by decide), σ2, σ1]; omega, ?_⟩
        simp only [σ4, RealRAMState.writeRegN_regN_self, ↓reduceIte, hcond.2, zero_ne_one]
        simp only [hc_lo, hc_hi] at ht_f
        rw [hcW, hchk_c]
        omega
      · have hcf : evalB chkC σ1 = false := by
          simp only [chkC, evalB_nlt, evalN, σ1, RealRAMState.writeRegN_regN_self,
            RealRAMState.writeRegN_arrN, h6_1, h8_1, hA3_eq]
          exact decide_eq_false hcan
        have hp_max : σ₀.arrN 3 p + r = N + p := by
          have hub := isValidComb_upper_bound hvalid ⟨p, by simp; omega⟩
          simp only [List.get_eq_getElem, List.getElem_ofFn] at hub; omega
        refine ⟨σ1, _, .seq he_dec (.iteFalse hcf (.skip _)),
          ⟨by simp [σ1]; omega, Or.inl (by simp [σ1, hcond.2]), hAN_o, hH3, hAR, hHR, hRR,
            fun reg h23 h24 h25 ↦ by simp [σ1, h23, hRN reg h23 h24 h25],
            fun _ ↦ ⟨hA3_eq, fun q hq1 hq2 ↦ by
              simp only [σ1, RealRAMState.writeRegN_regN_self] at hq1
              rcases eq_or_lt_of_le hq1 with rfl | hlt
              · exact hp_max
              · exact hmax_suf q (by omega) hq2⟩,
            fun h1 ↦ by simp [σ1, hcond.2] at h1⟩,
          by simp [σ1]; omega, ?_⟩
        simp only [σ1, RealRAMState.writeRegN_regN_ne _ (by decide : (24 : Fin 32) ≠ 23),
          hcond.2, zero_ne_one, ↓reduceIte, RealRAMState.writeRegN_regN_self]
        rw [hcW, hchk_c]
        omega)
    s1 ⟨by simp [s1, s0], Or.inl (by simp [s1]), fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _,
      rfl, rfl, rfl, fun reg h23 h24 _ ↦ by simp [s1, s0, h23, h24],
      fun _ ↦ ⟨rfl, fun q hq1 hq2 ↦ by simp [s1, s0] at hq1; omega⟩,
      fun h1 ↦ by simp [s1] at h1⟩
  obtain ⟨s2, t_w, he_w, hW2, hgf, ht_w⟩ := hw
  rcases hW2 with ⟨hp_le, h24_01, hAN_o, hH3, hAR, hHR, hRR, hRN, hf0, hf1⟩
  rcases h24_01 with h24_0 | h24_1
  · have h23_0 : s2.regN 23 = 0 := by
      by_contra hnz
      have hpos : 0 < s2.regN 23 := by omega
      simp only [condW, evalB_band, evalB_nlt, evalB_neq, evalN, Bool.and_eq_false_iff] at hgf
      rcases hgf with h1 | h2
      · exact absurd hpos (of_decide_eq_false h1)
      · exact absurd h24_0 (of_decide_eq_false h2)
    have ⟨_, hmax_all⟩ := hf0 h24_0
    have hct : evalB (.neq (.reg 24) (.const 0)) s2 = true := by simp [evalN, h24_0]
    let s3 := s2.writeRegN 9 1
    have hno_gt : ∀ d, IsValidComb N r d → ¬ listNatLexLt c d := by
      intro d hd hcd
      have hlen_cd : c.length = d.length := by rw [hvalid.1, hd.1]
      obtain ⟨q, _, hq_lt⟩ := (listNatLexLt_iff_exists_diff hlen_cd).mp hcd
      have hq_r : q.val < r := by simpa [c] using q.isLt
      have hmax_q := hmax_all q.val (by omega) hq_r
      have hub := isValidComb_upper_bound hd ⟨q.val, hlen_cd ▸ q.isLt⟩
      dsimp only at hub
      have hcq : c.get q = σ₀.arrN 3 q.val := by simp [c]
      omega
    have he_full' : ∃ steps, Exec combOdometerNextStmt σ₀ s3 steps ∧ steps ≤ 45 * r + 45 := by
      refine ⟨2 + (2 + (t_w + (1 + costB (.neq (.reg 24) (.const 0)) + 2))), ?_, ?_⟩
      · unfold combOdometerNextStmt; simp only [seqList_cons_cons, seqList_singleton]
        exact .seq he_i1 (.seq he_i2 (.seq he_w (.iteTrue hct (.setN _ _ _))))
      · have hc_n : costB (.neq (.reg 24) (.const 0)) = 3 := rfl
        simp only [s1, s0, RealRAMState.writeRegN_regN_self, zero_ne_one, ↓reduceIte,
          RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24)] at ht_w
        rw [hcW] at ht_w; rw [hc_n]; omega
    obtain ⟨steps, he_s, hst_le⟩ := he_full'
    exact ⟨s3, steps, he_s, hAN_o, hH3, hAR, hHR, hRR,
      fun reg h9 h23 h24 h25 ↦ by simp [s3, h9, hRN reg h23 h24 h25], hst_le,
      Or.inr ⟨by simp [s3], hno_gt⟩⟩
  · have hcf : evalB (.neq (.reg 24) (.const 0)) s2 = false := by simp [evalN, h24_1]
    have he_full' : ∃ steps, Exec combOdometerNextStmt σ₀ s2 steps ∧ steps ≤ 45 * r + 45 := by
      refine ⟨2 + (2 + (t_w + (1 + costB (.neq (.reg 24) (.const 0)) + 0))), ?_, ?_⟩
      · unfold combOdometerNextStmt; simp only [seqList_cons_cons, seqList_singleton]
        exact .seq he_i1 (.seq he_i2 (.seq he_w (.iteFalse hcf (.skip _))))
      · have hc_n : costB (.neq (.reg 24) (.const 0)) = 3 := rfl
        simp only [s1, s0, RealRAMState.writeRegN_regN_self, zero_ne_one, ↓reduceIte,
          RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24)] at ht_w
        rw [hcW] at ht_w; rw [hc_n]; omega
    obtain ⟨steps, he_s, hst_le⟩ := he_full'
    exact ⟨s2, steps, he_s, hAN_o, hH3, hAR, hHR, hRR,
      fun reg _ h23 h24 h25 ↦ hRN reg h23 h24 h25, hst_le,
      Or.inl ⟨hRN 9 (by decide) (by decide) (by decide), hf1 h24_1⟩⟩

/-- **Generic Combination Odometer Hoare Rule**: given a body `body : Stmt false` preserving
`(regN 6, regN 8, regN 9, arrN 3[0..r-1])`, preserving `Inv`, and recording every visited valid
combination in `DoneProp`, `combOdometerLoop body` visits EVERY `c` satisfying `IsValidComb N r c`
and terminates in `≤ N.choose r * (B + 45 * r + 55) + 15 * r + 25` steps! -/
theorem exec_combOdometerLoop {body : Stmt false} {N r B : ℕ}
    (Inv : RealRAMState → Prop) (DoneProp : List ℕ → RealRAMState → Prop)
    (σ₀ : RealRAMState)
    (hN : σ₀.regN 6 = N) (hr : σ₀.regN 8 = r)
    (hInv_init : ∀ σ,
      (∀ id : Fin 16, id ≠ 3 → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) →
      σ.highN 3 ≤ max (σ₀.highN 3) r →
      σ.arrR = σ₀.arrR → σ.highR = σ₀.highR → σ.regR = σ₀.regR →
      (∀ reg : Fin 32, reg ≠ 9 → reg ≠ 23 → σ.regN reg = σ₀.regN reg) →
      Inv σ)
    (hInv_next : ∀ σ₁ σ₂, Inv σ₁ →
      (∀ id : Fin 16, id ≠ 3 → σ₂.arrN id = σ₁.arrN id ∧ σ₂.highN id = σ₁.highN id) →
      σ₂.highN 3 ≤ max (σ₁.highN 3) r →
      σ₂.arrR = σ₁.arrR → σ₂.highR = σ₁.highR → σ₂.regR = σ₁.regR →
      (∀ reg : Fin 32, reg ≠ 9 → reg ≠ 23 → reg ≠ 24 → reg ≠ 25 → σ₂.regN reg = σ₁.regN reg) →
      Inv σ₂ ∧ ∀ d, DoneProp d σ₁ → DoneProp d σ₂)
    (hbody : ∀ σ, Inv σ → σ.regN 6 = N → σ.regN 8 = r → σ.regN 9 = 0 →
      let c := List.ofFn fun i : Fin r ↦ σ.arrN 3 i.val
      IsValidComb N r c →
      ∃ σ₁ dt, Exec body σ σ₁ dt ∧ dt ≤ B ∧
        Inv σ₁ ∧ DoneProp c σ₁ ∧ (∀ d, DoneProp d σ → DoneProp d σ₁) ∧
        σ₁.regN 6 = N ∧ σ₁.regN 8 = r ∧ σ₁.regN 9 = 0 ∧
        (∀ i < r, σ₁.arrN 3 i = σ.arrN 3 i)) :
    ∃ σ' steps, Exec (combOdometerLoop body) σ₀ σ' steps ∧
      Inv σ' ∧
      (∀ c, IsValidComb N r c → DoneProp c σ') ∧
      steps ≤ N.choose r * (B + 45 * r + 55) + 15 * r + 25 := by
  by_cases hrN : r ≤ N
  · have hct : evalB (.nle (.reg 8) (.reg 6)) σ₀ = true := by simp [evalN, hN, hr, hrN]
    -- Phase 1: initialize `arrN 3[0..r-1] := [0..r-1]`, `regN 9 := 0`.
    let InitInv : ℕ → RealRAMState → Prop := fun j σ ↦
      (∀ k < j, σ.arrN 3 k = k) ∧
      (∀ id : Fin 16, id ≠ 3 → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
      σ.highN 3 ≤ max (σ₀.highN 3) r ∧
      σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧ σ.regR = σ₀.regR ∧
      (∀ reg : Fin 32, reg ≠ 23 → σ.regN reg = σ₀.regN reg)
    have hinit := exec_forRange (b := false) (r := 23) (lo := .const 0) (hi := .reg 8)
      (body := .storeN 3 (.reg 23) (.reg 23)) InitInv 4 σ₀ (by simp [evalN]) (by simp [evalN])
      ⟨fun k hk ↦ by simp [evalN] at hk, fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _, rfl, rfl, rfl,
        fun reg h23 ↦ by simp [h23]⟩
      (fun j σ _ hj h23 _ hI ↦ by
        rcases hI with ⟨hprev, hAN, hH3, hAR, hHR, hRR, hRN⟩
        have hj_r : j < r := by simpa [evalN, hr] using hj
        let σ1 := σ.writeArrN 3 j j
        have he_s : Exec (b := false) (.storeN 3 (.reg 23) (.reg 23)) σ σ1 3 := by
          have h := Exec.storeN (b := false) 3 (.reg 23) (.reg 23) σ
          have hi : evalN (.reg 23) σ = j := h23
          rwa [hi] at h
        refine ⟨σ1, 3, he_s, by omega, h23, by simp [evalN, σ1, hRN 8 (by decide)],
          by simp [evalN, σ1, hRN 8 (by decide)],
          ⟨fun k hk ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
              · simp [σ1, RealRAMState.writeArrN_arrN_ne_idx _ _ (by omega : k ≠ j), hprev k hlt]
              · simp [σ1],
            fun id h3 ↦ by simp [σ1, h3, (hAN id h3).1, (hAN id h3).2],
            by change max (σ.highN 3) (j + 1) ≤ _
               exact max_le hH3 (le_max_of_le_right (by omega)),
            hAR, hHR, hRR, fun reg h23 ↦ by simp [σ1, h23, hRN reg h23]⟩⟩)
    obtain ⟨s1, t_i, he_i, hI1, _, ht_i⟩ := hinit
    rcases hI1 with ⟨harr1, hAN1, hH3_1, hAR1, hHR1, hRR1, hRN1⟩
    simp only [evalN, hr] at harr1 ht_i
    let s2 := s1.writeRegN 9 0
    have he_i2 : Exec (b := false) (.setN 9 (.const 0)) s1 s2 2 := .setN _ _ _
    have hInv2 : Inv s2 := hInv_init s2 hAN1 hH3_1 hAR1 hHR1 hRR1
      (fun reg h9 h23 ↦ by simp [s2, h9, hRN1 reg h23])
    have hc0_valid : IsValidComb N r (List.ofFn fun i : Fin r ↦ s2.arrN 3 i.val) := by
      refine ⟨by simp, ?_, ?_⟩
      · rw [List.pairwise_iff_get]
        intro a b hab
        have ha_r : a.val < r := by simpa using a.isLt
        have hb_r : b.val < r := by simpa using b.isLt
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        change s1.arrN 3 a.val < s1.arrN 3 b.val
        rw [harr1 a.val ha_r, harr1 b.val hb_r]; exact hab
      · intro x hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        change s1.arrN 3 i.val < N; rw [harr1 i.val i.isLt]; omega
    have hc0_min : ∀ d, IsValidComb N r d →
        ¬ listNatLexLt d (List.ofFn fun i : Fin r ↦ s2.arrN 3 i.val) := by
      intro d hd hlt
      have hlen : d.length = (List.ofFn fun i : Fin r ↦ s2.arrN 3 i.val).length := by
        simp [hd.1]
      obtain ⟨p, _, hp_lt⟩ := (listNatLexLt_iff_exists_diff hlen).mp hlt
      have hlb := isValidComb_lower_bound hd p
      have hp_r : p.val < r := by rw [← hd.1]; exact p.isLt
      simp only [List.get_eq_getElem, List.getElem_ofFn, s2, RealRAMState.writeRegN_arrN,
        harr1 p.val hp_r] at hp_lt
      simp only [List.get_eq_getElem] at hlb
      omega
    -- Phase 2: odometer `while` loop with exact remaining-subset potential!
    let stepB : ℕ := B + 45 * r + 55
    let LoopInv : RealRAMState → Prop := fun σ ↦
      Inv σ ∧ σ.regN 6 = N ∧ σ.regN 8 = r ∧ (σ.regN 9 = 0 ∨ σ.regN 9 = 1) ∧
      (σ.regN 9 = 0 →
        let c := List.ofFn fun i : Fin r ↦ σ.arrN 3 i.val
        IsValidComb N r c ∧
        ∀ d, IsValidComb N r d → listNatLexLt d c → DoneProp d σ) ∧
      (σ.regN 9 = 1 → ∀ d, IsValidComb N r d → DoneProp d σ)
    let var : RealRAMState → ℕ := fun σ ↦
      if σ.regN 9 = 1 then 0 else combRemaining N r (List.ofFn fun i : Fin r ↦ σ.arrN 3 i.val) + 1
    let Phi : RealRAMState → ℕ := fun σ ↦ stepB * var σ
    have hw := exec_while_potential (b := false) (c := .neq (.reg 9) (.const 0))
      (body := .seq body combOdometerNextStmt) LoopInv var Phi (fun σ hL hg ↦ by
      rcases hL with ⟨hInv, hNσ, hRσ, _, h0, h1⟩
      have h9_0 : σ.regN 9 = 0 := of_decide_eq_true hg
      have ⟨hc_val, hdone_lt⟩ := h0 h9_0
      set c := List.ofFn fun i : Fin r ↦ σ.arrN 3 i.val
      obtain ⟨σ₁, dt, he_b, hdt_le, hInv₁, hDone_c, hDone_mono, hN₁, hR₁, h9_1, hA3_1⟩ :=
        hbody σ hInv hNσ hRσ h9_0 hc_val
      have hc_eq1 : (List.ofFn fun i : Fin r ↦ σ₁.arrN 3 i.val) = c := by
        apply List.ext_getElem
        · simp [c]
        · intro k hk _
          simp only [List.length_ofFn] at hk
          simp only [c, List.getElem_ofFn]; exact hA3_1 k hk
      obtain ⟨σ₂, t_n, he_n, hAN₂, hH3_2, hAR₂, hHR₂, hRR₂, hRN₂, ht_n, hnext⟩ :=
        exec_combOdometerNextStmt σ₁ hN₁ hR₁ (hc_eq1.symm ▸ hc_val)
      have ⟨hInv₂, hDone_mono₂⟩ := hInv_next σ₁ σ₂ hInv₁ hAN₂ hH3_2 hAR₂ hHR₂ hRR₂ hRN₂
      have hN₂ : σ₂.regN 6 = N := by
        rw [hRN₂ 6 (by decide) (by decide) (by decide) (by decide), hN₁]
      have hR₂ : σ₂.regN 8 = r := by
        rw [hRN₂ 8 (by decide) (by decide) (by decide) (by decide), hR₁]
      have hDone_all_le : ∀ d, IsValidComb N r d → (d = c ∨ listNatLexLt d c) → DoneProp d σ₂ := by
        intro d hd hle
        apply hDone_mono₂
        rcases hle with rfl | hlt
        · exact hDone_c
        · exact hDone_mono d (hdone_lt d hd hlt)
      rcases hnext with ⟨h9_eq, hc'_val, hc_lt', hsucc⟩ | ⟨h9_eq, hno_gt⟩
      · have h9_2 : σ₂.regN 9 = 0 := h9_eq.trans h9_1
        set c' := List.ofFn fun i : Fin r ↦ σ₂.arrN 3 i.val
        have hc_lt'' : listNatLexLt c c' := by rwa [hc_eq1] at hc_lt'
        have hsucc' : ∀ d, IsValidComb N r d → listNatLexLt c d → c' = d ∨ listNatLexLt c' d := by
          simpa [hc_eq1] using hsucc
        have hrem_drop : combRemaining N r c' + 1 ≤ combRemaining N r c := by
          classical
          unfold combRemaining
          have hsub : ((Finset.range N).powersetCard r).filter
                (fun S ↦ listNatLexLt c' (S.sort (· ≤ ·))) ⊂
              ((Finset.range N).powersetCard r).filter
                (fun S ↦ listNatLexLt c (S.sort (· ≤ ·))) := by
            rw [Finset.ssubset_iff_of_subset]
            · obtain ⟨hc'_in, hc'_sort⟩ := toFinset_validComb_sort hc'_val
              refine ⟨c'.toFinset,
                Finset.mem_filter.mpr ⟨hc'_in, by rw [hc'_sort]; exact hc_lt''⟩, ?_⟩
              simp only [Finset.mem_filter, hc'_sort]
              exact fun h ↦ listNatLexLt_irrefl c' h.2
            · intro S hS
              obtain ⟨hSm, hSlt⟩ := Finset.mem_filter.mp hS
              exact Finset.mem_filter.mpr ⟨hSm, listNatLexLt_trans hc_lt'' hSlt⟩
          exact Finset.card_lt_card hsub
        refine ⟨σ₂, dt + t_n, .seq he_b he_n,
          ⟨hInv₂, hN₂, hR₂, Or.inl h9_2,
            fun _ ↦ ⟨hc'_val, fun d hd hlt ↦ by
              apply hDone_all_le d hd
              rcases listNatLexLt_trichotomy (hc_val.1.trans hd.1.symm) with hcd | hcd | hdc
              · exfalso
                rcases hsucc' d hd hcd with heq | hc'd
                · change listNatLexLt d c' at hlt
                  rw [heq] at hlt; exact listNatLexLt_irrefl d hlt
                · exact listNatLexLt_irrefl d (listNatLexLt_trans hlt hc'd)
              · exact Or.inl hcd.symm
              · exact Or.inr hdc⟩,
            fun h ↦ by omega⟩,
          by simp only [var, h9_2, h9_0, zero_ne_one, ↓reduceIte]
             change combRemaining N r c' + 1 < combRemaining N r c + 1; omega, ?_⟩
        have hc_w : costB (.neq (.reg 9) (.const 0)) = 3 := rfl
        simp only [Phi, var, h9_2, h9_0, zero_ne_one, ↓reduceIte]
        have h1 : combRemaining N r c' + 1 + 1 ≤ combRemaining N r c + 1 := by omega
        have hmul := Nat.mul_le_mul_left stepB h1
        rw [mul_add, mul_one] at hmul
        change 1 + costB (.neq (.reg 9) (.const 0)) + (dt + t_n) +
          stepB * (combRemaining N r c' + 1) ≤ stepB * (combRemaining N r c + 1)
        dsimp only [stepB] at hmul ⊢; omega
      · refine ⟨σ₂, dt + t_n, .seq he_b he_n,
          ⟨hInv₂, hN₂, hR₂, Or.inr h9_eq, fun h ↦ by omega,
            fun _ d hd ↦ by
              apply hDone_all_le d hd
              rcases listNatLexLt_trichotomy (hc_val.1.trans hd.1.symm) with hcd | hcd | hdc
              · exact (hno_gt d hd (by rwa [hc_eq1])).elim
              · exact Or.inl hcd.symm
              · exact Or.inr hdc⟩,
          by simp [var, h9_eq, h9_0], ?_⟩
        have hc_w : costB (.neq (.reg 9) (.const 0)) = 3 := rfl
        simp only [Phi, var, h9_eq, h9_0, zero_ne_one, ↓reduceIte, mul_zero, add_zero]
        have h1 : 1 ≤ combRemaining N r c + 1 := Nat.succ_pos _
        have hmul := Nat.mul_le_mul_left stepB h1
        rw [mul_one] at hmul
        change 1 + costB (.neq (.reg 9) (.const 0)) + (dt + t_n) ≤
          stepB * (combRemaining N r c + 1)
        dsimp only [stepB] at hmul ⊢; omega)
      s2 ⟨hInv2, by simp [s2, hRN1 6 (by decide), hN], by simp [s2, hRN1 8 (by decide), hr],
        Or.inl (by simp [s2]), fun _ ↦ ⟨hc0_valid, fun d hd hlt ↦ (hc0_min d hd hlt).elim⟩,
        fun h ↦ by simp [s2] at h⟩
    obtain ⟨s3, t_w, he_w, hL3, hgf, ht_w⟩ := hw
    rcases hL3 with ⟨hInv3, _, _, h9_01, _, h1_done⟩
    have h9_1 : s3.regN 9 = 1 := by
      have : s3.regN 9 ≠ 0 := of_decide_eq_false hgf
      omega
    have hrem_init : combRemaining N r (List.ofFn fun i : Fin r ↦ s2.arrN 3 i.val) + 1 ≤
        N.choose r := by
      classical
      unfold combRemaining
      obtain ⟨h0_in, h0_sort⟩ := toFinset_validComb_sort hc0_valid
      have hssub : ((Finset.range N).powersetCard r).filter
          (fun S ↦ listNatLexLt (List.ofFn fun i : Fin r ↦ s2.arrN 3 i.val) (S.sort (· ≤ ·))) ⊂
          (Finset.range N).powersetCard r := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        refine ⟨_, h0_in, ?_⟩
        simp only [Finset.mem_filter, h0_sort]
        exact fun h ↦ listNatLexLt_irrefl _ h.2
      have hlt := Finset.card_lt_card hssub
      rw [Finset.card_powersetCard, Finset.card_range] at hlt
      exact hlt
    have hc_init : costB (.nle (.reg 8) (.reg 6)) = 3 := rfl
    have hc_lo : costN (.const 0) = 1 := rfl
    have hc_hi : costN (.reg 8) = 1 := rfl
    have hc_w : costB (.neq (.reg 9) (.const 0)) = 3 := rfl
    simp only [Phi, var, s2, RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_arrN,
      zero_ne_one, ↓reduceIte] at ht_w
    simp only [hc_lo, hc_hi, Nat.sub_zero] at ht_i
    have hmul := Nat.mul_le_mul_right stepB hrem_init
    have hrem_eq : combRemaining N r (List.ofFn fun i : Fin r ↦ s1.arrN 3 i.val) =
        combRemaining N r (List.ofFn fun i : Fin r ↦ s2.arrN 3 i.val) := rfl
    refine ⟨s3, _, .seq (.iteTrue hct (.seq he_i he_i2)) he_w, hInv3, h1_done h9_1, ?_⟩
    simp only [h9_1, ↓reduceIte, mul_zero, add_zero] at ht_w
    rw [hrem_eq, mul_comm stepB, hc_w] at ht_w
    rw [hc_init]
    dsimp only [stepB] at hmul ht_w ⊢
    omega
  · have hcf : evalB (.nle (.reg 8) (.reg 6)) σ₀ = false := by simp [evalN, hN, hr, hrN]
    let s1 := σ₀.writeRegN 9 1
    have hInv1 : Inv s1 := hInv_init s1 (fun _ _ ↦ ⟨rfl, rfl⟩) (le_max_left _ _) rfl rfl rfl
      (fun reg h9 _ ↦ by simp [s1, h9])
    have hwf : evalB (.neq (.reg 9) (.const 0)) s1 = false := by simp [evalN, s1]
    have hvac : ∀ c, IsValidComb N r c → DoneProp c s1 := by
      intro c hc
      exfalso
      have hlt : N < r := by omega
      have hlb := isValidComb_lower_bound hc ⟨r - 1, by rw [hc.1]; omega⟩
      have hmem := hc.2.2 _ (List.get_mem c ⟨r - 1, by rw [hc.1]; omega⟩)
      dsimp only at hlb
      omega
    refine ⟨s1, _, .seq (.iteFalse hcf (.setN _ _ _)) (.whileFalse hwf), hInv1, hvac, ?_⟩
    have hc1 : costB (.nle (.reg 8) (.reg 6)) = 3 := rfl
    have hc2 : costB (.neq (.reg 9) (.const 0)) = 3 := rfl
    have hc3 : costN (.const 1) = 1 := rfl
    omega

end Papers.arxiv_2206_02396
