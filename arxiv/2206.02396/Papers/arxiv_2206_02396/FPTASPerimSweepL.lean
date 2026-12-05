module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASPerimGroup

/-!
# Perimeter FPTAS Left-to-Right Visibility Sweep (Real-RAM)

This module implements and verifies `leftSweepStmt`, the `O(m)` left-to-right terrain sweep that
intersects every edge interval `(arrN 9[e], arrR 8[e], arrR 9[e])` with
`leftVisLowerBound T xL yL yTop e`.

## Main definitions

* `Papers.arxiv_2206_02396.leftSweepStmt`: `O(m)` left-to-right `leftVisLowerBound` sweep.

## Main results

* `Papers.arxiv_2206_02396.exec_leftSweepStmt`: exact `O(m)` simulation of `leftVisLowerBound`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-- `O(m)` left-to-right sweep intersecting every edge `e = 0..T.m - 1` with
`leftVisLowerBound T (regR 7) (regR 8) (regR 6) e`.
Touches ONLY `arrR 8`, `arrN 9`, `regR 15..20`, `regN 12..14`. -/
@[expose] def leftSweepStmt : Stmt false :=
  seqList [
    .setN 13 (.const 0),
    .setN 14 (.const 1),
    .setR 15 (.const 0),
    Stmt.forRange 12 (.const 0) (.reg 0) (seqList [
      .setR 16 (.load 0 (.reg 12)),
      .setR 17 (.load 1 (.reg 12)),
      Stmt.ifThen (.rlt (.reg 7) (.reg 16)) (seqList [
        .setR 18 (.div (.sub (.reg 17) (.reg 8)) (.sub (.reg 16) (.reg 7))),
        .ite (.neq (.reg 13) (.const 0))
          (seqList [.setN 13 (.const 1), .setR 15 (.reg 18)])
          (Stmt.ifThen (.rlt (.reg 18) (.reg 15)) (.setR 15 (.reg 18))),
        Stmt.ifThen (.rlt (.reg 17) (.reg 6)) (.setN 14 (.const 0))
      ]),
      Stmt.ifThen (.neq (.load 9 (.reg 12)) (.const 1)) (
        .ite (.neq (.reg 13) (.const 0))
          (Stmt.ifThen (.rlt (.load 8 (.reg 12)) (.reg 7))
            (.storeR 8 (.reg 12) (.reg 7)))
          (.ite (.req (.reg 8) (.reg 6))
            (.ite (.neq (.reg 14) (.const 1))
              (Stmt.ifThen (.rlt (.load 8 (.reg 12)) (.reg 7))
                (.storeR 8 (.reg 12) (.reg 7)))
              (.storeN 9 (.reg 12) (.const 0)))
            (.ite (.rlt (.const 0) (.reg 15))
              (seqList [
                .setR 19 (.add (.reg 7) (.div (.sub (.reg 6) (.reg 8)) (.reg 15))),
                .ite (.rle (.reg 7) (.reg 19))
                  (.setR 20 (.reg 19)) (.setR 20 (.reg 7)),
                Stmt.ifThen (.rlt (.load 8 (.reg 12)) (.reg 20))
                  (.storeR 8 (.reg 12) (.reg 20))
              ])
              (.storeN 9 (.reg 12) (.const 0))))
      )
    ])
  ]

/-- Exact Hoare rule for `leftSweepStmt`. -/
theorem exec_leftSweepStmt (T : Terrain) (σ₀ : RealRAMState)
    {yTop xL yL : ℝ} {cur : Fin T.m → Option (ℝ × ℝ)}
    (hT : TerrainLoaded T σ₀)
    (hR6 : σ₀.regR 6 = yTop) (hR7 : σ₀.regR 7 = xL) (hR8 : σ₀.regR 8 = yL)
    (hcur : ∀ e : Fin T.m, EdgeIntervalMatches σ₀ e.val (cur e)) :
    ∃ σ' steps, Exec leftSweepStmt σ₀ σ' steps ∧
      (∀ e : Fin T.m, EdgeIntervalMatches σ' e.val
        (intersectLeftOpt (cur e) (leftVisLowerBound T xL yL yTop e))) ∧
      (∀ id : Fin 16, id ≠ 8 → σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      σ'.highR 8 ≤ max (σ₀.highR 8) T.m ∧
      (∀ id : Fin 16, id ≠ 9 → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN 9 ≤ max (σ₀.highN 9) T.m ∧
      (∀ r : Fin 32, (r.val < 15 ∨ 20 < r.val) → σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 12 → r ≠ 13 → r ≠ 14 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 150 * T.m + 30 := by
  let S_lt : ℕ → Finset (Fin (T.m + 1)) := fun e ↦
    Finset.univ.filter fun j : Fin (T.m + 1) ↦ xL < T.xs j ∧ j.val < e
  let slopeOf : Fin (T.m + 1) → ℝ := fun j ↦ (T.ys j - yL) / (T.xs j - xL)
  let s1 := σ₀.writeRegN 13 0
  let s2 := s1.writeRegN 14 1
  let s3 := s2.writeRegR 15 0
  have he1 : Exec (b := false) (.setN 13 (.const 0)) σ₀ s1 2 := .setN _ _ _
  have he2 : Exec (b := false) (.setN 14 (.const 1)) s1 s2 2 := .setN _ _ _
  have he3 : Exec (b := false) (.setR 15 (.const 0)) s2 s3 2 := .setR _ _ _
  let Inv : ℕ → RealRAMState → Prop := fun e σ ↦
    e ≤ T.m ∧
    ((σ.regN 13 = 0 ∧ ¬ (S_lt e).Nonempty) ∨
      (σ.regN 13 = 1 ∧ ∃ hne : (S_lt e).Nonempty, σ.regR 15 = (S_lt e).inf' hne slopeOf)) ∧
    ((σ.regN 14 = 1 ∧ ∀ j ∈ S_lt e, yTop ≤ T.ys j) ∨
      (σ.regN 14 = 0 ∧ ¬ ∀ j ∈ S_lt e, yTop ≤ T.ys j)) ∧
    (∀ k : Fin T.m, k.val < e →
      EdgeIntervalMatches σ k.val
        (intersectLeftOpt (cur k) (leftVisLowerBound T xL yL yTop k))) ∧
    (∀ k : Fin T.m, e ≤ k.val → EdgeIntervalMatches σ k.val (cur k)) ∧
    (∀ id : Fin 16, id ≠ 8 → σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
    σ.highR 8 ≤ max (σ₀.highR 8) e ∧
    (∀ id : Fin 16, id ≠ 9 → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN 9 ≤ max (σ₀.highN 9) e ∧
    (∀ r : Fin 32, (r.val < 15 ∨ 20 < r.val) → σ.regR r = σ₀.regR r) ∧
    (∀ r : Fin 32, r ≠ 12 → r ≠ 13 → r ≠ 14 → σ.regN r = σ₀.regN r)
  have hS0 : S_lt 0 = ∅ := by ext j; simp [S_lt]
  have hinit : Inv 0 (s3.writeRegN 12 0) :=
    ⟨Nat.zero_le _, Or.inl ⟨by simp [s3, s2, s1], by simp [hS0]⟩,
      Or.inl ⟨by simp [s3, s2], by simp [hS0]⟩,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun k _ ↦ hcur k,
      fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _, fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _,
      fun r hr ↦ by
        have h15 : r ≠ 15 := fun h ↦ by subst h; omega
        simp [s3, s2, s1, h15],
      fun r h12 h13 h14 ↦ by simp [s3, s2, s1, h12, h13, h14]⟩
  have hloop := exec_forRange (b := false) (r := 12) (lo := .const 0) (hi := .reg 0)
    (body := seqList [
      .setR 16 (.load 0 (.reg 12)),
      .setR 17 (.load 1 (.reg 12)),
      Stmt.ifThen (.rlt (.reg 7) (.reg 16)) (seqList [
        .setR 18 (.div (.sub (.reg 17) (.reg 8)) (.sub (.reg 16) (.reg 7))),
        .ite (.neq (.reg 13) (.const 0))
          (seqList [.setN 13 (.const 1), .setR 15 (.reg 18)])
          (Stmt.ifThen (.rlt (.reg 18) (.reg 15)) (.setR 15 (.reg 18))),
        Stmt.ifThen (.rlt (.reg 17) (.reg 6)) (.setN 14 (.const 0))
      ]),
      Stmt.ifThen (.neq (.load 9 (.reg 12)) (.const 1)) (
        .ite (.neq (.reg 13) (.const 0))
          (Stmt.ifThen (.rlt (.load 8 (.reg 12)) (.reg 7))
            (.storeR 8 (.reg 12) (.reg 7)))
          (.ite (.req (.reg 8) (.reg 6))
            (.ite (.neq (.reg 14) (.const 1))
              (Stmt.ifThen (.rlt (.load 8 (.reg 12)) (.reg 7))
                (.storeR 8 (.reg 12) (.reg 7)))
              (.storeN 9 (.reg 12) (.const 0)))
            (.ite (.rlt (.const 0) (.reg 15))
              (seqList [
                .setR 19 (.add (.reg 7) (.div (.sub (.reg 6) (.reg 8)) (.reg 15))),
                .ite (.rle (.reg 7) (.reg 19))
                  (.setR 20 (.reg 19)) (.setR 20 (.reg 7)),
                Stmt.ifThen (.rlt (.load 8 (.reg 12)) (.reg 20))
                  (.storeR 8 (.reg 12) (.reg 20))
              ])
              (.storeN 9 (.reg 12) (.const 0))))
      )
    ]) Inv 135 s3 (by simp [evalN]) (by simp [evalN]) hinit
    (fun e σ _ he_lt h12 _ hI ↦ by
      rcases hI with ⟨_, hseen, hall, hprev, hrem, hAR, hH8, hAN, hHN9, hRR, hRN⟩
      have he_m : e < T.m := by
        have : evalN (.reg 0) s3 = T.m := by simp [evalN, s3, s2, s1, hT.1]
        omega
      let eF : Fin T.m := ⟨e, he_m⟩
      let vF : Fin (T.m + 1) := ⟨e, by omega⟩
      have hA0 : σ.arrR 0 = σ₀.arrR 0 := (hAR 0 (by decide)).1
      have hA1 : σ.arrR 1 = σ₀.arrR 1 := (hAR 1 (by decide)).1
      have hR6σ : σ.regR 6 = yTop := by rw [hRR 6 (by decide), hR6]
      have hR7σ : σ.regR 7 = xL := by rw [hRR 7 (by decide), hR7]
      have hR8σ : σ.regR 8 = yL := by rw [hRR 8 (by decide), hR8]
      -- Set equality: `S_lt (e + 1) = S_e`, the exact Finset in `leftVisLowerBound T xL yL yTop
      -- eF`!
      have hS_eq : S_lt (e + 1) = Finset.univ.filter
          (fun j : Fin (T.m + 1) ↦ xL < T.xs j ∧ T.xs j ≤ T.xs ⟨eF.val, by omega⟩) := by
        ext j
        simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
        have hle : T.xs j ≤ T.xs ⟨eF.val, by omega⟩ ↔ j ≤ ⟨eF.val, by omega⟩ := T.hxs.le_iff_le
        rw [hle, Fin.le_def]
        exact and_congr_right fun _ ↦ by simp only [eF]; omega
      let τ1 := σ.writeRegR 16 (T.xs vF)
      let τ2 := τ1.writeRegR 17 (T.ys vF)
      have he_1 : Exec (b := false) (.setR 16 (.load 0 (.reg 12))) σ τ1 3 := by
        have h := Exec.setR (b := false) 16 (.load 0 (.reg 12)) σ
        have hv : evalR (.load 0 (.reg 12)) σ = T.xs vF := by
          simp [evalR, evalN, h12, hA0, hT.2.1 vF, vF]
        rwa [hv] at h
      have he_2 : Exec (b := false) (.setR 17 (.load 1 (.reg 12))) τ1 τ2 3 := by
        have h := Exec.setR (b := false) 17 (.load 1 (.reg 12)) τ1
        have hv : evalR (.load 1 (.reg 12)) τ1 = T.ys vF := by
          simp [evalR, evalN, τ1, h12, hA1, hT.2.2 vF, vF]
        rwa [hv] at h
      -- Part A: incorporate vertex `vF` into `(regN 13, regN 14, regR 15)` matching `S_lt (e + 1)`.
      have hPartA : ∃ τ3 tA, Exec (b := false)
          (Stmt.ifThen (.rlt (.reg 7) (.reg 16)) (seqList [
            .setR 18 (.div (.sub (.reg 17) (.reg 8)) (.sub (.reg 16) (.reg 7))),
            .ite (.neq (.reg 13) (.const 0))
              (seqList [.setN 13 (.const 1), .setR 15 (.reg 18)])
              (Stmt.ifThen (.rlt (.reg 18) (.reg 15)) (.setR 15 (.reg 18))),
            Stmt.ifThen (.rlt (.reg 17) (.reg 6)) (.setN 14 (.const 0))
          ])) τ2 τ3 tA ∧
          ((τ3.regN 13 = 0 ∧ ¬ (S_lt (e + 1)).Nonempty) ∨
            (τ3.regN 13 = 1 ∧ ∃ hne : (S_lt (e + 1)).Nonempty,
              τ3.regR 15 = (S_lt (e + 1)).inf' hne slopeOf)) ∧
          ((τ3.regN 14 = 1 ∧ ∀ j ∈ S_lt (e + 1), yTop ≤ T.ys j) ∨
            (τ3.regN 14 = 0 ∧ ¬ ∀ j ∈ S_lt (e + 1), yTop ≤ T.ys j)) ∧
          τ3.arrR = σ.arrR ∧ τ3.highR = σ.highR ∧ τ3.arrN = σ.arrN ∧ τ3.highN = σ.highN ∧
          (∀ r : Fin 32, (r.val < 15 ∨ 20 < r.val) → τ3.regR r = σ.regR r) ∧
          (∀ r : Fin 32, r ≠ 13 → r ≠ 14 → τ3.regN r = σ.regN r) ∧
          tA ≤ 45 := by
        have hcb_rlt : costB (.rlt (.reg 7) (.reg 16)) = 3 := rfl
        by_cases hv_in : xL < T.xs vF
        · have hS_ins : S_lt (e + 1) = insert vF (S_lt e) := by
            ext j; simp only [S_lt, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hx, hlt⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
              · exact Or.inr ⟨hx, h1⟩
              · exact Or.inl (Fin.ext h2)
            · rintro (rfl | ⟨hx, hlt⟩)
              · exact ⟨hv_in, by simp [vF]⟩
              · exact ⟨hx, by omega⟩
          have hct : evalB (.rlt (.reg 7) (.reg 16)) τ2 = true := by
            simp [evalR, τ2, τ1, hR7σ, hv_in]
          let τ2a := τ2.writeRegR 18 (slopeOf vF)
          have he_sl : Exec (b := false)
              (.setR 18 (.div (.sub (.reg 17) (.reg 8)) (.sub (.reg 16) (.reg 7)))) τ2 τ2a 8 := by
            have h := Exec.setR (b := false) 18
              (.div (.sub (.reg 17) (.reg 8)) (.sub (.reg 16) (.reg 7))) τ2
            have hv : evalR (.div (.sub (.reg 17) (.reg 8)) (.sub (.reg 16) (.reg 7))) τ2 =
                slopeOf vF := by simp [evalR, τ2, τ1, hR7σ, hR8σ, slopeOf]
            rwa [hv] at h
          have hne_s : (S_lt (e + 1)).Nonempty := ⟨vF, by rw [hS_ins]; simp⟩
          -- Update `(regN 13, regR 15)`:
          have hupd_m : ∃ τ2b t_m, Exec (b := false)
              (.ite (.neq (.reg 13) (.const 0))
                (seqList [.setN 13 (.const 1), .setR 15 (.reg 18)])
                (Stmt.ifThen (.rlt (.reg 18) (.reg 15)) (.setR 15 (.reg 18)))) τ2a τ2b t_m ∧
              τ2b.regN 13 = 1 ∧ τ2b.regR 15 = (S_lt (e + 1)).inf' hne_s slopeOf ∧
              τ2b.arrR = σ.arrR ∧ τ2b.highR = σ.highR ∧ τ2b.arrN = σ.arrN ∧ τ2b.highN = σ.highN ∧
              τ2b.regR 6 = yTop ∧ τ2b.regR 17 = T.ys vF ∧ τ2b.regN 14 = σ.regN 14 ∧
              (∀ r : Fin 32, (r.val < 15 ∨ 20 < r.val) → τ2b.regR r = σ.regR r) ∧
              (∀ r : Fin 32, r ≠ 13 → τ2b.regN r = σ.regN r) ∧ t_m ≤ 16 := by
            have hcb13 : costB (.neq (.reg 13) (.const 0)) = 3 := rfl
            rcases hseen with ⟨h13_0, hSne⟩ | ⟨h13_1, hne_old, hm_old⟩
            · have hct13 : evalB (.neq (.reg 13) (.const 0)) τ2a = true := by
                simp [evalN, τ2a, τ2, τ1, h13_0]
              have hS_emp : S_lt e = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
              have hinf : (S_lt (e + 1)).inf' hne_s slopeOf = slopeOf vF := by
                simp [hS_ins, hS_emp]
              let τ2b1 := τ2a.writeRegN 13 1
              let τ2b := τ2b1.writeRegR 15 (slopeOf vF)
              have h1 : Exec (b := false) (.setN 13 (.const 1)) τ2a τ2b1 2 := .setN _ _ _
              have h2 : Exec (b := false) (.setR 15 (.reg 18)) τ2b1 τ2b 2 := by
                have h := Exec.setR (b := false) 15 (.reg 18) τ2b1
                have hv : evalR (.reg 18) τ2b1 = slopeOf vF := by simp [evalR, τ2b1, τ2a]
                rwa [hv] at h
              refine ⟨τ2b, _, .iteTrue hct13 (.seq h1 h2), by simp [τ2b, τ2b1],
                by simp [τ2b, hinf], rfl, rfl, rfl, rfl,
                by simp [τ2b, τ2b1, τ2a, τ2, τ1, hR6σ], by simp [τ2b, τ2b1, τ2a, τ2],
                by simp [τ2b, τ2b1, τ2a, τ2, τ1],
                fun r hr ↦ by
                  have h15 : r ≠ 15 := fun h ↦ by subst h; omega
                  have h16 : r ≠ 16 := fun h ↦ by subst h; omega
                  have h17 : r ≠ 17 := fun h ↦ by subst h; omega
                  have h18 : r ≠ 18 := fun h ↦ by subst h; omega
                  simp [τ2b, τ2b1, τ2a, τ2, τ1, h15, h16, h17, h18],
                fun r h13 ↦ by simp [τ2b, τ2b1, τ2a, τ2, τ1, h13], by rw [hcb13]; omega⟩
            · have hcf13 : evalB (.neq (.reg 13) (.const 0)) τ2a = false := by
                simp [evalN, τ2a, τ2, τ1, h13_1]
              have hinf : (S_lt (e + 1)).inf' hne_s slopeOf =
                  min (slopeOf vF) ((S_lt e).inf' hne_old slopeOf) := by
                have h1 := Finset.inf'_insert hne_old (b := vF) (f := slopeOf)
                simpa [hS_ins] using h1
              have hcb_lt : costB (.rlt (.reg 18) (.reg 15)) = 3 := rfl
              by_cases hlt : slopeOf vF < σ.regR 15
              · have hct_lt : evalB (.rlt (.reg 18) (.reg 15)) τ2a = true := by
                  simp [evalR, τ2a, τ2, τ1, hlt]
                let τ2b := τ2a.writeRegR 15 (slopeOf vF)
                have h2 : Exec (b := false) (.setR 15 (.reg 18)) τ2a τ2b 2 := by
                  have h := Exec.setR (b := false) 15 (.reg 18) τ2a
                  have hv : evalR (.reg 18) τ2a = slopeOf vF := by simp [evalR, τ2a]
                  rwa [hv] at h
                refine ⟨τ2b, _, .iteFalse hcf13 (.iteTrue hct_lt h2),
                  by simp [τ2b, τ2a, τ2, τ1, h13_1],
                  by rw [hinf, ← hm_old, min_eq_left hlt.le]; simp [τ2b],
                  rfl, rfl, rfl, rfl,
                  by simp [τ2b, τ2a, τ2, τ1, hR6σ], by simp [τ2b, τ2a, τ2],
                  by simp [τ2b, τ2a, τ2, τ1],
                  fun r hr ↦ by
                    have h15 : r ≠ 15 := fun h ↦ by subst h; omega
                    have h16 : r ≠ 16 := fun h ↦ by subst h; omega
                    have h17 : r ≠ 17 := fun h ↦ by subst h; omega
                    have h18 : r ≠ 18 := fun h ↦ by subst h; omega
                    simp [τ2b, τ2a, τ2, τ1, h15, h16, h17, h18],
                  fun r _ ↦ by simp [τ2b, τ2a, τ2, τ1], by rw [hcb13, hcb_lt]; omega⟩
              · have hcf_lt : evalB (.rlt (.reg 18) (.reg 15)) τ2a = false := by
                  simp [evalR, τ2a, τ2, τ1, hlt]
                refine ⟨τ2a, _, .iteFalse hcf13 (.iteFalse hcf_lt (.skip _)),
                  by simp [τ2a, τ2, τ1, h13_1],
                  by rw [hinf, ← hm_old, min_eq_right (le_of_not_gt hlt)]; simp [τ2a, τ2, τ1],
                  rfl, rfl, rfl, rfl,
                  by simp [τ2a, τ2, τ1, hR6σ], by simp [τ2a, τ2],
                  by simp [τ2a, τ2, τ1],
                  fun r hr ↦ by
                    have h16 : r ≠ 16 := fun h ↦ by subst h; omega
                    have h17 : r ≠ 17 := fun h ↦ by subst h; omega
                    have h18 : r ≠ 18 := fun h ↦ by subst h; omega
                    simp [τ2a, τ2, τ1, h16, h17, h18],
                  fun r _ ↦ by simp [τ2a, τ2, τ1], by rw [hcb13, hcb_lt]; omega⟩
          obtain ⟨τ2b, t_m, he_m', h13b, h15b, hARb, hHRb, hANb, hHNb, hR6b, hR17b, h14b, hRRb,
            hRNb, ht_m⟩ := hupd_m
          -- Update `regN 14` (`allAbove`):
          have hcb_y : costB (.rlt (.reg 17) (.reg 6)) = 3 := rfl
          by_cases hvy : T.ys vF < yTop
          · have hct_y : evalB (.rlt (.reg 17) (.reg 6)) τ2b = true := by
              simp [evalR, hR17b, hR6b, hvy]
            let τ3 := τ2b.writeRegN 14 0
            have h3 : Exec (b := false) (.setN 14 (.const 0)) τ2b τ3 2 := .setN _ _ _
            refine ⟨τ3, _, .iteTrue hct (.seq he_sl (.seq he_m' (.iteTrue hct_y h3))),
              Or.inr ⟨by simp [τ3, h13b], hne_s, by simp [τ3, h15b]⟩,
              Or.inr ⟨by simp [τ3], fun hall' ↦ not_le.mpr hvy (hall' vF (by rw [hS_ins]; simp))⟩,
              hARb, hHRb, hANb, hHNb, hRRb,
              fun r h13 h14 ↦ by simp [τ3, h14, hRNb r h13],
              by rw [hcb_rlt, hcb_y]; omega⟩
          · have hcf_y : evalB (.rlt (.reg 17) (.reg 6)) τ2b = false := by
              simp [evalR, hR17b, hR6b, hvy]
            have hvy_ge : yTop ≤ T.ys vF := le_of_not_gt hvy
            refine ⟨τ2b, _, .iteTrue hct (.seq he_sl (.seq he_m' (.iteFalse hcf_y (.skip _)))),
              Or.inr ⟨h13b, hne_s, h15b⟩, ?_, hARb, hHRb, hANb, hHNb, hRRb,
              fun r h13 _ ↦ hRNb r h13, by rw [hcb_rlt, hcb_y]; omega⟩
            rcases hall with ⟨h14_1, h_all⟩ | ⟨h14_0, h_not⟩
            · left; refine ⟨by rw [h14b, h14_1], fun j hj ↦ ?_⟩
              rw [hS_ins, Finset.mem_insert] at hj
              rcases hj with rfl | hj'
              · exact hvy_ge
              · exact h_all j hj'
            · right; refine ⟨by rw [h14b, h14_0], fun h_all' ↦ h_not fun j hj ↦
                h_all' j (by rw [hS_ins]; exact Finset.mem_insert_of_mem hj)⟩
        · have hS_same : S_lt (e + 1) = S_lt e := by
            ext j; simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hx, hlt⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
              · exact ⟨hx, h1⟩
              · have : j = vF := Fin.ext h2; subst this; exact (hv_in hx).elim
            · rintro ⟨hx, hlt⟩; exact ⟨hx, by omega⟩
          have hcf : evalB (.rlt (.reg 7) (.reg 16)) τ2 = false := by
            simp [evalR, τ2, τ1, hR7σ, hv_in]
          refine ⟨τ2, _, .iteFalse hcf (.skip _),
            by simpa [τ2, τ1, hS_same] using hseen,
            by simpa [τ2, τ1, hS_same] using hall,
            rfl, rfl, rfl, rfl,
            fun r hr ↦ by
              have h16 : r ≠ 16 := fun h ↦ by subst h; omega
              have h17 : r ≠ 17 := fun h ↦ by subst h; omega
              simp [τ2, τ1, h16, h17],
            fun _ _ _ ↦ rfl, by rw [hcb_rlt]; omega⟩
      obtain ⟨τ3, tA, he_A, hseen3, hall3, hAR3, hHR3, hAN3, hHN3, hRR3, hRN3, htA⟩ := hPartA
      -- Part B: tighten edge `eF` using `(τ3.regN 13, τ3.regN 14, τ3.regR 15)`.
      have hPartB : ∃ τ4 tB, Exec (b := false)
          (Stmt.ifThen (.neq (.load 9 (.reg 12)) (.const 1)) (
            .ite (.neq (.reg 13) (.const 0))
              (Stmt.ifThen (.rlt (.load 8 (.reg 12)) (.reg 7))
                (.storeR 8 (.reg 12) (.reg 7)))
              (.ite (.req (.reg 8) (.reg 6))
                (.ite (.neq (.reg 14) (.const 1))
                  (Stmt.ifThen (.rlt (.load 8 (.reg 12)) (.reg 7))
                    (.storeR 8 (.reg 12) (.reg 7)))
                  (.storeN 9 (.reg 12) (.const 0)))
                (.ite (.rlt (.const 0) (.reg 15))
                  (seqList [
                    .setR 19 (.add (.reg 7) (.div (.sub (.reg 6) (.reg 8)) (.reg 15))),
                    .ite (.rle (.reg 7) (.reg 19))
                      (.setR 20 (.reg 19)) (.setR 20 (.reg 7)),
                    Stmt.ifThen (.rlt (.load 8 (.reg 12)) (.reg 20))
                      (.storeR 8 (.reg 12) (.reg 20))
                  ])
                  (.storeN 9 (.reg 12) (.const 0))))
          )) τ3 τ4 tB ∧
          EdgeIntervalMatches τ4 e (intersectLeftOpt (cur eF) (leftVisLowerBound T xL yL yTop eF)) ∧
          (∀ j ≠ e, τ4.arrR 8 j = τ3.arrR 8 j ∧ τ4.arrN 9 j = τ3.arrN 9 j) ∧
          (∀ id : Fin 16, id ≠ 8 → τ4.arrR id = τ3.arrR id ∧ τ4.highR id = τ3.highR id) ∧
          τ4.highR 8 ≤ max (τ3.highR 8) (e + 1) ∧
          (∀ id : Fin 16, id ≠ 9 → τ4.arrN id = τ3.arrN id ∧ τ4.highN id = τ3.highN id) ∧
          τ4.highN 9 ≤ max (τ3.highN 9) (e + 1) ∧
          (∀ r : Fin 32, (r.val < 19 ∨ 20 < r.val) → τ4.regR r = τ3.regR r) ∧
          τ4.regN = τ3.regN ∧ tB ≤ 75 := by
        have h12_3 : τ3.regN 12 = e := by rw [hRN3 12 (by decide) (by decide), h12]
        have hR6_3 : τ3.regR 6 = yTop := by rw [hRR3 6 (by decide), hR6σ]
        have hR7_3 : τ3.regR 7 = xL := by rw [hRR3 7 (by decide), hR7σ]
        have hR8_3 : τ3.regR 8 = yL := by rw [hRR3 8 (by decide), hR8σ]
        have hcur_e : EdgeIntervalMatches τ3 e (cur eF) := by
          have := hrem eF (le_refl e)
          cases hc : cur eF with
          | none => rw [hc] at this; simpa [hAN3] using this
          | some p =>
            rcases p with ⟨lo, hi⟩
            rw [hc] at this; simpa [edgeIntervalMatches_some, hAN3, hAR3] using this
        have hcb_v : costB (.neq (.load 9 (.reg 12)) (.const 1)) = 4 := rfl
        have hcb_13 : costB (.neq (.reg 13) (.const 0)) = 3 := rfl
        have hcb_eq : costB (.req (.reg 8) (.reg 6)) = 7 := rfl
        have hcb_14 : costB (.neq (.reg 14) (.const 1)) = 3 := rfl
        have hcb_pos : costB (.rlt (.const 0) (.reg 15)) = 3 := rfl
        have hcb_le : costB (.rle (.reg 7) (.reg 19)) = 3 := rfl
        -- Helper to tighten `arrR 8[e]` with `max (arrR 8[e]) (regR rr)`:
        have htight : ∀ (ρ : RealRAMState) (rr : Fin 32) (lo hi val : ℝ),
            ρ.regN 12 = e → ρ.arrN 9 e = 1 → ρ.arrR 8 e = lo → ρ.arrR 9 e = hi →
            ρ.regR rr = val →
            ∃ ρ' dt, Exec (b := false)
              (Stmt.ifThen (.rlt (.load 8 (.reg 12)) (.reg rr)) (.storeR 8 (.reg 12) (.reg rr)))
              ρ ρ' dt ∧
              EdgeIntervalMatches ρ' e (some (max lo val, hi)) ∧
              (∀ j ≠ e, ρ'.arrR 8 j = ρ.arrR 8 j ∧ ρ'.arrN 9 j = ρ.arrN 9 j) ∧
              (∀ id : Fin 16, id ≠ 8 → ρ'.arrR id = ρ.arrR id ∧ ρ'.highR id = ρ.highR id) ∧
              ρ'.highR 8 ≤ max (ρ.highR 8) (e + 1) ∧
              ρ'.arrN = ρ.arrN ∧ ρ'.highN = ρ.highN ∧ ρ'.regR = ρ.regR ∧ ρ'.regN = ρ.regN ∧
              dt ≤ 12 := by
          intro ρ rr lo hi val h12ρ h9ρ h8ρ h9rρ hrrρ
          have hcb_t : costB (.rlt (.load 8 (.reg 12)) (.reg rr)) = 4 := rfl
          by_cases hlt : lo < val
          · have hct : evalB (.rlt (.load 8 (.reg 12)) (.reg rr)) ρ = true := by
              simp [evalR, evalN, h12ρ, h8ρ, hrrρ, hlt]
            let ρ' := ρ.writeArrR 8 e val
            have hs : Exec (b := false) (.storeR 8 (.reg 12) (.reg rr)) ρ ρ' 3 := by
              have h := Exec.storeR (b := false) 8 (.reg 12) (.reg rr) ρ
              have h1 : evalN (.reg 12) ρ = e := h12ρ
              have h2 : evalR (.reg rr) ρ = val := hrrρ
              rwa [h1, h2] at h
            refine ⟨ρ', _, .iteTrue hct hs,
              ⟨h9ρ, by simp [ρ', max_eq_right hlt.le], by simp [ρ', h9rρ]⟩,
              fun j hj ↦ ⟨by simp [ρ', hj], rfl⟩,
              fun id hid ↦ ⟨by simp [ρ', hid], by simp [ρ', hid]⟩,
              by simp [ρ'], rfl, rfl, rfl, rfl, by rw [hcb_t]; omega⟩
          · have hcf : evalB (.rlt (.load 8 (.reg 12)) (.reg rr)) ρ = false := by
              simp [evalR, evalN, h12ρ, h8ρ, hrrρ, hlt]
            refine ⟨ρ, _, .iteFalse hcf (.skip _),
              ⟨h9ρ, by rw [h8ρ, max_eq_left (le_of_not_gt hlt)], h9rρ⟩,
              fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _,
              rfl, rfl, rfl, rfl, by rw [hcb_t]; omega⟩
        cases hc : cur eF with
        | none =>
          rw [hc] at hcur_e
          have h0 : τ3.arrN 9 e = 0 := hcur_e
          have hcf : evalB (.neq (.load 9 (.reg 12)) (.const 1)) τ3 = false := by
            simp [evalN, h12_3, h0]
          exact ⟨τ3, _, .iteFalse hcf (.skip _), by simp [h0],
            fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _,
            fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _, fun _ _ ↦ rfl, rfl, by rw [hcb_v]; omega⟩
        | some p =>
          rcases p with ⟨lo, hi⟩
          rw [hc] at hcur_e
          rcases hcur_e with ⟨h9_1, h8_lo, h9_hi⟩
          have hct_v : evalB (.neq (.load 9 (.reg 12)) (.const 1)) τ3 = true := by
            simp [evalN, h12_3, h9_1]
          rcases hseen3 with ⟨h13_0, hSne⟩ | ⟨h13_1, hne_s, hm_eq⟩
          · have hct_13 : evalB (.neq (.reg 13) (.const 0)) τ3 = true := by
              simp [evalN, h13_0]
            have hlb : leftVisLowerBound T xL yL yTop eF = some xL := by
              rw [leftVisLowerBound_eq_formula]
              have hSne' : ¬ (Finset.univ.filter fun j : Fin (T.m + 1) ↦
                  xL < T.xs j ∧ T.xs j ≤ T.xs ⟨eF.val, by omega⟩).Nonempty := hS_eq ▸ hSne
              simp only [hSne', ↓reduceDIte]
            obtain ⟨τ4, dt, he_t, hM4, hoth, hAR4, hH8_4, hAN4, hHN4, hRR4, hRN4, hdt⟩ :=
              htight τ3 7 lo hi xL h12_3 h9_1 h8_lo h9_hi hR7_3
            exact ⟨τ4, _, .iteTrue hct_v (.iteTrue hct_13 he_t),
              by rw [hlb]; exact hM4, hoth, hAR4, hH8_4,
              fun id _ ↦ by rw [hAN4, hHN4]; exact ⟨rfl, rfl⟩, by rw [hHN4]; exact le_max_left _ _,
              fun r _ ↦ by rw [hRR4], hRN4, by rw [hcb_v, hcb_13]; omega⟩
          · have hcf_13 : evalB (.neq (.reg 13) (.const 0)) τ3 = false := by
              simp [evalN, h13_1]
            have hne_lb : (Finset.univ.filter fun j : Fin (T.m + 1) ↦
                xL < T.xs j ∧ T.xs j ≤ T.xs ⟨eF.val, by omega⟩).Nonempty := hS_eq ▸ hne_s
            by_cases hy_eq : yL = yTop
            · have hct_eq : evalB (.req (.reg 8) (.reg 6)) τ3 = true := by
                simp [evalR, hR8_3, hR6_3, hy_eq]
              rcases hall3 with ⟨h14_1, h_all⟩ | ⟨h14_0, h_not⟩
              · have hct_14 : evalB (.neq (.reg 14) (.const 1)) τ3 = true := by
                  simp [evalN, h14_1]
                have hlb : leftVisLowerBound T xL yL yTop eF = some xL := by
                  rw [leftVisLowerBound_eq_formula]
                  have h_all' : ∀ j ∈ Finset.univ.filter (fun j : Fin (T.m + 1) ↦
                      xL < T.xs j ∧ T.xs j ≤ T.xs ⟨eF.val, by omega⟩), yTop ≤ T.ys j :=
                    hS_eq ▸ h_all
                  simp only [hne_lb, ↓reduceDIte, hy_eq, ↓reduceIte]
                  exact ite_eq_left h_all'
                obtain ⟨τ4, dt, he_t, hM4, hoth, hAR4, hH8_4, hAN4, hHN4, hRR4, hRN4, hdt⟩ :=
                  htight τ3 7 lo hi xL h12_3 h9_1 h8_lo h9_hi hR7_3
                exact ⟨τ4, _, .iteTrue hct_v (.iteFalse hcf_13 (.iteTrue hct_eq
                    (.iteTrue hct_14 he_t))),
                  by rw [hlb]; exact hM4, hoth, hAR4, hH8_4,
                  fun id _ ↦ by rw [hAN4, hHN4]; exact ⟨rfl, rfl⟩,
                  by rw [hHN4]; exact le_max_left _ _,
                  fun r _ ↦ by rw [hRR4], hRN4,
                  by rw [hcb_v, hcb_13, hcb_eq, hcb_14]; omega⟩
              · have hcf_14 : evalB (.neq (.reg 14) (.const 1)) τ3 = false := by
                  simp [evalN, h14_0]
                have hlb : leftVisLowerBound T xL yL yTop eF = none := by
                  rw [leftVisLowerBound_eq_formula]
                  have h_not' : ¬ ∀ j ∈ Finset.univ.filter (fun j : Fin (T.m + 1) ↦
                      xL < T.xs j ∧ T.xs j ≤ T.xs ⟨eF.val, by omega⟩), yTop ≤ T.ys j :=
                    hS_eq ▸ h_not
                  simp only [hne_lb, ↓reduceDIte, hy_eq, ↓reduceIte, h_not']
                let τ4 := τ3.writeArrN 9 e 0
                have hst : Exec (b := false) (.storeN 9 (.reg 12) (.const 0)) τ3 τ4 3 := by
                  have h := Exec.storeN (b := false) 9 (.reg 12) (.const 0) τ3
                  have h1 : evalN (.reg 12) τ3 = e := h12_3
                  rwa [h1] at h
                exact ⟨τ4, _, .iteTrue hct_v (.iteFalse hcf_13 (.iteTrue hct_eq
                    (.iteFalse hcf_14 hst))),
                  by rw [hlb]; simp [τ4],
                  fun j hj ↦ ⟨rfl, by simp [τ4, hj]⟩,
                  fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _,
                  fun id hid ↦ ⟨by simp [τ4, hid], by simp [τ4, hid]⟩, by simp [τ4],
                  fun _ _ ↦ rfl, rfl, by rw [hcb_v, hcb_13, hcb_eq, hcb_14]; omega⟩
            · have hcf_eq : evalB (.req (.reg 8) (.reg 6)) τ3 = false := by
                simp [evalR, hR8_3, hR6_3, hy_eq]
              have hm_lb : (Finset.univ.filter fun j : Fin (T.m + 1) ↦
                  xL < T.xs j ∧ T.xs j ≤ T.xs ⟨eF.val, by omega⟩).inf' hne_lb slopeOf =
                  τ3.regR 15 := by
                rw [hm_eq]; congr 1; exact hS_eq.symm
              by_cases hm_pos : 0 < τ3.regR 15
              · have hct_pos : evalB (.rlt (.const 0) (.reg 15)) τ3 = true := by
                  simp [evalR, hm_pos]
                set cand := xL + (yTop - yL) / τ3.regR 15
                set bLo := max xL cand
                have hlb : leftVisLowerBound T xL yL yTop eF = some bLo := by
                  rw [leftVisLowerBound_eq_formula]
                  simp only [hne_lb, ↓reduceDIte, hy_eq, ↓reduceIte]
                  change (if 0 < (Finset.univ.filter fun j : Fin (T.m + 1) ↦
                      xL < T.xs j ∧ T.xs j ≤ T.xs ⟨eF.val, by omega⟩).inf' hne_lb slopeOf
                    then _ else _) = _
                  rw [hm_lb]; simp [hm_pos, bLo, cand]
                let τ3a := τ3.writeRegR 19 cand
                have he_19 : Exec (b := false)
                    (.setR 19 (.add (.reg 7) (.div (.sub (.reg 6) (.reg 8)) (.reg 15))))
                    τ3 τ3a 8 := by
                  have h := Exec.setR (b := false) 19
                    (.add (.reg 7) (.div (.sub (.reg 6) (.reg 8)) (.reg 15))) τ3
                  have hv : evalR (.add (.reg 7) (.div (.sub (.reg 6) (.reg 8)) (.reg 15))) τ3 =
                      cand := by simp [evalR, hR6_3, hR7_3, hR8_3, cand]
                  rwa [hv] at h
                let τ3b := τ3a.writeRegR 20 bLo
                have he_20 : ∃ t20, Exec (b := false)
                    (.ite (.rle (.reg 7) (.reg 19)) (.setR 20 (.reg 19)) (.setR 20 (.reg 7)))
                    τ3a τ3b t20 ∧ t20 ≤ 8 := by
                  have hcr19 : costR (.reg 19) = 1 := rfl
                  have hcr7 : costR (.reg 7) = 1 := rfl
                  by_cases hle : xL ≤ cand
                  · have hct_le : evalB (.rle (.reg 7) (.reg 19)) τ3a = true := by
                      simp [evalR, τ3a, hR7_3, hle]
                    have h := Exec.setR (b := false) 20 (.reg 19) τ3a
                    have hv : evalR (.reg 19) τ3a = bLo := by
                      simp [evalR, τ3a, bLo, max_eq_right hle]
                    rw [hv] at h
                    exact ⟨_, .iteTrue hct_le h, by rw [hcb_le, hcr19]; omega⟩
                  · have hcf_le : evalB (.rle (.reg 7) (.reg 19)) τ3a = false := by
                      simp [evalR, τ3a, hR7_3, hle]
                    have h := Exec.setR (b := false) 20 (.reg 7) τ3a
                    have hv : evalR (.reg 7) τ3a = bLo := by
                      simp [evalR, τ3a, hR7_3, bLo, max_eq_left (le_of_not_ge hle)]
                    rw [hv] at h
                    exact ⟨_, .iteFalse hcf_le h, by rw [hcb_le, hcr7]; omega⟩
                obtain ⟨t20, he_20', ht20⟩ := he_20
                obtain ⟨τ4, dt, he_t, hM4, hoth, hAR4, hH8_4, hAN4, hHN4, hRR4, hRN4, hdt⟩ :=
                  htight τ3b 20 lo hi bLo h12_3 h9_1 h8_lo h9_hi (by simp [τ3b])
                exact ⟨τ4, _, .iteTrue hct_v (.iteFalse hcf_13 (.iteFalse hcf_eq
                    (.iteTrue hct_pos (.seq he_19 (.seq he_20' he_t))))),
                  by rw [hlb]; exact hM4, hoth, hAR4, hH8_4,
                  fun id _ ↦ by rw [hAN4, hHN4]; exact ⟨rfl, rfl⟩,
                  by rw [hHN4]; exact le_max_left _ _,
                  fun r hr ↦ by
                    have h19 : r ≠ 19 := fun h ↦ by subst h; omega
                    have h20 : r ≠ 20 := fun h ↦ by subst h; omega
                    rw [hRR4]; simp [τ3b, τ3a, h19, h20],
                  hRN4, by rw [hcb_v, hcb_13, hcb_eq, hcb_pos]; omega⟩
              · have hcf_pos : evalB (.rlt (.const 0) (.reg 15)) τ3 = false := by
                  simp [evalR, hm_pos]
                have hlb : leftVisLowerBound T xL yL yTop eF = none := by
                  rw [leftVisLowerBound_eq_formula]
                  simp only [hne_lb, ↓reduceDIte, hy_eq, ↓reduceIte]
                  change (if 0 < (Finset.univ.filter fun j : Fin (T.m + 1) ↦
                      xL < T.xs j ∧ T.xs j ≤ T.xs ⟨eF.val, by omega⟩).inf' hne_lb slopeOf
                    then _ else _) = _
                  rw [hm_lb]; simp [hm_pos]
                let τ4 := τ3.writeArrN 9 e 0
                have hst : Exec (b := false) (.storeN 9 (.reg 12) (.const 0)) τ3 τ4 3 := by
                  have h := Exec.storeN (b := false) 9 (.reg 12) (.const 0) τ3
                  have h1 : evalN (.reg 12) τ3 = e := h12_3
                  rwa [h1] at h
                exact ⟨τ4, _, .iteTrue hct_v (.iteFalse hcf_13 (.iteFalse hcf_eq
                    (.iteFalse hcf_pos hst))),
                  by rw [hlb]; simp [τ4],
                  fun j hj ↦ ⟨rfl, by simp [τ4, hj]⟩,
                  fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _,
                  fun id hid ↦ ⟨by simp [τ4, hid], by simp [τ4, hid]⟩, by simp [τ4],
                  fun _ _ ↦ rfl, rfl, by rw [hcb_v, hcb_13, hcb_eq, hcb_pos]; omega⟩
      obtain ⟨τ4, tB, he_B, hM4, hoth4, hAR4, hH8_4, hAN4, hHN9_4, hRR4, hRN4, htB⟩ := hPartB
      have h0_s3 : s3.regN 0 = T.m := by simp [s3, s2, s1, hT.1]
      have h0_τ4 : τ4.regN 0 = T.m := by
        rw [hRN4, hRN3 0 (by decide) (by decide), hRN 0 (by decide) (by decide) (by decide), hT.1]
      refine ⟨τ4, _, .seq he_1 (.seq he_2 (.seq he_A he_B)), by omega,
        by rw [hRN4, hRN3 12 (by decide) (by decide), h12],
        by simp [evalN, h0_τ4, h0_s3], by simp [evalN, h0_τ4, h0_s3],
        ⟨by omega,
          by simpa [hRN4, hRR4 15 (by decide)] using hseen3,
          by simpa [hRN4] using hall3,
          fun k hk ↦ ?_, fun k hk ↦ ?_,
          fun id hid ↦ by
            rw [RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_highR,
              (hAR4 id hid).1, (hAR4 id hid).2, hAR3, hHR3]; exact hAR id hid,
          by rw [RealRAMState.writeRegN_highR]; rw [hHR3] at hH8_4; omega,
          fun id hid ↦ by
            rw [RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN,
              (hAN4 id hid).1, (hAN4 id hid).2, hAN3, hHN3]; exact hAN id hid,
          by rw [RealRAMState.writeRegN_highN]; rw [hHN3] at hHN9_4; omega,
          fun r hr ↦ by
            rw [RealRAMState.writeRegN_regR, hRR4 r (by omega), hRR3 r hr, hRR r hr],
          fun r h12' h13' h14' ↦ by
            rw [RealRAMState.writeRegN_regN_ne _ h12', hRN4, hRN3 r h13' h14',
              hRN r h12' h13' h14']⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · have hne : k.val ≠ e := hlt.ne
          have hp := hprev k hlt
          cases hopt : intersectLeftOpt (cur k) (leftVisLowerBound T xL yL yTop k) with
          | none =>
            rw [hopt] at hp
            simpa [(hoth4 k.val hne).2, hAN3] using hp
          | some q =>
            rcases q with ⟨lo, hi⟩
            rw [hopt] at hp
            have h9e := (hAR4 9 (by decide)).1
            simpa [edgeIntervalMatches_some, (hoth4 k.val hne).1, (hoth4 k.val hne).2, h9e,
              hAR3, hAN3] using hp
        · have hk_eq : k = eF := Fin.ext heq
          subst hk_eq
          exact hM4
      · have hne : k.val ≠ e := by omega
        have hr' := hrem k (by omega)
        cases hc : cur k with
        | none =>
          rw [hc] at hr'
          simpa [(hoth4 k.val hne).2, hAN3] using hr'
        | some q =>
          rcases q with ⟨lo, hi⟩
          rw [hc] at hr'
          have h9e := (hAR4 9 (by decide)).1
          simpa [edgeIntervalMatches_some, (hoth4 k.val hne).1, (hoth4 k.val hne).2, h9e,
            hAR3, hAN3] using hr')
  obtain ⟨s4, t_lp, he_lp, hI4, _, ht_lp⟩ := hloop
  rcases hI4 with ⟨_, _, _, hdone4, _, hAR4, hH8_4, hAN4, hHN9_4, hRR4, hRN4⟩
  have h0_s3 : evalN (.reg 0) s3 = T.m := by simp [evalN, s3, s2, s1, hT.1]
  have hc0 : costN (.const 0) = 1 := rfl
  have hc_r0 : costN (.reg 0) = 1 := rfl
  simp only [h0_s3, hc0, hc_r0] at hdone4 hH8_4 hHN9_4 ht_lp
  exact ⟨s4, _, by unfold leftSweepStmt; simp only [seqList_cons_cons,
    seqList_singleton]; exact .seq he1 (.seq he2 (.seq he3 he_lp)),
    fun e ↦ hdone4 e e.isLt, hAR4, hH8_4, hAN4, hHN9_4, hRR4, hRN4, by omega⟩


end Papers.arxiv_2206_02396
