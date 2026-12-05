module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASPerimSweepL

/-!
# Perimeter FPTAS Right-to-Left and Combined Peak Visibility Sweeps (Real-RAM)

This module implements and verifies `rightSweepStmt` (`O(m)` right-to-left `rightVisUpperBound`
sweep) and `peakSweepStmt` (`O(G · m)` combined exact `peakFeasibleInterval` sweep over all
`e : Fin T.m`).

## Main definitions

* `Papers.arxiv_2206_02396.rightSweepStmt`: `O(m)` right-to-left `rightVisUpperBound` sweep.
* `Papers.arxiv_2206_02396.peakSweepStmt`: `O(G · m)` combined `peakFeasibleInterval` sweep.

## Main results

* `Papers.arxiv_2206_02396.exec_rightSweepStmt`: exact `O(m)` simulation of `rightVisUpperBound`.
* `Papers.arxiv_2206_02396.exec_peakSweepStmt`: exact `O(G · m)` simulation of
  `peakFeasibleInterval` simultaneously for all `e : Fin T.m`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-- `O(m)` right-to-left sweep intersecting every edge `e = T.m - 1..0` with
`rightVisUpperBound T (regR 7) (regR 8) (regR 6) e`.
Touches ONLY `arrR 9`, `arrN 9`, `regR 15..20`, `regN 12..14, 23, 24`. -/
@[expose] def rightSweepStmt : Stmt false :=
  seqList [
    .setN 13 (.const 0),
    .setN 14 (.const 1),
    .setR 15 (.const 0),
    Stmt.forRange 12 (.const 0) (.reg 0) (seqList [
      .setN 24 (.sub (.reg 0) (.reg 12)),
      .setN 23 (.sub (.reg 24) (.const 1)),
      .setR 16 (.load 0 (.reg 24)),
      .setR 17 (.load 1 (.reg 24)),
      Stmt.ifThen (.rlt (.reg 16) (.reg 7)) (seqList [
        .setR 18 (.div (.sub (.reg 17) (.reg 8)) (.sub (.reg 7) (.reg 16))),
        .ite (.neq (.reg 13) (.const 0))
          (seqList [.setN 13 (.const 1), .setR 15 (.reg 18)])
          (Stmt.ifThen (.rlt (.reg 18) (.reg 15)) (.setR 15 (.reg 18))),
        Stmt.ifThen (.rlt (.reg 17) (.reg 6)) (.setN 14 (.const 0))
      ]),
      Stmt.ifThen (.neq (.load 9 (.reg 23)) (.const 1)) (
        .ite (.neq (.reg 13) (.const 0))
          (Stmt.ifThen (.rlt (.reg 7) (.load 9 (.reg 23)))
            (.storeR 9 (.reg 23) (.reg 7)))
          (.ite (.req (.reg 8) (.reg 6))
            (.ite (.neq (.reg 14) (.const 1))
              (Stmt.ifThen (.rlt (.reg 7) (.load 9 (.reg 23)))
                (.storeR 9 (.reg 23) (.reg 7)))
              (.storeN 9 (.reg 23) (.const 0)))
            (.ite (.rlt (.const 0) (.reg 15))
              (seqList [
                .setR 19 (.sub (.reg 7) (.div (.sub (.reg 6) (.reg 8)) (.reg 15))),
                .ite (.rle (.reg 7) (.reg 19))
                  (.setR 20 (.reg 7)) (.setR 20 (.reg 19)),
                Stmt.ifThen (.rlt (.reg 20) (.load 9 (.reg 23)))
                  (.storeR 9 (.reg 23) (.reg 20))
              ])
              (.storeN 9 (.reg 23) (.const 0))))
      )
    ])
  ]

/-- Exact Hoare rule for `rightSweepStmt`. -/
theorem exec_rightSweepStmt (T : Terrain) (σ₀ : RealRAMState)
    {yTop xR yR : ℝ} {cur : Fin T.m → Option (ℝ × ℝ)}
    (hT : TerrainLoaded T σ₀)
    (hR6 : σ₀.regR 6 = yTop) (hR7 : σ₀.regR 7 = xR) (hR8 : σ₀.regR 8 = yR)
    (hcur : ∀ e : Fin T.m, EdgeIntervalMatches σ₀ e.val (cur e)) :
    ∃ σ' steps, Exec rightSweepStmt σ₀ σ' steps ∧
      (∀ e : Fin T.m, EdgeIntervalMatches σ' e.val
        (intersectRightOpt (cur e) (rightVisUpperBound T xR yR yTop e))) ∧
      (∀ id : Fin 16, id ≠ 9 → σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      σ'.highR 9 ≤ max (σ₀.highR 9) T.m ∧
      (∀ id : Fin 16, id ≠ 9 → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN 9 ≤ max (σ₀.highN 9) T.m ∧
      (∀ r : Fin 32, (r.val < 15 ∨ 20 < r.val) → σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 23 → r ≠ 24 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 160 * T.m + 30 := by
  let S_rt : ℕ → Finset (Fin (T.m + 1)) := fun idx ↦
    Finset.univ.filter fun j : Fin (T.m + 1) ↦ T.m + 1 - idx ≤ j.val ∧ T.xs j < xR
  let slopeOf : Fin (T.m + 1) → ℝ := fun j ↦ (T.ys j - yR) / (xR - T.xs j)
  let s1 := σ₀.writeRegN 13 0
  let s2 := s1.writeRegN 14 1
  let s3 := s2.writeRegR 15 0
  have he1 : Exec (b := false) (.setN 13 (.const 0)) σ₀ s1 2 := .setN _ _ _
  have he2 : Exec (b := false) (.setN 14 (.const 1)) s1 s2 2 := .setN _ _ _
  have he3 : Exec (b := false) (.setR 15 (.const 0)) s2 s3 2 := .setR _ _ _
  let Inv : ℕ → RealRAMState → Prop := fun idx σ ↦
    idx ≤ T.m ∧
    ((σ.regN 13 = 0 ∧ ¬ (S_rt idx).Nonempty) ∨
      (σ.regN 13 = 1 ∧ ∃ hne : (S_rt idx).Nonempty, σ.regR 15 = (S_rt idx).inf' hne slopeOf)) ∧
    ((σ.regN 14 = 1 ∧ ∀ j ∈ S_rt idx, yTop ≤ T.ys j) ∨
      (σ.regN 14 = 0 ∧ ¬ ∀ j ∈ S_rt idx, yTop ≤ T.ys j)) ∧
    (∀ k : Fin T.m, T.m - idx ≤ k.val →
      EdgeIntervalMatches σ k.val
        (intersectRightOpt (cur k) (rightVisUpperBound T xR yR yTop k))) ∧
    (∀ k : Fin T.m, k.val < T.m - idx → EdgeIntervalMatches σ k.val (cur k)) ∧
    (∀ id : Fin 16, id ≠ 9 → σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
    σ.highR 9 ≤ max (σ₀.highR 9) T.m ∧
    (∀ id : Fin 16, id ≠ 9 → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN 9 ≤ max (σ₀.highN 9) T.m ∧
    (∀ r : Fin 32, (r.val < 15 ∨ 20 < r.val) → σ.regR r = σ₀.regR r) ∧
    (∀ r : Fin 32, r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 23 → r ≠ 24 → σ.regN r = σ₀.regN r)
  have hS0 : S_rt 0 = ∅ := by
    ext j; simp only [S_rt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    omega
  have hinit : Inv 0 (s3.writeRegN 12 0) :=
    ⟨Nat.zero_le _, Or.inl ⟨by simp [s3, s2, s1], by simp [hS0]⟩,
      Or.inl ⟨by simp [s3, s2], by simp [hS0]⟩,
      fun k hk ↦ by omega,
      fun k _ ↦ hcur k,
      fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _, fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _,
      fun r hr ↦ by
        have h15 : r ≠ 15 := fun h ↦ by subst h; omega
        simp [s3, s2, s1, h15],
      fun r h12 h13 h14 _ _ ↦ by simp [s3, s2, s1, h12, h13, h14]⟩
  have hloop := exec_forRange (b := false) (r := 12) (lo := .const 0) (hi := .reg 0)
    (body := seqList [
      .setN 24 (.sub (.reg 0) (.reg 12)),
      .setN 23 (.sub (.reg 24) (.const 1)),
      .setR 16 (.load 0 (.reg 24)),
      .setR 17 (.load 1 (.reg 24)),
      Stmt.ifThen (.rlt (.reg 16) (.reg 7)) (seqList [
        .setR 18 (.div (.sub (.reg 17) (.reg 8)) (.sub (.reg 7) (.reg 16))),
        .ite (.neq (.reg 13) (.const 0))
          (seqList [.setN 13 (.const 1), .setR 15 (.reg 18)])
          (Stmt.ifThen (.rlt (.reg 18) (.reg 15)) (.setR 15 (.reg 18))),
        Stmt.ifThen (.rlt (.reg 17) (.reg 6)) (.setN 14 (.const 0))
      ]),
      Stmt.ifThen (.neq (.load 9 (.reg 23)) (.const 1)) (
        .ite (.neq (.reg 13) (.const 0))
          (Stmt.ifThen (.rlt (.reg 7) (.load 9 (.reg 23)))
            (.storeR 9 (.reg 23) (.reg 7)))
          (.ite (.req (.reg 8) (.reg 6))
            (.ite (.neq (.reg 14) (.const 1))
              (Stmt.ifThen (.rlt (.reg 7) (.load 9 (.reg 23)))
                (.storeR 9 (.reg 23) (.reg 7)))
              (.storeN 9 (.reg 23) (.const 0)))
            (.ite (.rlt (.const 0) (.reg 15))
              (seqList [
                .setR 19 (.sub (.reg 7) (.div (.sub (.reg 6) (.reg 8)) (.reg 15))),
                .ite (.rle (.reg 7) (.reg 19))
                  (.setR 20 (.reg 7)) (.setR 20 (.reg 19)),
                Stmt.ifThen (.rlt (.reg 20) (.load 9 (.reg 23)))
                  (.storeR 9 (.reg 23) (.reg 20))
              ])
              (.storeN 9 (.reg 23) (.const 0))))
      )
    ]) Inv 145 s3 (by simp [evalN]) (by simp [evalN]) hinit
    (fun idx σ _ hidx_lt h12 _ hI ↦ by
      rcases hI with ⟨_, hseen, hall, hprev, hrem, hAR, hH9, hAN, hHN9, hRR, hRN⟩
      have hidx_m : idx < T.m := by
        have : evalN (.reg 0) s3 = T.m := by simp [evalN, s3, s2, s1, hT.1]
        omega
      set v : ℕ := T.m - idx
      set e : ℕ := v - 1
      let eF : Fin T.m := ⟨e, by omega⟩
      let vF : Fin (T.m + 1) := ⟨v, by omega⟩
      have hv_eq : eF.val + 1 = vF.val := by simp [eF, vF, e, v]; omega
      have h0σ : σ.regN 0 = T.m := by
        rw [hRN 0 (by decide) (by decide) (by decide) (by decide) (by decide), hT.1]
      have hA0 : σ.arrR 0 = σ₀.arrR 0 := (hAR 0 (by decide)).1
      have hA1 : σ.arrR 1 = σ₀.arrR 1 := (hAR 1 (by decide)).1
      have hR6σ : σ.regR 6 = yTop := by rw [hRR 6 (by decide), hR6]
      have hR7σ : σ.regR 7 = xR := by rw [hRR 7 (by decide), hR7]
      have hR8σ : σ.regR 8 = yR := by rw [hRR 8 (by decide), hR8]
      have hS_eq : S_rt (idx + 1) = Finset.univ.filter
          (fun j : Fin (T.m + 1) ↦ T.xs ⟨eF.val + 1, by omega⟩ ≤ T.xs j ∧ T.xs j < xR) := by
        ext j
        simp only [S_rt, Finset.mem_filter, Finset.mem_univ, true_and]
        have hle : T.xs ⟨eF.val + 1, by omega⟩ ≤ T.xs j ↔ (⟨eF.val + 1, by omega⟩ : Fin _) ≤ j :=
          T.hxs.le_iff_le
        rw [hle, Fin.le_def]
        exact and_congr_left fun _ ↦ by simp only [eF, e, v]; omega
      let τ0a := σ.writeRegN 24 v
      let τ0 := τ0a.writeRegN 23 e
      let τ1 := τ0.writeRegR 16 (T.xs vF)
      let τ2 := τ1.writeRegR 17 (T.ys vF)
      have he_0a : Exec (b := false) (.setN 24 (.sub (.reg 0) (.reg 12))) σ τ0a 4 := by
        have h := Exec.setN (b := false) 24 (.sub (.reg 0) (.reg 12)) σ
        have hv' : evalN (.sub (.reg 0) (.reg 12)) σ = v := by simp [evalN, h0σ, h12, v]
        rwa [hv'] at h
      have he_0b : Exec (b := false) (.setN 23 (.sub (.reg 24) (.const 1))) τ0a τ0 4 := by
        have h := Exec.setN (b := false) 23 (.sub (.reg 24) (.const 1)) τ0a
        have hv' : evalN (.sub (.reg 24) (.const 1)) τ0a = e := by simp [evalN, τ0a, e]
        rwa [hv'] at h
      have he_1 : Exec (b := false) (.setR 16 (.load 0 (.reg 24))) τ0 τ1 3 := by
        have h := Exec.setR (b := false) 16 (.load 0 (.reg 24)) τ0
        have hv' : evalR (.load 0 (.reg 24)) τ0 = T.xs vF := by
          simp [evalR, evalN, τ0, τ0a, hA0, hT.2.1 vF, vF]
        rwa [hv'] at h
      have he_2 : Exec (b := false) (.setR 17 (.load 1 (.reg 24))) τ1 τ2 3 := by
        have h := Exec.setR (b := false) 17 (.load 1 (.reg 24)) τ1
        have hv' : evalR (.load 1 (.reg 24)) τ1 = T.ys vF := by
          simp [evalR, evalN, τ1, τ0, τ0a, hA1, hT.2.2 vF, vF]
        rwa [hv'] at h
      -- Part A: incorporate vertex `vF` into `(regN 13, regN 14, regR 15)` matching `S_rt (idx +
      -- 1)`.
      have hPartA : ∃ τ3 tA, Exec (b := false)
          (Stmt.ifThen (.rlt (.reg 16) (.reg 7)) (seqList [
            .setR 18 (.div (.sub (.reg 17) (.reg 8)) (.sub (.reg 7) (.reg 16))),
            .ite (.neq (.reg 13) (.const 0))
              (seqList [.setN 13 (.const 1), .setR 15 (.reg 18)])
              (Stmt.ifThen (.rlt (.reg 18) (.reg 15)) (.setR 15 (.reg 18))),
            Stmt.ifThen (.rlt (.reg 17) (.reg 6)) (.setN 14 (.const 0))
          ])) τ2 τ3 tA ∧
          ((τ3.regN 13 = 0 ∧ ¬ (S_rt (idx + 1)).Nonempty) ∨
            (τ3.regN 13 = 1 ∧ ∃ hne : (S_rt (idx + 1)).Nonempty,
              τ3.regR 15 = (S_rt (idx + 1)).inf' hne slopeOf)) ∧
          ((τ3.regN 14 = 1 ∧ ∀ j ∈ S_rt (idx + 1), yTop ≤ T.ys j) ∨
            (τ3.regN 14 = 0 ∧ ¬ ∀ j ∈ S_rt (idx + 1), yTop ≤ T.ys j)) ∧
          τ3.arrR = σ.arrR ∧ τ3.highR = σ.highR ∧ τ3.arrN = σ.arrN ∧ τ3.highN = σ.highN ∧
          (∀ r : Fin 32, (r.val < 15 ∨ 20 < r.val) → τ3.regR r = σ.regR r) ∧
          (∀ r : Fin 32, r ≠ 13 → r ≠ 14 → r ≠ 23 → r ≠ 24 → τ3.regN r = σ.regN r) ∧
          τ3.regN 23 = e ∧ tA ≤ 45 := by
        have hcb_rlt : costB (.rlt (.reg 16) (.reg 7)) = 3 := rfl
        by_cases hv_in : T.xs vF < xR
        · have hS_ins : S_rt (idx + 1) = insert vF (S_rt idx) := by
            ext j; simp only [S_rt, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hge, hx⟩
              by_cases hj : j.val = v
              · exact Or.inl (Fin.ext hj)
              · exact Or.inr ⟨by omega, hx⟩
            · rintro (rfl | ⟨hge, hx⟩)
              · exact ⟨by simp [vF, v], hv_in⟩
              · exact ⟨by omega, hx⟩
          have hct : evalB (.rlt (.reg 16) (.reg 7)) τ2 = true := by
            simp [evalR, τ2, τ1, τ0, τ0a, hR7σ, hv_in]
          let τ2a := τ2.writeRegR 18 (slopeOf vF)
          have he_sl : Exec (b := false)
              (.setR 18 (.div (.sub (.reg 17) (.reg 8)) (.sub (.reg 7) (.reg 16)))) τ2 τ2a 8 := by
            have h := Exec.setR (b := false) 18
              (.div (.sub (.reg 17) (.reg 8)) (.sub (.reg 7) (.reg 16))) τ2
            have hv' : evalR (.div (.sub (.reg 17) (.reg 8)) (.sub (.reg 7) (.reg 16))) τ2 =
                slopeOf vF := by simp [evalR, τ2, τ1, τ0, τ0a, hR7σ, hR8σ, slopeOf]
            rwa [hv'] at h
          have hne_s : (S_rt (idx + 1)).Nonempty := ⟨vF, by rw [hS_ins]; simp⟩
          have hupd_m : ∃ τ2b t_m, Exec (b := false)
              (.ite (.neq (.reg 13) (.const 0))
                (seqList [.setN 13 (.const 1), .setR 15 (.reg 18)])
                (Stmt.ifThen (.rlt (.reg 18) (.reg 15)) (.setR 15 (.reg 18)))) τ2a τ2b t_m ∧
              τ2b.regN 13 = 1 ∧ τ2b.regR 15 = (S_rt (idx + 1)).inf' hne_s slopeOf ∧
              τ2b.arrR = σ.arrR ∧ τ2b.highR = σ.highR ∧ τ2b.arrN = σ.arrN ∧ τ2b.highN = σ.highN ∧
              τ2b.regR 6 = yTop ∧ τ2b.regR 17 = T.ys vF ∧ τ2b.regN 14 = σ.regN 14 ∧
              τ2b.regN 23 = e ∧
              (∀ r : Fin 32, (r.val < 15 ∨ 20 < r.val) → τ2b.regR r = σ.regR r) ∧
              (∀ r : Fin 32, r ≠ 13 → r ≠ 23 → r ≠ 24 → τ2b.regN r = σ.regN r) ∧ t_m ≤ 16 := by
            have hcb13 : costB (.neq (.reg 13) (.const 0)) = 3 := rfl
            rcases hseen with ⟨h13_0, hSne⟩ | ⟨h13_1, hne_old, hm_old⟩
            · have hct13 : evalB (.neq (.reg 13) (.const 0)) τ2a = true := by
                simp [evalN, τ2a, τ2, τ1, τ0, τ0a, h13_0]
              have hS_emp : S_rt idx = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
              have hinf : (S_rt (idx + 1)).inf' hne_s slopeOf = slopeOf vF := by
                simp [hS_ins, hS_emp]
              let τ2b1 := τ2a.writeRegN 13 1
              let τ2b := τ2b1.writeRegR 15 (slopeOf vF)
              have h1 : Exec (b := false) (.setN 13 (.const 1)) τ2a τ2b1 2 := .setN _ _ _
              have h2 : Exec (b := false) (.setR 15 (.reg 18)) τ2b1 τ2b 2 := by
                have h := Exec.setR (b := false) 15 (.reg 18) τ2b1
                have hv' : evalR (.reg 18) τ2b1 = slopeOf vF := by simp [evalR, τ2b1, τ2a]
                rwa [hv'] at h
              refine ⟨τ2b, _, .iteTrue hct13 (.seq h1 h2), by simp [τ2b, τ2b1],
                by simp [τ2b, hinf], rfl, rfl, rfl, rfl,
                by simp [τ2b, τ2b1, τ2a, τ2, τ1, τ0, τ0a, hR6σ], by simp [τ2b, τ2b1, τ2a, τ2],
                by simp [τ2b, τ2b1, τ2a, τ2, τ1, τ0, τ0a], by simp [τ2b, τ2b1, τ2a, τ2, τ1, τ0],
                fun r hr ↦ by
                  have h15 : r ≠ 15 := fun h ↦ by subst h; omega
                  have h16 : r ≠ 16 := fun h ↦ by subst h; omega
                  have h17 : r ≠ 17 := fun h ↦ by subst h; omega
                  have h18 : r ≠ 18 := fun h ↦ by subst h; omega
                  simp [τ2b, τ2b1, τ2a, τ2, τ1, τ0, τ0a, h15, h16, h17, h18],
                fun r h13 h23 h24 ↦ by simp [τ2b, τ2b1, τ2a, τ2, τ1, τ0, τ0a, h13, h23, h24],
                by rw [hcb13]; omega⟩
            · have hcf13 : evalB (.neq (.reg 13) (.const 0)) τ2a = false := by
                simp [evalN, τ2a, τ2, τ1, τ0, τ0a, h13_1]
              have hinf : (S_rt (idx + 1)).inf' hne_s slopeOf =
                  min (slopeOf vF) ((S_rt idx).inf' hne_old slopeOf) := by
                have h1 := Finset.inf'_insert hne_old (b := vF) (f := slopeOf)
                simpa [hS_ins] using h1
              have hcb_lt : costB (.rlt (.reg 18) (.reg 15)) = 3 := rfl
              by_cases hlt : slopeOf vF < σ.regR 15
              · have hct_lt : evalB (.rlt (.reg 18) (.reg 15)) τ2a = true := by
                  simp [evalR, τ2a, τ2, τ1, τ0, τ0a, hlt]
                let τ2b := τ2a.writeRegR 15 (slopeOf vF)
                have h2 : Exec (b := false) (.setR 15 (.reg 18)) τ2a τ2b 2 := by
                  have h := Exec.setR (b := false) 15 (.reg 18) τ2a
                  have hv' : evalR (.reg 18) τ2a = slopeOf vF := by simp [evalR, τ2a]
                  rwa [hv'] at h
                refine ⟨τ2b, _, .iteFalse hcf13 (.iteTrue hct_lt h2),
                  by simp [τ2b, τ2a, τ2, τ1, τ0, τ0a, h13_1],
                  by rw [hinf, ← hm_old, min_eq_left hlt.le]; simp [τ2b],
                  rfl, rfl, rfl, rfl,
                  by simp [τ2b, τ2a, τ2, τ1, τ0, τ0a, hR6σ], by simp [τ2b, τ2a, τ2],
                  by simp [τ2b, τ2a, τ2, τ1, τ0, τ0a], by simp [τ2b, τ2a, τ2, τ1, τ0],
                  fun r hr ↦ by
                    have h15 : r ≠ 15 := fun h ↦ by subst h; omega
                    have h16 : r ≠ 16 := fun h ↦ by subst h; omega
                    have h17 : r ≠ 17 := fun h ↦ by subst h; omega
                    have h18 : r ≠ 18 := fun h ↦ by subst h; omega
                    simp [τ2b, τ2a, τ2, τ1, τ0, τ0a, h15, h16, h17, h18],
                  fun r _ h23 h24 ↦ by simp [τ2b, τ2a, τ2, τ1, τ0, τ0a, h23, h24],
                  by rw [hcb13, hcb_lt]; omega⟩
              · have hcf_lt : evalB (.rlt (.reg 18) (.reg 15)) τ2a = false := by
                  simp [evalR, τ2a, τ2, τ1, τ0, τ0a, hlt]
                refine ⟨τ2a, _, .iteFalse hcf13 (.iteFalse hcf_lt (.skip _)),
                  by simp [τ2a, τ2, τ1, τ0, τ0a, h13_1],
                  by rw [hinf, ← hm_old, min_eq_right (le_of_not_gt hlt)]; simp [τ2a, τ2, τ1, τ0,
                    τ0a],
                  rfl, rfl, rfl, rfl,
                  by simp [τ2a, τ2, τ1, τ0, τ0a, hR6σ], by simp [τ2a, τ2],
                  by simp [τ2a, τ2, τ1, τ0, τ0a], by simp [τ2a, τ2, τ1, τ0],
                  fun r hr ↦ by
                    have h16 : r ≠ 16 := fun h ↦ by subst h; omega
                    have h17 : r ≠ 17 := fun h ↦ by subst h; omega
                    have h18 : r ≠ 18 := fun h ↦ by subst h; omega
                    simp [τ2a, τ2, τ1, τ0, τ0a, h16, h17, h18],
                  fun r _ h23 h24 ↦ by simp [τ2a, τ2, τ1, τ0, τ0a, h23, h24],
                  by rw [hcb13, hcb_lt]; omega⟩
          obtain ⟨τ2b, t_m, he_m', h13b, h15b, hARb, hHRb, hANb, hHNb, hR6b, hR17b, h14b, h23b,
            hRRb, hRNb, ht_m⟩ := hupd_m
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
              fun r h13 h14 h23 h24 ↦ by simp [τ3, h14, hRNb r h13 h23 h24],
              by simp [τ3, h23b], by rw [hcb_rlt, hcb_y]; omega⟩
          · have hcf_y : evalB (.rlt (.reg 17) (.reg 6)) τ2b = false := by
              simp [evalR, hR17b, hR6b, hvy]
            have hvy_ge : yTop ≤ T.ys vF := le_of_not_gt hvy
            refine ⟨τ2b, _, .iteTrue hct (.seq he_sl (.seq he_m' (.iteFalse hcf_y (.skip _)))),
              Or.inr ⟨h13b, hne_s, h15b⟩, ?_, hARb, hHRb, hANb, hHNb, hRRb,
              fun r h13 _ h23 h24 ↦ hRNb r h13 h23 h24, h23b, by rw [hcb_rlt, hcb_y]; omega⟩
            rcases hall with ⟨h14_1, h_all⟩ | ⟨h14_0, h_not⟩
            · left; refine ⟨by rw [h14b, h14_1], fun j hj ↦ ?_⟩
              rw [hS_ins, Finset.mem_insert] at hj
              rcases hj with rfl | hj'
              · exact hvy_ge
              · exact h_all j hj'
            · right; refine ⟨by rw [h14b, h14_0], fun h_all' ↦ h_not fun j hj ↦
                h_all' j (by rw [hS_ins]; exact Finset.mem_insert_of_mem hj)⟩
        · have hS_same : S_rt (idx + 1) = S_rt idx := by
            ext j; simp only [S_rt, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hge, hx⟩
              by_cases hj : j.val = v
              · have : j = vF := Fin.ext hj; subst this; exact (hv_in hx).elim
              · exact ⟨by omega, hx⟩
            · rintro ⟨hge, hx⟩; exact ⟨by omega, hx⟩
          have hcf : evalB (.rlt (.reg 16) (.reg 7)) τ2 = false := by
            simp [evalR, τ2, τ1, τ0, τ0a, hR7σ, hv_in]
          refine ⟨τ2, _, .iteFalse hcf (.skip _),
            by simpa [τ2, τ1, τ0, τ0a, hS_same] using hseen,
            by simpa [τ2, τ1, τ0, τ0a, hS_same] using hall,
            rfl, rfl, rfl, rfl,
            fun r hr ↦ by
              have h16 : r ≠ 16 := fun h ↦ by subst h; omega
              have h17 : r ≠ 17 := fun h ↦ by subst h; omega
              simp [τ2, τ1, τ0, τ0a, h16, h17],
            fun r _ _ h23 h24 ↦ by simp [τ2, τ1, τ0, τ0a, h23, h24],
            by simp [τ2, τ1, τ0], by rw [hcb_rlt]; omega⟩
      obtain ⟨τ3, tA, he_A, hseen3, hall3, hAR3, hHR3, hAN3, hHN3, hRR3, hRN3, h23_3, htA⟩ := hPartA
      -- Part B: tighten edge `eF` using `(τ3.regN 13, τ3.regN 14, τ3.regR 15)`.
      have hPartB : ∃ τ4 tB, Exec (b := false)
          (Stmt.ifThen (.neq (.load 9 (.reg 23)) (.const 1)) (
            .ite (.neq (.reg 13) (.const 0))
              (Stmt.ifThen (.rlt (.reg 7) (.load 9 (.reg 23)))
                (.storeR 9 (.reg 23) (.reg 7)))
              (.ite (.req (.reg 8) (.reg 6))
                (.ite (.neq (.reg 14) (.const 1))
                  (Stmt.ifThen (.rlt (.reg 7) (.load 9 (.reg 23)))
                    (.storeR 9 (.reg 23) (.reg 7)))
                  (.storeN 9 (.reg 23) (.const 0)))
                (.ite (.rlt (.const 0) (.reg 15))
                  (seqList [
                    .setR 19 (.sub (.reg 7) (.div (.sub (.reg 6) (.reg 8)) (.reg 15))),
                    .ite (.rle (.reg 7) (.reg 19))
                      (.setR 20 (.reg 7)) (.setR 20 (.reg 19)),
                    Stmt.ifThen (.rlt (.reg 20) (.load 9 (.reg 23)))
                      (.storeR 9 (.reg 23) (.reg 20))
                  ])
                  (.storeN 9 (.reg 23) (.const 0))))
          )) τ3 τ4 tB ∧
          EdgeIntervalMatches τ4 e
            (intersectRightOpt (cur eF) (rightVisUpperBound T xR yR yTop eF)) ∧
          (∀ j ≠ e, τ4.arrR 9 j = τ3.arrR 9 j ∧ τ4.arrN 9 j = τ3.arrN 9 j) ∧
          (∀ id : Fin 16, id ≠ 9 → τ4.arrR id = τ3.arrR id ∧ τ4.highR id = τ3.highR id) ∧
          τ4.highR 9 ≤ max (τ3.highR 9) T.m ∧
          (∀ id : Fin 16, id ≠ 9 → τ4.arrN id = τ3.arrN id ∧ τ4.highN id = τ3.highN id) ∧
          τ4.highN 9 ≤ max (τ3.highN 9) T.m ∧
          (∀ r : Fin 32, (r.val < 19 ∨ 20 < r.val) → τ4.regR r = τ3.regR r) ∧
          τ4.regN = τ3.regN ∧ tB ≤ 75 := by
        have hR6_3 : τ3.regR 6 = yTop := by rw [hRR3 6 (by decide), hR6σ]
        have hR7_3 : τ3.regR 7 = xR := by rw [hRR3 7 (by decide), hR7σ]
        have hR8_3 : τ3.regR 8 = yR := by rw [hRR3 8 (by decide), hR8σ]
        have hcur_e : EdgeIntervalMatches τ3 e (cur eF) := by
          have := hrem eF (by dsimp only [eF, e, v]; omega)
          cases hc : cur eF with
          | none => rw [hc] at this; simpa [hAN3] using this
          | some p =>
            rcases p with ⟨lo, hi⟩
            rw [hc] at this; simpa [edgeIntervalMatches_some, hAN3, hAR3] using this
        have hcb_v : costB (.neq (.load 9 (.reg 23)) (.const 1)) = 4 := rfl
        have hcb_13 : costB (.neq (.reg 13) (.const 0)) = 3 := rfl
        have hcb_eq : costB (.req (.reg 8) (.reg 6)) = 7 := rfl
        have hcb_14 : costB (.neq (.reg 14) (.const 1)) = 3 := rfl
        have hcb_pos : costB (.rlt (.const 0) (.reg 15)) = 3 := rfl
        have hcb_le : costB (.rle (.reg 7) (.reg 19)) = 3 := rfl
        have htight : ∀ (ρ : RealRAMState) (rr : Fin 32) (lo hi val : ℝ),
            ρ.regN 23 = e → ρ.arrN 9 e = 1 → ρ.arrR 8 e = lo → ρ.arrR 9 e = hi →
            ρ.regR rr = val →
            ∃ ρ' dt, Exec (b := false)
              (Stmt.ifThen (.rlt (.reg rr) (.load 9 (.reg 23))) (.storeR 9 (.reg 23) (.reg rr)))
              ρ ρ' dt ∧
              EdgeIntervalMatches ρ' e (some (lo, min hi val)) ∧
              (∀ j ≠ e, ρ'.arrR 9 j = ρ.arrR 9 j ∧ ρ'.arrN 9 j = ρ.arrN 9 j) ∧
              (∀ id : Fin 16, id ≠ 9 → ρ'.arrR id = ρ.arrR id ∧ ρ'.highR id = ρ.highR id) ∧
              ρ'.highR 9 ≤ max (ρ.highR 9) T.m ∧
              ρ'.arrN = ρ.arrN ∧ ρ'.highN = ρ.highN ∧ ρ'.regR = ρ.regR ∧ ρ'.regN = ρ.regN ∧
              dt ≤ 12 := by
          intro ρ rr lo hi val h23ρ h9ρ h8ρ h9rρ hrrρ
          have hcb_t : costB (.rlt (.reg rr) (.load 9 (.reg 23))) = 4 := rfl
          by_cases hlt : val < hi
          · have hct : evalB (.rlt (.reg rr) (.load 9 (.reg 23))) ρ = true := by
              simp [evalR, evalN, h23ρ, h9rρ, hrrρ, hlt]
            let ρ' := ρ.writeArrR 9 e val
            have hs : Exec (b := false) (.storeR 9 (.reg 23) (.reg rr)) ρ ρ' 3 := by
              have h := Exec.storeR (b := false) 9 (.reg 23) (.reg rr) ρ
              have h1 : evalN (.reg 23) ρ = e := h23ρ
              have h2 : evalR (.reg rr) ρ = val := hrrρ
              rwa [h1, h2] at h
            refine ⟨ρ', _, .iteTrue hct hs,
              ⟨h9ρ, by simp [ρ', h8ρ], by simp [ρ', min_eq_right hlt.le]⟩,
              fun j hj ↦ ⟨by simp [ρ', hj], rfl⟩,
              fun id hid ↦ ⟨by simp [ρ', hid], by simp [ρ', hid]⟩,
              by simp [ρ']; omega, rfl, rfl, rfl, rfl, by rw [hcb_t]; omega⟩
          · have hcf : evalB (.rlt (.reg rr) (.load 9 (.reg 23))) ρ = false := by
              simp [evalR, evalN, h23ρ, h9rρ, hrrρ, hlt]
            refine ⟨ρ, _, .iteFalse hcf (.skip _),
              ⟨h9ρ, h8ρ, by rw [h9rρ, min_eq_left (le_of_not_gt hlt)]⟩,
              fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _,
              rfl, rfl, rfl, rfl, by rw [hcb_t]; omega⟩
        cases hc : cur eF with
        | none =>
          rw [hc] at hcur_e
          have h0 : τ3.arrN 9 e = 0 := hcur_e
          have hcf : evalB (.neq (.load 9 (.reg 23)) (.const 1)) τ3 = false := by
            simp [evalN, h23_3, h0]
          exact ⟨τ3, _, .iteFalse hcf (.skip _), by simp [h0],
            fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _,
            fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _, fun _ _ ↦ rfl, rfl, by rw [hcb_v]; omega⟩
        | some p =>
          rcases p with ⟨lo, hi⟩
          rw [hc] at hcur_e
          rcases hcur_e with ⟨h9_1, h8_lo, h9_hi⟩
          have hct_v : evalB (.neq (.load 9 (.reg 23)) (.const 1)) τ3 = true := by
            simp [evalN, h23_3, h9_1]
          rcases hseen3 with ⟨h13_0, hSne⟩ | ⟨h13_1, hne_s, hm_eq⟩
          · have hct_13 : evalB (.neq (.reg 13) (.const 0)) τ3 = true := by
              simp [evalN, h13_0]
            have hrb : rightVisUpperBound T xR yR yTop eF = some xR := by
              rw [rightVisUpperBound_eq_formula]
              have hSne' : ¬ (Finset.univ.filter fun j : Fin (T.m + 1) ↦
                  T.xs ⟨eF.val + 1, by omega⟩ ≤ T.xs j ∧ T.xs j < xR).Nonempty := hS_eq ▸ hSne
              simp only [hSne', ↓reduceDIte]
            obtain ⟨τ4, dt, he_t, hM4, hoth, hAR4, hH9_4, hAN4, hHN4, hRR4, hRN4, hdt⟩ :=
              htight τ3 7 lo hi xR h23_3 h9_1 h8_lo h9_hi hR7_3
            exact ⟨τ4, _, .iteTrue hct_v (.iteTrue hct_13 he_t),
              by rw [hrb]; exact hM4, hoth, hAR4, hH9_4,
              fun id _ ↦ by rw [hAN4, hHN4]; exact ⟨rfl, rfl⟩, by rw [hHN4]; exact le_max_left _ _,
              fun r _ ↦ by rw [hRR4], hRN4, by rw [hcb_v, hcb_13]; omega⟩
          · have hcf_13 : evalB (.neq (.reg 13) (.const 0)) τ3 = false := by
              simp [evalN, h13_1]
            have hne_rb : (Finset.univ.filter fun j : Fin (T.m + 1) ↦
                T.xs ⟨eF.val + 1, by omega⟩ ≤ T.xs j ∧ T.xs j < xR).Nonempty := hS_eq ▸ hne_s
            by_cases hy_eq : yR = yTop
            · have hct_eq : evalB (.req (.reg 8) (.reg 6)) τ3 = true := by
                simp [evalR, hR8_3, hR6_3, hy_eq]
              rcases hall3 with ⟨h14_1, h_all⟩ | ⟨h14_0, h_not⟩
              · have hct_14 : evalB (.neq (.reg 14) (.const 1)) τ3 = true := by
                  simp [evalN, h14_1]
                have hrb : rightVisUpperBound T xR yR yTop eF = some xR := by
                  rw [rightVisUpperBound_eq_formula]
                  have h_all' : ∀ j ∈ Finset.univ.filter (fun j : Fin (T.m + 1) ↦
                      T.xs ⟨eF.val + 1, by omega⟩ ≤ T.xs j ∧ T.xs j < xR), yTop ≤ T.ys j :=
                    hS_eq ▸ h_all
                  simp only [hne_rb, ↓reduceDIte, hy_eq, ↓reduceIte]
                  exact ite_eq_left h_all'
                obtain ⟨τ4, dt, he_t, hM4, hoth, hAR4, hH9_4, hAN4, hHN4, hRR4, hRN4, hdt⟩ :=
                  htight τ3 7 lo hi xR h23_3 h9_1 h8_lo h9_hi hR7_3
                exact ⟨τ4, _, .iteTrue hct_v (.iteFalse hcf_13 (.iteTrue hct_eq
                    (.iteTrue hct_14 he_t))),
                  by rw [hrb]; exact hM4, hoth, hAR4, hH9_4,
                  fun id _ ↦ by rw [hAN4, hHN4]; exact ⟨rfl, rfl⟩,
                  by rw [hHN4]; exact le_max_left _ _,
                  fun r _ ↦ by rw [hRR4], hRN4,
                  by rw [hcb_v, hcb_13, hcb_eq, hcb_14]; omega⟩
              · have hcf_14 : evalB (.neq (.reg 14) (.const 1)) τ3 = false := by
                  simp [evalN, h14_0]
                have hrb : rightVisUpperBound T xR yR yTop eF = none := by
                  rw [rightVisUpperBound_eq_formula]
                  have h_not' : ¬ ∀ j ∈ Finset.univ.filter (fun j : Fin (T.m + 1) ↦
                      T.xs ⟨eF.val + 1, by omega⟩ ≤ T.xs j ∧ T.xs j < xR), yTop ≤ T.ys j :=
                    hS_eq ▸ h_not
                  simp only [hne_rb, ↓reduceDIte, hy_eq, ↓reduceIte, h_not']
                let τ4 := τ3.writeArrN 9 e 0
                have hst : Exec (b := false) (.storeN 9 (.reg 23) (.const 0)) τ3 τ4 3 := by
                  have h := Exec.storeN (b := false) 9 (.reg 23) (.const 0) τ3
                  have h1 : evalN (.reg 23) τ3 = e := h23_3
                  rwa [h1] at h
                exact ⟨τ4, _, .iteTrue hct_v (.iteFalse hcf_13 (.iteTrue hct_eq
                    (.iteFalse hcf_14 hst))),
                  by rw [hrb]; simp [τ4],
                  fun j hj ↦ ⟨rfl, by simp [τ4, hj]⟩,
                  fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _,
                  fun id hid ↦ ⟨by simp [τ4, hid], by simp [τ4, hid]⟩, by simp [τ4]; omega,
                  fun _ _ ↦ rfl, rfl, by rw [hcb_v, hcb_13, hcb_eq, hcb_14]; omega⟩
            · have hcf_eq : evalB (.req (.reg 8) (.reg 6)) τ3 = false := by
                simp [evalR, hR8_3, hR6_3, hy_eq]
              have hm_rb : (Finset.univ.filter fun j : Fin (T.m + 1) ↦
                  T.xs ⟨eF.val + 1, by omega⟩ ≤ T.xs j ∧ T.xs j < xR).inf' hne_rb slopeOf =
                  τ3.regR 15 := by
                rw [hm_eq]; congr 1; exact hS_eq.symm
              by_cases hm_pos : 0 < τ3.regR 15
              · have hct_pos : evalB (.rlt (.const 0) (.reg 15)) τ3 = true := by
                  simp [evalR, hm_pos]
                set cand := xR - (yTop - yR) / τ3.regR 15
                set bHi := min xR cand
                have hrb : rightVisUpperBound T xR yR yTop eF = some bHi := by
                  rw [rightVisUpperBound_eq_formula]
                  simp only [hne_rb, ↓reduceDIte, hy_eq, ↓reduceIte]
                  change (if 0 < (Finset.univ.filter fun j : Fin (T.m + 1) ↦
                      T.xs ⟨eF.val + 1, by omega⟩ ≤ T.xs j ∧ T.xs j < xR).inf' hne_rb slopeOf
                    then _ else _) = _
                  rw [hm_rb]; simp [hm_pos, bHi, cand]
                let τ3a := τ3.writeRegR 19 cand
                have he_19 : Exec (b := false)
                    (.setR 19 (.sub (.reg 7) (.div (.sub (.reg 6) (.reg 8)) (.reg 15))))
                    τ3 τ3a 8 := by
                  have h := Exec.setR (b := false) 19
                    (.sub (.reg 7) (.div (.sub (.reg 6) (.reg 8)) (.reg 15))) τ3
                  have hv' : evalR (.sub (.reg 7) (.div (.sub (.reg 6) (.reg 8)) (.reg 15))) τ3 =
                      cand := by simp [evalR, hR6_3, hR7_3, hR8_3, cand]
                  rwa [hv'] at h
                let τ3b := τ3a.writeRegR 20 bHi
                have he_20 : ∃ t20, Exec (b := false)
                    (.ite (.rle (.reg 7) (.reg 19)) (.setR 20 (.reg 7)) (.setR 20 (.reg 19)))
                    τ3a τ3b t20 ∧ t20 ≤ 8 := by
                  have hcr7 : costR (.reg 7) = 1 := rfl
                  have hcr19 : costR (.reg 19) = 1 := rfl
                  by_cases hle : xR ≤ cand
                  · have hct_le : evalB (.rle (.reg 7) (.reg 19)) τ3a = true := by
                      simp [evalR, τ3a, hR7_3, hle]
                    have h := Exec.setR (b := false) 20 (.reg 7) τ3a
                    have hv' : evalR (.reg 7) τ3a = bHi := by
                      simp [evalR, τ3a, hR7_3, bHi, min_eq_left hle]
                    rw [hv'] at h
                    exact ⟨_, .iteTrue hct_le h, by rw [hcb_le, hcr7]; omega⟩
                  · have hcf_le : evalB (.rle (.reg 7) (.reg 19)) τ3a = false := by
                      simp [evalR, τ3a, hR7_3, hle]
                    have h := Exec.setR (b := false) 20 (.reg 19) τ3a
                    have hv' : evalR (.reg 19) τ3a = bHi := by
                      simp [evalR, τ3a, bHi, min_eq_right (le_of_not_ge hle)]
                    rw [hv'] at h
                    exact ⟨_, .iteFalse hcf_le h, by rw [hcb_le, hcr19]; omega⟩
                obtain ⟨t20, he_20', ht20⟩ := he_20
                obtain ⟨τ4, dt, he_t, hM4, hoth, hAR4, hH9_4, hAN4, hHN4, hRR4, hRN4, hdt⟩ :=
                  htight τ3b 20 lo hi bHi h23_3 h9_1 h8_lo h9_hi (by simp [τ3b])
                exact ⟨τ4, _, .iteTrue hct_v (.iteFalse hcf_13 (.iteFalse hcf_eq
                    (.iteTrue hct_pos (.seq he_19 (.seq he_20' he_t))))),
                  by rw [hrb]; exact hM4, hoth, hAR4, hH9_4,
                  fun id _ ↦ by rw [hAN4, hHN4]; exact ⟨rfl, rfl⟩,
                  by rw [hHN4]; exact le_max_left _ _,
                  fun r hr ↦ by
                    have h19 : r ≠ 19 := fun h ↦ by subst h; omega
                    have h20 : r ≠ 20 := fun h ↦ by subst h; omega
                    rw [hRR4]; simp [τ3b, τ3a, h19, h20],
                  hRN4, by rw [hcb_v, hcb_13, hcb_eq, hcb_pos]; omega⟩
              · have hcf_pos : evalB (.rlt (.const 0) (.reg 15)) τ3 = false := by
                  simp [evalR, hm_pos]
                have hrb : rightVisUpperBound T xR yR yTop eF = none := by
                  rw [rightVisUpperBound_eq_formula]
                  simp only [hne_rb, ↓reduceDIte, hy_eq, ↓reduceIte]
                  change (if 0 < (Finset.univ.filter fun j : Fin (T.m + 1) ↦
                      T.xs ⟨eF.val + 1, by omega⟩ ≤ T.xs j ∧ T.xs j < xR).inf' hne_rb slopeOf
                    then _ else _) = _
                  rw [hm_rb]; simp [hm_pos]
                let τ4 := τ3.writeArrN 9 e 0
                have hst : Exec (b := false) (.storeN 9 (.reg 23) (.const 0)) τ3 τ4 3 := by
                  have h := Exec.storeN (b := false) 9 (.reg 23) (.const 0) τ3
                  have h1 : evalN (.reg 23) τ3 = e := h23_3
                  rwa [h1] at h
                exact ⟨τ4, _, .iteTrue hct_v (.iteFalse hcf_13 (.iteFalse hcf_eq
                    (.iteFalse hcf_pos hst))),
                  by rw [hrb]; simp [τ4],
                  fun j hj ↦ ⟨rfl, by simp [τ4, hj]⟩,
                  fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _,
                  fun id hid ↦ ⟨by simp [τ4, hid], by simp [τ4, hid]⟩, by simp [τ4]; omega,
                  fun _ _ ↦ rfl, rfl, by rw [hcb_v, hcb_13, hcb_eq, hcb_pos]; omega⟩
      obtain ⟨τ4, tB, he_B, hM4, hoth4, hAR4, hH9_4, hAN4, hHN9_4, hRR4, hRN4, htB⟩ := hPartB
      have h0_s3 : s3.regN 0 = T.m := by simp [s3, s2, s1, hT.1]
      have h0_τ4 : τ4.regN 0 = T.m := by
        rw [hRN4, hRN3 0 (by decide) (by decide) (by decide) (by decide), h0σ]
      refine ⟨τ4, _, .seq he_0a (.seq he_0b (.seq he_1 (.seq he_2 (.seq he_A he_B)))), by omega,
        by rw [hRN4, hRN3 12 (by decide) (by decide) (by decide) (by decide), h12],
        by simp [evalN, h0_τ4, h0_s3], by simp [evalN, h0_τ4, h0_s3],
        ⟨by omega,
          by simpa [hRN4, hRR4 15 (by decide)] using hseen3,
          by simpa [hRN4] using hall3,
          fun k hk ↦ ?_, fun k hk ↦ ?_,
          fun id hid ↦ by
            rw [RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_highR,
              (hAR4 id hid).1, (hAR4 id hid).2, hAR3, hHR3]; exact hAR id hid,
          by rw [RealRAMState.writeRegN_highR]; rw [hHR3] at hH9_4; omega,
          fun id hid ↦ by
            rw [RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN,
              (hAN4 id hid).1, (hAN4 id hid).2, hAN3, hHN3]; exact hAN id hid,
          by rw [RealRAMState.writeRegN_highN]; rw [hHN3] at hHN9_4; omega,
          fun r hr ↦ by
            rw [RealRAMState.writeRegN_regR, hRR4 r (by omega), hRR3 r hr, hRR r hr],
          fun r h12' h13' h14' h23' h24' ↦ by
            rw [RealRAMState.writeRegN_regN_ne _ h12', hRN4, hRN3 r h13' h14' h23' h24',
              hRN r h12' h13' h14' h23' h24']⟩⟩
      · by_cases hke : k.val = e
        · have hk_eq : k = eF := Fin.ext hke
          subst hk_eq; exact hM4
        · have hp := hprev k (by dsimp only [e, v] at hke; omega)
          cases hopt : intersectRightOpt (cur k) (rightVisUpperBound T xR yR yTop k) with
          | none =>
            rw [hopt] at hp
            simpa [(hoth4 k.val hke).2, hAN3] using hp
          | some q =>
            rcases q with ⟨lo, hi⟩
            rw [hopt] at hp
            have h8e := (hAR4 8 (by decide)).1
            simpa [edgeIntervalMatches_some, (hoth4 k.val hke).1, (hoth4 k.val hke).2, h8e,
              hAR3, hAN3] using hp
      · have hne : k.val ≠ e := by dsimp only [e, v]; omega
        have hr' := hrem k (by omega)
        cases hc : cur k with
        | none =>
          rw [hc] at hr'
          simpa [(hoth4 k.val hne).2, hAN3] using hr'
        | some q =>
          rcases q with ⟨lo, hi⟩
          rw [hc] at hr'
          have h8e := (hAR4 8 (by decide)).1
          simpa [edgeIntervalMatches_some, (hoth4 k.val hne).1, (hoth4 k.val hne).2, h8e,
            hAR3, hAN3] using hr')
  obtain ⟨s4, t_lp, he_lp, hI4, _, ht_lp⟩ := hloop
  rcases hI4 with ⟨_, _, _, hdone4, _, hAR4, hH9_4, hAN4, hHN9_4, hRR4, hRN4⟩
  have h0_s3 : evalN (.reg 0) s3 = T.m := by simp [evalN, s3, s2, s1, hT.1]
  have hc0 : costN (.const 0) = 1 := rfl
  have hc_r0 : costN (.reg 0) = 1 := rfl
  simp only [h0_s3, hc0, hc_r0, Nat.sub_self] at hdone4 ht_lp
  exact ⟨s4, _, by unfold rightSweepStmt; simp only [seqList_cons_cons,
    seqList_singleton]; exact .seq he1 (.seq he2 (.seq he3 he_lp)),
    fun e ↦ hdone4 e (Nat.zero_le _), hAR4, hH9_4, hAN4, hHN9_4, hRR4, hRN4, by omega⟩

/-! ## Section 5: Combined `O(G · m)` Exact Peak Visibility Sweep (`peakSweepStmt`) -/

/-- Full `O(G · m)` sweep computing `peakFeasibleInterval T M cols t e` simultaneously for all
terrain edges `e = 0..T.m - 1` into `(arrN 9, arrR 8, arrR 9)`.
Touches ONLY `arrR 8, 9`, `arrN 9`, `regR 6..8, 15..22`, `regN 11..14, 23..25`. -/
@[expose] def peakSweepStmt : Stmt false :=
  seqList [
    initEdgeIntervalsStmt,
    Stmt.forRange 11 (.const 0) (.reg 7) (
      .ite (.nlt (.reg 11) (.reg 10))
        (seqList [
          .setN 25 (.load 6 (.reg 11)),
          .setR 7 (.add (.reg 1) (.mul (.ofNat (.add (.reg 25) (.const 1))) (.reg 4))),
          .setR 8 (.mul (.ofNat (.load 8 (.reg 11))) (.reg 5)),
          leftSweepStmt
        ])
        (Stmt.ifThen (.nlt (.reg 10) (.reg 11)) (seqList [
          .setN 25 (.load 6 (.reg 11)),
          .setR 7 (.add (.reg 1) (.mul (.ofNat (.reg 25)) (.reg 4))),
          .setR 8 (.mul (.ofNat (.load 8 (.reg 11))) (.reg 5)),
          rightSweepStmt
        ]))
    )
  ]

/-- Exact Hoare rule for `peakSweepStmt`: matches `peakFeasibleInterval T M cols t e` 1:1 for
every terrain edge `e : Fin T.m` in `O(G · m)` steps. -/
theorem exec_peakSweepStmt (T : Terrain) (σ₀ : RealRAMState)
    {M : ℕ} {cols : List (ℕ × ℕ × ℕ)} {t : ℕ}
    (hT : TerrainLoaded T σ₀)
    (hG : σ₀.regN 7 = cols.length) (ht_eq : σ₀.regN 10 = t) (ht_lt : t < cols.length)
    (hcols : (List.ofFn fun j : Fin (σ₀.regN 7) ↦
      (σ₀.arrN 6 j.val, σ₀.arrN 7 j.val, σ₀.arrN 8 j.val)) = cols)
    (hR1 : σ₀.regR 1 = T.leftX)
    (hR4 : σ₀.regR 4 = (T.rightX - T.leftX) / (M : ℝ))
    (hR5 : σ₀.regR 5 = terrainHeight T / (M : ℝ)) :
    ∃ σ' steps, Exec peakSweepStmt σ₀ σ' steps ∧
      (∀ e : Fin T.m, EdgeIntervalMatches σ' e.val (peakFeasibleInterval T M cols t e)) ∧
      (∀ id : Fin 16, id ≠ 8 → id ≠ 9 → σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      σ'.highR 8 ≤ max (σ₀.highR 8) T.m ∧ σ'.highR 9 ≤ max (σ₀.highR 9) T.m ∧
      (∀ id : Fin 16, id ≠ 9 → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN 9 ≤ max (σ₀.highN 9) T.m ∧
      (∀ r : Fin 32, (r.val < 6 ∨ (9 ≤ r.val ∧ r.val < 15) ∨ 22 < r.val) →
        σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        σ'.regN r = σ₀.regN r) ∧
      steps ≤ (160 * T.m + 80) * cols.length + 120 * T.m + 60 := by
  set Δx := (T.rightX - T.leftX) / (M : ℝ)
  set Δy := terrainHeight T / (M : ℝ)
  set ct := (cols[t]'ht_lt).1
  set hit := (cols[t]'ht_lt).2.2
  set xL_cell := T.leftX + (ct : ℝ) * Δx
  set xR_cell := T.leftX + ((ct + 1 : ℕ) : ℝ) * Δx
  set yTop := (hit : ℝ) * Δy
  let initOpt : Fin T.m → Option (ℝ × ℝ) := fun e ↦
    some (max xL_cell (edgeSuperlevelInterval T yTop e).1,
          min xR_cell (edgeSuperlevelInterval T yTop e).2)
  obtain ⟨s1, t_init, he_init, hR6_1, hinit1, hAR1, hH8_1, hH9_1, hAN1, hHN9_1, hRR1, hRN1,
    ht_init⟩ := exec_initEdgeIntervalsStmt T σ₀ hT hG ht_eq ht_lt hcols hR1 hR4 hR5
  let Inv : ℕ → RealRAMState → Prop := fun j σ ↦
    j ≤ cols.length ∧
    σ.regR 6 = yTop ∧
    (∀ e : Fin T.m, EdgeIntervalMatches σ e.val
      (peakFoldCols T t e Δx Δy yTop 0 (initOpt e) (cols.take j))) ∧
    (∀ id : Fin 16, id ≠ 8 → id ≠ 9 → σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
    σ.highR 8 ≤ max (σ₀.highR 8) T.m ∧ σ.highR 9 ≤ max (σ₀.highR 9) T.m ∧
    (∀ id : Fin 16, id ≠ 9 → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN 9 ≤ max (σ₀.highN 9) T.m ∧
    (∀ r : Fin 32, (r.val < 6 ∨ (9 ≤ r.val ∧ r.val < 15) ∨ 22 < r.val) → σ.regR r = σ₀.regR r) ∧
    (∀ r : Fin 32, r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
      σ.regN r = σ₀.regN r)
  have h1_init : Inv 0 (s1.writeRegN 11 0) :=
    ⟨Nat.zero_le _, by simp [hR6_1, yTop, hit, Δy],
      fun e ↦ by
        simp only [List.take_zero, peakFoldCols_nil, initOpt, edgeIntervalMatches_some,
          RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_arrR]
        exact hinit1 e,
      fun id h8 h9 ↦ hAR1 id h8 h9, hH8_1, hH9_1,
      fun id h9 ↦ hAN1 id h9, hHN9_1,
      fun r hr ↦ hRR1 r (by intro h; subst h; omega) (by omega),
      fun r h11 h12 _ _ h23 h24 _ ↦ by
        rw [RealRAMState.writeRegN_regN_ne _ h11]; exact hRN1 r h12 h23 h24⟩
  have h7_s1 : s1.regN 7 = cols.length := by
    rw [hRN1 7 (by decide) (by decide) (by decide), hG]
  have hloop := exec_forRange (b := false) (r := 11) (lo := .const 0) (hi := .reg 7)
    (body :=
      .ite (.nlt (.reg 11) (.reg 10))
        (seqList [
          .setN 25 (.load 6 (.reg 11)),
          .setR 7 (.add (.reg 1) (.mul (.ofNat (.add (.reg 25) (.const 1))) (.reg 4))),
          .setR 8 (.mul (.ofNat (.load 8 (.reg 11))) (.reg 5)),
          leftSweepStmt
        ])
        (Stmt.ifThen (.nlt (.reg 10) (.reg 11)) (seqList [
          .setN 25 (.load 6 (.reg 11)),
          .setR 7 (.add (.reg 1) (.mul (.ofNat (.reg 25)) (.reg 4))),
          .setR 8 (.mul (.ofNat (.load 8 (.reg 11))) (.reg 5)),
          rightSweepStmt
        ]))) Inv (160 * T.m + 65) s1 (by simp [evalN]) (by simp [evalN]) h1_init
    (fun j σ _ hj_lt h11 _ hI ↦ by
      rcases hI with ⟨_, hR6σ, hcurσ, hARσ, hH8σ, hH9σ, hANσ, hHN9σ, hRRσ, hRNσ⟩
      have hj_len : j < cols.length := by rw [evalN, h7_s1] at hj_lt; exact hj_lt
      have hTσ : TerrainLoaded T σ :=
        ⟨by rw [hRNσ 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hT.1],
          fun i ↦ by rw [(hARσ 0 (by decide) (by decide)).1]; exact hT.2.1 i,
          fun i ↦ by rw [(hARσ 1 (by decide) (by decide)).1]; exact hT.2.2 i⟩
      have h10σ : σ.regN 10 = t := by
        rw [hRNσ 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), ht_eq]
      have h7σ : σ.regN 7 = cols.length := by
        rw [hRNσ 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), hG]
      have hR1σ : σ.regR 1 = T.leftX := by rw [hRRσ 1 (by decide), hR1]
      have hR4σ : σ.regR 4 = Δx := by rw [hRRσ 4 (by decide), hR4]
      have hR5σ : σ.regR 5 = Δy := by rw [hRRσ 5 (by decide), hR5]
      have hget_j : (σ.arrN 6 j, σ.arrN 7 j, σ.arrN 8 j) = cols[j]'hj_len := by
        have h1 := congrArg (fun l ↦ l[j]?) hcols
        rw [List.getElem?_eq_getElem (by simpa [hG] using hj_len),
          List.getElem?_eq_getElem hj_len] at h1
        have h2 := Option.some.inj h1
        rw [(hANσ 6 (by decide)).1, (hANσ 7 (by decide)).1, (hANσ 8 (by decide)).1]
        simpa using h2
      set cj := (cols[j]'hj_len).1
      set hij := (cols[j]'hj_len).2.2
      have hcj : σ.arrN 6 j = cj := congrArg (fun p ↦ p.1) hget_j
      have hhij : σ.arrN 8 j = hij := congrArg (fun p ↦ p.2.2) hget_j
      have htake_s : cols.take (j + 1) = cols.take j ++ [cols[j]'hj_len] :=
        List.take_succ_eq_append_getElem hj_len
      have hlen_t : (cols.take j).length = j := List.length_take_of_le hj_len.le
      have hcb_lt1 : costB (.nlt (.reg 11) (.reg 10)) = 3 := rfl
      have hcb_lt2 : costB (.nlt (.reg 10) (.reg 11)) = 3 := rfl
      by_cases hlt : j < t
      · have hct : evalB (.nlt (.reg 11) (.reg 10)) σ = true := by
          simp [evalN, h11, h10σ, hlt]
        set xL := T.leftX + ((cj + 1 : ℕ) : ℝ) * Δx
        set yL := (hij : ℝ) * Δy
        let τ1 := σ.writeRegN 25 cj
        let τ2 := τ1.writeRegR 7 xL
        let τ3 := τ2.writeRegR 8 yL
        have he1 : Exec (b := false) (.setN 25 (.load 6 (.reg 11))) σ τ1 3 := by
          have h := Exec.setN (b := false) 25 (.load 6 (.reg 11)) σ
          have hv : evalN (.load 6 (.reg 11)) σ = cj := by simp [evalN, h11, hcj]
          rwa [hv] at h
        have he2 : Exec (b := false)
            (.setR 7 (.add (.reg 1) (.mul (.ofNat (.add (.reg 25) (.const 1))) (.reg 4))))
            τ1 τ2 9 := by
          have h := Exec.setR (b := false) 7
            (.add (.reg 1) (.mul (.ofNat (.add (.reg 25) (.const 1))) (.reg 4))) τ1
          have hv : evalR (.add (.reg 1) (.mul (.ofNat (.add (.reg 25) (.const 1))) (.reg 4))) τ1 =
              xL := by simp [evalR, evalN, τ1, hR1σ, hR4σ, xL]
          rwa [hv] at h
        have he3 : Exec (b := false)
            (.setR 8 (.mul (.ofNat (.load 8 (.reg 11))) (.reg 5))) τ2 τ3 6 := by
          have h := Exec.setR (b := false) 8
            (.mul (.ofNat (.load 8 (.reg 11))) (.reg 5)) τ2
          have hv : evalR (.mul (.ofNat (.load 8 (.reg 11))) (.reg 5)) τ2 = yL := by
            simp [evalR, evalN, τ2, τ1, h11, hhij, hR5σ, yL]
          rwa [hv] at h
        have hT3 : TerrainLoaded T τ3 := ⟨by simp [τ3, τ2, τ1, hTσ.1], hTσ.2.1, hTσ.2.2⟩
        obtain ⟨τ4, t_ls, he_ls, hdone4, hAR4, hH8_4, hAN4, hHN9_4, hRR4, hRN4, ht_ls⟩ :=
          exec_leftSweepStmt T τ3 (yTop := yTop) (xL := xL) (yL := yL)
            (cur := fun e ↦ peakFoldCols T t e Δx Δy yTop 0 (initOpt e) (cols.take j))
            hT3 (by simp [τ3, τ2, τ1, hR6σ]) (by simp [τ3, τ2]) (by simp [τ3]) hcurσ
        have h7_4 : τ4.regN 7 = cols.length := by
          rw [hRN4 7 (by decide) (by decide) (by decide)]; simp [τ3, τ2, τ1, h7σ]
        refine ⟨τ4, _, .iteTrue hct (.seq he1 (.seq he2 (.seq he3 he_ls))),
          by rw [hcb_lt1]; omega,
          by rw [hRN4 11 (by decide) (by decide) (by decide)]; simp [τ3, τ2, τ1, h11],
          by simp [evalN, h7_4, h7_s1], by simp [evalN, h7_4, h7_s1],
          ⟨by omega, by rw [RealRAMState.writeRegN_regR, hRR4 6 (by decide)]; simp [τ3, τ2, τ1,
            hR6σ],
            fun e ↦ ?_,
            fun id h8 h9 ↦ by
              rw [RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_highR,
                (hAR4 id h8).1, (hAR4 id h8).2]; exact hARσ id h8 h9,
            by rw [RealRAMState.writeRegN_highR]
               exact hH8_4.trans (max_le hH8σ (le_max_right _ _)),
            by rw [RealRAMState.writeRegN_highR, (hAR4 9 (by decide)).2]; exact hH9σ,
            fun id h9 ↦ by
              rw [RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN,
                (hAN4 id h9).1, (hAN4 id h9).2]; exact hANσ id h9,
            by rw [RealRAMState.writeRegN_highN]
               exact hHN9_4.trans (max_le hHN9σ (le_max_right _ _)),
            fun r hr ↦ by
              have h7 : r ≠ 7 := fun h ↦ by subst h; omega
              have h8 : r ≠ 8 := fun h ↦ by subst h; omega
              rw [RealRAMState.writeRegN_regR, hRR4 r (by omega)]
              simp only [τ3, τ2, τ1, RealRAMState.writeRegR_regR_ne _ h8,
                RealRAMState.writeRegR_regR_ne _ h7, RealRAMState.writeRegN_regR]
              exact hRRσ r hr,
            fun r h11' h12' h13' h14' h23' h24' h25' ↦ by
              rw [RealRAMState.writeRegN_regN_ne _ h11', hRN4 r h12' h13' h14']
              simp only [τ3, τ2, τ1, RealRAMState.writeRegR_regN,
                RealRAMState.writeRegN_regN_ne _ h25']
              exact hRNσ r h11' h12' h13' h14' h23' h24' h25'⟩⟩
        rw [htake_s, peakFoldCols_append_singleton, zero_add, hlen_t]
        have hstep_eq : peakFoldCols T t e Δx Δy yTop j
            (peakFoldCols T t e Δx Δy yTop 0 (initOpt e) (cols.take j)) [cols[j]'hj_len] =
            intersectLeftOpt (peakFoldCols T t e Δx Δy yTop 0 (initOpt e) (cols.take j))
              (leftVisLowerBound T xL yL yTop e) := by
          cases hcur_e : peakFoldCols T t e Δx Δy yTop 0 (initOpt e) (cols.take j) with
          | none => simp
          | some p =>
            rcases p with ⟨loB, hiB⟩
            have hcj_eq : cols[j]'hj_len = (cj, (cols[j]'hj_len).2.1, hij) := by
              rcases h : cols[j]'hj_len with ⟨a, b, c⟩; simp [cj, hij, h]
            rw [hcj_eq, peakFoldCols_cons_some]
            simp only [hlt, ↓reduceIte]
            cases hlb : leftVisLowerBound T xL yL yTop e with
            | none => simp
            | some bLo => simp
        rw [hstep_eq]
        have h4 := hdone4 e
        cases hopt : intersectLeftOpt (peakFoldCols T t e Δx Δy yTop 0 (initOpt e) (cols.take j))
            (leftVisLowerBound T xL yL yTop e) with
        | none => rw [hopt] at h4; exact h4
        | some p => rw [hopt] at h4; exact h4
      · have hcf1 : evalB (.nlt (.reg 11) (.reg 10)) σ = false := by
          simp [evalN, h11, h10σ, hlt]
        by_cases hgt : t < j
        · have hct2 : evalB (.nlt (.reg 10) (.reg 11)) σ = true := by
            simp [evalN, h11, h10σ, hgt]
          set xR := T.leftX + (cj : ℝ) * Δx
          set yR := (hij : ℝ) * Δy
          let τ1 := σ.writeRegN 25 cj
          let τ2 := τ1.writeRegR 7 xR
          let τ3 := τ2.writeRegR 8 yR
          have he1 : Exec (b := false) (.setN 25 (.load 6 (.reg 11))) σ τ1 3 := by
            have h := Exec.setN (b := false) 25 (.load 6 (.reg 11)) σ
            have hv : evalN (.load 6 (.reg 11)) σ = cj := by simp [evalN, h11, hcj]
            rwa [hv] at h
          have he2 : Exec (b := false)
              (.setR 7 (.add (.reg 1) (.mul (.ofNat (.reg 25)) (.reg 4)))) τ1 τ2 7 := by
            have h := Exec.setR (b := false) 7
              (.add (.reg 1) (.mul (.ofNat (.reg 25)) (.reg 4))) τ1
            have hv : evalR (.add (.reg 1) (.mul (.ofNat (.reg 25)) (.reg 4))) τ1 = xR := by
              simp [evalR, evalN, τ1, hR1σ, hR4σ, xR]
            rwa [hv] at h
          have he3 : Exec (b := false)
              (.setR 8 (.mul (.ofNat (.load 8 (.reg 11))) (.reg 5))) τ2 τ3 6 := by
            have h := Exec.setR (b := false) 8
              (.mul (.ofNat (.load 8 (.reg 11))) (.reg 5)) τ2
            have hv : evalR (.mul (.ofNat (.load 8 (.reg 11))) (.reg 5)) τ2 = yR := by
              simp [evalR, evalN, τ2, τ1, h11, hhij, hR5σ, yR]
            rwa [hv] at h
          have hT3 : TerrainLoaded T τ3 := ⟨by simp [τ3, τ2, τ1, hTσ.1], hTσ.2.1, hTσ.2.2⟩
          obtain ⟨τ4, t_rs, he_rs, hdone4, hAR4, hH9_4, hAN4, hHN9_4, hRR4, hRN4, ht_rs⟩ :=
            exec_rightSweepStmt T τ3 (yTop := yTop) (xR := xR) (yR := yR)
              (cur := fun e ↦ peakFoldCols T t e Δx Δy yTop 0 (initOpt e) (cols.take j))
              hT3 (by simp [τ3, τ2, τ1, hR6σ]) (by simp [τ3, τ2]) (by simp [τ3]) hcurσ
          have h7_4 : τ4.regN 7 = cols.length := by
            rw [hRN4 7 (by decide) (by decide) (by decide) (by decide) (by decide)]
            simp [τ3, τ2, τ1, h7σ]
          refine ⟨τ4, _, .iteFalse hcf1 (.iteTrue hct2 (.seq he1 (.seq he2 (.seq he3 he_rs)))),
            by rw [hcb_lt1, hcb_lt2]; omega,
            by rw [hRN4 11 (by decide) (by decide) (by decide) (by decide) (by decide)]
               simp [τ3, τ2, τ1, h11],
            by simp [evalN, h7_4, h7_s1], by simp [evalN, h7_4, h7_s1],
            ⟨by omega,
              by rw [RealRAMState.writeRegN_regR, hRR4 6 (by decide)]; simp [τ3, τ2, τ1, hR6σ],
              fun e ↦ ?_,
              fun id h8 h9 ↦ by
                rw [RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_highR,
                  (hAR4 id h9).1, (hAR4 id h9).2]; exact hARσ id h8 h9,
              by rw [RealRAMState.writeRegN_highR, (hAR4 8 (by decide)).2]; exact hH8σ,
              by rw [RealRAMState.writeRegN_highR]
                 exact hH9_4.trans (max_le hH9σ (le_max_right _ _)),
              fun id h9 ↦ by
                rw [RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN,
                  (hAN4 id h9).1, (hAN4 id h9).2]; exact hANσ id h9,
              by rw [RealRAMState.writeRegN_highN]
                 exact hHN9_4.trans (max_le hHN9σ (le_max_right _ _)),
              fun r hr ↦ by
                have h7 : r ≠ 7 := fun h ↦ by subst h; omega
                have h8 : r ≠ 8 := fun h ↦ by subst h; omega
                rw [RealRAMState.writeRegN_regR, hRR4 r (by omega)]
                simp only [τ3, τ2, τ1, RealRAMState.writeRegR_regR_ne _ h8,
                  RealRAMState.writeRegR_regR_ne _ h7, RealRAMState.writeRegN_regR]
                exact hRRσ r hr,
              fun r h11' h12' h13' h14' h23' h24' h25' ↦ by
                rw [RealRAMState.writeRegN_regN_ne _ h11', hRN4 r h12' h13' h14' h23' h24']
                simp only [τ3, τ2, τ1, RealRAMState.writeRegR_regN,
                  RealRAMState.writeRegN_regN_ne _ h25']
                exact hRNσ r h11' h12' h13' h14' h23' h24' h25'⟩⟩
          rw [htake_s, peakFoldCols_append_singleton, zero_add, hlen_t]
          have hstep_eq : peakFoldCols T t e Δx Δy yTop j
              (peakFoldCols T t e Δx Δy yTop 0 (initOpt e) (cols.take j)) [cols[j]'hj_len] =
              intersectRightOpt (peakFoldCols T t e Δx Δy yTop 0 (initOpt e) (cols.take j))
                (rightVisUpperBound T xR yR yTop e) := by
            cases hcur_e : peakFoldCols T t e Δx Δy yTop 0 (initOpt e) (cols.take j) with
            | none => simp
            | some p =>
              rcases p with ⟨loB, hiB⟩
              have hcj_eq : cols[j]'hj_len = (cj, (cols[j]'hj_len).2.1, hij) := by
                rcases h : cols[j]'hj_len with ⟨a, b, c⟩; simp [cj, hij, h]
              rw [hcj_eq, peakFoldCols_cons_some]
              simp only [hlt, hgt, ↓reduceIte]
              cases hrb : rightVisUpperBound T xR yR yTop e with
              | none => simp
              | some bHi => simp
          rw [hstep_eq]
          have h4 := hdone4 e
          cases hopt : intersectRightOpt (peakFoldCols T t e Δx Δy yTop 0 (initOpt e) (cols.take j))
              (rightVisUpperBound T xR yR yTop e) with
          | none => rw [hopt] at h4; exact h4
          | some p => rw [hopt] at h4; exact h4
        · have hcf2 : evalB (.nlt (.reg 10) (.reg 11)) σ = false := by
            simp [evalN, h11, h10σ, hgt]
          refine ⟨σ, _, .iteFalse hcf1 (.iteFalse hcf2 (.skip _)),
            by rw [hcb_lt1, hcb_lt2]; omega, h11,
            by simp [evalN, h7σ, h7_s1], by simp [evalN, h7σ, h7_s1],
            ⟨by omega, by simp [hR6σ], fun e ↦ ?_,
              fun id h8 h9 ↦ hARσ id h8 h9, hH8σ, hH9σ,
              fun id h9 ↦ hANσ id h9, hHN9σ, hRRσ,
              fun r h11' h12' h13' h14' h23' h24' h25' ↦ by
                rw [RealRAMState.writeRegN_regN_ne _ h11']
                exact hRNσ r h11' h12' h13' h14' h23' h24' h25'⟩⟩
          rw [htake_s, peakFoldCols_append_singleton, zero_add, hlen_t]
          have hstep_eq : peakFoldCols T t e Δx Δy yTop j
              (peakFoldCols T t e Δx Δy yTop 0 (initOpt e) (cols.take j)) [cols[j]'hj_len] =
              peakFoldCols T t e Δx Δy yTop 0 (initOpt e) (cols.take j) := by
            cases hcur_e : peakFoldCols T t e Δx Δy yTop 0 (initOpt e) (cols.take j) with
            | none => simp
            | some p =>
              rcases p with ⟨loB, hiB⟩
              rcases h : cols[j]'hj_len with ⟨a, b, c⟩
              simp [peakFoldCols_cons_some, hlt, hgt]
          rw [hstep_eq]
          have hcur_e := hcurσ e
          cases hopt : peakFoldCols T t e Δx Δy yTop 0 (initOpt e) (cols.take j) with
          | none => rw [hopt] at hcur_e; exact hcur_e
          | some p => rw [hopt] at hcur_e; exact hcur_e)
  obtain ⟨s2, t_lp, he_lp, hI2, _, ht_lp⟩ := hloop
  rcases hI2 with ⟨_, _, hdone2, hAR2, hH8_2, hH9_2, hAN2, hHN9_2, hRR2, hRN2⟩
  have h7_eval : evalN (.reg 7) s1 = cols.length := h7_s1
  have hev0 : evalN (.const 0) s1 = 0 := rfl
  have hc0 : costN (.const 0) = 1 := rfl
  have hc7 : costN (.reg 7) = 1 := rfl
  simp only [h7_eval, hev0, List.take_length, hc0, hc7, Nat.sub_zero] at hdone2 ht_lp
  refine ⟨s2, _, by unfold peakSweepStmt; simp only [seqList_cons_cons,
    seqList_singleton]; exact .seq he_init he_lp,
    fun e ↦ ?_, hAR2, hH8_2, hH9_2, hAN2, hHN9_2, hRR2, hRN2, ?_⟩
  · have hpi : peakFeasibleInterval T M cols t e =
        peakFoldCols T t e Δx Δy yTop 0 (initOpt e) cols :=
      peakFeasibleInterval_of_getElem? e (List.getElem?_eq_getElem ht_lt)
    rw [hpi]; exact hdone2 e
  · have hmul : cols.length * (7 + 1 + (160 * T.m + 65)) ≤ (160 * T.m + 80) * cols.length := by
      rw [mul_comm cols.length]; exact Nat.mul_le_mul_right _ (by omega)
    omega


end Papers.arxiv_2206_02396
