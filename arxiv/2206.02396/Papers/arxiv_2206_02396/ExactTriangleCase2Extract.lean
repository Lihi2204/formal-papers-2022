module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.ExactTriangleCase1Walls
public import Papers.arxiv_2206_02396.ExactTriangleCase2Opt

/-!
# Linear-Time Case (ii) Chord Extraction Pass (Theorem 1)

This module implements and verifies the pure algebraic Real-RAM (`Stmt false`) monotone-stack
chord extraction passes `extractCase2OnePassStmt` and `extractCase2ChordsProg` for Case (ii)
(`c ∉ T.boundary`) of **Theorem 1** (`thm:exacttri`, `main.tex:342-345`) in Vahideh Keikha,
*"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`).

Two linear-time monotone-stack passes (one on `T`, one on `T.reflect`) populate a unified pool of
`N ≤ 4 * T.m` sound Case (ii) chords in `(arrR 5 = X, arrR 6 = ab, arrR 7 = uv, arrN 1 = isL)` with
`regN 20 = N`, capturing every valid popped and final-stack chord supporting an interior-apex
largest-perimeter triangle.

## Main definitions

* `Papers.arxiv_2206_02396.Case2ChordPoolInv`: soundness invariant for all `N` chords in
  `(arrR 5, arrR 6, arrR 7, arrN 1)`.
* `Papers.arxiv_2206_02396.emitCase2ChordStmt`: constant-time guarded chord emitter.
* `Papers.arxiv_2206_02396.extractCase2OnePassStmt`: single `O(m)` monotone-stack extraction pass.
* `Papers.arxiv_2206_02396.extractCase2ChordsProg`: complete `O(m)` two-pass extractor.

## Main results

* `Papers.arxiv_2206_02396.exec_extractCase2OnePassStmt`
* `Papers.arxiv_2206_02396.exec_extractCase2ChordsProg`
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Chord Pool Invariant and Guarded Constant-Time Emitter -/

/-- Soundness invariant for the first `N` entries of the Case (ii) chord pool
`(arrR 5 = X, arrR 6 = ab, arrR 7 = uv, arrN 1 = isL)`: every entry tagged `1` realizes a valid
`Case2LeftChord T`, and every entry tagged `0` realizes a valid `Case2RightChord T`. -/
@[expose] def Case2ChordPoolInv (T : Terrain) (N : ℕ) (σ : RealRAMState) : Prop :=
  ∀ i, i < N →
    (σ.arrN 1 i = 0 ∨ σ.arrN 1 i = 1) ∧
    (σ.arrN 1 i = 1 → ∃ L : Case2LeftChord T,
      σ.arrR 5 i = L.xEnd ∧ σ.arrR 6 i = L.a ∧ σ.arrR 7 i = halfAngleParam L.slope) ∧
    (σ.arrN 1 i = 0 → ∃ R : Case2RightChord T,
      σ.arrR 5 i = R.xStart ∧ σ.arrR 6 i = R.b ∧ σ.arrR 7 i = halfAngleParam R.slope)

/-- Guarded constant-time chord emitter: given `u = regN 3`, `w = regN 4`, and exit x-coordinate
`xEnd = regR 12` on the active terrain `T'` in `(arrR 2, arrR 3)`, checks `(Q' u) 1 < (Q' w) 1`
and `T'.leftX ≤ rayBaseX (Q' u) (Q' w)`, computes `halfAngleParam`, appends `(X, ab, uv, isL)`
at index `regN 20`, and increments `regN 20`. -/
@[expose] def emitCase2ChordStmt (isReflect : Bool) : Stmt false :=
  Stmt.ifThen (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4))) (seqList [
    .setR 13 (rayBaseXExpr (.reg 3) (.reg 4)),
    Stmt.ifThen (.rle (.load 2 (.const 0)) (.reg 13)) (seqList [
      .setR 14 (.div (.sub (.load 3 (.reg 4)) (.load 3 (.reg 3)))
                     (.sub (.load 2 (.reg 4)) (.load 2 (.reg 3)))),
      .setR 15 (.div (.sub (.sqrt (.add (.const 1) (.mul (.reg 14) (.reg 14)))) (.const 1))
                     (.reg 14)),
      (if isReflect then
        seqList [
          .storeR 5 (.reg 20) (.neg (.reg 12)),
          .storeR 6 (.reg 20) (.neg (.reg 13)),
          .storeR 7 (.reg 20) (.reg 15),
          .storeN 1 (.reg 20) (.const 0)
        ]
      else
        seqList [
          .storeR 5 (.reg 20) (.reg 12),
          .storeR 6 (.reg 20) (.reg 13),
          .storeR 7 (.reg 20) (.reg 15),
          .storeN 1 (.reg 20) (.const 1)
        ]),
      .setN 20 (.add (.reg 20) (.const 1))
    ])
  ])

/-- Helper computing `L.slope` of a `Case2LeftChord` whose line passes through `(Q u)` and `(Q w)`
with `L.a = rayBaseX (Q u) (Q w)`. -/
private theorem leftChord_slope_eq_pair {T : Terrain} {u w : Fin (T.m + 1)}
    (huw : u < w) (hy : (T.groundedKnot u) 1 < (T.groundedKnot w) 1)
    {L : Case2LeftChord T}
    (ha : L.a = rayBaseX (T.groundedKnot u) (T.groundedKnot w))
    (hcol : cross2 (T.groundedKnot u) (T.groundedKnot w) (mkPt L.xEnd L.yEnd) = 0) :
    L.slope = ((T.groundedKnot w) 1 - (T.groundedKnot u) 1) /
      ((T.groundedKnot w) 0 - (T.groundedKnot u) 0) := by
  have hdx : (T.groundedKnot w) 0 - (T.groundedKnot u) 0 ≠ 0 := by
    rw [Terrain.groundedKnot_zero_x, Terrain.groundedKnot_zero_x]
    exact (sub_pos.mpr (T.hxs huw)).ne'
  have hdy : (T.groundedKnot w) 1 - (T.groundedKnot u) 1 ≠ 0 := (sub_pos.mpr hy).ne'
  have hxL : L.xEnd - L.a ≠ 0 := (sub_pos.mpr L.hx_lt).ne'
  simp only [Case2LeftChord.slope_eq_div, ha, rayBaseX_eq_formula]
  simp only [cross2_eq_det, mkPt_zero, mkPt_one] at hcol
  have hnum : (L.xEnd - ((T.groundedKnot u) 0 - (T.groundedKnot u) 1 *
      ((T.groundedKnot w) 0 - (T.groundedKnot u) 0) /
      ((T.groundedKnot w) 1 - (T.groundedKnot u) 1))) ≠ 0 := by
    rw [← rayBaseX_eq_formula, ← ha]; exact hxL
  rw [div_eq_div_iff hnum hdx]
  field_simp [hdy]
  linear_combination hcol

/-- Exact Hoare rule for `emitCase2ChordStmt`: preserves `Case2ChordPoolInv`, appends the valid
chord whenever the slope and base guards pass, and runs in `≤ 80` steps. -/
private theorem exec_emitCase2ChordStmt (T : Terrain) (isReflect : Bool)
    {u w : Fin ((if isReflect then T.reflect else T).m + 1)} {xEndVal : ℝ} {σ₀ : RealRAMState}
    (huw : u < w)
    (hxs : ∀ i : Fin ((if isReflect then T.reflect else T).m + 1),
      σ₀.arrR 2 i.val = (if isReflect then T.reflect else T).xs i)
    (hgy : ∀ i : Fin ((if isReflect then T.reflect else T).m + 1),
      σ₀.arrR 3 i.val = ((if isReflect then T.reflect else T).groundedKnot i) 1)
    (hN3 : σ₀.regN 3 = u.val) (hN4 : σ₀.regN 4 = w.val) (hR12 : σ₀.regR 12 = xEndVal)
    (hpool : Case2ChordPoolInv T (σ₀.regN 20) σ₀)
    (hmk : ((if isReflect then T.reflect else T).groundedKnot u) 1 <
        ((if isReflect then T.reflect else T).groundedKnot w) 1 →
      (if isReflect then T.reflect else T).leftX ≤
        rayBaseX ((if isReflect then T.reflect else T).groundedKnot u)
          ((if isReflect then T.reflect else T).groundedKnot w) →
      ∃ L : Case2LeftChord (if isReflect then T.reflect else T),
        L.xEnd = xEndVal ∧
        L.a = rayBaseX ((if isReflect then T.reflect else T).groundedKnot u)
          ((if isReflect then T.reflect else T).groundedKnot w) ∧
        L.slope = (((if isReflect then T.reflect else T).groundedKnot w) 1 -
            ((if isReflect then T.reflect else T).groundedKnot u) 1) /
          (((if isReflect then T.reflect else T).groundedKnot w) 0 -
            ((if isReflect then T.reflect else T).groundedKnot u) 0)) :
    let T' := if isReflect then T.reflect else T
    let emit := (T'.groundedKnot u) 1 < (T'.groundedKnot w) 1 ∧
      T'.leftX ≤ rayBaseX (T'.groundedKnot u) (T'.groundedKnot w)
    ∃ σ' t, Exec (emitCase2ChordStmt isReflect) σ₀ σ' t ∧
      σ'.regN 20 = σ₀.regN 20 + (if emit then 1 else 0) ∧
      Case2ChordPoolInv T (σ'.regN 20) σ' ∧
      (∀ i, i < σ₀.regN 20 →
        σ'.arrR 5 i = σ₀.arrR 5 i ∧ σ'.arrR 6 i = σ₀.arrR 6 i ∧
        σ'.arrR 7 i = σ₀.arrR 7 i ∧ σ'.arrN 1 i = σ₀.arrN 1 i) ∧
      (emit →
        let mVal := ((T'.groundedKnot w) 1 - (T'.groundedKnot u) 1) /
          ((T'.groundedKnot w) 0 - (T'.groundedKnot u) 0)
        let aVal := rayBaseX (T'.groundedKnot u) (T'.groundedKnot w)
        σ'.arrR 5 (σ₀.regN 20) = (if isReflect then -xEndVal else xEndVal) ∧
        σ'.arrR 6 (σ₀.regN 20) = (if isReflect then -aVal else aVal) ∧
        σ'.arrR 7 (σ₀.regN 20) = halfAngleParam mVal ∧
        σ'.arrN 1 (σ₀.regN 20) = (if isReflect then 0 else 1)) ∧
      (∀ r : Fin 32, r ≠ 20 → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r.val < 13 → σ'.regR r = σ₀.regR r) ∧
      (∀ id : Fin 16, id ≠ 5 → id ≠ 6 → id ≠ 7 →
        σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      (∀ id : Fin 16, id ≠ 1 → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highR 5 ≤ max (σ₀.highR 5) (σ'.regN 20) ∧
      σ'.highR 6 ≤ max (σ₀.highR 6) (σ'.regN 20) ∧
      σ'.highR 7 ≤ max (σ₀.highR 7) (σ'.regN 20) ∧
      σ'.highN 1 ≤ max (σ₀.highN 1) (σ'.regN 20) ∧
      t ≤ 80 := by
  intro T' emit
  have hux : σ₀.arrR 2 u.val = (T'.groundedKnot u) 0 := by
    rw [Terrain.groundedKnot_zero_x]; exact hxs u
  have hwx : σ₀.arrR 2 w.val = (T'.groundedKnot w) 0 := by
    rw [Terrain.groundedKnot_zero_x]; exact hxs w
  have huy : σ₀.arrR 3 u.val = (T'.groundedKnot u) 1 := hgy u
  have hwy : σ₀.arrR 3 w.val = (T'.groundedKnot w) 1 := hgy w
  by_cases hy : (T'.groundedKnot u) 1 < (T'.groundedKnot w) 1
  · have hct1 : evalB (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4))) σ₀ = true := by
      simp [evalR, evalN, hN3, hN4, huy, hwy, hy]
    let aVal := rayBaseX (T'.groundedKnot u) (T'.groundedKnot w)
    let s1 := σ₀.writeRegR 13 aVal
    have e1 : Exec (b := false) (.setR 13 (rayBaseXExpr (.reg 3) (.reg 4))) σ₀ s1
        (1 + costR (rayBaseXExpr (.reg 3) (.reg 4))) := by
      have hv : evalR (rayBaseXExpr (.reg 3) (.reg 4)) σ₀ = aVal := by
        simp [evalR_rayBaseXExpr, evalN, hN3, hN4, hux, hwx, huy, hwy, aVal, rayBaseX_eq_formula]
      dsimp only [s1]; rw [← hv]; exact .setR _ _ _
    have hLx : s1.arrR 2 0 = T'.leftX := hxs 0
    by_cases hbase : T'.leftX ≤ aVal
    · have hem : emit := ⟨hy, hbase⟩
      have hct2 : evalB (.rle (.load 2 (.const 0)) (.reg 13)) s1 = true := by
        simp [evalR, evalN, s1, hLx, hbase]
      let mVal := ((T'.groundedKnot w) 1 - (T'.groundedKnot u) 1) /
        ((T'.groundedKnot w) 0 - (T'.groundedKnot u) 0)
      let uVal := halfAngleParam mVal
      let s2 := s1.writeRegR 14 mVal
      let s3 := s2.writeRegR 15 uVal
      have e2 : Exec (b := false)
          (.setR 14 (.div (.sub (.load 3 (.reg 4)) (.load 3 (.reg 3)))
                          (.sub (.load 2 (.reg 4)) (.load 2 (.reg 3))))) s1 s2 12 := by
        have hv : evalR (.div (.sub (.load 3 (.reg 4)) (.load 3 (.reg 3)))
                              (.sub (.load 2 (.reg 4)) (.load 2 (.reg 3)))) s1 = mVal := by
          simp [evalR, evalN, s1, hN3, hN4, hux, hwx, huy, hwy, mVal]
        dsimp only [s2]; rw [← hv]; exact .setR _ _ _
      have e3 : Exec (b := false)
          (.setR 15 (.div (.sub (.sqrt (.add (.const 1) (.mul (.reg 14) (.reg 14)))) (.const 1))
                          (.reg 14))) s2 s3 11 := by
        have hv : evalR (.div (.sub (.sqrt (.add (.const 1) (.mul (.reg 14) (.reg 14))))
              (.const 1)) (.reg 14)) s2 = uVal := by
          simp [evalR, s2, uVal, halfAngleParam_eq_formula, sq]
        dsimp only [s3]; rw [← hv]; exact .setR _ _ _
      let N := σ₀.regN 20
      let xOut := if isReflect then -xEndVal else xEndVal
      let abOut := if isReflect then -aVal else aVal
      let tagOut : ℕ := if isReflect then 0 else 1
      let s4 := (((s3.writeArrR 5 N xOut).writeArrR 6 N abOut).writeArrR 7 N uVal).writeArrN
        1 N tagOut
      let s5 := s4.writeRegN 20 (N + 1)
      have e4 : ∃ t4, Exec (b := false)
          (if isReflect then
            seqList [.storeR 5 (.reg 20) (.neg (.reg 12)), .storeR 6 (.reg 20) (.neg (.reg 13)),
              .storeR 7 (.reg 20) (.reg 15), .storeN 1 (.reg 20) (.const 0)]
          else
            seqList [.storeR 5 (.reg 20) (.reg 12), .storeR 6 (.reg 20) (.reg 13),
              .storeR 7 (.reg 20) (.reg 15), .storeN 1 (.reg 20) (.const 1)]) s3 s4 t4 ∧
          t4 ≤ 16 := by
        have hN20 : s3.regN 20 = N := rfl
        have h12 : s3.regR 12 = xEndVal := by simp [s3, s2, s1, hR12]
        have h13 : s3.regR 13 = aVal := by simp [s3, s2, s1]
        have h15 : s3.regR 15 = uVal := by simp [s3]
        let c1 := s3.writeArrR 5 N xOut
        let c2 := c1.writeArrR 6 N abOut
        let c3 := c2.writeArrR 7 N uVal
        cases isReflect
        · have f1 : Exec (b := false) (.storeR 5 (.reg 20) (.reg 12)) s3 c1 3 := by
            have hv : evalR (.reg 12) s3 = xOut := h12
            dsimp only [c1]; rw [← hN20, ← hv]; exact .storeR _ _ _ _
          have f2 : Exec (b := false) (.storeR 6 (.reg 20) (.reg 13)) c1 c2 3 := by
            have hv : evalR (.reg 13) c1 = abOut := h13
            dsimp only [c2]; rw [← hN20, ← hv]; exact .storeR _ _ _ _
          have f3 : Exec (b := false) (.storeR 7 (.reg 20) (.reg 15)) c2 c3 3 := by
            have hv : evalR (.reg 15) c2 = uVal := h15
            dsimp only [c3]; rw [← hN20, ← hv]; exact .storeR _ _ _ _
          have f4 : Exec (b := false) (.storeN 1 (.reg 20) (.const 1)) c3 s4 3 := by
            change Exec _ c3 (c3.writeArrN 1 N 1) 3; rw [← hN20]; exact .storeN _ _ _ _
          exact ⟨_, .seq f1 (.seq f2 (.seq f3 f4)), by decide⟩
        · have f1 : Exec (b := false) (.storeR 5 (.reg 20) (.neg (.reg 12))) s3 c1 4 := by
            have hv : evalR (.neg (.reg 12)) s3 = xOut := by simp [evalR, h12, xOut]
            dsimp only [c1]; rw [← hN20, ← hv]; exact .storeR _ _ _ _
          have f2 : Exec (b := false) (.storeR 6 (.reg 20) (.neg (.reg 13))) c1 c2 4 := by
            have hv : evalR (.neg (.reg 13)) c1 = abOut := by simp [evalR, c1, h13, abOut]
            dsimp only [c2]; rw [← hN20, ← hv]; exact .storeR _ _ _ _
          have f3 : Exec (b := false) (.storeR 7 (.reg 20) (.reg 15)) c2 c3 3 := by
            have hv : evalR (.reg 15) c2 = uVal := h15
            dsimp only [c3]; rw [← hN20, ← hv]; exact .storeR _ _ _ _
          have f4 : Exec (b := false) (.storeN 1 (.reg 20) (.const 0)) c3 s4 3 := by
            change Exec _ c3 (c3.writeArrN 1 N 0) 3; rw [← hN20]; exact .storeN _ _ _ _
          exact ⟨_, .seq f1 (.seq f2 (.seq f3 f4)), by decide⟩
      obtain ⟨t4, e4', ht4⟩ := e4
      have e5 : Exec (b := false) (.setN 20 (.add (.reg 20) (.const 1))) s4 s5 4 := .setN _ _ _
      obtain ⟨L0, hxEnd_L, ha_L, hslope_L⟩ := hmk hy hbase
      have hs5_5 : s5.arrR 5 N = xOut := by simp [s5, s4]
      have hs5_6 : s5.arrR 6 N = abOut := by simp [s5, s4]
      have hs5_7 : s5.arrR 7 N = uVal := by simp [s5, s4]
      have hs5_N1 : s5.arrN 1 N = tagOut := by simp [s5, s4]
      have hc_1 : 1 + costB (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4))) = 6 := rfl
      have hc_2 : 1 + costB (.rle (.load 2 (.const 0)) (.reg 13)) = 5 := rfl
      have hc_e1 : 1 + costR (rayBaseXExpr (.reg 3) (.reg 4)) ≤ 18 := by decide
      refine ⟨s5, _, .iteTrue hct1 (.seq e1 (.iteTrue hct2 (.seq e2 (.seq e3 (.seq e4' e5))))),
        by simp [s5, hem, N], ?_,
        fun i hi ↦ by
          have hne : i ≠ N := Nat.ne_of_lt hi
          exact ⟨by simp [s5, s4, s3, s2, s1, hne], by simp [s5, s4, s3, s2, s1, hne],
            by simp [s5, s4, s3, s2, s1, hne], by simp [s5, s4, s3, s2, s1, hne]⟩,
        fun _ ↦ ⟨hs5_5, hs5_6, hs5_7, hs5_N1⟩,
        fun r hr ↦ by simp [s5, s4, s3, s2, s1, hr],
        fun r hr ↦ by
          have h13 : r ≠ 13 := fun h ↦ by subst h; omega
          have h14 : r ≠ 14 := fun h ↦ by subst h; omega
          have h15 : r ≠ 15 := fun h ↦ by subst h; omega
          simp [s5, s4, s3, s2, s1, h13, h14, h15],
        fun id h5 h6 h7 ↦ ⟨by simp [s5, s4, s3, s2, s1, h5, h6, h7],
          by simp [s5, s4, s3, s2, s1, h5, h6, h7]⟩,
        fun id h1 ↦ ⟨by simp [s5, s4, s3, s2, s1, h1], by simp [s5, s4, s3, s2, s1, h1]⟩,
        by simp [s5, s4, s3, s2, s1, N], by simp [s5, s4, s3, s2, s1, N],
        by simp [s5, s4, s3, s2, s1, N], by simp [s5, s4, s3, s2, s1, N], by omega⟩
      intro i hi
      simp only [s5, RealRAMState.writeRegN_regN_self] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hne : i ≠ N := Nat.ne_of_lt hlt
        simpa [s5, s4, s3, s2, s1, hne] using hpool i hlt
      · subst heq
        cases isReflect
        · refine ⟨Or.inr (by simpa [tagOut] using hs5_N1),
            fun _ ↦ ⟨L0, by rw [hs5_5]; simp [xOut, hxEnd_L],
              by rw [hs5_6]; simp [abOut, aVal, T', ha_L],
              by rw [hs5_7]; simp [uVal, mVal, T', hslope_L]⟩,
            fun h ↦ by rw [hs5_N1] at h; simp [tagOut] at h⟩
        · refine ⟨Or.inl (by simpa [tagOut] using hs5_N1),
            fun h ↦ by rw [hs5_N1] at h; simp [tagOut] at h,
            fun _ ↦ ⟨L0.toRightChord,
              by rw [hs5_5]; simp [xOut, hxEnd_L],
              by rw [hs5_6]; simp [abOut, aVal, T', ha_L],
              by rw [hs5_7]; simp [uVal, mVal, T', hslope_L]⟩⟩
    · have hnem : ¬emit := fun h ↦ hbase h.2
      have hcf2 : evalB (.rle (.load 2 (.const 0)) (.reg 13)) s1 = false := by
        simp [evalR, evalN, s1, hLx, hbase]
      have hc_1 : 1 + costB (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4))) = 6 := rfl
      have hc_2 : 1 + costB (.rle (.load 2 (.const 0)) (.reg 13)) = 5 := rfl
      have hc_e1 : 1 + costR (rayBaseXExpr (.reg 3) (.reg 4)) ≤ 18 := by decide
      refine ⟨s1, _, .iteTrue hct1 (.seq e1 (.iteFalse hcf2 (.skip s1))),
        by simp [s1, hnem], by simpa [Case2ChordPoolInv, s1] using hpool,
        fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun h ↦ (hnem h).elim,
        fun _ _ ↦ rfl,
        fun r hr ↦ by have h13 : r ≠ 13 := (fun h ↦ by subst h; omega); simp [s1, h13],
        fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
        le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, by omega⟩
  · have hnem : ¬emit := fun h ↦ hy h.1
    have hcf1 : evalB (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4))) σ₀ = false := by
      simp [evalR, evalN, hN3, hN4, huy, hwy, hy]
    refine ⟨σ₀, _, .iteFalse hcf1 (.skip σ₀), by simp [hnem], hpool,
      fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun h ↦ (hnem h).elim,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
      le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, by decide⟩

/-! ## Single `O(m)` Case (ii) Extraction Pass (`extractCase2OnePassStmt`) -/

private theorem evalR_edgeHitXExpr {T' : Terrain} {σ : RealRAMState}
    (hxs : ∀ i : Fin (T'.m + 1), σ.arrR 2 i.val = T'.xs i)
    (hgy : ∀ i : Fin (T'.m + 1), σ.arrR 3 i.val = (T'.groundedKnot i) 1)
    (hys : ∀ i : Fin (T'.m + 1), σ.arrR 4 i.val = T'.ys i)
    {u w : Fin (T'.m + 1)} {k : Fin T'.m}
    (hu : σ.regN 3 = u.val) (hw : σ.regN 4 = w.val)
    (hk1 : σ.regN 6 = k.castSucc.val) (hk2 : σ.regN 2 = k.succ.val) :
    evalR edgeHitXExpr σ = (rayEdgeHit (T'.groundedKnot u) (T'.groundedKnot w)
      (T'.upperVertex k.castSucc) (T'.upperVertex k.succ)) 0 := by
  have hpt : ∀ i : Fin (T'.m + 1), mkPt (T'.xs i) ((T'.groundedKnot i) 1) = T'.groundedKnot i :=
    fun i ↦ point_ext (by simp [Terrain.groundedKnot_zero_x]) rfl
  have huv : ∀ i : Fin (T'.m + 1), mkPt (T'.xs i) (T'.ys i) = T'.upperVertex i :=
    fun _ ↦ point_ext (by simp) (by simp)
  rw [evalR_edgeHitXExpr_eq]
  simp only [hu, hw, hk1, hk2, hxs, hgy, hys, hpt, huv]

/-- Inner pop loop for Case (ii) chord extraction: pops `(u, w)` while
`2 ≤ regN 1 ∧ cross2(Q' u, Q' w, Q' k) ≤ 0`, computing `xEnd` (either `(rayEdgeHit (Q' u) (Q' w)
v_{k-1} v_k) 0` when `cross2 < 0`, or `T'.xs k` when `cross2 = 0`) and emitting via
`emitCase2ChordStmt`. -/
@[expose] def extractCase2PopLoop (isReflect : Bool) : Stmt false :=
  .whileLoop popLoopCond (seqList [
    .setN 3 (.load 0 (.sub (.reg 1) (.const 2))),
    .setN 4 (.load 0 (.sub (.reg 1) (.const 1))),
    .ite (.rlt (RExpr.cross2Expr (.load 2 (.reg 3)) (.load 3 (.reg 3))
        (.load 2 (.reg 4)) (.load 3 (.reg 4)) (.load 2 (.reg 2)) (.load 3 (.reg 2))) (.const 0))
      (.setR 12 edgeHitXExpr)
      (.setR 12 (.load 2 (.reg 2))),
    emitCase2ChordStmt isReflect,
    .setN 1 (.sub (.reg 1) (.const 1))
  ])

/-- Single `O(m)` monotone-stack extraction pass on the active terrain `T'` in
`(regN 0 = T'.m, arrR 2 = T'.xs, arrR 3 = Q'.y, arrR 4 = T'.ys)`. -/
@[expose] def extractCase2OnePassStmt (isReflect : Bool) : Stmt false :=
  seqList [
    .storeN 0 (.const 0) (.const 0),
    .setN 1 (.const 1),
    .setN 2 (.const 1),
    .whileLoop (.nle (.reg 2) (.reg 0)) (seqList [
      .setN 6 (.sub (.reg 2) (.const 1)),
      extractCase2PopLoop isReflect,
      .storeN 0 (.reg 1) (.reg 2),
      .setN 1 (.add (.reg 1) (.const 1)),
      .setN 2 (.add (.reg 2) (.const 1))
    ]),
    Stmt.forRange 5 (.const 0) (.sub (.reg 1) (.const 1)) (seqList [
      .setN 3 (.load 0 (.reg 5)),
      .setN 4 (.load 0 (.add (.reg 5) (.const 1))),
      .setR 12 (.load 2 (.reg 0)),
      emitCase2ChordStmt isReflect
    ])
  ]

private theorem ite_one_zero_le_one (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by
  split_ifs <;> omega

private theorem ite_one_zero_pos {p : Prop} [Decidable p] (h : p) : 0 < (if p then 1 else 0) := by
  simp [h]

/-- Exact simulation of `extractCase2PopLoop` by structural induction on the current stack `st₀`. -/
private theorem exec_extractCase2PopLoop (T : Terrain) (isReflect : Bool)
    (k : Fin (if isReflect then T.reflect else T).m) :
    let T' := if isReflect then T.reflect else T
    ∀ (st₀ : List (Fin (T'.m + 1))) (σ₀ : RealRAMState),
      (∀ i : Fin (T'.m + 1), σ₀.arrR 2 i.val = T'.xs i) →
      (∀ i : Fin (T'.m + 1), σ₀.arrR 3 i.val = (T'.groundedKnot i) 1) →
      (∀ i : Fin (T'.m + 1), σ₀.arrR 4 i.val = T'.ys i) →
      σ₀.regN 0 = T'.m → σ₀.regN 2 = k.succ.val → σ₀.regN 6 = k.castSucc.val →
      StackMatches T' st₀ σ₀ →
      (∀ j (hj : j + 1 < st₀.length), st₀[j + 1]'hj < st₀[j]'(by omega)) →
      (∀ x ∈ st₀, x < k.succ) →
      (∀ j (hj : j + 1 < st₀.length), ∀ r : Fin (T'.m + 1), r < k.succ →
        0 ≤ cross2 (T'.groundedKnot (st₀[j + 1]'hj)) (T'.groundedKnot (st₀[j]'(by omega)))
          (T'.groundedKnot r)) →
      Case2ChordPoolInv T (σ₀.regN 20) σ₀ →
      let pop := popStack T' k.succ st₀
      ∃ σ' t, Exec (extractCase2PopLoop isReflect) σ₀ σ' t ∧
        StackMatches T' pop.1 σ' ∧
        σ₀.regN 20 ≤ σ'.regN 20 ∧ σ'.regN 20 ≤ σ₀.regN 20 + pop.2.length ∧
        Case2ChordPoolInv T (σ'.regN 20) σ' ∧
        (∀ i, i < σ₀.regN 20 →
          σ'.arrR 5 i = σ₀.arrR 5 i ∧ σ'.arrR 6 i = σ₀.arrR 6 i ∧
          σ'.arrR 7 i = σ₀.arrR 7 i ∧ σ'.arrN 1 i = σ₀.arrN 1 i) ∧
        (∀ u w : Fin (T'.m + 1), (u, w) ∈ pop.2 →
          (T'.groundedKnot u) 1 < (T'.groundedKnot w) 1 →
          T'.leftX ≤ rayBaseX (T'.groundedKnot u) (T'.groundedKnot w) →
          ∃ idx, σ₀.regN 20 ≤ idx ∧ idx < σ'.regN 20 ∧
            let xE := if cross2 (T'.groundedKnot u) (T'.groundedKnot w) (T'.groundedKnot k.succ) < 0
              then (rayEdgeHit (T'.groundedKnot u) (T'.groundedKnot w)
                (T'.upperVertex k.castSucc) (T'.upperVertex k.succ)) 0
              else T'.xs k.succ
            let aVal := rayBaseX (T'.groundedKnot u) (T'.groundedKnot w)
            let mVal := ((T'.groundedKnot w) 1 - (T'.groundedKnot u) 1) /
              ((T'.groundedKnot w) 0 - (T'.groundedKnot u) 0)
            σ'.arrR 5 idx = (if isReflect then -xE else xE) ∧
            σ'.arrR 6 idx = (if isReflect then -aVal else aVal) ∧
            σ'.arrR 7 idx = halfAngleParam mVal ∧
            σ'.arrN 1 idx = (if isReflect then 0 else 1)) ∧
        (∀ r : Fin 32, r ≠ 1 → r ≠ 3 → r ≠ 4 → r ≠ 20 → σ'.regN r = σ₀.regN r) ∧
        (∀ r : Fin 32, r.val < 12 → σ'.regR r = σ₀.regR r) ∧
        (∀ id : Fin 16, id ≠ 5 → id ≠ 6 → id ≠ 7 →
          σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
        (∀ id : Fin 16, id ≠ 1 → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
        σ'.highR 5 ≤ max (σ₀.highR 5) (σ'.regN 20) ∧
        σ'.highR 6 ≤ max (σ₀.highR 6) (σ'.regN 20) ∧
        σ'.highR 7 ≤ max (σ₀.highR 7) (σ'.regN 20) ∧
        σ'.highN 1 ≤ max (σ₀.highN 1) (σ'.regN 20) ∧
        t ≤ 300 * pop.2.length + 50 := by
  intro T' st₀
  induction st₀ with
  | nil =>
    intro σ₀ _ _ _ _ _ _ hst _ _ _ hpool
    have hcf : evalB popLoopCond σ₀ = false := by simp [evalB_popLoopCond, hst.1]
    have hc : 1 + costB popLoopCond ≤ 50 := by decide
    exact ⟨σ₀, _, .whileFalse hcf, hst, le_refl _, by simp, hpool,
      fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ h ↦ by simp at h,
      fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
      le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
        by simp; omega⟩
  | cons w tl ih =>
    cases tl with
    | nil =>
      intro σ₀ _ _ _ _ _ _ hst _ _ _ hpool
      have hcf : evalB popLoopCond σ₀ = false := by simp [evalB_popLoopCond, hst.1]
      have hc : 1 + costB popLoopCond ≤ 50 := by decide
      exact ⟨σ₀, _, .whileFalse hcf, hst, le_refl _, by simp, hpool,
        fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ h ↦ by simp at h,
        fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
        le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
        by simp; omega⟩
    | cons u rest =>
      intro σ₀ hxs hgy hys hN0 hN2 hN6 hst hstr hlt_k hlow hpool
      have htop : σ₀.regN 1 = rest.length + 2 := by simpa using hst.1
      have hst_w : σ₀.arrN 0 (rest.length + 1) = w.val := by
        have h := hst.2 (rest.length + 1) (by simp)
        have e : (w :: u :: rest).length - 1 - (rest.length + 1) = 0 := by simp
        simpa [e] using h
      have hst_u : σ₀.arrN 0 rest.length = u.val := by
        have h := hst.2 rest.length (by simp)
        have e : (w :: u :: rest).length - 1 - rest.length = 1 := by simp
        simpa [e] using h
      have hpt : ∀ i : Fin (T'.m + 1),
          mkPt (T'.xs i) ((T'.groundedKnot i) 1) = T'.groundedKnot i :=
        fun i ↦ point_ext (by simp [Terrain.groundedKnot_zero_x]) rfl
      have hcond_eq : evalB popLoopCond σ₀ =
          decide (cross2 (T'.groundedKnot u) (T'.groundedKnot w) (T'.groundedKnot k.succ) ≤ 0) := by
        simp only [evalB_popLoopCond, htop, hN2]
        have h1 : rest.length + 2 - 2 = rest.length := by omega
        have h2 : rest.length + 2 - 1 = rest.length + 1 := by omega
        rw [h1, h2, hst_u, hst_w, hxs u, hgy u, hxs w, hgy w, hxs k.succ, hgy k.succ,
          hpt u, hpt w, hpt k.succ]
        have hge2 : 2 ≤ rest.length + 2 := by omega
        simp [hge2]
      by_cases hcr : cross2 (T'.groundedKnot u) (T'.groundedKnot w) (T'.groundedKnot k.succ) ≤ 0
      · have hct : evalB popLoopCond σ₀ = true := by rw [hcond_eq, decide_eq_true hcr]
        let s1 := σ₀.writeRegN 3 u.val
        let s2 := s1.writeRegN 4 w.val
        have e1 : Exec (b := false) (.setN 3 (.load 0 (.sub (.reg 1) (.const 2)))) σ₀ s1
            (1 + costN (.load 0 (.sub (.reg 1) (.const 2)))) := by
          have hv : evalN (.load 0 (.sub (.reg 1) (.const 2))) σ₀ = u.val := by
            simp [evalN, htop, hst_u]
          dsimp only [s1]; rw [← hv]; exact .setN _ _ _
        have e2 : Exec (b := false) (.setN 4 (.load 0 (.sub (.reg 1) (.const 1)))) s1 s2
            (1 + costN (.load 0 (.sub (.reg 1) (.const 1)))) := by
          have hv : evalN (.load 0 (.sub (.reg 1) (.const 1))) s1 = w.val := by
            simp [evalN, s1, htop, hst_w]
          dsimp only [s2]; rw [← hv]; exact .setN _ _ _
        let xEndVal :=
          if cross2 (T'.groundedKnot u) (T'.groundedKnot w) (T'.groundedKnot k.succ) < 0
          then (rayEdgeHit (T'.groundedKnot u) (T'.groundedKnot w)
            (T'.upperVertex k.castSucc) (T'.upperVertex k.succ)) 0
          else T'.xs k.succ
        let s3 := s2.writeRegR 12 xEndVal
        have h3_eq : s2.regN 3 = u.val := by simp [s2, s1]
        have h4_eq : s2.regN 4 = w.val := by simp [s2]
        have h2_eq : s2.regN 2 = k.succ.val := by simp [s2, s1, hN2]
        have h6_eq : s2.regN 6 = k.castSucc.val := by simp [s2, s1, hN6]
        let crExpr : RExpr := RExpr.cross2Expr (.load 2 (.reg 3)) (.load 3 (.reg 3))
          (.load 2 (.reg 4)) (.load 3 (.reg 4)) (.load 2 (.reg 2)) (.load 3 (.reg 2))
        have e3 : ∃ t3, Exec (b := false)
            (.ite (.rlt crExpr (.const 0)) (.setR 12 edgeHitXExpr) (.setR 12 (.load 2 (.reg 2))))
            s2 s3 t3 ∧ t3 ≤ 140 := by
          have hcr_eval : evalR crExpr s2 =
              cross2 (T'.groundedKnot u) (T'.groundedKnot w) (T'.groundedKnot k.succ) := by
            simp only [crExpr, evalR_cross2, evalR, evalN, h3_eq, h4_eq, h2_eq]
            change cross2 (mkPt (σ₀.arrR 2 u.val) (σ₀.arrR 3 u.val))
              (mkPt (σ₀.arrR 2 w.val) (σ₀.arrR 3 w.val))
              (mkPt (σ₀.arrR 2 k.succ.val) (σ₀.arrR 3 k.succ.val)) = _
            rw [hxs u, hgy u, hxs w, hgy w, hxs k.succ, hgy k.succ, hpt u, hpt w, hpt k.succ]
          by_cases hneg :
              cross2 (T'.groundedKnot u) (T'.groundedKnot w) (T'.groundedKnot k.succ) < 0
          · have hc : evalB (.rlt crExpr (.const 0)) s2 = true := by
              rw [evalB_rlt, hcr_eval]; exact decide_eq_true hneg
            have hv : evalR edgeHitXExpr s2 = xEndVal := by
              rw [evalR_edgeHitXExpr (σ := s2) (fun i ↦ hxs i) (fun i ↦ hgy i) (fun i ↦ hys i)
                h3_eq h4_eq h6_eq h2_eq]
              simp only [xEndVal, hneg, ↓reduceIte]
            exact ⟨_, .iteTrue hc (by dsimp only [s3]; rw [← hv]; exact .setR _ _ _), by decide⟩
          · have hc : evalB (.rlt crExpr (.const 0)) s2 = false := by
              rw [evalB_rlt, hcr_eval]; exact decide_eq_false hneg
            have hv : evalR (.load 2 (.reg 2)) s2 = xEndVal := by
              have ha : s2.arrR 2 k.succ.val = T'.xs k.succ := hxs k.succ
              simp only [evalR, evalN, h2_eq, ha, xEndVal, hneg, ↓reduceIte]
            exact ⟨_, .iteFalse hc (by dsimp only [s3]; rw [← hv]; exact .setR _ _ _), by decide⟩
        obtain ⟨t3, e3', ht3⟩ := e3
        have huw : u < w := hstr 0 (by simp)
        have hwk : w < k.succ := hlt_k w (by simp)
        have habove_uw : ∀ r : Fin (T'.m + 1), r < k.succ →
            0 ≤ cross2 (T'.groundedKnot u) (T'.groundedKnot w) (T'.groundedKnot r) :=
          hlow 0 (by simp)
        have hmk : (T'.groundedKnot u) 1 < (T'.groundedKnot w) 1 →
            T'.leftX ≤ rayBaseX (T'.groundedKnot u) (T'.groundedKnot w) →
            ∃ L : Case2LeftChord T', L.xEnd = xEndVal ∧
              L.a = rayBaseX (T'.groundedKnot u) (T'.groundedKnot w) ∧
              L.slope = ((T'.groundedKnot w) 1 - (T'.groundedKnot u) 1) /
                ((T'.groundedKnot w) 0 - (T'.groundedKnot u) 0) := by
          intro hy hbase
          let L0 := poppedTripleToLeftChord huw hwk hy hbase hcr habove_uw
          obtain ⟨ha_L, hx_L, hcol⟩ := poppedTripleToLeftChord_spec huw hwk hy hbase hcr habove_uw
          have hkm : (⟨k.succ.val - 1, by
              simp only [Fin.val_succ]; exact Nat.lt_succ_of_lt k.isLt⟩ : Fin (T'.m + 1)) =
              k.castSucc :=
            Fin.ext (by simp [Fin.val_succ])
          have hx_L' : L0.xEnd = xEndVal := by
            simpa only [L0, xEndVal, hkm] using hx_L
          exact ⟨L0, hx_L', ha_L, leftChord_slope_eq_pair huw hy ha_L hcol⟩
        obtain ⟨s4, t4, e4, hN20_4, hpool4, hpres4, hemit4, hRN4, hRR4, hAR4, hAN4,
          hH4_5, hH4_6, hH4_7, hH4_N1, ht4⟩ :=
          exec_emitCase2ChordStmt T isReflect (σ₀ := s3) huw
            (fun i ↦ hxs i) (fun i ↦ hgy i) h3_eq h4_eq (by simp [s3]) hpool hmk
        let s5 := s4.writeRegN 1 (rest.length + 1)
        have e5 : Exec (b := false) (.setN 1 (.sub (.reg 1) (.const 1))) s4 s5 4 := by
          have hv : evalN (.sub (.reg 1) (.const 1)) s4 = rest.length + 1 := by
            simp [evalN, hRN4 1 (by decide), s3, s2, s1, htop]
          dsimp only [s5]; rw [← hv]; exact .setN _ _ _
        have hst5 : StackMatches T' (u :: rest) s5 := by
          refine ⟨by simp [s5], fun idx hi ↦ ?_⟩
          have h0_eq : s5.arrN 0 = σ₀.arrN 0 := (hAN4 0 (by decide)).1
          rw [h0_eq]
          have h := hst.2 idx (by simp only [List.length_cons] at hi ⊢; omega)
          have h1 : (w :: u :: rest).length - 1 - idx < (w :: u :: rest).length := by
            simp only [List.length_cons] at hi ⊢; omega
          have h2 : (u :: rest).length - 1 - idx < (u :: rest).length := by
            simp only [List.length_cons] at hi ⊢; omega
          have hEq : (w :: u :: rest)[(w :: u :: rest).length - 1 - idx]'h1 =
              (u :: rest)[(u :: rest).length - 1 - idx]'h2 := by
            have he : (w :: u :: rest).length - 1 - idx = ((u :: rest).length - 1 - idx) + 1 := by
              simp only [List.length_cons] at hi ⊢; omega
            simp only [he, List.getElem_cons_succ]
          rwa [hEq] at h
        obtain ⟨σ', tr, er, hst', hN20_ge', hN20_le', hpool', hpres', hcap', hRN', hRR', hAR',
          hAN', hH5', hH6', hH7', hHN1', htr⟩ :=
          ih s5
            (fun i ↦ by rw [show s5.arrR 2 = σ₀.arrR 2 from (hAR4 2 (by decide) (by decide)
              (by decide)).1]; exact hxs i)
            (fun i ↦ by rw [show s5.arrR 3 = σ₀.arrR 3 from (hAR4 3 (by decide) (by decide)
              (by decide)).1]; exact hgy i)
            (fun i ↦ by rw [show s5.arrR 4 = σ₀.arrR 4 from (hAR4 4 (by decide) (by decide)
              (by decide)).1]; exact hys i)
            (by simp [s5, hRN4 0 (by decide), s3, s2, s1, hN0])
            (by simp [s5, hRN4 2 (by decide), s3, s2, s1, hN2])
            (by simp [s5, hRN4 6 (by decide), s3, s2, s1, hN6])
            hst5
            (fun j hj ↦ hstr (j + 1) (by simp only [List.length_cons] at hj ⊢; omega))
            (fun x hx ↦ hlt_k x (List.mem_cons_of_mem w hx))
            (fun j hj r hr ↦ hlow (j + 1) (by simp only [List.length_cons] at hj ⊢; omega) r hr)
            hpool4
        have hpop_eq : popStack T' k.succ (w :: u :: rest) =
            ((popStack T' k.succ (u :: rest)).1,
              (u, w) :: (popStack T' k.succ (u :: rest)).2) := by
          rw [popStack_cons_cons]; simp only [hcr, ↓reduceIte]
        have hN20_5 : s5.regN 20 = s4.regN 20 := by simp [s5]
        have hN20_0 : s3.regN 20 = σ₀.regN 20 := rfl
        have hN20_5_le : s5.regN 20 ≤ σ₀.regN 20 + 1 := by
          rw [hN20_5, hN20_4, hN20_0]
          exact Nat.add_le_add_left (ite_one_zero_le_one _) _
        have hcost_c : 1 + costB popLoopCond ≤ 50 := by decide
        have hc1 : 1 + costN (.load 0 (.sub (.reg 1) (.const 2))) ≤ 10 := by decide
        have hc2 : 1 + costN (.load 0 (.sub (.reg 1) (.const 1))) ≤ 10 := by decide
        refine ⟨σ', _, .whileTrue hct (.seq e1 (.seq e2 (.seq e3' (.seq e4 e5)))) er,
          by rw [hpop_eq]; exact hst',
          by rw [hN20_5, hN20_4, hN20_0] at hN20_ge'; omega,
          by rw [hpop_eq]; simp only [List.length_cons]; omega,
          hpool',
          fun i hi ↦ by
            have hi5 : i < s5.regN 20 := by rw [hN20_5, hN20_4, hN20_0]; omega
            obtain ⟨p5, p6, p7, pn1⟩ := hpres' i hi5
            obtain ⟨q5, q6, q7, qn1⟩ := hpres4 i hi
            exact ⟨p5.trans q5, p6.trans q6, p7.trans q7, pn1.trans qn1⟩,
          ?_,
          fun r h1 h3 h4 h20 ↦ by
            rw [hRN' r h1 h3 h4 h20]; simp [s5, h1, hRN4 r h20, s3, s2, s1, h3, h4],
          fun r hr ↦ by
            have h12 : r ≠ 12 := fun h ↦ by subst h; omega
            rw [hRR' r hr]; change s4.regR r = σ₀.regR r
            rw [hRR4 r (by omega)]; simp [s3, s2, s1, h12],
          fun id h5 h6 h7 ↦ ⟨(hAR' id h5 h6 h7).1.trans (hAR4 id h5 h6 h7).1,
            (hAR' id h5 h6 h7).2.trans (hAR4 id h5 h6 h7).2⟩,
          fun id h1 ↦ ⟨(hAN' id h1).1.trans (hAN4 id h1).1, (hAN' id h1).2.trans (hAN4 id h1).2⟩,
          hH5'.trans (max_le (hH4_5.trans (max_le_max_left _ (by omega))) (le_max_right _ _)),
          hH6'.trans (max_le (hH4_6.trans (max_le_max_left _ (by omega))) (le_max_right _ _)),
          hH7'.trans (max_le (hH4_7.trans (max_le_max_left _ (by omega))) (le_max_right _ _)),
          hHN1'.trans (max_le (hH4_N1.trans (max_le_max_left _ (by omega))) (le_max_right _ _)),
          by rw [hpop_eq]; simp only [List.length_cons]; omega⟩
        intro u' w' hmem hy' hbase'
        rw [hpop_eq] at hmem
        rcases List.mem_cons.mp hmem with heq | htail
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hem : (T'.groundedKnot u') 1 < (T'.groundedKnot w') 1 ∧
              T'.leftX ≤ rayBaseX (T'.groundedKnot u') (T'.groundedKnot w') := ⟨hy', hbase'⟩
          have hlt5 : σ₀.regN 20 < s5.regN 20 := by
            rw [hN20_5, hN20_4, hN20_0]
            exact Nat.lt_add_of_pos_right (ite_one_zero_pos hem)
          obtain ⟨p5, p6, p7, pn1⟩ := hpres' (σ₀.regN 20) hlt5
          obtain ⟨q5, q6, q7, qn1⟩ := hemit4 hem
          exact ⟨σ₀.regN 20, le_refl _, lt_of_lt_of_le hlt5 hN20_ge',
            p5.trans q5, p6.trans q6, p7.trans q7, pn1.trans qn1⟩
        · obtain ⟨idx, hi1, hi2, hres⟩ := hcap' u' w' htail hy' hbase'
          exact ⟨idx, by rw [hN20_5, hN20_4, hN20_0] at hi1; omega, hi2, hres⟩
      · have hcf : evalB popLoopCond σ₀ = false := by rw [hcond_eq, decide_eq_false hcr]
        have hpop_eq : popStack T' k.succ (w :: u :: rest) = (w :: u :: rest, []) := by
          rw [popStack_cons_cons]; simp only [hcr, ↓reduceIte]
        have hc : 1 + costB popLoopCond ≤ 50 := by decide
        exact ⟨σ₀, _, .whileFalse hcf, by rw [hpop_eq]; exact hst, le_refl _,
          by rw [hpop_eq]; simp, hpool, fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩,
          fun _ _ h ↦ by rw [hpop_eq] at h; simp at h,
          fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
          le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
          by rw [hpop_eq]; simp; omega⟩

/-- Phase 3 helper: final-stack `forRange` loop emitting all right-wall chords from `st`. -/
private theorem exec_extractCase2WallLoop (T : Terrain) (isReflect : Bool)
    (st : List (Fin ((if isReflect then T.reflect else T).m + 1))) (σ₁ : RealRAMState) :
    let T' := if isReflect then T.reflect else T
    σ₁.regN 0 = T'.m →
    (∀ i : Fin (T'.m + 1), σ₁.arrR 2 i.val = T'.xs i) →
    (∀ i : Fin (T'.m + 1), σ₁.arrR 3 i.val = (T'.groundedKnot i) 1) →
    StackMatches T' st σ₁ →
    (∀ j (hj : j + 1 < st.length), st[j + 1]'hj < st[j]'(by omega)) →
    (∀ j (hj : j + 1 < st.length) (r : Fin (T'.m + 1)),
      0 ≤ cross2 (T'.groundedKnot (st[j + 1]'hj)) (T'.groundedKnot (st[j]'(by omega)))
        (T'.groundedKnot r)) →
    Case2ChordPoolInv T (σ₁.regN 20) σ₁ →
    ∃ σf tf, Exec (Stmt.forRange 5 (.const 0) (.sub (.reg 1) (.const 1)) (seqList [
        .setN 3 (.load 0 (.reg 5)), .setN 4 (.load 0 (.add (.reg 5) (.const 1))),
        .setR 12 (.load 2 (.reg 0)), emitCase2ChordStmt isReflect])) σ₁ σf tf ∧
      σ₁.regN 20 ≤ σf.regN 20 ∧ σf.regN 20 ≤ σ₁.regN 20 + (st.length - 1) ∧
      Case2ChordPoolInv T (σf.regN 20) σf ∧
      (∀ i, i < σ₁.regN 20 →
        σf.arrR 5 i = σ₁.arrR 5 i ∧ σf.arrR 6 i = σ₁.arrR 6 i ∧
        σf.arrR 7 i = σ₁.arrR 7 i ∧ σf.arrN 1 i = σ₁.arrN 1 i) ∧
      (∀ j (hj : j + 1 < st.length),
        let u := st[j + 1]'hj
        let w := st[j]'(by omega)
        (T'.groundedKnot u) 1 < (T'.groundedKnot w) 1 →
        T'.leftX ≤ rayBaseX (T'.groundedKnot u) (T'.groundedKnot w) →
        ∃ idx, σ₁.regN 20 ≤ idx ∧ idx < σf.regN 20 ∧
          let aVal := rayBaseX (T'.groundedKnot u) (T'.groundedKnot w)
          let mVal := ((T'.groundedKnot w) 1 - (T'.groundedKnot u) 1) /
            ((T'.groundedKnot w) 0 - (T'.groundedKnot u) 0)
          σf.arrR 5 idx = (if isReflect then -T'.rightX else T'.rightX) ∧
          σf.arrR 6 idx = (if isReflect then -aVal else aVal) ∧
          σf.arrR 7 idx = halfAngleParam mVal ∧
          σf.arrN 1 idx = (if isReflect then 0 else 1)) ∧
      (∀ r : Fin 32, r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 20 → σf.regN r = σ₁.regN r) ∧
      (∀ r : Fin 32, r.val < 12 → σf.regR r = σ₁.regR r) ∧
      (∀ id : Fin 16, id ≠ 5 → id ≠ 6 → id ≠ 7 →
        σf.arrR id = σ₁.arrR id ∧ σf.highR id = σ₁.highR id) ∧
      (∀ id : Fin 16, id ≠ 1 → σf.arrN id = σ₁.arrN id ∧ σf.highN id = σ₁.highN id) ∧
      σf.highR 5 ≤ max (σ₁.highR 5) (σf.regN 20) ∧
      σf.highR 6 ≤ max (σ₁.highR 6) (σf.regN 20) ∧
      σf.highR 7 ≤ max (σ₁.highR 7) (σf.regN 20) ∧
      σf.highN 1 ≤ max (σ₁.highN 1) (σf.regN 20) ∧
      tf ≤ 120 * (st.length - 1) + 20 := by
  intro T' hN0_1 hxs1 hgy1 hst1' hstr habove hpool1
  let WallInv : ℕ → RealRAMState → Prop := fun p σ ↦
    σ₁.regN 20 ≤ σ.regN 20 ∧ σ.regN 20 ≤ σ₁.regN 20 + p ∧
    Case2ChordPoolInv T (σ.regN 20) σ ∧
    (∀ i, i < σ₁.regN 20 →
      σ.arrR 5 i = σ₁.arrR 5 i ∧ σ.arrR 6 i = σ₁.arrR 6 i ∧
      σ.arrR 7 i = σ₁.arrR 7 i ∧ σ.arrN 1 i = σ₁.arrN 1 i) ∧
    (∀ q, q < p → ∀ hq2 : q < st.length - 1,
      let u := st[(st.length - 2 - q) + 1]'(by omega)
      let w := st[st.length - 2 - q]'(by omega)
      (T'.groundedKnot u) 1 < (T'.groundedKnot w) 1 →
      T'.leftX ≤ rayBaseX (T'.groundedKnot u) (T'.groundedKnot w) →
      ∃ idx, σ₁.regN 20 ≤ idx ∧ idx < σ.regN 20 ∧
        let aVal := rayBaseX (T'.groundedKnot u) (T'.groundedKnot w)
        let mVal := ((T'.groundedKnot w) 1 - (T'.groundedKnot u) 1) /
          ((T'.groundedKnot w) 0 - (T'.groundedKnot u) 0)
        σ.arrR 5 idx = (if isReflect then -T'.rightX else T'.rightX) ∧
        σ.arrR 6 idx = (if isReflect then -aVal else aVal) ∧
        σ.arrR 7 idx = halfAngleParam mVal ∧
        σ.arrN 1 idx = (if isReflect then 0 else 1)) ∧
    (∀ r : Fin 32, r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 20 → σ.regN r = σ₁.regN r) ∧
    (∀ r : Fin 32, r.val < 12 → σ.regR r = σ₁.regR r) ∧
    (∀ id : Fin 16, id ≠ 5 → id ≠ 6 → id ≠ 7 →
      σ.arrR id = σ₁.arrR id ∧ σ.highR id = σ₁.highR id) ∧
    (∀ id : Fin 16, id ≠ 1 → σ.arrN id = σ₁.arrN id ∧ σ.highN id = σ₁.highN id) ∧
    σ.highR 5 ≤ max (σ₁.highR 5) (σ.regN 20) ∧
    σ.highR 6 ≤ max (σ₁.highR 6) (σ.regN 20) ∧
    σ.highR 7 ≤ max (σ₁.highR 7) (σ.regN 20) ∧
    σ.highN 1 ≤ max (σ₁.highN 1) (σ.regN 20)
  have hfor := exec_forRange (r := 5) (lo := .const 0) (hi := .sub (.reg 1) (.const 1))
    (body := seqList [
      .setN 3 (.load 0 (.reg 5)), .setN 4 (.load 0 (.add (.reg 5) (.const 1))),
      .setR 12 (.load 2 (.reg 0)), emitCase2ChordStmt isReflect])
    WallInv 105 σ₁ (by simp [evalN]) (by simp [evalN])
    ⟨le_refl _, by simp [evalN], hpool1, fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩,
      fun _ h _ ↦ by simp [evalN] at h, fun r _ _ h5 _ ↦ by simp [h5],
      fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
      le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
    (fun p σ _ hp_lt hp_reg _ ⟨hge_w, hle_w, hpool_w, hpres_w, hdone_w, hRN_w, hRR_w, hAR_w,
      hAN_w, hH5_w, hH6_w, hH7_w, hHN1_w⟩ ↦ by
      have hp_bd : p < st.length - 1 := by simpa [evalN, hst1'.1] using hp_lt
      let j := st.length - 2 - p
      have hj_lt : j + 1 < st.length := by dsimp only [j]; omega
      let u := st[j + 1]'hj_lt
      let w := st[j]'(by omega)
      have hu_arr : σ.arrN 0 p = u.val := by
        rw [(hAN_w 0 (by decide)).1]
        have h := hst1'.2 p (by omega)
        have e : st.length - 1 - p = j + 1 := by dsimp only [j]; omega
        simpa only [u, e] using h
      have hw_arr : σ.arrN 0 (p + 1) = w.val := by
        rw [(hAN_w 0 (by decide)).1]
        have h := hst1'.2 (p + 1) (by omega)
        have e : st.length - 1 - (p + 1) = j := by dsimp only [j]; omega
        simpa only [w, e] using h
      have hxs_w : ∀ i : Fin (T'.m + 1), σ.arrR 2 i.val = T'.xs i := fun i ↦ by
        rw [(hAR_w 2 (by decide) (by decide) (by decide)).1]; exact hxs1 i
      have hgy_w : ∀ i : Fin (T'.m + 1), σ.arrR 3 i.val = (T'.groundedKnot i) 1 := fun i ↦ by
        rw [(hAR_w 3 (by decide) (by decide) (by decide)).1]; exact hgy1 i
      have hN0_w : σ.regN 0 = T'.m :=
        (hRN_w 0 (by decide) (by decide) (by decide) (by decide)).trans hN0_1
      let a1 := σ.writeRegN 3 u.val
      let a2 := a1.writeRegN 4 w.val
      let a3 := a2.writeRegR 12 T'.rightX
      have ea1 : Exec (b := false) (.setN 3 (.load 0 (.reg 5))) σ a1 3 := by
        have hv : evalN (.load 0 (.reg 5)) σ = u.val := by simp [evalN, hp_reg, hu_arr]
        dsimp only [a1]; rw [← hv]; exact .setN _ _ _
      have ea2 : Exec (b := false) (.setN 4 (.load 0 (.add (.reg 5) (.const 1)))) a1 a2 5 := by
        have hv : evalN (.load 0 (.add (.reg 5) (.const 1))) a1 = w.val := by
          simp [evalN, a1, hp_reg, hw_arr]
        dsimp only [a2]; rw [← hv]; exact .setN _ _ _
      have ea3 : Exec (b := false) (.setR 12 (.load 2 (.reg 0))) a2 a3 3 := by
        have hv : evalR (.load 2 (.reg 0)) a2 = T'.rightX := by
          have h0 : a2.regN 0 = T'.m := by simp [a2, a1, hN0_w]
          have h2 : a2.arrR 2 T'.m = T'.rightX := hxs_w (Fin.last T'.m)
          simp only [evalR, evalN, h0, h2]
        dsimp only [a3]; rw [← hv]; exact .setR _ _ _
      have huw : u < w := hstr j hj_lt
      have habove_uw : ∀ r : Fin (T'.m + 1),
          0 ≤ cross2 (T'.groundedKnot u) (T'.groundedKnot w) (T'.groundedKnot r) :=
        fun r ↦ habove j hj_lt r
      have hmk : (T'.groundedKnot u) 1 < (T'.groundedKnot w) 1 →
          T'.leftX ≤ rayBaseX (T'.groundedKnot u) (T'.groundedKnot w) →
          ∃ L : Case2LeftChord T', L.xEnd = T'.rightX ∧
            L.a = rayBaseX (T'.groundedKnot u) (T'.groundedKnot w) ∧
            L.slope = ((T'.groundedKnot w) 1 - (T'.groundedKnot u) 1) /
              ((T'.groundedKnot w) 0 - (T'.groundedKnot u) 0) := by
        intro hy hbase
        let L0 := wallEdgeToLeftChord huw hy hbase habove_uw
        obtain ⟨ha_L, hx_L, hcol⟩ := wallEdgeToLeftChord_spec huw hy hbase habove_uw
        exact ⟨L0, hx_L, ha_L, leftChord_slope_eq_pair huw hy ha_L hcol⟩
      obtain ⟨a4, t4, ea4, hN20_4, hpool4, hpres4, hemit4, hRN4, hRR4, hAR4, hAN4,
        hH4_5, hH4_6, hH4_7, hH4_N1, ht4⟩ :=
        exec_emitCase2ChordStmt T isReflect (σ₀ := a3) huw
          (fun i ↦ hxs_w i) (fun i ↦ hgy_w i) (by simp [a3, a2, a1]) (by simp [a3, a2])
          (by simp [a3]) hpool_w hmk
      have hN20_3 : a3.regN 20 = σ.regN 20 := rfl
      have hN20_ge4 : σ.regN 20 ≤ a4.regN 20 := by rw [hN20_4, hN20_3]; omega
      have hN20_le4 : a4.regN 20 ≤ σ.regN 20 + 1 := by
        rw [hN20_4, hN20_3]
        exact Nat.add_le_add_left (ite_one_zero_le_one _) _
      have hN1_4 : a4.regN 1 = σ₁.regN 1 := by
        rw [hRN4 1 (by decide)]; simp [a3, a2, a1, hRN_w 1 (by decide) (by decide) (by decide)
          (by decide)]
      refine ⟨a4, _, .seq ea1 (.seq ea2 (.seq ea3 ea4)), by omega,
        by rw [hRN4 5 (by decide)]; simp [a3, a2, a1, hp_reg],
        by simp [evalN, hN1_4], by simp [evalN, hN1_4],
        hge_w.trans hN20_ge4, by change a4.regN 20 ≤ σ₁.regN 20 + (p + 1); omega,
        hpool4,
        fun i hi ↦ by
          obtain ⟨p5, p6, p7, pn1⟩ := hpres4 i (lt_of_lt_of_le hi hge_w)
          obtain ⟨q5, q6, q7, qn1⟩ := hpres_w i hi
          exact ⟨p5.trans q5, p6.trans q6, p7.trans q7, pn1.trans qn1⟩,
        ?_,
        fun r h3 h4 h5 h20 ↦ by
          simp [h5, hRN4 r h20, a3, a2, a1, h3, h4, hRN_w r h3 h4 h5 h20],
        fun r hr ↦ by
          have h12 : r ≠ 12 := fun h ↦ by subst h; omega
          change a4.regR r = σ₁.regR r
          rw [hRR4 r (by omega)]; simp [a3, a2, a1, h12, hRR_w r hr],
        fun id h5 h6 h7 ↦ ⟨(hAR4 id h5 h6 h7).1.trans (hAR_w id h5 h6 h7).1,
          (hAR4 id h5 h6 h7).2.trans (hAR_w id h5 h6 h7).2⟩,
        fun id h1 ↦ ⟨(hAN4 id h1).1.trans (hAN_w id h1).1, (hAN4 id h1).2.trans (hAN_w id h1).2⟩,
        hH4_5.trans (max_le (hH5_w.trans (max_le_max_left _ hN20_ge4)) (le_max_right _ _)),
        hH4_6.trans (max_le (hH6_w.trans (max_le_max_left _ hN20_ge4)) (le_max_right _ _)),
        hH4_7.trans (max_le (hH7_w.trans (max_le_max_left _ hN20_ge4)) (le_max_right _ _)),
        hH4_N1.trans (max_le (hHN1_w.trans (max_le_max_left _ hN20_ge4)) (le_max_right _ _))⟩
      intro q hq1 hq2
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq1 with hlt | heq
      · intro hy' hbase'
        obtain ⟨idx, hi1, hi2, r5, r6, r7, rn1⟩ := hdone_w q hlt hq2 hy' hbase'
        obtain ⟨p5, p6, p7, pn1⟩ := hpres4 idx hi2
        exact ⟨idx, hi1, lt_of_lt_of_le hi2 hN20_ge4, p5.trans r5, p6.trans r6, p7.trans r7,
          pn1.trans rn1⟩
      · subst heq
        intro hy' hbase'
        have hem : (T'.groundedKnot u) 1 < (T'.groundedKnot w) 1 ∧
            T'.leftX ≤ rayBaseX (T'.groundedKnot u) (T'.groundedKnot w) := ⟨hy', hbase'⟩
        obtain ⟨q5, q6, q7, qn1⟩ := hemit4 hem
        have hlt4 : σ.regN 20 < a4.regN 20 := by
          rw [hN20_4, hN20_3]
          exact Nat.lt_add_of_pos_right (ite_one_zero_pos hem)
        exact ⟨σ.regN 20, hge_w, hlt4, q5, q6, q7, qn1⟩)
  obtain ⟨σf, tf, hef, ⟨hge_f, hle_f, hpool_f, hpres_f, hdone_f, hRN_f, hRR_f, hAR_f, hAN_f,
    hH5_f, hH6_f, hH7_f, hHN1_f⟩, _, htf⟩ := hfor
  have hev2 : evalN (.sub (.reg 1) (.const 1)) σ₁ = st.length - 1 := by simp [evalN, hst1'.1]
  rw [hev2] at hle_f
  refine ⟨σf, tf, hef, hge_f, hle_f, hpool_f, hpres_f, ?_, hRN_f, hRR_f, hAR_f, hAN_f,
    hH5_f, hH6_f, hH7_f, hHN1_f, ?_⟩
  · intro j hj; dsimp only; intro hy' hbase'
    let q := st.length - 2 - j
    have hq_lt : q < evalN (.sub (.reg 1) (.const 1)) σ₁ := by rw [hev2]; dsimp only [q]; omega
    have hj_eq : st.length - 2 - q = j := by dsimp only [q]; omega
    obtain ⟨idx, hi1, hi2, r5, r6, r7, rn1⟩ :=
      hdone_f q hq_lt (by rw [hev2] at hq_lt; exact hq_lt) (by simpa only [hj_eq] using hy')
        (by simpa only [hj_eq] using hbase')
    exact ⟨idx, hi1, hi2, by simpa only [hj_eq] using r5, by simpa only [hj_eq] using r6,
      by simpa only [hj_eq] using r7, by simpa only [hj_eq] using rn1⟩
  · have hc1 : costN (.const 0) = 1 := rfl
    have hc2 : costN (.sub (.reg 1) (.const 1)) = 3 := rfl
    have hev1 : evalN (.const 0) σ₁ = 0 := rfl
    rw [hc1, hc2, hev1, hev2] at htf; omega

/-- Loop invariant for the outer monotone-stack sweep in `extractCase2OnePassStmt`. -/
private def Case2OuterInv (T : Terrain) (isReflect : Bool) (T' : Terrain)
    (σ₀ σ : RealRAMState) : Prop :=
  ∃ hk_le : σ.regN 2 ≤ T'.m + 1,
    1 ≤ σ.regN 2 ∧ σ.regN 0 = T'.m ∧
    StackMatches T' (runMonotoneStack T' (σ.regN 2) hk_le).1 σ ∧
    σ₀.regN 20 ≤ σ.regN 20 ∧
    σ.regN 20 + (runMonotoneStack T' (σ.regN 2) hk_le).1.length ≤ σ₀.regN 20 + σ.regN 2 ∧
    Case2ChordPoolInv T (σ.regN 20) σ ∧
    (∀ i, i < σ₀.regN 20 →
      σ.arrR 5 i = σ₀.arrR 5 i ∧ σ.arrR 6 i = σ₀.arrR 6 i ∧
      σ.arrR 7 i = σ₀.arrR 7 i ∧ σ.arrN 1 i = σ₀.arrN 1 i) ∧
    (∀ u w k : Fin (T'.m + 1), (u, w, k) ∈ (runMonotoneStack T' (σ.regN 2) hk_le).2.1 →
      (T'.groundedKnot u) 1 < (T'.groundedKnot w) 1 →
      T'.leftX ≤ rayBaseX (T'.groundedKnot u) (T'.groundedKnot w) →
      ∀ hk1 : 1 ≤ k.val,
      ∃ idx, σ₀.regN 20 ≤ idx ∧ idx < σ.regN 20 ∧
        let xE := if cross2 (T'.groundedKnot u) (T'.groundedKnot w) (T'.groundedKnot k) < 0
          then (rayEdgeHit (T'.groundedKnot u) (T'.groundedKnot w)
            (T'.upperVertex ⟨k.val - 1, by omega⟩) (T'.upperVertex k)) 0
          else T'.xs k
        let aVal := rayBaseX (T'.groundedKnot u) (T'.groundedKnot w)
        let mVal := ((T'.groundedKnot w) 1 - (T'.groundedKnot u) 1) /
          ((T'.groundedKnot w) 0 - (T'.groundedKnot u) 0)
        σ.arrR 5 idx = (if isReflect then -xE else xE) ∧
        σ.arrR 6 idx = (if isReflect then -aVal else aVal) ∧
        σ.arrR 7 idx = halfAngleParam mVal ∧
        σ.arrN 1 idx = (if isReflect then 0 else 1)) ∧
    (∀ r : Fin 32, r.val < 12 → σ.regR r = σ₀.regR r) ∧
    (∀ id : Fin 16, id ≠ 5 → id ≠ 6 → id ≠ 7 →
      σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
    (∀ id : Fin 16, id ≠ 0 → id ≠ 1 → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highR 5 ≤ max (σ₀.highR 5) (σ.regN 20) ∧
    σ.highR 6 ≤ max (σ₀.highR 6) (σ.regN 20) ∧
    σ.highR 7 ≤ max (σ₀.highR 7) (σ.regN 20) ∧
    σ.highN 0 ≤ max (σ₀.highN 0) (σ.regN 2) ∧
    σ.highN 1 ≤ max (σ₀.highN 1) (σ.regN 20)

/-- One outer-loop step of `extractCase2OnePassStmt`. -/
private theorem exec_extractCase2OuterStep (T : Terrain) (isReflect : Bool) (σ₀ σ : RealRAMState)
    (hxs : ∀ i : Fin ((if isReflect then T.reflect else T).m + 1),
      σ₀.arrR 2 i.val = (if isReflect then T.reflect else T).xs i)
    (hgy : ∀ i : Fin ((if isReflect then T.reflect else T).m + 1),
      σ₀.arrR 3 i.val = ((if isReflect then T.reflect else T).groundedKnot i) 1)
    (hys : ∀ i : Fin ((if isReflect then T.reflect else T).m + 1),
      σ₀.arrR 4 i.val = (if isReflect then T.reflect else T).ys i)
    (hInv : Case2OuterInv T isReflect (if isReflect then T.reflect else T) σ₀ σ)
    (hguard : evalB (.nle (.reg 2) (.reg 0)) σ = true) :
    let T' := if isReflect then T.reflect else T
    let Phi : RealRAMState → ℕ := fun s ↦ 450 * (T'.m + 1 - s.regN 2) + 320 * s.regN 1
    ∃ σ₁ dt, Exec (b := false) (seqList [
      .setN 6 (.sub (.reg 2) (.const 1)),
      extractCase2PopLoop isReflect,
      .storeN 0 (.reg 1) (.reg 2),
      .setN 1 (.add (.reg 1) (.const 1)),
      .setN 2 (.add (.reg 2) (.const 1))
    ]) σ σ₁ dt ∧ Case2OuterInv T isReflect T' σ₀ σ₁ ∧
      (T'.m + 1 - σ₁.regN 2) < (T'.m + 1 - σ.regN 2) ∧
    (1 + costB (.nle (.reg 2) (.reg 0))) + dt + Phi σ₁ ≤ Phi σ := by
  intro T' Phi
  change Case2OuterInv T isReflect T' σ₀ σ at hInv
  obtain ⟨hk_le, hk_ge1, hN0_σ, hst_σ, hN20_ge, hN20_bd, hpool_σ, hpres_σ, hcap_σ, hRR_σ,
    hAR_σ, hAN_σ, hH5, hH6, hH7, hHN0, hHN1⟩ := hInv
  have hk_le_m : σ.regN 2 ≤ T'.m := by simpa [evalN, hN0_σ] using hguard
  let k : Fin T'.m := ⟨σ.regN 2 - 1, by omega⟩
  have hk_eq : k.val + 1 = σ.regN 2 := by dsimp only [k]; omega
  let stPrev := (runMonotoneStack T' (k.val + 1) (by omega)).1
  have hstPrev_eq : stPrev = (runMonotoneStack T' (σ.regN 2) hk_le).1 := by
    dsimp only [stPrev]; simp only [hk_eq]
  have hinv_prev := runMonotoneStack_invariant T' (k.val + 1) (by omega) (Nat.succ_pos _)
  have hxs_σ : ∀ i : Fin (T'.m + 1), σ.arrR 2 i.val = T'.xs i := fun i ↦ by
    rw [(hAR_σ 2 (by decide) (by decide) (by decide)).1]; exact hxs i
  have hgy_σ : ∀ i : Fin (T'.m + 1), σ.arrR 3 i.val = (T'.groundedKnot i) 1 := fun i ↦ by
    rw [(hAR_σ 3 (by decide) (by decide) (by decide)).1]; exact hgy i
  have hys_σ : ∀ i : Fin (T'.m + 1), σ.arrR 4 i.val = T'.ys i := fun i ↦ by
    rw [(hAR_σ 4 (by decide) (by decide) (by decide)).1]; exact hys i
  let b1 := σ.writeRegN 6 k.castSucc.val
  have eb1 : Exec (b := false) (.setN 6 (.sub (.reg 2) (.const 1))) σ b1 4 := by
    have hv : evalN (.sub (.reg 2) (.const 1)) σ = k.castSucc.val := by simp [evalN, k]
    dsimp only [b1]; rw [← hv]; exact .setN _ _ _
  obtain ⟨b2, tpop, eb2, hst2, hN20_ge2, hN20_le2, hpool2, hpres2, hcap2, hRN2, hRR2, hAR2,
    hAN2, hH2_5, hH2_6, hH2_7, hH2_N1, htpop⟩ :=
    exec_extractCase2PopLoop T isReflect k stPrev b1 hxs_σ hgy_σ hys_σ
      hN0_σ (by simp [b1, Fin.val_succ, ← hk_eq]) (by simp [b1])
      (by rw [hstPrev_eq]; simpa [stackMatches_iff, b1] using hst_σ)
      hinv_prev.2.2.2.1
      (fun x hx ↦ by
        have := hinv_prev.2.2.2.2.1 x hx
        simp only [Fin.lt_def, Fin.val_succ]; omega)
      (fun j hj r hr ↦ hinv_prev.2.2.2.2.2.2.1 j hj r (by
        simp only [Fin.lt_def, Fin.val_succ] at hr; omega))
      hpool_σ
  let pop := popStack T' k.succ stPrev
  let b3 := b2.writeArrN 0 pop.1.length k.succ.val
  let b4 := b3.writeRegN 1 (pop.1.length + 1)
  let b5 := b4.writeRegN 2 (k.succ.val + 1)
  have h2_N2 : b2.regN 2 = k.succ.val := by
    rw [hRN2 2 (by decide) (by decide) (by decide) (by decide)]; simp [b1, k]; omega
  have eb3 : Exec (b := false) (.storeN 0 (.reg 1) (.reg 2)) b2 b3 3 := by
    have h1 : evalN (.reg 1) b2 = pop.1.length := hst2.1
    have h2 : evalN (.reg 2) b2 = k.succ.val := h2_N2
    dsimp only [b3]; rw [← h1, ← h2]; exact .storeN _ _ _ _
  have eb4 : Exec (b := false) (.setN 1 (.add (.reg 1) (.const 1))) b3 b4 4 := by
    have hv : evalN (.add (.reg 1) (.const 1)) b3 = pop.1.length + 1 := by
      have h1_b3 : b3.regN 1 = pop.1.length := hst2.1
      simp [evalN, h1_b3]
    dsimp only [b4]; rw [← hv]; exact .setN _ _ _
  have eb5 : Exec (b := false) (.setN 2 (.add (.reg 2) (.const 1))) b4 b5 4 := by
    have hv : evalN (.add (.reg 2) (.const 1)) b4 = k.succ.val + 1 := by
      simp [evalN, b4, b3, h2_N2]
    dsimp only [b5]; rw [← hv]; exact .setN _ _ _
  have h2_5 : b5.regN 2 = k.val + 2 := by simp [b5, Fin.val_succ]
  have hst_next_eq : (runMonotoneStack T' (b5.regN 2) (by omega)).1 = k.succ :: pop.1 := by
    have h : runMonotoneStack T' (b5.regN 2) (by omega) =
        runMonotoneStack T' (k.val + 2) (by omega) := by congr 1
    rw [h]; rfl
  have hpop_len_eq : pop.1.length + pop.2.length = stPrev.length := by
    have hdrop := popStack_eq_drop T' k.succ stPrev hinv_prev.1
    have hplt := popStack_snd_length_lt T' k.succ stPrev hinv_prev.1
    have h1 : pop.1.length = stPrev.length - pop.2.length := by
      dsimp only [pop]; rw [hdrop.1, List.length_drop]
    dsimp only [pop] at h1 ⊢; omega
  have hst5 : StackMatches T' (runMonotoneStack T' (b5.regN 2) (by omega)).1 b5 := by
    rw [hst_next_eq]
    refine ⟨by simp [b5, b4], fun idx hi ↦ ?_⟩
    simp only [List.length_cons] at hi
    by_cases hlast : idx = pop.1.length
    · subst hlast; simp [b5, b4, b3]
    · have hlt : idx < pop.1.length := by omega
      have hidx_eq : (k.succ :: pop.1)[(k.succ :: pop.1).length - 1 - idx]'(by
          simp only [List.length_cons]; omega) = pop.1[pop.1.length - 1 - idx]'(by omega) := by
        have he : (k.succ :: pop.1).length - 1 - idx = (pop.1.length - 1 - idx) + 1 := by
          simp only [List.length_cons]; omega
        simp only [he, List.getElem_cons_succ]
      rw [hidx_eq]; simpa [b5, b4, b3, hlast] using hst2.2 idx hlt
  have hN20_5 : b5.regN 20 = b2.regN 20 := by simp [b5, b4, b3]
  have hN20_1 : b1.regN 20 = σ.regN 20 := rfl
  have hstPrev_len_le : stPrev.length ≤ σ.regN 2 := by
    have hdec : ∀ j (hj : j < stPrev.length), (stPrev[j]'hj).val + j ≤ k.val := by
      intro j; induction j with
      | zero => intro hj; have := hinv_prev.2.2.2.2.1 _ (List.getElem_mem hj); omega
      | succ j' ih =>
        intro hj
        have h1 : (stPrev[j' + 1]'hj).val < (stPrev[j']'(by omega)).val :=
          hinv_prev.2.2.2.1 j' hj
        have h2 := ih (by omega); omega
    have hpos : 0 < stPrev.length := List.length_pos_of_ne_nil hinv_prev.1
    have h0 := hdec (stPrev.length - 1) (by omega)
    omega
  have hN20_le2' : b2.regN 20 ≤ σ.regN 20 + pop.2.length := hN20_1 ▸ hN20_le2
  have hcost_g : 1 + costB (.nle (.reg 2) (.reg 0)) = 4 := rfl
  refine ⟨b5, _, .seq eb1 (.seq eb2 (.seq eb3 (.seq eb4 eb5))),
    ⟨by omega, by omega,
      by simp [b5, b4, b3, hRN2 0 (by decide) (by decide) (by decide) (by decide), b1, hN0_σ],
      hst5, hN20_ge.trans (by rw [hN20_5]; exact hN20_ge2),
      by rw [hst_next_eq, List.length_cons, hN20_5, h2_5]
         rw [← hstPrev_eq] at hN20_bd
         dsimp only [pop] at hpop_len_eq hN20_le2' ⊢; omega,
      by simpa [Case2ChordPoolInv, b5, b4, b3] using hpool2,
      fun i hi ↦ by
        obtain ⟨p5, p6, p7, pn1⟩ := hpres2 i (lt_of_lt_of_le hi hN20_ge)
        obtain ⟨q5, q6, q7, qn1⟩ := hpres_σ i hi
        exact ⟨by simp [b5, b4, b3, p5, b1, q5], by simp [b5, b4, b3, p6, b1, q6],
          by simp [b5, b4, b3, p7, b1, q7], by simp [b5, b4, b3, pn1, b1, qn1]⟩,
      ?_,
      fun r hr ↦ by rw [show b5.regR r = b2.regR r from rfl, hRR2 r hr]; exact hRR_σ r hr,
      fun id h5 h6 h7 ↦ ⟨by rw [show b5.arrR id = b2.arrR id from rfl,
            (hAR2 id h5 h6 h7).1]; exact (hAR_σ id h5 h6 h7).1,
        by rw [show b5.highR id = b2.highR id from rfl,
            (hAR2 id h5 h6 h7).2]; exact (hAR_σ id h5 h6 h7).2⟩,
      fun id h0 h1 ↦ ⟨by simp [b5, b4, b3, h0, (hAN2 id h1).1, b1, (hAN_σ id h0 h1).1],
        by simp [b5, b4, b3, h0, (hAN2 id h1).2, b1, (hAN_σ id h0 h1).2]⟩,
      by rw [show b5.highR 5 = b2.highR 5 from rfl, hN20_5]
         exact hH2_5.trans (max_le (hH5.trans (max_le_max_left _ (by omega))) (le_max_right _ _)),
      by rw [show b5.highR 6 = b2.highR 6 from rfl, hN20_5]
         exact hH2_6.trans (max_le (hH6.trans (max_le_max_left _ (by omega))) (le_max_right _ _)),
      by rw [show b5.highR 7 = b2.highR 7 from rfl, hN20_5]
         exact hH2_7.trans (max_le (hH7.trans (max_le_max_left _ (by omega))) (le_max_right _ _)),
      by have h0h : b2.highN 0 = σ.highN 0 := (hAN2 0 (by decide)).2
         have hEq : b5.highN 0 = max (σ.highN 0) (pop.1.length + 1) := by simp [b5, b4, b3, h0h]
         rw [hEq]
         exact max_le (hHN0.trans (max_le_max_left _ (by omega)))
           (le_max_of_le_right (by omega)),
      by have h1h : b5.highN 1 = b2.highN 1 := by simp [b5, b4, b3]
         rw [h1h, hN20_5]
         exact hH2_N1.trans (max_le (hHN1.trans (max_le_max_left _ (by omega)))
           (le_max_right _ _))⟩,
    by omega, ?_⟩
  · intro u w k' hmem hy' hbase' hk1'
    have hfn : ∀ (n : ℕ) (hn : n ≤ T'.m + 1), n = k.val + 2 →
        (runMonotoneStack T' n hn).2.1 =
        pop.2.map (fun p ↦ (p.1, p.2, k.succ)) ++
          (runMonotoneStack T' (k.val + 1) (by omega)).2.1 := by
      rintro _ hn rfl
      have hk_fin : (⟨k.val + 1, hn⟩ : Fin (T'.m + 1)) = k.succ := Fin.ext rfl
      change (popStack T' ⟨k.val + 1, hn⟩
          (runMonotoneStack T' (k.val + 1) (by omega)).1).2.map
            (fun p ↦ (p.1, p.2, ⟨k.val + 1, hn⟩)) ++
        (runMonotoneStack T' (k.val + 1) (by omega)).2.1 = _
      simp only [hk_fin, pop, stPrev]
    rw [hfn (b5.regN 2) (by omega) h2_5, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨⟨u0, w0⟩, hpop_mem, heq⟩ | hold
    · rcases Prod.mk.inj heq with ⟨rfl, h23⟩
      rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
      obtain ⟨idx, hi1, hi2, r5, r6, r7, rn1⟩ := hcap2 u0 w0 hpop_mem hy' hbase'
      have hkm1 : (⟨k.succ.val - 1, by omega⟩ : Fin (T'.m + 1)) = k.castSucc :=
        Fin.ext (by simp [Fin.val_succ])
      refine ⟨idx, hN20_ge.trans hi1, by rwa [hN20_5], ?_, ?_, ?_, ?_⟩
      · change b2.arrR 5 idx = _; rw [hkm1]; exact r5
      · exact r6
      · exact r7
      · simpa [b5, b4, b3] using rn1
    · have hfn0 : ∀ (n : ℕ) (hn : n ≤ T'.m + 1), n = σ.regN 2 →
          (runMonotoneStack T' n hn).2.1 = (runMonotoneStack T' (σ.regN 2) hk_le).2.1 := by
        rintro _ _ rfl; rfl
      rw [hfn0 (k.val + 1) (by omega) hk_eq] at hold
      obtain ⟨idx, hi1, hi2, r5, r6, r7, rn1⟩ := hcap_σ u w k' hold hy' hbase' hk1'
      obtain ⟨p5, p6, p7, pn1⟩ := hpres2 idx hi2
      exact ⟨idx, hi1, lt_of_lt_of_le hi2 (by rw [hN20_5]; exact hN20_ge2),
        by simp [b5, b4, b3, p5, b1, r5], by simp [b5, b4, b3, p6, b1, r6],
        by simp [b5, b4, b3, p7, b1, r7], by simp [b5, b4, b3, pn1, b1, rn1]⟩
  · have h1_old : σ.regN 1 = stPrev.length := by rw [hstPrev_eq]; exact hst_σ.1
    have h1_new : b5.regN 1 = pop.1.length + 1 := by simp [b5, b4]
    have htpop' : tpop ≤ 300 * pop.2.length + 50 := htpop
    dsimp only [Phi]; rw [h2_5, h1_old, h1_new]; omega

/-- Exact Hoare rule for `extractCase2OnePassStmt`: runs one `O(m)` monotone-stack pass on the
active terrain `T'`, appending `≤ 2 * T.m` sound Case (ii) chords to `(arrR 5..7, arrN 1)` and
capturing every popped and final-stack chord of `runMonotoneStack T' (T'.m + 1) _`. -/
theorem exec_extractCase2OnePassStmt (T : Terrain) (isReflect : Bool) (σ₀ : RealRAMState)
    (hN0 : σ₀.regN 0 = T.m)
    (hxs : ∀ i : Fin ((if isReflect then T.reflect else T).m + 1),
      σ₀.arrR 2 i.val = (if isReflect then T.reflect else T).xs i)
    (hgy : ∀ i : Fin ((if isReflect then T.reflect else T).m + 1),
      σ₀.arrR 3 i.val = ((if isReflect then T.reflect else T).groundedKnot i) 1)
    (hys : ∀ i : Fin ((if isReflect then T.reflect else T).m + 1),
      σ₀.arrR 4 i.val = (if isReflect then T.reflect else T).ys i)
    (hpool : Case2ChordPoolInv T (σ₀.regN 20) σ₀) :
    let T' := if isReflect then T.reflect else T
    let res := runMonotoneStack T' (T'.m + 1) (le_refl _)
    ∃ σ' t, Exec (extractCase2OnePassStmt isReflect) σ₀ σ' t ∧
      σ₀.regN 20 ≤ σ'.regN 20 ∧ σ'.regN 20 ≤ σ₀.regN 20 + 2 * T.m ∧
      Case2ChordPoolInv T (σ'.regN 20) σ' ∧
      (∀ i, i < σ₀.regN 20 →
        σ'.arrR 5 i = σ₀.arrR 5 i ∧ σ'.arrR 6 i = σ₀.arrR 6 i ∧
        σ'.arrR 7 i = σ₀.arrR 7 i ∧ σ'.arrN 1 i = σ₀.arrN 1 i) ∧
      (∀ u w k : Fin (T'.m + 1), (u, w, k) ∈ res.2.1 →
        (T'.groundedKnot u) 1 < (T'.groundedKnot w) 1 →
        T'.leftX ≤ rayBaseX (T'.groundedKnot u) (T'.groundedKnot w) →
        ∀ hk1 : 1 ≤ k.val,
        ∃ idx, σ₀.regN 20 ≤ idx ∧ idx < σ'.regN 20 ∧
          let xE := if cross2 (T'.groundedKnot u) (T'.groundedKnot w) (T'.groundedKnot k) < 0
            then (rayEdgeHit (T'.groundedKnot u) (T'.groundedKnot w)
              (T'.upperVertex ⟨k.val - 1, by omega⟩) (T'.upperVertex k)) 0
            else T'.xs k
          let aVal := rayBaseX (T'.groundedKnot u) (T'.groundedKnot w)
          let mVal := ((T'.groundedKnot w) 1 - (T'.groundedKnot u) 1) /
            ((T'.groundedKnot w) 0 - (T'.groundedKnot u) 0)
          σ'.arrR 5 idx = (if isReflect then -xE else xE) ∧
          σ'.arrR 6 idx = (if isReflect then -aVal else aVal) ∧
          σ'.arrR 7 idx = halfAngleParam mVal ∧
          σ'.arrN 1 idx = (if isReflect then 0 else 1)) ∧
      (∀ j (hj : j + 1 < res.1.length),
        let u := res.1[j + 1]'hj
        let w := res.1[j]'(by omega)
        (T'.groundedKnot u) 1 < (T'.groundedKnot w) 1 →
        T'.leftX ≤ rayBaseX (T'.groundedKnot u) (T'.groundedKnot w) →
        ∃ idx, σ₀.regN 20 ≤ idx ∧ idx < σ'.regN 20 ∧
          let aVal := rayBaseX (T'.groundedKnot u) (T'.groundedKnot w)
          let mVal := ((T'.groundedKnot w) 1 - (T'.groundedKnot u) 1) /
            ((T'.groundedKnot w) 0 - (T'.groundedKnot u) 0)
          σ'.arrR 5 idx = (if isReflect then -T'.rightX else T'.rightX) ∧
          σ'.arrR 6 idx = (if isReflect then -aVal else aVal) ∧
          σ'.arrR 7 idx = halfAngleParam mVal ∧
          σ'.arrN 1 idx = (if isReflect then 0 else 1)) ∧
      σ'.regN 0 = T.m ∧
      (∀ r : Fin 32, r.val < 12 → σ'.regR r = σ₀.regR r) ∧
      (∀ id : Fin 16, id ≠ 5 → id ≠ 6 → id ≠ 7 →
        σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      (∀ id : Fin 16, id ≠ 0 → id ≠ 1 → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highR 5 ≤ max (σ₀.highR 5) (σ'.regN 20) ∧
      σ'.highR 6 ≤ max (σ₀.highR 6) (σ'.regN 20) ∧
      σ'.highR 7 ≤ max (σ₀.highR 7) (σ'.regN 20) ∧
      σ'.highN 0 ≤ max (σ₀.highN 0) (T.m + 1) ∧
      σ'.highN 1 ≤ max (σ₀.highN 1) (σ'.regN 20) ∧
      t ≤ 1150 * (T.m + 1) + 150 := by
  intro T' res
  have hm' : T'.m = T.m := by cases isReflect <;> rfl
  let i1 := σ₀.writeArrN 0 0 0
  let i2 := i1.writeRegN 1 1
  let i3 := i2.writeRegN 2 1
  have hi1 : Exec (b := false) (.storeN 0 (.const 0) (.const 0)) σ₀ i1 3 := .storeN _ _ _ _
  have hi2 : Exec (b := false) (.setN 1 (.const 1)) i1 i2 2 := .setN _ _ _
  have hi3 : Exec (b := false) (.setN 2 (.const 1)) i2 i3 2 := .setN _ _ _
  let Phi : RealRAMState → ℕ := fun σ ↦ 450 * (T'.m + 1 - σ.regN 2) + 320 * σ.regN 1
  have hOuter_init : Case2OuterInv T isReflect T' σ₀ i3 := by
    refine ⟨by simp [i3], by simp [i3], by simp [i3, i2, i1, hN0, hm'], ?_, le_refl _,
      by simp [i3, i2, i1], hpool, fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩,
      fun _ _ _ h ↦ by simp [i3] at h,
      fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩,
      fun id h0 _ ↦ ⟨by simp [i3, i2, i1, h0], by simp [i3, i2, i1, h0]⟩,
      le_max_left _ _, le_max_left _ _, le_max_left _ _, by simp [i3, i2, i1], le_max_left _ _⟩
    refine ⟨by simp [i3, i2], fun idx hi ↦ ?_⟩
    have hlen : (runMonotoneStack T' (i3.regN 2) (by simp [i3])).1.length = 1 := by
      simp [i3]
    have h0 : idx = 0 := by omega
    subst h0; simp [i3, i2, i1]
  obtain ⟨σ₁, tw, hew, hInv1, hguard1, htw⟩ :=
    exec_while_potential (Case2OuterInv T isReflect T' σ₀) (fun σ ↦ T'.m + 1 - σ.regN 2) Phi
      (fun σ hI hg ↦ exec_extractCase2OuterStep T isReflect σ₀ σ hxs hgy hys hI hg) i3 hOuter_init
  obtain ⟨hk_le1, _, hN0_1, hst1, hN20_ge1, hN20_bd1, hpool1, hpres1, hcap1, hRR1, hAR1, hAN1,
    hH1_5, hH1_6, hH1_7, hH1_N0, hH1_N1⟩ := hInv1
  have hk_end : σ₁.regN 2 = T'.m + 1 := by
    have hgt : T'.m < σ₁.regN 2 := by simpa [evalN, hN0_1] using hguard1
    omega
  have hres_eq : runMonotoneStack T' (σ₁.regN 2) hk_le1 = res := by
    have hfn : ∀ (n : ℕ) (hn : n ≤ T'.m + 1), n = T'.m + 1 →
        runMonotoneStack T' n hn = res := by rintro _ _ rfl; rfl
    exact hfn (σ₁.regN 2) hk_le1 hk_end
  have hst1' : StackMatches T' res.1 σ₁ := by rwa [hres_eq] at hst1
  have hinv_res := runMonotoneStack_invariant T' (T'.m + 1) (le_refl _) (Nat.succ_pos _)
  have hxs1 : ∀ i : Fin (T'.m + 1), σ₁.arrR 2 i.val = T'.xs i := fun i ↦ by
    rw [(hAR1 2 (by decide) (by decide) (by decide)).1]; exact hxs i
  have hgy1 : ∀ i : Fin (T'.m + 1), σ₁.arrR 3 i.val = (T'.groundedKnot i) 1 := fun i ↦ by
    rw [(hAR1 3 (by decide) (by decide) (by decide)).1]; exact hgy i
  -- Phase 3: Final-stack `forRange 5 0 (regN 1 - 1)` loop via `exec_extractCase2WallLoop`!
  obtain ⟨σf, tf, hef, hge_f, hle_f, hpool_f, hpres_f, hdone_f, hRN_f, hRR_f, hAR_f, hAN_f,
    hH5_f, hH6_f, hH7_f, hHN1_f, htf⟩ :=
    exec_extractCase2WallLoop T isReflect res.1 σ₁ hN0_1 hxs1 hgy1 hst1' hinv_res.2.2.2.1
      (fun j hj r ↦ hinv_res.2.2.2.2.2.2.1 j hj r r.isLt) hpool1
  have hpos_res : 0 < res.1.length := List.length_pos_of_ne_nil hinv_res.1
  have hst_len_bd : res.1.length ≤ T'.m + 1 := by
    have hdec : ∀ j (hj : j < res.1.length), (res.1[j]'hj).val + j ≤ T'.m := by
      intro j; induction j with
      | zero => intro hj; have := (res.1[0]'hj).isLt; omega
      | succ j' ih =>
        intro hj
        have h1 : (res.1[j' + 1]'hj).val < (res.1[j']'(by omega)).val := hinv_res.2.2.2.1 j' hj
        have h2 := ih (by omega); omega
    have h0 := hdec (res.1.length - 1) (by omega); omega
  have hN20_tot_le : σf.regN 20 ≤ σ₀.regN 20 + 2 * T.m := by
    rw [hres_eq, hk_end] at hN20_bd1
    have hle_f' : σf.regN 20 ≤ σ₁.regN 20 + (res.1.length - 1) := hle_f
    omega
  have hcost_g : 1 + costB (.nle (.reg 2) (.reg 0)) = 4 := rfl
  refine ⟨σf, _, .seq hi1 (.seq hi2 (.seq hi3 (.seq hew hef))),
    hN20_ge1.trans hge_f, hN20_tot_le, hpool_f,
    fun i hi ↦ by
      obtain ⟨p5, p6, p7, pn1⟩ := hpres_f i (lt_of_lt_of_le hi hN20_ge1)
      obtain ⟨q5, q6, q7, qn1⟩ := hpres1 i hi
      exact ⟨p5.trans q5, p6.trans q6, p7.trans q7, pn1.trans qn1⟩,
    fun u w k hmem hy' hbase' hk1 ↦ by
      rw [← hres_eq] at hmem
      obtain ⟨idx, hi1, hi2, r5, r6, r7, rn1⟩ := hcap1 u w k hmem hy' hbase' hk1
      obtain ⟨p5, p6, p7, pn1⟩ := hpres_f idx hi2
      exact ⟨idx, hi1, lt_of_lt_of_le hi2 hge_f, p5.trans r5, p6.trans r6, p7.trans r7,
        pn1.trans rn1⟩,
    fun j hj hy' hbase' ↦ by
      obtain ⟨idx, hi1, hi2, r5, r6, r7, rn1⟩ := hdone_f j hj hy' hbase'
      exact ⟨idx, hN20_ge1.trans hi1, hi2, r5, r6, r7, rn1⟩,
    by rw [hRN_f 0 (by decide) (by decide) (by decide) (by decide), hN0_1, hm'],
    fun r hr ↦ (hRR_f r hr).trans (hRR1 r hr),
    fun id h5 h6 h7 ↦ ⟨(hAR_f id h5 h6 h7).1.trans (hAR1 id h5 h6 h7).1,
      (hAR_f id h5 h6 h7).2.trans (hAR1 id h5 h6 h7).2⟩,
    fun id h0 h1 ↦ ⟨(hAN_f id h1).1.trans (hAN1 id h0 h1).1,
      (hAN_f id h1).2.trans (hAN1 id h0 h1).2⟩,
    hH5_f.trans (max_le (hH1_5.trans (max_le_max_left _ hge_f)) (le_max_right _ _)),
    hH6_f.trans (max_le (hH1_6.trans (max_le_max_left _ hge_f)) (le_max_right _ _)),
    hH7_f.trans (max_le (hH1_7.trans (max_le_max_left _ hge_f)) (le_max_right _ _)),
    by rw [(hAN_f 0 (by decide)).2]; simpa [hk_end, hm'] using hH1_N0,
    hHN1_f.trans (max_le (hH1_N1.trans (max_le_max_left _ hge_f)) (le_max_right _ _)), ?_⟩
  dsimp only [Phi] at htw
  have hi3_1 : i3.regN 1 = 1 := by simp [i3, i2]
  have hi3_2 : i3.regN 2 = 1 := by simp [i3]
  have htf' : tf ≤ 120 * (res.1.length - 1) + 20 := htf
  rw [hi3_1, hi3_2] at htw
  omega

/-! ## Complete Two-Pass Case (ii) Extractor (`extractCase2ChordsProg`) -/

/-- Complete `O(m)` two-pass Case (ii) chord extractor: loads `T`, extracts all `L`-chords
(`isL = 1`), loads `T.reflect`, and extracts all `R`-chords (`isL = 0`) into
`(arrR 5 = X, arrR 6 = ab, arrR 7 = uv, arrN 1 = isL)` with count `regN 20 ≤ 4 * T.m`. -/
@[expose] def extractCase2ChordsProg : Stmt false :=
  seqList [
    .setN 20 (.const 0),
    loadForwardProg,
    extractCase2OnePassStmt false,
    loadReflectProg,
    extractCase2OnePassStmt true
  ]

/-- Full soundness, interior-triangle completeness, `O(m)` step bound, and `O(m)` space bound of
`extractCase2ChordsProg`. -/
theorem exec_extractCase2ChordsProg (T : Terrain) (σ₀ : RealRAMState)
    (hN0 : σ₀.regN 0 = T.m)
    (h01 : ∀ i : Fin (T.m + 1), σ₀.arrR 0 i.val = T.xs i ∧ σ₀.arrR 1 i.val = T.ys i)
    (hHR0 : ∀ id : Fin 16, σ₀.highR id ≤ 2 * T.m + 1)
    (hHN0 : ∀ id : Fin 16, σ₀.highN id ≤ 2 * T.m + 1) :
    ∃ σ' t, Exec extractCase2ChordsProg σ₀ σ' t ∧
      σ'.regN 20 ≤ 4 * T.m ∧
      Case2ChordPoolInv T (σ'.regN 20) σ' ∧
      -- Interior Case (ii) completeness:
      (∀ (a b c : Point), a ∈ T.base → b ∈ T.base → c ∈ T.region → c ∉ T.boundary →
        a 0 < c 0 → c 0 < b 0 → T.Visible a c → T.Visible b c →
        (∃ v₁ v₂ : Point, v₁ ∈ T.vertices ∧ v₂ ∈ T.vertices ∧ v₁ ≠ v₂ ∧
          v₁ ∈ segment ℝ a c ∧ v₂ ∈ segment ℝ a c) →
        (∃ w₁ w₂ : Point, w₁ ∈ T.vertices ∧ w₂ ∈ T.vertices ∧ w₁ ≠ w₂ ∧
          w₁ ∈ segment ℝ b c ∧ w₂ ∈ segment ℝ b c) →
        ∃ iL iR, iL < σ'.regN 20 ∧ iR < σ'.regN 20 ∧
          σ'.arrN 1 iL = 1 ∧ σ'.arrN 1 iR = 0 ∧
          σ'.arrR 5 iR < σ'.arrR 5 iL ∧
          σ'.arrR 6 iL = a 0 ∧ σ'.arrR 6 iR = b 0 ∧
          σ'.arrR 7 iL = halfAngleParam (c 1 / (c 0 - a 0)) ∧
          σ'.arrR 7 iR = halfAngleParam (c 1 / (b 0 - c 0))) ∧
      σ'.regN 0 = T.m ∧
      (∀ r : Fin 32, r.val < 12 → σ'.regR r = σ₀.regR r) ∧
      (∀ id : Fin 16, σ'.highR id ≤ 4 * T.m + 1) ∧
      (∀ id : Fin 16, σ'.highN id ≤ 4 * T.m + 1) ∧
      t ≤ 2500 * (T.m + 1) + 400 := by
  let s1 := σ₀.writeRegN 20 0
  have e1 : Exec (b := false) (.setN 20 (.const 0)) σ₀ s1 2 := .setN _ _ _
  obtain ⟨s2, t2, e2, hN0_2, hxs2, hgy2, hys2, hRR2, hAN2, hHN2, hRN2, hAR2, hH2_2, hH2_3, hH2_4,
    ht2⟩ := exec_loadForwardProg_frame T s1 (by simp [s1, hN0]) h01
  have hN20_2 : s2.regN 20 = 0 := by rw [hRN2 20 (by decide)]; simp [s1]
  have hpool2 : Case2ChordPoolInv T (s2.regN 20) s2 := fun i hi ↦ by omega
  obtain ⟨s3, t3, e3, hN20_ge3, hN20_le3, hpool3, _, hpop3, hwall3, hN0_3, hRR3, hAR3, hAN3,
    hH3_5, hH3_6, hH3_7, hH3_N0, hH3_N1, ht3⟩ :=
    exec_extractCase2OnePassStmt T false s2 hN0_2 hxs2 hgy2 hys2 hpool2
  have h01_3 : ∀ i : Fin (T.m + 1), s3.arrR 0 i.val = T.xs i ∧ s3.arrR 1 i.val = T.ys i := fun i ↦
    ⟨by rw [(hAR3 0 (by decide) (by decide) (by decide)).1,
          (hAR2 0 (by decide) (by decide) (by decide)).1]; exact (h01 i).1,
     by rw [(hAR3 1 (by decide) (by decide) (by decide)).1,
          (hAR2 1 (by decide) (by decide) (by decide)).1]; exact (h01 i).2⟩
  obtain ⟨s4, t4, e4, hN0_4, hxs4, hgy4, hys4, hRR4, hAN4, hHN4, hRN4, hAR4, hH4_2, hH4_3, hH4_4,
    ht4⟩ := exec_loadReflectProg_frame T s3 hN0_3 h01_3
  have hN20_4 : s4.regN 20 = s3.regN 20 := hRN4 20 (by decide) (by decide)
  have hpool4 : Case2ChordPoolInv T (s4.regN 20) s4 := by
    intro i hi
    rw [hN20_4] at hi
    rw [hAN4, (hAR4 5 (by decide) (by decide) (by decide)).1,
      (hAR4 6 (by decide) (by decide) (by decide)).1,
      (hAR4 7 (by decide) (by decide) (by decide)).1]
    exact hpool3 i hi
  obtain ⟨s5, t5, e5, hN20_ge5, hN20_le5, hpool5, hpres5, hpop5, hwall5, hN0_5, hRR5, hAR5, hAN5,
    hH5_5, hH5_6, hH5_7, hH5_N0, hH5_N1, ht5⟩ :=
    exec_extractCase2OnePassStmt T true s4 hN0_4 hxs4 hgy4 hys4 hpool4
  have hN20_le_4m : s5.regN 20 ≤ 4 * T.m := by omega
  have hHR2 : ∀ id : Fin 16, s2.highR id ≤ 2 * T.m + 1 := fun id ↦ by
    have h0 : s1.highR id ≤ 2 * T.m + 1 := hHR0 id
    by_cases h2 : id = 2
    · subst h2; exact hH2_2.trans (max_le h0 (by omega))
    · by_cases h3 : id = 3
      · subst h3; exact hH2_3.trans (max_le h0 (by omega))
      · by_cases h4 : id = 4
        · subst h4; exact hH2_4.trans (max_le h0 (by omega))
        · rw [(hAR2 id h2 h3 h4).2]; exact h0
  have hHR3 : ∀ id : Fin 16, s3.highR id ≤ 4 * T.m + 1 := fun id ↦ by
    by_cases h5 : id = 5
    · subst h5; exact hH3_5.trans (max_le ((hHR2 5).trans (by omega)) (by omega))
    · by_cases h6 : id = 6
      · subst h6; exact hH3_6.trans (max_le ((hHR2 6).trans (by omega)) (by omega))
      · by_cases h7 : id = 7
        · subst h7; exact hH3_7.trans (max_le ((hHR2 7).trans (by omega)) (by omega))
        · rw [(hAR3 id h5 h6 h7).2]; exact (hHR2 id).trans (by omega)
  have hHR4 : ∀ id : Fin 16, s4.highR id ≤ 4 * T.m + 1 := fun id ↦ by
    by_cases h2 : id = 2
    · subst h2; exact hH4_2.trans (max_le (hHR3 2) (by omega))
    · by_cases h3 : id = 3
      · subst h3; exact hH4_3.trans (max_le (hHR3 3) (by omega))
      · by_cases h4 : id = 4
        · subst h4; exact hH4_4.trans (max_le (hHR3 4) (by omega))
        · rw [(hAR4 id h2 h3 h4).2]; exact hHR3 id
  have hHR5 : ∀ id : Fin 16, s5.highR id ≤ 4 * T.m + 1 := fun id ↦ by
    by_cases h5 : id = 5
    · subst h5; exact hH5_5.trans (max_le (hHR4 5) (by omega))
    · by_cases h6 : id = 6
      · subst h6; exact hH5_6.trans (max_le (hHR4 6) (by omega))
      · by_cases h7 : id = 7
        · subst h7; exact hH5_7.trans (max_le (hHR4 7) (by omega))
        · rw [(hAR5 id h5 h6 h7).2]; exact hHR4 id
  have hHN3 : ∀ id : Fin 16, s3.highN id ≤ 4 * T.m + 1 := fun id ↦ by
    by_cases h0 : id = 0
    · subst h0
      exact hH3_N0.trans (max_le (by rw [hHN2]; exact (hHN0 0).trans (by omega)) (by omega))
    · by_cases h1 : id = 1
      · subst h1
        exact hH3_N1.trans (max_le (by rw [hHN2]; exact (hHN0 1).trans (by omega)) (by omega))
      · rw [(hAN3 id h0 h1).2, hHN2]; exact (hHN0 id).trans (by omega)
  have hHN5 : ∀ id : Fin 16, s5.highN id ≤ 4 * T.m + 1 := fun id ↦ by
    by_cases h0 : id = 0
    · subst h0; exact hH5_N0.trans (max_le (by rw [hHN4]; exact hHN3 0) (by omega))
    · by_cases h1 : id = 1
      · subst h1; exact hH5_N1.trans (max_le (by rw [hHN4]; exact hHN3 1) (by omega))
      · rw [(hAN5 id h0 h1).2, hHN4]; exact hHN3 id
  refine ⟨s5, _, .seq e1 (.seq e2 (.seq e3 (.seq e4 e5))),
    hN20_le_4m, hpool5, ?_, hN0_5,
    fun r hr ↦ by rw [hRR5 r hr, hRR4, hRR3 r hr, hRR2]; rfl,
    hHR5, hHN5, by omega⟩
  -- Interior Case (ii) completeness from `case2_left_leg_captured T` & `T.reflect`!
  intro a b c ha hb hc_reg hc_nbd hac hcb hvis_a hvis_b h2L h2R
  -- Left leg captured in Pass 1 (`s3`, preserved into `s5`!):
  obtain ⟨uL, wL, _, hyL, hrayL, hslopeL, hcapL⟩ :=
    case2_left_leg_captured ha hc_reg hc_nbd hac hvis_a h2L
  have hbaseL : T.leftX ≤ rayBaseX (T.groundedKnot uL) (T.groundedKnot wL) := by
    rw [hrayL]; exact ha.1
  have hL_ex : ∃ iL, iL < s3.regN 20 ∧ s3.arrN 1 iL = 1 ∧ c 0 < s3.arrR 5 iL ∧
      s3.arrR 6 iL = a 0 ∧ s3.arrR 7 iL = halfAngleParam (c 1 / (c 0 - a 0)) := by
    rcases hcapL with ⟨k, hk_mem, hk1, hcx⟩ | ⟨j, hj, rfl, rfl, hcx⟩
    · obtain ⟨iL, _, hiL, r5, r6, r7, rn1⟩ := hpop3 uL wL k hk_mem hyL hbaseL hk1
      simp only [Bool.false_eq_true, ite_false] at r5 r6 r7 rn1
      exact ⟨iL, hiL, rn1, r5.symm ▸ hcx, r6.trans hrayL,
        r7.trans (congrArg halfAngleParam hslopeL)⟩
    · obtain ⟨iL, _, hiL, r5, r6, r7, rn1⟩ := hwall3 j hj hyL hbaseL
      simp only [Bool.false_eq_true, ite_false] at r5 r6 r7 rn1
      exact ⟨iL, hiL, rn1, r5.symm ▸ hcx, r6.trans hrayL,
        r7.trans (congrArg halfAngleParam hslopeL)⟩
  obtain ⟨iL, hiL_3, htagL_3, hXL_3, habL_3, huvL_3⟩ := hL_ex
  have hiL_4 : iL < s4.regN 20 := by rwa [hN20_4]
  obtain ⟨p5, p6, p7, pn1⟩ := hpres5 iL hiL_4
  -- Right leg captured in Pass 2 (`s5`) via horizontal reflection `reflectX`!
  have hb' : reflectX b ∈ T.reflect.base := (T.mem_reflect_base b).mpr hb
  have hc_reg' : reflectX c ∈ T.reflect.region := (T.mem_reflect_region c).mpr hc_reg
  have hc_nbd' : reflectX c ∉ T.reflect.boundary := fun h ↦ hc_nbd ((T.mem_reflect_boundary c).mp h)
  have hbc' : (reflectX b) 0 < (reflectX c) 0 := by simp; linarith
  have hvis_b' : T.reflect.Visible (reflectX b) (reflectX c) := (T.reflect_visible).mpr hvis_b
  have h2R' : ∃ v₁ v₂ : Point, v₁ ∈ T.reflect.vertices ∧ v₂ ∈ T.reflect.vertices ∧ v₁ ≠ v₂ ∧
      v₁ ∈ segment ℝ (reflectX b) (reflectX c) ∧ v₂ ∈ segment ℝ (reflectX b) (reflectX c) := by
    obtain ⟨w₁, w₂, hw₁, hw₂, hne, hs₁, hs₂⟩ := h2R
    refine ⟨reflectX w₁, reflectX w₂, (T.mem_reflect_vertices w₁).mpr hw₁,
      (T.mem_reflect_vertices w₂).mpr hw₂,
      fun h ↦ hne (by have := congrArg reflectX h; simpa using this), ?_, ?_⟩
    · rw [mem_segment_iff_exists_t] at hs₁ ⊢
      obtain ⟨t, ht, hx, hy⟩ := hs₁
      exact ⟨t, ht, by simp [hx]; ring, by simp [hy]⟩
    · rw [mem_segment_iff_exists_t] at hs₂ ⊢
      obtain ⟨t, ht, hx, hy⟩ := hs₂
      exact ⟨t, ht, by simp [hx]; ring, by simp [hy]⟩
  obtain ⟨uR, wR, _, hyR, hrayR, hslopeR, hcapR⟩ :=
    case2_left_leg_captured hb' hc_reg' hc_nbd' hbc' hvis_b' h2R'
  have hbaseR : T.reflect.leftX ≤
      rayBaseX (T.reflect.groundedKnot uR) (T.reflect.groundedKnot wR) := by
    rw [hrayR]; exact hb'.1
  have hslopeR' : ((T.reflect.groundedKnot wR) 1 - (T.reflect.groundedKnot uR) 1) /
      ((T.reflect.groundedKnot wR) 0 - (T.reflect.groundedKnot uR) 0) = c 1 / (b 0 - c 0) := by
    rw [hslopeR]; simp; congr 1; ring
  have hR_ex : ∃ iR, iR < s5.regN 20 ∧ s5.arrN 1 iR = 0 ∧ s5.arrR 5 iR < c 0 ∧
      s5.arrR 6 iR = b 0 ∧ s5.arrR 7 iR = halfAngleParam (c 1 / (b 0 - c 0)) := by
    rcases hcapR with ⟨k, hk_mem, hk1, hcx⟩ | ⟨j, hj, rfl, rfl, hcx⟩
    · obtain ⟨iR, _, hiR, r5, r6, r7, rn1⟩ := hpop5 uR wR k hk_mem hyR hbaseR hk1
      change s5.arrR 5 iR = -(if cross2 (T.reflect.groundedKnot uR) (T.reflect.groundedKnot wR)
          (T.reflect.groundedKnot k) < 0 then
        (rayEdgeHit (T.reflect.groundedKnot uR) (T.reflect.groundedKnot wR)
          (T.reflect.upperVertex ⟨k.val - 1, by omega⟩) (T.reflect.upperVertex k)) 0
        else T.reflect.xs k) at r5
      change s5.arrR 6 iR = -rayBaseX (T.reflect.groundedKnot uR) (T.reflect.groundedKnot wR) at r6
      change s5.arrR 7 iR = halfAngleParam (((T.reflect.groundedKnot wR) 1 -
          (T.reflect.groundedKnot uR) 1) / ((T.reflect.groundedKnot wR) 0 -
          (T.reflect.groundedKnot uR) 0)) at r7
      change s5.arrN 1 iR = 0 at rn1
      simp only [reflectX_zero] at hcx
      exact ⟨iR, hiR, rn1, by rw [r5]; linarith, by rw [r6, hrayR]; simp,
        by rw [r7, hslopeR']⟩
    · obtain ⟨iR, _, hiR, r5, r6, r7, rn1⟩ := hwall5 j hj hyR hbaseR
      let resR := runMonotoneStack T.reflect (T.reflect.m + 1) (le_refl _)
      have hj' : j < resR.1.length := Nat.lt_of_succ_lt hj
      change s5.arrR 5 iR = -T.reflect.rightX at r5
      change s5.arrR 6 iR = -rayBaseX (T.reflect.groundedKnot (resR.1[j + 1]'hj))
        (T.reflect.groundedKnot (resR.1[j]'hj')) at r6
      change s5.arrR 7 iR = halfAngleParam
        (((T.reflect.groundedKnot (resR.1[j]'hj')) 1 -
          (T.reflect.groundedKnot (resR.1[j + 1]'hj)) 1) /
         ((T.reflect.groundedKnot (resR.1[j]'hj')) 0 -
          (T.reflect.groundedKnot (resR.1[j + 1]'hj)) 0)) at r7
      change s5.arrN 1 iR = 0 at rn1
      simp only [reflectX_zero] at hcx
      exact ⟨iR, hiR, rn1, by rw [r5]; linarith, by rw [r6, hrayR]; simp,
        by rw [r7, hslopeR']⟩
  obtain ⟨iR, hiR_5, htagR_5, hXR_5, habR_5, huvR_5⟩ := hR_ex
  have hL5_tag : s5.arrN 1 iL = 1 := by rw [pn1, hAN4]; exact htagL_3
  have hL5_X : c 0 < s5.arrR 5 iL := by
    rw [p5, (hAR4 5 (by decide) (by decide) (by decide)).1]; exact hXL_3
  have hL5_ab : s5.arrR 6 iL = a 0 := by
    rw [p6, (hAR4 6 (by decide) (by decide) (by decide)).1]; exact habL_3
  have hL5_uv : s5.arrR 7 iL = halfAngleParam (c 1 / (c 0 - a 0)) := by
    rw [p7, (hAR4 7 (by decide) (by decide) (by decide)).1]; exact huvL_3
  exact ⟨iL, iR, lt_of_lt_of_le hiL_4 hN20_ge5, hiR_5, hL5_tag, htagR_5, hXR_5.trans hL5_X,
    hL5_ab, habR_5, hL5_uv, huvR_5⟩

end Papers.arxiv_2206_02396
