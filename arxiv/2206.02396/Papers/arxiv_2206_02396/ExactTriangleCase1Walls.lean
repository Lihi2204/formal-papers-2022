module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.Diameter
public import Papers.arxiv_2206_02396.ExactTriangleCase1Base
public import Papers.arxiv_2206_02396.ExactTriangleCase1Pass

/-!
# Case (i) Active Loaders, Wall Scans, and Vertex Triangles (Theorem 1)

This module provides the frame-preserving active-terrain loaders (`exec_loadForwardProg_frame`,
`exec_loadReflectProg_frame`) and the `O(n)` Case (i) boundary subroutines for initialization
(`case1InitStmt`), right- and left-wall `.segOpt` scans (`case1WallScanStmt`), and all `m + 1`
upper-vertex triangles (`case1VerticesStmt`) in **Theorem 1** (`thm:exacttri`, `main.tex:342-345`)
of Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`).

## Main definitions

* `Papers.arxiv_2206_02396.case1InitStmt`
* `Papers.arxiv_2206_02396.wallYHitExpr`
* `Papers.arxiv_2206_02396.case1WallScanStmt`
* `Papers.arxiv_2206_02396.case1VerticesStmt`

## Main results

* `Papers.arxiv_2206_02396.exec_loadForwardProg_frame`
* `Papers.arxiv_2206_02396.exec_loadReflectProg_frame`
* `Papers.arxiv_2206_02396.exec_case1InitStmt`
* `Papers.arxiv_2206_02396.exec_case1WallScanStmt`
* `Papers.arxiv_2206_02396.exec_case1VerticesStmt`
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Elementary Geometry Helpers -/

/-- An affine function `T.edgeLinear k` strictly above `c` at `x₁` and `x₂` is strictly above `c`
on every point `x ∈ Icc x₁ x₂`. -/
theorem edgeLinear_gt_of_endpoints (T : Terrain) (k : Fin T.m) {x₁ x₂ x c : ℝ}
    (hx : x ∈ Icc x₁ x₂) (h1 : c < T.edgeLinear k x₁) (h2 : c < T.edgeLinear k x₂) :
    c < T.edgeLinear k x := by
  by_cases heq : x₁ = x₂
  · have hxe : x = x₁ := le_antisymm (heq ▸ hx.2) hx.1
    rwa [hxe]
  · have hlt : x₁ < x₂ := lt_of_le_of_ne (hx.1.trans hx.2) heq
    let t : ℝ := (x - x₁) / (x₂ - x₁)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hx.2 x₁)
    have haff : T.edgeLinear k x = (1 - t) * T.edgeLinear k x₁ + t * T.edgeLinear k x₂ := by
      have hden : T.xs k.succ - T.xs k.castSucc ≠ 0 :=
        (sub_pos.mpr (T.hxs Fin.castSucc_lt_succ)).ne'
      have hxne : x₂ - x₁ ≠ 0 := (sub_pos.mpr hlt).ne'
      simp only [Terrain.edgeLinear_eq_formula, t]
      field_simp [hden, hxne]; ring
    rw [haff]
    have hle : min (T.edgeLinear k x₁) (T.edgeLinear k x₂) ≤
        (1 - t) * T.edgeLinear k x₁ + t * T.edgeLinear k x₂ := by
      have hm1 := min_le_left (T.edgeLinear k x₁) (T.edgeLinear k x₂)
      have hm2 := min_le_right (T.edgeLinear k x₁) (T.edgeLinear k x₂)
      nlinarith
    exact (lt_min h1 h2).trans_le hle

/-- Every pair of base endpoints `a, b ∈ T.base` visible to `c` has perimeter at most
`blockedTriPerim c uL uR` whenever `blockerBaseX c uL ≤ a 0, b 0 ≤ blockerBaseX c uR`. -/
theorem trianglePerimeter_le_blockedTriPerim {a b c uL uR : Point}
    (ha : a 1 = 0) (hb : b 1 = 0)
    (hL1 : blockerBaseX c uL ≤ a 0) (hL2 : blockerBaseX c uL ≤ b 0)
    (hR1 : a 0 ≤ blockerBaseX c uR) (hR2 : b 0 ≤ blockerBaseX c uR) :
    trianglePerimeter a b c ≤ blockedTriPerim c uL uR := by
  have ha' : a = mkPt (a 0) 0 := point_ext rfl ha
  have hb' : b = mkPt (b 0) 0 := point_ext rfl hb
  rw [ha', hb']
  rcases le_total (a 0) (b 0) with hab | hba
  · exact trianglePerimeter_base_expand hL1 hab hR2 c
  · rw [trianglePerimeter_swap_ab]
    exact trianglePerimeter_base_expand hL2 hba hR1 c

/-- Reflection of `T.upperVertex k.rev` under `reflectX` equals `T.reflect.upperVertex k`. -/
private theorem reflectX_upperVertex_rev (T : Terrain) (k : Fin (T.m + 1)) :
    reflectX (T.upperVertex k.rev) = T.reflect.upperVertex k :=
  point_ext rfl rfl

/-- Reflection of `T.reflect.edgeLinear k (-x)` equals `T.edgeLinear k' x` on the matching edge
`k' = ⟨T.m - 1 - k.val, _⟩`. -/
theorem reflect_edgeLinear_eq (T : Terrain) (k : Fin T.m) (x : ℝ) :
    T.reflect.edgeLinear k (-x) = T.edgeLinear ⟨T.m - 1 - k.val, by omega⟩ x := by
  let k' : Fin T.m := ⟨T.m - 1 - k.val, by omega⟩
  let kr : Fin T.reflect.m := k
  change T.reflect.edgeLinear kr (-x) = T.edgeLinear k' x
  have hc : k.castSucc.rev = k'.succ := Fin.ext (by simp [Fin.val_rev, k']; omega)
  have hs : k.succ.rev = k'.castSucc := Fin.ext (by simp [Fin.val_rev, k']; omega)
  have hden : T.xs k'.succ - T.xs k'.castSucc ≠ 0 :=
    (sub_pos.mpr (T.hxs Fin.castSucc_lt_succ)).ne'
  have hrx1 : T.reflect.xs kr.castSucc = -T.xs k'.succ := by rw [← hc]; rfl
  have hrx2 : T.reflect.xs kr.succ = -T.xs k'.castSucc := by rw [← hs]; rfl
  have hry1 : T.reflect.ys kr.castSucc = T.ys k'.succ := by rw [← hc]; rfl
  have hry2 : T.reflect.ys kr.succ = T.ys k'.castSucc := by rw [← hs]; rfl
  rw [Terrain.edgeLinear_eq_formula T.reflect kr (-x), Terrain.edgeLinear_eq_formula T k' x,
    hrx1, hrx2, hry1, hry2]
  have hden' : -T.xs k'.castSucc - -T.xs k'.succ ≠ 0 := fun h ↦ hden (by linarith)
  field_simp [hden, hden']; ring

/-! ## Frame-Preserving Active Terrain Loaders (`loadForwardProg` / `loadReflectProg`) -/

/-- Frame-preserving Hoare rule for `loadForwardProg` from arbitrary state `σ₀`: loads `T` into
`(arrR 2, arrR 3, arrR 4)` while preserving `regR`, `arrR` outside `{2, 3, 4}`, `arrN`, and `regN`
outside `{5}`. -/
theorem exec_loadForwardProg_frame (T : Terrain) (σ₀ : RealRAMState)
    (hm0 : σ₀.regN 0 = T.m)
    (h01 : ∀ i : Fin (T.m + 1), σ₀.arrR 0 i.val = T.xs i ∧ σ₀.arrR 1 i.val = T.ys i) :
    ∃ σ₁ t, Exec loadForwardProg σ₀ σ₁ t ∧
      σ₁.regN 0 = T.m ∧
      (∀ i : Fin (T.m + 1), σ₁.arrR 2 i.val = T.xs i) ∧
      (∀ i : Fin (T.m + 1), σ₁.arrR 3 i.val = (T.groundedKnot i) 1) ∧
      (∀ i : Fin (T.m + 1), σ₁.arrR 4 i.val = T.ys i) ∧
      σ₁.regR = σ₀.regR ∧ σ₁.arrN = σ₀.arrN ∧ σ₁.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 5 → σ₁.regN r = σ₀.regN r) ∧
      (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → id ≠ 4 →
        σ₁.arrR id = σ₀.arrR id ∧ σ₁.highR id = σ₀.highR id) ∧
      σ₁.highR 2 ≤ max (σ₀.highR 2) (T.m + 1) ∧
      σ₁.highR 3 ≤ max (σ₀.highR 3) (T.m + 1) ∧
      σ₁.highR 4 ≤ max (σ₀.highR 4) (T.m + 1) ∧
      t ≤ 40 * (T.m + 1) + 10 := by
  let Inv : ℕ → RealRAMState → Prop := fun j σ ↦
    σ.regR = σ₀.regR ∧ σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN ∧
    (∀ r : Fin 32, r ≠ 5 → σ.regN r = σ₀.regN r) ∧
    (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → id ≠ 4 →
      σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
    (∀ i : Fin (T.m + 1), i.val < j →
      σ.arrR 2 i.val = T.xs i ∧ σ.arrR 3 i.val = (T.groundedKnot i) 1 ∧ σ.arrR 4 i.val = T.ys i) ∧
    σ.highR 2 ≤ max (σ₀.highR 2) (T.m + 1) ∧
    σ.highR 3 ≤ max (σ₀.highR 3) (T.m + 1) ∧
    σ.highR 4 ≤ max (σ₀.highR 4) (T.m + 1)
  have hfor := exec_forRange (r := 5) (lo := .const 0) (hi := .add (.reg 0) (.const 1))
    (body := seqList [
      .storeR 2 (.reg 5) (.load 0 (.reg 5)),
      .ite (.neq (.reg 5) (.const 0))
        (.storeR 3 (.reg 5) (.const 0))
        (.storeR 3 (.reg 5) (.load 1 (.reg 5))),
      .storeR 4 (.reg 5) (.load 1 (.reg 5))]) Inv 20 σ₀
    (by simp [evalN, hm0]) (by simp [evalN, hm0])
    ⟨rfl, rfl, rfl, fun r hr ↦ by simp [hr], fun _ _ _ _ ↦ ⟨rfl, rfl⟩,
      fun _ h ↦ by simp [evalN] at h, le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
    (fun j σ _ hj_lt hj_reg _ ⟨hRR, hAN, hHN, hRN, hAR, hprev, hH2, hH3, hH4⟩ ↦ by
      have hm : σ.regN 0 = T.m := (hRN 0 (by decide)).trans hm0
      have hj_bd : j < T.m + 1 := by simpa [evalN, hm0] using hj_lt
      let jf : Fin (T.m + 1) := ⟨j, hj_bd⟩
      have hxj : σ.arrR 0 j = T.xs jf := by
        rw [(hAR 0 (by decide) (by decide) (by decide)).1]; exact (h01 jf).1
      have hyj : σ.arrR 1 j = T.ys jf := by
        rw [(hAR 1 (by decide) (by decide) (by decide)).1]; exact (h01 jf).2
      let σa := σ.writeArrR 2 j (T.xs jf)
      have he1 : Exec (b := false) (.storeR 2 (.reg 5) (.load 0 (.reg 5))) σ σa 4 := by
        have hv2 : evalR (.load 0 (.reg 5)) σ = T.xs jf := by simp [evalR, evalN, hj_reg, hxj]
        dsimp only [σa]; rw [← hj_reg, ← hv2]; exact .storeR _ _ _ _
      let σb := σa.writeArrR 3 j ((T.groundedKnot jf) 1)
      have he2 : ∃ t2, Exec (b := false) (.ite (.neq (.reg 5) (.const 0))
          (.storeR 3 (.reg 5) (.const 0)) (.storeR 3 (.reg 5) (.load 1 (.reg 5)))) σa σb t2 ∧
          t2 ≤ 8 := by
        by_cases hj0 : j = 0
        · have hc : evalB (.neq (.reg 5) (.const 0)) σa = true := by
            simp [evalN, σa, hj_reg, hj0]
          have hgy0 : (T.groundedKnot jf) 1 = 0 := by
            simp [jf, hj0]
          have hst : Exec (b := false) (.storeR 3 (.reg 5) (.const 0)) σa σb 3 := by
            have hv1 : evalN (.reg 5) σa = j := hj_reg
            have hv2 : evalR (.const 0) σa = (T.groundedKnot jf) 1 := hgy0.symm
            dsimp only [σb]; rw [← hv1, ← hv2]; exact .storeR _ _ _ _
          exact ⟨_, .iteTrue hc hst, by decide⟩
        · have hc : evalB (.neq (.reg 5) (.const 0)) σa = false := by
            simp [evalN, σa, hj_reg, hj0]
          have hgy : (T.groundedKnot jf) 1 = T.ys jf := by
            simp [jf, hj0]
          have hst : Exec (b := false) (.storeR 3 (.reg 5) (.load 1 (.reg 5))) σa σb 4 := by
            have hv1 : evalN (.reg 5) σa = j := hj_reg
            have hv2 : evalR (.load 1 (.reg 5)) σa = (T.groundedKnot jf) 1 := by
              simp [evalR, evalN, σa, hj_reg, hyj, hgy]
            dsimp only [σb]; rw [← hv1, ← hv2]; exact .storeR _ _ _ _
          exact ⟨_, .iteFalse hc hst, by decide⟩
      obtain ⟨t2, he2', ht2⟩ := he2
      let σc := σb.writeArrR 4 j (T.ys jf)
      have he3 : Exec (b := false) (.storeR 4 (.reg 5) (.load 1 (.reg 5))) σb σc 4 := by
        have hv1 : evalN (.reg 5) σb = j := hj_reg
        have hv2 : evalR (.load 1 (.reg 5)) σb = T.ys jf := by
          simp [evalR, evalN, σb, σa, hj_reg, hyj]
        dsimp only [σc]; rw [← hv1, ← hv2]; exact .storeR _ _ _ _
      refine ⟨σc, _, .seq he1 (.seq he2' he3), by omega, hj_reg,
        by simp [evalN, σc, σb, σa, hm, hm0], by simp [evalN, σc, σb, σa, hm, hm0],
        hRR, hAN, hHN, fun r hr ↦ by simp [σc, σb, σa, hr, hRN r hr],
        fun id h2 h3 h4 ↦ ⟨by simp [σc, σb, σa, h2, h3, h4, (hAR id h2 h3 h4).1],
          by simp [σc, σb, σa, h2, h3, h4, (hAR id h2 h3 h4).2]⟩,
        fun i hi ↦ ?_,
        by simp only [σc, σb, σa, RealRAMState.writeRegN_highR, RealRAMState.writeArrR_highR_self,
             RealRAMState.writeArrR_highR_ne _ (by decide : (2 : Fin 16) ≠ 4),
             RealRAMState.writeArrR_highR_ne _ (by decide : (2 : Fin 16) ≠ 3)]
           exact max_le hH2 (le_max_of_le_right (by omega)),
        by simp only [σc, σb, σa, RealRAMState.writeRegN_highR, RealRAMState.writeArrR_highR_self,
             RealRAMState.writeArrR_highR_ne _ (by decide : (3 : Fin 16) ≠ 4)]
           exact max_le hH3 (le_max_of_le_right (by omega)),
        by simp only [σc, σb, σa, RealRAMState.writeRegN_highR, RealRAMState.writeArrR_highR_self]
           exact max_le hH4 (le_max_of_le_right (by omega))⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hne : i.val ≠ j := hlt.ne
        obtain ⟨hx, hgy, hy⟩ := hprev i hlt
        exact ⟨by simp [σc, σb, σa, hne, hx], by simp [σc, σb, σa, hne, hgy],
          by simp [σc, σb, σa, hne, hy]⟩
      · have hi_eq : i = jf := Fin.ext heq
        subst hi_eq
        exact ⟨by simp [σc, σb, σa, jf], by simp [σc, σb, jf], by simp [σc, jf]⟩)
  obtain ⟨σ₁, t, he, ⟨hRR, hAN, hHN, hRN, hAR, hall, hH2, hH3, hH4⟩, _, ht⟩ := hfor
  have hi_lt : ∀ i : Fin (T.m + 1), i.val < evalN (.add (.reg 0) (.const 1)) σ₀ := fun i ↦ by
    simp only [evalN, hm0]; exact i.isLt
  refine ⟨σ₁, t, he, (hRN 0 (by decide)).trans hm0,
    fun i ↦ (hall i (hi_lt i)).1, fun i ↦ (hall i (hi_lt i)).2.1, fun i ↦ (hall i (hi_lt i)).2.2,
    hRR, hAN, hHN, hRN, hAR, hH2, hH3, hH4, ?_⟩
  have hev1 : evalN (.const 0) σ₀ = 0 := rfl
  have hev2 : evalN (.add (.reg 0) (.const 1)) σ₀ = T.m + 1 := by simp [evalN, hm0]
  have hc1 : costN (.const 0) = 1 := rfl
  have hc2 : costN (.add (.reg 0) (.const 1)) = 3 := rfl
  rw [hc1, hc2, hev1, hev2] at ht; omega

/-- Frame-preserving Hoare rule for `loadReflectProg` from arbitrary state `σ₀`: loads `T.reflect`
into `(arrR 2, arrR 3, arrR 4)` while preserving `regR`, `arrR` outside `{2, 3, 4}`, `arrN`, and
`regN` outside `{5, 6}`. -/
theorem exec_loadReflectProg_frame (T : Terrain) (σ₀ : RealRAMState)
    (hm0 : σ₀.regN 0 = T.m)
    (h01 : ∀ i : Fin (T.m + 1), σ₀.arrR 0 i.val = T.xs i ∧ σ₀.arrR 1 i.val = T.ys i) :
    ∃ σ₁ t, Exec loadReflectProg σ₀ σ₁ t ∧
      σ₁.regN 0 = T.m ∧
      (∀ i : Fin (T.m + 1), σ₁.arrR 2 i.val = T.reflect.xs i) ∧
      (∀ i : Fin (T.m + 1), σ₁.arrR 3 i.val = (T.reflect.groundedKnot i) 1) ∧
      (∀ i : Fin (T.m + 1), σ₁.arrR 4 i.val = T.reflect.ys i) ∧
      σ₁.regR = σ₀.regR ∧ σ₁.arrN = σ₀.arrN ∧ σ₁.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 5 → r ≠ 6 → σ₁.regN r = σ₀.regN r) ∧
      (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → id ≠ 4 →
        σ₁.arrR id = σ₀.arrR id ∧ σ₁.highR id = σ₀.highR id) ∧
      σ₁.highR 2 ≤ max (σ₀.highR 2) (T.m + 1) ∧
      σ₁.highR 3 ≤ max (σ₀.highR 3) (T.m + 1) ∧
      σ₁.highR 4 ≤ max (σ₀.highR 4) (T.m + 1) ∧
      t ≤ 45 * (T.m + 1) + 10 := by
  let Inv : ℕ → RealRAMState → Prop := fun j σ ↦
    σ.regR = σ₀.regR ∧ σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN ∧
    (∀ r : Fin 32, r ≠ 5 → r ≠ 6 → σ.regN r = σ₀.regN r) ∧
    (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → id ≠ 4 →
      σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
    (∀ i : Fin (T.m + 1), i.val < j →
      σ.arrR 2 i.val = T.reflect.xs i ∧
      σ.arrR 3 i.val = (T.reflect.groundedKnot i) 1 ∧
      σ.arrR 4 i.val = T.reflect.ys i) ∧
    σ.highR 2 ≤ max (σ₀.highR 2) (T.m + 1) ∧
    σ.highR 3 ≤ max (σ₀.highR 3) (T.m + 1) ∧
    σ.highR 4 ≤ max (σ₀.highR 4) (T.m + 1)
  have hfor := exec_forRange (r := 5) (lo := .const 0) (hi := .add (.reg 0) (.const 1))
    (body := seqList [
      .setN 6 (.sub (.reg 0) (.reg 5)),
      .storeR 2 (.reg 5) (.neg (.load 0 (.reg 6))),
      .ite (.neq (.reg 5) (.const 0))
        (.storeR 3 (.reg 5) (.const 0))
        (.storeR 3 (.reg 5) (.load 1 (.reg 6))),
      .storeR 4 (.reg 5) (.load 1 (.reg 6))]) Inv 25 σ₀
    (by simp [evalN, hm0]) (by simp [evalN, hm0])
    ⟨rfl, rfl, rfl, fun r h5 _ ↦ by simp [h5], fun _ _ _ _ ↦ ⟨rfl, rfl⟩,
      fun _ h ↦ by simp [evalN] at h, le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
    (fun j σ _ hj_lt hj_reg _ ⟨hRR, hAN, hHN, hRN, hAR, hprev, hH2, hH3, hH4⟩ ↦ by
      have hm : σ.regN 0 = T.m := (hRN 0 (by decide) (by decide)).trans hm0
      have hj_bd : j < T.m + 1 := by simpa [evalN, hm0] using hj_lt
      let jf : Fin (T.m + 1) := ⟨j, hj_bd⟩
      have hrev_val : T.m - j = jf.rev.val := by simp [jf, Fin.val_rev]
      let σa := σ.writeRegN 6 jf.rev.val
      have he0 : Exec (b := false) (.setN 6 (.sub (.reg 0) (.reg 5))) σ σa 4 := by
        have hv : evalN (.sub (.reg 0) (.reg 5)) σ = jf.rev.val := by
          simp [evalN, hm, hj_reg, hrev_val]
        dsimp only [σa]; rw [← hv]; exact .setN _ _ _
      have hxj : σa.arrR 0 (σa.regN 6) = T.xs jf.rev := by
        simp only [σa, RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_regN_self]
        rw [(hAR 0 (by decide) (by decide) (by decide)).1]; exact (h01 jf.rev).1
      have hyj : σa.arrR 1 (σa.regN 6) = T.ys jf.rev := by
        simp only [σa, RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_regN_self]
        rw [(hAR 1 (by decide) (by decide) (by decide)).1]; exact (h01 jf.rev).2
      let σb := σa.writeArrR 2 j (T.reflect.xs jf)
      have he1 : Exec (b := false) (.storeR 2 (.reg 5) (.neg (.load 0 (.reg 6)))) σa σb 5 := by
        have hv1 : evalN (.reg 5) σa = j := by simp [evalN, σa, hj_reg]
        have hv2 : evalR (.neg (.load 0 (.reg 6))) σa = T.reflect.xs jf := by
          simp [evalR, evalN, hxj]
        dsimp only [σb]; rw [← hv1, ← hv2]; exact .storeR _ _ _ _
      let σc := σb.writeArrR 3 j ((T.reflect.groundedKnot jf) 1)
      have he2 : ∃ t2, Exec (b := false) (.ite (.neq (.reg 5) (.const 0))
          (.storeR 3 (.reg 5) (.const 0)) (.storeR 3 (.reg 5) (.load 1 (.reg 6)))) σb σc t2 ∧
          t2 ≤ 8 := by
        by_cases hj0 : j = 0
        · have hc : evalB (.neq (.reg 5) (.const 0)) σb = true := by
            simp [evalN, σb, σa, hj_reg, hj0]
          have hgy0 : (T.reflect.groundedKnot jf) 1 = 0 := by
            rw [Terrain.groundedKnot_of_val_zero T.reflect (i := jf) hj0]; simp
          have hst : Exec (b := false) (.storeR 3 (.reg 5) (.const 0)) σb σc 3 := by
            have hv1 : evalN (.reg 5) σb = j := by simp [evalN, σb, σa, hj_reg]
            have hv2 : evalR (.const 0) σb = (T.reflect.groundedKnot jf) 1 := hgy0.symm
            dsimp only [σc]; rw [← hv1, ← hv2]; exact .storeR _ _ _ _
          exact ⟨_, .iteTrue hc hst, by decide⟩
        · have hc : evalB (.neq (.reg 5) (.const 0)) σb = false := by
            simp [evalN, σb, σa, hj_reg, hj0]
          have hgy : (T.reflect.groundedKnot jf) 1 = T.reflect.ys jf := by
            rw [Terrain.groundedKnot_of_val_ne_zero T.reflect (i := jf) hj0]; rfl
          have hst : Exec (b := false) (.storeR 3 (.reg 5) (.load 1 (.reg 6))) σb σc 4 := by
            have hv1 : evalN (.reg 5) σb = j := by simp [evalN, σb, σa, hj_reg]
            have hv2 : evalR (.load 1 (.reg 6)) σb = (T.reflect.groundedKnot jf) 1 := by
              rw [hgy]; simp [evalR, evalN, σb, hyj]
            dsimp only [σc]; rw [← hv1, ← hv2]; exact .storeR _ _ _ _
          exact ⟨_, .iteFalse hc hst, by decide⟩
      obtain ⟨t2, he2', ht2⟩ := he2
      let σd := σc.writeArrR 4 j (T.reflect.ys jf)
      have he3 : Exec (b := false) (.storeR 4 (.reg 5) (.load 1 (.reg 6))) σc σd 4 := by
        have hv1 : evalN (.reg 5) σc = j := by simp [evalN, σc, σb, σa, hj_reg]
        have hv2 : evalR (.load 1 (.reg 6)) σc = T.reflect.ys jf := by
          simp [evalR, evalN, σc, σb, hyj]
        dsimp only [σd]; rw [← hv1, ← hv2]; exact .storeR _ _ _ _
      refine ⟨σd, _, .seq he0 (.seq he1 (.seq he2' he3)), by omega,
        by simp [σd, σc, σb, σa, hj_reg],
        by simp [evalN, σd, σc, σb, σa, hm, hm0], by simp [evalN, σd, σc, σb, σa, hm, hm0],
        hRR, hAN, hHN,
        fun r h5 h6 ↦ by simp [σd, σc, σb, σa, h5, h6, hRN r h5 h6],
        fun id h2 h3 h4 ↦ ⟨by simp [σd, σc, σb, σa, h2, h3, h4, (hAR id h2 h3 h4).1],
          by simp [σd, σc, σb, σa, h2, h3, h4, (hAR id h2 h3 h4).2]⟩,
        fun i hi ↦ ?_,
        by simp only [σd, σc, σb, σa, RealRAMState.writeRegN_highR,
             RealRAMState.writeArrR_highR_self,
             RealRAMState.writeArrR_highR_ne _ (by decide : (2 : Fin 16) ≠ 4),
             RealRAMState.writeArrR_highR_ne _ (by decide : (2 : Fin 16) ≠ 3)]
           exact max_le hH2 (le_max_of_le_right (by omega)),
        by simp only [σd, σc, σb, σa, RealRAMState.writeRegN_highR,
             RealRAMState.writeArrR_highR_self,
             RealRAMState.writeArrR_highR_ne _ (by decide : (3 : Fin 16) ≠ 4)]
           exact max_le hH3 (le_max_of_le_right (by omega)),
        by simp only [σd, σc, σb, σa, RealRAMState.writeRegN_highR,
             RealRAMState.writeArrR_highR_self]
           exact max_le hH4 (le_max_of_le_right (by omega))⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hne : i.val ≠ j := hlt.ne
        obtain ⟨hx, hgy, hy⟩ := hprev i hlt
        exact ⟨by simp [σd, σc, σb, σa, hne, hx], by simp [σd, σc, σb, σa, hne, hgy],
          by simp [σd, σc, σb, σa, hne, hy]⟩
      · have hi_eq : i = jf := Fin.ext heq
        subst hi_eq
        exact ⟨by simp [σd, σc, σb, jf], by simp [σd, σc, jf], by simp [σd, jf]⟩)
  obtain ⟨σ₁, t, he, ⟨hRR, hAN, hHN, hRN, hAR, hall, hH2, hH3, hH4⟩, _, ht⟩ := hfor
  have hi_lt : ∀ i : Fin (T.m + 1), i.val < evalN (.add (.reg 0) (.const 1)) σ₀ := fun i ↦ by
    simp only [evalN, hm0]; exact i.isLt
  refine ⟨σ₁, t, he, (hRN 0 (by decide) (by decide)).trans hm0,
    fun i ↦ (hall i (hi_lt i)).1, fun i ↦ (hall i (hi_lt i)).2.1, fun i ↦ (hall i (hi_lt i)).2.2,
    hRR, hAN, hHN, hRN, hAR, hH2, hH3, hH4, ?_⟩
  have hev1 : evalN (.const 0) σ₀ = 0 := rfl
  have hev2 : evalN (.add (.reg 0) (.const 1)) σ₀ = T.m + 1 := by simp [evalN, hm0]
  have hc1 : costN (.const 0) = 1 := rfl
  have hc2 : costN (.add (.reg 0) (.const 1)) = 3 := rfl
  rw [hc1, hc2, hev1, hev2] at ht; omega

/-! ## Case (i) Subroutines: Init, Wall Scan, Vertex Scan, Two-Pointer Merge -/

/-- Initialize `BestTriInv T` in `regR 0..6` with the base-spanning degenerate triangle
`(T.leftBase, T.rightBase, T.leftBase)` of perimeter `2 * (T.rightX - T.leftX)`. -/
@[expose] def case1InitStmt : Stmt false :=
  seqList [
    .setR 0 (.mul (.const 2) (.sub (.load 0 (.reg 0)) (.load 0 (.const 0)))),
    .setR 1 (.load 0 (.const 0)),
    .setR 2 (.const 0),
    .setR 3 (.load 0 (.reg 0)),
    .setR 4 (.const 0),
    .setR 5 (.load 0 (.const 0)),
    .setR 6 (.const 0)
  ]

theorem exec_case1InitStmt (T : Terrain) :
    ∃ σ₁ t, Exec case1InitStmt (RealRAMState.ofTerrain T) σ₁ t ∧
      BestTriInv T σ₁ ∧
      σ₁.regR 0 = 2 * (T.rightX - T.leftX) ∧
      σ₁.regN 0 = T.m ∧
      (∀ i : Fin (T.m + 1), σ₁.arrR 0 i.val = T.xs i ∧ σ₁.arrR 1 i.val = T.ys i) ∧
      (∀ id : Fin 16, σ₁.highR id ≤ T.m + 1) ∧
      (∀ id : Fin 16, σ₁.highN id = 0) ∧
      t ≤ 25 := by
  let σ₀ := RealRAMState.ofTerrain T
  have hm0 : σ₀.regN 0 = T.m := by simp [σ₀]
  have h01 : ∀ i : Fin (T.m + 1), σ₀.arrR 0 i.val = T.xs i ∧ σ₀.arrR 1 i.val = T.ys i := fun i ↦ by
    refine ⟨?_, ?_⟩
    · simp only [σ₀, RealRAMState.ofTerrain_arrR, ↓reduceIte, i.isLt, ↓reduceDIte]
    · simp only [σ₀, RealRAMState.ofTerrain_arrR, show (1 : Fin 16) ≠
      0 by decide, ↓reduceIte, i.isLt,
        ↓reduceDIte]
  have hx0 : σ₀.arrR 0 0 = T.leftX := (h01 0).1
  have hxm : σ₀.arrR 0 T.m = T.rightX := (h01 (Fin.last T.m)).1
  let s1 := σ₀.writeRegR 0 (2 * (T.rightX - T.leftX))
  let s2 := s1.writeRegR 1 T.leftX
  let s3 := s2.writeRegR 2 0
  let s4 := s3.writeRegR 3 T.rightX
  let s5 := s4.writeRegR 4 0
  let s6 := s5.writeRegR 5 T.leftX
  let s7 := s6.writeRegR 6 0
  have e1 : Exec (b := false)
      (.setR 0 (.mul (.const 2) (.sub (.load 0 (.reg 0)) (.load 0 (.const 0))))) σ₀ s1 8 := by
    have hv : evalR (.mul (.const 2) (.sub (.load 0 (.reg 0)) (.load 0 (.const 0)))) σ₀ =
        2 * (T.rightX - T.leftX) := by simp [evalR, evalN, hm0, hx0, hxm]
    dsimp only [s1]; rw [← hv]; exact .setR _ _ _
  have e2 : Exec (b := false) (.setR 1 (.load 0 (.const 0))) s1 s2 3 := by
    have hv : evalR (.load 0 (.const 0)) s1 = T.leftX := by simp [evalR, evalN, s1, hx0]
    dsimp only [s2]; rw [← hv]; exact .setR _ _ _
  have e3 : Exec (b := false) (.setR 2 (.const 0)) s2 s3 2 := .setR _ _ _
  have e4 : Exec (b := false) (.setR 3 (.load 0 (.reg 0))) s3 s4 3 := by
    have hv : evalR (.load 0 (.reg 0)) s3 = T.rightX := by
      simp [evalR, evalN, s3, s2, s1, hm0, hxm]
    dsimp only [s4]; rw [← hv]; exact .setR _ _ _
  have e5 : Exec (b := false) (.setR 4 (.const 0)) s4 s5 2 := .setR _ _ _
  have e6 : Exec (b := false) (.setR 5 (.load 0 (.const 0))) s5 s6 3 := by
    have hv : evalR (.load 0 (.const 0)) s5 = T.leftX := by
      simp [evalR, evalN, s5, s4, s3, s2, s1, hx0]
    dsimp only [s6]; rw [← hv]; exact .setR _ _ _
  have e7 : Exec (b := false) (.setR 6 (.const 0)) s6 s7 2 := .setR _ _ _
  have ha_b : T.leftBase ∈ T.base := ⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩
  have hb_b : T.rightBase ∈ T.base := ⟨T.leftX_lt_rightX.le, le_refl _, rfl⟩
  have htri : TriangleInTerrain T T.leftBase T.rightBase T.leftBase := by
    rw [triangleInTerrain_iff_visible]
    exact ⟨T.visible_of_mem_base ha_b hb_b, T.visible_of_mem_base hb_b ha_b,
      T.visible_of_mem_base ha_b ha_b⟩
  have hper : trianglePerimeter T.leftBase T.rightBase T.leftBase = 2 * (T.rightX - T.leftX) := by
    simp only [trianglePerimeter_eq_sum]
    have h1 := dist_of_y_zero (p := T.leftBase) (q := T.rightBase) rfl rfl T.leftX_lt_rightX.le
    rw [dist_comm T.rightBase T.leftBase, dist_self, h1]
    simp only [Terrain.leftBase_zero, Terrain.rightBase_zero]; ring
  refine ⟨s7, _, .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 e7))))), ?_,
    by simp [s7, s6, s5, s4, s3, s2, s1], hm0, h01,
    fun id ↦ by simp [s7, s6, s5, s4, s3, s2, s1, σ₀]; split_ifs <;> omega,
    fun id ↦ by simp [s7, s6, s5, s4, s3, s2, s1, σ₀], by decide⟩
  have ha7 : mkPt (s7.regR 1) (s7.regR 2) = T.leftBase :=
    point_ext (by simp [s7, s6, s5, s4, s3, s2]) (by simp [s7, s6, s5, s4, s3, s2])
  have hb7 : mkPt (s7.regR 3) (s7.regR 4) = T.rightBase :=
    point_ext (by simp [s7, s6, s5, s4]) (by simp [s7, s6, s5, s4])
  have hc7 : mkPt (s7.regR 5) (s7.regR 6) = T.leftBase :=
    point_ext (by simp [s7, s6]) (by simp [s7, s6])
  have h07 : s7.regR 0 = 2 * (T.rightX - T.leftX) := by simp [s7, s6, s5, s4, s3, s2, s1]
  exact ⟨by rw [ha7, hb7, hc7]; exact htri, by rw [ha7]; exact ha_b, by rw [hb7]; exact hb_b,
    by rw [ha7, hb7, hc7, h07]; exact hper⟩

/-- Expression for `lineY (Q' u) (Q' w) T'.rightX` from active terrain arrays `(arrR 2, arrR 3)`
and `regN 0 = T'.m`. -/
@[expose] def wallYHitExpr (uE wE : NExpr) : RExpr :=
  .add (.load 3 uE)
    (.mul (.sub (.load 3 wE) (.load 3 uE))
      (.div (.sub (.load 2 (.reg 0)) (.load 2 uE))
            (.sub (.load 2 wE) (.load 2 uE))))

/-- `O(m)` `.segOpt` scan of the right wall (`isReflect = false`, active terrain `T`) or left wall
(`isReflect = true`, active terrain `T.reflect`), reading the final monotone stack `S_fin` from
`arrN 0[0 .. regN 1 - 1]` with zero array writes. -/
@[expose] def case1WallScanStmt (isReflect : Bool) : Stmt true :=
  Stmt.forRange 2 (.const 0) (.sub (.reg 1) (.const 1)) (seqList [
    .setN 3 (.load 0 (.reg 2)),
    .setN 4 (.load 0 (.add (.reg 2) (.const 1))),
    .setR 15 (wallYHitExpr (.reg 3) (.reg 4)),
    .ite (.neq (.reg 2) (.const 0))
      (.setR 13 (.const 0))
      (seqList [
        .setN 5 (.load 0 (.sub (.reg 2) (.const 1))),
        .setR 13 (wallYHitExpr (.reg 5) (.reg 3))
      ]),
    (if isReflect then
      seqList [
        .setR 12 (.neg (.load 2 (.reg 0))),
        .setR 14 (.neg (.load 2 (.reg 0))),
        .setR 16 (.neg (.load 2 (.reg 0))),
        .setR 17 (.const 0),
        .setR 18 (.neg (.load 2 (.reg 3))),
        .setR 19 (.load 3 (.reg 3))
      ]
    else
      seqList [
        .setR 12 (.load 2 (.reg 0)),
        .setR 14 (.load 2 (.reg 0)),
        .setR 16 (.load 2 (.reg 3)),
        .setR 17 (.load 3 (.reg 3)),
        .setR 18 (.load 2 (.reg 0)),
        .setR 19 (.const 0)
      ]),
    checkSegOptStmt
  ])

/-- Exact Hoare rule for `case1WallScanStmt`: covers every point on the right wall of `T`
(`isReflect = false`) or left wall of `T` (`isReflect = true`) in `≤ 250 * (T.m + 1) + 20` steps
with zero array writes. -/
theorem exec_case1WallScanStmt (T : Terrain) (isReflect : Bool) (σ₀ : RealRAMState)
    (hbest : BestTriInv T σ₀)
    (hN0 : σ₀.regN 0 = T.m)
    (hxs : ∀ i : Fin ((if isReflect then T.reflect else T).m + 1),
      σ₀.arrR 2 i.val = (if isReflect then T.reflect else T).xs i)
    (hgy : ∀ i : Fin ((if isReflect then T.reflect else T).m + 1),
      σ₀.arrR 3 i.val = ((if isReflect then T.reflect else T).groundedKnot i) 1)
    (hst : StackMatches (if isReflect then T.reflect else T)
      (runMonotoneStack (if isReflect then T.reflect else T)
        ((if isReflect then T.reflect else T).m + 1) (le_refl _)).1 σ₀) :
    ∃ σ' t, Exec (case1WallScanStmt isReflect) σ₀ σ' t ∧
      BestTriInv T σ' ∧
      σ₀.regR 0 ≤ σ'.regR 0 ∧
      (∀ (a b : Point) (y : ℝ), a ∈ T.base → b ∈ T.base →
        let xWall := if isReflect then T.leftX else T.rightX
        let yTop := if isReflect then T.ys 0 else T.ys (Fin.last T.m)
        y ∈ Ioc (0 : ℝ) yTop →
        T.Visible a (mkPt xWall y) → T.Visible b (mkPt xWall y) →
        trianglePerimeter a b (mkPt xWall y) ≤ σ'.regR 0) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.arrN = σ₀.arrN ∧
      σ'.highR = σ₀.highR ∧ σ'.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → σ'.regN r = σ₀.regN r) ∧
      t ≤ 270 * (T.m + 1) + 20 := by
  let T' : Terrain := if isReflect then T.reflect else T
  have hm' : T'.m = T.m := by cases isReflect <;> rfl
  let st := (runMonotoneStack T' (T'.m + 1) (le_refl _)).1
  have hst' : StackMatches T' st σ₀ := hst
  have hspec := rightWallSegs_spec T'
  have hlen_le : st.length - 1 ≤ T.m := by
    have h1 := hspec.1
    rw [rightWallSegs_length] at h1
    change st.length - 1 ≤ T'.m at h1
    omega
  have hinv_st := runMonotoneStack_invariant T' (T'.m + 1) (le_refl _) (Nat.succ_pos _)
  have hst_ge2 : 2 ≤ st.length := by
    have hne : st ≠ [] := hinv_st.1
    have hlast0 : st.getLast hne = 0 := hinv_st.2.1
    have hhead : st.head hne = Fin.last T'.m :=
      hinv_st.2.2.1.trans (Fin.ext (by simp))
    cases h : st with
    | nil => exact (hne h).elim
    | cons a tl =>
      cases tl with
      | nil =>
        have h1 : a = Fin.last T'.m := by simpa [h] using hhead
        have h2 : a = 0 := by simpa [h] using hlast0
        have h3 := congrArg Fin.val (h1.symm.trans h2)
        have hmpos := T'.hm; simp only [Fin.val_last, Fin.val_zero] at h3; omega
      | cons _ _ => simp
  have hsegs_len : (rightWallSegs T').length = st.length - 1 := rightWallSegs_length T'
  let Inv : ℕ → RealRAMState → Prop := fun p σ ↦
    BestTriInv T σ ∧ σ₀.regR 0 ≤ σ.regR 0 ∧
    (∀ j, j < p → j < st.length - 1 →
      let idx : Fin (st.length - 1) := ⟨st.length - 2 - j, by omega⟩
      let seg := (rightWallSegs T')[idx.val]'(by rw [hsegs_len]; exact idx.isLt)
      ∀ y ∈ Icc seg.1 seg.2.1,
        blockedTriPerim (mkPt T'.rightX y) seg.2.2 T'.rightBase ≤ σ.regR 0) ∧
    σ.arrR = σ₀.arrR ∧ σ.arrN = σ₀.arrN ∧
    σ.highR = σ₀.highR ∧ σ.highN = σ₀.highN ∧
    (∀ r : Fin 32, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → σ.regN r = σ₀.regN r)
  have hlo_le_hi : evalN (.const 0) σ₀ ≤ evalN (.sub (.reg 1) (.const 1)) σ₀ := by simp [evalN]
  have hfor := exec_forRange (r := 2) (lo := .const 0) (hi := .sub (.reg 1) (.const 1))
    (body := seqList [
      .setN 3 (.load 0 (.reg 2)),
      .setN 4 (.load 0 (.add (.reg 2) (.const 1))),
      .setR 15 (wallYHitExpr (.reg 3) (.reg 4)),
      .ite (.neq (.reg 2) (.const 0))
        (.setR 13 (.const 0))
        (seqList [
          .setN 5 (.load 0 (.sub (.reg 2) (.const 1))),
          .setR 13 (wallYHitExpr (.reg 5) (.reg 3))
        ]),
      (if isReflect then
        seqList [
          .setR 12 (.neg (.load 2 (.reg 0))),
          .setR 14 (.neg (.load 2 (.reg 0))),
          .setR 16 (.neg (.load 2 (.reg 0))),
          .setR 17 (.const 0),
          .setR 18 (.neg (.load 2 (.reg 3))),
          .setR 19 (.load 3 (.reg 3))
        ]
      else
        seqList [
          .setR 12 (.load 2 (.reg 0)),
          .setR 14 (.load 2 (.reg 0)),
          .setR 16 (.load 2 (.reg 3)),
          .setR 17 (.load 3 (.reg 3)),
          .setR 18 (.load 2 (.reg 0)),
          .setR 19 (.const 0)
        ]),
      checkSegOptStmt
    ]) Inv 250 σ₀ hlo_le_hi (by simp [evalN])
    ⟨hbest, le_refl _, fun _ h _ ↦ by simp [evalN] at h, rfl, rfl, rfl, rfl,
      fun r h2 _ _ _ ↦ by simp [h2]⟩
    (fun p σ _ hp_lt hp_reg _ ⟨hb_σ, hge_σ, hdone_σ, hAR, hAN, hHR, hHN, hRN⟩ ↦ by
      have hp_bd : p < st.length - 1 := by simpa [evalN, hst'.1] using hp_lt
      have hN0_σ : σ.regN 0 = T'.m := by
        rw [hRN 0 (by decide) (by decide) (by decide) (by decide), hN0, hm']
      have hN1_σ : σ.regN 1 = st.length := by
        rw [hRN 1 (by decide) (by decide) (by decide) (by decide), hst'.1]
      let idx : Fin (st.length - 1) := ⟨st.length - 2 - p, by omega⟩
      let u := st[idx.val + 1]'(by omega)
      let w := st[idx.val]'(by omega)
      have hu_arr : σ.arrN 0 p = u.val := by
        rw [hAN]; have h := hst'.2 p (by omega)
        have e : st.length - 1 - p = idx.val + 1 := by simp only [idx]; omega
        simpa only [u, e] using h
      have hw_arr : σ.arrN 0 (p + 1) = w.val := by
        rw [hAN]; have h := hst'.2 (p + 1) (by omega)
        have e : st.length - 1 - (p + 1) = idx.val := by simp only [idx]; omega
        simpa only [w, e] using h
      have hxs_σ : ∀ i : Fin (T'.m + 1), σ.arrR 2 i.val = T'.xs i := fun i ↦ by
        rw [hAR]; cases isReflect <;> simpa [T'] using hxs i
      have hgy_σ : ∀ i : Fin (T'.m + 1), σ.arrR 3 i.val = (T'.groundedKnot i) 1 := fun i ↦ by
        rw [hAR]; cases isReflect <;> simpa [T'] using hgy i
      have hRx_σ : σ.arrR 2 T'.m = T'.rightX := hxs_σ (Fin.last T'.m)
      let s1 := σ.writeRegN 3 u.val
      let s2 := s1.writeRegN 4 w.val
      let yHi := lineY (T'.groundedKnot u) (T'.groundedKnot w) T'.rightX
      let s3 := s2.writeRegR 15 yHi
      have e1 : Exec (b := true) (.setN 3 (.load 0 (.reg 2))) σ s1 3 := by
        have hv : evalN (.load 0 (.reg 2)) σ = u.val := by simp [evalN, hp_reg, hu_arr]
        dsimp only [s1]; rw [← hv]; exact .setN _ _ _
      have e2 : Exec (b := true) (.setN 4 (.load 0 (.add (.reg 2) (.const 1)))) s1 s2 5 := by
        have hv : evalN (.load 0 (.add (.reg 2) (.const 1))) s1 = w.val := by
          simp [evalN, s1, hp_reg, hw_arr]
        dsimp only [s2]; rw [← hv]; exact .setN _ _ _
      have e3 : Exec (b := true) (.setR 15 (wallYHitExpr (.reg 3) (.reg 4))) s2 s3
          (1 + costR (wallYHitExpr (.reg 3) (.reg 4))) := by
        have hv : evalR (wallYHitExpr (.reg 3) (.reg 4)) s2 = yHi := by
          simp only [wallYHitExpr, evalR, evalN, s2, s1, RealRAMState.writeRegN_arrR,
            RealRAMState.writeRegN_regN_ne _ (by decide : (3 : Fin 32) ≠ 4),
            RealRAMState.writeRegN_regN_ne _ (by decide : (0 : Fin 32) ≠ 4),
            RealRAMState.writeRegN_regN_ne _ (by decide : (0 : Fin 32) ≠ 3),
            RealRAMState.writeRegN_regN_self, hN0_σ, hxs_σ u, hxs_σ w, hgy_σ u, hgy_σ w, hRx_σ,
            yHi, lineY_eq_formula, Terrain.groundedKnot_zero_x]
        dsimp only [s3]; rw [← hv]; exact .setR _ _ _
      let yLo := if h : idx.val + 2 < st.length then
        lineY (T'.groundedKnot (st[idx.val + 2]'h)) (T'.groundedKnot u) T'.rightX else 0
      have hbranch : ∃ s4 t4, Exec (b := true)
          (.ite (.neq (.reg 2) (.const 0)) (.setR 13 (.const 0))
            (seqList [.setN 5 (.load 0 (.sub (.reg 2) (.const 1))),
              .setR 13 (wallYHitExpr (.reg 5) (.reg 3))])) s3 s4 t4 ∧
          s4.regR 13 = yLo ∧ s4.regR 15 = yHi ∧
          (∀ r : Fin 32, r < 7 → s4.regR r = σ.regR r) ∧
          s4.regN 0 = T'.m ∧ s4.regN 2 = p ∧ s4.regN 3 = u.val ∧
          (∀ r : Fin 32, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → s4.regN r = σ₀.regN r) ∧
          s4.arrR = σ₀.arrR ∧ s4.arrN = σ₀.arrN ∧ s4.highR = σ₀.highR ∧ s4.highN = σ₀.highN ∧
          t4 ≤ 30 := by
        by_cases hp0 : p = 0
        · have hc : evalB (.neq (.reg 2) (.const 0)) s3 = true := by
            simp [evalN, s3, s2, s1, hp_reg, hp0]
          have hnot : ¬ (idx.val + 2 < st.length) := by simp only [idx]; omega
          have hyLo0 : yLo = 0 := by simp [yLo, hnot]
          refine ⟨s3.writeRegR 13 0, _, .iteTrue hc (.setR 13 (.const 0) s3),
            by simp [hyLo0], by simp [s3],
            fun r hr ↦ by
              have h13 : r ≠ 13 := fun h ↦ by subst h; omega
              have h15 : r ≠ 15 := fun h ↦ by subst h; omega
              simp [s3, s2, s1, h13, h15],
            by simp [s3, s2, s1, hN0_σ], by simp [s3, s2, s1, hp_reg], by simp [s3, s2, s1],
            fun r h2 h3 h4 h5 ↦ by simp [s3, s2, s1, h3, h4, hRN r h2 h3 h4 h5],
            hAR, hAN, hHR, hHN, by decide⟩
        · have hc : evalB (.neq (.reg 2) (.const 0)) s3 = false := by
            simp [evalN, s3, s2, s1, hp_reg, hp0]
          have h2lt : idx.val + 2 < st.length := by simp only [idx]; omega
          let vPrev := st[idx.val + 2]'h2lt
          have hv_arr : s3.arrN 0 (p - 1) = vPrev.val := by
            change σ.arrN 0 (p - 1) = vPrev.val
            rw [hAN]; have h := hst'.2 (p - 1) (by omega)
            have e : st.length - 1 - (p - 1) = idx.val + 2 := by simp only [idx]; omega
            simpa only [vPrev, e] using h
          let a1 := s3.writeRegN 5 vPrev.val
          let a2 := a1.writeRegR 13 yLo
          have ea1 : Exec (b := true) (.setN 5 (.load 0 (.sub (.reg 2) (.const 1)))) s3 a1 5 := by
            have hv : evalN (.load 0 (.sub (.reg 2) (.const 1))) s3 = vPrev.val := by
              simp [evalN, s3, s2, s1, hp_reg, hv_arr]
            dsimp only [a1]; rw [← hv]; exact .setN _ _ _
          have ea2 : Exec (b := true) (.setR 13 (wallYHitExpr (.reg 5) (.reg 3))) a1 a2
              (1 + costR (wallYHitExpr (.reg 5) (.reg 3))) := by
            have hv : evalR (wallYHitExpr (.reg 5) (.reg 3)) a1 = yLo := by
              simp only [wallYHitExpr, evalR, evalN, a1, s3, s2, s1, RealRAMState.writeRegN_arrR,
                RealRAMState.writeRegR_arrR, RealRAMState.writeRegR_regN,
                RealRAMState.writeRegN_regN_ne _ (by decide : (3 : Fin 32) ≠ 5),
                RealRAMState.writeRegN_regN_ne _ (by decide : (3 : Fin 32) ≠ 4),
                RealRAMState.writeRegN_regN_ne _ (by decide : (0 : Fin 32) ≠ 5),
                RealRAMState.writeRegN_regN_ne _ (by decide : (0 : Fin 32) ≠ 4),
                RealRAMState.writeRegN_regN_ne _ (by decide : (0 : Fin 32) ≠ 3),
                RealRAMState.writeRegN_regN_self, hN0_σ, hxs_σ vPrev, hxs_σ u, hgy_σ vPrev,
                hgy_σ u, hRx_σ, yLo, h2lt, ↓reduceDIte, vPrev, lineY_eq_formula,
                  Terrain.groundedKnot_zero_x]
            dsimp only [a2]; rw [← hv]; exact .setR _ _ _
          refine ⟨a2, _, .iteFalse hc (.seq ea1 ea2), by simp [a2], by simp [a2, a1, s3],
            fun r hr ↦ by
              have h13 : r ≠ 13 := fun h ↦ by subst h; omega
              have h15 : r ≠ 15 := fun h ↦ by subst h; omega
              simp [a2, a1, s3, s2, s1, h13, h15],
            by simp [a2, a1, s3, s2, s1, hN0_σ], by simp [a2, a1, s3, s2, s1, hp_reg],
            by simp [a2, a1, s3, s2, s1],
            fun r h2 h3 h4 h5 ↦ by simp [a2, a1, s3, s2, s1, h3, h4, h5, hRN r h2 h3 h4 h5],
            hAR, hAN, hHR, hHN, by decide⟩
      obtain ⟨s4, t4, e4, h13_4, h15_4, h06_4, hN0_4, hN2_4, hN3_4, hRN4, hAR4, hAN4, hHR4, hHN4,
        ht4⟩ := hbranch
      -- Load `(regR 12, 14, 16, 17, 18, 19)` according to `isReflect`:
      let xW : ℝ := if isReflect then T.leftX else T.rightX
      let uL_pt : Point := if isReflect then T.leftBase else T'.groundedKnot u
      let uR_pt : Point := if isReflect then reflectX (T'.groundedKnot u) else T.rightBase
      let s5 := (((((s4.writeRegR 12 xW).writeRegR 14 xW).writeRegR 16 (uL_pt 0)).writeRegR
        17 (uL_pt 1)).writeRegR 18 (uR_pt 0)).writeRegR 19 (uR_pt 1)
      have e5 : ∃ t5, Exec (b := true)
          (if isReflect then
            seqList [.setR 12 (.neg (.load 2 (.reg 0))), .setR 14 (.neg (.load 2 (.reg 0))),
              .setR 16 (.neg (.load 2 (.reg 0))), .setR 17 (.const 0),
              .setR 18 (.neg (.load 2 (.reg 3))), .setR 19 (.load 3 (.reg 3))]
          else
            seqList [.setR 12 (.load 2 (.reg 0)), .setR 14 (.load 2 (.reg 0)),
              .setR 16 (.load 2 (.reg 3)), .setR 17 (.load 3 (.reg 3)),
              .setR 18 (.load 2 (.reg 0)), .setR 19 (.const 0)]) s4 s5 t5 ∧ t5 ≤ 25 := by
        have hRx4 : s4.arrR 2 T'.m = T'.rightX := by rw [hAR4, ← hAR]; exact hRx_σ
        have hux4 : s4.arrR 2 u.val = (T'.groundedKnot u) 0 := by
          rw [hAR4, ← hAR, Terrain.groundedKnot_zero_x]; exact hxs_σ u
        have huy4 : s4.arrR 3 u.val = (T'.groundedKnot u) 1 := by
          rw [hAR4, ← hAR]; exact hgy_σ u
        cases isReflect
        · have hxW : xW = T'.rightX := rfl
          have huL : uL_pt = T'.groundedKnot u := rfl
          have huR : uR_pt = T'.rightBase := rfl
          let c1 := s4.writeRegR 12 xW
          let c2 := c1.writeRegR 14 xW
          let c3 := c2.writeRegR 16 (uL_pt 0)
          let c4 := c3.writeRegR 17 (uL_pt 1)
          let c5 := c4.writeRegR 18 (uR_pt 0)
          have f1 : Exec (b := true) (.setR 12 (.load 2 (.reg 0))) s4 c1 3 := by
            have hv : evalR (.load 2 (.reg 0)) s4 = xW := by simp [evalR, evalN, hN0_4, hRx4, hxW]
            dsimp only [c1]; rw [← hv]; exact .setR _ _ _
          have f2 : Exec (b := true) (.setR 14 (.load 2 (.reg 0))) c1 c2 3 := by
            have hv : evalR (.load 2 (.reg 0)) c1 = xW := by
              simp [evalR, evalN, c1, hN0_4, hRx4, hxW]
            dsimp only [c2]; rw [← hv]; exact .setR _ _ _
          have f3 : Exec (b := true) (.setR 16 (.load 2 (.reg 3))) c2 c3 3 := by
            have hv : evalR (.load 2 (.reg 3)) c2 = uL_pt 0 := by
              simp [evalR, evalN, c2, c1, hN3_4, hux4, huL]
            dsimp only [c3]; rw [← hv]; exact .setR _ _ _
          have f4 : Exec (b := true) (.setR 17 (.load 3 (.reg 3))) c3 c4 3 := by
            have hv : evalR (.load 3 (.reg 3)) c3 = uL_pt 1 := by
              simp [evalR, evalN, c3, c2, c1, hN3_4, huy4, huL]
            dsimp only [c4]; rw [← hv]; exact .setR _ _ _
          have f5 : Exec (b := true) (.setR 18 (.load 2 (.reg 0))) c4 c5 3 := by
            have hv : evalR (.load 2 (.reg 0)) c4 = uR_pt 0 := by
              simp [evalR, evalN, c4, c3, c2, c1, hN0_4, hRx4, huR]
            dsimp only [c5]; rw [← hv]; exact .setR _ _ _
          have f6 : Exec (b := true) (.setR 19 (.const 0)) c5 s5 2 := by
            have hv : evalR (.const 0) c5 = uR_pt 1 := by simp [evalR, huR]
            change Exec _ c5 (c5.writeRegR 19 (uR_pt 1)) 2; rw [← hv]; exact .setR _ _ _
          exact ⟨_, .seq f1 (.seq f2 (.seq f3 (.seq f4 (.seq f5 f6)))), by decide⟩
        · have hxW : xW = -T'.rightX := by simp [xW, T', Terrain.reflect_rightX]
          have huL : uL_pt = mkPt (-T'.rightX) 0 :=
            point_ext (by simp [uL_pt, T', Terrain.reflect_rightX]) (by simp [uL_pt])
          have huR0 : uR_pt 0 = -(T'.groundedKnot u) 0 := by simp [uR_pt]
          have huR1 : uR_pt 1 = (T'.groundedKnot u) 1 := by simp [uR_pt]
          let c1 := s4.writeRegR 12 xW
          let c2 := c1.writeRegR 14 xW
          let c3 := c2.writeRegR 16 (uL_pt 0)
          let c4 := c3.writeRegR 17 (uL_pt 1)
          let c5 := c4.writeRegR 18 (uR_pt 0)
          have f1 : Exec (b := true) (.setR 12 (.neg (.load 2 (.reg 0)))) s4 c1 4 := by
            have hv : evalR (.neg (.load 2 (.reg 0))) s4 = xW := by
              simp [evalR, evalN, hN0_4, hRx4, hxW]
            dsimp only [c1]; rw [← hv]; exact .setR _ _ _
          have f2 : Exec (b := true) (.setR 14 (.neg (.load 2 (.reg 0)))) c1 c2 4 := by
            have hv : evalR (.neg (.load 2 (.reg 0))) c1 = xW := by
              simp [evalR, evalN, c1, hN0_4, hRx4, hxW]
            dsimp only [c2]; rw [← hv]; exact .setR _ _ _
          have f3 : Exec (b := true) (.setR 16 (.neg (.load 2 (.reg 0)))) c2 c3 4 := by
            have hv : evalR (.neg (.load 2 (.reg 0))) c2 = uL_pt 0 := by
              simp [evalR, evalN, c2, c1, hN0_4, hRx4, huL]
            dsimp only [c3]; rw [← hv]; exact .setR _ _ _
          have f4 : Exec (b := true) (.setR 17 (.const 0)) c3 c4 2 := by
            have hv : evalR (.const 0) c3 = uL_pt 1 := by simp [evalR, huL]
            dsimp only [c4]; rw [← hv]; exact .setR _ _ _
          have f5 : Exec (b := true) (.setR 18 (.neg (.load 2 (.reg 3)))) c4 c5 4 := by
            have hv : evalR (.neg (.load 2 (.reg 3))) c4 = uR_pt 0 := by
              simp [evalR, evalN, c4, c3, c2, c1, hN3_4, hux4, huR0]
            dsimp only [c5]; rw [← hv]; exact .setR _ _ _
          have f6 : Exec (b := true) (.setR 19 (.load 3 (.reg 3))) c5 s5 3 := by
            have hv : evalR (.load 3 (.reg 3)) c5 = uR_pt 1 := by
              simp [evalR, evalN, c5, c4, c3, c2, c1, hN3_4, huy4, huR1]
            change Exec _ c5 (c5.writeRegR 19 (uR_pt 1)) 3; rw [← hv]; exact .setR _ _ _
          exact ⟨_, .seq f1 (.seq f2 (.seq f3 (.seq f4 (.seq f5 f6)))), by decide⟩
      obtain ⟨t5, e5', ht5⟩ := e5
      -- Apply `rightWallSegs_spec T'` at `seg = (rightWallSegs T')[idx]` = `(yLo, yHi, Q' u)`:
      have hseg_eq : (rightWallSegs T')[idx.val]'(by rw [hsegs_len]; exact idx.isLt) =
          (yLo, yHi, T'.groundedKnot u) := by
        rw [rightWallSegs_getElem]
      have hseg_mem : (yLo, yHi, T'.groundedKnot u) ∈ rightWallSegs T' := by
        rw [← hseg_eq]; exact List.getElem_mem _
      obtain ⟨hyLo_nn, hyLo_le, hyHi_le, hu_cont, hvis_seg⟩ := hspec.2.1 _ hseg_mem
      have hbest5 : BestTriInv T s5 := by
        have h06_5 : ∀ r : Fin 32, r.val < 7 → s5.regR r = σ.regR r := fun r hr ↦ by
          have h12 : r ≠ 12 := fun h ↦ by subst h; omega
          have h14 : r ≠ 14 := fun h ↦ by subst h; omega
          have h16 : r ≠ 16 := fun h ↦ by subst h; omega
          have h17 : r ≠ 17 := fun h ↦ by subst h; omega
          have h18 : r ≠ 18 := fun h ↦ by subst h; omega
          have h19 : r ≠ 19 := fun h ↦ by subst h; omega
          simpa [s5, h12, h14, h16, h17, h18, h19] using h06_4 r hr
        simpa [bestTriInv_iff, h06_5 0 (by decide), h06_5 1 (by decide), h06_5 2 (by decide),
          h06_5 3 (by decide), h06_5 4 (by decide), h06_5 5 (by decide), h06_5 6 (by decide)]
          using hb_σ
      have ht1_5 : mkPt (s5.regR 12) (s5.regR 13) = mkPt xW yLo :=
        point_ext (by simp [s5]) (by simp [s5, h13_4])
      have ht2_5 : mkPt (s5.regR 14) (s5.regR 15) = mkPt xW yHi :=
        point_ext (by simp [s5]) (by simp [s5, h15_4])
      have huL_5 : mkPt (s5.regR 16) (s5.regR 17) = uL_pt :=
        point_ext (by simp [s5]) (by simp [s5])
      have huR_5 : mkPt (s5.regR 18) (s5.regR 19) = uR_pt :=
        point_ext (by simp [s5]) (by simp [s5])
      have hcontL : (mkPt (s5.regR 16) (s5.regR 17)) 1 = 0 ∨
          ((mkPt (s5.regR 16) (s5.regR 17)) 1 < (mkPt (s5.regR 12) (s5.regR 13)) 1 ∧
           (mkPt (s5.regR 16) (s5.regR 17)) 1 < (mkPt (s5.regR 14) (s5.regR 15)) 1) := by
        rw [ht1_5, ht2_5, huL_5]
        cases isReflect
        · simpa [uL_pt, T'] using hu_cont
        · left; simp [uL_pt]
      have hcontR : (mkPt (s5.regR 18) (s5.regR 19)) 1 = 0 ∨
          ((mkPt (s5.regR 18) (s5.regR 19)) 1 < (mkPt (s5.regR 12) (s5.regR 13)) 1 ∧
           (mkPt (s5.regR 18) (s5.regR 19)) 1 < (mkPt (s5.regR 14) (s5.regR 15)) 1) := by
        rw [ht1_5, ht2_5, huR_5]
        cases isReflect
        · left; simp [uR_pt]
        · simpa [uR_pt] using hu_cont
      have hsound5 : ∀ q ∈ segment ℝ (mkPt (s5.regR 12) (s5.regR 13))
          (mkPt (s5.regR 14) (s5.regR 15)),
          let a := mkPt (blockerBaseX q (mkPt (s5.regR 16) (s5.regR 17))) 0
          let b := mkPt (blockerBaseX q (mkPt (s5.regR 18) (s5.regR 19))) 0
          a ∈ T.base ∧ b ∈ T.base ∧ T.Visible a q ∧ T.Visible b q := by
        rw [ht1_5, ht2_5, huL_5, huR_5]
        intro q hq
        rw [mem_segment_iff_exists_t] at hq
        obtain ⟨t, ⟨ht0, ht1⟩, hqx_eq, hqy_eq⟩ := hq
        have hqx : q 0 = xW := by simp only [mkPt_zero] at hqx_eq; linarith
        have hqy : q 1 ∈ Icc yLo yHi := by
          simp only [mkPt_one] at hqy_eq
          rw [hqy_eq]; exact ⟨by nlinarith, by nlinarith⟩
        have hq_mk : q = mkPt xW (q 1) := point_ext hqx rfl
        obtain ⟨ha_b, _, hvis_a⟩ := hvis_seg (q 1) hqy
        cases isReflect
        · have hq_reg : q ∈ T.region :=
            ⟨by rw [hqx]; exact T.leftX_lt_rightX.le, by rw [hqx]; exact le_refl _,
              hyLo_nn.trans hqy.1,
              by rw [hqx]; simpa [xW, Terrain.rightX_eq_xs_last, T.upperEnv_knot] using
                  show q 1 ≤ T.ys (Fin.last T.m) from hqy.2.trans hyHi_le⟩
          have hb_eq : mkPt (blockerBaseX q uR_pt) 0 = T.rightBase :=
            point_ext (by dsimp only [uR_pt]; rw [blockerBaseX_of_y_eq_zero rfl]; simp) (by simp)
          have hb_b : T.rightBase ∈ T.base := ⟨T.leftX_lt_rightX.le, le_refl _, rfl⟩
          refine ⟨by rw [hq_mk]; exact ha_b, by rw [hb_eq]; exact hb_b,
            by rw [hq_mk]; exact hvis_a, ?_⟩
          rw [hb_eq]
          exact T.visible_of_same_x (T.base_subset_region hb_b) hq_reg (by simp [hqx, xW])
        · have hq_ref : reflectX q = mkPt T.reflect.rightX (q 1) := by
            apply point_ext
            · simp [hqx, xW, Terrain.reflect_rightX]
            · simp
          have hq_reg : q ∈ T.region := by
            rw [← T.mem_reflect_region, hq_ref]
            exact ⟨T.reflect.leftX_lt_rightX.le, le_refl _, hyLo_nn.trans hqy.1,
              by simp only [mkPt_zero, mkPt_one, Terrain.rightX_eq_xs_last, T.reflect.upperEnv_knot]
                 exact hqy.2.trans hyHi_le⟩
          have ha_eq : mkPt (blockerBaseX q uL_pt) 0 = T.leftBase :=
            point_ext (by dsimp only [uL_pt]; rw [blockerBaseX_of_y_eq_zero rfl]; simp) (by simp)
          have ha_bT : T.leftBase ∈ T.base := ⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩
          have hb_ref : reflectX (mkPt (blockerBaseX q uR_pt) 0) =
              mkPt (blockerBaseX (mkPt T.reflect.rightX (q 1)) (T.reflect.groundedKnot u)) 0 := by
            have h1 := blockerBaseX_reflectX q (reflectX (T.reflect.groundedKnot u))
            rw [reflectX_reflectX, hq_ref] at h1
            have huR_eq : uR_pt = reflectX (T.reflect.groundedKnot u) := rfl
            apply point_ext
            · simp only [reflectX_zero, mkPt_zero, huR_eq]; linarith
            · simp
          have hb_bT : mkPt (blockerBaseX q uR_pt) 0 ∈ T.base := by
            rw [← T.mem_reflect_base, hb_ref]; exact ha_b
          have hvis_bT : T.Visible (mkPt (blockerBaseX q uR_pt) 0) q := by
            rw [← T.reflect_visible, hb_ref, hq_ref]; exact hvis_a
          refine ⟨by rw [ha_eq]; exact ha_bT, hb_bT, ?_, hvis_bT⟩
          rw [ha_eq]
          exact T.visible_of_same_x (T.base_subset_region ha_bT) hq_reg (by simp [hqx, xW])
      obtain ⟨s6, t6, e6, hbest6, hge6, hmax6, hRN6, hAR6, hAN6, hHR6, hHN6, _, _, ht6⟩ :=
        exec_checkSegOptStmt hbest5 hcontL hcontR hsound5
      have h0_5 : s5.regR 0 = σ.regR 0 := by
        simpa [s5] using h06_4 0 (by decide)
      have hc3 : 1 + costR (wallYHitExpr (.reg 3) (.reg 4)) ≤ 25 := by decide
      have hN1_6 : s6.regN 1 = σ₀.regN 1 := by
        rw [hRN6]; exact hRN4 1 (by decide) (by decide) (by decide) (by decide)
      refine ⟨s6, _, .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5' e6)))), by omega,
        by rw [hRN6]; exact hN2_4,
        by simp [evalN, hN1_6],
        by simp [evalN, hN1_6],
        hbest6, hge_σ.trans (by rwa [h0_5] at hge6), ?_,
        hAR6.trans hAR4, hAN6.trans hAN4, hHR6.trans hHR4, hHN6.trans hHN4,
        fun r h2 h3 h4 h5 ↦ by simp [h2, hRN6, s5, hRN4 r h2 h3 h4 h5]⟩
      intro j hj1 hj2
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hlt | heq
      · intro y hy; exact (hdone_σ j hlt hj2 y hy).trans (by rwa [h0_5] at hge6)
      · subst heq
        intro y hy
        have hmem_seg : mkPt xW y ∈ segment ℝ (mkPt xW yLo) (mkPt xW yHi) := by
          rw [hseg_eq] at hy
          rw [mem_segment_iff_exists_t]
          by_cases hye : yLo = yHi
          · refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_, ?_⟩
            · simp
            · have hy_eq : y = yLo := le_antisymm (hye ▸ hy.2) hy.1
              simp [hy_eq]
          · have hlt : yLo < yHi := lt_of_le_of_ne (hy.1.trans hy.2) hye
            let t : ℝ := (y - yLo) / (yHi - yLo)
            refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr hlt).le,
              (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hy.2 yLo)⟩, ?_, ?_⟩
            · simp; ring
            · simp only [t, mkPt_one]
              have hne : yHi - yLo ≠ 0 := (sub_pos.mpr hlt).ne'
              field_simp [hne]; ring
        have hmax_y := hmax6 (mkPt xW y) (by rwa [ht1_5, ht2_5])
        rw [huL_5, huR_5] at hmax_y
        rw [hseg_eq]
        cases isReflect
        · exact hmax_y
        · -- `blockedTriPerim (T.reflect.rightX, y) (Q' u) T.reflect.rightBase` equals
          -- `blockedTriPerim (T.leftX, y) T.leftBase (reflectX (Q' u))` by reflection symmetry!
          have heq_p : blockedTriPerim (mkPt T'.rightX y) (T'.groundedKnot u) T'.rightBase =
              blockedTriPerim (mkPt xW y) uL_pt uR_pt := by
            have h1 : mkPt T'.rightX y = reflectX (mkPt xW y) :=
              point_ext (by simp [xW, T', Terrain.reflect_rightX]) (by simp)
            have h2 : T'.groundedKnot u = reflectX uR_pt := by simp [uR_pt]
            have h3 : T'.rightBase = reflectX uL_pt :=
              point_ext (by simp [T', uL_pt]) (by simp [uL_pt])
            rw [h1, h2, h3, blockedTriPerim_reflectX]
          rw [heq_p]; exact hmax_y)
  obtain ⟨σ', t, he, ⟨hbest', hge', hdone', hAR', hAN', hHR', hHN', hRN'⟩, _, ht⟩ := hfor
  refine ⟨σ', t, he, hbest', hge', ?_, hAR', hAN', hHR', hHN', hRN', ?_⟩
  · intro a b y ha hb xWall yTop hy hvis_a hvis_b
    have hyT' : y ∈ Ioc (0 : ℝ) (T'.ys (Fin.last T'.m)) := by
      cases isReflect
      · exact hy
      · simpa [T', yTop] using hy
    obtain ⟨seg, hseg_mem, hy_seg, hopt_seg⟩ := hspec.2.2 y hyT'
    rw [List.mem_iff_getElem] at hseg_mem
    obtain ⟨i, hi_lt, rfl⟩ := hseg_mem
    have hi_st : i < st.length - 1 := by rwa [hsegs_len] at hi_lt
    let j := st.length - 2 - i
    have hj_lt : j < evalN (.sub (.reg 1) (.const 1)) σ₀ := by
      simp only [evalN, hst'.1]; omega
    have hidx_eq : st.length - 2 - j = i := by omega
    have hbd := hdone' j hj_lt (by omega) y (by simpa only [hidx_eq] using hy_seg)
    have hbd' : blockedTriPerim (mkPt T'.rightX y)
        ((rightWallSegs T')[i]'hi_lt).2.2 T'.rightBase ≤ σ'.regR 0 := by
      simpa only [hidx_eq] using hbd
    cases isReflect
    · have hLa := hopt_seg a ha hvis_a
      have hLb := hopt_seg b hb hvis_b
      have hRa : a 0 ≤ blockerBaseX (mkPt T.rightX y) T.rightBase := by
        rw [blockerBaseX_of_y_eq_zero rfl]; exact ha.2.1
      have hRb : b 0 ≤ blockerBaseX (mkPt T.rightX y) T.rightBase := by
        rw [blockerBaseX_of_y_eq_zero rfl]; exact hb.2.1
      exact (trianglePerimeter_le_blockedTriPerim ha.2.2 hb.2.2 hLa hLb hRa hRb).trans hbd'
    · have ha' : reflectX a ∈ T.reflect.base := (T.mem_reflect_base a).mpr ha
      have hb' : reflectX b ∈ T.reflect.base := (T.mem_reflect_base b).mpr hb
      have hpt' : reflectX (mkPt T.leftX y) = mkPt T.reflect.rightX y :=
        point_ext (by simp [Terrain.reflect_rightX]) (by simp)
      have hvis_a' : T.reflect.Visible (reflectX a) (mkPt T.reflect.rightX y) := by
        rw [← hpt']; exact (T.reflect_visible).mpr hvis_a
      have hvis_b' : T.reflect.Visible (reflectX b) (mkPt T.reflect.rightX y) := by
        rw [← hpt']; exact (T.reflect_visible).mpr hvis_b
      have hLa := hopt_seg (reflectX a) ha' hvis_a'
      have hLb := hopt_seg (reflectX b) hb' hvis_b'
      have hRa : (reflectX a) 0 ≤ blockerBaseX (mkPt T.reflect.rightX y) T.reflect.rightBase := by
        rw [blockerBaseX_of_y_eq_zero rfl]; exact ha'.2.1
      have hRb : (reflectX b) 0 ≤ blockerBaseX (mkPt T.reflect.rightX y) T.reflect.rightBase := by
        rw [blockerBaseX_of_y_eq_zero rfl]; exact hb'.2.1
      have hxW : xWall = T.leftX := rfl
      rw [hxW, ← trianglePerimeter_reflectX, hpt']
      exact (trianglePerimeter_le_blockedTriPerim (by simp [ha.2.2]) (by simp [hb.2.2])
        hLa hLb hRa hRb).trans hbd'
  · have hc1 : costN (.const 0) = 1 := rfl
    have hc2 : costN (.sub (.reg 1) (.const 1)) = 3 := rfl
    have hev1 : evalN (.const 0) σ₀ = 0 := rfl
    have hev2 : evalN (.sub (.reg 1) (.const 1)) σ₀ = st.length - 1 := by simp [evalN, hst'.1]
    rw [hc1, hc2, hev1, hev2] at ht; omega

/-- `O(m)` scan of all `m + 1` upper vertices `v_k = (T.xs k, T.ys k)` using the precomputed
optimal base endpoints `a*(v_k) = arrR 14[k]` and `b*(v_k) = arrR 15[k]`. -/
@[expose] def case1VerticesStmt : Stmt false :=
  Stmt.forRange 2 (.const 0) (.add (.reg 0) (.const 1)) (seqList [
    .setR 20 (.load 14 (.reg 2)),
    .setR 21 (.const 0),
    .setR 22 (.load 15 (.reg 2)),
    .setR 23 (.const 0),
    .setR 24 (.load 0 (.reg 2)),
    .setR 25 (.load 1 (.reg 2)),
    updateBestTriStmt
  ])

/-- Exact Hoare rule for `case1VerticesStmt`: covers every base-grounded triangle with apex at an
upper vertex `T.upperVertex k` in `≤ 120 * (T.m + 1) + 20` steps with zero array writes. -/
theorem exec_case1VerticesStmt (T : Terrain) (σ₀ : RealRAMState)
    (hbest : BestTriInv T σ₀)
    (hN0 : σ₀.regN 0 = T.m)
    (h01 : ∀ i : Fin (T.m + 1), σ₀.arrR 0 i.val = T.xs i ∧ σ₀.arrR 1 i.val = T.ys i)
    (haStar : ∀ k : Fin (T.m + 1),
      σ₀.arrR 14 k.val = blockerBaseX (T.upperVertex k) (T.groundedKnot (vertexLeftBlocker T k)))
    (hbStar : ∀ k : Fin (T.m + 1),
      σ₀.arrR 15 (T.m - k.val) =
        -blockerBaseX (T.reflect.upperVertex k)
          (T.reflect.groundedKnot (vertexLeftBlocker T.reflect k))) :
    ∃ σ' t, Exec case1VerticesStmt σ₀ σ' t ∧
      BestTriInv T σ' ∧
      σ₀.regR 0 ≤ σ'.regR 0 ∧
      (∀ (k : Fin (T.m + 1)) (a b : Point), a ∈ T.base → b ∈ T.base →
        T.Visible a (T.upperVertex k) → T.Visible b (T.upperVertex k) →
        trianglePerimeter a b (T.upperVertex k) ≤ σ'.regR 0) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.arrN = σ₀.arrN ∧
      σ'.highR = σ₀.highR ∧ σ'.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 2 → σ'.regN r = σ₀.regN r) ∧
      t ≤ 120 * (T.m + 1) + 20 := by
  let Inv : ℕ → RealRAMState → Prop := fun j σ ↦
    BestTriInv T σ ∧ σ₀.regR 0 ≤ σ.regR 0 ∧
    (∀ (k : Fin (T.m + 1)), k.val < j →
      ∀ (a b : Point), a ∈ T.base → b ∈ T.base →
        T.Visible a (T.upperVertex k) → T.Visible b (T.upperVertex k) →
        trianglePerimeter a b (T.upperVertex k) ≤ σ.regR 0) ∧
    σ.arrR = σ₀.arrR ∧ σ.arrN = σ₀.arrN ∧
    σ.highR = σ₀.highR ∧ σ.highN = σ₀.highN ∧
    (∀ r : Fin 32, r ≠ 2 → σ.regN r = σ₀.regN r)
  have hfor := exec_forRange (r := 2) (lo := .const 0) (hi := .add (.reg 0) (.const 1))
    (body := seqList [
      .setR 20 (.load 14 (.reg 2)), .setR 21 (.const 0),
      .setR 22 (.load 15 (.reg 2)), .setR 23 (.const 0),
      .setR 24 (.load 0 (.reg 2)), .setR 25 (.load 1 (.reg 2)),
      updateBestTriStmt]) Inv 105 σ₀ (by simp [evalN, hN0]) (by simp [evalN, hN0])
    ⟨hbest, le_refl _, fun _ h ↦ by simp [evalN] at h, rfl, rfl, rfl, rfl,
      fun r hr ↦ by simp [hr]⟩
    (fun j σ _ hj_lt hj_reg _ ⟨hb_σ, hge_σ, hdone_σ, hAR, hAN, hHR, hHN, hRN⟩ ↦ by
      have hj_bd : j < T.m + 1 := by simpa [evalN, hN0] using hj_lt
      let k : Fin (T.m + 1) := ⟨j, hj_bd⟩
      have hax : σ.arrR 14 j =
          blockerBaseX (T.upperVertex k) (T.groundedKnot (vertexLeftBlocker T k)) := by
        rw [hAR]; exact haStar k
      have hbx : σ.arrR 15 j =
          -blockerBaseX (T.reflect.upperVertex k.rev)
            (T.reflect.groundedKnot (vertexLeftBlocker T.reflect k.rev)) := by
        rw [hAR]
        have hrev : T.m - k.rev.val = j := by simp [k, Fin.val_rev]; omega
        simpa only [hrev] using hbStar k.rev
      have hkx : σ.arrR 0 j = T.xs k := by rw [hAR]; exact (h01 k).1
      have hky : σ.arrR 1 j = T.ys k := by rw [hAR]; exact (h01 k).2
      let ax := σ.arrR 14 j
      let bx := σ.arrR 15 j
      let s1 := σ.writeRegR 20 ax
      let s2 := s1.writeRegR 21 0
      let s3 := s2.writeRegR 22 bx
      let s4 := s3.writeRegR 23 0
      let s5 := s4.writeRegR 24 (T.xs k)
      let s6 := s5.writeRegR 25 (T.ys k)
      have e1 : Exec (b := false) (.setR 20 (.load 14 (.reg 2))) σ s1 3 := by
        have hv : evalR (.load 14 (.reg 2)) σ = ax := by simp [evalR, evalN, hj_reg, ax]
        dsimp only [s1]; rw [← hv]; exact .setR _ _ _
      have e2 : Exec (b := false) (.setR 21 (.const 0)) s1 s2 2 := .setR _ _ _
      have e3 : Exec (b := false) (.setR 22 (.load 15 (.reg 2))) s2 s3 3 := by
        have hv : evalR (.load 15 (.reg 2)) s2 = bx := by simp [evalR, evalN, s2, s1, hj_reg, bx]
        dsimp only [s3]; rw [← hv]; exact .setR _ _ _
      have e4 : Exec (b := false) (.setR 23 (.const 0)) s3 s4 2 := .setR _ _ _
      have e5 : Exec (b := false) (.setR 24 (.load 0 (.reg 2))) s4 s5 3 := by
        have hv : evalR (.load 0 (.reg 2)) s4 = T.xs k := by
          simp [evalR, evalN, s4, s3, s2, s1, hj_reg, hkx]
        dsimp only [s5]; rw [← hv]; exact .setR _ _ _
      have e6 : Exec (b := false) (.setR 25 (.load 1 (.reg 2))) s5 s6 3 := by
        have hv : evalR (.load 1 (.reg 2)) s5 = T.ys k := by
          simp [evalR, evalN, s5, s4, s3, s2, s1, hj_reg, hky]
        dsimp only [s6]; rw [← hv]; exact .setR _ _ _
      -- Verify soundness & optimality of `ax` and `bx` for `T.upperVertex k`:
      obtain ⟨_, ha_b, _, hvis_a, hopt_a⟩ := vertex_left_blocker_spec T k
      obtain ⟨_, hb_ref_b, _, hvis_b_ref, hopt_b_ref⟩ := vertex_left_blocker_spec T.reflect k.rev
      have ha_pt : mkPt ax 0 = mkPt (blockerBaseX (T.upperVertex k)
          (T.groundedKnot (vertexLeftBlocker T k))) 0 := by rw [← hax]
      have hb_ref_eq : reflectX (mkPt bx 0) =
          mkPt (blockerBaseX (T.reflect.upperVertex k.rev)
            (T.reflect.groundedKnot (vertexLeftBlocker T.reflect k.rev))) 0 := by
        apply point_ext
        · simp only [reflectX_zero, mkPt_zero, bx, hbx, neg_neg]
        · simp
      have hb_b : mkPt bx 0 ∈ T.base := by rw [← T.mem_reflect_base, hb_ref_eq]; exact hb_ref_b
      have hvis_b : T.Visible (mkPt bx 0) (T.upperVertex k) := by
        rw [← T.reflect_visible, hb_ref_eq]
        have hvk : reflectX (T.upperVertex k) = T.reflect.upperVertex k.rev := by
          have := reflectX_upperVertex_rev T k.rev; simpa using this
        rw [hvk]; exact hvis_b_ref
      have htri : TriangleInTerrain T (mkPt ax 0) (mkPt bx 0) (T.upperVertex k) := by
        rw [triangleInTerrain_iff_visible]
        exact ⟨T.visible_of_mem_base (ha_pt ▸ ha_b) hb_b, hvis_b, (ha_pt ▸ hvis_a).symm⟩
      have hbest6 : BestTriInv T s6 := by
        simpa [bestTriInv_iff, s6, s5, s4, s3, s2, s1] using hb_σ
      have h20 : mkPt (s6.regR 20) (s6.regR 21) = mkPt ax 0 :=
        point_ext (by simp [s6, s5, s4, s3, s2, s1]) (by simp [s6, s5, s4, s3, s2])
      have h22 : mkPt (s6.regR 22) (s6.regR 23) = mkPt bx 0 :=
        point_ext (by simp [s6, s5, s4, s3]) (by simp [s6, s5, s4])
      have h24 : mkPt (s6.regR 24) (s6.regR 25) = T.upperVertex k :=
        point_ext (by simp [s6, s5]) (by simp [s6])
      obtain ⟨s7, t7, e7, hbest7, hge7, hcand7, hRN7, hAR7, hAN7, hHR7, hHN7, _, ht7⟩ :=
        exec_updateBestTriStmt hbest6 (by rw [h20, h22, h24]; exact htri)
          (by rw [h20, ha_pt]; exact ha_b) (by rw [h22]; exact hb_b)
      have h0_6 : s6.regR 0 = σ.regR 0 := by simp [s6, s5, s4, s3, s2, s1]
      rw [h20, h22, h24] at hcand7
      refine ⟨s7, _, .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 e7))))), by omega,
        by rw [hRN7]; exact hj_reg,
        by simp [evalN, hRN7, s6, s5, s4, s3, s2, s1, hRN 0 (by decide)],
        by simp [evalN, hRN7, s6, s5, s4, s3, s2, s1, hRN 0 (by decide)],
        hbest7, hge_σ.trans (by rwa [h0_6] at hge7), ?_,
        hAR7.trans hAR, hAN7.trans hAN, hHR7.trans hHR, hHN7.trans hHN,
        fun r hr ↦ by simp [hr, hRN7, s6, s5, s4, s3, s2, s1, hRN r hr]⟩
      intro k' hk' a b ha_base hb_base hvis_ak hvis_bk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | heq
      · exact (hdone_σ k' hlt a b ha_base hb_base hvis_ak hvis_bk).trans (by rwa [h0_6] at hge7)
      · have hkk : k' = k := Fin.ext heq
        subst hkk
        have hLa : ax ≤ a 0 := by dsimp only [ax]; rw [hax]; exact hopt_a a ha_base hvis_ak
        have hLb : ax ≤ b 0 := by dsimp only [ax]; rw [hax]; exact hopt_a b hb_base hvis_bk
        have hvk : reflectX (T.upperVertex k) = T.reflect.upperVertex k.rev := by
          have := reflectX_upperVertex_rev T k.rev; simpa using this
        have hRa : a 0 ≤ bx := by
          have h := hopt_b_ref (reflectX a) ((T.mem_reflect_base a).mpr ha_base)
            (hvk ▸ (T.reflect_visible).mpr hvis_ak)
          simp only [reflectX_zero, mkPt_zero] at h; dsimp only [bx]; rw [hbx]; linarith
        have hRb : b 0 ≤ bx := by
          have h := hopt_b_ref (reflectX b) ((T.mem_reflect_base b).mpr hb_base)
            (hvk ▸ (T.reflect_visible).mpr hvis_bk)
          simp only [reflectX_zero, mkPt_zero] at h; dsimp only [bx]; rw [hbx]; linarith
        have hha : a = mkPt (a 0) 0 := point_ext rfl ha_base.2.2
        have hhb : b = mkPt (b 0) 0 := point_ext rfl hb_base.2.2
        rw [hha, hhb]
        rcases le_total (a 0) (b 0) with hab | hba
        · exact (trianglePerimeter_base_expand hLa hab hRb (T.upperVertex k)).trans hcand7
        · rw [trianglePerimeter_swap_ab]
          exact (trianglePerimeter_base_expand hLb hba hRa (T.upperVertex k)).trans hcand7)
  obtain ⟨σ', t, he, ⟨hbest', hge', hdone', hAR', hAN', hHR', hHN', hRN'⟩, _, ht⟩ := hfor
  refine ⟨σ', t, he, hbest', hge',
    fun k ↦ hdone' k (by simp only [evalN, hN0]; exact k.isLt),
    hAR', hAN', hHR', hHN', hRN', ?_⟩
  have hev1 : evalN (.const 0) σ₀ = 0 := rfl
  have hev2 : evalN (.add (.reg 0) (.const 1)) σ₀ = T.m + 1 := by simp [evalN, hN0]
  have hc1 : costN (.const 0) = 1 := rfl
  have hc2 : costN (.add (.reg 0) (.const 1)) = 3 := rfl
  rw [hc1, hc2, hev1, hev2] at ht; omega


end Papers.arxiv_2206_02396
