module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.VisibilityHoriz

/-!
# Verification of Pass A of the Horizontal–Horizontal Visibility Sweep

This module proves the exact Hoare specification for `horizHorizPassAStmt` (defined in
`VisibilityHoriz`), which sweeps left-to-right to emit all mutually visible interval pairs `(i, j)`
with `a₁[i] ≤ d₂[j]` between two horizontal cell sides at heights `0 ≤ y₁ ≤ y₂`.

## Main results

* `Papers.arxiv_2206_02396.exec_horizHorizPassAStmt`: exact soundness, lexicographic ordering,
  completeness for `a₁[i] ≤ d₂[j]`, frame preservation, and linear step bound for
  `horizHorizPassAStmt`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Shared Monotonicity Helpers on Separated Interval Arrays -/

/-- Strictly separated intervals have `b i < a j` whenever `i < j`. -/
theorem separated_mono_left {a b : ℕ → ℝ} {n : ℕ}
    (hv : ∀ i < n, a i ≤ b i) (hs : ∀ i, i + 1 < n → b i < a (i + 1)) :
    ∀ i j, i < j → j < n → b i < a j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hEq : i = j
    · subst hEq; exact hs i hj
    · exact (ih (by omega) (by omega)).trans ((hv j (by omega)).trans_lt (hs j hj))

/-- Strictly separated intervals have strictly increasing left endpoints. -/
theorem separated_mono_a {a b : ℕ → ℝ} {n : ℕ}
    (hv : ∀ i < n, a i ≤ b i) (hs : ∀ i, i + 1 < n → b i < a (i + 1)) :
    ∀ i j, i < j → j < n → a i < a j := fun i j hij hj ↦
  (hv i (hij.trans hj)).trans_lt (separated_mono_left hv hs i j hij hj)

/-- Strictly separated intervals have strictly increasing right endpoints. -/
theorem separated_mono_b {a b : ℕ → ℝ} {n : ℕ}
    (hv : ∀ i < n, a i ≤ b i) (hs : ∀ i, i + 1 < n → b i < a (i + 1)) :
    ∀ i j, i < j → j < n → b i < b j := fun i j hij hj ↦
  (separated_mono_left hv hs i j hij hj).trans_le (hv j hj)

/-- Two disjoint separated superlevel intervals containing the same point `x` must coincide. -/
theorem sup_comp_unique {sL sR : ℕ → ℝ} {supCnt : ℕ}
    (hb : ∀ t < supCnt, sL t ≤ sR t) (hs : ∀ t, t + 1 < supCnt → sR t < sL (t + 1))
    {t₁ t₂ : ℕ} (ht1 : t₁ < supCnt) (ht2 : t₂ < supCnt)
    {x : ℝ} (h1L : sL t₁ ≤ x) (h1R : x ≤ sR t₁) (h2L : sL t₂ ≤ x) (h2R : x ≤ sR t₂) :
    t₁ = t₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [separated_mono_left hb hs t₁ t₂ hlt ht2]
  · linarith [separated_mono_left hb hs t₂ t₁ hgt ht1]

/-! ## Modular Pass A Helpers -/

private theorem hhPassA_ord_combine {swapEmit : Bool} {b1 b2 i cnt2 m₀ m_0 m5 m8 j4 j5 j8 : ℕ}
    {f1 f2 g1 g2 h1 h2 : ℕ → ℕ}
    (hm5_eq : m5 = m_0 + (j5 - j4)) (hj5_le : j5 ≤ cnt2) (hj8_le : j8 ≤ cnt2)
    (hkeep0 : ∀ r < m_0, f1 r = g1 r ∧ f2 r = g2 r)
    (hkeep5 : ∀ r < m5, f1 r = h1 r ∧ f2 r = h2 r)
    (hs_em : ∀ r, m₀ ≤ r → r < m_0 →
      ∃ i' < i, ∃ j' < cnt2, (g1 r, g2 r) = emitPairVal swapEmit b1 b2 i' j')
    (hord_em : ∀ r₁ r₂, m₀ ≤ r₁ → r₁ < r₂ → r₂ < m_0 →
      ∃ i₁ i₂ j₁ j₂, i₁ < i ∧ i₂ < i ∧ j₁ < cnt2 ∧ j₂ < cnt2 ∧
        (i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁ < j₂)) ∧
        (g1 r₁, g2 r₁) = emitPairVal swapEmit b1 b2 i₁ j₁ ∧
        (g1 r₂, g2 r₂) = emitPairVal swapEmit b1 b2 i₂ j₂)
    (hemit5 : ∀ k < j5 - j4, (h1 (m_0 + k), h2 (m_0 + k)) = emitPairVal swapEmit b1 b2 i (j4 + k))
    (hs_em8 : ∀ r, m5 ≤ r → r < m8 →
      ∃ jj, j5 ≤ jj ∧ jj < j8 ∧ (f1 r, f2 r) = emitPairVal swapEmit b1 b2 i jj)
    (hord_em8 : ∀ r₁ r₂, m5 ≤ r₁ → r₁ < r₂ → r₂ < m8 →
      ∃ j₁ j₂, j5 ≤ j₁ ∧ j₁ < j₂ ∧ j₂ < j8 ∧
        (f1 r₁, f2 r₁) = emitPairVal swapEmit b1 b2 i j₁ ∧
        (f1 r₂, f2 r₂) = emitPairVal swapEmit b1 b2 i j₂) :
    ∀ r₁ r₂, m₀ ≤ r₁ → r₁ < r₂ → r₂ < m8 →
      ∃ i₁ i₂ j₁ j₂, i₁ < i + 1 ∧ i₂ < i + 1 ∧ j₁ < cnt2 ∧ j₂ < cnt2 ∧
        (i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁ < j₂)) ∧
        (f1 r₁, f2 r₁) = emitPairVal swapEmit b1 b2 i₁ j₁ ∧
        (f1 r₂, f2 r₂) = emitPairVal swapEmit b1 b2 i₂ j₂ := by
  intro r₁ r₂ hr1 h12 hr2
  by_cases h2_0 : r₂ < m_0
  · have h1_0 : r₁ < m_0 := h12.trans h2_0
    rw [(hkeep0 r₁ h1_0).1, (hkeep0 r₁ h1_0).2, (hkeep0 r₂ h2_0).1, (hkeep0 r₂ h2_0).2]
    obtain ⟨i₁, i₂, j₁, j₂, a, b, c, d, o, e1, e2⟩ := hord_em r₁ r₂ hr1 h12 h2_0
    exact ⟨i₁, i₂, j₁, j₂, Nat.lt_succ_of_lt a, Nat.lt_succ_of_lt b, c, d, o, e1, e2⟩
  · by_cases h1_0 : r₁ < m_0
    · rw [(hkeep0 r₁ h1_0).1, (hkeep0 r₁ h1_0).2]
      obtain ⟨i₁, hi1, j₁, hj1, e1⟩ := hs_em r₁ hr1 h1_0
      by_cases h2_5 : r₂ < m5
      · rw [(hkeep5 r₂ h2_5).1, (hkeep5 r₂ h2_5).2]
        have hk2 : r₂ - m_0 < j5 - j4 :=
          Nat.sub_lt_left_of_lt_add (not_lt.mp h2_0) (hm5_eq ▸ h2_5)
        have heq := hemit5 (r₂ - m_0) hk2
        rw [Nat.add_sub_of_le (not_lt.mp h2_0)] at heq
        exact ⟨i₁, i, j₁, j4 + (r₂ - m_0), Nat.lt_succ_of_lt hi1, Nat.lt_succ_self i, hj1,
          (Nat.add_lt_of_lt_sub' hk2).trans_le hj5_le, Or.inl hi1, e1, heq⟩
      · obtain ⟨j₂, _, hj2, e2⟩ := hs_em8 r₂ (not_lt.mp h2_5) hr2
        exact ⟨i₁, i, j₁, j₂, Nat.lt_succ_of_lt hi1, Nat.lt_succ_self i, hj1,
          hj2.trans_le hj8_le, Or.inl hi1, e1, e2⟩
    · by_cases h2_5 : r₂ < m5
      · have h1_5 : r₁ < m5 := h12.trans h2_5
        rw [(hkeep5 r₁ h1_5).1, (hkeep5 r₁ h1_5).2, (hkeep5 r₂ h2_5).1, (hkeep5 r₂ h2_5).2]
        have hk1 : r₁ - m_0 < j5 - j4 :=
          Nat.sub_lt_left_of_lt_add (not_lt.mp h1_0) (hm5_eq ▸ h1_5)
        have hk2 : r₂ - m_0 < j5 - j4 :=
          Nat.sub_lt_left_of_lt_add (not_lt.mp h2_0) (hm5_eq ▸ h2_5)
        have e1 := hemit5 (r₁ - m_0) hk1
        have e2 := hemit5 (r₂ - m_0) hk2
        rw [Nat.add_sub_of_le (not_lt.mp h1_0)] at e1
        rw [Nat.add_sub_of_le (not_lt.mp h2_0)] at e2
        exact ⟨i, i, j4 + (r₁ - m_0), j4 + (r₂ - m_0), Nat.lt_succ_self i, Nat.lt_succ_self i,
          (Nat.add_lt_of_lt_sub' hk1).trans_le hj5_le,
          (Nat.add_lt_of_lt_sub' hk2).trans_le hj5_le,
          Or.inr ⟨rfl, Nat.add_lt_add_left (Nat.sub_lt_sub_right (not_lt.mp h1_0) h12) _⟩, e1, e2⟩
      · by_cases h1_5 : r₁ < m5
        · rw [(hkeep5 r₁ h1_5).1, (hkeep5 r₁ h1_5).2]
          have hk1 : r₁ - m_0 < j5 - j4 :=
            Nat.sub_lt_left_of_lt_add (not_lt.mp h1_0) (hm5_eq ▸ h1_5)
          have e1 := hemit5 (r₁ - m_0) hk1
          rw [Nat.add_sub_of_le (not_lt.mp h1_0)] at e1
          obtain ⟨j₂, hj21, hj22, e2⟩ := hs_em8 r₂ (not_lt.mp h2_5) hr2
          exact ⟨i, i, j4 + (r₁ - m_0), j₂, Nat.lt_succ_self i, Nat.lt_succ_self i,
            (Nat.add_lt_of_lt_sub' hk1).trans_le hj5_le, hj22.trans_le hj8_le,
            Or.inr ⟨rfl, (Nat.add_lt_of_lt_sub' hk1).trans_le hj21⟩, e1, e2⟩
        · obtain ⟨j₁, j₂, _, hltj, hj2, e1, e2⟩ := hord_em8 r₁ r₂ (not_lt.mp h1_5) h12 hr2
          exact ⟨i, i, j₁, j₂, Nat.lt_succ_self i, Nat.lt_succ_self i,
            hltj.trans (hj2.trans_le hj8_le), hj2.trans_le hj8_le, Or.inr ⟨rfl, hltj⟩, e1, e2⟩

private theorem hhPassA_pot_step {i cnt1 t0 ti supCnt j0 j4 j5 j8 cnt2 k0 k6 k8 mP
    t_t t_j1 t_ov t_k t_rt : ℕ}
    (hi : i < cnt1)
    (ht1 : t_t + 15 * (supCnt - ti) ≤ 15 * (supCnt - t0) + 9)
    (ht2 : t_j1 + 15 * (cnt2 - j4) ≤ 15 * (cnt2 - j0) + 9)
    (ht3 : t_ov + 30 * (cnt2 - j5) ≤ 30 * (cnt2 - j4) + 10)
    (ht4 : t_k + 15 * (mP - k6) ≤ 15 * (mP - k0) + 9)
    (ht5 : t_rt + 75 * (cnt2 - j8) + 35 * (mP - k8) ≤
      75 * (cnt2 - j5) + 35 * (mP - k6) + 10) :
    1 + 3 + (3 + (3 + (t_t + (3 + (t_j1 + (t_ov + (t_k + (2 + (2 + (t_rt + 4)))))))))) +
      (80 * (cnt1 - (i + 1)) + 15 * (supCnt - ti) + 75 * (cnt2 - j8) + 35 * (mP - k8)) ≤
    80 * (cnt1 - i) + 15 * (supCnt - t0) + 75 * (cnt2 - j0) + 35 * (mP - k0) := by
  omega

private def PassAFrame (σ₀ : RealRAMState) (out1 out2 : Fin 16) (outCntReg : Fin 32)
    (σ : RealRAMState) : Prop :=
  (∀ r : Fin 32, r.val < 16 → r ≠ outCntReg → σ.regN r = σ₀.regN r) ∧
  (∀ r : Fin 32, r.val < 16 → σ.regR r = σ₀.regR r) ∧
  σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
  (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
    σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
  (∀ r < σ₀.regN outCntReg,
    σ.arrN out1 r = σ₀.arrN out1 r ∧ σ.arrN out2 r = σ₀.arrN out2 r) ∧
  σ.highN out1 ≤ max (σ₀.highN out1) (σ.regN outCntReg) ∧
  σ.highN out2 ≤ max (σ₀.highN out2) (σ.regN outCntReg)

private def PassAInv (T : Terrain) (y1Reg y2Reg : Fin 32) (in1L in1R in2L in2R supL supR : Fin 16)
    (cnt1Reg cnt2Reg supCntReg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32) (σ₀ σ : RealRAMState) : Prop :=
  let cnt1 := σ₀.regN cnt1Reg
  let cnt2 := σ₀.regN cnt2Reg
  let supCnt := σ₀.regN supCntReg
  let b1 := σ₀.regN base1Reg
  let b2 := σ₀.regN base2Reg
  let m₀ := σ₀.regN outCntReg
  let a1 := σ₀.arrR in1L
  let b1A := σ₀.arrR in1R
  let d2 := σ₀.arrR in2R
  let sL := σ₀.arrR supL
  let sR := σ₀.arrR supR
  let vis := fun i j ↦
    ∃ t₁ ∈ Set.Icc (a1 i) (b1A i), ∃ t₂ ∈ Set.Icc (σ₀.arrR in2L j) (d2 j),
      T.Visible (mkPt t₁ (σ₀.regR y1Reg)) (mkPt t₂ (σ₀.regR y2Reg))
  let i := σ.regN 18
  let j := σ.regN 19
  let t := σ.regN 20
  let k := σ.regN 16
  let m := σ.regN outCntReg
  i ≤ cnt1 ∧ j ≤ cnt2 ∧ t ≤ supCnt ∧ k ≤ T.m + 1 ∧ m₀ ≤ m ∧
  (i = 0 → t = 0 ∧ j = 0 ∧ k = 0 ∧ m = m₀) ∧
  (0 < i → t < supCnt ∧ sL t ≤ a1 (i - 1) ∧ b1A (i - 1) ≤ sR t ∧
    (∀ jj < j, d2 jj ≤ sR t) ∧ (j < cnt2 → sR t < d2 j) ∧
    (∀ r : Fin (T.m + 1), r.val < k → T.xs r ≤ sR t)) ∧
  (∀ r, m₀ ≤ r → r < m →
    ∃ i' < i, ∃ j' < cnt2, a1 i' ≤ d2 j' ∧
      (σ.arrN out1 r, σ.arrN out2 r) = emitPairVal swapEmit b1 b2 i' j' ∧ vis i' j') ∧
  (∀ r₁ r₂, m₀ ≤ r₁ → r₁ < r₂ → r₂ < m →
    ∃ i₁ i₂ j₁ j₂, i₁ < i ∧ i₂ < i ∧ j₁ < cnt2 ∧ j₂ < cnt2 ∧
      (i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁ < j₂)) ∧
      (σ.arrN out1 r₁, σ.arrN out2 r₁) = emitPairVal swapEmit b1 b2 i₁ j₁ ∧
      (σ.arrN out1 r₂, σ.arrN out2 r₂) = emitPairVal swapEmit b1 b2 i₂ j₂) ∧
  (∀ i' < i, ∀ j' < cnt2, a1 i' ≤ d2 j' → vis i' j' →
    ∃ r, m₀ ≤ r ∧ r < m ∧ (σ.arrN out1 r, σ.arrN out2 r) = emitPairVal swapEmit b1 b2 i' j') ∧
  PassAFrame σ₀ out1 out2 outCntReg σ

/-! ## Pass A Loop Body Step -/

private theorem exec_horizHorizPassA_step (T : Terrain) (y1Reg y2Reg : Fin 32)
    (in1L in1R in2L in2R supL supR : Fin 16)
    (cnt1Reg cnt2Reg supCntReg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32)
    (hy1R : y1Reg.val < 16) (hy2R : y2Reg.val < 16)
    (hcnt1R : cnt1Reg.val < 16) (hcnt2R : cnt2Reg.val < 16) (hsupCR : supCntReg.val < 16)
    (hb1R : base1Reg.val < 16) (hb2R : base2Reg.val < 16) (houtCR : outCntReg.val < 16)
    (houtC0 : outCntReg ≠ 0) (houtC_c1 : outCntReg ≠ cnt1Reg) (houtC_c2 : outCntReg ≠ cnt2Reg)
    (houtC_sc : outCntReg ≠ supCntReg) (houtC_b1 : outCntReg ≠ base1Reg)
    (houtC_b2 : outCntReg ≠ base2Reg) (hout12 : out1 ≠ out2)
    (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀)
    (hy : σ₀.regR y1Reg ≤ σ₀.regR y2Reg)
    (h1_valid : ∀ i < σ₀.regN cnt1Reg, σ₀.arrR in1L i ≤ σ₀.arrR in1R i ∧
      ∀ x ∈ Set.Icc (σ₀.arrR in1L i) (σ₀.arrR in1R i), mkPt x (σ₀.regR y1Reg) ∈ T.region)
    (h1_sep : ∀ i, i + 1 < σ₀.regN cnt1Reg → σ₀.arrR in1R i < σ₀.arrR in1L (i + 1))
    (h2_valid : ∀ j < σ₀.regN cnt2Reg, σ₀.arrR in2L j ≤ σ₀.arrR in2R j ∧
      ∀ x ∈ Set.Icc (σ₀.arrR in2L j) (σ₀.arrR in2R j), mkPt x (σ₀.regR y2Reg) ∈ T.region)
    (h2_sep : ∀ j, j + 1 < σ₀.regN cnt2Reg → σ₀.arrR in2R j < σ₀.arrR in2L (j + 1))
    (hsup_bnd : ∀ t < σ₀.regN supCntReg, σ₀.arrR supL t ≤ σ₀.arrR supR t)
    (hsup_sep : ∀ t, t + 1 < σ₀.regN supCntReg → σ₀.arrR supR t < σ₀.arrR supL (t + 1))
    (h1_comp : ∀ i < σ₀.regN cnt1Reg, ∃ t < σ₀.regN supCntReg,
      σ₀.arrR supL t ≤ σ₀.arrR in1L i ∧ σ₀.arrR in1R i ≤ σ₀.arrR supR t)
    (h1_uniq : ∀ i₁ i₂, i₁ < σ₀.regN cnt1Reg → i₂ < σ₀.regN cnt1Reg → ∀ t < σ₀.regN supCntReg,
      σ₀.arrR supL t ≤ σ₀.arrR in1L i₁ → σ₀.arrR in1R i₁ ≤ σ₀.arrR supR t →
      σ₀.arrR supL t ≤ σ₀.arrR in1L i₂ → σ₀.arrR in1R i₂ ≤ σ₀.arrR supR t → i₁ = i₂)
    (h2_comp : ∀ j < σ₀.regN cnt2Reg, ∃ u < σ₀.regN supCntReg,
      σ₀.arrR supL u ≤ σ₀.arrR in2L j ∧ σ₀.arrR in2R j ≤ σ₀.arrR supR u)
    (hvis_comp : ∀ i < σ₀.regN cnt1Reg, ∀ j < σ₀.regN cnt2Reg,
      (∃ t₁ ∈ Set.Icc (σ₀.arrR in1L i) (σ₀.arrR in1R i),
       ∃ t₂ ∈ Set.Icc (σ₀.arrR in2L j) (σ₀.arrR in2R j),
         T.Visible (mkPt t₁ (σ₀.regR y1Reg)) (mkPt t₂ (σ₀.regR y2Reg))) →
      ∃ t < σ₀.regN supCntReg,
        σ₀.arrR supL t ≤ σ₀.arrR in1L i ∧ σ₀.arrR in1R i ≤ σ₀.arrR supR t ∧
        σ₀.arrR supL t ≤ σ₀.arrR in2L j ∧ σ₀.arrR in2R j ≤ σ₀.arrR supR t)
    (σ : RealRAMState)
    (hI : PassAInv T y1Reg y2Reg in1L in1R in2L in2R supL supR cnt1Reg cnt2Reg supCntReg
      base1Reg base2Reg swapEmit out1 out2 outCntReg σ₀ σ)
    (hct : evalB (.nlt (.reg 18) (.reg cnt1Reg)) σ = true) :
    let cnt1 := σ₀.regN cnt1Reg
    let cnt2 := σ₀.regN cnt2Reg
    let supCnt := σ₀.regN supCntReg
    let body := seqList [
      .setR 20 (.load in1L (.reg 18)),
      .setR 19 (.load in1R (.reg 18)),
      advanceArrRLtStmt 20 supCntReg supR 20,
      .setR 21 (.load supR (.reg 20)),
      advanceArrRLtStmt 19 cnt2Reg in2R 20,
      hhOverlapLoop in2L cnt2Reg base1Reg base2Reg swapEmit out1 out2 outCntReg,
      advanceKnotsLeLoop 16 19,
      .setN 17 (.const 0),
      .setR 16 (.const 0),
      hhRightScanLoop y1Reg y2Reg in2R cnt2Reg base1Reg base2Reg swapEmit out1 out2 outCntReg,
      .setN 18 (.add (.reg 18) (.const 1))
    ]
    ∃ σ' t, Exec (b := false) body σ σ' t ∧
      PassAInv T y1Reg y2Reg in1L in1R in2L in2R supL supR cnt1Reg cnt2Reg supCntReg
        base1Reg base2Reg swapEmit out1 out2 outCntReg σ₀ σ' ∧
      cnt1 - σ'.regN 18 < cnt1 - σ.regN 18 ∧
      1 + costB (.nlt (.reg 18) (.reg cnt1Reg)) + t +
        (80 * (cnt1 - σ'.regN 18) + 15 * (supCnt - σ'.regN 20) +
          75 * (cnt2 - σ'.regN 19) + 35 * (T.m + 1 - σ'.regN 16)) ≤
      80 * (cnt1 - σ.regN 18) + 15 * (supCnt - σ.regN 20) +
        75 * (cnt2 - σ.regN 19) + 35 * (T.m + 1 - σ.regN 16) := by
  intro cnt1 cnt2 supCnt body
  let b1 := σ₀.regN base1Reg
  let b2 := σ₀.regN base2Reg
  let m₀ := σ₀.regN outCntReg
  let y1 := σ₀.regR y1Reg
  let y2 := σ₀.regR y2Reg
  let a1 := σ₀.arrR in1L
  let b1A := σ₀.arrR in1R
  let c2 := σ₀.arrR in2L
  let d2 := σ₀.arrR in2R
  let sL := σ₀.arrR supL
  let sR := σ₀.arrR supR
  let vis := fun i j ↦
    ∃ t₁ ∈ Set.Icc (a1 i) (b1A i), ∃ t₂ ∈ Set.Icc (c2 j) (d2 j),
      T.Visible (mkPt t₁ y1) (mkPt t₂ y2)
  have h1_lt : ∀ i j, i < j → j < cnt1 → b1A i < a1 j :=
    separated_mono_left (fun i h ↦ (h1_valid i h).1) h1_sep
  have h2_c_mono : ∀ i j, i < j → j < cnt2 → c2 i < c2 j :=
    separated_mono_a (fun i h ↦ (h2_valid i h).1) h2_sep
  have h2_d_mono : ∀ i j, i < j → j < cnt2 → d2 i < d2 j :=
    separated_mono_b (fun i h ↦ (h2_valid i h).1) h2_sep
  have hs_lt : ∀ u v, u < v → v < supCnt → sR u < sL v :=
    separated_mono_left hsup_bnd hsup_sep
  have h1_comp_lt : ∀ i₁ i₂, i₁ < i₂ → i₂ < cnt1 → ∀ t₁ t₂, t₁ < supCnt → t₂ < supCnt →
      sL t₁ ≤ a1 i₁ → b1A i₁ ≤ sR t₁ → sL t₂ ≤ a1 i₂ → b1A i₂ ≤ sR t₂ → t₁ < t₂ := by
    intro i₁ i₂ hlt hi2 t₁ t₂ ht1 ht2 h1L h1R h2L h2R
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · subst heq; have := h1_uniq i₁ i₂ (hlt.trans hi2) hi2 t₂ ht1 h1L h1R h2L h2R; omega
    · linarith [hs_lt t₂ t₁ hgt ht1, h1_lt i₁ i₂ hlt hi2, (h1_valid i₁ (hlt.trans hi2)).1,
        (h1_valid i₂ hi2).1]
  obtain ⟨hi_le, hj_le, ht_le, hk_le, hm_ge, hzero, hpos, hs_em, hord_em, hcomp_em, hF⟩ := hI
  have hc1 : σ.regN cnt1Reg = cnt1 := hF.1 cnt1Reg hcnt1R houtC_c1.symm
  have hc2 : σ.regN cnt2Reg = cnt2 := hF.1 cnt2Reg hcnt2R houtC_c2.symm
  have hsc : σ.regN supCntReg = supCnt := hF.1 supCntReg hsupCR houtC_sc.symm
  have hi_lt : σ.regN 18 < cnt1 := by
    simp only [evalB_nlt, evalN, hc1] at hct; exact of_decide_eq_true hct
  let i := σ.regN 18
  let j_0 := σ.regN 19
  let t_0 := σ.regN 20
  let k_0 := σ.regN 16
  let m_0 := σ.regN outCntReg
  let s1 := (σ.writeRegR 20 (a1 i)).writeRegR 19 (b1A i)
  have he1a : Exec (b := false) (.setR 20 (.load in1L (.reg 18))) σ (σ.writeRegR 20 (a1 i)) 3 := by
    have hv1 : evalR (.load in1L (.reg 18)) σ = a1 i := by simp [evalR, evalN, hF.2.2.1, a1, i]
    rw [← hv1]; exact .setR _ _ _
  have he1b : Exec (b := false) (.setR 19 (.load in1R (.reg 18))) (σ.writeRegR 20 (a1 i)) s1 3 := by
    have hv2 : evalR (.load in1R (.reg 18)) (σ.writeRegR 20 (a1 i)) = b1A i := by
      simp [evalR, evalN, hF.2.2.1, b1A, i]
    dsimp only [s1]; rw [← hv2]; exact .setR _ _ _
  obtain ⟨s2, t_t, he_t, ht2_ge, ht2_le, ht2_lt, ht2_ge_val, hN2, hR2, hAR2, hHR2,
    hAN2, hHN2, ht_t_bd⟩ :=
    exec_advanceArrRLtStmt 20 supCntReg supR 20 (by omega) s1
      (by simp only [s1, RealRAMState.writeRegR_regN, hsc]; exact ht_le)
  simp only [s1, hsc, RealRAMState.writeRegR_regN, RealRAMState.writeRegR_arrR, hF.2.2.1,
    RealRAMState.writeRegR_regR_ne _ (by decide : (20 : Fin 32) ≠ 19),
    RealRAMState.writeRegR_regR_self] at ht2_ge ht2_le ht2_lt ht2_ge_val ht_t_bd
  obtain ⟨ti, hti_lt, htiL, htiR⟩ := h1_comp i hi_lt
  have ht0_le_ti : t_0 ≤ ti := by
    by_cases hi0 : i = 0
    · dsimp only [t_0]; rw [(hzero hi0).1]; exact Nat.zero_le _
    · obtain ⟨htp_lt, htpL, htpR, _, _, _⟩ := hpos (by omega)
      exact (h1_comp_lt (i - 1) i (by omega) hi_lt t_0 ti htp_lt hti_lt htpL htpR htiL htiR).le
  have ht2_eq : s2.regN 20 = ti := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [ht2_ge_val (hlt.trans hti_lt), hs_lt (s2.regN 20) ti hlt hti_lt]
    · linarith [ht2_lt ti ht0_le_ti hgt, (h1_valid i hi_lt).1]
  let s3 := s2.writeRegR 21 (sR ti)
  have he3 : Exec (b := false) (.setR 21 (.load supR (.reg 20))) s2 s3 3 := by
    have hv : evalR (.load supR (.reg 20)) s2 = sR ti := by
      simp [evalR, evalN, hAR2, s1, hF.2.2.1, ht2_eq, sR]
    dsimp only [s3]; rw [← hv]; exact .setR _ _ _
  have hs3_19 : s3.regN 19 = j_0 := by
    simp only [s3, RealRAMState.writeRegR_regN, hN2 19 (by decide)]; rfl
  have hs3_c2 : s3.regN cnt2Reg = cnt2 := by
    simp only [s3, RealRAMState.writeRegR_regN, hN2 cnt2Reg (by omega)]; exact hc2
  obtain ⟨s4, t_j1, he_j1, hj4_ge, hj4_le, hj4_lt, hj4_ge_val, hN4, hR4, hAR4, hHR4,
    hAN4, hHN4, ht_j1_bd⟩ :=
    exec_advanceArrRLtStmt 19 cnt2Reg in2R 20 (by omega) s3 (by rw [hs3_19, hs3_c2]; exact hj_le)
  have hs3_r20 : s3.regR 20 = a1 i := by
    simp only [s3, RealRAMState.writeRegR_regR_ne _ (by decide : (20 : Fin 32) ≠ 21), hR2, s1,
      RealRAMState.writeRegR_regR_ne _ (by decide : (20 : Fin 32) ≠ 19),
      RealRAMState.writeRegR_regR_self]
  have hs3_ar : s3.arrR = σ₀.arrR := hAR2.trans hF.2.2.1
  simp only [hs3_19, hs3_c2, hs3_r20, hs3_ar] at hj4_ge hj4_le hj4_lt hj4_ge_val ht_j1_bd
  have hs4_c2 : s4.regN cnt2Reg = cnt2 := by rw [hN4 cnt2Reg (by omega)]; exact hs3_c2
  have hs4_18 : s4.regN 18 = i := by
    rw [hN4 18 (by decide)]; simp only [s3, RealRAMState.writeRegR_regN, hN2 18 (by decide)]; rfl
  have hs4_b1 : s4.regN base1Reg = b1 := by
    rw [hN4 base1Reg (by omega)]
    simp only [s3, RealRAMState.writeRegR_regN, hN2 base1Reg (by omega)]
    exact hF.1 base1Reg hb1R houtC_b1.symm
  have hs4_b2 : s4.regN base2Reg = b2 := by
    rw [hN4 base2Reg (by omega)]
    simp only [s3, RealRAMState.writeRegR_regN, hN2 base2Reg (by omega)]
    exact hF.1 base2Reg hb2R houtC_b2.symm
  have hs4_m : s4.regN outCntReg = m_0 := by
    rw [hN4 outCntReg (by omega)]
    simp only [s3, RealRAMState.writeRegR_regN, hN2 outCntReg (by omega)]; rfl
  have hs4_bi : s4.regR 19 = b1A i := by
    rw [hR4]
    simp only [s3, RealRAMState.writeRegR_regR_ne _ (by decide : (19 : Fin 32) ≠ 21),
      hR2, s1, RealRAMState.writeRegR_regR_self]
  have hs4_ar : s4.arrR = σ₀.arrR := hAR4.trans hs3_ar
  obtain ⟨s5, t_ov, he_ov, hj5_ge, hj5_le, hm5_eq, hov_le, hov_gt, hkeep5, hemit5,
    hN5, hR5, hAR5, hHR5, hAN5, hH51, hH52, ht_ov_bd⟩ :=
    exec_hhOverlapLoop in2L cnt2Reg base1Reg base2Reg swapEmit out1 out2 outCntReg
      hcnt2R hb1R hb2R houtCR houtC_c2 houtC_b1 houtC_b2 hout12 s4 (by rw [hs4_c2]; exact hj4_le)
  simp only [hs4_c2, hs4_18, hs4_b1, hs4_b2, hs4_m, hs4_bi, hs4_ar]
    at hj5_ge hj5_le hm5_eq hov_le hov_gt hkeep5 hemit5 ht_ov_bd
  have hs5_16 : s5.regN 16 = k_0 := by
    rw [hN5 16 (by decide) (by omega), hN4 16 (by decide)]
    simp only [s3, RealRAMState.writeRegR_regN, hN2 16 (by decide)]; rfl
  have hs5_ar : s5.arrR = σ₀.arrR := hAR5.trans hs4_ar
  have hT5 : TerrainLoaded T s5 :=
    ⟨by rw [hN5 0 (by decide) houtC0.symm, hN4 0 (by decide)]
        simp only [s3, RealRAMState.writeRegR_regN, hN2 0 (by decide), s1]
        rw [hF.1 0 (by decide) houtC0.symm]; exact hT.1,
      fun r ↦ by rw [hs5_ar]; exact hT.2.1 r, fun r ↦ by rw [hs5_ar]; exact hT.2.2 r⟩
  have hs5_bi : s5.regR 19 = b1A i := by rw [hR5]; exact hs4_bi
  have hk5_prev : ∀ r : Fin (T.m + 1), r.val < s5.regN 16 → T.xs r ≤ s5.regR 19 := by
    rw [hs5_16, hs5_bi]; intro r hr
    by_cases hi0 : i = 0
    · dsimp only [k_0] at hr; rw [(hzero hi0).2.2.1] at hr; omega
    · obtain ⟨htp_lt, htpL, htpR, _, _, hkp⟩ := hpos (by omega)
      have htlt := h1_comp_lt (i - 1) i (by omega) hi_lt t_0 ti htp_lt hti_lt htpL htpR htiL htiR
      linarith [hkp r hr, hs_lt t_0 ti htlt hti_lt, (h1_valid i hi_lt).1]
  obtain ⟨s6, t_k, he_k, hk6_ge, hk6_le, hk6_all, hk6_gt, hN6, hR6, hAR6, hHR6,
    hAN6, hHN6, ht_k_bd⟩ :=
    exec_advanceKnotsLeLoop T 16 19 (by decide) s5 hT5 (by rw [hs5_16]; exact hk_le) hk5_prev
  simp only [hs5_16, hs5_bi] at hk6_ge hk6_le hk6_all hk6_gt ht_k_bd
  let s7 := (s6.writeRegN 17 0).writeRegR 16 0
  have he7a : Exec (b := false) (.setN 17 (.const 0)) s6 (s6.writeRegN 17 0) 2 := .setN _ _ _
  have he7b : Exec (b := false) (.setR 16 (.const 0)) (s6.writeRegN 17 0) s7 2 := .setR _ _ _
  have hs7_ar : s7.arrR = σ₀.arrR := hAR6.trans hs5_ar
  have hT7 : TerrainLoaded T s7 :=
    ⟨by simp only [s7, RealRAMState.writeRegR_regN,
          RealRAMState.writeRegN_regN_ne _ (by decide : (0 : Fin 32) ≠ 17)]
        rw [hN6 0 (by decide)]; exact hT5.1,
      fun r ↦ by rw [hs7_ar]; exact hT.2.1 r, fun r ↦ by rw [hs7_ar]; exact hT.2.2 r⟩
  have hs7_19 : s7.regN 19 = s5.regN 19 := by
    simp only [s7, RealRAMState.writeRegR_regN,
      RealRAMState.writeRegN_regN_ne _ (by decide : (19 : Fin 32) ≠ 17), hN6 19 (by decide)]
  have hs7_c2 : s7.regN cnt2Reg = cnt2 := by
    simp only [s7, RealRAMState.writeRegR_regN,
      RealRAMState.writeRegN_regN_ne _ (by omega : cnt2Reg ≠ 17), hN6 cnt2Reg (by omega)]
    rw [hN5 cnt2Reg (by omega) houtC_c2.symm]; exact hs4_c2
  have hs7_16 : s7.regN 16 = s6.regN 16 := by
    simp only [s7, RealRAMState.writeRegR_regN,
      RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 17)]
  have hs7_18 : s7.regN 18 = i := by
    simp only [s7, RealRAMState.writeRegR_regN,
      RealRAMState.writeRegN_regN_ne _ (by decide : (18 : Fin 32) ≠ 17), hN6 18 (by decide)]
    rw [hN5 18 (by decide) (by omega)]; exact hs4_18
  have hs7_b1 : s7.regN base1Reg = b1 := by
    simp only [s7, RealRAMState.writeRegR_regN,
      RealRAMState.writeRegN_regN_ne _ (by omega : base1Reg ≠ 17), hN6 base1Reg (by omega)]
    rw [hN5 base1Reg (by omega) houtC_b1.symm]; exact hs4_b1
  have hs7_b2 : s7.regN base2Reg = b2 := by
    simp only [s7, RealRAMState.writeRegR_regN,
      RealRAMState.writeRegN_regN_ne _ (by omega : base2Reg ≠ 17), hN6 base2Reg (by omega)]
    rw [hN5 base2Reg (by omega) houtC_b2.symm]; exact hs4_b2
  have hs7_m : s7.regN outCntReg = s5.regN outCntReg := by
    simp only [s7, RealRAMState.writeRegR_regN,
      RealRAMState.writeRegN_regN_ne _ (by omega : outCntReg ≠ 17), hN6 outCntReg (by omega)]
  have hs7_bi : s7.regR 19 = b1A i := by
    simp only [s7, RealRAMState.writeRegR_regR_ne _ (by decide : (19 : Fin 32) ≠ 16),
      RealRAMState.writeRegN_regR, hR6, hs5_bi]
  have hs7_sr : s7.regR 21 = sR ti := by
    simp only [s7, RealRAMState.writeRegR_regR_ne _ (by decide : (21 : Fin 32) ≠ 16),
      RealRAMState.writeRegN_regR, hR6, hR5, hR4, s3, RealRAMState.writeRegR_regR_self]
  have hs7_y1 : s7.regR y1Reg = y1 := by
    simp only [s7, RealRAMState.writeRegR_regR_ne _ (by omega : y1Reg ≠ 16),
      RealRAMState.writeRegN_regR, hR6, hR5, hR4, s3,
      RealRAMState.writeRegR_regR_ne _ (by omega : y1Reg ≠ 21), hR2, s1,
      RealRAMState.writeRegR_regR_ne _ (by omega : y1Reg ≠ 19),
      RealRAMState.writeRegR_regR_ne _ (by omega : y1Reg ≠ 20), hF.2.1 y1Reg hy1R, y1]
  have hs7_y2 : s7.regR y2Reg = y2 := by
    simp only [s7, RealRAMState.writeRegR_regR_ne _ (by omega : y2Reg ≠ 16),
      RealRAMState.writeRegN_regR, hR6, hR5, hR4, s3,
      RealRAMState.writeRegR_regR_ne _ (by omega : y2Reg ≠ 21), hR2, s1,
      RealRAMState.writeRegR_regR_ne _ (by omega : y2Reg ≠ 19),
      RealRAMState.writeRegR_regR_ne _ (by omega : y2Reg ≠ 20), hF.2.1 y2Reg hy2R, y2]
  have hd_gt_s7 : ∀ jj, s5.regN 19 ≤ jj → jj < cnt2 → b1A i < d2 jj := fun jj hj1 hj2 ↦ by
    have hbc : b1A i < c2 jj := by
      rcases eq_or_lt_of_le hj1 with rfl | hlt
      · exact hov_gt hj2
      · exact (hov_gt (hj1.trans_lt hj2)).trans (h2_c_mono _ jj hlt hj2)
    exact hbc.trans_le (h2_valid jj hj2).1
  obtain ⟨s8, t_rt, he_rt, hj8_ge, hj8_le, hk8_ge, hk8_le, hm8_ge, hrt_le, hrt_gt, hxs8_le,
    hkeep8, hs_em8, hord_em8, hcomp_em8, hN8, hR8, hAR8, hHR8, hAN8, hH81, hH82, ht_rt_bd⟩ :=
    exec_hhRightScanLoop T y1Reg y2Reg in2R cnt2Reg base1Reg base2Reg swapEmit
      out1 out2 outCntReg hy1R hy2R hcnt2R hb1R hb2R houtCR houtC0 houtC_c2 houtC_b1 houtC_b2
      hout12 s7 hT7 (by rw [hs7_19, hs7_c2]; exact hj5_le) (by rw [hs7_16]; exact hk6_le)
      (by simp [s7]) (by rw [hs7_16, hs7_bi]; exact hk6_all)
      (by rw [hs7_16, hs7_bi]; exact hk6_gt)
      (by rw [hs7_bi, hs7_y1]
          exact (h1_valid i hi_lt).2 (b1A i) ⟨(h1_valid i hi_lt).1, le_refl _⟩)
      (by rw [hs7_19, hs7_c2, hs7_bi, hs7_ar]; exact hd_gt_s7)
      (by rw [hs7_c2, hs7_ar, hs7_y2]; exact fun jj hj ↦
        (h2_valid jj hj).2 (d2 jj) ⟨(h2_valid jj hj).1, le_refl _⟩)
      (by rw [hs7_c2, hs7_ar]; exact h2_d_mono)
  simp only [hs7_c2, hs7_19, hs7_16, hs7_m, hs7_bi, hs7_sr, hs7_ar]
    at hj8_ge hj8_le hk8_ge hk8_le hm8_ge hrt_le hrt_gt hxs8_le hkeep8
  simp only [hs7_18, hs7_19, hs7_b1, hs7_b2, hs7_m, hs7_y1, hs7_y2, hs7_bi, hs7_ar]
    at hs_em8 hord_em8 hcomp_em8
  simp only [hs7_c2, hs7_19, hs7_16] at ht_rt_bd
  let s9 := s8.writeRegN 18 (i + 1)
  have hs8_18 : s8.regN 18 = i := by
    rw [hN8 18 (by decide) (by decide) (by decide) (by omega)]; exact hs7_18
  have he9 : Exec (b := false) (.setN 18 (.add (.reg 18) (.const 1))) s8 s9 4 := by
    have hv : evalN (.add (.reg 18) (.const 1)) s8 = i + 1 := by simp [evalN, hs8_18]
    dsimp only [s9]; rw [← hv]; exact .setN _ _ _
  have hs9_18 : s9.regN 18 = i + 1 := rfl
  have hs9_19 : s9.regN 19 = s8.regN 19 := RealRAMState.writeRegN_regN_ne s8 (by decide) (i + 1)
  have hs9_16 : s9.regN 16 = s8.regN 16 := RealRAMState.writeRegN_regN_ne s8 (by decide) (i + 1)
  have hs9_20 : s9.regN 20 = ti := by
    simp only [s9, RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 18)]
    rw [hN8 20 (by decide) (by decide) (by decide) (by omega)]
    simp only [s7, RealRAMState.writeRegR_regN,
      RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 17), hN6 20 (by decide)]
    rw [hN5 20 (by decide) (by omega), hN4 20 (by decide)]
    simp only [s3, RealRAMState.writeRegR_regN]; exact ht2_eq
  have hs9_m : s9.regN outCntReg = s8.regN outCntReg :=
    RealRAMState.writeRegN_regN_ne s8 (by omega) (i + 1)
  have hm5_ge : m_0 ≤ s5.regN outCntReg := hm5_eq ▸ Nat.le_add_right _ _
  have hm8_ge0 : m_0 ≤ s8.regN outCntReg := hm5_ge.trans hm8_ge
  have hkeep_s9_m0 : ∀ r < m_0, s9.arrN out1 r = σ.arrN out1 r ∧
      s9.arrN out2 r = σ.arrN out2 r := fun r hr ↦ by
    have h1 := hkeep8 r (hr.trans_le hm5_ge)
    have h2 := hkeep5 r hr
    simp only [s9, RealRAMState.writeRegN_arrN, s7, RealRAMState.writeRegR_arrN, hAN6] at h1 ⊢
    simp only [hAN4, s3, RealRAMState.writeRegR_arrN, hAN2, s1] at h2
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  have hkeep_s9_m5 : ∀ r < s5.regN outCntReg, s9.arrN out1 r = s5.arrN out1 r ∧
      s9.arrN out2 r = s5.arrN out2 r := fun r hr ↦ by
    have h1 := hkeep8 r hr
    simp only [s9, RealRAMState.writeRegN_arrN, s7, RealRAMState.writeRegR_arrN, hAN6] at h1 ⊢
    exact h1
  have hprev_d_le : ∀ jj < j_0, d2 jj ≤ sR ti := fun jj hjj ↦ by
    by_cases hi0 : i = 0
    · dsimp only [j_0] at hjj; rw [(hzero hi0).2.1] at hjj; omega
    · obtain ⟨htp_lt, htpL, htpR, hdp, _, _⟩ := hpos (by omega)
      have htlt := h1_comp_lt (i - 1) i (by omega) hi_lt t_0 ti htp_lt hti_lt htpL htpR htiL htiR
      linarith [hdp jj hjj, hs_lt t_0 ti htlt hti_lt, hsup_bnd ti hti_lt]
  have hov_d_le : ∀ jj, s4.regN 19 ≤ jj → jj < s5.regN 19 → d2 jj ≤ sR ti := fun jj h1 h2 ↦ by
    have ha_d : a1 i ≤ d2 jj := by
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact hj4_ge_val (h2.trans_le hj5_le)
      · exact (hj4_ge_val (h1.trans_lt (h2.trans_le hj5_le))).trans
          (h2_d_mono _ jj hlt (h2.trans_le hj5_le)).le
    have hc_b : c2 jj ≤ b1A i := hov_le jj h1 h2
    obtain ⟨u, hu_lt, huL, huR⟩ := h2_comp jj (h2.trans_le hj5_le)
    have hu_eq : u = ti := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hs_lt u ti hlt hti_lt]
      · linarith [hs_lt ti u hgt hu_lt]
    rw [← hu_eq]; exact huR
  have hov_vis : ∀ jj, s4.regN 19 ≤ jj → jj < s5.regN 19 → a1 i ≤ d2 jj ∧ vis i jj := by
    intro jj h1 h2
    have hj_lt : jj < cnt2 := h2.trans_le hj5_le
    have ha_d : a1 i ≤ d2 jj := by
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact hj4_ge_val hj_lt
      · exact (hj4_ge_val (h1.trans_lt hj_lt)).trans (h2_d_mono _ jj hlt hj_lt).le
    have hov : max (a1 i) (c2 jj) ≤ min (b1A i) (d2 jj) :=
      max_le (le_min (h1_valid i hi_lt).1 ha_d) (le_min (hov_le jj h1 h2) (h2_valid jj hj_lt).1)
    exact ⟨ha_d, horiz_horiz_visible_of_overlap (h1_valid i hi_lt).2 (h2_valid jj hj_lt).2 hov⟩
  have hrt_vis_iff : ∀ jj, s5.regN 19 ≤ jj → jj < s8.regN 19 →
      (vis i jj ↔ T.Visible (mkPt (b1A i) y1) (mkPt (d2 jj) y2)) ∧ a1 i ≤ d2 jj := by
    intro jj h1 h2
    have hj_lt : jj < cnt2 := h2.trans_le hj8_le
    have hbc : b1A i < c2 jj := by
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact hov_gt hj_lt
      · exact (hov_gt (h1.trans_lt hj_lt)).trans (h2_c_mono _ jj hlt hj_lt)
    exact ⟨horiz_horiz_visible_right (h1_valid i hi_lt).1 (h2_valid jj hj_lt).1 hy hbc
        (h1_valid i hi_lt).2 (h2_valid jj hj_lt).2,
      (h1_valid i hi_lt).1.trans (hbc.le.trans (h2_valid jj hj_lt).1)⟩
  have hsound_s9 : ∀ r, m₀ ≤ r → r < s9.regN outCntReg →
      ∃ i' < s9.regN 18, ∃ j' < cnt2, a1 i' ≤ d2 j' ∧
        (s9.arrN out1 r, s9.arrN out2 r) = emitPairVal swapEmit b1 b2 i' j' ∧ vis i' j' := by
    intro r hr1 hr2
    rw [hs9_m] at hr2; rw [hs9_18]
    by_cases hlt0 : r < m_0
    · rw [(hkeep_s9_m0 r hlt0).1, (hkeep_s9_m0 r hlt0).2]
      obtain ⟨i', hi', j', hj', had, heq, hv⟩ := hs_em r hr1 hlt0
      exact ⟨i', Nat.lt_succ_of_lt hi', j', hj', had, heq, hv⟩
    · by_cases hlt5 : r < s5.regN outCntReg
      · rw [(hkeep_s9_m5 r hlt5).1, (hkeep_s9_m5 r hlt5).2]
        have hk : r - m_0 < s5.regN 19 - s4.regN 19 :=
          Nat.sub_lt_left_of_lt_add (not_lt.mp hlt0) (hm5_eq ▸ hlt5)
        have heq := hemit5 (r - m_0) hk
        rw [Nat.add_sub_of_le (not_lt.mp hlt0)] at heq
        let jj := s4.regN 19 + (r - m_0)
        have hjj_lt5 : jj < s5.regN 19 := Nat.add_lt_of_lt_sub' hk
        obtain ⟨had, hv⟩ := hov_vis jj (Nat.le_add_right _ _) hjj_lt5
        exact ⟨i, Nat.lt_succ_self i, jj, hjj_lt5.trans_le hj5_le, had, heq, hv⟩
      · obtain ⟨jj, hj1, hj2, heq, hv⟩ := hs_em8 r (not_lt.mp hlt5) hr2
        obtain ⟨hiff, had⟩ := hrt_vis_iff jj hj1 hj2
        exact ⟨i, Nat.lt_succ_self i, jj, hj2.trans_le hj8_le, had, heq, hiff.mpr hv⟩
  have hord_s9 : ∀ r₁ r₂, m₀ ≤ r₁ → r₁ < r₂ → r₂ < s9.regN outCntReg →
      ∃ i₁ i₂ j₁ j₂, i₁ < s9.regN 18 ∧ i₂ < s9.regN 18 ∧ j₁ < cnt2 ∧ j₂ < cnt2 ∧
        (i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁ < j₂)) ∧
        (s9.arrN out1 r₁, s9.arrN out2 r₁) = emitPairVal swapEmit b1 b2 i₁ j₁ ∧
        (s9.arrN out1 r₂, s9.arrN out2 r₂) = emitPairVal swapEmit b1 b2 i₂ j₂ := by
    rw [hs9_m, hs9_18]
    exact hhPassA_ord_combine hm5_eq hj5_le hj8_le hkeep_s9_m0 hkeep_s9_m5
      (fun r hr1 hr2 ↦ by
        obtain ⟨i', hi', j', hj', _, heq, _⟩ := hs_em r hr1 hr2; exact ⟨i', hi', j', hj', heq⟩)
      hord_em hemit5
      (fun r hr1 hr2 ↦ by
        obtain ⟨jj, h1, h2, heq, _⟩ := hs_em8 r hr1 hr2; exact ⟨jj, h1, h2, heq⟩)
      hord_em8
  have hcomp_s9 : ∀ i' < s9.regN 18, ∀ j' < cnt2, a1 i' ≤ d2 j' → vis i' j' →
      ∃ r, m₀ ≤ r ∧ r < s9.regN outCntReg ∧
        (s9.arrN out1 r, s9.arrN out2 r) = emitPairVal swapEmit b1 b2 i' j' := by
    intro i' hi' j' hj' had hv
    rw [hs9_18] at hi'; rw [hs9_m]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
    · obtain ⟨r, hr1, hr2, heq⟩ := hcomp_em i' hlt j' hj' had hv
      exact ⟨r, hr1, hr2.trans_le hm8_ge0,
        by rw [(hkeep_s9_m0 r hr2).1, (hkeep_s9_m0 r hr2).2]; exact heq⟩
    · obtain ⟨tc, htc_lt, htc1L, htc1R, htc2L, htc2R⟩ := hvis_comp i hi_lt j' hj' hv
      have htc_eq : tc = ti :=
        sup_comp_unique hsup_bnd hsup_sep htc_lt hti_lt
          htc1L ((h1_valid i hi_lt).1.trans htc1R) htiL ((h1_valid i hi_lt).1.trans htiR)
      rw [htc_eq] at htc2L htc2R
      have hj'_ge4 : s4.regN 19 ≤ j' := by
        by_contra hlt4; push Not at hlt4
        by_cases hlt0 : j' < j_0
        · by_cases hi0 : i = 0
          · dsimp only [j_0] at hlt0; rw [(hzero hi0).2.1] at hlt0; omega
          · obtain ⟨htp_lt, htpL, htpR, hdp, _, _⟩ := hpos (by omega)
            have htlt := h1_comp_lt (i - 1) i (by omega) hi_lt t_0 ti htp_lt hti_lt
              htpL htpR htiL htiR
            linarith [hdp j' hlt0, hs_lt t_0 ti htlt hti_lt, (h2_valid j' hj').1]
        · linarith [hj4_lt j' (not_lt.mp hlt0) hlt4]
      have hj'_lt8 : j' < s8.regN 19 := by
        by_contra hge8; push Not at hge8
        rcases eq_or_lt_of_le hge8 with rfl | hlt
        · linarith [hrt_gt hj']
        · linarith [hrt_gt (hge8.trans_lt hj'), h2_d_mono _ j' hlt hj']
      by_cases hj'_lt5 : j' < s5.regN 19
      · have hk : j' - s4.regN 19 < s5.regN 19 - s4.regN 19 :=
          Nat.sub_lt_sub_right hj'_ge4 hj'_lt5
        have hr_lt5 : m_0 + (j' - s4.regN 19) < s5.regN outCntReg :=
          hm5_eq ▸ Nat.add_lt_add_left hk m_0
        refine ⟨m_0 + (j' - s4.regN 19), hm_ge.trans (Nat.le_add_right _ _),
          hr_lt5.trans_le hm8_ge, ?_⟩
        rw [(hkeep_s9_m5 _ hr_lt5).1, (hkeep_s9_m5 _ hr_lt5).2]
        have heq := hemit5 (j' - s4.regN 19) hk
        rw [Nat.add_sub_of_le hj'_ge4] at heq; exact heq
      · obtain ⟨hiff, _⟩ := hrt_vis_iff j' (not_lt.mp hj'_lt5) hj'_lt8
        obtain ⟨r, hr1, hr2, heq⟩ := hcomp_em8 j' (not_lt.mp hj'_lt5) hj'_lt8 (hiff.mp hv)
        exact ⟨r, (hm_ge.trans hm5_ge).trans hr1, hr2, heq⟩
  have hF_s9 : PassAFrame σ₀ out1 out2 outCntReg s9 :=
    ⟨fun r hr hne ↦ by
      simp only [s9, RealRAMState.writeRegN_regN_ne _ (by omega : r ≠ 18)]
      rw [hN8 r (by omega) (by omega) (by omega) hne]
      simp only [s7, RealRAMState.writeRegR_regN,
        RealRAMState.writeRegN_regN_ne _ (by omega : r ≠ 17), hN6 r (by omega)]
      rw [hN5 r (by omega) hne, hN4 r (by omega)]
      simp only [s3, RealRAMState.writeRegR_regN, hN2 r (by omega)]
      exact hF.1 r hr hne,
    fun r hr ↦ by
      simp only [s9, RealRAMState.writeRegN_regR]
      rw [hR8 r (by omega) (by omega) (by omega)]
      simp only [s7, RealRAMState.writeRegR_regR_ne _ (by omega : r ≠ 16),
        RealRAMState.writeRegN_regR, hR6, hR5, hR4, s3,
        RealRAMState.writeRegR_regR_ne _ (by omega : r ≠ 21), hR2, s1,
        RealRAMState.writeRegR_regR_ne _ (by omega : r ≠ 19),
        RealRAMState.writeRegR_regR_ne _ (by omega : r ≠ 20), hF.2.1 r hr],
    hAR8.trans hs7_ar,
    hHR8.trans (hHR6.trans (hHR5.trans (hHR4.trans (hHR2.trans hF.2.2.2.1)))),
    fun id h1 h2 ↦ ⟨(hAN8 id h1 h2).1.trans (hAN6 ▸ (hAN5 id h1 h2).1.trans
        (hAN4 ▸ hAN2 ▸ (hF.2.2.2.2.1 id h1 h2).1)),
      (hAN8 id h1 h2).2.trans (hHN6 ▸ (hAN5 id h1 h2).2.trans
        (hHN4 ▸ hHN2 ▸ (hF.2.2.2.2.1 id h1 h2).2))⟩,
    fun r hr ↦ ⟨(hkeep_s9_m0 r (hr.trans_le hm_ge)).1.trans (hF.2.2.2.2.2.1 r hr).1,
      (hkeep_s9_m0 r (hr.trans_le hm_ge)).2.trans (hF.2.2.2.2.2.1 r hr).2⟩,
    by simp only [s9, RealRAMState.writeRegN_highN, hs9_m]
       have h1 := hH81; simp only [s7, RealRAMState.writeRegR_highN,
         RealRAMState.writeRegN_highN, hHN6] at h1
       have h2 := hH51; simp only [hHN4, s3, RealRAMState.writeRegR_highN, hHN2, s1] at h2
       exact h1.trans (max_le (h2.trans (max_le
         (hF.2.2.2.2.2.2.1.trans (max_le_max_left _ hm8_ge0))
         (le_max_of_le_right hm8_ge))) (le_max_right _ _)),
    by simp only [s9, RealRAMState.writeRegN_highN, hs9_m]
       have h1 := hH82; simp only [s7, RealRAMState.writeRegR_highN,
         RealRAMState.writeRegN_highN, hHN6] at h1
       have h2 := hH52; simp only [hHN4, s3, RealRAMState.writeRegR_highN, hHN2, s1] at h2
       exact h1.trans (max_le (h2.trans (max_le
         (hF.2.2.2.2.2.2.2.trans (max_le_max_left _ hm8_ge0))
         (le_max_of_le_right hm8_ge))) (le_max_right _ _))⟩
  have hpot : 1 + costB (.nlt (.reg 18) (.reg cnt1Reg)) +
      (3 + (3 + (t_t + (3 + (t_j1 + (t_ov + (t_k + (2 + (2 + (t_rt + 4)))))))))) +
      (80 * (cnt1 - s9.regN 18) + 15 * (supCnt - s9.regN 20) +
        75 * (cnt2 - s9.regN 19) + 35 * (T.m + 1 - s9.regN 16)) ≤
      80 * (cnt1 - σ.regN 18) + 15 * (supCnt - σ.regN 20) +
        75 * (cnt2 - σ.regN 19) + 35 * (T.m + 1 - σ.regN 16) := by
    rw [hs9_18, hs9_20, hs9_19, hs9_16]
    rw [ht2_eq] at ht_t_bd
    exact hhPassA_pot_step hi_lt ht_t_bd ht_j1_bd ht_ov_bd ht_k_bd ht_rt_bd
  refine ⟨s9, _,
    .seq he1a (.seq he1b (.seq he_t (.seq he3 (.seq he_j1 (.seq he_ov (.seq he_k
      (.seq he7a (.seq he7b (.seq he_rt he9))))))))),
    ⟨hi_lt, hs9_19 ▸ hj8_le, hs9_20 ▸ hti_lt.le, hs9_16 ▸ hk8_le,
      hs9_m ▸ hm_ge.trans hm8_ge0,
      fun h ↦ absurd (hs9_18.symm.trans h) (Nat.succ_ne_zero i),
      fun _ ↦ ⟨hs9_20 ▸ hti_lt,
        by rw [hs9_20, hs9_18, Nat.add_sub_cancel]; exact htiL,
        by rw [hs9_20, hs9_18, Nat.add_sub_cancel]; exact htiR,
        fun jj hjj ↦ by
          rw [hs9_19] at hjj; rw [hs9_20]
          by_cases h1 : jj < j_0
          · exact hprev_d_le jj h1
          · by_cases h2 : jj < s4.regN 19
            · exact (hj4_lt jj (not_lt.mp h1) h2).le.trans ((h1_valid i hi_lt).1.trans htiR)
            · by_cases h3 : jj < s5.regN 19
              · exact hov_d_le jj (not_lt.mp h2) h3
              · exact hrt_le jj (not_lt.mp h3) hjj,
        fun hlt ↦ by rw [hs9_19] at hlt ⊢; rw [hs9_20]; exact hrt_gt hlt,
        fun r hr ↦ by
          rw [hs9_16] at hr; rw [hs9_20]
          exact (hxs8_le r hr).trans (max_le htiR (le_refl _))⟩,
      hsound_s9, hord_s9, hcomp_s9, hF_s9⟩,
    Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self i), hpot⟩

/-! ## Pass A Hoare Rule (`exec_horizHorizPassAStmt`) -/

/-- Exact Hoare specification for `horizHorizPassAStmt`: emits every visible pair `(i, j)` with
`a₁[i] ≤ d₂[j]` in strict lexicographic order `(i, j)`. -/
theorem exec_horizHorizPassAStmt (T : Terrain) (y1Reg y2Reg : Fin 32)
    (in1L in1R in2L in2R supL supR : Fin 16)
    (cnt1Reg cnt2Reg supCntReg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32)
    (hy1R : y1Reg.val < 16) (hy2R : y2Reg.val < 16)
    (hcnt1R : cnt1Reg.val < 16) (hcnt2R : cnt2Reg.val < 16) (hsupCR : supCntReg.val < 16)
    (hb1R : base1Reg.val < 16) (hb2R : base2Reg.val < 16) (houtCR : outCntReg.val < 16)
    (houtC0 : outCntReg ≠ 0) (houtC_c1 : outCntReg ≠ cnt1Reg) (houtC_c2 : outCntReg ≠ cnt2Reg)
    (houtC_sc : outCntReg ≠ supCntReg) (houtC_b1 : outCntReg ≠ base1Reg)
    (houtC_b2 : outCntReg ≠ base2Reg) (hout12 : out1 ≠ out2)
    (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀)
    (hy : σ₀.regR y1Reg ≤ σ₀.regR y2Reg)
    (h1_valid : ∀ i < σ₀.regN cnt1Reg, σ₀.arrR in1L i ≤ σ₀.arrR in1R i ∧
      ∀ x ∈ Set.Icc (σ₀.arrR in1L i) (σ₀.arrR in1R i), mkPt x (σ₀.regR y1Reg) ∈ T.region)
    (h1_sep : ∀ i, i + 1 < σ₀.regN cnt1Reg → σ₀.arrR in1R i < σ₀.arrR in1L (i + 1))
    (h2_valid : ∀ j < σ₀.regN cnt2Reg, σ₀.arrR in2L j ≤ σ₀.arrR in2R j ∧
      ∀ x ∈ Set.Icc (σ₀.arrR in2L j) (σ₀.arrR in2R j), mkPt x (σ₀.regR y2Reg) ∈ T.region)
    (h2_sep : ∀ j, j + 1 < σ₀.regN cnt2Reg → σ₀.arrR in2R j < σ₀.arrR in2L (j + 1))
    (hsup_bnd : ∀ t < σ₀.regN supCntReg, σ₀.arrR supL t ≤ σ₀.arrR supR t)
    (hsup_sep : ∀ t, t + 1 < σ₀.regN supCntReg → σ₀.arrR supR t < σ₀.arrR supL (t + 1))
    (h1_comp : ∀ i < σ₀.regN cnt1Reg, ∃ t < σ₀.regN supCntReg,
      σ₀.arrR supL t ≤ σ₀.arrR in1L i ∧ σ₀.arrR in1R i ≤ σ₀.arrR supR t)
    (h1_uniq : ∀ i₁ i₂, i₁ < σ₀.regN cnt1Reg → i₂ < σ₀.regN cnt1Reg → ∀ t < σ₀.regN supCntReg,
      σ₀.arrR supL t ≤ σ₀.arrR in1L i₁ → σ₀.arrR in1R i₁ ≤ σ₀.arrR supR t →
      σ₀.arrR supL t ≤ σ₀.arrR in1L i₂ → σ₀.arrR in1R i₂ ≤ σ₀.arrR supR t → i₁ = i₂)
    (h2_comp : ∀ j < σ₀.regN cnt2Reg, ∃ u < σ₀.regN supCntReg,
      σ₀.arrR supL u ≤ σ₀.arrR in2L j ∧ σ₀.arrR in2R j ≤ σ₀.arrR supR u)
    (hvis_comp : ∀ i < σ₀.regN cnt1Reg, ∀ j < σ₀.regN cnt2Reg,
      (∃ t₁ ∈ Set.Icc (σ₀.arrR in1L i) (σ₀.arrR in1R i),
       ∃ t₂ ∈ Set.Icc (σ₀.arrR in2L j) (σ₀.arrR in2R j),
         T.Visible (mkPt t₁ (σ₀.regR y1Reg)) (mkPt t₂ (σ₀.regR y2Reg))) →
      ∃ t < σ₀.regN supCntReg,
        σ₀.arrR supL t ≤ σ₀.arrR in1L i ∧ σ₀.arrR in1R i ≤ σ₀.arrR supR t ∧
        σ₀.arrR supL t ≤ σ₀.arrR in2L j ∧ σ₀.arrR in2R j ≤ σ₀.arrR supR t) :
    let cnt1 := σ₀.regN cnt1Reg
    let cnt2 := σ₀.regN cnt2Reg
    let supCnt := σ₀.regN supCntReg
    let b1 := σ₀.regN base1Reg
    let b2 := σ₀.regN base2Reg
    let m₀ := σ₀.regN outCntReg
    let y1 := σ₀.regR y1Reg
    let y2 := σ₀.regR y2Reg
    let vis := fun i j ↦
      ∃ t₁ ∈ Set.Icc (σ₀.arrR in1L i) (σ₀.arrR in1R i),
      ∃ t₂ ∈ Set.Icc (σ₀.arrR in2L j) (σ₀.arrR in2R j),
        T.Visible (mkPt t₁ y1) (mkPt t₂ y2)
    ∃ σ' t, Exec (horizHorizPassAStmt y1Reg y2Reg in1L in1R in2L in2R supR
        cnt1Reg cnt2Reg supCntReg base1Reg base2Reg swapEmit out1 out2 outCntReg) σ₀ σ' t ∧
      m₀ ≤ σ'.regN outCntReg ∧
      (∀ r < m₀, σ'.arrN out1 r = σ₀.arrN out1 r ∧ σ'.arrN out2 r = σ₀.arrN out2 r) ∧
      (∀ r, m₀ ≤ r → r < σ'.regN outCntReg →
        ∃ i < cnt1, ∃ j < cnt2, σ₀.arrR in1L i ≤ σ₀.arrR in2R j ∧
          (σ'.arrN out1 r, σ'.arrN out2 r) = emitPairVal swapEmit b1 b2 i j ∧ vis i j) ∧
      (∀ r₁ r₂, m₀ ≤ r₁ → r₁ < r₂ → r₂ < σ'.regN outCntReg →
        ∃ i₁ i₂ j₁ j₂, i₁ < cnt1 ∧ i₂ < cnt1 ∧ j₁ < cnt2 ∧ j₂ < cnt2 ∧
          (i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁ < j₂)) ∧
          (σ'.arrN out1 r₁, σ'.arrN out2 r₁) = emitPairVal swapEmit b1 b2 i₁ j₁ ∧
          (σ'.arrN out1 r₂, σ'.arrN out2 r₂) = emitPairVal swapEmit b1 b2 i₂ j₂) ∧
      (∀ i < cnt1, ∀ j < cnt2, σ₀.arrR in1L i ≤ σ₀.arrR in2R j → vis i j →
        ∃ r, m₀ ≤ r ∧ r < σ'.regN outCntReg ∧
          (σ'.arrN out1 r, σ'.arrN out2 r) = emitPairVal swapEmit b1 b2 i j) ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ outCntReg → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r.val < 16 → σ'.regR r = σ₀.regR r) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
        σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN out1 ≤ max (σ₀.highN out1) (σ'.regN outCntReg) ∧
      σ'.highN out2 ≤ max (σ₀.highN out2) (σ'.regN outCntReg) ∧
      t ≤ 80 * cnt1 + 15 * supCnt + 75 * cnt2 + 35 * (T.m + 1) + 20 := by
  intro cnt1 cnt2 supCnt b1 b2 m₀ y1 y2 vis
  let s0 := (((σ₀.writeRegN 16 0).writeRegN 18 0).writeRegN 19 0).writeRegN 20 0
  have hPA_init : PassAInv T y1Reg y2Reg in1L in1R in2L in2R supL supR cnt1Reg cnt2Reg supCntReg
      base1Reg base2Reg swapEmit out1 out2 outCntReg σ₀ s0 :=
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      by simp [s0, show outCntReg ≠ 20 by omega, show outCntReg ≠ 19 by omega,
        show outCntReg ≠ 18 by omega, show outCntReg ≠ 16 by omega],
      fun _ ↦ ⟨rfl, rfl, rfl, by simp [s0, show outCntReg ≠ 20 by omega,
        show outCntReg ≠ 19 by omega, show outCntReg ≠ 18 by omega,
        show outCntReg ≠ 16 by omega]⟩,
      fun h ↦ by simp [s0] at h,
      fun _ h1 h2 ↦ by simp [s0, show outCntReg ≠ 20 by omega, show outCntReg ≠ 19 by omega,
        show outCntReg ≠ 18 by omega, show outCntReg ≠ 16 by omega] at h2; omega,
      fun _ _ h1 h12 h2 ↦ by simp [s0, show outCntReg ≠ 20 by omega, show outCntReg ≠ 19 by omega,
        show outCntReg ≠ 18 by omega, show outCntReg ≠ 16 by omega] at h2; omega,
      fun _ h ↦ by simp [s0] at h,
      ⟨fun r hr _ ↦ by simp [s0, show r ≠ 20 by omega, show r ≠ 19 by omega,
          show r ≠ 18 by omega, show r ≠ 16 by omega],
        fun _ _ ↦ rfl, rfl, rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
        by simp [s0, show outCntReg ≠ 20 by omega, show outCntReg ≠ 19 by omega,
          show outCntReg ≠ 18 by omega, show outCntReg ≠ 16 by omega],
        by simp [s0, show outCntReg ≠ 20 by omega, show outCntReg ≠ 19 by omega,
          show outCntReg ≠ 18 by omega, show outCntReg ≠ 16 by omega]⟩⟩
  obtain ⟨sEnd, tW, heW, hPA_end, hcfW, htW⟩ :=
    exec_while_potential (b := false)
      (c := .nlt (.reg 18) (.reg cnt1Reg))
      (body := seqList [
        .setR 20 (.load in1L (.reg 18)),
        .setR 19 (.load in1R (.reg 18)),
        advanceArrRLtStmt 20 supCntReg supR 20,
        .setR 21 (.load supR (.reg 20)),
        advanceArrRLtStmt 19 cnt2Reg in2R 20,
        hhOverlapLoop in2L cnt2Reg base1Reg base2Reg swapEmit out1 out2 outCntReg,
        advanceKnotsLeLoop 16 19,
        .setN 17 (.const 0),
        .setR 16 (.const 0),
        hhRightScanLoop y1Reg y2Reg in2R cnt2Reg base1Reg base2Reg swapEmit out1 out2 outCntReg,
        .setN 18 (.add (.reg 18) (.const 1))
      ])
      (PassAInv T y1Reg y2Reg in1L in1R in2L in2R supL supR cnt1Reg cnt2Reg supCntReg
        base1Reg base2Reg swapEmit out1 out2 outCntReg σ₀)
      (fun σ ↦ cnt1 - σ.regN 18)
      (fun σ ↦ 80 * (cnt1 - σ.regN 18) + 15 * (supCnt - σ.regN 20) +
        75 * (cnt2 - σ.regN 19) + 35 * (T.m + 1 - σ.regN 16))
      (exec_horizHorizPassA_step T y1Reg y2Reg in1L in1R in2L in2R supL supR cnt1Reg cnt2Reg
        supCntReg base1Reg base2Reg swapEmit out1 out2 outCntReg hy1R hy2R hcnt1R hcnt2R hsupCR
        hb1R hb2R houtCR houtC0 houtC_c1 houtC_c2 houtC_sc houtC_b1 houtC_b2 hout12 σ₀ hT hy
        h1_valid h1_sep h2_valid h2_sep hsup_bnd hsup_sep h1_comp h1_uniq h2_comp hvis_comp)
      s0 hPA_init
  obtain ⟨hi_le, _, _, _, hm_ge, _, _, hs_em, hord_em, hcomp_em, hF⟩ := hPA_end
  have hi_eq : sEnd.regN 18 = cnt1 := by
    have hc1 : sEnd.regN cnt1Reg = cnt1 := hF.1 cnt1Reg hcnt1R houtC_c1.symm
    have hnot : ¬ sEnd.regN 18 < cnt1 := by
      simp only [evalB_nlt, evalN, hc1] at hcfW; exact of_decide_eq_false hcfW
    omega
  rw [hi_eq] at hs_em hord_em hcomp_em
  refine ⟨sEnd, _,
    .seq (.setN _ _ _) (.seq (.setN _ _ _) (.seq (.setN _ _ _) (.seq (.setN _ _ _) heW))),
    hm_ge, hF.2.2.2.2.2.1, hs_em, hord_em, hcomp_em,
    hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2, ?_⟩
  simp only [costB_nlt, costN, s0, RealRAMState.writeRegN_regN_self,
    RealRAMState.writeRegN_regN_ne _ (by decide : (18 : Fin 32) ≠ 20),
    RealRAMState.writeRegN_regN_ne _ (by decide : (18 : Fin 32) ≠ 19),
    RealRAMState.writeRegN_regN_ne _ (by decide : (19 : Fin 32) ≠ 20),
    RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 20),
    RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 19),
    RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 18)] at htW ⊢
  omega

end Papers.arxiv_2206_02396
