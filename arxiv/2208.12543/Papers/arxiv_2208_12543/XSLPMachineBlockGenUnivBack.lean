module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.XSLPMachineBlockGenUniv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Backward Universal-Block Correspondence (`univBlock_backward`)

This module proves the converse half of the universal-block correspondence: given that
`univBlockLeafCount` returns `some deg` and for every `i < deg` we have `K` guided entries
matching `guidedEntry ... q i (j + 1)` together with a resource-bounded `ForallCompTree` `T_i`
rooted at the `i`-th leaf configuration (with accumulated stack), we assemble a resource-bounded
`ForallCompTree` `T` rooted at `c` with
`T.collectFromUnivBlock = List.ofFn (fun i : Fin deg => (T_i i).collectFromExistBlock)`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

private theorem univScanRun_snd_add {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ : ℕ) :
    ∀ (m r cnt₁ cnt₂ : ℕ) (ok : Bool), let s₁ := univScanRun M input S B Ncfg c₀ m (r, (cnt₁, ok))
      let s₂ := univScanRun M input S B Ncfg c₀ m (r, (cnt₂, ok))
      s₁.1 = s₂.1 ∧ s₁.2.2 = s₂.2.2 ∧ s₁.2.1 + cnt₂ = s₂.2.1 + cnt₁ := by
  intro m; induction m with
  | zero => intro r cnt₁ cnt₂ ok; simp [univScanRun_zero]; omega
  | succ m ih =>
    intro r cnt₁ cnt₂ ok
    simp only [univScanRun_succ, univScanStep_eq]
    split_ifs with hstop
    · simp; omega
    · cases univBranchLeaf M input S B Ncfg c₀ r with
      | none => exact ih r cnt₁ cnt₂ false
      | some v =>
        obtain ⟨h1, h2, h3⟩ := ih (r + 2 ^ (B - v.2)) (cnt₁ + 1) (cnt₂ + 1) true
        dsimp only at h1 h2 h3 ⊢
        exact ⟨h1, h2, by omega⟩

private theorem univScanRun_ok_of_final {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ : ℕ)
    {Mtot r0 cnt0 : ℕ}
    (hok : (univScanRun M input S B Ncfg c₀ Mtot (r0, (cnt0, true))).2.2 = true) :
    ∀ m ≤ Mtot, (univScanRun M input S B Ncfg c₀ m (r0, (cnt0, true))).2.2 = true := by
  intro m hm
  by_contra hne
  have hf : (univScanRun M input S B Ncfg c₀ m (r0, (cnt0, true))).2.2 = false := by
    cases h : (univScanRun M input S B Ncfg c₀ m (r0, (cnt0, true))).2.2
    · rfl
    · exact absurd h hne
  have hsplit : Mtot = m + (Mtot - m) := by omega
  rw [hsplit, univScanRun_add, univScanStep_none_of M input S B Ncfg c₀ _ (by simp [hf])] at hok
  rw [hf] at hok; cases hok

private theorem univScanRun_r_mono {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ : ℕ) :
    ∀ (m r0 c0 : ℕ), (univScanRun M input S B Ncfg c₀ m (r0, (c0, true))).2.2 = true →
      r0 ≤ (univScanRun M input S B Ncfg c₀ m (r0, (c0, true))).1 := by
  intro m; induction m with
  | zero => intro r0 c0 _; simp [univScanRun_zero]
  | succ m ihm =>
    intro r0 c0 hok
    simp only [univScanRun_succ, univScanStep_eq] at hok ⊢
    by_cases hge : 2 ^ B ≤ r0
    · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, hge, ↓reduceIte]; exact le_rfl
    · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, hge, ↓reduceIte] at hok ⊢
      cases hbr : univBranchLeaf M input S B Ncfg c₀ r0 with
      | none =>
        simp only [hbr] at hok
        rw [univScanStep_none_of M input S B Ncfg c₀ _ (by simp)] at hok
        simp at hok
      | some v =>
        simp only [hbr] at hok ⊢
        exact le_trans (Nat.le_add_right _ _) (ihm _ _ hok)

private theorem univScanRun_cnt_le {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ : ℕ) :
    ∀ (m : ℕ) (s : ℕ × (ℕ × Bool)), (univScanRun M input S B Ncfg c₀ m s).2.1 ≤ s.2.1 + m := by
  intro m; induction m with
  | zero => intro s; simp [univScanRun_zero]
  | succ m ihm =>
    intro s
    simp only [univScanRun_succ, univScanStep_eq]
    by_cases hst : (!s.2.2 || decide (2 ^ B ≤ s.1)) = true
    · simp only [hst, ↓reduceIte]; omega
    · simp only [Bool.eq_false_iff.mpr hst, Bool.false_eq_true, ↓reduceIte]
      cases univBranchLeaf M input S B Ncfg c₀ s.1 with
      | none =>
        dsimp only
        rw [univScanStep_none_of M input S B Ncfg c₀ _ (by simp)]
        dsimp only; omega
      | some v =>
        dsimp only
        have := ihm (s.1 + 2 ^ (B - v.2), (s.2.1 + 1, true))
        dsimp only at this; omega

private theorem univScanRun_cnt_eq_of_lt {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ : ℕ) :
    ∀ (m r0 c0 : ℕ), (univScanRun M input S B Ncfg c₀ m (r0, (c0, true))).2.2 = true →
      (univScanRun M input S B Ncfg c₀ m (r0, (c0, true))).1 < 2 ^ B →
      (univScanRun M input S B Ncfg c₀ m (r0, (c0, true))).2.1 = c0 + m := by
  intro m; induction m with
  | zero => intro r0 c0 _ _; simp [univScanRun_zero]
  | succ m ihm =>
    intro r0 c0 hok hlt
    simp only [univScanRun_succ, univScanStep_eq] at hok hlt ⊢
    by_cases hge : 2 ^ B ≤ r0
    · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, hge, ↓reduceIte] at hlt; omega
    · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, hge, ↓reduceIte] at hok hlt ⊢
      cases hbr : univBranchLeaf M input S B Ncfg c₀ r0 with
      | none =>
        simp only [hbr] at hok
        rw [univScanStep_none_of M input S B Ncfg c₀ _ (by simp)] at hok
        simp at hok
      | some v =>
        simp only [hbr] at hok hlt ⊢
        have := ihm (r0 + 2 ^ (B - v.2)) (c0 + 1) hok hlt
        omega

private theorem univScanRun_r_step_ge {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ : ℕ) :
    ∀ (m r cnt : ℕ), (univScanRun M input S B Ncfg c₀ m (r, (cnt, true))).2.2 = true →
      (univScanRun M input S B Ncfg c₀ m (r, (cnt, true))).1 < 2 ^ B →
      r + m ≤ (univScanRun M input S B Ncfg c₀ m (r, (cnt, true))).1 := by
  intro m; induction m with
  | zero => intro r cnt _ _; simp [univScanRun_zero]
  | succ m ih =>
    intro r cnt hok hlt
    simp only [univScanRun_succ, univScanStep_eq] at hok hlt ⊢
    by_cases hge : 2 ^ B ≤ r
    · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, hge, ↓reduceIte] at hlt
      omega
    · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, hge, ↓reduceIte] at hok hlt ⊢
      cases hbr : univBranchLeaf M input S B Ncfg c₀ r with
      | none =>
        simp only [hbr] at hok
        rw [univScanStep_none_of M input S B Ncfg c₀ _ (by simp)] at hok
        simp at hok
      | some v =>
        simp only [hbr] at hok hlt ⊢
        have hrec := ih (r + 2 ^ (B - v.2)) (cnt + 1) hok hlt
        have hpos : 1 ≤ 2 ^ (B - v.2) := Nat.two_pow_pos _
        omega

private theorem univScanRun_ok_all_of_leafCount {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ deg : ℕ)
    (hcnt : univBlockLeafCount M input S B Ncfg c₀ = some deg) :
    ∀ m, (univScanRun M input S B Ncfg c₀ m (0, (0, true))).2.2 = true := by
  simp only [univBlockLeafCount_eq] at hcnt
  have hfin : (univScanRun M input S B Ncfg c₀ (2 ^ B + 1) (0, (0, true))).2.2 = true ∧
      2 ^ B ≤ (univScanRun M input S B Ncfg c₀ (2 ^ B + 1) (0, (0, true))).1 := by
    split_ifs at hcnt with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, le_of_eq hc.2.symm⟩
  intro m
  by_cases hm : m ≤ 2 ^ B + 1
  · exact univScanRun_ok_of_final M input S B Ncfg c₀ hfin.1 m hm
  · rw [show m = (2 ^ B + 1) + (m - (2 ^ B + 1)) by omega, univScanRun_add,
      univScanStep_none_of M input S B Ncfg c₀ _ (by simp [hfin.2])]
    exact hfin.1

private theorem univLeafStep_stationary {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B r : ℕ} {c : M.Config input}
    {detCnt uCnt m₁ m₂ : ℕ}
    (hsupp : SupportedIn S c)
    (hdet : detCnt < cfgCount (Fintype.card State) k input.length S) (hu : uCnt ≤ B)
    (hm₁ : (B - uCnt + 1) * cfgCount (Fintype.card State) k input.length S - detCnt ≤ m₁)
    (hle : m₁ ≤ m₂) :
    let Ncfg := cfgCount (Fintype.card State) k input.length S
    let s₁ := (univLeafStep M input S B Ncfg r)^[m₁]
      (encodeCfg M S c, (detCnt, (uCnt, (false, true))))
    let s₂ := (univLeafStep M input S B Ncfg r)^[m₂]
      (encodeCfg M S c, (detCnt, (uCnt, (false, true))))
    (if s₁.2.2.2.1 && s₁.2.2.2.2 then some (s₁.1, s₁.2.2.1) else none) =
      (if s₂.2.2.2.1 && s₂.2.2.2.2 then some (s₂.1, s₂.2.2.1) else none) := by
  dsimp only
  set Ncfg := cfgCount (Fintype.card State) k input.length S
  set s₁ := (univLeafStep M input S B Ncfg r)^[m₁]
    (encodeCfg M S c, (detCnt, (uCnt, (false, true))))
  set s₂ := (univLeafStep M input S B Ncfg r)^[m₂]
    (encodeCfg M S c, (detCnt, (uCnt, (false, true))))
  by_cases h1 : (s₁.2.2.2.1 && s₁.2.2.2.2) = true
  · have hfix : (!s₁.2.2.2.2 || s₁.2.2.2.1) = true := by
      simp only [Bool.and_eq_true] at h1; simp [h1.1]
    have hs_eq : s₂ = s₁ := by
      dsimp only [s₂]
      rw [show m₂ = (m₂ - m₁) + m₁ by omega, Function.iterate_add_apply]
      exact univLeafStep_fixed M input S B Ncfg r s₁ hfix (m₂ - m₁)
    rw [hs_eq]
  · by_cases h2 : (s₂.2.2.2.1 && s₂.2.2.2.2) = true
    · exfalso
      simp only [Bool.and_eq_true] at h2
      obtain ⟨cEnd, ps, alt1, pol1, _, hrun⟩ :=
        univBranchRun_of_univLeafStep M m₂ c detCnt uCnt 0 0 hsupp h2.1 h2.2
      obtain ⟨_, _, h3, h4⟩ := univLeafStep_of_univBranchRun M hrun hdet hu m₁ hm₁
      exact h1 (by simp only [s₁, Ncfg, h3, h4, Bool.and_self])
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

/-- Strong-induction backward assembly of a `ForallCompTree` over a dyadic interval
`[p * 2 ^ uRem, (p + 1) * 2 ^ uRem)` from an error-free `univScanRun`. -/
private theorem univBlock_backward_aux {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B c₀ : ℕ} :
    ∀ (W : ℕ) (uRem dRem : ℕ) {c : M.Config input} (uCnt p detCnt alt0 pol0 : ℕ),
      let Ncfg := cfgCount (Fintype.card State) k input.length S
      uRem * Ncfg + dRem = W →
      uCnt + uRem = B →
      detCnt + dRem + 1 = Ncfg →
      SupportedIn S c →
      pol0 < 3 →
      (p + 1) * 2 ^ uRem ≤ 2 ^ B →
      (∀ r, p * 2 ^ uRem ≤ r → r < (p + 1) * 2 ^ uRem →
        ∀ steps, (uRem + 1) * Ncfg - detCnt ≤ steps →
          let s := (univLeafStep M input S B Ncfg r)^[steps]
            (encodeCfg M S c, (detCnt, (uCnt, (false, true))))
          univBranchLeaf M input S B Ncfg c₀ r =
            if s.2.2.2.1 && s.2.2.2.2 then some (s.1, s.2.2.1) else none) →
      (∀ m, (univScanRun M input S B Ncfg c₀ m (p * 2 ^ uRem, (0, true))).2.2 = true) →
      ∃ (deg : ℕ), (∀ cnt, univScanRun M input S B Ncfg c₀ deg (p * 2 ^ uRem, (cnt, true)) =
          ((p + 1) * 2 ^ uRem, (cnt + deg, true))) ∧
        (∀ (fLeaf : ∀ (i : Fin deg),
            let r := (univScanRun M input S B Ncfg c₀ i.1 (p * 2 ^ uRem, (0, true))).1
            ∀ (c_i : M.Config input) (uEnd alt1 pol1 : ℕ) (ps_i : List Bool),
              UnivBranchRun M input S B Ncfg r c c_i detCnt uCnt uEnd ps_i alt0 pol0 alt1 pol1 →
              ForallCompTree M input c_i), ∃ T : ForallCompTree M input c,
            ((∀ i c_i uEnd alt1 pol1 ps_i hrun,
              (fLeaf i c_i uEnd alt1 pol1 ps_i hrun).workingSpace ≤ S) →
              T.workingSpace ≤ S) ∧
            T.collectFromUnivBlock.length = deg ∧
            (∀ (i : Fin deg) (c_i : M.Config input) (uEnd alt1 pol1 : ℕ) (ps_i : List Bool)
              (hrun : UnivBranchRun M input S B Ncfg
                (univScanRun M input S B Ncfg c₀ i.1 (p * 2 ^ uRem, (0, true))).1
                c c_i detCnt uCnt uEnd ps_i alt0 pol0 alt1 pol1), T.collectFromUnivBlock[i.1]? =
                some (fLeaf i c_i uEnd alt1 pol1 ps_i hrun).collectFromExistBlock) ∧
            ((∀ i c_i uEnd alt1 pol1 ps_i hrun,
              (fLeaf i c_i uEnd alt1 pol1 ps_i hrun).Accepting) → T.Accepting) ∧
            (∀ A, (∀ i c_i uEnd alt1 pol1 ps_i hrun,
              (fLeaf i c_i uEnd alt1 pol1 ps_i hrun).stackSize ≤ A) → T.stackSize ≤ A) ∧
            (∀ nE A, (∀ i c_i uEnd alt1 pol1 ps_i hrun,
              nE + (fLeaf i c_i uEnd alt1 pol1 ps_i hrun).nondeterminism ≤ A) →
              nE + T.nondeterminism ≤ A) ∧
            (∀ nU, (∀ i c_i uEnd alt1 pol1 ps_i hrun,
              nU + uEnd + (fLeaf i c_i uEnd alt1 pol1 ps_i hrun).conondeterminism ≤ B) →
              nU + uCnt + T.conondeterminism ≤ B) ∧
            (∀ Alt, (∀ i c_i uEnd alt1 pol1 ps_i hrun,
              alt1 + (fLeaf i c_i uEnd alt1 pol1 ps_i hrun).alternationAux
                (domPolToOption pol1) ≤ Alt) →
              alt0 + T.alternationAux (domPolToOption pol0) ≤ Alt)) := by
  intro W
  induction W using Nat.strong_induction_on with
  | ind W ih =>
    intro uRem dRem c uCnt p detCnt alt0 pol0 Ncfg hW huB hdN hsupp hpol0 hp hagree hok_all
    set lo := p * 2 ^ uRem
    set hi := (p + 1) * 2 ^ uRem
    have hlo_lt : lo < hi := by
      dsimp only [lo, hi]; have := Nat.two_pow_pos uRem; nlinarith
    have hltB : lo < 2 ^ B := lt_of_lt_of_le hlo_lt hp
    have hbr_lo_isSome : ∃ v, univBranchLeaf M input S B Ncfg c₀ lo = some v := by
      have h1 := hok_all 1
      simp only [univScanRun_zero, univScanRun_succ, univScanStep_eq, Bool.not_true, Bool.false_or,
        decide_eq_true_eq, show ¬ 2 ^ B ≤ lo by omega, ↓reduceIte] at h1
      cases hbr : univBranchLeaf M input S B Ncfg c₀ lo with
      | none => rw [hbr] at h1; simp at h1
      | some v => exact ⟨v, rfl⟩
    obtain ⟨v0, hv0⟩ := hbr_lo_isSome
    have hst0 : (uRem + 1) * Ncfg - detCnt ≤ (B + 1) * Ncfg := by
      have := Nat.mul_le_mul_right Ncfg (show uRem + 1 ≤ B + 1 by omega); omega
    have hagree_lo := hagree lo le_rfl hlo_lt ((B + 1) * Ncfg) hst0
    dsimp only at hagree_lo
    rw [hv0] at hagree_lo
    have hleaf_ok : ((univLeafStep M input S B Ncfg lo)^[(B + 1) * Ncfg]
        (encodeCfg M S c, (detCnt, (uCnt, (false, true))))).2.2.2.1 = true ∧
        ((univLeafStep M input S B Ncfg lo)^[(B + 1) * Ncfg]
        (encodeCfg M S c, (detCnt, (uCnt, (false, true))))).2.2.2.2 = true := by
      split_ifs at hagree_lo with hcond
      simp only [Bool.and_eq_true] at hcond; exact hcond
    cases hc : c.state with
    | none =>
      have hrun0 : UnivBranchRun M input S B Ncfg lo c c detCnt uCnt uCnt [] alt0 pol0 alt0 pol0 :=
        .stop_leaf c detCnt uCnt alt0 pol0 hsupp hc
      have hbr_eq : univBranchLeaf M input S B Ncfg c₀ lo = some (encodeCfg M S c, uCnt) := by
        obtain ⟨h1, h2, h3, h4⟩ := univLeafStep_of_univBranchRun M hrun0 (by omega) (by omega)
          ((B + 1) * Ncfg) (by rw [show B - uCnt = uRem by omega]; exact hst0)
        have ha := hagree lo le_rfl hlo_lt ((B + 1) * Ncfg) hst0
        dsimp only at ha; rw [h1, h2, h3, h4] at ha; simpa using ha
      refine ⟨1, fun cnt => ?_, fun fLeaf => ?_⟩
      · simp only [univScanRun_zero, univScanRun_succ, univScanStep_eq, Bool.not_true,
        Bool.false_or, decide_eq_true_eq,
          show ¬ 2 ^ B ≤ lo by omega, ↓reduceIte, hbr_eq, show B - uCnt = uRem by omega]
        congr 1; dsimp only [lo, hi]; ring
      · let T0 := fLeaf ⟨0, Nat.one_pos⟩ c uCnt alt0 pol0 [] hrun0
        have hcol0 : T0.collectFromUnivBlock = [T0.collectFromExistBlock] := by
          cases T0 with
          | leaf _ => rfl
          | det hq _ _ => rw [hc] at hq; cases hq
          | exist hq _ _ _ => rw [hc] at hq; cases hq
          | univ hq _ _ _ => rw [hc] at hq; cases hq
        refine ⟨T0, fun hall => hall ⟨0, Nat.one_pos⟩ c uCnt alt0 pol0 [] hrun0,
          by simp [hcol0], fun i c_i uEnd alt1 pol1 ps_i hrun => ?_,
          fun hall => hall ⟨0, Nat.one_pos⟩ c uCnt alt0 pol0 [] hrun0,
          fun A hall => hall ⟨0, Nat.one_pos⟩ c uCnt alt0 pol0 [] hrun0,
          fun nE A hall => hall ⟨0, Nat.one_pos⟩ c uCnt alt0 pol0 [] hrun0,
          fun nU hall => hall ⟨0, Nat.one_pos⟩ c uCnt alt0 pol0 [] hrun0,
          fun Alt hall => hall ⟨0, Nat.one_pos⟩ c uCnt alt0 pol0 [] hrun0⟩
        have hi0 : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
        subst hi0
        cases hrun with
        | stop_leaf => simp only [hcol0]; rfl
        | stop_exist _ _ _ _ _ _ _ hq _ => rw [hc] at hq; cases hq
        | step_det _ hq _ _ _ _ => rw [hc] at hq; cases hq
        | step_univ _ hq _ _ _ _ => rw [hc] at hq; cases hq
    | some st =>
      cases hmk : M.kind st with
      | exist =>
        have hrun0 : UnivBranchRun M input S B Ncfg lo c c detCnt uCnt uCnt []
            alt0 pol0 alt0 pol0 :=
          .stop_exist c st detCnt uCnt alt0 pol0 hsupp hc hmk
        have hbr_eq : univBranchLeaf M input S B Ncfg c₀ lo = some (encodeCfg M S c, uCnt) := by
          obtain ⟨h1, h2, h3, h4⟩ := univLeafStep_of_univBranchRun M hrun0 (by omega) (by omega)
            ((B + 1) * Ncfg) (by rw [show B - uCnt = uRem by omega]; exact hst0)
          have ha := hagree lo le_rfl hlo_lt ((B + 1) * Ncfg) hst0
          dsimp only at ha; rw [h1, h2, h3, h4] at ha; simpa using ha
        refine ⟨1, fun cnt => ?_, fun fLeaf => ?_⟩
        · simp only [univScanRun_zero, univScanRun_succ, univScanStep_eq, Bool.not_true,
          Bool.false_or, decide_eq_true_eq,
            show ¬ 2 ^ B ≤ lo by omega, ↓reduceIte, hbr_eq, show B - uCnt = uRem by omega]
          congr 1; dsimp only [lo, hi]; ring
        · let T0 := fLeaf ⟨0, Nat.one_pos⟩ c uCnt alt0 pol0 [] hrun0
          have hcol0 : T0.collectFromUnivBlock = [T0.collectFromExistBlock] := by
            cases T0 with
            | leaf h => rw [hc] at h; cases h
            | det hq hk _ =>
              rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
            | exist _ _ _ _ => rfl
            | univ hq hk _ _ =>
              rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
          refine ⟨T0, fun hall => hall ⟨0, Nat.one_pos⟩ c uCnt alt0 pol0 [] hrun0,
            by simp [hcol0], fun i c_i uEnd alt1 pol1 ps_i hrun => ?_,
            fun hall => hall ⟨0, Nat.one_pos⟩ c uCnt alt0 pol0 [] hrun0,
            fun A hall => hall ⟨0, Nat.one_pos⟩ c uCnt alt0 pol0 [] hrun0,
            fun nE A hall => hall ⟨0, Nat.one_pos⟩ c uCnt alt0 pol0 [] hrun0,
            fun nU hall => hall ⟨0, Nat.one_pos⟩ c uCnt alt0 pol0 [] hrun0,
            fun Alt hall => hall ⟨0, Nat.one_pos⟩ c uCnt alt0 pol0 [] hrun0⟩
          have hi0 : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
          subst hi0
          cases hrun with
          | stop_leaf _ _ _ _ _ _ h => rw [hc] at h; cases h
          | stop_exist => simp only [hcol0]; rfl
          | step_det _ hq hk _ _ _ =>
            rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
          | step_univ _ hq hk _ _ _ =>
            rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
      | det =>
        obtain ⟨_, _, _, _, _, hrun_lo⟩ := univBranchRun_of_univLeafStep M ((B + 1) * Ncfg) c detCnt
          uCnt alt0 pol0 hsupp hleaf_ok.1 hleaf_ok.2
        have hdet_sp : detCnt + 1 < Ncfg ∧ AROSM.cfgSpace (M.stepDet st c) ≤ S := by
          generalize ((univLeafStep M input S B Ncfg lo)^[(B + 1) * Ncfg]
            (encodeCfg M S c, (detCnt, (uCnt, (false, true))))).2.2.1 = uEnd_lo at hrun_lo
          cases hrun_lo with
          | stop_leaf _ _ _ _ _ _ h => rw [hc] at h; cases h
          | stop_exist _ _ _ _ _ _ _ hq hk =>
            rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
          | step_det _ hq _ hd hsp _ =>
            rw [hc] at hq; cases Option.some.inj hq; exact ⟨hd, hsp⟩
          | step_univ _ hq hk _ _ _ =>
            rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
        have hkd : compactStateKind M (encodeCfg M S c) = 1 := by
          simp only [compactStateKind_encodeCfg, hc, hmk]
        have hcs := compactStep_encodeCfg_det M hsupp hc hmk false
        simp only [hdet_sp.2, ↓reduceIte] at hcs
        have hagree' : ∀ r, lo ≤ r → r < hi →
            ∀ steps, (uRem + 1) * Ncfg - (detCnt + 1) ≤ steps →
              let s := (univLeafStep M input S B Ncfg r)^[steps]
                (encodeCfg M S (M.stepDet st c), (detCnt + 1, (uCnt, (false, true))))
              univBranchLeaf M input S B Ncfg c₀ r =
                if s.2.2.2.1 && s.2.2.2.2 then some (s.1, s.2.2.1) else none := by
          intro r hlo hhi steps hst
          have h1 := hagree r hlo hhi (steps + 1) (by omega)
          dsimp only at h1 ⊢; rw [Function.iterate_succ_apply] at h1
          have hstep1 : univLeafStep M input S B Ncfg r
              (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
              (encodeCfg M S (M.stepDet st c), (detCnt + 1, (uCnt, (false, true)))) := by
            simp only [univLeafStep_eq]; simp [hkd, hdet_sp.1, hcs]
          rw [hstep1] at h1; exact h1
        have hdRem_pos : 1 ≤ dRem := by omega
        obtain ⟨deg, hscan, hbuild⟩ := ih (W - 1) (by omega) uRem (dRem - 1)
          (c := M.stepDet st c) uCnt p (detCnt + 1) alt0 pol0
          (by dsimp only [Ncfg] at hW ⊢; omega) huB (by omega)
          (hsupp.step_of_cfgSpace_le _ hdet_sp.2) hpol0 hp hagree' hok_all
        refine ⟨deg, hscan, fun fLeaf => ?_⟩
        obtain ⟨ch, hw_ch, hlen_ch, hcol_ch, hacc_ch, hst_ch, hnd_ch, hco_ch, halt_ch⟩ :=
          hbuild fun i c_i uEnd alt1 pol1 ps_i hrun =>
            fLeaf i c_i uEnd alt1 pol1 _ (.step_det hsupp hc hmk hdet_sp.1 hdet_sp.2 hrun)
        refine ⟨.det hc hmk ch,
          fun hall => max_le hsupp.cfgSpace_le (hw_ch fun i c_i uEnd alt1 pol1 ps_i hrun =>
            hall i c_i uEnd alt1 pol1 _ (.step_det hsupp hc hmk hdet_sp.1 hdet_sp.2 hrun)),
          by simpa [ForallCompTree.collectFromUnivBlock_leaf,
            ForallCompTree.collectFromUnivBlock_det, ForallCompTree.collectFromUnivBlock_exist,
            ForallCompTree.collectFromUnivBlock_univ] using hlen_ch,
          fun i c_i uEnd alt1 pol1 ps_i hrun => ?_,
          fun hall => hacc_ch fun i c_i uEnd alt1 pol1 ps_i hrun =>
            hall i c_i uEnd alt1 pol1 _ (.step_det hsupp hc hmk hdet_sp.1 hdet_sp.2 hrun),
          fun A hall => by
            have hch := hst_ch A fun i c_i uEnd alt1 pol1 ps_i hrun =>
              hall i c_i uEnd alt1 pol1 _ (.step_det hsupp hc hmk hdet_sp.1 hdet_sp.2 hrun)
            have hle_out : c.output.length ≤ ch.stackSize := by
              have h1 : (M.stepDet st c).output.length ≤ ch.stackSize := by
                cases ch <;> simp [ForallCompTree.stackSize_leaf, ForallCompTree.stackSize_det,
                  ForallCompTree.stackSize_exist, ForallCompTree.stackSize_univ]
              have h2 : c.output.length ≤ (M.stepDet st c).output.length := by
                simp [AROSM.stepDet_eq, Action.apply_output]
              exact h2.trans h1
            exact max_le (hle_out.trans hch) hch, fun nE A hall => by
            simpa [ForallCompTree.nondeterminism_leaf, ForallCompTree.nondeterminism_det,
              ForallCompTree.nondeterminism_exist,
              ForallCompTree.nondeterminism_univ] using hnd_ch nE A
              fun i c_i uEnd alt1 pol1 ps_i hrun =>
                hall i c_i uEnd alt1 pol1 _ (.step_det hsupp hc hmk hdet_sp.1 hdet_sp.2 hrun),
          fun nU hall => by
            simpa [ForallCompTree.conondeterminism_leaf, ForallCompTree.conondeterminism_det,
              ForallCompTree.conondeterminism_exist,
              ForallCompTree.conondeterminism_univ] using hco_ch nU
              fun i c_i uEnd alt1 pol1 ps_i hrun =>
                hall i c_i uEnd alt1 pol1 _ (.step_det hsupp hc hmk hdet_sp.1 hdet_sp.2 hrun),
          fun Alt hall => by
            simpa [ForallCompTree.alternationAux_leaf, ForallCompTree.alternationAux_det,
              ForallCompTree.alternationAux_exist,
              ForallCompTree.alternationAux_univ] using halt_ch Alt
              fun i c_i uEnd alt1 pol1 ps_i hrun =>
                hall i c_i uEnd alt1 pol1 _ (.step_det hsupp hc hmk hdet_sp.1 hdet_sp.2 hrun)⟩
        cases hrun with
        | stop_leaf _ _ _ _ _ _ h => rw [hc] at h; cases h
        | stop_exist _ _ _ _ _ _ _ hq hk =>
          rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
        | step_univ _ hq hk _ _ _ =>
          rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
        | step_det _ hq _ _ _ hrest =>
          rw [hc] at hq; cases Option.some.inj hq
          simpa [ForallCompTree.collectFromUnivBlock_leaf, ForallCompTree.collectFromUnivBlock_det,
            ForallCompTree.collectFromUnivBlock_exist,
            ForallCompTree.collectFromUnivBlock_univ] using hcol_ch i c_i uEnd alt1 pol1 _ hrest
      | univ =>
        obtain ⟨_, _, _, _, _, hrun_lo⟩ := univBranchRun_of_univLeafStep M ((B + 1) * Ncfg) c detCnt
          uCnt alt0 pol0 hsupp hleaf_ok.1 hleaf_ok.2
        have hu_lt : uCnt < B := by
          generalize ((univLeafStep M input S B Ncfg lo)^[(B + 1) * Ncfg]
            (encodeCfg M S c, (detCnt, (uCnt, (false, true))))).2.2.1 = uEnd_lo at hrun_lo
          cases hrun_lo with
          | stop_leaf _ _ _ _ _ _ h => rw [hc] at h; cases h
          | stop_exist _ _ _ _ _ _ _ hq hk =>
            rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
          | step_det _ hq hk _ _ _ =>
            rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
          | step_univ _ _ _ hu _ _ => exact hu
        have huRem_pos : 1 ≤ uRem := by omega
        set uRem' := uRem - 1
        have huRem_eq : uRem = uRem' + 1 := by omega
        have hlo_eq : 2 * p * 2 ^ uRem' = lo := by dsimp only [lo]; rw [huRem_eq, pow_succ]; ring
        have hmid_eq : (2 * p + 1) * 2 ^ uRem' = lo + 2 ^ uRem' := by
          dsimp only [lo]; rw [huRem_eq, pow_succ]; ring
        have hhi_eq : (2 * p + 2) * 2 ^ uRem' = hi := by
          dsimp only [hi]; rw [huRem_eq, pow_succ]; ring
        have hlo_le_mid : lo ≤ (2 * p + 1) * 2 ^ uRem' := by
          rw [hmid_eq]; exact Nat.le_add_right _ _
        have hmid_lt_hi' : (2 * p + 1) * 2 ^ uRem' < hi := by
          have := Nat.two_pow_pos uRem'
          have : (2 * p + 2) * 2 ^ uRem' = (2 * p + 1) * 2 ^ uRem' + 2 ^ uRem' := by ring
          omega
        have hp_l : (2 * p + 1) * 2 ^ uRem' ≤ 2 ^ B := by
          have : (2 * p + 1) * 2 ^ uRem' ≤ (2 * p + 2) * 2 ^ uRem' :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hp_r : (2 * p + 1 + 1) * 2 ^ uRem' ≤ 2 ^ B := by
          rw [show 2 * p + 1 + 1 = 2 * p + 2 by omega, hhi_eq]; exact hp
        have hbit_lo : ((lo / 2 ^ (B - 1 - uCnt)) % 2 == 1) = false := by
          rw [show B - 1 - uCnt = uRem' by omega, dyadic_bit_left (q := p) (by rw [← huRem_eq])
              (by rw [← huRem_eq]; have := Nat.two_pow_pos uRem'; omega)]
          rfl
        have hsp_l : AROSM.cfgSpace (M.stepBranch st false c) ≤ S := by
          generalize ((univLeafStep M input S B Ncfg lo)^[(B + 1) * Ncfg]
            (encodeCfg M S c, (detCnt, (uCnt, (false, true))))).2.2.1 = uEnd_lo at hrun_lo
          cases hrun_lo with
          | stop_leaf _ _ _ _ _ _ h => rw [hc] at h; cases h
          | stop_exist _ _ _ _ _ _ _ hq hk =>
            rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
          | step_det _ hq hk _ _ _ =>
            rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
          | step_univ _ hq _ _ hsp _ =>
            rw [hc] at hq; cases Option.some.inj hq; rw [hbit_lo] at hsp; exact hsp
        have hkd : compactStateKind M (encodeCfg M S c) = 3 := by
          simp only [compactStateKind_encodeCfg, hc, hmk]
        have hcs_l := compactStep_encodeCfg_branch M hsupp hc (Or.inr hmk) false
        simp only [hsp_l, ↓reduceIte] at hcs_l
        have hagree_l : ∀ r, (2 * p) * 2 ^ uRem' ≤ r → r < (2 * p + 1) * 2 ^ uRem' →
            ∀ steps, (uRem' + 1) * Ncfg - 0 ≤ steps →
              let s := (univLeafStep M input S B Ncfg r)^[steps]
                (encodeCfg M S (M.stepBranch st false c), (0, (uCnt + 1, (false, true))))
              univBranchLeaf M input S B Ncfg c₀ r =
                if s.2.2.2.1 && s.2.2.2.2 then some (s.1, s.2.2.1) else none := by
          intro r hlo hhi steps hst
          have hsteps1 : (uRem + 1) * Ncfg - detCnt ≤ steps + Ncfg + 1 := by
            have hrew : (uRem + 1) * Ncfg = (uRem' + 1) * Ncfg + Ncfg := by
              rw [huRem_eq, Nat.add_mul, one_mul]
            dsimp only [Ncfg] at hrew hst ⊢; omega
          have h1 := hagree r (by rw [← hlo_eq]; exact hlo) (lt_trans hhi hmid_lt_hi')
            (steps + Ncfg + 1) hsteps1
          dsimp only at h1 ⊢; rw [Function.iterate_succ_apply] at h1
          have hbit : (r / 2 ^ (B - 1 - uCnt)) % 2 = 0 := by
            rw [show B - 1 - uCnt = uRem' by omega]
            exact dyadic_bit_left (q := p)
              (by rw [← huRem_eq]; change lo ≤ r; rw [← hlo_eq]; exact hlo)
              (by rw [← huRem_eq]; change r < lo + 2 ^ uRem'; rw [← hmid_eq]; exact hhi)
          have hstep1 : univLeafStep M input S B Ncfg r
              (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
              (encodeCfg M S (M.stepBranch st false c), (0, (uCnt + 1, (false, true)))) := by
            simp only [univLeafStep_eq]; simp [hkd, hu_lt, hbit, hcs_l]
          rw [hstep1] at h1
          have hstat := univLeafStep_stationary M (B := B) (r := r) (detCnt := 0) (uCnt := uCnt + 1)
            (m₁ := steps) (m₂ := steps + Ncfg) (hsupp.step_of_cfgSpace_le _ hsp_l)
            (cfgCount_pos _ _ _ _) (by omega)
            (by rw [show B - (uCnt + 1) = uRem' by omega]; exact hst) (Nat.le_add_right _ _)
          dsimp only at hstat
          exact h1.trans hstat.symm
        set alt' := alt0 + if pol0 = 2 then 0 else 1
        have hW_sub : uRem' * Ncfg + (Ncfg - 1) < W := by
          have hrew : uRem * Ncfg = uRem' * Ncfg + Ncfg := by
            rw [huRem_eq, Nat.add_mul, one_mul]
          have hN := cfgCount_pos (Fintype.card State) k input.length S
          dsimp only [Ncfg] at hrew hW ⊢; omega
        obtain ⟨deg_l, hscan_l, hbuild_l⟩ := ih (uRem' * Ncfg + (Ncfg - 1)) hW_sub uRem' (Ncfg - 1)
          (c := M.stepBranch st false c) (uCnt + 1) (2 * p) 0 alt' 2 rfl (by omega)
          (by have := cfgCount_pos (Fintype.card State) k input.length S; omega)
          (hsupp.step_of_cfgSpace_le _ hsp_l) (by omega) hp_l hagree_l
          (fun m => by rw [hlo_eq]; exact hok_all m)
        have hok_r : ∀ m, (univScanRun M input S B Ncfg c₀ m
            ((2 * p + 1) * 2 ^ uRem', (0, true))).2.2 = true := by
          intro m
          have h1 := hok_all (deg_l + m)
          rw [univScanRun_add, ← hlo_eq, hscan_l 0] at h1
          have h2 := (univScanRun_snd_add M input S B Ncfg c₀ m ((2 * p + 1) * 2 ^ uRem')
            (0 + deg_l) 0 true).2.1
          rw [← h2]; exact h1
        set mid := (2 * p + 1) * 2 ^ uRem'
        have hmid_lt_hi : mid < hi := hmid_lt_hi'
        have hmid_ltB : mid < 2 ^ B := lt_of_lt_of_le hmid_lt_hi hp
        have hbr_mid_isSome : ∃ v, univBranchLeaf M input S B Ncfg c₀ mid = some v := by
          have h1 := hok_r 1
          simp only [univScanRun_zero, univScanRun_succ, univScanStep_eq, Bool.not_true,
            Bool.false_or, decide_eq_true_eq, show ¬ 2 ^ B ≤ mid by omega, ↓reduceIte] at h1
          cases hbr : univBranchLeaf M input S B Ncfg c₀ mid with
          | none => rw [hbr] at h1; simp at h1
          | some v => exact ⟨v, rfl⟩
        obtain ⟨vm, hvm⟩ := hbr_mid_isSome
        have hagree_mid := hagree mid hlo_le_mid hmid_lt_hi ((B + 1) * Ncfg) hst0
        dsimp only at hagree_mid; rw [hvm] at hagree_mid
        have hmid_ok : ((univLeafStep M input S B Ncfg mid)^[(B + 1) * Ncfg]
            (encodeCfg M S c, (detCnt, (uCnt, (false, true))))).2.2.2.1 = true ∧
            ((univLeafStep M input S B Ncfg mid)^[(B + 1) * Ncfg]
            (encodeCfg M S c, (detCnt, (uCnt, (false, true))))).2.2.2.2 = true := by
          split_ifs at hagree_mid with hcond
          simp only [Bool.and_eq_true] at hcond; exact hcond
        obtain ⟨_, _, _, _, _, hrun_mid⟩ :=
          univBranchRun_of_univLeafStep M ((B + 1) * Ncfg) c detCnt
          uCnt alt0 pol0 hsupp hmid_ok.1 hmid_ok.2
        have hbit_mid : ((mid / 2 ^ (B - 1 - uCnt)) % 2 == 1) = true := by
          rw [show B - 1 - uCnt = uRem' by omega, dyadic_bit_right (q := p)
              (by rw [← huRem_eq]; change lo + 2 ^ uRem' ≤ mid; rw [← hmid_eq])
              (by rw [← huRem_eq]; exact hmid_lt_hi)]
          rfl
        have hsp_r : AROSM.cfgSpace (M.stepBranch st true c) ≤ S := by
          generalize ((univLeafStep M input S B Ncfg mid)^[(B + 1) * Ncfg]
            (encodeCfg M S c, (detCnt, (uCnt, (false, true))))).2.2.1 = uEnd_mid at hrun_mid
          cases hrun_mid with
          | stop_leaf _ _ _ _ _ _ h => rw [hc] at h; cases h
          | stop_exist _ _ _ _ _ _ _ hq hk =>
            rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
          | step_det _ hq hk _ _ _ =>
            rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
          | step_univ _ hq _ _ hsp _ =>
            rw [hc] at hq; cases Option.some.inj hq; rw [hbit_mid] at hsp; exact hsp
        have hcs_r := compactStep_encodeCfg_branch M hsupp hc (Or.inr hmk) true
        simp only [hsp_r, ↓reduceIte] at hcs_r
        have hagree_r : ∀ r, (2 * p + 1) * 2 ^ uRem' ≤ r → r < (2 * p + 1 + 1) * 2 ^ uRem' →
            ∀ steps, (uRem' + 1) * Ncfg - 0 ≤ steps →
              let s := (univLeafStep M input S B Ncfg r)^[steps]
                (encodeCfg M S (M.stepBranch st true c), (0, (uCnt + 1, (false, true))))
              univBranchLeaf M input S B Ncfg c₀ r =
                if s.2.2.2.1 && s.2.2.2.2 then some (s.1, s.2.2.1) else none := by
          intro r hlo hhi steps hst
          have hsteps1 : (uRem + 1) * Ncfg - detCnt ≤ steps + Ncfg + 1 := by
            have hrew : (uRem + 1) * Ncfg = (uRem' + 1) * Ncfg + Ncfg := by
              rw [huRem_eq, Nat.add_mul, one_mul]
            dsimp only [Ncfg] at hrew hst ⊢; omega
          have hhi' : r < hi := by
            rw [← hhi_eq]; simpa [show 2 * p + 1 + 1 = 2 * p + 2 by omega] using hhi
          have h1 := hagree r (hlo_le_mid.trans hlo) hhi' (steps + Ncfg + 1) hsteps1
          dsimp only at h1 ⊢; rw [Function.iterate_succ_apply] at h1
          have hbit : (r / 2 ^ (B - 1 - uCnt)) % 2 = 1 := by
            rw [show B - 1 - uCnt = uRem' by omega]
            exact dyadic_bit_right (q := p)
              (by rw [← huRem_eq]; change lo + 2 ^ uRem' ≤ r; rw [← hmid_eq]; exact hlo)
              (by rw [← huRem_eq]; exact hhi')
          have hstep1 : univLeafStep M input S B Ncfg r
              (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
              (encodeCfg M S (M.stepBranch st true c), (0, (uCnt + 1, (false, true)))) := by
            simp only [univLeafStep_eq]; simp [hkd, hu_lt, hbit, hcs_r]
          rw [hstep1] at h1
          have hstat := univLeafStep_stationary M (B := B) (r := r) (detCnt := 0) (uCnt := uCnt + 1)
            (m₁ := steps) (m₂ := steps + Ncfg) (hsupp.step_of_cfgSpace_le _ hsp_r)
            (cfgCount_pos _ _ _ _) (by omega)
            (by rw [show B - (uCnt + 1) = uRem' by omega]; exact hst) (Nat.le_add_right _ _)
          dsimp only at hstat
          exact h1.trans hstat.symm
        obtain ⟨deg_r, hscan_r, hbuild_r⟩ := ih (uRem' * Ncfg + (Ncfg - 1)) hW_sub uRem' (Ncfg - 1)
          (c := M.stepBranch st true c) (uCnt + 1) (2 * p + 1) 0 alt' 2 rfl (by omega)
          (by have := cfgCount_pos (Fintype.card State) k input.length S; omega)
          (hsupp.step_of_cfgSpace_le _ hsp_r) (by omega) hp_r hagree_r hok_r
        refine ⟨deg_l + deg_r, fun cnt => ?_, fun fLeaf => ?_⟩
        · rw [univScanRun_add, ← hlo_eq, hscan_l cnt, hscan_r (cnt + deg_l),
            show 2 * p + 1 + 1 = 2 * p + 2 by omega, hhi_eq, Nat.add_assoc]
        · have hr_l_range (i : Fin deg_l) :
              lo ≤ (univScanRun M input S B Ncfg c₀ i.1 (2 * p * 2 ^ uRem', (0, true))).1 ∧
              (univScanRun M input S B Ncfg c₀ i.1 (2 * p * 2 ^ uRem', (0, true))).1 < mid := by
            have hge1 := univScanRun_r_mono M input S B Ncfg c₀ i.1 (2 * p * 2 ^ uRem') 0
              (by rw [hlo_eq]; exact hok_all i.1)
            have hrem : deg_l = i.1 + (deg_l - i.1) := by omega
            have hsplit := hscan_l 0
            rw [hrem, univScanRun_add] at hsplit
            have hri_ok : (univScanRun M input S B Ncfg c₀ i.1
                (2 * p * 2 ^ uRem', (0, true))).2.2 = true := by
              rw [hlo_eq]; exact hok_all i.1
            rcases hri_eq : univScanRun M input S B Ncfg c₀ i.1 (2 * p * 2 ^ uRem', (0, true))
              with ⟨ri1, ri2, ri3⟩
            rw [hri_eq] at hge1 hsplit hri_ok
            dsimp only at hge1 hri_ok ⊢
            subst hri_ok
            have hlt_mid : ri1 < mid := by
              by_contra hge_m
              have hge_m' : mid ≤ ri1 := by omega
              have hfin_ge := univScanRun_r_mono M input S B Ncfg c₀ (deg_l - i.1) ri1 ri2
                (by rw [hsplit])
              rw [hsplit] at hfin_ge; dsimp only at hfin_ge
              have hge_eq : ri1 = mid := by omega
              obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : deg_l - i.1 ≠ 0)
              rw [hk', univScanRun_succ, univScanStep_eq] at hsplit
              have hnot : ¬ (!true || decide (2 ^ B ≤ ri1)) = true := by
                simp [show ¬ 2 ^ B ≤ ri1 by omega]
              rw [ite_eq_right_iff.mpr fun h => absurd h hnot] at hsplit
              cases hbr : univBranchLeaf M input S B
                  (cfgCount (Fintype.card State) k input.length S) c₀ ri1 with
              | none =>
                rw [hbr] at hsplit; dsimp only at hsplit
                rw [univScanStep_none_of M input S B
                  (cfgCount (Fintype.card State) k input.length S) c₀ _
                  (by simp)] at hsplit
                have := congrArg (fun x => x.2.2) hsplit; simp at this
              | some v =>
                rw [hbr] at hsplit; dsimp only at hsplit
                have hge2 := univScanRun_r_mono M input S B
                  (cfgCount (Fintype.card State) k input.length S) c₀ k'
                  (ri1 + 2 ^ (B - v.2)) (ri2 + 1) (by rw [hsplit])
                rw [hsplit] at hge2; dsimp only at hge2
                have hpos : 1 ≤ 2 ^ (B - v.2) := Nat.two_pow_pos _
                omega
            exact ⟨by rw [← hlo_eq]; exact hge1, hlt_mid⟩
          have hr_r_eq (j : Fin deg_r) :
              (univScanRun M input S B Ncfg c₀ (deg_l + j.1) (lo, (0, true))).1 =
              (univScanRun M input S B Ncfg c₀ j.1 (mid, (0, true))).1 := by
            rw [univScanRun_add, ← hlo_eq, hscan_l 0]
            exact (univScanRun_snd_add M input S B Ncfg c₀ j.1 mid (0 + deg_l) 0 true).1
          have hr_r_range (j : Fin deg_r) :
              mid ≤ (univScanRun M input S B Ncfg c₀ j.1 (mid, (0, true))).1 ∧
              (univScanRun M input S B Ncfg c₀ j.1 (mid, (0, true))).1 < hi := by
            have hge1 := univScanRun_r_mono M input S B Ncfg c₀ j.1 mid 0 (hok_r j.1)
            have hrem : deg_r = j.1 + (deg_r - j.1) := by omega
            have hsplit := hscan_r 0
            rw [hrem, univScanRun_add] at hsplit
            have hrj_ok : (univScanRun M input S B Ncfg c₀ j.1 (mid, (0, true))).2.2 = true :=
              hok_r j.1
            rcases hrj_eq : univScanRun M input S B Ncfg c₀ j.1 (mid, (0, true))
              with ⟨rj1, rj2, rj3⟩
            rw [hrj_eq] at hge1 hsplit hrj_ok
            dsimp only at hge1 hrj_ok ⊢
            subst hrj_ok
            have hlt_hi : rj1 < hi := by
              by_contra hge_h
              have hge_h' : hi ≤ rj1 := by omega
              have hfin_ge := univScanRun_r_mono M input S B Ncfg c₀ (deg_r - j.1) rj1 rj2
                (by rw [hsplit])
              rw [hsplit] at hfin_ge; dsimp only at hfin_ge
              rw [show 2 * p + 1 + 1 = 2 * p + 2 by omega, hhi_eq] at hfin_ge
              have hge_eq : rj1 = hi := by omega
              obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : deg_r - j.1 ≠ 0)
              have hcnt_j := univScanRun_cnt_le M input S B Ncfg c₀ j.1 (mid, (0, true))
              rw [hrj_eq] at hcnt_j; dsimp only at hcnt_j
              by_cases h2B : 2 ^ B ≤ rj1
              · rw [univScanStep_none_of M input S B Ncfg c₀ _ (by simp [h2B])]
                  at hsplit
                have hcnt_eq := congrArg (fun x => x.2.1) hsplit; dsimp only at hcnt_eq; omega
              · rw [hk', univScanRun_succ, univScanStep_eq] at hsplit
                have hnot : ¬ (!true || decide (2 ^ B ≤ rj1)) = true := by simp [h2B]
                rw [ite_eq_right_iff.mpr fun h => absurd h hnot] at hsplit
                cases hbr : univBranchLeaf M input S B
                    (cfgCount (Fintype.card State) k input.length S) c₀ rj1 with
                | none =>
                  rw [hbr] at hsplit; dsimp only at hsplit
                  rw [univScanStep_none_of M input S B
                    (cfgCount (Fintype.card State) k input.length S) c₀ _
                    (by simp)] at hsplit
                  have := congrArg (fun x => x.2.2) hsplit; simp at this
                | some v =>
                  rw [hbr] at hsplit; dsimp only at hsplit
                  have hge2 := univScanRun_r_mono M input S B
                    (cfgCount (Fintype.card State) k input.length S) c₀ k'
                    (rj1 + 2 ^ (B - v.2)) (rj2 + 1) (by rw [hsplit])
                  rw [hsplit] at hge2; dsimp only at hge2
                  rw [show 2 * p + 1 + 1 = 2 * p + 2 by omega, hhi_eq] at hge2
                  have hpos : 1 ≤ 2 ^ (B - v.2) := Nat.two_pow_pos _
                  omega
            exact ⟨hge1, hlt_hi⟩
          have lift_l (i : Fin deg_l) {c_i : M.Config input} {uEnd alt1 pol1 : ℕ}
              {ps_i : List Bool}
              (hrun : UnivBranchRun M input S B Ncfg
                (univScanRun M input S B Ncfg c₀ i.1 (2 * p * 2 ^ uRem', (0, true))).1
                (M.stepBranch st false c) c_i 0 (uCnt + 1) uEnd ps_i alt' 2 alt1 pol1) :
              UnivBranchRun M input S B Ncfg
                (univScanRun M input S B Ncfg c₀ i.1 (lo, (0, true))).1
                c c_i detCnt uCnt uEnd
                ((M.trBranch st false c.inputSymbol c.workTapeSymbols).output.toList ++ ps_i)
                alt0 pol0 alt1 pol1 := by
            have hr := hr_l_range i
            have hbit : (((univScanRun M input S B Ncfg c₀ i.1 (2 * p * 2 ^ uRem', (0, true))).1 /
                2 ^ (B - 1 - uCnt)) % 2 == 1) = false := by
              rw [show B - 1 - uCnt = uRem' by omega,
                dyadic_bit_left (q := p) (by rw [← huRem_eq]; exact hr.1)
                  (by rw [← huRem_eq]; change _ < lo + 2 ^ uRem'; rw [← hmid_eq]; exact hr.2)]
              rfl
            have hsp' : AROSM.cfgSpace (M.stepBranch st (((univScanRun M input S B Ncfg c₀ i.1
                (2 * p * 2 ^ uRem', (0, true))).1 / 2 ^ (B - 1 - uCnt)) % 2 == 1) c) ≤ S := by
              rw [hbit]; exact hsp_l
            have hrun' : UnivBranchRun M input S B Ncfg
                (univScanRun M input S B Ncfg c₀ i.1 (2 * p * 2 ^ uRem', (0, true))).1
                (M.stepBranch st (((univScanRun M input S B Ncfg c₀ i.1
                  (2 * p * 2 ^ uRem', (0, true))).1 / 2 ^ (B - 1 - uCnt)) % 2 == 1) c)
                c_i 0 (uCnt + 1) uEnd ps_i alt' 2 alt1 pol1 := by rw [hbit]; exact hrun
            have hres := UnivBranchRun.step_univ (detCnt := detCnt) hsupp hc hmk hu_lt hsp' hrun'
            rw [hbit] at hres
            simpa [hlo_eq] using hres
          have lift_r (j : Fin deg_r) {c_i : M.Config input} {uEnd alt1 pol1 : ℕ}
              {ps_i : List Bool}
              (hrun : UnivBranchRun M input S B Ncfg
                (univScanRun M input S B Ncfg c₀ j.1 (mid, (0, true))).1
                (M.stepBranch st true c) c_i 0 (uCnt + 1) uEnd ps_i alt' 2 alt1 pol1) :
              UnivBranchRun M input S B Ncfg
                (univScanRun M input S B Ncfg c₀ (deg_l + j.1) (lo, (0, true))).1
                c c_i detCnt uCnt uEnd
                ((M.trBranch st true c.inputSymbol c.workTapeSymbols).output.toList ++ ps_i)
                alt0 pol0 alt1 pol1 := by
            have hr := hr_r_range j
            have hbit : (((univScanRun M input S B Ncfg c₀ j.1 (mid, (0, true))).1 /
                2 ^ (B - 1 - uCnt)) % 2 == 1) = true := by
              rw [show B - 1 - uCnt = uRem' by omega, dyadic_bit_right (q := p)
                  (by rw [← huRem_eq]; change lo + 2 ^ uRem' ≤ _; rw [← hmid_eq]; exact hr.1)
                  (by rw [← huRem_eq]; exact hr.2)]
              rfl
            have hsp' : AROSM.cfgSpace (M.stepBranch st (((univScanRun M input S B Ncfg c₀ j.1
                (mid, (0, true))).1 / 2 ^ (B - 1 - uCnt)) % 2 == 1) c) ≤ S := by
              rw [hbit]; exact hsp_r
            have hrun' : UnivBranchRun M input S B Ncfg
                (univScanRun M input S B Ncfg c₀ j.1 (mid, (0, true))).1
                (M.stepBranch st (((univScanRun M input S B Ncfg c₀ j.1
                  (mid, (0, true))).1 / 2 ^ (B - 1 - uCnt)) % 2 == 1) c)
                c_i 0 (uCnt + 1) uEnd ps_i alt' 2 alt1 pol1 := by rw [hbit]; exact hrun
            have hres := UnivBranchRun.step_univ (detCnt := detCnt) hsupp hc hmk hu_lt hsp' hrun'
            rw [hbit] at hres
            simpa [hr_r_eq j] using hres
          obtain ⟨Tl, hwl, hlen_l, hcol_l, hacc_l, hst_l, hnd_l, hco_l, halt_l⟩ :=
            hbuild_l fun i c_i uEnd alt1 pol1 ps_i hrun =>
              fLeaf ⟨i.1, by omega⟩ c_i uEnd alt1 pol1 _ (lift_l i hrun)
          obtain ⟨Tr, hwr, hlen_r, hcol_r, hacc_r, hst_r, hnd_r, hco_r, halt_r⟩ :=
            hbuild_r fun j c_i uEnd alt1 pol1 ps_i hrun =>
              fLeaf ⟨deg_l + j.1, by omega⟩ c_i uEnd alt1 pol1 _ (lift_r j hrun)
          have hpol_eq : (if domPolToOption pol0 = some true then 0 else 1) =
              (if pol0 = 2 then 0 else 1) := by
            interval_cases pol0 <;> rfl
          refine ⟨.univ hc hmk Tl Tr, fun hall => max_le hsupp.cfgSpace_le (max_le
              (hwl fun i c_i uEnd alt1 pol1 ps_i hrun =>
                hall ⟨i.1, by omega⟩ c_i uEnd alt1 pol1 _ (lift_l i hrun))
              (hwr fun j c_i uEnd alt1 pol1 ps_i hrun =>
                hall ⟨deg_l + j.1, by omega⟩ c_i uEnd alt1 pol1 _ (lift_r j hrun))), by simp [
              ForallCompTree.collectFromUnivBlock_univ, hlen_l, hlen_r],
            fun i c_i uEnd alt1 pol1 ps_i hrun => ?_,
            fun hall => ⟨hacc_l fun i c_i uEnd alt1 pol1 ps_i hrun =>
                hall ⟨i.1, by omega⟩ c_i uEnd alt1 pol1 _ (lift_l i hrun),
              hacc_r fun j c_i uEnd alt1 pol1 ps_i hrun =>
                hall ⟨deg_l + j.1, by omega⟩ c_i uEnd alt1 pol1 _ (lift_r j hrun)⟩, fun A hall => by
              have hl := hst_l A fun i c_i uEnd alt1 pol1 ps_i hrun =>
                hall ⟨i.1, by omega⟩ c_i uEnd alt1 pol1 _ (lift_l i hrun)
              have hr := hst_r A fun j c_i uEnd alt1 pol1 ps_i hrun =>
                hall ⟨deg_l + j.1, by omega⟩ c_i uEnd alt1 pol1 _ (lift_r j hrun)
              have hle_out : c.output.length ≤ Tl.stackSize := by
                have h1 : (M.stepBranch st false c).output.length ≤ Tl.stackSize := by
                  cases Tl <;> simp [ForallCompTree.stackSize_leaf, ForallCompTree.stackSize_det,
                    ForallCompTree.stackSize_exist, ForallCompTree.stackSize_univ]
                have h2 : c.output.length ≤ (M.stepBranch st false c).output.length := by
                  simp [AROSM.stepBranch_eq, Action.apply_output]
                exact h2.trans h1
              exact max_le (hle_out.trans hl) (max_le hl hr), fun nE A hall => by
              have hl := hnd_l nE A fun i c_i uEnd alt1 pol1 ps_i hrun =>
                hall ⟨i.1, by omega⟩ c_i uEnd alt1 pol1 _ (lift_l i hrun)
              have hr := hnd_r nE A fun j c_i uEnd alt1 pol1 ps_i hrun =>
                hall ⟨deg_l + j.1, by omega⟩ c_i uEnd alt1 pol1 _ (lift_r j hrun)
              simp only [ForallCompTree.nondeterminism_univ]; omega, fun nU hall => by
              have hl := hco_l nU fun i c_i uEnd alt1 pol1 ps_i hrun =>
                hall ⟨i.1, by omega⟩ c_i uEnd alt1 pol1 _ (lift_l i hrun)
              have hr := hco_r nU fun j c_i uEnd alt1 pol1 ps_i hrun =>
                hall ⟨deg_l + j.1, by omega⟩ c_i uEnd alt1 pol1 _ (lift_r j hrun)
              simp only [ForallCompTree.conondeterminism_univ]; omega, fun Alt hall => by
              have hl := halt_l Alt fun i c_i uEnd alt1 pol1 ps_i hrun =>
                hall ⟨i.1, by omega⟩ c_i uEnd alt1 pol1 _ (lift_l i hrun)
              have hr := halt_r Alt fun j c_i uEnd alt1 pol1 ps_i hrun =>
                hall ⟨deg_l + j.1, by omega⟩ c_i uEnd alt1 pol1 _ (lift_r j hrun)
              dsimp only [alt'] at hl hr
              rw [show domPolToOption 2 = some true from rfl] at hl hr
              simp only [ForallCompTree.alternationAux_univ, hpol_eq]; omega⟩
          simp only [ForallCompTree.collectFromUnivBlock_univ]
          by_cases hside : i.1 < deg_l
          · rw [List.getElem?_append_left (by rw [hlen_l]; exact hside)]
            have hr := hr_l_range ⟨i.1, hside⟩
            have hbit : (((univScanRun M input S B Ncfg c₀ i.1 (lo, (0, true))).1 /
                2 ^ (B - 1 - uCnt)) % 2 == 1) = false := by
              rw [← hlo_eq, show B - 1 - uCnt = uRem' by omega,
                dyadic_bit_left (q := p) (by rw [← huRem_eq]; exact hr.1)
                  (by rw [← huRem_eq]; change _ < lo + 2 ^ uRem'; rw [← hmid_eq]; exact hr.2)]
              rfl
            cases hrun with
            | stop_leaf _ _ _ _ _ _ h => rw [hc] at h; cases h
            | stop_exist _ _ _ _ _ _ _ hq hk =>
              rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
            | step_det _ hq hk _ _ _ =>
              rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
            | step_univ _ hq _ _ _ hrest =>
              rw [hc] at hq; cases Option.some.inj hq
              rw [hbit, ← hlo_eq] at hrest
              simpa [hbit, hlo_eq] using hcol_l ⟨i.1, hside⟩ c_i uEnd alt1 pol1 _ hrest
          · rw [List.getElem?_append_right (by rw [hlen_l]; omega), hlen_l]
            let j : Fin deg_r := ⟨i.1 - deg_l, by omega⟩
            have hi_eq : i.1 = deg_l + j.1 := by dsimp only [j]; omega
            have hr := hr_r_range j
            have hbit : (((univScanRun M input S B Ncfg c₀ i.1 (lo, (0, true))).1 /
                2 ^ (B - 1 - uCnt)) % 2 == 1) = true := by
              rw [hi_eq, hr_r_eq j, show B - 1 - uCnt = uRem' by omega, dyadic_bit_right (q := p)
                  (by rw [← huRem_eq]; change lo + 2 ^ uRem' ≤ _; rw [← hmid_eq]; exact hr.1)
                  (by rw [← huRem_eq]; exact hr.2)]
              rfl
            cases hrun with
            | stop_leaf _ _ _ _ _ _ h => rw [hc] at h; cases h
            | stop_exist _ _ _ _ _ _ _ hq hk =>
              rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
            | step_det _ hq hk _ _ _ =>
              rw [hc] at hq; cases Option.some.inj hq; rw [hmk] at hk; cases hk
            | step_univ _ hq _ _ _ hrest =>
              rw [hc] at hq; cases Option.some.inj hq
              rw [hbit, hi_eq, hr_r_eq j] at hrest
              have hfin : (⟨deg_l + j.1, by omega⟩ : Fin (deg_l + deg_r)) = i :=
                Fin.ext hi_eq.symm
              have hcol := hcol_r j c_i uEnd alt1 pol1 _ hrest
              have hj : i.1 - deg_l = j.1 := by omega
              have hfl : ∀ {i1 i2 : Fin (deg_l + deg_r)} {ps1 ps2 : List Bool} {h1 h2},
                  i1 = i2 → ps1 = ps2 →
                  fLeaf i1 c_i uEnd alt1 pol1 ps1 h1 = fLeaf i2 c_i uEnd alt1 pol1 ps2 h2 := by
                rintro _ _ _ _ _ _ rfl rfl; rfl
              rw [hj, hcol]
              exact congrArg (Option.some ∘ ForallCompTree.collectFromExistBlock)
                (hfl hfin (by rw [hbit]))

/-- **Backward Universal-Block Theorem**: if `univBlockLeafCount ... q.cfg = some deg`,
`encodeCfg M S c = q.cfg`, `c.output.length = q.stackLen`, and for every `i < deg` we have `K`
entries `qs i j` equal to `guidedEntry ... q i (j + 1)` together with a resource-bounded
`ForallCompTree` `T_i` rooted at the `i`-th leaf configuration (with accumulated stack
`c.output ++ (List.ofFn fun j => decPush (qs i j).push).flatten`), then there exists a
resource-bounded `ForallCompTree` `T` rooted at `c` whose `collectFromUnivBlock` has length `deg`
and equals `List.ofFn (fun i : Fin deg => (T_i i).collectFromExistBlock)`. -/
public theorem univBlock_backward {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B L K Alt deg : ℕ}
    (hK : 1 ≤ K) {c : M.Config input} {q : DomTuple}
    (hsupp : SupportedIn S c) (hcfg : encodeCfg M S c = q.cfg)
    (hstk : c.output.length = q.stackLen) (hpol : q.pol < 3)
    (hcnt : univBlockLeafCount M input S B
      (cfgCount (Fintype.card State) k input.length S) q.cfg = some deg)
    (qs : Fin deg → Fin K → DomTuple)
    (hguided : ∀ (i : Fin deg) (j : Fin K),
      guidedEntry M input S B (cfgCount (Fintype.card State) k input.length S) L (K * L) Alt
        q i.1 (j.1 + 1) = some (qs i j))
    (hLeaf : ∀ (i : Fin deg) (c_i : M.Config input), SupportedIn S c_i →
      encodeCfg M S c_i = (qs i ⟨K - 1, by omega⟩).cfg →
      c_i.output = c.output ++ (List.ofFn fun j : Fin K => decPush (qs i j).push).flatten →
      ∃ T_i : ForallCompTree M input c_i, T_i.Accepting ∧
        T_i.workingSpace ≤ S ∧
        T_i.stackSize ≤ K * L ∧
        (qs i ⟨K - 1, by omega⟩).nE + T_i.nondeterminism ≤ K * L ∧
        (qs i ⟨K - 1, by omega⟩).nU + T_i.conondeterminism ≤ B ∧
        (qs i ⟨K - 1, by omega⟩).alt +
          T_i.alternationAux (domPolToOption (qs i ⟨K - 1, by omega⟩).pol) ≤ Alt) :
    ∃ T : ForallCompTree M input c, T.Accepting ∧
      T.workingSpace ≤ S ∧
      T.stackSize ≤ K * L ∧
      q.nE + T.nondeterminism ≤ K * L ∧
      q.nU + T.conondeterminism ≤ B ∧
      q.alt + T.alternationAux (domPolToOption q.pol) ≤ Alt ∧
      T.collectFromUnivBlock.length = deg ∧
      (∀ (i : Fin deg) (c_i : M.Config input), SupportedIn S c_i →
        encodeCfg M S c_i = (qs i ⟨K - 1, by omega⟩).cfg →
        c_i.output =
          c.output ++ (List.ofFn fun j : Fin K => decPush (qs i j).push).flatten →
        ∃ T_i : ForallCompTree M input c_i, T_i.Accepting ∧
          T.collectFromUnivBlock[i.1]? = some T_i.collectFromExistBlock) := by
  set Ncfg := cfgCount (Fintype.card State) k input.length S
  have hNpos : 0 < Ncfg := cfgCount_pos (Fintype.card State) k input.length S
  have hok_all : ∀ m, (univScanRun M input S B Ncfg q.cfg m (0, (0, true))).2.2 = true :=
    univScanRun_ok_all_of_leafCount M input S B Ncfg q.cfg deg hcnt
  have hagree0 : ∀ r, 0 * 2 ^ B ≤ r → r < (0 + 1) * 2 ^ B →
      ∀ steps, (B + 1) * Ncfg - 0 ≤ steps →
        let s := (univLeafStep M input S B Ncfg r)^[steps]
          (encodeCfg M S c, (0, (0, (false, true))))
        univBranchLeaf M input S B Ncfg q.cfg r =
          if s.2.2.2.1 && s.2.2.2.2 then some (s.1, s.2.2.1) else none := by
    intro r _ _ steps hst
    rw [← hcfg]; simp only [univBranchLeaf_eq]
    exact univLeafStep_stationary M (r := r) (detCnt := 0) (uCnt := 0)
      (m₁ := (B + 1) * Ncfg) (m₂ := steps) hsupp (cfgCount_pos _ _ _ _) (Nat.zero_le B)
      (by dsimp only [Ncfg]; simp only [Nat.sub_zero]; exact le_rfl)
      (by simp only [Nat.sub_zero] at hst; exact hst)
  obtain ⟨deg', hscan, hbuild⟩ := univBlock_backward_aux M (B * Ncfg + (Ncfg - 1)) B (Ncfg - 1)
    (c := c) 0 0 0 q.alt q.pol rfl (by omega) (by omega) hsupp hpol (by simp) hagree0
    (by simpa using hok_all)
  simp only [zero_mul, zero_add, one_mul] at hscan hbuild
  have hdeg_eq : deg' = deg := by
    have hdeg_le : deg' ≤ 2 ^ B := by
      by_contra hgt
      have hlt : 2 ^ B < deg' := by omega
      have h1 := hscan 0
      have hsplit : deg' = 2 ^ B + (deg' - 2 ^ B) := by omega
      have h2 := univScanRun_r_step_ge M input S B Ncfg q.cfg (2 ^ B) 0 0 (hok_all (2 ^ B))
      by_cases hge : 2 ^ B ≤ (univScanRun M input S B Ncfg q.cfg (2 ^ B) (0, (0, true))).1
      · rw [hsplit, univScanRun_add,
          univScanStep_none_of M input S B _ q.cfg _ (by dsimp only [Ncfg] at hge ⊢; simp [hge])]
          at h1
        have hc2 := univScanRun_cnt_le M input S B Ncfg q.cfg (2 ^ B) (0, (0, true))
        have hce := congrArg (fun x => x.2.1) h1
        dsimp only [Ncfg] at hc2 hce; omega
      · have hlt2 := h2 (by omega); omega
    simp only [univBlockLeafCount_eq] at hcnt
    rw [show 2 ^ B + 1 = deg' + (2 ^ B + 1 - deg') by omega, univScanRun_add, hscan 0,
      univScanStep_none_of M input S B _ q.cfg _ (by simp)] at hcnt
    simpa using hcnt
  subst deg'
  -- Connect every `i : Fin deg` and `UnivBranchRun` to `qs i j` via `guidedStep_of_univBranchRun`!
  have hmatch (i : Fin deg) (c_i : M.Config input) (uEnd alt1 pol1 : ℕ) (ps_i : List Bool)
      (hrun : UnivBranchRun M input S B Ncfg
        (univScanRun M input S B Ncfg q.cfg i.1 (0, (0, true))).1
        c c_i 0 0 uEnd ps_i q.alt q.pol alt1 pol1) :
      (qs i ⟨K - 1, by omega⟩).cfg = encodeCfg M S c_i ∧
      (qs i ⟨K - 1, by omega⟩).nE = q.nE ∧
      (qs i ⟨K - 1, by omega⟩).nU = q.nU + uEnd ∧
      (qs i ⟨K - 1, by omega⟩).alt = alt1 ∧
      (qs i ⟨K - 1, by omega⟩).pol = pol1 ∧
      c_i.output = c.output ++ (List.ofFn fun j : Fin K => decPush (qs i j).push).flatten := by
    set r := (univScanRun M input S B Ncfg q.cfg i.1 (0, (0, true))).1
    have hge_last := hguided i ⟨K - 1, by omega⟩
    simp only [guidedEntry_eq] at hge_last
    have hith : univBlockIthBranch M input S B Ncfg q.cfg i.1 = some r := by
      simp only [univBlockIthBranch_eq]
      have hoki := hok_all i.1
      by_cases hlt : r < 2 ^ B
      · have hcnt_i := univScanRun_cnt_eq_of_lt M input S B Ncfg q.cfg i.1 0 0 hoki hlt
        simp only [zero_add] at hcnt_i
        simp only [hoki, hlt, hcnt_i, r, decide_true, Bool.and_self, ↓reduceIte]
      · exfalso
        have hge : 2 ^ B ≤ (univScanRun M input S B Ncfg q.cfg i.1 (0, (0, true))).1 := by omega
        have h1 := hscan 0
        rw [show deg = i.1 + (deg - i.1) by omega, univScanRun_add,
          univScanStep_none_of M input S B _ q.cfg _ (by dsimp only [Ncfg] at hge ⊢; simp [hge])]
          at h1
        have hci := univScanRun_cnt_le M input S B Ncfg q.cfg i.1 (0, (0, true))
        have hce := congrArg (fun x => x.2.1) h1
        dsimp only [Ncfg] at hci hce; omega
    have hg (j : Fin K) := guidedStep_of_univBranchRun M (L := L) (j := j.1 + 1) (nU0 := q.nU)
      (d0 := q.stackLen) (Nat.succ_pos _) hrun hNpos (Nat.zero_le B) [] (encodeCfg M S c)
      q.nU q.stackLen q.alt q.pol (by simp) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
      (encodeCfg_lt M hsupp) (by omega) le_rfl hpol hpol ((B + 1) * Ncfg)
      (by dsimp only [Ncfg]; simp only [Nat.sub_zero]; exact le_rfl)
    have hgj_push (j : Fin K) : (qs i j).push = encPushWord ((ps_i.drop (j.1 * L)).take L) := by
      have hge := hguided i j
      simp only [guidedEntry_eq] at hge
      rw [hith] at hge
      have hgj := hg j
      simp only [hcfg, List.drop_nil, List.take_nil, encPush_nil, List.length_nil, zero_add,
        List.nil_append, Nat.add_sub_cancel] at hgj
      dsimp only [Ncfg] at hge hgj
      split_ifs at hge with hcond
      have hqeq := Option.some.inj hge
      rw [← hqeq]; exact hgj.2.2.2.2.2.2.2.1
    rw [hith] at hge_last
    have hgl := hg ⟨K - 1, by omega⟩
    simp only [hcfg, List.drop_nil, List.take_nil, encPush_nil, List.length_nil, zero_add,
      List.nil_append, Nat.add_sub_cancel] at hgl
    dsimp only [Ncfg] at hge_last hgl
    split_ifs at hge_last with hcond
    have hqeq := Option.some.inj hge_last
    have hps_le : ps_i.length ≤ K * L := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hlen_end := hgl.2.2.2.2.1
      have hle_KL : q.stackLen + ps_i.length ≤ K * L := by rw [← hlen_end]; exact hcond.1.2
      omega
    have hsnap := hgl.2.2.2.2.2.2.2.2.2.2.2.2.2 (by
      rw [show K - 1 + 1 = K by omega]; exact hps_le)
    refine ⟨by rw [← hqeq]; exact hsnap.1, by rw [← hqeq],
      by rw [← hqeq]; exact hsnap.2.1, by rw [← hqeq]; exact hsnap.2.2.1,
      by rw [← hqeq]; exact hsnap.2.2.2, ?_⟩
    rw [hrun.output_eq]
    congr 1
    have hfn : (fun j : Fin K => decPush (qs i j).push) =
        fun j : Fin K => (ps_i.drop (j.1 * L)).take L := by
      funext j; rw [hgj_push j, decPush_encPush]
    rw [hfn, chunks_take_drop_flatten, List.take_of_length_le hps_le]
  -- Build `fLeaf` via `Classical.choose` from `hLeaf`!
  let fLeaf : ∀ (i : Fin deg) (c_i : M.Config input) (uEnd alt1 pol1 : ℕ) (ps_i : List Bool),
      UnivBranchRun M input S B Ncfg
        (univScanRun M input S B Ncfg q.cfg i.1 (0, (0, true))).1
        c c_i 0 0 uEnd ps_i q.alt q.pol alt1 pol1 →
      ForallCompTree M input c_i := fun i c_i uEnd alt1 pol1 ps_i hrun =>
    let hm := hmatch i c_i uEnd alt1 pol1 ps_i hrun
    Classical.choose (hLeaf i c_i hrun.supported_end hm.1.symm hm.2.2.2.2.2)
  have hfLeaf_spec (i : Fin deg) (c_i : M.Config input) (uEnd alt1 pol1 : ℕ) (ps_i : List Bool)
      (hrun : UnivBranchRun M input S B Ncfg
        (univScanRun M input S B Ncfg q.cfg i.1 (0, (0, true))).1
        c c_i 0 0 uEnd ps_i q.alt q.pol alt1 pol1) :=
    Classical.choose_spec
      (hLeaf i c_i hrun.supported_end (hmatch i c_i uEnd alt1 pol1 ps_i hrun).1.symm
        (hmatch i c_i uEnd alt1 pol1 ps_i hrun).2.2.2.2.2)
  obtain ⟨T, hws_T, hlen_T, hcol_T, hacc_T, hst_T, hnd_T, hco_T, halt_T⟩ :=
    hbuild fun i c_i uEnd alt1 pol1 ps_i hrun =>
      fLeaf i c_i uEnd alt1 pol1 ps_i (by simpa only [zero_mul] using hrun)
  refine ⟨T, hacc_T fun i c_i uEnd alt1 pol1 ps_i hrun =>
      (hfLeaf_spec i c_i uEnd alt1 pol1 ps_i (by simpa only [zero_mul] using hrun)).1,
    hws_T fun i c_i uEnd alt1 pol1 ps_i hrun =>
      (hfLeaf_spec i c_i uEnd alt1 pol1 ps_i (by simpa only [zero_mul] using hrun)).2.1,
    hst_T (K * L) fun i c_i uEnd alt1 pol1 ps_i hrun =>
      (hfLeaf_spec i c_i uEnd alt1 pol1 ps_i (by simpa only [zero_mul] using hrun)).2.2.1,
    hnd_T q.nE (K * L) fun i c_i uEnd alt1 pol1 ps_i hrun => by
      have hrun' : UnivBranchRun M input S B Ncfg
          (univScanRun M input S B Ncfg q.cfg i.1 (0, (0, true))).1
          c c_i 0 0 uEnd ps_i q.alt q.pol alt1 pol1 := by simpa only [zero_mul] using hrun
      have hm := hmatch i c_i uEnd alt1 pol1 ps_i hrun'
      have hs := (hfLeaf_spec i c_i uEnd alt1 pol1 ps_i hrun').2.2.2.1
      have hne := hm.2.1
      dsimp only [fLeaf] at hs ⊢; omega,
    by simpa using hco_T q.nU (fun i c_i uEnd alt1 pol1 ps_i hrun => by
      have hrun' : UnivBranchRun M input S B Ncfg
          (univScanRun M input S B Ncfg q.cfg i.1 (0, (0, true))).1
          c c_i 0 0 uEnd ps_i q.alt q.pol alt1 pol1 := by simpa only [zero_mul] using hrun
      have hm := hmatch i c_i uEnd alt1 pol1 ps_i hrun'
      have hs := (hfLeaf_spec i c_i uEnd alt1 pol1 ps_i hrun').2.2.2.2.1
      have hnu := hm.2.2.1
      dsimp only [fLeaf] at hs ⊢; omega), halt_T Alt fun i c_i uEnd alt1 pol1 ps_i hrun => by
      have hrun' : UnivBranchRun M input S B Ncfg
          (univScanRun M input S B Ncfg q.cfg i.1 (0, (0, true))).1
          c c_i 0 0 uEnd ps_i q.alt q.pol alt1 pol1 := by simpa only [zero_mul] using hrun
      have hm := hmatch i c_i uEnd alt1 pol1 ps_i hrun'
      have hs := (hfLeaf_spec i c_i uEnd alt1 pol1 ps_i hrun').2.2.2.2.2
      have htr : ∀ a p (Ti : ForallCompTree M input c_i), a = alt1 → p = pol1 →
          a + Ti.alternationAux (domPolToOption p) ≤ Alt →
          alt1 + Ti.alternationAux (domPolToOption pol1) ≤ Alt := by
        rintro _ _ _ rfl rfl h; exact h
      exact htr _ _ _ hm.2.2.2.1 hm.2.2.2.2.1 hs, hlen_T, fun i c_i hs_i hcfg_i hout_i => ?_⟩
  -- For any `i : Fin deg` and matching `c_i`, extract the `UnivBranchRun` for branch `r_i` and
  -- conclude `c_i = c_i'` by `encodeCfg_injective` + `output` equality!
  set r := (univScanRun M input S B Ncfg q.cfg i.1 (0, (0, true))).1
  have hr_lt : r < 2 ^ B := by
    by_contra hge
    have hge' : 2 ^ B ≤ (univScanRun M input S B Ncfg q.cfg i.1 (0, (0, true))).1 := by omega
    have h1 := hscan 0
    rw [show deg = i.1 + (deg - i.1) by omega, univScanRun_add,
      univScanStep_none_of M input S B _ q.cfg _ (by dsimp only [Ncfg] at hge' ⊢; simp [hge'])]
      at h1
    have hci := univScanRun_cnt_le M input S B Ncfg q.cfg i.1 (0, (0, true))
    have hce := congrArg (fun x => x.2.1) h1
    dsimp only [Ncfg] at hci hce; omega
  have hbr_isSome : ∃ v, univBranchLeaf M input S B Ncfg q.cfg r = some v := by
    have h1 := hok_all (i.1 + 1)
    rw [univScanRun_add] at h1
    have hoki := hok_all i.1
    have hnr : ¬ 2 ^ B ≤ (univScanRun M input S B Ncfg q.cfg i.1 (0, (0, true))).1 := by omega
    simp only [univScanRun_zero, univScanRun_succ, univScanStep_eq, hoki, Bool.not_true,
      Bool.false_or, decide_eq_true_eq, hnr, ↓reduceIte] at h1
    cases hbr : univBranchLeaf M input S B Ncfg q.cfg r with
    | none =>
      have hbr' : univBranchLeaf M input S B Ncfg q.cfg
          (univScanRun M input S B Ncfg q.cfg i.1 (0, (0, true))).1 = none := hbr
      rw [hbr'] at h1; simp at h1
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := hbr_isSome
  have hagree_r := hagree0 r (by simp) (by simpa using hr_lt) ((B + 1) * Ncfg)
    (by dsimp only [Ncfg]; simp only [Nat.sub_zero]; exact le_rfl)
  dsimp only at hagree_r; rw [hv] at hagree_r
  have hok_r : ((univLeafStep M input S B Ncfg r)^[(B + 1) * Ncfg]
      (encodeCfg M S c, (0, (0, (false, true))))).2.2.2.1 = true ∧
      ((univLeafStep M input S B Ncfg r)^[(B + 1) * Ncfg]
      (encodeCfg M S c, (0, (0, (false, true))))).2.2.2.2 = true := by
    split_ifs at hagree_r with hcond
    simp only [Bool.and_eq_true] at hcond; exact hcond
  obtain ⟨c_i', ps_i', alt1', pol1', _, hrun'⟩ :=
    univBranchRun_of_univLeafStep M ((B + 1) * Ncfg)
    c 0 0 q.alt q.pol hsupp hok_r.1 hok_r.2
  have hm' := hmatch i c_i' _ alt1' pol1' ps_i' hrun'
  have hc_eq : c_i' = c_i := by
    have hdec1 := decodeCfg_encodeCfg M (S := S) hrun'.supported_end
    have hdec2 := decodeCfg_encodeCfg M (S := S) hs_i
    have henc : encodeCfg M S c_i' = encodeCfg M S c_i := by rw [← hm'.1, hcfg_i]
    have hout_eq : c_i'.output = c_i.output := by rw [hm'.2.2.2.2.2, hout_i]
    rw [henc, hout_eq] at hdec1
    exact hdec1.symm.trans hdec2
  subst hc_eq
  exact ⟨fLeaf i c_i' _ alt1' pol1' ps_i' hrun', (hfLeaf_spec i c_i' _ alt1' pol1' ps_i' hrun').1,
    hcol_T i c_i' _ alt1' pol1' ps_i' (by simpa only [zero_mul] using hrun')⟩

end Papers.arxiv_2208_12543
