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

public import Papers.arxiv_2208_12543.XSLPMachineBlockGen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Universal-Block Forward & Backward Correspondence (`U(c)` ↔ `ForallCompTree`)

This module proves the exact two-way correspondence between the dyadic-jump universal block
scanner (`univBlockLeafCount`, `univBlockIthBranch`, `guidedEntry`) and
`ForallCompTree.collectFromUnivBlock`:

1. **`univBlock_forward`**: for any resource-bounded `ForallCompTree M input c`,
   `univBlockLeafCount` returns `some T.collectFromUnivBlock.length`, and for every leaf index
   `i < T.collectFromUnivBlock.length`, the `K` entries `guidedEntry ... q i j` (`1 ≤ j ≤ K`)
   succeed, satisfy `DomTuple.IsValid`, partition the pushed bits along branch `i`, and arrive at
   the `i`-th leaf subtree `T_i` with `T.collectFromUnivBlock[i] = T_i.collectFromExistBlock`.
2. **`univBlock_backward`**: conversely, if `univBlockLeafCount` returns `some deg` and for every
   `i < deg` we have `K` entries matching `guidedEntry` together with a resource-bounded
   `ForallCompTree` `T_i` starting at the `i`-th leaf (with accumulated stack), then we can
   assemble a resource-bounded `ForallCompTree M input c` with
   `T.collectFromUnivBlock = List.ofFn (fun i : Fin deg => (T_i i).collectFromExistBlock)`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Helper lemmas for fixed-points, dyadic bits, and chunk slices -/

public theorem univLeafStep_fixed {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg r : ℕ)
    (s : ℕ × (ℕ × (ℕ × (Bool × Bool)))) (h : (!s.2.2.2.2 || s.2.2.2.1) = true) :
    ∀ m, (univLeafStep M input S B Ncfg r)^[m] s = s := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have h1 : univLeafStep M input S B Ncfg r s = s := by
      simp only [univLeafStep_eq]; simp only [h, ↓reduceIte]
    rw [h1]; exact ih

private theorem guidedStep_fixed {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg L j nU0 d0 r : ℕ)
    (s : GuidedState) (h : (!s.2.2.2 || s.2.2.1) = true) :
    ∀ m, (guidedStep M input S B Ncfg L j nU0 d0 r)^[m] s = s := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have h1 : guidedStep M input S B Ncfg L j nU0 d0 r s = s := by
      simp only [guidedStep_eq]; simp only [h, ↓reduceIte]
    rw [h1]; exact ih

public theorem univScanStep_none_of {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ : ℕ)
    (s : ℕ × (ℕ × Bool)) (h : (!s.2.2 || decide (2 ^ B ≤ s.1)) = true) :
    ∀ m, univScanRun M input S B Ncfg c₀ m s = s := by
  intro m; induction m with
  | zero => rfl
  | succ m _ =>
    rw [univScanRun_succ]
    have h1 : univScanStep M input S B Ncfg c₀ s = none := by
      simp only [univScanStep_eq]; simp only [h, ↓reduceIte]
    rw [h1]

public theorem univScanRun_add {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ : ℕ)
    (m₁ m₂ : ℕ) (s : ℕ × (ℕ × Bool)) :
    univScanRun M input S B Ncfg c₀ (m₁ + m₂) s =
      univScanRun M input S B Ncfg c₀ m₂ (univScanRun M input S B Ncfg c₀ m₁ s) := by
  induction m₁ generalizing s with
  | zero => simp [univScanRun_zero]
  | succ m₁ ih =>
    rw [Nat.succ_add, univScanRun_succ, univScanRun_succ]
    cases hst : univScanStep M input S B Ncfg c₀ s with
    | none =>
      simp only [univScanStep_eq] at hst
      split_ifs at hst with h
      · exact (univScanStep_none_of M input S B Ncfg c₀ s h m₂).symm
      · cases hbl : univBranchLeaf M input S B Ncfg c₀ s.1 <;> simp [hbl] at hst
    | some s' => exact ih s'

public theorem dyadic_bit_left {q h r : ℕ} (hlo : q * 2 ^ (h + 1) ≤ r)
    (hhi : r < q * 2 ^ (h + 1) + 2 ^ h) :
    (r / 2 ^ h) % 2 = 0 := by
  have hpos : 0 < 2 ^ h := Nat.two_pow_pos h
  have hdiv : r / 2 ^ h = 2 * q := by
    have h1 : 2 * q * 2 ^ h ≤ r := by rw [pow_succ] at hlo; linarith
    have h2 : r < (2 * q + 1) * 2 ^ h := by rw [pow_succ] at hhi; linarith
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr h2))
      ((Nat.le_div_iff_mul_le hpos).mpr h1)
  rw [hdiv]; omega

public theorem dyadic_bit_right {q h r : ℕ} (hlo : q * 2 ^ (h + 1) + 2 ^ h ≤ r)
    (hhi : r < (q + 1) * 2 ^ (h + 1)) :
    (r / 2 ^ h) % 2 = 1 := by
  have hpos : 0 < 2 ^ h := Nat.two_pow_pos h
  have hdiv : r / 2 ^ h = 2 * q + 1 := by
    have h1 : (2 * q + 1) * 2 ^ h ≤ r := by rw [pow_succ] at hlo; linarith
    have h2 : r < (2 * q + 2) * 2 ^ h := by rw [pow_succ] at hhi; linarith
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr h2))
      ((Nat.le_div_iff_mul_le hpos).mpr h1)
  rw [hdiv]; omega

/-- Slice update lemma: appending an optional bit `o` to `ps` updates the window slice
`((ps.drop a).take (b - a))` in exact agreement with `guidedStep`'s `snapPush` rule! -/
private theorem slice_append_option (ps : List Bool) (o : Option Bool) (a b : ℕ) (hab : a ≤ b) :
    (((ps ++ o.toList).drop a).take (b - a)) =
      if (ps.length + o.toList.length ≤ b) ∧ (symCode o ≠ 0 ∧ a < ps.length + o.toList.length)
      then ((ps.drop a).take (b - a)) ++ o.toList
      else (ps.drop a).take (b - a) := by
  cases o with
  | none =>
    simp [symCode_none]
  | some bit =>
    have hcode : symCode (some bit) ≠ 0 := by cases bit <;> decide
    by_cases h1 :
        ps.length + (some bit).toList.length ≤ b ∧ a < ps.length + (some bit).toList.length
    · rw [ite_eq_left_iff.mpr fun h => absurd ⟨h1.1, hcode, h1.2⟩ h]
      simp only [Option.toList, List.length_singleton] at h1 ⊢
      rw [List.drop_append_of_le_length (by omega), List.take_append]
      have hlen : (ps.drop a).length < b - a := by simp; omega
      rw [List.take_of_length_le (show [bit].length ≤ b - a - (ps.drop a).length by simp; omega)]
    · rw [ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.2⟩ h1]
      simp only [Option.toList, List.length_singleton] at h1 ⊢
      by_cases hle : ps.length + 1 ≤ a
      · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by omega)]
      · have hge : b ≤ ps.length := by omega
        rw [List.drop_append_of_le_length (by omega)]
        rw [List.take_append_of_le_length (by simp; omega)]

/-- Flattening `K` consecutive `L`-slices of `ps` equals `ps.take (K * L)`. -/
public theorem chunks_take_drop_flatten (ps : List Bool) (K L : ℕ) :
    (List.ofFn fun j : Fin K => (ps.drop (j.1 * L)).take L).flatten = ps.take (K * L) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, show (K + 1) * L = K * L + L by ring]
    rw [← List.take_append_drop (K * L) (ps.take (K * L + L)),
      List.take_take, Nat.min_eq_left (by omega), List.drop_take]
    simp [show K * L + L - K * L = L by omega]

/-- A single branch run of `U(c)` starting at `c` (`SupportedIn S c`) following branch bits `r`:
inductively captures the exact transition sequence of `univLeafStep` AND `guidedStep`! -/
public inductive UnivBranchRun {k : ℕ} {State : Type} (M : AROSM k State) (input : List Bool)
    (S B Ncfg r : ℕ) :
    M.Config input → M.Config input → ℕ → ℕ → ℕ → List Bool → ℕ → ℕ → ℕ → ℕ → Prop
  | stop_leaf (c : M.Config input) (detCnt uCnt alt pol : ℕ)
      (hsupp : SupportedIn S c) (h : c.state = none) :
      UnivBranchRun M input S B Ncfg r c c detCnt uCnt uCnt [] alt pol alt pol
  | stop_exist (c : M.Config input) (q : State) (detCnt uCnt alt pol : ℕ)
      (hsupp : SupportedIn S c) (hq : c.state = some q) (hk : M.kind q = .exist) :
      UnivBranchRun M input S B Ncfg r c c detCnt uCnt uCnt [] alt pol alt pol
  | step_det {c cEnd : M.Config input} {q : State} {detCnt uCnt uEnd alt0 pol0 alt1 pol1 : ℕ}
      {ps : List Bool}
      (hsupp : SupportedIn S c) (hq : c.state = some q) (hk : M.kind q = .det)
      (hdet : detCnt + 1 < Ncfg) (hsp : AROSM.cfgSpace (M.stepDet q c) ≤ S)
      (hrest : UnivBranchRun M input S B Ncfg r (M.stepDet q c) cEnd (detCnt + 1) uCnt uEnd ps
        alt0 pol0 alt1 pol1) :
      UnivBranchRun M input S B Ncfg r c cEnd detCnt uCnt uEnd
        ((M.trDet q c.inputSymbol c.workTapeSymbols).output.toList ++ ps) alt0 pol0 alt1 pol1
  | step_univ {c cEnd : M.Config input} {q : State} {detCnt uCnt uEnd alt0 pol0 alt1 pol1 : ℕ}
      {ps : List Bool}
      (hsupp : SupportedIn S c) (hq : c.state = some q) (hk : M.kind q = .univ)
      (hu : uCnt < B)
      (hsp : AROSM.cfgSpace (M.stepBranch q (((r / 2 ^ (B - 1 - uCnt)) % 2) == 1) c) ≤ S)
      (hrest : UnivBranchRun M input S B Ncfg r
        (M.stepBranch q (((r / 2 ^ (B - 1 - uCnt)) % 2) == 1) c) cEnd 0 (uCnt + 1) uEnd ps
        (alt0 + if pol0 = 2 then 0 else 1) 2 alt1 pol1) :
      UnivBranchRun M input S B Ncfg r c cEnd detCnt uCnt uEnd
        ((M.trBranch q (((r / 2 ^ (B - 1 - uCnt)) % 2) == 1)
          c.inputSymbol c.workTapeSymbols).output.toList ++ ps) alt0 pol0 alt1 pol1

public theorem UnivBranchRun.output_eq {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {S B Ncfg r : ℕ} {c cEnd : M.Config input}
    {detCnt uCnt uEnd alt0 pol0 alt1 pol1 : ℕ} {ps : List Bool}
    (h : UnivBranchRun M input S B Ncfg r c cEnd detCnt uCnt uEnd ps alt0 pol0 alt1 pol1) :
    cEnd.output = c.output ++ ps := by
  induction h with
  | stop_leaf => simp
  | stop_exist => simp
  | step_det _ _ _ _ _ _ ih => rw [ih]; simp [AROSM.stepDet_eq, Action.apply_output,
    List.append_assoc]
  | step_univ _ _ _ _ _ _ ih => rw [ih]; simp [AROSM.stepBranch_eq, Action.apply_output,
    List.append_assoc]

public theorem UnivBranchRun.supported_end {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {S B Ncfg r : ℕ} {c cEnd : M.Config input}
    {detCnt uCnt uEnd alt0 pol0 alt1 pol1 : ℕ} {ps : List Bool}
    (h : UnivBranchRun M input S B Ncfg r c cEnd detCnt uCnt uEnd ps alt0 pol0 alt1 pol1) :
    SupportedIn S cEnd := by
  induction h with
  | stop_leaf _ _ _ _ _ hs _ => exact hs
  | stop_exist _ _ _ _ _ _ hs _ _ => exact hs
  | step_det _ _ _ _ _ _ ih => exact ih
  | step_univ _ _ _ _ _ _ ih => exact ih

public theorem UnivBranchRun.end_kind {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {S B Ncfg r : ℕ} {c cEnd : M.Config input}
    {detCnt uCnt uEnd alt0 pol0 alt1 pol1 : ℕ} {ps : List Bool}
    (h : UnivBranchRun M input S B Ncfg r c cEnd detCnt uCnt uEnd ps alt0 pol0 alt1 pol1) :
    cEnd.state = none ∨ ∃ st, cEnd.state = some st ∧ M.kind st = .exist := by
  induction h with
  | stop_leaf _ _ _ _ _ _ h => exact Or.inl h
  | stop_exist _ q _ _ _ _ _ hq hk => exact Or.inr ⟨q, hq, hk⟩
  | step_det _ _ _ _ _ _ ih => exact ih
  | step_univ _ _ _ _ _ _ ih => exact ih

public theorem UnivBranchRun.uCnt_le {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {S B Ncfg r : ℕ} {c cEnd : M.Config input}
    {detCnt uCnt uEnd alt0 pol0 alt1 pol1 : ℕ} {ps : List Bool}
    (h : UnivBranchRun M input S B Ncfg r c cEnd detCnt uCnt uEnd ps alt0 pol0 alt1 pol1)
    (hu0 : uCnt ≤ B) : uCnt ≤ uEnd ∧ uEnd ≤ B := by
  induction h with
  | stop_leaf => exact ⟨le_rfl, hu0⟩
  | stop_exist => exact ⟨le_rfl, hu0⟩
  | step_det _ _ _ _ _ _ ih => exact ih hu0
  | step_univ _ _ _ hu _ _ ih =>
    obtain ⟨h1, h2⟩ := ih (by omega); exact ⟨by omega, h2⟩

public theorem UnivBranchRun.pol_lt {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {S B Ncfg r : ℕ} {c cEnd : M.Config input}
    {detCnt uCnt uEnd alt0 pol0 alt1 pol1 : ℕ} {ps : List Bool}
    (h : UnivBranchRun M input S B Ncfg r c cEnd detCnt uCnt uEnd ps alt0 pol0 alt1 pol1)
    (hp : pol0 < 3) : pol1 < 3 := by
  induction h with
  | stop_leaf => exact hp
  | stop_exist => exact hp
  | step_det _ _ _ _ _ _ ih => exact ih hp
  | step_univ _ _ _ _ _ _ ih => exact ih (by omega)

/-- Exact correspondence between `univLeafStep` succeeding and `UnivBranchRun`! -/
public theorem univBranchRun_of_univLeafStep {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B r : ℕ} :
    ∀ (m : ℕ) (c : M.Config input) (detCnt uCnt alt0 pol0 : ℕ), SupportedIn S c →
      let Ncfg := cfgCount (Fintype.card State) k input.length S
      let res := (univLeafStep M input S B Ncfg r)^[m]
        (encodeCfg M S c, (detCnt, (uCnt, (false, true))))
      res.2.2.2.1 = true → res.2.2.2.2 = true →
      ∃ (cEnd : M.Config input) (ps : List Bool) (alt1 pol1 : ℕ), encodeCfg M S cEnd = res.1 ∧
        UnivBranchRun M input S B Ncfg r c cEnd detCnt uCnt res.2.2.1 ps alt0 pol0 alt1 pol1 := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ res h1 _; dsimp only [res] at h1; simp at h1
  | succ m ih =>
    intro c detCnt uCnt alt0 pol0 hs Ncfg res hdone hok
    have hstep : res = (univLeafStep M input S B Ncfg r)^[m]
        (univLeafStep M input S B Ncfg r (encodeCfg M S c, (detCnt, (uCnt, (false, true))))) :=
      Function.iterate_succ_apply _ m _
    cases hc : c.state with
    | none =>
      have hkd : compactStateKind M (encodeCfg M S c) = 0 := by
        simp only [compactStateKind_encodeCfg, hc]
      have h1 : univLeafStep M input S B Ncfg r (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
          (encodeCfg M S c, (detCnt, (uCnt, (true, true)))) := by
        simp only [univLeafStep_eq]; simp [hkd]
      rw [h1, univLeafStep_fixed _ _ _ _ _ _ _ (by simp) m] at hstep
      rw [hstep]
      exact ⟨c, [], alt0, pol0, rfl, .stop_leaf c detCnt uCnt alt0 pol0 hs hc⟩
    | some st =>
      cases hmk : M.kind st with
      | exist =>
        have hkd : compactStateKind M (encodeCfg M S c) = 2 := by
          simp only [compactStateKind_encodeCfg, hc, hmk]
        have h1 : univLeafStep M input S B Ncfg r (encodeCfg M S c, (detCnt, (uCnt, (false,
          true)))) =
            (encodeCfg M S c, (detCnt, (uCnt, (true, true)))) := by
          simp only [univLeafStep_eq]; simp [hkd]
        rw [h1, univLeafStep_fixed _ _ _ _ _ _ _ (by simp) m] at hstep
        rw [hstep]
        exact ⟨c, [], alt0, pol0, rfl, .stop_exist c st detCnt uCnt alt0 pol0 hs hc hmk⟩
      | det =>
        have hkd : compactStateKind M (encodeCfg M S c) = 1 := by
          simp only [compactStateKind_encodeCfg, hc, hmk]
        by_cases hdet : detCnt + 1 < Ncfg
        · have hcs := compactStep_encodeCfg_det M hs hc hmk false
          by_cases hsp : AROSM.cfgSpace (M.stepDet st c) ≤ S
          · simp only [hsp, ↓reduceIte] at hcs
            have h1 : univLeafStep M input S B Ncfg r
                (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
                (encodeCfg M S (M.stepDet st c), (detCnt + 1, (uCnt, (false, true)))) := by
              simp only [univLeafStep_eq]; simp [hkd, hdet, hcs]
            rw [h1] at hstep
            obtain ⟨cEnd, ps, alt1, pol1, hcEnd, hrun⟩ :=
              ih (M.stepDet st c) (detCnt + 1) uCnt alt0 pol0 (hs.step_of_cfgSpace_le _ hsp)
                (by rwa [← hstep]) (by rwa [← hstep])
            rw [hstep]
            exact ⟨cEnd, (M.trDet st c.inputSymbol c.workTapeSymbols).output.toList ++ ps,
              alt1, pol1, hcEnd, .step_det hs hc hmk hdet hsp hrun⟩
          · simp only [hsp, ↓reduceIte] at hcs
            have h1 : univLeafStep M input S B Ncfg r
                (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
                (encodeCfg M S c, (detCnt, (uCnt, (false, false)))) := by
              simp only [univLeafStep_eq]; simp [hkd, hdet, hcs]
            rw [h1, univLeafStep_fixed _ _ _ _ _ _ _ (by simp) m] at hstep
            rw [hstep] at hdone; simp at hdone
        · have h1 : univLeafStep M input S B Ncfg r
              (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
              (encodeCfg M S c, (detCnt, (uCnt, (false, false)))) := by
            simp only [univLeafStep_eq]; simp [hkd, hdet]
          rw [h1, univLeafStep_fixed _ _ _ _ _ _ _ (by simp) m] at hstep
          rw [hstep] at hdone; simp at hdone
      | univ =>
        have hkd : compactStateKind M (encodeCfg M S c) = 3 := by
          simp only [compactStateKind_encodeCfg, hc, hmk]
        by_cases hu : uCnt < B
        · set bit : Bool := ((r / 2 ^ (B - 1 - uCnt)) % 2) == 1
          have hcs := compactStep_encodeCfg_branch M hs hc (Or.inr hmk) bit
          by_cases hsp : AROSM.cfgSpace (M.stepBranch st bit c) ≤ S
          · simp only [hsp, ↓reduceIte] at hcs
            have h1 : univLeafStep M input S B Ncfg r
                (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
                (encodeCfg M S (M.stepBranch st bit c), (0, (uCnt + 1, (false, true)))) := by
              simp only [univLeafStep_eq]; simp [hkd, hu, bit, hcs]
            rw [h1] at hstep
            obtain ⟨cEnd, ps, alt1, pol1, hcEnd, hrun⟩ :=
              ih (M.stepBranch st bit c) 0 (uCnt + 1) (alt0 + if pol0 = 2 then 0 else 1) 2
                (hs.step_of_cfgSpace_le _ hsp) (by rwa [← hstep]) (by rwa [← hstep])
            rw [hstep]
            exact ⟨cEnd, (M.trBranch st bit c.inputSymbol c.workTapeSymbols).output.toList ++ ps,
              alt1, pol1, hcEnd, .step_univ hs hc hmk hu hsp hrun⟩
          · simp only [hsp, ↓reduceIte] at hcs
            have h1 : univLeafStep M input S B Ncfg r
                (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
                (encodeCfg M S c, (detCnt, (uCnt, (false, false)))) := by
              simp only [univLeafStep_eq]; simp [hkd, hu, bit, hcs]
            rw [h1, univLeafStep_fixed _ _ _ _ _ _ _ (by simp) m] at hstep
            rw [hstep] at hdone; simp at hdone
        · have h1 : univLeafStep M input S B Ncfg r
              (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
              (encodeCfg M S c, (detCnt, (uCnt, (false, false)))) := by
            simp only [univLeafStep_eq]; simp [hkd, hu]
          rw [h1, univLeafStep_fixed _ _ _ _ _ _ _ (by simp) m] at hstep
          rw [hstep] at hdone; simp at hdone

/-- Exact evaluation of `guidedStep` along any `UnivBranchRun`!
Tracks the exact slice `((pre ++ ps).drop ((j - 1) * L)).take L`, cumulative stack length
`d0 + min (pre.length + ps.length) (j * L)`, and snapshotted end state when
`pre.length + ps.length ≤ j * L`! -/
public theorem guidedStep_of_univBranchRun {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B L j nU0 d0 r : ℕ}
    (hj : 1 ≤ j) :
    ∀ {c cEnd : M.Config input} {detCnt uCnt uEnd alt0 pol0 alt1 pol1 : ℕ} {ps : List Bool},
      UnivBranchRun M input S B (cfgCount (Fintype.card State) k input.length S) r
        c cEnd detCnt uCnt uEnd ps alt0 pol0 alt1 pol1 →
      detCnt < cfgCount (Fintype.card State) k input.length S →
      uCnt ≤ B →
      ∀ (pre : List Bool) (snapCfg snapNU snapD snapAlt snapPol : ℕ),
        snapD = d0 + min pre.length (j * L) →
        (pre.length ≤ j * L →
          snapCfg = encodeCfg M S c ∧ snapNU = nU0 + uCnt ∧ snapAlt = alt0 ∧ snapPol = pol0) →
        snapCfg < cfgCount (Fintype.card State) k input.length S →
        snapNU ≤ nU0 + uCnt → snapAlt ≤ alt0 → snapPol < 3 → pol0 < 3 →
        ∀ steps, (B - uCnt + 1) * cfgCount (Fintype.card State) k input.length S - detCnt ≤ steps →
          let Ncfg := cfgCount (Fintype.card State) k input.length S
          let snap0 := (snapCfg, (encPushWord ((pre.drop ((j - 1) * L)).take L),
            (snapNU, (snapD, (snapAlt, snapPol)))))
          let cur0 := (encodeCfg M S c, (detCnt, (uCnt, (pre.length, (alt0, pol0)))))
          let res := (guidedStep M input S B Ncfg L j nU0 d0 r)^[steps] (cur0, (snap0, (false,
            true)))
          res.2.2.1 = true ∧ res.2.2.2 = true ∧
          res.1.1 = encodeCfg M S cEnd ∧
          res.1.2.2.1 = uEnd ∧
          res.1.2.2.2.1 = pre.length + ps.length ∧
          res.1.2.2.2.2.1 = alt1 ∧
          res.1.2.2.2.2.2 = pol1 ∧
          res.2.1.2.1 = encPushWord (((pre ++ ps).drop ((j - 1) * L)).take L) ∧
          res.2.1.2.2.2.1 = d0 + min (pre.length + ps.length) (j * L) ∧
          res.2.1.1 < Ncfg ∧
          res.2.1.2.2.1 ≤ nU0 + uEnd ∧
          res.2.1.2.2.2.2.1 ≤ alt1 ∧
          res.2.1.2.2.2.2.2 < 3 ∧
          (pre.length + ps.length ≤ j * L →
            res.2.1.1 = encodeCfg M S cEnd ∧
            res.2.1.2.2.1 = nU0 + uEnd ∧
            res.2.1.2.2.2.2.1 = alt1 ∧
            res.2.1.2.2.2.2.2 = pol1) := by
  intro c cEnd detCnt uCnt uEnd alt0 pol0 alt1 pol1 ps hrun
  induction hrun with
  | stop_leaf c detCnt uCnt alt0 pol0 hs hc =>
    intro hdet hu pre snapCfg snapNU snapD snapAlt snapPol hD hPre hSc hSnu hSa hSp hP0 steps hsteps
    set Ncfg := cfgCount (Fintype.card State) k input.length S
    have hs1 : 1 ≤ steps := by
      have : 1 * Ncfg ≤ (B - uCnt + 1) * Ncfg := Nat.mul_le_mul_right Ncfg (by omega)
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0)
    dsimp only
    rw [Function.iterate_succ_apply]
    have hkd : compactStateKind M (encodeCfg M S c) = 0 := by
      simp only [compactStateKind_encodeCfg, hc]
    have hst : guidedStep M input S B Ncfg L j nU0 d0 r
        ((encodeCfg M S c, (detCnt, (uCnt, (pre.length, (alt0, pol0))))),
         ((snapCfg, (encPushWord ((pre.drop ((j - 1) * L)).take L),
           (snapNU, (snapD, (snapAlt, snapPol))))), (false, true))) =
        ((encodeCfg M S c, (detCnt, (uCnt, (pre.length, (alt0, pol0))))),
         ((snapCfg, (encPushWord ((pre.drop ((j - 1) * L)).take L),
           (snapNU, (snapD, (snapAlt, snapPol))))), (true, true))) := by
      simp only [guidedStep_eq]; simp [hkd]
    rw [hst, guidedStep_fixed _ _ _ _ _ _ _ _ _ _ _ (by simp) m]
    simpa [hD] using ⟨hSc, hSnu, hSa, hSp, hPre⟩
  | stop_exist c st detCnt uCnt alt0 pol0 hs hq hk =>
    intro hdet hu pre snapCfg snapNU snapD snapAlt snapPol hD hPre hSc hSnu hSa hSp hP0 steps hsteps
    set Ncfg := cfgCount (Fintype.card State) k input.length S
    have hs1 : 1 ≤ steps := by
      have : 1 * Ncfg ≤ (B - uCnt + 1) * Ncfg := Nat.mul_le_mul_right Ncfg (by omega)
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0)
    dsimp only
    rw [Function.iterate_succ_apply]
    have hkd : compactStateKind M (encodeCfg M S c) = 2 := by
      simp only [compactStateKind_encodeCfg, hq, hk]
    have hst : guidedStep M input S B Ncfg L j nU0 d0 r
        ((encodeCfg M S c, (detCnt, (uCnt, (pre.length, (alt0, pol0))))),
         ((snapCfg, (encPushWord ((pre.drop ((j - 1) * L)).take L),
           (snapNU, (snapD, (snapAlt, snapPol))))), (false, true))) =
        ((encodeCfg M S c, (detCnt, (uCnt, (pre.length, (alt0, pol0))))),
         ((snapCfg, (encPushWord ((pre.drop ((j - 1) * L)).take L),
           (snapNU, (snapD, (snapAlt, snapPol))))), (true, true))) := by
      simp only [guidedStep_eq]; simp [hkd]
    rw [hst, guidedStep_fixed _ _ _ _ _ _ _ _ _ _ _ (by simp) m]
    simpa [hD] using ⟨hSc, hSnu, hSa, hSp, hPre⟩
  | @step_det c cEnd st detCnt uCnt uEnd alt0 pol0 alt1 pol1 ps hs hq hk hd hsp hrest ih =>
    intro hdet hu pre snapCfg snapNU snapD snapAlt snapPol hD hPre hSc hSnu hSa hSp hP0 steps hsteps
    set Ncfg := cfgCount (Fintype.card State) k input.length S
    have hle_mul : Ncfg ≤ (B - uCnt + 1) * Ncfg := Nat.le_mul_of_pos_left Ncfg (Nat.succ_pos _)
    have hs1 : 1 ≤ steps := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0)
    dsimp only
    rw [Function.iterate_succ_apply]
    set o := (M.trDet st c.inputSymbol c.workTapeSymbols).output
    have hkd : compactStateKind M (encodeCfg M S c) = 1 := by
      simp only [compactStateKind_encodeCfg, hq, hk]
    have hcs := compactStep_encodeCfg_det M hs hq hk false
    simp only [hsp, ↓reduceIte] at hcs
    have ho_len : (if symCode o = 0 then 0 else 1) = o.toList.length := by
      cases o with | none => rfl | some b => cases b <;> rfl
    have hab : (j - 1) * L ≤ j * L := Nat.mul_le_mul_right L (by omega)
    have hsub : j * L - (j - 1) * L = L := by
      have hj1 : j * L = (j - 1) * L + L := by
        calc j * L = ((j - 1) + 1) * L := by rw [show (j - 1) + 1 = j by omega]
          _ = (j - 1) * L + L := by ring
      omega
    have hslice := slice_append_option pre o ((j - 1) * L) (j * L) hab
    rw [hsub] at hslice
    have hpush_eq : (if pre.length + o.toList.length ≤ j * L then
        if symCode o ≠ 0 ∧ (j - 1) * L < pre.length + o.toList.length then
          pushAppend (encPushWord ((pre.drop ((j - 1) * L)).take L)) (symCode o)
        else encPushWord ((pre.drop ((j - 1) * L)).take L)
        else encPushWord ((pre.drop ((j - 1) * L)).take L)) =
        encPushWord (((pre ++ o.toList).drop ((j - 1) * L)).take L) := by
      rw [hslice]
      by_cases h1 : pre.length + o.toList.length ≤ j * L
      · by_cases h2 : symCode o ≠ 0 ∧ (j - 1) * L < pre.length + o.toList.length
        · simp [h1, h2, encPush_append_option]
        · simp [h1, h2]
      · simp [h1]
    set snapCfg' := if pre.length + o.toList.length ≤ j * L then encodeCfg M S (M.stepDet st c)
      else snapCfg
    set snapNU' := if pre.length + o.toList.length ≤ j * L then nU0 + uCnt else snapNU
    set snapD' := if pre.length + o.toList.length ≤ j * L then d0 + (pre.length + o.toList.length)
      else snapD
    set snapAlt' := if pre.length + o.toList.length ≤ j * L then alt0 else snapAlt
    set snapPol' := if pre.length + o.toList.length ≤ j * L then pol0 else snapPol
    have hstep1 : guidedStep M input S B Ncfg L j nU0 d0 r
        ((encodeCfg M S c, (detCnt, (uCnt, (pre.length, (alt0, pol0))))),
         ((snapCfg, (encPushWord ((pre.drop ((j - 1) * L)).take L),
           (snapNU, (snapD, (snapAlt, snapPol))))), (false, true))) =
        ((encodeCfg M S (M.stepDet st c),
          (detCnt + 1, (uCnt, ((pre ++ o.toList).length, (alt0, pol0))))),
         ((snapCfg', (encPushWord (((pre ++ o.toList).drop ((j - 1) * L)).take L),
           (snapNU', (snapD', (snapAlt', snapPol'))))), (false, true))) := by
      simp only [guidedStep_eq]
      simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hkd, hd, hcs,
        Nat.reduceEqDiff, List.length_append]
      dsimp only [o] at ho_len hpush_eq
      rw [ho_len, ← hpush_eq]
      dsimp only [snapCfg', snapNU', snapD', snapAlt', snapPol', o]
      by_cases hle :
        pre.length + (M.trDet st c.inputSymbol c.workTapeSymbols).output.toList.length ≤ j * L <;>
        simp [hle]
    rw [hstep1]
    have hD' : snapD' = d0 + min (pre ++ o.toList).length (j * L) := by
      dsimp only [snapD']; simp only [List.length_append]
      split_ifs with hle
      · rw [Nat.min_eq_left hle]
      · rw [hD]
        have ho1 : o.toList.length ≤ 1 := by cases o <;> simp
        rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    have hih := ih hd hu (pre ++ o.toList) snapCfg' snapNU' snapD' snapAlt' snapPol' hD'
      (fun hle => by
        simp only [List.length_append] at hle
        simp [snapCfg', snapNU', snapAlt', snapPol', hle])
      (by dsimp only [snapCfg']; split_ifs
          · exact encodeCfg_lt M (hs.step_of_cfgSpace_le _ hsp)
          · exact hSc)
      (by dsimp only [snapNU']; split_ifs <;> omega)
      (by dsimp only [snapAlt']; split_ifs <;> omega)
      (by dsimp only [snapPol']; split_ifs <;> assumption) hP0 m (by omega)
    simpa [List.length_append, List.append_assoc, Nat.add_assoc] using hih
  | @step_univ c cEnd st detCnt uCnt uEnd alt0 pol0 alt1 pol1 ps hs hq hk hu_lt hsp hrest ih =>
    intro hdet hu pre snapCfg snapNU snapD snapAlt snapPol hD hPre hSc hSnu hSa hSp hP0 steps hsteps
    set Ncfg := cfgCount (Fintype.card State) k input.length S
    have hs1 : 1 ≤ steps := by
      have : 1 * Ncfg ≤ (B - uCnt + 1) * Ncfg := Nat.mul_le_mul_right Ncfg (by omega)
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0)
    dsimp only
    rw [Function.iterate_succ_apply]
    set bit : Bool := ((r / 2 ^ (B - 1 - uCnt)) % 2) == 1
    set o := (M.trBranch st bit c.inputSymbol c.workTapeSymbols).output
    have hkd : compactStateKind M (encodeCfg M S c) = 3 := by
      simp only [compactStateKind_encodeCfg, hq, hk]
    have hcs := compactStep_encodeCfg_branch M hs hq (Or.inr hk) bit
    simp only [hsp, ↓reduceIte] at hcs
    have ho_len : (if symCode o = 0 then 0 else 1) = o.toList.length := by
      cases o with | none => rfl | some b => cases b <;> rfl
    have hab : (j - 1) * L ≤ j * L := Nat.mul_le_mul_right L (by omega)
    have hsub : j * L - (j - 1) * L = L := by
      have hj1 : j * L = (j - 1) * L + L := by
        calc j * L = ((j - 1) + 1) * L := by rw [show (j - 1) + 1 = j by omega]
          _ = (j - 1) * L + L := by ring
      omega
    have hslice := slice_append_option pre o ((j - 1) * L) (j * L) hab
    rw [hsub] at hslice
    have hpush_eq : (if pre.length + o.toList.length ≤ j * L then
        if symCode o ≠ 0 ∧ (j - 1) * L < pre.length + o.toList.length then
          pushAppend (encPushWord ((pre.drop ((j - 1) * L)).take L)) (symCode o)
        else encPushWord ((pre.drop ((j - 1) * L)).take L)
        else encPushWord ((pre.drop ((j - 1) * L)).take L)) =
        encPushWord (((pre ++ o.toList).drop ((j - 1) * L)).take L) := by
      rw [hslice]
      by_cases h1 : pre.length + o.toList.length ≤ j * L
      · by_cases h2 : symCode o ≠ 0 ∧ (j - 1) * L < pre.length + o.toList.length
        · simp [h1, h2, encPush_append_option]
        · simp [h1, h2]
      · simp [h1]
    set alt' := alt0 + if pol0 = 2 then 0 else 1
    set snapCfg' := if pre.length + o.toList.length ≤ j * L
      then encodeCfg M S (M.stepBranch st bit c) else snapCfg
    set snapNU' := if pre.length + o.toList.length ≤ j * L then nU0 + (uCnt + 1) else snapNU
    set snapD' := if pre.length + o.toList.length ≤ j * L then d0 + (pre.length + o.toList.length)
      else snapD
    set snapAlt' := if pre.length + o.toList.length ≤ j * L then alt' else snapAlt
    set snapPol' := if pre.length + o.toList.length ≤ j * L then 2 else snapPol
    have hstep1 : guidedStep M input S B Ncfg L j nU0 d0 r
        ((encodeCfg M S c, (detCnt, (uCnt, (pre.length, (alt0, pol0))))),
         ((snapCfg, (encPushWord ((pre.drop ((j - 1) * L)).take L),
           (snapNU, (snapD, (snapAlt, snapPol))))), (false, true))) =
        ((encodeCfg M S (M.stepBranch st bit c),
          (0, (uCnt + 1, ((pre ++ o.toList).length, (alt', 2))))),
         ((snapCfg', (encPushWord (((pre ++ o.toList).drop ((j - 1) * L)).take L),
           (snapNU', (snapD', (snapAlt', snapPol'))))), (false, true))) := by
      simp only [guidedStep_eq]
      simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hkd, hu_lt, bit,
        hcs, Nat.reduceEqDiff, List.length_append, alt']
      dsimp only [o, bit] at ho_len hpush_eq
      rw [ho_len, ← hpush_eq]
      dsimp only [snapCfg', snapNU', snapD', snapAlt', snapPol', alt', o, bit]
      by_cases hle : pre.length +
        (M.trBranch st (((r / 2 ^ (B - 1 - uCnt)) % 2) == 1) c.inputSymbol
          c.workTapeSymbols).output.toList.length ≤ j * L <;> simp [hle]
    rw [hstep1]
    have hD' : snapD' = d0 + min (pre ++ o.toList).length (j * L) := by
      dsimp only [snapD']; simp only [List.length_append]
      split_ifs with hle
      · rw [Nat.min_eq_left hle]
      · rw [hD]
        have ho1 : o.toList.length ≤ 1 := by cases o <;> simp
        rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    have hm_ge : (B - (uCnt + 1) + 1) * Ncfg - 0 ≤ m := by
      have hrew : (B - uCnt + 1) * Ncfg = (B - (uCnt + 1) + 1) * Ncfg + Ncfg := by
        rw [show B - uCnt + 1 = (B - (uCnt + 1) + 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    have hih := ih (cfgCount_pos _ _ _ _) (by omega) (pre ++ o.toList)
      snapCfg' snapNU' snapD' snapAlt' snapPol' hD'
      (fun hle => by
        simp only [List.length_append] at hle
        simp [snapCfg', snapNU', snapAlt', snapPol', hle])
      (by dsimp only [snapCfg']; split_ifs
          · exact encodeCfg_lt M (hs.step_of_cfgSpace_le _ hsp)
          · exact hSc)
      (by dsimp only [snapNU']; split_ifs <;> omega)
      (by dsimp only [snapAlt']; split_ifs <;> omega)
      (by dsimp only [snapPol']; split_ifs <;> omega) (by omega) m hm_ge
    simpa [List.length_append, List.append_assoc, Nat.add_assoc] using hih

/-- Forward correspondence from `UnivBranchRun` back to `univLeafStep`. -/
public theorem univLeafStep_of_univBranchRun {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B r : ℕ} :
    ∀ {c cEnd : M.Config input} {detCnt uCnt uEnd alt0 pol0 alt1 pol1 : ℕ} {ps : List Bool},
      UnivBranchRun M input S B (cfgCount (Fintype.card State) k input.length S) r
        c cEnd detCnt uCnt uEnd ps alt0 pol0 alt1 pol1 →
      detCnt < cfgCount (Fintype.card State) k input.length S →
      uCnt ≤ B →
      ∀ steps, (B - uCnt + 1) * cfgCount (Fintype.card State) k input.length S - detCnt ≤ steps →
        let Ncfg := cfgCount (Fintype.card State) k input.length S
        let res := (univLeafStep M input S B Ncfg r)^[steps]
          (encodeCfg M S c, (detCnt, (uCnt, (false, true))))
        res.1 = encodeCfg M S cEnd ∧ res.2.2.1 = uEnd ∧
        res.2.2.2.1 = true ∧ res.2.2.2.2 = true := by
  intro c cEnd detCnt uCnt uEnd alt0 pol0 alt1 pol1 ps hrun
  induction hrun with
  | stop_leaf c detCnt uCnt _ _ hs hc =>
    intro hdet hu steps hsteps
    set Ncfg := cfgCount (Fintype.card State) k input.length S
    have hs1 : 1 ≤ steps := by
      have : 1 * Ncfg ≤ (B - uCnt + 1) * Ncfg := Nat.mul_le_mul_right Ncfg (by omega)
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0)
    dsimp only
    rw [Function.iterate_succ_apply]
    have hkd : compactStateKind M (encodeCfg M S c) = 0 := by
      simp only [compactStateKind_encodeCfg, hc]
    have h1 : univLeafStep M input S B Ncfg r (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
        (encodeCfg M S c, (detCnt, (uCnt, (true,
          true)))) := by simp only [univLeafStep_eq]; simp [hkd]
    rw [h1, univLeafStep_fixed _ _ _ _ _ _ _ (by simp) m]; simp
  | stop_exist c st detCnt uCnt _ _ hs hq hk =>
    intro hdet hu steps hsteps
    set Ncfg := cfgCount (Fintype.card State) k input.length S
    have hs1 : 1 ≤ steps := by
      have : 1 * Ncfg ≤ (B - uCnt + 1) * Ncfg := Nat.mul_le_mul_right Ncfg (by omega)
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0)
    dsimp only
    rw [Function.iterate_succ_apply]
    have hkd : compactStateKind M (encodeCfg M S c) = 2 := by
      simp only [compactStateKind_encodeCfg, hq, hk]
    have h1 : univLeafStep M input S B Ncfg r (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
        (encodeCfg M S c, (detCnt, (uCnt, (true,
          true)))) := by simp only [univLeafStep_eq]; simp [hkd]
    rw [h1, univLeafStep_fixed _ _ _ _ _ _ _ (by simp) m]; simp
  | @step_det c cEnd st detCnt uCnt uEnd _ _ _ _ ps hs hq hk hd hsp hrest ih =>
    intro hdet hu steps hsteps
    set Ncfg := cfgCount (Fintype.card State) k input.length S
    have hle_mul : Ncfg ≤ (B - uCnt + 1) * Ncfg := Nat.le_mul_of_pos_left Ncfg (Nat.succ_pos _)
    have hs1 : 1 ≤ steps := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0)
    dsimp only
    rw [Function.iterate_succ_apply]
    have hkd : compactStateKind M (encodeCfg M S c) = 1 := by
      simp only [compactStateKind_encodeCfg, hq, hk]
    have hcs := compactStep_encodeCfg_det M hs hq hk false
    simp only [hsp, ↓reduceIte] at hcs
    have h1 : univLeafStep M input S B Ncfg r (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
        (encodeCfg M S (M.stepDet st c), (detCnt + 1, (uCnt, (false, true)))) := by
      simp only [univLeafStep_eq]; simp [hkd, hd, hcs]
    rw [h1]; exact ih hd hu m (by omega)
  | @step_univ c cEnd st detCnt uCnt uEnd _ _ _ _ ps hs hq hk hu_lt hsp hrest ih =>
    intro hdet hu steps hsteps
    set Ncfg := cfgCount (Fintype.card State) k input.length S
    have hs1 : 1 ≤ steps := by
      have : 1 * Ncfg ≤ (B - uCnt + 1) * Ncfg := Nat.mul_le_mul_right Ncfg (by omega)
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0)
    dsimp only
    rw [Function.iterate_succ_apply]
    set bit : Bool := ((r / 2 ^ (B - 1 - uCnt)) % 2) == 1
    have hkd : compactStateKind M (encodeCfg M S c) = 3 := by
      simp only [compactStateKind_encodeCfg, hq, hk]
    have hcs := compactStep_encodeCfg_branch M hs hq (Or.inr hk) bit
    simp only [hsp, ↓reduceIte] at hcs
    have h1 : univLeafStep M input S B Ncfg r (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
        (encodeCfg M S (M.stepBranch st bit c), (0, (uCnt + 1, (false, true)))) := by
      simp only [univLeafStep_eq]; simp [hkd, hu_lt, bit, hcs]
    rw [h1]
    have hm_ge : (B - (uCnt + 1) + 1) * Ncfg - 0 ≤ m := by
      have hrew : (B - uCnt + 1) * Ncfg = (B - (uCnt + 1) + 1) * Ncfg + Ncfg := by
        rw [show B - uCnt + 1 = (B - (uCnt + 1) + 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    exact ih (cfgCount_pos _ _ _ _) (by omega) m hm_ge

/-! ### Part 1: Forward Universal-Block Theorem (`univBlock_forward`) -/

/-- Inductive forward engine on `ForallCompTree` `T` over a dyadic interval `[lo, hi)`:
simultaneously establishes exact `univScanRun` traversal AND extracts for every leaf `i` of
`T.collectFromUnivBlock` the branch `r_i`, leaf subtree `T_i`, and `UnivBranchRun`! -/
private theorem univBlock_forward_ind {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B c₀ : ℕ} :
    ∀ {c : M.Config input} (T : ForallCompTree M input c), SupportedIn S c → T.workingSpace ≤ S →
      ∀ (uCnt p detCnt alt0 pol0 : ℕ), uCnt + T.conondeterminism ≤ B →
      (p + 1) * 2 ^ (B - uCnt) ≤ 2 ^ B →
      detCnt + T.detPrefixLen < cfgCount (Fintype.card State) k input.length S →
      pol0 < 3 →
      (∀ r, p * 2 ^ (B - uCnt) ≤ r → r < (p + 1) * 2 ^ (B - uCnt) →
        ∃ steps, (B - uCnt + 1) * cfgCount (Fintype.card State) k input.length S - detCnt ≤ steps ∧
          let Ncfg := cfgCount (Fintype.card State) k input.length S
          let s := (univLeafStep M input S B Ncfg r)^[steps]
            (encodeCfg M S c, (detCnt, (uCnt, (false, true))))
          univBranchLeaf M input S B Ncfg c₀ r =
            if s.2.2.2.1 && s.2.2.2.2 then some (s.1, s.2.2.1) else none) →
      let Ncfg := cfgCount (Fintype.card State) k input.length S
      let lo := p * 2 ^ (B - uCnt)
      let hi := (p + 1) * 2 ^ (B - uCnt)
      (∀ cnt, univScanRun M input S B Ncfg c₀ T.collectFromUnivBlock.length (lo, (cnt, true)) =
        (hi, (cnt + T.collectFromUnivBlock.length, true))) ∧
      (∀ (i : ℕ) (hi_lt : i < T.collectFromUnivBlock.length),
        ∃ (r : ℕ) (c_i : M.Config input) (T_i : ForallCompTree M input c_i)
          (ps_i : List Bool) (uEnd alt1 pol1 : ℕ), lo ≤ r ∧ r < hi ∧
          (∀ cnt, univScanRun M input S B Ncfg c₀ i (lo, (cnt, true)) = (r, (cnt + i, true))) ∧
          T.collectFromUnivBlock[i] = T_i.collectFromExistBlock ∧
          (T.Accepting → T_i.Accepting) ∧
          T_i.workingSpace ≤ S ∧
          T_i.stackSize ≤ T.stackSize ∧
          T_i.nondeterminism ≤ T.nondeterminism ∧
          uEnd + T_i.conondeterminism ≤ uCnt + T.conondeterminism ∧
          alt1 + T_i.alternationAux (domPolToOption pol1) ≤
            alt0 + T.alternationAux (domPolToOption pol0) ∧
          pol1 < 3 ∧
          UnivBranchRun M input S B Ncfg r c c_i detCnt uCnt uEnd ps_i alt0 pol0 alt1 pol1) := by
  intro c T
  induction T with
  | @leaf c h =>
    intro hsupp hsp uCnt p detCnt alt0 pol0 hB hp hdet hpol0 hagree Ncfg lo hi
    have hlo_lt : lo < hi := by
      dsimp only [lo, hi]; have := Nat.two_pow_pos (B - uCnt); nlinarith
    have hltB : lo < 2 ^ B := lt_of_lt_of_le hlo_lt hp
    have hu_le : uCnt ≤ B := by simp [ForallCompTree.conondeterminism_leaf] at hB; omega
    have hdet_lt : detCnt < Ncfg := by simp [ForallCompTree.detPrefixLen_leaf] at hdet; omega
    have hbr_run : UnivBranchRun M input S B Ncfg lo c c detCnt uCnt uCnt [] alt0 pol0 alt0 pol0 :=
      .stop_leaf c detCnt uCnt alt0 pol0 hsupp h
    have hbr_eq : univBranchLeaf M input S B Ncfg c₀ lo = some (encodeCfg M S c, uCnt) := by
      obtain ⟨steps, hst, ha⟩ := hagree lo le_rfl hlo_lt
      obtain ⟨h1, h2, h3, h4⟩ :=
        univLeafStep_of_univBranchRun M hbr_run hdet_lt hu_le steps hst
      dsimp only at ha; rw [h1, h2, h3, h4] at ha; simpa using ha
    refine ⟨fun cnt => ?_, fun i hi_lt => ?_⟩
    · simp only [ForallCompTree.collectFromUnivBlock_leaf,
      List.length_singleton, univScanRun_zero, univScanRun_succ,
        univScanStep_eq, Bool.not_true, Bool.false_or, decide_eq_true_eq,
        show ¬ 2 ^ B ≤ lo by omega, ↓reduceIte, hbr_eq]
      congr 1; dsimp only [lo, hi]; ring
    · have hi0 : i = 0 := by simp [ForallCompTree.collectFromUnivBlock_leaf] at hi_lt; omega
      subst hi0
      exact ⟨lo, c, .leaf h, [], uCnt, alt0, pol0, le_rfl, hlo_lt,
        fun cnt => by simp [univScanRun_zero], rfl, id, hsp, le_rfl, le_rfl, le_rfl, le_rfl, hpol0,
        hbr_run⟩
  | @exist c q hq hk b ch _ =>
    intro hsupp hsp uCnt p detCnt alt0 pol0 hB hp hdet hpol0 hagree Ncfg lo hi
    have hlo_lt : lo < hi := by
      dsimp only [lo, hi]; have := Nat.two_pow_pos (B - uCnt); nlinarith
    have hltB : lo < 2 ^ B := lt_of_lt_of_le hlo_lt hp
    have hu_le : uCnt ≤ B := by simp [ForallCompTree.conondeterminism_exist] at hB; omega
    have hdet_lt : detCnt < Ncfg := by simp [ForallCompTree.detPrefixLen_exist] at hdet; omega
    have hbr_run : UnivBranchRun M input S B Ncfg lo c c detCnt uCnt uCnt [] alt0 pol0 alt0 pol0 :=
      .stop_exist c q detCnt uCnt alt0 pol0 hsupp hq hk
    have hbr_eq : univBranchLeaf M input S B Ncfg c₀ lo = some (encodeCfg M S c, uCnt) := by
      obtain ⟨steps, hst, ha⟩ := hagree lo le_rfl hlo_lt
      obtain ⟨h1, h2, h3, h4⟩ :=
        univLeafStep_of_univBranchRun M hbr_run hdet_lt hu_le steps hst
      dsimp only at ha; rw [h1, h2, h3, h4] at ha; simpa using ha
    refine ⟨fun cnt => ?_, fun i hi_lt => ?_⟩
    · simp only [ForallCompTree.collectFromUnivBlock_exist,
      List.length_singleton, univScanRun_zero, univScanRun_succ,
        univScanStep_eq, Bool.not_true, Bool.false_or, decide_eq_true_eq,
        show ¬ 2 ^ B ≤ lo by omega, ↓reduceIte, hbr_eq]
      congr 1; dsimp only [lo, hi]; ring
    · have hi0 : i = 0 := by simp [ForallCompTree.collectFromUnivBlock_exist] at hi_lt; omega
      subst hi0
      exact ⟨lo, c, .exist hq hk b ch, [], uCnt, alt0, pol0, le_rfl, hlo_lt,
        fun cnt => by simp [univScanRun_zero], rfl, id, hsp, le_rfl, le_rfl, le_rfl, le_rfl, hpol0,
        hbr_run⟩
  | @det c q hq hk ch ih =>
    intro hsupp hsp uCnt p detCnt alt0 pol0 hB hp hdet hpol0 hagree Ncfg lo hi
    simp only [ForallCompTree.workingSpace_det, max_le_iff] at hsp
    have hsp_next : AROSM.cfgSpace (M.stepDet q c) ≤ S := by
      cases ch <;> simp only [ForallCompTree.workingSpace_leaf, ForallCompTree.workingSpace_det,
        ForallCompTree.workingSpace_exist, ForallCompTree.workingSpace_univ,
        max_le_iff] at hsp <;> tauto
    have hsupp' := hsupp.step_of_cfgSpace_le _ hsp_next
    have hdet' : detCnt + 1 + ch.detPrefixLen < Ncfg := by
      simp only [ForallCompTree.detPrefixLen_det] at hdet; omega
    have hB' : uCnt + ch.conondeterminism ≤ B := by simpa [ForallCompTree.conondeterminism_leaf,
      ForallCompTree.conondeterminism_det, ForallCompTree.conondeterminism_exist,
      ForallCompTree.conondeterminism_univ] using hB
    have hkd : compactStateKind M (encodeCfg M S c) = 1 := by
      simp only [compactStateKind_encodeCfg, hq, hk]
    have hcs := compactStep_encodeCfg_det M hsupp hq hk false
    simp only [hsp_next, ↓reduceIte] at hcs
    have hagree' : ∀ r, lo ≤ r → r < hi →
        ∃ steps, (B - uCnt + 1) * Ncfg - (detCnt + 1) ≤ steps ∧
          let s := (univLeafStep M input S B Ncfg r)^[steps]
            (encodeCfg M S (M.stepDet q c), (detCnt + 1, (uCnt, (false, true))))
          univBranchLeaf M input S B Ncfg c₀ r =
            if s.2.2.2.1 && s.2.2.2.2 then some (s.1, s.2.2.1) else none := by
      intro r hlo hhi
      obtain ⟨steps, hst, h1⟩ := hagree r hlo hhi
      have hle_mul : Ncfg ≤ (B - uCnt + 1) * Ncfg := Nat.le_mul_of_pos_left Ncfg (Nat.succ_pos _)
      have hdet_lt : detCnt + 1 < Ncfg := by omega
      dsimp only [Ncfg] at hle_mul hdet_lt hst ⊢
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0)
      refine ⟨m, by omega, ?_⟩
      dsimp only at h1 ⊢; rw [Function.iterate_succ_apply] at h1
      have hstep1 : univLeafStep M input S B Ncfg r
          (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
          (encodeCfg M S (M.stepDet q c), (detCnt + 1, (uCnt, (false, true)))) := by
        simp only [univLeafStep_eq]; dsimp only [Ncfg]; simp [hkd, hdet_lt, hcs]
      rw [hstep1] at h1; exact h1
    obtain ⟨hscan, hleaf⟩ :=
      ih hsupp' hsp.2 uCnt p (detCnt + 1) alt0 pol0 hB' hp hdet' hpol0 hagree'
    refine ⟨by simpa [ForallCompTree.collectFromUnivBlock_leaf,
      ForallCompTree.collectFromUnivBlock_det, ForallCompTree.collectFromUnivBlock_exist,
      ForallCompTree.collectFromUnivBlock_univ] using hscan, fun i hi_lt => ?_⟩
    obtain ⟨r, c_i, T_i, ps_i, uEnd, alt1, pol1, hlo, hhi, hri, hcol, hacc, hw, hst, hnd, hco,
      halt, hp1, hrun⟩ := hleaf i (by simpa [ForallCompTree.collectFromUnivBlock_leaf,
        ForallCompTree.collectFromUnivBlock_det, ForallCompTree.collectFromUnivBlock_exist,
        ForallCompTree.collectFromUnivBlock_univ] using hi_lt)
    exact ⟨r, c_i, T_i, (M.trDet q c.inputSymbol c.workTapeSymbols).output.toList ++ ps_i,
      uEnd, alt1, pol1, hlo, hhi, hri, hcol, fun ha => hacc ha, hw, hst.trans (le_max_right _ _),
      by simpa [ForallCompTree.nondeterminism_leaf, ForallCompTree.nondeterminism_det,
        ForallCompTree.nondeterminism_exist, ForallCompTree.nondeterminism_univ] using hnd,
      by simpa [ForallCompTree.conondeterminism_leaf, ForallCompTree.conondeterminism_det,
        ForallCompTree.conondeterminism_exist, ForallCompTree.conondeterminism_univ] using hco,
      by simpa [ForallCompTree.alternationAux_leaf, ForallCompTree.alternationAux_det,
        ForallCompTree.alternationAux_exist, ForallCompTree.alternationAux_univ] using halt, hp1,
      .step_det hsupp hq hk (by omega) hsp_next hrun⟩
  | @univ c q hq hk l rt ihl ihr =>
    intro hsupp hsp uCnt p detCnt alt0 pol0 hB hp hdet hpol0 hagree Ncfg lo hi
    simp only [ForallCompTree.workingSpace_univ, max_le_iff] at hsp
    simp only [ForallCompTree.conondeterminism_univ] at hB
    have hu_lt : uCnt < B := by omega
    have hsp_l : AROSM.cfgSpace (M.stepBranch q false c) ≤ S := by
      cases l <;> simp only [ForallCompTree.workingSpace_leaf, ForallCompTree.workingSpace_det,
        ForallCompTree.workingSpace_exist, ForallCompTree.workingSpace_univ,
        max_le_iff] at hsp <;> tauto
    have hsp_r : AROSM.cfgSpace (M.stepBranch q true c) ≤ S := by
      cases rt <;> simp only [ForallCompTree.workingSpace_leaf, ForallCompTree.workingSpace_det,
        ForallCompTree.workingSpace_exist, ForallCompTree.workingSpace_univ,
        max_le_iff] at hsp <;> tauto
    have hsupp_l := hsupp.step_of_cfgSpace_le _ hsp_l
    have hsupp_r := hsupp.step_of_cfgSpace_le _ hsp_r
    have hB_l : uCnt + 1 + l.conondeterminism ≤ B := by
      have := le_max_left l.conondeterminism rt.conondeterminism; omega
    have hB_r : uCnt + 1 + rt.conondeterminism ≤ B := by
      have := le_max_right l.conondeterminism rt.conondeterminism; omega
    have hdet_l : 0 + l.detPrefixLen < Ncfg := by
      simpa using l.detPrefixLen_lt_cfgCount hsupp_l hsp.2.1
    have hdet_r : 0 + rt.detPrefixLen < Ncfg := by
      simpa using rt.detPrefixLen_lt_cfgCount hsupp_r hsp.2.2
    have hsplit_exp : B - uCnt = (B - (uCnt + 1)) + 1 := by omega
    set h := B - (uCnt + 1)
    have hlo_eq : 2 * p * 2 ^ h = lo := by dsimp only [lo]; rw [hsplit_exp, pow_succ]; ring
    have hmid_eq : (2 * p + 1) * 2 ^ h = lo + 2 ^ h := by
      dsimp only [lo]; rw [hsplit_exp, pow_succ]; ring
    have hhi_eq : (2 * p + 2) * 2 ^ h = hi := by dsimp only [hi]; rw [hsplit_exp, pow_succ]; ring
    have hmid_le_hi : (2 * p + 1) * 2 ^ h ≤ hi := by
      rw [← hhi_eq]; exact Nat.mul_le_mul_right _ (by omega)
    have hlo_le_mid : lo ≤ (2 * p + 1) * 2 ^ h := by
      rw [← hlo_eq]; exact Nat.mul_le_mul_right _ (by omega)
    have hp_l : (2 * p + 1) * 2 ^ h ≤ 2 ^ B := hmid_le_hi.trans hp
    have hp_r : (2 * p + 1 + 1) * 2 ^ h ≤ 2 ^ B := by
      rw [show 2 * p + 1 + 1 = 2 * p + 2 by omega, hhi_eq]; exact hp
    have hkd : compactStateKind M (encodeCfg M S c) = 3 := by
      simp only [compactStateKind_encodeCfg, hq, hk]
    have hdet_lt : detCnt < Ncfg := by simp [ForallCompTree.detPrefixLen_univ] at hdet; omega
    have hagree_l : ∀ r, (2 * p) * 2 ^ h ≤ r → r < (2 * p + 1) * 2 ^ h →
        ∃ steps, (B - (uCnt + 1) + 1) * Ncfg - 0 ≤ steps ∧
          let s := (univLeafStep M input S B Ncfg r)^[steps]
            (encodeCfg M S (M.stepBranch q false c), (0, (uCnt + 1, (false, true))))
          univBranchLeaf M input S B Ncfg c₀ r =
            if s.2.2.2.1 && s.2.2.2.2 then some (s.1, s.2.2.1) else none := by
      intro r hlo hhi
      have hlo' : lo ≤ r := by rw [← hlo_eq]; exact hlo
      obtain ⟨steps, hst, h1⟩ := hagree r hlo' (lt_of_lt_of_le hhi hmid_le_hi)
      have hrew : (B - uCnt + 1) * Ncfg = (B - (uCnt + 1) + 1) * Ncfg + Ncfg := by
        rw [show B - uCnt + 1 = (B - (uCnt + 1) + 1) + 1 by omega, Nat.add_mul, one_mul]
      have hst' : (B - (uCnt + 1) + 1) * Ncfg + 1 ≤ steps := by rw [hrew] at hst; omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0)
      refine ⟨m, by omega, ?_⟩
      dsimp only at h1 ⊢; rw [Function.iterate_succ_apply] at h1
      have hbit : (r / 2 ^ (B - 1 - uCnt)) % 2 = 0 := by
        rw [show B - 1 - uCnt = h by omega]
        exact dyadic_bit_left (q := p)
          (by rw [← hsplit_exp]; change lo ≤ r; rw [← hlo_eq]; exact hlo)
          (by rw [← hsplit_exp]; change r < lo + 2 ^ h; rw [← hmid_eq]; exact hhi)
      have hcs := compactStep_encodeCfg_branch M hsupp hq (Or.inr hk) false
      simp only [hsp_l, ↓reduceIte] at hcs
      have hstep1 : univLeafStep M input S B Ncfg r
          (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
          (encodeCfg M S (M.stepBranch q false c), (0, (uCnt + 1, (false, true)))) := by
        simp only [univLeafStep_eq]; simp [hkd, hu_lt, hbit, hcs]
      rw [hstep1] at h1; exact h1
    have hagree_r : ∀ r, (2 * p + 1) * 2 ^ h ≤ r → r < (2 * p + 1 + 1) * 2 ^ h →
        ∃ steps, (B - (uCnt + 1) + 1) * Ncfg - 0 ≤ steps ∧
          let s := (univLeafStep M input S B Ncfg r)^[steps]
            (encodeCfg M S (M.stepBranch q true c), (0, (uCnt + 1, (false, true))))
          univBranchLeaf M input S B Ncfg c₀ r =
            if s.2.2.2.1 && s.2.2.2.2 then some (s.1, s.2.2.1) else none := by
      intro r hlo hhi
      have hhi' : r < hi := by
        rw [← hhi_eq]; simpa [show 2 * p + 1 + 1 = 2 * p + 2 by omega] using hhi
      obtain ⟨steps, hst, h1⟩ := hagree r (hlo_le_mid.trans hlo) hhi'
      have hrew : (B - uCnt + 1) * Ncfg = (B - (uCnt + 1) + 1) * Ncfg + Ncfg := by
        rw [show B - uCnt + 1 = (B - (uCnt + 1) + 1) + 1 by omega, Nat.add_mul, one_mul]
      have hst' : (B - (uCnt + 1) + 1) * Ncfg + 1 ≤ steps := by rw [hrew] at hst; omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0)
      refine ⟨m, by omega, ?_⟩
      dsimp only at h1 ⊢; rw [Function.iterate_succ_apply] at h1
      have hbit : (r / 2 ^ (B - 1 - uCnt)) % 2 = 1 := by
        rw [show B - 1 - uCnt = h by omega]
        exact dyadic_bit_right (q := p)
          (by rw [← hsplit_exp]; change lo + 2 ^ h ≤ r; rw [← hmid_eq]; exact hlo)
          (by rw [← hsplit_exp]; exact hhi')
      have hcs := compactStep_encodeCfg_branch M hsupp hq (Or.inr hk) true
      simp only [hsp_r, ↓reduceIte] at hcs
      have hstep1 : univLeafStep M input S B Ncfg r
          (encodeCfg M S c, (detCnt, (uCnt, (false, true)))) =
          (encodeCfg M S (M.stepBranch q true c), (0, (uCnt + 1, (false, true)))) := by
        simp only [univLeafStep_eq]; simp [hkd, hu_lt, hbit, hcs]
      rw [hstep1] at h1; exact h1
    set alt' := alt0 + if pol0 = 2 then 0 else 1
    obtain ⟨hscan_l, hleaf_l⟩ := ihl hsupp_l hsp.2.1 (uCnt + 1) (2 * p) 0 alt' 2 hB_l hp_l hdet_l
      (by omega) hagree_l
    obtain ⟨hscan_r, hleaf_r⟩ :=
      ihr hsupp_r hsp.2.2 (uCnt + 1) (2 * p + 1) 0 alt' 2 hB_r hp_r hdet_r
      (by omega) hagree_r
    have hpol_eq : (if domPolToOption pol0 = some true then 0 else 1) =
        (if pol0 = 2 then 0 else 1) := by
      match pol0 with | 0 => rfl | 1 => rfl | 2 => rfl | n + 3 => omega
    refine ⟨fun cnt => ?_, fun i hi_lt => ?_⟩
    · simp only [ForallCompTree.collectFromUnivBlock_univ, List.length_append]
      rw [univScanRun_add, ← hlo_eq, hscan_l cnt, hscan_r (cnt + l.collectFromUnivBlock.length),
        show 2 * p + 1 + 1 = 2 * p + 2 by omega, hhi_eq, Nat.add_assoc]
    · simp only [ForallCompTree.collectFromUnivBlock_univ, List.length_append] at hi_lt
      by_cases hside : i < l.collectFromUnivBlock.length
      · obtain ⟨r, c_i, T_i, ps_i, uEnd, alt1, pol1, hlo_r, hhi_r, hri, hcol, hacc, hw, hst, hnd,
          hco, halt, hp1, hrun⟩ := hleaf_l i hside
        have hbit : (((r / 2 ^ (B - 1 - uCnt)) % 2) == 1) = false := by
          rw [show B - 1 - uCnt = h by omega, dyadic_bit_left (q := p)
              (by rw [← hsplit_exp]; change lo ≤ r; rw [← hlo_eq]; exact hlo_r)
              (by rw [← hsplit_exp]; change r < lo + 2 ^ h; rw [← hmid_eq]; exact hhi_r)]
          rfl
        refine ⟨r, c_i, T_i,
          (M.trBranch q false c.inputSymbol c.workTapeSymbols).output.toList ++ ps_i,
          uEnd, alt1, pol1, by rw [← hlo_eq]; exact hlo_r, lt_of_lt_of_le hhi_r hmid_le_hi,
          fun cnt => by rw [← hlo_eq]; exact hri cnt, by simp only [
            ForallCompTree.collectFromUnivBlock_univ, List.getElem_append_left hside, hcol],
          fun ha => hacc ha.1, hw,
          hst.trans ((le_max_left _ _).trans (le_max_right _ _)), hnd.trans (le_max_left _ _),
          by simp only [ForallCompTree.conondeterminism_univ]; have :=
            le_max_left l.conondeterminism rt.conondeterminism; omega,
          by
            simp only [ForallCompTree.alternationAux_univ, hpol_eq]
            dsimp only [alt'] at halt
            rw [show domPolToOption 2 = some true from rfl] at halt
            have := le_max_left (l.alternationAux (some true)) (rt.alternationAux (some true))
            omega, hp1, ?_⟩
        have hrun' : UnivBranchRun M input S B Ncfg r
            (M.stepBranch q (((r / 2 ^ (B - 1 - uCnt)) % 2) == 1) c) c_i 0 (uCnt + 1) uEnd ps_i
            alt' 2 alt1 pol1 := by rw [hbit]; exact hrun
        have hsp' : AROSM.cfgSpace (M.stepBranch q (((r / 2 ^ (B - 1 - uCnt)) % 2) == 1) c) ≤
          S := by
          rw [hbit]; exact hsp_l
        have := UnivBranchRun.step_univ (detCnt := detCnt) hsupp hq hk hu_lt hsp' hrun'
        simpa [hbit] using this
      · have hi_r : i - l.collectFromUnivBlock.length < rt.collectFromUnivBlock.length := by omega
        obtain ⟨r, c_i, T_i, ps_i, uEnd, alt1, pol1, hlo_r, hhi_r, hri, hcol, hacc, hw, hst, hnd,
          hco, halt, hp1, hrun⟩ := hleaf_r (i - l.collectFromUnivBlock.length) hi_r
        have hhi_r' : r < hi := by
          rw [← hhi_eq]; simpa [show 2 * p + 1 + 1 = 2 * p + 2 by omega] using hhi_r
        have hbit : (((r / 2 ^ (B - 1 - uCnt)) % 2) == 1) = true := by
          rw [show B - 1 - uCnt = h by omega, dyadic_bit_right (q := p)
              (by rw [← hsplit_exp]; change lo + 2 ^ h ≤ r; rw [← hmid_eq]; exact hlo_r)
              (by rw [← hsplit_exp]; exact hhi_r')]
          rfl
        refine ⟨r, c_i, T_i,
          (M.trBranch q true c.inputSymbol c.workTapeSymbols).output.toList ++ ps_i,
          uEnd, alt1, pol1, hlo_le_mid.trans hlo_r, hhi_r', fun cnt => by
            have hsplit_i : i =
              l.collectFromUnivBlock.length + (i - l.collectFromUnivBlock.length) := by
              omega
            rw [hsplit_i, univScanRun_add, ← hlo_eq, hscan_l cnt, hri (cnt +
              l.collectFromUnivBlock.length)]
            congr 1; congr 1; omega, by simp only [ForallCompTree.collectFromUnivBlock_univ,
            List.getElem_append_right (by omega : l.collectFromUnivBlock.length ≤ i), hcol],
          fun ha => hacc ha.2, hw,
          hst.trans ((le_max_right _ _).trans (le_max_right _ _)), hnd.trans (le_max_right _ _),
          by simp only [ForallCompTree.conondeterminism_univ]; have :=
            le_max_right l.conondeterminism rt.conondeterminism; omega,
          by
            simp only [ForallCompTree.alternationAux_univ, hpol_eq]
            dsimp only [alt'] at halt
            rw [show domPolToOption 2 = some true from rfl] at halt
            have := le_max_right (l.alternationAux (some true)) (rt.alternationAux (some true))
            omega, hp1, ?_⟩
        have hrun' : UnivBranchRun M input S B Ncfg r
            (M.stepBranch q (((r / 2 ^ (B - 1 - uCnt)) % 2) == 1) c) c_i 0 (uCnt + 1) uEnd ps_i
            alt' 2 alt1 pol1 := by rw [hbit]; exact hrun
        have hsp' : AROSM.cfgSpace (M.stepBranch q (((r / 2 ^ (B - 1 - uCnt)) % 2) == 1) c) ≤
          S := by
          rw [hbit]; exact hsp_r
        have := UnivBranchRun.step_univ (detCnt := detCnt) hsupp hq hk hu_lt hsp' hrun'
        simpa [hbit] using this

/-- **Forward Universal-Block Theorem**: given any resource-bounded `ForallCompTree` `T` rooted at
`c` (`encodeCfg M S c = q.cfg`, `c.output.length = q.stackLen`, `A = K * L`, `1 ≤ K`),
`univBlockLeafCount` returns `some T.collectFromUnivBlock.length`, and for every child index
`i < T.collectFromUnivBlock.length`, the `K` guided entries `q_1, ..., q_K` succeed, are valid,
partition `ps_i`, and end at the `i`-th leaf subtree `T_i` with
`T.collectFromUnivBlock[i] = T_i.collectFromExistBlock`! -/
public theorem univBlock_forward {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B L K Alt : ℕ}
    (hK : 1 ≤ K) {c : M.Config input} (T : ForallCompTree M input c)
    {q : DomTuple}
    (hsupp : SupportedIn S c) (hcfg : encodeCfg M S c = q.cfg)
    (hstk : c.output.length = q.stackLen) (hpol : q.pol < 3)
    (hsp : T.workingSpace ≤ S)
    (hB : q.nU + T.conondeterminism ≤ B)
    (hA_stk : T.stackSize ≤ K * L)
    (hA_nd : q.nE + T.nondeterminism ≤ K * L)
    (hAlt : q.alt + T.alternationAux (domPolToOption q.pol) ≤ Alt) :
    let Ncfg := cfgCount (Fintype.card State) k input.length S
    univBlockLeafCount M input S B Ncfg q.cfg = some T.collectFromUnivBlock.length ∧
    ∀ (i : ℕ) (hi_lt : i < T.collectFromUnivBlock.length),
      ∃ (c_i : M.Config input) (T_i : ForallCompTree M input c_i)
        (qs : Fin K → DomTuple), T.collectFromUnivBlock[i] = T_i.collectFromExistBlock ∧
        SupportedIn S c_i ∧
        (T.Accepting → T_i.Accepting) ∧
        T_i.workingSpace ≤ S ∧
        T_i.stackSize ≤ K * L ∧
        (qs ⟨K - 1, by omega⟩).nE + T_i.nondeterminism ≤ K * L ∧
        (qs ⟨K - 1, by omega⟩).nU + T_i.conondeterminism ≤ B ∧
        (qs ⟨K - 1, by omega⟩).alt +
          T_i.alternationAux (domPolToOption (qs ⟨K - 1, by omega⟩).pol) ≤
          Alt ∧
        (qs ⟨K - 1, by omega⟩).cfg = encodeCfg M S c_i ∧
        c_i.output = c.output ++ (List.ofFn fun j : Fin K => decPush (qs j).push).flatten ∧
        (∀ j : Fin K, guidedEntry M input S B Ncfg L (K * L) Alt q i (j.1 + 1) = some (qs j) ∧
          (qs j).IsValid Ncfg L (K * L) B Alt ∧
          (qs j).stackLen =
            (if _ : j.1 = 0 then q.stackLen else (qs ⟨j.1 - 1, by omega⟩).stackLen) +
              pushLen (qs j).push) := by
  set Ncfg := cfgCount (Fintype.card State) k input.length S
  have hlen_le : T.collectFromUnivBlock.length ≤ 2 ^ B := by
    have h1 : T.collectFromUnivBlock.length ≤ T.contraction.numLeaves := by
      have hsum : ∀ l : List OrderedTree, l.length ≤ (l.map OrderedTree.numLeaves).sum := by
        intro l; induction l with
        | nil => simp
        | cons a as ih =>
          have hpos : 1 ≤ a.numLeaves := OrderedTree.one_le_numLeaves a
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      cases hcs : T.collectFromUnivBlock with
      | nil => simp
      | cons a as =>
        simp only [ForallCompTree.contraction_eq]
        rw [hcs, OrderedTree.numLeaves_node_of_ne_nil (List.cons_ne_nil a as)]
        exact hsum (a :: as)
    exact h1.trans ((ForallCompTree.contraction_numLeaves_le T).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hagree0 : ∀ r, 0 * 2 ^ (B - 0) ≤ r → r < (0 + 1) * 2 ^ (B - 0) →
      ∃ steps, (B - 0 + 1) * Ncfg - 0 ≤ steps ∧
        let s := (univLeafStep M input S B Ncfg r)^[steps] (encodeCfg M S c, (0, (0, (false,
          true))))
        univBranchLeaf M input S B Ncfg (encodeCfg M S c) r =
          if s.2.2.2.1 && s.2.2.2.2 then some (s.1, s.2.2.1) else none :=
    fun _ _ _ => ⟨(B + 1) * Ncfg, by simp, rfl⟩
  obtain ⟨hscan, hleaf⟩ := univBlock_forward_ind M (B := B) (c₀ := encodeCfg M S c) T hsupp hsp
    0 0 0 q.alt q.pol (by omega) (by simp)
    (by simpa using T.detPrefixLen_lt_cfgCount hsupp hsp) hpol hagree0
  simp only [Nat.sub_zero, zero_mul, zero_add, one_mul] at hscan hleaf
  constructor
  · rw [← hcfg]; simp only [univBlockLeafCount_eq]
    rw [show 2 ^ B + 1 = T.collectFromUnivBlock.length + (2 ^ B + 1 - T.collectFromUnivBlock.length)
      by omega, univScanRun_add, hscan 0,
      univScanStep_none_of M input S B Ncfg (encodeCfg M S c) _ (by simp)]
    simp
  · intro i hi_lt
    obtain ⟨r, c_i, T_i, ps_i, uEnd, alt1, pol1, hlo_r, hhi_r, hri, hcol, hacc, hw_i, hst_i,
      hnd_i, hco_i, halt_i, hp1, hrun⟩ := hleaf i hi_lt
    have hith : univBlockIthBranch M input S B Ncfg q.cfg i = some r := by
      rw [← hcfg]; simp only [univBlockIthBranch_eq]
      rw [hri 0]; simp [hhi_r]
    have hci_out : c_i.output = c.output ++ ps_i := hrun.output_eq
    have hci_len : c_i.output.length ≤ K * L := by
      have h1 : c_i.output.length ≤ T_i.stackSize := by
        cases T_i <;> simp [ForallCompTree.stackSize_leaf, ForallCompTree.stackSize_det,
          ForallCompTree.stackSize_exist, ForallCompTree.stackSize_univ]
      exact h1.trans (hst_i.trans hA_stk)
    have hps_le : q.stackLen + ps_i.length ≤ K * L := by
      rw [hci_out, List.length_append, hstk] at hci_len; exact hci_len
    have hu_end_le : q.nU + uEnd ≤ B := by omega
    have halt_end_le : alt1 ≤ Alt := by omega
    let qs : Fin K → DomTuple := fun j =>
      { cfg := ((guidedStep M input S B (cfgCount (Fintype.card State) k input.length S) L
            (j.1 + 1) q.nU q.stackLen r)^[(B + 1) * Ncfg]
          ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
           ((q.cfg, (1, (q.nU, (q.stackLen, (q.alt, q.pol))))), (false, true)))).2.1.1
        push := encPushWord ((ps_i.drop (j.1 * L)).take L)
        nE := q.nE
        nU := ((guidedStep M input S B (cfgCount (Fintype.card State) k input.length S) L
            (j.1 + 1) q.nU q.stackLen r)^[(B + 1) * Ncfg]
          ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
           ((q.cfg, (1, (q.nU, (q.stackLen, (q.alt, q.pol))))), (false, true)))).2.1.2.2.1
        stackLen := q.stackLen + min ps_i.length ((j.1 + 1) * L)
        alt := ((guidedStep M input S B (cfgCount (Fintype.card State) k input.length S) L
            (j.1 + 1) q.nU q.stackLen r)^[(B + 1) * Ncfg]
          ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
           ((q.cfg, (1, (q.nU, (q.stackLen, (q.alt, q.pol))))), (false, true)))).2.1.2.2.2.2.1
        pol := ((guidedStep M input S B (cfgCount (Fintype.card State) k input.length S) L
            (j.1 + 1) q.nU q.stackLen r)^[(B + 1) * Ncfg]
          ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
           ((q.cfg, (1, (q.nU, (q.stackLen, (q.alt, q.pol))))), (false, true)))).2.1.2.2.2.2.2 }
    have hg (j : Fin K) := guidedStep_of_univBranchRun M (L := L) (j := j.1 + 1) (nU0 := q.nU)
      (d0 := q.stackLen) (Nat.succ_pos _) hrun (cfgCount_pos _ _ _ _) (Nat.zero_le B) []
      (encodeCfg M S c) q.nU q.stackLen q.alt q.pol (by simp)
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (encodeCfg_lt M hsupp) (by omega) le_rfl hpol hpol
      ((B + 1) * Ncfg) (by dsimp only [Ncfg]; simp only [Nat.sub_zero]; exact le_rfl)
    have hlast := (hg ⟨K - 1, by omega⟩).2.2.2.2.2.2.2.2.2.2.2.2.2 (by
      simp only [List.length_nil, zero_add, show K - 1 + 1 = K by omega]; omega)
    simp only [hcfg, List.drop_nil, List.take_nil, encPush_nil, List.length_nil] at hlast
    refine ⟨c_i, T_i, qs, hcol, hrun.supported_end, hacc, hw_i, hst_i.trans hA_stk,
      by dsimp only [qs]; omega, by dsimp only [qs]; rw [hlast.2.1]; omega,
      by dsimp only [qs]; rw [hlast.2.2.1, hlast.2.2.2]; omega,
      by dsimp only [qs]; exact hlast.1, ?_, fun j => ?_⟩
    · rw [hci_out]
      congr 1
      have hfn : (fun j : Fin K => decPush (qs j).push) =
          fun j : Fin K => (ps_i.drop (j.1 * L)).take L := by
        funext j; simp only [qs, decPush_encPush]
      rw [hfn, chunks_take_drop_flatten, List.take_of_length_le (by omega)]
    · have hgj := hg j
      simp only [hcfg, List.drop_nil, List.take_nil, encPush_nil, List.length_nil, zero_add,
        List.nil_append, Nat.add_sub_cancel] at hgj
      have hge : guidedEntry M input S B Ncfg L (K * L) Alt q i (j.1 + 1) = some (qs j) := by
        simp only [guidedEntry_eq]
        rw [hith]
        have hcond_ge :
            (((guidedStep M input S B (cfgCount (Fintype.card State) k input.length S) L
                (j.1 + 1) q.nU q.stackLen r)^[(B + 1) * Ncfg]
              ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
               ((q.cfg, (1, (q.nU, (q.stackLen, (q.alt, q.pol))))), (false, true)))).2.2.2 &&
             ((guidedStep M input S B (cfgCount (Fintype.card State) k input.length S) L
                (j.1 + 1) q.nU q.stackLen r)^[(B + 1) * Ncfg]
              ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
               ((q.cfg, (1, (q.nU, (q.stackLen, (q.alt, q.pol))))), (false, true)))).2.2.1 &&
             decide (q.nU + ((guidedStep M input S B (cfgCount (Fintype.card State) k input.length
               S) L (j.1 + 1) q.nU q.stackLen r)^[(B + 1) * Ncfg]
              ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
               ((q.cfg, (1, (q.nU, (q.stackLen, (q.alt, q.pol))))), (false, true)))).1.2.2.1 ≤ B) &&
             decide (q.stackLen + ((guidedStep M input S B (cfgCount (Fintype.card State) k
               input.length S) L (j.1 + 1) q.nU q.stackLen r)^[(B + 1) * Ncfg]
              ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
               ((q.cfg, (1, (q.nU, (q.stackLen, (q.alt, q.pol))))), (false, true)))).1.2.2.2.1 ≤
               K * L) &&
             decide (((guidedStep M input S B (cfgCount (Fintype.card State) k input.length S) L
                (j.1 + 1) q.nU q.stackLen r)^[(B + 1) * Ncfg]
              ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
               ((q.cfg, (1, (q.nU, (q.stackLen, (q.alt, q.pol))))), (false, true)))).1.2.2.2.2.1 ≤
               Alt)) = true := by
          simp [hgj.1, hgj.2.1, hgj.2.2.2.1, hgj.2.2.2.2.1, hgj.2.2.2.2.2.1,
            hu_end_le, hps_le, halt_end_le]
        dsimp only [Ncfg] at hcond_ge ⊢
        rw [ite_eq_left_iff.mpr fun h => absurd hcond_ge h]
        congr 1
        ext
        · rfl
        · exact hgj.2.2.2.2.2.2.2.1
        · rfl
        · rfl
        · exact hgj.2.2.2.2.2.2.2.2.1
        · rfl
        · rfl
      have hnu_le := hgj.2.2.2.2.2.2.2.2.2.2.1
      have halt_le := hgj.2.2.2.2.2.2.2.2.2.2.2.1
      refine ⟨hge, ⟨⟨hgj.2.2.2.2.2.2.2.2.2.1, encPush_lt_two_pow (by simp),
        by dsimp only [qs]; omega,
        by dsimp only [qs]; omega, by dsimp only [qs]; omega, by dsimp only [qs]; omega,
        hgj.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, one_le_encPush _, ?_⟩, ?_⟩
      · dsimp only [qs]; rw [pushLen_encPush, List.length_take, List.length_drop]
        have hmul : (j.1 + 1) * L = j.1 * L + L := by rw [Nat.add_mul, one_mul]
        omega
      · dsimp only [qs]; rw [pushLen_encPush, List.length_take, List.length_drop]
        by_cases h0 : j.1 = 0
        · simp only [h0, ↓reduceDIte, zero_mul, Nat.sub_zero, zero_add, one_mul]; omega
        · simp only [h0, ↓reduceDIte, show j.1 - 1 + 1 = j.1 by omega]
          have hmul : (j.1 + 1) * L = j.1 * L + L := by rw [Nat.add_mul, one_mul]
          omega

end Papers.arxiv_2208_12543
