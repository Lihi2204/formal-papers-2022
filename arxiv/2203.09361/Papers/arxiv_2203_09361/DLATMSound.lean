module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.DLBase
public import Papers.arxiv_2203_09361.DLBaseAPI
import Mathlib.Tactic.Linarith

/-!
# Abstract ATM Soundness Theorem for `atmDLGCIs`

This module proves the shared abstract ATM soundness theorem `dlATM_sound_abstract` (parameterized
by `DLModSpec`), used by both `SH.lean` and `ALCI.lean` to prove **Theorem 6**.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing

/-! ### Helper Lemmas on `MultiTapeATM` and `TapePath` -/

theorem halted_of_runsInTime_stepCoins {kT : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) {w : List Bool} {t : ℕ}
    (hT : atm.toPTM.toNTM.RunsInTime w t) {coins : List Bool} (hlen : coins.length = t) :
    (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)).state = none := by
  obtain ⟨rp, hhead, hrplen, hlast⟩ :=
    (atm.toPTM.exists_runPath_toNTM_iff (c := atm.toPTM.toNTM.initCfg w) (n := t)).mpr
      ⟨coins, hlen, rfl⟩
  have hhalted : rp.last.Halted := hT ⟨rp, hhead⟩ (by
    simpa [MultiTapeNTM.ComputationPath.time, MultiTapeNTM.RunPath.time] using le_of_eq hrplen.symm)
  rw [hlast] at hhalted
  exact hhalted

private theorem optBoolIdx_lt_three (o : Option Bool) : optBoolIdx o < 3 := by
  cases o with
  | none => decide
  | some b => cases b <;> decide

private theorem inputSymAt_lt_three (w : List Bool) (m : ℕ) : inputSymAt w m < 3 := by
  dsimp only [inputSymAt_def]
  split_ifs <;> decide

private theorem outStatus_lt_three (o : List Bool) : outStatus o < 3 := by
  rw [outStatus_unfold]
  cases o with
  | nil => decide
  | cons b rest => cases b <;> cases rest <;> simp

private theorem tapePath_level {Δ : Type*} {I : Interpretation Δ} {tbl : ATMTable} {n B : ℕ}
    {mod : DLMod} {CfgStep : Δ → Δ → Prop} {TreeStep : ℕ → Δ → Δ → Prop}
    (hspec : DLModSpec I mod CfgStep TreeStep) (hsat : ATMGCISat I tbl n B mod)
    {d : ℕ} {u x : Δ} {p : List Bool} (hp : TapePath TreeStep I d u p x) :
    d ≤ B + tapeBitsOf tbl.kT + 1 → I.interp (conceptPred dCfg) [u] →
    I.interp (conceptPred (dLevel d)) [x] := by
  induction hp with
  | nil u =>
    intro _ hu
    exact hsat.init (.atom dCfg, .atom (dLevel 0))
      (by simp only [atmInitGCIs_def, List.mem_append]; left; simp) u hu
  | @snoc d' u x' y p' b hp' hst _ ih =>
    intro hd hu
    have hlv := ih (by omega) hu
    have hmem : (.atom (dLevel d'), mod.treeAll d' (.atom (dLevel (d' + 1)))) ∈
        atmTreeGenGCIs tbl B mod := by
      simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range]
      refine ⟨d', by omega, ?_⟩
      simp only [List.mem_append]; left; left; simp
    exact (hspec.treeAll_iff d' _ x').mp (hsat.treeGen _ hmem x' hlv) y hst

private theorem tapePath_bits {Δ : Type*} {I : Interpretation Δ} {tbl : ATMTable} {n B : ℕ}
    {mod : DLMod} {CfgStep : Δ → Δ → Prop} {TreeStep : ℕ → Δ → Δ → Prop}
    (hspec : DLModSpec I mod CfgStep TreeStep) (hsat : ATMGCISat I tbl n B mod)
    {d : ℕ} {u x : Δ} {p : List Bool} (hp : TapePath TreeStep I d u p x) :
    d ≤ B + tapeBitsOf tbl.kT + 1 → I.interp (conceptPred dCfg) [u] →
    ∀ j (hj : j < d), I.interp (conceptPred (dAddrBit j)) [x] ↔
      p[j]'(by rw [hp.length_eq]; exact hj) = true := by
  induction hp with
  | nil u => intro _ _ j hj; omega
  | @snoc d' u x' y p' b hp' hst hbit ih =>
    intro hd hu j hj
    have hlen : p'.length = d' := hp'.length_eq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjeq
    · have hlv := tapePath_level hspec hsat hp' (by omega) hu
      have ihj := ih (by omega) hu j hlt
      have hget : (p' ++ [b])[j]'(by simp [hlen]; omega) = p'[j]'(by omega) :=
        List.getElem_append_left (by omega)
      rw [hget, ← ihj]
      constructor
      · intro hy
        by_contra hx
        have hmem : (.and (.atom (dLevel d')) (.neg (.atom (dAddrBit j))),
            mod.treeAll d' (.neg (.atom (dAddrBit j)))) ∈ atmTreeGenGCIs tbl B mod := by
          simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨d', by omega, ?_⟩
          simp only [List.mem_append]; left; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hlt, by simp⟩
        exact (hspec.treeAll_iff d' _ x').mp (hsat.treeGen _ hmem x' ⟨hlv, hx⟩) y hst hy
      · intro hx
        have hmem : (.and (.atom (dLevel d')) (.atom (dAddrBit j)),
            mod.treeAll d' (.atom (dAddrBit j))) ∈ atmTreeGenGCIs tbl B mod := by
          simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨d', by omega, ?_⟩
          simp only [List.mem_append]; left; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hlt, by simp⟩
        exact (hspec.treeAll_iff d' _ x').mp (hsat.treeGen _ hmem x' ⟨hlv, hx⟩) y hst
    · have hget : (p' ++ [b])[j]'(by simp [hlen]; omega) = b := by
        rw [List.getElem_append_right (by omega)]; simp [hlen, hjeq]
      rw [hget, hjeq]; exact hbit

private theorem tapePath_exists {Δ : Type*} {I : Interpretation Δ} {tbl : ATMTable} {n B : ℕ}
    {mod : DLMod} {CfgStep : Δ → Δ → Prop} {TreeStep : ℕ → Δ → Δ → Prop}
    (hspec : DLModSpec I mod CfgStep TreeStep) (hsat : ATMGCISat I tbl n B mod)
    {d : ℕ} (hd : d ≤ B + tapeBitsOf tbl.kT + 1) (u : Δ)
    (hu : I.interp (conceptPred dCfg) [u]) :
    ∀ p : List Bool, p.length = d → ∃ x, TapePath TreeStep I d u p x := by
  induction d with
  | zero =>
    intro p hp
    cases p with
    | nil => exact ⟨u, TapePath.nil u⟩
    | cons _ _ => simp at hp
  | succ d' ih =>
    intro p hp
    cases p using List.reverseRecOn with
    | nil => simp at hp
    | append_singleton p' b =>
      have hlen' : p'.length = d' := by simp at hp; omega
      obtain ⟨x, hx⟩ := ih (by omega) p' hlen'
      have hlv := tapePath_level hspec hsat hx (by omega) hu
      cases b
      · have hmem : (.atom (dLevel d'), mod.treeEx d' (.neg (.atom (dAddrBit d')))) ∈
            atmTreeGenGCIs tbl B mod := by
          simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨d', by omega, ?_⟩
          simp only [List.mem_append]; left; left; simp
        obtain ⟨y, hst, hy⟩ := (hspec.treeEx_iff d' _ x).mp (hsat.treeGen _ hmem x hlv)
        exact ⟨y, TapePath.snoc hx hst (by
          simp only [DLConcept.eval_eq3, DLConcept.eval_eq4] at hy
          simp only [Bool.false_eq_true, iff_false]; exact hy)⟩
      · have hmem : (.atom (dLevel d'), mod.treeEx d' (.atom (dAddrBit d'))) ∈
            atmTreeGenGCIs tbl B mod := by
          simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨d', by omega, ?_⟩
          simp only [List.mem_append]; left; left; simp
        obtain ⟨y, hst, hy⟩ := (hspec.treeEx_iff d' _ x).mp (hsat.treeGen _ hmem x hlv)
        exact ⟨y, TapePath.snoc hx hst (by
          simp only [DLConcept.eval_eq3] at hy
          simp only [iff_true]; exact hy)⟩

private theorem tapePath_prop_down {Δ : Type*} {I : Interpretation Δ} {tbl : ATMTable} {n B : ℕ}
    {mod : DLMod} {CfgStep : Δ → Δ → Prop} {TreeStep : ℕ → Δ → Δ → Prop}
    (hspec : DLModSpec I mod CfgStep TreeStep) (hsat : ATMGCISat I tbl n B mod)
    (c : ℕ)
    (hmem : ∀ d < B + tapeBitsOf tbl.kT + 1,
      (.and (.atom (dLevel d)) (.atom c), mod.treeAll d (.atom c)) ∈ atmTreeGenGCIs tbl B mod)
    {d : ℕ} {u x : Δ} {p : List Bool} (hp : TapePath TreeStep I d u p x) :
    d ≤ B + tapeBitsOf tbl.kT + 1 → I.interp (conceptPred dCfg) [u] →
    I.interp (conceptPred c) [u] → I.interp (conceptPred c) [x] := by
  induction hp with
  | nil u => intro _ _ hcu; exact hcu
  | @snoc d' u x' y p' b hp' hst _ ih =>
    intro hd hu hcu
    have hlv := tapePath_level hspec hsat hp' (by omega) hu
    exact (hspec.treeAll_iff d' _ x').mp
      (hsat.treeGen _ (hmem d' (by omega)) x' ⟨hlv, ih (by omega) hu hcu⟩) y hst

private theorem workHead_down {Δ : Type*} {I : Interpretation Δ} {tbl : ATMTable} {n B : ℕ}
    {mod : DLMod} {CfgStep : Δ → Δ → Prop} {TreeStep : ℕ → Δ → Δ → Prop}
    (hspec : DLModSpec I mod CfgStep TreeStep) (hsat : ATMGCISat I tbl n B mod)
    {i j d : ℕ} {u x : Δ} {p : List Bool} (hp : TapePath TreeStep I d u p x) :
    i < tbl.kT → j < B → d ≤ j → I.interp (conceptPred dCfg) [u] →
    (I.interp (conceptPred (dWorkHead B i j)) [x] ↔
      I.interp (conceptPred (dWorkHead B i j)) [u]) := by
  induction hp with
  | nil u => intro _ _ _ _; exact Iff.rfl
  | @snoc d' u x' y p' b hp' hst _ ih =>
    intro hi hj hd hu
    have hlv := tapePath_level hspec hsat hp' (by omega) hu
    have hdlt : d' < j := by omega
    have hmemP : (.and (.atom (dLevel d')) (.atom (dWorkHead B i j)),
        mod.treeAll d' (.atom (dWorkHead B i j))) ∈ atmHeadMatchGCIs tbl B mod := by
      simp only [atmHeadMatchGCIs_def, List.mem_flatMap, List.mem_range]
      refine ⟨i, hi, ?_⟩
      simp only [List.mem_append]; left; right
      simp only [List.mem_flatMap, List.mem_range]; refine ⟨d', by omega, ?_⟩
      simp only [List.mem_append]; left
      simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp [hdlt]⟩
    have hmemN : (.and (.atom (dLevel d')) (.neg (.atom (dWorkHead B i j))),
        mod.treeAll d' (.neg (.atom (dWorkHead B i j)))) ∈ atmHeadMatchGCIs tbl B mod := by
      simp only [atmHeadMatchGCIs_def, List.mem_flatMap, List.mem_range]
      refine ⟨i, hi, ?_⟩
      simp only [List.mem_append]; left; right
      simp only [List.mem_flatMap, List.mem_range]; refine ⟨d', by omega, ?_⟩
      simp only [List.mem_append]; left
      simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp [hdlt]⟩
    rw [← ih hi hj (by omega) hu]
    exact ⟨fun hy => by
        by_contra hx
        exact (hspec.treeAll_iff d' _ x').mp (hsat.headMatch _ hmemN x' ⟨hlv, hx⟩) y hst hy,
      fun hx => (hspec.treeAll_iff d' _ x').mp (hsat.headMatch _ hmemP x' ⟨hlv, hx⟩) y hst⟩

private theorem headMatch_exact {Δ : Type*} {I : Interpretation Δ} {tbl : ATMTable} {n B : ℕ}
    {mod : DLMod} {CfgStep : Δ → Δ → Prop} {TreeStep : ℕ → Δ → Δ → Prop}
    (hspec : DLModSpec I mod CfgStep TreeStep) (hsat : ATMGCISat I tbl n B mod)
    {i pos d : ℕ} {u x : Δ} {p : List Bool} (hp : TapePath TreeStep I d u p x) :
    i < tbl.kT → d ≤ B → I.interp (conceptPred dCfg) [u] →
    (∀ j < B, I.interp (conceptPred (dWorkHead B i j)) [u] ↔ msbBit B pos j = true) →
    (I.interp (conceptPred (dHeadMatch B i d)) [x] ↔
      ∀ j (hj : j < d), p[j]'(by rw [hp.length_eq]; exact hj) = msbBit B pos j) := by
  induction hp with
  | nil u =>
    intro hi _ hu _
    have hmem : (.atom dCfg, .atom (dHeadMatch B i 0)) ∈ atmHeadMatchGCIs tbl B mod := by
      simp only [atmHeadMatchGCIs_def, List.mem_flatMap, List.mem_range]
      refine ⟨i, hi, ?_⟩
      simp only [List.mem_append]; left; left; simp
    have h0 : I.interp (conceptPred (dHeadMatch B i 0)) [u] := hsat.headMatch _ hmem u hu
    simp [h0]
  | @snoc d' u x' y p' b hp' hst hbit ih =>
    intro hi hd hu hwh
    have hlen : p'.length = d' := hp'.length_eq
    have hlv := tapePath_level hspec hsat hp' (by omega) hu
    have hwh_x : I.interp (conceptPred (dWorkHead B i d')) [x'] ↔ msbBit B pos d' = true :=
      (workHead_down hspec hsat hp' hi (by omega) le_rfl hu).trans (hwh d' (by omega))
    have ih' := ih hi (by omega) hu hwh
    have hG1 : (.and (.atom (dLevel d')) (.and (.atom (dHeadMatch B i d'))
        (.atom (dWorkHead B i d'))),
        mod.treeAll d' (.imp (.atom (dAddrBit d')) (.atom (dHeadMatch B i (d' + 1))))) ∈
        atmHeadMatchGCIs tbl B mod := by
      simp only [atmHeadMatchGCIs_def, List.mem_flatMap, List.mem_range]
      refine ⟨i, hi, ?_⟩; simp only [List.mem_append]; left; right
      simp only [List.mem_flatMap, List.mem_range]; refine ⟨d', by omega, ?_⟩
      simp only [List.mem_append]; right; simp
    have hG2 : (.and (.atom (dLevel d'))
        (.and (.atom (dHeadMatch B i d')) (.neg (.atom (dWorkHead B i d')))),
        mod.treeAll d' (.imp (.neg (.atom (dAddrBit d'))) (.atom (dHeadMatch B i (d' + 1))))) ∈
        atmHeadMatchGCIs tbl B mod := by
      simp only [atmHeadMatchGCIs_def, List.mem_flatMap, List.mem_range]
      refine ⟨i, hi, ?_⟩; simp only [List.mem_append]; left; right
      simp only [List.mem_flatMap, List.mem_range]; refine ⟨d', by omega, ?_⟩
      simp only [List.mem_append]; right; simp
    have hG3 : (.and (.atom (dLevel d')) (.neg (.atom (dHeadMatch B i d'))),
        mod.treeAll d' (.neg (.atom (dHeadMatch B i (d' + 1))))) ∈
        atmHeadMatchGCIs tbl B mod := by
      simp only [atmHeadMatchGCIs_def, List.mem_flatMap, List.mem_range]
      refine ⟨i, hi, ?_⟩; simp only [List.mem_append]; left; right
      simp only [List.mem_flatMap, List.mem_range]; refine ⟨d', by omega, ?_⟩
      simp only [List.mem_append]; right; simp
    have hG4 : (.and (.atom (dLevel d')) (.atom (dWorkHead B i d')),
        mod.treeAll d' (.imp (.neg (.atom (dAddrBit d')))
          (.neg (.atom (dHeadMatch B i (d' + 1)))))) ∈ atmHeadMatchGCIs tbl B mod := by
      simp only [atmHeadMatchGCIs_def, List.mem_flatMap, List.mem_range]
      refine ⟨i, hi, ?_⟩; simp only [List.mem_append]; left; right
      simp only [List.mem_flatMap, List.mem_range]; refine ⟨d', by omega, ?_⟩
      simp only [List.mem_append]; right; simp
    have hG5 : (.and (.atom (dLevel d')) (.neg (.atom (dWorkHead B i d'))),
        mod.treeAll d' (.imp (.atom (dAddrBit d'))
          (.neg (.atom (dHeadMatch B i (d' + 1)))))) ∈ atmHeadMatchGCIs tbl B mod := by
      simp only [atmHeadMatchGCIs_def, List.mem_flatMap, List.mem_range]
      refine ⟨i, hi, ?_⟩; simp only [List.mem_append]; left; right
      simp only [List.mem_flatMap, List.mem_range]; refine ⟨d', by omega, ?_⟩
      simp only [List.mem_append]; right; simp
    constructor
    · intro hy j hj
      have hhm_x : I.interp (conceptPred (dHeadMatch B i d')) [x'] := by
        by_contra hnhm
        exact (hspec.treeAll_iff d' _ x').mp (hsat.headMatch _ hG3 x' ⟨hlv, hnhm⟩) y hst hy
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjeq
      · rw [List.getElem_append_left (by omega)]
        exact ih'.mp hhm_x j hlt
      · have hget : (p' ++ [b])[j]'(by simp [hlen]; omega) = b := by
          rw [List.getElem_append_right (by omega)]; simp [hlen, hjeq]
        rw [hget, hjeq]
        cases hb : b <;> cases hm : msbBit B pos d'
        · rfl
        · exfalso
          have hwh1 : I.interp (conceptPred (dWorkHead B i d')) [x'] := hwh_x.mpr hm
          have hna : ¬ I.interp (conceptPred (dAddrBit d')) [y] := by
            intro ha; have := hbit.mp ha; rw [hb] at this; exact Bool.false_ne_true this
          exact ((DLConcept.eval_imp _ _ _ _).mp
            ((hspec.treeAll_iff d' _ x').mp (hsat.headMatch _ hG4 x' ⟨hlv, hwh1⟩) y hst)) hna hy
        · exfalso
          have hwh0 : ¬ I.interp (conceptPred (dWorkHead B i d')) [x'] := by
            intro h; have := hwh_x.mp h; rw [hm] at this; exact Bool.false_ne_true this
          have ha : I.interp (conceptPred (dAddrBit d')) [y] := hbit.mpr hb
          exact ((DLConcept.eval_imp _ _ _ _).mp
            ((hspec.treeAll_iff d' _ x').mp (hsat.headMatch _ hG5 x' ⟨hlv, hwh0⟩) y hst)) ha hy
        · rfl
    · intro hall
      have hhm_x : I.interp (conceptPred (dHeadMatch B i d')) [x'] := by
        apply ih'.mpr; intro j hj
        have := hall j (by omega)
        rwa [List.getElem_append_left (by omega)] at this
      have hlast : b = msbBit B pos d' := by
        have := hall d' (Nat.lt_succ_self d')
        rw [List.getElem_append_right (by omega)] at this
        simpa [hlen] using this
      cases hm : msbBit B pos d'
      · have hwh0 : ¬ I.interp (conceptPred (dWorkHead B i d')) [x'] := by
          intro h; have := hwh_x.mp h; rw [hm] at this; exact Bool.false_ne_true this
        have hna : ¬ I.interp (conceptPred (dAddrBit d')) [y] := by
          intro ha; have := hbit.mp ha; rw [hlast, hm] at this; exact Bool.false_ne_true this
        exact ((DLConcept.eval_imp _ _ _ _).mp
          ((hspec.treeAll_iff d' _ x').mp (hsat.headMatch _ hG2 x' ⟨hlv, hhm_x, hwh0⟩) y hst)) hna
      · have hwh1 : I.interp (conceptPred (dWorkHead B i d')) [x'] := hwh_x.mpr hm
        have ha : I.interp (conceptPred (dAddrBit d')) [y] := hbit.mpr (by rw [hlast, hm])
        exact ((DLConcept.eval_imp _ _ _ _).mp
          ((hspec.treeAll_iff d' _ x').mp (hsat.headMatch _ hG1 x' ⟨hlv, hhm_x, hwh1⟩) y hst)) ha

private theorem headMatch_leaf {Δ : Type*} {I : Interpretation Δ} {tbl : ATMTable} {n B : ℕ}
    {mod : DLMod} {CfgStep : Δ → Δ → Prop} {TreeStep : ℕ → Δ → Δ → Prop}
    (hspec : DLModSpec I mod CfgStep TreeStep) (hsat : ATMGCISat I tbl n B mod)
    {i pos : ℕ} {u x : Δ} {p : List Bool} (hi : i < tbl.kT) (hpos : pos < 2 ^ B)
    (hu : I.interp (conceptPred dCfg) [u])
    (hwh : ∀ j < B, I.interp (conceptPred (dWorkHead B i j)) [u] ↔ msbBit B pos j = true)
    (hp : TapePath TreeStep I (B + tapeBitsOf tbl.kT + 1) u p x) :
    I.interp (conceptPred (dHeadMatch B i B)) [x] ↔ pathVal (p.take B) = pos := by
  have hgen : ∀ (t : ℕ) (ht : t ≤ tapeBitsOf tbl.kT + 1) {p' x'},
      TapePath TreeStep I (B + t) u p' x' →
      (I.interp (conceptPred (dHeadMatch B i B)) [x'] ↔ pathVal (p'.take B) = pos) := by
    intro t
    induction t with
    | zero =>
      intro _ p' x' hp'
      simp only [Nat.add_zero] at hp'
      have hlen : p'.length = B := hp'.length_eq
      rw [List.take_of_length_le (by omega), headMatch_exact hspec hsat hp' hi le_rfl hu hwh]
      constructor
      · intro hall
        have hpeq : p' = natPath B pos := by
          apply List.ext_getElem (by rw [hlen, natPath_length])
          intro j hj1 _; rw [natPath_getElem (by omega)]; exact hall j (by omega)
        rw [hpeq, pathVal_natPath hpos]
      · intro hval j hj
        have hpeq : p' = natPath B pos := by rw [← hval, ← hlen]; exact (natPath_pathVal _).symm
        have := congrArg (fun l => l[j]?) hpeq
        simp only [List.getElem?_eq_getElem (by omega : j < p'.length),
          List.getElem?_eq_getElem (by rw [natPath_length]; exact hj : j < (natPath B pos).length),
          Option.some.injEq] at this
        rwa [natPath_getElem hj] at this
    | succ t' ih =>
      intro ht p' x' hp'
      rw [show B + (t' + 1) = (B + t') + 1 from Nat.add_assoc B t' 1] at hp'
      cases hp' with
      | snoc hp0 hst _ =>
        rename_i x0 p0 b _
        have hlv := tapePath_level hspec hsat hp0 (by omega) hu
        have hmemP : (.and (.atom (dLevel (B + t'))) (.atom (dHeadMatch B i B)),
            mod.treeAll (B + t') (.atom (dHeadMatch B i B))) ∈ atmHeadMatchGCIs tbl B mod := by
          simp only [atmHeadMatchGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨i, hi, ?_⟩; simp only [List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨t', by omega, by simp⟩
        have hmemN : (.and (.atom (dLevel (B + t'))) (.neg (.atom (dHeadMatch B i B))),
            mod.treeAll (B + t') (.neg (.atom (dHeadMatch B i B)))) ∈
            atmHeadMatchGCIs tbl B mod := by
          simp only [atmHeadMatchGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨i, hi, ?_⟩; simp only [List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨t', by omega, by simp⟩
        have htake : (p0 ++ [b]).take B = p0.take B := by
          rw [List.take_append_of_le_length (by rw [hp0.length_eq]; omega)]
        rw [htake, ← ih (by omega) hp0]
        exact ⟨fun hx' => by
            by_contra hx0
            exact (hspec.treeAll_iff (B + t') _ x0).mp (hsat.headMatch _ hmemN x0 ⟨hlv, hx0⟩)
              x' hst hx',
          fun hx0 => (hspec.treeAll_iff (B + t') _ x0).mp (hsat.headMatch _ hmemP x0 ⟨hlv, hx0⟩)
            x' hst⟩
  exact hgen (tapeBitsOf tbl.kT + 1) le_rfl (by simpa [Nat.add_assoc] using hp)

private theorem tapeMatch_leaf {Δ : Type*} {I : Interpretation Δ} {tbl : ATMTable} {n B : ℕ}
    {mod : DLMod} {CfgStep : Δ → Δ → Prop} {TreeStep : ℕ → Δ → Δ → Prop}
    (hspec : DLModSpec I mod CfgStep TreeStep) (hsat : ATMGCISat I tbl n B mod)
    {i : ℕ} {u x : Δ} {p : List Bool} (hi : i < tbl.kT)
    (hu : I.interp (conceptPred dCfg) [u])
    (hp : TapePath TreeStep I (B + tapeBitsOf tbl.kT + 1) u p x) :
    (dlTapeMatch B (tapeBitsOf tbl.kT) i).eval I x ↔
      pathVal ((p.drop B).take (tapeBitsOf tbl.kT)) = i := by
  set tapeBits := tapeBitsOf tbl.kT
  have hlen : p.length = B + tapeBits + 1 := hp.length_eq
  have hsub_len : ((p.drop B).take tapeBits).length = tapeBits := by
    simp [List.length_take, List.length_drop, hlen]; omega
  have hi_lt : i < 2 ^ tapeBits := lt_trans hi (lt_two_pow_tapeBitsOf tbl.kT)
  simp only [dlTapeMatch_def, DLConcept.eval_bigAnd, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro hall
    have hpeq : (p.drop B).take tapeBits = natPath tapeBits i := by
      apply List.ext_getElem (by rw [hsub_len, natPath_length])
      intro j hj1 _
      rw [natPath_getElem (by omega)]
      have hjD : B + j < B + tapeBits + 1 := by omega
      have h1 := (dlBitLit_eval I _ _ x).mp (hall j (by omega))
      have h2 := tapePath_bits hspec hsat hp le_rfl hu (B + j) hjD
      have h3 : ((p.drop B).take tapeBits)[j]'hj1 = p[B + j]'(by rw [hlen]; exact hjD) := by simp
      rw [h3]
      exact Bool.eq_iff_iff.mpr (h2.symm.trans h1)
    rw [hpeq, pathVal_natPath hi_lt]
  · intro hval j hj
    have hpeq : (p.drop B).take tapeBits = natPath tapeBits i :=
      (natPath_pathVal ((p.drop B).take tapeBits)).symm.trans (by rw [hsub_len, hval])
    have hjD : B + j < B + tapeBits + 1 := by omega
    have hget : p[B + j]'(by rw [hlen]; exact hjD) = msbBit tapeBits i j := by
      have h1 : ((p.drop B).take tapeBits)[j]'(by rw [hsub_len]; exact hj) =
          p[B + j]'(by rw [hlen]; exact hjD) := by simp
      rw [← h1]
      have := congrArg (fun l => l[j]?) hpeq
      simp only [List.getElem?_eq_getElem
          (by rw [hsub_len]; exact hj : j < ((p.drop B).take tapeBits).length),
        List.getElem?_eq_getElem
          (by rw [natPath_length]; exact hj : j < (natPath tapeBits i).length),
        Option.some.injEq] at this
      rwa [natPath_getElem hj] at this
    rw [dlBitLit_eval, tapePath_bits hspec hsat hp le_rfl hu (B + j) hjD, hget]

private theorem carry_borrow_exact {Δ : Type*} {I : Interpretation Δ} {tbl : ATMTable} {n B : ℕ}
    {mod : DLMod} (hsat : ATMGCISat I tbl n B mod)
    {i pos : ℕ} {u : Δ} (hi : i < tbl.kT) (hu : I.interp (conceptPred dCfg) [u])
    (hwh : ∀ d < B, I.interp (conceptPred (dWorkHead B i d)) [u] ↔ msbBit B pos d = true) :
    (∀ d ≤ B, I.interp (conceptPred (dCarry B i d)) [u] ↔ incCarry B pos d = true) ∧
    (∀ d ≤ B, I.interp (conceptPred (dBorrow B i d)) [u] ↔ decBorrow B pos d = true) := by
  have hC : ∀ t ≤ B,
      I.interp (conceptPred (dCarry B i (B - t))) [u] ↔ incCarry B pos (B - t) = true := by
    intro t
    induction t with
    | zero =>
      intro _; simp only [Nat.sub_zero, incCarry_end, iff_true]
      have hmem : (.atom dCfg, .atom (dCarry B i B)) ∈ atmHeadUpdGCIs tbl B mod := by
        simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
        refine ⟨i, hi, ?_⟩; simp only [List.mem_append]; left; simp
      exact hsat.headUpd _ hmem u hu
    | succ t' ih =>
      intro ht
      set d := B - (t' + 1)
      have hd : d < B := by omega
      have hd1 : d + 1 = B - t' := by omega
      have ih' := ih (by omega); rw [← hd1] at ih'
      rw [incCarry_step hd, Bool.and_eq_true, ← hwh d hd, ← ih']
      have hC1 : (.and (.atom dCfg) (.and (.atom (dWorkHead B i d))
          (.atom (dCarry B i (d + 1)))), .atom (dCarry B i d)) ∈ atmHeadUpdGCIs tbl B mod := by
        simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
        refine ⟨i, hi, ?_⟩; simp only [List.mem_append]; right
        simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp⟩
      have hC2 : (.and (.atom dCfg) (.neg (.atom (dWorkHead B i d))),
          .neg (.atom (dCarry B i d))) ∈ atmHeadUpdGCIs tbl B mod := by
        simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
        refine ⟨i, hi, ?_⟩; simp only [List.mem_append]; right
        simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp⟩
      have hC3 : (.and (.atom dCfg) (.neg (.atom (dCarry B i (d + 1)))),
          .neg (.atom (dCarry B i d))) ∈ atmHeadUpdGCIs tbl B mod := by
        simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
        refine ⟨i, hi, ?_⟩; simp only [List.mem_append]; right
        simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp⟩
      exact ⟨fun hc => ⟨by by_contra hnw; exact hsat.headUpd _ hC2 u ⟨hu, hnw⟩ hc,
          by by_contra hnc; exact hsat.headUpd _ hC3 u ⟨hu, hnc⟩ hc⟩,
        fun ⟨hw, hc⟩ => hsat.headUpd _ hC1 u ⟨hu, hw, hc⟩⟩
  have hB : ∀ t ≤ B,
      I.interp (conceptPred (dBorrow B i (B - t))) [u] ↔ decBorrow B pos (B - t) = true := by
    intro t
    induction t with
    | zero =>
      intro _; simp only [Nat.sub_zero, decBorrow_end, iff_true]
      have hmem : (.atom dCfg, .atom (dBorrow B i B)) ∈ atmHeadUpdGCIs tbl B mod := by
        simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
        refine ⟨i, hi, ?_⟩; simp only [List.mem_append]; left; simp
      exact hsat.headUpd _ hmem u hu
    | succ t' ih =>
      intro ht
      set d := B - (t' + 1)
      have hd : d < B := by omega
      have hd1 : d + 1 = B - t' := by omega
      have ih' := ih (by omega); rw [← hd1] at ih'
      have hnot : (!msbBit B pos d) = true ↔ ¬ (msbBit B pos d = true) := by
        cases msbBit B pos d <;> simp
      rw [decBorrow_step hd, Bool.and_eq_true, hnot, ← hwh d hd, ← ih']
      have hB1 : (.and (.atom dCfg) (.and (.neg (.atom (dWorkHead B i d)))
          (.atom (dBorrow B i (d + 1)))), .atom (dBorrow B i d)) ∈ atmHeadUpdGCIs tbl B mod := by
        simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
        refine ⟨i, hi, ?_⟩; simp only [List.mem_append]; right
        simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp⟩
      have hB2 : (.and (.atom dCfg) (.atom (dWorkHead B i d)),
          .neg (.atom (dBorrow B i d))) ∈ atmHeadUpdGCIs tbl B mod := by
        simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
        refine ⟨i, hi, ?_⟩; simp only [List.mem_append]; right
        simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp⟩
      have hB3 : (.and (.atom dCfg) (.neg (.atom (dBorrow B i (d + 1)))),
          .neg (.atom (dBorrow B i d))) ∈ atmHeadUpdGCIs tbl B mod := by
        simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
        refine ⟨i, hi, ?_⟩; simp only [List.mem_append]; right
        simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp⟩
      exact ⟨fun hb => ⟨by intro hw; exact hsat.headUpd _ hB2 u ⟨hu, hw⟩ hb,
          by by_contra hnb; exact hsat.headUpd _ hB3 u ⟨hu, hnb⟩ hb⟩,
        fun ⟨hnw, hb⟩ => hsat.headUpd _ hB1 u ⟨hu, hnw, hb⟩⟩
  exact ⟨fun d hd => by have := hC (B - d) (by omega); rwa [Nat.sub_sub_self hd] at this,
    fun d hd => by have := hB (B - d) (by omega); rwa [Nat.sub_sub_self hd] at this⟩

private theorem compileATM_exists_row {kT numStates : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) (eS : State ≃ Fin numStates)
    (qS : State) (out inSym : ℕ) (hout : out < 3) (hin : inSym < 3)
    (wReadsFn : Fin kT → ℕ) (hw : ∀ i, wReadsFn i < 3) :
    ∃ row ∈ (compileATM atm eS).rows,
      row.q = (eS qS).val ∧ row.out = out ∧ row.inSym = inSym ∧
      (∀ i : Fin kT, row.wReads.getD i.val 0 = wReadsFn i) := by
  have hallW : ∀ (m : ℕ) (f : Fin m → ℕ), (∀ i, f i < 3) →
      ∃ l ∈ allWReads m, l.length = m ∧ ∀ i : Fin m, l.getD i.val 0 = f i := by
    intro m
    induction m with
    | zero => intro f _; exact ⟨[], by simp [allWReads_eq1], rfl, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro f hf
      obtain ⟨rest, hrest, hlen, hget⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
      refine ⟨f 0 :: rest, ?_, by simp [hlen], fun i => ?_⟩
      · simp only [allWReads_eq2, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨f 0, hf 0, rest, hrest, rfl⟩
      · cases i using Fin.cases with
        | zero => rfl
        | succ j => simpa [List.getD] using hget j
  obtain ⟨wReads, hwMem, _, hwGet⟩ := hallW kT wReadsFn hw
  set rawRows : List ATMRow :=
    ((List.finRange numStates).flatMap fun q =>
      (List.range 3).flatMap fun o =>
        (List.range 3).flatMap fun s =>
          (allWReads kT).map fun wr =>
            let readFn : Fin kT → Option Bool := fun i => idxToOptBool (wr.getD i.val 0)
            let act0 := atm.action (eS.symm q) (idxToOptBool s) readFn false
            let act1 := atm.action (eS.symm q) (idxToOptBool s) readFn true
            { rowIdx := 0, q := q.val, out := o, inSym := s, wReads := wr,
              nextQ0 := match act0.state with | some q' => (eS q').val | none => numStates,
              nextOut0 := stepOutStatus o act0.output,
              inMove0 := signIdx act0.inputTape,
              wWrites0 := (List.finRange kT).map fun i =>
                optBoolIdx ((act0.workTapes i).1.getD (readFn i)),
              wMoves0 := (List.finRange kT).map fun i => signIdx (act0.workTapes i).2,
              nextQ1 := match act1.state with | some q' => (eS q').val | none => numStates,
              nextOut1 := stepOutStatus o act1.output,
              inMove1 := signIdx act1.inputTape,
              wWrites1 := (List.finRange kT).map fun i =>
                optBoolIdx ((act1.workTapes i).1.getD (readFn i)),
              wMoves1 := (List.finRange kT).map fun i => signIdx (act1.workTapes i).2 })
  have hraw : ∃ r0 ∈ rawRows, r0.q = (eS qS).val ∧ r0.out = out ∧ r0.inSym = inSym ∧
      r0.wReads = wReads := by
    simp only [rawRows, List.mem_flatMap, List.mem_finRange, List.mem_range, List.mem_map, true_and]
    exact ⟨_, ⟨eS qS, out, hout, inSym, hin, wReads, hwMem, rfl⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨r0, hr0, hq, ho, hi, hwr⟩ := hraw
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hr0
  have hzip : (r0, idx) ∈ rawRows.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_eq_getElem hidx, hget]
  refine ⟨{ r0 with rowIdx := idx }, ?_, hq, ho, hi, fun i => by rw [hwr]; exact hwGet i⟩
  simp only [compileATM_def, List.mem_map]
  exact ⟨(r0, idx), hzip, rfl⟩

/-! ### Shared Abstract ATM Soundness Theorem -/

/-- **Shared Abstract ATM Soundness Theorem**:
Any interpretation `I` satisfying `atmDLGCIs` (relative to `DLModSpec`), initialized at `u₀`,
and obeying leaf-bit agreement (`dExpBit(x) ↔ dCurBit(y)`) across every reachable `CfgStep u v`,
witnesses `atm.Accepts w`. -/
theorem dlATM_sound_abstract {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) {B S t : ℕ} (hB : 2 ≤ B)
    (hS : atm.toPTM.toNTM.RunsInSpace w S)
    (hSB : S + 2 ≤ 2 ^ (B - 1))
    (hT : atm.toPTM.toNTM.RunsInTime w t)
    {Δ : Type*} (I : Interpretation Δ) (mod : DLMod)
    (CfgStep : Δ → Δ → Prop) (TreeStep : ℕ → Δ → Δ → Prop)
    (hspec : DLModSpec I mod CfgStep TreeStep)
    (hgcis : ∀ g ∈ atmDLGCIs (compileATM atm eS) w.length B mod, ∀ x : Δ, g.1.eval I x →
      g.2.eval I x)
    (u₀ : Δ)
    (hcopy : ∀ u v, Relation.ReflTransGen CfgStep u₀ u →
      I.interp (conceptPred dCfg) [u] → CfgStep u v →
      ∀ p : List Bool, p.length = B + tapeBitsOf kT + 1 →
      ∀ x y, TapePath TreeStep I (B + tapeBitsOf kT + 1) u p x →
        TapePath TreeStep I (B + tapeBitsOf kT + 1) v p y →
        (I.interp (conceptPred dExpBit) [x] ↔ I.interp (conceptPred dCurBit) [y]))
    (hu₀_cfg : I.interp (conceptPred dCfg) [u₀])
    (hu₀_init : I.interp (conceptPred dInitNode) [u₀])
    (hu₀_in : ∀ m < w.length + 2, I.interp (conceptPred (cInSym m (inputSymAt w m))) [u₀])
    (hnoRej : ∀ x : Δ, ¬ I.interp (conceptPred dReject) [x]) :
    atm.Accepts w := by
  set tbl := compileATM atm eS
  set tapeBits := tapeBitsOf kT
  set D := B + tapeBits + 1
  have hD_def : D = B + tapeBits + 1 := rfl
  set offset : ℕ := 2 ^ (B - 1)
  have h2B : 2 ^ B = 2 * offset := by
    have : B = (B - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hsat : ATMGCISat I tbl w.length B mod := ATMGCISat.of_atmDLGCIs hgcis
  let cfgOf (coins : List Bool) : Cfg kT Bool QState w :=
    atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)
  let stateIdxOf (st : Option QState) : ℕ :=
    match st with | some q => (eS q).val | none => numStates
  let CfgValid (coins : List Bool) (u : Δ) : Prop :=
    Relation.ReflTransGen CfgStep u₀ u ∧
    I.interp (conceptPred dCfg) [u] ∧
    (∀ m < w.length + 2, I.interp (conceptPred (cInSym m (inputSymAt w m))) [u]) ∧
    I.interp (conceptPred (dState (stateIdxOf (cfgOf coins).state))) [u] ∧
    I.interp (conceptPred (dOut (outStatus (cfgOf coins).output))) [u] ∧
    I.interp (conceptPred (dInPos (cfgOf coins).inputPos.val)) [u] ∧
    (∀ (i : Fin kT) (j : ℕ), j < B →
      (I.interp (conceptPred (dWorkHead B i.val j)) [u] ↔
        msbBit B ((cfgOf coins).workTapePos i + (offset : ℤ)).toNat j = true)) ∧
    (∀ (p : List Bool) (x : Δ), TapePath TreeStep I D u p x →
      (I.interp (conceptPred dCurBit) [x] ↔ cfgLeafBit (cfgOf coins) B p = true))
  have hpos_bound : ∀ (coins : List Bool) (i : Fin kT),
      0 < ((cfgOf coins).workTapePos i + (offset : ℤ)).toNat ∧
      ((cfgOf coins).workTapePos i + (offset : ℤ)).toNat + 1 < 2 ^ B ∧
      ((((cfgOf coins).workTapePos i + (offset : ℤ)).toNat : ℤ) - (offset : ℤ)) =
        (cfgOf coins).workTapePos i := by
    intro coins i
    have habs : ((cfgOf coins).workTapePos i).natAbs ≤ S :=
      (space_bound_stepCoins atm hS coins i).1
    have h2BZ : (2 ^ B : ℤ) = 2 * (offset : ℤ) := by exact_mod_cast h2B
    have hSBZ : (S : ℤ) + 2 ≤ (offset : ℤ) := by exact_mod_cast hSB
    have h2Bn : (2 ^ B : ℤ) = ((2 ^ B : ℕ) : ℤ) := by push_cast; rfl
    omega
  -- Helper: from `CfgValid coins u` and `dExec b` on non-halted `qS`, produce next config `v`
  -- with `CfgValid (coins ++ [b]) v` and `dFresh v`.
  have hExec_step : ∀ (coins : List Bool) (qS : QState) (b : Bool) (u : Δ),
      (cfgOf coins).state = some qS → CfgValid coins u →
      I.interp (conceptPred (dExec b)) [u] →
      ∃ v, CfgValid (coins ++ [b]) v ∧ I.interp (conceptPred dFresh) [v] := by
    intro coins qS b u hst hval hexec
    rcases hval with ⟨hu_reach, hu_cfg, hu_in, hu_st, hu_out, hu_inP, hu_wh, hu_leaf⟩
    have hin_pos_lt : (cfgOf coins).inputPos.val < w.length + 2 := (cfgOf coins).inputPos.isLt
    have hcurIn :
        I.interp (conceptPred (dCurInSym (inputSymAt w (cfgOf coins).inputPos.val))) [u] := by
      have hmem : (.and (.atom dCfg) (.and (.atom (dInPos (cfgOf coins).inputPos.val))
          (.atom (cInSym (cfgOf coins).inputPos.val (inputSymAt w (cfgOf coins).inputPos.val)))),
          .atom (dCurInSym (inputSymAt w (cfgOf coins).inputPos.val))) ∈
          atmInputGCIs w.length mod := by
        simp only [atmInputGCIs_def, List.mem_append]; left
        simp only [List.mem_flatMap, List.mem_range]
        exact ⟨(cfgOf coins).inputPos.val, hin_pos_lt,
          inputSymAt w (cfgOf coins).inputPos.val, inputSymAt_lt_three w _, by simp⟩
      exact hsat.input _ hmem u ⟨hu_cfg, hu_inP, hu_in _ hin_pos_lt⟩
    have hread : ∀ i : Fin kT,
        I.interp (conceptPred (dReadSym i.val
          (optBoolIdx ((cfgOf coins).workTapeSymbols i)))) [u] := by
      intro i
      have hguess : (.atom dCfg, .or (.atom (dReadSym i.val 0))
          (.or (.atom (dReadSym i.val 1)) (.atom (dReadSym i.val 2)))) ∈
          atmReadGuessGCIs tbl := by
        simp only [atmReadGuessGCIs_def, List.mem_map, List.mem_range]
        exact ⟨i.val, i.isLt, rfl⟩
      have hor := hsat.readGuess _ hguess u hu_cfg
      have hcheck : ∀ s < 3, I.interp (conceptPred (dReadSym i.val s)) [u] →
          s = optBoolIdx ((cfgOf coins).workTapeSymbols i) := by
        intro s hs hread_s
        apply symBit_inj hs (optBoolIdx_lt_three _)
        intro slot
        set pos := ((cfgOf coins).workTapePos i + (offset : ℤ)).toNat
        have hpos_lt : pos < 2 ^ B := by have := (hpos_bound coins i).2.1; omega
        set p : List Bool := natPath B pos ++ natPath tapeBits i.val ++ [slot]
        have hplen : p.length = D := by rw [hD_def]; simp [p, natPath_length]; omega
        obtain ⟨x, hx⟩ := tapePath_exists hspec hsat le_rfl u hu_cfg p hplen
        have hlv := tapePath_level hspec hsat hx le_rfl hu_cfg
        have hptake : p.take B = natPath B pos := by
          have hlen1 : (natPath B pos).length = B := natPath_length B pos
          rw [show p = natPath B pos ++ (natPath tapeBits i.val ++ [slot]) by
            simp [p, List.append_assoc]]
          rw [List.take_append_of_le_length (le_of_eq hlen1.symm),
            List.take_of_length_le (le_of_eq hlen1)]
        have hpdrop : (p.drop B).take tapeBits = natPath tapeBits i.val := by
          have hlen1 : (natPath B pos).length = B := natPath_length B pos
          have hlen2 : (natPath tapeBits i.val).length = tapeBits := natPath_length tapeBits i.val
          rw [show p = natPath B pos ++ (natPath tapeBits i.val ++ [slot]) by
            simp [p, List.append_assoc]]
          rw [List.drop_append_of_le_length (le_of_eq hlen1.symm),
            List.drop_of_length_le (le_of_eq hlen1), List.nil_append,
            List.take_append_of_le_length (le_of_eq hlen2.symm),
            List.take_of_length_le (le_of_eq hlen2)]
        have hpslot : p[B + tapeBits]'(by rw [hplen, hD_def]; omega) = slot := by
          have hlen12 : (natPath B pos ++ natPath tapeBits i.val).length = B + tapeBits := by
            simp [natPath_length]
          have : p = (natPath B pos ++ natPath tapeBits i.val) ++ [slot] := rfl
          simp only [this]
          rw [List.getElem_append_right (le_of_eq hlen12)]
          simp [hlen12]
        have hhm : I.interp (conceptPred (dHeadMatch B i.val B)) [x] :=
          (headMatch_leaf hspec hsat i.isLt hpos_lt hu_cfg (hu_wh i) hx).mpr
            (by rw [hptake, pathVal_natPath hpos_lt])
        have htm : (dlTapeMatch B tapeBits i.val).eval I x :=
          (tapeMatch_leaf hspec hsat i.isLt hu_cfg hx).mpr
            (by
              change pathVal ((p.drop B).take tapeBits) = i.val
              rw [hpdrop, pathVal_natPath (lt_trans i.isLt (lt_two_pow_tapeBitsOf kT))])
        have hread_x : I.interp (conceptPred (dReadSym i.val s)) [x] := by
          apply tapePath_prop_down hspec hsat (dReadSym i.val s) (fun d hd => ?_)
            hx le_rfl hu_cfg hread_s
          simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨d, hd, ?_⟩; simp only [List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨i.val, i.isLt, s, hs, by simp⟩
        have hslot_bit : I.interp (conceptPred (dAddrBit (B + tapeBits))) [x] ↔ slot = true := by
          have hb := tapePath_bits hspec hsat hx le_rfl hu_cfg (B + tapeBits)
            (by change B + tapeBits < B + tapeBits + 1; omega)
          rw [hb, hpslot]
        have hcur_s : I.interp (conceptPred dCurBit) [x] ↔ symBit s slot = true := by
          cases slot
          · have hmem : (.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i.val B))
                (.and (dlTapeMatch B tapeBits i.val)
                  (.and (.atom (dReadSym i.val s)) (.neg (.atom (dAddrBit (B + tapeBits))))))),
                dlBitLit dCurBit (symBit s false)) ∈ atmLeafGCIs tbl B := by
              simp only [atmLeafGCIs_def, List.mem_append]; right
              simp only [List.mem_flatMap, List.mem_range]
              exact ⟨i.val, i.isLt, s, hs, by dsimp only [D, tapeBits, tbl, compileATM_def]; simp⟩
            have hns : ¬ I.interp (conceptPred (dAddrBit (B + tapeBits))) [x] := by
              intro h; exact Bool.false_ne_true (hslot_bit.mp h)
            exact (dlBitLit_eval I _ _ x).mp (hsat.leaf _ hmem x ⟨hlv, hhm, htm, hread_x, hns⟩)
          · have hmem : (.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i.val B))
                (.and (dlTapeMatch B tapeBits i.val)
                  (.and (.atom (dReadSym i.val s)) (.atom (dAddrBit (B + tapeBits)))))),
                dlBitLit dCurBit (symBit s true)) ∈ atmLeafGCIs tbl B := by
              simp only [atmLeafGCIs_def, List.mem_append]; right
              simp only [List.mem_flatMap, List.mem_range]
              exact ⟨i.val, i.isLt, s, hs, by dsimp only [D, tapeBits, tbl, compileATM_def]; simp⟩
            exact (dlBitLit_eval I _ _ x).mp
              (hsat.leaf _ hmem x ⟨hlv, hhm, htm, hread_x, hslot_bit.mpr rfl⟩)
        have hcur_act : I.interp (conceptPred dCurBit) [x] ↔
            symBit (optBoolIdx ((cfgOf coins).workTapeSymbols i)) slot = true := by
          rw [hu_leaf p x hx]
          have hleaf : cfgLeafBit (cfgOf coins) B p =
              symBit (optBoolIdx ((cfgOf coins).workTapeSymbols i)) slot := by
            dsimp only [cfgLeafBit_def, Cfg.workTapeSymbols]
            rw [hptake, hpdrop, pathVal_natPath hpos_lt,
              pathVal_natPath (lt_trans i.isLt (lt_two_pow_tapeBitsOf kT))]
            have hgetD : p.getD (B + tapeBits) false = slot := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [hplen, hD_def]; omega),
                Option.getD_some, hpslot]
            rw [hgetD]; simp only [i.isLt, ↓reduceDIte]; rw [(hpos_bound coins i).2.2]
          rw [hleaf]
        exact Bool.eq_iff_iff.mpr (hcur_s.symm.trans hcur_act)
      rcases hor with h0 | h1 | h2
      · rwa [← hcheck 0 (by omega) h0]
      · rwa [← hcheck 1 (by omega) h1]
      · rwa [← hcheck 2 (by omega) h2]
    obtain ⟨row, hrow_mem, hrow_q, hrow_out, hrow_in, hrow_wr⟩ :=
      compileATM_exists_row atm eS qS (outStatus (cfgOf coins).output)
        (inputSymAt w (cfgOf coins).inputPos.val) (outStatus_lt_three _)
        (inputSymAt_lt_three w _)
        (fun i => optBoolIdx ((cfgOf coins).workTapeSymbols i))
        (fun i => optBoolIdx_lt_three _)
    obtain ⟨qRow, hqRow, _, _, _, hrowBr⟩ := atm_row_spec atm eS row hrow_mem
    have hqEq : qRow = qS := eS.injective (Fin.ext (hqRow.symm.trans hrow_q))
    subst hqEq
    have hinEq : idxToOptBool row.inSym = (cfgOf coins).inputSymbol := by
      rw [hrow_in, ← optBoolIdx_inputSymbol, idxToOptBool_optBoolIdx]
    have hwFnEq : (fun i : Fin kT => idxToOptBool (row.wReads.getD i.val 0)) =
        (cfgOf coins).workTapeSymbols := by
      funext i; rw [hrow_wr i]; exact idxToOptBool_optBoolIdx _
    have hBr := hrowBr b
    rw [hinEq, hwFnEq] at hBr
    set act := atm.action qRow (cfgOf coins).inputSymbol (cfgOf coins).workTapeSymbols b
    have hcfg1 : cfgOf (coins ++ [b]) = act.apply (cfgOf coins) := by
      dsimp only [cfgOf, act]
      rw [stepCoins_append_singleton, MultiTapeATM.next_of_state atm hst]
    have hrow_fires : I.interp (conceptPred (dRow row.rowIdx)) [u] := by
      set cond := DLConcept.bigAnd <|
        [.atom dCfg, .atom (dState row.q), .atom (dOut row.out), .atom (dCurInSym row.inSym)] ++
        (List.range tbl.kT).map fun i => .atom (dReadSym i (row.wReads.getD i 0))
      have hmem : (cond, .atom (dRow row.rowIdx)) ∈ atmRowGCIs tbl mod := by
        simp only [atmRowGCIs_def, List.mem_flatMap]
        exact ⟨row, hrow_mem, by simp [cond]⟩
      apply hsat.row _ hmem u
      simp only [cond, DLConcept.eval_bigAnd, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_map, List.mem_range]
      rintro C ((rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩)
      · exact hu_cfg
      · rw [hrow_q]; rwa [hst] at hu_st
      · rw [hrow_out]; exact hu_out
      · rw [hrow_in]; exact hcurIn
      · rw [hrow_wr ⟨i, hi⟩]; exact hread ⟨i, hi⟩
    have hbranch_main : (.and (.atom (dRow row.rowIdx)) (.atom (dExec b)),
        .and (mod.stepEx (.and (.atom dCfg)
            (.and (.atom (dState (row.nextQ b)))
              (.and (.atom (dOut (row.nextOut b))) (.atom dFresh)))))
          (.atom (dInMove (row.inMove b)))) ∈ atmRowGCIs tbl mod := by
      simp only [atmRowGCIs_def, List.mem_flatMap]
      refine ⟨row, hrow_mem, ?_⟩
      cases b <;> simp
    have ⟨hstepEx, hinMv⟩ := hsat.row _ hbranch_main u ⟨hrow_fires, hexec⟩
    obtain ⟨v, hstep_uv, hv_cfg, hv_st, hv_out, hv_fresh⟩ :=
      (hspec.stepEx_iff _ u hu_cfg).mp hstepEx
    have hwrite_u : ∀ i : Fin kT,
        I.interp (conceptPred (dWriteSym i.val ((row.wWrites b).getD i.val 0))) [u] := by
      intro i
      have hmem : (.and (.atom (dRow row.rowIdx)) (.atom (dExec b)),
          .atom (dWriteSym i.val ((row.wWrites b).getD i.val 0))) ∈ atmRowGCIs tbl mod := by
        simp only [atmRowGCIs_def, List.mem_flatMap]
        refine ⟨row, hrow_mem, ?_⟩
        cases b
        · simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range]
          exact Or.inl (Or.inr (Or.inr ⟨i.val, i.isLt, Or.inl rfl⟩))
        · simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range]
          exact Or.inr (Or.inr ⟨i.val, i.isLt, Or.inl rfl⟩)
      exact hsat.row _ hmem u ⟨hrow_fires, hexec⟩
    have hmove_u : ∀ i : Fin kT,
        I.interp (conceptPred (dMove i.val ((row.wMoves b).getD i.val 1))) [u] := by
      intro i
      have hmem : (.and (.atom (dRow row.rowIdx)) (.atom (dExec b)),
          .atom (dMove i.val ((row.wMoves b).getD i.val 1))) ∈ atmRowGCIs tbl mod := by
        simp only [atmRowGCIs_def, List.mem_flatMap]
        refine ⟨row, hrow_mem, ?_⟩
        cases b
        · simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range]
          exact Or.inl (Or.inr (Or.inr ⟨i.val, i.isLt, Or.inr (Or.inl rfl)⟩))
        · simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range]
          exact Or.inr (Or.inr ⟨i.val, i.isLt, Or.inr (Or.inl rfl)⟩)
      exact hsat.row _ hmem u ⟨hrow_fires, hexec⟩
    refine ⟨v, ⟨hu_reach.tail hstep_uv, hv_cfg, ?_, ?_, ?_, ?_, ?_, ?_⟩, hv_fresh⟩
    · intro m hm
      have hmem : (.and (.atom dCfg) (.atom (cInSym m (inputSymAt w m))),
          mod.stepAll (.atom (cInSym m (inputSymAt w m)))) ∈ atmInputGCIs w.length mod := by
        simp only [atmInputGCIs_def, List.mem_append]; left
        simp only [List.mem_flatMap, List.mem_range]
        exact ⟨m, hm, inputSymAt w m, inputSymAt_lt_three w m, by simp⟩
      exact (hspec.stepAll_iff _ u hu_cfg).mp (hsat.input _ hmem u ⟨hu_cfg, hu_in m hm⟩) v hstep_uv
    · rw [hcfg1]; dsimp only [Action.apply, stateIdxOf]
      rw [hBr.1] at hv_st; exact hv_st
    · rw [hcfg1]; simp only [Action.apply, outStatus_append]
      rw [hBr.2.1, hrow_out] at hv_out; exact hv_out
    · rw [hcfg1, Action.apply_inputPos, val_moveInputPos_eq_movePosNat]
      rw [hBr.2.2.1] at hinMv
      cases hdir : act.inputTape
      · rw [hdir] at hinMv; dsimp only [signIdx_eq1, signIdx_eq2, signIdx_eq3] at hinMv ⊢
        have hmem : (.and (.atom dCfg) (.and (.atom (dInPos (cfgOf coins).inputPos.val))
            (.atom (dInMove 1))),
            mod.stepAll (.atom (dInPos (cfgOf coins).inputPos.val))) ∈
            atmInputGCIs w.length mod := by
          simp only [atmInputGCIs_def, List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]
          exact ⟨_, hin_pos_lt, by simp⟩
        simpa [movePosNat_def, DLConcept.eval_eq1, DLConcept.eval_eq2, DLConcept.eval_eq3,
          DLConcept.eval_eq4, DLConcept.eval_eq5, DLConcept.eval_eq6, DLConcept.eval_eq7,
          DLConcept.eval_eq8] using (hspec.stepAll_iff _ u hu_cfg).mp
          (hsat.input _ hmem u ⟨hu_cfg, hu_inP, hinMv⟩) v hstep_uv
      · rw [hdir] at hinMv; dsimp only [signIdx_eq1, signIdx_eq2, signIdx_eq3] at hinMv ⊢
        have hmem : (.and (.atom dCfg) (.and (.atom (dInPos (cfgOf coins).inputPos.val))
            (.atom (dInMove 0))),
            mod.stepAll (.atom (dInPos (if (cfgOf coins).inputPos.val = 0 then 0
              else (cfgOf coins).inputPos.val - 1)))) ∈ atmInputGCIs w.length mod := by
          simp only [atmInputGCIs_def, List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]
          exact ⟨_, hin_pos_lt, by simp⟩
        have hv_in := (hspec.stepAll_iff _ u hu_cfg).mp
          (hsat.input _ hmem u ⟨hu_cfg, hu_inP, hinMv⟩) v hstep_uv
        have hmv : movePosNat w.length (cfgOf coins).inputPos.val 0 =
            if (cfgOf coins).inputPos.val = 0 then 0 else (cfgOf coins).inputPos.val - 1 := by
          simp [movePosNat_def]
        rwa [hmv]
      · rw [hdir] at hinMv; dsimp only [signIdx_eq1, signIdx_eq2, signIdx_eq3] at hinMv ⊢
        have hmem : (.and (.atom dCfg) (.and (.atom (dInPos (cfgOf coins).inputPos.val))
            (.atom (dInMove 2))),
            mod.stepAll (.atom (dInPos (if (cfgOf coins).inputPos.val + 1 < w.length + 2
              then (cfgOf coins).inputPos.val + 1 else w.length + 1)))) ∈
            atmInputGCIs w.length mod := by
          simp only [atmInputGCIs_def, List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]
          exact ⟨_, hin_pos_lt, by simp⟩
        have hv_in := (hspec.stepAll_iff _ u hu_cfg).mp
          (hsat.input _ hmem u ⟨hu_cfg, hu_inP, hinMv⟩) v hstep_uv
        have hmv : movePosNat w.length (cfgOf coins).inputPos.val 2 =
            if (cfgOf coins).inputPos.val + 1 < w.length + 2
            then (cfgOf coins).inputPos.val + 1 else w.length + 1 := by
          simp [movePosNat_def]
        rwa [hmv]
    · intro i j hj
      set pos := ((cfgOf coins).workTapePos i + (offset : ℤ)).toNat
      have hwh_u := hu_wh i
      obtain ⟨hCar, hBor⟩ := carry_borrow_exact hsat i.isLt hu_cfg hwh_u
      have hnextWh_to_v : I.interp (conceptPred (dWorkHead B i.val j)) [v] ↔
          I.interp (conceptPred (dNextWorkHead B i.val j)) [u] := by
        have horExec : (DLConcept.or (.atom (dExec false)) (.atom (dExec true))).eval I u := by
          cases b
          · exact Or.inl hexec
          · exact Or.inr hexec
        have hmemP : (.and (.atom dCfg) (.and (.or (.atom (dExec false)) (.atom (dExec true)))
            (.atom (dNextWorkHead B i.val j))),
            mod.stepAll (.atom (dWorkHead B i.val j))) ∈ atmHeadUpdGCIs tbl B mod := by
          simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨i.val, i.isLt, ?_⟩; simp only [List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
        have hmemN : (.and (.atom dCfg) (.and (.or (.atom (dExec false)) (.atom (dExec true)))
            (.neg (.atom (dNextWorkHead B i.val j)))),
            mod.stepAll (.neg (.atom (dWorkHead B i.val j)))) ∈ atmHeadUpdGCIs tbl B mod := by
          simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨i.val, i.isLt, ?_⟩; simp only [List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
        exact ⟨fun hv1 => by
            by_contra hu0
            exact (hspec.stepAll_iff _ u hu_cfg).mp (hsat.headUpd _ hmemN u ⟨hu_cfg, horExec, hu0⟩)
              v hstep_uv hv1,
          fun hu1 => (hspec.stepAll_iff _ u hu_cfg).mp
            (hsat.headUpd _ hmemP u ⟨hu_cfg, horExec, hu1⟩) v hstep_uv⟩
      rw [hnextWh_to_v, hcfg1]; dsimp only [Action.apply]
      have hmv_u := hmove_u i
      rw [hBr.2.2.2.2 i] at hmv_u
      have hcar1 := hCar (j + 1) (by omega)
      have hbor1 := hBor (j + 1) (by omega)
      have hpos_pos : 0 < pos := (hpos_bound coins i).1
      have hpos_z := (hpos_bound coins i).2.2
      cases hdir : (act.workTapes i).2
      · rw [hdir] at hmv_u; dsimp only [signIdx_eq1, signIdx_eq2, signIdx_eq3] at hmv_u
        have hzero : ((SignType.zero : SignType) : ℤ) = 0 := rfl
        have hnew : ((cfgOf coins).workTapePos i + ((SignType.zero : SignType) : ℤ) +
            (offset : ℤ)).toNat = pos := by rw [hzero]; simp [pos]
        rw [hnew, ← hwh_u j hj]
        have hS1 : (.and (.atom dCfg) (.and (.atom (dMove i.val 1))
            (.atom (dWorkHead B i.val j))), .atom (dNextWorkHead B i.val j)) ∈
            atmHeadUpdGCIs tbl B mod := by
          simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨i.val, i.isLt, ?_⟩; simp only [List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
        have hS2 : (.and (.atom dCfg) (.and (.atom (dMove i.val 1))
            (.neg (.atom (dWorkHead B i.val j)))), .neg (.atom (dNextWorkHead B i.val j))) ∈
            atmHeadUpdGCIs tbl B mod := by
          simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨i.val, i.isLt, ?_⟩; simp only [List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
        exact ⟨fun hn => by by_contra hw; exact hsat.headUpd _ hS2 u ⟨hu_cfg, hmv_u, hw⟩ hn,
          fun hw => hsat.headUpd _ hS1 u ⟨hu_cfg, hmv_u, hw⟩⟩
      · rw [hdir] at hmv_u; dsimp only [signIdx_eq1, signIdx_eq2, signIdx_eq3] at hmv_u
        have hneg : ((SignType.neg : SignType) : ℤ) = -1 := rfl
        have hnew : ((cfgOf coins).workTapePos i + ((SignType.neg : SignType) : ℤ) +
            (offset : ℤ)).toNat = pos - 1 := by rw [hneg]; omega
        rw [hnew, msbBit_pred hpos_pos hj]
        have hL1 : (.and (.atom dCfg) (.and (.atom (dMove i.val 0))
            (.and (.atom (dWorkHead B i.val j)) (.neg (.atom (dBorrow B i.val (j + 1)))))),
            .atom (dNextWorkHead B i.val j)) ∈ atmHeadUpdGCIs tbl B mod := by
          simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨i.val, i.isLt, ?_⟩; simp only [List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
        have hL2 : (.and (.atom dCfg) (.and (.atom (dMove i.val 0))
            (.and (.neg (.atom (dWorkHead B i.val j))) (.atom (dBorrow B i.val (j + 1))))),
            .atom (dNextWorkHead B i.val j)) ∈ atmHeadUpdGCIs tbl B mod := by
          simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨i.val, i.isLt, ?_⟩; simp only [List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
        have hL3 : (.and (.atom dCfg) (.and (.atom (dMove i.val 0))
            (.and (.atom (dWorkHead B i.val j)) (.atom (dBorrow B i.val (j + 1))))),
            .neg (.atom (dNextWorkHead B i.val j))) ∈ atmHeadUpdGCIs tbl B mod := by
          simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨i.val, i.isLt, ?_⟩; simp only [List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
        have hL4 : (.and (.atom dCfg) (.and (.atom (dMove i.val 0))
            (.and (.neg (.atom (dWorkHead B i.val j))) (.neg (.atom (dBorrow B i.val (j + 1)))))),
            .neg (.atom (dNextWorkHead B i.val j))) ∈ atmHeadUpdGCIs tbl B mod := by
          simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨i.val, i.isLt, ?_⟩; simp only [List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
        cases h1 : msbBit B pos j <;> cases h2 : decBorrow B pos (j + 1)
        · have hw0 : ¬ I.interp (conceptPred (dWorkHead B i.val j)) [u] := by
            intro h; have := (hwh_u j hj).mp h; rw [h1] at this; exact Bool.false_ne_true this
          have hb0 : ¬ I.interp (conceptPred (dBorrow B i.val (j + 1))) [u] := by
            intro h; have := hbor1.mp h; rw [h2] at this; exact Bool.false_ne_true this
          have hnn := hsat.headUpd _ hL4 u ⟨hu_cfg, hmv_u, hw0, hb0⟩
          simp only [DLConcept.eval_eq3, DLConcept.eval_eq4] at hnn
          exact iff_of_false hnn (by decide)
        · have hw0 : ¬ I.interp (conceptPred (dWorkHead B i.val j)) [u] := by
            intro h; have := (hwh_u j hj).mp h; rw [h1] at this; exact Bool.false_ne_true this
          have hb1 : I.interp (conceptPred (dBorrow B i.val (j + 1))) [u] := hbor1.mpr h2
          have hnp := hsat.headUpd _ hL2 u ⟨hu_cfg, hmv_u, hw0, hb1⟩
          simp only [DLConcept.eval_eq3] at hnp
          exact iff_of_true hnp (by decide)
        · have hw1 : I.interp (conceptPred (dWorkHead B i.val j)) [u] := (hwh_u j hj).mpr h1
          have hb0 : ¬ I.interp (conceptPred (dBorrow B i.val (j + 1))) [u] := by
            intro h; have := hbor1.mp h; rw [h2] at this; exact Bool.false_ne_true this
          have hnp := hsat.headUpd _ hL1 u ⟨hu_cfg, hmv_u, hw1, hb0⟩
          simp only [DLConcept.eval_eq3] at hnp
          exact iff_of_true hnp (by decide)
        · have hw1 : I.interp (conceptPred (dWorkHead B i.val j)) [u] := (hwh_u j hj).mpr h1
          have hb1 : I.interp (conceptPred (dBorrow B i.val (j + 1))) [u] := hbor1.mpr h2
          have hnn := hsat.headUpd _ hL3 u ⟨hu_cfg, hmv_u, hw1, hb1⟩
          simp only [DLConcept.eval_eq3, DLConcept.eval_eq4] at hnn
          exact iff_of_false hnn (by decide)
      · rw [hdir] at hmv_u; dsimp only [signIdx_eq1, signIdx_eq2, signIdx_eq3] at hmv_u
        have hposZ : ((SignType.pos : SignType) : ℤ) = 1 := rfl
        have hnew : ((cfgOf coins).workTapePos i + ((SignType.pos : SignType) : ℤ) +
            (offset : ℤ)).toNat = pos + 1 := by rw [hposZ]; omega
        rw [hnew, msbBit_succ hj]
        have hR1 : (.and (.atom dCfg) (.and (.atom (dMove i.val 2))
            (.and (.atom (dWorkHead B i.val j)) (.neg (.atom (dCarry B i.val (j + 1)))))),
            .atom (dNextWorkHead B i.val j)) ∈ atmHeadUpdGCIs tbl B mod := by
          simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨i.val, i.isLt, ?_⟩; simp only [List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
        have hR2 : (.and (.atom dCfg) (.and (.atom (dMove i.val 2))
            (.and (.neg (.atom (dWorkHead B i.val j))) (.atom (dCarry B i.val (j + 1))))),
            .atom (dNextWorkHead B i.val j)) ∈ atmHeadUpdGCIs tbl B mod := by
          simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨i.val, i.isLt, ?_⟩; simp only [List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
        have hR3 : (.and (.atom dCfg) (.and (.atom (dMove i.val 2))
            (.and (.atom (dWorkHead B i.val j)) (.atom (dCarry B i.val (j + 1))))),
            .neg (.atom (dNextWorkHead B i.val j))) ∈ atmHeadUpdGCIs tbl B mod := by
          simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨i.val, i.isLt, ?_⟩; simp only [List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
        have hR4 : (.and (.atom dCfg) (.and (.atom (dMove i.val 2))
            (.and (.neg (.atom (dWorkHead B i.val j))) (.neg (.atom (dCarry B i.val (j + 1)))))),
            .neg (.atom (dNextWorkHead B i.val j))) ∈ atmHeadUpdGCIs tbl B mod := by
          simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨i.val, i.isLt, ?_⟩; simp only [List.mem_append]; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
        cases h1 : msbBit B pos j <;> cases h2 : incCarry B pos (j + 1)
        · have hw0 : ¬ I.interp (conceptPred (dWorkHead B i.val j)) [u] := by
            intro h; have := (hwh_u j hj).mp h; rw [h1] at this; exact Bool.false_ne_true this
          have hc0 : ¬ I.interp (conceptPred (dCarry B i.val (j + 1))) [u] := by
            intro h; have := hcar1.mp h; rw [h2] at this; exact Bool.false_ne_true this
          have hnn := hsat.headUpd _ hR4 u ⟨hu_cfg, hmv_u, hw0, hc0⟩
          simp only [DLConcept.eval_eq3, DLConcept.eval_eq4] at hnn
          exact iff_of_false hnn (by decide)
        · have hw0 : ¬ I.interp (conceptPred (dWorkHead B i.val j)) [u] := by
            intro h; have := (hwh_u j hj).mp h; rw [h1] at this; exact Bool.false_ne_true this
          have hc1 : I.interp (conceptPred (dCarry B i.val (j + 1))) [u] := hcar1.mpr h2
          have hnp := hsat.headUpd _ hR2 u ⟨hu_cfg, hmv_u, hw0, hc1⟩
          simp only [DLConcept.eval_eq3] at hnp
          exact iff_of_true hnp (by decide)
        · have hw1 : I.interp (conceptPred (dWorkHead B i.val j)) [u] := (hwh_u j hj).mpr h1
          have hc0 : ¬ I.interp (conceptPred (dCarry B i.val (j + 1))) [u] := by
            intro h; have := hcar1.mp h; rw [h2] at this; exact Bool.false_ne_true this
          have hnp := hsat.headUpd _ hR1 u ⟨hu_cfg, hmv_u, hw1, hc0⟩
          simp only [DLConcept.eval_eq3] at hnp
          exact iff_of_true hnp (by decide)
        · have hw1 : I.interp (conceptPred (dWorkHead B i.val j)) [u] := (hwh_u j hj).mpr h1
          have hc1 : I.interp (conceptPred (dCarry B i.val (j + 1))) [u] := hcar1.mpr h2
          have hnn := hsat.headUpd _ hR3 u ⟨hu_cfg, hmv_u, hw1, hc1⟩
          simp only [DLConcept.eval_eq3, DLConcept.eval_eq4] at hnn
          exact iff_of_false hnn (by decide)
    · intro p y hy
      have hlenp : p.length = D := hy.length_eq
      obtain ⟨x, hx⟩ := tapePath_exists hspec hsat le_rfl u hu_cfg p hlenp
      rw [← hcopy u v hu_reach hu_cfg hstep_uv p hlenp x y hx hy]
      have hlv := tapePath_level hspec hsat hx le_rfl hu_cfg
      have hExec_x : (DLConcept.or (.atom (dExec false)) (.atom (dExec true))).eval I x := by
        cases b
        · exact Or.inl (tapePath_prop_down hspec hsat (dExec false) (fun d hd => by
            simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range]
            refine ⟨d, hd, ?_⟩; simp only [List.mem_append]; left; left; simp)
            hx le_rfl hu_cfg hexec)
        · exact Or.inr (tapePath_prop_down hspec hsat (dExec true) (fun d hd => by
            simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range]
            refine ⟨d, hd, ?_⟩; simp only [List.mem_append]; left; left; simp)
            hx le_rfl hu_cfg hexec)
      set cell := pathVal (p.take B)
      set tIdx := pathVal ((p.drop B).take tapeBits)
      set slot := p.getD (B + tapeBits) false
      have hslot_eq : I.interp (conceptPred (dAddrBit (B + tapeBits))) [x] ↔ slot = true := by
        rw [tapePath_bits hspec hsat hx le_rfl hu_cfg (B + tapeBits)
          (by change B + tapeBits < B + tapeBits + 1; omega)]
        simp only [slot, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hlenp]; change B + tapeBits < B + tapeBits + 1; omega)]
        rfl
      by_cases hhead : ∃ (i : Fin kT), tIdx = i.val ∧
          cell = ((cfgOf coins).workTapePos i + (offset : ℤ)).toNat
      · obtain ⟨i, hti, hci⟩ := hhead
        have hpos_lt : ((cfgOf coins).workTapePos i + (offset : ℤ)).toNat < 2 ^ B := by
          have := (hpos_bound coins i).2.1; omega
        have hhm : I.interp (conceptPred (dHeadMatch B i.val B)) [x] :=
          (headMatch_leaf hspec hsat i.isLt hpos_lt hu_cfg (hu_wh i) hx).mpr hci
        have htm : (dlTapeMatch B tapeBits i.val).eval I x :=
          (tapeMatch_leaf hspec hsat i.isLt hu_cfg hx).mpr hti
        set s := (row.wWrites b).getD i.val 0
        have hs : s < 3 := ((compileATM_valid atm eS).2.2 row hrow_mem).2.2.2.2.2 b |>.2.2.1
          i.val i.isLt
        have hwx : I.interp (conceptPred (dWriteSym i.val s)) [x] :=
          tapePath_prop_down hspec hsat (dWriteSym i.val s) (fun d hd => by
            simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range]
            refine ⟨d, hd, ?_⟩; simp only [List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_range]; exact ⟨i.val, i.isLt, s, hs, by simp⟩)
            hx le_rfl hu_cfg (hwrite_u i)
        have hexp_s : I.interp (conceptPred dExpBit) [x] ↔ symBit s slot = true := by
          cases hslot : slot
          · have hmem : (.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i.val B))
                (.and (dlTapeMatch B tapeBits i.val)
                  (.and (.atom (dWriteSym i.val s)) (.neg (.atom (dAddrBit (B + tapeBits))))))),
                dlBitLit dExpBit (symBit s false)) ∈ atmLeafGCIs tbl B := by
              simp only [atmLeafGCIs_def, List.mem_append]; right
              simp only [List.mem_flatMap, List.mem_range]
              exact ⟨i.val, i.isLt, s, hs, by dsimp only [D, tapeBits, tbl, compileATM_def]; simp⟩
            have hns : ¬ I.interp (conceptPred (dAddrBit (B + tapeBits))) [x] := by
              intro h; have := hslot_eq.mp h; rw [hslot] at this; exact Bool.false_ne_true this
            exact (dlBitLit_eval I _ _ x).mp (hsat.leaf _ hmem x ⟨hlv, hhm, htm, hwx, hns⟩)
          · have hmem : (.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i.val B))
                (.and (dlTapeMatch B tapeBits i.val)
                  (.and (.atom (dWriteSym i.val s)) (.atom (dAddrBit (B + tapeBits)))))),
                dlBitLit dExpBit (symBit s true)) ∈ atmLeafGCIs tbl B := by
              simp only [atmLeafGCIs_def, List.mem_append]; right
              simp only [List.mem_flatMap, List.mem_range]
              exact ⟨i.val, i.isLt, s, hs, by dsimp only [D, tapeBits, tbl, compileATM_def]; simp⟩
            exact (dlBitLit_eval I _ _ x).mp
              (hsat.leaf _ hmem x ⟨hlv, hhm, htm, hwx, hslot_eq.mpr hslot⟩)
        have hleaf_new : cfgLeafBit (cfgOf (coins ++ [b])) B p = symBit s slot := by
          rw [hcfg1]; dsimp only [cfgLeafBit_def, Action.apply]
          have hti_lt : pathVal ((p.drop B).take (tapeBitsOf kT)) < kT := by
            change tIdx < kT; rw [hti]; exact i.isLt
          simp only [hti_lt, ↓reduceDIte]
          have hfin : (⟨pathVal ((p.drop B).take (tapeBitsOf kT)), hti_lt⟩ : Fin kT) = i :=
            Fin.ext hti
          rw [hfin]
          have hcell_eq : ((pathVal (p.take B) : ℤ) - (2 ^ (B - 1) : ℕ)) =
              (cfgOf coins).workTapePos i := by
            change ((cell : ℤ) - (offset : ℤ)) = _
            rw [hci]; exact (hpos_bound coins i).2.2
          rw [hcell_eq]
          have hwrEq := hBr.2.2.2.1 i
          cases hw : (act.workTapes i).1 with
          | none =>
            simp only [hw, Option.getD_none, hrow_wr i, idxToOptBool_optBoolIdx] at hwrEq
            dsimp only [Cfg.workTapeSymbols] at hwrEq
            exact congrArg (fun k => symBit k slot) hwrEq.symm
          | some sym =>
            simp only [hw, Option.getD_some] at hwrEq
            simp only [Function.update_self]
            exact congrArg (fun k => symBit k slot) hwrEq.symm
        rw [hexp_s, hleaf_new]
      · have hnotAny : ¬ (dlAnyHeadCell kT B tapeBits).eval I x := by
          simp only [dlAnyHeadCell_def, DLConcept.eval_bigOr, List.mem_map, List.mem_range,
            not_exists, not_and]
          rintro _ ⟨i, hi, rfl⟩ ⟨htm, hhm⟩
          have hpos_lt : ((cfgOf coins).workTapePos ⟨i, hi⟩ + (offset : ℤ)).toNat < 2 ^ B := by
            have := (hpos_bound coins ⟨i, hi⟩).2.1; omega
          exact hhead ⟨⟨i, hi⟩, (tapeMatch_leaf hspec hsat hi hu_cfg hx).mp htm,
            (headMatch_leaf hspec hsat hi hpos_lt hu_cfg (hu_wh ⟨i, hi⟩) hx).mp hhm⟩
        have hExpCur : I.interp (conceptPred dExpBit) [x] ↔ I.interp (conceptPred dCurBit) [x] := by
          have hmemP : (.and (.atom (dLevel D)) (.and (.or (.atom (dExec false))
              (.atom (dExec true)))
              (.and (.neg (dlAnyHeadCell tbl.kT B tapeBits)) (.atom dCurBit))),
              .atom dExpBit) ∈ atmLeafGCIs tbl B := by
            simp only [atmLeafGCIs_def, List.mem_append]; left
            dsimp only [D, tapeBits, tbl, compileATM_def]; simp
          have hmemN : (.and (.atom (dLevel D)) (.and (.or (.atom (dExec false))
              (.atom (dExec true)))
              (.and (.neg (dlAnyHeadCell tbl.kT B tapeBits)) (.neg (.atom dCurBit)))),
              .neg (.atom dExpBit)) ∈ atmLeafGCIs tbl B := by
            simp only [atmLeafGCIs_def, List.mem_append]; left
            dsimp only [D, tapeBits, tbl, compileATM_def]; simp
          constructor
          · intro he; by_contra hnc
            exact hsat.leaf _ hmemN x ⟨hlv, hExec_x, hnotAny, hnc⟩ he
          · intro hc; exact hsat.leaf _ hmemP x ⟨hlv, hExec_x, hnotAny, hc⟩
        have hleaf_eq : cfgLeafBit (cfgOf (coins ++ [b])) B p = cfgLeafBit (cfgOf coins) B p := by
          rw [hcfg1]; dsimp only [cfgLeafBit_def, Action.apply]
          split_ifs with hti_lt
          · have hne : ((pathVal (p.take B) : ℤ) - (2 ^ (B - 1) : ℕ)) ≠
                (cfgOf coins).workTapePos ⟨pathVal ((p.drop B).take (tapeBitsOf kT)), hti_lt⟩ := by
              intro heq
              apply hhead ⟨⟨pathVal ((p.drop B).take (tapeBitsOf kT)), hti_lt⟩, rfl, ?_⟩
              have h1 := (hpos_bound coins
                ⟨pathVal ((p.drop B).take (tapeBitsOf kT)), hti_lt⟩).2.2
              change cell = _
              have heq' : (cell : ℤ) - (offset : ℤ) = _ := heq
              omega
            cases (act.workTapes ⟨pathVal ((p.drop B).take (tapeBitsOf kT)), hti_lt⟩).1 with
            | none => rfl
            | some sym =>
              exact congrArg (fun x => symBit (optBoolIdx x) slot) (Function.update_of_ne hne _ _)
          · rfl
        rw [hExpCur, hu_leaf p x hx, hleaf_eq]
  have hHalted_accept : ∀ coins u, (cfgOf coins).state = none → CfgValid coins u →
      (cfgOf coins).output = [true] := by
    intro coins u hst ⟨_, hu_cfg, _, hu_st, hu_out, _, _, _⟩
    have hst_n : I.interp (conceptPred (dState tbl.numStates)) [u] := by rwa [hst] at hu_st
    have hout1 : I.interp (conceptPred (dOut 1)) [u] := by
      by_contra hno
      exact hnoRej u (hsat.init (.and (.atom dCfg) (.and (.atom (dState tbl.numStates))
        (.neg (.atom (dOut 1)))), .atom dReject)
        (by simp only [atmInitGCIs_def, List.mem_append]; left; simp) u ⟨hu_cfg, hst_n, hno⟩)
    cases ho : (cfgOf coins).output with
    | nil =>
      rw [ho, outStatus_eq1] at hu_out
      exact False.elim (hsat.init (.and (.atom (dOut 0)) (.atom (dOut 1)), .bot)
        (by simp only [atmInitGCIs_def, List.mem_append]; left; simp) u ⟨hu_out, hout1⟩)
    | cons b rest =>
      cases b
      · rw [ho] at hu_out; simp only [outStatus_unfold] at hu_out
        exact False.elim (hsat.init (.and (.atom (dOut 2)) (.atom (dOut 1)), .bot)
          (by simp only [atmInitGCIs_def, List.mem_append]; left; simp) u ⟨hu_out, hout1⟩)
      · cases rest with
        | nil => rfl
        | cons _ _ =>
          rw [ho] at hu_out; simp only [outStatus_unfold] at hu_out
          exact False.elim (hsat.init (.and (.atom (dOut 2)) (.atom (dOut 1)), .bot)
            (by simp only [atmInitGCIs_def, List.mem_append]; left; simp) u ⟨hu_out, hout1⟩)
  have hMain : ∀ (m : ℕ) (coins : List Bool) (u : Δ),
      coins.length + m = t → CfgValid coins u → I.interp (conceptPred dFresh) [u] →
      atm.AcceptsWithin m (cfgOf coins) := by
    intro m
    induction m with
    | zero =>
      intro coins u hlen hval _
      have hhalt : (cfgOf coins).state = none :=
        halted_of_runsInTime_stepCoins atm hT (by omega)
      exact (atm.acceptsWithin_of_halted hhalt).mpr (hHalted_accept coins u hhalt hval)
    | succ m' ih =>
      intro coins u hlen hval hfresh
      cases hst : (cfgOf coins).state with
      | none =>
        exact (atm.acceptsWithin_of_halted hst).mpr (hHalted_accept coins u hst hval)
      | some qS =>
        have hqLt : (eS qS).val < tbl.numStates := (eS qS).isLt
        have hu_cfg := hval.2.1
        have hu_st := hval.2.2.2.1
        have hst_q : I.interp (conceptPred (dState (eS qS).val)) [u] := by rwa [hst] at hu_st
        have hisU : tbl.isUniv.getD (eS qS).val false = atm.universal qS := by
          simp only [tbl, compileATM_def, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hqLt :
              (eS qS).val < (List.finRange numStates).length),
            Option.map_some, Option.getD_some, List.getElem_finRange]
          simp
        cases huniv : atm.universal qS
        · rw [atm.acceptsWithin_succ_of_existential hst huniv]
          have hmem : (.and (.atom dCfg) (.and (.atom dFresh) (.atom (dState (eS qS).val))),
              .or (.atom (dExec false)) (.atom (dExec true))) ∈ atmModeGCIs tbl mod := by
            simp only [atmModeGCIs_def, List.mem_flatMap, List.mem_range]
            exact ⟨(eS qS).val, hqLt, by rw [hisU, huniv]; simp⟩
          rcases hsat.mode _ hmem u ⟨hu_cfg, hfresh, hst_q⟩ with hbf | hbt
          · obtain ⟨v, hv, hvf⟩ := hExec_step coins qS false u hst hval hbf
            refine ⟨false, ?_⟩
            have hNextEq : cfgOf (coins ++ [false]) = atm.next false (cfgOf coins) :=
              stepCoins_append_singleton atm _ coins false
            exact hNextEq ▸ ih (coins ++ [false]) v (by simp; omega) hv hvf
          · obtain ⟨v, hv, hvf⟩ := hExec_step coins qS true u hst hval hbt
            refine ⟨true, ?_⟩
            have hNextEq : cfgOf (coins ++ [true]) = atm.next true (cfgOf coins) :=
              stepCoins_append_singleton atm _ coins true
            exact hNextEq ▸ ih (coins ++ [true]) v (by simp; omega) hv hvf
        · rw [atm.acceptsWithin_succ_of_universal hst huniv]
          have hCl : I.interp (conceptPred dClone) [u] := by
            have hmem : (.and (.atom dCfg) (.and (.atom dFresh) (.atom (dState (eS qS).val))),
                .atom dClone) ∈ atmModeGCIs tbl mod := by
              simp only [atmModeGCIs_def, List.mem_flatMap, List.mem_range]
              exact ⟨(eS qS).val, hqLt, by rw [hisU, huniv]; simp⟩
            exact hsat.mode _ hmem u ⟨hu_cfg, hfresh, hst_q⟩
          have hClStep : (.and (.atom dCfg) (.and (.atom dClone) (.atom (dState (eS qS).val))),
              .and (mod.stepEx (.and (.atom dCfg)
                  (.and (.atom (dState (eS qS).val)) (.atom (dExec false)))))
                (mod.stepEx (.and (.atom dCfg)
                  (.and (.atom (dState (eS qS).val)) (.atom (dExec true)))))) ∈
              atmModeGCIs tbl mod := by
            simp only [atmModeGCIs_def, List.mem_flatMap, List.mem_range]
            exact ⟨(eS qS).val, hqLt, by rw [hisU, huniv]; simp⟩
          have ⟨hExF, hExT⟩ := hsat.mode _ hClStep u ⟨hu_cfg, hCl, hst_q⟩
          intro b
          have ⟨ub, hstep_ub, hub_cfg, hub_st, hub_exec⟩ :
              ∃ ub, CfgStep u ub ∧ I.interp (conceptPred dCfg) [ub] ∧
                I.interp (conceptPred (dState (eS qS).val)) [ub] ∧
                I.interp (conceptPred (dExec b)) [ub] := by
            cases b
            · exact (hspec.stepEx_iff _ u hu_cfg).mp hExF
            · exact (hspec.stepEx_iff _ u hu_cfg).mp hExT
          have hub_val : CfgValid coins ub := by
            refine ⟨hval.1.tail hstep_ub, hub_cfg, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro m hm
              have hmem : (.and (.atom dCfg) (.atom (cInSym m (inputSymAt w m))),
                  mod.stepAll (.atom (cInSym m (inputSymAt w m)))) ∈ atmInputGCIs w.length mod := by
                simp only [atmInputGCIs_def, List.mem_append]; left
                simp only [List.mem_flatMap, List.mem_range]
                exact ⟨m, hm, inputSymAt w m, inputSymAt_lt_three w m, by simp⟩
              exact (hspec.stepAll_iff _ u hu_cfg).mp
                (hsat.input _ hmem u ⟨hu_cfg, hval.2.2.1 m hm⟩) ub hstep_ub
            · rw [hst]; exact hub_st
            · have hout3 := outStatus_lt_three (cfgOf coins).output
              have hmem : (.and (.atom dCfg) (.and (.atom dClone)
                  (.atom (dOut (outStatus (cfgOf coins).output)))),
                  mod.stepAll (.atom (dOut (outStatus (cfgOf coins).output)))) ∈
                  atmModeGCIs tbl mod := by
                simp only [atmModeGCIs_def, List.mem_flatMap, List.mem_range]
                refine ⟨(eS qS).val, hqLt, ?_⟩
                rw [hisU, huniv]; simp only [↓reduceIte, List.mem_append, List.mem_map,
                  List.mem_range]
                exact Or.inr ⟨_, hout3, rfl⟩
              exact (hspec.stepAll_iff _ u hu_cfg).mp
                (hsat.mode _ hmem u ⟨hu_cfg, hCl, hval.2.2.2.2.1⟩) ub hstep_ub
            · have hm := (cfgOf coins).inputPos.isLt
              have hmem : (.and (.atom dCfg) (.and (.atom dClone)
                  (.atom (dInPos (cfgOf coins).inputPos.val))),
                  mod.stepAll (.atom (dInPos (cfgOf coins).inputPos.val))) ∈
                  atmInputGCIs w.length mod := by
                simp only [atmInputGCIs_def, List.mem_append]; right
                simp only [List.mem_flatMap, List.mem_range]
                exact ⟨_, hm, by simp⟩
              exact (hspec.stepAll_iff _ u hu_cfg).mp
                (hsat.input _ hmem u ⟨hu_cfg, hCl, hval.2.2.2.2.2.1⟩) ub hstep_ub
            · intro i j hj
              rw [← hval.2.2.2.2.2.2.1 i j hj]
              have hmemP : (.and (.atom dCfg) (.and (.atom dClone) (.atom (dWorkHead B i.val j))),
                  mod.stepAll (.atom (dWorkHead B i.val j))) ∈ atmHeadUpdGCIs tbl B mod := by
                simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
                refine ⟨i.val, i.isLt, ?_⟩; simp only [List.mem_append]; right
                simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
              have hmemN : (.and (.atom dCfg) (.and (.atom dClone)
                  (.neg (.atom (dWorkHead B i.val j)))),
                  mod.stepAll (.neg (.atom (dWorkHead B i.val j)))) ∈ atmHeadUpdGCIs tbl B mod := by
                simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range]
                refine ⟨i.val, i.isLt, ?_⟩; simp only [List.mem_append]; right
                simp only [List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
              constructor
              · intro h1; by_contra hn
                exact (hspec.stepAll_iff _ u hu_cfg).mp
                  (hsat.headUpd _ hmemN u ⟨hu_cfg, hCl, hn⟩) ub hstep_ub h1
              · intro h1
                exact (hspec.stepAll_iff _ u hu_cfg).mp
                  (hsat.headUpd _ hmemP u ⟨hu_cfg, hCl, h1⟩) ub hstep_ub
            · intro p y hy
              have hlenp := hy.length_eq
              obtain ⟨x, hx⟩ := tapePath_exists hspec hsat le_rfl u hu_cfg p hlenp
              rw [← hcopy u ub hval.1 hu_cfg hstep_ub p hlenp x y hx hy]
              have hlv := tapePath_level hspec hsat hx le_rfl hu_cfg
              have hClX : I.interp (conceptPred dClone) [x] :=
                tapePath_prop_down hspec hsat dClone (fun d hd => by
                  simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range]
                  refine ⟨d, hd, ?_⟩; simp only [List.mem_append]; left; left; simp)
                  hx le_rfl hu_cfg hCl
              have hExpCur : I.interp (conceptPred dExpBit) [x] ↔
                  I.interp (conceptPred dCurBit) [x] := by
                have hmemP : (.and (.atom (dLevel D)) (.and (.atom dClone) (.atom dCurBit)),
                    .atom dExpBit) ∈ atmLeafGCIs tbl B := by
                  simp only [atmLeafGCIs_def, List.mem_append]; left
                  dsimp only [D, tapeBits, tbl, compileATM_def]; simp
                have hmemN : (.and (.atom (dLevel D)) (.and (.atom dClone) (.neg (.atom dCurBit))),
                    .neg (.atom dExpBit)) ∈ atmLeafGCIs tbl B := by
                  simp only [atmLeafGCIs_def, List.mem_append]; left
                  dsimp only [D, tapeBits, tbl, compileATM_def]; simp
                constructor
                · intro he; by_contra hnc; exact hsat.leaf _ hmemN x ⟨hlv, hClX, hnc⟩ he
                · intro hc; exact hsat.leaf _ hmemP x ⟨hlv, hClX, hc⟩
              rw [hExpCur, hval.2.2.2.2.2.2.2 p x hx]
          obtain ⟨v, hv, hvf⟩ := hExec_step coins qS b ub hst hub_val hub_exec
          have hNextEq : cfgOf (coins ++ [b]) = atm.next b (cfgOf coins) :=
            stepCoins_append_singleton atm _ coins b
          exact hNextEq ▸ ih (coins ++ [b]) v (by simp; omega) hv hvf
  have hval0 : CfgValid [] u₀ := by
    refine ⟨.refl, hu₀_cfg, hu₀_in, ?_, ?_, ?_, ?_, ?_⟩
    · have hst0 : (cfgOf []).state = some atm.toPTM.initial := rfl
      rw [hst0]
      exact hsat.init (.and (.atom dCfg) (.atom dInitNode), .atom (dState tbl.initQ))
        (by simp only [atmInitGCIs_def, List.mem_append]; left; simp) u₀ ⟨hu₀_cfg, hu₀_init⟩
    · have hout0 : outStatus (cfgOf []).output = 0 := rfl
      rw [hout0]
      exact hsat.init (.and (.atom dCfg) (.atom dInitNode), .atom (dOut 0))
        (by simp only [atmInitGCIs_def, List.mem_append]; left; simp) u₀ ⟨hu₀_cfg, hu₀_init⟩
    · have hin0 : (cfgOf []).inputPos.val = 1 := by
        simp [cfgOf, MultiTapePTM.stepCoins, MultiTapeNTM.initCfg, Cfg.init,
          Nat.mod_eq_of_lt (by omega : 1 < w.length + 2)]
      rw [hin0]
      exact hsat.init (.and (.atom dCfg) (.atom dInitNode), .atom (dInPos 1))
        (by simp only [atmInitGCIs_def, List.mem_append]; left; simp) u₀ ⟨hu₀_cfg, hu₀_init⟩
    · intro i j hj
      have hpos0 : ((cfgOf []).workTapePos i + (offset : ℤ)).toNat = offset := by
        have : (cfgOf []).workTapePos i = 0 := rfl
        simp [this]
      rw [hpos0]
      have hmem : (.and (.atom dCfg) (.atom dInitNode),
          dlBitLit (dWorkHead B i.val j) (decide (j = 0))) ∈ atmInitGCIs tbl B := by
        simp only [atmInitGCIs_def, List.mem_append]; right
        simp only [List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨i.val, i.isLt, j, hj, rfl⟩
      have h1 := (dlBitLit_eval I _ _ u₀).mp (hsat.init _ hmem u₀ ⟨hu₀_cfg, hu₀_init⟩)
      have hmsb : msbBit B offset j = decide (j = 0) := by
        dsimp only [msbBit_def]; dsimp only [offset]; rw [Nat.testBit_two_pow]
        simp only [decide_eq_decide]; omega
      rwa [hmsb]
    · intro p x hx
      have hlv := tapePath_level hspec hsat hx le_rfl hu₀_cfg
      have hInX : I.interp (conceptPred dInitNode) [x] :=
        tapePath_prop_down hspec hsat dInitNode (fun d hd => by
          simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨d, hd, ?_⟩; simp only [List.mem_append]; left; left; simp)
          hx le_rfl hu₀_cfg hu₀_init
      have hnc : ¬ I.interp (conceptPred dCurBit) [x] :=
        hsat.leaf (.and (.atom (dLevel D)) (.atom dInitNode), .neg (.atom dCurBit))
          (by
            simp only [atmLeafGCIs_def, List.mem_append]; left
            dsimp only [D, tapeBits, tbl, compileATM_def]; simp)
          x ⟨hlv, hInX⟩
      have hblank : cfgLeafBit (cfgOf []) B p = false := by
        dsimp only [cfgLeafBit_def]
        split_ifs with hti
        · have h0 : ∀ z : ℤ, (cfgOf []).workTapes ⟨_, hti⟩ z = none := fun _ => rfl
          rw [h0]; cases p.getD (B + tapeBits) false <;> rfl
        · rfl
      simp [hnc, hblank]
  have hfresh0 : I.interp (conceptPred dFresh) [u₀] :=
    hsat.init (.and (.atom dCfg) (.atom dInitNode), .atom dFresh)
      (by simp only [atmInitGCIs_def, List.mem_append]; left; simp) u₀ ⟨hu₀_cfg, hu₀_init⟩
  exact ⟨t, hMain t [] u₀ (by simp) hval0 hfresh0⟩

end Papers.arxiv_2203_09361
