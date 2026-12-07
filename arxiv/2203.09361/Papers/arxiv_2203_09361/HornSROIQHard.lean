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

public import Papers.arxiv_2203_09361.HornSROIQHardSound
public import Papers.arxiv_2203_09361.HornSROIQHardSoundAPI
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Data.Fintype.Card
import Papers.arxiv_2203_09361.PDDLFOUpper
import Mathlib.Tactic.Linarith

/-!
# Horn-SROIQ 2ExpTime-Hardness and Theorem 5

This module proves completeness of the uniform `AEXPSPACE` → 1-step Horn-$\mathcal{SROIQ}$ eKAB
reduction (`atm_accepts_complete`), full task well-formedness and plan-existence equivalence
(`mkATMSROIQTask_wellFormed`, `mkATMSROIQTask_plan_iff`), and the headline lower bounds:
- **Theorem 4 (Hardness)**: `oneStepHornSROIQ_hard_TwoEXP`,
- **Theorem 5** (`thm:horn-sroiq-no-polynomial-compilation`): `hornSROIQ_no_poly_compilation`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM Cslib.Complexity

/-! ### Completeness of `mkATMSROIQTBox` -/

/-- Completeness of the Horn-$\mathcal{SROIQ}$ ATM reduction: if `atm.Accepts w`, then every model
of `(mkATMSROIQTBox tbl w.length B, mkATMSROIQInit w)` satisfies `cAcc(0)`. -/
theorem atm_accepts_complete {kT numStates : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) (eS : State ≃ Fin numStates)
    (w : List Bool) {B S : ℕ} (hB : 2 ≤ B)
    (hS : atm.toPTM.toNTM.RunsInSpace w S)
    (hSB : S + 2 ≤ 2 ^ (B - 1)) :
    let tbl := compileATM atm eS
    let T := mkATMSROIQTBox tbl w.length B
    let init := mkATMSROIQInit w
    atm.Accepts w → EntailsUCQ init T.toTBox (fun _ => 0) (iqQuery cAcc 0) := by
  intro tbl T init ⟨tAcc, hAcc⟩ Δ hne I hIinit hITBox
  set offset : ℕ := 2 ^ (B - 1)
  have h2B : 2 ^ B = 2 * offset := by
    have : B = (B - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  let cfgOf (coins : List Bool) : Cfg kT Bool State w :=
    atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)
  have optBoolIdx_lt_three : ∀ o : Option Bool, optBoolIdx o < 3 := fun o => by
    cases o with
    | none => simp [optBoolIdx_eq1]
    | some b => cases b <;> simp [optBoolIdx_eq2, optBoolIdx_eq3]
  have hheadBnd : ∀ coins (i : Fin kT),
      0 < (cfgOf coins).workTapePos i + (offset : ℤ) ∧
      (cfgOf coins).workTapePos i + (offset : ℤ) + 1 < (2 ^ B : ℤ) := by
    intro coins i
    have habs : ((cfgOf coins).workTapePos i).natAbs ≤ S :=
      (space_bound_stepCoins atm hS coins i).1
    have h2BZ : (2 ^ B : ℤ) = 2 * (offset : ℤ) := by exact_mod_cast h2B
    have hSBZ : (S : ℤ) + 2 ≤ (offset : ℤ) := by exact_mod_cast hSB
    omega
  have hheadNat : ∀ coins (i : Fin kT),
      0 < ((cfgOf coins).workTapePos i + (offset : ℤ)).toNat ∧
      ((cfgOf coins).workTapePos i + (offset : ℤ)).toNat + 1 < 2 ^ B := by
    intro coins i
    have h1 := hheadBnd coins i
    have h2 : (2 ^ B : ℤ) = ((2 ^ B : ℕ) : ℤ) := by push_cast; rfl
    rw [h2] at h1; omega
  have ⟨hBase, hChains⟩ := (HornSROIQTBox.satisfiesTBox_iff I T).mp hITBox
  have ⟨hInv, hAx⟩ := (satisfies_hornALCHOIQ_iff I T.base).mp hBase
  have hTree : ∀ ax ∈ atmTreeAxioms tbl B, ax ∈ T.base.axioms := fun ax h => by
    simp [T, mkATMSROIQTBox_def, h]
  have hInAx : ∀ ax ∈ atmInputAxioms w.length, ax ∈ T.base.axioms := fun ax h => by
    simp [T, mkATMSROIQTBox_def, h]
  have hRowAx : ∀ row ∈ tbl.rows, ∀ ax ∈ atmRowAxioms tbl w.length row, ax ∈ T.base.axioms :=
    fun row hr ax ha => by
      simp only [T, mkATMSROIQTBox_def, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inl (Or.inr ⟨row, hr, ha⟩))
  have hAccAx : ∀ ax ∈ atmAcceptAxioms tbl, ax ∈ T.base.axioms := fun ax h => by
    simp [T, mkATMSROIQTBox_def, h]
  have hSubAx : ∀ ax ∈ atmRoleSubAxioms B, ax ∈ T.base.axioms := fun ax h => by
    simp [T, mkATMSROIQTBox_def, h]
  have hConj : ∀ lhs d, HornALCHOIQAxiom.conj lhs (some d) ∈ T.base.axioms →
      ∀ x : Δ, (∀ c ∈ lhs, I.interp (conceptPred c) [x]) → I.interp (conceptPred d) [x] :=
    fun lhs d hm => hAx _ hm
  have hExR : ∀ c r d, HornALCHOIQAxiom.exR c r d ∈ T.base.axioms →
      ∀ x : Δ, I.interp (conceptPred c) [x] →
        ∃ y : Δ, I.interp (rolePred r) [x, y] ∧ I.interp (conceptPred d) [y] :=
    fun c r d hm => hAx _ hm
  have hExL : ∀ r c d, HornALCHOIQAxiom.exL r c d ∈ T.base.axioms →
      ∀ x y : Δ, I.interp (rolePred r) [x, y] → I.interp (conceptPred c) [y] →
        I.interp (conceptPred d) [x] := fun r c d hm => hAx _ hm
  have hForall : ∀ c r d, axForall c r d ∈ T.base.axioms → r ∈ atmRoles B →
      ∀ x y : Δ, I.interp (conceptPred c) [x] → I.interp (rolePred r) [x, y] →
        I.interp (conceptPred d) [y] := fun c r d hm hr x y hcx hrxy =>
    hExL (invRole r) c d hm y x (hInv r hr x y hrxy) hcx
  have hSub : ∀ r s, HornALCHOIQAxiom.roleSub r s ∈ T.base.axioms →
      ∀ x y : Δ, I.interp (rolePred r) [x, y] → I.interp (rolePred s) [x, y] :=
    fun r s hm => hAx _ hm
  have hrLeftM : rLeft ∈ atmRoles B := (mem_atmRoles_of_fwd (by simp [atmFwdRoles_def])).1
  have hrRightM : rRight ∈ atmRoles B := (mem_atmRoles_of_fwd (by simp [atmFwdRoles_def])).1
  have hrStepM : ∀ b, rStep b ∈ atmRoles B := fun b =>
    (mem_atmRoles_of_fwd (by cases b <;> simp [atmFwdRoles_def])).1
  have hrNextM : rNext ∈ atmRoles B := (mem_atmRoles_of_fwd (by simp [atmFwdRoles_def])).1
  have hrInvNextM : invRole rNext ∈ atmRoles B := (mem_atmRoles_of_fwd (by simp [
    atmFwdRoles_def])).2
  have hrSameM : ∀ j ≤ B, ∀ b, rSame j b ∈ atmRoles B := fun j hj b =>
    (mem_atmRoles_of_fwd (by
      simp only [atmFwdRoles_def, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨j, by omega, by cases b <;> simp⟩)))).1
  -- Build binary tree below any `cCfg` node.
  have buildTree : ∀ u0 : Δ, I.interp (conceptPred cCfg) [u0] →
      ∃ f : (p : List Bool) → p.length ≤ B → Δ,
        f [] (Nat.zero_le B) = u0 ∧
        (∀ p (hp : p.length ≤ B), I.interp (conceptPred (cLevel p.length)) [f p hp]) ∧
        (∀ p (hp : p.length < B),
          I.interp (rolePred rLeft) [f p (le_of_lt hp), f (p ++ [false]) (by simp; omega)] ∧
          I.interp (rolePred rRight) [f p (le_of_lt hp), f (p ++ [true]) (by simp; omega)]) := by
    intro u0 hcfg0
    classical
    have hLev0 : I.interp (conceptPred (cLevel 0)) [u0] :=
      hConj [cCfg] (cLevel 0) (hTree _ (by simp [atmTreeAxioms_def])) u0 (by simp [hcfg0])
    have hexChild : ∀ (j : ℕ) (hj : j < B) (x : Δ), I.interp (conceptPred (cLevel j)) [x] →
        (∃ yL, I.interp (rolePred rLeft) [x, yL] ∧ I.interp (conceptPred (cLevel (j + 1))) [yL]) ∧
        (∃ yR, I.interp (rolePred rRight) [x, yR] ∧
          I.interp (conceptPred (cLevel (j + 1))) [yR]) := by
      intro j hj x hx
      refine ⟨hExR (cLevel j) rLeft (cLevel (j + 1)) (hTree _ ?_) x hx,
        hExR (cLevel j) rRight (cLevel (j + 1)) (hTree _ ?_) x hx⟩
      · simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl (Or.inl (Or.inr ⟨j, hj, by simp⟩))
      · simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl (Or.inl (Or.inr ⟨j, hj, by simp⟩))
    let stepNode (x : Δ) (j : ℕ) (b : Bool) : Δ :=
      if h : j < B ∧ I.interp (conceptPred (cLevel j)) [x] then
        if b then Classical.choose (hexChild j h.1 x h.2).2
        else Classical.choose (hexChild j h.1 x h.2).1
      else x
    let goPair (x : Δ) (j : ℕ) (ps : List Bool) : Δ × ℕ :=
      ps.foldl (fun p b => (stepNode p.1 p.2 b, p.2 + 1)) (x, j)
    let go (x : Δ) (j : ℕ) (ps : List Bool) : Δ := (goPair x j ps).1
    have hgo_snd : ∀ x j ps, (goPair x j ps).2 = j + ps.length := by
      intro x j ps
      induction ps generalizing x j with
      | nil => simp [goPair]
      | cons a tl ih => simp only [goPair, List.foldl_cons, List.length_cons]; rw [ih]; omega
    have hgo_app : ∀ x j p b, go x j (p ++ [b]) = stepNode (go x j p) (j + p.length) b := by
      intro x j p b
      dsimp only [go, goPair]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change stepNode (goPair x j p).1 (goPair x j p).2 b = _
      rw [hgo_snd]
    have hgo_lev : ∀ p, p.length ≤ B → I.interp (conceptPred (cLevel p.length)) [go u0 0 p] := by
      intro p hp
      induction p using List.reverseRecOn with
      | nil => exact hLev0
      | append_singleton tl b ih =>
        simp only [List.length_append, List.length_singleton] at hp ⊢
        have hc : tl.length < B ∧ I.interp (conceptPred (cLevel tl.length)) [go u0 0 tl] :=
          ⟨by omega, ih (by omega)⟩
        rw [hgo_app, zero_add]; dsimp only [stepNode]; simp only [hc]
        cases b
        · exact (Classical.choose_spec (hexChild tl.length hc.1 _ hc.2).1).2
        · exact (Classical.choose_spec (hexChild tl.length hc.1 _ hc.2).2).2
    refine ⟨fun p _ => go u0 0 p, rfl, fun p hp => hgo_lev p hp, fun p hp => ?_⟩
    have hc : p.length < B ∧ I.interp (conceptPred (cLevel p.length)) [go u0 0 p] :=
      ⟨hp, hgo_lev p (le_of_lt hp)⟩
    constructor
    · dsimp only; rw [hgo_app, zero_add]; dsimp only [stepNode]
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact (Classical.choose_spec (hexChild p.length hc.1 _ hc.2).1).1
    · dsimp only; rw [hgo_app, zero_add]; dsimp only [stepNode]; simp only [hc, ↓reduceIte]
      exact (Classical.choose_spec (hexChild p.length hc.1 _ hc.2).2).1
  -- `rNext` connects adjacent leaves of any binary tree.
  have tree_rNext : ∀ (f : (p : List Bool) → p.length ≤ B → Δ),
      (∀ p (hp : p.length < B),
        I.interp (rolePred rLeft) [f p (le_of_lt hp), f (p ++ [false]) (by simp; omega)] ∧
        I.interp (rolePred rRight) [f p (le_of_lt hp), f (p ++ [true]) (by simp; omega)]) →
      ∀ (p : ℕ) (hp : p + 1 < 2 ^ B),
        I.interp (rolePred rNext)
          [f (natPath B p) (by rw [natPath_length]),
           f (natPath B (p + 1)) (by rw [natPath_length])] := by
    intro f hLR p hp
    obtain ⟨pref, k, hlen, h1, h2⟩ := exists_succ_split hp
    have hgoUp : ∀ m (hm1 : 1 ≤ m) (hm2 : m < B) (q : List Bool) (hq : q.length + m ≤ B),
        I.interp (rolePred (rGoUpR m))
          [f (q ++ List.replicate m true) (by simp; omega), f q (by omega)] := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ihm =>
        intro _ hm2 q hq
        cases m with
        | zero =>
          exact hSub (invRole rRight) (rGoUpR 1) (hSubAx _ (by simp [atmRoleSubAxioms_def, hB])) _ _
            (hInv rRight hrRightM _ _ (hLR q (by omega)).2)
        | succ m =>
          have hstep := ihm (by omega) (by omega) q (by omega)
          have hrInv := hInv rRight hrRightM _ _
            (hLR (q ++ List.replicate (m + 1) true) (by simp; omega)).2
          have heq : q ++ List.replicate (m + 1) true ++ [true] =
              q ++ List.replicate (m + 2) true := by
            rw [List.append_assoc, ← List.replicate_succ']
          have hfEq : f (q ++ List.replicate (m + 1) true ++ [true]) (by simp; omega) =
              f (q ++ List.replicate (m + 2) true) (by simp; omega) := by congr 1
          rw [hfEq] at hrInv
          exact hChains (invRole rRight, rGoUpR (m + 1), rGoUpR (m + 2))
            (by simp only [
              T, mkATMSROIQTBox_def, atmRoleChains_def, List.mem_append, List.mem_flatMap,
              List.mem_range]; exact Or.inl (Or.inr ⟨m, by omega, by simp⟩)) _ _ _ hrInv hstep
    have hgoDown : ∀ m (hm1 : 1 ≤ m) (hm2 : m < B) (q : List Bool) (hq : q.length + m ≤ B),
        I.interp (rolePred (rGoDownL m))
          [f q (by omega), f (q ++ List.replicate m false) (by simp; omega)] := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ihm =>
        intro _ hm2 q hq
        cases m with
        | zero =>
          exact hSub rLeft (rGoDownL 1) (hSubAx _ (by simp [atmRoleSubAxioms_def, hB])) _ _
            (hLR q (by omega)).1
        | succ m =>
          have hstep := ihm (by omega) (by omega) q (by omega)
          have hrL := (hLR (q ++ List.replicate (m + 1) false) (by simp; omega)).1
          have heq : q ++ List.replicate (m + 1) false ++ [false] =
              q ++ List.replicate (m + 2) false := by
            rw [List.append_assoc, ← List.replicate_succ']
          have hfEq : f (q ++ List.replicate (m + 1) false ++ [false]) (by simp; omega) =
              f (q ++ List.replicate (m + 2) false) (by simp; omega) := by congr 1
          rw [hfEq] at hrL
          exact hChains (rGoDownL (m + 1), rLeft, rGoDownL (m + 2))
            (by simp only [
              T, mkATMSROIQTBox_def, atmRoleChains_def, List.mem_append, List.mem_flatMap,
              List.mem_range]; exact Or.inl (Or.inr ⟨m, by omega, by simp⟩)) _ _ _ hstep hrL
    have hMain : I.interp (rolePred rNext)
        [f (pref ++ [false] ++ List.replicate k true) (by simp; omega),
         f (pref ++ [true] ++ List.replicate k false) (by simp; omega)] := by
      cases k with
      | zero =>
        have hfL : f (pref ++ [false] ++ List.replicate 0 true) (by simp; omega) =
            f (pref ++ [false]) (by simp; omega) := by congr 1; simp
        have hfR : f (pref ++ [true] ++ List.replicate 0 false) (by simp; omega) =
            f (pref ++ [true]) (by simp; omega) := by congr 1; simp
        rw [hfL, hfR]
        exact hChains (invRole rLeft, rRight, rNext) (by simp [
          T, mkATMSROIQTBox_def, atmRoleChains_def])
          _ _ _ (hInv rLeft hrLeftM _ _ (hLR pref (by omega)).1) (hLR pref (by omega)).2
      | succ k =>
        have hup := hgoUp (k + 1) (by omega) (by omega) (pref ++ [false]) (by simp; omega)
        have hL := hInv rLeft hrLeftM _ _ (hLR pref (by omega)).1
        have hR := (hLR pref (by omega)).2
        have hdn := hgoDown (k + 1) (by omega) (by omega) (pref ++ [true]) (by simp; omega)
        have hb1 := hChains (rGoUpR (k + 1), invRole rLeft, rBridge1 (k + 1))
          (by simp only [
            T, mkATMSROIQTBox_def, atmRoleChains_def, List.mem_append, List.mem_flatMap,
            List.mem_range]; exact Or.inr ⟨k, by omega, by simp⟩) _ _ _ hup hL
        have hb2 := hChains (rBridge1 (k + 1), rRight, rBridge2 (k + 1))
          (by simp only [
            T, mkATMSROIQTBox_def, atmRoleChains_def, List.mem_append, List.mem_flatMap,
            List.mem_range]; exact Or.inr ⟨k, by omega, by simp⟩) _ _ _ hb1 hR
        exact hChains (rBridge2 (k + 1), rGoDownL (k + 1), rNext)
          (by simp only [
            T, mkATMSROIQTBox_def, atmRoleChains_def, List.mem_append, List.mem_flatMap,
            List.mem_range]; exact Or.inr ⟨k, by omega, by simp⟩) _ _ _ hb2 hdn
    have hf1 : f (natPath B p) (by rw [natPath_length]) =
        f (pref ++ [false] ++ List.replicate k true) (by simp; omega) := by congr 1
    have hf2 : f (natPath B (p + 1)) (by rw [natPath_length]) =
        f (pref ++ [true] ++ List.replicate k false) (by simp; omega) := by congr 1
    rw [hf1, hf2]; exact hMain
  -- `rSame j b` connects matching-path nodes between two `rStep b`-related trees.
  have tree_rSame : ∀ (f₁ f₂ : (p : List Bool) → p.length ≤ B → Δ) (b : Bool),
      I.interp (rolePred (rStep b)) [f₁ [] (Nat.zero_le B), f₂ [] (Nat.zero_le B)] →
      (∀ p (hp : p.length < B),
        I.interp (rolePred rLeft) [f₁ p (le_of_lt hp), f₁ (p ++ [false]) (by simp; omega)] ∧
        I.interp (rolePred rRight) [f₁ p (le_of_lt hp), f₁ (p ++ [true]) (by simp; omega)]) →
      (∀ p (hp : p.length < B),
        I.interp (rolePred rLeft) [f₂ p (le_of_lt hp), f₂ (p ++ [false]) (by simp; omega)] ∧
        I.interp (rolePred rRight) [f₂ p (le_of_lt hp), f₂ (p ++ [true]) (by simp; omega)]) →
      ∀ p (hp : p.length ≤ B), I.interp (rolePred (rSame p.length b)) [f₁ p hp, f₂ p hp] := by
    intro f₁ f₂ b hStep hLR1 hLR2 p hp
    induction p using List.reverseRecOn with
    | nil =>
      exact hSub (rStep b) (rSame 0 b) (hSubAx _ (by cases b <;> simp [
        atmRoleSubAxioms_def])) _ _ hStep
    | append_singleton tl bit ih =>
      simp only [List.length_append, List.length_singleton] at hp ⊢
      have hih := ih (by omega)
      cases bit
      · have hmid := hChains (invRole rLeft, rSame tl.length b, rMidL tl.length b)
          (by simp only [
            T, mkATMSROIQTBox_def, atmRoleChains_def, List.mem_append, List.mem_flatMap,
            List.mem_range]; exact Or.inl (Or.inl (Or.inr ⟨tl.length, by omega,
              by cases b <;> simp⟩)))
          _ _ _ (hInv rLeft hrLeftM _ _ (hLR1 tl (by omega)).1) hih
        exact hChains (rMidL tl.length b, rLeft, rSame (tl.length + 1) b)
          (by simp only [
            T, mkATMSROIQTBox_def, atmRoleChains_def, List.mem_append, List.mem_flatMap,
            List.mem_range]; exact Or.inl (Or.inl (Or.inr ⟨tl.length, by omega,
              by cases b <;> simp⟩)))
          _ _ _ hmid (hLR2 tl (by omega)).1
      · have hmid := hChains (invRole rRight, rSame tl.length b, rMidR tl.length b)
          (by simp only [
            T, mkATMSROIQTBox_def, atmRoleChains_def, List.mem_append, List.mem_flatMap,
            List.mem_range]; exact Or.inl (Or.inl (Or.inr ⟨tl.length, by omega,
              by cases b <;> simp⟩)))
          _ _ _ (hInv rRight hrRightM _ _ (hLR1 tl (by omega)).2) hih
        exact hChains (rMidR tl.length b, rRight, rSame (tl.length + 1) b)
          (by simp only [
            T, mkATMSROIQTBox_def, atmRoleChains_def, List.mem_append, List.mem_flatMap,
            List.mem_range]; exact Or.inl (Or.inl (Or.inr ⟨tl.length, by omega,
              by cases b <;> simp⟩)))
          _ _ _ hmid (hLR2 tl (by omega)).2
  -- Configuration witness invariant in `I`.
  let CfgWitness (coins : List Bool) (u0 : Δ) : Prop :=
    ∃ f : (p : List Bool) → p.length ≤ B → Δ,
      f [] (Nat.zero_le B) = u0 ∧
      (∀ p (hp : p.length ≤ B), I.interp (conceptPred (cLevel p.length)) [f p hp]) ∧
      (∀ p (hp : p.length < B),
        I.interp (rolePred rLeft) [f p (le_of_lt hp), f (p ++ [false]) (by simp; omega)] ∧
        I.interp (rolePred rRight) [f p (le_of_lt hp), f (p ++ [true]) (by simp; omega)]) ∧
      (match (cfgOf coins).state with
        | some qS => I.interp (conceptPred (cState (eS qS).val)) [u0]
        | none => I.interp (conceptPred cHalted) [u0]) ∧
      I.interp (conceptPred (cOut (outStatus (cfgOf coins).output))) [u0] ∧
      I.interp (conceptPred (cInPos (cfgOf coins).inputPos.val)) [u0] ∧
      (∀ m ≤ w.length + 1, I.interp (conceptPred (cInSym m (inputSymAt w m))) [u0]) ∧
      (∀ i : Fin kT, I.interp (conceptPred (cHead i.val))
        [f (natPath B ((cfgOf coins).workTapePos i + offset).toNat) (by rw [natPath_length])]) ∧
      (∀ i : Fin kT, ∀ p : ℕ, p < 2 ^ B →
        I.interp (conceptPred (cCell i.val (optBoolIdx ((cfgOf coins).workTapes i ((p : ℤ) -
          offset)))))
          [f (natPath B p) (by rw [natPath_length])])
  -- Step lemma: from `CfgWitness coins u0` with `(cfgOf coins).state = some qS`, derive
  -- `∃ u1, rStep b u0 u1 ∧ CfgWitness (coins ++ [b]) u1`.
  have hStepWit : ∀ coins u0 qS, CfgWitness coins u0 → (cfgOf coins).state = some qS →
      ∀ b : Bool, ∃ u1 : Δ, I.interp (rolePred (rStep b)) [u0, u1] ∧
        CfgWitness (coins ++ [b]) u1 := by
    intro coins u0 qS ⟨f, hf0, hfLev, hfLR, hSt, hOut, hInP, hInS, hHd, hCl⟩ hqS b
    rw [hqS] at hSt
    -- Derive `cCurInSym (inputSymAt w (cfgOf coins).inputPos.val)` at `u0`.
    have hpInLe : (cfgOf coins).inputPos.val ≤ w.length + 1 := by
      have := (cfgOf coins).inputPos.isLt; omega
    have hsym3 : inputSymAt w (cfgOf coins).inputPos.val < 3 := by
      dsimp only [inputSymAt_def]; split_ifs <;> omega
    have hCurIn : I.interp (conceptPred (cCurInSym (inputSymAt w (cfgOf coins).inputPos.val))) [u0]
      :=
      hConj [cInPos (cfgOf coins).inputPos.val,
          cInSym (cfgOf coins).inputPos.val (inputSymAt w (cfgOf coins).inputPos.val)]
        (cCurInSym (inputSymAt w (cfgOf coins).inputPos.val))
        (hInAx _ (by
          simp only [atmInputAxioms_def, List.mem_flatMap, List.mem_range, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨(cfgOf coins).inputPos.val, by omega, Or.inr ⟨_, hsym3, Or.inl rfl⟩⟩))
        u0 (by
          intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact hInP
          · exact hInS _ hpInLe)
    -- Propagate `cReadUp i (optBoolIdx ((cfgOf coins).workTapeSymbols i))` from head leaf to `u0`.
    have hReadUp0 : ∀ i : Fin kT,
        I.interp (conceptPred (cReadUp i.val (optBoolIdx ((cfgOf coins).workTapeSymbols i)))) [u0]
          := by
      intro i
      let hpos := ((cfgOf coins).workTapePos i + (offset : ℤ)).toNat
      have hhlt : hpos < 2 ^ B := by have := hheadNat coins i; omega
      have hbnd := hheadBnd coins i
      have hsub : (hpos : ℤ) - offset = (cfgOf coins).workTapePos i := by dsimp [hpos]; omega
      have hcl := hCl i hpos hhlt
      rw [hsub] at hcl
      have hs3 : optBoolIdx ((cfgOf coins).workTapeSymbols i) < 3 := optBoolIdx_lt_three _
      have hleaf :
          I.interp (conceptPred (cReadUp i.val (optBoolIdx ((cfgOf coins).workTapeSymbols i))))
            [f (natPath B hpos) (by rw [natPath_length])] :=
        hConj [cHead i.val, cCell i.val (optBoolIdx ((cfgOf coins).workTapeSymbols i))]
          (cReadUp i.val (optBoolIdx ((cfgOf coins).workTapeSymbols i)))
          (hTree _ (by
            simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨i.val, i.isLt, Or.inl (Or.inr ⟨_, hs3, by simp⟩)⟩))
          _ (by
            intro c hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact hHd i
            · exact hcl)
      have hup : ∀ (p : List Bool) (hp : p.length ≤ B),
          I.interp (conceptPred (cReadUp i.val (optBoolIdx ((cfgOf coins).workTapeSymbols i))))
            [f p hp] →
          I.interp (conceptPred (cReadUp i.val (optBoolIdx ((cfgOf coins).workTapeSymbols i)))) [u0]
            := by
        intro p hp hfp
        induction p using List.reverseRecOn with
        | nil => rw [← hf0]; exact hfp
        | append_singleton tl bit ih =>
          apply ih (by simp at hp; omega)
          cases bit
          · exact hExL rLeft _ _ (hTree _ (by
              simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
              exact Or.inr ⟨i.val, i.isLt, Or.inl (Or.inr ⟨_, hs3, by simp⟩)⟩))
              _ _ (hfLR tl (by simp at hp; omega)).1 hfp
          · exact hExL rRight _ _ (hTree _ (by
              simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
              exact Or.inr ⟨i.val, i.isLt, Or.inl (Or.inr ⟨_, hs3, by simp⟩)⟩))
              _ _ (hfLR tl (by simp at hp; omega)).2 hfp
      exact hup (natPath B hpos) (by rw [natPath_length]) hleaf
    -- Find the unique matching row `row ∈ tbl.rows` and fire `cFire row.rowIdx` at `u0`!
    let wReads : List ℕ :=
      (List.finRange kT).map fun i => optBoolIdx ((cfgOf coins).workTapeSymbols i)
    have hwMem : wReads ∈ allWReads kT := by
      have hgen : ∀ (l : List ℕ), (∀ x ∈ l, x < 3) → l ∈ allWReads l.length := by
        intro l hl
        induction l with
        | nil => simp [allWReads_eq1]
        | cons a tl ih =>
          simp only [List.length_cons, allWReads_eq2, List.mem_flatMap,
            List.mem_range, List.mem_map]
          exact ⟨a, hl a List.mem_cons_self, tl, ih fun x hx => hl x (List.mem_cons_of_mem _ hx),
            rfl⟩
      have hlen : wReads.length = kT := by simp [wReads]
      rw [← hlen]
      exact hgen wReads fun x hx => by
        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact optBoolIdx_lt_three _
    have hout3 : outStatus (cfgOf coins).output < 3 := by
      rw [outStatus_unfold]; split <;> omega
    have hrowEx : ∃ row ∈ tbl.rows, row.q = (eS qS).val ∧
        row.out = outStatus (cfgOf coins).output ∧
        row.inSym = inputSymAt w (cfgOf coins).inputPos.val ∧ row.wReads = wReads := by
      let r0 : ATMRow :=
        let readFn : Fin kT → Option Bool := fun i => idxToOptBool (wReads.getD i.val 0)
        let inS := idxToOptBool (inputSymAt w (cfgOf coins).inputPos.val)
        let a0 := atm.action qS inS readFn false
        let a1 := atm.action qS inS readFn true
        { rowIdx := 0, q := (eS qS).val, out := outStatus (cfgOf coins).output
          inSym := inputSymAt w (cfgOf coins).inputPos.val, wReads := wReads
          nextQ0 := match a0.state with | some q' => (eS q').val | none => numStates
          nextOut0 := stepOutStatus (outStatus (cfgOf coins).output) a0.output
          inMove0 := signIdx a0.inputTape
          wWrites0 := (List.finRange kT).map fun i =>
            optBoolIdx ((a0.workTapes i).1.getD (readFn i))
          wMoves0 := (List.finRange kT).map fun i => signIdx (a0.workTapes i).2
          nextQ1 := match a1.state with | some q' => (eS q').val | none => numStates
          nextOut1 := stepOutStatus (outStatus (cfgOf coins).output) a1.output
          inMove1 := signIdx a1.inputTape
          wWrites1 := (List.finRange kT).map fun i =>
            optBoolIdx ((a1.workTapes i).1.getD (readFn i))
          wMoves1 := (List.finRange kT).map fun i => signIdx (a1.workTapes i).2 }
      have hr0M : r0 ∈ ((List.finRange numStates).flatMap fun q =>
          (List.range 3).flatMap fun out =>
            (List.range 3).flatMap fun inSym =>
              (allWReads kT).map fun wR =>
                let rf : Fin kT → Option Bool := fun i => idxToOptBool (wR.getD i.val 0)
                let a0 := atm.action (eS.symm q) (idxToOptBool inSym) rf false
                let a1 := atm.action (eS.symm q) (idxToOptBool inSym) rf true
                { rowIdx := 0, q := q.val, out := out, inSym := inSym, wReads := wR
                  nextQ0 := match a0.state with | some q' => (eS q').val | none => numStates
                  nextOut0 := stepOutStatus out a0.output, inMove0 := signIdx a0.inputTape
                  wWrites0 := (List.finRange kT).map fun i =>
                    optBoolIdx ((a0.workTapes i).1.getD (rf i))
                  wMoves0 := (List.finRange kT).map fun i => signIdx (a0.workTapes i).2
                  nextQ1 := match a1.state with | some q' => (eS q').val | none => numStates
                  nextOut1 := stepOutStatus out a1.output, inMove1 := signIdx a1.inputTape
                  wWrites1 := (List.finRange kT).map fun i =>
                    optBoolIdx ((a1.workTapes i).1.getD (rf i))
                  wMoves1 := (List.finRange kT).map fun i => signIdx (a1.workTapes i).2 }) := by
        simp only [List.mem_flatMap, List.mem_finRange, List.mem_range, List.mem_map, true_and]
        refine ⟨eS qS, outStatus (cfgOf coins).output, hout3,
          inputSymAt w (cfgOf coins).inputPos.val, hsym3, wReads, hwMem, ?_⟩
        simp only [Equiv.symm_apply_apply]; rfl
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hr0M
      refine ⟨{ r0 with rowIdx := idx }, ?_, rfl, rfl, rfl, rfl⟩
      simp only [tbl, compileATM_def, List.mem_map]
      refine ⟨(r0, idx), ?_, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?]
      exact (List.getElem?_eq_getElem hidx).trans (congrArg some hget)
    obtain ⟨row, hrow, hrQ, hrOut, hrIn, hrW⟩ := hrowEx
    have hwGet : ∀ i : Fin kT, row.wReads.getD i.val 0 =
        optBoolIdx ((cfgOf coins).workTapeSymbols i) := by
      intro i; rw [hrW]; simp only [wReads, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [List.length_finRange]; exact i.isLt :
          i.val < (List.finRange kT).length),
        Option.map_some, Option.getD_some, List.getElem_finRange]
      exact congrArg (fun j => optBoolIdx ((cfgOf coins).workTapeSymbols j)) (Fin.ext rfl)
    have hFire0 : I.interp (conceptPred (cFire row.rowIdx)) [u0] := by
      refine hConj _ (cFire row.rowIdx) (hRowAx row hrow _ (by
        simp only [atmRowAxioms_def, List.mem_append, List.mem_cons]
        exact Or.inl (Or.inl (Or.inl rfl)))) u0 ?_
      intro c hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range] at hc
      rcases hc with (rfl | rfl | rfl) | ⟨i, hi, rfl⟩
      · rw [hrQ]; exact hSt
      · rw [hrOut]; exact hOut
      · rw [hrIn]; exact hCurIn
      · rw [hwGet ⟨i, hi⟩]; exact hReadUp0 ⟨i, hi⟩
    -- Obtain `u1` via `exR (cFire row.rowIdx) (rStep b) cCfg` and build its tree `f₂`!
    obtain ⟨u1, hStep01, hCfg1⟩ := hExR (cFire row.rowIdx) (rStep b) cCfg
      (hRowAx row hrow _ (by cases b <;> simp [atmRowAxioms_def])) u0 hFire0
    obtain ⟨f₂, hf₂0, hf₂Lev, hf₂LR⟩ := buildTree u1 hCfg1
    have hStepF : I.interp (rolePred (rStep b)) [f [] (Nat.zero_le B), f₂ [] (Nat.zero_le B)] := by
      rw [hf0, hf₂0]; exact hStep01
    have hSameB : ∀ p : ℕ, p < 2 ^ B →
        I.interp (rolePred (rSame B b))
          [f (natPath B p) (by rw [natPath_length]),
            f₂ (natPath B p) (by rw [natPath_length])] := by
      intro p _
      have hs := tree_rSame f f₂ b hStepF hfLR hf₂LR (natPath B p) (by rw [natPath_length])
      simpa only [natPath_length] using hs
    -- Relate `row`'s action fields to `cfgOf (coins ++ [b])`.
    obtain ⟨qRow, hqRow, _, _, _, hrBr⟩ := atm_row_spec atm eS row hrow
    have hqEq : qRow = qS := eS.injective (Fin.ext (hqRow.symm.trans hrQ))
    subst qRow
    have hinEq : idxToOptBool row.inSym = (cfgOf coins).inputSymbol := by
      rw [hrIn, ← optBoolIdx_inputSymbol, idxToOptBool_optBoolIdx]
    have hwFnEq : (fun i : Fin kT => idxToOptBool (row.wReads.getD i.val 0)) =
        (cfgOf coins).workTapeSymbols := by
      funext i; rw [hwGet i]; exact idxToOptBool_optBoolIdx _
    have hBr := hrBr b
    rw [hinEq, hwFnEq] at hBr
    set act := atm.action qS (cfgOf coins).inputSymbol (cfgOf coins).workTapeSymbols b
    have hcfg1 : cfgOf (coins ++ [b]) = act.apply (cfgOf coins) := by
      dsimp only [cfgOf, act]
      rw [stepCoins_append_singleton, MultiTapeATM.next_of_state atm hqS]
    -- Propagate `cWrite` and `cMove` down `f`, and `cBeforeHead`/`cAfterHead`/`cNoHead` across `f`.
    have hWriteDown : ∀ (i : Fin kT) (p : List Bool) (hp : p.length ≤ B),
        I.interp (conceptPred (cWrite i.val b ((row.wWrites b).getD i.val 0))) [f p hp] := by
      intro i p hp
      have hs3 : (row.wWrites b).getD i.val 0 < 3 :=
        ((compileATM_valid atm eS).2.2 row hrow).2.2.2.2.2 b |>.2.2.1 i.val i.isLt
      have hroot : I.interp (conceptPred (cWrite i.val b ((row.wWrites b).getD i.val 0))) [u0] :=
        hConj [cFire row.rowIdx] _ (hRowAx row hrow _ (by
          simp only [atmRowAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
          exact Or.inr ⟨i.val, i.isLt, by cases b <;> simp⟩)) u0 (by simp [hFire0])
      induction p using List.reverseRecOn with
      | nil => rw [hf0]; exact hroot
      | append_singleton tl bit ih =>
        have hih := ih (by simp at hp; omega)
        cases bit
        · exact hForall _ rLeft _ (hTree _ (by
            simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨i.val, i.isLt, Or.inl (Or.inr ⟨_, hs3, by cases b <;> simp⟩)⟩))
            hrLeftM _ _ hih (hfLR tl (by simp at hp; omega)).1
        · exact hForall _ rRight _ (hTree _ (by
            simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨i.val, i.isLt, Or.inl (Or.inr ⟨_, hs3, by cases b <;> simp⟩)⟩))
            hrRightM _ _ hih (hfLR tl (by simp at hp; omega)).2
    have hMoveDown : ∀ (i : Fin kT) (p : List Bool) (hp : p.length ≤ B),
        I.interp (conceptPred (cMove i.val b ((row.wMoves b).getD i.val 1))) [f p hp] := by
      intro i p hp
      have hm3 : (row.wMoves b).getD i.val 1 < 3 :=
        ((compileATM_valid atm eS).2.2 row hrow).2.2.2.2.2 b |>.2.2.2 i.val i.isLt
      have hroot : I.interp (conceptPred (cMove i.val b ((row.wMoves b).getD i.val 1))) [u0] :=
        hConj [cFire row.rowIdx] _ (hRowAx row hrow _ (by
          simp only [atmRowAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
          exact Or.inr ⟨i.val, i.isLt, by cases b <;> simp⟩)) u0 (by simp [hFire0])
      induction p using List.reverseRecOn with
      | nil => rw [hf0]; exact hroot
      | append_singleton tl bit ih =>
        have hih := ih (by simp at hp; omega)
        cases bit
        · exact hForall _ rLeft _ (hTree _ (by
            simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨i.val, i.isLt, Or.inl (Or.inr ⟨_, hm3, by cases b <;> simp⟩)⟩))
            hrLeftM _ _ hih (hfLR tl (by simp at hp; omega)).1
        · exact hForall _ rRight _ (hTree _ (by
            simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨i.val, i.isLt, Or.inl (Or.inr ⟨_, hm3, by cases b <;> simp⟩)⟩))
            hrRightM _ _ hih (hfLR tl (by simp at hp; omega)).2
    have hNoHead : ∀ (i : Fin kT) (p : ℕ) (hp : p < 2 ^ B),
        p ≠ ((cfgOf coins).workTapePos i + (offset : ℤ)).toNat →
        I.interp (conceptPred (cNoHead i.val)) [f (natPath B p) (by rw [natPath_length])] := by
      intro i p hp hne
      set hpos := ((cfgOf coins).workTapePos i + (offset : ℤ)).toNat
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- `p < hpos`: go backwards along `rNext⁻` from `hpos` to `p`!
        have hBef : ∀ d, 1 ≤ d → d ≤ hpos →
            I.interp (conceptPred (cBeforeHead i.val))
              [f (natPath B (hpos - d)) (by rw [natPath_length])] := by
          intro d
          induction d with
          | zero => intro h; omega
          | succ d ihd =>
            intro _ hle
            cases d with
            | zero =>
              have hnx := tree_rNext f hfLR (hpos - 1) (by have := hheadNat coins i; omega)
              have heq : hpos - 1 + 1 = hpos := by omega
              rw [heq] at hnx
              exact hForall (cHead i.val) (invRole rNext) (cBeforeHead i.val)
                (hTree _ (by
                  simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
                  exact Or.inr ⟨i.val, i.isLt, by simp⟩))
                hrInvNextM _ _ (hHd i) (hInv rNext hrNextM _ _ hnx)
            | succ d =>
              have hih := ihd (by omega) (by omega)
              have hnx := tree_rNext f hfLR (hpos - (d + 2)) (by have := hheadNat coins i; omega)
              have heq : hpos - (d + 2) + 1 = hpos - (d + 1) := by omega
              rw [heq] at hnx
              exact hForall (cBeforeHead i.val) (invRole rNext) (cBeforeHead i.val)
                (hTree _ (by
                  simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
                  exact Or.inr ⟨i.val, i.isLt, by simp⟩))
                hrInvNextM _ _ hih (hInv rNext hrNextM _ _ hnx)
        have hB := hBef (hpos - p) (by omega) (by omega)
        have heq : hpos - (hpos - p) = p := by omega
        rw [heq] at hB
        exact hConj [cBeforeHead i.val] (cNoHead i.val) (hTree _ (by
          simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
          exact Or.inr ⟨i.val, i.isLt, by simp⟩)) _ (by simp [hB])
      · -- `hpos < p`: go forwards along `rNext` from `hpos` to `p`!
        have hAft : ∀ d, 1 ≤ d → hpos + d < 2 ^ B →
            I.interp (conceptPred (cAfterHead i.val))
              [f (natPath B (hpos + d)) (by rw [natPath_length])] := by
          intro d
          induction d with
          | zero => intro h; omega
          | succ d ihd =>
            intro _ hlt2
            cases d with
            | zero =>
              have hnx := tree_rNext f hfLR hpos (by omega)
              exact hForall (cHead i.val) rNext (cAfterHead i.val)
                (hTree _ (by
                  simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
                  exact Or.inr ⟨i.val, i.isLt, by simp⟩))
                hrNextM _ _ (hHd i) hnx
            | succ d =>
              have hih := ihd (by omega) (by omega)
              have hnx := tree_rNext f hfLR (hpos + (d + 1)) (by omega)
              exact hForall (cAfterHead i.val) rNext (cAfterHead i.val)
                (hTree _ (by
                  simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
                  exact Or.inr ⟨i.val, i.isLt, by simp⟩))
                hrNextM _ _ hih hnx
        have hA := hAft (p - hpos) (by omega) (by omega)
        have heq : hpos + (p - hpos) = p := by omega
        rw [heq] at hA
        exact hConj [cAfterHead i.val] (cNoHead i.val) (hTree _ (by
          simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
          exact Or.inr ⟨i.val, i.isLt, by simp⟩)) _ (by simp [hA])
    -- Assemble `CfgWitness (coins ++ [b]) u1`!
    refine ⟨u1, hStep01, f₂, hf₂0, hf₂Lev, hf₂LR, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Next state
      have hstAx : axForall (cFire row.rowIdx) (rStep b)
          (if row.nextQ b < tbl.numStates then cState (row.nextQ b) else cHalted) ∈ T.base.axioms :=
        hRowAx row hrow _ (by cases b <;> simp [atmRowAxioms_def])
      have h1 := hForall _ (rStep b) _ hstAx (hrStepM b) u0 u1 hFire0 hStep01
      rw [hcfg1]; simp only [Action.apply]
      have hnq := hBr.1
      cases hns : act.state with
      | none =>
        rw [hns] at hnq
        have hnot : ¬ row.nextQ b < tbl.numStates := by rw [hnq]; simp [tbl, compileATM_def]
        simpa [hnot] using h1
      | some q' =>
        rw [hns] at hnq
        have hlt : (eS q').val < tbl.numStates := (eS q').isLt
        rw [hnq] at h1
        simpa [hlt] using h1
    · -- Next output
      have h1 := hForall (cFire row.rowIdx) (rStep b) (cOut (row.nextOut b))
        (hRowAx row hrow _ (by cases b <;> simp [
          atmRowAxioms_def])) (hrStepM b) u0 u1 hFire0 hStep01
      rw [hcfg1]; simp only [Action.apply, outStatus_append]
      rw [hBr.2.1, hrOut] at h1; exact h1
    · -- Next input pos
      have hstepP :
          I.interp (conceptPred (cInPosStep b (movePosNat w.length (cfgOf coins).inputPos.val
            (row.inMove b)))) [u0] :=
        hConj [cFire row.rowIdx, cInPos (cfgOf coins).inputPos.val] _
          (hRowAx row hrow _ (by
            simp only [atmRowAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inl (Or.inr ⟨(cfgOf coins).inputPos.val, by omega, by cases b <;> simp⟩)))
          u0 (by
            intro c hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact hFire0
            · exact hInP)
      have hm'Le : movePosNat w.length (cfgOf coins).inputPos.val (row.inMove b) ≤
        w.length + 1 := by
        dsimp only [movePosNat_def]; split_ifs <;> omega
      have h1 := hForall
        (cInPosStep b (movePosNat w.length (cfgOf coins).inputPos.val (row.inMove b)))
        (rStep b) (cInPos (movePosNat w.length (cfgOf coins).inputPos.val (row.inMove b)))
        (hInAx _ (by
          simp only [atmInputAxioms_def, List.mem_flatMap, List.mem_range, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨movePosNat w.length (cfgOf coins).inputPos.val (row.inMove b), by omega,
            Or.inl (by cases b <;> simp)⟩)) (hrStepM b) u0 u1 hstepP hStep01
      rw [hcfg1, Action.apply_inputPos, val_moveInputPos_eq_movePosNat, ← hBr.2.2.1]; exact h1
    · -- Input tape symbols preserved
      intro m hm
      have hs3 : inputSymAt w m < 3 := by dsimp only [inputSymAt_def]; split_ifs <;> omega
      exact hForall _ (rStep b) _ (hInAx _ (by
          simp only [atmInputAxioms_def, List.mem_flatMap, List.mem_range, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨m, by omega, Or.inr ⟨_, hs3, by cases b <;> simp⟩⟩))
        (hrStepM b) u0 u1 (hInS m hm) hStep01
    · -- Work-tape heads
      intro i
      set hpos := ((cfgOf coins).workTapePos i + (offset : ℤ)).toNat
      have hhlt : hpos < 2 ^ B := by have := hheadNat coins i; omega
      have hbnd := hheadBnd coins i
      have hhm : I.interp (conceptPred (cHeadMove i.val b ((row.wMoves b).getD i.val 1)))
          [f (natPath B hpos) (by rw [natPath_length])] :=
        hConj [cHead i.val, cMove i.val b ((row.wMoves b).getD i.val 1)] _
          (hTree _ (by
            have hm3 := ((compileATM_valid atm eS).2.2 row hrow).2.2.2.2.2 b |>.2.2.2 i.val i.isLt
            simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨i.val, i.isLt, Or.inl (Or.inr ⟨_, hm3, by cases b <;> simp⟩)⟩))
          _ (by
            intro c hc; simp only [List.mem_cons, List.not_mem_nil,
              or_false] at hc; rcases hc with rfl | rfl
            · exact hHd i
            · exact hMoveDown i _ _)
      have hmvEq := hBr.2.2.2.2 i
      rw [hcfg1]; simp only [Action.apply]
      have hgoal : ∀ mv : SignType, (act.workTapes i).2 = mv →
          I.interp (conceptPred (cHead i.val))
            [f₂ (natPath B ((cfgOf coins).workTapePos i + (mv : ℤ) + (offset : ℤ)).toNat)
              (by rw [natPath_length])] := by
        intro mv hmv
        cases mv with
        | zero =>
          have hz : ((SignType.zero : SignType) : ℤ) = 0 := rfl
          simp only [hz, add_zero]
          rw [hmv, signIdx_eq2] at hmvEq; rw [hmvEq] at hhm
          exact hForall _ (rSame B b) _ (hTree _ (by
            simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨i.val, i.isLt, Or.inr (by cases b <;> simp)⟩))
            (hrSameM B le_rfl b) _ _ hhm (hSameB hpos hhlt)
        | pos =>
          have hp : ((SignType.pos : SignType) : ℤ) = 1 := rfl
          have hpos1 : ((cfgOf coins).workTapePos i + (SignType.pos : ℤ) + (offset : ℤ)).toNat =
              hpos + 1 := by rw [hp]; dsimp [hpos]; omega
          simp only [hpos1]
          rw [hmv, signIdx_eq3] at hmvEq; rw [hmvEq] at hhm
          have hnx := tree_rNext f hfLR hpos (by have := hheadNat coins i; omega)
          have hnh := hForall (cHeadMove i.val b 2) rNext (cNextHead i.val b) (hTree _ (by
            simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨i.val, i.isLt, Or.inr (by cases b <;> simp)⟩)) hrNextM _ _ hhm hnx
          exact hForall (cNextHead i.val b) (rSame B b) (cHead i.val) (hTree _ (by
            simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨i.val, i.isLt, Or.inr (by cases b <;> simp)⟩))
            (hrSameM B le_rfl b) _ _ hnh (hSameB (hpos + 1) (by have := hheadNat coins i; omega))
        | neg =>
          have hn : ((SignType.neg : SignType) : ℤ) = -1 := rfl
          have hpos1 : ((cfgOf coins).workTapePos i + (SignType.neg : ℤ) + (offset : ℤ)).toNat =
              hpos - 1 := by rw [hn]; dsimp [hpos]; omega
          simp only [hpos1]
          rw [hmv, signIdx_eq1] at hmvEq; rw [hmvEq] at hhm
          have hnx := tree_rNext f hfLR (hpos - 1) (by have := hheadNat coins i; omega)
          have heq : hpos - 1 + 1 = hpos := by have := hheadNat coins i; omega
          rw [heq] at hnx
          have hnh := hForall (cHeadMove i.val b 0) (invRole rNext) (cNextHead i.val b) (hTree _ (by
            simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨i.val, i.isLt, Or.inr (by cases b <;> simp)⟩))
            hrInvNextM _ _ hhm (hInv rNext hrNextM _ _ hnx)
          exact hForall (cNextHead i.val b) (rSame B b) (cHead i.val) (hTree _ (by
            simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨i.val, i.isLt, Or.inr (by cases b <;> simp)⟩))
            (hrSameM B le_rfl b) _ _ hnh (hSameB (hpos - 1) (by have := hheadNat coins i; omega))
      exact hgoal (act.workTapes i).2 rfl
    · -- Work-tape cells
      intro i p hp
      set hpos := ((cfgOf coins).workTapePos i + (offset : ℤ)).toNat
      have hbnd := hheadBnd coins i
      rw [hcfg1]; simp only [Action.apply]
      by_cases heq : p = hpos
      · subst heq
        have hsub : (hpos : ℤ) - offset = (cfgOf coins).workTapePos i := by dsimp [hpos]; omega
        rw [hsub]
        have hwrEq := hBr.2.2.2.1 i
        have hw3 := ((compileATM_valid atm eS).2.2 row hrow).2.2.2.2.2 b |>.2.2.1 i.val i.isLt
        have hwc := hConj [cHead i.val, cWrite i.val b ((row.wWrites b).getD i.val 0)]
          (cWriteCell i.val b ((row.wWrites b).getD i.val 0))
          (hTree _ (by
            simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨i.val, i.isLt, Or.inl (Or.inr ⟨_, hw3, by cases b <;> simp⟩)⟩))
          _ (by
            intro c hc; simp only [List.mem_cons, List.not_mem_nil,
              or_false] at hc; rcases hc with rfl | rfl
            · exact hHd i
            · exact hWriteDown i _ _)
        have hres := hForall (cWriteCell i.val b ((row.wWrites b).getD i.val 0)) (rSame B b)
          (cCell i.val ((row.wWrites b).getD i.val 0)) (hTree _ (by
          simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
          exact Or.inr ⟨i.val, i.isLt, Or.inl (Or.inr ⟨_, hw3, by cases b <;> simp⟩)⟩))
          (hrSameM B le_rfl b) _ _ hwc (hSameB hpos hp)
        cases hw : (act.workTapes i).1 with
        | none =>
          simp only [hw, Option.getD_none, hwGet i, idxToOptBool_optBoolIdx] at hwrEq
          dsimp only [Cfg.workTapeSymbols] at hwrEq
          dsimp only
          rw [← hwrEq]; exact hres
        | some sym =>
          simp only [hw, Option.getD_some] at hwrEq
          simp only [Function.update_self, ← hwrEq]; exact hres
      · have hneqZ : (p : ℤ) - offset ≠ (cfgOf coins).workTapePos i := by dsimp [hpos] at heq; omega
        have hs3 : optBoolIdx ((cfgOf coins).workTapes i ((p : ℤ) - offset)) < 3 :=
          optBoolIdx_lt_three _
        have hkc := hConj
          [cNoHead i.val, cCell i.val (optBoolIdx ((cfgOf coins).workTapes i ((p : ℤ) - offset)))]
          (cKeepCell i.val (optBoolIdx ((cfgOf coins).workTapes i ((p : ℤ) - offset))))
          (hTree _ (by
            simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨i.val, i.isLt, Or.inl (Or.inr ⟨_, hs3, by simp⟩)⟩))
          _ (by
            intro c hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact hNoHead i p hp heq
            · exact hCl i p hp)
        have hres := hForall
          (cKeepCell i.val (optBoolIdx ((cfgOf coins).workTapes i ((p : ℤ) - offset))))
          (rSame B b) (cCell i.val (optBoolIdx ((cfgOf coins).workTapes i ((p : ℤ) - offset))))
          (hTree _ (by
          simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
          exact Or.inr ⟨i.val, i.isLt, Or.inl (Or.inr ⟨_, hs3, by cases b <;> simp⟩)⟩))
          (hrSameM B le_rfl b) _ _ hkc (hSameB p hp)
        cases (act.workTapes i).1 with
        | none => exact hres
        | some sym => simp only [Function.update_of_ne hneqZ]; exact hres
  -- Base case: `CfgWitness [] (I.const 0)`.
  have hWit0 : CfgWitness [] (I.const 0) := by
    have hIR : I.interp (conceptPred cInitRoot) [I.const 0] :=
      hIinit ⟨conceptPred cInitRoot, [0]⟩ (by simp [init, mkATMSROIQInit_def])
    have hCfg0 : I.interp (conceptPred cCfg) [I.const 0] :=
      hConj [cInitRoot] cCfg (hTree _ (by simp [atmTreeAxioms_def])) _ (by simp [hIR])
    have hIN0 : I.interp (conceptPred cInitNode) [I.const 0] :=
      hConj [cInitRoot] cInitNode (hTree _ (by simp [atmTreeAxioms_def])) _ (by simp [hIR])
    have hSt0 : I.interp (conceptPred (cState tbl.initQ)) [I.const 0] :=
      hConj [cInitRoot] (cState tbl.initQ) (hTree _ (by simp [atmTreeAxioms_def])) _ (by simp [hIR])
    have hOut0 : I.interp (conceptPred (cOut 0)) [I.const 0] :=
      hConj [cInitRoot] (cOut 0) (hTree _ (by simp [atmTreeAxioms_def])) _ (by simp [hIR])
    have hInP0 : I.interp (conceptPred (cInPos 1)) [I.const 0] :=
      hConj [cInitRoot] (cInPos 1) (hTree _ (by simp [atmTreeAxioms_def])) _ (by simp [hIR])
    obtain ⟨f, hf0, hfLev, hfLR⟩ := buildTree (I.const 0) hCfg0
    have hfIN : ∀ p (hp : p.length ≤ B), I.interp (conceptPred cInitNode) [f p hp] := by
      intro p hp
      induction p using List.reverseRecOn with
      | nil => rw [hf0]; exact hIN0
      | append_singleton tl bit ih =>
        have hih := ih (by simp at hp; omega)
        cases bit
        · exact hForall cInitNode rLeft cInitNode (hTree _ (by simp [atmTreeAxioms_def])) hrLeftM
            _ _ hih (hfLR tl (by simp at hp; omega)).1
        · exact hForall cInitNode rRight cInitNode (hTree _ (by simp [atmTreeAxioms_def])) hrRightM
            _ _ hih (hfLR tl (by simp at hp; omega)).2
    have hfIH : ∀ j (hj1 : 1 ≤ j) (hj2 : j ≤ B),
        I.interp (conceptPred (cInitHead j))
          [f (true :: List.replicate (j - 1) false) (by simp; omega)] := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ihj =>
        intro _ hj2
        cases j with
        | zero =>
          have hR := (hfLR [] (by simp; omega)).2; rw [hf0] at hR
          exact hForall cInitRoot rRight (cInitHead 1) (hTree _ (by simp [
            atmTreeAxioms_def])) hrRightM
            _ _ hIR hR
        | succ j =>
          have hih := ihj (by omega) (by omega)
          have hL := (hfLR (true :: List.replicate j false) (by simp; omega)).1
          have heq : (true :: List.replicate j false) ++ [false] =
              true :: List.replicate (j + 1) false := by simp [List.replicate_succ']
          have hL' : I.interp (rolePred rLeft)
              [f (true :: List.replicate j false) (by simp; omega),
               f (true :: List.replicate (j + 1) false) (by simp; omega)] := by
            simpa only [heq] using hL
          exact hForall (cInitHead (j + 1)) rLeft (cInitHead (j + 2))
            (hTree _ (by
              simp only [atmTreeAxioms_def, List.mem_append, List.mem_map, List.mem_range]
              exact Or.inl (Or.inr ⟨j, by omega, rfl⟩))) hrLeftM _ _ hih hL'
    refine ⟨f, hf0, hfLev, hfLR, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hSt0
    · simpa [cfgOf, MultiTapePTM.stepCoins, MultiTapeNTM.initCfg, outStatus_eq1, outStatus_eq2,
        outStatus_eq3] using hOut0
    · have h1 : (1 : Fin (w.length + 2)).val = 1 := by
        simp [Nat.mod_eq_of_lt (by omega : 1 < w.length + 2)]
      simpa [cfgOf, MultiTapePTM.stepCoins, MultiTapeNTM.initCfg, h1] using hInP0
    · intro m hm
      exact hIinit ⟨conceptPred (cInSym m (inputSymAt w m)), [0]⟩
        (by simp only [init, mkATMSROIQInit_def, List.mem_cons, List.mem_map, List.mem_range]
            exact Or.inr ⟨m, by omega, rfl⟩)
    · intro i
      have hIHB := hfIH B (by omega) le_rfl
      have hhd : I.interp (conceptPred (cHead i.val))
          [f (true :: List.replicate (B - 1) false) (by simp; omega)] :=
        hConj [cInitHead B] (cHead i.val)
          (hTree _ (by
            simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨i.val, i.isLt, by simp⟩)) _ (by simp [hIHB])
      have heq : natPath B (((cfgOf []).workTapePos i + (offset : ℤ)).toNat) =
          true :: List.replicate (B - 1) false := by
        have : ((cfgOf []).workTapePos i + (offset : ℤ)).toNat = 2 ^ (B - 1) := by
          simp only [cfgOf, MultiTapePTM.stepCoins, MultiTapeNTM.initCfg, List.foldl_nil,
            Cfg.init, zero_add, Int.toNat_natCast, offset]
        rw [this]; exact natPath_two_pow_pred (by omega)
      simpa only [heq] using hhd
    · intro i p hp
      have hL : I.interp (conceptPred (cLevel B)) [f (natPath B p) (by rw [natPath_length])] := by
        simpa only [natPath_length] using hfLev (natPath B p) (by rw [natPath_length])
      have hIN := hfIN (natPath B p) (by rw [natPath_length])
      have hC0 : I.interp (conceptPred (cCell i.val 0)) [f (natPath B p) (by rw [natPath_length])]
        :=
        hConj [cInitNode, cLevel B] (cCell i.val 0)
          (hTree _ (by
            simp only [atmTreeAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨i.val, i.isLt, by simp⟩)) _
          (by intro c hc; simp only [List.mem_cons, List.not_mem_nil,
            or_false] at hc; rcases hc with rfl | rfl <;> assumption)
      simpa [cfgOf, MultiTapePTM.stepCoins, MultiTapeNTM.initCfg, optBoolIdx_eq1, optBoolIdx_eq2,
        optBoolIdx_eq3] using hC0
  -- Bottom-up acceptance induction on `t`.
  have hAccInd : ∀ t coins u0, CfgWitness coins u0 → atm.AcceptsWithin t (cfgOf coins) →
      I.interp (conceptPred cAcc) [u0] := by
    intro t
    induction t with
    | zero =>
      intro coins u0 ⟨_, _, _, _, hSt, hOut, _, _, _, _⟩ ⟨hnone, hout⟩
      rw [hnone] at hSt
      have ho1 : outStatus (cfgOf coins).output = 1 := by simp [hout, outStatus_eq2]
      rw [ho1] at hOut
      exact hConj [cHalted, cOut 1] cAcc (hAccAx _ (by simp [atmAcceptAxioms_def])) u0
        (by intro c hc; simp only [List.mem_cons, List.not_mem_nil,
          or_false] at hc; rcases hc with rfl | rfl <;> assumption)
    | succ t ih =>
      intro coins u0 hW hAccS
      rcases hs : (cfgOf coins).state with _ | qS
      · rcases hW with ⟨_, _, _, _, hSt, hOut, _, _, _, _⟩
        rw [hs] at hSt
        have hout : (cfgOf coins).output = [true] := (atm.acceptsWithin_of_halted hs).mp hAccS
        have ho1 : outStatus (cfgOf coins).output = 1 := by simp [hout, outStatus_eq2]
        rw [ho1] at hOut
        exact hConj [cHalted, cOut 1] cAcc (hAccAx _ (by simp [atmAcceptAxioms_def])) u0
          (by intro c hc; simp only [List.mem_cons, List.not_mem_nil,
            or_false] at hc; rcases hc with rfl | rfl <;> assumption)
      · have hSt : I.interp (conceptPred (cState (eS qS).val)) [u0] := by
          rcases hW with ⟨_, _, _, _, hSt, _, _, _, _, _⟩; rwa [hs] at hSt
        have huEq : tbl.isUniv.getD (eS qS).val false = atm.universal qS := by
          simp only [tbl, compileATM_def, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by rw [List.length_finRange]; exact (eS qS).isLt :
              (eS qS).val < (List.finRange numStates).length),
            Option.map_some, Option.getD_some, List.getElem_finRange]
          simp
        cases hu : atm.universal qS
        · rw [atm.acceptsWithin_succ_of_existential hs hu] at hAccS
          obtain ⟨b, hb⟩ := hAccS
          obtain ⟨u1, hStep01, hW1⟩ := hStepWit coins u0 qS hW hs b
          have hAcc1 : I.interp (conceptPred cAcc) [u1] :=
            ih (coins ++ [b]) u1 hW1 (by simpa [cfgOf, stepCoins_append_singleton] using hb)
          have hHas : I.interp (conceptPred (cHasAcc b)) [u0] :=
            hExL (rStep b) cAcc (cHasAcc b)
              (hAccAx _ (by cases b <;> simp [atmAcceptAxioms_def])) u0 u1 hStep01 hAcc1
          exact hConj [cState (eS qS).val, cHasAcc b] cAcc (hAccAx _ (by
            simp only [atmAcceptAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            refine Or.inr ⟨(eS qS).val, (eS qS).isLt, ?_⟩
            rw [huEq, hu]; cases b <;> simp)) u0
            (by intro c hc; simp only [List.mem_cons, List.not_mem_nil,
              or_false] at hc; rcases hc with rfl | rfl <;> assumption)
        · rw [atm.acceptsWithin_succ_of_universal hs hu] at hAccS
          obtain ⟨uF, hStepF, hWF⟩ := hStepWit coins u0 qS hW hs false
          obtain ⟨uT, hStepT, hWT⟩ := hStepWit coins u0 qS hW hs true
          have hAccF := ih (coins ++ [false]) uF hWF
            (by simpa [cfgOf, stepCoins_append_singleton] using hAccS false)
          have hAccT := ih (coins ++ [true]) uT hWT
            (by simpa [cfgOf, stepCoins_append_singleton] using hAccS true)
          have hHasF := hExL (rStep false) cAcc (cHasAcc false)
            (hAccAx _ (by simp [atmAcceptAxioms_def])) u0 uF hStepF hAccF
          have hHasT := hExL (rStep true) cAcc (cHasAcc true)
            (hAccAx _ (by simp [atmAcceptAxioms_def])) u0 uT hStepT hAccT
          have hHalf := hConj [cState (eS qS).val, cHasAcc false] (cUnivHalf (eS qS).val)
            (hAccAx _ (by
              simp only [atmAcceptAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
              refine Or.inr ⟨(eS qS).val, (eS qS).isLt, ?_⟩
              rw [huEq, hu]; simp)) u0
            (by intro c hc; simp only [List.mem_cons, List.not_mem_nil,
              or_false] at hc; rcases hc with rfl | rfl <;> assumption)
          exact hConj [cUnivHalf (eS qS).val, cHasAcc true] cAcc (hAccAx _ (by
            simp only [atmAcceptAxioms_def, List.mem_append, List.mem_flatMap, List.mem_range]
            refine Or.inr ⟨(eS qS).val, (eS qS).isLt, ?_⟩
            rw [huEq, hu]; simp)) u0
            (by intro c hc; simp only [List.mem_cons, List.not_mem_nil,
              or_false] at hc; rcases hc with rfl | rfl <;> assumption)
  have hAcc0 := hAccInd tAcc [] (I.const 0) hWit0 hAcc
  simp only [iqQuery_def, UCQ.evalOW_def, List.mem_singleton, exists_eq_left, CQ.evalOW_def]
  exact ⟨fun _ => I.const 0, fun _ _ => rfl, fun a ha => by subst ha; exact hAcc0⟩

/-! ### Task Well-Formedness and Plan-Existence Equivalence -/

theorem mkATMSROIQTask_wellFormed {tbl : ATMTable} (_hval : tbl.Valid) {B : ℕ} (_hB : 2 ≤ B)
    (w : List Bool) : (mkATMSROIQTask tbl B w).WellFormed := by
  have hcons : Consistent (mkATMSROIQInit w) (mkATMSROIQTBox tbl w.length B).toTBox :=
    (consistentSet_list _ _).mp (mkATMSROIQTBox_always_consistent tbl w.length B _)
  refine ⟨hcons, ?_, ?_, by simp [mkATMSROIQTask_def, mkATMSROIQDomain_def,
    atmDomainPreds_def], rfl, ?_, ?_⟩
  · intro c hc
    simp only [mkATMSROIQTask_def, mkATMSROIQInit_def, State.adom_def, List.foldr_cons,
      Finset.mem_union,
      List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty,
      or_false] at hc ⊢
    rcases hc with rfl | hrest
    · rfl
    · have hfold : ∀ (l : List GroundAtom) (x : ℕ),
          x ∈ l.foldr (fun a acc => a.args.toFinset ∪ acc) ∅ → ∃ a ∈ l, x ∈ a.args := by
        intro l x
        induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.foldr_cons, Finset.mem_union, List.mem_toFinset]
          rintro (h | h)
          · exact ⟨hd, List.mem_cons_self, h⟩
          · obtain ⟨a, ha, hxa⟩ := ih h; exact ⟨a, List.mem_cons_of_mem _ ha, hxa⟩
      obtain ⟨a, ha, hca⟩ := hfold _ c hrest
      rcases List.mem_map.mp ha with ⟨m, _, rfl⟩
      simpa using hca
  · simp [mkATMSROIQTask_def]
  · intro a ha
    simp only [mkATMSROIQTask_def, mkATMSROIQInit_def, List.mem_cons, List.mem_map,
      List.mem_range] at ha
    rcases ha with rfl | ⟨m, hm, rfl⟩
    · exact ⟨by simp [mkATMSROIQTask_def, mkATMSROIQDomain_def, atmDomainPreds_def,
        atmConcepts_def], rfl⟩
    · refine ⟨?_, rfl⟩
      simp only [mkATMSROIQTask_def, mkATMSROIQDomain_def, atmDomainPreds_def, List.mem_append,
        List.mem_cons,
        List.mem_map]
      refine Or.inl (Or.inr ⟨cInSym m (inputSymAt w m), ?_, rfl⟩)
      simp only [atmConcepts_def, List.mem_append, List.mem_flatMap, List.mem_range]
      refine Or.inl (Or.inl (Or.inr ⟨m, hm, ?_⟩))
      have hs3 : inputSymAt w m < 3 := by dsimp only [inputSymAt_def]; split_ifs <;> omega
      have : inputSymAt w m = 0 ∨ inputSymAt w m = 1 ∨ inputSymAt w m = 2 := by omega
      rcases this with h | h | h <;> simp [h]
  · intro act hact
    simp only [mkATMSROIQTask_def, mkATMSROIQDomain_def, List.mem_singleton] at hact; subst hact
    refine ⟨by simp [atmAcceptAction_def, ECQ.freeVars_eq2], fun e he => ?_⟩
    simp only [atmAcceptAction_def, List.mem_singleton] at he; subst he
    refine ⟨by simp [ECQ.freeVars_eq1, ECQ.freeVars_eq3,
      Atom.vars_def], fun at_ hat => ?_, fun _ h => nomatch h⟩
    simp only [List.mem_singleton] at hat; subst hat
    exact ⟨by simp [mkATMSROIQTask_def, mkATMSROIQDomain_def, atmDomainPreds_def], rfl,
      by simp [Atom.consts_def], by simp [Atom.vars_def]⟩

theorem mkATMSROIQTask_plan_iff {kT numStates : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) (eS : State ≃ Fin numStates)
    (w : List Bool) {B S : ℕ} (hB : 2 ≤ B)
    (hS : atm.toPTM.toNTM.RunsInSpace w S)
    (hSB : S + 2 ≤ 2 ^ (B - 1)) :
    let task := mkATMSROIQTask (compileATM atm eS) B w
    (atm.Accepts w ↔ task.HasPlan) ∧
    (atm.Accepts w → ∃ π, task.IsPlan π ∧ π.length ≤ 1) := by
  intro task
  have hent_iff : atm.Accepts w ↔
      EntailsUCQ (mkATMSROIQInit w) (mkATMSROIQTBox (compileATM atm eS) w.length B).toTBox
        (fun _ => 0) (iqQuery cAcc 0) :=
    ⟨atm_accepts_complete atm eS w hB hS hSB, atm_entails_cAcc_sound atm eS w hB hS hSB⟩
  have hGoalNotInit : ⟨atmGoalPred, []⟩ ∉ mkATMSROIQInit w := by
    intro h
    simp only [mkATMSROIQInit_def, List.mem_cons, List.mem_map, List.mem_range] at h
    rcases h with h | ⟨_, _, h⟩
    · have := congrArg (fun a => a.pred.arity) h; simp [atmGoalPred_def, conceptPred_def] at this
    · have := congrArg (fun a => a.pred.arity) h; simp [atmGoalPred_def, conceptPred_def] at this
  have h1step : atm.Accepts w → ∃ π, task.IsPlan π ∧ π.length ≤ 1 := by
    intro hacc
    have hent := hent_iff.mp hacc
    let g : EKABGroundStep := ⟨atmAcceptAction, [0]⟩
    refine ⟨[g], ⟨task.apply { a | a ∈ mkATMSROIQInit w } g, ⟨?_, rfl⟩, ?_⟩, le_rfl⟩
    · refine ⟨by simp [g, task, mkATMSROIQTask_def, mkATMSROIQDomain_def], rfl,
        fun o ho => by
          simp only [g, List.mem_cons, List.not_mem_nil, or_false] at ho
          subst ho; simp [task, mkATMSROIQTask_def], ?_,
        mkATMSROIQTBox_always_consistent _ _ _ _⟩
      change EntailsUCQSet { a | a ∈ mkATMSROIQInit w }
        (mkATMSROIQTBox (compileATM atm eS) w.length B).toTBox
        (assignParams [0] [0] (fun _ => 0)) (iqQuery cAcc 0)
      have hfn : assignParams [0] [0] (fun _ => 0) = (fun _ => 0) := by
        funext v; simp [assignParams_eq1, assignParams_eq3]
      rw [hfn, entailsUCQSet_list]; exact hent
    · refine Or.inl ⟨⟨[], .not (.atom ⟨atmGoalPred, []⟩), [⟨atmGoalPred, []⟩], []⟩,
        assignParams [0] [0] (fun _ => 0), ⟨by simp [g, atmAcceptAction_def], by simp,
        fun _ _ => rfl, ?_⟩, ⟨atmGoalPred, []⟩, by simp, rfl⟩
      exact hGoalNotInit
  refine ⟨⟨fun h => let ⟨π, hπ, _⟩ := h1step h; ⟨π, hπ⟩, ?_⟩, h1step⟩
  rintro ⟨π, s_end, hexec, hgoal⟩
  cases π with
  | nil =>
    simp only [EKABTask.Executes_eq1] at hexec; subst hexec
    exact absurd hgoal hGoalNotInit
  | cons g rest =>
    obtain ⟨happ, _⟩ := hexec
    have hgAct : g.action = atmAcceptAction := by
      have := happ.1; simp only [task, mkATMSROIQTask_def, mkATMSROIQDomain_def,
        List.mem_singleton] at this
      exact this
    have hgArgs : g.args = [0] := by
      have hlen := happ.2.1; rw [hgAct] at hlen
      simp only [atmAcceptAction_def, List.length_cons, List.length_nil] at hlen
      cases hga : g.args with
      | nil => simp [hga] at hlen
      | cons x xs =>
        cases xs with
        | cons _ _ => simp [hga] at hlen
        | nil =>
          have hx := happ.2.2.1 x (by simp [hga])
          simp only [task, mkATMSROIQTask_def, List.mem_toFinset, List.mem_singleton] at hx
          subst hx; rfl
    have hpre := happ.2.2.2.1
    rw [hgAct, hgArgs] at hpre
    have hfn : assignParams [0] [0] (fun _ => 0) = (fun _ => 0) := by
      funext v; simp [assignParams_eq1, assignParams_eq3]
    simp only [atmAcceptAction_def, ECQ.evalSet_eq2, hfn, entailsUCQSet_list] at hpre
    exact hent_iff.mpr hpre

/-! ### Theorem 4 (Hardness) and Theorem 5 -/

/-- Uniform space-to-depth bound helper: `c₁ * 2 ^ (n ^ k) + c₂ + 2 ≤ 2 ^ (B(n) - 1)`. -/
theorem space_le_two_pow_depth (k c₁ c₂ n : ℕ) :
    c₁ * 2 ^ n ^ k + c₂ + 2 ≤ 2 ^ ((n ^ k + c₁ + c₂ + 4) - 1) := by
  have h1 : c₁ + c₂ + 2 ≤ 2 ^ (c₁ + c₂ + 3) := by
    have := Nat.lt_two_pow_self (n := c₁ + c₂ + 2)
    have : 2 ^ (c₁ + c₂ + 2) ≤ 2 ^ (c₁ + c₂ + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : 1 ≤ 2 ^ n ^ k := Nat.one_le_two_pow
  have h3 : (n ^ k + c₁ + c₂ + 4) - 1 = (c₁ + c₂ + 3) + n ^ k := by omega
  rw [h3, Nat.pow_add]
  nlinarith

theorem poly_depth_fn (k c₁ c₂ : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n ^ k + c₁ + c₂ + 4) encUnary encUnary := by
  have hpow : ComputableInPolyTime (fun n : ℕ => n ^ k) encUnary encUnary :=
    ComputableInPolyTime.unary_pow k
  have hadd := ComputableInPolyTime.unary_add.comp
    (hpow.prod (ComputableInPolyTime.const (encOut := encUnary) (c₁ + c₂ + 4)))
  exact hadd.of_enc_eq fun n => congrArg encUnary (by dsimp only [Function.comp_apply]; omega)

/-- **Theorem 4 (Hardness)** (`no-compilation.tex:25`):
The 1-step Horn-$\mathcal{SROIQ}$ eKAB planning problem `oneStepHornSROIQPlan` is `2ExpTime`-hard
under polynomial-time many-one reductions. -/
theorem oneStepHornSROIQ_hard_TwoEXP :
    PolyTimeHard @TwoEXP encEKABTask oneStepHornSROIQPlan := by
  intro α encA A hA
  have hA_aexp : A ∈ AEXPSPACE encA := TwoEXP_eq_AEXPSPACE (enc := encA) ▸ hA
  obtain ⟨k, kT, State, hfin, atm, c₁, c₂, hdec⟩ := mem_AEXPSPACE_iff.mp hA_aexp
  have : Fintype State := Fintype.ofFinite State
  let numStates := Fintype.card State
  let eS : State ≃ Fin numStates := Fintype.equivFin State
  let tbl := compileATM atm eS
  let Bfn (n : ℕ) : ℕ := n ^ k + c₁ + c₂ + 4
  let red (a : α) : EKABTask := mkATMSROIQTask tbl (Bfn (encA a).length) (encA a)
  have hred_poly : ComputableInPolyTime red encA encEKABTask := by
    have henc : ComputableInPolyTime (fun a : α => encA a) encA encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact (poly_mkATMSROIQTask tbl (poly_depth_fn k c₁ c₂)).comp henc
  refine ⟨red, hred_poly, fun a => ?_⟩
  have hB2 : 2 ≤ Bfn (encA a).length := by dsimp only [Bfn]; omega
  have hSB : c₁ * 2 ^ (encA a).length ^ k + c₂ + 2 ≤ 2 ^ (Bfn (encA a).length - 1) :=
    space_le_two_pow_depth k c₁ c₂ (encA a).length
  have hwf := mkATMSROIQTask_wellFormed (compileATM_valid atm eS) hB2 (encA a)
  have hdom : (red a).domain ∈ HornSROIQDomains :=
    ⟨mkATMSROIQTBox tbl (encA a).length (Bfn (encA a).length),
      mkATMSROIQTBox_wellFormed (compileATM_valid atm eS) hB2, rfl⟩
  obtain ⟨hplan_iff, h1step⟩ := mkATMSROIQTask_plan_iff atm eS (encA a) hB2 (hdec.1 a).1 hSB
  rw [(hdec.1 a).2]
  constructor
  · intro hacc; exact ⟨hwf, hdom, h1step hacc⟩
  · rintro ⟨-, -, π, hπ, -⟩; exact hplan_iff.mpr ⟨π, hπ⟩

private lemma hornSROIQ_no_poly_both :
    (¬ ∃ f : CompilationScheme HornSROIQDomains, f.IsPolynomial ∧ f.PreservesPlanSizePoly) ∧
    (¬ ∃ f : CompilationSchemeFO HornSROIQDomains, f.IsPolynomial ∧ f.PreservesPlanSizePoly) := by
  obtain ⟨L, hL_TwoEXP, hL_not⟩ := TwoEXP_not_subset_EXPPoly
  have hL_aexp : L ∈ AEXPSPACE encBits := TwoEXP_eq_AEXPSPACE (enc := encBits) ▸ hL_TwoEXP
  obtain ⟨k, kT, State, hfin, atm, c₁, c₂, hdec⟩ := mem_AEXPSPACE_iff.mp hL_aexp
  have : Fintype State := Fintype.ofFinite State
  let numStates := Fintype.card State
  let eS : State ≃ Fin numStates := Fintype.equivFin State
  let tbl := compileATM atm eS
  let Bfn (n : ℕ) : ℕ := n ^ k + c₁ + c₂ + 4
  have hB2 : ∀ n, 2 ≤ Bfn n := fun n => by dsimp only [Bfn]; omega
  let Δ (n : ℕ) : EKABDomain := mkATMSROIQDomain tbl n (Bfn n)
  have hΔ_poly : ∃ cΔ dΔ, ∀ n, (encEKABDomain (Δ n)).length ≤ cΔ * (n + 1) ^ dΔ := by
    have hcomp : ComputableInPolyTime Δ encUnary encEKABDomain :=
      ((poly_mkATMSROIQDomain tbl).comp
        (ComputableInPolyTime.id'.prod (poly_depth_fn k c₁ c₂))).of_enc_eq fun _ => rfl
    obtain ⟨c, d, hcd⟩ := hcomp.polyBounded_length.exists_le
    refine ⟨c, d, fun n => ?_⟩
    simpa [encUnary_apply] using hcd n
  have hdom : ∀ n, Δ n ∈ HornSROIQDomains := fun n =>
    ⟨mkATMSROIQTBox tbl n (Bfn n), mkATMSROIQTBox_wellFormed (compileATM_valid atm eS) (hB2 n), rfl⟩
  let taskFn (w : List Bool) : EKABTask :=
    { domain := Δ w.length, objs := [0], init := mkATMSROIQInit w,
      goal := (⟨atmGoalPred, []⟩ : GroundAtom) }
  have hwf : ∀ w : List Bool, (taskFn w).WellFormed :=
    fun w => mkATMSROIQTask_wellFormed (compileATM_valid atm eS) (hB2 w.length) w
  have hf : ∀ w : List Bool, w ∈ L ↔ (taskFn w).HasPlan :=
    fun w => ((hdec.1 w).2).trans
      (mkATMSROIQTask_plan_iff atm eS w (hB2 w.length) (hdec.1 w).1
        (space_le_two_pow_depth k c₁ c₂ w.length)).1
  have hb : ∀ w : List Bool, w ∈ L → ∃ π, (taskFn w).IsPlan π ∧ π.length ≤ 1 :=
    fun w hw => (mkATMSROIQTask_plan_iff atm eS w (hB2 w.length) (hdec.1 w).1
      (space_le_two_pow_depth k c₁ c₂ w.length)).2 ((hdec.1 w).2.mp hw)
  exact
    ⟨no_poly_compilation_of_uniform_reduction constStepPDDL_mem_EXP hL_not Δ hdom hΔ_poly
      (fun _ => [0]) (ComputableInPolyTime.const [0]) mkATMSROIQInit poly_mkATMSROIQInit
      (fun _ => (⟨atmGoalPred, []⟩ : GroundAtom))
      (ComputableInPolyTime.const (⟨atmGoalPred, []⟩ : GroundAtom)) hwf hf hb,
     no_poly_compilation_of_uniform_reduction_fo constStepPDDLFO_mem_EXP hL_not Δ hdom hΔ_poly
      (fun _ => [0]) (ComputableInPolyTime.const [0]) mkATMSROIQInit poly_mkATMSROIQInit
      (fun _ => (⟨atmGoalPred, []⟩ : GroundAtom))
      (ComputableInPolyTime.const (⟨atmGoalPred, []⟩ : GroundAtom)) hwf hf hb⟩

/-- **Theorem 5** (`no-compilation.tex:51`, `thm:horn-sroiq-no-polynomial-compilation`):
There is no polynomial compilation scheme from Horn-$\mathcal{SROIQ}$ eKABs to PDDL with derived
predicates that preserves plan size polynomially (proved unconditionally via
`TwoEXP ⊈ EXP/poly`). -/
theorem hornSROIQ_no_poly_compilation :
    ¬ ∃ f : CompilationScheme HornSROIQDomains, f.IsPolynomial ∧ f.PreservesPlanSizePoly :=
  hornSROIQ_no_poly_both.1

/-- **Theorem 5 (Full FO-Rule PDDL)** (`preliminaries.tex:190`, `no-compilation.tex:51`,
`thm:horn-sroiq-no-polynomial-compilation`):
There is no polynomial compilation scheme from Horn-$\mathcal{SROIQ}$ eKABs to full FO-rule PDDL
with derived predicates (`CompilationSchemeFO`) that preserves plan size polynomially. -/
theorem hornSROIQ_no_poly_compilation_fo :
    ¬ ∃ f : CompilationSchemeFO HornSROIQDomains, f.IsPolynomial ∧ f.PreservesPlanSizePoly :=
  hornSROIQ_no_poly_both.2

end Papers.arxiv_2203_09361
