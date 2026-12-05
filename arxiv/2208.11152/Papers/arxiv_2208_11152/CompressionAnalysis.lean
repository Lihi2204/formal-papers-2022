module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, "Strong XOR Lemma for
   Communication with Bounded Rounds", arXiv:2208.11152, https://arxiv.org/abs/2208.11152.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11152.CompressionProtocol
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compression Protocol Marginal Equivalence and Success Probability (`compression.tex:410-560`)

This module connects the execution of `compTau` to `part1Dist` and `part2AcceptProb` and proves
`compTau_sucProb_ge`, the exact Part I / Part II lower bound on `compTau.sucProb μ f`.
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib Cslib.Probability
open scoped BigOperators ENNReal

section CompAnalysis

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
  {r : ℕ} {Msg : Fin (r + 1) → Type*} [∀ i, Fintype (Msg i)] [∀ i, Nonempty (Msg i)]

/-- Extract the Part I state pair `(stA, stB)` from a `compTau` prefix state. -/
private def compPair (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (k : ℕ) (hk : k ≤ r)
    (z : (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).PrefixTr k hk ×
      (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).StateA
        ⟨k, Nat.lt_succ_of_le hk⟩ ×
      (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).StateB
        ⟨k, Nat.lt_succ_of_le hk⟩) :
    (Transcript r Msg × Bool) × (Transcript r Msg × Bool) :=
  ((z.2.1 : CompState r Msg R).1, (z.2.2 : CompState r Msg R).1)

/-- Extract `((stA, stB), payRecv)` from a `compTau` prefix state. -/
private def compPairPay (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (k : ℕ) (hk : k ≤ r)
    (z : (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).PrefixTr k hk ×
      (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).StateA
        ⟨k, Nat.lt_succ_of_le hk⟩ ×
      (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).StateB
        ⟨k, Nat.lt_succ_of_le hk⟩) :
    ((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) ×
      (Fin R × Fin R × Bool × Bool × Bool × Bool) :=
  (((z.2.1 : CompState r Msg R).1, (z.2.2 : CompState r Msg R).1),
    if r % 2 = 0 then (z.2.2 : CompState r Msg R).2 else (z.2.1 : CompState r Msg R).2)

/-- For every `k ≤ r - 2`, `runPrefix` of `compTau` only inspects seeds with index `< k`. -/
private theorem compTau_runPrefix_seed_indep (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg)
    (W : Set Ω) (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (m₀ : Msg 0) (h : compDom E → Fin R) (fb : Bool) (x : X) (y : Y)
    (k : ℕ) (hk : k ≤ r - 2)
    (j : Fin (r - 1)) (hj : k ≤ j.val)
    (seeds : ∀ t : Fin (r - 1),
      CorSampleSeed (Msg ⟨t.val + 1, by omega⟩) (if t.val % 2 = 0 then C₀ else C₁) δ₂)
    (a : CorSampleSeed (Msg ⟨j.val + 1, by omega⟩)
      (if j.val % 2 = 0 then C₀ else C₁) δ₂) :
    (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runPrefix
        ((m₀, Function.update seeds j a), h, fb) x y k (by omega) =
      (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runPrefix
        ((m₀, seeds), h, fb) x y k (by omega) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < r - 2 := by omega
    have hkj : (⟨k, by omega⟩ : Fin (r - 1)) ≠ j := fun hEq => by
      have := congrArg Fin.val hEq; dsimp at this; omega
    refine (StatefulProtocol.runPrefix_succ _ _ _ _ _ _).trans
      (Eq.trans ?_ (StatefulProtocol.runPrefix_succ _ _ _ _ _ _).symm)
    refine congrArg₂ PMF.bind (ih (by omega) (by omega) seeds a) (funext fun ⟨tr, sA, sB⟩ => ?_)
    dsimp only
    by_cases hpar : k % 2 = 0
    · rw [dite_eq_left hpar, dite_eq_left hpar]
      simp only [hlt, ↓reduceDIte, Function.update_of_ne hkj]
    · rw [dite_eq_right hpar, dite_eq_right hpar]
      simp only [hlt, ↓reduceDIte, Function.update_of_ne hkj]

/-- Averaging rounds `≤ r - 2` of `compTau` over `(m₀, seeds)` yields `part1Dist k`. -/
private theorem compTau_part1_marginal (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg)
    (W : Set Ω) (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (h : compDom E → Fin R) (fb : Bool) (x : X) (y : Y)
    (k : ℕ) (hk : k ≤ r - 2) :
    let p1Pub : PMF (Msg 0 × ∀ t : Fin (r - 1),
        CorSampleSeed (Msg ⟨t.val + 1, by omega⟩)
          (if t.val % 2 = 0 then C₀ else C₁) δ₂) :=
      (msg0PMF v.toGenProtocol).bind fun m₀ =>
        (Cslib.Probability.PMF.pi fun t : Fin (r - 1) =>
          corSampleSeedPMF (Msg ⟨t.val + 1, by omega⟩)
            (if t.val % 2 = 0 then C₀ else C₁) δ₂).map fun seeds => (m₀, seeds)
    p1Pub.bind (fun p1 =>
      ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runPrefix
        (p1, h, fb) x y k (by omega)).map
        (compPair hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB k (by omega))) =
      part1Dist v.toGenProtocol C₀ C₁ δ₂ x y k := by
  intro p1Pub
  let seedDist := Cslib.Probability.PMF.pi fun t : Fin (r - 1) =>
    corSampleSeedPMF (Msg ⟨t.val + 1, by omega⟩) (if t.val % 2 = 0 then C₀ else C₁) δ₂
  induction k with
  | zero =>
    dsimp only [p1Pub]
    rw [PMF.bind_bind]
    have hinner : ∀ m₀ : Msg 0,
        (seedDist.map fun seeds => (m₀, seeds)).bind (fun p1 =>
          ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runPrefix
            (p1, h, fb) x y 0 (by omega)).map
            (compPair hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB 0 (by omega))) =
        PMF.pure ((Function.update (fun j => Classical.arbitrary (Msg j)) 0 m₀, true),
          (Function.update (fun j => Classical.arbitrary (Msg j)) 0 m₀, true)) := by
      intro m₀
      rw [PMF.bind_map]
      have hconst : ∀ seeds,
          ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runPrefix
            ((m₀, seeds), h, fb) x y 0 (by omega)).map
            (compPair hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB 0 (by omega)) =
            PMF.pure
              ((Function.update (fun j => Classical.arbitrary (Msg j)) 0 m₀, true),
                (Function.update (fun j => Classical.arbitrary (Msg j)) 0 m₀, true)) := by
        intro seeds
        exact (congrArg (PMF.map _) (StatefulProtocol.runPrefix_zero _ _ _ _)).trans
          (by rw [pmf_map_pure]; rfl)
      exact (congrArg (PMF.bind seedDist) (funext hconst)).trans (PMF.bind_const _ _)
    exact (congrArg (PMF.bind (msg0PMF v.toGenProtocol)) (funext hinner)).trans rfl
  | succ k ih =>
    have hlt : k < r - 2 := by omega
    have hkr : k < r := by omega
    let kFin : Fin (r - 1) := ⟨k, by omega⟩
    let idx : Fin (r + 1) := ⟨k + 1, by omega⟩
    let stepKernel : ((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) →
        CorSampleSeed (Msg ⟨kFin.val + 1, by omega⟩)
          (if kFin.val % 2 = 0 then C₀ else C₁) δ₂ →
        PMF ((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) :=
      fun st seed =>
        if hpar : k % 2 = 0 then
          let seed' : CorSampleSeed (Msg idx) C₀ δ₂ :=
            cast (by simp only [kFin, idx, hpar, ↓reduceIte]) seed
          let pA := condMsgAlicePMF v.toGenProtocol idx x (msgLt st.1.1 idx)
          let qB := condMsgBobPMF v.toGenProtocol idx y (msgLt st.2.1 idx)
          let _ := Classical.dec
            (0 < probEq v.toGenProtocol (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt st.1.1 idx))
          let hposA : Bool :=
            decide (0 < probEq v.toGenProtocol (fun q => (q.1, msgLt q.2.2 idx))
              (x, msgLt st.1.1 idx))
          let okA' := st.1.2 && hposA
          (corSampleAlice pA C₀ δ₂ seed').map fun am =>
            let trA' := Function.update st.1.1 idx am.1
            match corSampleBob qB C₀ δ₂ seed' am.2 with
            | some mB => ((trA', okA'), (Function.update st.2.1 idx mB, st.2.2 && okA'))
            | none => ((trA', okA'), (st.2.1, false))
        else
          let seed' : CorSampleSeed (Msg idx) C₁ δ₂ :=
            cast (by simp only [kFin, idx, hpar, ↓reduceIte]) seed
          let pB := condMsgBobPMF v.toGenProtocol idx y (msgLt st.2.1 idx)
          let qA := condMsgAlicePMF v.toGenProtocol idx x (msgLt st.1.1 idx)
          let _ := Classical.dec
            (0 < probEq v.toGenProtocol (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt st.2.1 idx))
          let hposB : Bool :=
            decide (0 < probEq v.toGenProtocol (fun q => (q.2.1, msgLt q.2.2 idx))
              (y, msgLt st.2.1 idx))
          let okB' := st.2.2 && hposB
          (corSampleAlice pB C₁ δ₂ seed').map fun am =>
            let trB' := Function.update st.2.1 idx am.1
            match corSampleBob qA C₁ δ₂ seed' am.2 with
            | some mA => ((Function.update st.1.1 idx mA, st.1.2 && okB'), (trB', okB'))
            | none => ((st.1.1, false), (trB', okB'))
    have hstep_run : ∀ (m₀ : Msg 0) (seeds : ∀ t : Fin (r - 1),
          CorSampleSeed (Msg ⟨t.val + 1, by omega⟩)
            (if t.val % 2 = 0 then C₀ else C₁) δ₂),
        ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runPrefix
          ((m₀, seeds), h, fb) x y (k + 1) (by omega)).map
          (compPair hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB (k + 1) (by omega)) =
          (((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runPrefix
            ((m₀, seeds), h, fb) x y k (by omega)).map
            (compPair hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB k (by omega))).bind
            fun st => stepKernel st (seeds kFin) := by
      intro m₀ seeds
      refine (congrArg (PMF.map _) (StatefulProtocol.runPrefix_succ _ _ _ _ _ _)).trans ?_
      rw [PMF.map_bind, PMF.bind_map]
      congr 1; funext ⟨tr, sA, sB⟩
      dsimp only
      by_cases hpar : k % 2 = 0
      · rw [dite_eq_left hpar, PMF.map_comp]
        dsimp only [Function.comp_apply, stepKernel]
        simp only [Function.comp_def, compPair, hpar, hlt, ↓reduceDIte]
        rw [PMF.map_comp]
        refine congrArg (fun fn => PMF.map fn _) (funext fun ⟨mA, w⟩ => ?_)
        dsimp only [Function.comp_apply]
        simp only [castBitString_symm, unpackPart1Msg_packPart1Msg]
        cases corSampleBob (condMsgBobPMF v.toGenProtocol idx y (msgLt sB.1.1 idx)) C₀ δ₂
          (cast (by simp only [kFin, idx, hpar, ↓reduceIte]) (seeds kFin)) w <;> rfl
      · rw [dite_eq_right hpar, PMF.map_comp]
        dsimp only [Function.comp_apply, stepKernel]
        simp only [Function.comp_def, compPair, hpar, hlt, ↓reduceDIte]
        rw [PMF.map_comp]
        refine congrArg (fun fn => PMF.map fn _) (funext fun ⟨mB, w⟩ => ?_)
        dsimp only [Function.comp_apply]
        simp only [castBitString_symm, unpackPart1Msg_packPart1Msg]
        cases corSampleBob (condMsgAlicePMF v.toGenProtocol idx x (msgLt sA.1.1 idx)) C₁ δ₂
          (cast (by simp only [kFin, idx, hpar, ↓reduceIte]) (seeds kFin)) w <;> rfl
    have havg_step : ∀ st,
        (corSampleSeedPMF (Msg ⟨kFin.val + 1, by omega⟩)
          (if kFin.val % 2 = 0 then C₀ else C₁) δ₂).bind (stepKernel st) =
          part1Step v.toGenProtocol C₀ C₁ δ₂ x y hkr st := by
      intro st
      by_cases hpar : k % 2 = 0
      · rw [part1Step_even v.toGenProtocol C₀ C₁ δ₂ x y hkr hpar st]
        have hC : (if kFin.val % 2 = 0 then C₀ else C₁) = C₀ := by simp [kFin, hpar]
        let f0 (seed' : CorSampleSeed (Msg idx) C₀ δ₂) :
            PMF ((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) :=
          let pA := condMsgAlicePMF v.toGenProtocol idx x (msgLt st.1.1 idx)
          let qB := condMsgBobPMF v.toGenProtocol idx y (msgLt st.2.1 idx)
          let _ := Classical.dec
            (0 < probEq v.toGenProtocol (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt st.1.1 idx))
          let hposA : Bool :=
            decide (0 < probEq v.toGenProtocol (fun q => (q.1, msgLt q.2.2 idx))
              (x, msgLt st.1.1 idx))
          let okA' := st.1.2 && hposA
          (corSampleAlice pA C₀ δ₂ seed').map fun am =>
            let trA' := Function.update st.1.1 idx am.1
            match corSampleBob qB C₀ δ₂ seed' am.2 with
            | some mB => ((trA', okA'), (Function.update st.2.1 idx mB, st.2.2 && okA'))
            | none => ((trA', okA'), (st.2.1, false))
        have hfun : stepKernel st = fun seed => f0 (cast (by rw [hC]) seed) := by
          funext seed; simp only [stepKernel, hpar, ↓reduceDIte, f0]
        rw [hfun, bind_cast_corSample hC, corSampleRun_eq_bind, PMF.map_bind]
        congr 1; funext seed; dsimp only [f0]; rw [PMF.map_comp]; rfl
      · rw [part1Step_odd v.toGenProtocol C₀ C₁ δ₂ x y hkr hpar st]
        have hC : (if kFin.val % 2 = 0 then C₀ else C₁) = C₁ := by simp [kFin, hpar]
        let f1 (seed' : CorSampleSeed (Msg idx) C₁ δ₂) :
            PMF ((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) :=
          let pB := condMsgBobPMF v.toGenProtocol idx y (msgLt st.2.1 idx)
          let qA := condMsgAlicePMF v.toGenProtocol idx x (msgLt st.1.1 idx)
          let _ := Classical.dec
            (0 < probEq v.toGenProtocol (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt st.2.1 idx))
          let hposB : Bool :=
            decide (0 < probEq v.toGenProtocol (fun q => (q.2.1, msgLt q.2.2 idx))
              (y, msgLt st.2.1 idx))
          let okB' := st.2.2 && hposB
          (corSampleAlice pB C₁ δ₂ seed').map fun am =>
            let trB' := Function.update st.2.1 idx am.1
            match corSampleBob qA C₁ δ₂ seed' am.2 with
            | some mA => ((Function.update st.1.1 idx mA, st.1.2 && okB'), (trB', okB'))
            | none => ((st.1.1, false), (trB', okB'))
        have hfun : stepKernel st = fun seed => f1 (cast (by rw [hC]) seed) := by
          funext seed; simp only [stepKernel, hpar, ↓reduceDIte, f1]
        rw [hfun, bind_cast_corSample hC, corSampleRun_eq_bind, PMF.map_bind]
        congr 1; funext seed; dsimp only [f1]; rw [PMF.map_comp]; rfl
    rw [part1Dist_succ_lt _ _ _ _ _ _ hkr, ← ih (by omega)]
    dsimp only [p1Pub]
    rw [PMF.bind_bind, PMF.bind_bind, PMF.bind_bind]
    congr 1; funext m₀
    rw [PMF.bind_map, PMF.bind_map]
    dsimp only [Function.comp_def]
    rw [congrArg (PMF.bind seedDist) (funext (hstep_run m₀))]
    dsimp only [seedDist]
    rw [pmf_pi_bind_indep _ kFin
      (fun seeds => ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runPrefix
        ((m₀, seeds), h, fb) x y k (by omega)).map
        (compPair hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB k (by omega)))
      stepKernel (fun seeds a => by
        rw [compTau_runPrefix_seed_indep hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB
          m₀ h fb x y k (by omega) kFin (le_refl k) seeds a])]
    rw [← PMF.bind_bind]
    congr 1; funext st
    exact havg_step st

/-- Round-`(r - 1)` joint distribution of `((stA, stB), payRecv)` after round `r - 2` of `compTau`,
averaged over `(m₀, seeds)`. -/
private theorem compTau_round_pred_marginal (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg)
    (W : Set Ω) (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (h : compDom E → Fin R) (fb : Bool) (x : X) (y : Y) :
    let p1Pub : PMF (Msg 0 × ∀ t : Fin (r - 1),
        CorSampleSeed (Msg ⟨t.val + 1, by omega⟩)
          (if t.val % 2 = 0 then C₀ else C₁) δ₂) :=
      (msg0PMF v.toGenProtocol).bind fun m₀ =>
        (Cslib.Probability.PMF.pi fun t : Fin (r - 1) =>
          corSampleSeedPMF (Msg ⟨t.val + 1, by omega⟩)
            (if t.val % 2 = 0 then C₀ else C₁) δ₂).map fun seeds => (m₀, seeds)
    p1Pub.bind (fun p1 =>
      ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runPrefix
        (p1, h, fb) x y (r - 1) (by omega)).map
        (compPairPay hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB
          (r - 1) (by omega))) =
      (part1Dist v.toGenProtocol C₀ C₁ δ₂ x y (r - 1)).bind fun st =>
        if r % 2 = 0 then
          (compPart2Coins (gA x) st.1.1 eLast).map fun cc =>
            let m0 := Function.update st.1.1 (Fin.last r) (eLast.symm false)
            let m1 := Function.update st.1.1 (Fin.last r) (eLast.symm true)
            (st, (h ⟨dyadicExp (gA x m0), hEA x m0⟩, h ⟨dyadicExp (gA x m1), hEA x m1⟩,
              cc.1, cc.2, majorityBitOn v W f x m0, majorityBitOn v W f x m1))
        else
          (compPart2Coins (gB y) st.2.1 eLast).map fun cc =>
            let m0 := Function.update st.2.1 (Fin.last r) (eLast.symm false)
            let m1 := Function.update st.2.1 (Fin.last r) (eLast.symm true)
            (st, (h ⟨dyadicExp (gB y m0), hEB y m0⟩, h ⟨dyadicExp (gB y m1), hEB y m1⟩,
              cc.1, cc.2, false, false)) := by
  intro p1Pub
  have hr1 : r - 1 = (r - 2) + 1 := by omega
  have hk_lt : r - 2 < r := by omega
  let kFin : Fin (r - 1) := ⟨r - 2, by omega⟩
  let idx : Fin (r + 1) := ⟨(r - 2) + 1, by omega⟩
  have hpar_iff : (r - 2) % 2 = 0 ↔ r % 2 = 0 := by omega
  let stepKernel : ((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) →
      CorSampleSeed (Msg ⟨kFin.val + 1, by omega⟩)
        (if kFin.val % 2 = 0 then C₀ else C₁) δ₂ →
      PMF (((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) ×
        (Fin R × Fin R × Bool × Bool × Bool × Bool)) :=
    fun st seed =>
      if hpar : (r - 2) % 2 = 0 then
        let seed' : CorSampleSeed (Msg idx) C₀ δ₂ :=
          cast (by simp only [kFin, idx, hpar, ↓reduceIte]) seed
        let pA := condMsgAlicePMF v.toGenProtocol idx x (msgLt st.1.1 idx)
        let qB := condMsgBobPMF v.toGenProtocol idx y (msgLt st.2.1 idx)
        let _ := Classical.dec
          (0 < probEq v.toGenProtocol (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt st.1.1 idx))
        let hposA : Bool :=
          decide (0 < probEq v.toGenProtocol (fun q => (q.1, msgLt q.2.2 idx))
            (x, msgLt st.1.1 idx))
        let okA' := st.1.2 && hposA
        (corSampleAlice pA C₀ δ₂ seed').bind fun am =>
          let trA' := Function.update st.1.1 idx am.1
          let st' := match corSampleBob qB C₀ δ₂ seed' am.2 with
            | some mB => ((trA', okA'), (Function.update st.2.1 idx mB, st.2.2 && okA'))
            | none => ((trA', okA'), (st.2.1, false))
          (compPart2Coins (gA x) trA' eLast).map fun cc =>
            let m0 := Function.update trA' (Fin.last r) (eLast.symm false)
            let m1 := Function.update trA' (Fin.last r) (eLast.symm true)
            (st', (h ⟨dyadicExp (gA x m0), hEA x m0⟩, h ⟨dyadicExp (gA x m1), hEA x m1⟩,
              cc.1, cc.2, majorityBitOn v W f x m0, majorityBitOn v W f x m1))
      else
        let seed' : CorSampleSeed (Msg idx) C₁ δ₂ :=
          cast (by simp only [kFin, idx, hpar, ↓reduceIte]) seed
        let pB := condMsgBobPMF v.toGenProtocol idx y (msgLt st.2.1 idx)
        let qA := condMsgAlicePMF v.toGenProtocol idx x (msgLt st.1.1 idx)
        let _ := Classical.dec
          (0 < probEq v.toGenProtocol (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt st.2.1 idx))
        let hposB : Bool :=
          decide (0 < probEq v.toGenProtocol (fun q => (q.2.1, msgLt q.2.2 idx))
            (y, msgLt st.2.1 idx))
        let okB' := st.2.2 && hposB
        (corSampleAlice pB C₁ δ₂ seed').bind fun am =>
          let trB' := Function.update st.2.1 idx am.1
          let st' := match corSampleBob qA C₁ δ₂ seed' am.2 with
            | some mA => ((Function.update st.1.1 idx mA, st.1.2 && okB'), (trB', okB'))
            | none => ((st.1.1, false), (trB', okB'))
          (compPart2Coins (gB y) trB' eLast).map fun cc =>
            let m0 := Function.update trB' (Fin.last r) (eLast.symm false)
            let m1 := Function.update trB' (Fin.last r) (eLast.symm true)
            (st', (h ⟨dyadicExp (gB y m0), hEB y m0⟩, h ⟨dyadicExp (gB y m1), hEB y m1⟩,
              cc.1, cc.2, false, false))
  have hstep_run : ∀ (m₀ : Msg 0) (seeds : ∀ t : Fin (r - 1),
        CorSampleSeed (Msg ⟨t.val + 1, by omega⟩) (if t.val % 2 = 0 then C₀ else C₁) δ₂),
      ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runPrefix
        ((m₀, seeds), h, fb) x y (r - 1) (by omega)).map
        (compPairPay hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB
          (r - 1) (by omega)) =
        (((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runPrefix
          ((m₀, seeds), h, fb) x y (r - 2) (by omega)).map
          (compPair hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB
            (r - 2) (by omega))).bind
          fun st => stepKernel st (seeds kFin) := by
    intro m₀ seeds
    rw [runPrefix_map_of_eq (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB)
      ((m₀, seeds), h, fb) x y hr1 (by omega) (by omega)
      (compPairPay hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB)]
    refine (congrArg (PMF.map _) (StatefulProtocol.runPrefix_succ _ _ _ _ _ _)).trans ?_
    rw [PMF.map_bind, PMF.bind_map]
    congr 1; funext ⟨tr, sA, sB⟩
    dsimp only
    by_cases hpar : (r - 2) % 2 = 0
    · have hr0 : r % 2 = 0 := hpar_iff.mp hpar
      rw [dite_eq_left hpar, PMF.map_comp]
      dsimp only [Function.comp_apply, stepKernel]
      simp only [Function.comp_def, compPairPay, compPair, hpar, Nat.lt_irrefl, ↓reduceDIte]
      rw [PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨mA, w⟩ => ?_)
      rw [PMF.map_comp]
      refine congrArg (fun fn => PMF.map fn _) (funext fun ⟨c0, c1⟩ => ?_)
      dsimp only [Function.comp_apply]
      simp only [hr0, ↓reduceIte, castBitString_symm, splitBitStringLeft_append,
        splitBitStringRight_append, unpackPart1Msg_packPart1Msg,
        unpackPart2Payload_packPart2Payload]
      cases corSampleBob (condMsgBobPMF v.toGenProtocol idx y (msgLt sB.1.1 idx)) C₀ δ₂
        (cast (by simp only [kFin, idx, hpar, ↓reduceIte]) (seeds kFin)) w <;> rfl
    · have hr1' : ¬ r % 2 = 0 := fun h0 => hpar (hpar_iff.mpr h0)
      rw [dite_eq_right hpar, PMF.map_comp]
      dsimp only [Function.comp_apply, stepKernel]
      simp only [Function.comp_def, compPairPay, compPair, hpar, Nat.lt_irrefl, ↓reduceDIte]
      rw [PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨mB, w⟩ => ?_)
      rw [PMF.map_comp]
      refine congrArg (fun fn => PMF.map fn _) (funext fun ⟨c0, c1⟩ => ?_)
      dsimp only [Function.comp_apply]
      simp only [hr1', ↓reduceIte, castBitString_symm, splitBitStringLeft_append,
        splitBitStringRight_append, unpackPart1Msg_packPart1Msg,
        unpackPart2Payload_packPart2Payload]
      cases corSampleBob (condMsgAlicePMF v.toGenProtocol idx x (msgLt sA.1.1 idx)) C₁ δ₂
        (cast (by simp only [kFin, idx, hpar, ↓reduceIte]) (seeds kFin)) w <;> rfl
  have havg_step : ∀ st,
      (corSampleSeedPMF (Msg ⟨kFin.val + 1, by omega⟩)
        (if kFin.val % 2 = 0 then C₀ else C₁) δ₂).bind (stepKernel st) =
      (part1Step v.toGenProtocol C₀ C₁ δ₂ x y hk_lt st).bind fun st' =>
        if r % 2 = 0 then
          (compPart2Coins (gA x) st'.1.1 eLast).map fun cc =>
            let m0 := Function.update st'.1.1 (Fin.last r) (eLast.symm false)
            let m1 := Function.update st'.1.1 (Fin.last r) (eLast.symm true)
            (st', (h ⟨dyadicExp (gA x m0), hEA x m0⟩, h ⟨dyadicExp (gA x m1), hEA x m1⟩,
              cc.1, cc.2, majorityBitOn v W f x m0, majorityBitOn v W f x m1))
        else
          (compPart2Coins (gB y) st'.2.1 eLast).map fun cc =>
            let m0 := Function.update st'.2.1 (Fin.last r) (eLast.symm false)
            let m1 := Function.update st'.2.1 (Fin.last r) (eLast.symm true)
            (st', (h ⟨dyadicExp (gB y m0), hEB y m0⟩, h ⟨dyadicExp (gB y m1), hEB y m1⟩,
              cc.1, cc.2, false, false)) := by
    intro st
    by_cases hpar : (r - 2) % 2 = 0
    · have hr0 : r % 2 = 0 := hpar_iff.mp hpar
      have hC : (if kFin.val % 2 = 0 then C₀ else C₁) = C₀ := by simp [kFin, hpar]
      let f0 (seed' : CorSampleSeed (Msg idx) C₀ δ₂) :
          PMF (((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) ×
            (Fin R × Fin R × Bool × Bool × Bool × Bool)) :=
        let pA := condMsgAlicePMF v.toGenProtocol idx x (msgLt st.1.1 idx)
        let qB := condMsgBobPMF v.toGenProtocol idx y (msgLt st.2.1 idx)
        let _ := Classical.dec
          (0 < probEq v.toGenProtocol (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt st.1.1 idx))
        let hposA : Bool :=
          decide (0 < probEq v.toGenProtocol (fun q => (q.1, msgLt q.2.2 idx))
            (x, msgLt st.1.1 idx))
        let okA' := st.1.2 && hposA
        (corSampleAlice pA C₀ δ₂ seed').bind fun am =>
          let trA' := Function.update st.1.1 idx am.1
          let st' := match corSampleBob qB C₀ δ₂ seed' am.2 with
            | some mB => ((trA', okA'), (Function.update st.2.1 idx mB, st.2.2 && okA'))
            | none => ((trA', okA'), (st.2.1, false))
          (compPart2Coins (gA x) trA' eLast).map fun cc =>
            let m0 := Function.update trA' (Fin.last r) (eLast.symm false)
            let m1 := Function.update trA' (Fin.last r) (eLast.symm true)
            (st', (h ⟨dyadicExp (gA x m0), hEA x m0⟩, h ⟨dyadicExp (gA x m1), hEA x m1⟩,
              cc.1, cc.2, majorityBitOn v W f x m0, majorityBitOn v W f x m1))
      have hfun : stepKernel st = fun seed => f0 (cast (by rw [hC]) seed) := by
        funext seed; simp only [stepKernel, hpar, ↓reduceDIte, f0]
      rw [hfun, bind_cast_corSample hC, part1Step_even v.toGenProtocol C₀ C₁ δ₂ x y hk_lt hpar st,
        corSampleRun_eq_bind]
      simp only [hr0, ↓reduceIte, PMF.bind_map, PMF.bind_bind, f0]
      congr 1; funext seed; congr 1; funext ⟨mA, w⟩
      dsimp only [Function.comp_apply]
      cases corSampleBob (condMsgBobPMF v.toGenProtocol idx y (msgLt st.2.1 idx))
        C₀ δ₂ seed w <;> rfl
    · have hr1' : ¬ r % 2 = 0 := fun h0 => hpar (hpar_iff.mpr h0)
      have hC : (if kFin.val % 2 = 0 then C₀ else C₁) = C₁ := by simp [kFin, hpar]
      let f1 (seed' : CorSampleSeed (Msg idx) C₁ δ₂) :
          PMF (((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) ×
            (Fin R × Fin R × Bool × Bool × Bool × Bool)) :=
        let pB := condMsgBobPMF v.toGenProtocol idx y (msgLt st.2.1 idx)
        let qA := condMsgAlicePMF v.toGenProtocol idx x (msgLt st.1.1 idx)
        let _ := Classical.dec
          (0 < probEq v.toGenProtocol (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt st.2.1 idx))
        let hposB : Bool :=
          decide (0 < probEq v.toGenProtocol (fun q => (q.2.1, msgLt q.2.2 idx))
            (y, msgLt st.2.1 idx))
        let okB' := st.2.2 && hposB
        (corSampleAlice pB C₁ δ₂ seed').bind fun am =>
          let trB' := Function.update st.2.1 idx am.1
          let st' := match corSampleBob qA C₁ δ₂ seed' am.2 with
            | some mA => ((Function.update st.1.1 idx mA, st.1.2 && okB'), (trB', okB'))
            | none => ((st.1.1, false), (trB', okB'))
          (compPart2Coins (gB y) trB' eLast).map fun cc =>
            let m0 := Function.update trB' (Fin.last r) (eLast.symm false)
            let m1 := Function.update trB' (Fin.last r) (eLast.symm true)
            (st', (h ⟨dyadicExp (gB y m0), hEB y m0⟩, h ⟨dyadicExp (gB y m1), hEB y m1⟩,
              cc.1, cc.2, false, false))
      have hfun : stepKernel st = fun seed => f1 (cast (by rw [hC]) seed) := by
        funext seed; simp only [stepKernel, hpar, ↓reduceDIte, f1]
      rw [hfun, bind_cast_corSample hC, part1Step_odd v.toGenProtocol C₀ C₁ δ₂ x y hk_lt hpar st,
        corSampleRun_eq_bind]
      simp only [hr1', ↓reduceIte, PMF.bind_map, PMF.bind_bind, f1]
      congr 1; funext seed; congr 1; funext ⟨mB, w⟩
      dsimp only [Function.comp_apply]
      cases corSampleBob (condMsgAlicePMF v.toGenProtocol idx x (msgLt st.1.1 idx))
        C₁ δ₂ seed w <;> rfl
  have hpart1_succ : part1Dist v.toGenProtocol C₀ C₁ δ₂ x y (r - 1) =
      (part1Dist v.toGenProtocol C₀ C₁ δ₂ x y (r - 2)).bind
        (part1Step v.toGenProtocol C₀ C₁ δ₂ x y hk_lt) := by
    rw [hr1, part1Dist_succ_lt _ _ _ _ _ _ hk_lt]
  rw [hpart1_succ, PMF.bind_bind,
    ← compTau_part1_marginal hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB h fb x y
      (r - 2) le_rfl]
  dsimp only [p1Pub]
  rw [PMF.bind_bind, PMF.bind_bind, PMF.bind_bind]
  congr 1; funext m₀
  rw [PMF.bind_map, PMF.bind_map]
  dsimp only [Function.comp_def]
  rw [congrArg (PMF.bind _) (funext (hstep_run m₀))]
  rw [pmf_pi_bind_indep _ kFin
    (fun seeds => ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runPrefix
      ((m₀, seeds), h, fb) x y (r - 2) (by omega)).map
      (compPair hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB (r - 2) (by omega)))
    stepKernel (fun seeds a => by
      rw [compTau_runPrefix_seed_indep hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB
        m₀ h fb x y (r - 2) le_rfl kFin (le_refl (r - 2)) seeds a])]
  rw [← PMF.bind_bind]
  congr 1; funext st
  exact havg_step st

/-- In `part1Dist` after `r - 1` rounds (`r ≥ 2`), the round-`(r - 1)` speaker's `ok` flag implies
that BOTH players have `ok = true`. -/
private theorem part1Dist_recv_ok_imp_both (hr : 2 ≤ r) (ρ : GenProtocol X Y r Msg)
    (C₀ C₁ δ₂ : ℝ) (x : X) (y : Y)
    {st : (Transcript r Msg × Bool) × (Transcript r Msg × Bool)}
    (hst : st ∈ (part1Dist ρ C₀ C₁ δ₂ x y (r - 1)).support) :
    (if r % 2 = 0 then st.2.2 else st.1.2) = true → st.1.2 = true ∧ st.2.2 = true := by
  have hr1 : r - 1 = (r - 2) + 1 := by omega
  have hk_lt : r - 2 < r := by omega
  rw [hr1, part1Dist_succ_lt _ _ _ _ _ _ hk_lt, PMF.mem_support_bind_iff] at hst
  rcases hst with ⟨st0, _, hst'⟩
  by_cases hpar : (r - 2) % 2 = 0
  · have hr0 : r % 2 = 0 := by omega
    rw [part1Step_even _ _ _ _ _ _ hk_lt hpar st0, PMF.mem_support_map_iff] at hst'
    rcases hst' with ⟨z, -, rfl⟩
    intro hok
    rw [ite_eq_left hr0] at hok
    cases hz : z.2.1 with
    | none => simp [hz] at hok
    | some mB =>
      simp only [hz] at hok ⊢
      simp only [Bool.and_eq_true] at hok
      exact ⟨by simp [hok.2], by simp [hok.1, hok.2]⟩
  · have hr1' : ¬ r % 2 = 0 := by omega
    rw [part1Step_odd _ _ _ _ _ _ hk_lt hpar st0, PMF.mem_support_map_iff] at hst'
    rcases hst' with ⟨z, -, rfl⟩
    intro hok
    rw [ite_eq_right hr1'] at hok
    cases hz : z.2.1 with
    | none => simp [hz] at hok
    | some mA =>
      simp only [hz] at hok ⊢
      simp only [Bool.and_eq_true] at hok
      exact ⟨by simp [hok.1, hok.2], by simp [hok.2]⟩

/-- Exact lower bound on `compTau.sucProb μ f` in terms of `part1Dist` and `part2AcceptProb`. -/
theorem compTau_sucProb_ge (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y))
    (W : Set Ω) (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    {C₀ C₁ δ₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ < 1 / 2)
    (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E) :
    let ρ := v.toGenProtocol
    let facLast (x : X) (y : Y) (m : Transcript r Msg) : ℝ :=
      if r % 2 = 0 then
        condProbEq ρ (fun q => q.2.2 (Fin.last r)) (fun q => (q.2.1, msgLt q.2.2 (Fin.last r)))
          (m (Fin.last r)) (y, msgLt m (Fin.last r))
      else
        condProbEq ρ (fun q => q.2.2 (Fin.last r)) (fun q => (q.1, msgLt q.2.2 (Fin.last r)))
          (m (Fin.last r)) (x, msgLt m (Fin.last r))
    let qAcc (x : X) (y : Y) (m : Transcript r Msg) : ℝ :=
      (μ (x, y)).toReal *
        evProb (part1Dist ρ C₀ C₁ δ₂ x y (r - 1))
          {s | s.1.2 = true ∧ s.2.2 = true ∧ agreesUpTo s.1.1 m (r - 1) ∧
            agreesUpTo s.2.1 m (r - 1)} *
        facLast x y m *
        (if r % 2 = 0 then part2AcceptProb (R := R) L₁ L₂ (gA x m) (gB y m) (hEA x m)
         else part2AcceptProb (R := R) L₁ L₂ (gB y m) (gA x m) (hEB y m))
    1 / 2 +
      (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
        qAcc x y m * ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)) -
      (1 / 2) * ((r - 1 : ℕ) : ℝ) * δ₂ ≤
      (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).sucProb μ f := by
  classical
  intro ρ facLast qAcc
  let p1Pub : PMF (Msg 0 × ∀ t : Fin (r - 1),
      CorSampleSeed (Msg ⟨t.val + 1, by omega⟩) (if t.val % 2 = 0 then C₀ else C₁) δ₂) :=
    (msg0PMF ρ).bind fun m₀ =>
      (Cslib.Probability.PMF.pi fun t : Fin (r - 1) =>
        corSampleSeedPMF (Msg ⟨t.val + 1, by omega⟩)
          (if t.val % 2 = 0 then C₀ else C₁) δ₂).map fun seeds => (m₀, seeds)
  let finalKernel (h : compDom E → Fin R) (fb : Bool) (x : X) (y : Y)
      (sp : ((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) ×
        (Fin R × Fin R × Bool × Bool × Bool × Bool)) : PMF Bool :=
    if r % 2 = 0 then
      let hposB : Bool := decide (0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 (Fin.last r)))
        (y, msgLt sp.1.2.1 (Fin.last r)))
      compFinalBit (L₁ := L₁) (L₂ := L₂) h fb
        (condMsgBobPMF ρ (Fin.last r) y (msgLt sp.1.2.1 (Fin.last r)))
        sp.1.2.2 hposB sp.1.2.1 sp.2 eLast (gB y)
        (fun mFull => if eLast (mFull (Fin.last r)) then sp.2.2.2.2.2.2 else sp.2.2.2.2.2.1)
    else
      let hposA : Bool := decide (0 < probEq ρ (fun q => (q.1, msgLt q.2.2 (Fin.last r)))
        (x, msgLt sp.1.1.1 (Fin.last r)))
      compFinalBit (L₁ := L₁) (L₂ := L₂) h fb
        (condMsgAlicePMF ρ (Fin.last r) x (msgLt sp.1.1.1 (Fin.last r)))
        sp.1.1.2 hposA sp.1.1.1 sp.2 eLast (gA x) (majorityBitOn v W f x)
  have hrunBit : ∀ p1 h fb x y,
      (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runBit (p1, h, fb) x y =
        (((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runPrefix
          (p1, h, fb) x y (r - 1) (by omega)).map
          (compPairPay hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB
            (r - 1) (by omega))).bind
          (finalKernel h fb x y) := by
    intro p1 h fb x y
    have hr_succ : r = (r - 1) + 1 := by omega
    let outOf : ∀ (k : ℕ) (hk : k ≤ r),
        (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).PrefixTr k hk ×
          (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).StateA
            ⟨k, Nat.lt_succ_of_le hk⟩ ×
          (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).StateB
            ⟨k, Nat.lt_succ_of_le hk⟩ → Bool := fun k hk z =>
      if hkr : k = r then
        (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).output (p1, h, fb)
          fun i => z.1 ⟨i.val, hkr.symm ▸ i.isLt⟩
      else false
    have hbit_eq : (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runBit
          (p1, h, fb) x y =
        ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runPrefix
          (p1, h, fb) x y r le_rfl).map (outOf r le_rfl) := by
      refine (StatefulProtocol.runBit_eq _ _ _ _).trans ?_
      refine (congrArg (PMF.map _) (StatefulProtocol.runTranscript_eq _ _ _ _)).trans ?_
      rw [PMF.map_comp]
      congr 1; funext z; simp [outOf]
    rw [hbit_eq, runPrefix_map_of_eq
      (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB)
      (p1, h, fb) x y hr_succ le_rfl (by omega) outOf]
    refine (congrArg (PMF.map _) (StatefulProtocol.runPrefix_succ _ _ _ _ _ _)).trans ?_
    rw [PMF.map_bind, PMF.bind_map]
    congr 1; funext ⟨tr, sA, sB⟩
    dsimp only
    have hout : ∀ (hlen : 1 = compLen r C₀ C₁ δ₂ R ⟨r - 1, by omega⟩) (b : Bool)
        (sA' : (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).StateA
          ⟨r - 1 + 1, by omega⟩)
        (sB' : (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).StateB
          ⟨r - 1 + 1, by omega⟩),
        outOf ((r - 1) + 1) (by omega)
          ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).snocTr (by omega) tr
            (castBitString hlen (fun _ : Fin 1 => b)), sA', sB') = b := by
      intro hlen b _ _
      dsimp only [outOf]
      rw [dite_eq_left hr_succ.symm, StatefulProtocol.snocTr_apply]
      simp only [lt_irrefl, ↓reduceDIte]
      have hcast_id : ∀ {a c : ℕ} (h1 : 1 = a) (h2 : BitString a = BitString c) (h3 : c = 1)
          (w : BitString 1), castBitString h3 (cast h2 (castBitString h1 w)) 0 = w 0 := by
        rintro _ _ rfl h2 rfl w; rfl
      exact hcast_id hlen _ _ (fun _ : Fin 1 => b)
    by_cases hr0 : r % 2 = 0
    · have hodd_pred : ¬ (r - 1) % 2 = 0 := by omega
      rw [dite_eq_right hodd_pred]
      dsimp only [Function.comp_def, finalKernel, compPairPay]
      simp only [hr0, ↓reduceIte, show ¬ r - 1 < r - 2 by omega,
        show ¬ r - 1 = r - 2 by omega, ↓reduceDIte]
      refine (PMF.map_comp _ _ _).trans ((PMF.map_comp _ _ _).trans ?_)
      exact (congrArg (fun g => PMF.map g _) (funext fun outB => hout _ outB _ _)).trans
        (PMF.map_id _)
    · have heven_pred : (r - 1) % 2 = 0 := by omega
      rw [dite_eq_left heven_pred]
      dsimp only [Function.comp_def, finalKernel, compPairPay]
      simp only [hr0, ↓reduceIte, show ¬ r - 1 < r - 2 by omega,
        show ¬ r - 1 = r - 2 by omega, ↓reduceDIte]
      refine (PMF.map_comp _ _ _).trans ((PMF.map_comp _ _ _).trans ?_)
      exact (congrArg (fun g => PMF.map g _) (funext fun outB => hout _ outB _ _)).trans
        (PMF.map_id _)
  have hsuc_xy : (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).sucProb μ f =
      ∑ x : X, ∑ y : Y, (μ (x, y)).toReal *
        ∑ h : compDom E → Fin R, (PMF.uniformOfFintype (compDom E → Fin R) h).toReal *
        ∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
        ∑ p1, (p1Pub p1).toReal *
          ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runBit
            (p1, h, fb) x y (f x y)).toReal := by
    rw [StatefulProtocol.sucProb_eq]
    simp_rw [StatefulProtocol.sucProbGivenPub_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    change ∑ pub : CompPub r Msg C₀ C₁ δ₂ E R, _ = _
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ p1, (∑ q : (compDom E → Fin R) × Bool,
        (((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).pubDist
          (p1, q)).toReal * ((μ (x, y)).toReal *
          ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runBit
            (p1, q) x y (f x y)).toReal))) =
        ∑ h : compDom E → Fin R, ∑ fb : Bool,
          ((p1Pub p1).toReal * (PMF.uniformOfFintype (compDom E → Fin R) h).toReal *
            (PMF.uniformOfFintype Bool fb).toReal) * ((μ (x, y)).toReal *
            ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runBit
              (p1, h, fb) x y (f x y)).toReal) := by
      intro p1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun fb _ => ?_
      congr 1
      exact pmf_prod3_apply_toReal p1Pub (PMF.uniformOfFintype (compDom E → Fin R))
        (PMF.uniformOfFintype Bool) p1 h fb
    rw [Finset.sum_congr rfl fun p1 _ => hsplit p1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun fb _ => ?_
    exact Finset.sum_congr rfl fun p1 _ => by ring
  have hinner_ge : ∀ x y,
      1 / 2 +
        (∑ m : Transcript r Msg,
          evProb (part1Dist ρ C₀ C₁ δ₂ x y (r - 1))
            {s | s.1.2 = true ∧ s.2.2 = true ∧ agreesUpTo s.1.1 m (r - 1) ∧
              agreesUpTo s.2.1 m (r - 1)} *
            facLast x y m *
            (if r % 2 = 0 then part2AcceptProb (R := R) L₁ L₂ (gA x m) (gB y m) (hEA x m)
             else part2AcceptProb (R := R) L₁ L₂ (gB y m) (gA x m) (hEB y m)) *
            ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)) -
        (1 / 2) * ((r - 1 : ℕ) : ℝ) * δ₂ ≤
      ∑ h : compDom E → Fin R, (PMF.uniformOfFintype (compDom E → Fin R) h).toReal *
      ∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
      ∑ p1, (p1Pub p1).toReal *
        ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runBit
          (p1, h, fb) x y (f x y)).toReal := by
    intro x y
    let valSt (st : (Transcript r Msg × Bool) × (Transcript r Msg × Bool)) : ℝ :=
      ∑ h : compDom E → Fin R, (PMF.uniformOfFintype (compDom E → Fin R) h).toReal *
        if r % 2 = 0 then
          let hposB : Bool := decide (0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 (Fin.last r)))
            (y, msgLt st.2.1 (Fin.last r)))
          let m0 := Function.update st.1.1 (Fin.last r) (eLast.symm false)
          let m1 := Function.update st.1.1 (Fin.last r) (eLast.symm true)
          ∑ m_r : Msg (Fin.last r),
            (condMsgBobPMF ρ (Fin.last r) y (msgLt st.2.1 (Fin.last r)) m_r).toReal *
            let mFullA := Function.update st.1.1 (Fin.last r) m_r
            let mFullB := Function.update st.2.1 (Fin.last r) m_r
            let outB := if eLast m_r then majorityBitOn v W f x m1 else majorityBitOn v W f x m0
            match uniqueHashMatch L₁ L₂ h (dyadicExp (gB y mFullB))
                (h ⟨dyadicExp (gA x mFullA), hEA x mFullA⟩) with
            | some e' =>
              if st.2.2 && hposB then
                senderPart2Prob (gA x mFullA) * recvPart2Prob L₂ (gB y mFullB) e' *
                  ((if outB = f x y then (1 : ℝ) else 0) - 1 / 2)
              else 0
            | none => 0
        else
          let hposA : Bool := decide (0 < probEq ρ (fun q => (q.1, msgLt q.2.2 (Fin.last r)))
            (x, msgLt st.1.1 (Fin.last r)))
          ∑ m_r : Msg (Fin.last r),
            (condMsgAlicePMF ρ (Fin.last r) x (msgLt st.1.1 (Fin.last r)) m_r).toReal *
            let mFullB := Function.update st.2.1 (Fin.last r) m_r
            let mFullA := Function.update st.1.1 (Fin.last r) m_r
            match uniqueHashMatch L₁ L₂ h (dyadicExp (gA x mFullA))
                (h ⟨dyadicExp (gB y mFullB), hEB y mFullB⟩) with
            | some e' =>
              if st.1.2 && hposA then
                senderPart2Prob (gB y mFullB) * recvPart2Prob L₂ (gA x mFullA) e' *
                  ((if majorityBitOn v W f x mFullA = f x y then (1 : ℝ) else 0) - 1 / 2)
              else 0
            | none => 0
    have havg_eq :
        (∑ h : compDom E → Fin R, (PMF.uniformOfFintype (compDom E → Fin R) h).toReal *
          ∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
          ∑ p1, (p1Pub p1).toReal *
            ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runBit
              (p1, h, fb) x y (f x y)).toReal) =
        1 / 2 + ∑ st, (part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal * valSt st := by
      have hp1 : ∀ h fb,
          (∑ p1, (p1Pub p1).toReal *
            ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runBit
              (p1, h, fb) x y (f x y)).toReal) =
          ∑ st, (part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal *
            if r % 2 = 0 then
              let m0 := Function.update st.1.1 (Fin.last r) (eLast.symm false)
              let m1 := Function.update st.1.1 (Fin.last r) (eLast.symm true)
              let hposB : Bool := decide (0 < probEq ρ
                (fun q => (q.2.1, msgLt q.2.2 (Fin.last r))) (y, msgLt st.2.1 (Fin.last r)))
              ∑ cc : Bool × Bool, (compPart2Coins (gA x) st.1.1 eLast cc).toReal *
                (compFinalBit (L₁ := L₁) (L₂ := L₂) h fb
                  (condMsgBobPMF ρ (Fin.last r) y (msgLt st.2.1 (Fin.last r)))
                  st.2.2 hposB st.2.1
                  (h ⟨dyadicExp (gA x m0), hEA x m0⟩, h ⟨dyadicExp (gA x m1), hEA x m1⟩,
                    cc.1, cc.2, majorityBitOn v W f x m0, majorityBitOn v W f x m1)
                  eLast (gB y)
                  (fun mFull => if eLast (mFull (Fin.last r)) then majorityBitOn v W f x m1
                    else majorityBitOn v W f x m0) (f x y)).toReal
            else
              let m0 := Function.update st.2.1 (Fin.last r) (eLast.symm false)
              let m1 := Function.update st.2.1 (Fin.last r) (eLast.symm true)
              let hposA : Bool := decide (0 < probEq ρ
                (fun q => (q.1, msgLt q.2.2 (Fin.last r))) (x, msgLt st.1.1 (Fin.last r)))
              ∑ cc : Bool × Bool, (compPart2Coins (gB y) st.2.1 eLast cc).toReal *
                (compFinalBit (L₁ := L₁) (L₂ := L₂) h fb
                  (condMsgAlicePMF ρ (Fin.last r) x (msgLt st.1.1 (Fin.last r)))
                  st.1.2 hposA st.1.1
                  (h ⟨dyadicExp (gB y m0), hEB y m0⟩, h ⟨dyadicExp (gB y m1), hEB y m1⟩,
                    cc.1, cc.2, false, false)
                  eLast (gA x) (majorityBitOn v W f x) (f x y)).toReal := by
        intro h fb
        have hm := compTau_round_pred_marginal hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB
          hEA hEB h fb x y
        have hpmf : (p1Pub.bind fun p1 =>
            (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runBit
              (p1, h, fb) x y) =
            (part1Dist ρ C₀ C₁ δ₂ x y (r - 1)).bind fun st =>
              (if r % 2 = 0 then
                (compPart2Coins (gA x) st.1.1 eLast).map fun cc =>
                  let m0 := Function.update st.1.1 (Fin.last r) (eLast.symm false)
                  let m1 := Function.update st.1.1 (Fin.last r) (eLast.symm true)
                  (st, (h ⟨dyadicExp (gA x m0), hEA x m0⟩,
                    h ⟨dyadicExp (gA x m1), hEA x m1⟩,
                    cc.1, cc.2, majorityBitOn v W f x m0, majorityBitOn v W f x m1))
              else
                (compPart2Coins (gB y) st.2.1 eLast).map fun cc =>
                  let m0 := Function.update st.2.1 (Fin.last r) (eLast.symm false)
                  let m1 := Function.update st.2.1 (Fin.last r) (eLast.symm true)
                  (st, (h ⟨dyadicExp (gB y m0), hEB y m0⟩,
                    h ⟨dyadicExp (gB y m1), hEB y m1⟩,
                    cc.1, cc.2, false, false))).bind (finalKernel h fb x y) := by
          have hlhs : (p1Pub.bind fun p1 =>
              (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runBit
                (p1, h, fb) x y) =
              (p1Pub.bind fun p1 =>
                ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).runPrefix
                  (p1, h, fb) x y (r - 1) (by omega)).map
                  (compPairPay hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB (r - 1)
                    (by omega))).bind (finalKernel h fb x y) := by
            conv_rhs => rw [PMF.bind_bind]
            congr 1; funext p1; exact hrunBit p1 h fb x y
          rw [hlhs, hm, PMF.bind_bind]
        have hval := congrArg (fun q : PMF Bool => (q (f x y)).toReal) hpmf
        rw [Cslib.Probability.PMF.bind_apply_toReal,
          Cslib.Probability.PMF.bind_apply_toReal] at hval
        rw [hval]
        refine Finset.sum_congr rfl fun st _ => ?_
        congr 1
        by_cases hr0 : r % 2 = 0
        · simp only [hr0, ↓reduceIte, PMF.bind_map, Cslib.Probability.PMF.bind_apply_toReal,
            finalKernel]
          exact Finset.sum_congr rfl fun cc _ => rfl
        · simp only [hr0, ↓reduceIte, PMF.bind_map, Cslib.Probability.PMF.bind_apply_toReal,
            finalKernel]
          exact Finset.sum_congr rfl fun cc _ => rfl
      simp_rw [hp1]
      have hhalf : (1 / 2 : ℝ) = ∑ st, (part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal *
          ∑ h : compDom E → Fin R, (PMF.uniformOfFintype (compDom E → Fin R) h).toReal *
            (1 / 2) := by
        simp_rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      rw [hhalf, ← Finset.sum_add_distrib]
      have hswap_fb : ∀ h : compDom E → Fin R,
          (∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
            ∑ st, (part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal *
              if r % 2 = 0 then
                let m0 := Function.update st.1.1 (Fin.last r) (eLast.symm false)
                let m1 := Function.update st.1.1 (Fin.last r) (eLast.symm true)
                let hposB : Bool := decide (0 < probEq ρ
                  (fun q => (q.2.1, msgLt q.2.2 (Fin.last r))) (y, msgLt st.2.1 (Fin.last r)))
                ∑ cc : Bool × Bool, (compPart2Coins (gA x) st.1.1 eLast cc).toReal *
                  (compFinalBit (L₁ := L₁) (L₂ := L₂) h fb
                    (condMsgBobPMF ρ (Fin.last r) y (msgLt st.2.1 (Fin.last r)))
                    st.2.2 hposB st.2.1
                    (h ⟨dyadicExp (gA x m0), hEA x m0⟩, h ⟨dyadicExp (gA x m1), hEA x m1⟩,
                      cc.1, cc.2, majorityBitOn v W f x m0, majorityBitOn v W f x m1)
                    eLast (gB y)
                    (fun mFull => if eLast (mFull (Fin.last r)) then majorityBitOn v W f x m1
                      else majorityBitOn v W f x m0) (f x y)).toReal
              else
                let m0 := Function.update st.2.1 (Fin.last r) (eLast.symm false)
                let m1 := Function.update st.2.1 (Fin.last r) (eLast.symm true)
                let hposA : Bool := decide (0 < probEq ρ
                  (fun q => (q.1, msgLt q.2.2 (Fin.last r))) (x, msgLt st.1.1 (Fin.last r)))
                ∑ cc : Bool × Bool, (compPart2Coins (gB y) st.2.1 eLast cc).toReal *
                  (compFinalBit (L₁ := L₁) (L₂ := L₂) h fb
                    (condMsgAlicePMF ρ (Fin.last r) x (msgLt st.1.1 (Fin.last r)))
                    st.1.2 hposA st.1.1
                    (h ⟨dyadicExp (gB y m0), hEB y m0⟩, h ⟨dyadicExp (gB y m1), hEB y m1⟩,
                      cc.1, cc.2, false, false)
                    eLast (gA x) (majorityBitOn v W f x) (f x y)).toReal) =
          ∑ st, (part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal *
            (1 / 2 +
              if r % 2 = 0 then
                let hposB : Bool := decide (0 < probEq ρ
                  (fun q => (q.2.1, msgLt q.2.2 (Fin.last r))) (y, msgLt st.2.1 (Fin.last r)))
                let m0 := Function.update st.1.1 (Fin.last r) (eLast.symm false)
                let m1 := Function.update st.1.1 (Fin.last r) (eLast.symm true)
                ∑ m_r : Msg (Fin.last r),
                  (condMsgBobPMF ρ (Fin.last r) y (msgLt st.2.1 (Fin.last r)) m_r).toReal *
                  let mFullA := Function.update st.1.1 (Fin.last r) m_r
                  let mFullB := Function.update st.2.1 (Fin.last r) m_r
                  let outB := if eLast m_r then majorityBitOn v W f x m1
                    else majorityBitOn v W f x m0
                  match uniqueHashMatch L₁ L₂ h (dyadicExp (gB y mFullB))
                      (h ⟨dyadicExp (gA x mFullA), hEA x mFullA⟩) with
                  | some e' =>
                    if st.2.2 && hposB then
                      senderPart2Prob (gA x mFullA) * recvPart2Prob L₂ (gB y mFullB) e' *
                        ((if outB = f x y then (1 : ℝ) else 0) - 1 / 2)
                    else 0
                  | none => 0
              else
                let hposA : Bool := decide (0 < probEq ρ
                  (fun q => (q.1, msgLt q.2.2 (Fin.last r))) (x, msgLt st.1.1 (Fin.last r)))
                ∑ m_r : Msg (Fin.last r),
                  (condMsgAlicePMF ρ (Fin.last r) x (msgLt st.1.1 (Fin.last r)) m_r).toReal *
                  let mFullB := Function.update st.2.1 (Fin.last r) m_r
                  let mFullA := Function.update st.1.1 (Fin.last r) m_r
                  match uniqueHashMatch L₁ L₂ h (dyadicExp (gA x mFullA))
                      (h ⟨dyadicExp (gB y mFullB), hEB y mFullB⟩) with
                  | some e' =>
                    if st.1.2 && hposA then
                      senderPart2Prob (gB y mFullB) * recvPart2Prob L₂ (gA x mFullA) e' *
                        ((if majorityBitOn v W f x mFullA = f x y then (1 : ℝ) else 0) - 1 / 2)
                    else 0
                  | none => 0) := by
        intro h
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun st _ => ?_
        have hpull : ∀ g : Bool → ℝ, (∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
            ((part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal * g fb)) =
            (part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal *
              ∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal * g fb := fun g => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hpull]; congr 1
        by_cases hr0 : r % 2 = 0
        · simp only [hr0, ↓reduceIte]
          have hc := compFinalBit_avg_fb_coins (L₁ := L₁) (L₂ := L₂) h (f x y)
            (condMsgBobPMF ρ (Fin.last r) y (msgLt st.2.1 (Fin.last r))) st.2.2
            (decide (0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 (Fin.last r)))
              (y, msgLt st.2.1 (Fin.last r))))
            st.1.1 st.2.1 eLast (gA x) (gB y) (hEA x)
            (majorityBitOn v W f x (Function.update st.1.1 (Fin.last r) (eLast.symm false)))
            (majorityBitOn v W f x (Function.update st.1.1 (Fin.last r) (eLast.symm true)))
            (fun mFull => if eLast (mFull (Fin.last r)) then
              majorityBitOn v W f x (Function.update st.1.1 (Fin.last r) (eLast.symm true))
              else majorityBitOn v W f x (Function.update st.1.1 (Fin.last r) (eLast.symm false)))
          dsimp only at hc ⊢
          simp only [Function.update_self] at hc
          convert hc using 2
          split <;> rfl
        · simp only [hr0, ↓reduceIte]
          exact compFinalBit_avg_fb_coins (L₁ := L₁) (L₂ := L₂) h (f x y)
            (condMsgAlicePMF ρ (Fin.last r) x (msgLt st.1.1 (Fin.last r))) st.1.2
            (decide (0 < probEq ρ (fun q => (q.1, msgLt q.2.2 (Fin.last r)))
              (x, msgLt st.1.1 (Fin.last r))))
            st.2.1 st.1.1 eLast (gB y) (gA x) (hEB y) false false
            (majorityBitOn v W f x)
      have hlhs_swap :
          (∑ h : compDom E → Fin R, (PMF.uniformOfFintype (compDom E → Fin R) h).toReal *
            ∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
              ∑ st, (part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal *
                if r % 2 = 0 then
                  let m0 := Function.update st.1.1 (Fin.last r) (eLast.symm false)
                  let m1 := Function.update st.1.1 (Fin.last r) (eLast.symm true)
                  let hposB : Bool := decide (0 < probEq ρ
                    (fun q => (q.2.1, msgLt q.2.2 (Fin.last r))) (y, msgLt st.2.1 (Fin.last r)))
                  ∑ cc : Bool × Bool, (compPart2Coins (gA x) st.1.1 eLast cc).toReal *
                    (compFinalBit (L₁ := L₁) (L₂ := L₂) h fb
                      (condMsgBobPMF ρ (Fin.last r) y (msgLt st.2.1 (Fin.last r)))
                      st.2.2 hposB st.2.1
                      (h ⟨dyadicExp (gA x m0), hEA x m0⟩, h ⟨dyadicExp (gA x m1), hEA x m1⟩,
                        cc.1, cc.2, majorityBitOn v W f x m0, majorityBitOn v W f x m1)
                      eLast (gB y)
                      (fun mFull => if eLast (mFull (Fin.last r)) then majorityBitOn v W f x m1
                        else majorityBitOn v W f x m0) (f x y)).toReal
                else
                  let m0 := Function.update st.2.1 (Fin.last r) (eLast.symm false)
                  let m1 := Function.update st.2.1 (Fin.last r) (eLast.symm true)
                  let hposA : Bool := decide (0 < probEq ρ
                    (fun q => (q.1, msgLt q.2.2 (Fin.last r))) (x, msgLt st.1.1 (Fin.last r)))
                  ∑ cc : Bool × Bool, (compPart2Coins (gB y) st.2.1 eLast cc).toReal *
                    (compFinalBit (L₁ := L₁) (L₂ := L₂) h fb
                      (condMsgAlicePMF ρ (Fin.last r) x (msgLt st.1.1 (Fin.last r)))
                      st.1.2 hposA st.1.1
                      (h ⟨dyadicExp (gB y m0), hEB y m0⟩, h ⟨dyadicExp (gB y m1), hEB y m1⟩,
                        cc.1, cc.2, false, false)
                      eLast (gA x) (majorityBitOn v W f x) (f x y)).toReal) =
          ∑ h : compDom E → Fin R, ∑ st,
            (PMF.uniformOfFintype (compDom E → Fin R) h).toReal *
            ((part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal *
              (1 / 2 +
                if r % 2 = 0 then
                  let hposB : Bool := decide (0 < probEq ρ
                    (fun q => (q.2.1, msgLt q.2.2 (Fin.last r))) (y, msgLt st.2.1 (Fin.last r)))
                  let m0 := Function.update st.1.1 (Fin.last r) (eLast.symm false)
                  let m1 := Function.update st.1.1 (Fin.last r) (eLast.symm true)
                  ∑ m_r : Msg (Fin.last r),
                    (condMsgBobPMF ρ (Fin.last r) y (msgLt st.2.1 (Fin.last r)) m_r).toReal *
                    let mFullA := Function.update st.1.1 (Fin.last r) m_r
                    let mFullB := Function.update st.2.1 (Fin.last r) m_r
                    let outB := if eLast m_r then majorityBitOn v W f x m1
                      else majorityBitOn v W f x m0
                    match uniqueHashMatch L₁ L₂ h (dyadicExp (gB y mFullB))
                        (h ⟨dyadicExp (gA x mFullA), hEA x mFullA⟩) with
                    | some e' =>
                      if st.2.2 && hposB then
                        senderPart2Prob (gA x mFullA) * recvPart2Prob L₂ (gB y mFullB) e' *
                          ((if outB = f x y then (1 : ℝ) else 0) - 1 / 2)
                      else 0
                    | none => 0
                else
                  let hposA : Bool := decide (0 < probEq ρ
                    (fun q => (q.1, msgLt q.2.2 (Fin.last r))) (x, msgLt st.1.1 (Fin.last r)))
                  ∑ m_r : Msg (Fin.last r),
                    (condMsgAlicePMF ρ (Fin.last r) x (msgLt st.1.1 (Fin.last r)) m_r).toReal *
                    let mFullB := Function.update st.2.1 (Fin.last r) m_r
                    let mFullA := Function.update st.1.1 (Fin.last r) m_r
                    match uniqueHashMatch L₁ L₂ h (dyadicExp (gA x mFullA))
                        (h ⟨dyadicExp (gB y mFullB), hEB y mFullB⟩) with
                    | some e' =>
                      if st.1.2 && hposA then
                        senderPart2Prob (gB y mFullB) * recvPart2Prob L₂ (gA x mFullA) e' *
                          ((if majorityBitOn v W f x mFullA = f x y then (1 : ℝ) else 0) - 1 / 2)
                      else 0
                    | none => 0)) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [hswap_fb h, Finset.mul_sum]
      rw [hlhs_swap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun st _ => ?_
      dsimp only [valSt]
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [havg_eq]
    have hval_ge_neg_half : ∀ st, -(1 / 2 : ℝ) ≤ valSt st := by
      intro st
      dsimp only [valSt]
      have h1 : -(1 / 2 : ℝ) = ∑ h : compDom E → Fin R,
          (PMF.uniformOfFintype (compDom E → Fin R) h).toReal * (-(1 / 2)) := by
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      rw [h1]
      refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hr0 : r % 2 = 0
      · rw [ite_eq_left hr0]
        have hm1 : -(1 / 2 : ℝ) = ∑ m_r : Msg (Fin.last r),
            (condMsgBobPMF ρ (Fin.last r) y (msgLt st.2.1 (Fin.last r)) m_r).toReal *
              (-(1 / 2)) := by
          rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        rw [hm1]
        refine Finset.sum_le_sum fun m_r _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split
        · rename_i e' _
          by_cases hok : (st.2.2 && decide (0 < probEq ρ
              (fun q => (q.2.1, msgLt q.2.2 (Fin.last r))) (y, msgLt st.2.1 (Fin.last r)))) = true
          · rw [ite_eq_left hok]
            have hp0 := senderPart2Prob_nonneg (gA x (Function.update st.1.1 (Fin.last r) m_r))
            have hp1 := senderPart2Prob_le_one (gA x (Function.update st.1.1 (Fin.last r) m_r))
            have hq0 :=
              recvPart2Prob_nonneg L₂ (gB y (Function.update st.2.1 (Fin.last r) m_r)) e'
            have hq1 :=
              recvPart2Prob_le_one L₂ (gB y (Function.update st.2.1 (Fin.last r) m_r)) e'
            have hpq0 : 0 ≤ senderPart2Prob (gA x (Function.update st.1.1 (Fin.last r) m_r)) *
                recvPart2Prob L₂ (gB y (Function.update st.2.1 (Fin.last r) m_r)) e' :=
              mul_nonneg hp0 hq0
            have hpq1 : senderPart2Prob (gA x (Function.update st.1.1 (Fin.last r) m_r)) *
                recvPart2Prob L₂ (gB y (Function.update st.2.1 (Fin.last r) m_r)) e' ≤ 1 :=
              (mul_le_of_le_one_left hq0 hp1).trans hq1
            by_cases heq : (if eLast m_r = true then
                majorityBitOn v W f x (Function.update st.1.1 (Fin.last r) (eLast.symm true))
              else majorityBitOn v W f x (Function.update st.1.1 (Fin.last r) (eLast.symm false))) =
                f x y
            · rw [ite_eq_left heq]; linarith
            · rw [ite_eq_right heq]; linarith
          · rw [ite_eq_right hok]; norm_num
        · norm_num
      · rw [ite_eq_right hr0]
        have hm1 : -(1 / 2 : ℝ) = ∑ m_r : Msg (Fin.last r),
            (condMsgAlicePMF ρ (Fin.last r) x (msgLt st.1.1 (Fin.last r)) m_r).toReal *
              (-(1 / 2)) := by
          rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        rw [hm1]
        refine Finset.sum_le_sum fun m_r _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split
        · rename_i e' _
          by_cases hok : (st.1.2 && decide (0 < probEq ρ
              (fun q => (q.1, msgLt q.2.2 (Fin.last r))) (x, msgLt st.1.1 (Fin.last r)))) = true
          · rw [ite_eq_left hok]
            have hp0 := senderPart2Prob_nonneg (gB y (Function.update st.2.1 (Fin.last r) m_r))
            have hp1 := senderPart2Prob_le_one (gB y (Function.update st.2.1 (Fin.last r) m_r))
            have hq0 :=
              recvPart2Prob_nonneg L₂ (gA x (Function.update st.1.1 (Fin.last r) m_r)) e'
            have hq1 :=
              recvPart2Prob_le_one L₂ (gA x (Function.update st.1.1 (Fin.last r) m_r)) e'
            have hpq0 : 0 ≤ senderPart2Prob (gB y (Function.update st.2.1 (Fin.last r) m_r)) *
                recvPart2Prob L₂ (gA x (Function.update st.1.1 (Fin.last r) m_r)) e' :=
              mul_nonneg hp0 hq0
            have hpq1 : senderPart2Prob (gB y (Function.update st.2.1 (Fin.last r) m_r)) *
                recvPart2Prob L₂ (gA x (Function.update st.1.1 (Fin.last r) m_r)) e' ≤ 1 :=
              (mul_le_of_le_one_left hq0 hp1).trans hq1
            by_cases heq : majorityBitOn v W f x (Function.update st.1.1 (Fin.last r) m_r) = f x y
            · rw [ite_eq_left heq]; linarith
            · rw [ite_eq_right heq]; linarith
          · rw [ite_eq_right hok]; norm_num
        · norm_num
    have hval_zero_of_not_ok : ∀ st ∈ (part1Dist ρ C₀ C₁ δ₂ x y (r - 1)).support,
        ¬ (st.1.2 = true ∧ st.2.2 = true) → valSt st = 0 := by
      intro st hst hnot
      have hrecv_false : (if r % 2 = 0 then st.2.2 else st.1.2) = false := by
        cases hrb : (if r % 2 = 0 then st.2.2 else st.1.2)
        · rfl
        · exact absurd (part1Dist_recv_ok_imp_both hr ρ C₀ C₁ δ₂ x y hst hrb) hnot
      dsimp only [valSt]
      refine Finset.sum_eq_zero fun h _ => ?_
      by_cases hr0 : r % 2 = 0
      · rw [ite_eq_left hr0] at hrecv_false ⊢
        rw [Finset.sum_eq_zero fun m_r _ => by split <;> simp [hrecv_false], mul_zero]
      · rw [ite_eq_right hr0] at hrecv_false ⊢
        rw [Finset.sum_eq_zero fun m_r _ => by split <;> simp [hrecv_false], mul_zero]
    have hval_agree : ∀ st, st.1.2 = true → st.2.2 = true →
        agreesUpTo st.1.1 st.2.1 (r - 1) →
        valSt st = ∑ m_r : Msg (Fin.last r),
          let mFull := Function.update st.1.1 (Fin.last r) m_r
          facLast x y mFull *
            (if r % 2 = 0 then
              part2AcceptProb (R := R) L₁ L₂ (gA x mFull) (gB y mFull) (hEA x mFull)
             else part2AcceptProb (R := R) L₁ L₂ (gB y mFull) (gA x mFull) (hEB y mFull)) *
            ((if majorityBitOn v W f x mFull = f x y then (1 : ℝ) else 0) - 1 / 2) := by
      intro st hokA hokB hag
      have hupd_eq : ∀ m_r : Msg (Fin.last r),
          Function.update st.2.1 (Fin.last r) m_r = Function.update st.1.1 (Fin.last r) m_r := by
        intro m_r; funext j
        by_cases hj : j = Fin.last r
        · subst hj; simp
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
          exact (hag j (by
            have := j.isLt; have : j.val ≠ r := fun h => hj (Fin.ext h); omega)).symm
      have hlt_eq : ∀ m_r : Msg (Fin.last r),
          msgLt st.2.1 (Fin.last r) =
            msgLt (Function.update st.1.1 (Fin.last r) m_r) (Fin.last r) ∧
          msgLt st.1.1 (Fin.last r) =
            msgLt (Function.update st.1.1 (Fin.last r) m_r) (Fin.last r) := by
        intro m_r
        constructor
        · funext ⟨j, hj⟩
          have hne : j ≠ Fin.last r := ne_of_lt hj
          rw [msgLt_apply, msgLt_apply, Function.update_of_ne hne]
          exact (hag j (by dsimp [Fin.last] at hj; omega)).symm
        · funext ⟨j, hj⟩
          have hne : j ≠ Fin.last r := ne_of_lt hj
          rw [msgLt_apply, msgLt_apply, Function.update_of_ne hne]
      dsimp only [valSt]
      by_cases hr0 : r % 2 = 0
      · simp only [hr0, ↓reduceIte, hokB, Bool.true_and]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m_r _ => ?_
        have hout_eq : (if eLast m_r then
              majorityBitOn v W f x (Function.update st.1.1 (Fin.last r) (eLast.symm true))
            else majorityBitOn v W f x (Function.update st.1.1 (Fin.last r) (eLast.symm false))) =
            majorityBitOn v W f x (Function.update st.1.1 (Fin.last r) m_r) := by
          cases hb : eLast m_r
          · have hm : m_r = eLast.symm false := by rw [← hb, Equiv.symm_apply_apply]
            simp [hm]
          · have hm : m_r = eLast.symm true := by rw [← hb, Equiv.symm_apply_apply]
            simp [hm]
        simp_rw [hupd_eq m_r, hout_eq]
        have hltB := (hlt_eq m_r).1
        dsimp only [facLast]
        rw [ite_eq_left hr0, Function.update_self]
        by_cases hposB : 0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 (Fin.last r)))
            (y, msgLt st.2.1 (Fin.last r))
        · simp only [hposB, decide_true, ↓reduceIte]
          rw [condMsgBobPMF_apply_toReal ρ (Fin.last r) y (msgLt st.2.1 (Fin.last r)) hposB, hltB]
          rw [part2AcceptProb_eq]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun h _ => ?_
          cases uniqueHashMatch L₁ L₂ h
            (dyadicExp (gB y (Function.update st.1.1 (Fin.last r) m_r)))
            (h ⟨dyadicExp (gA x (Function.update st.1.1 (Fin.last r) m_r)),
              hEA x (Function.update st.1.1 (Fin.last r) m_r)⟩) <;> ring
        · have h0 : probEq ρ (fun q => (q.2.1, msgLt q.2.2 (Fin.last r)))
              (y, msgLt (Function.update st.1.1 (Fin.last r) m_r) (Fin.last r)) = 0 := by
            rw [← hltB]; exact le_antisymm (not_lt.mp hposB) (probEq_nonneg ..)
          rw [condProbEq_eq_div, h0, div_zero, zero_mul, zero_mul]
          exact Finset.sum_eq_zero fun h _ => by split <;> simp [hposB]
      · simp only [hr0, ↓reduceIte, hokA, Bool.true_and]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m_r _ => ?_
        simp_rw [hupd_eq m_r]
        have hltA := (hlt_eq m_r).2
        dsimp only [facLast]
        rw [ite_eq_right hr0, Function.update_self]
        by_cases hposA : 0 < probEq ρ (fun q => (q.1, msgLt q.2.2 (Fin.last r)))
            (x, msgLt st.1.1 (Fin.last r))
        · simp only [hposA, decide_true, ↓reduceIte]
          rw [condMsgAlicePMF_apply_toReal ρ (Fin.last r) x
            (msgLt st.1.1 (Fin.last r)) hposA, hltA]
          rw [part2AcceptProb_eq]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun h _ => ?_
          cases uniqueHashMatch L₁ L₂ h
            (dyadicExp (gA x (Function.update st.1.1 (Fin.last r) m_r)))
            (h ⟨dyadicExp (gB y (Function.update st.1.1 (Fin.last r) m_r)),
              hEB y (Function.update st.1.1 (Fin.last r) m_r)⟩) <;> ring
        · have h0 : probEq ρ (fun q => (q.1, msgLt q.2.2 (Fin.last r)))
              (x, msgLt (Function.update st.1.1 (Fin.last r) m_r) (Fin.last r)) = 0 := by
            rw [← hltA]; exact le_antisymm (not_lt.mp hposA) (probEq_nonneg ..)
          rw [condProbEq_eq_div, h0, div_zero, zero_mul, zero_mul]
          exact Finset.sum_eq_zero fun h _ => by split <;> simp [hposA]
    have hagree_group :
        (∑ st, if st.1.2 = true ∧ st.2.2 = true ∧ agreesUpTo st.1.1 st.2.1 (r - 1) then
            (part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal * valSt st else 0) =
        ∑ m : Transcript r Msg,
          evProb (part1Dist ρ C₀ C₁ δ₂ x y (r - 1))
            {s | s.1.2 = true ∧ s.2.2 = true ∧ agreesUpTo s.1.1 m (r - 1) ∧
              agreesUpTo s.2.1 m (r - 1)} *
            facLast x y m *
            (if r % 2 = 0 then part2AcceptProb (R := R) L₁ L₂ (gA x m) (gB y m) (hEA x m)
             else part2AcceptProb (R := R) L₁ L₂ (gB y m) (gA x m) (hEB y m)) *
            ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2) := by
      have hterm : ∀ m : Transcript r Msg,
          evProb (part1Dist ρ C₀ C₁ δ₂ x y (r - 1))
            {s | s.1.2 = true ∧ s.2.2 = true ∧ agreesUpTo s.1.1 m (r - 1) ∧
              agreesUpTo s.2.1 m (r - 1)} *
            facLast x y m *
            (if r % 2 = 0 then part2AcceptProb (R := R) L₁ L₂ (gA x m) (gB y m) (hEA x m)
             else part2AcceptProb (R := R) L₁ L₂ (gB y m) (gA x m) (hEB y m)) *
            ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2) =
          ∑ st, if st.1.2 = true ∧ st.2.2 = true ∧ agreesUpTo st.1.1 m (r - 1) ∧
              agreesUpTo st.2.1 m (r - 1) then
            (part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal *
              (facLast x y m *
                (if r % 2 = 0 then part2AcceptProb (R := R) L₁ L₂ (gA x m) (gB y m) (hEA x m)
                 else part2AcceptProb (R := R) L₁ L₂ (gB y m) (gA x m) (hEB y m)) *
                ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)) else 0 := by
        intro m
        rw [evProb_eq_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun st _ => ?_
        simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun st _ => ?_
      by_cases hst : st.1.2 = true ∧ st.2.2 = true ∧ agreesUpTo st.1.1 st.2.1 (r - 1)
      · rw [ite_eq_left hst, hval_agree st hst.1 hst.2.1 hst.2.2, Finset.mul_sum]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun m_r _ => Function.update st.1.1 (Fin.last r) m_r) ?_ ?_ ?_ ?_
        · intro m_r _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst.1, hst.2.1, fun j hj => ?_,
            fun j hj => ?_⟩
          · have hne : j ≠ Fin.last r := fun hEq => by subst hEq; dsimp [Fin.last] at hj; omega
            rw [Function.update_of_ne hne]
          · have hne : j ≠ Fin.last r := fun hEq => by subst hEq; dsimp [Fin.last] at hj; omega
            rw [Function.update_of_ne hne]; exact (hst.2.2 j hj).symm
        · intro m1 _ m2 _ hEq
          have := congrFun hEq (Fin.last r); simpa using this
        · intro m hm
          rcases (Finset.mem_filter.mp hm).2 with ⟨_, _, hag1, _⟩
          refine ⟨m (Fin.last r), Finset.mem_univ _, ?_⟩
          funext j
          by_cases hj : j = Fin.last r
          · subst hj; simp
          · rw [Function.update_of_ne hj]
            exact hag1 j (by have := j.isLt; have : j.val ≠ r := fun h => hj (Fin.ext h); omega)
        · intro _ _; rfl
      · rw [ite_eq_right hst]
        refine (Finset.sum_eq_zero fun m _ => ?_).symm
        rw [ite_eq_right]
        rintro ⟨h1, h2, ha1, ha2⟩
        exact hst ⟨h1, h2, fun j hj => (ha1 j hj).trans (ha2 j hj).symm⟩
    have hdisagree_ge :
        -(1 / 2 : ℝ) * ((r - 1 : ℕ) : ℝ) * δ₂ ≤
          ∑ st, if st.1.2 = true ∧ st.2.2 = true ∧ ¬ agreesUpTo st.1.1 st.2.1 (r - 1) then
            (part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal * valSt st else 0 := by
      have hdis := part1Dist_disagree_le ρ hC₀ hC₁ hδ₂0 hδ₂1 x y (r - 1) (Nat.sub_le r 1)
      calc
        -(1 / 2 : ℝ) * ((r - 1 : ℕ) : ℝ) * δ₂
          ≤ -(1 / 2 : ℝ) * evProb (part1Dist ρ C₀ C₁ δ₂ x y (r - 1))
              {s | s.1.2 = true ∧ s.2.2 = true ∧ ¬ agreesUpTo s.1.1 s.2.1 (r - 1)} := by
              nlinarith [hdis]
        _ = ∑ st, if st.1.2 = true ∧ st.2.2 = true ∧ ¬ agreesUpTo st.1.1 st.2.1 (r - 1) then
              (part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal * (-(1 / 2)) else 0 := by
              rw [evProb_eq_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun st _ => ?_
              simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
        _ ≤ _ := Finset.sum_le_sum fun st _ => by
              split_ifs
              · exact mul_le_mul_of_nonneg_left (hval_ge_neg_half st) ENNReal.toReal_nonneg
              · exact le_rfl
    have hsum_split : (∑ st, (part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal * valSt st) =
        (∑ st, if st.1.2 = true ∧ st.2.2 = true ∧ agreesUpTo st.1.1 st.2.1 (r - 1) then
            (part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal * valSt st else 0) +
        (∑ st, if st.1.2 = true ∧ st.2.2 = true ∧ ¬ agreesUpTo st.1.1 st.2.1 (r - 1) then
            (part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal * valSt st else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun st _ => ?_
      by_cases hok : st.1.2 = true ∧ st.2.2 = true
      · by_cases hag : agreesUpTo st.1.1 st.2.1 (r - 1) <;> simp [hok.1, hok.2, hag]
      · by_cases hsupp : st ∈ (part1Dist ρ C₀ C₁ δ₂ x y (r - 1)).support
        · rw [hval_zero_of_not_ok st hsupp hok, mul_zero]
          have h1 : ¬ (st.1.2 = true ∧ st.2.2 = true ∧ agreesUpTo st.1.1 st.2.1 (r - 1)) :=
            fun h => hok ⟨h.1, h.2.1⟩
          have h2 : ¬ (st.1.2 = true ∧ st.2.2 = true ∧ ¬ agreesUpTo st.1.1 st.2.1 (r - 1)) :=
            fun h => hok ⟨h.1, h.2.1⟩
          simp [h1, h2]
        · have h0 : (part1Dist ρ C₀ C₁ δ₂ x y (r - 1) st).toReal = 0 := by
            rw [(PMF.apply_eq_zero_iff _ st).mpr hsupp]; simp
          simp [h0]
    rw [hsum_split, hagree_group]
    linarith [hdisagree_ge]
  rw [hsuc_xy]
  have hsum_mu : ∑ x : X, ∑ y : Y, (μ (x, y)).toReal = 1 := by
    rw [← Fintype.sum_prod_type (fun p : X × Y => (μ p).toReal)]
    exact Cslib.Probability.PMF.sum_toReal μ
  have hsum_const : ∀ c : ℝ, ∑ x : X, ∑ y : Y, (μ (x, y)).toReal * c = c := fun c => by
    simp_rw [← Finset.sum_mul, hsum_mu, one_mul]
  calc
    1 / 2 + (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
          qAcc x y m * ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)) -
        (1 / 2) * ((r - 1 : ℕ) : ℝ) * δ₂
      = ∑ x : X, ∑ y : Y, (μ (x, y)).toReal *
          (1 / 2 +
            (∑ m : Transcript r Msg,
              evProb (part1Dist ρ C₀ C₁ δ₂ x y (r - 1))
                {s | s.1.2 = true ∧ s.2.2 = true ∧ agreesUpTo s.1.1 m (r - 1) ∧
                  agreesUpTo s.2.1 m (r - 1)} *
                facLast x y m *
                (if r % 2 = 0 then part2AcceptProb (R := R) L₁ L₂ (gA x m) (gB y m) (hEA x m)
                 else part2AcceptProb (R := R) L₁ L₂ (gB y m) (gA x m) (hEB y m)) *
                ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)) -
            (1 / 2) * ((r - 1 : ℕ) : ℝ) * δ₂) := by
          have hdist : ∀ x y,
              (μ (x, y)).toReal *
                (1 / 2 +
                  (∑ m : Transcript r Msg,
                    evProb (part1Dist ρ C₀ C₁ δ₂ x y (r - 1))
                      {s | s.1.2 = true ∧ s.2.2 = true ∧ agreesUpTo s.1.1 m (r - 1) ∧
                        agreesUpTo s.2.1 m (r - 1)} *
                      facLast x y m *
                      (if r % 2 = 0 then
                        part2AcceptProb (R := R) L₁ L₂ (gA x m) (gB y m) (hEA x m)
                       else part2AcceptProb (R := R) L₁ L₂ (gB y m) (gA x m) (hEB y m)) *
                      ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)) -
                  (1 / 2) * ((r - 1 : ℕ) : ℝ) * δ₂) =
                ((μ (x, y)).toReal * (1 / 2) +
                  ∑ m : Transcript r Msg,
                    qAcc x y m *
                      ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)) -
                (μ (x, y)).toReal * ((1 / 2) * ((r - 1 : ℕ) : ℝ) * δ₂) := by
            intro x y
            rw [mul_sub, mul_add, Finset.mul_sum]
            congr 1; congr 1
            refine Finset.sum_congr rfl fun m _ => by dsimp only [qAcc]; ring
          simp_rw [hdist, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_const]
    _ ≤ _ := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hinner_ge x y) ENNReal.toReal_nonneg

end CompAnalysis

end Papers.arxiv_2208_11152
