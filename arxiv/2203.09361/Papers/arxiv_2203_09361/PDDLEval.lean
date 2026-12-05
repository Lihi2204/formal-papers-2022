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

public import Papers.arxiv_2203_09361.PDDLEvalBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Bit-Level Stack Evaluator for `FOFormula.evalCW`

This module defines the bounded-step stack evaluator `evalFOStack` for closed-world first-order
formula evaluation (`FOFormula.evalCW`), proves exact semantic agreement `evalFOStack_iff_evalCW`
whenever the step budget exceeds `foSteps D.length φ`, and proves polynomial-time computability
`computableInPolyTime_evalFOStack` in the unary step budget `T`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Stack Frames and Transition Function -/

/-- Stack frame for evaluating a serialized `FOFormula`:
`((tag, formulaBits), (env, (varBits, remDom)))` where `tag` is:
`0 = eval`, `1 = notK`, `2 = andK`, `3 = orK`, `4 = exK`, `5 = allK`. -/
abbrev FOFrame := (ℕ × List Bool) × (FOEnvBits × (List Bool × List (List Bool)))

/-- Encoding of `FOFrame`. -/
@[expose]
def encFOFrame : FOFrame ↪ List Bool :=
  encPair (encPair encUnary encBits)
    (encPair (encList (encPair encBits encBits)) (encPair encBits (encList encBits)))

/-- Encoding of `Option Bool × List FOFrame`. -/
@[expose]
def encFOState : (Option Bool × List FOFrame) ↪ List Bool :=
  encPair (encOption encBool) (encList encFOFrame)

/-- One step of the bit-level stack evaluator for `FOFormula`. -/
@[expose]
def foStep (par : List (List Bool) × List (List Bool))
    (st : Option Bool × List FOFrame) : Option Bool × List FOFrame :=
  let D := par.1
  let M := par.2
  match st.1, st.2 with
  | none, [] => (some false, [])
  | none, ((tag, fb), (env, (_, _))) :: rest =>
    if tag == 0 then
      let hd4 := fb.take 4
      let body := fb.drop 4
      if hd4 == [false, false, false, false] then (some true, rest)
      else if hd4 == [false, false, false, true] then (some false, rest)
      else if hd4 == [false, false, true, false] then
        (some (M.contains (evalAtomBits env body)), rest)
      else if hd4 == [false, false, true, true] then
        (some (evalTermBits env (unframe body) == evalTermBits env (dropFrame body)), rest)
      else if hd4 == [false, true, false, false] then
        (none, ((0, body), (env, ([], []))) :: ((1, []), ([], ([], []))) :: rest)
      else if hd4 == [false, true, false, true] then
        (none, ((0, unframe body), (env, ([], []))) ::
               ((2, dropFrame body), (env, ([], []))) :: rest)
      else if hd4 == [false, true, true, false] then
        (none, ((0, unframe body), (env, ([], []))) ::
               ((3, dropFrame body), (env, ([], []))) :: rest)
      else if hd4 == [false, true, true, true] then
        match D with
        | [] => (some false, rest)
        | o :: os =>
          (none, ((0, dropFrame body), ((unframe body, o) :: env, ([], []))) ::
                 ((4, dropFrame body), (env, (unframe body, os))) :: rest)
      else if hd4 == [true, false, false, false] then
        match D with
        | [] => (some true, rest)
        | o :: os =>
          (none, ((0, dropFrame body), ((unframe body, o) :: env, ([], []))) ::
                 ((5, dropFrame body), (env, (unframe body, os))) :: rest)
      else (some false, rest)
    else (some false, rest)
  | some b, [] => (some b, [])
  | some b, ((tag, fb), (env, (vb, rem))) :: rest =>
    if tag == 1 then (some (!b), rest)
    else if tag == 2 then
      if b then (none, ((0, fb), (env, ([], []))) :: rest) else (some false, rest)
    else if tag == 3 then
      if b then (some true, rest) else (none, ((0, fb), (env, ([], []))) :: rest)
    else if tag == 4 then
      if b then (some true, rest)
      else match rem with
        | [] => (some false, rest)
        | o :: os =>
          (none, ((0, fb), ((vb, o) :: env, ([], []))) ::
                 ((4, fb), (env, (vb, os))) :: rest)
    else if tag == 5 then
      if !b then (some false, rest)
      else match rem with
        | [] => (some true, rest)
        | o :: os =>
          (none, ((0, fb), ((vb, o) :: env, ([], []))) ::
                 ((5, fb), (env, (vb, os))) :: rest)
    else (some b, rest)

/-- Run the `FOFormula` stack evaluator for `T` steps. -/
@[expose]
def evalFOStack (D : List ℕ) (M : List GroundAtom) (env : List (ℕ × ℕ))
    (φ : FOFormula) (T : ℕ) : Bool :=
  let init : Option Bool × List FOFrame :=
    (none, [((0, encFOFormula φ), (encodeEnvBits env, ([], [])))])
  ((foStep (D.map encNat, M.map encGroundAtom))^[T] init).1.getD false

/-- Boolean closed-world evaluation of `FOFormula` over finite lists `D` and `M`. -/
@[expose]
def evalFOBool (D : List ℕ) (M : List GroundAtom) : List (ℕ × ℕ) → FOFormula → Bool
  | _, .top => true
  | _, .bot => false
  | env, .atom a => M.contains (a.ground (envLookup env))
  | env, .eq t₁ t₂ => t₁.eval (envLookup env) == t₂.eval (envLookup env)
  | env, .not φ => !evalFOBool D M env φ
  | env, .and φ ψ => evalFOBool D M env φ && evalFOBool D M env ψ
  | env, .or φ ψ => evalFOBool D M env φ || evalFOBool D M env ψ
  | env, .ex v φ => D.any fun o => evalFOBool D M ((v, o) :: env) φ
  | env, .all v φ => D.all fun o => evalFOBool D M ((v, o) :: env) φ

theorem evalFOBool_iff_evalCW (D : List ℕ) (M : List GroundAtom) (env : List (ℕ × ℕ))
    (φ : FOFormula) :
    evalFOBool D M env φ = true ↔ φ.evalCW D.toFinset { a | a ∈ M } (envLookup env) := by
  induction φ generalizing env with
  | top => simp [evalFOBool, FOFormula.evalCW_eq1]
  | bot => simp [evalFOBool, FOFormula.evalCW_eq2]
  | atom a => simp [evalFOBool, FOFormula.evalCW_eq3]
  | eq t₁ t₂ => simp [evalFOBool, FOFormula.evalCW_eq4]
  | not φ ih =>
    simp only [evalFOBool, FOFormula.evalCW_eq5, Bool.not_eq_true']
    rw [← ih]
    cases evalFOBool D M env φ <;> decide
  | and φ ψ ih1 ih2 => simp [evalFOBool, FOFormula.evalCW_eq6, ih1, ih2]
  | or φ ψ ih1 ih2 => simp [evalFOBool, FOFormula.evalCW_eq7, ih1, ih2]
  | ex v φ ih =>
    simp only [evalFOBool, List.any_eq_true, FOFormula.evalCW_eq8, List.mem_toFinset]
    constructor
    · rintro ⟨o, ho, h⟩
      refine ⟨o, ho, ?_⟩
      have := (ih ((v, o) :: env)).mp h
      rwa [show envLookup ((v, o) :: env) = Function.update (envLookup env) v o from
        funext (envLookup_cons v o env)] at this
    · rintro ⟨o, ho, h⟩
      refine ⟨o, ho, (ih ((v, o) :: env)).mpr ?_⟩
      rwa [show envLookup ((v, o) :: env) = Function.update (envLookup env) v o from
        funext (envLookup_cons v o env)]
  | all v φ ih =>
    simp only [evalFOBool, List.all_eq_true, FOFormula.evalCW_eq9, List.mem_toFinset]
    constructor
    · intro h o ho
      have := (ih ((v, o) :: env)).mp (h o ho)
      rwa [show envLookup ((v, o) :: env) = Function.update (envLookup env) v o from
        funext (envLookup_cons v o env)] at this
    · intro h o ho
      apply (ih ((v, o) :: env)).mpr
      rw [show envLookup ((v, o) :: env) = Function.update (envLookup env) v o from
        funext (envLookup_cons v o env)]
      exact h o ho

/-- Exact step budget for `foStep` to evaluate `φ` over a domain of size `d`. -/
@[expose]
def foSteps (d : ℕ) : FOFormula → ℕ
  | .top | .bot | .atom _ | .eq _ _ => 1
  | .not φ => foSteps d φ + 2
  | .and φ ψ | .or φ ψ => foSteps d φ + foSteps d ψ + 2
  | .ex _ φ | .all _ φ => d * (foSteps d φ + 1) + 2

/-- Depth of an `FOFormula` (bounds stack growth during evaluation). -/
@[expose]
def foDepth : FOFormula → ℕ
  | .top | .bot | .atom _ | .eq _ _ => 1
  | .not φ => foDepth φ + 1
  | .and φ ψ | .or φ ψ => max (foDepth φ) (foDepth ψ) + 1
  | .ex _ φ | .all _ φ => foDepth φ + 1

theorem foDepth_le_foSize (φ : FOFormula) : foDepth φ ≤ foSize φ := by
  induction φ <;> simp [foDepth, foSize_eq1, foSize_eq2, foSize_eq3, foSize_eq4, foSize_eq5,
    foSize_eq6, foSize_eq7, foSize_eq8, foSize_eq9] <;> omega

theorem foSteps_le_pow (d : ℕ) (φ : FOFormula) :
    foSteps d φ ≤ (d + 2) ^ (2 * foSize φ) := by
  have hsq : (d + 2) ^ 2 = d * d + 4 * d + 4 := by ring
  induction φ with
  | top | bot | atom _ | eq _ _ =>
    simp only [foSteps, foSize_eq1, foSize_eq2, foSize_eq3, foSize_eq4]
    have h1 : 1 ≤ (d + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  | not φ ih =>
    simp only [foSteps, foSize_eq5]
    have hpow : (d + 2) ^ (2 * (foSize φ + 1)) = (d + 2) ^ (2 * foSize φ) * (d + 2) ^ 2 := by
      rw [show 2 * (foSize φ + 1) = 2 * foSize φ + 2 by omega, Nat.pow_add]
    have h2 : 4 ≤ (d + 2) ^ 2 := by nlinarith
    have hpos : 1 ≤ (d + 2) ^ (2 * foSize φ) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
    simp only [foSteps, foSize_eq6, foSize_eq7]
    have hpos1 : 1 ≤ (d + 2) ^ (2 * foSize φ) := Nat.one_le_pow _ _ (by omega)
    have hpos2 : 1 ≤ (d + 2) ^ (2 * foSize ψ) := Nat.one_le_pow _ _ (by omega)
    have hprod : (d + 2) ^ (2 * foSize φ) + (d + 2) ^ (2 * foSize ψ) + 2 ≤
        4 * ((d + 2) ^ (2 * foSize φ) * (d + 2) ^ (2 * foSize ψ)) := by nlinarith
    have h4 : 4 ≤ (d + 2) ^ 2 := by nlinarith
    have hpow : (d + 2) ^ (2 * (foSize φ + foSize ψ + 1)) =
        (d + 2) ^ 2 * ((d + 2) ^ (2 * foSize φ) * (d + 2) ^ (2 * foSize ψ)) := by
      rw [show 2 * (foSize φ + foSize ψ + 1) = 2 + (2 * foSize φ + 2 * foSize ψ) by omega,
        Nat.pow_add, Nat.pow_add]
    have hle : 4 * ((d + 2) ^ (2 * foSize φ) * (d + 2) ^ (2 * foSize ψ)) ≤
        (d + 2) ^ 2 * ((d + 2) ^ (2 * foSize φ) * (d + 2) ^ (2 * foSize ψ)) :=
      Nat.mul_le_mul_right _ h4
    omega
  | ex _ φ ih | all _ φ ih =>
    simp only [foSteps, foSize_eq8, foSize_eq9]
    have hpow : (d + 2) ^ (2 * (foSize φ + 1)) = (d + 2) ^ 2 * (d + 2) ^ (2 * foSize φ) := by
      rw [show 2 * (foSize φ + 1) = 2 + 2 * foSize φ by omega, Nat.pow_add]
    have hpos : 1 ≤ (d + 2) ^ (2 * foSize φ) := Nat.one_le_pow _ _ (by omega)
    have hmul : d * (foSteps d φ + 1) ≤ d * ((d + 2) ^ (2 * foSize φ) + 1) :=
      Nat.mul_le_mul_left d (by omega)
    nlinarith

/-! ### Semantic Correctness & Frame Size Bounds -/

private theorem contains_map_encGroundAtom (M : List GroundAtom) (a : GroundAtom) :
    (M.map encGroundAtom).contains (encGroundAtom a) = M.contains a := by
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨b, hb, h⟩; rwa [encGroundAtom.injective h] at hb
  · intro h; exact ⟨a, h, rfl⟩

private theorem foStep_done_iter (par : List (List Bool) × List (List Bool)) (b : Bool) (n : ℕ) :
    (foStep par)^[n] (some b, []) = (some b, []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simp only [foStep]
    exact ih

private def FrameBounded (B E R : ℕ) (f : FOFrame) : Prop :=
  f.1.1 ≤ 5 ∧
  f.1.2.length ≤ B ∧
  f.2.1.length ≤ E ∧
  (∀ kv ∈ f.2.1, kv.1.length ≤ B ∧ kv.2.length ≤ B) ∧
  f.2.2.1.length ≤ B ∧
  f.2.2.2.length ≤ R ∧
  (∀ x ∈ f.2.2.2, x.length ≤ B)

private theorem FrameBounded.mono {B B' E E' R R' : ℕ} {f : FOFrame}
    (hB : B ≤ B') (hE : E ≤ E') (hR : R ≤ R') (hf : FrameBounded B E R f) :
    FrameBounded B' E' R' f :=
  ⟨hf.1, le_trans hf.2.1 hB, le_trans hf.2.2.1 hE,
    fun kv hkv => ⟨le_trans (hf.2.2.2.1 kv hkv).1 hB, le_trans (hf.2.2.2.1 kv hkv).2 hB⟩,
    le_trans hf.2.2.2.2.1 hB, le_trans hf.2.2.2.2.2.1 hR,
    fun x hx => le_trans (hf.2.2.2.2.2.2 x hx) hB⟩

private theorem initFrame_bounded {B R : ℕ} (φ : FOFormula) (hφB : (encFOFormula φ).length ≤ B)
    (env : List (ℕ × ℕ)) (henvB : ∀ kv ∈ encodeEnvBits env, kv.1.length ≤ B ∧ kv.2.length ≤ B) :
    FrameBounded B (env.length + foDepth φ) R
      ((0, encFOFormula φ), (encodeEnvBits env, ([], []))) := by
  refine ⟨(by decide : 0 ≤ 5), hφB, ?_, henvB, by simp, by simp, by simp⟩
  simp [encodeEnvBits_def]

private theorem encFOFrame_length_le {B E R : ℕ} {f : FOFrame} (hf : FrameBounded B E R f) :
    (encFOFrame f).length ≤ 25 + 4 * B + 2 * E * (6 * B + 3) + R * (2 * B + 1) := by
  rcases hf with ⟨htag, hfb, henvLen, henvEl, hvb, hremLen, hremEl⟩
  have h1 : ∀ l : FOEnvBits, (∀ kv ∈ l, kv.1.length ≤ B ∧ kv.2.length ≤ B) →
      (encList (encPair encBits encBits) l).length ≤ l.length * (6 * B + 3) := by
    intro l hl
    induction l with
    | nil => simp [encList_nil]
    | cons kv tl ih =>
      simp only [encList_cons, List.length_append, length_frame, length_encPair, encBits_apply,
        List.length_cons]
      have hkv := hl kv List.mem_cons_self
      have htl := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have hm : (tl.length + 1) * (6 * B + 3) = tl.length * (6 * B + 3) + (6 * B + 3) := by ring
      omega
  have h2 : ∀ l : List (List Bool), (∀ x ∈ l, x.length ≤ B) →
      (encList encBits l).length ≤ l.length * (2 * B + 1) := by
    intro l hl
    induction l with
    | nil => simp [encList_nil]
    | cons x tl ih =>
      simp only [encList_cons, List.length_append, length_frame, encBits_apply, List.length_cons]
      have hx := hl x List.mem_cons_self
      have htl := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      have hm : (tl.length + 1) * (2 * B + 1) = tl.length * (2 * B + 1) + (2 * B + 1) := by ring
      omega
  have he1 := h1 f.2.1 henvEl
  have he2 := h2 f.2.2.2 hremEl
  have hmul1 : f.2.1.length * (6 * B + 3) ≤ E * (6 * B + 3) :=
    Nat.mul_le_mul_right (6 * B + 3) henvLen
  have hmul2 : f.2.2.2.length * (2 * B + 1) ≤ R * (2 * B + 1) :=
    Nat.mul_le_mul_right (2 * B + 1) hremLen
  have hmul1' : 2 * (E * (6 * B + 3)) = 2 * E * (6 * B + 3) := by ring
  simp only [encFOFrame, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
  omega

private theorem foStep_base_trace {par : List (List Bool) × List (List Bool)} {B E R d : ℕ}
    {f0 : FOFrame} {b : Bool} {rest : List FOFrame}
    (hf0 : FrameBounded B E R f0)
    (hstep : foStep par (none, f0 :: rest) = (some b, rest)) :
    ∀ j ≤ 1, let st := (foStep par)^[j] (none, f0 :: rest)
      st.2.length ≤ rest.length + d + 1 ∧
      ∀ f ∈ st.2, f ∈ rest ∨ FrameBounded B E R f := by
  intro j hj
  interval_cases j
  · refine ⟨by simp, fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | h
    · exact Or.inr hf0
    · exact Or.inl h
  · simp only [Function.iterate_one, hstep]
    exact ⟨by omega, fun f hf => Or.inl hf⟩

private theorem foStep_eval_spec (D : List ℕ) (M : List GroundAtom)
    (B : ℕ) (hDB : ∀ o ∈ D, (encNat o).length ≤ B)
    (φ : FOFormula) (hφB : (encFOFormula φ).length ≤ B)
    (env : List (ℕ × ℕ)) (henvB : ∀ kv ∈ encodeEnvBits env, kv.1.length ≤ B ∧ kv.2.length ≤ B)
    (rest : List FOFrame) :
    ∃ k ≤ foSteps D.length φ, (foStep (D.map encNat, M.map encGroundAtom))^[k]
        (none, ((0, encFOFormula φ), (encodeEnvBits env, ([], []))) :: rest) =
          (some (evalFOBool D M env φ), rest) ∧
      ∀ j ≤ k,
        let st := (foStep (D.map encNat, M.map encGroundAtom))^[j]
          (none, ((0, encFOFormula φ), (encodeEnvBits env, ([], []))) :: rest)
        st.2.length ≤ rest.length + foDepth φ + 1 ∧
        ∀ f ∈ st.2, f ∈ rest ∨ FrameBounded B (env.length + foDepth φ) D.length f := by
  let par := (D.map encNat, M.map encGroundAtom)
  induction φ generalizing env rest with
  | top =>
    have hs : foStep par (none, ((0, encFOFormula .top), (encodeEnvBits env, ([], []))) :: rest) =
        (some (evalFOBool D M env .top), rest) := by
      simp [foStep, encFOFormula_def, mkEnc_def, serializeFO_eq1, evalFOBool]
    exact ⟨1, by simp [foSteps], by simpa using hs,
      foStep_base_trace (initFrame_bounded .top hφB env henvB) hs⟩
  | bot =>
    have hs : foStep par (none, ((0, encFOFormula .bot), (encodeEnvBits env, ([], []))) :: rest) =
        (some (evalFOBool D M env .bot), rest) := by
      simp [foStep, encFOFormula_def, mkEnc_def, serializeFO_eq2, evalFOBool]
    exact ⟨1, by simp [foSteps], by simpa using hs,
      foStep_base_trace (initFrame_bounded .bot hφB env henvB) hs⟩
  | atom a =>
    have hs : foStep par
        (none, ((0, encFOFormula (.atom a)), (encodeEnvBits env, ([], []))) :: rest) =
        (some (evalFOBool D M env (.atom a)), rest) := by
      have ha : encFOFormula (.atom a) = false :: false :: true :: false :: encAtom a := rfl
      rw [ha]
      simp only [par, foStep, beq_self_eq_true, ↓reduceIte, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, evalFOBool]
      change (some ((M.map encGroundAtom).contains (evalAtomBits (encodeEnvBits env) (encAtom a))),
        rest) = _
      rw [evalAtomBits_eq, contains_map_encGroundAtom]
    exact ⟨1, by simp [foSteps], by simpa using hs,
      foStep_base_trace (initFrame_bounded (.atom a) hφB env henvB) hs⟩
  | eq t₁ t₂ =>
    have hs : foStep par
        (none, ((0, encFOFormula (.eq t₁ t₂)), (encodeEnvBits env, ([], []))) :: rest) =
        (some (evalFOBool D M env (.eq t₁ t₂)), rest) := by
      have he : encFOFormula (.eq t₁ t₂) =
          false :: false :: true :: true :: encPair encTerm encTerm (t₁, t₂) := rfl
      rw [he]
      simp only [foStep, beq_self_eq_true, ↓reduceIte, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, evalFOBool]
      change (some (evalTermBits (encodeEnvBits env) (unframe (encPair encTerm encTerm (t₁, t₂))) ==
        evalTermBits (encodeEnvBits env) (dropFrame (encPair encTerm encTerm (t₁, t₂)))), rest) = _
      have hu : unframe (encPair encTerm encTerm (t₁, t₂)) = encTerm t₁ := unframe_frame_append _ _
      have hd : dropFrame (encPair encTerm encTerm (t₁, t₂)) = encTerm t₂ :=
        dropFrame_frame_append _ _
      rw [hu, hd, evalTermBits_eq, evalTermBits_eq]
      congr 2
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq]
      exact encNat.injective.eq_iff
    exact ⟨1, by simp [foSteps], by simpa using hs,
      foStep_base_trace (initFrame_bounded (.eq t₁ t₂) hφB env henvB) hs⟩
  | not φ ih =>
    have hφB' : (encFOFormula φ).length ≤ B := by
      simp only [encFOFormula_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeFO_eq5,
        List.length_cons] at hφB ⊢
      omega
    let notK : FOFrame := ((1, []), ([], ([], [])))
    have hnotKB : FrameBounded B (env.length + foDepth (.not φ)) D.length notK :=
      ⟨(by decide : 1 ≤ 5), by simp [notK], by simp [notK], by simp [notK], by simp [notK],
        by simp [notK], by simp [notK]⟩
    obtain ⟨k1, hk1, heq1, htr1⟩ := ih hφB' env henvB (notK :: rest)
    have hstep0 : foStep par
        (none, ((0, encFOFormula (.not φ)), (encodeEnvBits env, ([], []))) :: rest) =
        (none, ((0, encFOFormula φ), (encodeEnvBits env, ([], []))) :: notK :: rest) := by
      simp [foStep, encFOFormula_def, mkEnc_def, serializeFO_eq5, notK]
    have hstepLast : foStep par (some (evalFOBool D M env φ), notK :: rest) =
        (some (!evalFOBool D M env φ), rest) := by
      simp [foStep, notK]
    refine ⟨k1 + 2, by simp [foSteps]; omega, ?_, ?_⟩
    · rw [show k1 + 2 = (k1 + 1) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply, hstep0, heq1, hstepLast]
      rfl
    · intro j hj
      cases j with
      | zero =>
        exact ⟨by simp [foDepth], fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · exact Or.inr (initFrame_bounded (.not φ) hφB env henvB)
          · exact Or.inl h⟩
      | succ j' =>
        by_cases hj' : j' ≤ k1
        · rw [Function.iterate_succ_apply, hstep0]
          obtain ⟨hlen, hfr⟩ := htr1 j' hj'
          refine ⟨by simp [foDepth] at hlen ⊢; omega, fun f hf => ?_⟩
          rcases hfr f hf with hrest | hfb
          · rcases List.mem_cons.mp hrest with rfl | hr
            · exact Or.inr hnotKB
            · exact Or.inl hr
          · exact Or.inr (hfb.mono le_rfl (by simp [foDepth]) le_rfl)
        · have heqj : j' = k1 + 1 := by omega
          subst heqj
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply, hstep0, heq1, hstepLast]
          exact ⟨by simp [foDepth]; omega, fun f hf => Or.inl hf⟩
  | and φ ψ ih1 ih2 =>
    have hφB' : (encFOFormula φ).length ≤ B := by
      simp only [encFOFormula_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeFO_eq6,
        List.length_cons, List.length_append, length_frame] at hφB ⊢
      omega
    have hψB' : (encFOFormula ψ).length ≤ B := by
      simp only [encFOFormula_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeFO_eq6,
        List.length_cons, List.length_append, length_frame] at hφB ⊢
      omega
    let andK : FOFrame := ((2, encFOFormula ψ), (encodeEnvBits env, ([], [])))
    have handKB : FrameBounded B (env.length + foDepth (.and φ ψ)) D.length andK :=
      ⟨(by decide : 2 ≤ 5), hψB', by simp [andK, encodeEnvBits_def, foDepth], henvB, by simp [andK],
        by simp [andK], by simp [andK]⟩
    have hstep0 : foStep par
        (none, ((0, encFOFormula (.and φ ψ)), (encodeEnvBits env, ([], []))) :: rest) =
        (none, ((0, encFOFormula φ), (encodeEnvBits env, ([], []))) :: andK :: rest) := by
      simp [foStep, encFOFormula_def, mkEnc_def, serializeFO_eq6, andK]
    obtain ⟨k1, hk1, heq1, htr1⟩ := ih1 hφB' env henvB (andK :: rest)
    cases hb : evalFOBool D M env φ with
    | false =>
      have hstepMid : foStep par (some false, andK :: rest) = (some false, rest) := by
        simp [foStep, andK]
      refine ⟨k1 + 2, by simp [foSteps]; omega, ?_, ?_⟩
      · rw [show k1 + 2 = (k1 + 1) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply, hstep0, heq1, hb, hstepMid]
        simp [evalFOBool, hb]
      · intro j hj
        cases j with
        | zero =>
          exact ⟨by simp [foDepth], fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact Or.inr (initFrame_bounded (.and φ ψ) hφB env henvB)
            · exact Or.inl h⟩
        | succ j' =>
          by_cases hj' : j' ≤ k1
          · rw [Function.iterate_succ_apply, hstep0]
            obtain ⟨hlen, hfr⟩ := htr1 j' hj'
            refine ⟨by simp [foDepth] at hlen ⊢; omega, fun f hf => ?_⟩
            rcases hfr f hf with hrest | hfb
            · rcases List.mem_cons.mp hrest with rfl | hr
              · exact Or.inr handKB
              · exact Or.inl hr
            · exact Or.inr (hfb.mono le_rfl (by simp [foDepth]; omega) le_rfl)
          · have heqj : j' = k1 + 1 := by omega
            subst heqj
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply, hstep0, heq1, hb,
              hstepMid]
            exact ⟨by simp [foDepth]; omega, fun f hf => Or.inl hf⟩
    | true =>
      have hstepMid : foStep par (some true, andK :: rest) =
          (none, ((0, encFOFormula ψ), (encodeEnvBits env, ([], []))) :: rest) := by
        simp [foStep, andK]
      obtain ⟨k2, hk2, heq2, htr2⟩ := ih2 hψB' env henvB rest
      refine ⟨k1 + 2 + k2, by simp [foSteps]; omega, ?_, ?_⟩
      · rw [show k1 + 2 + k2 = k2 + (k1 + 2) by omega, Function.iterate_add_apply,
          show k1 + 2 = (k1 + 1) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply, hstep0, heq1, hb, hstepMid, heq2]
        simp [evalFOBool, hb]
      · intro j hj
        cases j with
        | zero =>
          exact ⟨by simp [foDepth], fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact Or.inr (initFrame_bounded (.and φ ψ) hφB env henvB)
            · exact Or.inl h⟩
        | succ j' =>
          by_cases hj' : j' ≤ k1
          · rw [Function.iterate_succ_apply, hstep0]
            obtain ⟨hlen, hfr⟩ := htr1 j' hj'
            refine ⟨by simp [foDepth] at hlen ⊢; omega, fun f hf => ?_⟩
            rcases hfr f hf with hrest | hfb
            · rcases List.mem_cons.mp hrest with rfl | hr
              · exact Or.inr handKB
              · exact Or.inl hr
            · exact Or.inr (hfb.mono le_rfl (by simp [foDepth]; omega) le_rfl)
          · have hj2 : j' + 1 = (j' - (k1 + 1)) + (k1 + 2) := by omega
            rw [hj2, Function.iterate_add_apply, show k1 + 2 = (k1 + 1) + 1 by omega,
              Function.iterate_succ_apply', Function.iterate_succ_apply, hstep0, heq1, hb, hstepMid]
            obtain ⟨hlen, hfr⟩ := htr2 (j' - (k1 + 1)) (by omega)
            refine ⟨by simp [foDepth] at hlen ⊢; omega, fun f hf => ?_⟩
            rcases hfr f hf with hrest | hfb
            · exact Or.inl hrest
            · exact Or.inr (hfb.mono le_rfl (by simp [foDepth]; omega) le_rfl)
  | or φ ψ ih1 ih2 =>
    have hφB' : (encFOFormula φ).length ≤ B := by
      simp only [encFOFormula_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeFO_eq7,
        List.length_cons, List.length_append, length_frame] at hφB ⊢
      omega
    have hψB' : (encFOFormula ψ).length ≤ B := by
      simp only [encFOFormula_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeFO_eq7,
        List.length_cons, List.length_append, length_frame] at hφB ⊢
      omega
    let orK : FOFrame := ((3, encFOFormula ψ), (encodeEnvBits env, ([], [])))
    have horKB : FrameBounded B (env.length + foDepth (.or φ ψ)) D.length orK :=
      ⟨(by decide : 3 ≤ 5), hψB', by simp [orK, encodeEnvBits_def, foDepth], henvB, by simp [orK],
        by simp [orK], by simp [orK]⟩
    have hstep0 : foStep par
        (none, ((0, encFOFormula (.or φ ψ)), (encodeEnvBits env, ([], []))) :: rest) =
        (none, ((0, encFOFormula φ), (encodeEnvBits env, ([], []))) :: orK :: rest) := by
      simp [foStep, encFOFormula_def, mkEnc_def, serializeFO_eq7, orK]
    obtain ⟨k1, hk1, heq1, htr1⟩ := ih1 hφB' env henvB (orK :: rest)
    cases hb : evalFOBool D M env φ with
    | true =>
      have hstepMid : foStep par (some true, orK :: rest) = (some true, rest) := by
        simp [foStep, orK]
      refine ⟨k1 + 2, by simp [foSteps]; omega, ?_, ?_⟩
      · rw [show k1 + 2 = (k1 + 1) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply, hstep0, heq1, hb, hstepMid]
        simp [evalFOBool, hb]
      · intro j hj
        cases j with
        | zero =>
          exact ⟨by simp [foDepth], fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact Or.inr (initFrame_bounded (.or φ ψ) hφB env henvB)
            · exact Or.inl h⟩
        | succ j' =>
          by_cases hj' : j' ≤ k1
          · rw [Function.iterate_succ_apply, hstep0]
            obtain ⟨hlen, hfr⟩ := htr1 j' hj'
            refine ⟨by simp [foDepth] at hlen ⊢; omega, fun f hf => ?_⟩
            rcases hfr f hf with hrest | hfb
            · rcases List.mem_cons.mp hrest with rfl | hr
              · exact Or.inr horKB
              · exact Or.inl hr
            · exact Or.inr (hfb.mono le_rfl (by simp [foDepth]; omega) le_rfl)
          · have heqj : j' = k1 + 1 := by omega
            subst heqj
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply, hstep0, heq1, hb,
              hstepMid]
            exact ⟨by simp [foDepth]; omega, fun f hf => Or.inl hf⟩
    | false =>
      have hstepMid : foStep par (some false, orK :: rest) =
          (none, ((0, encFOFormula ψ), (encodeEnvBits env, ([], []))) :: rest) := by
        simp [foStep, orK]
      obtain ⟨k2, hk2, heq2, htr2⟩ := ih2 hψB' env henvB rest
      refine ⟨k1 + 2 + k2, by simp [foSteps]; omega, ?_, ?_⟩
      · rw [show k1 + 2 + k2 = k2 + (k1 + 2) by omega, Function.iterate_add_apply,
          show k1 + 2 = (k1 + 1) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply, hstep0, heq1, hb, hstepMid, heq2]
        simp [evalFOBool, hb]
      · intro j hj
        cases j with
        | zero =>
          exact ⟨by simp [foDepth], fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact Or.inr (initFrame_bounded (.or φ ψ) hφB env henvB)
            · exact Or.inl h⟩
        | succ j' =>
          by_cases hj' : j' ≤ k1
          · rw [Function.iterate_succ_apply, hstep0]
            obtain ⟨hlen, hfr⟩ := htr1 j' hj'
            refine ⟨by simp [foDepth] at hlen ⊢; omega, fun f hf => ?_⟩
            rcases hfr f hf with hrest | hfb
            · rcases List.mem_cons.mp hrest with rfl | hr
              · exact Or.inr horKB
              · exact Or.inl hr
            · exact Or.inr (hfb.mono le_rfl (by simp [foDepth]; omega) le_rfl)
          · have hj2 : j' + 1 = (j' - (k1 + 1)) + (k1 + 2) := by omega
            rw [hj2, Function.iterate_add_apply, show k1 + 2 = (k1 + 1) + 1 by omega,
              Function.iterate_succ_apply', Function.iterate_succ_apply, hstep0, heq1, hb, hstepMid]
            obtain ⟨hlen, hfr⟩ := htr2 (j' - (k1 + 1)) (by omega)
            refine ⟨by simp [foDepth] at hlen ⊢; omega, fun f hf => ?_⟩
            rcases hfr f hf with hrest | hfb
            · exact Or.inl hrest
            · exact Or.inr (hfb.mono le_rfl (by simp [foDepth]; omega) le_rfl)
  | ex v φ ih =>
    have hvB : (encNat v).length ≤ B := by
      simp only [encFOFormula_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeFO_eq8,
        List.length_cons, List.length_append, length_frame] at hφB ⊢
      omega
    have hφB' : (encFOFormula φ).length ≤ B := by
      simp only [encFOFormula_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeFO_eq8,
        List.length_cons, List.length_append, length_frame] at hφB ⊢
      omega
    have hloop : ∀ (rem : List ℕ), (∀ o ∈ rem, o ∈ D) → rem.length ≤ D.length →
        ∀ (b : Bool), ∃ k ≤ rem.length * (foSteps D.length φ + 1) + 1, (foStep par)^[k]
              (some b, ((4, encFOFormula φ), (encodeEnvBits env, (encNat v, rem.map encNat))) ::
                rest) =
              (some (b || rem.any fun o => evalFOBool D M ((v, o) :: env) φ), rest) ∧
            ∀ j ≤ k,
              let st := (foStep par)^[j]
                (some b, ((4, encFOFormula φ), (encodeEnvBits env, (encNat v, rem.map encNat))) ::
                  rest)
              st.2.length ≤ rest.length + foDepth φ + 2 ∧
              ∀ f ∈ st.2, f ∈ rest ∨
                FrameBounded B (env.length + 1 + foDepth φ) D.length f := by
      intro rem hremD hremLen
      induction rem with
      | nil =>
        intro b
        let exK : FOFrame := ((4, encFOFormula φ), (encodeEnvBits env, (encNat v, [])))
        have hexKB : FrameBounded B (env.length + 1 + foDepth φ) D.length exK :=
          ⟨(by decide : 4 ≤ 5), hφB', by simp [exK, encodeEnvBits_def]; omega, henvB, hvB,
            by simp [exK], by simp [exK]⟩
        refine ⟨1, by simp, ?_, ?_⟩
        · cases b <;> simp [foStep]
        · intro j hj
          interval_cases j
          · exact ⟨by simp; omega, fun f hf => by
              rcases List.mem_cons.mp hf with rfl | h
              · exact Or.inr hexKB
              · exact Or.inl h⟩
          · have h1 : foStep par (some b, exK :: rest) = (some b, rest) := by
              cases b <;> simp [foStep, exK]
            simp only [Function.iterate_one, List.map_nil]
            rw [h1]; exact ⟨by dsimp only; omega, fun f hf => Or.inl hf⟩
      | cons o os ihRem =>
        intro b
        let exK : FOFrame :=
          ((4, encFOFormula φ), (encodeEnvBits env, (encNat v, (o :: os).map encNat)))
        have hexKB : FrameBounded B (env.length + 1 + foDepth φ) D.length exK :=
          ⟨(by decide : 4 ≤ 5), hφB', by simp [exK, encodeEnvBits_def]; omega, henvB, hvB,
            by simpa [exK] using hremLen, fun x hx => by
              simp only [exK, List.mem_map] at hx
              rcases hx with ⟨y, hy, rfl⟩
              exact hDB y (hremD y hy)⟩
        cases b with
        | true =>
          refine ⟨1, by omega, ?_, ?_⟩
          · simp [foStep]
          · intro j hj
            interval_cases j
            · exact ⟨by simp; omega, fun f hf => by
                rcases List.mem_cons.mp hf with rfl | h
                · exact Or.inr hexKB
                · exact Or.inl h⟩
            · have h1 : foStep par (some true, exK :: rest) = (some true, rest) := by
                simp [foStep, exK]
              rw [Function.iterate_one, h1]; exact ⟨by dsimp only; omega, fun f hf => Or.inl hf⟩
        | false =>
          let exK' : FOFrame :=
            ((4, encFOFormula φ), (encodeEnvBits env, (encNat v, os.map encNat)))
          have hstep1 : foStep par (some false, exK :: rest) =
              (none, ((0, encFOFormula φ), (encodeEnvBits ((v, o) :: env), ([], []))) ::
                exK' :: rest) := by
            simp [foStep, exK, exK', encodeEnvBits_def]
          have henvB' : ∀ kv ∈ encodeEnvBits ((v, o) :: env),
              kv.1.length ≤ B ∧ kv.2.length ≤ B := by
            intro kv hkv
            simp only [encodeEnvBits_def, List.map_cons, List.mem_cons] at hkv
            rcases hkv with rfl | h
            · exact ⟨hvB, hDB o (hremD o List.mem_cons_self)⟩
            · exact henvB kv h
          obtain ⟨k1, hk1, heq1, htr1⟩ := ih hφB' ((v, o) :: env) henvB' (exK' :: rest)
          obtain ⟨k2, hk2, heq2, htr2⟩ := ihRem
            (fun y hy => hremD y (List.mem_cons_of_mem _ hy))
            (by simp at hremLen; omega)
            (evalFOBool D M ((v, o) :: env) φ)
          refine ⟨1 + k1 + k2, ?_, ?_, ?_⟩
          · simp only [List.length_cons, Nat.succ_mul]
            omega
          · rw [show 1 + k1 + k2 = k2 + (k1 + 1) by omega, Function.iterate_add_apply,
              Function.iterate_succ_apply, hstep1, heq1, heq2]
            simp
          · intro j hj
            cases j with
            | zero =>
              exact ⟨by simp; omega, fun f hf => by
                rcases List.mem_cons.mp hf with rfl | h
                · exact Or.inr hexKB
                · exact Or.inl h⟩
            | succ j' =>
              by_cases hj' : j' ≤ k1
              · rw [Function.iterate_succ_apply, hstep1]
                obtain ⟨hlen, hfr⟩ := htr1 j' hj'
                refine ⟨by simp [par] at hlen ⊢; omega, fun f hf => ?_⟩
                rcases hfr f hf with hrest | hfb
                · rcases List.mem_cons.mp hrest with rfl | hr
                  · exact Or.inr ⟨(by decide : 4 ≤ 5), hφB',
                      (by simp [exK', encodeEnvBits_def]; omega), henvB, hvB,
                      (by simp [exK'] at hremLen ⊢; omega), fun x hx => by
                        simp only [exK', List.mem_map] at hx
                        rcases hx with ⟨y, hy, rfl⟩
                        exact hDB y (hremD y (List.mem_cons_of_mem _ hy))⟩
                  · exact Or.inl hr
                · exact Or.inr (hfb.mono le_rfl (by simp) le_rfl)
              · have hj2 : j' + 1 = (j' - k1) + (k1 + 1) := by omega
                rw [hj2, Function.iterate_add_apply, Function.iterate_succ_apply, hstep1, heq1]
                exact htr2 (j' - k1) (by omega)
    have hDsplit : D = [] ∨ ∃ o os, D = o :: os := by cases D <;> simp
    rcases hDsplit with hD | ⟨o, os, hD⟩
    · have hs : foStep par
          (none, ((0, encFOFormula (.ex v φ)), (encodeEnvBits env, ([], []))) :: rest) =
          (some (evalFOBool D M env (.ex v φ)), rest) := by
        simp [par, foStep, hD, encFOFormula_def, mkEnc_def, serializeFO_eq8, evalFOBool]
      refine ⟨1, by simp [foSteps], by simpa using hs, ?_⟩
      exact foStep_base_trace (R := D.length) (initFrame_bounded (.ex v φ) hφB env henvB) hs
    · let exK' : FOFrame := ((4, encFOFormula φ), (encodeEnvBits env, (encNat v, os.map encNat)))
      have hstep0 : foStep par
          (none, ((0, encFOFormula (.ex v φ)), (encodeEnvBits env, ([], []))) :: rest) =
          (none, ((0, encFOFormula φ), (encodeEnvBits ((v, o) :: env), ([], []))) ::
            exK' :: rest) := by
        simp [par, foStep, hD, encFOFormula_def, mkEnc_def,
          serializeFO_eq8, exK', encodeEnvBits_def]
      have henvB' : ∀ kv ∈ encodeEnvBits ((v, o) :: env), kv.1.length ≤ B ∧ kv.2.length ≤ B := by
        intro kv hkv
        simp only [encodeEnvBits_def, List.map_cons, List.mem_cons] at hkv
        rcases hkv with rfl | h
        · exact ⟨hvB, hDB o (by simp [hD])⟩
        · exact henvB kv h
      obtain ⟨k1, hk1, heq1, htr1⟩ := ih hφB' ((v, o) :: env) henvB' (exK' :: rest)
      obtain ⟨k2, hk2, heq2, htr2⟩ := hloop os (fun y hy => by simp [hD, hy])
        (by simp [hD]) (evalFOBool D M ((v, o) :: env) φ)
      refine ⟨1 + k1 + k2, ?_, ?_, ?_⟩
      · simp only [foSteps, hD, List.length_cons, Nat.succ_mul] at hk1 hk2 ⊢
        omega
      · rw [show 1 + k1 + k2 = k2 + (k1 + 1) by omega, Function.iterate_add_apply,
          Function.iterate_succ_apply, hstep0, heq1, heq2]
        simp [evalFOBool, hD]
      · intro j hj
        cases j with
        | zero =>
          exact ⟨by simp [foDepth], fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact Or.inr (initFrame_bounded (R := D.length) (.ex v φ) hφB env henvB)
            · exact Or.inl h⟩
        | succ j' =>
          by_cases hj' : j' ≤ k1
          · rw [Function.iterate_succ_apply, hstep0]
            obtain ⟨hlen, hfr⟩ := htr1 j' hj'
            refine ⟨by simp [foDepth] at hlen ⊢; omega, fun f hf => ?_⟩
            rcases hfr f hf with hrest | hfb
            · rcases List.mem_cons.mp hrest with rfl | hr
              · exact Or.inr ⟨(by decide : 4 ≤ 5), hφB', by simp [exK', encodeEnvBits_def, foDepth],
                  henvB, hvB, by simp [exK', hD], fun x hx => by
                    simp only [exK', List.mem_map] at hx
                    rcases hx with ⟨y, hy, rfl⟩
                    exact hDB y (by simp [hD, hy])⟩
              · exact Or.inl hr
            · exact Or.inr (hfb.mono le_rfl (by simp [foDepth]; omega) le_rfl)
          · have hj2 : j' + 1 = (j' - k1) + (k1 + 1) := by omega
            rw [hj2, Function.iterate_add_apply, Function.iterate_succ_apply, hstep0, heq1]
            obtain ⟨hlen, hfr⟩ := htr2 (j' - k1) (by omega)
            refine ⟨by simp [foDepth, par, exK'] at hlen ⊢; omega, fun f hf => ?_⟩
            rcases hfr f hf with hrest | hfb
            · exact Or.inl hrest
            · exact Or.inr (hfb.mono le_rfl (by simp [foDepth]; omega) le_rfl)
  | all v φ ih =>
    have hvB : (encNat v).length ≤ B := by
      simp only [encFOFormula_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeFO_eq9,
        List.length_cons, List.length_append, length_frame] at hφB ⊢
      omega
    have hφB' : (encFOFormula φ).length ≤ B := by
      simp only [encFOFormula_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeFO_eq9,
        List.length_cons, List.length_append, length_frame] at hφB ⊢
      omega
    have hloop : ∀ (rem : List ℕ), (∀ o ∈ rem, o ∈ D) → rem.length ≤ D.length →
        ∀ (b : Bool), ∃ k ≤ rem.length * (foSteps D.length φ + 1) + 1, (foStep par)^[k]
              (some b, ((5, encFOFormula φ), (encodeEnvBits env, (encNat v, rem.map encNat))) ::
                rest) =
              (some (b && rem.all fun o => evalFOBool D M ((v, o) :: env) φ), rest) ∧
            ∀ j ≤ k,
              let st := (foStep par)^[j]
                (some b, ((5, encFOFormula φ), (encodeEnvBits env, (encNat v, rem.map encNat))) ::
                  rest)
              st.2.length ≤ rest.length + foDepth φ + 2 ∧
              ∀ f ∈ st.2, f ∈ rest ∨
                FrameBounded B (env.length + 1 + foDepth φ) D.length f := by
      intro rem hremD hremLen
      induction rem with
      | nil =>
        intro b
        let allK : FOFrame := ((5, encFOFormula φ), (encodeEnvBits env, (encNat v, [])))
        have hallKB : FrameBounded B (env.length + 1 + foDepth φ) D.length allK :=
          ⟨(by decide : 5 ≤ 5), hφB', by simp [allK, encodeEnvBits_def]; omega, henvB, hvB,
            by simp [allK], by simp [allK]⟩
        refine ⟨1, by simp, ?_, ?_⟩
        · cases b <;> simp [foStep]
        · intro j hj
          interval_cases j
          · exact ⟨by simp; omega, fun f hf => by
              rcases List.mem_cons.mp hf with rfl | h
              · exact Or.inr hallKB
              · exact Or.inl h⟩
          · have h1 : foStep par (some b, allK :: rest) = (some b, rest) := by
              cases b <;> simp [foStep, allK]
            simp only [Function.iterate_one, List.map_nil]
            rw [h1]; exact ⟨by dsimp only; omega, fun f hf => Or.inl hf⟩
      | cons o os ihRem =>
        intro b
        let allK : FOFrame :=
          ((5, encFOFormula φ), (encodeEnvBits env, (encNat v, (o :: os).map encNat)))
        have hallKB : FrameBounded B (env.length + 1 + foDepth φ) D.length allK :=
          ⟨(by decide : 5 ≤ 5), hφB', by simp [allK, encodeEnvBits_def]; omega, henvB, hvB,
            by simpa [allK] using hremLen, fun x hx => by
              simp only [allK, List.mem_map] at hx
              rcases hx with ⟨y, hy, rfl⟩
              exact hDB y (hremD y hy)⟩
        cases b with
        | false =>
          refine ⟨1, by omega, ?_, ?_⟩
          · simp [foStep]
          · intro j hj
            interval_cases j
            · exact ⟨by simp; omega, fun f hf => by
                rcases List.mem_cons.mp hf with rfl | h
                · exact Or.inr hallKB
                · exact Or.inl h⟩
            · have h1 : foStep par (some false, allK :: rest) = (some false, rest) := by
                simp [foStep, allK]
              rw [Function.iterate_one, h1]; exact ⟨by dsimp only; omega, fun f hf => Or.inl hf⟩
        | true =>
          let allK' : FOFrame :=
            ((5, encFOFormula φ), (encodeEnvBits env, (encNat v, os.map encNat)))
          have hstep1 : foStep par (some true, allK :: rest) =
              (none, ((0, encFOFormula φ), (encodeEnvBits ((v, o) :: env), ([], []))) ::
                allK' :: rest) := by
            simp [foStep, allK, allK', encodeEnvBits_def]
          have henvB' : ∀ kv ∈ encodeEnvBits ((v, o) :: env),
              kv.1.length ≤ B ∧ kv.2.length ≤ B := by
            intro kv hkv
            simp only [encodeEnvBits_def, List.map_cons, List.mem_cons] at hkv
            rcases hkv with rfl | h
            · exact ⟨hvB, hDB o (hremD o List.mem_cons_self)⟩
            · exact henvB kv h
          obtain ⟨k1, hk1, heq1, htr1⟩ := ih hφB' ((v, o) :: env) henvB' (allK' :: rest)
          obtain ⟨k2, hk2, heq2, htr2⟩ := ihRem
            (fun y hy => hremD y (List.mem_cons_of_mem _ hy))
            (by simp at hremLen; omega)
            (evalFOBool D M ((v, o) :: env) φ)
          refine ⟨1 + k1 + k2, ?_, ?_, ?_⟩
          · simp only [List.length_cons, Nat.succ_mul]
            omega
          · rw [show 1 + k1 + k2 = k2 + (k1 + 1) by omega, Function.iterate_add_apply,
              Function.iterate_succ_apply, hstep1, heq1, heq2]
            simp
          · intro j hj
            cases j with
            | zero =>
              exact ⟨by simp; omega, fun f hf => by
                rcases List.mem_cons.mp hf with rfl | h
                · exact Or.inr hallKB
                · exact Or.inl h⟩
            | succ j' =>
              by_cases hj' : j' ≤ k1
              · rw [Function.iterate_succ_apply, hstep1]
                obtain ⟨hlen, hfr⟩ := htr1 j' hj'
                refine ⟨by simp [par] at hlen ⊢; omega, fun f hf => ?_⟩
                rcases hfr f hf with hrest | hfb
                · rcases List.mem_cons.mp hrest with rfl | hr
                  · exact Or.inr ⟨(by decide : 5 ≤ 5), hφB',
                      (by simp [allK', encodeEnvBits_def]; omega), henvB, hvB,
                      (by simp [allK'] at hremLen ⊢; omega), fun x hx => by
                        simp only [allK', List.mem_map] at hx
                        rcases hx with ⟨y, hy, rfl⟩
                        exact hDB y (hremD y (List.mem_cons_of_mem _ hy))⟩
                  · exact Or.inl hr
                · exact Or.inr (hfb.mono le_rfl (by simp) le_rfl)
              · have hj2 : j' + 1 = (j' - k1) + (k1 + 1) := by omega
                rw [hj2, Function.iterate_add_apply, Function.iterate_succ_apply, hstep1, heq1]
                exact htr2 (j' - k1) (by omega)
    have hDsplit : D = [] ∨ ∃ o os, D = o :: os := by cases D <;> simp
    rcases hDsplit with hD | ⟨o, os, hD⟩
    · have hs : foStep par
          (none, ((0, encFOFormula (.all v φ)), (encodeEnvBits env, ([], []))) :: rest) =
          (some (evalFOBool D M env (.all v φ)), rest) := by
        simp [par, foStep, hD, encFOFormula_def, mkEnc_def, serializeFO_eq9, evalFOBool]
      refine ⟨1, by simp [foSteps], by simpa using hs, ?_⟩
      exact foStep_base_trace (R := D.length) (initFrame_bounded (.all v φ) hφB env henvB) hs
    · let allK' : FOFrame := ((5, encFOFormula φ), (encodeEnvBits env, (encNat v, os.map encNat)))
      have hstep0 : foStep par
          (none, ((0, encFOFormula (.all v φ)), (encodeEnvBits env, ([], []))) :: rest) =
          (none, ((0, encFOFormula φ), (encodeEnvBits ((v, o) :: env), ([], []))) ::
            allK' :: rest) := by
        simp [par, foStep, hD, encFOFormula_def, mkEnc_def,
          serializeFO_eq9, allK', encodeEnvBits_def]
      have henvB' : ∀ kv ∈ encodeEnvBits ((v, o) :: env), kv.1.length ≤ B ∧ kv.2.length ≤ B := by
        intro kv hkv
        simp only [encodeEnvBits_def, List.map_cons, List.mem_cons] at hkv
        rcases hkv with rfl | h
        · exact ⟨hvB, hDB o (by simp [hD])⟩
        · exact henvB kv h
      obtain ⟨k1, hk1, heq1, htr1⟩ := ih hφB' ((v, o) :: env) henvB' (allK' :: rest)
      obtain ⟨k2, hk2, heq2, htr2⟩ := hloop os (fun y hy => by simp [hD, hy])
        (by simp [hD]) (evalFOBool D M ((v, o) :: env) φ)
      refine ⟨1 + k1 + k2, ?_, ?_, ?_⟩
      · simp only [foSteps, hD, List.length_cons, Nat.succ_mul] at hk1 hk2 ⊢
        omega
      · rw [show 1 + k1 + k2 = k2 + (k1 + 1) by omega, Function.iterate_add_apply,
          Function.iterate_succ_apply, hstep0, heq1, heq2]
        simp [evalFOBool, hD]
      · intro j hj
        cases j with
        | zero =>
          exact ⟨by simp [foDepth], fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact Or.inr (initFrame_bounded (R := D.length) (.all v φ) hφB env henvB)
            · exact Or.inl h⟩
        | succ j' =>
          by_cases hj' : j' ≤ k1
          · rw [Function.iterate_succ_apply, hstep0]
            obtain ⟨hlen, hfr⟩ := htr1 j' hj'
            refine ⟨by simp [foDepth] at hlen ⊢; omega, fun f hf => ?_⟩
            rcases hfr f hf with hrest | hfb
            · rcases List.mem_cons.mp hrest with rfl | hr
              · exact Or.inr ⟨(by decide : 5 ≤ 5), hφB', by simp [allK', encodeEnvBits_def,
                  foDepth], henvB, hvB, by simp [allK', hD], fun x hx => by
                    simp only [allK', List.mem_map] at hx
                    rcases hx with ⟨y, hy, rfl⟩
                    exact hDB y (by simp [hD, hy])⟩
              · exact Or.inl hr
            · exact Or.inr (hfb.mono le_rfl (by simp [foDepth]; omega) le_rfl)
          · have hj2 : j' + 1 = (j' - k1) + (k1 + 1) := by omega
            rw [hj2, Function.iterate_add_apply, Function.iterate_succ_apply, hstep0, heq1]
            obtain ⟨hlen, hfr⟩ := htr2 (j' - k1) (by omega)
            refine ⟨by simp [foDepth, par, allK'] at hlen ⊢; omega, fun f hf => ?_⟩
            rcases hfr f hf with hrest | hfb
            · exact Or.inl hrest
            · exact Or.inr (hfb.mono le_rfl (by simp [foDepth]; omega) le_rfl)

theorem evalFOStack_eq_evalFOBool (D : List ℕ) (M : List GroundAtom) (env : List (ℕ × ℕ))
    (φ : FOFormula) {T : ℕ} (hT : foSteps D.length φ ≤ T) :
    evalFOStack D M env φ T = evalFOBool D M env φ := by
  let B := (encList encNat D).length + (encFOFormula φ).length +
    (encList (encPair encNat encNat) env).length
  have hDB : ∀ o ∈ D, (encNat o).length ≤ B := fun o ho => by
    have := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) D o ho
    omega
  have henvB : ∀ kv ∈ encodeEnvBits env, kv.1.length ≤ B ∧ kv.2.length ≤ B := by
    intro kv hkv
    simp only [encodeEnvBits_def, List.mem_map] at hkv
    rcases hkv with ⟨p, hp, rfl⟩
    have hle := SizedListEncoding.length_elem_le
      (encA := encPair encNat encNat) (encL := encList (encPair encNat encNat)) env p hp
    simp only [length_encPair] at hle
    dsimp only at hle ⊢
    omega
  obtain ⟨k, hk, heq, _⟩ := foStep_eval_spec D M B hDB φ (by omega) env henvB []
  unfold evalFOStack
  dsimp only
  rw [show T = (T - k) + k by omega, Function.iterate_add_apply, heq, foStep_done_iter]
  rfl

theorem evalFOStack_iff_evalCW (D : List ℕ) (M : List GroundAtom) (env : List (ℕ × ℕ))
    (φ : FOFormula) {T : ℕ} (hT : foSteps D.length φ ≤ T) :
    evalFOStack D M env φ T = true ↔
      φ.evalCW D.toFinset { a | a ∈ M } (envLookup env) := by
  rw [evalFOStack_eq_evalFOBool D M env φ hT, evalFOBool_iff_evalCW]

/-! ### Polynomial-Time Computability of `evalFOStack` -/

private theorem poly_foStep :
    ComputableInPolyTime
      (fun q : (List (List Bool) × List (List Bool)) × (Option Bool × List FOFrame) =>
        foStep q.1 q.2)
      (encPair (encPair (encList encBits) (encList encBits)) encFOState) encFOState := by
  let ePar := encPair (encList encBits) (encList encBits)
  let eQ := encPair ePar encFOState
  let eEnv := encList (encPair encBits encBits)
  have hD : ComputableInPolyTime (fun q : (List (List Bool) × List (List Bool)) ×
      (Option Bool × List FOFrame) => q.1.1) eQ (encList encBits) :=
    (ComputableInPolyTime.fst (encList encBits) (encList encBits)).comp
      (ComputableInPolyTime.fst ePar encFOState)
  have hM : ComputableInPolyTime (fun q : (List (List Bool) × List (List Bool)) ×
      (Option Bool × List FOFrame) => q.1.2) eQ (encList encBits) :=
    (ComputableInPolyTime.snd (encList encBits) (encList encBits)).comp
      (ComputableInPolyTime.fst ePar encFOState)
  have hst := ComputableInPolyTime.snd ePar encFOState
  have hopt := (ComputableInPolyTime.fst (encOption encBool) (encList encFOFrame)).comp hst
  have hstk := (ComputableInPolyTime.snd (encOption encBool) (encList encFOFrame)).comp hst
  let f0 : FOFrame := ((0, []), ([], ([], [])))
  have hstkEmpty := (ComputableInPolyTime.listIsEmpty' encFOFrame).comp hstk
  have hhd := ComputableInPolyTime.listHeadDWithInput hstk (ComputableInPolyTime.const f0)
  have hrest := (ComputableInPolyTime.listTail encFOFrame).comp hstk
  have htag := (ComputableInPolyTime.fst encUnary encBits).comp
    ((ComputableInPolyTime.fst _ _).comp hhd)
  have hfb := (ComputableInPolyTime.snd encUnary encBits).comp
    ((ComputableInPolyTime.fst _ _).comp hhd)
  have henv := (ComputableInPolyTime.fst eEnv _).comp
    ((ComputableInPolyTime.snd _ _).comp hhd)
  have hvb := (ComputableInPolyTime.fst encBits (encList encBits)).comp
    ((ComputableInPolyTime.snd eEnv _).comp ((ComputableInPolyTime.snd _ _).comp hhd))
  have hrem := (ComputableInPolyTime.snd encBits (encList encBits)).comp
    ((ComputableInPolyTime.snd eEnv _).comp ((ComputableInPolyTime.snd _ _).comp hhd))
  -- Branch 1: `st.1 = none`
  have hNoneBranch : ComputableInPolyTime
      (fun q : (List (List Bool) × List (List Bool)) × (Option Bool × List FOFrame) =>
        foStep q.1 (none, q.2.2)) eQ encFOState := by
    have hhd4 := ComputableInPolyTime.bitsTakeWithInput hfb (ComputableInPolyTime.const 4)
    have hbody := ComputableInPolyTime.bitsDropWithInput hfb (ComputableInPolyTime.const 4)
    have hu := ComputableInPolyTime.unframe.comp hbody
    have hd := ComputableInPolyTime.dropFrame.comp hbody
    have hDemp := (ComputableInPolyTime.listIsEmpty' encBits).comp hD
    have hDhd := ComputableInPolyTime.listHeadDWithInput hD
      (ComputableInPolyTime.const ([] : List Bool))
    have hDtl := (ComputableInPolyTime.listTail encBits).comp hD
    have hcNil : ComputableInPolyTime
        (fun _ : (List (List Bool) × List (List Bool)) × (Option Bool × List FOFrame) =>
          ([] : List Bool)) eQ encBits := ComputableInPolyTime.const []
    have hcNilL : ComputableInPolyTime
        (fun _ : (List (List Bool) × List (List Bool)) × (Option Bool × List FOFrame) =>
          ([] : List (List Bool))) eQ (encList encBits) := ComputableInPolyTime.const []
    have hcSomeT : ComputableInPolyTime
        (fun _ : (List (List Bool) × List (List Bool)) × (Option Bool × List FOFrame) =>
          (some true : Option Bool)) eQ (encOption encBool) :=
      ComputableInPolyTime.const (some true)
    have hcSomeF : ComputableInPolyTime
        (fun _ : (List (List Bool) × List (List Bool)) × (Option Bool × List FOFrame) =>
          (some false : Option Bool)) eQ (encOption encBool) :=
      ComputableInPolyTime.const (some false)
    have hcNone : ComputableInPolyTime
        (fun _ : (List (List Bool) × List (List Bool)) × (Option Bool × List FOFrame) =>
          (none : Option Bool)) eQ (encOption encBool) := ComputableInPolyTime.const none
    have hcZero : ComputableInPolyTime
        (fun _ : (List (List Bool) × List (List Bool)) × (Option Bool × List FOFrame) => (0 : ℕ))
        eQ encUnary := ComputableInPolyTime.const 0
    have hTop := hcSomeT.prod hrest
    have hBot := hcSomeF.prod hrest
    have hAtom := ((ComputableInPolyTime.optionSome encBool).comp
      (poly_list_contains hM (poly_evalAtomBits.comp (henv.prod hbody)))).prod hrest
    have hEq := ((ComputableInPolyTime.optionSome encBool).comp
      (ComputableInPolyTime.beq
        (poly_evalTermBits.comp (henv.prod hu))
        (poly_evalTermBits.comp (henv.prod hd)))).prod hrest
    have hcNotF : ComputableInPolyTime
        (fun _ : (List (List Bool) × List (List Bool)) × (Option Bool × List FOFrame) =>
          (((1, []), ([], ([], []))) : FOFrame)) eQ encFOFrame :=
      ComputableInPolyTime.const (((1, []), ([], ([], []))) : FOFrame)
    have hNot := hcNone.prod
      ((ComputableInPolyTime.cons encFOFrame).comp
        (((hcZero.prod hbody).prod
          (henv.prod (hcNil.prod hcNilL))).prod
          ((ComputableInPolyTime.cons encFOFrame).comp (hcNotF.prod hrest))))
    have hBin := fun (ktag : ℕ) =>
      hcNone.prod
        ((ComputableInPolyTime.cons encFOFrame).comp
          (((hcZero.prod hu).prod
            (henv.prod (hcNil.prod hcNilL))).prod
            ((ComputableInPolyTime.cons encFOFrame).comp
              ((((ComputableInPolyTime.const (encOut := encUnary) ktag).prod hd).prod
                (henv.prod (hcNil.prod hcNilL))).prod hrest))))
    have henvExt := (ComputableInPolyTime.cons (encPair encBits encBits)).comp
      ((hu.prod hDhd).prod henv)
    have hQuant := fun (ktag : ℕ) (baseVal : Bool) =>
      ComputableInPolyTime.ite hDemp
        ((ComputableInPolyTime.const (encOut := encOption encBool) (some baseVal)).prod hrest)
        (hcNone.prod
          ((ComputableInPolyTime.cons encFOFrame).comp
            (((hcZero.prod hd).prod
              (henvExt.prod (hcNil.prod hcNilL))).prod
              ((ComputableInPolyTime.cons encFOFrame).comp
                ((((ComputableInPolyTime.const (encOut := encUnary) ktag).prod hd).prod
                  (henv.prod (hu.prod hDtl))).prod hrest)))))
    have hDis :=
      ComputableInPolyTime.ite (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const
          (encOut := encBits) [false, false, false, false])) hTop <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const
          (encOut := encBits) [false, false, false, true])) hBot <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const
          (encOut := encBits) [false, false, true, false])) hAtom <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const
          (encOut := encBits) [false, false, true, true])) hEq <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const
          (encOut := encBits) [false, true, false, false])) hNot <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const
          (encOut := encBits) [false, true, false, true])) (hBin 2) <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const
          (encOut := encBits) [false, true, true, false])) (hBin 3) <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const
          (encOut := encBits) [false, true, true, true])) (hQuant 4 false) <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const
          (encOut := encBits) [true, false, false, false])) (hQuant 5 true) hBot
    have hNonEmpty := ComputableInPolyTime.ite
      (ComputableInPolyTime.beq htag hcZero) hDis hBot
    have hAllNone := ComputableInPolyTime.ite hstkEmpty
      (ComputableInPolyTime.const (encOut := encFOState) (some false, ([] : List FOFrame)))
      hNonEmpty
    exact hAllNone.of_enc_eq fun q => by
      congr 1
      rcases q with ⟨⟨D, M⟩, ⟨o, stk⟩⟩
      cases stk with
      | nil => rfl
      | cons f rest =>
        rcases f with ⟨⟨tag, fb⟩, ⟨env, ⟨vb, rem⟩⟩⟩
        simp only [Function.comp_apply, List.isEmpty_cons, List.headD_cons, List.tail_cons,
          Bool.false_eq_true, ↓reduceIte]
        by_cases htag0 : (tag == 0) = true
        · simp only [htag0, ↓reduceIte]
          have hteq : tag = 0 := by simpa using htag0
          subst hteq
          dsimp only [foStep]
          simp only [beq_self_eq_true, ↓reduceIte]
          by_cases h1 : (fb.take 4 == [false, false, false, false]) = true
          · simp only [h1, ↓reduceIte]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : (fb.take 4 == [false, false, false, true]) = true
            · simp only [h2, ↓reduceIte]
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : (fb.take 4 == [false, false, true, false]) = true
              · simp only [h3, ↓reduceIte]
              · simp only [h3, Bool.false_eq_true, ↓reduceIte]
                by_cases h4 : (fb.take 4 == [false, false, true, true]) = true
                · simp only [h4, ↓reduceIte]
                · simp only [h4, Bool.false_eq_true, ↓reduceIte]
                  by_cases h5 : (fb.take 4 == [false, true, false, false]) = true
                  · simp only [h5, ↓reduceIte]
                  · simp only [h5, Bool.false_eq_true, ↓reduceIte]
                    by_cases h6 : (fb.take 4 == [false, true, false, true]) = true
                    · simp only [h6, ↓reduceIte]
                    · simp only [h6, Bool.false_eq_true, ↓reduceIte]
                      by_cases h7 : (fb.take 4 == [false, true, true, false]) = true
                      · simp only [h7, ↓reduceIte]
                      · simp only [h7, Bool.false_eq_true, ↓reduceIte]
                        by_cases h8 : (fb.take 4 == [false, true, true, true]) = true
                        · simp only [h8, ↓reduceIte]; cases D <;> rfl
                        · simp only [h8, Bool.false_eq_true, ↓reduceIte]
                          by_cases h9 : (fb.take 4 == [true, false, false, false]) = true
                          · simp only [h9, ↓reduceIte]; cases D <;> rfl
                          · simp only [h9, Bool.false_eq_true, ↓reduceIte]
        · simp only [htag0]
          have htne : tag ≠ 0 := by simpa using htag0
          cases tag with
          | zero => exact absurd rfl htne
          | succ _ => rfl
  -- Branch 2: `st.1 = some b`
  have hSomeBranch : ComputableInPolyTime
      (fun q : ((List (List Bool) × List (List Bool)) × (Option Bool × List FOFrame)) × Bool =>
        foStep q.1.1 (some q.2, q.1.2.2))
      (encPair eQ encBool) encFOState := by
    have hq := ComputableInPolyTime.fst eQ encBool
    have hb := ComputableInPolyTime.snd eQ encBool
    have hstkEmpty' := hstkEmpty.comp hq
    have hrest' := hrest.comp hq
    have htag' := htag.comp hq
    have hfb' := hfb.comp hq
    have henv' := henv.comp hq
    have hvb' := hvb.comp hq
    have hrem' := hrem.comp hq
    have hremEmp := (ComputableInPolyTime.listIsEmpty' encBits).comp hrem'
    have hremHd := ComputableInPolyTime.listHeadDWithInput hrem'
      (ComputableInPolyTime.const ([] : List Bool))
    have hremTl := (ComputableInPolyTime.listTail encBits).comp hrem'
    have hcNil : ComputableInPolyTime
        (fun _ : ((List (List Bool) × List (List Bool)) × (Option Bool × List FOFrame)) × Bool =>
          ([] : List Bool)) (encPair eQ encBool) encBits := ComputableInPolyTime.const []
    have hcNilL : ComputableInPolyTime
        (fun _ : ((List (List Bool) × List (List Bool)) × (Option Bool × List FOFrame)) × Bool =>
          ([] : List (List Bool))) (encPair eQ encBool) (encList encBits) :=
      ComputableInPolyTime.const []
    have hcNone2 : ComputableInPolyTime
        (fun _ : ((List (List Bool) × List (List Bool)) × (Option Bool × List FOFrame)) × Bool =>
          (none : Option Bool)) (encPair eQ encBool) (encOption encBool) :=
      ComputableInPolyTime.const none
    have hcZero2 : ComputableInPolyTime
        (fun _ : ((List (List Bool) × List (List Bool)) × (Option Bool × List FOFrame)) × Bool =>
          (0 : ℕ)) (encPair eQ encBool) encUnary := ComputableInPolyTime.const 0
    have hNotK := ((ComputableInPolyTime.optionSome encBool).comp
      (ComputableInPolyTime.bool_not.comp hb)).prod hrest'
    have hEvalFb := hcNone2.prod
      ((ComputableInPolyTime.cons encFOFrame).comp
        (((hcZero2.prod hfb').prod
          (henv'.prod (hcNil.prod hcNilL))).prod hrest'))
    have hSomeF := (ComputableInPolyTime.const (encOut := encOption encBool)
      (some false)).prod hrest'
    have hSomeT := (ComputableInPolyTime.const (encOut := encOption encBool)
      (some true)).prod hrest'
    have hSomeB := ((ComputableInPolyTime.optionSome encBool).comp hb).prod hrest'
    have hAndK := ComputableInPolyTime.ite hb hEvalFb hSomeF
    have hOrK := ComputableInPolyTime.ite hb hSomeT hEvalFb
    have henvExt := (ComputableInPolyTime.cons (encPair encBits encBits)).comp
      ((hvb'.prod hremHd).prod henv')
    have hEvalNext := fun (ktag : ℕ) =>
      hcNone2.prod
        ((ComputableInPolyTime.cons encFOFrame).comp
          (((hcZero2.prod hfb').prod
            (henvExt.prod (hcNil.prod hcNilL))).prod
            ((ComputableInPolyTime.cons encFOFrame).comp
              ((((ComputableInPolyTime.const (encOut := encUnary) ktag).prod hfb').prod
                (henv'.prod (hvb'.prod hremTl))).prod hrest'))))
    have hExK := ComputableInPolyTime.ite hb hSomeT
      (ComputableInPolyTime.ite hremEmp hSomeF (hEvalNext 4))
    have hAllK := ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hb) hSomeF
      (ComputableInPolyTime.ite hremEmp hSomeT (hEvalNext 5))
    have hDis :=
      ComputableInPolyTime.ite (ComputableInPolyTime.beq htag'
        (ComputableInPolyTime.const (encOut := encUnary) 1)) hNotK <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq htag'
        (ComputableInPolyTime.const (encOut := encUnary) 2)) hAndK <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq htag'
        (ComputableInPolyTime.const (encOut := encUnary) 3)) hOrK <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq htag'
        (ComputableInPolyTime.const (encOut := encUnary) 4)) hExK <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq htag'
        (ComputableInPolyTime.const (encOut := encUnary) 5)) hAllK hSomeB
    have hEmptyRes := ((ComputableInPolyTime.optionSome encBool).comp hb).prod
      (ComputableInPolyTime.const (encOut := encList encFOFrame) ([] : List FOFrame))
    have hAllSome := ComputableInPolyTime.ite hstkEmpty' hEmptyRes hDis
    exact hAllSome.of_enc_eq fun p => by
      congr 1
      rcases p with ⟨⟨⟨D, M⟩, ⟨_, stk⟩⟩, b⟩
      cases stk with
      | nil => rfl
      | cons f rest =>
        rcases f with ⟨⟨tag, fb⟩, ⟨env, ⟨vb, rem⟩⟩⟩
        simp only [Function.comp_apply, List.isEmpty_cons, List.headD_cons, List.tail_cons,
          Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : (tag == 1) = true
        · simp only [h1, ↓reduceIte]; have : tag = 1 := by simpa using h1
          subst this; rfl
        · simp only [h1]
          by_cases h2 : (tag == 2) = true
          · simp only [h2, ↓reduceIte]; have : tag = 2 := by simpa using h2
            subst this; cases b <;> rfl
          · simp only [h2]
            by_cases h3 : (tag == 3) = true
            · simp only [h3, ↓reduceIte]; have : tag = 3 := by simpa using h3
              subst this; cases b <;> rfl
            · simp only [h3]
              by_cases h4 : (tag == 4) = true
              · simp only [h4, ↓reduceIte]; have : tag = 4 := by simpa using h4
                subst this; cases b <;> cases rem <;> rfl
              · simp only [h4]
                by_cases h5 : (tag == 5) = true
                · simp only [h5, ↓reduceIte]; have : tag = 5 := by simpa using h5
                  subst this; cases b <;> cases rem <;> rfl
                · simp only [h5]
                  have hne1 : tag ≠ 1 := by simpa using h1
                  have hne2 : tag ≠ 2 := by simpa using h2
                  have hne3 : tag ≠ 3 := by simpa using h3
                  have hne4 : tag ≠ 4 := by simpa using h4
                  have hne5 : tag ≠ 5 := by simpa using h5
                  match tag with
                  | 0 => rfl
                  | 1 => exact absurd rfl hne1
                  | 2 => exact absurd rfl hne2
                  | 3 => exact absurd rfl hne3
                  | 4 => exact absurd rfl hne4
                  | 5 => exact absurd rfl hne5
                  | _ + 6 => rfl
  have hElim := ComputableInPolyTime.optionElimWithInput
    (body := fun q b => foStep q.1 (some b, q.2.2)) hopt hNoneBranch hSomeBranch
  exact hElim.of_enc_eq fun q => by
    congr 1
    rcases q with ⟨par, ⟨opt, stk⟩⟩
    cases opt <;> rfl

private theorem foStep_iterate_enc_bound
    (q : ((List ℕ × List GroundAtom) × (List (ℕ × ℕ) × FOFormula)) × ℕ) (i : ℕ) :
    let eIn := encPair (encPair (encPair (encList encNat) encState)
      (encPair (encList (encPair encNat encNat)) encFOFormula)) encUnary
    (encFOState ((foStep (q.1.1.1.map encNat, q.1.1.2.map encGroundAtom))^[i]
      (none, [((0, encFOFormula q.1.2.2), (encodeEnvBits q.1.2.1, ([], [])))]))).length ≤
      100 * ((eIn q).length + 1) ^ 3 := by
  intro eIn
  set N := (eIn q).length
  have hDlen : (encList encNat q.1.1.1).length ≤ N := by
    have : (eIn q).length = (encPair (encPair (encPair (encList encNat) encState)
        (encPair (encList (encPair encNat encNat)) encFOFormula)) encUnary q).length := rfl
    simp only [length_encPair] at this
    omega
  have hφlen : (encFOFormula q.1.2.2).length ≤ N := by
    have : (eIn q).length = (encPair (encPair (encPair (encList encNat) encState)
        (encPair (encList (encPair encNat encNat)) encFOFormula)) encUnary q).length := rfl
    simp only [length_encPair] at this
    omega
  have henvLenBits : (encList (encPair encNat encNat) q.1.2.1).length ≤ N := by
    have : (eIn q).length = (encPair (encPair (encPair (encList encNat) encState)
        (encPair (encList (encPair encNat encNat)) encFOFormula)) encUnary q).length := rfl
    simp only [length_encPair] at this
    omega
  have hDcnt : q.1.1.1.length ≤ N := by
    have h1 : ∀ l : List ℕ, l.length ≤ (encList encNat l).length := by
      intro l; induction l with
      | nil => simp [encList_nil]
      | cons _ _ ih => simp [encList_cons, length_frame]; omega
    exact le_trans (h1 _) hDlen
  have henvCnt : q.1.2.1.length ≤ N := by
    have h1 : ∀ l : List (ℕ × ℕ), l.length ≤ (encList (encPair encNat encNat) l).length := by
      intro l; induction l with
      | nil => simp [encList_nil]
      | cons _ _ ih => simp [encList_cons, length_frame]; omega
    exact le_trans (h1 _) henvLenBits
  have hDB : ∀ o ∈ q.1.1.1, (encNat o).length ≤ N := fun o ho =>
    le_trans (SizedListEncoding.length_elem_le (encA := encNat)
      (encL := encList encNat) q.1.1.1 o ho) hDlen
  have henvB : ∀ kv ∈ encodeEnvBits q.1.2.1, kv.1.length ≤ N ∧ kv.2.length ≤ N := by
    intro kv hkv
    simp only [encodeEnvBits_def, List.mem_map] at hkv
    rcases hkv with ⟨p, hp, rfl⟩
    have hle := SizedListEncoding.length_elem_le (encA := encPair encNat encNat)
      (encL := encList (encPair encNat encNat)) q.1.2.1 p hp
    simp only [length_encPair] at hle
    dsimp only at hle ⊢
    omega
  obtain ⟨k, _, heq, htr⟩ := foStep_eval_spec q.1.1.1 q.1.1.2 N hDB q.1.2.2 hφlen
    q.1.2.1 henvB []
  have hstBound :
      let st := (foStep (q.1.1.1.map encNat, q.1.1.2.map encGroundAtom))^[i]
        (none, [((0, encFOFormula q.1.2.2), (encodeEnvBits q.1.2.1, ([], [])))])
      st.2.length ≤ N + 1 ∧ ∀ f ∈ st.2, FrameBounded N (2 * N) N f := by
    by_cases hik : i ≤ k
    · obtain ⟨hlen, hfr⟩ := htr i hik
      have hdep : foDepth q.1.2.2 ≤ N :=
        le_trans (foDepth_le_foSize _) (le_trans (foSize_le_encLen _) hφlen)
      refine ⟨by simp at hlen; omega, fun f hf => ?_⟩
      rcases hfr f hf with hnil | hfb
      · simp at hnil
      · exact hfb.mono le_rfl (by omega) hDcnt
    · rw [show i = (i - k) + k by omega, Function.iterate_add_apply, heq, foStep_done_iter]
      simp
  rcases hstBound with ⟨hstLen, hstFr⟩
  set st := (foStep (q.1.1.1.map encNat, q.1.1.2.map encGroundAtom))^[i]
    (none, [((0, encFOFormula q.1.2.2), (encodeEnvBits q.1.2.1, ([], [])))])
  have hoptLen : (encOption encBool st.1).length ≤ 2 := by
    cases st.1 with
    | none => decide
    | some b => cases b <;> decide
  have hframeBound : ∀ f ∈ st.2, (encFOFrame f).length ≤ 25 + 17 * N + 26 * N ^ 2 := by
    intro f hf
    have hle := encFOFrame_length_le (hstFr f hf)
    have hsq : N * N = N ^ 2 := (sq N).symm
    nlinarith
  have hstkBits : ∀ l : List FOFrame, (∀ f ∈ l, (encFOFrame f).length ≤ 25 + 17 * N + 26 * N ^ 2) →
      (encList encFOFrame l).length ≤ l.length * (2 * (25 + 17 * N + 26 * N ^ 2) + 1) := by
    intro l hl
    induction l with
    | nil => simp [encList_nil]
    | cons f fs ih =>
      simp only [encList_cons, List.length_append, length_frame, List.length_cons]
      have := hl f List.mem_cons_self
      have := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
      have hm : (fs.length + 1) * (2 * (25 + 17 * N + 26 * N ^ 2) + 1) =
          fs.length * (2 * (25 + 17 * N + 26 * N ^ 2) + 1) +
          (2 * (25 + 17 * N + 26 * N ^ 2) + 1) := by ring
      omega
  have hlistLe := le_trans (hstkBits st.2 hframeBound) (Nat.mul_le_mul_right _ hstLen)
  have hrew : 2 * (25 + 17 * N + 26 * N ^ 2) + 1 = 51 + 34 * N + 52 * N ^ 2 := by ring
  rw [hrew] at hlistLe
  simp only [encFOState, length_encPair]
  have hpoly : 5 + (N + 1) * (51 + 34 * N + 52 * N ^ 2) ≤ 100 * (N + 1) ^ 3 := by
    have h1 : (N + 1) ^ 3 = N ^ 3 + 3 * N ^ 2 + 3 * N + 1 := by ring
    have h2 : (N + 1) * (51 + 34 * N + 52 * N ^ 2) =
        52 * N ^ 3 + 86 * N ^ 2 + 85 * N + 51 := by ring
    nlinarith
  omega

private theorem poly_evalFOStack_par :
    ComputableInPolyTime
      (fun q : ((List ℕ × List GroundAtom) × (List (ℕ × ℕ) × FOFormula)) × ℕ =>
        (q.1.1.1.map encNat, q.1.1.2.map encGroundAtom))
      (encPair (encPair (encPair (encList encNat) encState)
        (encPair (encList (encPair encNat encNat)) encFOFormula)) encUnary)
      (encPair (encList encBits) (encList encBits)) := by
  let eDM := encPair (encList encNat) encState
  let eEF := encPair (encList (encPair encNat encNat)) encFOFormula
  let eIn := encPair (encPair eDM eEF) encUnary
  have hD : ComputableInPolyTime
      (fun q : ((List ℕ × List GroundAtom) × (List (ℕ × ℕ) × FOFormula)) × ℕ => q.1.1.1)
      eIn (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) encState).comp
      ((ComputableInPolyTime.fst eDM eEF).comp
        (ComputableInPolyTime.fst (encPair eDM eEF) encUnary))
  have hM : ComputableInPolyTime
      (fun q : ((List ℕ × List GroundAtom) × (List (ℕ × ℕ) × FOFormula)) × ℕ => q.1.1.2)
      eIn encState :=
    (ComputableInPolyTime.snd (encList encNat) encState).comp
      ((ComputableInPolyTime.fst eDM eEF).comp
        (ComputableInPolyTime.fst (encPair eDM eEF) encUnary))
  have hDBits : ComputableInPolyTime (fun l : List ℕ => l.map encNat)
      (encList encNat) (encList encBits) :=
    ComputableInPolyTime.of_eq fun l => by
      induction l with
      | nil => rfl
      | cons x xs ih => simp [encList_cons, ih]
  have hMBits : ComputableInPolyTime (fun l : List GroundAtom => l.map encGroundAtom)
      encState (encList encBits) :=
    ComputableInPolyTime.of_eq fun l => by
      induction l with
      | nil => rfl
      | cons x xs ih => simp [encState_def, encList_cons, ih]
  exact (hDBits.comp hD).prod (hMBits.comp hM)

private theorem poly_evalFOStack_init :
    ComputableInPolyTime
      (fun q : ((List ℕ × List GroundAtom) × (List (ℕ × ℕ) × FOFormula)) × ℕ =>
        ((none : Option Bool), [((0, encFOFormula q.1.2.2), (encodeEnvBits q.1.2.1, ([], [])))]))
      (encPair (encPair (encPair (encList encNat) encState)
        (encPair (encList (encPair encNat encNat)) encFOFormula)) encUnary)
      encFOState := by
  let eDM := encPair (encList encNat) encState
  let eEnv := encList (encPair encNat encNat)
  let eEF := encPair eEnv encFOFormula
  let eIn := encPair (encPair eDM eEF) encUnary
  have henv : ComputableInPolyTime
      (fun q : ((List ℕ × List GroundAtom) × (List (ℕ × ℕ) × FOFormula)) × ℕ => q.1.2.1)
      eIn eEnv :=
    (ComputableInPolyTime.fst eEnv encFOFormula).comp
      ((ComputableInPolyTime.snd eDM eEF).comp
        (ComputableInPolyTime.fst (encPair eDM eEF) encUnary))
  have hφ : ComputableInPolyTime
      (fun q : ((List ℕ × List GroundAtom) × (List (ℕ × ℕ) × FOFormula)) × ℕ => q.1.2.2)
      eIn encFOFormula :=
    (ComputableInPolyTime.snd eEnv encFOFormula).comp
      ((ComputableInPolyTime.snd eDM eEF).comp
        (ComputableInPolyTime.fst (encPair eDM eEF) encUnary))
  have hEnvBits : ComputableInPolyTime encodeEnvBits eEnv (encList (encPair encBits encBits)) :=
    ComputableInPolyTime.of_eq fun l => by
      induction l with
      | nil => rfl
      | cons kv xs ih =>
        simp only [encodeEnvBits_def, List.map_cons, encList_cons, eEnv] at ih ⊢
        rw [ih]; rfl
  have hφBits : ComputableInPolyTime (fun φ : FOFormula => encFOFormula φ) encFOFormula encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h1 := (ComputableInPolyTime.const (encIn := eIn) (encOut := encUnary) (0 : ℕ)).prod
    (hφBits.comp hφ)
  have h2 := (hEnvBits.comp henv).prod
    (ComputableInPolyTime.const (encIn := eIn)
      (encOut := encPair encBits (encList encBits)) (([] : List Bool), ([] : List (List Bool))))
  have hframe : ComputableInPolyTime
      (fun q : ((List ℕ × List GroundAtom) × (List (ℕ × ℕ) × FOFormula)) × ℕ =>
        (((0, encFOFormula q.1.2.2), (encodeEnvBits q.1.2.1, ([], []))) : FOFrame))
      eIn encFOFrame :=
    (h1.prod h2).of_enc_eq fun _ => rfl
  have hstk := (ComputableInPolyTime.cons encFOFrame).comp
    (hframe.prod (ComputableInPolyTime.const (encIn := eIn)
      (encOut := encList encFOFrame) ([] : List FOFrame)))
  exact ((ComputableInPolyTime.const (encIn := eIn) (encOut := encOption encBool)
    (none : Option Bool)).prod hstk).of_enc_eq fun _ => rfl

theorem computableInPolyTime_evalFOStack :
    ComputableInPolyTime
      (fun q : ((List ℕ × List GroundAtom) × (List (ℕ × ℕ) × FOFormula)) × ℕ =>
        evalFOStack q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair (encPair (encList encNat) encState)
        (encPair (encList (encPair encNat encNat)) encFOFormula)) encUnary)
      encBool := by
  let eIn := encPair (encPair (encPair (encList encNat) encState)
    (encPair (encList (encPair encNat encNat)) encFOFormula)) encUnary
  have hiter : ComputableInPolyTime
      (fun q : ((List ℕ × List GroundAtom) × (List (ℕ × ℕ) × FOFormula)) × ℕ =>
        (foStep (q.1.1.1.map encNat, q.1.1.2.map encGroundAtom))^[q.2]
          (none, [((0, encFOFormula q.1.2.2), (encodeEnvBits q.1.2.1, ([], [])))]))
      eIn encFOState :=
    ComputableInPolyTime.iterateWith (encIn := eIn)
      (encPar := encPair (encList encBits) (encList encBits)) (encState := encFOState)
      (par := fun q => (q.1.1.1.map encNat, q.1.1.2.map encGroundAtom)) (count := fun q => q.2)
      (init := fun q => (none, [((0, encFOFormula q.1.2.2), (encodeEnvBits q.1.2.1, ([], [])))]))
      (step := foStep) poly_evalFOStack_par (ComputableInPolyTime.snd _ _) poly_evalFOStack_init
      poly_foStep (bound := fun q => 100 * ((eIn q).length + 1) ^ 3)
      ⟨fun N => 100 * (N + 1) ^ 3, by fun_prop, fun _ => le_rfl⟩
      (fun q i _ => foStep_iterate_enc_bound q i)
  exact (ComputableInPolyTime.optionGetDWithInput
    ((ComputableInPolyTime.fst (encOption encBool) (encList encFOFrame)).comp hiter)
    (ComputableInPolyTime.const (encOut := encBool) false)).of_enc_eq fun _ => rfl
end Papers.arxiv_2203_09361
